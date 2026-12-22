/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.Order.Northcott
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal

import Mathlib.NumberTheory.Height.Northcott
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.NumberTheory.Height.Northcott

/-!
# Admissible Absolute Values and Heights on Algebraic Function Fields

Normalized place absolute values and Weil heights on algebraic function fields of one variable
`F / k` (`TauCeti.IsFunctionField k F`) over an arbitrary constant field `k`, together with
canonical specialization to `RatFunc k`.
For any place `P : TauCeti.Place k F`, `P.absVal : AbsoluteValue F ℝ` sends `0 ↦ 0` and
`x ≠ 0 ↦ exp(-deg(P) · ord_P(x))`. When `F / k` is an algebraic function field of one variable,
every place has positive residue degree, `Place.absVal` is injective, every `x ≠ 0` has finite
multiplicative support, and `TauCeti.Divisor.degree_principal` yields `∏ᶠ P, P.absVal x = 1`.
Packaging `archAbsVal = 0` with `nonarchAbsVal = Set.range Place.absVal` constructs
`TauCeti.IsFunctionField.admissibleAbsValues` and registers `RatFunc.instAdmissibleAbsValues` with
total archimedean weight `0`.

## Main declarations
* `TauCeti.Place.absVal`, `TauCeti.Place.isNonarchimedean_absVal`,
  `TauCeti.Place.absVal_algebraMap`, `TauCeti.Place.absVal_le_one_iff`,
  `TauCeti.Place.absVal_eq_one_iff`: normalized place absolute value and local characterizations.
* `TauCeti.IsFunctionField.absVal_injective`, `TauCeti.IsFunctionField.placeEquivNonarchAbsVal`,
  `TauCeti.IsFunctionField.finite_setOf_absVal_ne_one`,
  `TauCeti.IsFunctionField.finprod_absVal_eq_one`, `TauCeti.IsFunctionField.admissibleAbsValues`,
  `TauCeti.IsFunctionField.totalWeight_eq_zero`: product formula and admissible family on `F / k`.
* `TauCeti.IsFunctionField.mulHeight₁_eq_exp_degree_poles`,
  `TauCeti.IsFunctionField.logHeight₁_eq_finsum`,
  `TauCeti.IsFunctionField.logHeight₁_eq_degree_poles`,
  `TauCeti.IsFunctionField.logHeight₁_eq_degree_zeros`,
  `TauCeti.IsFunctionField.logHeight₁_of_transcendental`,
  `TauCeti.IsFunctionField.mulHeight₁_of_transcendental`,
  `TauCeti.IsFunctionField.logHeight₁_eq_zero_iff_isAlgebraic`,
  `TauCeti.IsFunctionField.mulHeight₁_eq_one_iff_isAlgebraic`: divisor-degree height formulas,
  transcendental extension degree, and Kronecker's algebraic-constant characterization.
* `TauCeti.IsFunctionField.mulHeight₁_sum_le`, `TauCeti.IsFunctionField.logHeight₁_sum_le`,
  `TauCeti.IsFunctionField.mulHeight₁_add_le`, `TauCeti.IsFunctionField.logHeight₁_add_le`,
  `TauCeti.IsFunctionField.northcott_mulHeight₁_iff_finite`,
  `TauCeti.IsFunctionField.northcott_logHeight₁_iff_finite`: ultrametric sum bounds and the
  Northcott dichotomy on `F / k`.
* `RatFunc.instAdmissibleAbsValues`, `RatFunc.totalWeight_eq_zero`,
  `RatFunc.instNorthcottMulHeight₁`, `RatFunc.instNorthcottLogHeight₁`,
  `RatFunc.logHeight₁_eq_max_natDegree`, `RatFunc.mulHeight₁_eq_exp_max_natDegree`,
  `RatFunc.logHeight₁_algebraMap_polynomial`, `RatFunc.logHeight₁_X`, `RatFunc.mulHeight₁_X`,
  `RatFunc.logHeight₁_eq_zero_iff_mem_range_C`,
  `RatFunc.logHeight_tuple_algebraMap_eq_iSup_natDegree`,
  `RatFunc.mulHeight_tuple_algebraMap_eq_exp_iSup_natDegree`,
  `RatFunc.projectivization_logHeight_algebraMap_eq_iSup_natDegree`: canonical instances and
  explicit polynomial-degree height formulas on `RatFunc k`.

## References

* Allysa Lumley, *Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function
  Fields with Applications to Class Numbers*, arXiv:1804.09847 (2018) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open IntermediateField Polynomial

namespace TauCeti

/-! ### Normalized Place Absolute Values ( (a)) -/

section PlaceAbsVal

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def absValAux (P : Place k F) (x : F) : ℝ :=
  have : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then 0 else Real.exp (-(P.degree : ℝ) * (P.ord x : ℝ))

private lemma absValAux_zero (P : Place k F) : absValAux P 0 = 0 := by
  simp [absValAux]

private lemma absValAux_of_ne_zero (P : Place k F) {x : F} (hx : x ≠ 0) :
    absValAux P x = Real.exp (-(P.degree : ℝ) * (P.ord x : ℝ)) := by
  simp [absValAux, hx]

private lemma absValAux_nonneg (P : Place k F) (x : F) : 0 ≤ absValAux P x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [absValAux_zero]
  · rw [absValAux_of_ne_zero P hx]
    positivity

private lemma absValAux_eq_zero_iff (P : Place k F) (x : F) : absValAux P x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx <;> simp [absValAux_zero, absValAux_of_ne_zero, *]

private lemma absValAux_mul (P : Place k F) (x y : F) :
    absValAux P (x * y) = absValAux P x * absValAux P y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [absValAux_zero]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [absValAux_zero]
  rw [absValAux_of_ne_zero P (mul_ne_zero hx hy), absValAux_of_ne_zero P hx,
    absValAux_of_ne_zero P hy, P.ord_mul hx hy, Int.cast_add, mul_add, Real.exp_add]

private lemma isNonarchimedean_absValAux (P : Place k F) : IsNonarchimedean (absValAux P) := by
  intro x y
  rcases eq_or_ne x 0 with rfl | hx
  · simp [absValAux_zero, absValAux_nonneg]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [absValAux_zero, absValAux_nonneg]
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · rw [hxy, absValAux_zero]
    exact le_max_of_le_left (absValAux_nonneg P x)
  rw [absValAux_of_ne_zero P hxy, absValAux_of_ne_zero P hx, absValAux_of_ne_zero P hy]
  have hmin := P.min_ord_le_ord_add hxy
  have hdeg : (0 : ℝ) ≤ (P.degree : ℝ) := Nat.cast_nonneg P.degree
  rcases le_total (P.ord x) (P.ord y) with hle | hle
  · rw [min_eq_left hle] at hmin
    have hcast : (P.ord x : ℝ) ≤ (P.ord (x + y) : ℝ) := Int.cast_le.mpr hmin
    exact le_max_of_le_left (Real.exp_le_exp.mpr (by nlinarith))
  · rw [min_eq_right hle] at hmin
    have hcast : (P.ord y : ℝ) ≤ (P.ord (x + y) : ℝ) := Int.cast_le.mpr hmin
    exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith))

namespace Place

/-- The normalized real-valued absolute value `|·|_P : AbsoluteValue F ℝ` associated to a place
`P : Place k F` of `F / k`, sending `0 ↦ 0` and `x ≠ 0 ↦ exp(-deg(P) · ord_P(x))`. -/
def absVal (P : Place k F) : AbsoluteValue F ℝ where
  toFun := absValAux P
  map_mul' := absValAux_mul P
  nonneg' := absValAux_nonneg P
  eq_zero' := absValAux_eq_zero_iff P
  add_le' _ _ := IsNonarchimedean.add_le (absValAux_nonneg P) (isNonarchimedean_absValAux P)

/-- Piecewise defining formula for `Place.absVal`. -/
theorem absVal_def (P : Place k F) (x : F) [Decidable (x = 0)] :
    P.absVal x = if x = 0 then 0 else Real.exp (-(P.degree : ℝ) * (P.ord x : ℝ)) := by
  change absValAux P x = _
  rcases eq_or_ne x 0 with rfl | hx <;> simp [absValAux_zero, absValAux_of_ne_zero, *]

/-- At `0`, the normalized place absolute value vanishes (`AbsoluteValue.map_zero`). -/
theorem absVal_zero (P : Place k F) : P.absVal 0 = 0 :=
  P.absVal.map_zero

/-- On any nonzero element `x : F`, `P.absVal x = exp(-deg(P) · ord_P(x))`. -/
theorem absVal_of_ne_zero (P : Place k F) {x : F} (hx : x ≠ 0) :
    P.absVal x = Real.exp (-(P.degree : ℝ) * (P.ord x : ℝ)) :=
  absValAux_of_ne_zero P hx

/-- On any unit `z : Fˣ`, `P.absVal (z : F) = exp(-deg(P) · ord_P(z))`. -/
@[simp]
theorem absVal_units (P : Place k F) (z : Fˣ) :
    P.absVal (z : F) = Real.exp (-(P.degree : ℝ) * (P.ord (z : F) : ℝ)) :=
  P.absVal_of_ne_zero z.ne_zero

/-- Every normalized place absolute value satisfies the ultrametric triangle inequality. -/
theorem isNonarchimedean_absVal (P : Place k F) : IsNonarchimedean P.absVal :=
  isNonarchimedean_absValAux P

/-- Every nonzero element algebraic over `k` has normalized place absolute value `1` at `P`. -/
theorem absVal_eq_one_of_isAlgebraic (P : Place k F) {x : F} (halg : IsAlgebraic k x)
    (hx : x ≠ 0) : P.absVal x = 1 := by
  simp [P.absVal_of_ne_zero hx, P.ord_eq_zero_of_isAlgebraic halg]

/-- Every nonzero constant `c ∈ kˣ` has normalized place absolute value `1` at `P`. -/
@[simp, grind =]
theorem absVal_algebraMap (P : Place k F) {c : k} (hc : c ≠ 0) :
    P.absVal (algebraMap k F c) = 1 :=
  P.absVal_eq_one_of_isAlgebraic (isAlgebraic_algebraMap c)
    ((_root_.map_ne_zero (algebraMap k F)).mpr hc)

/-- At any place `P` of positive residue degree, `{x : F | P.absVal x ≤ 1} = P.integers`. -/
theorem absVal_le_one_iff (P : Place k F) (hdeg : 0 < P.degree) (x : F) :
    P.absVal x ≤ 1 ↔ x ∈ P.integers := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [P.absVal_of_ne_zero hx, Real.exp_le_one_iff, P.mem_integers_iff_ord_nonneg]
  have hd : (0 : ℝ) < (P.degree : ℝ) := Nat.cast_pos.mpr hdeg
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ho : (0 : ℝ) ≤ (P.ord x : ℝ) := by nlinarith
    exact_mod_cast ho
  · have ho : (0 : ℝ) ≤ (P.ord x : ℝ) := by exact_mod_cast h
    nlinarith

/-- At any place `P` of positive residue degree, `1 < P.absVal x` iff `P.ord x < 0`. -/
theorem one_lt_absVal_iff_ord_neg (P : Place k F) (hdeg : 0 < P.degree) (x : F) :
    1 < P.absVal x ↔ P.ord x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [P.absVal_of_ne_zero hx, Real.one_lt_exp_iff]
  have hd : (0 : ℝ) < (P.degree : ℝ) := Nat.cast_pos.mpr hdeg
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ho : (P.ord x : ℝ) < 0 := by nlinarith
    exact_mod_cast ho
  · have ho : (P.ord x : ℝ) < 0 := by exact_mod_cast h
    nlinarith

/-- At any place `P` of positive residue degree, a nonzero element `x` satisfies `P.absVal x = 1`
if and only if `P.ord x = 0`. -/
theorem absVal_eq_one_iff (P : Place k F) (hdeg : 0 < P.degree) {x : F} (hx : x ≠ 0) :
    P.absVal x = 1 ↔ P.ord x = 0 := by
  rw [P.absVal_of_ne_zero hx, Real.exp_eq_one_iff, mul_eq_zero, neg_eq_zero, Nat.cast_eq_zero,
    Int.cast_eq_zero]
  exact or_iff_right hdeg.ne'

/-- For any place `P` and `x : F`, `Real.posLog (P.absVal x) = deg(P) · max(-ord_P(x), 0)`
(including `x = 0`, where `ord_P(0) = 0` makes both sides `0`). -/
theorem posLog_absVal (P : Place k F) (x : F) :
    Real.posLog (P.absVal x) = (P.degree : ℝ) * ((max (-P.ord x) 0 : ℤ) : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [Real.posLog_apply, P.absVal_of_ne_zero hx, Real.log_exp]
  have hd : (0 : ℝ) ≤ (P.degree : ℝ) := Nat.cast_nonneg P.degree
  rcases le_total 0 (P.ord x) with hord | hord
  · have hnonpos : -(P.degree : ℝ) * (P.ord x : ℝ) ≤ 0 := by
      have ho : (0 : ℝ) ≤ (P.ord x : ℝ) := by exact_mod_cast hord
      nlinarith
    rw [max_eq_left hnonpos, max_eq_right (neg_nonpos.mpr hord), Int.cast_zero, mul_zero]
  · have hnonneg : 0 ≤ -(P.degree : ℝ) * (P.ord x : ℝ) := by
      have ho : (P.ord x : ℝ) ≤ 0 := by exact_mod_cast hord
      nlinarith
    rw [max_eq_right hnonneg, max_eq_left (neg_nonneg.mpr hord), Int.cast_neg]
    ring

end Place

end PlaceAbsVal

/-!
### Admissible Family and Product Formula
( (a))
-/

namespace IsFunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- On an algebraic function field `F / k`, `Place.absVal` is injective. -/
theorem absVal_injective (hF : IsFunctionField k F) :
    Function.Injective (Place.absVal : Place k F → AbsoluteValue F ℝ) := by
  intro P Q hPQ
  refine Place.integers_injective ?_
  ext x
  rw [← P.absVal_le_one_iff (P.one_le_degree_of_isFunctionField hF),
    ← Q.absVal_le_one_iff (Q.one_le_degree_of_isFunctionField hF), hPQ]

/-- For every nonzero `x : F` in `F / k`, only finitely many places satisfy `P.absVal x ≠ 1`. -/
theorem finite_setOf_absVal_ne_one (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) :
    {P : Place k F | P.absVal x ≠ 1}.Finite := by
  refine (Place.finite_setOf_ord_ne_zero hF x).subset fun P hP ↦ ?_
  simp only [Set.mem_ofPred_eq] at hP ⊢
  rwa [ne_eq, ← P.absVal_eq_one_iff (P.one_le_degree_of_isFunctionField hF) hx]

/-- **Product formula for places of an algebraic function field**: for every nonzero `x : F`,
`∏ᶠ P : Place k F, P.absVal x = 1`. -/
theorem finprod_absVal_eq_one (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) :
    ∏ᶠ P : Place k F, P.absVal x = 1 := by
  let z : Fˣ := Units.mk0 x hx
  have hsupp : Function.mulSupport (fun P : Place k F ↦ P.absVal x) ⊆
      ((Divisor.principal hF z).support : Set (Place k F)) := by
    intro P hP
    rw [Function.mem_mulSupport] at hP
    rw [Finset.mem_coe, Divisor.mem_support_principal_iff]
    simpa only [z, Units.val_mk0, ne_eq,
      ← P.absVal_eq_one_iff (P.one_le_degree_of_isFunctionField hF) hx] using hP
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hsupp]
  have hprod : ∏ P ∈ (Divisor.principal hF z).support, P.absVal x =
      ∏ P ∈ (Divisor.principal hF z).support, Real.exp (-(P.degree : ℝ) * (P.ord x : ℝ)) :=
    Finset.prod_congr rfl fun P _ ↦ P.absVal_of_ne_zero hx
  rw [hprod, ← Real.exp_sum]
  have hsum : ∑ P ∈ (Divisor.principal hF z).support, -(P.degree : ℝ) * (P.ord x : ℝ) =
      -(Divisor.degree (Divisor.principal hF z) : ℝ) := by
    rw [Divisor.degree_eq_sum_support, Int.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    change -(P.degree : ℝ) * (P.ord x : ℝ) =
      -(((Divisor.principal hF z).coeff P * P.degree : ℤ) : ℝ)
    rw [Divisor.coeff_principal]
    simp only [z, Units.val_mk0, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hsum, Divisor.degree_principal hF z, Int.cast_zero, neg_zero, Real.exp_zero]

/-- The canonical function-field family of admissible absolute values on `F` associated to
`hF : IsFunctionField k F`, with empty archimedean multiset `0` and nonarchimedean set
`Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ)`. -/
@[expose, instance_reducible]
def admissibleAbsValues (hF : IsFunctionField k F) : Height.AdmissibleAbsValues F where
  archAbsVal := 0
  nonarchAbsVal := Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ)
  isNonarchimedean := by
    rintro v ⟨P, rfl⟩
    exact P.isNonarchimedean_absVal
  hasFiniteMulSupport {x} hx := by
    let e : Place k F ≃ Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ) :=
      Equiv.ofInjective _ hF.absVal_injective
    have hfin : (fun P : Place k F ↦ (e P).val x).HasFiniteMulSupport :=
      hF.finite_setOf_absVal_ne_one hx
    have hpre : Function.mulSupport
        (fun v : Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ) ↦ v.val x) =
        e '' Function.mulSupport (fun P : Place k F ↦ (e P).val x) := by
      ext v
      simp only [Function.mem_mulSupport, Set.mem_image]
      exact ⟨fun hv ↦ ⟨e.symm v, by simpa using hv, by simp⟩,
        by rintro ⟨P, hP, rfl⟩; exact hP⟩
    rw [Function.HasFiniteMulSupport, hpre]
    exact hfin.image e
  product_formula {x} hx := by
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
    let e : Place k F ≃ Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ) :=
      Equiv.ofInjective _ hF.absVal_injective
    rw [← finprod_comp_equiv e]
    exact hF.finprod_absVal_eq_one hx

/-- The archimedean absolute-value multiset of `admissibleAbsValues` is empty (`0`). -/
@[simp]
theorem archAbsVal_admissibleAbsValues (hF : IsFunctionField k F) :
    @Height.AdmissibleAbsValues.archAbsVal F _ hF.admissibleAbsValues = 0 := rfl

/-- The nonarchimedean absolute-value set of `admissibleAbsValues` is `Set.range Place.absVal`. -/
@[simp]
theorem nonarchAbsVal_admissibleAbsValues (hF : IsFunctionField k F) :
    @Height.AdmissibleAbsValues.nonarchAbsVal F _ hF.admissibleAbsValues =
      Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ) := rfl

/-- Canonical bijection between `Place k F` and `Set.range Place.absVal`. -/
@[expose]
def placeEquivNonarchAbsVal (hF : IsFunctionField k F) :
    Place k F ≃ Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ) :=
  Equiv.ofInjective _ hF.absVal_injective

/-- Applying `placeEquivNonarchAbsVal` recovers `P.absVal`. -/
@[simp]
theorem coe_placeEquivNonarchAbsVal (hF : IsFunctionField k F) (P : Place k F) :
    (hF.placeEquivNonarchAbsVal P).val = P.absVal := rfl

/-- The total archimedean weight `Height.totalWeight F` of an algebraic function field is `0`. -/
theorem totalWeight_eq_zero (hF : IsFunctionField k F) :
    let _ := hF.admissibleAbsValues
    Height.totalWeight F = 0 := by
  intro _
  simp [Height.totalWeight, archAbsVal_admissibleAbsValues]

/-!
### Divisor-Degree Height Formulas and Kronecker Criterion
( (b))
-/

/-- Multiplicative Weil height of `x : F` as a product over `Place k F`. -/
theorem mulHeight₁_eq_finprod (hF : IsFunctionField k F) (x : F) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ x = ∏ᶠ P : Place k F, max (P.absVal x) 1 := by
  intro _
  rw [Height.mulHeight₁_eq, archAbsVal_admissibleAbsValues, nonarchAbsVal_admissibleAbsValues,
    Multiset.map_zero, Multiset.prod_zero, one_mul,
    ← finprod_comp_equiv hF.placeEquivNonarchAbsVal]
  rfl

/-- Multiplicative Weil height of a nonzero tuple `x : ι → F` as a product over `Place k F`. -/
theorem mulHeight_eq_finprod (hF : IsFunctionField k F) {ι : Type*} {x : ι → F} (hx : x ≠ 0) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight x = ∏ᶠ P : Place k F, ⨆ i, P.absVal (x i) := by
  intro _
  rw [Height.mulHeight_eq hx, archAbsVal_admissibleAbsValues, nonarchAbsVal_admissibleAbsValues,
    Multiset.map_zero, Multiset.prod_zero, one_mul,
    ← finprod_comp_equiv hF.placeEquivNonarchAbsVal]
  rfl

/-- Logarithmic Weil height of `x : F` as a `finsum` of `deg(P) · max(-ord_P(x), 0)` over places. -/
theorem logHeight₁_eq_finsum (hF : IsFunctionField k F) (x : F) :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ x =
      ∑ᶠ P : Place k F, (P.degree : ℝ) * ((max (-P.ord x) 0 : ℤ) : ℝ) := by
  intro _
  rw [Height.logHeight₁_eq, archAbsVal_admissibleAbsValues, nonarchAbsVal_admissibleAbsValues,
    Multiset.map_zero, Multiset.sum_zero, zero_add,
    ← finsum_comp_equiv hF.placeEquivNonarchAbsVal]
  exact finsum_congr fun P ↦ P.posLog_absVal x

/-- For every nonzero element `z : Fˣ` of `F / k`, `H_{F/k}(z) = exp(deg((z)_∞))`. -/
theorem mulHeight₁_eq_exp_degree_poles (hF : IsFunctionField k F) (z : Fˣ) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ (z : F) = Real.exp (Divisor.degree (Divisor.poles hF z)) := by
  intro _
  have hmh := hF.mulHeight₁_eq_finprod (z : F)
  dsimp only at hmh
  rw [hmh]
  have hsupp : Function.mulSupport (fun P : Place k F ↦ max (P.absVal (z : F)) 1) ⊆
      ((Divisor.poles hF z).support : Set (Place k F)) := by
    intro P hP
    rw [Function.mem_mulSupport] at hP
    rw [Finset.mem_coe, Divisor.mem_support_poles_iff]
    by_contra hord
    push Not at hord
    have hle : P.absVal (z : F) ≤ 1 :=
      (P.absVal_le_one_iff (P.one_le_degree_of_isFunctionField hF) _).mpr
        (P.mem_integers_iff_ord_nonneg.mpr hord)
    exact hP (max_eq_right hle)
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hsupp]
  have hprod : ∏ P ∈ (Divisor.poles hF z).support, max (P.absVal (z : F)) 1 =
      ∏ P ∈ (Divisor.poles hF z).support,
        Real.exp (((Divisor.poles hF z).coeff P * P.degree : ℤ) : ℝ) := by
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hneg : P.ord (z : F) < 0 := (Divisor.mem_support_poles_iff hF).mp hP
    have hgt : 1 ≤ Real.exp (-(P.degree : ℝ) * (P.ord (z : F) : ℝ)) := by
      rw [Real.one_le_exp_iff]
      have hd : (0 : ℝ) ≤ (P.degree : ℝ) := Nat.cast_nonneg _
      have ho : (P.ord (z : F) : ℝ) ≤ 0 := by exact_mod_cast hneg.le
      nlinarith
    rw [P.absVal_of_ne_zero z.ne_zero, max_eq_left hgt, Divisor.coeff_poles,
      sup_eq_left.mpr (by omega)]
    push_cast
    ring_nf
  rw [hprod, ← Real.exp_sum, Divisor.degree_eq_sum_support, Int.cast_sum]
  rfl

/-- Multiplicative Weil height of `z : Fˣ` via the zero divisor: `H_{F/k}(z) = exp(deg((z)₀))`. -/
theorem mulHeight₁_eq_exp_degree_zeros (hF : IsFunctionField k F) (z : Fˣ) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ (z : F) = Real.exp (Divisor.degree (Divisor.zeros hF z)) := by
  intro _
  rw [Divisor.degree_zeros_eq_degree_poles hF z]
  exact hF.mulHeight₁_eq_exp_degree_poles z

/-- **Divisor-degree height formula (pole divisor)**: `h_{F/k}(z) = deg((z)_∞)` for `z : Fˣ`. -/
theorem logHeight₁_eq_degree_poles (hF : IsFunctionField k F) (z : Fˣ) :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ (z : F) = (Divisor.degree (Divisor.poles hF z) : ℝ) := by
  intro _
  have hmh := hF.mulHeight₁_eq_exp_degree_poles z
  dsimp only at hmh
  rw [Height.logHeight₁_eq_log_mulHeight₁, hmh, Real.log_exp]

/-- **Divisor-degree height formula (zero divisor)**: `h_{F/k}(z) = deg((z)₀)` for `z : Fˣ`. -/
theorem logHeight₁_eq_degree_zeros (hF : IsFunctionField k F) (z : Fˣ) :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ (z : F) = (Divisor.degree (Divisor.zeros hF z) : ℝ) := by
  intro _
  rw [Divisor.degree_zeros_eq_degree_poles hF z]
  exact hF.logHeight₁_eq_degree_poles z

/-- If `x : F` is transcendental over `k` (`¬ IsAlgebraic k x`), its logarithmic Weil height equals
the finite extension degree `[F : k(x)] = Module.finrank k⟮x⟯ F` (guarded by
`hF.finiteDimensional_adjoin hx`). -/
theorem logHeight₁_of_transcendental (hF : IsFunctionField k F) {x : F}
    (hx : ¬ IsAlgebraic k x) :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ x = (Module.finrank k⟮x⟯ F : ℝ) := by
  intro _
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ isAlgebraic_zero)
  have hdeg := hF.logHeight₁_eq_degree_poles (Units.mk0 x hx0)
  dsimp only at hdeg
  rw [Units.val_mk0] at hdeg
  rw [hdeg, Divisor.degree_poles hF (Units.mk0 x hx0) hx, Units.val_mk0, Int.cast_natCast]

/-- If `x : F` is transcendental over `k` (`¬ IsAlgebraic k x`), its multiplicative Weil height
equals `exp([F : k(x)])`. -/
theorem mulHeight₁_of_transcendental (hF : IsFunctionField k F) {x : F}
    (hx : ¬ IsAlgebraic k x) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ x = Real.exp (Module.finrank k⟮x⟯ F) := by
  intro _
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ isAlgebraic_zero)
  have hdeg := hF.mulHeight₁_eq_exp_degree_poles (Units.mk0 x hx0)
  dsimp only at hdeg
  rw [Units.val_mk0] at hdeg
  rw [hdeg, Divisor.degree_poles hF (Units.mk0 x hx0) hx, Units.val_mk0, Int.cast_natCast]

/-- Every element `x : F` algebraic over `k` has multiplicative Weil height `1`. -/
theorem mulHeight₁_eq_one_of_isAlgebraic (hF : IsFunctionField k F) {x : F}
    (hx : IsAlgebraic k x) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ x = 1 := by
  intro _
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Height.mulHeight₁_zero
  · have hm := hF.mulHeight₁_eq_exp_degree_poles (Units.mk0 x hx0)
    dsimp only at hm
    have hpoles : Divisor.poles hF (Units.mk0 x hx0) = 0 := by
      ext P
      simp [P.ord_eq_zero_of_isAlgebraic hx]
    rw [Units.val_mk0, hpoles, Divisor.degree_zero, Int.cast_zero, Real.exp_zero] at hm
    exact hm

/-- Every element `x : F` algebraic over `k` has logarithmic Weil height `0`. -/
theorem logHeight₁_eq_zero_of_isAlgebraic (hF : IsFunctionField k F) {x : F}
    (hx : IsAlgebraic k x) :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ x = 0 := by
  intro _
  have hm := hF.mulHeight₁_eq_one_of_isAlgebraic hx
  dsimp only at hm
  rw [Height.logHeight₁_eq_log_mulHeight₁, hm, Real.log_one]

/-- **Function-field Kronecker theorem (logarithmic form)**: `h_{F/k}(x) = 0 ↔ IsAlgebraic k x`. -/
theorem logHeight₁_eq_zero_iff_isAlgebraic (hF : IsFunctionField k F) {x : F} :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ x = 0 ↔ IsAlgebraic k x := by
  intro _
  refine ⟨fun h0 ↦ ?_, hF.logHeight₁_eq_zero_of_isAlgebraic⟩
  by_contra htr
  have hfin := hF.logHeight₁_of_transcendental htr
  dsimp only at hfin
  let _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin htr
  have hpos : 0 < Module.finrank k⟮x⟯ F := Module.finrank_pos
  rw [h0, eq_comm, Nat.cast_eq_zero] at hfin
  exact hpos.ne' hfin

/-- **Function-field Kronecker theorem (multiplicative)**: `H_{F/k}(x) = 1 ↔ IsAlgebraic k x`. -/
theorem mulHeight₁_eq_one_iff_isAlgebraic (hF : IsFunctionField k F) {x : F} :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ x = 1 ↔ IsAlgebraic k x := by
  intro _
  have hiff := hF.logHeight₁_eq_zero_iff_isAlgebraic (x := x)
  dsimp only at hiff
  rw [← hiff, Height.logHeight₁_eq_log_mulHeight₁]
  refine ⟨fun h1 ↦ by rw [h1, Real.log_one], fun h0 ↦ ?_⟩
  have h1 := Height.one_le_mulHeight₁ x
  by_contra hne
  exact (Real.log_pos (lt_of_le_of_ne h1 (Ne.symm hne))).ne' h0

/-- Every base-field constant `c : k` has logarithmic height `0` in `F / k`. -/
@[simp]
theorem logHeight₁_algebraMap (hF : IsFunctionField k F) (c : k) :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ (algebraMap k F c) = 0 :=
  hF.logHeight₁_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap c)

/-- Every base-field constant `c : k` has multiplicative height `1` in `F / k`. -/
@[simp]
theorem mulHeight₁_algebraMap (hF : IsFunctionField k F) (c : k) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ (algebraMap k F c) = 1 :=
  hF.mulHeight₁_eq_one_of_isAlgebraic (isAlgebraic_algebraMap c)

/-!
### Ultrametric Sum Law and Northcott Dichotomy
( (c))
-/

/-- **Ultrametric sum bound (multiplicative height)**: for nonempty `s`,
`H_{F/k}(∑ i ∈ s, x i) ≤ ∏ i ∈ s, H_{F/k}(x i)` with no archimedean `|s|^w` penalty. -/
theorem mulHeight₁_sum_le (hF : IsFunctionField k F) {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (x : ι → F) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ (∑ i ∈ s, x i) ≤ ∏ i ∈ s, Height.mulHeight₁ (x i) := by
  intro _
  have hw := hF.totalWeight_eq_zero
  dsimp only at hw
  simpa only [hw, pow_zero, one_mul] using Height.mulHeight₁_sum_le hs x

/-- **Ultrametric sum bound (logarithmic height)**:
`h_{F/k}(∑ i ∈ s, x i) ≤ ∑ i ∈ s, h_{F/k}(x i)` with zero additive constant. -/
theorem logHeight₁_sum_le (hF : IsFunctionField k F) {ι : Type*} (s : Finset ι) (x : ι → F) :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ (∑ i ∈ s, x i) ≤ ∑ i ∈ s, Height.logHeight₁ (x i) := by
  intro _
  have hw := hF.totalWeight_eq_zero
  dsimp only at hw
  simpa only [hw, Nat.cast_zero, zero_mul, zero_add] using Height.logHeight₁_sum_le s x

/-- Binary ultrametric inequality for multiplicative height:
`H_{F/k}(x + y) ≤ H_{F/k}(x) * H_{F/k}(y)`. -/
theorem mulHeight₁_add_le (hF : IsFunctionField k F) (x y : F) :
    let _ := hF.admissibleAbsValues
    Height.mulHeight₁ (x + y) ≤ Height.mulHeight₁ x * Height.mulHeight₁ y := by
  intro _
  have hw := hF.totalWeight_eq_zero
  dsimp only at hw
  simpa only [hw, pow_zero, one_mul] using Height.mulHeight₁_add_le x y

/-- Binary ultrametric inequality for logarithmic height:
`h_{F/k}(x + y) ≤ h_{F/k}(x) + h_{F/k}(y)`. -/
theorem logHeight₁_add_le (hF : IsFunctionField k F) (x y : F) :
    let _ := hF.admissibleAbsValues
    Height.logHeight₁ (x + y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  intro _
  have hw := hF.totalWeight_eq_zero
  dsimp only at hw
  simpa only [hw, Nat.cast_zero, zero_mul, zero_add] using Height.logHeight₁_add_le x y

/-- Over a finite constant field `k`, `Height.mulHeight₁` on `F / k` satisfies Northcott's
finiteness property. -/
theorem northcott_mulHeight₁_of_finite (hF : IsFunctionField k F) [Finite k] :
    let _ := hF.admissibleAbsValues
    Northcott (Height.mulHeight₁ (K := F)) := by
  intro _
  refine ⟨fun B ↦ ?_⟩
  rcases lt_or_ge B 1 with hB | hB
  · have hemp : {x : F | Height.mulHeight₁ x ≤ B} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hB.trans_le (Height.one_le_mulHeight₁ x)
    rw [hemp]
    exact Set.finite_empty
  · let d : ℕ := ⌊Real.log B⌋₊
    let S : Set (Divisor k F) := {D | 0 ≤ D ∧ Divisor.degree D ≤ (d : ℤ)}
    have hSfin : S.Finite := Divisor.finite_setOf_nonneg_degree_le hF d
    have hRRfin : ∀ D ∈ S, (riemannRochSpace D : Set F).Finite := by
      intro D _
      let _ := finiteDimensional_riemannRochSpace hF D
      have : Finite (riemannRochSpace D) := Module.finite_of_finite k
      exact Set.toFinite _
    refine ((hSfin.biUnion hRRfin).insert 0).subset fun x hx ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Set.mem_insert 0 _
    · refine Set.mem_insert_of_mem 0
        (Set.mem_biUnion (x := Divisor.poles hF (Units.mk0 x hx0)) ?_
          (mem_riemannRochSpace_poles hF (Units.mk0 x hx0)))
      refine ⟨Divisor.poles_nonneg hF (Units.mk0 x hx0), ?_⟩
      have hx' : Height.mulHeight₁ x ≤ B := hx
      have hm := hF.mulHeight₁_eq_exp_degree_poles (Units.mk0 x hx0)
      dsimp only at hm
      rw [Units.val_mk0] at hm
      rw [hm] at hx'
      have hlog : (Divisor.degree (Divisor.poles hF (Units.mk0 x hx0)) : ℝ) ≤ Real.log B := by
        rw [← Real.log_exp (Divisor.degree (Divisor.poles hF (Units.mk0 x hx0)) : ℝ)]
        exact Real.log_le_log (Real.exp_pos _) hx'
      have hnn : 0 ≤ Divisor.degree (Divisor.poles hF (Units.mk0 x hx0)) :=
        Divisor.degree_nonneg (Divisor.poles_nonneg hF _)
      lift Divisor.degree (Divisor.poles hF (Units.mk0 x hx0)) to ℕ using hnn with m hm'
      have hm_real : (m : ℝ) ≤ Real.log B := by exact_mod_cast hlog
      exact Nat.cast_le.mpr (Nat.le_floor hm_real)

/-- **Northcott dichotomy (multiplicative height)**: on `F / k`, `Height.mulHeight₁` satisfies
Northcott's finiteness property if and only if `k` is finite. -/
theorem northcott_mulHeight₁_iff_finite (hF : IsFunctionField k F) :
    let _ := hF.admissibleAbsValues
    Northcott (Height.mulHeight₁ (K := F)) ↔ Finite k := by
  intro _
  refine ⟨fun hN ↦ (Set.finite_range_iff (algebraMap k F).injective).mp
      ((hN.finite_le 1).subset ?_),
    fun _ ↦ hF.northcott_mulHeight₁_of_finite⟩
  rintro _ ⟨c, rfl⟩
  exact (hF.mulHeight₁_algebraMap c).le

/-- **Northcott dichotomy (logarithmic height)**: on `F / k`, `Height.logHeight₁` satisfies
Northcott's finiteness property if and only if `k` is finite. -/
theorem northcott_logHeight₁_iff_finite (hF : IsFunctionField k F) :
    let _ := hF.admissibleAbsValues
    Northcott (Height.logHeight₁ (K := F)) ↔ Finite k := by
  intro _
  refine ⟨fun hN ↦ (Set.finite_range_iff (algebraMap k F).injective).mp
      ((hN.finite_le 0).subset ?_),
    fun _ ↦ ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact (hF.logHeight₁_algebraMap c).le
  · have : Northcott (Height.mulHeight₁ (K := F)) := hF.northcott_mulHeight₁_of_finite
    infer_instance

end IsFunctionField

end TauCeti

/-! ### Explicit Degree Height Formulas on `RatFunc k` -/

namespace RatFunc

open TauCeti

section GeneralField

variable {k : Type*} [Field k]

/-- Canonical family of admissible absolute values on the univariate rational function field
`RatFunc k` over any field `k`, induced by `(TauCeti.IsFunctionField.ratFunc k)`. -/
instance instAdmissibleAbsValues : Height.AdmissibleAbsValues (RatFunc k) :=
  (IsFunctionField.ratFunc k).admissibleAbsValues

/-- `RatFunc k` has no archimedean absolute values in its canonical admissible family. -/
@[simp]
theorem archAbsVal_eq_zero : Height.AdmissibleAbsValues.archAbsVal (K := RatFunc k) = 0 := rfl

/-- The nonarchimedean absolute values in the canonical admissible family on `RatFunc k` are
precisely the normalized place absolute values `Place.absVal`. -/
@[simp]
theorem nonarchAbsVal_eq_range :
    Height.AdmissibleAbsValues.nonarchAbsVal (K := RatFunc k) =
      Set.range (Place.absVal : Place k (RatFunc k) → AbsoluteValue (RatFunc k) ℝ) := rfl

/-- The total archimedean weight of `RatFunc k` is `0`. -/
@[simp]
theorem totalWeight_eq_zero : Height.totalWeight (RatFunc k) = 0 :=
  (IsFunctionField.ratFunc k).totalWeight_eq_zero

/-- Over a finite field `k`, `Height.mulHeight₁` on `RatFunc k` satisfies Northcott's finiteness
property, automatically equipping `Height.logHeight₁` and `Projectivization.mulHeight`/`logHeight`
with `Northcott` instances. -/
instance instNorthcottMulHeight₁ [Finite k] : Northcott (Height.mulHeight₁ (K := RatFunc k)) :=
  (IsFunctionField.ratFunc k).northcott_mulHeight₁_of_finite

/-- Over a finite field `k`, `Height.logHeight₁` on `RatFunc k` satisfies Northcott's property. -/
instance instNorthcottLogHeight₁ [Finite k] : Northcott (Height.logHeight₁ (K := RatFunc k)) :=
  inferInstance

/-- Northcott's property holds for `Height.mulHeight₁` on `RatFunc k` iff `k` is finite. -/
theorem northcott_mulHeight₁_iff_finite :
    Northcott (Height.mulHeight₁ (K := RatFunc k)) ↔ Finite k :=
  (IsFunctionField.ratFunc k).northcott_mulHeight₁_iff_finite

/-- Northcott's property holds for `Height.logHeight₁` on `RatFunc k` iff `k` is finite. -/
theorem northcott_logHeight₁_iff_finite :
    Northcott (Height.logHeight₁ (K := RatFunc k)) ↔ Finite k :=
  (IsFunctionField.ratFunc k).northcott_logHeight₁_iff_finite

/-- **Explicit multiplicative height of a nonzero rational function**: for `f : RatFunc k` with
`hf : f ≠ 0` (so `f.num ≠ 0` and `f.denom ≠ 0`, guarding `Polynomial.natDegree`),
`H_{k(T)/k}(f) = exp(max(deg(f.num), deg(f.denom)))`. -/
theorem mulHeight₁_eq_exp_max_natDegree {f : RatFunc k} (hf : f ≠ 0) :
    Height.mulHeight₁ f = Real.exp (max f.num.natDegree f.denom.natDegree : ℕ) := by
  have h := (IsFunctionField.ratFunc k).mulHeight₁_eq_exp_degree_poles (Units.mk0 f hf)
  dsimp only at h
  rw [Units.val_mk0] at h
  rw [h, Divisor.degree_poles_eq_max_natDegree (Units.mk0 f hf), Units.val_mk0, Int.cast_natCast]

/-- **Explicit logarithmic height of a nonzero rational function**: for `f : RatFunc k` with
`hf : f ≠ 0` (so `f.num ≠ 0` and `f.denom ≠ 0`, guarding `Polynomial.natDegree`),
`h_{k(T)/k}(f) = max(deg(f.num), deg(f.denom))`. -/
theorem logHeight₁_eq_max_natDegree {f : RatFunc k} (hf : f ≠ 0) :
    Height.logHeight₁ f = (max f.num.natDegree f.denom.natDegree : ℕ) := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_exp_max_natDegree hf, Real.log_exp]

/-- For every polynomial `p : k[X]` (including `p = 0`, where both sides vanish),
`h_{k(T)/k}(p) = p.natDegree`. -/
@[simp]
theorem logHeight₁_algebraMap_polynomial (p : k[X]) :
    Height.logHeight₁ (algebraMap k[X] (RatFunc k) p) = (p.natDegree : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [logHeight₁_eq_max_natDegree (RatFunc.algebraMap_ne_zero hp), RatFunc.num_algebraMap,
      RatFunc.denom_algebraMap, Polynomial.natDegree_one, Nat.max_zero]

/-- For every polynomial `p : k[X]` (including `p = 0`, where `H(0) = 1 = exp 0`),
`H_{k(T)/k}(p) = exp(p.natDegree)`. -/
@[simp]
theorem mulHeight₁_algebraMap_polynomial (p : k[X]) :
    Height.mulHeight₁ (algebraMap k[X] (RatFunc k) p) = Real.exp p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [mulHeight₁_eq_exp_max_natDegree (RatFunc.algebraMap_ne_zero hp), RatFunc.num_algebraMap,
      RatFunc.denom_algebraMap, Polynomial.natDegree_one, Nat.max_zero]

/-- The indeterminate `X : RatFunc k` has logarithmic height `1`. -/
@[simp]
theorem logHeight₁_X : Height.logHeight₁ (RatFunc.X : RatFunc k) = 1 := by
  rw [← RatFunc.algebraMap_X, logHeight₁_algebraMap_polynomial, Polynomial.natDegree_X,
    Nat.cast_one]

/-- The indeterminate `X : RatFunc k` has multiplicative height `exp 1`. -/
@[simp]
theorem mulHeight₁_X : Height.mulHeight₁ (RatFunc.X : RatFunc k) = Real.exp 1 := by
  rw [← RatFunc.algebraMap_X, mulHeight₁_algebraMap_polynomial, Polynomial.natDegree_X,
    Nat.cast_one]

/-- Every constant rational function `RatFunc.C c` has logarithmic height `0`. -/
@[simp]
theorem logHeight₁_C (c : k) : Height.logHeight₁ (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_eq_C]
  exact (IsFunctionField.ratFunc k).logHeight₁_algebraMap c

/-- Every constant rational function `RatFunc.C c` has multiplicative height `1`. -/
@[simp]
theorem mulHeight₁_C (c : k) : Height.mulHeight₁ (RatFunc.C c) = 1 := by
  rw [← RatFunc.algebraMap_eq_C]
  exact (IsFunctionField.ratFunc k).mulHeight₁_algebraMap c

/-- On `RatFunc k`, `h_{k(T)/k}(f) = 0` holds if and only if `f ∈ Set.range RatFunc.C`. -/
theorem logHeight₁_eq_zero_iff_mem_range_C {f : RatFunc k} :
    Height.logHeight₁ f = 0 ↔ f ∈ Set.range (RatFunc.C : k → RatFunc k) := by
  have hiff := (IsFunctionField.ratFunc k).logHeight₁_eq_zero_iff_isAlgebraic (x := f)
  dsimp only at hiff
  rw [hiff, ← mem_algebraicClosure_iff, algebraicClosure_ratFunc, IntermediateField.mem_bot,
    RatFunc.algebraMap_eq_C]

/-- On `RatFunc k`, `H_{k(T)/k}(f) = 1` holds if and only if `f ∈ Set.range RatFunc.C`. -/
theorem mulHeight₁_eq_one_iff_mem_range_C {f : RatFunc k} :
    Height.mulHeight₁ f = 1 ↔ f ∈ Set.range (RatFunc.C : k → RatFunc k) := by
  have hiff := (IsFunctionField.ratFunc k).mulHeight₁_eq_one_iff_isAlgebraic (x := f)
  dsimp only at hiff
  rw [hiff, ← mem_algebraicClosure_iff, algebraicClosure_ratFunc, IntermediateField.mem_bot,
    RatFunc.algebraMap_eq_C]

/-!
### Coprime Polynomial Tuples and Projective Heights
( (b))
-/

/-- A nonzero family `p : ι → k[X]` has no common irreducible factor in `k[X]` if and only if
`Ideal.span (Set.range p) = ⊤` (equivalently `gcd_i p_i = 1` in `k[X]`). -/
theorem forall_irreducible_exists_not_dvd_iff_span_eq_top {ι : Type*} {p : ι → k[X]}
    (hp : p ≠ 0) :
    (∀ q : k[X], Irreducible q → ∃ i, ¬ q ∣ p i) ↔ Ideal.span (Set.range p) = ⊤ := by
  constructor
  · intro hcop
    by_contra hne
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range p)) hne
    obtain ⟨q, hq_eq⟩ : ∃ q : k[X], m = Ideal.span {q} := Submodule.IsPrincipal.principal m
    obtain ⟨i₁, hi₁⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
    have hq0 : q ≠ 0 := by
      rintro rfl
      have hmem : p i₁ ∈ m := hm_le (Ideal.subset_span ⟨i₁, rfl⟩)
      rw [hq_eq, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hmem
      exact hi₁ hmem
    have hpr : Ideal.IsPrime (Ideal.span {q}) := hq_eq ▸ hm_max.isPrime
    have hq_irr : Irreducible q := ((Ideal.span_singleton_prime hq0).mp hpr).irreducible
    obtain ⟨i₀, hi₀⟩ := hcop q hq_irr
    have hmem : p i₀ ∈ m := hm_le (Ideal.subset_span ⟨i₀, rfl⟩)
    rw [hq_eq, Ideal.mem_span_singleton] at hmem
    exact hi₀ hmem
  · intro htop q hq
    by_contra! hall
    have hle : Ideal.span (Set.range p) ≤ Ideal.span {q} := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hall i)
    rw [htop, top_le_iff, Ideal.span_singleton_eq_top] at hle
    exact hq.not_isUnit hle

/-- **Explicit multiplicative height of a coprime polynomial tuple**: for finite `ι` and nonzero
`p : ι → k[X]` with no common irreducible factor in `k[X]` (where zero coordinates satisfy
`natDegree 0 = 0 ≤ natDegree (p i₁)` for `p i₁ ≠ 0`), `H_{k(T)/k}(p) = exp(⨆ i, deg_nat(p_i))`. -/
theorem mulHeight_tuple_algebraMap_eq_exp_iSup_natDegree {ι : Type*} [Finite ι] {p : ι → k[X]}
    (hp : p ≠ 0) (hcop : ∀ q : k[X], Irreducible q → ∃ i, ¬ q ∣ p i) :
    Height.mulHeight (fun i ↦ algebraMap k[X] (RatFunc k) (p i)) =
      Real.exp (⨆ i, ((p i).natDegree : ℝ)) := by
  obtain ⟨i₁, hi₁⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
  have : Nonempty ι := ⟨i₁⟩
  have hp' : (fun i ↦ algebraMap k[X] (RatFunc k) (p i)) ≠ 0 :=
    Function.ne_iff.mpr ⟨i₁, RatFunc.algebraMap_ne_zero hi₁⟩
  have hmh := (IsFunctionField.ratFunc k).mulHeight_eq_finprod hp'
  dsimp only at hmh
  rw [hmh]
  refine (finprod_eq_single (fun P : Place k (RatFunc k) ↦
    ⨆ i, P.absVal (algebraMap k[X] (RatFunc k) (p i))) (Place.infty k) ?_).trans ?_
  · intro P hP
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl hP
    · obtain ⟨i₀, hi₀⟩ := hcop q hq
      have hpi₀ : p i₀ ≠ 0 := fun h0 ↦ hi₀ (h0 ▸ dvd_zero q)
      have hdeg_pos := (Place.adicOfIrreducible hq).one_le_degree_of_isFunctionField
        (IsFunctionField.ratFunc k)
      refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le i₀ ?_)
      · rw [Place.absVal_le_one_iff _ hdeg_pos, Place.mem_integers_iff_ord_nonneg,
          Place.ord_adicOfIrreducible_algebraMap hq]
        exact Nat.cast_nonneg _
      · have hord0 : (Place.adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) (p i₀)) = 0 := by
          rw [Place.ord_adicOfIrreducible_algebraMap hq, Nat.cast_eq_zero]
          exact multiplicity_eq_zero_of_not_dvd hi₀
        exact (((Place.adicOfIrreducible hq).absVal_eq_one_iff hdeg_pos
          (RatFunc.algebraMap_ne_zero hpi₀)).mpr hord0).ge
  · refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · rcases eq_or_ne (p i) 0 with h0 | h0
      · rw [h0, map_zero, map_zero]
        exact Real.exp_nonneg _
      · rw [Place.absVal_of_ne_zero _ (RatFunc.algebraMap_ne_zero h0), Place.degree_infty,
          Place.ord_infty, RatFunc.intDegree_polynomial]
        simp only [Nat.cast_one, neg_one_mul, Int.cast_neg, Int.cast_natCast, neg_neg,
          Real.exp_le_exp]
        exact Finite.le_ciSup (fun j ↦ ((p j).natDegree : ℝ)) i
    · obtain ⟨i_max, hi_max⟩ := Finite.exists_max (fun j : ι ↦ (p j).natDegree)
      have hsup_eq : (⨆ i, ((p i).natDegree : ℝ)) = ((p i_max).natDegree : ℝ) :=
        le_antisymm (ciSup_le fun j ↦ Nat.cast_le.mpr (hi_max j))
          (Finite.le_ciSup (fun j ↦ ((p j).natDegree : ℝ)) i_max)
      rw [hsup_eq]
      rcases eq_or_ne (p i_max) 0 with h0 | h0
      · have hdeg0 : (p i_max).natDegree = 0 := by simp [h0]
        have hdeg1 : (p i₁).natDegree = 0 := Nat.le_zero.mp (hdeg0 ▸ hi_max i₁)
        rw [hdeg0, Nat.cast_zero, Real.exp_zero]
        refine Finite.le_ciSup_of_le i₁ ?_
        rw [Place.absVal_of_ne_zero _ (RatFunc.algebraMap_ne_zero hi₁), Place.degree_infty,
          Place.ord_infty, RatFunc.intDegree_polynomial, hdeg1]
        simp
      · refine Finite.le_ciSup_of_le i_max ?_
        rw [Place.absVal_of_ne_zero _ (RatFunc.algebraMap_ne_zero h0), Place.degree_infty,
          Place.ord_infty, RatFunc.intDegree_polynomial]
        simp

/-- **Explicit logarithmic height of a coprime polynomial tuple**: for finite `ι` and nonzero
`p : ι → k[X]` with no common irreducible factor in `k[X]`, `h_{k(T)/k}(p) = ⨆ i, deg_nat(p_i)`. -/
theorem logHeight_tuple_algebraMap_eq_iSup_natDegree {ι : Type*} [Finite ι] {p : ι → k[X]}
    (hp : p ≠ 0) (hcop : ∀ q : k[X], Irreducible q → ∃ i, ¬ q ∣ p i) :
    Height.logHeight (fun i ↦ algebraMap k[X] (RatFunc k) (p i)) =
      ⨆ i, ((p i).natDegree : ℝ) := by
  rw [Height.logHeight_eq_log_mulHeight, mulHeight_tuple_algebraMap_eq_exp_iSup_natDegree hp hcop,
    Real.log_exp]

/-- Unit-ideal (`gcd_i p_i = 1`) form of `mulHeight_tuple_algebraMap_eq_exp_iSup_natDegree`. -/
theorem mulHeight_tuple_algebraMap_eq_of_span_eq_top {ι : Type*} [Finite ι] {p : ι → k[X]}
    (htop : Ideal.span (Set.range p) = ⊤) :
    Height.mulHeight (fun i ↦ algebraMap k[X] (RatFunc k) (p i)) =
      Real.exp (⨆ i, ((p i).natDegree : ℝ)) := by
  have hp : p ≠ 0 := by
    rintro rfl
    have hempty : Set.range (0 : ι → k[X]) ⊆ ({0} : Set k[X]) := by rintro _ ⟨_, rfl⟩; rfl
    have hbot : Ideal.span (Set.range (0 : ι → k[X])) ≤ ⊥ := by
      simpa only [Ideal.span_singleton_zero] using Ideal.span_mono hempty
    rw [htop, top_le_iff] at hbot
    exact top_ne_bot hbot.symm
  exact mulHeight_tuple_algebraMap_eq_exp_iSup_natDegree hp
    ((forall_irreducible_exists_not_dvd_iff_span_eq_top hp).mpr htop)

/-- Unit-ideal (`gcd_i p_i = 1`) form of `logHeight_tuple_algebraMap_eq_iSup_natDegree`. -/
theorem logHeight_tuple_algebraMap_eq_of_span_eq_top {ι : Type*} [Finite ι] {p : ι → k[X]}
    (htop : Ideal.span (Set.range p) = ⊤) :
    Height.logHeight (fun i ↦ algebraMap k[X] (RatFunc k) (p i)) =
      ⨆ i, ((p i).natDegree : ℝ) := by
  rw [Height.logHeight_eq_log_mulHeight, mulHeight_tuple_algebraMap_eq_of_span_eq_top htop,
    Real.log_exp]

/-- Projective multiplicative height of `[p_i]_{i ∈ ι} ∈ ℙ(k(T)^ι)` for a nonzero coprime
polynomial tuple `p : ι → k[X]`. -/
theorem projectivization_mulHeight_algebraMap_eq_exp_iSup_natDegree {ι : Type*} [Finite ι]
    {p : ι → k[X]} (hp : p ≠ 0) (hcop : ∀ q : k[X], Irreducible q → ∃ i, ¬ q ∣ p i) :
    Projectivization.mulHeight
        (Projectivization.mk (RatFunc k) (fun i ↦ algebraMap k[X] (RatFunc k) (p i))
          (by
            obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hp
            exact Function.ne_iff.mpr ⟨i₁, RatFunc.algebraMap_ne_zero hi₁⟩)) =
      Real.exp (⨆ i, ((p i).natDegree : ℝ)) := by
  rw [Projectivization.mulHeight_mk, mulHeight_tuple_algebraMap_eq_exp_iSup_natDegree hp hcop]

/-- Projective logarithmic height of `[p_i]_{i ∈ ι} ∈ ℙ(k(T)^ι)` for a nonzero coprime polynomial
tuple `p : ι → k[X]`. -/
theorem projectivization_logHeight_algebraMap_eq_iSup_natDegree {ι : Type*} [Finite ι]
    {p : ι → k[X]} (hp : p ≠ 0) (hcop : ∀ q : k[X], Irreducible q → ∃ i, ¬ q ∣ p i) :
    Projectivization.logHeight
        (Projectivization.mk (RatFunc k) (fun i ↦ algebraMap k[X] (RatFunc k) (p i))
          (by
            obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hp
            exact Function.ne_iff.mpr ⟨i₁, RatFunc.algebraMap_ne_zero hi₁⟩)) =
      ⨆ i, ((p i).natDegree : ℝ) := by
  rw [Projectivization.logHeight_mk, logHeight_tuple_algebraMap_eq_iSup_natDegree hp hcop]

end GeneralField

/-! ### Domain-Authentic Non-Vacuity and Dichotomy Witnesses -/

section Witnesses

/-- Positive Northcott witness on `RatFunc (ZMod 2)` and `ℙ¹(RatFunc (ZMod 2))` with `h(X) = 1`. -/
theorem northcott_ratFunc_zmod_two :
    Northcott (Height.mulHeight₁ (K := RatFunc (ZMod 2))) ∧
      Northcott (Projectivization.mulHeight (K := RatFunc (ZMod 2)) (ι := Fin 2)) ∧
      Height.logHeight₁ (RatFunc.X : RatFunc (ZMod 2)) = 1 :=
  ⟨inferInstance, inferInstance, logHeight₁_X⟩

/-- Negative Northcott witness on `RatFunc ℚ` (infinite constant field `ℚ`) with `h(X) = 1`. -/
theorem not_northcott_ratFunc_rat :
    ¬ Northcott (Height.mulHeight₁ (K := RatFunc ℚ)) ∧
      ¬ Northcott (Height.logHeight₁ (K := RatFunc ℚ)) ∧
      Height.logHeight₁ (RatFunc.X : RatFunc ℚ) = 1 :=
  ⟨fun h ↦ Infinite.not_finite (α := ℚ) (northcott_mulHeight₁_iff_finite.mp h),
    fun h ↦ Infinite.not_finite (α := ℚ) (northcott_logHeight₁_iff_finite.mp h),
    logHeight₁_X⟩

end Witnesses

end RatFunc
