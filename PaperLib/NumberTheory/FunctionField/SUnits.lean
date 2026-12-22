/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldSupport
public import TauCeti.FieldTheory.FunctionField.AffineModel.SInteger

import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Dirichlet's `S`-Unit Theorem and Fundamental Units for Global Function Fields

This module develops the structure theory of `S`-unit groups
`TauCeti.FunctionField.ffSUnitSubgroup S` for global function fields `F / k` over finite fields,
together with its bridge to Dedekind affine models and its explicit `t = 1` (imaginary) and
`t = 2` (real, fundamental unit and regulator) specializations.

## Main declarations

1. **Valuation maps, constant embeddings, and kernel / torsion identification**:
   `algebraicClosureUnitsToSUnit`, `constUnitsToSUnit`, `sUnitOrdLinearMap`, `sUnitOrdHom`,
   `kerSUnitOrdHomEquivAlgebraicClosureUnits`, `kerSUnitOrdHomEquivUnits`,
   `torsion_le_ker_sUnitOrdHom`, `ker_sUnitOrdHom_eq_torsion`,
   `torsionSUnitEquivAlgebraicClosureUnits`, `torsionSUnitEquivUnits`.
2. **Dirichlet's `S`-unit theorem and affine-model bridges**:
   `finrank_range_sUnitOrdLinearMap`, `dirichletSUnitTheorem`,
   `dirichletSUnitTheorem_of_isIntegrallyClosedIn`, `fg_ffSUnitSubgroup`,
   `finrank_additive_ffSUnitSubgroup`, `holomorphyRingUnitsEquivFFSUnitSubgroup`,
   `unitsEquivFFSUnitSubgroup`, `dirichletUnitTheorem_of_affineModel`,
   `dirichletUnitTheorem_of_affineModel_of_isIntegrallyClosedIn`.
3. **Unique infinite place (`t = 1`, imaginary case)**:
   `mem_ffSUnitSubgroup_singleton_iff_mem_algebraicClosure`, `mem_ffSUnitSubgroup_singleton_iff`,
   `ffSUnitSubgroup_singleton_eq_range`, `ffSUnitSubgroupSingletonEquivUnits`,
   `unitsEquivConstUnitsOfUniqueInfinitePlace`.
4. **Two equal-degree places (`t = 2`, real quadratic case, regulator, and fundamental unit)**:
   `twoPlaceRegulator`, `twoPlaceRegulator_pos`, `twoPlaceRegulator_dvd_classNumber`,
   `twoPlaceRegulator_dvd_ord_of_mem_ffSUnitSubgroup_pair`, `fundamentalSUnitMulEquiv`,
   `exists_fundamental_sUnit_of_degree_eq`, `exists_fundamental_sUnit_two_places`.
5. **Non-vacuity concrete witnesses**:
   `twoPlaceRegulator_ratFunc_zmod3_infty_X`, `ratFunc_zmod3_X_fundamental_sUnit`,
   `ratFunc_zmod3_poly_units_equiv` (all in namespace `PaperLib.FunctionField`).

## Source correspondence

* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Proposition 14.2.
-/

public section

noncomputable section

open Polynomial TauCeti.AlgebraicGeometry IsDedekindDomain
open scoped BigOperators IntermediateField

namespace PaperLib.FunctionField

open TauCeti TauCeti.FunctionField

/-! ### 1. Valuation maps, constant embeddings, and kernel / torsion subgroup -/

section ValuationAndTorsion

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Canonical embedding of the units of the full constant field `algebraicClosure k F`
into the `S`-unit subgroup `ffSUnitSubgroup S`. -/
@[expose]
def algebraicClosureUnitsToSUnit (S : Finset (Place k F)) :
    (algebraicClosure k F)ˣ →* ffSUnitSubgroup S where
  toFun c :=
    ⟨Units.map (algebraicClosure k F).val.toMonoidHom c, fun P _ ↦
      P.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.mp c.val.property)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp]
theorem coe_algebraicClosureUnitsToSUnit (S : Finset (Place k F)) (c : (algebraicClosure k F)ˣ) :
    (algebraicClosureUnitsToSUnit S c : Fˣ) =
      Units.map (algebraicClosure k F).val.toMonoidHom c := rfl

/-- Canonical embedding of base-field units `kˣ` into `ffSUnitSubgroup S`. -/
@[expose]
def constUnitsToSUnit (S : Finset (Place k F)) : kˣ →* ffSUnitSubgroup S where
  toFun c :=
    ⟨Units.map (algebraMap k F).toMonoidHom c, fun P _ ↦
      P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (c : k))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp]
theorem coe_constUnitsToSUnit (S : Finset (Place k F)) (c : kˣ) :
    (constUnitsToSUnit S c : Fˣ) = Units.map (algebraMap k F).toMonoidHom c := rfl

/-- The embedding `constUnitsToSUnit S : kˣ →* ffSUnitSubgroup S` is injective. -/
theorem constUnitsToSUnit_injective (S : Finset (Place k F)) :
    Function.Injective (constUnitsToSUnit S) := fun c₁ c₂ h ↦
  Units.ext <| (algebraMap k F).injective <| by
    simpa using congrArg (fun x : ffSUnitSubgroup S ↦ (x.val : F)) h

/-- Additive `ℤ`-linear valuation map `Additive (ffSUnitSubgroup S) →ₗ[ℤ] (S → ℤ)` sending an
`S`-unit `u` to the tuple `(P ↦ ord_P(u))` on `S`. -/
@[expose]
def sUnitOrdLinearMap (S : Finset (Place k F)) :
    Additive (ffSUnitSubgroup S) →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a P ↦ P.val.ord ((Additive.toMul a).val : F)
      map_zero' := funext fun P ↦ P.val.ord_one
      map_add' := fun a b ↦ funext fun P ↦ by
        change P.val.ord (((Additive.toMul a).val : F) * ((Additive.toMul b).val : F)) = _
        exact P.val.ord_mul (Additive.toMul a).val.ne_zero (Additive.toMul b).val.ne_zero }

@[simp]
theorem sUnitOrdLinearMap_apply (S : Finset (Place k F)) (a : Additive (ffSUnitSubgroup S))
    (P : S) :
    sUnitOrdLinearMap S a P = P.val.ord ((Additive.toMul a).val : F) := rfl

/-- Multiplicative valuation homomorphism `ffSUnitSubgroup S →* Multiplicative (S → ℤ)` sending an
`S`-unit `u` to `(P ↦ ord_P(u))`. -/
@[expose]
def sUnitOrdHom (S : Finset (Place k F)) :
    ffSUnitSubgroup S →* Multiplicative (S → ℤ) where
  toFun u := Multiplicative.ofAdd fun P : S ↦ P.val.ord ((u : Fˣ) : F)
  map_one' := Multiplicative.toAdd.injective <| funext fun P ↦ P.val.ord_one
  map_mul' u v := Multiplicative.toAdd.injective <| funext fun P ↦
    P.val.ord_mul u.val.ne_zero v.val.ne_zero

@[simp]
theorem sUnitOrdHom_apply (S : Finset (Place k F)) (u : ffSUnitSubgroup S) (P : S) :
    Multiplicative.toAdd (sUnitOrdHom S u) P = P.val.ord ((u : Fˣ) : F) := rfl

theorem mem_ker_sUnitOrdLinearMap_iff {S : Finset (Place k F)}
    {a : Additive (ffSUnitSubgroup S)} :
    a ∈ LinearMap.ker (sUnitOrdLinearMap S) ↔
      ∀ P : Place k F, P.ord ((Additive.toMul a).val : F) = 0 := by
  refine ⟨fun ha P ↦ ?_, fun h ↦ funext fun P ↦ h P.val⟩
  by_cases hPS : P ∈ S
  · exact congrFun ha ⟨P, hPS⟩
  · exact (Additive.toMul a).property P hPS

theorem mem_ker_sUnitOrdHom_iff {S : Finset (Place k F)} {u : ffSUnitSubgroup S} :
    u ∈ (sUnitOrdHom S).ker ↔ ∀ P : Place k F, P.ord ((u : Fˣ) : F) = 0 := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun hu P ↦ ?_, fun h ↦ Multiplicative.toAdd.injective <| funext fun P ↦ h P.val⟩
  by_cases hPS : P ∈ S
  · exact congrFun (congrArg Multiplicative.toAdd hu) ⟨P, hPS⟩
  · exact u.property P hPS

theorem mem_ker_sUnitOrdHom_iff_mem_algebraicClosure (hF : IsFunctionField k F)
    {S : Finset (Place k F)} {u : ffSUnitSubgroup S} :
    u ∈ (sUnitOrdHom S).ker ↔ ((u : Fˣ) : F) ∈ algebraicClosure k F := by
  rw [mem_ker_sUnitOrdHom_iff, ← Divisor.principal_eq_zero_iff_mem_algebraicClosure hF]
  refine ⟨fun h ↦ WeilDivisor.ext fun P ↦ by
      rw [Divisor.coeff_principal, WeilDivisor.coeff_zero, h],
    fun h P ↦ by
      simpa [Divisor.coeff_principal] using congrArg (fun D : Divisor k F ↦ D.coeff P) h⟩

theorem mem_ker_sUnitOrdHom_iff_exists_algebraMap (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {S : Finset (Place k F)} {u : ffSUnitSubgroup S} :
    u ∈ (sUnitOrdHom S).ker ↔ ∃ c : kˣ, Units.map (algebraMap k F).toMonoidHom c = (u : Fˣ) := by
  rw [mem_ker_sUnitOrdHom_iff_mem_algebraicClosure hF,
    ← Divisor.principal_eq_zero_iff_mem_algebraicClosure hF,
    Divisor.principal_eq_zero_iff hF hex]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨c, congrArg Units.val hc⟩⟩
  have hc0 : c ≠ 0 := fun h0 ↦ u.val.ne_zero (by simpa [h0] using hc.symm)
  exact ⟨Units.mk0 c hc0, Units.ext hc⟩

/-- Canonical multiplicative isomorphism identifying `(sUnitOrdHom S).ker` with the units of the
full constant field `(algebraicClosure k F)ˣ`. -/
@[expose]
def kerSUnitOrdHomEquivAlgebraicClosureUnits (hF : IsFunctionField k F)
    (S : Finset (Place k F)) :
    (sUnitOrdHom S).ker ≃* (algebraicClosure k F)ˣ where
  toFun u :=
    Units.mk0
      ⟨((u.val : Fˣ) : F), (mem_ker_sUnitOrdHom_iff_mem_algebraicClosure hF).mp u.property⟩
      (fun h ↦ u.val.val.ne_zero (congrArg Subtype.val h))
  invFun c :=
    ⟨algebraicClosureUnitsToSUnit S c,
      (mem_ker_sUnitOrdHom_iff_mem_algebraicClosure hF).mpr c.val.property⟩
  left_inv _ := Subtype.ext (Subtype.ext (Units.ext rfl))
  right_inv _ := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

@[simp]
theorem coe_kerSUnitOrdHomEquivAlgebraicClosureUnits (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (u : (sUnitOrdHom S).ker) :
    ((kerSUnitOrdHomEquivAlgebraicClosureUnits hF S u : algebraicClosure k F) : F) =
      ((u.val : Fˣ) : F) := rfl

@[simp]
theorem coe_kerSUnitOrdHomEquivAlgebraicClosureUnits_symm (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (c : (algebraicClosure k F)ˣ) :
    (((kerSUnitOrdHomEquivAlgebraicClosureUnits hF S).symm c : ffSUnitSubgroup S) : Fˣ) =
      Units.map (algebraicClosure k F).val.toMonoidHom c := rfl

/-- When the constant field `k` is exact (`IsIntegrallyClosedIn k F`), the units of
`algebraicClosure k F` are canonically isomorphic to `kˣ`. -/
@[expose]
def algebraicClosureUnitsEquivUnits (hex : IsIntegrallyClosedIn k F) :
    (algebraicClosure k F)ˣ ≃* kˣ :=
  Units.mapEquiv
    (((IntermediateField.equivOfEq
        (algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hex)).trans
      (IntermediateField.botEquiv k F)).toRingEquiv.toMulEquiv)

@[simp]
theorem algebraMap_algebraicClosureUnitsEquivUnits (hex : IsIntegrallyClosedIn k F)
    (c : (algebraicClosure k F)ˣ) :
    algebraMap k F (algebraicClosureUnitsEquivUnits hex c : k) =
      ((c : algebraicClosure k F) : F) := by
  let x : (⊥ : IntermediateField k F) :=
    IntermediateField.equivOfEq (algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hex) c.val
  have hx := (IntermediateField.botEquiv k F).symm_apply_apply x
  rw [IntermediateField.botEquiv_symm] at hx
  exact congrArg Subtype.val hx

@[simp]
theorem coe_algebraicClosureUnitsEquivUnits_symm (hex : IsIntegrallyClosedIn k F) (c : kˣ) :
    (((algebraicClosureUnitsEquivUnits hex).symm c : algebraicClosure k F) : F) =
      algebraMap k F (c : k) := by
  have h := algebraMap_algebraicClosureUnitsEquivUnits hex
    ((algebraicClosureUnitsEquivUnits hex).symm c)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- Canonical multiplicative isomorphism identifying `(sUnitOrdHom S).ker` with `kˣ` when the
constant field `k` is exact in `F`. -/
@[expose]
def kerSUnitOrdHomEquivUnits (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) :
    (sUnitOrdHom S).ker ≃* kˣ :=
  (kerSUnitOrdHomEquivAlgebraicClosureUnits hF S).trans (algebraicClosureUnitsEquivUnits hex)

@[simp]
theorem algebraMap_kerSUnitOrdHomEquivUnits (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (S : Finset (Place k F)) (u : (sUnitOrdHom S).ker) :
    algebraMap k F (kerSUnitOrdHomEquivUnits hF hex S u : k) = ((u.val : Fˣ) : F) := by
  simp [kerSUnitOrdHomEquivUnits]

@[simp]
theorem coe_kerSUnitOrdHomEquivUnits_symm (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (S : Finset (Place k F)) (c : kˣ) :
    (((kerSUnitOrdHomEquivUnits hF hex S).symm c : ffSUnitSubgroup S) : Fˣ) =
      Units.map (algebraMap k F).toMonoidHom c :=
  Units.ext (coe_algebraicClosureUnitsEquivUnits_symm hex c)

/-- Every torsion `S`-unit has valuation `0` at every place in `S` (without assuming `k` finite). -/
theorem torsion_le_ker_sUnitOrdHom (S : Finset (Place k F)) :
    CommGroup.torsion (ffSUnitSubgroup S) ≤ (sUnitOrdHom S).ker := by
  intro u hu
  obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  rw [mem_ker_sUnitOrdHom_iff]
  intro P
  have hpow : ((u : Fˣ) : F) ^ n = 1 := by
    simpa using congrArg (fun x : ffSUnitSubgroup S ↦ (x.val : F)) hn_pow
  have hord := congrArg P.ord hpow
  rw [P.ord_pow, P.ord_one] at hord
  exact (mul_eq_zero.mp hord).resolve_left (Int.natCast_ne_zero.mpr hn_pos.ne')

/-- Over a finite constant field, the kernel of `sUnitOrdHom S` is finite. -/
theorem finite_ker_sUnitOrdHom [Finite k] (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    Finite (sUnitOrdHom S).ker := by
  have _ : FiniteDimensional k (algebraicClosure k F) := hF.finiteDimensional_algebraicClosure
  have _ : Finite (algebraicClosure k F) := Module.finite_of_finite k
  exact Finite.of_equiv (algebraicClosure k F)ˣ
    (kerSUnitOrdHomEquivAlgebraicClosureUnits hF S).symm.toEquiv

/-- Over a finite constant field, the kernel of `sUnitOrdLinearMap S` is finite. -/
theorem finite_ker_sUnitOrdLinearMap [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) :
    Finite (LinearMap.ker (sUnitOrdLinearMap S)) := by
  have _ : Finite (sUnitOrdHom S).ker := finite_ker_sUnitOrdHom hF S
  refine Finite.of_injective
    (fun x : LinearMap.ker (sUnitOrdLinearMap S) ↦
      (⟨Additive.toMul x.val,
        mem_ker_sUnitOrdHom_iff.mpr (mem_ker_sUnitOrdLinearMap_iff.mp x.property)⟩ :
        (sUnitOrdHom S).ker))
    fun x y hxy ↦ Subtype.ext (Additive.toMul.injective (congrArg Subtype.val hxy))

/-- Over a finite constant field, the kernel of `sUnitOrdHom S` coincides with the torsion subgroup
of `ffSUnitSubgroup S`. -/
theorem ker_sUnitOrdHom_eq_torsion [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) :
    (sUnitOrdHom S).ker = CommGroup.torsion (ffSUnitSubgroup S) := by
  refine le_antisymm ?_ (torsion_le_ker_sUnitOrdHom S)
  have _ : Finite (sUnitOrdHom S).ker := finite_ker_sUnitOrdHom hF S
  intro u hu
  obtain ⟨n, hn_pos, hn_pow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨u, hu⟩ : (sUnitOrdHom S).ker))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, congrArg Subtype.val hn_pow⟩

/-- Over a finite constant field, the torsion subgroup of `ffSUnitSubgroup S` is canonically
isomorphic to `(algebraicClosure k F)ˣ`. -/
@[expose]
def torsionSUnitEquivAlgebraicClosureUnits [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) :
    CommGroup.torsion (ffSUnitSubgroup S) ≃* (algebraicClosure k F)ˣ :=
  (MulEquiv.subgroupCongr (ker_sUnitOrdHom_eq_torsion hF S).symm).trans
    (kerSUnitOrdHomEquivAlgebraicClosureUnits hF S)

@[simp]
theorem coe_torsionSUnitEquivAlgebraicClosureUnits [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (u : CommGroup.torsion (ffSUnitSubgroup S)) :
    ((torsionSUnitEquivAlgebraicClosureUnits hF S u : algebraicClosure k F) : F) =
      ((u.val : Fˣ) : F) := rfl

@[simp]
theorem coe_torsionSUnitEquivAlgebraicClosureUnits_symm [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (c : (algebraicClosure k F)ˣ) :
    (((torsionSUnitEquivAlgebraicClosureUnits hF S).symm c : ffSUnitSubgroup S) : Fˣ) =
      Units.map (algebraicClosure k F).val.toMonoidHom c := rfl

/-- Over an exact finite constant field `k`, the torsion subgroup of `ffSUnitSubgroup S` is
canonically isomorphic to `kˣ`. -/
@[expose]
def torsionSUnitEquivUnits [Finite k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) :
    CommGroup.torsion (ffSUnitSubgroup S) ≃* kˣ :=
  (MulEquiv.subgroupCongr (ker_sUnitOrdHom_eq_torsion hF S).symm).trans
    (kerSUnitOrdHomEquivUnits hF hex S)

@[simp]
theorem algebraMap_torsionSUnitEquivUnits [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (S : Finset (Place k F))
    (u : CommGroup.torsion (ffSUnitSubgroup S)) :
    algebraMap k F (torsionSUnitEquivUnits hF hex S u : k) = ((u.val : Fˣ) : F) := by
  simp [torsionSUnitEquivUnits]

@[simp]
theorem coe_torsionSUnitEquivUnits_symm [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (S : Finset (Place k F)) (c : kˣ) :
    (((torsionSUnitEquivUnits hF hex S).symm c : ffSUnitSubgroup S) : Fˣ) =
      Units.map (algebraMap k F).toMonoidHom c := by
  simp [torsionSUnitEquivUnits]

end ValuationAndTorsion

/-! ### 2. Dirichlet's `S`-Unit Theorem and Dedekind affine model bridges -/

section DirichletSUnitTheorem

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem coeff_finset_sum_zsmul_ofPoint (S : Finset (Place k F)) (f : Place k F → ℤ)
    (Q : Place k F) :
    (∑ P ∈ S, f P • WeilDivisor.ofPoint P).coeff Q =
      let _ := Classical.decEq (Place k F)
      if Q ∈ S then f Q else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert P t hPt ih =>
    rw [Finset.sum_insert hPt, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, ih]
    by_cases hQP : Q = P
    · subst hQP; simp [WeilDivisor.coeff_ofPoint_self, hPt]
    · simp [WeilDivisor.coeff_ofPoint_of_ne hQP, Finset.mem_insert, hQP]

/-- The image of `sUnitOrdLinearMap S` has `ℤ`-rank `S.card - 1` for every nonempty finite set `S`
of places of a global function field over a finite field. -/
theorem finrank_range_sUnitOrdLinearMap [Finite k] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty) :
    Module.finrank ℤ (LinearMap.range (sUnitOrdLinearMap S)) = S.card - 1 := by
  classical
  let φ := sUnitOrdLinearMap S
  let degMap : (S → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun v ↦ ∑ P : S, (P.val.degree : ℤ) * v P
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ ↦ by ring }
  let H₀ := LinearMap.ker degMap
  have hrange_le : LinearMap.range φ ≤ H₀ := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ P : S, (P.val.degree : ℤ) * P.val.ord ((Additive.toMul a).val : F) = 0
    have hdeg0 := Divisor.degree_principal hF (Additive.toMul a).val
    rw [Divisor.degree_eq_sum_support] at hdeg0
    have hsub : (Divisor.principal hF (Additive.toMul a).val).support ⊆ S := fun P hP ↦ by
      rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal] at hP
      by_contra hnot; exact hP ((Additive.toMul a).property P hnot)
    rw [Finset.sum_coe_sort S (fun P ↦ (P.degree : ℤ) * P.ord ((Additive.toMul a).val : F)),
      Finset.sum_congr rfl fun P _ ↦ show (P.degree : ℤ) * P.ord ((Additive.toMul a).val : F) =
        (Divisor.principal hF (Additive.toMul a).val) P * (P.degree : ℤ) by
          change _ = (Divisor.principal hF (Additive.toMul a).val).coeff P * _
          rw [Divisor.coeff_principal, mul_comm],
      ← Finset.sum_subset hsub fun P _ hPnot ↦ by
        rw [WeilDivisor.mem_support_iff, not_not] at hPnot
        change (Divisor.principal hF (Additive.toMul a).val).coeff P * (P.degree : ℤ) = 0
        rw [hPnot, zero_mul]]
    exact hdeg0
  let h : ℕ := Nat.card (Divisor.degreeClass hF).ker
  have _ : Finite (Divisor.degreeClass hF).ker := Divisor.finite_ker_degreeClass hF
  have hh_pos : 0 < h := Nat.card_pos
  let scaleH : H₀ →ₗ[ℤ] (S → ℤ) := (h : ℤ) • H₀.subtype
  have hsmul_le : LinearMap.range scaleH ≤ LinearMap.range φ := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    let D : Divisor k F := ∑ P : S, v P • WeilDivisor.ofPoint P.val
    have hDdeg : Divisor.degree D = 0 := by
      rw [map_sum]
      calc ∑ P : S, Divisor.degree (v P • WeilDivisor.ofPoint P.val)
          = ∑ P : S, (P.val.degree : ℤ) * v P := Finset.sum_congr rfl fun P _ ↦ by
              rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, mul_comm]
        _ = 0 := hv
    have hcls_mem : (Place.orderSystem hF).divisorClass D ∈ (Divisor.degreeClass hF).ker := by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hDdeg]
    have hcls0 : (Place.orderSystem hF).divisorClass (h • D) = 0 := by
      rw [map_nsmul]
      exact congrArg Subtype.val <| addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (addOrderOf_dvd_natCard (⟨(Place.orderSystem hF).divisorClass D, hcls_mem⟩ :
          (Divisor.degreeClass hF).ker))
    obtain ⟨a, ha⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp hcls0
    have hDcoeff (Q : Place k F) : D.coeff Q = if hQ : Q ∈ S then v ⟨Q, hQ⟩ else 0 := by
      have hrewrite : D =
          ∑ P ∈ S, (if hP : P ∈ S then v ⟨P, hP⟩ else 0) • WeilDivisor.ofPoint P := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun P _ ↦ by simp [P.property]
      rw [hrewrite, coeff_finset_sum_zsmul_ofPoint]; dsimp only; split_ifs <;> rfl
    have haS : a ∈ ffSUnitSubgroup S := fun Q hQS ↦ by
      rw [← Divisor.coeff_principal hF, ha, WeilDivisor.coeff_nsmul, hDcoeff Q]; simp [hQS]
    refine ⟨Additive.ofMul ⟨a, haS⟩, funext fun P ↦ ?_⟩
    change P.val.ord (a : F) = (h : ℤ) * v P
    rw [← Divisor.coeff_principal hF, ha, WeilDivisor.coeff_nsmul, hDcoeff P.val]; simp [P.property]
  have hrank_H0_eq : Module.rank ℤ (LinearMap.range φ) = Module.rank ℤ H₀ := by
    refine le_antisymm (Submodule.rank_mono hrange_le) ?_
    have hinj : Function.Injective scaleH := fun x y hxy ↦
      Subtype.ext <| funext fun P ↦
        mul_left_cancel₀ (Int.natCast_ne_zero.mpr hh_pos.ne') (congrFun hxy P)
    exact (rank_range_of_injective scaleH hinj).symm.le.trans (Submodule.rank_mono hsmul_le)
  obtain ⟨P₀, hP₀⟩ := hS
  let constMap : ℤ →ₗ[ℤ] (S → ℤ) :=
    { toFun := fun z _ ↦ z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let degLift : (S → ℤ) →ₗ[ℤ] (S → ℤ) := constMap.comp degMap
  have hconst_inj : Function.Injective constMap := fun x y hxy ↦ congrFun hxy ⟨P₀, hP₀⟩
  have hker_lift : LinearMap.ker degLift = H₀ := by
    ext v; simp only [LinearMap.mem_ker, LinearMap.comp_apply, degLift, H₀]
    exact ⟨fun h ↦ hconst_inj (h.trans (map_zero constMap).symm), fun h ↦ by rw [h, map_zero]⟩
  have hrank_const : Module.rank ℤ (LinearMap.range constMap) = 1 := by
    have hlift := (LinearEquiv.ofInjective constMap hconst_inj).symm.lift_rank_eq
    rw [Module.rank_self, Cardinal.lift_one] at hlift
    exact Cardinal.lift_eq_one.mp hlift
  have hrank_deg : Module.rank ℤ (LinearMap.range degLift) = 1 := by
    refine le_antisymm
      ((Submodule.rank_mono (LinearMap.range_comp_le_range degMap constMap)).trans_eq hrank_const)
      ?_
    let g : LinearMap.range constMap →ₗ[ℤ] LinearMap.range degLift :=
      { toFun := fun z ↦ ⟨constMap (z.val ⟨P₀, hP₀⟩ * (P₀.degree : ℤ)),
          ⟨Pi.single (M := fun _ : S ↦ ℤ) ⟨P₀, hP₀⟩ (z.val ⟨P₀, hP₀⟩), by
            change constMap (∑ P : S, (P.val.degree : ℤ) *
              Pi.single (M := fun _ : S ↦ ℤ) ⟨P₀, hP₀⟩ (z.val ⟨P₀, hP₀⟩) P) = _
            congr 1; rw [Finset.sum_eq_single ⟨P₀, hP₀⟩]
            · simp [mul_comm]
            · intro P _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim⟩⟩
        map_add' := fun x y ↦ Subtype.ext <| funext fun _ ↦ add_mul _ _ _
        map_smul' := fun c x ↦ Subtype.ext <| funext fun _ ↦ mul_assoc _ _ _ }
    have hP₀_pos : 0 < P₀.degree := P₀.one_le_degree_of_isFunctionField hF
    have hginj : Function.Injective g := fun x y hxy ↦ by
      obtain ⟨a, ha⟩ := x.property; obtain ⟨b, hb⟩ := y.property
      have hab : x.val ⟨P₀, hP₀⟩ = y.val ⟨P₀, hP₀⟩ :=
        mul_right_cancel₀ (Int.natCast_ne_zero.mpr hP₀_pos.ne')
          (congrFun (congrArg Subtype.val hxy) ⟨P₀, hP₀⟩)
      refine Subtype.ext ?_; rw [← ha, ← hb]; funext _; simpa [constMap, ← ha, ← hb] using hab
    simpa [hrank_const] using LinearMap.rank_le_of_injective g hginj
  have hrank_H0 : Module.rank ℤ H₀ + 1 = (S.card : Cardinal) := by
    have hsum := LinearMap.rank_range_add_rank_ker degLift
    rw [hrank_deg, hker_lift, rank_fun', Fintype.card_coe] at hsum; rwa [add_comm] at hsum
  have hH0_fin : Module.rank ℤ H₀ < Cardinal.aleph0 :=
    (Submodule.rank_le H₀).trans_lt <| by
      rw [rank_fun', Fintype.card_coe]; exact Cardinal.natCast_lt_aleph0
  have hH0_cast : ((Module.finrank ℤ H₀ : ℕ) : Cardinal) = Module.rank ℤ H₀ := by
    rw [Module.finrank, Cardinal.cast_toNat_of_lt_aleph0 hH0_fin]
  have hH0_nat : Module.finrank ℤ H₀ + 1 = S.card :=
    Nat.cast_injective (R := Cardinal)
      (by rw [Nat.cast_add, Nat.cast_one, hH0_cast]; exact hrank_H0)
  have hrange_eq : Module.rank ℤ (LinearMap.range φ) = ((S.card - 1 : ℕ) : Cardinal) := by
    rw [hrank_H0_eq, ← hH0_cast]
    exact congrArg Nat.cast (by omega : Module.finrank ℤ H₀ = S.card - 1)
  exact Module.finrank_eq_of_rank_eq hrange_eq

/-- **Dirichlet's `S`-Unit Theorem for global function fields**: for any global function field
`F / k` over a finite field `k` and nonempty finite set of places `S`, the `S`-unit group splits
as the direct product of the units of the full constant field and a free abelian group of rank
`|S| - 1`. -/
theorem dirichletSUnitTheorem [Finite k] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty) :
    Nonempty (ffSUnitSubgroup S ≃*
      (algebraicClosure k F)ˣ × Multiplicative (Fin (S.card - 1) → ℤ)) := by
  let φ := sUnitOrdLinearMap S
  have _ : Module.Finite ℤ (LinearMap.range φ) := inferInstance
  have _ : Module.Free ℤ (LinearMap.range φ) := Module.free_of_finite_type_torsion_free'
  let b : Module.Basis (Fin (S.card - 1)) ℤ (LinearMap.range φ) :=
    Module.finBasisOfFinrankEq ℤ (LinearMap.range φ) (finrank_range_sUnitOrdLinearMap hF hS)
  let lift : Fin (S.card - 1) → Additive (ffSUnitSubgroup S) := fun i ↦ (b i).property.choose
  have hlift (i : Fin (S.card - 1)) : φ (lift i) = (b i).val := (b i).property.choose_spec
  let sec : (Fin (S.card - 1) → ℤ) →ₗ[ℤ] Additive (ffSUnitSubgroup S) :=
    Fintype.linearCombination ℤ lift
  have hφ_sec (v : Fin (S.card - 1) → ℤ) : φ (sec v) = (b.equivFun.symm v).val := by
    change φ (∑ i : Fin (S.card - 1), v i • lift i) = _
    rw [map_sum, show ∑ i : Fin (S.card - 1), φ (v i • lift i) =
      ∑ i : Fin (S.card - 1), v i • (b i).val from
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hlift i]]
    simp [Module.Basis.equivFun_symm_apply b v]
  let coord : Additive (ffSUnitSubgroup S) →ₗ[ℤ] (Fin (S.card - 1) → ℤ) :=
    b.equivFun.toLinearMap.comp φ.rangeRestrict
  have hcoord_sec (v : Fin (S.card - 1) → ℤ) : coord (sec v) = v := by
    change b.equivFun ⟨φ (sec v), ⟨sec v, rfl⟩⟩ = v
    rw [show (⟨φ (sec v), ⟨sec v, rfl⟩⟩ : LinearMap.range φ) = b.equivFun.symm v from
      Subtype.ext (hφ_sec v), LinearEquiv.apply_symm_apply]
  have hsub_ker (a : Additive (ffSUnitSubgroup S)) : a - sec (coord a) ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub, hφ_sec]
    have h1 : (b.equivFun.symm (coord a) : LinearMap.range φ) = ⟨φ a, ⟨a, rfl⟩⟩ :=
      b.equivFun.symm_apply_apply _
    rw [congrArg Subtype.val h1, sub_self]
  let eAdd : Additive (ffSUnitSubgroup S) ≃+ LinearMap.ker φ × (Fin (S.card - 1) → ℤ) :=
    { toFun := fun a ↦ (⟨a - sec (coord a), hsub_ker a⟩, coord a)
      invFun := fun p ↦ p.1.val + sec p.2
      left_inv := fun a ↦ sub_add_cancel a (sec (coord a))
      right_inv := fun ⟨⟨k₀, hk₀⟩, v⟩ ↦ by
        have hck : coord k₀ = 0 := by
          change b.equivFun ⟨φ k₀, ⟨k₀, rfl⟩⟩ = 0
          rw [show (⟨φ k₀, ⟨k₀, rfl⟩⟩ : LinearMap.range φ) = 0 from Subtype.ext hk₀, map_zero]
        have hcv : coord (k₀ + sec v) = v := by rw [map_add, hck, zero_add, hcoord_sec]
        exact Prod.ext (Subtype.ext (by simp [hcv])) hcv
      map_add' := fun a₁ a₂ ↦ Prod.ext
        (Subtype.ext (by
          change (a₁ + a₂) - sec (coord (a₁ + a₂)) = (a₁ - sec (coord a₁)) + (a₂ - sec (coord a₂))
          rw [map_add, map_add]; abel))
        (map_add coord a₁ a₂) }
  let mulSplit : ffSUnitSubgroup S ≃*
      (sUnitOrdHom S).ker × Multiplicative (Fin (S.card - 1) → ℤ) :=
    { toFun := fun u ↦
        (⟨Additive.toMul (eAdd (Additive.ofMul u)).1.val,
            mem_ker_sUnitOrdHom_iff.mpr
              (mem_ker_sUnitOrdLinearMap_iff.mp (eAdd (Additive.ofMul u)).1.property)⟩,
          Multiplicative.ofAdd (eAdd (Additive.ofMul u)).2)
      invFun := fun p ↦
        Additive.toMul (eAdd.symm
          (⟨Additive.ofMul p.1.val,
              mem_ker_sUnitOrdLinearMap_iff.mpr (mem_ker_sUnitOrdHom_iff.mp p.1.property)⟩,
            Multiplicative.toAdd p.2))
      left_inv := fun u ↦ by simp
      right_inv := fun ⟨k₀, v⟩ ↦ Prod.ext
        (Subtype.ext (by
          change Additive.toMul (eAdd (eAdd.symm _)).1.val = k₀.val
          rw [eAdd.apply_symm_apply]; rfl))
        (by
          change Multiplicative.ofAdd (eAdd (eAdd.symm _)).2 = v
          rw [eAdd.apply_symm_apply]; rfl)
      map_mul' := fun u₁ u₂ ↦ Prod.ext
        (Subtype.ext (by
          change Additive.toMul (eAdd (Additive.ofMul (u₁ * u₂))).1.val =
            Additive.toMul (eAdd (Additive.ofMul u₁)).1.val *
              Additive.toMul (eAdd (Additive.ofMul u₂)).1.val
          rw [ofMul_mul, map_add]; rfl))
        (by
          change Multiplicative.ofAdd (eAdd (Additive.ofMul (u₁ * u₂))).2 =
            Multiplicative.ofAdd (eAdd (Additive.ofMul u₁)).2 *
              Multiplicative.ofAdd (eAdd (Additive.ofMul u₂)).2
          rw [ofMul_mul, map_add]; rfl) }
  exact ⟨mulSplit.trans
    ((kerSUnitOrdHomEquivAlgebraicClosureUnits hF S).prodCongr (MulEquiv.refl _))⟩

/-- **Dirichlet's `S`-Unit Theorem over an exact finite constant field**: for `IsIntegrallyClosedIn
k F` and nonempty finite `S`, `ffSUnitSubgroup S ≃* kˣ × Multiplicative (Fin (S.card - 1) → ℤ)`. -/
theorem dirichletSUnitTheorem_of_isIntegrallyClosedIn [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {S : Finset (Place k F)} (hS : S.Nonempty) :
    Nonempty (ffSUnitSubgroup S ≃* kˣ × Multiplicative (Fin (S.card - 1) → ℤ)) := by
  obtain ⟨e⟩ := dirichletSUnitTheorem hF hS
  exact ⟨e.trans ((algebraicClosureUnitsEquivUnits hex).prodCongr (MulEquiv.refl _))⟩

/-- The `S`-unit group of a global function field over a finite field is finitely generated for
every finite set of places `S` (including `S = ∅`). -/
theorem fg_ffSUnitSubgroup [Finite k] (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    Group.FG (ffSUnitSubgroup S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have _ : Finite (sUnitOrdHom (∅ : Finset (Place k F))).ker :=
      finite_ker_sUnitOrdHom hF ∅
    have hker : (sUnitOrdHom (∅ : Finset (Place k F))).ker = ⊤ := by
      ext u
      simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
      exact Multiplicative.toAdd.injective <| funext fun P ↦
          (Finset.notMem_empty P.val P.property).elim
    have _ : Finite (ffSUnitSubgroup (∅ : Finset (Place k F))) :=
      Finite.of_equiv _
        ((Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hker.symm)).symm.toEquiv)
    exact Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite
  · obtain ⟨e⟩ := dirichletSUnitTheorem hF hS
    have _ : FiniteDimensional k (algebraicClosure k F) := hF.finiteDimensional_algebraicClosure
    have _ : Finite (algebraicClosure k F) := Module.finite_of_finite k
    have _ : Group.FG (algebraicClosure k F)ˣ :=
      Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite
    have _ : Group.FG (Multiplicative (Fin (S.card - 1) → ℤ)) :=
      AddGroup.fg_iff_mul_fg.mp inferInstance
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- The `ℤ`-rank of `Additive (ffSUnitSubgroup S)` equals `S.card - 1` for every nonempty finite
set `S` of places of a global function field over a finite field. -/
theorem finrank_additive_ffSUnitSubgroup [Finite k] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty) :
    Module.finrank ℤ (Additive (ffSUnitSubgroup S)) = S.card - 1 := by
  have _ : Finite (LinearMap.ker (sUnitOrdLinearMap S)) := finite_ker_sUnitOrdLinearMap hF S
  have hrank_ker : Module.rank ℤ (LinearMap.ker (sUnitOrdLinearMap S)) = 0 :=
    Module.IsTorsion.rank_eq_zero (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  have hsum := LinearMap.rank_range_add_rank_ker (sUnitOrdLinearMap S)
  rw [hrank_ker, add_zero] at hsum
  have hrange_fin : Module.rank ℤ (LinearMap.range (sUnitOrdLinearMap S)) < Cardinal.aleph0 :=
    (Submodule.rank_le _).trans_lt <| by
      rw [rank_fun', Fintype.card_coe]; exact Cardinal.natCast_lt_aleph0
  have hrank_eq : Module.rank ℤ (Additive (ffSUnitSubgroup S)) =
      ((S.card - 1 : ℕ) : Cardinal) := by
    rw [← hsum, ← finrank_range_sUnitOrdLinearMap hF hS, Module.finrank,
      Cardinal.cast_toNat_of_lt_aleph0 hrange_fin]
  exact Module.finrank_eq_of_rank_eq hrank_eq

/-! #### Holomorphy ring and Dedekind affine model bridges -/

/-- The units of the holomorphy ring `𝒪_{Sᶜ}` are canonically isomorphic to `ffSUnitSubgroup S`. -/
@[expose]
def holomorphyRingUnitsEquivFFSUnitSubgroup (S : Finset (Place k F)) :
    (holomorphyRing (S : Set (Place k F))ᶜ)ˣ ≃* ffSUnitSubgroup S where
  toFun u :=
    ⟨Units.map (holomorphyRing (S : Set (Place k F))ᶜ).val.toMonoidHom u, fun P hP ↦ by
      have h1 : 0 ≤ P.ord ((u : holomorphyRing (S : Set (Place k F))ᶜ) : F) :=
        P.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp u.val.property) P hP)
      have h2 : 0 ≤ P.ord (((u⁻¹ : (holomorphyRing (S : Set (Place k F))ᶜ)ˣ) :
          holomorphyRing (S : Set (Place k F))ᶜ) : F) :=
        P.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp u⁻¹.val.property) P hP)
      have hmul : (((u : holomorphyRing (S : Set (Place k F))ᶜ) : F)) *
          (((u⁻¹ : (holomorphyRing (S : Set (Place k F))ᶜ)ˣ) :
            holomorphyRing (S : Set (Place k F))ᶜ) : F) = 1 := by
        exact_mod_cast congrArg Subtype.val u.val_inv
      rw [eq_inv_of_mul_eq_one_right hmul, P.ord_inv] at h2
      change P.ord ((u : holomorphyRing (S : Set (Place k F))ᶜ) : F) = 0
      omega⟩
  invFun u :=
    { val := ⟨(u.val : F), mem_holomorphyRing_iff.mpr fun P hP ↦
        P.mem_integers_iff_ord_nonneg.mpr (u.property P hP).ge⟩
      inv := ⟨((u.val⁻¹ : Fˣ) : F), mem_holomorphyRing_iff.mpr fun P hP ↦
        P.mem_integers_iff_ord_nonneg.mpr
          (by rw [Units.val_inv_eq_inv_val, P.ord_inv, u.property P hP, neg_zero])⟩
      val_inv := Subtype.ext u.val.val_inv
      inv_val := Subtype.ext u.val.inv_val }
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

@[simp]
theorem coe_holomorphyRingUnitsEquivFFSUnitSubgroup (S : Finset (Place k F))
    (u : (holomorphyRing (S : Set (Place k F))ᶜ)ˣ) :
    ((holomorphyRingUnitsEquivFFSUnitSubgroup S u : Fˣ) : F) =
      ((u : holomorphyRing (S : Set (Place k F))ᶜ) : F) := rfl

@[simp]
theorem coe_holomorphyRingUnitsEquivFFSUnitSubgroup_symm (S : Finset (Place k F))
    (u : ffSUnitSubgroup S) :
    (((holomorphyRingUnitsEquivFFSUnitSubgroup S).symm u :
      holomorphyRing (S : Set (Place k F))ᶜ) : F) = ((u : Fˣ) : F) := rfl

section AffineModel

variable {O : Type*} [CommRing O] [IsDedekindDomain O] [Algebra k O] [Algebra O F]
  [IsFractionRing O F] [IsScalarTower k O F]

/-- For any Dedekind affine model `O` of `F / k` whose finite places are precisely the complement
of `S`, the unit group `Oˣ` is canonically isomorphic to `ffSUnitSubgroup S`. -/
@[expose]
def unitsEquivFFSUnitSubgroup (S : Finset (Place k F))
    (hSO : ∀ P : Place k F, (∀ r : O, algebraMap O F r ∈ P.integers) ↔ P ∉ S) :
    Oˣ ≃* ffSUnitSubgroup S :=
  let hEq : (∅ : Set (HeightOneSpectrum O)).unit F = ffSUnitSubgroup S := by
    ext u
    rw [Set.mem_unit_iff_forall_ord_eq_zero k, mem_ffSUnitSubgroup_iff]
    refine ⟨fun hu P hPS ↦ ?_, fun hu p _ ↦ hu (Place.ofPrime k F p)
      ((hSO (Place.ofPrime k F p)).mp (Place.algebraMap_mem_integers_ofPrime k F p))⟩
    obtain ⟨p, rfl⟩ := (Place.exists_eq_ofPrime_iff k F P).mpr ((hSO P).mpr hPS)
    exact hu p (Set.notMem_empty p)
  (Set.unitEmptyEquivUnits (R := O) F).symm.trans (MulEquiv.subgroupCongr hEq)

@[simp]
theorem coe_unitsEquivFFSUnitSubgroup (S : Finset (Place k F))
    (hSO : ∀ P : Place k F, (∀ r : O, algebraMap O F r ∈ P.integers) ↔ P ∉ S) (u : Oˣ) :
    ((unitsEquivFFSUnitSubgroup S hSO u : Fˣ) : F) = algebraMap O F (u : O) := by
  have h := Set.algebraMap_unitEmptyEquivUnits_apply (R := O) F
    ((Set.unitEmptyEquivUnits (R := O) F).symm u)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

@[simp]
theorem algebraMap_unitsEquivFFSUnitSubgroup_symm (S : Finset (Place k F))
    (hSO : ∀ P : Place k F, (∀ r : O, algebraMap O F r ∈ P.integers) ↔ P ∉ S)
    (u : ffSUnitSubgroup S) :
    algebraMap O F ((unitsEquivFFSUnitSubgroup S hSO).symm u : O) = ((u : Fˣ) : F) := by
  have h := coe_unitsEquivFFSUnitSubgroup S hSO ((unitsEquivFFSUnitSubgroup S hSO).symm u)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- **Dirichlet's Unit Theorem for a Dedekind affine model**: if `O` is a Dedekind affine model of
a global function field `F / k` over a finite field `k` whose infinite places form a nonempty
finite set `S`, then `Oˣ ≃* (algebraicClosure k F)ˣ × Multiplicative (Fin (S.card - 1) → ℤ)`. -/
theorem dirichletUnitTheorem_of_affineModel [Finite k] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty)
    (hSO : ∀ P : Place k F, (∀ r : O, algebraMap O F r ∈ P.integers) ↔ P ∉ S) :
    Nonempty (Oˣ ≃*
      (algebraicClosure k F)ˣ × Multiplicative (Fin (S.card - 1) → ℤ)) := by
  obtain ⟨e⟩ := dirichletSUnitTheorem hF hS
  exact ⟨(unitsEquivFFSUnitSubgroup S hSO).trans e⟩

/-- **Dirichlet's Unit Theorem for a Dedekind affine model over an exact finite constant field**:
`Oˣ ≃* kˣ × Multiplicative (Fin (S.card - 1) → ℤ)`. -/
theorem dirichletUnitTheorem_of_affineModel_of_isIntegrallyClosedIn [Finite k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {S : Finset (Place k F)} (hS : S.Nonempty)
    (hSO : ∀ P : Place k F, (∀ r : O, algebraMap O F r ∈ P.integers) ↔ P ∉ S) :
    Nonempty (Oˣ ≃* kˣ × Multiplicative (Fin (S.card - 1) → ℤ)) := by
  obtain ⟨e⟩ := dirichletSUnitTheorem_of_isIntegrallyClosedIn hF hex hS
  exact ⟨(unitsEquivFFSUnitSubgroup S hSO).trans e⟩

end AffineModel

end DirichletSUnitTheorem

/-! ### 3. Specialization `t = 1` (unique infinite place / imaginary case) -/

section SingletonPlace

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- When `S = {P₀}` is a singleton, an `S`-unit has valuation `0` at every place and therefore
lies in the full constant field `algebraicClosure k F`. -/
theorem mem_ffSUnitSubgroup_singleton_iff_mem_algebraicClosure (hF : IsFunctionField k F)
    (P₀ : Place k F) {u : Fˣ} :
    u ∈ ffSUnitSubgroup {P₀} ↔ (u : F) ∈ algebraicClosure k F := by
  refine ⟨fun hu ↦ ?_, fun hu P _ ↦ P.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.mp hu)⟩
  rw [← Divisor.principal_eq_zero_iff_mem_algebraicClosure hF]
  have hord_other : ∀ P : Place k F, P ≠ P₀ → P.ord (u : F) = 0 := fun P hP ↦
    hu P (by simpa using hP)
  have hdeg0 := Divisor.degree_principal hF u
  rw [Divisor.degree_eq_sum_support] at hdeg0
  have hsub : (Divisor.principal hF u).support ⊆ {P₀} := fun P hP ↦ by
    rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal] at hP
    by_contra hnot
    exact hP (hord_other P (by simpa using hnot))
  have hsum : (Divisor.principal hF u).coeff P₀ * (P₀.degree : ℤ) = 0 := by
    have h1 := Finset.sum_subset hsub (f := fun P ↦ (Divisor.principal hF u) P * (P.degree : ℤ))
      fun P _ hPnot ↦ by
        rw [WeilDivisor.mem_support_iff, not_not] at hPnot
        change (Divisor.principal hF u).coeff P * (P.degree : ℤ) = 0
        rw [hPnot, zero_mul]
    rw [Finset.sum_singleton] at h1
    exact h1.symm.trans hdeg0
  have hord0 : P₀.ord (u : F) = 0 := by
    rw [Divisor.coeff_principal] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right
      (Int.natCast_pos.mpr (P₀.one_le_degree_of_isFunctionField hF)).ne'
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal, WeilDivisor.coeff_zero]
  by_cases hP : P = P₀
  · exact hP ▸ hord0
  · exact hord_other P hP

/-- Over an exact constant field `k`, a unit of `F` lies in `ffSUnitSubgroup {P₀}` if and only if
it is the image of a constant unit in `kˣ`. -/
theorem mem_ffSUnitSubgroup_singleton_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P₀ : Place k F) {u : Fˣ} :
    u ∈ ffSUnitSubgroup {P₀} ↔ ∃ c : kˣ, Units.map (algebraMap k F).toMonoidHom c = u := by
  rw [mem_ffSUnitSubgroup_singleton_iff_mem_algebraicClosure hF P₀,
    ← Divisor.principal_eq_zero_iff_mem_algebraicClosure hF,
    Divisor.principal_eq_zero_iff hF hex]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨c, congrArg Units.val hc⟩⟩
  have hc0 : c ≠ 0 := fun h0 ↦ u.ne_zero (by simpa [h0] using hc.symm)
  exact ⟨Units.mk0 c hc0, Units.ext hc⟩

/-- Over an exact constant field `k`, `ffSUnitSubgroup {P₀}` equals the image of `kˣ` in `Fˣ`. -/
theorem ffSUnitSubgroup_singleton_eq_range (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P₀ : Place k F) :
    ffSUnitSubgroup {P₀} = (Units.map (algebraMap k F).toMonoidHom).range :=
  SetLike.ext fun _ ↦ mem_ffSUnitSubgroup_singleton_iff hF hex P₀

/-- Canonical isomorphism `ffSUnitSubgroup {P₀} ≃* kˣ` for a unique infinite place `P₀` over an
exact constant field `k`. -/
@[expose]
def ffSUnitSubgroupSingletonEquivUnits (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P₀ : Place k F) :
    ffSUnitSubgroup {P₀} ≃* kˣ :=
  let hker : (sUnitOrdHom ({P₀} : Finset (Place k F))).ker = ⊤ := by
    ext u
    simp only [Subgroup.mem_top, iff_true, mem_ker_sUnitOrdHom_iff_mem_algebraicClosure hF]
    exact (mem_ffSUnitSubgroup_singleton_iff_mem_algebraicClosure hF P₀).mp u.property
  (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hker.symm)).trans
    (kerSUnitOrdHomEquivUnits hF hex {P₀})

@[simp]
theorem algebraMap_ffSUnitSubgroupSingletonEquivUnits (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P₀ : Place k F) (u : ffSUnitSubgroup {P₀}) :
    algebraMap k F (ffSUnitSubgroupSingletonEquivUnits hF hex P₀ u : k) = ((u : Fˣ) : F) := by
  simp [ffSUnitSubgroupSingletonEquivUnits]

@[simp]
theorem coe_ffSUnitSubgroupSingletonEquivUnits_symm (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P₀ : Place k F) (c : kˣ) :
    ((ffSUnitSubgroupSingletonEquivUnits hF hex P₀).symm c : Fˣ) =
      Units.map (algebraMap k F).toMonoidHom c := by
  simp [ffSUnitSubgroupSingletonEquivUnits]

/-- If a Dedekind affine model `O` of `F / k` over an exact constant field has a unique infinite
place `P₀` (the imaginary case), then `Oˣ ≃* kˣ`. -/
@[expose]
def unitsEquivConstUnitsOfUniqueInfinitePlace {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra k O] [Algebra O F] [IsFractionRing O F] [IsScalarTower k O F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (P₀ : Place k F)
    (hP₀ : ∀ P : Place k F, (∀ r : O, algebraMap O F r ∈ P.integers) ↔ P ≠ P₀) :
    Oˣ ≃* kˣ :=
  (unitsEquivFFSUnitSubgroup {P₀} fun P ↦ by simpa using hP₀ P).trans
    (ffSUnitSubgroupSingletonEquivUnits hF hex P₀)

@[simp]
theorem algebraMap_unitsEquivConstUnitsOfUniqueInfinitePlace {O : Type*} [CommRing O]
    [IsDedekindDomain O] [Algebra k O] [Algebra O F] [IsFractionRing O F] [IsScalarTower k O F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (P₀ : Place k F)
    (hP₀ : ∀ P : Place k F, (∀ r : O, algebraMap O F r ∈ P.integers) ↔ P ≠ P₀) (u : Oˣ) :
    algebraMap k F (unitsEquivConstUnitsOfUniqueInfinitePlace hF hex P₀ hP₀ u : k) =
      algebraMap O F (u : O) := by
  simp [unitsEquivConstUnitsOfUniqueInfinitePlace]

end SingletonPlace

/-! ### 4. Specialization `t = 2` (two equal-degree places, regulator, and fundamental unit) -/

section TwoPlaces

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The **two-place regulator** `R(w₁, w₂)` of a function field `F / k` at places `w₁, w₂`:
the additive order of the divisor class `[w₁ - w₂]` in `Cl(F)`. When `w₁, w₂` have equal degree
and `k` is finite, this is a positive integer dividing the class number `h_F`. -/
@[expose]
def twoPlaceRegulator (hF : IsFunctionField k F) (w₁ w₂ : Place k F) : ℕ :=
  addOrderOf ((Place.orderSystem hF).divisorClass
    (WeilDivisor.ofPoint w₁ - WeilDivisor.ofPoint w₂))

theorem twoPlaceRegulator_def (hF : IsFunctionField k F) (w₁ w₂ : Place k F) :
    twoPlaceRegulator hF w₁ w₂ =
      addOrderOf ((Place.orderSystem hF).divisorClass
        (WeilDivisor.ofPoint w₁ - WeilDivisor.ofPoint w₂)) := rfl

theorem twoPlaceRegulator_comm (hF : IsFunctionField k F) (w₁ w₂ : Place k F) :
    twoPlaceRegulator hF w₁ w₂ = twoPlaceRegulator hF w₂ w₁ := by
  rw [twoPlaceRegulator_def, twoPlaceRegulator_def, ← neg_sub (WeilDivisor.ofPoint w₂),
    map_neg, addOrderOf_neg]

@[simp]
theorem twoPlaceRegulator_self (hF : IsFunctionField k F) (w : Place k F) :
    twoPlaceRegulator hF w w = 1 := by
  rw [twoPlaceRegulator_def, sub_self, map_zero, addOrderOf_zero]

/-- When `w₁` and `w₂` have the same degree, `twoPlaceRegulator hF w₁ w₂` divides the cardinality
`Nat.card (Divisor.degreeClass hF).ker` of the degree-zero divisor class group `Cl⁰(F)`. -/
theorem twoPlaceRegulator_dvd_classNumber (hF : IsFunctionField k F)
    {w₁ w₂ : Place k F} (hdeg : w₁.degree = w₂.degree) :
    twoPlaceRegulator hF w₁ w₂ ∣ Nat.card (Divisor.degreeClass hF).ker := by
  have hmem : (Place.orderSystem hF).divisorClass
      (WeilDivisor.ofPoint w₁ - WeilDivisor.ofPoint w₂) ∈ (Divisor.degreeClass hF).ker := by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, Divisor.degree_sub,
      Divisor.degree_ofPoint, Divisor.degree_ofPoint, hdeg, sub_self]
  exact AddSubgroup.addOrderOf_dvd_natCard (Divisor.degreeClass hF).ker hmem

/-- When `w₁` and `w₂` have the same degree and `k` is finite, `twoPlaceRegulator hF w₁ w₂ > 0`. -/
theorem twoPlaceRegulator_pos [Finite k] (hF : IsFunctionField k F)
    {w₁ w₂ : Place k F} (hdeg : w₁.degree = w₂.degree) :
    0 < twoPlaceRegulator hF w₁ w₂ := by
  have hpos : 0 < Nat.card (Divisor.degreeClass hF).ker := by
    rw [← Divisor.classNumber_def]
    exact Divisor.classNumber_pos hF
  exact Nat.pos_of_dvd_of_pos (twoPlaceRegulator_dvd_classNumber hF hdeg) hpos

variable [DecidableEq (Place k F)]

/-- For an `{w₁, w₂}`-unit at two distinct places of equal degree, `ord_{w₂}(u) = -ord_{w₁}(u)`. -/
theorem ord_snd_eq_neg_ord_fst_of_mem_ffSUnitSubgroup_pair (hF : IsFunctionField k F)
    {w₁ w₂ : Place k F} (hne : w₁ ≠ w₂) (hdeg : w₁.degree = w₂.degree)
    {u : Fˣ} (hu : u ∈ ffSUnitSubgroup {w₁, w₂}) :
    w₂.ord (u : F) = -w₁.ord (u : F) := by
  have hdeg0 := Divisor.degree_principal hF u
  rw [Divisor.degree_eq_sum_support] at hdeg0
  have hsub : (Divisor.principal hF u).support ⊆ ({w₁, w₂} : Finset (Place k F)) := fun P hP ↦ by
    rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal] at hP
    by_contra hnot
    exact hP (hu P hnot)
  have hsum : (Divisor.principal hF u).coeff w₁ * (w₁.degree : ℤ) +
      (Divisor.principal hF u).coeff w₂ * (w₂.degree : ℤ) = 0 := by
    have h1 := Finset.sum_subset hsub (f := fun P ↦ (Divisor.principal hF u) P * (P.degree : ℤ))
      fun P _ hPnot ↦ by
        rw [WeilDivisor.mem_support_iff, not_not] at hPnot
        change (Divisor.principal hF u).coeff P * (P.degree : ℤ) = 0
        rw [hPnot, zero_mul]
    rw [Finset.sum_pair hne] at h1
    exact h1.symm.trans hdeg0
  rw [Divisor.coeff_principal, Divisor.coeff_principal, ← hdeg, ← add_mul] at hsum
  have hadd : w₁.ord (u : F) + w₂.ord (u : F) = 0 :=
    (mul_eq_zero.mp hsum).resolve_right
      (Int.natCast_pos.mpr (w₁.one_le_degree_of_isFunctionField hF)).ne'
  omega

/-- The principal divisor of an `{w₁, w₂}`-unit at two distinct equal-degree places is
`ord_{w₁}(u) • (w₁ - w₂)`. -/
theorem principal_eq_zsmul_of_mem_ffSUnitSubgroup_pair (hF : IsFunctionField k F)
    {w₁ w₂ : Place k F} (hne : w₁ ≠ w₂) (hdeg : w₁.degree = w₂.degree)
    {u : Fˣ} (hu : u ∈ ffSUnitSubgroup {w₁, w₂}) :
    Divisor.principal hF u =
      w₁.ord (u : F) • (WeilDivisor.ofPoint w₁ - WeilDivisor.ofPoint w₂) := by
  have hord2 := ord_snd_eq_neg_ord_fst_of_mem_ffSUnitSubgroup_pair hF hne hdeg hu
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub]
  by_cases hP1 : P = w₁
  · subst hP1; simp [WeilDivisor.coeff_ofPoint_of_ne hne]
  · by_cases hP2 : P = w₂
    · subst hP2; simp [WeilDivisor.coeff_ofPoint_of_ne hne.symm, hord2]
    · simp [hu P (by simp [hP1, hP2]),
        WeilDivisor.coeff_ofPoint_of_ne hP1, WeilDivisor.coeff_ofPoint_of_ne hP2]

/-- For every `{w₁, w₂}`-unit at two distinct places of equal degree, the regulator
`twoPlaceRegulator hF w₁ w₂` divides `ord_{w₁}(u)`. -/
theorem twoPlaceRegulator_dvd_ord_of_mem_ffSUnitSubgroup_pair (hF : IsFunctionField k F)
    {w₁ w₂ : Place k F} (hne : w₁ ≠ w₂) (hdeg : w₁.degree = w₂.degree)
    {u : Fˣ} (hu : u ∈ ffSUnitSubgroup {w₁, w₂}) :
    (twoPlaceRegulator hF w₁ w₂ : ℤ) ∣ w₁.ord (u : F) := by
  rw [twoPlaceRegulator_def, addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul,
    ← principal_eq_zsmul_of_mem_ffSUnitSubgroup_pair hF hne hdeg hu]
  exact (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨u, rfl⟩

/-- Given a fundamental `{w₁, w₂}`-unit `ε` normalized by `ord_{w₁}(ε) = -R(w₁, w₂)`, every
`{w₁, w₂}`-unit factors uniquely as `c * ε ^ m` (`c ∈ kˣ`, `m ∈ ℤ`), yielding an explicit
multiplicative isomorphism `kˣ × Multiplicative ℤ ≃* ffSUnitSubgroup {w₁, w₂}`. -/
@[expose]
def fundamentalSUnitMulEquiv [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {w₁ w₂ : Place k F} (hne : w₁ ≠ w₂)
    (hdeg : w₁.degree = w₂.degree) {ε : Fˣ} (hε : ε ∈ ffSUnitSubgroup {w₁, w₂})
    (hord : w₁.ord (ε : F) = -(twoPlaceRegulator hF w₁ w₂ : ℤ)) :
    kˣ × Multiplicative ℤ ≃* ffSUnitSubgroup {w₁, w₂} := by
  let S : Finset (Place k F) := {w₁, w₂}
  let f : kˣ × Multiplicative ℤ →* ffSUnitSubgroup S :=
    { toFun := fun p ↦
        constUnitsToSUnit S p.1 * (⟨ε, hε⟩ : ffSUnitSubgroup S) ^ (Multiplicative.toAdd p.2)
      map_one' := by
        change constUnitsToSUnit S 1 * (⟨ε, hε⟩ : ffSUnitSubgroup S) ^ (0 : ℤ) = 1
        simp
      map_mul' := fun p q ↦ by
        change constUnitsToSUnit S (p.1 * q.1) *
          (⟨ε, hε⟩ : ffSUnitSubgroup S) ^ (Multiplicative.toAdd p.2 + Multiplicative.toAdd q.2) =
          (constUnitsToSUnit S p.1 *
            (⟨ε, hε⟩ : ffSUnitSubgroup S) ^ Multiplicative.toAdd p.2) *
          (constUnitsToSUnit S q.1 *
            (⟨ε, hε⟩ : ffSUnitSubgroup S) ^ Multiplicative.toAdd q.2)
        rw [map_mul, zpow_add]
        ac_rfl }
  have hRpos : (0 : ℤ) < twoPlaceRegulator hF w₁ w₂ :=
    Int.natCast_pos.mpr (twoPlaceRegulator_pos hF hdeg)
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun u ↦ ?_⟩
    · have hord_f : ∀ r : kˣ × Multiplicative ℤ,
          w₁.ord ((f r : Fˣ) : F) =
            -(twoPlaceRegulator hF w₁ w₂ : ℤ) * Multiplicative.toAdd r.2 := fun r ↦ by
        have h1 : ((f r : Fˣ) : F) =
            algebraMap k F (r.1 : k) * ((ε : F) ^ Multiplicative.toAdd r.2) := by simp [f]
        rw [h1, w₁.ord_mul ((map_ne_zero_iff _ (algebraMap k F).injective).mpr r.1.ne_zero)
          (zpow_ne_zero _ ε.ne_zero),
          w₁.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (r.1 : k)), zero_add,
          w₁.ord_zpow, hord, mul_comm]
      have hord_eq : w₁.ord ((f p : Fˣ) : F) = w₁.ord ((f q : Fˣ) : F) :=
        congrArg (fun x : ffSUnitSubgroup S ↦ w₁.ord (x.val : F)) hpq
      rw [hord_f p, hord_f q] at hord_eq
      have hm' : p.2 = q.2 := Multiplicative.toAdd.injective
        (mul_left_cancel₀ (neg_ne_zero.mpr hRpos.ne') hord_eq)
      have hc_eq : constUnitsToSUnit S p.1 = constUnitsToSUnit S q.1 := by
        change constUnitsToSUnit S p.1 * _ = constUnitsToSUnit S q.1 * _ at hpq
        rw [hm'] at hpq
        exact mul_right_cancel hpq
      exact Prod.ext (constUnitsToSUnit_injective S hc_eq) hm'
    · obtain ⟨d, hd⟩ := twoPlaceRegulator_dvd_ord_of_mem_ffSUnitSubgroup_pair hF hne hdeg u.property
      let m : ℤ := -d
      let v : ffSUnitSubgroup S := u * ((⟨ε, hε⟩ : ffSUnitSubgroup S) ^ m)⁻¹
      have hv1 : w₁.ord ((v : Fˣ) : F) = 0 := by
        have hv_val : ((v : Fˣ) : F) = (u.val : F) * ((ε : F) ^ m)⁻¹ := by simp [v]
        rw [hv_val, w₁.ord_mul u.val.ne_zero (inv_ne_zero (zpow_ne_zero _ ε.ne_zero)),
          w₁.ord_inv, w₁.ord_zpow, hd, hord]
        simp only [m]
        ring
      have hv2 : w₂.ord ((v : Fˣ) : F) = 0 := by
        rw [ord_snd_eq_neg_ord_fst_of_mem_ffSUnitSubgroup_pair hF hne hdeg v.property, hv1,
            neg_zero]
      have hv_ker : v ∈ (sUnitOrdHom S).ker := mem_ker_sUnitOrdHom_iff.mpr fun P ↦ by
        by_cases hP1 : P = w₁
        · exact hP1 ▸ hv1
        · by_cases hP2 : P = w₂
          · exact hP2 ▸ hv2
          · exact v.property P (by simp [S, hP1, hP2])
      obtain ⟨c, hc⟩ := (mem_ker_sUnitOrdHom_iff_exists_algebraMap hF hex).mp hv_ker
      refine ⟨(c, Multiplicative.ofAdd m), Subtype.ext ?_⟩
      change Units.map (algebraMap k F).toMonoidHom c * ε ^ m = u.val
      rw [hc]
      simp [v]
  exact MulEquiv.ofBijective f hbij

@[simp]
theorem coe_fundamentalSUnitMulEquiv [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {w₁ w₂ : Place k F} (hne : w₁ ≠ w₂)
    (hdeg : w₁.degree = w₂.degree) {ε : Fˣ} (hε : ε ∈ ffSUnitSubgroup {w₁, w₂})
    (hord : w₁.ord (ε : F) = -(twoPlaceRegulator hF w₁ w₂ : ℤ))
    (p : kˣ × Multiplicative ℤ) :
    (fundamentalSUnitMulEquiv hF hex hne hdeg hε hord p : Fˣ) =
      Units.map (algebraMap k F).toMonoidHom p.1 * ε ^ (Multiplicative.toAdd p.2) := rfl

/-- **Fundamental `S`-unit theorem for two distinct equal-degree places**: over an exact finite
constant field `k` and distinct places `w₁ ≠ w₂` of equal degree, there exists a fundamental
`{w₁, w₂}`-unit `ε` with `ord_{w₁}(ε) = -R(w₁, w₂)` and `ord_{w₂}(ε) = R(w₁, w₂)` such that:
1. every `{w₁, w₂}`-unit is uniquely of the form `c * ε ^ m` (`c : kˣ`, `m : ℤ`),
2. any `{w₁, w₂}`-unit with `ord_{w₁}(u) = -R(w₁, w₂)` equals `c * ε` for a unique `c : kˣ`,
3. `R(w₁, w₂)` divides `ord_{w₁}(u)` for every `u ∈ ffSUnitSubgroup {w₁, w₂}`. -/
theorem exists_fundamental_sUnit_of_degree_eq [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {w₁ w₂ : Place k F} (hne : w₁ ≠ w₂)
    (hdeg : w₁.degree = w₂.degree) :
    ∃ ε ∈ ffSUnitSubgroup {w₁, w₂},
      w₁.ord (ε : F) = -(twoPlaceRegulator hF w₁ w₂ : ℤ) ∧
      w₂.ord (ε : F) = (twoPlaceRegulator hF w₁ w₂ : ℤ) ∧
      (∀ u ∈ ffSUnitSubgroup {w₁, w₂},
        ∃! p : kˣ × ℤ, u = Units.map (algebraMap k F).toMonoidHom p.1 * ε ^ p.2) ∧
      (∀ u ∈ ffSUnitSubgroup {w₁, w₂},
        w₁.ord (u : F) = -(twoPlaceRegulator hF w₁ w₂ : ℤ) →
          ∃! c : kˣ, u = Units.map (algebraMap k F).toMonoidHom c * ε) ∧
      (∀ u ∈ ffSUnitSubgroup {w₁, w₂}, (twoPlaceRegulator hF w₁ w₂ : ℤ) ∣ w₁.ord (u : F)) := by
  let R := twoPlaceRegulator hF w₁ w₂
  have hcls : (Place.orderSystem hF).divisorClass
      (R • (WeilDivisor.ofPoint w₂ - WeilDivisor.ofPoint w₁)) = 0 := by
    have h0 : (Place.orderSystem hF).divisorClass
        (R • (WeilDivisor.ofPoint w₁ - WeilDivisor.ofPoint w₂)) = 0 := by
      rw [map_nsmul]
      exact addOrderOf_nsmul_eq_zero _
    have hneg : R • (WeilDivisor.ofPoint w₂ - WeilDivisor.ofPoint w₁) =
        -(R • (WeilDivisor.ofPoint w₁ - WeilDivisor.ofPoint w₂)) := by
      ext P; simp; ring
    rw [hneg, map_neg, h0, neg_zero]
  obtain ⟨ε, hε_div⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp hcls
  have hε_mem : ε ∈ ffSUnitSubgroup ({w₁, w₂} : Finset (Place k F)) := fun P hP ↦ by
    have hP1 : P ≠ w₁ := fun h ↦ hP (by simp [h])
    have hP2 : P ≠ w₂ := fun h ↦ hP (by simp [h])
    rw [← Divisor.coeff_principal hF, hε_div, WeilDivisor.coeff_nsmul, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne hP2, WeilDivisor.coeff_ofPoint_of_ne hP1, sub_self, mul_zero]
  have hord1 : w₁.ord (ε : F) = -(R : ℤ) := by
    rw [← Divisor.coeff_principal hF, hε_div, WeilDivisor.coeff_nsmul, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne hne, WeilDivisor.coeff_ofPoint_self]
    simp
  have hord2 : w₂.ord (ε : F) = (R : ℤ) := by
    rw [ord_snd_eq_neg_ord_fst_of_mem_ffSUnitSubgroup_pair hF hne hdeg hε_mem, hord1, neg_neg]
  let e := fundamentalSUnitMulEquiv hF hex hne hdeg hε_mem hord1
  have hRpos : (0 : ℤ) < R := Int.natCast_pos.mpr (twoPlaceRegulator_pos hF hdeg)
  refine ⟨ε, hε_mem, hord1, hord2, ?_, ?_, fun _ hu ↦
    twoPlaceRegulator_dvd_ord_of_mem_ffSUnitSubgroup_pair hF hne hdeg hu⟩
  · intro u hu
    let p₀ := e.symm ⟨u, hu⟩
    refine ⟨(p₀.1, Multiplicative.toAdd p₀.2),
      (congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)).symm, fun p hp ↦ ?_⟩
    have hp' : (p.1, Multiplicative.ofAdd p.2) = p₀ := by
      simpa [p₀] using congrArg e.symm (show e (p.1, Multiplicative.ofAdd p.2) = ⟨u, hu⟩ from
        Subtype.ext hp.symm)
    exact Prod.ext (congrArg Prod.fst hp')
      (congrArg (fun x : kˣ × Multiplicative ℤ ↦ Multiplicative.toAdd x.2) hp')
  · intro u hu hu_ord
    let p₀ := e.symm ⟨u, hu⟩
    have hu_eq : u = Units.map (algebraMap k F).toMonoidHom p₀.1 *
        ε ^ (Multiplicative.toAdd p₀.2) :=
      (congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)).symm
    have hm1 : Multiplicative.toAdd p₀.2 = 1 := by
      have h1 : w₁.ord (u : F) = -(R : ℤ) * Multiplicative.toAdd p₀.2 := by
        have hval : (u : F) =
            algebraMap k F (p₀.1 : k) * ((ε : F) ^ Multiplicative.toAdd p₀.2) := by
          simpa using congrArg Units.val hu_eq
        rw [hval, w₁.ord_mul ((map_ne_zero_iff _ (algebraMap k F).injective).mpr p₀.1.ne_zero)
          (zpow_ne_zero _ ε.ne_zero),
          w₁.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (p₀.1 : k)), zero_add,
          w₁.ord_zpow, hord1, mul_comm]
      rw [hu_ord] at h1
      exact (mul_left_cancel₀ (neg_ne_zero.mpr hRpos.ne') (by linarith :
        -(R : ℤ) * 1 = -(R : ℤ) * Multiplicative.toAdd p₀.2)).symm
    refine ⟨p₀.1, by simpa [hm1] using hu_eq, fun c hc ↦ ?_⟩
    have heq : e (c, Multiplicative.ofAdd (1 : ℤ)) = ⟨u, hu⟩ :=
      Subtype.ext (by rw [coe_fundamentalSUnitMulEquiv]; simpa using hc.symm)
    have hp' := congrArg e.symm heq
    rw [e.symm_apply_apply] at hp'
    exact congrArg Prod.fst hp'

/-- **Fundamental `S`-unit theorem for two distinct degree-`1` places** (the real quadratic
function field case): exactness of the constant field `k` is automatic from `w₁.degree = 1`. -/
theorem exists_fundamental_sUnit_two_places [Finite k] (hF : IsFunctionField k F)
    {w₁ w₂ : Place k F} (hne : w₁ ≠ w₂) (hw₁ : w₁.degree = 1) (hw₂ : w₂.degree = 1) :
    ∃ ε ∈ ffSUnitSubgroup {w₁, w₂},
      w₁.ord (ε : F) = -(twoPlaceRegulator hF w₁ w₂ : ℤ) ∧
      w₂.ord (ε : F) = (twoPlaceRegulator hF w₁ w₂ : ℤ) ∧
      (∀ u ∈ ffSUnitSubgroup {w₁, w₂},
        ∃! p : kˣ × ℤ, u = Units.map (algebraMap k F).toMonoidHom p.1 * ε ^ p.2) ∧
      (∀ u ∈ ffSUnitSubgroup {w₁, w₂},
        w₁.ord (u : F) = -(twoPlaceRegulator hF w₁ w₂ : ℤ) →
          ∃! c : kˣ, u = Units.map (algebraMap k F).toMonoidHom c * ε) ∧
      (∀ u ∈ ffSUnitSubgroup {w₁, w₂}, (twoPlaceRegulator hF w₁ w₂ : ℤ) ∣ w₁.ord (u : F)) :=
  exists_fundamental_sUnit_of_degree_eq hF (w₁.isIntegrallyClosedIn_of_degree_eq_one hw₁)
    hne (hw₁.trans hw₂.symm)

end TwoPlaces

/-! ### 5. Non-vacuity concrete witnesses on `RatFunc (ZMod 3)` -/

section ConcreteWitness

/-- The place at infinity of `RatFunc (ZMod 3)`. -/
@[expose]
def ratFuncZMod3Infty : Place (ZMod 3) (RatFunc (ZMod 3)) :=
  Place.infty (ZMod 3)

/-- The finite place `(X)` of `RatFunc (ZMod 3)`. -/
@[expose]
def ratFuncZMod3Zero : Place (ZMod 3) (RatFunc (ZMod 3)) :=
  Place.adicOfIrreducible (Polynomial.irreducible_X (R := ZMod 3))

/-- Concrete regulator witness: on `RatFunc (ZMod 3)` at `S = {∞, (X)}`, the divisor `∞ - (X)`
is principal (`div(X⁻¹)`), so `twoPlaceRegulator = 1`. -/
theorem twoPlaceRegulator_ratFunc_zmod3_infty_X :
    twoPlaceRegulator (IsFunctionField.ratFunc (ZMod 3))
      ratFuncZMod3Infty ratFuncZMod3Zero = 1 := by
  have hX : Divisor.principal (IsFunctionField.ratFunc (ZMod 3))
      (Units.mk0 (RatFunc.X : RatFunc (ZMod 3)) RatFunc.X_ne_zero)⁻¹ =
      WeilDivisor.ofPoint ratFuncZMod3Infty - WeilDivisor.ofPoint ratFuncZMod3Zero := by
    rw [Divisor.principal_inv, Divisor.principal_X, neg_sub]; rfl
  have hcls : (Place.orderSystem (IsFunctionField.ratFunc (ZMod 3))).divisorClass
      (WeilDivisor.ofPoint ratFuncZMod3Infty - WeilDivisor.ofPoint ratFuncZMod3Zero) = 0 :=
    (Divisor.divisorClass_eq_zero_iff (IsFunctionField.ratFunc (ZMod 3))).mpr
      ⟨(Units.mk0 (RatFunc.X : RatFunc (ZMod 3)) RatFunc.X_ne_zero)⁻¹, hX⟩
  rw [twoPlaceRegulator_def, hcls, addOrderOf_zero]

/-- Concrete `t = 2` non-vacuity witness on `RatFunc (ZMod 3)` with `S = {∞, (X)}`:
`R = 1`, `X` is a normalized fundamental `S`-unit with `ord_∞(X) = -1` and `ord_{(X)}(X) = 1`,
and `ffSUnitSubgroup {∞, (X)} ≃* (ZMod 3)ˣ × Multiplicative (Fin 1 → ℤ)`. -/
theorem ratFunc_zmod3_X_fundamental_sUnit [DecidableEq (Place (ZMod 3) (RatFunc (ZMod 3)))] :
    let ε := Units.mk0 (RatFunc.X : RatFunc (ZMod 3)) RatFunc.X_ne_zero
    ε ∈ ffSUnitSubgroup {ratFuncZMod3Infty, ratFuncZMod3Zero} ∧
      ratFuncZMod3Infty.ord (ε : RatFunc (ZMod 3)) = -1 ∧
      ratFuncZMod3Zero.ord (ε : RatFunc (ZMod 3)) = 1 ∧
      Nonempty (ffSUnitSubgroup {ratFuncZMod3Infty, ratFuncZMod3Zero} ≃*
        (ZMod 3)ˣ × Multiplicative (Fin 1 → ℤ)) := by
  dsimp only
  set hF := IsFunctionField.ratFunc (ZMod 3)
  set ε := Units.mk0 (RatFunc.X : RatFunc (ZMod 3)) RatFunc.X_ne_zero
  have hne : ratFuncZMod3Infty ≠ ratFuncZMod3Zero :=
    (Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X (R := ZMod 3))).symm
  have hε_mem : ε ∈ ffSUnitSubgroup ({ratFuncZMod3Infty, ratFuncZMod3Zero} :
      Finset (Place (ZMod 3) (RatFunc (ZMod 3)))) := fun P hP ↦ by
    have hP1 : P ≠ ratFuncZMod3Infty := fun h ↦ hP (by simp [h])
    have hP2 : P ≠ ratFuncZMod3Zero := fun h ↦ hP (by simp [h])
    rw [← Divisor.coeff_principal hF, Divisor.principal_X]
    change (WeilDivisor.ofPoint ratFuncZMod3Zero - WeilDivisor.ofPoint ratFuncZMod3Infty).coeff P =
      0
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hP2,
      WeilDivisor.coeff_ofPoint_of_ne hP1, sub_self]
  have hord1 : ratFuncZMod3Infty.ord (ε : RatFunc (ZMod 3)) = -1 := by
    rw [← Divisor.coeff_principal hF, Divisor.principal_X]
    change (WeilDivisor.ofPoint ratFuncZMod3Zero -
      WeilDivisor.ofPoint ratFuncZMod3Infty).coeff ratFuncZMod3Infty = -1
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hne, WeilDivisor.coeff_ofPoint_self]
    norm_num
  have hord2 : ratFuncZMod3Zero.ord (ε : RatFunc (ZMod 3)) = 1 := by
    rw [← Divisor.coeff_principal hF, Divisor.principal_X]
    change (WeilDivisor.ofPoint ratFuncZMod3Zero -
      WeilDivisor.ofPoint ratFuncZMod3Infty).coeff ratFuncZMod3Zero = 1
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne hne.symm]
    norm_num
  have hdeg1 : ratFuncZMod3Infty.degree = 1 := Place.degree_infty (ZMod 3)
  have hdeg2 : ratFuncZMod3Zero.degree = 1 := by
    simp [ratFuncZMod3Zero, Place.degree_adicOfIrreducible]
  have hex : IsIntegrallyClosedIn (ZMod 3) (RatFunc (ZMod 3)) :=
    ratFuncZMod3Infty.isIntegrallyClosedIn_of_degree_eq_one hdeg1
  have hord_reg : ratFuncZMod3Infty.ord (ε : RatFunc (ZMod 3)) =
      -(twoPlaceRegulator hF ratFuncZMod3Infty ratFuncZMod3Zero : ℤ) := by
    rw [twoPlaceRegulator_ratFunc_zmod3_infty_X, Nat.cast_one, hord1]
  exact ⟨hε_mem, hord1, hord2,
    ⟨(fundamentalSUnitMulEquiv hF hex hne (hdeg1.trans hdeg2.symm) hε_mem hord_reg).symm.trans
      ((MulEquiv.refl _).prodCongr (AddEquiv.funUnique (Fin 1) ℤ).symm.toMultiplicative)⟩⟩

/-- Concrete `t = 1` affine-model witness: `(ZMod 3)[X]` has unique infinite place `Place.infty`
in `RatFunc (ZMod 3)`, so `(ZMod 3)[X]ˣ ≃* (ZMod 3)ˣ`. -/
theorem ratFunc_zmod3_poly_units_equiv : Nonempty ((ZMod 3)[X]ˣ ≃* (ZMod 3)ˣ) := by
  have hF := IsFunctionField.ratFunc (ZMod 3)
  have hex : IsIntegrallyClosedIn (ZMod 3) (RatFunc (ZMod 3)) :=
    ratFuncZMod3Infty.isIntegrallyClosedIn_of_degree_eq_one (Place.degree_infty (ZMod 3))
  have hP₀ : ∀ P : Place (ZMod 3) (RatFunc (ZMod 3)),
      (∀ r : (ZMod 3)[X], algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) r ∈ P.integers) ↔
        P ≠ ratFuncZMod3Infty := fun P ↦ by
    rw [← not_iff_not, not_forall, not_ne_iff]
    exact Place.exists_algebraMap_notMem_integers_iff_eq_infty
  exact ⟨unitsEquivConstUnitsOfUniqueInfinitePlace hF hex ratFuncZMod3Infty hP₀⟩

end ConcreteWitness

end PaperLib.FunctionField
