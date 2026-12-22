/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldFormation
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdele
public import TauCeti.NumberTheory.ClassFieldTheory.ClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Reciprocity

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Completion.Extension
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalDegree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap

/-!
# Global Function-Field Artin Map and Unramified Local Compatibility

For a global function field `K / Fq` and an abelian open normal subgroup `V ◁ G_K`, we define the
global Artin map `ffGlobalArtinMap hK hV : FunctionFieldIdeleGroup Fq K →* Gal(classField K V/K)`
from `ffGlobalClassFormation hK` and prove all four clauses of `IsFunctionFieldArtinMap`:
surjectivity, kernel equality, Frobenius compatibility at `ideleDegree z`, and unramified local
Artin-symbol compatibility at every place `P` unramified in `classField K V`.
-/

public section

noncomputable section

open IntermediateField TauCeti.ClassFieldTheory

namespace TauCeti.FunctionField

/-! ### 1. Explicit Artin map on constant-field layers -/

section ConstArtinMap

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

private def constFrobChar (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) :
    Additive (Group.Abelianization (constLayer hK W n hn).Gal) →+ AddCircle (1 : ℚ) := by
  let _ : IsCyclic (constLayer hK W n hn).Gal :=
    ⟨constFrob hK W n hn, mem_zpowers_constFrob hK W n hn⟩
  let _ : CommGroup (constLayer hK W n hn).Gal := IsCyclic.commGroup
  let e : (constLayer hK W n hn).Gal ≃* Multiplicative (ZMod n) :=
    (zmodMulEquivOfGenerator (mem_zpowers_constFrob hK W n hn)
      (by rw [← NormalLayer.degree_eq_natCard_gal, degree_constLayer])).symm
  exact (ZMod.toRatAddCircle n).comp
    (MulEquiv.toAdditiveLeft (Group.Abelianization.equivOfComm.symm.trans e)).toAddMonoidHom

private theorem constFrobChar_constFrob (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    constFrobChar hK W n hn (Additive.ofMul (Group.Abelianization.of (constFrob hK W n hn))) =
      ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  let _ : IsCyclic (constLayer hK W n hn).Gal :=
    ⟨constFrob hK W n hn, mem_zpowers_constFrob hK W n hn⟩
  let _ : CommGroup (constLayer hK W n hn).Gal := IsCyclic.commGroup
  rw [constFrobChar, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.toMultiplicativeRight_symm_apply_apply, toMul_ofMul, MulEquiv.trans_apply,
    Group.Abelianization.equivOfComm_symm_apply, Group.Abelianization.lift_apply_of,
      MonoidHom.id_apply,
    zmodMulEquivOfGenerator_symm_apply_generator]
  simp

private theorem constFrobChar_injective (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (constFrobChar hK W n hn) := by
  let _ : IsCyclic (constLayer hK W n hn).Gal :=
    ⟨constFrob hK W n hn, mem_zpowers_constFrob hK W n hn⟩
  let _ : CommGroup (constLayer hK W n hn).Gal := IsCyclic.commGroup
  let _ : NeZero n := ⟨hn⟩
  exact (ZMod.toRatAddCircle_injective n).comp
    (MulEquiv.toAdditiveLeft (Group.Abelianization.equivOfComm.symm.trans
      (zmodMulEquivOfGenerator (mem_zpowers_constFrob hK W n hn)
        (by rw [← NormalLayer.degree_eq_natCard_gal, degree_constLayer])).symm)).injective

/-- **Artin map on a constant-field layer**: the Artin symbol of `x` in `constLayer hK W n hn`
is `constFrob ^ (deg(x) / d(W))`. -/
theorem artinMap_constLayer (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) (x : (ffGlobalFormation hK).level W) :
    (ffGlobalClassFormation hK).artinMap (constLayer hK W n hn)
        (constGroundCast hK W n hn x) =
      Additive.ofMul (Group.Abelianization.of ((constFrob hK W n hn) ^
        (levelIdeleClassDegree hK W x / (constDeg hK W : ℤ)))) := by
  apply constFrobChar_injective hK W n hn
  rw [← (ffGlobalClassFormation hK).character_artinMap,
    constLayer_artinCharacterCup_eq_constClass hK W n hn _ (constFrobChar_constFrob hK W n hn),
    ffGlobalClassFormation_inv_constClass, map_zpow, ofMul_zpow, map_zsmul,
    constFrobChar_constFrob, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  congr 1
  obtain ⟨k, hk⟩ := constDeg_dvd_levelIdeleClassDegree hK W x
  have hd : ((constDeg hK W : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (constDeg_ne_zero hK W)
  have hdZ : (constDeg hK W : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (constDeg_ne_zero hK W)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [hk, Int.mul_ediv_cancel_left k hdZ]
  push_cast; field_simp

end ConstArtinMap

/-! ### 2. Global Artin map on abelian class fields and Clauses 1–3 -/

section GlobalArtinMap

variable {Fq K : Type} [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

/-- The global Artin homomorphism `𝔸_Kˣ →* Gal(classField K V / K)` attached to an abelian
open normal subgroup `V ◁ G_K`. -/
def ffGlobalArtinMap (hK : IsFunctionField Fq K) {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    (hV : V.IsAbelianClassFieldLayer) :
    FunctionFieldIdeleGroup Fq K →* (classField K V ≃ₐ[K] classField K V) where
  toFun a := (galClassFieldEquiv V).symm
    (((ffGlobalClassFormation hK).abelianArtinMap hV
      (ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK)))).toMul)
  map_one' := by
    change (galClassFieldEquiv V).symm (((ffGlobalClassFormation hK).abelianArtinMap hV
      (ffGlobalGroundEquiv hK (.ofMul (1 : FunctionFieldIdeleClassGroup hK)))).toMul) = 1
    simp
  map_mul' a b := by
    change (galClassFieldEquiv V).symm (((ffGlobalClassFormation hK).abelianArtinMap hV
      (ffGlobalGroundEquiv hK (.ofMul
        ((a : FunctionFieldIdeleClassGroup hK) * (b : FunctionFieldIdeleClassGroup hK))))).toMul)
      = _
    rw [ofMul_mul, map_add, map_add, toMul_add, map_mul]

/-- Clause 1: `ffGlobalArtinMap` is surjective onto `Gal(classField K V / K)`. -/
theorem surjective_ffGlobalArtinMap (hK : IsFunctionField Fq K)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hV : V.IsAbelianClassFieldLayer) :
    Function.Surjective (ffGlobalArtinMap hK hV) := by
  intro σ
  obtain ⟨y, hy⟩ := (ffGlobalClassFormation hK).surjective_abelianArtinMap hV
    (Additive.ofMul (galClassFieldEquiv V σ))
  obtain ⟨c, rfl⟩ := (ffGlobalGroundEquiv hK).surjective y
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  have hc : Additive.ofMul (a : FunctionFieldIdeleClassGroup hK) = c := by
    rw [ha, ofMul_toMul]
  refine ⟨a, ?_⟩
  change (galClassFieldEquiv V).symm (((ffGlobalClassFormation hK).abelianArtinMap hV _).toMul) = σ
  rw [hc, hy, toMul_ofMul, MulEquiv.symm_apply_apply]

/-- Clause 2: an idele lies in `ker (ffGlobalArtinMap hK hV)` iff its idele class lies in the
norm subgroup of `V`. -/
theorem mem_ker_ffGlobalArtinMap_iff (hK : IsFunctionField Fq K)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hV : V.IsAbelianClassFieldLayer)
    (a : FunctionFieldIdeleGroup Fq K) :
    a ∈ (ffGlobalArtinMap hK hV).ker ↔
      ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK)) ∈
        (ffGlobalFormation hK).normSubgroup V := by
  rw [MonoidHom.mem_ker]
  change (galClassFieldEquiv V).symm (((ffGlobalClassFormation hK).abelianArtinMap hV _).toMul) = 1
    ↔ _
  rw [MulEquiv.map_eq_one_iff, ← toMul_zero, Additive.toMul.injective.eq_iff,
    (ffGlobalClassFormation hK).abelianArtinMap_eq_zero_iff hV]

/-- Naturality of `ffGlobalArtinMap` along an inclusion `U ≤ V` of abelian open normal
subgroups. -/
theorem restrictNormal_ffGlobalArtinMap (hK : IsFunctionField Fq K)
    {U V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hU : U.IsAbelianClassFieldLayer)
    (hUV : U ≤ V) (a : FunctionFieldIdeleGroup Fq K) (x : classField K V) :
    ((ffGlobalArtinMap hK hU a ⟨x.val, (classField_le_classField_iff K U V).2 hUV x.property⟩ :
        classField K U) : SeparableClosure K) =
      ((ffGlobalArtinMap hK (hU.mono hUV) a x : classField K V) : SeparableClosure K) := by
  dsimp only [ffGlobalArtinMap, MonoidHom.coe_mk, OneHom.coe_mk]
  set γ := ((ffGlobalClassFormation hK).abelianArtinMap hU
    (ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK)))).toMul
  have hγV : ((ffGlobalClassFormation hK).abelianArtinMap (hU.mono hUV)
      (ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK)))).toMul =
      (LayerRefinement.ofOpenNormal hUV).galHom γ :=
    ((ffGlobalClassFormation hK).galHom_abelianArtinMap hU hUV _).symm
  rw [hγV]
  induction γ using QuotientGroup.induction_on with
  | H u =>
    rw [LayerRefinement.galHom_mk, coe_galClassFieldEquiv_symm_apply,
      coe_galClassFieldEquiv_symm_apply]
    rfl

omit [Fintype Fq] in
private theorem constDeg_top_eq [Finite Fq] (hK : IsFunctionField Fq K) :
    constDeg hK ⊤ = Module.finrank Fq (algebraicClosure Fq K) := by
  let e : K ≃ₐ[Fq] fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup :=
    AlgEquiv.ofCommutes
      { toFun := fun x ↦ ⟨algebraMap K (SeparableClosure K) x, fun σ ↦ σ.val.commutes x⟩
        invFun := fun y ↦
          (IntermediateField.mem_bot.1 (TauCeti.fixedField_toSubgroup_top K ▸ y.property)).choose
        left_inv := fun x ↦ (algebraMap K (SeparableClosure K)).injective
          (IntermediateField.mem_bot.1
            (TauCeti.fixedField_toSubgroup_top K ▸
              (⟨algebraMap K (SeparableClosure K) x, fun σ ↦ σ.val.commutes x⟩ :
                fixedField (⊤ : OpenSubgroup
                    (AbsoluteGaloisGroup K)).toSubgroup).property)).choose_spec
        right_inv := fun y ↦ Subtype.ext (IntermediateField.mem_bot.1
          (TauCeti.fixedField_toSubgroup_top K ▸ y.property)).choose_spec
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      (fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply Fq K _ c).symm)
  let eC : algebraicClosure Fq K ≃ constSubfield Fq K (constDeg hK ⊤) :=
    Equiv.ofBijective
      (fun c ↦ ⟨(e c.val : SeparableClosure K),
        (mem_constSubfield_constDeg_iff hK ⊤ _).2
          ⟨⟨e c.val, mem_algebraicClosure_iff.2
            ((mem_algebraicClosure_iff.1 c.property).algHom e.toAlgHom)⟩, rfl⟩⟩)
      ⟨fun a b hab ↦ Subtype.ext (e.injective (Subtype.ext
        (congrArg (Subtype.val : constSubfield Fq K (constDeg hK ⊤) → _) hab))),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨y, hy⟩ := (mem_constSubfield_constDeg_iff hK ⊤ x).1 hx
         refine ⟨⟨e.symm y.val, mem_algebraicClosure_iff.2
           ((mem_algebraicClosure_iff.1 y.property).algHom e.symm.toAlgHom)⟩,
           Subtype.ext (by simp [hy])⟩⟩
  have _ : FiniteDimensional Fq (algebraicClosure Fq K) := hK.finiteDimensional_algebraicClosure
  have hcard : Nat.card (algebraicClosure Fq K) =
      Nat.card (constSubfield Fq K (constDeg hK ⊤)) := Nat.card_congr eC
  rw [Module.natCard_eq_pow_finrank (K := Fq),
    natCard_constSubfield (constDeg_ne_zero hK ⊤)] at hcard
  exact (Nat.pow_right_injective (Finite.one_lt_card (α := Fq)) hcard).symm

omit [Fintype Fq] in
private theorem constDeg_eq_finrank_algebraicClosure [Finite Fq] (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) :
    constDeg hK W = Module.finrank Fq (algebraicClosure Fq (fixedField W.toSubgroup)) := by
  let E := fixedField W.toSubgroup
  let eC : algebraicClosure Fq E ≃ constSubfield Fq K (constDeg hK W) :=
    Equiv.ofBijective
      (fun c ↦ ⟨(c.val : SeparableClosure K),
        (mem_constSubfield_constDeg_iff hK W _).2 ⟨c, rfl⟩⟩)
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : constSubfield Fq K (constDeg hK W) → SeparableClosure K) hab)),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨y, hy⟩ := (mem_constSubfield_constDeg_iff hK W x).1 hx
         exact ⟨y, Subtype.ext hy⟩⟩
  have hE : IsFunctionField Fq E := hK.finite_extension (E := E)
  have _ : FiniteDimensional Fq (algebraicClosure Fq E) := hE.finiteDimensional_algebraicClosure
  have hcard : Nat.card (algebraicClosure Fq E) =
      Nat.card (constSubfield Fq K (constDeg hK W)) := Nat.card_congr eC
  rw [Module.natCard_eq_pow_finrank (K := Fq),
    natCard_constSubfield (constDeg_ne_zero hK W)] at hcard
  exact (Nat.pow_right_injective (Finite.one_lt_card (α := Fq)) hcard).symm

omit [Fintype Fq] in
private theorem levelIdeleClassDegree_ffIdeleClassLevelEquiv_of_eq
    (hK : IsFunctionField Fq K) {W : OpenSubgroup (AbsoluteGaloisGroup K)}
    {F : IntermediateField K (SeparableClosure K)} [FiniteDimensional K F]
    (hF : fixedField W.toSubgroup = F)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := F))) :
    levelIdeleClassDegree hK W (ffIdeleClassLevelEquiv hK hF (.ofMul c)) =
      ideleClassDegree (hK.finite_extension (E := F)) (.ofMul c) := by
  subst hF; exact levelIdeleClassDegree_ffIdeleClassLevelEquiv hK W c

omit [Fintype Fq] in
private theorem levelIdeleClassDegree_groundEquiv [Finite Fq] (hK : IsFunctionField Fq K)
    (a : FunctionFieldIdeleGroup Fq K) :
    levelIdeleClassDegree hK ⊤
        (ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK))) =
      ideleDegree a := by
  let B : IntermediateField K (SeparableClosure K) :=
    ((⊥ : FiniteGaloisIntermediateField K (SeparableClosure K)) :
      IntermediateField K (SeparableClosure K))
  have hB : fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup = B :=
    TauCeti.fixedField_toSubgroup_top K
  have h1 : ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK)) =
      ffIdeleClassLevelEquiv hK (E := B) hB
        (.ofMul (ffIdeleExtension Fq K B a : FunctionFieldIdeleClassGroup _)) := by
    apply Subtype.ext
    rw [ffGlobalGroundEquiv_mk, ffIdeleClassLevelEquiv_mk,
      ffIdeleCoeffOfIntermediateField_coe
        (⊥ : FiniteGaloisIntermediateField K (SeparableClosure K))]
  rw [h1, levelIdeleClassDegree_ffIdeleClassLevelEquiv_of_eq hK hB, ideleClassDegree_mk,
    ideleDegree_ffIdeleExtension hK]
  have hbot : Module.finrank K B = 1 := IntermediateField.finrank_bot
  rw [hbot, Nat.cast_one, one_mul]

private theorem abel_eq_of_ofMul_of_eq {G : Type*} [Group G] [IsMulCommutative G] {a b : G}
    (h : Additive.ofMul (Group.Abelianization.of a) =
      Additive.ofMul (Group.Abelianization.of b)) : a = b := by
  have hcomm : commutator G ≤ ⊥ :=
    Subgroup.commutator_le.2 fun x _ y _ ↦ by
      rw [Subgroup.mem_bot, commutatorElement_def, IsMulCommutative.is_comm.comm x y,
        mul_assoc y x x⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  have h1 : a⁻¹ * b ∈ commutator G :=
    (QuotientGroup.eq (s := commutator G)).1 (Additive.ofMul.injective h)
  exact inv_mul_eq_one.1 (Subgroup.mem_bot.1 (hcomm h1))

omit [Fintype Fq] in
private theorem mem_constSubfield_of_algebraicClosure_classField [Finite Fq]
    (hK : IsFunctionField Fq K) (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (a : algebraicClosure Fq (classField K V)) :
    (a.val : SeparableClosure K) ∈ constSubfield Fq K (constDeg hK V.toOpenSubgroup) := by
  have hcf : classField K V = fixedField V.toOpenSubgroup.toSubgroup := by
    rw [← fixedField_top_ofOpenNormal_eq_classField V, NormalLayer.top_ofOpenNormal]
  let e := IntermediateField.equivOfEq hcf
  refine (mem_constSubfield_constDeg_iff hK V.toOpenSubgroup _).2
    ⟨⟨e a.val, mem_algebraicClosure_iff.2
      ((mem_algebraicClosure_iff.1 a.property).algHom (e.restrictScalars Fq).toAlgHom)⟩, rfl⟩

private theorem constFrob_zpow_apply_algebraicClosure (hK : IsFunctionField Fq K)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} {n : ℕ} (hn : n ≠ 0)
    (hmul : constDeg hK ⊤ * n = constDeg hK V.toOpenSubgroup)
    {f : (constLayer hK ⊤ n hn).ground}
    (hf : QuotientGroup.mk f = constFrob hK ⊤ n hn)
    (k : ℤ) (c : algebraicClosure Fq (classField K V)) :
    ((((constantFieldFrobenius Fq (classField K V)) ^ ((constDeg hK ⊤ : ℤ) * k)) c :
        classField K V) : SeparableClosure K) =
      (((f : AbsoluteGaloisGroup K) ^ k) (c.val : SeparableClosure K)) := by
  let dK := constDeg hK ⊤
  have hf_step : ∀ a : algebraicClosure Fq (classField K V),
      (((constantFieldFrobenius Fq (classField K V) ^ dK) a : classField K V) :
        SeparableClosure K) = (f : AbsoluteGaloisGroup K) (a.val : SeparableClosure K) := by
    intro a
    have hcm : (a.val : SeparableClosure K) ∈ constSubfield Fq K (dK * n) :=
      hmul.symm ▸ mem_constSubfield_of_algebraicClosure_classField hK V a
    rw [constFrob_apply_constSubfield hK ⊤ n hn hf hcm]
    have hpow : ∀ (m : ℕ) (b : algebraicClosure Fq (classField K V)),
        ((((constantFieldFrobenius Fq (classField K V)) ^ m) b : classField K V) :
          SeparableClosure K) = (b.val : SeparableClosure K) ^ (Nat.card Fq ^ m) := by
      intro m; induction m with
      | zero => intro b; simp
      | succ m ih =>
        intro b
        rw [pow_succ', AlgEquiv.mul_apply, constantFieldFrobenius_apply, SubmonoidClass.coe_pow,
          IntermediateField.coe_pow, ih, ← pow_mul, pow_succ, Nat.card_eq_fintype_card]
    exact hpow dK a
  have hf_zpow_pos : ∀ (m : ℕ) (a : algebraicClosure Fq (classField K V)),
      ((((constantFieldFrobenius Fq (classField K V)) ^ (dK * m)) a : classField K V) :
        SeparableClosure K) =
        (((f : AbsoluteGaloisGroup K) ^ m) (a.val : SeparableClosure K)) := by
    intro m; induction m with
    | zero => intro a; simp
    | succ m ih =>
      intro a
      rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, pow_succ, AlgEquiv.mul_apply,
        ← hf_step a, ih]
  induction k using Int.induction_on generalizing c with
  | zero => simp
  | succ m _ =>
    have hmul_pos : (constDeg hK ⊤ : ℤ) * ((m : ℤ) + 1) = ((dK * (m + 1) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hmul_pos, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast]
    exact hf_zpow_pos (m + 1) c
  | pred m _ =>
    let Frob := constantFieldFrobenius Fq (classField K V)
    have hpos := hf_zpow_pos (m + 1) ((Frob ^ (-((dK * (m + 1) : ℕ) : ℤ))) c)
    have hmul_neg : (constDeg hK ⊤ : ℤ) * (-(m : ℤ) - 1) = -((dK * (m + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul_neg, show (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring]
    have h1 : (Frob ^ (dK * (m + 1))) ((Frob ^ (-((dK * (m + 1) : ℕ) : ℤ))) c) = c := by
      rw [← zpow_natCast, ← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        AlgEquiv.one_apply]
    rw [h1] at hpos
    have h2 := congrArg ((f : AbsoluteGaloisGroup K) ^ (m + 1)).symm hpos
    rw [AlgEquiv.symm_apply_apply] at h2
    conv_rhs => rw [zpow_neg, zpow_natCast]
    exact h2.symm

omit [Fintype Fq] in
private theorem isFrobeniusCompatibleAtDeg_const_act [Finite Fq] (hK : IsFunctionField Fq K)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hV : V.IsAbelianClassFieldLayer)
    {n : ℕ} (hn : n ≠ 0) (hmul : constDeg hK ⊤ * n = constDeg hK V.toOpenSubgroup)
    (x0 : (ffGlobalFormation hK).level ⊤)
    (u : (NormalLayer.ofOpenNormal V).ground)
    (hu : QuotientGroup.mk u = ((ffGlobalClassFormation hK).abelianArtinMap hV x0).toMul)
    (f : (constLayer hK ⊤ n hn).ground)
    (hf : QuotientGroup.mk f = constFrob hK ⊤ n hn) :
    ∀ c ∈ constSubfield Fq K (constDeg hK V.toOpenSubgroup),
      (u : AbsoluteGaloisGroup K) c =
        ((f : AbsoluteGaloisGroup K) ^
          (levelIdeleClassDegree hK ⊤ x0 / (constDeg hK ⊤ : ℤ))) c := by
  have htop_le : (NormalLayer.ofOpenNormal V).top ≤ (constLayer hK ⊤ n hn).top := by
    intro g hg
    rw [NormalLayer.top_ofOpenNormal] at hg
    refine ⟨trivial,
      (mem_constSubgroup_iff (mul_ne_zero (constDeg_ne_zero hK ⊤) hn)).2 fun x hx ↦ ?_⟩
    exact (constSubfield_constDeg_le_fixedField hK V.toOpenSubgroup (hmul ▸ hx)) ⟨g, hg⟩
  let T : LayerRefinement (constLayer hK ⊤ n hn) (NormalLayer.ofOpenNormal V) :=
    ⟨(NormalLayer.ground_ofOpenNormal V).symm, htop_le⟩
  have hquot := (ffGlobalClassFormation hK).artinMap_quotient T (constGroundCast hK ⊤ n hn x0)
  rw [artinMap_constLayer hK ⊤ n hn x0] at hquot
  have hx_eq : T.groundEquiv (ffGlobalFormation hK) (constGroundCast hK ⊤ n hn x0) =
      NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK) V x0 := by
    apply Subtype.ext
    rw [LayerRefinement.groundEquiv_apply_coe, NormalLayer.groundEquivOfOpenNormal_apply_coe]
    rfl
  rw [hx_eq, ← (ffGlobalClassFormation hK).ofMul_of_abelianArtinMap hV x0, ← hu,
    LayerRefinement.quotientHom_of, LayerRefinement.galHom_mk] at hquot
  have hq_eq : (QuotientGroup.mk (Subgroup.inclusion T.same_ground_toSubgroup.ge u) :
      (constLayer hK ⊤ n hn).Gal) =
      (constFrob hK ⊤ n hn) ^ (levelIdeleClassDegree hK ⊤ x0 / (constDeg hK ⊤ : ℤ)) := by
    have hcyc : IsCyclic (constLayer hK ⊤ n hn).Gal :=
      ⟨constFrob hK ⊤ n hn, mem_zpowers_constFrob hK ⊤ n hn⟩
    have _ : IsMulCommutative (constLayer hK ⊤ n hn).Gal :=
      ⟨⟨@CommGroup.mul_comm _ (@IsCyclic.commGroup _ _ hcyc)⟩⟩
    exact abel_eq_of_ofMul_of_eq hquot.symm
  have hdiff : (QuotientGroup.mk (Subgroup.inclusion T.same_ground_toSubgroup.ge u) :
      (constLayer hK ⊤ n hn).Gal) =
      QuotientGroup.mk (f ^ (levelIdeleClassDegree hK ⊤ x0 / (constDeg hK ⊤ : ℤ))) := by
    rw [QuotientGroup.mk_zpow, hf]; exact hq_eq
  have hker : (u : AbsoluteGaloisGroup K)⁻¹ *
      ((f : AbsoluteGaloisGroup K) ^
        (levelIdeleClassDegree hK ⊤ x0 / (constDeg hK ⊤ : ℤ))) ∈
      (constLayer hK ⊤ n hn).top := by
    have hmem := (QuotientGroup.eq (s := (constLayer hK ⊤ n hn).relativeTop)).1 hdiff
    exact Subgroup.mem_subgroupOf.1 hmem
  intro c hc
  have hfix := (mem_constSubgroup_iff (mul_ne_zero (constDeg_ne_zero hK ⊤) hn)).1 hker.2 c
    (hmul.symm ▸ hc)
  change (u : AbsoluteGaloisGroup K)⁻¹ (((f : AbsoluteGaloisGroup K) ^
    (levelIdeleClassDegree hK ⊤ x0 / (constDeg hK ⊤ : ℤ))) c) = c at hfix
  have := congrArg (u : AbsoluteGaloisGroup K) hfix
  simpa [AlgEquiv.apply_symm_apply] using this.symm

/-- Clause 3: `ffGlobalArtinMap hK hV z` is Frobenius-compatible at `ideleDegree z`. -/
theorem isFrobeniusCompatibleAtDeg_ffGlobalArtinMap (hK : IsFunctionField Fq K)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hV : V.IsAbelianClassFieldLayer)
    (z : FunctionFieldIdeleGroup Fq K) :
    IsFrobeniusCompatibleAtDeg Fq K (classField K V)
      (ffGlobalArtinMap hK hV z) (ideleDegree z) := by
  have hdvd : constDeg hK ⊤ ∣ constDeg hK V.toOpenSubgroup :=
    constDeg_dvd_of_le hK (le_top : V.toOpenSubgroup ≤ ⊤)
  obtain ⟨n, hmul⟩ := hdvd
  have hmul' : constDeg hK ⊤ * n = constDeg hK V.toOpenSubgroup := hmul.symm
  have hn : n ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul'; exact constDeg_ne_zero hK V.toOpenSubgroup hmul'.symm
  let x0 := ffGlobalGroundEquiv hK (.ofMul (z : FunctionFieldIdeleClassGroup hK))
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective
    ((ffGlobalClassFormation hK).abelianArtinMap hV x0).toMul
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (constFrob hK ⊤ n hn)
  have hu_mem := isFrobeniusCompatibleAtDeg_const_act hK hV hn hmul' x0 u hu f hf
  rw [isFrobeniusCompatibleAtDeg_iff]
  ext c
  have hcm := mem_constSubfield_of_algebraicClosure_classField hK V c
  have hleft : ((galRestrictConstantField Fq K (classField K V) (ffGlobalArtinMap hK hV z) c :
      classField K V) : SeparableClosure K) =
      (u : AbsoluteGaloisGroup K) (c.val : SeparableClosure K) := by
    rw [galRestrictConstantField_apply_coe]
    change ((galClassFieldEquiv V).symm
      (((ffGlobalClassFormation hK).abelianArtinMap hV x0).toMul) c.val : SeparableClosure K) = _
    rw [← hu, coe_galClassFieldEquiv_symm_apply]
  have hdiv : (constDeg hK ⊤ : ℤ) *
      (levelIdeleClassDegree hK ⊤ x0 / (constDeg hK ⊤ : ℤ)) = ideleDegree z := by
    rw [Int.mul_ediv_cancel' (constDeg_dvd_levelIdeleClassDegree hK ⊤ x0),
      levelIdeleClassDegree_groundEquiv]
  rw [hleft, hu_mem _ hcm, ← constFrob_zpow_apply_algebraicClosure hK hn hmul' hf _ c, hdiv]

end GlobalArtinMap

/-! ### 3. Unramified local Artin-symbol compatibility (Clause 4) -/

section UnramifiedCompatibility

variable {Fq K : Type} [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

omit [Fintype Fq] in
/-- Root-counting helper: any element of the decomposition group of `Q_M` over `F₀` fixes
`constSubfield Fq K ((Q_M.restrict Fq F₀).degree)` pointwise inside `M`. -/
private theorem decompositionSubgroup_fix_constSubfield [Finite Fq]
    {F₀ : Type} [Field F₀] [Algebra Fq F₀]
    {M : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K M] [Algebra F₀ M] [IsScalarTower Fq F₀ M]
    [Algebra.IsIntegral F₀ M] [IsScalarTower Fq Fq M]
    (hK : IsFunctionField Fq K) (hF₀ : IsFunctionField Fq F₀)
    (Q_M : Place Fq M)
    (σ : M ≃ₐ[F₀] M) (hσ_dec : σ ∈ Q_M.integers.decompositionSubgroup F₀)
    (m : ℕ) (hm : (Q_M.restrict Fq F₀).degree = m)
    (hcm : constSubfield Fq K m ≤ M.toSubfield)
    (c : SeparableClosure K) (hc : c ∈ constSubfield Fq K m) :
    σ ⟨c, hcm hc⟩ = ⟨c, hcm hc⟩ := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let P₀ : Place Fq F₀ := Q_M.restrict Fq F₀
  have hM : IsFunctionField Fq M := hK.finite_extension (E := M)
  have _ : FiniteDimensional Fq P₀.ResidueField := P₀.finiteDimensional_residueField hF₀
  have _ : FiniteDimensional Fq Q_M.ResidueField := Q_M.finiteDimensional_residueField hM
  let _ : Fintype P₀.ResidueField := @Fintype.ofFinite _ (Module.finite_of_finite Fq)
  let _ : Fintype Q_M.ResidueField := @Fintype.ofFinite _ (Module.finite_of_finite Fq)
  let qm : ℕ := Fintype.card Fq ^ m
  have hm_pos : 0 < m := hm ▸ P₀.one_le_degree_of_isFunctionField hF₀
  have hqm_gt : 1 < qm := Nat.one_lt_pow hm_pos.ne' Fintype.one_lt_card
  have hcard_P₀ : Fintype.card P₀.ResidueField = qm := by
    rw [Module.card_eq_pow_finrank (K := Fq) (V := P₀.ResidueField),
      ← Place.degree_eq_finrank, hm]
  let ι : P₀.ResidueField →+* Q_M.ResidueField := algebraMap P₀.ResidueField Q_M.ResidueField
  let f : Polynomial Q_M.ResidueField := Polynomial.X ^ qm - Polynomial.X
  have hf_deg : f.natDegree = qm := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqm_gt),
      Polynomial.natDegree_X_pow]
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  let cM : M := ⟨c, hcm hc⟩
  have hc_pow : cM ^ qm = cM := Subtype.ext (by
    simpa [cM, qm, Nat.card_eq_fintype_card] using mem_constSubfield_iff.1 hc)
  have hc_alg : IsAlgebraic Fq cM :=
    ⟨Polynomial.X ^ qm - Polynomial.X, Polynomial.X_pow_sub_X_ne_zero hqm_gt, by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X] using sub_eq_zero.2 hc_pow⟩
  have hc_int : cM ∈ Q_M.integers :=
    Q_M.mem_integers_of_mem_algebraicClosure (mem_algebraicClosure_iff.2 hc_alg)
  let cInt : Q_M.integers := ⟨cM, hc_int⟩
  let r : Q_M.ResidueField := IsLocalRing.residue Q_M.integers cInt
  have hr_root : r ∈ f.roots := (Polynomial.mem_roots hf_ne).2 <| by
    simp only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow]; exact congrArg (IsLocalRing.residue Q_M.integers) (Subtype.ext hc_pow)
  let S : Finset Q_M.ResidueField := Finset.univ.image ι
  have hS_card : S.card = qm := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, hcard_P₀]
  have hS_sub : S.val ⊆ f.roots := fun y hy ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hy)
    exact (Polynomial.mem_roots hf_ne).2 <| by
      simp only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero, ← map_pow, ← hcard_P₀, FiniteField.pow_card]
  have hle : S.val ≤ f.roots := (Multiset.le_iff_subset S.nodup).2 hS_sub
  have hcard_roots : f.roots.card ≤ S.val.card :=
    (Polynomial.card_roots' f).trans
      (hf_deg.le.trans (by rw [← Finset.card_def]; exact hS_card.ge))
  have hroots_eq : f.roots = S.val := (Multiset.eq_of_le_of_card_le hle hcard_roots).symm
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.1 (Finset.mem_def.2 (hroots_eq ▸ hr_root))
  have hres_fix : Place.residueAut F₀ Q_M ⟨σ, hσ_dec⟩ r = r := by
    rw [← hr₀]; exact (Place.residueAut F₀ Q_M ⟨σ, hσ_dec⟩).commutes r₀
  let cImg : Q_M.integers := (⟨σ, hσ_dec⟩ : Q_M.integers.decompositionSubgroup F₀) • cInt
  have hres_sub : IsLocalRing.residue Q_M.integers (cImg - cInt) = 0 := by
    rw [RingHom.map_sub, ← Place.residueAut_residue F₀ Q_M ⟨σ, hσ_dec⟩ cInt,
      hres_fix, sub_self]
  have hval_lt : Q_M.valuation (σ cM - cM) < 1 := by
    have h1 := Q_M.residue_eq_zero_iff_valuation_lt_one.1 hres_sub
    have h2 : ((cImg - cInt : Q_M.integers) : M) = σ cM - cM := rfl
    rwa [h2] at h1
  have hsub_alg : IsAlgebraic Fq (σ cM - cM) :=
    mem_algebraicClosure_iff.1 <| (algebraicClosure Fq M).sub_mem
      (mem_algebraicClosure_iff.2 (hc_alg.algHom (σ.restrictScalars Fq).toAlgHom))
      (mem_algebraicClosure_iff.2 hc_alg)
  by_contra hne
  exact lt_irrefl 1 (Q_M.valuation_eq_one_of_isAlgebraic hsub_alg (sub_ne_zero.2 hne) ▸ hval_lt)

omit [Fintype Fq] in
private theorem isAbelianClassFieldLayer_constSubgroup [Finite Fq] (hK : IsFunctionField Fq K)
    {n : ℕ} (hn : n ≠ 0) (hdvd : constDeg hK ⊤ ∣ n) :
    (constSubgroup Fq K n hn).IsAbelianClassFieldLayer := by
  let m := n / constDeg hK ⊤
  have hmul : constDeg hK ⊤ * m = n := Nat.mul_div_cancel' hdvd
  have hm : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; exact hn hmul.symm
  have htop : (constLayer hK ⊤ m hm).top = (constSubgroup Fq K n hn).toOpenSubgroup := by
    ext g; simp only [top_constLayer, OpenSubgroup.mem_inf, OpenSubgroup.mem_top, true_and]
    rw [show constSubgroup Fq K (constDeg hK ⊤ * m) (mul_ne_zero (constDeg_ne_zero hK ⊤) hm) =
        constSubgroup Fq K n hn by congr 1]
  have hlayer : constLayer hK ⊤ m hm = NormalLayer.ofOpenNormal (constSubgroup Fq K n hn) := by
    have hgr : (constLayer hK ⊤ m hm).ground =
        (NormalLayer.ofOpenNormal (constSubgroup Fq K n hn)).ground :=
      (NormalLayer.ground_ofOpenNormal _).symm
    have htop' : (constLayer hK ⊤ m hm).top =
        (NormalLayer.ofOpenNormal (constSubgroup Fq K n hn)).top :=
      htop.trans (NormalLayer.top_ofOpenNormal _).symm
    cases h1 : constLayer hK ⊤ m hm
    cases h2 : NormalLayer.ofOpenNormal (constSubgroup Fq K n hn)
    simp only [h1, h2] at hgr htop'
    subst hgr; subst htop'; rfl
  have _ : IsCyclic (constLayer hK ⊤ m hm).Gal :=
    ⟨constFrob hK ⊤ m hm, mem_zpowers_constFrob hK ⊤ m hm⟩
  have hcomm : IsMulCommutative (constLayer hK ⊤ m hm).Gal :=
    let _ := IsCyclic.commGroup (α := (constLayer hK ⊤ m hm).Gal); inferInstance
  have _ : IsMulCommutative (NormalLayer.ofOpenNormal (constSubgroup Fq K n hn)).Gal :=
    hlayer ▸ hcomm
  rw [(constSubgroup Fq K n hn).isAbelianClassFieldLayer_iff_isMulCommutative]
  exact (NormalLayer.galOfOpenNormalEquiv (constSubgroup Fq K n hn)).surjective.isMulCommutative

/-- Predicate that a place `P` of `K / Fq` is unramified in a finite intermediate field `E` of
`Kˢ / K`. -/
abbrev IsUnramifiedIn (P : Place Fq K) (E : IntermediateField K (SeparableClosure K)) : Prop :=
  let _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  P.IsUnramified (k' := Fq) (F' := E)

omit [Fintype Fq] in
/-- Decomposition-field open subgroup `W_Z ≤ G_K` associated to a place `Q_M` of
`classField K W_M`. -/
private def decompOpenSubgroup {W_M : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    (Q_M : Place Fq (classField K W_M)) : OpenSubgroup (AbsoluteGaloisGroup K) :=
  let E_Z : IntermediateField K (SeparableClosure K) :=
    (Place.decompositionField K Q_M).map (classField K W_M).val
  have _ : FiniteDimensional K E_Z :=
    Module.Finite.equiv
      ((Place.decompositionField K Q_M).equivMap (classField K W_M).val).toLinearEquiv
  ⟨E_Z.fixingSubgroup, (InfiniteGalois.isOpen_iff_finite E_Z).2 inferInstance⟩

omit [Fintype Fq] in
private theorem mem_decompOpenSubgroup_iff {W_M : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    (Q_M : Place Fq (classField K W_M)) {g : AbsoluteGaloisGroup K} :
    g ∈ decompOpenSubgroup Q_M ↔
      g ∈ ((Place.decompositionField K Q_M).map (classField K W_M).val).fixingSubgroup :=
  Iff.rfl

omit [Fintype Fq] in
private theorem fixedField_decompOpenSubgroup {W_M : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    (Q_M : Place Fq (classField K W_M)) :
    fixedField (decompOpenSubgroup Q_M).toSubgroup =
      (Place.decompositionField K Q_M).map (classField K W_M).val :=
  InfiniteGalois.fixedField_fixingSubgroup _

omit [Fintype Fq] in
/-- Step 1 of unramified local Artin compatibility: in `M = L · constField nQ`, the place `Q_M`
above `Q` splits completely over `L`, hence stays unramified of relative degree `f` over `K`. -/
private theorem unramified_split_in_const_inf [Finite Fq] (hK : IsFunctionField Fq K)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} {P : Place Fq K}
    [IsScalarTower Fq Fq (classField K V)]
    (hPunram : IsUnramifiedIn P (classField K V))
    (Q : Place Fq (classField K V)) (hQ : Q.restrict Fq K = P)
    {nQ : ℕ} (hnQ_def : nQ = Q.degree) (hnQ : nQ ≠ 0)
    [Algebra (classField K V) (classField K (V ⊓ constSubgroup Fq K nQ hnQ))]
    [IsScalarTower Fq (classField K V) (classField K (V ⊓ constSubgroup Fq K nQ hnQ))]
    [IsScalarTower K (classField K V) (classField K (V ⊓ constSubgroup Fq K nQ hnQ))]
    [FiniteDimensional (classField K V) (classField K (V ⊓ constSubgroup Fq K nQ hnQ))]
    [Algebra.IsIntegral (classField K V) (classField K (V ⊓ constSubgroup Fq K nQ hnQ))]
    [IsScalarTower Fq Fq (classField K (V ⊓ constSubgroup Fq K nQ hnQ))]
    (hAlg : ∀ x : classField K V,
      (algebraMap (classField K V) (classField K (V ⊓ constSubgroup Fq K nQ hnQ)) x :
        SeparableClosure K) = x.val)
    (Q_M : Place Fq (classField K (V ⊓ constSubgroup Fq K nQ hnQ)))
    (hQ_ML : Q_M.restrict Fq (classField K V) = Q) :
    Q_M.restrict Fq K = P ∧ Place.ramificationIdx K Q_M = 1 ∧
      Place.relativeDegree Fq K Q_M = Q.relativeDegree Fq K ∧
      Q_M.degree = nQ ∧
      constSubfield Fq K nQ ≤ (classField K (V ⊓ constSubgroup Fq K nQ hnQ)).toSubfield := by
  let L := classField K V
  let W_const := constSubgroup Fq K nQ hnQ
  let W_M := V ⊓ W_const
  let M := classField K W_M
  have _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have hQ_MK : Q_M.restrict Fq K = P := by
    have h1 := Place.restrict_restrict (k₀ := Fq) (k₁ := Fq) (F₀ := K) (F₁ := L) Q_M
    rw [hQ_ML, hQ] at h1
    exact h1.symm
  have hcmQ : constSubfield Fq K nQ ≤ M.toSubfield := by
    intro c hc
    have hc_const : c ∈ classField K W_const :=
      mem_classField.2 fun g hg ↦ (mem_constSubgroup_iff hnQ).1 hg c hc
    exact ((classField_le_classField_iff K W_M W_const).2 inf_le_right) hc_const
  have hdec_L : Q_M.integers.decompositionSubgroup L = ⊥ := by
    rw [eq_bot_iff]; intro σ hσ
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (galClassFieldEquiv W_M (σ.restrictScalars K))
    have hg_act : ∀ x : M, (g : AbsoluteGaloisGroup K) x.val = (σ x : SeparableClosure K) := by
      intro x
      have h1 := coe_galClassFieldEquiv_symm_apply W_M g x
      rw [hg, MulEquiv.symm_apply_apply] at h1; exact h1.symm
    have hgV : (g : AbsoluteGaloisGroup K) ∈ V := by
      change (g : AbsoluteGaloisGroup K) ∈ V.toSubgroup
      rw [← fixingSubgroup_classField V, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h1 := hg_act (algebraMap L M ⟨x, hx⟩)
      rw [hAlg ⟨x, hx⟩, σ.commutes ⟨x, hx⟩, hAlg ⟨x, hx⟩] at h1
      exact h1
    have hgC : (g : AbsoluteGaloisGroup K) ∈ W_const :=
      (mem_constSubgroup_iff hnQ).2 fun c hc ↦ by
        have hfix := decompositionSubgroup_fix_constSubfield hK (hK.finite_extension (E := L))
          Q_M σ hσ nQ (by rw [hQ_ML, hnQ_def]) hcmQ c hc
        exact (hg_act ⟨c, hcmQ hc⟩).trans (congrArg Subtype.val hfix)
    have hgM : (g : AbsoluteGaloisGroup K) ∈ W_M := ⟨hgV, hgC⟩
    exact AlgEquiv.ext fun x ↦ Subtype.ext <|
      (hg_act x).symm.trans ((mem_classField.1 x.property) g hgM)
  have hef_L : Place.ramificationIdx L Q_M * Place.relativeDegree Fq L Q_M = 1 := by
    rw [← Place.card_decompositionSubgroup L Q_M, hdec_L]; simp
  have he_L : Place.ramificationIdx L Q_M = 1 := Nat.eq_one_of_mul_eq_one_right hef_L
  have hf_L : Place.relativeDegree Fq L Q_M = 1 := Nat.eq_one_of_mul_eq_one_left hef_L
  have he_MK : Place.ramificationIdx K Q_M = 1 := by
    rw [Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₀ := K) (F₁ := L) Q_M,
      he_L, hQ_ML, hPunram.ramificationIdx_eq_one hQ, one_mul]
  have hf_MK : Place.relativeDegree Fq K Q_M = Q.relativeDegree Fq K := by
    rw [Place.relativeDegree_restrict_mul (k₀ := Fq) (k₁ := Fq) (F₀ := K) (F₁ := L) Q_M,
      hf_L, hQ_ML, one_mul]
  have hdeg_QM : Q_M.degree = nQ := by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree Fq K Q_M, hQ_MK, hf_MK, hnQ_def,
      Place.degree_eq_degree_restrict_mul_relativeDegree Fq K Q, hQ]
  exact ⟨hQ_MK, he_MK, hf_MK, hdeg_QM, hcmQ⟩

omit [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra Fq (SeparableClosure K)]
  [IsScalarTower Fq K (SeparableClosure K)] in
private theorem finrank_mul_finrank_intermediate {M : Type} [Field M] [Algebra K M]
    (Z : IntermediateField K M) [FiniteDimensional K M] :
    Module.finrank K Z * Module.finrank Z M = Module.finrank K M :=
  Module.finrank_mul_finrank K Z M

omit [Fintype Fq] in
/-- Step 2 of unramified local Artin compatibility: over the decomposition field `W_Z`,
`constDeg hK W_Z = P.degree`, `W_M` is the top of `constLayer hK W_Z f hf`, and `P` splits
completely to a place `P_Z` of degree `P.degree`. -/
private theorem constDeg_decomp_and_constLayer_top [Finite Fq] (hK : IsFunctionField Fq K)
    {W_M : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hW_M : W_M.IsAbelianClassFieldLayer)
    {P : Place Fq K} {f : ℕ} (hf : f ≠ 0)
    [IsScalarTower Fq Fq (classField K W_M)]
    (Q_M : Place Fq (classField K W_M)) (hQ_MK : Q_M.restrict Fq K = P)
    (he_MK : Place.ramificationIdx K Q_M = 1) (hf_MK : Place.relativeDegree Fq K Q_M = f)
    (hcmQ : constSubfield Fq K (P.degree * f) ≤ (classField K W_M).toSubfield) :
    let W_Z := decompOpenSubgroup Q_M
    let _ : IsScalarTower Fq Fq (fixedField W_Z.toSubgroup) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    constDeg hK W_Z = P.degree ∧ W_M.toOpenSubgroup ≤ W_Z ∧ W_Z.toSubgroup.Normal ∧
      (constLayer hK W_Z f hf).top = W_M.toOpenSubgroup ∧
      ∃ P_Z : Place Fq (fixedField W_Z.toSubgroup),
        P_Z.restrict Fq K = P ∧ Place.ramificationIdx K P_Z = 1 ∧
          Place.relativeDegree Fq K P_Z = 1 ∧ P_Z.degree = P.degree := by
  let M := classField K W_M
  let Z : IntermediateField K M := Place.decompositionField K Q_M
  let E_Z : IntermediateField K (SeparableClosure K) := Z.map M.val
  let W_Z := decompOpenSubgroup Q_M
  have hfixed_WZ : fixedField W_Z.toSubgroup = E_Z := fixedField_decompOpenSubgroup Q_M
  have _ : IsScalarTower Fq Fq Z := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq (fixedField W_Z.toSubgroup) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K E_Z := Module.Finite.equiv (Z.equivMap M.val).toLinearEquiv
  let eZ : Z ≃ₐ[K] fixedField W_Z.toSubgroup :=
    (Z.equivMap M.val).trans (IntermediateField.equivOfEq hfixed_WZ.symm)
  let P_Z0 : Place Fq Z := Q_M.restrict Fq Z
  let P_Z : Place Fq (fixedField W_Z.toSubgroup) := P_Z0.map (eZ.restrictScalars Fq)
  have hP_Z_K : P_Z.restrict Fq K = P := by
    have h1 := Place.restrict_map (eZ.restrictScalars Fq) AlgEquiv.refl
      (fun x ↦ eZ.commutes x) P_Z0
    rw [Place.map_refl] at h1
    rw [h1, Place.restrict_restrict (k₀ := Fq) (k₁ := Fq) (F₀ := K) (F₁ := Z) Q_M, hQ_MK]
  have he_PZ : Place.ramificationIdx K P_Z = 1 := by
    rw [Place.ramificationIdx_map (eZ.restrictScalars Fq) (RingEquiv.refl K)
      (fun x ↦ eZ.commutes x) P_Z0]
    exact Place.ramificationIdx_restrict_decompositionField K Q_M
  have hf_PZ : Place.relativeDegree Fq K P_Z = 1 := by
    rw [Place.relativeDegree_map (eZ.restrictScalars Fq) (RingEquiv.refl K)
      (fun x ↦ eZ.commutes x) P_Z0]
    exact Place.relativeDegree_restrict_decompositionField K Q_M
  have hdeg_PZ : P_Z.degree = P.degree := by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree Fq K P_Z, hP_Z_K, hf_PZ, mul_one]
  have hP_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hK
  have hconstDeg_WZ : constDeg hK W_Z = P.degree := by
    apply Nat.dvd_antisymm
    · rw [constDeg_eq_finrank_algebraicClosure hK W_Z, ← hdeg_PZ]
      exact Place.finrank_algebraicClosure_dvd_degree P_Z
    · rw [← constSubfield_le_fixedField_iff hK W_Z hP_pos.ne']
      intro c hc
      have hle_c : constSubfield Fq K P.degree ≤ M.toSubfield :=
        (constSubfield_mono_dvd (dvd_mul_right P.degree f)).trans hcmQ
      rw [hfixed_WZ]
      refine ⟨⟨c, hle_c hc⟩,
        (Place.mem_decompositionField_iff K Q_M _).2 fun σ hσ ↦ ?_, rfl⟩
      have _ : Algebra.IsIntegral K M := Algebra.IsIntegral.of_finite K M
      exact decompositionSubgroup_fix_constSubfield hK hK Q_M σ hσ P.degree
        (by rw [hQ_MK]) hle_c c hc
  have hWM_le_WZ : W_M.toOpenSubgroup ≤ W_Z := by
    intro g hg
    rw [mem_decompOpenSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, -, rfl⟩; exact mem_classField.1 x.property g hg
  have hWZ_norm : W_Z.toSubgroup.Normal := by
    have _ := W_M.isAbelianClassFieldLayer_iff_isMulCommutative.1 hW_M
    constructor
    intro w hw g
    have hq : (QuotientGroup.mk (g * w * g⁻¹) : AbsoluteGaloisGroup K ⧸ W_M.toSubgroup) =
        QuotientGroup.mk w := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        IsMulCommutative.is_comm.comm (g : AbsoluteGaloisGroup K ⧸ W_M.toSubgroup),
        mul_assoc, mul_inv_cancel, mul_one]
    have hmemM : w⁻¹ * (g * w * g⁻¹) ∈ W_M.toSubgroup :=
      (QuotientGroup.eq (s := W_M.toSubgroup)).1 hq.symm
    have hmul := W_Z.toSubgroup.mul_mem hw (hWM_le_WZ hmemM)
    rwa [mul_inv_cancel_left] at hmul
  have hWM_le_top : W_M.toOpenSubgroup ≤ (constLayer hK W_Z f hf).top := by
    intro g hg
    refine ⟨hWM_le_WZ hg, ?_⟩
    have hmul_eq : constDeg hK W_Z * f = P.degree * f := by rw [hconstDeg_WZ]
    refine (mem_constSubgroup_iff (mul_ne_zero (constDeg_ne_zero hK W_Z) hf)).2 fun c hc ↦ ?_
    exact (mem_classField.1 (hcmQ (hmul_eq ▸ hc))) g hg
  have hWM_relIndex : W_M.toSubgroup.relIndex W_Z.toSubgroup = f := by
    have hmul1 : W_M.toSubgroup.relIndex W_Z.toSubgroup * W_Z.toSubgroup.index =
        W_M.toSubgroup.index :=
      Subgroup.relIndex_mul_index (OpenSubgroup.toSubgroup_le.2 hWM_le_WZ)
    have hWZ_idx : W_Z.toSubgroup.index = Module.finrank K Z := by
      have hrel := IntermediateField.relfinrank_fixedField_eq_relIndex
        (show W_Z.toSubgroup ≤ ⊤ from le_top)
        (TauCeti.fixingSubgroup_fixedField W_Z.isClosed)
      rw [Subgroup.relIndex_top_right, InfiniteGalois.fixedField_bot,
        IntermediateField.relfinrank_bot_left, hfixed_WZ] at hrel
      rw [← hrel]
      exact (Z.equivMap M.val).toLinearEquiv.finrank_eq.symm
    have hWM_idx : W_M.toSubgroup.index = Module.finrank K M := (finrank_classField W_M).symm
    have hrel_fin : W_M.toSubgroup.relIndex W_Z.toSubgroup = Module.finrank Z M := by
      rw [hWZ_idx, hWM_idx, ← finrank_mul_finrank_intermediate Z, mul_comm] at hmul1
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul1
    rw [hrel_fin, Place.finrank_decompositionField K Q_M, he_MK, hf_MK, one_mul]
  have htop_eq : (constLayer hK W_Z f hf).top = W_M.toOpenSubgroup := by
    apply OpenSubgroup.toSubgroup_injective; apply le_antisymm
    · have htop_le : (constLayer hK W_Z f hf).top.toSubgroup ≤ W_Z.toSubgroup := by
        have h := OpenSubgroup.toSubgroup_le.2 (constLayer hK W_Z f hf).top_le_ground
        rwa [ground_constLayer] at h
      have hmul_idx := Subgroup.relIndex_mul_relIndex W_M.toSubgroup
        (constLayer hK W_Z f hf).top.toSubgroup W_Z.toSubgroup
        (OpenSubgroup.toSubgroup_le.2 hWM_le_top) htop_le
      have hdeg_cl : (constLayer hK W_Z f hf).top.toSubgroup.relIndex W_Z.toSubgroup = f := by
        have h := (NormalLayer.degree_eq_relIndex (constLayer hK W_Z f hf)).symm.trans
          (degree_constLayer hK W_Z f hf)
        rwa [ground_constLayer] at h
      rw [hWM_relIndex, hdeg_cl] at hmul_idx
      exact Subgroup.relIndex_eq_one.1
        (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hf) (hmul_idx.trans (one_mul f).symm))
    · exact OpenSubgroup.toSubgroup_le.2 hWM_le_top
  exact ⟨hconstDeg_WZ, hWM_le_WZ, hWZ_norm, htop_eq, P_Z, hP_Z_K, he_PZ, hf_PZ, hdeg_PZ⟩

omit [Fintype Fq] in
/-- Surjectivity of `constSubfield Fq K n →+* Q_M.ResidueField` when `Q_M.degree = n`. -/
private theorem residue_surj_constSubfield [Finite Fq] (hK : IsFunctionField Fq K)
    {M : IntermediateField K (SeparableClosure K)} [FiniteDimensional K M] (Q_M : Place Fq M)
    {n : ℕ} (hn : n ≠ 0) (hdeg : Q_M.degree = n) (hcm : constSubfield Fq K n ≤ M.toSubfield) :
    ∀ y : Q_M.ResidueField, ∃ c, ∃ hc : c ∈ constSubfield Fq K n,
      ∃ hint : (⟨c, hcm hc⟩ : M) ∈ Q_M.integers,
        IsLocalRing.residue Q_M.integers ⟨⟨c, hcm hc⟩, hint⟩ = y := by
  have hM : IsFunctionField Fq M := hK.finite_extension (E := M)
  let φ : constSubfield Fq K n →+* Q_M.ResidueField :=
    (IsLocalRing.residue Q_M.integers).comp
      { toFun := fun c ↦ ⟨⟨c.val, hcm c.property⟩,
          Q_M.mem_integers_of_mem_algebraicClosure (mem_algebraicClosure_iff.2
            ⟨Polynomial.X ^ (Nat.card Fq ^ n) - Polynomial.X,
              Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hn (Finite.one_lt_card (α := Fq))),
              by
                simpa [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
                  Polynomial.eval₂_X] using sub_eq_zero.2
                    (Subtype.ext (mem_constSubfield_iff.1 c.property) :
                      (⟨c.val, hcm c.property⟩ : M) ^ _ = _)⟩)⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
  have _ : Finite (constSubfield Fq K n) := finite_constSubfield hn
  have _ : FiniteDimensional Fq Q_M.ResidueField := Q_M.finiteDimensional_residueField hM
  have _ : Finite Q_M.ResidueField := Module.finite_of_finite Fq
  have hcard_eq : Nat.card (constSubfield Fq K n) = Nat.card Q_M.ResidueField := by
    rw [natCard_constSubfield hn, Module.natCard_eq_pow_finrank (K := Fq) (V := Q_M.ResidueField),
      ← Place.degree_eq_finrank, hdeg]
  let _ : Fintype (constSubfield Fq K n) := Fintype.ofFinite _
  let _ : Fintype Q_M.ResidueField := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
  let eCard : Q_M.ResidueField ≃ constSubfield Fq K n := (Fintype.equivOfCardEq hcard_eq).symm
  have hsurj : Function.Surjective φ :=
    (Finite.injective_iff_surjective.1 (φ.injective.comp eCard.injective)).of_comp
  intro y
  obtain ⟨⟨c, hc⟩, rfl⟩ := hsurj y
  exact ⟨c, hc, _, rfl⟩

omit [Fintype Fq] in
private theorem ffLevelNorm_cast_coe (hK : IsFunctionField Fq K)
    {U₁ U₂ V₁ V₂ : OpenSubgroup (AbsoluteGaloisGroup K)} (hU : U₁ = U₂)
    (hV : V₁ = V₂) (hle₁ : U₁ ≤ V₁) (hle₂ : U₂ ≤ V₂)
    (x₁ : (ffGlobalFormation hK).level U₁) (x₂ : (ffGlobalFormation hK).level U₂)
    (hx : (x₁ : (ffGlobalFormation hK).toRep.V) = x₂) :
    (((ffGlobalFormation hK).levelNorm hle₁ x₁ : (ffGlobalFormation hK).level V₁) :
        (ffGlobalFormation hK).toRep.V) =
      ((ffGlobalFormation hK).levelNorm hle₂ x₂ : (ffGlobalFormation hK).level V₂) := by
  subst hU; subst hV; cases Subtype.ext hx; rfl

omit [Fintype Fq] in
private theorem constGroundCast_coe [Finite Fq] (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (x : (ffGlobalFormation hK).level W) :
    ((constGroundCast hK W n hn x : (ffGlobalFormation hK).level (constLayer hK W n hn).ground) :
        (ffGlobalFormation hK).toRep.V) =
      (x : (ffGlobalFormation hK).toRep.V) := by
  unfold constGroundCast
  generalize ground_constLayer hK W n hn = h
  cases h; rfl

omit [Fintype Fq] [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)] in
private theorem mem_decomp_of_restrict_comm {L M : Type} [Field L] [Field M]
    [Algebra Fq L] [Algebra Fq M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower Fq K L] [IsScalarTower Fq K M] [IsScalarTower Fq L M]
    [IsScalarTower Fq Fq M] [Algebra.IsIntegral L M]
    (Q : Place Fq L) (Q_M : Place Fq M) (hQ_ML : Q_M.restrict Fq L = Q)
    (σL : L ≃ₐ[K] L) (σM : M ≃ₐ[K] M)
    (hσM_dec : σM ∈ Q_M.integers.decompositionSubgroup K)
    (hcomm : ∀ x : L, σM (algebraMap L M x) = algebraMap L M (σL x)) :
    σL ∈ Q.integers.decompositionSubgroup K := by
  rw [← Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff, ← hQ_ML]
  have hsmul : σM • Q_M = Q_M := MulAction.mem_stabilizer_iff.1
    ((Place.stabilizer_eq_decompositionSubgroup (F := K) Q_M).symm ▸ hσM_dec)
  rw [Place.smul_eq_map] at hsmul
  have hres_eq := Place.restrict_map (σM.restrictScalars Fq) (σL.restrictScalars Fq) hcomm Q_M
  change (Q_M.restrict Fq L).map (σL.restrictScalars Fq) = Q_M.restrict Fq L
  rw [← hres_eq, hsmul]

omit [Fintype Fq] [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)] in
private theorem residueAut_comm_of_restrict {L M : Type} [Field L] [Field M]
    [Algebra Fq L] [Algebra Fq M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower Fq K L] [IsScalarTower Fq K M] [IsScalarTower Fq L M]
    [IsScalarTower Fq Fq M] [Algebra.IsIntegral K L] [Algebra.IsIntegral K M]
    [Algebra.IsIntegral L M]
    (Q : Place Fq L) (Q_M : Place Fq M) (hQ_ML : Q_M.restrict Fq L = Q)
    (σL : L ≃ₐ[K] L) (σM : M ≃ₐ[K] M)
    (hσL_dec : σL ∈ Q.integers.decompositionSubgroup K)
    (hσM_dec : σM ∈ Q_M.integers.decompositionSubgroup K)
    (hcomm : ∀ x : L, σM (algebraMap L M x) = algebraMap L M (σL x)) :
    let eInt : Q.integers ≃+* (Q_M.restrict Fq L).integers :=
      { toFun := fun z ↦ ⟨z.val, hQ_ML.symm ▸ z.property⟩
        invFun := fun z ↦ ⟨z.val, hQ_ML ▸ z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let ιQ : Q.ResidueField →+* Q_M.ResidueField :=
      (algebraMap (Q_M.restrict Fq L).ResidueField Q_M.ResidueField).comp
        (IsLocalRing.ResidueField.mapEquiv eInt).toRingHom
    ∀ a : Q.ResidueField,
      ιQ (Place.residueAut K Q ⟨σL, hσL_dec⟩ a) =
        Place.residueAut K Q_M ⟨σM, hσM_dec⟩ (ιQ a) := by
  intro eInt ιQ a
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective a
  have hι_res : ∀ z : Q.integers,
      ιQ (IsLocalRing.residue Q.integers z) =
        IsLocalRing.residue Q_M.integers
          ⟨algebraMap L M z.val,
            (Place.restrict_eq_iff_integers_le Fq L Q_M Q).1 hQ_ML z.val z.property⟩ :=
    fun z ↦ by
      change algebraMap (Q_M.restrict Fq L).ResidueField Q_M.ResidueField
        (IsLocalRing.ResidueField.mapEquiv eInt (IsLocalRing.residue Q.integers z)) = _
      rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
      rfl
  rw [Place.residueAut_residue, hι_res, hι_res, Place.residueAut_residue]
  exact congrArg (IsLocalRing.residue Q_M.integers) (Subtype.ext (hcomm b.val).symm)

/-- Step 3 of unramified local Artin compatibility: deduce `HasUnramifiedPlaceArtinSymbol` on `L`
from the action of `g ∈ G_K` on `constSubfield Fq K nQ` inside `M ≥ L`. -/
private theorem hasUnramifiedPlaceArtinSymbol_of_constFrob_act (hK : IsFunctionField Fq K)
    {L M : IntermediateField K (SeparableClosure K)} [IsGalois K L]
    [FiniteDimensional K M] [IsGalois K M] [Algebra L M] [IsScalarTower Fq L M]
    [Algebra.IsIntegral L M] [IsScalarTower Fq Fq L] [IsScalarTower Fq Fq M]
    (hAlg : ∀ x : L, (algebraMap L M x : SeparableClosure K) = x.val)
    {P : Place Fq K} (hPunram : IsUnramifiedIn P L) (Q : Place Fq L) (hQ : Q.restrict Fq K = P)
    (Q_M : Place Fq M) (hQ_ML : Q_M.restrict Fq L = Q)
    {nQ : ℕ} (hnQ : nQ ≠ 0) (hdeg_QM : Q_M.degree = nQ)
    (hcmQ : constSubfield Fq K nQ ≤ M.toSubfield) (g : AbsoluteGaloisGroup K)
    (hσM_dec : AlgEquiv.restrictNormalHom M g ∈ Q_M.integers.decompositionSubgroup K)
    (hact : ∀ c ∈ constSubfield Fq K nQ, g c = c ^ (Fintype.card Fq ^ P.degree)) :
    HasUnramifiedPlaceArtinSymbol Fq K L P (AlgEquiv.restrictNormalHom L g) := by
  let σM : M ≃ₐ[K] M := AlgEquiv.restrictNormalHom M g
  let σL : L ≃ₐ[K] L := AlgEquiv.restrictNormalHom L g
  have hcomm : ∀ x : L, σM (algebraMap L M x) = algebraMap L M (σL x) := fun x ↦
    Subtype.ext (by
    rw [hAlg (σL x)]
    have h1 : (σM (algebraMap L M x) : SeparableClosure K) = g (algebraMap L M x :
        SeparableClosure K) := AlgEquiv.restrictNormal_commutes g M (algebraMap L M x)
    have h2 : (σL x : SeparableClosure K) = g x.val := AlgEquiv.restrictNormal_commutes g L x
    rw [h1, h2, hAlg x])
  have hσL_dec : σL ∈ Q.integers.decompositionSubgroup K :=
    mem_decomp_of_restrict_comm Q Q_M hQ_ML σL σM hσM_dec hcomm
  have hconst_surj := residue_surj_constSubfield hK Q_M hnQ hdeg_QM hcmQ
  refine ⟨hPunram, Q, hQ, hσL_dec, fun x ↦ ?_⟩
  let eInt : Q.integers ≃+* (Q_M.restrict Fq L).integers :=
    { toFun := fun z ↦ ⟨z.val, hQ_ML.symm ▸ z.property⟩
      invFun := fun z ↦ ⟨z.val, hQ_ML ▸ z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let ιQ : Q.ResidueField →+* Q_M.ResidueField :=
    (algebraMap (Q_M.restrict Fq L).ResidueField Q_M.ResidueField).comp
      (IsLocalRing.ResidueField.mapEquiv eInt).toRingHom
  apply ιQ.injective
  rw [map_pow, residueAut_comm_of_restrict Q Q_M hQ_ML σL σM hσL_dec hσM_dec hcomm x]
  obtain ⟨c, hc, hint, hcy⟩ := hconst_surj (ιQ x)
  rw [← hcy, Place.residueAut_residue, ← map_pow]
  refine congrArg (IsLocalRing.residue Q_M.integers) (Subtype.ext (Subtype.ext ?_))
  simpa [σM, ValuationSubring.coe_decompositionSubgroup_smul,
    AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormal_commutes] using hact c hc

omit [Fintype Fq] [Algebra Fq (SeparableClosure K)]
  [IsScalarTower Fq K (SeparableClosure K)] in
/-- At a completely split place `Q ∣ P` (`e = f = 1`), any completion unit `u ∈ K_Pˣ` lifts to
`u_L ∈ L_Qˣ` of the same valuation whose idele norm equals `ofPlaceCompletionUnits P u`. -/
private theorem exists_ofPlaceCompletionUnits_norm_eq [Finite Fq] (hK : IsFunctionField Fq K)
    {L : Type} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] {P : Place Fq K} (Q : Place Fq L) (hQ : Q.restrict Fq K = P)
    (he : Q.ramificationIdx K = 1) (hf : Q.relativeDegree Fq K = 1) (u : P.Completionˣ) :
    ∃ u_L : Q.Completionˣ,
      Q.completionPlace.ord (u_L : Q.Completion) = P.completionPlace.ord (u : P.Completion) ∧
        ffIdeleNorm Fq K L hK (ofPlaceCompletionUnits Q u_L) = ofPlaceCompletionUnits P u := by
  let _ := P.completionExtensionAlgebra Q hQ
  let u_L : Q.Completionˣ := Units.map (algebraMap P.Completion Q.Completion).toMonoidHom u
  have hfin : Module.finrank P.Completion Q.Completion = 1 := by
    rw [P.finrank_completion Q hQ, he, hf, mul_one]
  have hord : Q.completionPlace.ord (u_L : Q.Completion) =
      P.completionPlace.ord (u : P.Completion) := by
    change Q.completionPlace.ord (algebraMap P.Completion Q.Completion (u : P.Completion)) = _
    rw [P.algebraMap_completionExtensionAlgebra Q hQ, P.ord_completionExtension Q hQ, he,
      Nat.cast_one, one_mul]
  have hnorm_u : Algebra.normUnits P.Completion u_L = u := by
    apply Units.ext
    rw [Algebra.coe_normUnits]
    change Algebra.norm P.Completion
      (algebraMap P.Completion Q.Completion (u : P.Completion)) = _
    rw [Algebra.norm_algebraMap, hfin, pow_one]
  refine ⟨u_L, hord, ?_⟩
  have h1 := ffIdeleNorm_ofPlaceCompletionUnits Fq K L hK P Q hQ u_L
  dsimp only at h1
  rw [h1, hnorm_u]

omit [Fintype Fq] in
/-- Ground-norm evaluation on the local uniformizer at `P_Z` in `constLayer hK W_Z f hf`. -/
private theorem groundNorm_constLayer_ofPlaceCompletionUnits [Finite Fq] (hK : IsFunctionField Fq K)
    {W_M : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    {W_Z : OpenSubgroup (AbsoluteGaloisGroup K)} {f : ℕ} (hf : f ≠ 0)
    (hWZ_norm : W_Z.toSubgroup.Normal)
    (T_res : LayerRestriction (constLayer hK W_Z f hf) (NormalLayer.ofOpenNormal W_M))
    {P : Place Fq K} (P_Z : Place Fq (fixedField W_Z.toSubgroup))
    (u : P.Completionˣ) (u_Z : P_Z.Completionˣ)
    (hnorm : ffIdeleNorm Fq K (fixedField W_Z.toSubgroup) hK (ofPlaceCompletionUnits P_Z u_Z) =
      ofPlaceCompletionUnits P u) :
    T_res.groundNorm (ffGlobalFormation hK) (constGroundCast hK W_Z f hf
      (ffIdeleClassLevelEquiv hK (E := fixedField W_Z.toSubgroup) rfl
        (.ofMul (QuotientGroup.mk (ofPlaceCompletionUnits P_Z u_Z))))) =
      NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK) W_M
        (ffGlobalGroundEquiv hK (.ofMul (QuotientGroup.mk (ofPlaceCompletionUnits P u)))) := by
  have _ : Normal K (fixedField W_Z.toSubgroup) :=
    ((InfiniteGalois.normal_iff_isGalois (fixedField W_Z.toSubgroup)).1 (by
      rw [TauCeti.fixingSubgroup_fixedField W_Z.isClosed]; exact hWZ_norm)).to_normal
  let E_WZ_gal : FiniteGaloisIntermediateField K (SeparableClosure K) :=
    { toIntermediateField := fixedField W_Z.toSubgroup }
  let x_Z : (ffGlobalFormation hK).level W_Z :=
    ffIdeleClassLevelEquiv hK (E := fixedField W_Z.toSubgroup) rfl
      (.ofMul (QuotientGroup.mk (ofPlaceCompletionUnits P_Z u_Z)))
  let x_Z' : (ffGlobalFormation hK).level W_Z :=
    ffIdeleClassLevelEquiv hK (E := E_WZ_gal) rfl
      (.ofMul (QuotientGroup.mk (ofPlaceCompletionUnits P_Z u_Z)))
  apply Subtype.ext
  rw [NormalLayer.groundEquivOfOpenNormal_apply_coe]
  have h0 : ((T_res.groundNorm (ffGlobalFormation hK) (constGroundCast hK W_Z f hf x_Z) :
      (ffGlobalFormation hK).level (NormalLayer.ofOpenNormal W_M).ground) :
      (ffGlobalFormation hK).toRep.V) =
      ((ffGlobalFormation hK).levelNorm T_res.ground_le (constGroundCast hK W_Z f hf x_Z) :
        (ffGlobalFormation hK).toRep.V) :=
    (T_res.groundNorm_apply_coe (ffGlobalFormation hK) _).trans
      ((ffGlobalFormation hK).levelNorm_apply_coe T_res.ground_le _).symm
  have hx_eq : ((constGroundCast hK W_Z f hf x_Z : _) : (ffGlobalFormation hK).toRep.V) =
      (x_Z' : (ffGlobalFormation hK).toRep.V) :=
    (constGroundCast_coe hK W_Z f hf x_Z).trans
      ((ffIdeleClassLevelEquiv_mk hK (E := fixedField W_Z.toSubgroup) rfl _).trans
        (ffIdeleClassLevelEquiv_mk hK (E := E_WZ_gal) rfl _).symm)
  have hcast : ((ffGlobalFormation hK).levelNorm T_res.ground_le
        (constGroundCast hK W_Z f hf x_Z) : (ffGlobalFormation hK).toRep.V) =
      ((ffGlobalFormation hK).levelNorm (le_top : W_Z ≤ ⊤) x_Z' :
        (ffGlobalFormation hK).toRep.V) :=
    ffLevelNorm_cast_coe hK (ground_constLayer hK W_Z f hf)
      (NormalLayer.ground_ofOpenNormal W_M) T_res.ground_le (le_top : W_Z ≤ ⊤) _ _ hx_eq
  have h1 := levelNorm_top_ffIdeleClassLevelEquiv hK
    E_WZ_gal (le_top : W_Z ≤ ⊤) rfl (QuotientGroup.mk (ofPlaceCompletionUnits P_Z u_Z))
  rw [ffIdeleClassNorm_mk, hnorm] at h1
  exact h0.trans (hcast.trans (congrArg Subtype.val h1))

/-- Step 2b of unramified local Artin compatibility: using `artinMap_groundNorm` along the
restriction `constLayer hK W_Z f hf → ofOpenNormal W_M`, produce `g ∈ W_Z` projecting to
`constFrob hK W_Z f hf` whose restriction to `classField K W_M` equals `ffGlobalArtinMap` of the
uniformizer `ofPlaceCompletionUnits P u`. -/
private theorem exists_constFrob_of_decomp_unramified (hK : IsFunctionField Fq K)
    {W_M : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hW_M : W_M.IsAbelianClassFieldLayer)
    {W_Z : OpenSubgroup (AbsoluteGaloisGroup K)} {f : ℕ} (hf : f ≠ 0)
    (hWZ_norm : W_Z.toSubgroup.Normal)
    (htop_eq : (constLayer hK W_Z f hf).top = W_M.toOpenSubgroup)
    [IsScalarTower Fq Fq (fixedField W_Z.toSubgroup)]
    {P : Place Fq K} (hconstDeg_WZ : constDeg hK W_Z = P.degree)
    (P_Z : Place Fq (fixedField W_Z.toSubgroup))
    (hP_Z_K : P_Z.restrict Fq K = P) (he_PZ : P_Z.ramificationIdx K = 1)
    (hf_PZ : P_Z.relativeDegree Fq K = 1) (hdeg_PZ : P_Z.degree = P.degree)
    (u : P.Completionˣ) (hu : P.completionPlace.ord (u : P.Completion) = 1) :
    ∃ g : (constLayer hK W_Z f hf).ground,
      QuotientGroup.mk g = constFrob hK W_Z f hf ∧
        ffGlobalArtinMap hK hW_M (ofPlaceCompletionUnits P u) =
          AlgEquiv.restrictNormalHom (classField K W_M) (g : AbsoluteGaloisGroup K) := by
  let T_res : LayerRestriction (constLayer hK W_Z f hf) (NormalLayer.ofOpenNormal W_M) :=
    ⟨htop_eq.trans (NormalLayer.top_ofOpenNormal W_M).symm,
      le_top.trans (NormalLayer.ground_ofOpenNormal W_M).ge⟩
  obtain ⟨u_Z, hord_uZ, hnorm_uZ⟩ :=
    exists_ofPlaceCompletionUnits_norm_eq hK P_Z hP_Z_K he_PZ hf_PZ u
  rw [hu] at hord_uZ
  let x_Z : (ffGlobalFormation hK).level W_Z :=
    ffIdeleClassLevelEquiv hK (E := fixedField W_Z.toSubgroup) rfl
      (.ofMul (QuotientGroup.mk (ofPlaceCompletionUnits P_Z u_Z)))
  have hdeg_xZ : levelIdeleClassDegree hK W_Z x_Z = (constDeg hK W_Z : ℤ) := by
    rw [levelIdeleClassDegree_ffIdeleClassLevelEquiv, ideleClassDegree_mk,
      ideleDegree_ofPlaceCompletionUnits, hord_uZ, mul_one, hdeg_PZ, hconstDeg_WZ]
  have hgn := groundNorm_constLayer_ofPlaceCompletionUnits hK hf hWZ_norm T_res P_Z u u_Z hnorm_uZ
  have hartin := (ffGlobalClassFormation hK).artinMap_groundNorm T_res
    (constGroundCast hK W_Z f hf x_Z)
  rw [hgn, ← (ffGlobalClassFormation hK).ofMul_of_abelianArtinMap hW_M,
    artinMap_constLayer hK W_Z f hf x_Z, hdeg_xZ,
    Int.ediv_self (Int.natCast_ne_zero.2 (constDeg_ne_zero hK W_Z)), zpow_one] at hartin
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (constFrob hK W_Z f hf)
  rw [← hg, LayerRestriction.inclusionHom_of, LayerRestriction.galHom_mk] at hartin
  refine ⟨g, hg, ?_⟩
  have htoMul : ((ffGlobalClassFormation hK).abelianArtinMap hW_M
      (ffGlobalGroundEquiv hK (.ofMul (QuotientGroup.mk (ofPlaceCompletionUnits P u))))).toMul =
      QuotientGroup.mk (Subgroup.inclusion T_res.ground_toSubgroup_le g) := by
    have _ := W_M.isAbelianClassFieldLayer_iff_isMulCommutative.1 hW_M
    have _ : IsMulCommutative (NormalLayer.ofOpenNormal W_M).Gal :=
      (NormalLayer.galOfOpenNormalEquiv W_M).symm.surjective.isMulCommutative
    exact abel_eq_of_ofMul_of_eq hartin
  exact (congrArg (galClassFieldEquiv W_M).symm htoMul).trans
    (galClassFieldEquiv_symm_mk W_M (Subgroup.inclusion T_res.ground_toSubgroup_le g))

/-- Clause 4: at every place `P` unramified in `classField K V`, every completion uniformizer
of order `1` maps under `ffGlobalArtinMap hK hV` to an unramified local Artin symbol at `P`. -/
theorem hasUnramifiedPlaceArtinSymbol_ffGlobalArtinMap (hK : IsFunctionField Fq K)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hV : V.IsAbelianClassFieldLayer)
    {P : Place Fq K} (hPunram : IsUnramifiedIn P (classField K V))
    (u : P.Completionˣ) (hu : P.completionPlace.ord (u : P.Completion) = 1) :
    HasUnramifiedPlaceArtinSymbol Fq K (classField K V) P
      (ffGlobalArtinMap hK hV (ofPlaceCompletionUnits P u)) := by
  let L := classField K V
  have _ : IsScalarTower Fq Fq L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨Q, hQ⟩ := hPunram.exists_restrict_eq
  let f := Q.relativeDegree Fq K
  have hf_pos : 0 < f := Place.one_le_relativeDegree Fq K Q
  have hf : f ≠ 0 := hf_pos.ne'
  let nQ := Q.degree
  have hnQ_eq : nQ = P.degree * f := by
    rw [show nQ = Q.degree from rfl, Place.degree_eq_degree_restrict_mul_relativeDegree Fq K Q, hQ]
  have hP_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hK
  have hnQ : nQ ≠ 0 := hnQ_eq ▸ mul_ne_zero hP_pos.ne' hf
  have hdK_dvd : constDeg hK ⊤ ∣ nQ := by
    rw [constDeg_top_eq hK, hnQ_eq]
    exact (Place.finrank_algebraicClosure_dvd_degree P).trans (dvd_mul_right _ _)
  let W_const := constSubgroup Fq K nQ hnQ
  have hW_const : W_const.IsAbelianClassFieldLayer :=
    isAbelianClassFieldLayer_constSubgroup hK hnQ hdK_dvd
  let W_M := V ⊓ W_const
  have hW_M : W_M.IsAbelianClassFieldLayer := hV.inf hW_const
  let M := classField K W_M
  have _ : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hLM : L ≤ M := (classField_le_classField_iff K W_M V).2 inf_le_left
  let _ : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  let _ : IsScalarTower Fq L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  have _ : Algebra.IsIntegral L M := Algebra.IsIntegral.of_finite L M
  have hL : IsFunctionField Fq L := hK.finite_extension (E := L)
  have hM : IsFunctionField Fq M := hK.finite_extension (E := M)
  obtain ⟨Q_M, hQ_ML⟩ :=
    Place.restrict_surjective_of_finiteDimensional (k := Fq) (k' := Fq) hL hM Q
  dsimp only at hQ_ML
  obtain ⟨hQ_MK, he_MK, hf_MK, hdeg_QM, hcmQ⟩ :=
    unramified_split_in_const_inf hK hPunram Q hQ rfl hnQ (fun _ ↦ rfl) Q_M hQ_ML
  let W_Z := decompOpenSubgroup Q_M
  obtain ⟨hconstDeg_WZ, _, hWZ_norm, htop_eq, P_Z, hP_Z_K, he_PZ, hf_PZ, hdeg_PZ⟩ :=
    constDeg_decomp_and_constLayer_top hK hW_M hf Q_M hQ_MK he_MK hf_MK (hnQ_eq ▸ hcmQ)
  have _ : IsScalarTower Fq Fq (fixedField W_Z.toSubgroup) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨g, hg, hArtin_M⟩ := exists_constFrob_of_decomp_unramified hK hW_M hf hWZ_norm htop_eq
    hconstDeg_WZ P_Z hP_Z_K he_PZ hf_PZ hdeg_PZ u hu
  have hArtin_L : ffGlobalArtinMap hK hV (ofPlaceCompletionUnits P u) =
      AlgEquiv.restrictNormalHom L (g : AbsoluteGaloisGroup K) := by
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    have h1 := restrictNormal_ffGlobalArtinMap hK hW_M (inf_le_left : W_M ≤ V)
      (ofPlaceCompletionUnits P u) x
    rw [hArtin_M] at h1
    have h2 : ((AlgEquiv.restrictNormalHom M (g : AbsoluteGaloisGroup K)) ⟨x.val, hLM x.property⟩ :
        SeparableClosure K) = (g : AbsoluteGaloisGroup K) x.val :=
      AlgEquiv.restrictNormal_commutes (g : AbsoluteGaloisGroup K) M ⟨x.val, hLM x.property⟩
    have h3 : ((AlgEquiv.restrictNormalHom L (g : AbsoluteGaloisGroup K)) x :
        SeparableClosure K) = (g : AbsoluteGaloisGroup K) x.val :=
      AlgEquiv.restrictNormal_commutes (g : AbsoluteGaloisGroup K) L x
    exact h1.symm.trans (h2.trans h3.symm)
  have hσM_dec : AlgEquiv.restrictNormalHom M (g : AbsoluteGaloisGroup K) ∈
      Q_M.integers.decompositionSubgroup K := by
    rw [← Place.fixingSubgroup_decompositionField K Q_M, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    have hcomm : ((AlgEquiv.restrictNormalHom M (g : AbsoluteGaloisGroup K)) x :
        SeparableClosure K) = (g : AbsoluteGaloisGroup K) x.val :=
      AlgEquiv.restrictNormal_commutes _ M x
    have hg_WZ : (g : AbsoluteGaloisGroup K) ∈ W_Z := (ground_constLayer hK W_Z f hf) ▸ g.property
    exact hcomm.trans (hg_WZ ⟨x.val, ⟨x, hx, rfl⟩⟩)
  rw [hArtin_L]
  refine hasUnramifiedPlaceArtinSymbol_of_constFrob_act hK (fun _ ↦ rfl) hPunram Q hQ
    Q_M hQ_ML hnQ hdeg_QM hcmQ g hσM_dec fun c hc ↦ ?_
  have hmul_eq : constDeg hK W_Z * f = nQ := by rw [hconstDeg_WZ, hnQ_eq]
  have hact := constFrob_apply_constSubfield hK W_Z f hf hg (hmul_eq.symm ▸ hc)
  rwa [hconstDeg_WZ, Nat.card_eq_fintype_card] at hact

end UnramifiedCompatibility

end TauCeti.FunctionField
