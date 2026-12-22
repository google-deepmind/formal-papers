/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdele

import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldExistence
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Ring.ULift
import Mathlib.Basic.Countable.Small
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
import TauCeti.Topology.Algebra.Valued.WithVal

/-!
# Universe-Polymorphic Global Function-Field Abelian Class Field Theory

This module lifts the `Type 0` global function-field abelian class field theory theorem
`TauCeti.FunctionField.functionField_global_classFieldTheory_type0` to arbitrary universes
`Fq : Type u` and `K : Type v`:

1. **Countability and `Small.{0}`**: every global function field `K / Fq` over a finite field is
   countable, hence `Small.{0} Fq` and `Small.{0} K`.
2. **Semilinear adele/idele transport**: a compatible pair of ring isomorphisms `(eK, eF)` induces
   continuous isomorphisms of adele rings and idele groups preserving principal ideles, idele
   degrees, local embeddings, and local unit subgroups.
3. **Semilinear Galois/Artin transport**: a compatible triple `(eFq, eK, eL)` transports
   `FiniteDimensional`, `IsGalois`, `IsMulCommutative`, `IsFrobeniusCompatibleAtDeg`, and
   `HasUnramifiedPlaceArtinSymbol`.
4. **Main theorem**: `TauCeti.FunctionField.functionField_global_classFieldTheory.{u, v}`.
-/

public section

noncomputable section

open TauCeti IntermediateField Polynomial
open scoped BigOperators

namespace TauCeti.FunctionField

universe u₁ u₂ v₁ v₂ w₁ w₂

/-! ### 1. Countability of global function fields over finite fields -/

section Countability

private theorem countable_of_isFunctionField {Fq : Type u₁} [Field Fq] [Finite Fq]
    {K : Type v₁} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K) : Countable K := by
  obtain ⟨x, hx⟩ := hK.exists_transcendental
  have _ : FiniteDimensional Fq⟮x⟯ K := hK.finiteDimensional_adjoin hx
  have _ : Countable Fq[X] :=
    Function.Injective.countable
      (f := fun p : Fq[X] ↦
        (Finsupp.onFinset p.support p.coeff fun _ hn ↦ Polynomial.mem_support_iff.2 hn : ℕ →₀ Fq))
      fun p q h ↦ by ext n; exact DFunLike.congr_fun h n
  let S : IntermediateField Fq K :=
    { carrier := {z | ∃ p q : Fq[X], aeval x q ≠ 0 ∧ z = aeval x p / aeval x q}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], by rw [map_mul, map_mul, div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂, mul_comm (aeval x q₁)]
      algebraMap_mem' := fun c ↦
        ⟨C c, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : aeval x p = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hle : Fq⟮x⟯ ≤ S :=
    IntermediateField.adjoin_simple_le_iff.2 ⟨X, 1, by simp, by simp⟩
  let f : {pq : Fq[X] × Fq[X] // aeval x pq.2 ≠ 0} → S :=
    fun pq ↦ ⟨aeval x pq.val.1 / aeval x pq.val.2, ⟨pq.val.1, pq.val.2, pq.property, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, p, q, hq, rfl⟩
    exact ⟨⟨(p, q), hq⟩, rfl⟩
  have _ : Countable S := hf.countable
  have _ : Countable Fq⟮x⟯ := (IntermediateField.inclusion hle).injective.countable
  exact (Equiv.countable_iff (Module.finBasis Fq⟮x⟯ K).equivFun.toEquiv).2 inferInstance

end Countability

/-! ### 2. Semilinear transport of function fields, adeles, and ideles -/

private theorem completion_congr_symm_apply {k₁ : Type u₁} {F₁ : Type v₁} {F₂ : Type v₂}
    [Field k₁] [Field F₁] [Field F₂] [Algebra k₁ F₁]
    (e : F₁ ≃+* F₂) {P₁ P : Place k₁ F₁} (hP : P₁ = P)
    (h : ∀ z, P.valuation ((e.trans e.symm) z) = P₁.valuation z)
    (a : FunctionFieldAdeleRing k₁ F₁) :
    Valuation.Completion.congr (e.trans e.symm) (v := P₁.valuation) (w := P.valuation) h (a P₁) =
      a P := by
  subst hP
  have hcongr : ∀ (f : F₁ ≃+* F₁) (_ : f = RingEquiv.refl F₁)
      (hv : ∀ z, P₁.valuation (f z) = P₁.valuation z),
      Valuation.Completion.congr f (v := P₁.valuation) (w := P₁.valuation) hv =
        RingEquiv.refl P₁.Completion := by
    rintro _ rfl _
    exact Valuation.Completion.congr_refl (v := P₁.valuation)
  rw [hcongr _ (RingEquiv.self_trans_symm e) h, RingEquiv.refl_apply]

section AdeleTransport

variable {k₁ : Type u₁} {k₂ : Type u₂} {F₁ : Type v₁} {F₂ : Type v₂}
  [Field k₁] [Field k₂] [Field F₁] [Field F₂] [Algebra k₁ F₁] [Algebra k₂ F₂]

private theorem isFunctionField_of_ringEquiv (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (hF₁ : IsFunctionField k₁ F₁) : IsFunctionField k₂ F₂ := by
  obtain ⟨x, hx⟩ := hF₁.exists_transcendental
  have _ : FiniteDimensional k₁⟮x⟯ F₁ := hF₁.finiteDimensional_adjoin hx
  have hcomm_symm : ∀ c, eF.symm (algebraMap k₂ F₂ c) = algebraMap k₁ F₁ (eK.symm c) := fun c ↦
    eF.injective (by simp [hcomm])
  have hx₂ : Transcendental k₂ (eF x) := fun halg ↦
    hx (halg.of_ringHom_of_comp_eq (f := eK) (g := eF) eK.surjective eF.injective
      (RingHom.ext fun c ↦ (hcomm c).symm))
  have hmem₁ : ∀ z : k₁⟮x⟯, eF z ∈ k₂⟮eF x⟯ := by
    let S₁ : IntermediateField k₁ F₁ :=
      { carrier := {z | eF z ∈ k₂⟮eF x⟯}
        mul_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, map_mul]; exact k₂⟮eF x⟯.mul_mem ha hb
        add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, map_add]; exact k₂⟮eF x⟯.add_mem ha hb
        algebraMap_mem' := fun c ↦ by rw [Set.mem_ofPred_eq, hcomm]; exact k₂⟮eF x⟯.algebraMap_mem _
        inv_mem' := fun {_} ha ↦ by rw [Set.mem_ofPred_eq, map_inv₀]; exact k₂⟮eF x⟯.inv_mem ha }
    have hle : k₁⟮x⟯ ≤ S₁ :=
      IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self k₂ (eF x))
    exact fun z ↦ hle z.property
  have hmem₂ : ∀ z : k₂⟮eF x⟯, eF.symm z ∈ k₁⟮x⟯ := by
    let S₂ : IntermediateField k₂ F₂ :=
      { carrier := {z | eF.symm z ∈ k₁⟮x⟯}
        mul_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, map_mul]; exact k₁⟮x⟯.mul_mem ha hb
        add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, map_add]; exact k₁⟮x⟯.add_mem ha hb
        algebraMap_mem' := fun c ↦ by
          rw [Set.mem_ofPred_eq, hcomm_symm]; exact k₁⟮x⟯.algebraMap_mem _
        inv_mem' := fun {_} ha ↦ by rw [Set.mem_ofPred_eq, map_inv₀]; exact k₁⟮x⟯.inv_mem ha }
    have hle : k₂⟮eF x⟯ ≤ S₂ :=
      IntermediateField.adjoin_simple_le_iff.2 (show eF.symm (eF x) ∈ k₁⟮x⟯ by
        rw [eF.symm_apply_apply]; exact IntermediateField.mem_adjoin_simple_self k₁ x)
    exact fun z ↦ hle z.property
  let eAdj : k₁⟮x⟯ ≃+* k₂⟮eF x⟯ :=
    { toFun := fun z ↦ ⟨eF z, hmem₁ z⟩
      invFun := fun z ↦ ⟨eF.symm z, hmem₂ z⟩
      left_inv := fun z ↦ Subtype.ext (eF.symm_apply_apply z)
      right_inv := fun z ↦ Subtype.ext (eF.apply_symm_apply z)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eF _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eF _ _) }
  have _ : FiniteDimensional k₂⟮eF x⟯ F₂ :=
    Module.Finite.of_equiv_equiv eAdj eF (RingHom.ext fun _ ↦ rfl)
  exact IsFunctionField.of_finiteDimensional_adjoin hx₂

private def completionEquivOfRingEquiv (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (P : Place k₁ F₁) :
    P.Completion ≃+* (Place.equivOfRingEquiv eK eF hcomm P).Completion :=
  Valuation.Completion.congr eF (fun x ↦ by simp [Place.valuation_equivOfRingEquiv])

private theorem completionEquivOfRingEquiv_embedding (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (P : Place k₁ F₁) (x : F₁) :
    completionEquivOfRingEquiv eK eF hcomm P (P.completionEmbedding x) =
      (Place.equivOfRingEquiv eK eF hcomm P).completionEmbedding (eF x) := by
  rw [Place.completionEmbedding_apply, Place.completionEmbedding_apply, completionEquivOfRingEquiv]
  exact Valuation.Completion.congr_coe _ x

private theorem completionEquivOfRingEquiv_valued (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (P : Place k₁ F₁) (x : P.Completion) :
    Valued.v (completionEquivOfRingEquiv eK eF hcomm P x) = Valued.v x :=
  Valuation.Completion.valued_congr P.valuation_surjective _ x

private theorem completionEquivOfRingEquiv_mem_integers_iff (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (P : Place k₁ F₁) (x : P.Completion) :
    completionEquivOfRingEquiv eK eF hcomm P x ∈
        (Place.equivOfRingEquiv eK eF hcomm P).completionPlace.integers ↔
      x ∈ P.completionPlace.integers := by
  simp only [Place.mem_integers_iff, Place.completionPlace_valuation,
    completionEquivOfRingEquiv_valued]

private theorem completionPlace_ord_completionEquivOfRingEquiv (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (P : Place k₁ F₁) (x : P.Completion) :
    (Place.equivOfRingEquiv eK eF hcomm P).completionPlace.ord
        (completionEquivOfRingEquiv eK eF hcomm P x) =
      P.completionPlace.ord x := by
  simp only [Place.ord_def, Place.completionPlace_valuation, completionEquivOfRingEquiv_valued]

private def completionEquivAt (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (Q : Place k₂ F₂) :
    ((Place.equivOfRingEquiv eK eF hcomm).symm Q).Completion ≃+* Q.Completion :=
  Valuation.Completion.congr eF fun x ↦ by
    conv_lhs => rw [← (Place.equivOfRingEquiv eK eF hcomm).apply_symm_apply Q]
    rw [Place.valuation_equivOfRingEquiv, eF.symm_apply_apply]

private theorem completionEquivAt_mem_integers_iff (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (Q : Place k₂ F₂) (x : ((Place.equivOfRingEquiv eK eF hcomm).symm Q).Completion) :
    completionEquivAt eK eF hcomm Q x ∈ Q.completionPlace.integers ↔
      x ∈ ((Place.equivOfRingEquiv eK eF hcomm).symm Q).completionPlace.integers := by
  simp only [Place.mem_integers_iff, Place.completionPlace_valuation, completionEquivAt]
  rw [Valuation.Completion.valued_congr
    ((Place.equivOfRingEquiv eK eF hcomm).symm Q).valuation_surjective]

private def adeleRingEquivHom (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c)) :
    FunctionFieldAdeleRing k₁ F₁ →+* FunctionFieldAdeleRing k₂ F₂ where
  toFun a :=
    ⟨fun Q ↦ completionEquivAt eK eF hcomm Q (a ((Place.equivOfRingEquiv eK eF hcomm).symm Q)), by
      rw [Filter.eventually_cofinite]
      have hS : {P : Place k₁ F₁ | a P ∉ P.completionPlace.integers}.Finite :=
        Filter.eventually_cofinite.mp a.property
      refine (hS.image (Place.equivOfRingEquiv eK eF hcomm)).subset fun Q hQ ↦ ?_
      refine ⟨(Place.equivOfRingEquiv eK eF hcomm).symm Q, ?_,
        (Place.equivOfRingEquiv eK eF hcomm).apply_symm_apply Q⟩
      intro hmem
      exact hQ ((completionEquivAt_mem_integers_iff eK eF hcomm Q _).2 hmem)⟩
  map_one' := Subtype.ext <| funext fun _ ↦ map_one _
  map_mul' _ _ := Subtype.ext <| funext fun _ ↦ map_mul _ _ _
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero _
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _

private theorem continuous_adeleRingEquivHom (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c)) :
    Continuous (adeleRingEquivHom eK eF hcomm) := by
  let eP := Place.equivOfRingEquiv eK eF hcomm
  refine RestrictedProduct.continuous_dom.mpr fun S hS ↦ ?_
  let T : Set (Place k₂ F₂) := {Q | eP.symm Q ∈ S}
  have hT : Filter.cofinite ≤ Filter.principal T := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite] at hS ⊢
    refine (hS.image eP).subset fun Q hQ ↦ ⟨eP.symm Q, hQ, eP.apply_symm_apply Q⟩
  refine (TauCeti.continuous_restrictedProduct_iff_of_forall_mem hT ?_).mpr ?_
  · intro x Q hQ
    exact (completionEquivAt_mem_integers_iff eK eF hcomm Q _).2
      (Filter.eventually_principal.mp x.property (eP.symm Q) hQ)
  · refine continuous_pi fun Q ↦ ?_
    change Continuous fun x : RestrictedProduct (fun P : Place k₁ F₁ ↦ P.Completion)
        (fun P ↦ (P.completionPlace.integers : Set P.Completion)) (Filter.principal S) ↦
      completionEquivAt eK eF hcomm Q (x (eP.symm Q))
    dsimp only [completionEquivAt]
    exact (Valuation.Completion.continuous_congr _).comp
      (RestrictedProduct.continuous_eval (eP.symm Q))

private def adeleRingEquiv (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c)) :
    FunctionFieldAdeleRing k₁ F₁ ≃+* FunctionFieldAdeleRing k₂ F₂ :=
  have hcomm' : ∀ c, eF.symm (algebraMap k₂ F₂ c) = algebraMap k₁ F₁ (eK.symm c) := fun c ↦
    eF.injective (by simp [hcomm])
  { toFun := adeleRingEquivHom eK eF hcomm
    invFun := adeleRingEquivHom eK.symm eF.symm hcomm'
    left_inv := fun a ↦ by
      ext P
      change completionEquivAt eK.symm eF.symm hcomm' P
          (completionEquivAt eK eF hcomm
            ((Place.equivOfRingEquiv eK.symm eF.symm hcomm').symm P)
            (a ((Place.equivOfRingEquiv eK eF hcomm).symm
              ((Place.equivOfRingEquiv eK.symm eF.symm hcomm').symm P)))) = a P
      have hP : (Place.equivOfRingEquiv eK eF hcomm).symm
          ((Place.equivOfRingEquiv eK.symm eF.symm hcomm').symm P) = P :=
        Place.ext (Valuation.ext fun z ↦ by simp)
      dsimp only [completionEquivAt]
      rw [← RingEquiv.trans_apply, Valuation.Completion.congr_trans]
      exact completion_congr_symm_apply eF hP _ a
    right_inv := fun a ↦ by
      ext Q
      change completionEquivAt eK eF hcomm Q
          (completionEquivAt eK.symm eF.symm hcomm'
            ((Place.equivOfRingEquiv eK eF hcomm).symm Q)
            (a ((Place.equivOfRingEquiv eK.symm eF.symm hcomm').symm
              ((Place.equivOfRingEquiv eK eF hcomm).symm Q)))) = a Q
      have hQ : (Place.equivOfRingEquiv eK.symm eF.symm hcomm').symm
          ((Place.equivOfRingEquiv eK eF hcomm).symm Q) = Q :=
        Place.ext (Valuation.ext fun z ↦ by simp)
      dsimp only [completionEquivAt]
      rw [← RingEquiv.trans_apply, Valuation.Completion.congr_trans]
      exact completion_congr_symm_apply eF.symm hQ _ a
    map_mul' := (adeleRingEquivHom eK eF hcomm).map_mul
    map_add' := (adeleRingEquivHom eK eF hcomm).map_add }

private def ideleGroupEquiv (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c)) :
    FunctionFieldIdeleGroup k₁ F₁ ≃* FunctionFieldIdeleGroup k₂ F₂ :=
  Units.mapEquiv (adeleRingEquiv eK eF hcomm).toMulEquiv

private theorem continuous_ideleGroupEquiv_symm (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c)) :
    Continuous (ideleGroupEquiv eK eF hcomm).symm := by
  have hcomm' : ∀ c, eF.symm (algebraMap k₂ F₂ c) = algebraMap k₁ F₁ (eK.symm c) := fun c ↦
    eF.injective (by simp [hcomm])
  exact (continuous_adeleRingEquivHom eK.symm eF.symm hcomm').units_map _

private theorem ideleGroupEquiv_principal (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (hF₁ : IsFunctionField k₁ F₁) (x : F₁ˣ) :
    ideleGroupEquiv eK eF hcomm (functionFieldPrincipalIdeleHom hF₁ x) =
      functionFieldPrincipalIdeleHom (isFunctionField_of_ringEquiv eK eF hcomm hF₁)
        (Units.map eF.toMonoidHom x) := by
  apply Units.ext
  ext Q
  change completionEquivAt eK eF hcomm Q
      (((Place.equivOfRingEquiv eK eF hcomm).symm Q).completionEmbedding (x : F₁)) =
    Q.completionEmbedding (eF (x : F₁))
  rw [Place.completionEmbedding_apply, Place.completionEmbedding_apply, completionEquivAt]
  exact Valuation.Completion.congr_coe _ (x : F₁)

private theorem ideleDegree_ideleGroupEquiv (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (z : FunctionFieldIdeleGroup k₁ F₁) :
    ideleDegree (ideleGroupEquiv eK eF hcomm z) = ideleDegree z := by
  let eP := Place.equivOfRingEquiv eK eF hcomm
  rw [ideleDegree_def, ideleDegree_def, ← finsum_comp_equiv eP]
  refine finsum_congr fun P ↦ ?_
  rw [Place.degree_equivOfRingEquiv]
  congr 1
  change (eP P).completionPlace.ord
      (completionEquivAt eK eF hcomm (eP P) (z.val (eP.symm (eP P)))) =
    P.completionPlace.ord (z.val P)
  have hP : eP.symm (eP P) = P := eP.symm_apply_apply P
  rw [Place.ord_def, Place.ord_def, Place.completionPlace_valuation,
    Place.completionPlace_valuation, completionEquivAt, Valuation.Completion.valued_congr
      (eP.symm (eP P)).valuation_surjective]
  revert hP
  generalize eP.symm (eP P) = P₁
  rintro rfl
  rfl

private theorem completionEquivAt_ofPlaceCompletionUnits_self (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (P P₁ : Place k₁ F₁) (hP₁ : P₁ = P) (u : P.Completionˣ)
    (hval : ∀ x : F₁, (Place.equivOfRingEquiv eK eF hcomm P).valuation (eF x) = P₁.valuation x) :
    Valuation.Completion.congr eF hval ((ofPlaceCompletionUnits P u).val P₁) =
      completionEquivOfRingEquiv eK eF hcomm P (u : P.Completion) := by
  subst hP₁
  rw [ofPlaceCompletionUnits_val_same]
  rfl

private theorem ideleGroupEquiv_ofPlaceCompletionUnits (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (P : Place k₁ F₁) (u : P.Completionˣ) :
    ideleGroupEquiv eK eF hcomm (ofPlaceCompletionUnits P u) =
      ofPlaceCompletionUnits (Place.equivOfRingEquiv eK eF hcomm P)
        (Units.map (completionEquivOfRingEquiv eK eF hcomm P).toRingHom.toMonoidHom u) := by
  let eP := Place.equivOfRingEquiv eK eF hcomm
  apply Units.ext
  ext Q
  change completionEquivAt eK eF hcomm Q ((ofPlaceCompletionUnits P u).val (eP.symm Q)) =
    (ofPlaceCompletionUnits (eP P)
      (Units.map (completionEquivOfRingEquiv eK eF hcomm P).toRingHom.toMonoidHom u)).val Q
  by_cases hQP : Q = eP P
  · subst hQP
    rw [ofPlaceCompletionUnits_val_same]
    exact completionEquivAt_ofPlaceCompletionUnits_self eK eF hcomm P (eP.symm (eP P))
      (eP.symm_apply_apply P) u _
  · have hne : eP.symm Q ≠ P := fun h ↦ hQP (by rw [← h, eP.apply_symm_apply])
    rw [ofPlaceCompletionUnits_val_of_ne hne, map_one, ofPlaceCompletionUnits_val_of_ne hQP]

private theorem localUnitIdeleSubgroup_map_ideleGroupEquiv (eK : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (eK c))
    (P : Place k₁ F₁) :
    (localUnitIdeleSubgroup P).map (ideleGroupEquiv eK eF hcomm).toMonoidHom =
      localUnitIdeleSubgroup (Place.equivOfRingEquiv eK eF hcomm P) := by
  let eP := Place.equivOfRingEquiv eK eF hcomm
  let eC := completionEquivOfRingEquiv eK eF hcomm P
  ext z
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, ideleGroupEquiv_ofPlaceCompletionUnits]
    refine ⟨Units.map eC.toRingHom.toMonoidHom u, ⟨?_, ?_⟩, rfl⟩
    · change (eC u : (eP P).Completion) ∈ (eP P).completionPlace.integers
      exact (completionEquivOfRingEquiv_mem_integers_iff eK eF hcomm P _).2 hu.1
    · change (((Units.map eC.toRingHom.toMonoidHom u)⁻¹ : (eP P).Completionˣ) :
          (eP P).Completion) ∈ (eP P).completionPlace.integers
      rw [← map_inv, Units.coe_map]
      exact (completionEquivOfRingEquiv_mem_integers_iff eK eF hcomm P _).2 hu.2
  · rintro ⟨v, hv, rfl⟩
    let u : P.Completionˣ := Units.map eC.symm.toRingHom.toMonoidHom v
    have hu₁ : (u : P.Completion) ∈ P.completionPlace.integers :=
      (completionEquivOfRingEquiv_mem_integers_iff eK eF hcomm P _).1 (by
        change eC (eC.symm (v : (eP P).Completion)) ∈ (eP P).completionPlace.integers
        rw [eC.apply_symm_apply]; exact hv.1)
    have hu₂ : ((u⁻¹ : P.Completionˣ) : P.Completion) ∈ P.completionPlace.integers :=
      (completionEquivOfRingEquiv_mem_integers_iff eK eF hcomm P _).1 (by
        change eC (eC.symm ((v⁻¹ : (eP P).Completionˣ) : (eP P).Completion)) ∈
          (eP P).completionPlace.integers
        rw [eC.apply_symm_apply]; exact hv.2)
    refine ⟨ofPlaceCompletionUnits P u, ⟨u, ⟨hu₁, hu₂⟩, rfl⟩, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, ideleGroupEquiv_ofPlaceCompletionUnits]
    congr 1
    apply Units.ext
    simp [u, eC]

end AdeleTransport

/-! ### 3. Semilinear transport of Galois groups, Frobenius compatibility, and Artin symbols -/

section GaloisTransport

variable {Fq₁ : Type u₁} {Fq₂ : Type u₂} {K₁ : Type v₁} {K₂ : Type v₂}
  {L₁ : Type w₁} {L₂ : Type w₂}
  [Field Fq₁] [Fintype Fq₁] [Field Fq₂] [Fintype Fq₂]
  [Field K₁] [Field K₂] [Field L₁] [Field L₂]
  [Algebra Fq₁ K₁] [Algebra Fq₂ K₂] [Algebra Fq₁ L₁] [Algebra Fq₂ L₂]
  [Algebra K₁ L₁] [Algebra K₂ L₂] [IsScalarTower Fq₁ K₁ L₁] [IsScalarTower Fq₂ K₂ L₂]

omit [Fintype Fq₁] [Fintype Fq₂] in
private def constFieldRingEquiv (eFq : Fq₁ ≃+* Fq₂) (eL : L₁ ≃+* L₂)
    (hFqL : ∀ c, eL (algebraMap Fq₁ L₁ c) = algebraMap Fq₂ L₂ (eFq c)) :
    algebraicClosure Fq₁ L₁ ≃+* algebraicClosure Fq₂ L₂ :=
  have hcomp : (algebraMap Fq₂ L₂).comp (eFq : Fq₁ →+* Fq₂) =
      (eL : L₁ →+* L₂).comp (algebraMap Fq₁ L₁) :=
    RingHom.ext fun c ↦ (hFqL c).symm
  have hcomp' : (algebraMap Fq₁ L₁).comp (eFq.symm : Fq₂ →+* Fq₁) =
      (eL.symm : L₂ →+* L₁).comp (algebraMap Fq₂ L₂) :=
    RingHom.ext fun c ↦ eL.injective (by simp [hFqL])
  { toFun := fun c ↦ ⟨eL c.val, mem_algebraicClosure_iff.2 <|
      IsAlgebraic.of_ringHom_of_comp_eq (f := eFq.symm) (g := eL.symm)
        (by simpa using mem_algebraicClosure_iff.1 c.property)
        eFq.symm.surjective eL.symm.injective hcomp'⟩
    invFun := fun c ↦ ⟨eL.symm c.val, mem_algebraicClosure_iff.2 <|
      IsAlgebraic.of_ringHom_of_comp_eq (f := eFq) (g := eL)
        (by simpa using mem_algebraicClosure_iff.1 c.property)
        eFq.surjective eL.injective hcomp⟩
    left_inv := fun c ↦ Subtype.ext (eL.symm_apply_apply c.val)
    right_inv := fun c ↦ Subtype.ext (eL.apply_symm_apply c.val)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul eL _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add eL _ _) }

private theorem isFrobeniusCompatibleAtDeg_transfer (eFq : Fq₁ ≃+* Fq₂) (eK : K₁ ≃+* K₂)
    (eL : L₁ ≃+* L₂) (hFqL : ∀ c, eL (algebraMap Fq₁ L₁ c) = algebraMap Fq₂ L₂ (eFq c))
    (hKL : ∀ x, eL (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (eK x))
    {σ : L₁ ≃ₐ[K₁] L₁} {n : ℤ}
    (hσ : IsFrobeniusCompatibleAtDeg Fq₁ K₁ L₁ σ n) :
    IsFrobeniusCompatibleAtDeg Fq₂ K₂ L₂ (RingEquiv.algAutCongr eK eL hKL σ) n := by
  let eC := constFieldRingEquiv eFq eL hFqL
  have hcard : Fintype.card Fq₂ = Fintype.card Fq₁ := Fintype.card_congr eFq.toEquiv.symm
  have hfrob : ∀ c : algebraicClosure Fq₁ L₁,
      eC (constantFieldFrobenius Fq₁ L₁ c) = constantFieldFrobenius Fq₂ L₂ (eC c) := fun c ↦ by
    rw [constantFieldFrobenius_apply, constantFieldFrobenius_apply, hcard, map_pow]
  have hfrob_inv : ∀ c : algebraicClosure Fq₁ L₁,
      eC ((constantFieldFrobenius Fq₁ L₁)⁻¹ c) = (constantFieldFrobenius Fq₂ L₂)⁻¹ (eC c) :=
    fun c ↦ (constantFieldFrobenius Fq₂ L₂).injective (by
      rw [← hfrob, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
        ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
  have hfrob_zpow : ∀ (m : ℤ) (c : algebraicClosure Fq₁ L₁),
      eC (((constantFieldFrobenius Fq₁ L₁) ^ m) c) =
        ((constantFieldFrobenius Fq₂ L₂) ^ m) (eC c) := fun m ↦ by
    induction m using Int.induction_on with
    | zero => intro c; simp
    | succ k ih =>
      intro c
      rw [zpow_add_one, zpow_add_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hfrob]
    | pred k ih =>
      intro c
      rw [zpow_sub_one, zpow_sub_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hfrob_inv]
  rw [isFrobeniusCompatibleAtDeg_iff] at hσ ⊢
  apply AlgEquiv.ext
  intro c
  obtain ⟨c₁, rfl⟩ := eC.surjective c
  rw [← hfrob_zpow n c₁, ← hσ]
  apply Subtype.ext
  change RingEquiv.algAutCongr eK eL hKL σ (eL c₁.val) = eL (σ c₁.val)
  rw [RingEquiv.algAutCongr_apply, eL.symm_apply_apply]

omit [Fintype Fq₁] [Fintype Fq₂] in
private theorem isUnramified_transfer [Algebra.IsIntegral K₁ L₁] [Algebra.IsIntegral K₂ L₂]
    (eFq : Fq₁ ≃+* Fq₂) (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hFqK : ∀ c, eK (algebraMap Fq₁ K₁ c) = algebraMap Fq₂ K₂ (eFq c))
    (hFqL : ∀ c, eL (algebraMap Fq₁ L₁ c) = algebraMap Fq₂ L₂ (eFq c))
    (hKL : ∀ x, eL (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (eK x))
    {P₁ : Place Fq₁ K₁} (hP₁ : P₁.IsUnramified (k' := Fq₁) (F' := L₁)) :
    (Place.equivOfRingEquiv eFq eK hFqK P₁).IsUnramified (k' := Fq₂) (F' := L₂) := by
  let ePK := Place.equivOfRingEquiv eFq eK hFqK
  let ePL := Place.equivOfRingEquiv eFq eL hFqL
  rw [Place.isUnramified_iff] at hP₁ ⊢
  constructor
  · obtain ⟨Q₁, hQ₁⟩ := hP₁.1
    refine ⟨ePL Q₁, ?_⟩
    rw [Place.restrict_equivOfRingEquiv eFq eL hFqL eK hKL hFqK Q₁, hQ₁]
  · intro Q₂ hQ₂
    let Q₁ := ePL.symm Q₂
    have hQ₁Q₂ : ePL Q₁ = Q₂ := ePL.apply_symm_apply Q₂
    have hQ₁ : Q₁.restrict Fq₁ K₁ = P₁ := ePK.injective <| by
      rw [← Place.restrict_equivOfRingEquiv eFq eL hFqL eK hKL hFqK Q₁, hQ₁Q₂, hQ₂]
    obtain ⟨hram₁, hsep₁⟩ := hP₁.2 Q₁ hQ₁
    constructor
    · rw [← hQ₁Q₂, Place.ramificationIdx_equivOfRingEquiv_of_comm eFq eL hFqL eK hKL Q₁]
      exact hram₁
    · have hr : Q₂.restrict Fq₂ K₂ = ePK (Q₁.restrict Fq₁ K₁) := by
        rw [← hQ₁Q₂]; exact Place.restrict_equivOfRingEquiv eFq eL hFqL eK hKL hFqK Q₁
      let iK : (Q₁.restrict Fq₁ K₁).integers ≃+* (Q₂.restrict Fq₂ K₂).integers :=
        (Place.integersEquivOfRingEquiv eFq eK hFqK (Q₁.restrict Fq₁ K₁)).trans
          (RingEquiv.subringCongr (congrArg (fun P ↦ P.integers.toSubring) hr.symm))
      let iL : Q₁.integers ≃+* Q₂.integers :=
        (Place.integersEquivOfRingEquiv eFq eL hFqL Q₁).trans
          (RingEquiv.subringCongr (congrArg (fun P ↦ P.integers.toSubring) hQ₁Q₂))
      refine Algebra.IsSeparable.of_equiv_equiv
        (IsLocalRing.ResidueField.mapEquiv iK) (IsLocalRing.ResidueField.mapEquiv iL) ?_
      ext x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      simp only [RingHom.comp_apply, RingHom.coe_coe, IsLocalRing.ResidueField.mapEquiv_apply,
        IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue]
      congr 1
      ext
      change algebraMap K₂ L₂
          (Place.integersEquivOfRingEquiv eFq eK hFqK (Q₁.restrict Fq₁ K₁) x : K₂) =
        (Place.integersEquivOfRingEquiv eFq eL hFqL Q₁
          (algebraMap (Q₁.restrict Fq₁ K₁).integers Q₁.integers x) : L₂)
      rw [Place.coe_integersEquivOfRingEquiv, Place.coe_integersEquivOfRingEquiv]
      exact (hKL (x : K₁)).symm

private theorem hasUnramifiedPlaceArtinSymbol_transfer
    [Algebra.IsIntegral K₁ L₁] [Algebra.IsIntegral K₂ L₂]
    (eFq : Fq₁ ≃+* Fq₂) (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hFqK : ∀ c, eK (algebraMap Fq₁ K₁ c) = algebraMap Fq₂ K₂ (eFq c))
    (hFqL : ∀ c, eL (algebraMap Fq₁ L₁ c) = algebraMap Fq₂ L₂ (eFq c))
    (hKL : ∀ x, eL (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (eK x))
    {P₁ : Place Fq₁ K₁} {σ : L₁ ≃ₐ[K₁] L₁}
    (h : HasUnramifiedPlaceArtinSymbol Fq₁ K₁ L₁ P₁ σ) :
    HasUnramifiedPlaceArtinSymbol Fq₂ K₂ L₂
      (Place.equivOfRingEquiv eFq eK hFqK P₁) (RingEquiv.algAutCongr eK eL hKL σ) := by
  let ePK := Place.equivOfRingEquiv eFq eK hFqK
  let ePL := Place.equivOfRingEquiv eFq eL hFqL
  obtain ⟨hunram₁, Q₁, hQ₁, hσ₁, hfrob₁⟩ := h
  refine ⟨isUnramified_transfer eFq eK eL hFqK hFqL hKL hunram₁, ePL Q₁, ?_, ?_⟩
  · rw [Place.restrict_equivOfRingEquiv eFq eL hFqL eK hKL hFqK Q₁, hQ₁]
  · have hσ₂ : RingEquiv.algAutCongr eK eL hKL σ ∈ (ePL Q₁).integers.decompositionSubgroup K₂ := by
      rw [ValuationSubring.mem_decompositionSubgroup_iff]
      intro y
      rw [Place.mem_integers_iff, Place.mem_integers_iff, Place.valuation_equivOfRingEquiv,
        Place.valuation_equivOfRingEquiv, RingEquiv.algAutCongr_apply, eL.symm_apply_apply]
      have h1 := (ValuationSubring.mem_decompositionSubgroup_iff Q₁.integers σ).1 hσ₁ (eL.symm y)
      simpa only [Place.mem_integers_iff] using h1
    refine ⟨hσ₂, fun x ↦ ?_⟩
    let iL := Place.integersEquivOfRingEquiv eFq eL hFqL Q₁
    let eRes := IsLocalRing.ResidueField.mapEquiv iL
    obtain ⟨z, rfl⟩ := eRes.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    have hcard : Fintype.card Fq₂ = Fintype.card Fq₁ := Fintype.card_congr eFq.toEquiv.symm
    have hdeg : (ePK P₁).degree = P₁.degree := Place.degree_equivOfRingEquiv eFq eK hFqK P₁
    have hact : (⟨RingEquiv.algAutCongr eK eL hKL σ, hσ₂⟩ :
        (ePL Q₁).integers.decompositionSubgroup K₂) • iL a =
        iL ((⟨σ, hσ₁⟩ : Q₁.integers.decompositionSubgroup K₁) • a) := by
      apply Subtype.ext
      rw [ValuationSubring.coe_decompositionSubgroup_smul, Place.coe_integersEquivOfRingEquiv,
        Place.coe_integersEquivOfRingEquiv, ValuationSubring.coe_decompositionSubgroup_smul,
        RingEquiv.algAutCongr_apply, eL.symm_apply_apply]
    have heRes_res : ∀ b : Q₁.integers,
        eRes (IsLocalRing.residue Q₁.integers b) =
          IsLocalRing.residue (ePL Q₁).integers (iL b) := fun _ ↦ rfl
    conv_lhs =>
      rw [heRes_res, Place.residueAut_residue, hact, ← heRes_res, ← Place.residueAut_residue,
        hfrob₁, map_pow, ← hcard, ← hdeg]

end GaloisTransport

/-! ### 4. Universe-polymorphic Global Function-Field Abelian Class Field Theory -/

/-- **Global Function-Field Abelian Class Field Theory** (arbitrary universes):
for any one-variable algebraic function field `K / Fq` over a finite field and any open
finite-index subgroup `H ≤ 𝔸_Kˣ` containing `Kˣ`, there exist a finite abelian Galois extension
`L / K` in the same universe as `K` and a global Artin homomorphism `θ : 𝔸_Kˣ →* Gal(L/K)`
satisfying all four axioms of `IsFunctionFieldArtinMap`. -/
theorem functionField_global_classFieldTheory.{u, v}
    {Fq : Type u} [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    (H : Subgroup (FunctionFieldIdeleGroup Fq K))
    (hH_open : IsOpen (H : Set (FunctionFieldIdeleGroup Fq K))) (hH_fin : H.FiniteIndex)
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ H) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra Fq L) (_ : Algebra K L)
      (_ : IsScalarTower Fq K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (_ : IsMulCommutative (L ≃ₐ[K] L))
      (θ : FunctionFieldIdeleGroup Fq K →* (L ≃ₐ[K] L)),
      Function.Surjective θ ∧ θ.ker = H ∧
        (∀ z : FunctionFieldIdeleGroup Fq K,
          IsFrobeniusCompatibleAtDeg Fq K L (θ z) (ideleDegree z)) ∧
        ∀ P : Place Fq K, localUnitIdeleSubgroup P ≤ H →
          ∀ u : P.Completionˣ, P.completionPlace.ord (u : P.Completion) = 1 →
            HasUnramifiedPlaceArtinSymbol Fq K L P (θ (ofPlaceCompletionUnits P u)) := by
  have _ : Countable K := countable_of_isFunctionField hK
  have _ : Small.{0} Fq := Countable.toSmall Fq
  have _ : Small.{0} K := Countable.toSmall K
  let Fq₀ : Type := Shrink.{0} Fq
  let _ : Field Fq₀ := (equivShrink Fq).symm.field
  let _ : Fintype Fq₀ := Fintype.ofEquiv Fq (equivShrink Fq)
  let eFq : Fq ≃+* Fq₀ :=
    { toEquiv := equivShrink Fq
      map_mul' := fun x y ↦ by
        change equivShrink Fq (x * y) =
          equivShrink Fq ((equivShrink Fq).symm (equivShrink Fq x) *
            (equivShrink Fq).symm (equivShrink Fq y))
        simp
      map_add' := fun x y ↦ by
        change equivShrink Fq (x + y) =
          equivShrink Fq ((equivShrink Fq).symm (equivShrink Fq x) +
            (equivShrink Fq).symm (equivShrink Fq y))
        simp }
  let K₀ : Type := Shrink.{0} K
  let _ : Field K₀ := (equivShrink K).symm.field
  let eK : K ≃+* K₀ :=
    { toEquiv := equivShrink K
      map_mul' := fun x y ↦ by
        change equivShrink K (x * y) =
          equivShrink K ((equivShrink K).symm (equivShrink K x) *
            (equivShrink K).symm (equivShrink K y))
        simp
      map_add' := fun x y ↦ by
        change equivShrink K (x + y) =
          equivShrink K ((equivShrink K).symm (equivShrink K x) +
            (equivShrink K).symm (equivShrink K y))
        simp }
  let _ : Algebra Fq₀ K₀ :=
    (eK.toRingHom.comp ((algebraMap Fq K).comp eFq.symm.toRingHom)).toAlgebra
  have hFqK : ∀ c : Fq, eK (algebraMap Fq K c) = algebraMap Fq₀ K₀ (eFq c) := fun c ↦ by
    change eK (algebraMap Fq K c) = eK (algebraMap Fq K (eFq.symm (eFq c)))
    simp
  have hK₀ : IsFunctionField Fq₀ K₀ := isFunctionField_of_ringEquiv eFq eK hFqK hK
  let eId := ideleGroupEquiv eFq eK hFqK
  let H₀ : Subgroup (FunctionFieldIdeleGroup Fq₀ K₀) := H.map eId.toMonoidHom
  have hH₀_open : IsOpen (H₀ : Set (FunctionFieldIdeleGroup Fq₀ K₀)) := by
    have hpre : (H₀ : Set (FunctionFieldIdeleGroup Fq₀ K₀)) = eId.symm ⁻¹' H := by
      ext y
      simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Set.mem_preimage, H₀]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, eId.symm_apply_apply]; exact hx,
        fun hy ↦ ⟨eId.symm y, hy, eId.apply_symm_apply y⟩⟩
    rw [hpre]
    exact hH_open.preimage (continuous_ideleGroupEquiv_symm eFq eK hFqK)
  have hH₀_fin : H₀.FiniteIndex := by
    have hcomap : H₀.comap eId.toMonoidHom = H := by
      ext x
      simp [H₀]
    have hidx : H₀.index = H.index :=
      (Subgroup.index_comap_of_surjective H₀ eId.surjective).symm.trans
        (congrArg Subgroup.index hcomap)
    exact ⟨by rw [hidx]; exact hH_fin.index_ne_zero⟩
  have hprin₀ : (functionFieldPrincipalIdeleHom hK₀).range ≤ H₀ := by
    rintro _ ⟨x₀, rfl⟩
    refine ⟨functionFieldPrincipalIdeleHom hK (Units.map eK.symm.toMonoidHom x₀),
      hprin ⟨_, rfl⟩, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, ideleGroupEquiv_principal]
    congr 1
    apply Units.ext
    simp
  obtain ⟨L₀, _, _, _, _, _, _, _, θ₀, hθ₀_surj, hθ₀_ker, hθ₀_frob, hθ₀_artin⟩ :=
    functionField_global_classFieldTheory_type0 hK₀ H₀ hH₀_open hH₀_fin hprin₀
  let L : Type v := ULift.{v, 0} L₀
  let eL : L₀ ≃+* L := ULift.ringEquiv.symm
  let _ : Algebra Fq L :=
    (eL.toRingHom.comp ((algebraMap Fq₀ L₀).comp eFq.toRingHom)).toAlgebra
  let _ : Algebra K L :=
    (eL.toRingHom.comp ((algebraMap K₀ L₀).comp eK.toRingHom)).toAlgebra
  have hFqL : ∀ c : Fq₀, eL (algebraMap Fq₀ L₀ c) = algebraMap Fq L (eFq.symm c) := fun c ↦ by
    change eL (algebraMap Fq₀ L₀ c) = eL (algebraMap Fq₀ L₀ (eFq (eFq.symm c)))
    simp
  have hKL : ∀ x : K₀, eL (algebraMap K₀ L₀ x) = algebraMap K L (eK.symm x) := fun x ↦ by
    change eL (algebraMap K₀ L₀ x) = eL (algebraMap K₀ L₀ (eK (eK.symm x)))
    simp
  have hFqK' : ∀ c : Fq₀, eK.symm (algebraMap Fq₀ K₀ c) = algebraMap Fq K (eFq.symm c) := fun c ↦
    eK.injective (by simp [hFqK])
  have _ : IsScalarTower Fq K L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change eL (algebraMap Fq₀ L₀ (eFq c)) = eL (algebraMap K₀ L₀ (eK (algebraMap Fq K c)))
    rw [hFqK, IsScalarTower.algebraMap_apply Fq₀ K₀ L₀]
  have hcompKL : (algebraMap K L).comp (eK.symm : K₀ →+* K) =
      (eL : L₀ →+* L).comp (algebraMap K₀ L₀) :=
    RingHom.ext fun x ↦ (hKL x).symm
  have _ : FiniteDimensional K L := Module.Finite.of_equiv_equiv eK.symm eL hcompKL
  have _ : Algebra.IsSeparable K L := Algebra.IsSeparable.of_equiv_equiv eK.symm eL hcompKL
  have _ : Normal K L := Normal.of_equiv_equiv (f := eK.symm) (g := eL) hcompKL
  have _ : IsGalois K L := ⟨⟩
  let eGal := RingEquiv.algAutCongr eK.symm eL hKL
  have _ : IsMulCommutative (L ≃ₐ[K] L) :=
    ⟨⟨fun a b ↦ by
      obtain ⟨a₀, rfl⟩ := eGal.surjective a
      obtain ⟨b₀, rfl⟩ := eGal.surjective b
      exact (map_mul eGal a₀ b₀).symm.trans
        ((congrArg eGal (IsMulCommutative.is_comm.comm a₀ b₀)).trans (map_mul eGal b₀ a₀))⟩⟩
  let θ : FunctionFieldIdeleGroup Fq K →* (L ≃ₐ[K] L) :=
    eGal.toMonoidHom.comp (θ₀.comp eId.toMonoidHom)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, θ, ?_, ?_, ?_, ?_⟩
  · exact eGal.surjective.comp (hθ₀_surj.comp eId.surjective)
  · ext a
    simp only [θ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [EmbeddingLike.map_eq_one_iff]
    change eId a ∈ θ₀.ker ↔ a ∈ H
    rw [hθ₀_ker]
    simp [H₀]
  · intro z
    have hdeg : ideleDegree (eId z) = ideleDegree z := ideleDegree_ideleGroupEquiv eFq eK hFqK z
    rw [← hdeg]
    exact isFrobeniusCompatibleAtDeg_transfer eFq.symm eK.symm eL hFqL hKL (hθ₀_frob (eId z))
  · intro P hP u hu
    let P₀ := Place.equivOfRingEquiv eFq eK hFqK P
    have hP₀ : localUnitIdeleSubgroup P₀ ≤ H₀ := by
      rw [← localUnitIdeleSubgroup_map_ideleGroupEquiv eFq eK hFqK P]
      exact Subgroup.map_mono hP
    let u₀ : P₀.Completionˣ :=
      Units.map (completionEquivOfRingEquiv eFq eK hFqK P).toRingHom.toMonoidHom u
    have hu₀ : P₀.completionPlace.ord (u₀ : P₀.Completion) = 1 := by
      change P₀.completionPlace.ord
        (completionEquivOfRingEquiv eFq eK hFqK P (u : P.Completion)) = 1
      rw [completionPlace_ord_completionEquivOfRingEquiv]
      exact hu
    have hsym := hasUnramifiedPlaceArtinSymbol_transfer eFq.symm eK.symm eL hFqK' hFqL hKL
      (hθ₀_artin P₀ hP₀ u₀ hu₀)
    have hPeq : Place.equivOfRingEquiv eFq.symm eK.symm hFqK' P₀ = P :=
      Place.ext (Valuation.ext fun z ↦ by simp [P₀])
    have hθeq : θ (ofPlaceCompletionUnits P u) =
        RingEquiv.algAutCongr eK.symm eL hKL (θ₀ (ofPlaceCompletionUnits P₀ u₀)) := by
      change eGal (θ₀ (eId (ofPlaceCompletionUnits P u))) = eGal (θ₀ (ofPlaceCompletionUnits P₀ u₀))
      rw [ideleGroupEquiv_ofPlaceCompletionUnits]
    rw [hθeq, ← hPeq]
    exact hsym

end TauCeti.FunctionField

end
