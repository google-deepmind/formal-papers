module

public import TauCeti.RingTheory.CohenMacaulay.Ring

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Hironaka's Miracle Flatness, Projectivity, and Freeness Criteria

This module establishes automatic locality for integral and module-finite homomorphisms between
local rings, local and finite four-way Hironaka miracle flatness and freeness `List.TFAE`
equivalences over regular local rings, and global Hironaka projectivity and flatness criteria over
regular rings and regular integral domains.

## Main declarations

- `IsLocalRing.isLocalHom_of_isIntegral`, `IsLocalRing.isLocalHom_of_finite`: automatic locality of
  integral and module-finite homomorphisms between local rings.
- `IsRegularLocalRing.isCohenMacaulay_and_ringKrullDim_eq_iff_flat_module`,
  `IsRegularLocalRing.isCohenMacaulay_and_ringKrullDim_eq_iff_flat`,
  `IsRegularLocalRing.ring_isCohenMacaulay_and_ringKrullDim_eq_iff_flat`,
  `IsRegularLocalRing.finite_miracle_flatness_tfae`,
  `IsRegularLocalRing.finite_self_miracle_flatness_tfae`,
  `IsRegularLocalRing.isCohenMacaulay_iff_free_of_injective`,
  `IsRegularLocalRing.isCohenMacaulay_iff_free_of_faithfulSMul`: local and finite Hironaka miracle
  flatness and freeness criteria over regular local rings.
- `IsRegularRing.hironaka_projective_tfae`, `IsRegularRing.isCohenMacaulay_iff_projective`,
  `IsRegularRing.isCohenMacaulay_iff_flat`, `IsRegularRing.height_eq_height_under_of_isTorsionFree`,
  `IsRegularRing.isCohenMacaulay_tfae_of_isTorsionFree`,
  `IsRegularRing.isCohenMacaulay_iff_projective_of_isTorsionFree`,
  `IsRegularRing.isCohenMacaulay_iff_flat_of_isTorsionFree`: global Hironaka projectivity and
  flatness criteria over regular rings and regular integral domains.

## References

* Tomohiro Okuma, Kei-ichi Watanabe, Ken-ichi Yoshida, *Gorensteinness for normal tangent cones
  of elliptic ideals*, arXiv:2302.07991 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open IsLocalRing

universe u v

/-! ### Universe-polymorphic flat local Cohen–Macaulay bridge and automatic locality -/

/-- Universe-polymorphic form of `Module.isCohenMacaulay_self_iff_of_flat` for a flat local
homomorphism `R → S` of Noetherian local rings in independent universes `Type u` and `Type v`. -/
private theorem isCohenMacaulay_self_iff_of_flat_univ {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalHom (algebraMap R S)] [Module.Flat R S] :
    Module.IsCohenMacaulay S S ↔
      Module.IsCohenMacaulay R R ∧
        Module.IsCohenMacaulay S (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  let eR : ULift.{v} R ≃+* R := ULift.ringEquiv
  let eS : ULift.{u} S ≃+* S := ULift.ringEquiv
  let f : ULift.{v} R →+* ULift.{u} S := (eS.symm.toRingHom.comp (algebraMap R S)).comp eR.toRingHom
  let alg : Algebra (ULift.{v} R) (ULift.{u} S) := f.toAlgebra
  have : IsLocalRing (ULift.{v} R) := eR.symm.isLocalRing
  have : IsLocalRing (ULift.{u} S) := eS.symm.isLocalRing
  have : IsNoetherianRing (ULift.{v} R) := isNoetherianRing_of_ringEquiv R eR.symm
  have : IsNoetherianRing (ULift.{u} S) := isNoetherianRing_of_ringEquiv S eS.symm
  have hf_loc : IsLocalHom f := by
    have : IsLocalHom eS.symm.toRingHom := .of_surjective _ eS.symm.surjective
    have : IsLocalHom eR.toRingHom := .of_surjective _ eR.surjective
    have : IsLocalHom (eS.symm.toRingHom.comp (algebraMap R S)) := RingHom.isLocalHom_comp _ _
    exact RingHom.isLocalHom_comp _ _
  have hflat : @Module.Flat (ULift.{v} R) (ULift.{u} S) _ _ alg.toModule :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective eR.bijective)
      (RingHom.Flat.comp ((RingHom.flat_algebraMap_iff).mpr inferInstance)
        (RingHom.Flat.of_bijective eS.symm.bijective))
  have h := @Module.isCohenMacaulay_self_iff_of_flat (ULift.{v} R) (ULift.{u} S) _ _ alg _ _ _ _
    hf_loc hflat
  set I := (maximalIdeal R).map (algebraMap R S)
  set I' := (maximalIdeal (ULift.{v} R)).map (@algebraMap (ULift.{v} R) (ULift.{u} S) _ _ alg)
  have : Nontrivial (S ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap R S)).ne
  have : IsLocalRing (S ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : Nontrivial (ULift.{u} S ⧸ I') :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top f).ne
  have : IsLocalRing (ULift.{u} S ⧸ I') := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hI : I'.map eS.toRingHom = I := by
    change (Ideal.map f (maximalIdeal (ULift.{v} R))).map eS.toRingHom = I
    rw [Ideal.map_map]
    have hcomp : eS.toRingHom.comp ((eS.symm.toRingHom.comp (algebraMap R S)).comp eR.toRingHom) =
        (algebraMap R S).comp eR.toRingHom := by ext x; simp
    rw [hcomp, ← Ideal.map_map]
    exact congrArg (Ideal.map (algebraMap R S)) (map_ringEquiv_maximalIdeal eR)
  let eQ : (ULift.{u} S ⧸ I') ≃+* (S ⧸ I) := Ideal.quotientEquiv I' I eS hI.symm
  have hsurj' : Function.Surjective (algebraMap (ULift.{u} S) (ULift.{u} S ⧸ I')) :=
    Ideal.Quotient.mk_surjective
  have hsurj : Function.Surjective (algebraMap S (S ⧸ I)) := Ideal.Quotient.mk_surjective
  rw [← eS.isCohenMacaulay_self_iff, h, eR.isCohenMacaulay_self_iff,
    Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective hsurj', eQ.isCohenMacaulay_self_iff,
    ← Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective hsurj]

namespace IsLocalRing

/-- Every integral algebra homomorphism `(A, 𝔪_A) → (B, 𝔪_B)` between commutative local rings is
automatically a local homomorphism (without requiring injectivity). -/
theorem isLocalHom_of_isIntegral (A : Type u) (B : Type v)
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
    [Algebra.IsIntegral A B] : IsLocalHom (algebraMap A B) :=
  ((local_hom_tfae (algebraMap A B)).out 5 1).mp
    (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (maximalIdeal B)))

/-- Every module-finite algebra homomorphism `(A, 𝔪_A) → (B, 𝔪_B)` between commutative local rings
is automatically a local homomorphism. -/
theorem isLocalHom_of_finite (A : Type u) (B : Type v)
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
    [Module.Finite A B] : IsLocalHom (algebraMap A B) :=
  isLocalHom_of_isIntegral A B

end IsLocalRing

/-! ### Hironaka's miracle flatness and freeness criterion -/

namespace IsRegularLocalRing

section LocalHom

variable {A : Type u} {B : Type v} [CommRing A] [IsRegularLocalRing A]
  [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]

/-- **Hironaka's miracle flatness equivalence (module closed-fibre form).** Along a local
homomorphism `(A, 𝔪_A) → (B, 𝔪_B)` of Noetherian local rings with `A` regular, `B` is
Cohen–Macaulay over itself with `dim B = dim A + dim (B ⧸ 𝔪_A B)` if and only if `B` is flat over
`A` and the closed fibre `B ⧸ 𝔪_A B` is Cohen–Macaulay as a `B`-module. -/
theorem isCohenMacaulay_and_ringKrullDim_eq_iff_flat_module :
    (Module.IsCohenMacaulay B B ∧
      ringKrullDim B =
        ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B))) ↔
      (Module.Flat A B ∧
        Module.IsCohenMacaulay B (B ⧸ (maximalIdeal A).map (algebraMap A B))) := by
  refine ⟨fun ⟨hCM, hdim⟩ ↦ ?_, fun ⟨hflat, hfib⟩ ↦ ?_⟩
  · have : Module.Flat A B := TauCeti.Algebra.flat_of_isCohenMacaulay hCM hdim
    exact ⟨this, ((isCohenMacaulay_self_iff_of_flat_univ (R := A) (S := B)).mp hCM).2⟩
  · exact ⟨(isCohenMacaulay_self_iff_of_flat_univ (R := A) (S := B)).mpr
      ⟨TauCeti.IsRegularLocalRing.isCohenMacaulay, hfib⟩,
      TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal A⟩

/-- **Hironaka's miracle flatness equivalence (local homomorphism form).** Along a local
homomorphism `(A, 𝔪_A) → (B, 𝔪_B)` of Noetherian local rings with `A` regular, `B` is
Cohen–Macaulay over itself with `dim B = dim A + dim (B ⧸ 𝔪_A B)` if and only if `B` is flat over
`A` and the closed fibre `B ⧸ 𝔪_A B` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_and_ringKrullDim_eq_iff_flat :
    (Module.IsCohenMacaulay B B ∧
      ringKrullDim B =
        ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B))) ↔
      (Module.Flat A B ∧
        TauCeti.Ring.IsCohenMacaulay (B ⧸ (maximalIdeal A).map (algebraMap A B))) := by
  set I := (maximalIdeal A).map (algebraMap A B)
  have : Nontrivial (B ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap A B)).ne
  have : IsLocalRing (B ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hsurj : Function.Surjective (algebraMap B (B ⧸ I)) := Ideal.Quotient.mk_surjective
  rw [isCohenMacaulay_and_ringKrullDim_eq_iff_flat_module,
    Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective hsurj,
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing]

/-- Ring-predicate variant of `IsRegularLocalRing.isCohenMacaulay_and_ringKrullDim_eq_iff_flat`
using `TauCeti.Ring.IsCohenMacaulay B`. -/
theorem ring_isCohenMacaulay_and_ringKrullDim_eq_iff_flat :
    (TauCeti.Ring.IsCohenMacaulay B ∧
      ringKrullDim B =
        ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B))) ↔
      (Module.Flat A B ∧
        TauCeti.Ring.IsCohenMacaulay (B ⧸ (maximalIdeal A).map (algebraMap A B))) := by
  rw [TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    isCohenMacaulay_and_ringKrullDim_eq_iff_flat]

end LocalHom

section FiniteLocal

variable {A : Type u} {B : Type v} [CommRing A] [IsRegularLocalRing A]
  [CommRing B] [IsLocalRing B] [Algebra A B] [Module.Finite A B]

/-- **Hironaka's four-way miracle flatness and freeness `List.TFAE` for finite local algebras.**
Let `(A, 𝔪_A)` be a regular local ring and let `(B, 𝔪_B)` be a local ring that is finitely
generated as an `A`-module. Then `algebraMap A B` is automatically local, `B` is Noetherian, and
the following four conditions are equivalent:
1. `TauCeti.Ring.IsCohenMacaulay B ∧ ringKrullDim B = ringKrullDim A`;
2. `Module.Flat A B`;
3. `Module.Projective A B`;
4. `Module.Free A B`. -/
theorem finite_miracle_flatness_tfae :
    List.TFAE
      [TauCeti.Ring.IsCohenMacaulay B ∧ ringKrullDim B = ringKrullDim A,
        Module.Flat A B, Module.Projective A B, Module.Free A B] := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have : IsLocalHom (algebraMap A B) := IsLocalRing.isLocalHom_of_finite A B
  have : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  set I := (maximalIdeal A).map (algebraMap A B)
  have hfib_dim : ringKrullDim (B ⧸ I) = 0 := TauCeti.ringKrullDim_quotient_map_maximalIdeal_eq_zero
  have : Ring.KrullDimLE 0 (B ⧸ I) := Ring.krullDimLE_iff.mpr hfib_dim.le
  have hfib_cm : TauCeti.Ring.IsCohenMacaulay (B ⧸ I) := .of_krullDimLE_zero
  tfae_have 1 ↔ 2 := by
    simpa only [I, hfib_dim, add_zero, and_iff_left hfib_cm] using
      ring_isCohenMacaulay_and_ringKrullDim_eq_iff_flat (A := A) (B := B)
  tfae_have 2 → 4 := fun _ ↦ Module.free_of_flat_of_isLocalRing
  tfae_have 4 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 2 := fun _ ↦ inferInstance
  tfae_finish

/-- Module-predicate variant of `IsRegularLocalRing.finite_miracle_flatness_tfae` using
`Module.IsCohenMacaulay B B`. -/
theorem finite_self_miracle_flatness_tfae :
    List.TFAE
      [Module.IsCohenMacaulay B B ∧ ringKrullDim B = ringKrullDim A,
        Module.Flat A B, Module.Projective A B, Module.Free A B] := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  rw [← TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing]
  exact finite_miracle_flatness_tfae

/-- Over a regular local ring `A`, an injective module-finite local `A`-algebra `B` is a
Cohen–Macaulay ring if and only if `B` is free as an `A`-module. -/
theorem isCohenMacaulay_iff_free_of_injective (hinj : Function.Injective (algebraMap A B)) :
    TauCeti.Ring.IsCohenMacaulay B ↔ Module.Free A B := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have hdim : ringKrullDim B = ringKrullDim A :=
    TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
  have h14 := (finite_miracle_flatness_tfae (A := A) (B := B)).out 1 4
  simpa only [hdim, and_true] using h14

/-- Typeclass `[FaithfulSMul A B]` variant of
`IsRegularLocalRing.isCohenMacaulay_iff_free_of_injective`. -/
theorem isCohenMacaulay_iff_free_of_faithfulSMul [FaithfulSMul A B] :
    TauCeti.Ring.IsCohenMacaulay B ↔ Module.Free A B :=
  isCohenMacaulay_iff_free_of_injective (FaithfulSMul.algebraMap_injective A B)

end FiniteLocal

end IsRegularLocalRing

namespace IsRegularRing

private lemma ringKrullDim_localization_closedFibre_eq_zero {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] (N : Ideal B) [N.IsMaximal] :
    let p := N.under A
    let _ := Localization.AtPrime.algebraOfLiesOver p N
    ringKrullDim (Localization.AtPrime N ⧸
      (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime N))) = 0 := by
  intro p _
  have hmap : p.map (algebraMap A (Localization.AtPrime N)) =
      (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime N)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  rw [← hmap]
  exact Ideal.ringKrullDim_localization_atPrime_quotient_map_eq_zero p N

section GlobalModuleFinite

variable {A : Type u} {B : Type v} [CommRing A] [IsRegularRing A]
  [CommRing B] [Algebra A B] [Module.Finite A B]

/-- **Global Hironaka projectivity and flatness `List.TFAE` over regular rings.** Let `A` be a
regular ring and let `B` be a commutative `A`-algebra that is finitely generated as an `A`-module.
If `N.height = (N.under A).height` for every maximal ideal `N` of `B`, then
`TauCeti.Ring.IsCohenMacaulay B`, `Module.Projective A B`, and `Module.Flat A B` are equivalent. -/
theorem hironaka_projective_tfae
    (hht : ∀ (N : Ideal B) [N.IsMaximal], N.height = (N.under A).height) :
    List.TFAE [TauCeti.Ring.IsCohenMacaulay B, Module.Projective A B, Module.Flat A B] := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 2 := fun _ ↦ Module.Flat.projective_of_finitePresentation
  tfae_have 3 → 1 := fun _ ↦ by
    refine TauCeti.Ring.isCohenMacaulay_iff_forall_isMaximal.mpr fun N _ ↦ ?_
    let p := N.under A
    let _ := Localization.AtPrime.algebraOfLiesOver p N
    have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime N)) :=
      Localization.isLocalHom_localRingHom p N _ rfl
    set I := (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime N))
    have hfib0 : ringKrullDim (Localization.AtPrime N ⧸ I) = 0 :=
      ringKrullDim_localization_closedFibre_eq_zero N
    have : Nontrivial (Localization.AtPrime N ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (map_maximalIdeal_lt_top (algebraMap (Localization.AtPrime p) (Localization.AtPrime N))).ne
    have : IsLocalRing (Localization.AtPrime N ⧸ I) :=
      .of_surjective' _ Ideal.Quotient.mk_surjective
    have : Ring.KrullDimLE 0 (Localization.AtPrime N ⧸ I) := Ring.krullDimLE_iff.mpr hfib0.le
    have hsurj : Function.Surjective
        (algebraMap (Localization.AtPrime N) (Localization.AtPrime N ⧸ I)) :=
      Ideal.Quotient.mk_surjective
    exact (isCohenMacaulay_self_iff_of_flat_univ
      (R := Localization.AtPrime p) (S := Localization.AtPrime N)).mpr
      ⟨TauCeti.IsRegularLocalRing.isCohenMacaulay,
        (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective hsurj).mpr
          Module.isCohenMacaulay_of_krullDimLE_zero⟩
  tfae_have 1 → 3 := fun hCM ↦ by
    refine Module.flat_of_isLocalized_maximal B B
      (fun (N : Ideal B) [N.IsMaximal] ↦ Localization.AtPrime N)
      (fun (N : Ideal B) [N.IsMaximal] ↦ Algebra.linearMap B (Localization.AtPrime N))
      fun N _ ↦ ?_
    let p := N.under A
    let _ := Localization.AtPrime.algebraOfLiesOver p N
    have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime N)) :=
      Localization.isLocalHom_localRingHom p N _ rfl
    have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime N) := by
      refine TauCeti.Algebra.flat_of_isCohenMacaulay (hCM.isCohenMacaulay_localization N) ?_
      rw [ringKrullDim_localization_closedFibre_eq_zero N, add_zero,
        IsLocalization.AtPrime.ringKrullDim_eq_height N,
        IsLocalization.AtPrime.ringKrullDim_eq_height p, hht N]
    exact (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl
      (Localization.AtPrime N)).mp inferInstance
  tfae_finish

/-- Pairwise projectivity equivalence from `IsRegularRing.hironaka_projective_tfae`. -/
theorem isCohenMacaulay_iff_projective
    (hht : ∀ (N : Ideal B) [N.IsMaximal], N.height = (N.under A).height) :
    TauCeti.Ring.IsCohenMacaulay B ↔ Module.Projective A B :=
  (hironaka_projective_tfae hht).out 1 2

/-- Pairwise flatness equivalence from `IsRegularRing.hironaka_projective_tfae`. -/
theorem isCohenMacaulay_iff_flat
    (hht : ∀ (N : Ideal B) [N.IsMaximal], N.height = (N.under A).height) :
    TauCeti.Ring.IsCohenMacaulay B ↔ Module.Flat A B :=
  (hironaka_projective_tfae hht).out 1 3

/-- Over a regular integral domain `A`, every module-finite torsion-free commutative `A`-algebra `B`
automatically satisfies `P.height = (P.under A).height` for every ideal `P` of `B` (by normality of
regular rings and Cohen–Seidenberg going-down). -/
theorem height_eq_height_under_of_isTorsionFree [IsDomain A] [Module.IsTorsionFree A B]
    (P : Ideal B) : P.height = (P.under A).height :=
  Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown P

/-- **Unconditional global Hironaka `List.TFAE` over regular integral domains.** For any
module-finite torsion-free commutative algebra `B` over a regular integral domain `A`,
`TauCeti.Ring.IsCohenMacaulay B`, `Module.Projective A B`, and `Module.Flat A B` are equivalent. -/
theorem isCohenMacaulay_tfae_of_isTorsionFree [IsDomain A] [Module.IsTorsionFree A B] :
    List.TFAE [TauCeti.Ring.IsCohenMacaulay B, Module.Projective A B, Module.Flat A B] :=
  hironaka_projective_tfae fun N _ ↦ height_eq_height_under_of_isTorsionFree N

/-- Over a regular integral domain `A`, a module-finite torsion-free commutative `A`-algebra `B` is
Cohen–Macaulay if and only if `B` is projective as an `A`-module. -/
theorem isCohenMacaulay_iff_projective_of_isTorsionFree [IsDomain A] [Module.IsTorsionFree A B] :
    TauCeti.Ring.IsCohenMacaulay B ↔ Module.Projective A B :=
  (isCohenMacaulay_tfae_of_isTorsionFree (A := A) (B := B)).out 1 2

/-- Over a regular integral domain `A`, a module-finite torsion-free commutative `A`-algebra `B` is
Cohen–Macaulay if and only if `B` is flat as an `A`-module. -/
theorem isCohenMacaulay_iff_flat_of_isTorsionFree [IsDomain A] [Module.IsTorsionFree A B] :
    TauCeti.Ring.IsCohenMacaulay B ↔ Module.Flat A B :=
  (isCohenMacaulay_tfae_of_isTorsionFree (A := A) (B := B)).out 1 3

end GlobalModuleFinite

end IsRegularRing

end
