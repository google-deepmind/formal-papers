/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.CharacterTable.Constituents
public import PaperLib.RepresentationTheory.Induction.MGroup
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.SimpleModule.Isotypic

import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Induction.Clifford.Orbit.Index
import TauCeti.RepresentationTheory.Induction.Clifford.Surjectivity
import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule

/-!
# Quasi-Primitive Representations, Character Primitivity, and Vanishing-Off Subgroups

Homogeneous (nontrivial, completely reducible, isotypic) and quasi-primitive representations in
`FDRep k G`, their full-inertia characterization and Isaacs's Corollary 6.12 (`IsPrimitiveRep` ⇒
`IsQuasiPrimitiveRep`), enumeration-free irreducible constituents, conjugation invariance,
primitive, quasi-primitive (`0 < e`), and monomial characters across arbitrary universes,
cyclic-quotient extensions (Isaacs's Corollary 11.22), vanishing-off subgroups
`PaperLib.RepresentationTheory.vanishingOffSubgroup` (Isaacs, Definition 12.23), and separation
witnesses on `Equiv.Perm (Fin 3)` over `ZMod 3`, `alternatingGroup (Fin 5)` over `ℂ`, and
`DihedralGroup 4` over `ℂ`. All results use standard Lean axioms.

## Main definitions and results

* `PaperLib.FDRep.IsHomogeneous`, `PaperLib.FDRep.isHomogeneous_iff_isIsotypic`,
  `PaperLib.FDRep.isHomogeneous_iff_exists_directSum`: nontrivial completely reducible isotypic
  representations and their `IsIsotypic` and finite positive direct-sum characterizations.
* `PaperLib.FDRep.IsQuasiPrimitiveRep`,
  `PaperLib.FDRep.isQuasiPrimitiveRep_iff_forall_inertia_eq_top`,
  `PaperLib.FDRep.IsPrimitiveRep.isQuasiPrimitiveRep`: quasi-primitive representations, full-inertia
  characterization, and Isaacs's Corollary 6.12 (module form).
* `PaperLib.RepresentationTheory.IsIrreducibleConstituent`, `IsConjInvariant`,
  `IsPrimitiveCharacter`, `primitiveCharacters`, `IsQuasiPrimitiveCharacter`,
  `quasiPrimitiveCharacters`, `IsMonomialCharacter`, `monomialCharacters`: enumeration-free
  character predicates, sets, module bridges, Isaacs's Corollaries 6.12 and 11.22.
* `PaperLib.RepresentationTheory.IsVanishingOffElement`, `vanishingOffSubgroup`,
  `vanishingOffSubgroup_le_iff`, `vanishingOffSubgroup_normal_of_mem_irreducibleCharacters`.
* `PaperLib.FDRep.permThreeSignChar`,
  `PaperLib.FDRep.not_isHomogeneous_permThreeModThreeAugmentation`,
  `PaperLib.FDRep.not_isQuasiPrimitiveRep_dihedralFourTwoDimRep`, and `A₅` / `D₄` character
  separation witnesses.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Ch. 5, 6, 11, 12.
* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), AMS Chelsea 301, Ch. 3 (§§3.4–3.5).
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., GTM, Springer, Ch. XVIII.
* Riad Youmbai, Gang Chen, *On the number of primitive and quasi-primitive irreducible
  characters in finite groups*, arXiv:2305.18574 (2023) (source licensed under CC BY 4.0).

## Tags

representation theory, character theory, quasi-primitive, primitive character,
vanishing-off subgroup
-/

public section

open CategoryTheory
open scoped MonoidAlgebra Pointwise

universe u v w

namespace PaperLib

/-! ### 1. Homogeneous and Quasi-Primitive Representations -/

namespace FDRep

section Definitions

variable {k : Type u} {G : Type v} [Field k] [Group G]

private theorem hom_comm_apply {X Y : FDRep k G} (f : X ⟶ Y) (g : G) (x : X) :
    f.hom.hom.hom (X.ρ g x) = Y.ρ g (f.hom.hom.hom x) := by
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (_root_.FDRep.hom_hom_hom_comm f g) x

private def homToIntertwining {X Y : FDRep k G} (f : X ⟶ Y) :
    _root_.Representation.IntertwiningMap X.ρ Y.ρ :=
  ⟨f.hom.hom.hom, fun g ↦ LinearMap.ext fun x ↦ hom_comm_apply f g x⟩

private theorem homToIntertwining_ne_zero {X Y : FDRep k G} {f : X ⟶ Y} (hf : f ≠ 0) :
    homToIntertwining f ≠ 0 := fun h0 ↦
  hf (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x)))

private theorem simple_actionRes_iff_of_surjective {H : Type w} [Group H] {φ : H →* G}
    (hφ : Function.Surjective φ) (X : FDRep k G) :
    Simple ((Action.res (FGModuleCat k) φ).obj X) ↔ Simple X := by
  rw [_root_.FDRep.simple_iff_isIrreducible]
  change _root_.Representation.IsIrreducible (X.ρ.comp φ) ↔ Simple X
  rw [MonoidHom.isIrreducible_comp_surjective_iff φ hφ, _root_.FDRep.simple_iff_isIrreducible]

private theorem isSemisimpleModule_asModule_of_equiv {G' : Type w} [Group G']
    {V : Type u} {W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : _root_.Representation k G V} {σ : _root_.Representation k G' W}
    (φ : G' →* G) (hφ : Function.Surjective φ) (e : V ≃ₗ[k] W)
    (he : ∀ (g' : G') (v : V), e (ρ (φ g') v) = σ g' (e v))
    (hsemi : IsSemisimpleModule k[G'] (_root_.Representation.asModule σ)) :
    IsSemisimpleModule k[G] (_root_.Representation.asModule ρ) := by
  let o1 : Subrepresentation ρ ≃o Subrepresentation (ρ.comp φ) :=
    { toFun S := ⟨S.toSubmodule, fun g' _ hx ↦ S.apply_mem_toSubmodule (φ g') hx⟩
      invFun T := ⟨T.toSubmodule, fun g _ hx ↦ by
        obtain ⟨g', rfl⟩ := hφ g; exact T.apply_mem_toSubmodule g' hx⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  let eqv : _root_.Representation.Equiv (ρ.comp φ) σ :=
    _root_.Representation.Equiv.mk e fun g' ↦ LinearMap.ext fun v ↦ he g' v
  exact (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
    (@OrderIso.complementedLattice _ _ _ _ _ _
      ((_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
        (ρ.comp φ)).mpr ((LinearEquiv.isSemisimpleModule_iff
          (TauCeti.Representation.asModuleLinearEquivOfEquiv eqv)).mpr hsemi)) o1.symm)

private theorem isSemisimpleModule_asModule_of_iso {W W' : FDRep k G} (e : W ≅ W')
    (h : IsSemisimpleModule k[G] (_root_.Representation.asModule W.ρ)) :
    IsSemisimpleModule k[G] (_root_.Representation.asModule W'.ρ) :=
  isSemisimpleModule_asModule_of_equiv (MonoidHom.id G) Function.surjective_id
    (_root_.FDRep.isoToLinearEquiv e.symm) (fun g w' ↦ hom_comm_apply e.inv g w') h

private theorem isSimpleModule_asModule_of_simple (W : FDRep k G) [Simple W] :
    IsSimpleModule k[G] (_root_.Representation.asModule W.ρ) :=
  let _ : IsSimpleOrder (Submodule k[G] (_root_.Representation.asModule W.ρ)) :=
    (OrderIso.isSimpleOrder_iff (_root_.Subrepresentation.subrepresentationSubmoduleOrderIso
      (ρ := W.ρ))).mp (_root_.FDRep.isIrreducible_of_simple W)
  inferInstance

private theorem isSemisimpleModule_asModule_of_simple (W : FDRep k G) [Simple W] :
    IsSemisimpleModule k[G] (_root_.Representation.asModule W.ρ) :=
  have := isSimpleModule_asModule_of_simple W
  instIsSemisimpleModuleOfIsSimpleModule k[G] (_root_.Representation.asModule W.ρ)

/-- `W : FDRep k G` is *homogeneous* (isotypic) if `W` is nontrivial, completely reducible
(`IsSemisimpleModule k[G] (Representation.asModule W.ρ)`), and there exists a simple
`A : FDRep k G` such that every simple `B : FDRep k G` admitting a nonzero morphism `B ⟶ W` is
isomorphic to `A`. In particular, the zero representation is excluded by `Nontrivial W`. -/
@[expose] def IsHomogeneous (W : FDRep k G) : Prop :=
  Nontrivial W ∧ IsSemisimpleModule k[G] (_root_.Representation.asModule W.ρ) ∧
    ∃ A : FDRep k G, Simple A ∧
      ∀ B : FDRep k G, Simple B → (∃ f : B ⟶ W, f ≠ 0) → Nonempty (B ≅ A)

/-- Characterization of `PaperLib.FDRep.IsHomogeneous` via nontriviality, complete reducibility,
and a simple constituent witness. -/
@[grind =] theorem isHomogeneous_iff (W : FDRep k G) :
    IsHomogeneous W ↔ Nontrivial W ∧ IsSemisimpleModule k[G] (_root_.Representation.asModule W.ρ) ∧
      ∃ A : FDRep k G, Simple A ∧
        ∀ B : FDRep k G, Simple B → (∃ f : B ⟶ W, f ≠ 0) → Nonempty (B ≅ A) := Iff.rfl

/-- Every homogeneous representation is nontrivial. -/
theorem IsHomogeneous.nontrivial {W : FDRep k G} (h : IsHomogeneous W) : Nontrivial W := h.1

/-- Every homogeneous representation is completely reducible (`IsSemisimpleModule`). -/
theorem IsHomogeneous.isSemisimpleModule {W : FDRep k G} (h : IsHomogeneous W) :
    IsSemisimpleModule k[G] (_root_.Representation.asModule W.ρ) := h.2.1

/-- Every homogeneous representation is semisimple as a group representation. -/
theorem IsHomogeneous.isSemisimpleRepresentation {W : FDRep k G} (h : IsHomogeneous W) :
    _root_.Representation.IsSemisimpleRepresentation W.ρ :=
  (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule W.ρ).mpr
    h.isSemisimpleModule

/-- No zero/subsingleton representation is homogeneous. -/
theorem not_isHomogeneous_of_subsingleton {W : FDRep k G} [Subsingleton W] : ¬ IsHomogeneous W :=
  fun h ↦ @false_of_nontrivial_of_subsingleton W h.nontrivial inferInstance

/-- No zero-dimensional representation is homogeneous. -/
theorem not_isHomogeneous_of_finrank_zero {W : FDRep k G} (h0 : Module.finrank k W = 0) :
    ¬ IsHomogeneous W := fun h ↦ have := h.nontrivial; (Module.finrank_pos (R := k) (M := W)).ne' h0

/-- The trivial zero representation `FDRep.of (Representation.trivial k G PUnit)` is not
homogeneous. -/
theorem not_isHomogeneous_zero :
    ¬ IsHomogeneous (_root_.FDRep.of (_root_.Representation.trivial k G PUnit)) :=
  not_isHomogeneous_of_subsingleton

/-- Homogeneity transfers across isomorphisms in `FDRep k G`. -/
theorem IsHomogeneous.of_iso {W W' : FDRep k G} (h : IsHomogeneous W) (e : W ≅ W') :
    IsHomogeneous W' := by
  rcases h with ⟨hNontriv, hSemi, A, hA, hall⟩; have : Nontrivial W := hNontriv
  exact ⟨(_root_.FDRep.isoToLinearEquiv e.symm).toEquiv.nontrivial,
    isSemisimpleModule_asModule_of_iso e hSemi, A, hA, fun B hB ⟨f, hf⟩ ↦
      hall B hB ⟨f ≫ e.inv, fun h0 ↦ hf ((cancel_mono e.inv).mp (h0.trans Limits.zero_comp.symm))⟩⟩

/-- Isomorphic objects of `FDRep k G` are simultaneously homogeneous. -/
theorem isHomogeneous_congr {W W' : FDRep k G} (e : W ≅ W') :
    IsHomogeneous W ↔ IsHomogeneous W' := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private theorem isHomogeneous_of_mulEquiv {G' : Type w} [Group G'] (e : G' ≃* G) {W : FDRep k G}
    (h : IsHomogeneous (G := G') ((Action.res (FGModuleCat k) e.toMonoidHom).obj W)) :
    IsHomogeneous W := by
  rcases h with ⟨hNontriv, hSemi, A', hA', hall⟩
  let F := Action.res (FGModuleCat k) e.toMonoidHom
  let Finv := Action.res (FGModuleCat k) e.symm.toMonoidHom
  have hFinvF : ∀ X : FDRep k G, Finv.obj (F.obj X) = X := fun X ↦ by
    change ((F ⋙ Finv).obj X) = X
    rw [← MonoidHom.actionRes_comp, show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G
      by ext x; exact e.apply_symm_apply x, MonoidHom.actionRes_id]; rfl
  refine ⟨hNontriv, isSemisimpleModule_asModule_of_equiv e.toMonoidHom e.surjective
      (LinearEquiv.refl k W) (fun _ _ ↦ rfl) hSemi, Finv.obj A',
    (simple_actionRes_iff_of_surjective e.symm.surjective A').mpr hA', fun B hB ⟨f, hf⟩ ↦ ?_⟩
  have hFf : F.map f ≠ 0 := fun h0 ↦ hf <| Action.Hom.ext <| FGModuleCat.hom_ext <|
    LinearMap.ext fun b ↦ ConcreteCategory.congr_hom h0 b
  obtain ⟨iso'⟩ :=
    hall (F.obj B) ((simple_actionRes_iff_of_surjective e.surjective B).mpr hB) ⟨F.map f, hFf⟩
  exact ⟨(eqToIso (hFinvF B)).symm ≪≫ Finv.mapIso iso'⟩

/-- Every simple representation `W : FDRep k G` is homogeneous. -/
theorem isHomogeneous_of_simple {W : FDRep k G} (hW : Simple W) : IsHomogeneous W :=
  ⟨(_root_.FDRep.isIrreducible_of_simple W).nontrivial, isSemisimpleModule_asModule_of_simple W,
    W, hW, fun _ _ ⟨f, hf⟩ ↦ ⟨have := isIso_of_hom_simple hf; asIso f⟩⟩

private theorem isAtom_subrepSubmodule {W : FDRep k G}
    (m : Submodule k[G] (_root_.Representation.asModule W.ρ)) [hm : IsSimpleModule k[G] m] :
    IsAtom ((_root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := W.ρ)).symm m) :=
  (_root_.Subrepresentation.isSimpleModule_asSubmodule_iff).mp <|
    ((_root_.Subrepresentation.subrepresentationSubmoduleOrderIso
      (ρ := W.ρ)).apply_symm_apply m).symm ▸ hm

private noncomputable def fdRepOfSimpleSubmodule {W : FDRep k G}
    (m : Submodule k[G] (_root_.Representation.asModule W.ρ)) : FDRep k G :=
  _root_.FDRep.of ((_root_.Subrepresentation.subrepresentationSubmoduleOrderIso
    (ρ := W.ρ)).symm m).toRepresentation

private noncomputable def linearEquivAsModuleOfSimpleSubmodule {W : FDRep k G}
    (m : Submodule k[G] (_root_.Representation.asModule W.ρ)) :
    (_root_.Representation.asModule (fdRepOfSimpleSubmodule m).ρ) ≃ₗ[k[G]] m :=
  (_root_.Subrepresentation.asModuleEquivAsSubmodule _).trans
    (LinearEquiv.ofEq _ _ ((_root_.Subrepresentation.subrepresentationSubmoduleOrderIso
      (ρ := W.ρ)).apply_symm_apply m))

private theorem fdRepOfSimpleSubmodule_props {W : FDRep k G}
    (m : Submodule k[G] (_root_.Representation.asModule W.ρ)) [IsSimpleModule k[G] m] :
    Simple (fdRepOfSimpleSubmodule m) ∧ ∃ f : fdRepOfSimpleSubmodule m ⟶ W, f ≠ 0 :=
  ⟨(_root_.FDRep.simple_iff_isIrreducible _).mpr
    (_root_.Representation.isIrreducible_toRepresentation_of_isAtom (isAtom_subrepSubmodule m)),
    _root_.FDRep.liesOver_iff.mp
      (_root_.FDRep.liesOver_of_ne_bot W (MonoidHom.id G) (isAtom_subrepSubmodule m).1)⟩

private noncomputable def simpleSubmoduleOfHomNeZero {W B : FDRep k G} [Simple B]
    {f : B ⟶ W} (hf : f ≠ 0) :
    { m : Submodule k[G] (_root_.Representation.asModule W.ρ) //
      IsSimpleModule k[G] m ∧ Nonempty ((_root_.Representation.asModule B.ρ) ≃ₗ[k[G]] m) } :=
  let φ := homToIntertwining f
  let hinj : Function.Injective φ :=
    ((_root_.FDRep.isIrreducible_of_simple B).injective_or_eq_zero φ).resolve_right
      (homToIntertwining_ne_zero hf)
  let eMod : _root_.Representation.asModule B.ρ ≃ₗ[k[G]] φ.range.asSubmodule :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (φ.equivOfRange hinj rfl)).trans
      (_root_.Subrepresentation.asModuleEquivAsSubmodule φ.range)
  have _ : IsSimpleModule k[G] (_root_.Representation.asModule B.ρ) :=
    isSimpleModule_asModule_of_simple B
  ⟨φ.range.asSubmodule, IsSimpleModule.congr eMod.symm, ⟨eMod⟩⟩

/-- **Isotypic-module characterization of `PaperLib.FDRep.IsHomogeneous`**: `W : FDRep k G` is
homogeneous if and only if `W` is nontrivial, completely reducible, and `IsIsotypic` as a
`k[G]`-module. -/
theorem isHomogeneous_iff_isIsotypic (W : FDRep k G) :
    IsHomogeneous W ↔
      Nontrivial W ∧ IsSemisimpleModule k[G] (_root_.Representation.asModule W.ρ) ∧
        IsIsotypic k[G] (_root_.Representation.asModule W.ρ) := by
  rw [isHomogeneous_iff]; constructor
  · rintro ⟨hNontriv, hSemi, A, _, hall⟩
    refine ⟨hNontriv, hSemi, fun m₁ _ m₂ _ ↦ ?_⟩
    obtain ⟨hs₁, hf₁⟩ := fdRepOfSimpleSubmodule_props m₁
    obtain ⟨hs₂, hf₂⟩ := fdRepOfSimpleSubmodule_props m₂
    obtain ⟨e₁⟩ := hall _ hs₁ hf₁; obtain ⟨e₂⟩ := hall _ hs₂ hf₂
    exact ⟨(linearEquivAsModuleOfSimpleSubmodule m₂).symm.trans <|
      (TauCeti.Representation.asModuleLinearEquivOfEquiv (_root_.FDRep.isoToEquiv (e₂ ≪≫ e₁.symm))
        ).trans (linearEquivAsModuleOfSimpleSubmodule m₁)⟩
  · rintro ⟨hNontriv, hSemi, hIso⟩
    obtain ⟨σ, hσ⟩ := _root_.Representation.exists_isAtom W.ρ
    let A : FDRep k G := _root_.FDRep.of σ.toRepresentation
    have hSimpleA : Simple A := (_root_.FDRep.simple_iff_isIrreducible A).mpr
      (_root_.Representation.isIrreducible_toRepresentation_of_isAtom hσ)
    have _ : IsSimpleModule k[G] σ.asSubmodule :=
      (_root_.Subrepresentation.isSimpleModule_asSubmodule_iff (σ := σ)).mpr hσ
    refine ⟨hNontriv, hSemi, A, hSimpleA, fun B hSimpleB ⟨f, hf⟩ ↦ ?_⟩
    obtain ⟨m, hm, ⟨eBm⟩⟩ := simpleSubmoduleOfHomNeZero hf; have _ : IsSimpleModule k[G] m := hm
    obtain ⟨emσ⟩ := hIso σ.asSubmodule m
    exact ⟨TauCeti.fdRepIsoOfAsModuleLinearEquiv
      (eBm.trans (emσ.trans (_root_.Subrepresentation.asModuleEquivAsSubmodule σ).symm))⟩

/-- **Direct-sum characterization of `PaperLib.FDRep.IsHomogeneous`**: `W : FDRep k G` is
homogeneous if and only if `W` is isomorphic to a positive finite direct sum `⨁_{Fin n} A` of
copies of a simple representation `A : FDRep k G`. -/
theorem isHomogeneous_iff_exists_directSum (W : FDRep k G) :
    IsHomogeneous W ↔ ∃ (A : FDRep k G) (n : ℕ), Simple A ∧ 0 < n ∧
      Nonempty (W ≅ _root_.FDRep.of (_root_.Representation.directSum fun _ : Fin n ↦ A.ρ)) := by
  classical
  constructor
  · intro hHom
    rcases (isHomogeneous_iff_isIsotypic W).mp hHom with ⟨hNontriv, _, hIso⟩
    have : Nontrivial (_root_.Representation.asModule W.ρ) := hNontriv
    obtain ⟨ι, hιne, S, hSimpleS, ⟨eFin⟩⟩ := IsIsotypic.linearEquiv_finsupp hIso
    let A : FDRep k G := fdRepOfSimpleSubmodule S
    have hSimpleA : Simple A := (fdRepOfSimpleSubmodule_props S).1
    let eMod : _root_.Representation.asModule W.ρ ≃ₗ[k[G]]
        (ι →₀ _root_.Representation.asModule A.ρ) :=
      eFin.trans (Finsupp.mapRange.linearEquiv (linearEquivAsModuleOfSimpleSubmodule S)).symm
    have := IsSimpleModule.nontrivial k[G] S; obtain ⟨s, hs⟩ := exists_ne (0 : S)
    let fK : (ι →₀ S) →ₗ[k] W := (_root_.Representation.asModuleEquiv W.ρ).toLinearMap.comp
      (eFin.symm.restrictScalars k).toLinearMap
    have hli : LinearIndependent k (fun i : ι ↦ fK (Finsupp.single i s)) :=
      (Finsupp.linearIndependent_single_of_ne_zero (R := k) (fun _ ↦ hs)).map' fK
        (LinearMap.ker_eq_bot.mpr ((_root_.Representation.asModuleEquiv W.ρ).injective.comp
          eFin.symm.injective))
    let _ : Finite ι := hli.finite; let _ : Fintype ι := Fintype.ofFinite ι
    let eSum : _root_.Representation.asModule W.ρ ≃ₗ[k[G]] _root_.Representation.asModule
        (_root_.Representation.directSum fun _ : Fin (Fintype.card ι) ↦ A.ρ) :=
      eMod.trans (((Finsupp.domLCongr (Fintype.equivFin ι)).trans
        (finsuppLequivDFinsupp k[G])).trans
        (_root_.Representation.directSumAsModuleEquiv fun _ : Fin (Fintype.card ι) ↦ A.ρ).symm)
    exact ⟨A, Fintype.card ι, hSimpleA, Fintype.card_pos_iff.mpr hιne,
      ⟨TauCeti.fdRepIsoOfAsModuleLinearEquiv eSum⟩⟩
  · rintro ⟨A, n, hSimpleA, hnpos, ⟨eIso⟩⟩
    rw [isHomogeneous_iff_isIsotypic]
    let D : FDRep k G := _root_.FDRep.of (_root_.Representation.directSum fun _ : Fin n ↦ A.ρ)
    have hNontrivA : Nontrivial A := (_root_.FDRep.isIrreducible_of_simple A).nontrivial
    have : Nontrivial D := by
      obtain ⟨a, ha⟩ := exists_ne (0 : A); exact ⟨⟨DFinsupp.single ⟨0, hnpos⟩ a, 0,
        fun h ↦ ha (by simpa using DFinsupp.ext_iff.mp h ⟨0, hnpos⟩)⟩⟩
    let eModW : _root_.Representation.asModule W.ρ ≃ₗ[k[G]]
        (Fin n →₀ _root_.Representation.asModule A.ρ) :=
      ((TauCeti.Representation.asModuleLinearEquivOfEquiv (_root_.FDRep.isoToEquiv eIso)).trans
        (_root_.Representation.directSumAsModuleEquiv fun _ : Fin n ↦ A.ρ)).trans
        (finsuppLequivDFinsupp k[G]).symm
    have _ : IsSimpleModule k[G] (_root_.Representation.asModule A.ρ) :=
      isSimpleModule_asModule_of_simple A
    have hIsoFin : IsIsotypicOfType k[G] (Fin n →₀ _root_.Representation.asModule A.ρ)
        (_root_.Representation.asModule A.ρ) := fun m hm ↦ by
      have : IsSimpleModule k[G] m := hm; have := IsSimpleModule.nontrivial k[G] m
      obtain ⟨b, hb⟩ := exists_ne (0 : m)
      obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr (fun h0 ↦ hb (Subtype.ext h0) :
        (b : Fin n →₀ _root_.Representation.asModule A.ρ) ≠ 0)
      let φ : m →ₗ[k[G]] _root_.Representation.asModule A.ρ :=
        (FunLike.evalLinearMap k[G] _ i₀).comp m.subtype
      have hφ_ne : φ ≠ 0 := fun h0 ↦ (Finsupp.mem_support_iff.mp hi₀) <| by
        simpa [φ] using LinearMap.congr_fun h0 b
      exact ⟨LinearEquiv.ofBijective φ (LinearMap.bijective_of_ne_zero hφ_ne)⟩
    exact ⟨(_root_.FDRep.isoToLinearEquiv eIso).toEquiv.nontrivial,
      (LinearEquiv.isSemisimpleModule_iff eModW).mpr (instIsSemisimpleModuleFinsupp (Fin n)),
      (LinearEquiv.isIsotypic_iff eModW).mpr hIsoFin.isIsotypic⟩

/-- `W : FDRep k G` is *quasi-primitive* if `W` is simple and `N.resFDRep W` is homogeneous for
every normal subgroup `N ⊴ G`. -/
@[expose] def IsQuasiPrimitiveRep (W : FDRep k G) : Prop :=
  Simple W ∧ ∀ (N : Subgroup G) [N.Normal], IsHomogeneous (N.resFDRep W)

/-- Characterization of `PaperLib.FDRep.IsQuasiPrimitiveRep`. -/
@[grind =] theorem isQuasiPrimitiveRep_iff (W : FDRep k G) :
    IsQuasiPrimitiveRep W ↔
      Simple W ∧ ∀ (N : Subgroup G) [N.Normal], IsHomogeneous (N.resFDRep W) := Iff.rfl

/-- Every quasi-primitive representation is simple. -/
theorem IsQuasiPrimitiveRep.simple {W : FDRep k G} (h : IsQuasiPrimitiveRep W) : Simple W := h.1

/-- Normal restrictions of a quasi-primitive representation are homogeneous. -/
theorem IsQuasiPrimitiveRep.isHomogeneous_resFDRep {W : FDRep k G} (h : IsQuasiPrimitiveRep W)
    (N : Subgroup G) [N.Normal] : IsHomogeneous (N.resFDRep W) := h.2 N

/-- Quasi-primitivity transfers across isomorphisms in `FDRep k G`. -/
theorem IsQuasiPrimitiveRep.of_iso {W W' : FDRep k G} (h : IsQuasiPrimitiveRep W) (e : W ≅ W') :
    IsQuasiPrimitiveRep W' := have : Simple W := h.1
  ⟨Simple.of_iso e.symm, fun N _ ↦ (h.2 N).of_iso ((Action.res (FGModuleCat k) N.subtype).mapIso e)⟩

/-- Isomorphic objects of `FDRep k G` have the same quasi-primitivity status. -/
theorem isQuasiPrimitiveRep_congr {W W' : FDRep k G} (e : W ≅ W') :
    IsQuasiPrimitiveRep W ↔ IsQuasiPrimitiveRep W' := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private theorem isQuasiPrimitiveRep_of_mulEquiv {G' : Type w} [Group G'] (e : G' ≃* G)
    {W : FDRep k G}
    (h : IsQuasiPrimitiveRep (G := G') ((Action.res (FGModuleCat k) e.toMonoidHom).obj W)) :
    IsQuasiPrimitiveRep W := by
  refine ⟨(simple_actionRes_iff_of_surjective e.surjective W).mp h.1, fun N _ ↦ ?_⟩
  let N' : Subgroup G' := N.comap e.toMonoidHom
  let eqvN : N' ≃* N := (e.subgroupMap N').trans
    (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective e.surjective N))
  have hresEq : N'.resFDRep ((Action.res (FGModuleCat k) e.toMonoidHom).obj W) =
      (Action.res (FGModuleCat k) eqvN.toMonoidHom).obj (N.resFDRep W) := by
    change ((Action.res (FGModuleCat k) e.toMonoidHom ⋙
      Action.res (FGModuleCat k) N'.subtype).obj W) = ((Action.res (FGModuleCat k) N.subtype ⋙
      Action.res (FGModuleCat k) eqvN.toMonoidHom).obj W)
    rw [← MonoidHom.actionRes_comp, ← MonoidHom.actionRes_comp,
      show e.toMonoidHom.comp N'.subtype = N.subtype.comp eqvN.toMonoidHom by ext; rfl]
  exact isHomogeneous_of_mulEquiv eqvN (hresEq ▸ h.2 N')

end Definitions

/-! ### 2. Full-Inertia Characterization and Isaacs's Corollary 6.12 -/

section InertiaAndClifford

open TauCeti

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- If `W : FDRep k G` lies over `A : FDRep k N` (`N ⊴ G`), then `W` lies over `conjNormalFDRep g A`
for every `g : G`. -/
theorem LiesOver.conjNormalFDRep {N : Subgroup G} [N.Normal] {W : FDRep k G} {A : FDRep k N}
    (hWA : W.LiesOver N.subtype A) (g : G) :
    W.LiesOver N.subtype (TauCeti.conjNormalFDRep g A) := by
  obtain ⟨f, hf⟩ := _root_.FDRep.liesOver_iff.mp hWA
  let l : (TauCeti.conjNormalFDRep g A : FDRep k N) →ₗ[k] (N.resFDRep W : FDRep k N) :=
    W.ρ g ∘ₗ f.hom.hom.hom
  let φ : _root_.Representation.IntertwiningMap (TauCeti.conjNormalFDRep g A).ρ
      (N.resFDRep W).ρ :=
    l.intertwiningMap_of_isIntertwiningMap _ _ fun n a ↦ by
      change W.ρ g (f.hom.hom.hom (A.ρ (MulAut.conjNormal g⁻¹ n) a)) =
        W.ρ (n : G) (W.ρ g (f.hom.hom.hom a))
      rw [hom_comm_apply f (MulAut.conjNormal g⁻¹ n) a]
      exact _root_.Representation.apply_conjNormal_inv W.ρ g n (f.hom.hom.hom a)
  refine _root_.FDRep.liesOver_iff.mpr
    ⟨_root_.FDRep.forget₂HomLinearEquiv _ _ (Rep.ofHom φ), fun h0 ↦ hf ?_⟩
  apply Action.Hom.ext; apply FGModuleCat.hom_ext; ext a
  exact (_root_.Representation.apply_bijective W.ρ g).injective
    ((ConcreteCategory.congr_hom h0 a).trans (map_zero (W.ρ g)).symm)

/-- If `N ⊴ G`, `N.resFDRep W` is homogeneous, and `W` lies over a simple `A : FDRep k N`, then
`inertia A = ⊤`. -/
theorem inertia_eq_top_of_isHomogeneous_resFDRep {N : Subgroup G} [N.Normal] {W : FDRep k G}
    (hHom : IsHomogeneous (N.resFDRep W)) {A : FDRep k N} [Simple A]
    (hWA : W.LiesOver N.subtype A) : inertia A = ⊤ := by
  rcases hHom with ⟨_, _, _, _, hall⟩
  obtain ⟨eA⟩ := hall A ‹Simple A› (_root_.FDRep.liesOver_iff.mp hWA)
  refine eq_top_iff.mpr fun g _ ↦ mem_inertia_iff.mpr ?_
  have : Simple (TauCeti.conjNormalFDRep g A) :=
    (simple_actionRes_iff_of_surjective (MulAut.conjNormal g⁻¹).surjective A).mpr ‹Simple A›
  obtain ⟨eConj⟩ := hall (TauCeti.conjNormalFDRep g A) this
    (_root_.FDRep.liesOver_iff.mp (LiesOver.conjNormalFDRep hWA g)); exact ⟨eConj ≪≫ eA.symm⟩

private theorem exists_conjNormalFDRep_iso_of_hom_ne_zero {N : Subgroup G} [N.Normal]
    (W : FDRep k G) [Simple W] {σ : Subrepresentation (W.ρ.comp N.subtype)} (hσ : IsAtom σ)
    {B : FDRep k N} [Simple B] {f : B ⟶ N.resFDRep W} (hf : f ≠ 0) :
    ∃ g : G, Nonempty (B ≅ TauCeti.conjNormalFDRep g (_root_.FDRep.of σ.toRepresentation)) := by
  have : _root_.Representation.IsIrreducible W.ρ := _root_.FDRep.isIrreducible_of_simple W
  have hB : _root_.Representation.IsIrreducible B.ρ := _root_.FDRep.isIrreducible_of_simple B
  let φ : _root_.Representation.IntertwiningMap B.ρ (W.ρ.comp N.subtype) := homToIntertwining f
  have hinj := (hB.injective_or_eq_zero φ).resolve_right (homToIntertwining_ne_zero hf)
  let eMod : _root_.Representation.asModule B.ρ ≃ₗ[k[N]] φ.range.asSubmodule :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (φ.equivOfRange hinj rfl)).trans
      (_root_.Subrepresentation.asModuleEquivAsSubmodule φ.range)
  let _ : IsSimpleModule k[N] φ.range.asSubmodule := IsSimpleModule.congr eMod.symm
  obtain ⟨g, ⟨eg⟩⟩ := _root_.Representation.exists_nonempty_linearEquiv_asSubmodule_conjSubrep
    W.ρ hσ φ.range.asSubmodule
  let τG := _root_.Representation.conjSubrep W.ρ g σ
  exact ⟨g, ⟨(fdRepIsoOfAsModuleLinearEquiv ((eMod.trans eg).trans
    (_root_.Subrepresentation.asModuleEquivAsSubmodule τG).symm)) ≪≫
    _root_.Representation.fdRepIsoConjSubrep W.ρ g σ⟩⟩

/-- For a simple `W : FDRep k G` and normal subgroup `N ⊴ G`, `N.resFDRep W` is homogeneous if and
only if every simple `A : FDRep k N` over which `W` lies has full inertia `inertia A = ⊤`. -/
theorem isHomogeneous_resFDRep_iff_forall_inertia_eq_top {N : Subgroup G} [N.Normal]
    (W : FDRep k G) [Simple W] :
    IsHomogeneous (N.resFDRep W) ↔
      ∀ (A : FDRep k N) [Simple A], W.LiesOver N.subtype A → inertia A = ⊤ := by
  refine ⟨fun hHom A _ hWA ↦ inertia_eq_top_of_isHomogeneous_resFDRep hHom hWA, fun hall ↦ ?_⟩
  have : Nontrivial W := (_root_.FDRep.isIrreducible_of_simple W).nontrivial
  have hirrW : _root_.Representation.IsIrreducible W.ρ := _root_.FDRep.isIrreducible_of_simple W
  have hSemiRes : IsSemisimpleModule k[N] (_root_.Representation.asModule (N.resFDRep W).ρ) :=
    (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
      (N.resFDRep W).ρ).mp
      (_root_.Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible W.ρ)
  obtain ⟨σ, hσ⟩ := _root_.Representation.exists_isAtom (W.ρ.comp N.subtype)
  let A₀ : FDRep k N := _root_.FDRep.of σ.toRepresentation
  have hSimpleA₀ : Simple A₀ := (_root_.FDRep.simple_iff_isIrreducible A₀).mpr
    (_root_.Representation.isIrreducible_toRepresentation_of_isAtom hσ)
  have hInertA₀ : inertia A₀ = ⊤ := hall A₀ (_root_.FDRep.liesOver_of_ne_bot W N.subtype hσ.1)
  refine ⟨this, hSemiRes, A₀, hSimpleA₀, fun B hSimpleB ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨g, ⟨eConj⟩⟩ :=
    @exists_conjNormalFDRep_iso_of_hom_ne_zero k G _ _ N _ W _ σ hσ B hSimpleB f hf
  obtain ⟨eStab⟩ := mem_inertia_iff.mp (hInertA₀ ▸ Subgroup.mem_top g); exact ⟨eConj ≪≫ eStab⟩

/-- Full-inertia characterization of `PaperLib.FDRep.IsQuasiPrimitiveRep`: `W` is quasi-primitive
if and only if `W` is simple and every simple normal-subgroup constituent over which `W` lies has
full inertia in `G`. -/
theorem isQuasiPrimitiveRep_iff_forall_inertia_eq_top (W : FDRep k G) :
    IsQuasiPrimitiveRep W ↔ Simple W ∧
      ∀ (N : Subgroup G) [N.Normal] (A : FDRep k N) [Simple A],
        W.LiesOver N.subtype A → inertia A = ⊤ := by
  rw [isQuasiPrimitiveRep_iff]
  exact and_congr_right fun hSimpleW ↦ forall_congr' fun N ↦ forall_congr' fun _ ↦
    @isHomogeneous_resFDRep_iff_forall_inertia_eq_top k G _ _ N _ W hSimpleW

private theorem isPrimitiveRep_actionRes_of_mulEquiv [CharZero k] [Finite G] {G' : Type w}
    [Group G'] (e : G' ≃* G) {W : FDRep k G} (hW : W.IsPrimitiveRep) :
    _root_.FDRep.IsPrimitiveRep (G := G') ((Action.res (FGModuleCat k) e.toMonoidHom).obj W) := by
  classical
  have : Finite G' := Finite.of_equiv G e.symm.toEquiv
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype G' := Fintype.ofFinite G'
  refine ⟨(simple_actionRes_iff_of_surjective e.surjective W).mpr hW.simple, ?_⟩
  rintro ⟨H', hH'top, _, A', ⟨iso'⟩⟩
  let H : Subgroup G := H'.map e.toMonoidHom
  have hHtop : H ≠ ⊤ := fun htop ↦ hH'top <| eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (htop ▸ Subgroup.mem_top (e x))
    exact e.injective hyx ▸ hy
  let eqvH : H' ≃* H := e.subgroupMap H'
  let A : FDRep k H := (Action.res (FGModuleCat k) eqvH.symm.toMonoidHom).obj A'
  have hCardH : Nat.card H = Nat.card H' := (Nat.card_congr eqvH.toEquiv).symm
  have hUnitH : IsUnit (Nat.card H : k) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  have hUnitH' : IsUnit (Nat.card H' : k) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H')).ne')
  have hCharEq : W.character = (indFDRep A).character := funext fun g ↦ by
    obtain ⟨g', rfl⟩ := e.surjective g
    have hW'g : W.character (e g') = (indFDRep A').character g' :=
      (W.character_actionRes e.toMonoidHom g').symm.trans (congrFun (_root_.FDRep.char_iso iso') g')
    rw [hW'g, character_ind hUnitH' A' g', character_ind hUnitH A (e g'), hCardH]
    congr 1; refine Fintype.sum_equiv e.toEquiv _ _ fun x' ↦ ?_
    change (if h : x'⁻¹ * g' * x' ∈ H' then A'.character ⟨x'⁻¹ * g' * x', h⟩ else 0) =
      if h : (e x')⁻¹ * e g' * e x' ∈ H then A.character ⟨(e x')⁻¹ * e g' * e x', h⟩ else 0
    have hmem_iff : x'⁻¹ * g' * x' ∈ H' ↔ (e x')⁻¹ * e g' * e x' ∈ H := by
      rw [show (e x')⁻¹ * e g' * e x' = e (x'⁻¹ * g' * x') by simp only [map_mul, map_inv],
        Subgroup.mem_map]; exact ⟨fun hm ↦ ⟨_, hm, rfl⟩, fun ⟨y, hy, hye⟩ ↦ e.injective hye ▸ hy⟩
    by_cases hm : x'⁻¹ * g' * x' ∈ H'
    · have hmH : (e x')⁻¹ * e g' * e x' ∈ H := hmem_iff.mp hm
      rw [dite_eq_left hm, dite_eq_left hmH]
      have heqv : eqvH.symm ⟨(e x')⁻¹ * e g' * e x', hmH⟩ = ⟨x'⁻¹ * g' * x', hm⟩ := eqvH.injective
        (by rw [eqvH.apply_symm_apply]; apply Subtype.ext
            change (e x')⁻¹ * e g' * e x' = e (x'⁻¹ * g' * x'); simp only [map_mul, map_inv])
      change A'.character ⟨x'⁻¹ * g' * x', hm⟩ =
        A'.character (eqvH.symm ⟨(e x')⁻¹ * e g' * e x', hmH⟩); rw [heqv]
    · rw [dite_eq_right hm, dite_eq_right (fun hc ↦ hm (hmem_iff.mpr hc))]
  exact hW.not_isImprimitive
    ⟨H, hHtop, inferInstance, A, _root_.FDRep.nonempty_iso_of_character_eq W (indFDRep A) hCharEq⟩

/-- **Isaacs's Corollary 6.12 (module form)**: over an algebraically closed field `k` of
characteristic zero, every primitive representation `W : FDRep k G` of a finite group `G` (across
arbitrary universes) is quasi-primitive. -/
theorem IsPrimitiveRep.isQuasiPrimitiveRep [IsAlgClosed k] [CharZero k] [Finite G]
    {W : FDRep k G} (hW : W.IsPrimitiveRep) : IsQuasiPrimitiveRep W := by
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  let W' : FDRep k (Shrink.{u} G) := (Action.res (FGModuleCat k) e.toMonoidHom).obj W
  have hPrim' : W'.IsPrimitiveRep := isPrimitiveRep_actionRes_of_mulEquiv e hW
  refine isQuasiPrimitiveRep_of_mulEquiv e ((isQuasiPrimitiveRep_iff_forall_inertia_eq_top W').mpr
    ⟨hPrim'.simple, fun N' _ A' _ hLies ↦ ?_⟩); have : Simple W' := hPrim'.simple
  obtain ⟨U, _, _, ⟨isoInd⟩⟩ :=
    _root_.FDRep.exists_simple_liesOver_inertia_nonempty_iso_indFDRep A' W' hLies
  by_contra hne; exact hPrim'.not_isImprimitive ⟨inertia A', hne, inferInstance, U, ⟨isoInd.symm⟩⟩

end InertiaAndClifford

end FDRep

/-! ### 3. Irreducible Constituents, Conjugation Invariance, and Character Bridges -/

namespace RepresentationTheory

open TauCeti

section IrreducibleConstituent

/-- Predicate that `ξ : G → k` is an **irreducible constituent** of `f : G → k` on a finite group
`G`, defined without requiring a `[Fintype G]` parameter in signatures. -/
@[expose] def IsIrreducibleConstituent (k : Type u) {G : Type v} [Field k] [Group G] [Finite G]
    (ξ f : G → k) : Prop := let _ : Fintype G := Fintype.ofFinite G; ξ ∈ irreducibleConstituents k f

/-- Characterization of `PaperLib.RepresentationTheory.IsIrreducibleConstituent` via irreducible
characters and nonzero normalized pairing. -/
@[grind =] theorem isIrreducibleConstituent_iff {k : Type u} {G : Type v} [Field k] [Group G]
    [Finite G] {ξ f : G → k} : IsIrreducibleConstituent k ξ f ↔
      ξ ∈ irreducibleCharacters k G ∧ (Nat.card G : k)⁻¹ * (∑ᶠ g : G, f g * ξ g⁻¹) ≠ 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [IsIrreducibleConstituent, mem_irreducibleConstituents_iff, finsum_eq_sum_of_fintype]

/-- Every irreducible constituent of `f` is an irreducible character of `G`. -/
theorem IsIrreducibleConstituent.mem_irreducibleCharacters {k : Type u} {G : Type v} [Field k]
    [Group G] [Finite G] {ξ f : G → k} (h : IsIrreducibleConstituent k ξ f) :
    ξ ∈ irreducibleCharacters k G := (isIrreducibleConstituent_iff.mp h).1

/-- Bridge between `IsIrreducibleConstituent` and `irreducibleConstituents` under `[Fintype G]`. -/
theorem isIrreducibleConstituent_iff_mem_irreducibleConstituents {k : Type u} {G : Type v}
    [Field k] [Group G] [Fintype G] {ξ f : G → k} :
    IsIrreducibleConstituent k ξ f ↔ ξ ∈ irreducibleConstituents k f := by
  rw [isIrreducibleConstituent_iff, mem_irreducibleConstituents_iff, finsum_eq_sum_of_fintype]

section CharZeroConstituent

variable {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Finite G]

/-- Over a field of characteristic zero, `ξ` is an irreducible constituent of `W.character` if and
only if `ξ ∈ irreducibleCharacters k G` and the normalized pairing equals a positive integer `e`. -/
theorem isIrreducibleConstituent_character_iff (W : FDRep k G) {ξ : G → k} :
    IsIrreducibleConstituent k ξ W.character ↔ ξ ∈ irreducibleCharacters k G ∧
      ∃ e : ℕ, 0 < e ∧ (Nat.card G : k)⁻¹ * (∑ᶠ g : G, W.character g * ξ g⁻¹) = (e : k) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [isIrreducibleConstituent_iff]; refine and_congr_right fun hξ ↦ ?_
  rw [finsum_eq_sum_of_fintype]; obtain ⟨_, ρ, _, rfl⟩ := mem_irreducibleCharacters_iff.mp hξ
  let U : FDRep k G := _root_.FDRep.of ρ
  have hpair : (Nat.card G : k)⁻¹ * ∑ g : G, W.character g * ρ.character g⁻¹ =
      (Module.finrank k (U ⟶ W) : k) := by
    have h := ClassFunction.characterPairing_ofFDRep_eq_finrank W U
    rw [ClassFunction.characterPairing_ofFDRep] at h; simpa [U, _root_.FDRep.character_of] using h
  rw [hpair]; exact ⟨fun hne ↦ ⟨_, Nat.pos_of_ne_zero (fun h0 ↦ hne (by simp [h0])), rfl⟩,
    fun ⟨e, he, heq⟩ ↦ Nat.cast_ne_zero.mpr ((Nat.cast_injective heq) ▸ he.ne')⟩

/-- Every nontrivial `W : FDRep k G` of a finite group in characteristic zero admits an irreducible
constituent. -/
theorem exists_isIrreducibleConstituent_character (W : FDRep k G) [Nontrivial W] :
    ∃ ξ : G → k, IsIrreducibleConstituent k ξ W.character := by
  let _ : Fintype G := Fintype.ofFinite G; obtain ⟨σ, hσ⟩ := _root_.Representation.exists_isAtom W.ρ
  let U : FDRep k G := _root_.FDRep.of σ.toRepresentation
  have : Simple U := (_root_.FDRep.simple_iff_isIrreducible U).mpr
    (_root_.Representation.isIrreducible_toRepresentation_of_isAtom hσ); obtain ⟨f, hf⟩ :=
    _root_.FDRep.liesOver_iff.mp (_root_.FDRep.liesOver_of_ne_bot W (MonoidHom.id G) hσ.1)
  exact ⟨U.character, isIrreducibleConstituent_iff_mem_irreducibleConstituents.mpr
    ((mem_irreducibleConstituents_character_of_simple_iff W U).mpr
      (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩))⟩

/-- Every `χ ∈ irreducibleCharacters k G` on a finite group in characteristic zero admits an
irreducible constituent. -/
theorem exists_isIrreducibleConstituent_of_mem_irreducibleCharacters {χ : G → k}
    (hχ : χ ∈ irreducibleCharacters k G) : ∃ ξ : G → k, IsIrreducibleConstituent k ξ χ := by
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  have : Nontrivial (_root_.FDRep.of ρ) := hρ.nontrivial
  exact exists_isIrreducibleConstituent_character (_root_.FDRep.of ρ)

/-- For any `χ ∈ irreducibleCharacters k G` and subgroup `H ≤ G` of a finite group in
characteristic zero, `χ ∘ H.subtype` admits an irreducible constituent. -/
theorem exists_isIrreducibleConstituent_comp_subtype (H : Subgroup G) {χ : G → k}
    (hχ : χ ∈ irreducibleCharacters k G) :
    ∃ ξ : H → k, IsIrreducibleConstituent k ξ (χ ∘ H.subtype) := by
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  let W : FDRep k H := H.resFDRep (_root_.FDRep.of ρ); have : Nontrivial W := hρ.nontrivial
  exact (funext fun h ↦ (_root_.FDRep.of ρ).character_actionRes H.subtype h :
    W.character = ρ.character ∘ H.subtype) ▸ exists_isIrreducibleConstituent_character W

end CharZeroConstituent

end IrreducibleConstituent

section ConjInvariant

/-- A function `φ : N → k` on `N ⊴ G` is *$G$-conjugation-invariant* if
`φ (MulAut.conjNormal g n) = φ n` for all `g : G` and `n : N`. -/
@[expose] def IsConjInvariant {k : Type u} {G : Type v} [Group G] {N : Subgroup G} [N.Normal]
    (φ : N → k) : Prop := ∀ (g : G) (n : N), φ (MulAut.conjNormal g n) = φ n

/-- Characterization of `PaperLib.RepresentationTheory.IsConjInvariant`. -/
@[grind =] theorem isConjInvariant_iff {k : Type u} {G : Type v} [Group G] {N : Subgroup G}
    [N.Normal] {φ : N → k} :
    IsConjInvariant φ ↔ ∀ (g : G) (n : N), φ (MulAut.conjNormal g n) = φ n := Iff.rfl

/-- Over a field of characteristic zero and a finite group `G`, `A.character` (`A : FDRep k N`,
`N ⊴ G`) is $G$-conjugation-invariant if and only if `inertia A = ⊤`. -/
theorem isConjInvariant_character_iff_inertia_eq_top {k : Type u} {G : Type v} [Field k]
    [CharZero k] [Group G] [Finite G] {N : Subgroup G} [N.Normal] (A : FDRep k N) :
    IsConjInvariant A.character ↔ inertia A = ⊤ := by
  rw [isConjInvariant_iff, eq_top_iff]
  refine ⟨fun hinv g _ ↦ mem_inertia_iff.mpr (_root_.FDRep.nonempty_iso_of_character_eq
    (conjNormalFDRep g A) A (funext fun n ↦ (char_conjNormalFDRep g A n).trans (hinv g⁻¹ n))),
    fun htop g n ↦ ?_⟩
  obtain ⟨e⟩ := mem_inertia_iff.mp (htop (Subgroup.mem_top g⁻¹))
  simpa [char_conjNormalFDRep] using congrFun (_root_.FDRep.char_iso e) n

end ConjInvariant

section CharacterDefs

variable (k : Type u) {G : Type v} [Field k] [Group G]

/-- `χ : G → k` is a *primitive character* over `k` if `χ ∈ irreducibleCharacters k G` and `χ` is
not `Subgroup.indClassFun H W.character` for any proper finite-index `H < G` and nontrivial `W`. -/
@[expose] def IsPrimitiveCharacter (χ : G → k) : Prop :=
  χ ∈ irreducibleCharacters k G ∧ ¬ ∃ (H : Subgroup G) (_ : H.FiniteIndex),
    H ≠ ⊤ ∧ ∃ W : FDRep k H, Nontrivial W ∧ _root_.Subgroup.indClassFun H W.character = χ

/-- `χ : G → k` is a *quasi-primitive character* over `k` if `χ ∈ irreducibleCharacters k G` and
every normal restriction `χ ∘ N.subtype` (`N ⊴ G`) equals `e • φ` for some positive multiplicity
`0 < e` and `φ ∈ irreducibleCharacters k N`. -/
@[expose] def IsQuasiPrimitiveCharacter (χ : G → k) : Prop :=
  χ ∈ irreducibleCharacters k G ∧ ∀ N : Subgroup G, N.Normal →
    ∃ (e : ℕ) (φ : N → k), 0 < e ∧ φ ∈ irreducibleCharacters k N ∧ (χ ∘ N.subtype) = e • φ

/-- `χ : G → k` is a *monomial character* over `k` if `χ` is induced from a degree-one irreducible
character `ψ ∈ irreducibleCharacters k H` (`ψ 1 = 1`) of a finite-index subgroup `H ≤ G`. -/
@[expose] def IsMonomialCharacter (χ : G → k) : Prop :=
  ∃ (H : Subgroup G) (_ : H.FiniteIndex) (ψ : H → k),
    ψ ∈ irreducibleCharacters k H ∧ ψ 1 = 1 ∧ _root_.Subgroup.indClassFun H ψ = χ

section
variable (G)

/-- The set $\mathrm{Irr}_{\mathrm{pri}}(G)$ of primitive characters of `G` over `k`. -/
@[expose] def primitiveCharacters : Set (G → k) := {χ | IsPrimitiveCharacter k χ}

/-- Definitional unfolding of `PaperLib.RepresentationTheory.primitiveCharacters`. -/
theorem primitiveCharacters_def : primitiveCharacters k G = {χ | IsPrimitiveCharacter k χ} := rfl

/-- The set $\mathrm{Irr}_{\mathrm{qua}}(G)$ of quasi-primitive characters of `G` over `k`. -/
@[expose] def quasiPrimitiveCharacters : Set (G → k) := {χ | IsQuasiPrimitiveCharacter k χ}

/-- Definitional unfolding of `PaperLib.RepresentationTheory.quasiPrimitiveCharacters`. -/
theorem quasiPrimitiveCharacters_def :
    quasiPrimitiveCharacters k G = {χ | IsQuasiPrimitiveCharacter k χ} := rfl

/-- The set of monomial characters of `G` over `k`. -/
@[expose] def monomialCharacters : Set (G → k) := {χ | IsMonomialCharacter k χ}

/-- Definitional unfolding of `PaperLib.RepresentationTheory.monomialCharacters`. -/
theorem monomialCharacters_def : monomialCharacters k G = {χ | IsMonomialCharacter k χ} := rfl

end

variable {k}

/-- Characterization of `PaperLib.RepresentationTheory.IsPrimitiveCharacter`. -/
@[grind =] theorem isPrimitiveCharacter_iff {χ : G → k} :
    IsPrimitiveCharacter k χ ↔ χ ∈ irreducibleCharacters k G ∧
      ¬ ∃ (H : Subgroup G) (_ : H.FiniteIndex),
        H ≠ ⊤ ∧ ∃ W : FDRep k H, Nontrivial W ∧ _root_.Subgroup.indClassFun H W.character = χ :=
  Iff.rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.primitiveCharacters`. -/
@[simp, grind =] theorem mem_primitiveCharacters_iff {χ : G → k} :
    χ ∈ primitiveCharacters k G ↔ IsPrimitiveCharacter k χ := Iff.rfl

/-- Characterization of `PaperLib.RepresentationTheory.IsQuasiPrimitiveCharacter`. -/
@[grind =] theorem isQuasiPrimitiveCharacter_iff {χ : G → k} :
    IsQuasiPrimitiveCharacter k χ ↔ χ ∈ irreducibleCharacters k G ∧ ∀ N : Subgroup G, N.Normal →
      ∃ (e : ℕ) (φ : N → k), 0 < e ∧ φ ∈ irreducibleCharacters k N ∧ (χ ∘ N.subtype) = e • φ :=
  Iff.rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.quasiPrimitiveCharacters`. -/
@[simp, grind =] theorem mem_quasiPrimitiveCharacters_iff {χ : G → k} :
    χ ∈ quasiPrimitiveCharacters k G ↔ IsQuasiPrimitiveCharacter k χ := Iff.rfl

/-- Characterization of `PaperLib.RepresentationTheory.IsMonomialCharacter`. -/
@[grind =] theorem isMonomialCharacter_iff {χ : G → k} :
    IsMonomialCharacter k χ ↔ ∃ (H : Subgroup G) (_ : H.FiniteIndex) (ψ : H → k),
      ψ ∈ irreducibleCharacters k H ∧ ψ 1 = 1 ∧ _root_.Subgroup.indClassFun H ψ = χ := Iff.rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.monomialCharacters`. -/
@[simp, grind =] theorem mem_monomialCharacters_iff {χ : G → k} :
    χ ∈ monomialCharacters k G ↔ IsMonomialCharacter k χ := Iff.rfl

end CharacterDefs

end RepresentationTheory

section CharacterBridges

open TauCeti

section CharZeroBridges

variable {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Finite G]

private theorem simple_of_character_mem_irreducibleCharacters {W : FDRep k G}
    (hchar : W.character ∈ irreducibleCharacters k G) : Simple W := by
  obtain ⟨_, ρ, hρ, heq⟩ := mem_irreducibleCharacters_iff.mp hchar
  have : Simple (_root_.FDRep.of ρ) := (_root_.FDRep.simple_iff_isIrreducible _).mpr hρ
  exact Simple.of_iso
    (_root_.FDRep.nonempty_iso_of_character_eq (_root_.FDRep.of ρ) W heq).some.symm

namespace FDRep

/-- In characteristic zero, `W.character` is primitive iff `W : FDRep k G` is primitive. -/
theorem isPrimitiveCharacter_character_iff (W : FDRep k G) :
    RepresentationTheory.IsPrimitiveCharacter k W.character ↔ W.IsPrimitiveRep := by
  rw [RepresentationTheory.isPrimitiveCharacter_iff, _root_.FDRep.isPrimitiveRep_iff]
  refine ⟨fun ⟨hchar, hnot⟩ ↦ ?_, fun ⟨hSimpleW, hnotImp⟩ ↦ ?_⟩
  · have : Simple W := simple_of_character_mem_irreducibleCharacters hchar
    refine ⟨‹Simple W›, fun ⟨H, hHtop, hH, A, ⟨e⟩⟩ ↦ ?_⟩
    have : Nontrivial W := (_root_.FDRep.isIrreducible_of_simple W).nontrivial
    have hdim : Module.finrank k W = H.index * Module.finrank k A :=
      (_root_.FDRep.isoToLinearEquiv e).finrank_eq.trans (@finrank_indFDRep k G _ _ H hH A)
    have hApos : 0 < Module.finrank k A := by
      by_contra h0; have hWpos : 0 < Module.finrank k W := Module.finrank_pos
      rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hdim; omega
    have : Nontrivial A := Module.nontrivial_of_finrank_pos hApos
    exact hnot ⟨H, hH, hHtop, A, inferInstance,
      (@_root_.Subgroup.indClassFun_ofFDRep_character k G _ _ H hH A).trans
        (_root_.FDRep.char_iso e).symm⟩
  · refine ⟨_root_.FDRep.character_mem_irreducibleCharacters W, fun ⟨H, hH, hHtop, A, _, hInd⟩ ↦ ?_⟩
    rw [@_root_.Subgroup.indClassFun_ofFDRep_character k G _ _ H hH A] at hInd
    exact hnotImp ⟨H, hHtop, hH, A, _root_.FDRep.nonempty_iso_of_character_eq W _ hInd.symm⟩

/-- In characteristic zero, `W.character` is monomial iff `W : FDRep k G` is monomial. -/
theorem isMonomialCharacter_character_iff (W : FDRep k G) :
    RepresentationTheory.IsMonomialCharacter k W.character ↔ W.IsMonomial := by
  rw [RepresentationTheory.isMonomialCharacter_iff, _root_.FDRep.isMonomial_iff]; constructor
  · rintro ⟨H, hH, ψ, hψ, hψ1, hInd⟩
    obtain ⟨n, ρ, _, rfl⟩ := mem_irreducibleCharacters_iff.mp hψ
    have hdim1 : Module.finrank k (Fin n → k) = 1 := Nat.cast_injective
      (by simpa [_root_.Representation.char_one] using hψ1 :
        (Module.finrank k (Fin n → k) : k) = (1 : ℕ))
    obtain ⟨lam, ⟨e⟩⟩ :=
      (_root_.Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter ρ).mp hdim1
    have hchar_lam : ρ.character = (_root_.FDRep.ofLinearCharacter lam).character := funext fun h ↦
      by rw [_root_.Representation.character_eq_of_equiv_ofLinearCharacter e h,
        _root_.FDRep.char_ofLinearCharacter]
    rw [hchar_lam, @_root_.Subgroup.indClassFun_ofFDRep_character k G _ _ H hH] at hInd
    exact ⟨H, hH, lam, _root_.FDRep.nonempty_iso_of_character_eq W _ hInd.symm⟩
  · rintro ⟨H, hH, lam, ⟨e⟩⟩
    exact ⟨H, hH, (_root_.FDRep.ofLinearCharacter lam).character,
      _root_.FDRep.character_mem_irreducibleCharacters _,
      by rw [_root_.FDRep.char_ofLinearCharacter, map_one, Units.val_one],
      (@_root_.Subgroup.indClassFun_ofFDRep_character k G _ _ H hH _).trans
        (_root_.FDRep.char_iso e).symm⟩

/-- In characteristic zero, `G` is an $M$-group iff every `χ ∈ Irr_k(G)` is monomial. -/
theorem isMGroup_iff_forall_isMonomialCharacter :
    _root_.FDRep.IsMGroup k G ↔
      ∀ χ ∈ irreducibleCharacters k G, RepresentationTheory.IsMonomialCharacter k χ := by
  rw [_root_.FDRep.isMGroup_iff]
  refine ⟨fun hG χ hχ ↦ ?_, fun hall W _ ↦ (isMonomialCharacter_character_iff W).mp
    (hall W.character (_root_.FDRep.character_mem_irreducibleCharacters W))⟩
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  exact (isMonomialCharacter_character_iff (_root_.FDRep.of ρ)).mpr
    (hG (_root_.FDRep.of ρ) ((_root_.FDRep.simple_iff_isIrreducible _).mpr hρ))

end FDRep

namespace RepresentationTheory

/-- Every degree-one irreducible character (`χ 1 = 1`) in characteristic zero is primitive. -/
theorem mem_primitiveCharacters_of_apply_one_eq_one {χ : G → k}
    (hχ : χ ∈ irreducibleCharacters k G) (h1 : χ 1 = 1) : χ ∈ primitiveCharacters k G := by
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  let W : FDRep k G := _root_.FDRep.of ρ
  have hdim1 : Module.finrank k W = 1 := Nat.cast_injective
    (by simpa [W, _root_.FDRep.char_one] using h1 : (Module.finrank k W : k) = (1 : ℕ))
  exact mem_primitiveCharacters_iff.mpr <| (FDRep.isPrimitiveCharacter_character_iff W).mpr
    ⟨(_root_.FDRep.simple_iff_isIrreducible W).mpr hρ, fun ⟨H, hHtop, hInd⟩ ↦ hHtop
      (_root_.Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_one (hdim1 ▸ hInd.index_dvd_finrank)))⟩

/-- The trivial character `1 : G → k` belongs to
`PaperLib.RepresentationTheory.primitiveCharacters k G`. -/
theorem one_mem_primitiveCharacters : (1 : G → k) ∈ primitiveCharacters k G := by
  let W : FDRep k G := _root_.FDRep.of (_root_.Representation.trivial k G k)
  have : Simple W := (_root_.FDRep.simple_iff_isIrreducible W).mpr
    (_root_.Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self k))
  have hchar : W.character = (1 : G → k) := funext _root_.FDRep.character_of_trivial
  exact mem_primitiveCharacters_of_apply_one_eq_one
    (hchar ▸ _root_.FDRep.character_mem_irreducibleCharacters W) rfl

end RepresentationTheory

end CharZeroBridges

section AlgClosedCharZero

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

omit [CharZero k] in
private theorem simple_of_irreducibleRepresentation {H : Type v} [Group H]
    [Invertible (Nat.card H : k)] (i : Fin (Nat.card (ConjClasses H))) :
    Simple (_root_.FDRep.of (irreducibleRepresentation k i)) := by
  rw [_root_.FDRep.simple_iff_isIrreducible]
  change (irreducibleRepresentation k i).IsIrreducible; infer_instance

namespace RepresentationTheory

/-- Over an algebraically closed field of characteristic zero and a finite group `G`, `χ` is
primitive iff `χ ∈ irreducibleCharacters k G` and `χ` is not induced from any proper subgroup. -/
theorem isPrimitiveCharacter_iff_not_exists_indClassFun_irreducibleCharacters {χ : G → k} :
    IsPrimitiveCharacter k χ ↔ χ ∈ irreducibleCharacters k G ∧
      ¬ ∃ H : Subgroup G, H ≠ ⊤ ∧ ∃ θ ∈ irreducibleCharacters k H,
        _root_.Subgroup.indClassFun H θ = χ := by
  rw [isPrimitiveCharacter_iff]; refine and_congr_right fun hχ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨H, hH, hHtop, W, _, hInd⟩
    let _ : Invertible (Nat.card G : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let _ : Invertible (Nat.card H : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
    let _ : Fintype G := Fintype.ofFinite G
    obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    let V : FDRep k G := _root_.FDRep.of ρ
    have : Simple V := (_root_.FDRep.simple_iff_isIrreducible V).mpr hρ
    let m : Fin (Nat.card (ConjClasses H)) → ℕ := fun i ↦
      Module.finrank k (_root_.Representation.IntertwiningMap W.ρ (irreducibleRepresentation k i))
    let U : Fin (Nat.card (ConjClasses H)) → FDRep k H :=
      fun i ↦ _root_.FDRep.of (irreducibleRepresentation k i)
    have hWexp : W.character = ∑ i, m i • (U i).character :=
      (character_eq_sum_nsmul_irreducibleCharacter W).trans
        (Finset.sum_congr rfl fun i _ ↦ by rw [← character_irreducibleRepresentation]; rfl)
    have hVexp : V.character = ∑ i, m i • (indFDRep (U i)).character := by
      have h1 : _root_.Subgroup.indClassFun H W.character = V.character := hInd
      rw [← h1, hWexp, ← _root_.Subgroup.indClassFunAddHom_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_nsmul, _root_.Subgroup.indClassFunAddHom_apply,
          _root_.Subgroup.indClassFun_ofFDRep_character]
    have hEnd1 : Module.finrank k (V ⟶ V) = 1 := by
      have hpair := ClassFunction.characterPairing_ofFDRep_self V
      rw [ClassFunction.characterPairing_ofFDRep_eq_finrank] at hpair; exact_mod_cast hpair
    have hSumHom := _root_.FDRep.finrank_hom_eq_sum_of_character_eq V hVexp; rw [hEnd1] at hSumHom
    obtain ⟨j, -, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : ∑ i, m i * Module.finrank k (V ⟶ indFDRep (U i)) ≠ 0)
    obtain ⟨hmj, hhomj⟩ := mul_ne_zero_iff.mp hj_ne
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hhomj)
    let φ := FDRep.homToIntertwining f
    have hinj := ((_root_.FDRep.isIrreducible_of_simple V).injective_or_eq_zero φ).resolve_right
      (FDRep.homToIntertwining_ne_zero hf)
    have hdegEq : Module.finrank k V = ∑ i, m i * Module.finrank k (indFDRep (U i)) := by
      have hev := congrFun hVexp 1; rw [_root_.FDRep.char_one, Finset.sum_apply] at hev
      exact Nat.cast_injective (hev.trans <| by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Pi.smul_apply, _root_.FDRep.char_one, nsmul_eq_mul, Nat.cast_mul])
    have hge : Module.finrank k (indFDRep (U j)) ≤ Module.finrank k V := hdegEq ▸
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hmj)).trans (Finset.single_le_sum
        (f := fun i ↦ m i * Module.finrank k (indFDRep (U i))) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j))
    have hbij : Function.Bijective φ.toLinearMap := ⟨hinj,
      (_root_.LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hge)).mp hinj⟩
    let eIso : V ≅ indFDRep (U j) := (LinearEquiv.ofBijective φ.toLinearMap hbij).toFDRepIso
      fun g v ↦ _root_.Representation.IntertwiningMap.isIntertwining _ _ φ g v
    have : Simple (U j) := simple_of_irreducibleRepresentation j
    exact ⟨H, hHtop, (U j).character, _root_.FDRep.character_mem_irreducibleCharacters (U j),
      (_root_.Subgroup.indClassFun_ofFDRep_character H (U j)).trans
        (_root_.FDRep.char_iso eIso).symm⟩
  · rintro ⟨H, hHtop, θ, hθ, hInd⟩
    obtain ⟨_, σ, hσ, rfl⟩ := mem_irreducibleCharacters_iff.mp hθ
    have : Nontrivial (_root_.FDRep.of σ) := hσ.nontrivial
    exact ⟨H, inferInstance, hHtop, _root_.FDRep.of σ, inferInstance, hInd⟩

end RepresentationTheory

namespace FDRep

/-- Over an algebraically closed field of characteristic zero and a finite group `G`, `W.character`
is quasi-primitive if and only if `W : FDRep k G` is a quasi-primitive representation. -/
theorem isQuasiPrimitiveCharacter_character_iff (W : FDRep k G) :
    RepresentationTheory.IsQuasiPrimitiveCharacter k W.character ↔ IsQuasiPrimitiveRep W := by
  rw [RepresentationTheory.isQuasiPrimitiveCharacter_iff, isQuasiPrimitiveRep_iff]; constructor
  · rintro ⟨hchar, hall⟩
    have hSimpleW : Simple W := simple_of_character_mem_irreducibleCharacters hchar
    have : _root_.Representation.IsIrreducible W.ρ := _root_.FDRep.isIrreducible_of_simple W
    refine ⟨hSimpleW, fun N hN ↦ ?_⟩; classical
    let _ : Fintype N := Fintype.ofFinite N; let _ : Invertible (Nat.card N : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := N)).ne')
    obtain ⟨e, φ, _, hφ, hres_eq⟩ := hall N hN
    obtain ⟨_, σ, hσ, rfl⟩ := mem_irreducibleCharacters_iff.mp hφ
    let A : FDRep k N := _root_.FDRep.of σ
    have hSemiRes : IsSemisimpleModule k[N] (_root_.Representation.asModule (N.resFDRep W).ρ) :=
      (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
        (N.resFDRep W).ρ).mp
        (_root_.Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible W.ρ)
    refine ⟨(_root_.FDRep.isIrreducible_of_simple W).nontrivial, hSemiRes, A,
      (_root_.FDRep.simple_iff_isIrreducible A).mpr hσ, fun B hSimpleB ⟨f, hf⟩ ↦ ?_⟩
    have hpos : 0 < Module.finrank k (B ⟶ N.resFDRep W) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩
    have hcf : ClassFunction.ofFDRep (N.resFDRep W) = e • ClassFunction.ofFDRep A := by
      ext x; simpa [ClassFunction.ofFDRep_apply, A] using congrFun hres_eq x
    have hpair := ClassFunction.characterPairing_ofFDRep_eq_finrank (N.resFDRep W) B
    have : Simple A := (_root_.FDRep.simple_iff_isIrreducible A).mpr hσ
    rw [hcf, map_nsmul, LinearMap.smul_apply,
      ClassFunction.characterPairing_ofFDRep_orthonormal A B] at hpair
    by_contra hnotIso; rw [ite_eq_right (fun ⟨i⟩ ↦ hnotIso ⟨i.symm⟩), smul_zero] at hpair
    exact hpos.ne' (Nat.cast_eq_zero.mp hpair.symm)
  · rintro ⟨hSimpleW, hHom⟩
    refine ⟨_root_.FDRep.character_mem_irreducibleCharacters W, fun N hN ↦ ?_⟩; classical
    let _ : Fintype N := Fintype.ofFinite N; let _ : Invertible (Nat.card N : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := N)).ne')
    rcases (isHomogeneous_iff (N.resFDRep W)).mp (hHom N) with ⟨_, _, A, hSimpleA, hall⟩
    have hA_mem : A.character ∈ irreducibleCharacters k N :=
      _root_.FDRep.character_mem_irreducibleCharacters A
    obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq k hA_mem
    let m : Fin (Nat.card (ConjClasses N)) → ℕ := fun i ↦ Module.finrank k
      (_root_.Representation.IntertwiningMap (N.resFDRep W).ρ (irreducibleRepresentation k i))
    have hzero_off : ∀ i : Fin (Nat.card (ConjClasses N)), i ≠ i₀ → m i = 0 := fun i hi ↦ by
      by_contra hmi; let Bi : FDRep k N := _root_.FDRep.of (irreducibleRepresentation k i)
      have hSimpleBi : Simple Bi := simple_of_irreducibleRepresentation i
      have hpair : (m i : k) = (Module.finrank k (Bi ⟶ N.resFDRep W) : k) :=
        (ClassFunction.characterPairing_ofCharacter_eq_finrank
          (irreducibleRepresentation k i) (N.resFDRep W).ρ).symm.trans <| by
          rw [ClassFunction.characterPairing_symm,
            ← _root_.FDRep.of_ρ' (irreducibleRepresentation k i),
            ← ClassFunction.ofFDRep_eq_ofCharacter, ← ClassFunction.ofFDRep_eq_ofCharacter]
          exact ClassFunction.characterPairing_ofFDRep_eq_finrank (N.resFDRep W) Bi
      obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
        (Nat.pos_of_ne_zero ((Nat.cast_injective hpair) ▸ hmi))
      obtain ⟨eIso⟩ := hall Bi hSimpleBi ⟨f, hf⟩
      exact hi <| irreducibleCharacter_injective k <| by
        rw [← character_irreducibleRepresentation k i, hi₀]; exact _root_.FDRep.char_iso eIso
    have hres_eq : (W.character ∘ N.subtype) = m i₀ • A.character := by
      rw [show W.character ∘ N.subtype = (N.resFDRep W).character from
        funext fun x ↦ (W.character_actionRes N.subtype x).symm,
        character_eq_sum_nsmul_irreducibleCharacter (N.resFDRep W), Finset.sum_eq_single i₀
        (fun i _ hi ↦ by change m i • irreducibleCharacter k i = 0; rw [hzero_off i hi, zero_smul])
        (fun hnot ↦ (hnot (Finset.mem_univ i₀)).elim), hi₀]
    have hm_pos : 0 < m i₀ := Nat.pos_of_ne_zero fun hm0 ↦ by
      have : Nontrivial W := (_root_.FDRep.isIrreducible_of_simple W).nontrivial
      have hev := congrFun hres_eq 1; change W.character 1 = (m i₀ • A.character) 1 at hev
      rw [_root_.FDRep.char_one, Pi.smul_apply, hm0, zero_smul] at hev
      exact Module.finrank_pos (R := k) (M := W) |>.ne' (Nat.cast_eq_zero.mp hev)
    exact ⟨m i₀, A.character, hm_pos, hA_mem, hres_eq⟩

end FDRep

namespace RepresentationTheory

/-- **Isaacs's Corollary 6.12 (character form)**: every primitive character of a finite group over
an algebraically closed field of characteristic zero is quasi-primitive. -/
theorem IsPrimitiveCharacter.isQuasiPrimitiveCharacter {χ : G → k}
    (hχ : IsPrimitiveCharacter k χ) : IsQuasiPrimitiveCharacter k χ := by
  obtain ⟨_, ρ, _, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ.1
  exact (FDRep.isQuasiPrimitiveCharacter_character_iff (_root_.FDRep.of ρ)).mpr <|
    FDRep.IsPrimitiveRep.isQuasiPrimitiveRep
      ((FDRep.isPrimitiveCharacter_character_iff (_root_.FDRep.of ρ)).mp hχ)

variable (k G) in
/-- $\mathrm{Irr}_{\mathrm{pri}}(G) \subseteq \mathrm{Irr}_{\mathrm{qua}}(G)$ over an algebraically
closed field of characteristic zero (Isaacs, Corollary 6.12). -/
theorem primitiveCharacters_subset_quasiPrimitiveCharacters :
    primitiveCharacters k G ⊆ quasiPrimitiveCharacters k G :=
  fun _ h ↦ (mem_primitiveCharacters_iff.mp h).isQuasiPrimitiveCharacter

/-- The trivial character `1 : G → k` belongs to
`PaperLib.RepresentationTheory.quasiPrimitiveCharacters k G`. -/
theorem one_mem_quasiPrimitiveCharacters : (1 : G → k) ∈ quasiPrimitiveCharacters k G :=
  primitiveCharacters_subset_quasiPrimitiveCharacters k G one_mem_primitiveCharacters

/-- **Isaacs's Corollary 11.22 (character form)**: if `H ⊴ G` has cyclic quotient `G ⧸ H`, every
$G$-invariant `φ ∈ irreducibleCharacters k H` extends to `χ ∈ irreducibleCharacters k G`. -/
theorem exists_mem_irreducibleCharacters_comp_subtype_eq_of_isCyclic {H : Subgroup G} [H.Normal]
    [IsCyclic (G ⧸ H)] {φ : H → k} (hφ : φ ∈ irreducibleCharacters k H)
    (hinv : IsConjInvariant φ) : ∃ χ ∈ irreducibleCharacters k G, (χ ∘ H.subtype) = φ := by
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hφ
  let A : FDRep k H := _root_.FDRep.of ρ
  have : Simple A := (_root_.FDRep.simple_iff_isIrreducible A).mpr hρ
  obtain ⟨B, _, ⟨e⟩⟩ := exists_extension_to_top_of_isCyclic_quotient A
    ((isConjInvariant_character_iff_inertia_eq_top A).mp hinv)
  exact ⟨B.character, _root_.FDRep.character_mem_irreducibleCharacters B,
    funext fun h ↦ by simpa [A] using congrFun (_root_.FDRep.char_iso e) h⟩

end RepresentationTheory

end AlgClosedCharZero

end CharacterBridges

/-! ### 4. Vanishing-Off Elements and Subgroup -/

namespace RepresentationTheory

open TauCeti

section VanishingOff

/-- An element `x : G` is a *vanishing-off element* of `f : G → R` if `f x ≠ 0`. -/
@[expose] def IsVanishingOffElement {G : Type v} {R : Type u} [Zero R] (f : G → R) (x : G) : Prop :=
  f x ≠ 0

/-- Characterization of `PaperLib.RepresentationTheory.IsVanishingOffElement`. -/
@[simp, grind =] theorem isVanishingOffElement_iff {G : Type v} {R : Type u} [Zero R] {f : G → R}
    {x : G} : IsVanishingOffElement f x ↔ f x ≠ 0 := Iff.rfl

section Group

variable {G : Type v} {R : Type u} [Zero R] [Group G]

/-- The **vanishing-off subgroup** $\mathbf{V}(f) = \langle x \in G \mid f(x) \neq 0 \rangle$ of
`f : G → R` (Isaacs, Definition 12.23). -/
@[expose] def vanishingOffSubgroup (f : G → R) : Subgroup G := Subgroup.closure {x : G | f x ≠ 0}

/-- Definitional unfolding of `PaperLib.RepresentationTheory.vanishingOffSubgroup`. -/
theorem vanishingOffSubgroup_def (f : G → R) :
    vanishingOffSubgroup f = Subgroup.closure {x : G | f x ≠ 0} := rfl

/-- Every `x : G` with `f x ≠ 0` belongs to
`PaperLib.RepresentationTheory.vanishingOffSubgroup f`. -/
theorem mem_vanishingOffSubgroup_of_ne_zero {f : G → R} {x : G} (hx : f x ≠ 0) :
    x ∈ vanishingOffSubgroup f := Subgroup.subset_closure hx

/-- `f : G → R` vanishes identically outside
`PaperLib.RepresentationTheory.vanishingOffSubgroup f`. -/
theorem apply_eq_zero_of_notMem_vanishingOffSubgroup {f : G → R} {x : G}
    (hx : x ∉ vanishingOffSubgroup f) : f x = 0 :=
  not_not.mp fun hne ↦ hx (mem_vanishingOffSubgroup_of_ne_zero hne)

/-- `vanishingOffSubgroup f ≤ H` if and only if `f` vanishes outside `H`. -/
theorem vanishingOffSubgroup_le_iff {f : G → R} {H : Subgroup G} :
    vanishingOffSubgroup f ≤ H ↔ ∀ x : G, x ∉ H → f x = 0 := by
  rw [vanishingOffSubgroup_def, Subgroup.closure_le]
  exact ⟨fun h x hxH ↦ by by_contra hne; exact hxH (h hne),
    fun h x hx ↦ by by_contra hxH; exact hx (h x hxH)⟩

/-- If `f : G → R` is constant on conjugacy classes, `vanishingOffSubgroup f` is normal in `G`. -/
theorem vanishingOffSubgroup_normal_of_conj {f : G → R}
    (hconj : ∀ g x : G, f (g * x * g⁻¹) = f x) : (vanishingOffSubgroup f).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩; rw [vanishingOffSubgroup_def] at hn ⊢
  induction hn using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (by simpa [Set.mem_ofPred_eq, hconj g x] using hx)
  | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | mul x y _ _ ihx ihy =>
    exact (by group : g * (x * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹)) ▸ Subgroup.mul_mem _ ihx ihy
  | inv x _ ih => exact (by group : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹) ▸ Subgroup.inv_mem _ ih

end Group

/-- For any `χ ∈ irreducibleCharacters k G`, `vanishingOffSubgroup χ` is normal in `G`. -/
theorem vanishingOffSubgroup_normal_of_mem_irreducibleCharacters {k : Type u} {G : Type v}
    [Field k] [Group G] {χ : G → k} (hχ : χ ∈ irreducibleCharacters k G) :
    (vanishingOffSubgroup χ).Normal := by
  obtain ⟨_, ρ, -, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  exact vanishingOffSubgroup_normal_of_conj fun g x ↦ ρ.char_conj x g

end VanishingOff

end RepresentationTheory

/-! ### 5. Domain-Authentic Separation Witnesses on `S₃`, `A₅`, and `D₄` -/

namespace FDRep

section ModularNonSemisimpleWitness

/-- The `2`-dimensional augmentation representation of `Equiv.Perm (Fin 3)` over `ZMod 3`. -/
@[expose] noncomputable def permThreeModThreeAugmentationRep :
    FDRep (ZMod 3) (Equiv.Perm (Fin 3)) :=
  _root_.FDRep.of
    (TauCeti.augmentationSubrepresentation (ZMod 3) (Equiv.Perm (Fin 3)) (Fin 3)).toRepresentation

/-- The mod-`3` sign character `Equiv.Perm (Fin 3) →* (ZMod 3)ˣ`. -/
@[expose] def permThreeSignChar : Equiv.Perm (Fin 3) →* (ZMod 3)ˣ :=
  (Units.map (Int.castRingHom (ZMod 3)).toMonoidHom).comp Equiv.Perm.sign

private def permThreeCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private noncomputable def permThreeDiagVec : MonoidAlgebra (ZMod 3) (Fin 3) :=
  MonoidAlgebra.single (0 : Fin 3) 1 + MonoidAlgebra.single 1 1 + MonoidAlgebra.single 2 1

private theorem permThreeDiagVec_coeff (j : Fin 3) : permThreeDiagVec.coeff j = 1 := by
  fin_cases j <;> simp [permThreeDiagVec]

private theorem zmod_three_sumCoords (v : MonoidAlgebra (ZMod 3) (Fin 3)) :
    (MonoidAlgebra.basis (Fin 3) (ZMod 3)).sumCoords v = v.coeff 0 + v.coeff 1 + v.coeff 2 := by
  rw [Module.Basis.coe_sumCoords_of_fintype, LinearMap.coe_sum, Finset.sum_apply,
    Fin.sum_univ_three]; simp only [Module.Basis.coord_apply, MonoidAlgebra.basis_repr]

private theorem permThreeDiagVec_mem :
    permThreeDiagVec ∈ (TauCeti.augmentationSubrepresentation (ZMod 3)
      (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule := by
  rw [Subrepresentation.mem_toSubmodule, TauCeti.mem_augmentationSubrepresentation_iff,
    zmod_three_sumCoords, permThreeDiagVec_coeff 0, permThreeDiagVec_coeff 1,
    permThreeDiagVec_coeff 2]; decide

private theorem permThreeDiagVec_ne_zero : permThreeDiagVec ≠ 0 := fun h ↦ by
  simpa [permThreeDiagVec] using congrArg (fun f : MonoidAlgebra (ZMod 3) (Fin 3) ↦ f.coeff 0) h

private theorem permThreeDiagVec_smul (σ : Equiv.Perm (Fin 3)) :
    _root_.Representation.ofMulAction (ZMod 3) (Equiv.Perm (Fin 3)) (Fin 3) σ
      permThreeDiagVec = permThreeDiagVec := by
  ext i; simp only [_root_.Representation.coeff_ofMulAction, permThreeDiagVec_coeff]

private theorem permThreeAug_coeff_eq_of_cycle_fixed {v : permThreeModThreeAugmentationRep}
    (hv : permThreeModThreeAugmentationRep.ρ permThreeCycle v = v) :
    v.val = (v.val.coeff 0) • permThreeDiagVec := by
  have hact : ∀ i : Fin 3, v.val.coeff (permThreeCycle⁻¹ i) = v.val.coeff i := fun i ↦ by
    have hi := congrArg (fun x : permThreeModThreeAugmentationRep ↦ x.val.coeff i) hv
    change (_root_.Representation.ofMulAction (ZMod 3) (Equiv.Perm (Fin 3)) (Fin 3)
      permThreeCycle v.val).coeff i = v.val.coeff i at hi
    rwa [_root_.Representation.coeff_ofMulAction] at hi
  have hc1 : v.val.coeff 1 = v.val.coeff 0 := by
    have h1 := (hact 1).symm; rwa [(by decide : permThreeCycle⁻¹ (1 : Fin 3) = 0)] at h1
  have hc2 : v.val.coeff 2 = v.val.coeff 0 :=
    (hact 2).symm.trans (by rw [(by decide : permThreeCycle⁻¹ (2 : Fin 3) = 1), hc1])
  ext i; fin_cases i <;> simp [permThreeDiagVec, hc1, hc2]

private theorem permThreeAug_eigen_one_of_invariant
    (S : Subrepresentation permThreeModThreeAugmentationRep.ρ)
    (hdim1 : Module.finrank (ZMod 3) S.toSubmodule = 1)
    {v : permThreeModThreeAugmentationRep} (hv : v ∈ S.toSubmodule) :
    v.val = (v.val.coeff 0) • permThreeDiagVec := by
  by_cases hv0 : v = 0
  · subst hv0; rw [show (0 : permThreeModThreeAugmentationRep).val = 0 from rfl]; simp
  have htop : (ZMod 3) ∙ (⟨v, hv⟩ : S.toSubmodule) = ⊤ :=
    (_root_.finrank_eq_one_iff_of_ne_zero (⟨v, hv⟩ : S.toSubmodule)
      (fun h0 ↦ hv0 (congrArg Subtype.val h0))).mp hdim1
  obtain ⟨c, hc0⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top :
    (⟨permThreeModThreeAugmentationRep.ρ permThreeCycle v,
      S.apply_mem_toSubmodule permThreeCycle hv⟩ : S.toSubmodule) ∈ _)
  have hc : c • v = permThreeModThreeAugmentationRep.ρ permThreeCycle v := congrArg Subtype.val hc0
  have hpow : permThreeModThreeAugmentationRep.ρ (permThreeCycle ^ 3) v = c ^ 3 • v := by
    rw [map_pow]; simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, ← hc, map_smul,
      smul_smul]; ring_nf
  rw [(by decide : permThreeCycle ^ 3 = 1), map_one, one_apply_eq_self] at hpow
  have hc3 : c ^ 3 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp
    (by rw [sub_smul, one_smul, ← hpow, sub_self] : (c ^ 3 - 1) • v = 0)).resolve_right hv0)
  rw [(by decide : ∀ x : ZMod 3, x ^ 3 = 1 → x = 1) c hc3, one_smul] at hc
  exact permThreeAug_coeff_eq_of_cycle_fixed hc.symm

private theorem permThreeAug_subrep_eq_span_diag
    (hfin2 : Module.finrank (ZMod 3) permThreeModThreeAugmentationRep = 2)
    (S₀ T : Subrepresentation permThreeModThreeAugmentationRep.ρ)
    (hS₀ : S₀.toSubmodule = (ZMod 3) ∙ ⟨permThreeDiagVec, permThreeDiagVec_mem⟩)
    (hTbot : T ≠ ⊥) (hTtop : T ≠ ⊤) : T = S₀ := by
  have hT_ne_bot : T.toSubmodule ≠ ⊥ := fun h ↦ hTbot (Subrepresentation.toSubmodule_injective h)
  have hT_lt : Module.finrank (ZMod 3) T.toSubmodule < 2 :=
    hfin2 ▸ Submodule.finrank_lt (fun h ↦ hTtop (Subrepresentation.toSubmodule_injective h))
  obtain ⟨u, huT, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne_bot
  have hu_pos : 0 < Module.finrank (ZMod 3) T.toSubmodule :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, huT⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
  have hT_dim1 : Module.finrank (ZMod 3) T.toSubmodule = 1 := by omega
  have hle : T.toSubmodule ≤ S₀.toSubmodule := fun x hx ↦ hS₀ ▸ Submodule.mem_span_singleton.mpr
    ⟨x.val.coeff 0, Subtype.ext (permThreeAug_eigen_one_of_invariant T hT_dim1 hx).symm⟩
  have hu_eq := permThreeAug_eigen_one_of_invariant T hT_dim1 huT
  have hc0 : u.val.coeff 0 ≠ 0 := fun hc ↦ hu0 <| Subtype.ext <| by
    change u.val = 0; rw [hu_eq, hc, zero_smul]
  have hsm_eq : (u.val.coeff 0)⁻¹ • u = ⟨permThreeDiagVec, permThreeDiagVec_mem⟩ :=
    Subtype.ext <| (congrArg ((u.val.coeff 0)⁻¹ • ·) hu_eq).trans
      (by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul])
  exact Subrepresentation.toSubmodule_injective (le_antisymm hle (hS₀ ▸ Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (hsm_eq ▸ T.toSubmodule.smul_mem _ huT))))

private noncomputable def permThreeAug_πLin :
    permThreeModThreeAugmentationRep →ₗ[ZMod 3]
      _root_.FDRep.of (_root_.Representation.ofLinearCharacter permThreeSignChar) :=
  ((MonoidAlgebra.basis (Fin 3) (ZMod 3)).coord 0 -
    (MonoidAlgebra.basis (Fin 3) (ZMod 3)).coord 1).comp
    (TauCeti.augmentationSubrepresentation (ZMod 3)
      (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule.subtype

private theorem permThreeAug_πLin_apply (z : permThreeModThreeAugmentationRep) :
    permThreeAug_πLin z = z.val.coeff 0 - z.val.coeff 1 := by
  rw [permThreeAug_πLin]; change ((MonoidAlgebra.basis (Fin 3) (ZMod 3)).coord 0 -
    (MonoidAlgebra.basis (Fin 3) (ZMod 3)).coord 1) z.val = _
  simp [Module.Basis.coord_apply, MonoidAlgebra.basis_repr]

private noncomputable def permThreeAug_toSignHom :
    permThreeModThreeAugmentationRep ⟶ _root_.FDRep.ofLinearCharacter permThreeSignChar :=
  let TS := _root_.FDRep.of (_root_.Representation.ofLinearCharacter permThreeSignChar)
  have hswap : ∀ x y : Fin 3, x ≠ y →
      permThreeAug_πLin ∘ₗ permThreeModThreeAugmentationRep.ρ (Equiv.swap x y) =
        TS.ρ (Equiv.swap x y) ∘ₗ permThreeAug_πLin := fun x y hxy ↦ by
    ext w
    have hsum : w.val.coeff 0 + w.val.coeff 1 + w.val.coeff 2 = 0 := zmod_three_sumCoords w.val ▸
      (TauCeti.mem_augmentationSubrepresentation_iff (G := Equiv.Perm (Fin 3))).mp w.property
    have hcyc : ∀ a b c : ZMod 3, a + b + c = 0 → c - b = b - a ∧ a - c = b - a := by decide
    have hts : TS.ρ (Equiv.swap x y) (permThreeAug_πLin w) =
        (permThreeSignChar (Equiv.swap x y) : ZMod 3) * (w.val.coeff 0 - w.val.coeff 1) := by
      rw [← permThreeAug_πLin_apply w]; exact _root_.Representation.ofLinearCharacter_apply _ _ _
    change permThreeAug_πLin (permThreeModThreeAugmentationRep.ρ (Equiv.swap x y) w) = _
    rw [permThreeAug_πLin_apply, LinearMap.comp_apply, hts]
    change (_root_.Representation.ofMulAction (ZMod 3) (Equiv.Perm (Fin 3)) (Fin 3)
      (Equiv.swap x y) w.val).coeff 0 - (_root_.Representation.ofMulAction (ZMod 3)
      (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap x y) w.val).coeff 1 = _
    rw [_root_.Representation.coeff_ofMulAction, _root_.Representation.coeff_ofMulAction,
      Equiv.swap_inv, (by simp [permThreeSignChar, Equiv.Perm.sign_swap hxy] :
        (permThreeSignChar (Equiv.swap x y) : ZMod 3) = -1), neg_one_mul, neg_sub]
    have hsw : ∀ x y : Fin 3, x ≠ y →
        (Equiv.swap x y • (0 : Fin 3) = 1 ∧ Equiv.swap x y • (1 : Fin 3) = 0) ∨
        (Equiv.swap x y • (0 : Fin 3) = 2 ∧ Equiv.swap x y • (1 : Fin 3) = 1) ∨
        (Equiv.swap x y • (0 : Fin 3) = 0 ∧ Equiv.swap x y • (1 : Fin 3) = 2) := by decide
    rcases hsw x y hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    · exact (hcyc _ _ _ hsum).1
    · exact (hcyc _ _ _ hsum).2
  have heq : ∀ σ : Equiv.Perm (Fin 3), permThreeAug_πLin ∘ₗ permThreeModThreeAugmentationRep.ρ σ =
      TS.ρ σ ∘ₗ permThreeAug_πLin := fun σ ↦ by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => ext z; simp
    | swap_mul τ x y hxy ih =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, hswap x y hxy, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
  (Action.Hom.mk (FGModuleCat.ofHom permThreeAug_πLin) fun σ ↦
    FGModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
      change permThreeAug_πLin (permThreeModThreeAugmentationRep.ρ σ z) =
        TS.ρ σ (permThreeAug_πLin z)
      exact LinearMap.congr_fun (heq σ) z) ≫
    (eqToIso (_root_.FDRep.ofLinearCharacter_def permThreeSignChar)).inv

private theorem permThreeAug_toSignHom_ne_zero : permThreeAug_toSignHom ≠ 0 := fun h0 ↦ by
  let u : permThreeModThreeAugmentationRep :=
    ⟨MonoidAlgebra.single 0 1 - MonoidAlgebra.single 1 1,
      TauCeti.single_sub_single_mem_augmentationSubrepresentation 0 1⟩
  have hcomp : (permThreeAug_toSignHom ≫
      (eqToIso (_root_.FDRep.ofLinearCharacter_def permThreeSignChar)).hom).hom = 0 := by
    rw [h0, Limits.zero_comp]; rfl
  have hu0 := ConcreteCategory.congr_hom hcomp u; change _ = (0 : ZMod 3) at hu0
  rw [permThreeAug_toSignHom, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hu0
  have hu : permThreeAug_πLin u = 0 := hu0; rw [permThreeAug_πLin_apply] at hu
  exact absurd ((by simp [u] : u.val.coeff 0 - u.val.coeff 1 = (1 - (-1) : ZMod 3)).symm.trans hu)
    (by decide)

/-- The `2`-dimensional augmentation representation of `S₃` over `ZMod 3` has a unique simple
subrepresentation up to isomorphism (`≅ 1`), also surjects onto the distinct simple `sign`
representation, and yet fails `PaperLib.FDRep.IsHomogeneous` because it is not completely
reducible (`¬ IsSemisimpleModule`). -/
theorem not_isHomogeneous_permThreeModThreeAugmentation :
    Nontrivial permThreeModThreeAugmentationRep ∧
      (∀ B : FDRep (ZMod 3) (Equiv.Perm (Fin 3)), Simple B →
        (∃ f : B ⟶ permThreeModThreeAugmentationRep, f ≠ 0) →
          Nonempty (B ≅ _root_.FDRep.ofLinearCharacter (1 : Equiv.Perm (Fin 3) →* (ZMod 3)ˣ))) ∧
      (∃ f : permThreeModThreeAugmentationRep ⟶
          _root_.FDRep.ofLinearCharacter permThreeSignChar, f ≠ 0) ∧
      ¬ Nonempty (_root_.FDRep.ofLinearCharacter (1 : Equiv.Perm (Fin 3) →* (ZMod 3)ˣ) ≅
          _root_.FDRep.ofLinearCharacter permThreeSignChar) ∧
      ¬ IsHomogeneous permThreeModThreeAugmentationRep := by
  let W := permThreeModThreeAugmentationRep
  have hfin2 : Module.finrank (ZMod 3) W = 2 := by
    change Module.finrank (ZMod 3)
      (TauCeti.augmentationSubrepresentation (ZMod 3) (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule = 2
    rw [TauCeti.finrank_augmentationSubrepresentation]; decide
  let v₀ : W := ⟨permThreeDiagVec, permThreeDiagVec_mem⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ permThreeDiagVec_ne_zero (congrArg Subtype.val h)
  let S₀ : Subrepresentation W.ρ :=
    { toSubmodule := (ZMod 3) ∙ v₀
      apply_mem_toSubmodule := fun σ {x} hx ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact Submodule.mem_span_singleton.mpr ⟨c, by
          rw [map_smul]; exact congrArg (c • ·) (Subtype.ext (permThreeDiagVec_smul σ).symm)⟩ }
  have hS₀_dim : Module.finrank (ZMod 3) S₀.toSubmodule = 1 := finrank_span_singleton hv₀_ne
  have hS₀_ne_bot : S₀ ≠ ⊥ := fun h ↦ hv₀_ne <| by
    have hm : v₀ ∈ S₀.toSubmodule := Submodule.mem_span_singleton_self v₀
    rw [congrArg Subrepresentation.toSubmodule h, Subrepresentation.toSubmodule_bot] at hm
    exact (Submodule.mem_bot (ZMod 3)).mp hm
  have hS₀_ne_top : S₀ ≠ ⊤ := fun h ↦ by
    have hdim := congrArg (fun T : Subrepresentation W.ρ ↦ Module.finrank (ZMod 3) T.toSubmodule) h
    rw [hS₀_dim, Subrepresentation.toSubmodule_top, finrank_top, hfin2] at hdim; omega
  have hall : ∀ B : FDRep (ZMod 3) (Equiv.Perm (Fin 3)), Simple B → (∃ f : B ⟶ W, f ≠ 0) →
      Nonempty (B ≅ _root_.FDRep.ofLinearCharacter (1 : Equiv.Perm (Fin 3) →* (ZMod 3)ˣ)) := by
    intro B hSimpleB ⟨f, hf⟩
    have hBirr : _root_.Representation.IsIrreducible B.ρ := _root_.FDRep.isIrreducible_of_simple B
    let φ := homToIntertwining f
    have hinj : Function.Injective φ :=
      (hBirr.injective_or_eq_zero φ).resolve_right (homToIntertwining_ne_zero hf)
    have hR_ne_bot : φ.range ≠ ⊥ := fun hbot ↦ by
      have := hBirr.nontrivial; obtain ⟨b₀, hb₀⟩ := exists_ne (0 : B)
      have hb_bot : φ b₀ ∈ (⊥ : Subrepresentation W.ρ).toSubmodule := hbot ▸ ⟨b₀, rfl⟩
      rw [Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hb_bot
      exact hb₀ (hinj (hb_bot.trans (map_zero φ).symm))
    have hR_ne_top : φ.range ≠ ⊤ := fun htop ↦ by
      have : Simple W := Simple.of_iso (_root_.LinearEquiv.toFDRepIso (LinearEquiv.ofBijective
          φ.toLinearMap ⟨hinj, LinearMap.range_eq_top.mp (congrArg Subrepresentation.toSubmodule
            htop)⟩) fun σ b ↦ _root_.Representation.IntertwiningMap.isIntertwining _ _ φ σ b).symm
      exact ((_root_.FDRep.isIrreducible_of_simple W).eq_bot_or_eq_top S₀).elim
        hS₀_ne_bot hS₀_ne_top
    have hR_eq : φ.range = S₀ :=
      permThreeAug_subrep_eq_span_diag hfin2 S₀ φ.range rfl hR_ne_bot hR_ne_top
    have hB_dim1 : Module.finrank (ZMod 3) B = 1 := (LinearMap.finrank_range_of_inj hinj).symm.trans
      ((congrArg (fun T : Subrepresentation W.ρ ↦ Module.finrank (ZMod 3) T.toSubmodule)
        hR_eq).trans hS₀_dim); have := hBirr.nontrivial; obtain ⟨b₀, hb₀⟩ := exists_ne (0 : B)
    have hB_span : (ZMod 3) ∙ b₀ = ⊤ := (_root_.finrank_eq_one_iff_of_ne_zero b₀ hb₀).mp hB_dim1
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hR_eq ▸ ⟨b₀, rfl⟩ : φ b₀ ∈ S₀.toSubmodule)
    let T1 : FDRep (ZMod 3) (Equiv.Perm (Fin 3)) := _root_.FDRep.of
      (_root_.Representation.ofLinearCharacter (1 : Equiv.Perm (Fin 3) →* (ZMod 3)ˣ))
    let eLin : B ≃ₗ[ZMod 3] T1 := ((LinearEquiv.toSpanNonzeroSingleton (ZMod 3) B b₀ hb₀).trans
      ((LinearEquiv.ofEq _ _ hB_span).trans Submodule.topEquiv)).symm
    have heqv : B ≅ T1 := _root_.LinearEquiv.toFDRepIso eLin fun σ b ↦ by
      have hfix : B.ρ σ b₀ = b₀ := hinj <| by
        rw [_root_.Representation.IntertwiningMap.isIntertwining _ _ φ σ b₀, ← hc₀, map_smul]
        exact congrArg (c₀ • ·) (Subtype.ext (permThreeDiagVec_smul σ))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hB_span ▸ Submodule.mem_top : b ∈ _)
      change eLin (B.ρ σ (c • b₀)) = _root_.Representation.ofLinearCharacter
        (1 : Equiv.Perm (Fin 3) →* (ZMod 3)ˣ) σ (eLin (c • b₀))
      rw [map_smul, hfix, _root_.Representation.ofLinearCharacter_apply, MonoidHom.one_apply,
        Units.val_one, one_mul]
    exact ⟨heqv ≪≫ (eqToIso (_root_.FDRep.ofLinearCharacter_def _)).symm⟩
  have hnot_iso : ¬ Nonempty (_root_.FDRep.ofLinearCharacter
      (1 : Equiv.Perm (Fin 3) →* (ZMod 3)ˣ) ≅
        _root_.FDRep.ofLinearCharacter permThreeSignChar) := by
    rintro ⟨e⟩; have hch := congrFun (_root_.FDRep.char_iso e) (Equiv.swap 0 1)
    rw [_root_.FDRep.char_ofLinearCharacter, _root_.FDRep.char_ofLinearCharacter] at hch
    exact absurd (by simpa [permThreeSignChar, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
      using hch : (1 : ZMod 3) = -1) (by decide)
  refine ⟨⟨⟨v₀, 0, hv₀_ne⟩⟩, hall, ⟨permThreeAug_toSignHom, permThreeAug_toSignHom_ne_zero⟩,
    hnot_iso, fun hHom ↦ ?_⟩
  obtain ⟨C, hCompl⟩ := hHom.isSemisimpleRepresentation.exists_isCompl S₀
  have hC_eq := permThreeAug_subrep_eq_span_diag hfin2 S₀ C rfl
    (fun h ↦ hS₀_ne_top (by simpa [h] using hCompl.sup_eq_top))
    (fun h ↦ hS₀_ne_bot (by simpa [h] using hCompl.inf_eq_bot))
  exact hS₀_ne_bot (by simpa [hC_eq] using hCompl.inf_eq_bot)

end ModularNonSemisimpleWitness

/-- `FDRep.dihedralFourTwoDimRep` is simple and monomial over `ℂ`, yet not quasi-primitive. -/
theorem not_isQuasiPrimitiveRep_dihedralFourTwoDimRep :
    ¬ IsQuasiPrimitiveRep _root_.FDRep.dihedralFourTwoDimRep := by
  intro hqua
  let N : Subgroup (DihedralGroup 4) := TauCeti.dihedralRotations 4
  let A : FDRep ℂ N := _root_.FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar
  have : Nontrivial A := (_root_.FDRep.isIrreducible_of_simple A).nontrivial
  have hLiesD4 : _root_.FDRep.dihedralFourTwoDimRep.LiesOver N.subtype A := by
    rw [_root_.FDRep.dihedralFourTwoDimRep_def]
    simpa using (_root_.FDRep.liesOver_res_self A (MonoidHom.id N)).indFDRep (S := N)
  have hInv : RepresentationTheory.IsConjInvariant A.character :=
    (RepresentationTheory.isConjInvariant_character_iff_inertia_eq_top A).mpr
      ((isQuasiPrimitiveRep_iff_forall_inertia_eq_top _).mp hqua |>.2 N A hLiesD4)
  let r₁ : N := ⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1⟩
  have heq := hInv (DihedralGroup.sr 0) r₁
  rw [TauCeti.conjNormal_eq_inv_of_notMem_dihedralRotations
    (TauCeti.sr_notMem_dihedralRotations 0) r₁] at heq
  have hr₁ : A.character r₁ = Complex.I := by
    rw [_root_.FDRep.char_ofLinearCharacter]; exact TauCeti.coe_dihedralGroupFourRotationChar_r_one
  have hr₁_inv : A.character r₁⁻¹ = -Complex.I := by
    rw [_root_.FDRep.char_ofLinearCharacter, map_inv, Units.val_inv_eq_inv_val,
      TauCeti.coe_dihedralGroupFourRotationChar_r_one, Complex.inv_I]
  rw [hr₁_inv, hr₁] at heq; exact mul_ne_zero two_ne_zero Complex.I_ne_zero
    (by linear_combination -heq)

end FDRep

namespace RepresentationTheory

open TauCeti

/-- The character of `FDRep.altFiveAugmentationRep ℂ` has degree `4`. -/
theorem altFiveAugmentation_character_apply_one :
    (_root_.FDRep.altFiveAugmentationRep ℂ).character 1 = 4 := by
  rw [_root_.FDRep.char_one, _root_.FDRep.finrank_altFiveAugmentationRep]; norm_num

/-- `(_root_.FDRep.altFiveAugmentationRep ℂ).character` is a nonlinear primitive character of `A₅`.
-/
theorem altFiveAugmentation_character_mem_primitiveCharacters :
    (_root_.FDRep.altFiveAugmentationRep ℂ).character ∈
      primitiveCharacters ℂ (alternatingGroup (Fin 5)) :=
  mem_primitiveCharacters_iff.mpr <| (FDRep.isPrimitiveCharacter_character_iff _).mpr
    (_root_.FDRep.isPrimitiveRep_altFiveAugmentationRep (by norm_num))

/-- `(_root_.FDRep.altFiveAugmentationRep ℂ).character` is a quasi-primitive character of `A₅`. -/
theorem altFiveAugmentation_character_mem_quasiPrimitiveCharacters :
    (_root_.FDRep.altFiveAugmentationRep ℂ).character ∈
      quasiPrimitiveCharacters ℂ (alternatingGroup (Fin 5)) :=
  primitiveCharacters_subset_quasiPrimitiveCharacters _ _
    altFiveAugmentation_character_mem_primitiveCharacters

/-- `(_root_.FDRep.altFiveAugmentationRep ℂ).character` is not a monomial character of `A₅`. -/
theorem altFiveAugmentation_character_notMem_monomialCharacters :
    (_root_.FDRep.altFiveAugmentationRep ℂ).character ∉
      monomialCharacters ℂ (alternatingGroup (Fin 5)) := by
  rw [mem_monomialCharacters_iff, FDRep.isMonomialCharacter_character_iff]
  exact _root_.FDRep.not_isMonomial_altFiveAugmentationRep (by norm_num)

/-- `FDRep.dihedralFourTwoDimRep.character` is an irreducible character of `D₄` over `ℂ`. -/
theorem dihedralFourTwoDim_character_mem_irreducibleCharacters :
    _root_.FDRep.dihedralFourTwoDimRep.character ∈ irreducibleCharacters ℂ (DihedralGroup 4) := by
  have : Simple _root_.FDRep.dihedralFourTwoDimRep := _root_.FDRep.simple_dihedralFourTwoDimRep
  exact _root_.FDRep.character_mem_irreducibleCharacters _

/-- `FDRep.dihedralFourTwoDimRep.character` is a monomial character of `D₄` over `ℂ`. -/
theorem dihedralFourTwoDim_character_mem_monomialCharacters :
    _root_.FDRep.dihedralFourTwoDimRep.character ∈ monomialCharacters ℂ (DihedralGroup 4) :=
  mem_monomialCharacters_iff.mpr <| (FDRep.isMonomialCharacter_character_iff _).mpr
    _root_.FDRep.isMonomial_dihedralFourTwoDimRep

/-- `FDRep.dihedralFourTwoDimRep.character` is not a quasi-primitive character of `D₄`. -/
theorem dihedralFourTwoDim_character_notMem_quasiPrimitiveCharacters :
    _root_.FDRep.dihedralFourTwoDimRep.character ∉
      quasiPrimitiveCharacters ℂ (DihedralGroup 4) := by
  rw [mem_quasiPrimitiveCharacters_iff, FDRep.isQuasiPrimitiveCharacter_character_iff]
  exact FDRep.not_isQuasiPrimitiveRep_dihedralFourTwoDimRep

/-- `FDRep.dihedralFourTwoDimRep.character` is not a primitive character of `D₄`. -/
theorem dihedralFourTwoDim_character_notMem_primitiveCharacters :
    _root_.FDRep.dihedralFourTwoDimRep.character ∉ primitiveCharacters ℂ (DihedralGroup 4) :=
  fun h ↦ dihedralFourTwoDim_character_notMem_quasiPrimitiveCharacters
    (primitiveCharacters_subset_quasiPrimitiveCharacters ℂ (DihedralGroup 4) h)

end RepresentationTheory

end PaperLib

end
