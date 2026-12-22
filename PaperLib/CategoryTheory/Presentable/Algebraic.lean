/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semimodule.Category
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Presentable.StrongGenerator

import PaperLib.CategoryTheory.Abelian.LocallyNoetherian
import PaperLib.CategoryTheory.Presentable.Presheaf
import Mathlib.Algebra.Field.ULift
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.FieldTheory.Finiteness
import TauCeti.CategoryTheory.Action.Connected
import TauCeti.CategoryTheory.Category.Pointed.Limits

/-!
# Locally Finitely Presentable Algebraic Categories

We establish local finite presentability, limit and filtered-colimit preservation along forgetful
functors, morphism characterizations, and exact descriptions of finitely presentable objects across
four foundational algebraic categories: pointed sets `Pointed.{u}`, monoid actions
`Action (Type u) M`, left modules `ModuleCat.{u} R`, and left semimodules `SemimoduleCat.{u} S`,
together with concrete `[Nontrivial]` separation checks. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Pointed sets (`Pointed.{u}`)**:
  - `Pointed.instPreservesLimitsOfSizeForget`,
    `Pointed.instPreservesFilteredColimitsOfSizeForget`,
    `Pointed.instReflectsIsomorphismsForget`: preservation of small limits and filtered colimits,
    and reflection of isomorphisms, by `forget Pointed.{u}`.
  - `Pointed.mono_iff_injective`, `Pointed.epi_iff_surjective`,
    `Pointed.instPreservesMonomorphismsForget`: monomorphisms, epimorphisms, and preservation of
    monomorphisms by `forget Pointed.{u}`.
  - `Pointed.isFinitelyPresentable_uliftBool`, `Pointed.isStrongGenerator_uliftBool`,
    `Pointed.instIsLocallyFinitelyPresentable`, `Pointed.isFinitelyPresentable_iff_finite`:
    local finite presentability of `Pointed.{u}` via
    `{Pointed.of (ULift.up false : ULift.{u} Bool)}` and finite-carrier characterization of
    finitely presentable pointed sets.
- **Monoid actions (`Action (Type u) M`)**:
  - `CategoryTheory.Action.instPreservesMonomorphismsForgetType`,
    `CategoryTheory.Action.instIsLocallyFinitelyPresentableType`,
    `CategoryTheory.Action.isFinitelyPresentable_iff_finite`: preservation of monomorphisms by
    `Action.forget (Type u) M`, local finite presentability of `Action (Type u) M`, and
    finite-carrier characterization of finitely presentable `M`-sets when `[Finite M]`.
- **Modules over a ring (`ModuleCat.{u} R`)**:
  - `ModuleCat.isStrongGenerator_self`, `ModuleCat.instIsLocallyFinitelyPresentable`,
    `ModuleCat.isFinitelyPresentable_iff_finite`: strong generation by `ModuleCat.of R R`, local
    finite presentability of `ModuleCat.{u} R`, and finite-dimensionality characterization of
    finitely presentable vector spaces over `[Field K]`.
- **Semimodules over a semiring (`SemimoduleCat.{u} S`)**:
  - `SemimoduleCat.strongEpi_iff_surjective`, `SemimoduleCat.isSeparator_self`,
    `SemimoduleCat.isStrongGenerator_self`, `SemimoduleCat.instIsLocallyFinitelyPresentable`,
    `SemimoduleCat.isFinitelyPresentable_iff_finite`: characterization of strong epimorphisms as
    surjective linear maps, local finite presentability of `SemimoduleCat.{u} S`, and
    finite-carrier characterization of finitely presentable `S`-semimodules when `[Finite S]`.
- **Concrete `[Nontrivial]` separation checks**:
  - `Pointed.instNontrivial`, `Pointed.exists_nontrivial_isFinitelyPresentable_and_not`,
    `CategoryTheory.Action.instNontrivialType`,
    `CategoryTheory.Action.exists_nontrivial_isFinitelyPresentable_and_not_of_finite`,
    `CategoryTheory.Action.exists_nontrivial_isFinitelyPresentable_and_not`,
    `ModuleCat.instNontrivialOfNontrivial`, `ModuleCat.not_isFinitelyPresentable_finsupp_nat`,
    `ModuleCat.exists_nontrivial_isFinitelyPresentable_and_not`,
    `ModuleCat.exists_nontrivial_isFinitelyPresentable_and_not_rat`,
    `SemimoduleCat.instNontrivialOfNontrivial`,
    `SemimoduleCat.not_isFinitelyPresentable_finsupp_nat`,
    `SemimoduleCat.exists_nontrivial_isFinitelyPresentable_and_not`,
    `SemimoduleCat.exists_nontrivial_isFinitelyPresentable_and_not_boolSemifield`.

## References

- J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series, vol. 189, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511600579.
- P. Gabriel and F. Ulmer, *Lokal präsentierbare Kategorien*, Lecture Notes in Mathematics,
  vol. 221, Springer-Verlag, Berlin, 1971, doi:10.1007/bfb0059396.
- F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Encyclopedia
  of Mathematics and its Applications, vol. 51, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525865.
* Jirí Adámek, Lurdes Sousa, *A Finitary Adjoint Functor Theorem*, arXiv:2311.14965 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits Opposite

universe w w' v u

/-! ### Pointed sets (`Pointed.{u}`) -/

namespace Pointed

private def equivUnderPUnitCompForgetIso :
    equivUnderPUnit.{u}.functor ⋙ Under.forget (PUnit.{u + 1} : Type u) ≅
      forget Pointed.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    ext x
    exact equivUnderPUnit_functor_map_right_hom_apply f x

/-- The forgetful functor `forget Pointed.{u}` preserves all `{u, u}`-small limits. -/
noncomputable instance instPreservesLimitsOfSizeForget :
    PreservesLimitsOfSize.{u, u} (forget Pointed.{u}) := by
  have _ : PreservesLimitsOfSize.{u, u}
      (equivUnderPUnit.{u}.functor ⋙ Under.forget (PUnit.{u + 1} : Type u)) :=
    inferInstance
  exact preservesLimits_of_natIso equivUnderPUnitCompForgetIso

/-- The forgetful functor `forget Pointed.{u}` preserves all filtered colimits. -/
noncomputable instance instPreservesFilteredColimitsOfSizeForget :
    PreservesFilteredColimitsOfSize.{w, w'} (forget Pointed.{u}) where
  preserves_filtered_colimits J _ _ := by
    have _ : PreservesColimitsOfShape J
        (equivUnderPUnit.{u}.functor ⋙ Under.forget (PUnit.{u + 1} : Type u)) :=
      inferInstance
    exact preservesColimitsOfShape_of_natIso equivUnderPUnitCompForgetIso

/-- The forgetful functor `forget Pointed.{u}` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget Pointed.{u}).ReflectsIsomorphisms where
  reflects f _ := by
    have hbij : Function.Bijective f.toFun :=
      (CategoryTheory.isIso_iff_bijective ((forget Pointed.{u}).map f)).mp inferInstance
    exact (Pointed.Iso.mk (Equiv.ofBijective f.toFun hbij) f.map_point).isIso_hom

/-- A morphism `f : X ⟶ Y` in `Pointed.{u}` is a monomorphism if and only if its underlying
function is injective. -/
@[simp, grind =]
theorem mono_iff_injective {X Y : Pointed.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.toFun := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, fun hinj ↦ ConcreteCategory.mono_of_injective f hinj⟩
  let G : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
  let g₁ : G ⟶ X := ⟨fun b ↦ if b.down then x₁ else X.point, rfl⟩
  let g₂ : G ⟶ X := ⟨fun b ↦ if b.down then x₂ else X.point, rfl⟩
  have hcomp : g₁ ≫ f = g₂ ≫ f := by
    apply Pointed.Hom.ext
    funext b
    cases b with | up b =>
    cases b
    · exact f.map_point.trans f.map_point.symm
    · exact hx
  simpa [g₁, g₂] using congrArg (fun k : G ⟶ X ↦ k.toFun (ULift.up true)) ((cancel_mono f).mp hcomp)

/-- The forgetful functor `forget Pointed.{u}` preserves monomorphisms. -/
instance instPreservesMonomorphismsForget : (forget Pointed.{u}).PreservesMonomorphisms where
  preserves f hf := (CategoryTheory.mono_iff_injective _).mpr ((mono_iff_injective f).mp hf)

/-- A morphism `f : X ⟶ Y` in `Pointed.{u}` is an epimorphism if and only if its underlying
function is surjective. -/
@[simp, grind =]
theorem epi_iff_surjective {X Y : Pointed.{u}} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.toFun := by
  classical
  refine ⟨fun _ y ↦ ?_, fun hsurj ↦ ConcreteCategory.epi_of_surjective f hsurj⟩
  let B : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
  let g₁ : Y ⟶ B := ⟨fun _ ↦ ULift.up false, rfl⟩
  let g₂ : Y ⟶ B :=
    ⟨fun z ↦ if z ∈ Set.range f.toFun then ULift.up false else ULift.up true, by
      split_ifs with h
      · rfl
      · exact absurd ⟨X.point, f.map_point⟩ h⟩
  have hcomp : f ≫ g₁ = f ≫ g₂ := by
    apply Pointed.Hom.ext
    funext x
    dsimp [g₁, g₂]
    split_ifs with h
    · rfl
    · exact absurd ⟨x, rfl⟩ h
  have heq := congrArg (fun k : Y ⟶ B ↦ k.toFun y) ((cancel_epi f).mp hcomp)
  by_contra hnot
  dsimp [g₁, g₂] at heq
  split_ifs at heq with h
  · exact hnot h
  · exact Bool.false_ne_true (congrArg ULift.down heq)

private def typeToPointedPUnitIsoUliftBool :
    typeToPointed.obj (ULift.{u} PUnit.{1}) ≅
      Pointed.of (ULift.up false : ULift.{u} Bool) :=
  Pointed.Iso.mk
    { toFun := fun o ↦ o.elim (ULift.up false) (fun _ ↦ ULift.up true)
      invFun := fun b ↦ if b.down then some (ULift.up PUnit.unit) else none
      left_inv := fun o ↦ by
        cases o with
        | none => rfl
        | some u => cases u with | up p => cases p; rfl
      right_inv := fun b ↦ by
        cases b with | up b => cases b <;> rfl }
    rfl

/-- The pointed two-element set `Pointed.of (ULift.up false : ULift.{u} Bool)` is finitely
presentable in `Pointed.{u}`. -/
theorem isFinitelyPresentable_uliftBool :
    IsFinitelyPresentable.{u} (Pointed.of (ULift.up false : ULift.{u} Bool)) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : (forget Pointed.{u}).IsCardinalAccessible Cardinal.aleph0.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
  have _ : IsCardinalPresentable (ULift.{u} PUnit.{1}) Cardinal.aleph0.{u} :=
    HasCardinalLT.isCardinalPresentable
      (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
  have _ : IsCardinalPresentable (typeToPointed.obj (ULift.{u} PUnit.{1})) Cardinal.aleph0.{u} :=
    typeToPointedForgetAdjunction.isCardinalPresentable_leftAdjoint_obj
      Cardinal.aleph0.{u} (ULift.{u} PUnit.{1})
  exact isCardinalPresentable_of_iso typeToPointedPUnitIsoUliftBool Cardinal.aleph0.{u}

/-- The singleton `{Pointed.of (ULift.up false : ULift.{u} Bool)}` is a strong generator in
`Pointed.{u}`. -/
theorem isStrongGenerator_uliftBool :
    (ObjectProperty.singleton (Pointed.of (ULift.up false : ULift.{u} Bool))).IsStrongGenerator :=
  by
  let G : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨?_, fun X Y i _ hi ↦ ?_⟩
  · intro X Y f₁ f₂ h
    apply Pointed.Hom.ext
    funext x
    let g : G ⟶ X := ⟨fun b ↦ if b.down then x else X.point, rfl⟩
    exact congrArg (fun k : G ⟶ Y ↦ k.toFun (ULift.up true))
      (h G ((ObjectProperty.singleton_iff G G).mpr rfl) g)
  · have hsurj : Function.Surjective i.toFun := fun y ↦ by
      let g : G ⟶ Y := ⟨fun b ↦ if b.down then y else Y.point, rfl⟩
      obtain ⟨h, hh⟩ := hi G ((ObjectProperty.singleton_iff G G).mpr rfl) g
      exact ⟨h.toFun (ULift.up true),
        congrArg (fun k : G ⟶ Y ↦ k.toFun (ULift.up true)) hh⟩
    have hbij : Function.Bijective i.toFun := ⟨(mono_iff_injective i).mp inferInstance, hsurj⟩
    have hiso : IsIso ((forget Pointed.{u}).map i) :=
      (CategoryTheory.isIso_iff_bijective ((forget Pointed.{u}).map i)).mpr hbij
    exact isIso_of_reflects_iso i (forget Pointed.{u})

/-- The category `Pointed.{u}` of pointed sets is locally finitely presentable. -/
noncomputable instance instIsLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} Pointed.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator Pointed.{u}
    Cardinal.aleph0.{u}).mpr ?_
  refine ⟨ObjectProperty.singleton (Pointed.of (ULift.up false : ULift.{u} Bool)),
    inferInstance, isStrongGenerator_uliftBool, ?_⟩
  rw [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff]
  exact isFinitelyPresentable_uliftBool

private lemma isFinitelyPresentable_of_finite (X : Pointed.{u}) [Finite X] :
    IsFinitelyPresentable.{u} X := by
  -- Step 1: Show the free pointed sets on `ULift PUnit` and `X` are finitely presentable.
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : (forget Pointed.{u}).IsCardinalAccessible Cardinal.aleph0.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
  have _ : IsCardinalPresentable (ULift.{u} PUnit.{1}) Cardinal.aleph0.{u} :=
    HasCardinalLT.isCardinalPresentable
      (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
  have _ : IsCardinalPresentable (X : Type u) Cardinal.aleph0.{u} :=
    HasCardinalLT.isCardinalPresentable
      (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
  -- Step 2: Present `X` as a coequalizer identifying `some X.point` with the adjoined basepoint.
  let p : typeToPointed.obj (ULift.{u} PUnit.{1}) ⟶ typeToPointed.obj X :=
    ⟨fun o ↦ o.elim none (fun _ ↦ some X.point), rfl⟩
  let q : typeToPointed.obj (ULift.{u} PUnit.{1}) ⟶ typeToPointed.obj X :=
    ⟨fun _ ↦ none, rfl⟩
  have _ : ∀ k : WalkingParallelPair,
      IsCardinalPresentable ((parallelPair p q).obj k) Cardinal.aleph0.{u} := by
    rintro (_ | _)
    · exact typeToPointedForgetAdjunction.isCardinalPresentable_leftAdjoint_obj
        Cardinal.aleph0.{u} (ULift.{u} PUnit.{1})
    · exact typeToPointedForgetAdjunction.isCardinalPresentable_leftAdjoint_obj
        Cardinal.aleph0.{u} X
  let π : typeToPointed.obj X ⟶ X := ⟨fun o ↦ o.elim X.point id, rfl⟩
  have hpq : p ≫ π = q ≫ π := by
    ext o
    cases o <;> rfl
  let hc : IsColimit (Cofork.ofπ π hpq) :=
    Cofork.IsColimit.mk _
      (fun s ↦
        { toFun := fun x ↦ s.π.toFun (some x)
          map_point := by
            have hs := congrArg (fun k : typeToPointed.obj (ULift.{u} PUnit.{1}) ⟶ s.pt ↦
              k.toFun (some (ULift.up PUnit.unit))) s.condition
            change s.π.toFun (some X.point) = s.π.toFun none at hs
            exact hs.trans s.π.map_point })
      (fun s ↦ by
        apply Pointed.Hom.ext
        funext o
        cases o with
        | none =>
          exact congrArg
            (fun k : typeToPointed.obj (ULift.{u} PUnit.{1}) ⟶ s.pt ↦
              k.toFun (some (ULift.up PUnit.unit))) s.condition
        | some x => rfl)
      (fun s m hm ↦ by
        apply Pointed.Hom.ext
        funext x
        exact congrArg (fun k : typeToPointed.obj X ⟶ s.pt ↦ k.toFun (some x)) hm)
  -- Step 3: Conclude by closure of finitely presentable objects under finite colimits.
  exact isCardinalPresentable_of_isColimit (Cofork.ofπ π hpq) hc Cardinal.aleph0.{u}
    (by rw [hasCardinalLT_aleph0_iff]; infer_instance)

private lemma finite_of_isFinitelyPresentable (X : Pointed.{u})
    [IsFinitelyPresentable.{u} X] : Finite X := by
  classical
  -- Step 1: Express `X` as the directed union of its finite pointed subsets.
  let I := { A : Finset X // X.point ∈ A }
  let _ : Nonempty I := ⟨⟨{X.point}, Finset.mem_singleton_self X.point⟩⟩
  let _ : IsDirectedOrder I :=
    ⟨fun A B ↦ ⟨⟨A.val ∪ B.val, Finset.mem_union_left B.val A.property⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
  let D : I ⥤ Pointed.{u} :=
    { obj := fun A ↦ Pointed.of (⟨X.point, A.property⟩ : A.val)
      map := fun {A B} h ↦ ⟨fun a ↦ ⟨a.val, leOfHom h a.property⟩, rfl⟩
      map_id := fun _ ↦ Pointed.Hom.ext rfl
      map_comp := fun _ _ ↦ Pointed.Hom.ext rfl }
  let c : Cocone D :=
    { pt := X
      ι :=
        { app := fun _ ↦ ⟨Subtype.val, rfl⟩
          naturality := fun _ _ _ ↦ by ext; rfl } }
  let ptCocone (x : X) : I := ⟨{X.point, x}, Finset.mem_insert_self X.point {x}⟩
  have hmemPt (x : X) : x ∈ (ptCocone x).val :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
  let hc : IsColimit c :=
    { desc := fun s ↦
        { toFun := fun x ↦ (s.ι.app (ptCocone x)).toFun ⟨x, hmemPt x⟩
          map_point := by
            let x₀ : D.obj (ptCocone X.point) := ⟨X.point, hmemPt X.point⟩
            change (s.ι.app (ptCocone X.point)).toFun x₀ = s.pt.point
            exact (s.ι.app (ptCocone X.point)).map_point }
      fac := fun s A ↦ by
        ext a
        let A₀ := ptCocone a.val
        let B : I := ⟨A.val ∪ A₀.val, Finset.mem_union_left A₀.val A.property⟩
        have hAB : A ≤ B := Finset.subset_union_left
        have hA₀B : A₀ ≤ B := Finset.subset_union_right
        have w₁ := congrArg (fun k : D.obj A ⟶ s.pt ↦ k.toFun a) (s.w (homOfLE hAB))
        have w₂ := congrArg (fun k : D.obj A₀ ⟶ s.pt ↦ k.toFun ⟨a.val, hmemPt a.val⟩)
          (s.w (homOfLE hA₀B))
        exact w₂.symm.trans w₁
      uniq := fun s m hm ↦ by
        ext x
        exact congrArg (fun k : D.obj (ptCocone x) ⟶ s.pt ↦ k.toFun ⟨x, hmemPt x⟩)
          (hm (ptCocone x)) }
  -- Step 2: Factor `𝟙 X` through a finite stage using finite presentability of `X`.
  obtain ⟨A, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 X)
  have hsurj : Function.Surjective (Subtype.val : A.val → X) := fun x ↦
    ⟨g.toFun x, congrArg (fun k : X ⟶ X ↦ k.toFun x) hg⟩
  exact Finite.of_surjective _ hsurj

/-- A pointed set `X : Pointed.{u}` is finitely presentable if and only if its underlying type is
finite. -/
@[simp, grind =]
theorem isFinitelyPresentable_iff_finite (X : Pointed.{u}) :
    IsFinitelyPresentable.{u} X ↔ Finite X :=
  ⟨fun h ↦ @finite_of_isFinitelyPresentable X h,
    fun h ↦ @isFinitelyPresentable_of_finite X h⟩

end Pointed

/-! ### Monoid actions (`Action (Type u) M`) -/

namespace CategoryTheory.Action

/-- The forgetful functor `Action.forget (Type u) M` preserves monomorphisms. -/
instance instPreservesMonomorphismsForgetType (M : Type v) [Monoid M] :
    (Action.forget (Type u) M).PreservesMonomorphisms where
  preserves f hf :=
    (CategoryTheory.mono_iff_injective _).mpr ((TauCeti.mono_action_iff_injective f).mp hf)

private def functorAsSmallEquivalence (M : Type u) [Monoid M] :
    Action (Type u) M ≌ (AsSmall.{u} (SingleObj M) ⥤ Type u) :=
  (Action.functorCategoryEquivalence (Type u) M).trans
    (AsSmall.equiv (C := SingleObj M)).congrLeft

/-- For any monoid `M : Type u`, the category `Action (Type u) M` of `M`-sets is locally finitely
presentable. -/
noncomputable instance instIsLocallyFinitelyPresentableType (M : Type u) [Monoid M] :
    IsLocallyFinitelyPresentable.{u} (Action (Type u) M) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : IsLocallyFinitelyPresentable.{u} (AsSmall.{u} (SingleObj M) ⥤ Type u) :=
    isLocallyFinitelyPresentable_functor_type (AsSmall.{u} (SingleObj M))
  exact (functorAsSmallEquivalence M).symm.isCardinalLocallyPresentable Cardinal.aleph0.{u}

@[instance_reducible]
private noncomputable def finCategoryAsSmallSingleObj (M : Type u) [Monoid M] [Finite M] :
    FinCategory (AsSmall.{u} (SingleObj M)) :=
  let _ : Subsingleton (AsSmall.{u} (SingleObj M)) :=
    ⟨fun x y ↦ ULift.ext (Subsingleton.elim
      ((AsSmall.down (C := SingleObj M)).obj x)
      ((AsSmall.down (C := SingleObj M)).obj y))⟩
  let _ : Finite (AsSmall.{u} (SingleObj M)) := Finite.of_subsingleton
  let _ : Fintype (AsSmall.{u} (SingleObj M)) := Fintype.ofFinite _
  let _ : ∀ x y : AsSmall.{u} (SingleObj M), Fintype (x ⟶ y) := fun x y ↦
    let e := (AsSmall.equiv (C := SingleObj M)).fullyFaithfulInverse.homEquiv (X := x) (Y := y)
    let _ : Finite (x ⟶ y) := Finite.of_equiv _ e.symm
    Fintype.ofFinite _
  {}

/-- When `M : Type u` is a finite monoid, an `M`-set `X : Action (Type u) M` is finitely
presentable if and only if its underlying type `X.V` is finite. -/
@[simp, grind =]
theorem isFinitelyPresentable_iff_finite {M : Type u} [Monoid M] [Finite M]
    (X : Action (Type u) M) :
    IsFinitelyPresentable.{u} X ↔ Finite X.V := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let _ : FinCategory (AsSmall.{u} (SingleObj M)) := finCategoryAsSmallSingleObj M
  let e := functorAsSmallEquivalence M
  rw [show IsFinitelyPresentable.{u} X ↔ IsFinitelyPresentable.{u} (e.functor.obj X) from
      (isCardinalPresentable_iff_of_isEquivalence X Cardinal.aleph0.{u} e.functor).symm,
    isFinitelyPresentable_functor_type_iff (e.functor.obj X)]
  let eqv : (Σ c : AsSmall.{u} (SingleObj M), (e.functor.obj X).obj c) ≃ X.V :=
    { toFun := fun p ↦ p.2
      invFun := fun x ↦ ⟨⟨SingleObj.star M⟩, x⟩
      left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Equiv.finite_iff eqv

end CategoryTheory.Action

/-! ### Modules over a ring (`ModuleCat.{u} R`) -/

namespace ModuleCat

/-- The regular module `ModuleCat.of R R` is a strong generator in `ModuleCat.{u} R`. -/
theorem isStrongGenerator_self (R : Type u) [Ring R] :
    (ObjectProperty.singleton (ModuleCat.of R R)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨ModuleCat.isSeparator_self R, fun X Y i _ hi ↦ ?_⟩
  have hsurj : Function.Surjective i := fun y ↦ by
    obtain ⟨f, hf⟩ := hi (ModuleCat.of R R) ((ObjectProperty.singleton_iff _ _).mpr rfl)
      ((ModuleCat.homRingEquiv R Y).symm y)
    refine ⟨f 1, ?_⟩
    calc
      i (f 1) = (f ≫ i) 1 := rfl
      _ = ((ModuleCat.homRingEquiv R Y).symm y) 1 := congrArg (fun k ↦ k 1) hf
      _ = y := by simp
  have hbij : Function.Bijective i := ⟨(ModuleCat.mono_iff_injective i).mp inferInstance, hsurj⟩
  have hiso : IsIso ((forget (ModuleCat.{u} R)).map i) :=
    (CategoryTheory.isIso_iff_bijective ((forget (ModuleCat.{u} R)).map i)).mpr hbij
  exact isIso_of_reflects_iso i (forget (ModuleCat.{u} R))

/-- For any ring `R : Type u`, the module category `ModuleCat.{u} R` is locally finitely
presentable. -/
noncomputable instance instIsLocallyFinitelyPresentable (R : Type u) [Ring R] :
    IsLocallyFinitelyPresentable.{u} (ModuleCat.{u} R) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} R)
    Cardinal.aleph0.{u}).mpr ?_
  refine ⟨ObjectProperty.singleton (ModuleCat.of R R), inferInstance,
    isStrongGenerator_self R, ?_⟩
  rw [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff]
  exact isFinitelyPresentable_self R

/-- Over any field `K : Type u`, a `K`-module `V : ModuleCat.{u} K` is finitely presentable if
and only if `V` is finite-dimensional (`Module.Finite K V`). -/
@[simp, grind =]
theorem isFinitelyPresentable_iff_finite {K : Type u} [Field K] (V : ModuleCat.{u} K) :
    IsFinitelyPresentable.{u} V ↔ Module.Finite K V := by
  rw [← IsLocallyNoetherianCat.isNoetherianObject_iff_isFinitelyPresentable.{u},
    ModuleCat.isNoetherianObject_iff, IsNoetherian.iff_fg]

end ModuleCat

/-! ### Semimodules over a semiring (`SemimoduleCat.{u} S`) -/

namespace SemimoduleCat

/-- Over any semiring `S`, a morphism `f : M ⟶ N` in `SemimoduleCat.{v} S` is a strong
epimorphism if and only if its underlying linear map is surjective. -/
@[simp, grind =]
theorem strongEpi_iff_surjective {S : Type u} [Semiring S] {M N : SemimoduleCat.{v} S}
    (f : M ⟶ N) : StrongEpi f ↔ Function.Surjective f.hom := by
  refine ⟨fun _ y ↦ ?_, fun hsurj ↦ ?_⟩
  · let I : Submodule S N := LinearMap.range f.hom
    let z : of S I ⟶ N := ofHom I.subtype
    have _ : Mono z := (mono_iff_injective z).mpr I.injective_subtype
    let u : M ⟶ of S I := ofHom f.hom.rangeRestrict
    have sq : CommSq u f z (𝟙 N) := ⟨hom_ext <| LinearMap.ext fun _ ↦ rfl⟩
    have hy : (sq.lift.hom y).val = y :=
      congrArg (fun k : N ⟶ N ↦ k.hom y) sq.fac_right
    obtain ⟨x, hx⟩ := (sq.lift.hom y).property
    exact ⟨x, hx.trans hy⟩
  · have _ : Epi f := epi_of_surjective f hsurj
    refine StrongEpi.mk' fun X Y z _ u v sq ↦ ?_
    have hinj : Function.Injective z.hom := (mono_iff_injective z).mp inferInstance
    choose g hg using hsurj
    let l₀ : N → X := fun y ↦ u.hom (g y)
    have hlz (y : N) : z.hom (l₀ y) = v.hom y := by
      calc
        z.hom (l₀ y) = (u ≫ z).hom (g y) := rfl
        _ = (f ≫ v).hom (g y) := congrArg (fun k : M ⟶ Y ↦ k.hom (g y)) sq.w
        _ = v.hom y := by change v.hom (f.hom (g y)) = v.hom y; rw [hg y]
    let l : N ⟶ X := ofHom
      { toFun := l₀
        map_add' := fun y₁ y₂ ↦ hinj <| by rw [map_add, hlz, hlz, hlz, map_add]
        map_smul' := fun s y ↦ hinj <| by rw [map_smul, hlz, hlz, map_smul]; rfl }
    have hfl : f ≫ l = u := by
      rw [← cancel_mono z, Category.assoc]
      have hlz_hom : l ≫ z = v := hom_ext <| LinearMap.ext hlz
      rw [hlz_hom, sq.w]
    exact CommSq.HasLift.mk' ⟨l, hfl, hom_ext <| LinearMap.ext hlz⟩

/-- The regular semimodule `SemimoduleCat.of S S` is a separator in `SemimoduleCat.{u} S`. -/
theorem isSeparator_self (S : Type u) [Semiring S] : IsSeparator (of S S) := by
  rw [isSeparator_def]
  intro M N f₁ f₂ h
  refine hom_ext <| LinearMap.ext fun m ↦ ?_
  have hm := congrArg (fun k : of S S ⟶ N ↦ k.hom 1)
    (h (ofHom (LinearMap.toSpanSingleton S M m)))
  simpa using hm

/-- The regular semimodule `SemimoduleCat.of S S` is a strong generator in
`SemimoduleCat.{u} S`. -/
theorem isStrongGenerator_self (S : Type u) [Semiring S] :
    (ObjectProperty.singleton (of S S)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨isSeparator_self S, fun M N i _ hi ↦ ?_⟩
  have hsurj : Function.Surjective i.hom := fun n ↦ by
    obtain ⟨f, hf⟩ := hi (of S S) ((ObjectProperty.singleton_iff _ _).mpr rfl)
      (ofHom (LinearMap.toSpanSingleton S N n))
    refine ⟨f.hom 1, ?_⟩
    simpa using congrArg (fun k : of S S ⟶ N ↦ k.hom 1) hf
  exact (isIso_iff_bijective i).mpr ⟨(mono_iff_injective i).mp inferInstance, hsurj⟩

/-- For any semiring `S : Type u`, the semimodule category `SemimoduleCat.{u} S` is locally
finitely presentable. -/
noncomputable instance instIsLocallyFinitelyPresentable (S : Type u) [Semiring S] :
    IsLocallyFinitelyPresentable.{u} (SemimoduleCat.{u} S) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (SemimoduleCat.{u} S)
    Cardinal.aleph0.{u}).mpr ?_
  refine ⟨ObjectProperty.singleton (of S S), inferInstance, isStrongGenerator_self S, ?_⟩
  rw [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff]
  exact isFinitelyPresentable_self (R := S)

/-- Over a finite semiring `S : Type u`, an `S`-semimodule `M : SemimoduleCat.{u} S` is
finitely presentable if and only if its underlying type is finite. -/
@[simp, grind =]
theorem isFinitelyPresentable_iff_finite {S : Type u} [Semiring S] [Finite S]
    (M : SemimoduleCat.{u} S) :
    IsFinitelyPresentable.{u} M ↔ Finite M := by
  classical
  refine ⟨fun hfp ↦ ?_, fun hfin ↦ ?_⟩
  · -- Step 1 (`→`): Surject from a finite free `S`-semimodule onto `M`.
    have hpres : Module.IsFinitelyPresented S M :=
      (isFinitelyPresented_iff_isFinitelyPresentable M).mpr hfp
    have hfg : Module.Finite S M := @Module.IsFinitelyPresented.instFinite S _ M _ _ hpres
    obtain ⟨s, hs⟩ := hfg
    let b := Pi.basisFun S s
    let π : (s → S) →ₗ[S] M := b.constr ℕ Subtype.val
    have hsurj : Function.Surjective π := fun m ↦ by
      have hle : Submodule.span S (s : Set M) ≤ LinearMap.range π :=
        Submodule.span_le.mpr fun x hx ↦ ⟨b ⟨x, hx⟩, by simp [π]⟩
      exact hle (hs ▸ Submodule.mem_top)
    exact Finite.of_surjective π hsurj
  · -- Step 2 (`←`): Present finite `M` by `|M|` generators and all kernel pairs.
    let _ : Fintype M := Fintype.ofFinite M
    let n := Fintype.card M
    let e : Fin n ≃ M := (Fintype.equivFin M).symm
    let b := Pi.basisFun S (Fin n)
    let π : (Fin n → S) →ₗ[S] M := b.constr ℕ e
    have hπ : Function.Surjective π := fun m ↦ ⟨b (e.symm m), by simp [π]⟩
    let Rel := { p : (Fin n → S) × (Fin n → S) // π p.1 = π p.2 }
    let _ : Fintype Rel := Fintype.ofFinite Rel
    let m := Fintype.card Rel
    let er : Fin m ≃ Rel := (Fintype.equivFin Rel).symm
    let u : Fin m → (Fin n → S) := fun j ↦ (er j).val.1
    let v : Fin m → (Fin n → S) := fun j ↦ (er j).val.2
    let c := ModuleCon.moduleConGen S fun x y ↦ ∃ j, x = u j ∧ y = v j
    have hc_iff (x y : Fin n → S) : c x y ↔ π x = π y := by
      refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
      · have hle : c ≤ ModuleCon.ker π.toDistribMulActionHom :=
          ModuleCon.moduleConGen_le.mpr fun _ _ ⟨j, hx, hy⟩ ↦ hx ▸ hy ▸ (er j).property
        exact hle hxy
      · let j := er.symm ⟨(x, y), hxy⟩
        exact ModuleCon.le_moduleConGen ⟨j, by simp [u, j], by simp [v, j]⟩
    let toM : c.Quotient →ₗ[S] M :=
      ModuleCon.moduleConGenLift _ π fun _ _ ⟨j, hx, hy⟩ ↦ hx ▸ hy ▸ (er j).property
    have hinj : Function.Injective toM := fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := c.mkLinearMap_surjective q₁
      obtain ⟨x₂, rfl⟩ := c.mkLinearMap_surjective q₂
      exact (c.mkLinearMap_eq_iff).mpr ((hc_iff x₁ x₂).mpr hq)
    have hsurj : Function.Surjective toM := fun m ↦ by
      obtain ⟨x, rfl⟩ := hπ m
      exact ⟨c.mkLinearMap x, rfl⟩
    have hfp : Module.IsFinitelyPresented S M :=
      ⟨⟨n, m, u, v, ⟨LinearEquiv.ofBijective toM ⟨hinj, hsurj⟩⟩⟩⟩
    exact (isFinitelyPresented_iff_isFinitelyPresentable M).mp hfp

end SemimoduleCat

/-! ### Concrete `[Nontrivial]` separation witnesses -/

section Witnesses

namespace Pointed

/-- `Pointed.{u}` is nontrivial, witnessed by `PUnit` and `Bool`. -/
instance instNontrivial : Nontrivial Pointed.{u} :=
  ⟨Pointed.of (ULift.up PUnit.unit : ULift.{u} PUnit),
    Pointed.of (ULift.up false : ULift.{u} Bool), fun h ↦ by
      have hty : ULift.{u} PUnit = ULift.{u} Bool := congrArg Pointed.X h
      let _ : Subsingleton (ULift.{u} Bool) := hty ▸ inferInstance
      exact Bool.false_ne_true (congrArg ULift.down (Subsingleton.elim
        (ULift.up false : ULift.{u} Bool) (ULift.up true : ULift.{u} Bool)))⟩

/-- Concrete `[Nontrivial]` separation witness in `Pointed.{u}`: `ULift Bool` is finitely
presentable whereas `ULift ℕ` is not. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not :
    ∃ (X Y : Pointed.{u}),
      Nontrivial X ∧ Nontrivial Y ∧
        IsFinitelyPresentable.{u} X ∧ ¬ IsFinitelyPresentable.{u} Y :=
  ⟨Pointed.of (ULift.up false : ULift.{u} Bool),
    Pointed.of (ULift.up (0 : ℕ) : ULift.{u} ℕ),
    inferInstance, inferInstance,
    (isFinitelyPresentable_iff_finite _).mpr inferInstance,
    fun h ↦ Infinite.not_finite ((isFinitelyPresentable_iff_finite _).mp h)⟩

end Pointed

namespace CategoryTheory.Action

/-- For any monoid `M`, `Action (Type u) M` is nontrivial, witnessed by trivial actions on
`ULift.{u} PUnit` and `ULift.{u} Bool`. -/
instance instNontrivialType (M : Type v) [Monoid M] : Nontrivial (Action (Type u) M) :=
  ⟨Action.trivial M (ULift.{u} PUnit), Action.trivial M (ULift.{u} Bool), fun h ↦ by
    have hty : ULift.{u} PUnit = ULift.{u} Bool := congrArg Action.V h
    let _ : Subsingleton (ULift.{u} Bool) := hty ▸ inferInstance
    exact Bool.false_ne_true (congrArg ULift.down (Subsingleton.elim
      (ULift.up false : ULift.{u} Bool) (ULift.up true : ULift.{u} Bool)))⟩

/-- For any finite monoid `M : Type u`, there exist `[Nontrivial]` `M`-sets separating finite
presentability from non-finite-presentability. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not_of_finite (M : Type u) [Monoid M]
    [Finite M] :
    ∃ (X Y : Action (Type u) M),
      Nontrivial X.V ∧ Nontrivial Y.V ∧
        IsFinitelyPresentable.{u} X ∧ ¬ IsFinitelyPresentable.{u} Y :=
  ⟨Action.trivial M (ULift.{u} Bool), Action.trivial M (ULift.{u} ℕ),
    inferInstanceAs (Nontrivial (ULift.{u} Bool)),
    inferInstanceAs (Nontrivial (ULift.{u} ℕ)),
    (isFinitelyPresentable_iff_finite _).mpr (inferInstanceAs (Finite (ULift.{u} Bool))),
    fun h ↦ Infinite.not_finite
      (show Finite (ULift.{u} ℕ) from (isFinitelyPresentable_iff_finite _).mp h)⟩

/-- Concrete `[Nontrivial]` separation witness in `Action (Type u) (ULift.{u} (ZMod 2))`. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not :
    Nontrivial (ULift.{u} (ZMod 2)) ∧
      ∃ (X Y : Action (Type u) (ULift.{u} (ZMod 2))),
        Nontrivial X.V ∧ Nontrivial Y.V ∧
          IsFinitelyPresentable.{u} X ∧ ¬ IsFinitelyPresentable.{u} Y :=
  ⟨⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg ULift.down h) (by decide)⟩⟩,
    exists_nontrivial_isFinitelyPresentable_and_not_of_finite (ULift.{u} (ZMod 2))⟩

end CategoryTheory.Action

namespace ModuleCat

/-- Over any nontrivial ring `R : Type u`, `ModuleCat.{u} R` is nontrivial, witnessed by
`PUnit` and `R`. -/
instance instNontrivialOfNontrivial (R : Type u) [Ring R] [Nontrivial R] :
    Nontrivial (ModuleCat.{u} R) :=
  ⟨ModuleCat.of R PUnit, ModuleCat.of R R, fun h ↦ by
    have hty : PUnit.{u + 1} = R := congrArg ModuleCat.carrier h
    let _ : Subsingleton R := hty ▸ inferInstance
    exact zero_ne_one (Subsingleton.elim (0 : R) 1)⟩

/-- Over any nontrivial ring `R : Type u`, the free module `ModuleCat.of R (ℕ →₀ R)` is not
finitely presentable. -/
theorem not_isFinitelyPresentable_finsupp_nat (R : Type u) [Ring R] [Nontrivial R] :
    ¬ IsFinitelyPresentable.{u} (ModuleCat.of R (ℕ →₀ R)) := by
  intro hfp
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hsemi : IsFinitelyPresentable.{u} (SemimoduleCat.of R (ℕ →₀ R)) :=
    (isCardinalPresentable_iff_of_isEquivalence (ModuleCat.of R (ℕ →₀ R))
      Cardinal.aleph0.{u} (ModuleCat.equivalenceSemimoduleCat (R := R)).functor).mpr hfp
  have hpres : Module.IsFinitelyPresented R (ℕ →₀ R) :=
    (SemimoduleCat.isFinitelyPresented_iff_isFinitelyPresentable
      (SemimoduleCat.of R (ℕ →₀ R))).mpr hsemi
  have hfin : Module.Finite R (ℕ →₀ R) :=
    @Module.IsFinitelyPresented.instFinite R _ (ℕ →₀ R) _ _ hpres
  exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := R) (ι := ℕ)) hfin

/-- For any nontrivial ring `R : Type u`, `ModuleCat.of R R` and `ModuleCat.of R (ℕ →₀ R)` are
`[Nontrivial]` modules separating finite presentability from non-finite-presentability. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not (R : Type u) [Ring R] [Nontrivial R] :
    ∃ (X Y : ModuleCat.{u} R),
      Nontrivial X ∧ Nontrivial Y ∧
        IsFinitelyPresentable.{u} X ∧ ¬ IsFinitelyPresentable.{u} Y :=
  ⟨ModuleCat.of R R, ModuleCat.of R (ℕ →₀ R),
    inferInstance, inferInstance,
    isFinitelyPresentable_self R,
    not_isFinitelyPresentable_finsupp_nat R⟩

/-- Concrete `[Nontrivial]` field witness in `ModuleCat.{u} (ULift.{u} ℚ)`. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not_rat :
    ∃ (X Y : ModuleCat.{u} (ULift.{u} ℚ)),
      Nontrivial X ∧ Nontrivial Y ∧
        IsFinitelyPresentable.{u} X ∧ ¬ IsFinitelyPresentable.{u} Y :=
  ⟨ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ),
    ModuleCat.of (ULift.{u} ℚ) (ℕ →₀ ULift.{u} ℚ),
    inferInstance, inferInstance,
    (isFinitelyPresentable_iff_finite _).mpr inferInstance,
    fun h ↦ Module.not_finite_of_infinite_basis
      (Finsupp.basisSingleOne (R := ULift.{u} ℚ) (ι := ℕ))
      ((isFinitelyPresentable_iff_finite _).mp h)⟩

end ModuleCat

namespace SemimoduleCat

/-- Over any nontrivial semiring `S : Type u`, `SemimoduleCat.{u} S` is nontrivial, witnessed by
`PUnit` and `S`. -/
instance instNontrivialOfNontrivial (S : Type u) [Semiring S] [Nontrivial S] :
    Nontrivial (SemimoduleCat.{u} S) :=
  ⟨of S PUnit, of S S, fun h ↦ by
    have hty : PUnit.{u + 1} = S := congrArg SemimoduleCat.carrier h
    let _ : Subsingleton S := hty ▸ inferInstance
    exact zero_ne_one (Subsingleton.elim (0 : S) 1)⟩

/-- Over any nontrivial semiring `S : Type u`, the free semimodule `SemimoduleCat.of S (ℕ →₀ S)` is
not finitely presentable. -/
theorem not_isFinitelyPresentable_finsupp_nat (S : Type u) [Semiring S] [Nontrivial S] :
    ¬ IsFinitelyPresentable.{u} (of S (ℕ →₀ S)) := by
  intro hfp
  have hpres : Module.IsFinitelyPresented S (ℕ →₀ S) :=
    (isFinitelyPresented_iff_isFinitelyPresentable (of S (ℕ →₀ S))).mpr hfp
  have hfin : Module.Finite S (ℕ →₀ S) :=
    @Module.IsFinitelyPresented.instFinite S _ (ℕ →₀ S) _ _ hpres
  exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := S) (ι := ℕ)) hfin

/-- For any nontrivial semiring `S : Type u`, `SemimoduleCat.of S S` and
`SemimoduleCat.of S (ℕ →₀ S)` are `[Nontrivial]` semimodules separating finite presentability from
non-finite-presentability. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not (S : Type u) [Semiring S] [Nontrivial S] :
    ∃ (X Y : SemimoduleCat.{u} S),
      Nontrivial X ∧ Nontrivial Y ∧
        IsFinitelyPresentable.{u} X ∧ ¬ IsFinitelyPresentable.{u} Y :=
  ⟨of S S, of S (ℕ →₀ S),
    inferInstance, inferInstance,
    isFinitelyPresentable_self (R := S),
    not_isFinitelyPresentable_finsupp_nat S⟩

/-- Concrete `[Nontrivial]` non-ring finite semiring witness in
`SemimoduleCat.{u} (ULift.{u} BoolSemifield)`. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not_boolSemifield :
    Nontrivial (ULift.{u} BoolSemifield) ∧
      ∃ (X Y : SemimoduleCat.{u} (ULift.{u} BoolSemifield)),
        Nontrivial X ∧ Nontrivial Y ∧
          IsFinitelyPresentable.{u} X ∧ ¬ IsFinitelyPresentable.{u} Y :=
  ⟨inferInstance,
    of (ULift.{u} BoolSemifield) (ULift.{u} BoolSemifield),
    of (ULift.{u} BoolSemifield) (ℕ →₀ ULift.{u} BoolSemifield),
    inferInstance, inferInstance,
    (isFinitelyPresentable_iff_finite _).mpr inferInstance,
    not_isFinitelyPresentable_finsupp_nat (ULift.{u} BoolSemifield)⟩

end SemimoduleCat

end Witnesses
