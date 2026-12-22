/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.TypeEndomorphism

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Quotient Monads on `Type u`, Image Factorization, Street's Reconstruction, and Algebra Products

Develops quotient monad morphisms on `Type u` (`CategoryTheory.Monad.IsQuotientMonadHom`),
unique epi–mono image factorization (`CategoryTheory.Monad.imageMonad`) and the algebraic
theory monad (`CategoryTheory.Monad.algebraTheoryMonad`) of an Eilenberg–Moore algebra,
Street's reconstruction of monad morphisms from functors between Eilenberg–Moore categories over the
forgetful functor (generalizing to arbitrary categories `C`), full faithfulness and isomorphism
detection for quotient-induced algebra functors, explicit categorical products
(`CategoryTheory.Monad.piAlgebra`) and powers
(`CategoryTheory.Monad.powerAlgebra`) in `T.Algebra`, and closure of quotient algebra
subcategories under subalgebras and arbitrary products. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `CategoryTheory.Monad.IsQuotientMonadHom`: predicate for monad morphisms on `Type u`
  whose components are all surjective.
- `CategoryTheory.Monad.toTerminalTypeMonad`: canonical morphism from any monad on
  `Type u` to `terminalTypeMonad`.
- `CategoryTheory.Monad.imageMonad`,
  `CategoryTheory.Monad.imageMonadFactor`,
  `CategoryTheory.Monad.imageMonadIncl`,
  `CategoryTheory.Monad.imageMonadIsoOfFactorization`: image monad on `Type u`, its
  quotient–injective factorization, and uniqueness up to unique isomorphism.
- `CategoryTheory.Monad.algebraTheoryMonad`,
  `CategoryTheory.Monad.toAlgebraTheoryMonad`,
  `CategoryTheory.Monad.algebraTheoryMonadIncl`,
  `CategoryTheory.Monad.algebraOfAlgebraTheoryMonad`: algebraic theory monad of an
  Eilenberg–Moore `T`-algebra.
- `CategoryTheory.Monad.monadHomOfAlgebraFunctorOverForget`,
  `CategoryTheory.Monad.algebraFunctorOfMonadHomOverForgetIso`: Street's reconstruction of
  a monad morphism from a functor between Eilenberg–Moore categories over `C`.
- `CategoryTheory.Monad.piAlgebra`,
  `CategoryTheory.Monad.piAlgebraProj`,
  `CategoryTheory.Monad.piAlgebraLift`,
  `CategoryTheory.Monad.piAlgebraFan`,
  `CategoryTheory.Monad.isLimitPiAlgebraFan`,
  `CategoryTheory.Monad.powerAlgebra`: explicit Cartesian products and powers in
  `T.Algebra` for monads on `Type u`.

## Main results

- `CategoryTheory.Monad.isQuotientMonadHom_iff_epi_toNatTrans`,
  `CategoryTheory.Monad.IsQuotientMonadHom.epi`,
  `CategoryTheory.Monad.isIso_of_isQuotientMonadHom_of_injective`,
  `CategoryTheory.Monad.isQuotientMonadHom_toTerminalTypeMonad_iff`,
  `CategoryTheory.Monad.not_isIso_toTerminalTypeMonad_of_isNontrivialMonad`:
  characterization, cancellation, and terminal-map criterion for quotient monad morphisms.
- `CategoryTheory.Monad.isQuotientMonadHom_imageMonadFactor`,
  `CategoryTheory.Monad.imageMonadIncl_injective`,
  `CategoryTheory.Monad.imageMonadFactor_comp_incl`,
  `CategoryTheory.Monad.eq_imageMonadIsoOfFactorization_hom`,
  `CategoryTheory.Monad.toAlgebraTheoryMonad_app_eq_iff`,
  `CategoryTheory.Monad.algebraFunctorOfMonadHom_toAlgebraTheoryMonad`:
  epi–mono factorization in `Monad (Type u)` and identification of the theory of a `T`-algebra.
- `CategoryTheory.Monad.instFaithfulAlgebraFunctorOfMonadHom`,
  `CategoryTheory.Monad.monadHomOfAlgebraFunctorOverForget_algebraFunctorOfMonadHom`,
  `CategoryTheory.Monad.isIso_of_isEquivalence_algebraFunctorOfMonadHom`,
  `CategoryTheory.Monad.full_algebraFunctorOfMonadHom_of_isQuotient`,
  `CategoryTheory.Monad.algebraFunctorOfMonadHom_obj_injective_of_isQuotient`,
  `CategoryTheory.Monad.isIso_of_forall_mem_essImage_of_isQuotient`,
  `CategoryTheory.Monad.isIso_of_forall_exists_eq_of_isQuotient`:
  Street's reconstruction theorem and quotient algebra-functor detection.
- `CategoryTheory.Monad.exists_algebraFunctorOfMonadHom_eq_of_injective`,
  `CategoryTheory.Monad.algebraFunctorOfMonadHom_piAlgebra`,
  `CategoryTheory.Monad.exists_algebraFunctorOfMonadHom_eq_of_injective_pi`,
  `CategoryTheory.Monad.exists_algebraFunctorOfMonadHom_eq_of_injective_power`:
  Birkhoff-type closure of quotient algebra subcategories under subalgebras and products.
- `CategoryTheory.Monad.not_isQuotientMonadHom_toTerminalTypeMonad_id`,
  `CategoryTheory.Monad.isQuotientMonadHom_toTerminalTypeMonad_endomorphismBool`,
  `CategoryTheory.Monad.not_isIso_toTerminalTypeMonad_endomorphismBool`,
  `CategoryTheory.Monad.isQuotientMonadHom_imageMonadFactor_toTerminalTypeMonad_id`,
  `CategoryTheory.Monad.not_isIso_imageMonadFactor_toTerminalTypeMonad_id`,
  `CategoryTheory.Monad.isIso_toTerminalTypeMonad_terminalTypeMonad`:
  proper-quotient and empty-set separation witnesses.

## References

* R. Street, *The formal theory of monads* (1972), Journal of Pure and Applied Algebra 2(2),
  149--168, Theorem 6.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*][borceux-vol2]
  (1994), Encyclopedia of Mathematics 51, Chapter 4.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Chapter VI, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Chapter 5,
  Sections 5.2 and 5.6, ISBN 048680903X.
* Lingyuan Ye, *Syntax and Consequence Relations -- A Categorical Perspective*, arXiv:2109.04291
  (2021) (source licensed under CC BY 4.0).

## Tags

monad, quotient monad, image factorization, Eilenberg-Moore category, Street reconstruction,
Birkhoff closure, algebraic theory
-/

public section

namespace CategoryTheory.Monad

universe u v₁ u₁

section QuotientMonadHom

/-- A morphism `π : T ⟶ S` in `Monad (Type u)` is a *quotient monad morphism* if every component
`π.app X : T.obj X ⟶ S.obj X` is surjective. -/
@[expose] def IsQuotientMonadHom {T S : Monad (Type u)} (π : T ⟶ S) : Prop :=
  ∀ X : Type u, Function.Surjective (π.app X)

/-- Definitional unfolding of `IsQuotientMonadHom`. -/
lemma isQuotientMonadHom_def {T S : Monad (Type u)} (π : T ⟶ S) :
    IsQuotientMonadHom π = ∀ X : Type u, Function.Surjective (π.app X) := rfl

/-- A monad morphism `π : T ⟶ S` on `Type u` is a quotient monad morphism if and only if its
underlying natural transformation `π.toNatTrans` is an epimorphism. -/
theorem isQuotientMonadHom_iff_epi_toNatTrans {T S : Monad (Type u)} (π : T ⟶ S) :
    IsQuotientMonadHom π ↔ Epi (C := Type u ⥤ Type u) π.toNatTrans := by
  rw [IsQuotientMonadHom, NatTrans.epi_iff_epi_app]
  exact forall_congr' fun X ↦ (epi_iff_surjective (π.app X)).symm

/-- The identity morphism on any monad on `Type u` is a quotient monad morphism. -/
@[simp] theorem isQuotientMonadHom_id (T : Monad (Type u)) : IsQuotientMonadHom (𝟙 T) :=
  fun _ s ↦ ⟨s, rfl⟩

/-- Quotient monad morphisms on `Type u` are closed under composition. -/
theorem IsQuotientMonadHom.comp {T S R : Monad (Type u)} {π : T ⟶ S} {ρ : S ⟶ R}
    (hπ : IsQuotientMonadHom π) (hρ : IsQuotientMonadHom ρ) : IsQuotientMonadHom (π ≫ ρ) :=
  fun X r ↦ by
    obtain ⟨s, hs⟩ := hρ X r
    obtain ⟨t, ht⟩ := hπ X s
    exact ⟨t, (congrArg (ρ.app X) ht).trans hs⟩

/-- Every isomorphism in `Monad (Type u)` is a quotient monad morphism. -/
theorem isQuotientMonadHom_of_isIso {T S : Monad (Type u)} (π : T ⟶ S) [IsIso π] :
    IsQuotientMonadHom π := by
  intro X s
  refine ⟨(inv π).app X s, ?_⟩
  exact types_congr_hom (congrArg (fun φ : S ⟶ S ↦ φ.app X) (IsIso.inv_hom_id π)) s

/-- Every quotient monad morphism `π : T ⟶ S` on `Type u` is an epimorphism in `Monad (Type u)`. -/
theorem IsQuotientMonadHom.epi {T S : Monad (Type u)} {π : T ⟶ S} (hπ : IsQuotientMonadHom π) :
    Epi π :=
  ⟨fun {R} g₁ g₂ hg ↦ by
    ext X s
    obtain ⟨t, rfl⟩ := hπ X s
    exact types_congr_hom (congrArg (fun φ : T ⟶ R ↦ φ.app X) hg) t⟩

/-- A componentwise bijective monad morphism on `Type u` (i.e., a quotient monad morphism whose
components are injective) is an isomorphism in `Monad (Type u)`. -/
theorem isIso_of_isQuotientMonadHom_of_injective {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π) (hinj : ∀ X : Type u, Function.Injective (π.app X)) :
    IsIso π := by
  have : ∀ X : Type u, IsIso (π.app X) := fun X ↦
    (isIso_iff_bijective (π.app X)).mpr ⟨hinj X, hπ X⟩
  let e : (T : Type u ⥤ Type u) ≅ S :=
    NatIso.ofComponents (fun X ↦ asIso (π.app X)) (fun f ↦ π.toNatTrans.naturality f)
  exact (MonadIso.mk e π.app_η π.app_μ).isIso_hom

/-- The canonical monad morphism from any monad `T : Monad (Type u)` to `terminalTypeMonad`. -/
@[expose] def toTerminalTypeMonad (T : Monad (Type u)) : T ⟶ terminalTypeMonad.{u} where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl
  app_η _ := rfl
  app_μ _ := rfl

/-- Componentwise evaluation of `toTerminalTypeMonad T` at `X` and `t : T.obj X`. -/
@[simp, grind =] lemma toTerminalTypeMonad_app_apply (T : Monad (Type u)) (X : Type u)
    (t : T.obj X) : (dsimp% (toTerminalTypeMonad T).app X t) = PUnit.unit := rfl

/-- On any nonempty type `X : Type u`, `(toTerminalTypeMonad T).app X` is surjective. -/
theorem toTerminalTypeMonad_app_surjective_of_nonempty (T : Monad (Type u)) (X : Type u)
    [Nonempty X] : Function.Surjective ((toTerminalTypeMonad T).app X) := by
  intro _
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨T.η.app X x, rfl⟩

/-- `toTerminalTypeMonad T` is a quotient monad morphism if and only if `T.obj PEmpty.{u + 1}` is
nonempty. -/
theorem isQuotientMonadHom_toTerminalTypeMonad_iff (T : Monad (Type u)) :
    IsQuotientMonadHom (toTerminalTypeMonad T) ↔ Nonempty (T.obj PEmpty.{u + 1}) := by
  constructor
  · intro h
    obtain ⟨t, _⟩ := h PEmpty.{u + 1} PUnit.unit
    exact ⟨t⟩
  · rintro ⟨t₀⟩ X _
    exact ⟨T.map (↾PEmpty.elim) t₀, rfl⟩

/-- Whenever `T.obj PEmpty.{u + 1}` is nonempty, `toTerminalTypeMonad T` is a quotient monad
morphism. -/
theorem isQuotientMonadHom_toTerminalTypeMonad (T : Monad (Type u))
    [Nonempty (T.obj PEmpty.{u + 1})] : IsQuotientMonadHom (toTerminalTypeMonad T) :=
  (isQuotientMonadHom_toTerminalTypeMonad_iff T).mpr inferInstance

/-- Whenever `T : Monad (Type u)` is nontrivial, `toTerminalTypeMonad T` is not an isomorphism. -/
theorem not_isIso_toTerminalTypeMonad_of_isNontrivialMonad {T : Monad (Type u)}
    (hT : IsNontrivialMonad T) : ¬ IsIso (toTerminalTypeMonad T) := by
  intro hIso
  have hTriv : IsTrivialMonad T := by
    refine (isTrivialMonad_iff_forall_subsingleton T).mpr fun X ↦ ⟨fun t₁ t₂ ↦ ?_⟩
    have h1 := types_congr_hom
      (congrArg (fun φ : T ⟶ T ↦ φ.app X) (IsIso.hom_inv_id (toTerminalTypeMonad T))) t₁
    have h2 := types_congr_hom
      (congrArg (fun φ : T ⟶ T ↦ φ.app X) (IsIso.hom_inv_id (toTerminalTypeMonad T))) t₂
    exact h1.symm.trans h2
  exact (not_isTrivialMonad_iff_isNontrivialMonad T).mpr hT hTriv

end QuotientMonadHom

section ImageFactorizationAndTheoryMonad

private lemma imageMonad_mu_mem_aux {T S : Monad (Type u)} (φ : T ⟶ S) (X : Type u)
    (s : ↥(Set.range (φ.app ↥(Set.range (φ.app X))))) :
    S.μ.app X (S.map (↾Subtype.val : ↥(Set.range (φ.app X)) ⟶ S.obj X) s.val) ∈
      Set.range (φ.app X) := by
  rcases s with ⟨s, t, ht⟩
  let i : ↥(Set.range (φ.app X)) ⟶ S.obj X := ↾Subtype.val
  let σ : ↥(Set.range (φ.app X)) ⟶ T.obj X := ↾fun y ↦ y.property.choose
  have hσ : σ ≫ φ.app X = i := by
    ext y
    exact y.property.choose_spec
  refine ⟨T.μ.app X (T.map σ t), ?_⟩
  have hμ := types_congr_hom (φ.app_μ X) (T.map σ t)
  have hcomp := types_congr_hom (T.toFunctor.map_comp σ (φ.app X)) t
  have hnat := types_congr_hom (φ.toNatTrans.naturality i) t
  calc
    φ.app X (T.μ.app X (T.map σ t))
        = S.μ.app X (φ.app (S.obj X) (T.map (φ.app X) (T.map σ t))) := hμ
    _ = S.μ.app X (φ.app (S.obj X) (T.map (σ ≫ φ.app X) t)) :=
        congrArg (fun z ↦ S.μ.app X (φ.app (S.obj X) z)) hcomp.symm
    _ = S.μ.app X (φ.app (S.obj X) (T.map i t)) := by rw [hσ]
    _ = S.μ.app X (S.map i (φ.app ↥(Set.range (φ.app X)) t)) :=
        congrArg (S.μ.app X) hnat
    _ = S.μ.app X (S.map i s) := congrArg (fun z ↦ S.μ.app X (S.map i z)) ht

/-- The image monad of a monad morphism `φ : T ⟶ S` in `Monad (Type u)`, acting on objects by
`X ↦ ↥(Set.range (φ.app X))` with induced functoriality, unit, and multiplication from `S`. -/
@[expose] def imageMonad {T S : Monad (Type u)} (φ : T ⟶ S) : Monad (Type u) where
  toFunctor :=
    { obj X := ↥(Set.range (φ.app X))
      map {X Y} f := ↾fun s ↦
        ⟨S.map f s.val, by
          rcases s with ⟨_, t, rfl⟩
          exact ⟨T.map f t, types_congr_hom (φ.toNatTrans.naturality f) t⟩⟩
      map_id X := by
        ext s
        exact types_congr_hom (S.toFunctor.map_id X) s.val
      map_comp f g := by
        ext s
        exact types_congr_hom (S.toFunctor.map_comp f g) s.val }
  η :=
    { app X := ↾fun x ↦ ⟨S.η.app X x, T.η.app X x, types_congr_hom (φ.app_η X) x⟩
      naturality _ _ f := by
        ext x
        exact types_congr_hom (S.η.naturality f) x }
  μ :=
    { app X := ↾fun s ↦
        ⟨S.μ.app X (S.map (↾Subtype.val : ↥(Set.range (φ.app X)) ⟶ S.obj X) s.val), by
          exact imageMonad_mu_mem_aux φ X s⟩
      naturality X Y f := by
        ext s
        let iX : ↥(Set.range (φ.app X)) ⟶ S.obj X := ↾Subtype.val
        let iY : ↥(Set.range (φ.app Y)) ⟶ S.obj Y := ↾Subtype.val
        let m : ↥(Set.range (φ.app X)) ⟶ ↥(Set.range (φ.app Y)) :=
          ↾fun y ↦ ⟨S.map f y.val, by
            rcases y with ⟨_, t, rfl⟩
            exact ⟨T.map f t, types_congr_hom (φ.toNatTrans.naturality f) t⟩⟩
        have hsq : m ≫ iY = iX ≫ S.map f := rfl
        have h1 := types_congr_hom (S.toFunctor.map_comp m iY) s.val
        have h2 := types_congr_hom (S.toFunctor.map_comp iX (S.map f)) s.val
        have h3 := types_congr_hom (S.μ.naturality f) (S.map iX s.val)
        change S.μ.app Y (S.map iY (S.map m s.val)) = S.map f (S.μ.app X (S.map iX s.val))
        calc
          S.μ.app Y (S.map iY (S.map m s.val))
              = S.μ.app Y (S.map (m ≫ iY) s.val) := congrArg (S.μ.app Y) h1.symm
          _ = S.μ.app Y (S.map (iX ≫ S.map f) s.val) := by rw [hsq]
          _ = S.μ.app Y (S.map (S.map f) (S.map iX s.val)) := congrArg (S.μ.app Y) h2
          _ = S.map f (S.μ.app X (S.map iX s.val)) := h3 }
  assoc X := by
    ext w
    let i₁ : ↥(Set.range (φ.app X)) ⟶ S.obj X := ↾Subtype.val
    let i₂ : ↥(Set.range (φ.app ↥(Set.range (φ.app X)))) ⟶ S.obj ↥(Set.range (φ.app X)) :=
      ↾Subtype.val
    let μX : ↥(Set.range (φ.app ↥(Set.range (φ.app X)))) ⟶ ↥(Set.range (φ.app X)) :=
      ↾fun s ↦ ⟨S.μ.app X (S.map i₁ s.val), imageMonad_mu_mem_aux φ X s⟩
    -- Step 1: relate `μX ≫ i₁` to `S.μ.app X` via `i₂` and `S.map i₁`.
    have hμi : μX ≫ i₁ = i₂ ≫ S.map i₁ ≫ S.μ.app X := rfl
    have h1 := types_congr_hom (S.toFunctor.map_comp μX i₁) w.val
    have h2 := types_congr_hom (S.toFunctor.map_comp i₂ (S.map i₁ ≫ S.μ.app X)) w.val
    have h3 := types_congr_hom (S.toFunctor.map_comp (S.map i₁) (S.μ.app X)) (S.map i₂ w.val)
    have h4 := types_congr_hom (S.assoc X) (S.map (S.map i₁) (S.map i₂ w.val))
    have h5 := types_congr_hom (S.μ.naturality i₁) (S.map i₂ w.val)
    -- Step 2: deduce associativity on the subtype from `S.assoc X` and naturality of `S.μ`.
    change S.μ.app X (S.map i₁ (S.map μX w.val)) =
      S.μ.app X (S.map i₁ (S.μ.app ↥(Set.range (φ.app X)) (S.map i₂ w.val)))
    calc
      S.μ.app X (S.map i₁ (S.map μX w.val))
          = S.μ.app X (S.map (μX ≫ i₁) w.val) := congrArg (S.μ.app X) h1.symm
      _ = S.μ.app X (S.map (i₂ ≫ S.map i₁ ≫ S.μ.app X) w.val) := by rw [hμi]
      _ = S.μ.app X (S.map (S.map i₁ ≫ S.μ.app X) (S.map i₂ w.val)) := congrArg (S.μ.app X) h2
      _ = S.μ.app X (S.map (S.μ.app X) (S.map (S.map i₁) (S.map i₂ w.val))) :=
          congrArg (S.μ.app X) h3
      _ = S.μ.app X (S.μ.app (S.obj X) (S.map (S.map i₁) (S.map i₂ w.val))) := h4
      _ = S.μ.app X (S.map i₁ (S.μ.app ↥(Set.range (φ.app X)) (S.map i₂ w.val))) :=
          congrArg (S.μ.app X) h5
  left_unit X := by
    ext s
    let i : ↥(Set.range (φ.app X)) ⟶ S.obj X := ↾Subtype.val
    have hnat := types_congr_hom (S.η.naturality i) s
    have hlu := types_congr_hom (S.left_unit X) s.val
    change S.μ.app X (S.map i (S.η.app ↥(Set.range (φ.app X)) s)) = s.val
    exact (congrArg (S.μ.app X) hnat.symm).trans hlu
  right_unit X := by
    ext s
    let i : ↥(Set.range (φ.app X)) ⟶ S.obj X := ↾Subtype.val
    let ηX : X ⟶ ↥(Set.range (φ.app X)) :=
      ↾fun x ↦ ⟨S.η.app X x, T.η.app X x, types_congr_hom (φ.app_η X) x⟩
    have hηi : ηX ≫ i = S.η.app X := rfl
    have hcomp := types_congr_hom (S.toFunctor.map_comp ηX i) s.val
    have hru := types_congr_hom (S.right_unit X) s.val
    change S.μ.app X (S.map i (S.map ηX s.val)) = s.val
    calc
      S.μ.app X (S.map i (S.map ηX s.val))
          = S.μ.app X (S.map (ηX ≫ i) s.val) := congrArg (S.μ.app X) hcomp.symm
      _ = S.μ.app X (S.map (S.η.app X) s.val) := by rw [hηi]
      _ = s.val := hru

/-- Object action of `imageMonad φ` at `X`. -/
@[simp, grind =] lemma imageMonad_obj {T S : Monad (Type u)} (φ : T ⟶ S) (X : Type u) :
    (imageMonad φ).obj X = ↥(Set.range (φ.app X)) := rfl

/-- Underlying value of `(imageMonad φ).map f s`. -/
@[simp, grind =] lemma imageMonad_map_apply_val {T S : Monad (Type u)} (φ : T ⟶ S)
    {X Y : Type u} (f : X ⟶ Y) (s : ↥(Set.range (φ.app X))) :
    (dsimp% (imageMonad φ).map f s).val = S.map f s.val := rfl

/-- Underlying value of `(imageMonad φ).η.app X x`. -/
@[simp, grind =] lemma imageMonad_η_app_apply_val {T S : Monad (Type u)} (φ : T ⟶ S)
    (X : Type u) (x : X) : (dsimp% (imageMonad φ).η.app X x).val = S.η.app X x := rfl

/-- Underlying value of `(imageMonad φ).μ.app X s`. -/
@[simp, grind =] lemma imageMonad_μ_app_apply_val {T S : Monad (Type u)} (φ : T ⟶ S)
    (X : Type u) (s : ↥(Set.range (φ.app ↥(Set.range (φ.app X))))) :
    (dsimp% (imageMonad φ).μ.app X s).val =
      S.μ.app X (S.map (↾Subtype.val : ↥(Set.range (φ.app X)) ⟶ S.obj X) s.val) := rfl

/-- The quotient factor `T ⟶ imageMonad φ` of a monad morphism `φ : T ⟶ S` on `Type u`. -/
@[expose] def imageMonadFactor {T S : Monad (Type u)} (φ : T ⟶ S) : T ⟶ imageMonad φ where
  app X := ↾fun t ↦ ⟨φ.app X t, t, rfl⟩
  naturality _ _ f := by
    ext t
    apply Subtype.ext
    exact types_congr_hom (φ.toNatTrans.naturality f) t
  app_η X := by
    ext x
    apply Subtype.ext
    exact types_congr_hom (φ.app_η X) x
  app_μ X := by
    ext t
    apply Subtype.ext
    let i : ↥(Set.range (φ.app X)) ⟶ S.obj X := ↾Subtype.val
    let q : T.obj X ⟶ ↥(Set.range (φ.app X)) := ↾fun y ↦ ⟨φ.app X y, y, rfl⟩
    have hqi : q ≫ i = φ.app X := rfl
    have hnat := types_congr_hom (φ.toNatTrans.naturality i) (T.map q t)
    have hcomp := types_congr_hom (T.toFunctor.map_comp q i) t
    have hμ := types_congr_hom (φ.app_μ X) t
    change φ.app X (T.μ.app X t) =
      S.μ.app X (S.map i (φ.app ↥(Set.range (φ.app X)) (T.map q t)))
    calc
      φ.app X (T.μ.app X t)
          = S.μ.app X (φ.app (S.obj X) (T.map (φ.app X) t)) := hμ
      _ = S.μ.app X (φ.app (S.obj X) (T.map (q ≫ i) t)) := by rw [hqi]
      _ = S.μ.app X (φ.app (S.obj X) (T.map i (T.map q t))) :=
          congrArg (fun z ↦ S.μ.app X (φ.app (S.obj X) z)) hcomp
      _ = S.μ.app X (S.map i (φ.app ↥(Set.range (φ.app X)) (T.map q t))) :=
          congrArg (S.μ.app X) hnat

/-- Underlying value of `(imageMonadFactor φ).app X t`. -/
@[simp, grind =] lemma imageMonadFactor_app_apply_val {T S : Monad (Type u)} (φ : T ⟶ S)
    (X : Type u) (t : T.obj X) : (dsimp% (imageMonadFactor φ).app X t).val = φ.app X t := rfl

/-- `imageMonadFactor φ : T ⟶ imageMonad φ` is a quotient monad morphism. -/
theorem isQuotientMonadHom_imageMonadFactor {T S : Monad (Type u)} (φ : T ⟶ S) :
    IsQuotientMonadHom (imageMonadFactor φ) :=
  fun _ ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩

/-- The monic inclusion `imageMonad φ ⟶ S` of a monad morphism `φ : T ⟶ S` on `Type u`. -/
@[expose] def imageMonadIncl {T S : Monad (Type u)} (φ : T ⟶ S) : imageMonad φ ⟶ S where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl
  app_η _ := rfl
  app_μ _ := rfl

/-- Componentwise evaluation of `imageMonadIncl φ` at `X` and `s : ↥(Set.range (φ.app X))`. -/
@[simp, grind =] lemma imageMonadIncl_app_apply {T S : Monad (Type u)} (φ : T ⟶ S)
    (X : Type u) (s : ↥(Set.range (φ.app X))) :
    (dsimp% (imageMonadIncl φ).app X s) = s.val := rfl

/-- Every component `(imageMonadIncl φ).app X` is injective. -/
theorem imageMonadIncl_injective {T S : Monad (Type u)} (φ : T ⟶ S) (X : Type u) :
    Function.Injective ((imageMonadIncl φ).app X) :=
  fun _ _ h ↦ Subtype.ext h

/-- The image factorization `imageMonadFactor φ ≫ imageMonadIncl φ = φ`. -/
@[reassoc (attr := simp), grind =]
theorem imageMonadFactor_comp_incl {T S : Monad (Type u)} (φ : T ⟶ S) :
    imageMonadFactor φ ≫ imageMonadIncl φ = φ := by
  ext X t
  rfl

/-- **Uniqueness of epi–mono factorization in `Monad (Type u)`**: any factorization `π ≫ ι = φ`
with `π` a quotient monad morphism and `ι` componentwise injective induces a canonical monad
isomorphism `R ≅ imageMonad φ`. -/
@[expose] noncomputable def imageMonadIsoOfFactorization {T S R : Monad (Type u)} {φ : T ⟶ S}
    (π : T ⟶ R) (ι : R ⟶ S) (hπ : IsQuotientMonadHom π)
    (hι : ∀ X : Type u, Function.Injective (ι.app X)) (hfac : π ≫ ι = φ) :
    R ≅ imageMonad φ :=
  let f : R ⟶ imageMonad φ :=
    { app X := ↾fun r ↦
        ⟨ι.app X r, by
          obtain ⟨t, rfl⟩ := hπ X r
          exact ⟨t, (types_congr_hom (congrArg (fun ψ : T ⟶ S ↦ ψ.app X) hfac) t).symm⟩⟩
      naturality _ _ g := by
        ext r
        apply Subtype.ext
        exact types_congr_hom (ι.toNatTrans.naturality g) r
      app_η X := by
        ext x
        apply Subtype.ext
        exact types_congr_hom (ι.app_η X) x
      app_μ X := by
        ext r
        apply Subtype.ext
        let i : ↥(Set.range (φ.app X)) ⟶ S.obj X := ↾Subtype.val
        let fX : R.obj X ⟶ ↥(Set.range (φ.app X)) :=
          ↾fun y ↦ ⟨ι.app X y, by
            obtain ⟨t, rfl⟩ := hπ X y
            exact ⟨t, (types_congr_hom (congrArg (fun ψ : T ⟶ S ↦ ψ.app X) hfac) t).symm⟩⟩
        have hfi : fX ≫ i = ι.app X := rfl
        have hnat := types_congr_hom (ι.toNatTrans.naturality i) (R.map fX r)
        have hcomp := types_congr_hom (R.toFunctor.map_comp fX i) r
        have hμ := types_congr_hom (ι.app_μ X) r
        change ι.app X (R.μ.app X r) =
          S.μ.app X (S.map i (ι.app ↥(Set.range (φ.app X)) (R.map fX r)))
        calc
          ι.app X (R.μ.app X r)
              = S.μ.app X (ι.app (S.obj X) (R.map (ι.app X) r)) := hμ
          _ = S.μ.app X (ι.app (S.obj X) (R.map (fX ≫ i) r)) := by rw [hfi]
          _ = S.μ.app X (ι.app (S.obj X) (R.map i (R.map fX r))) :=
              congrArg (fun z ↦ S.μ.app X (ι.app (S.obj X) z)) hcomp
          _ = S.μ.app X (S.map i (ι.app ↥(Set.range (φ.app X)) (R.map fX r))) :=
              congrArg (S.μ.app X) hnat }
  have hf_surj : IsQuotientMonadHom f := fun X ⟨_, t, ht⟩ ↦
    ⟨π.app X t,
      Subtype.ext ((types_congr_hom (congrArg (fun ψ : T ⟶ S ↦ ψ.app X) hfac) t).trans ht)⟩
  have hf_inj : ∀ X : Type u, Function.Injective (f.app X) := fun X _ _ h ↦
    hι X (congrArg Subtype.val h)
  have : IsIso f := isIso_of_isQuotientMonadHom_of_injective hf_surj hf_inj
  asIso f

/-- Left triangle for `imageMonadIsoOfFactorization`: `π ≫ hom = imageMonadFactor φ`. -/
@[reassoc (attr := simp)]
theorem comp_imageMonadIsoOfFactorization_hom {T S R : Monad (Type u)} {φ : T ⟶ S}
    (π : T ⟶ R) (ι : R ⟶ S) (hπ : IsQuotientMonadHom π)
    (hι : ∀ X : Type u, Function.Injective (ι.app X)) (hfac : π ≫ ι = φ) :
    π ≫ (imageMonadIsoOfFactorization π ι hπ hι hfac).hom = imageMonadFactor φ := by
  ext X t
  apply Subtype.ext
  exact types_congr_hom (congrArg (fun ψ : T ⟶ S ↦ ψ.app X) hfac) t

/-- Right triangle for `imageMonadIsoOfFactorization`: `hom ≫ imageMonadIncl φ = ι`. -/
@[reassoc (attr := simp)]
theorem imageMonadIsoOfFactorization_hom_comp {T S R : Monad (Type u)} {φ : T ⟶ S}
    (π : T ⟶ R) (ι : R ⟶ S) (hπ : IsQuotientMonadHom π)
    (hι : ∀ X : Type u, Function.Injective (ι.app X)) (hfac : π ≫ ι = φ) :
    (imageMonadIsoOfFactorization π ι hπ hι hfac).hom ≫ imageMonadIncl φ = ι := by
  ext X r
  rfl

/-- Uniqueness of the comparison morphism to `imageMonad φ` from the left triangle
`π ≫ ψ = imageMonadFactor φ`. -/
theorem eq_imageMonadIsoOfFactorization_hom {T S R : Monad (Type u)} {φ : T ⟶ S}
    (π : T ⟶ R) (ι : R ⟶ S) (hπ : IsQuotientMonadHom π)
    (hι : ∀ X : Type u, Function.Injective (ι.app X)) (hfac : π ≫ ι = φ)
    {ψ : R ⟶ imageMonad φ} (hψ : π ≫ ψ = imageMonadFactor φ) :
    ψ = (imageMonadIsoOfFactorization π ι hπ hι hfac).hom := by
  have : Epi π := hπ.epi
  exact (cancel_epi π).mp (hψ.trans (comp_imageMonadIsoOfFactorization_hom π ι hπ hι hfac).symm)

/-- Uniqueness of the comparison morphism to `imageMonad φ` from the right triangle
`ψ ≫ imageMonadIncl φ = ι`. -/
theorem eq_imageMonadIsoOfFactorization_hom_of_comp_incl {T S R : Monad (Type u)} {φ : T ⟶ S}
    (π : T ⟶ R) (ι : R ⟶ S) (hπ : IsQuotientMonadHom π)
    (hι : ∀ X : Type u, Function.Injective (ι.app X)) (hfac : π ≫ ι = φ)
    {ψ : R ⟶ imageMonad φ} (hψ : ψ ≫ imageMonadIncl φ = ι) :
    ψ = (imageMonadIsoOfFactorization π ι hπ hι hfac).hom := by
  ext X r
  exact imageMonadIncl_injective φ X
    (types_congr_hom (congrArg (fun ξ : R ⟶ S ↦ ξ.app X) hψ) r)

/-- The algebraic theory monad `T_A` of an Eilenberg–Moore `T`-algebra `A`, defined as the image
monad of `A.toEndomorphismMonadHom : T ⟶ endomorphismTypeMonad A.A`. -/
@[expose] def algebraTheoryMonad {T : Monad (Type u)} (A : T.Algebra) : Monad (Type u) :=
  imageMonad A.toEndomorphismMonadHom

/-- The canonical quotient monad morphism `T ⟶ algebraTheoryMonad A`. -/
@[expose] def toAlgebraTheoryMonad {T : Monad (Type u)} (A : T.Algebra) :
    T ⟶ algebraTheoryMonad A :=
  imageMonadFactor A.toEndomorphismMonadHom

/-- `toAlgebraTheoryMonad A` is a quotient monad morphism. -/
theorem isQuotientMonadHom_toAlgebraTheoryMonad {T : Monad (Type u)} (A : T.Algebra) :
    IsQuotientMonadHom (toAlgebraTheoryMonad A) :=
  isQuotientMonadHom_imageMonadFactor A.toEndomorphismMonadHom

/-- The canonical componentwise-injective inclusion
`algebraTheoryMonad A ⟶ endomorphismTypeMonad A.A`. -/
@[expose] def algebraTheoryMonadIncl {T : Monad (Type u)} (A : T.Algebra) :
    algebraTheoryMonad A ⟶ endomorphismTypeMonad A.A :=
  imageMonadIncl A.toEndomorphismMonadHom

/-- Every component `(algebraTheoryMonadIncl A).app X` is injective. -/
theorem algebraTheoryMonadIncl_injective {T : Monad (Type u)} (A : T.Algebra) (X : Type u) :
    Function.Injective ((algebraTheoryMonadIncl A).app X) :=
  imageMonadIncl_injective A.toEndomorphismMonadHom X

/-- Factorization `toAlgebraTheoryMonad A ≫ algebraTheoryMonadIncl A = A.toEndomorphismMonadHom`. -/
@[reassoc (attr := simp), grind =]
theorem toAlgebraTheoryMonad_comp_incl {T : Monad (Type u)} (A : T.Algebra) :
    toAlgebraTheoryMonad A ≫ algebraTheoryMonadIncl A = A.toEndomorphismMonadHom :=
  imageMonadFactor_comp_incl A.toEndomorphismMonadHom

/-- Two operations `θ, θ' : T.obj X` have the same image in `(algebraTheoryMonad A).obj X` if and
only if they induce the same derived operation `A.evalOp` on `A`. -/
theorem toAlgebraTheoryMonad_app_eq_iff {T : Monad (Type u)} (A : T.Algebra) {X : Type u}
    (θ θ' : T.obj X) :
    (toAlgebraTheoryMonad A).app X θ = (toAlgebraTheoryMonad A).app X θ' ↔
      A.evalOp θ = A.evalOp θ' :=
  Subtype.ext_iff

/-- The canonical `(algebraTheoryMonad A)`-algebra structure on the carrier `A.A`. -/
@[expose] def algebraOfAlgebraTheoryMonad {T : Monad (Type u)} (A : T.Algebra) :
    (algebraTheoryMonad A).Algebra :=
  algebraOfEndomorphismMonadHom (algebraTheoryMonadIncl A)

/-- Restricting `algebraOfAlgebraTheoryMonad A` along `toAlgebraTheoryMonad A` recovers `A`. -/
@[simp] theorem algebraFunctorOfMonadHom_toAlgebraTheoryMonad {T : Monad (Type u)}
    (A : T.Algebra) :
    (algebraFunctorOfMonadHom (toAlgebraTheoryMonad A)).obj
      (algebraOfAlgebraTheoryMonad A) = A := by
  have h1 := algebraFunctorOfMonadHom_toEndomorphismMonadHom
    (toAlgebraTheoryMonad A) (algebraOfAlgebraTheoryMonad A)
  have h2 : (algebraOfAlgebraTheoryMonad A).toEndomorphismMonadHom = algebraTheoryMonadIncl A :=
    toEndomorphismMonadHom_algebraOfEndomorphismMonadHom (algebraTheoryMonadIncl A)
  have h3 : ((algebraFunctorOfMonadHom (toAlgebraTheoryMonad A)).obj
      (algebraOfAlgebraTheoryMonad A)).toEndomorphismMonadHom = A.toEndomorphismMonadHom :=
    h1.trans ((congrArg (toAlgebraTheoryMonad A ≫ ·) h2).trans (toAlgebraTheoryMonad_comp_incl A))
  have h4 := congrArg (algebraOfEndomorphismMonadHom (A := A.A)) h3
  exact (algebraOfEndomorphismMonadHom_toEndomorphismMonadHom _).symm.trans
    (h4.trans (algebraOfEndomorphismMonadHom_toEndomorphismMonadHom A))

/-- If `A` is a `T`-algebra with nontrivial carrier `A.A`, then its algebraic theory monad
`algebraTheoryMonad A` is a nontrivial monad on `Type u`. -/
theorem isNontrivialMonad_algebraTheoryMonad_of_nontrivial {T : Monad (Type u)} (A : T.Algebra)
    [Nontrivial A.A] : IsNontrivialMonad (algebraTheoryMonad A) :=
  ⟨algebraOfAlgebraTheoryMonad A, ‹Nontrivial A.A›⟩

end ImageFactorizationAndTheoryMonad

section StreetReconstruction

variable {C : Type u₁} [Category.{v₁} C]

/-- For any monad morphism `π : T ⟶ S` on an arbitrary category `C`, the induced algebra functor
`algebraFunctorOfMonadHom π : S.Algebra ⥤ T.Algebra` is faithful. -/
instance instFaithfulAlgebraFunctorOfMonadHom {T S : Monad C} (π : T ⟶ S) :
    (algebraFunctorOfMonadHom π).Faithful where
  map_injective h := Algebra.Hom.ext (congrArg (Algebra.Hom.f (T := T)) h)

private def streetAction {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra)
    (e : Φ ⋙ S.forget ≅ T.forget) (A : T.Algebra) : S.obj A.A ⟶ A.A :=
  S.map (e.inv.app A) ≫ (Φ.obj A).a ≫ e.hom.app A

private lemma streetAction_unit {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra)
    (e : Φ ⋙ S.forget ≅ T.forget) (A : T.Algebra) :
    S.η.app A.A ≫ streetAction Φ e A = 𝟙 A.A := by
  dsimp only [streetAction]
  have hnat := S.η.naturality (e.inv.app A)
  dsimp only [Monad.forget_obj, Functor.comp_obj] at hnat
  rw [← reassoc_of% hnat, Algebra.unit_assoc]
  exact e.inv_hom_id_app A

private lemma streetAction_assoc {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra)
    (e : Φ ⋙ S.forget ≅ T.forget) (A : T.Algebra) :
    S.μ.app A.A ≫ streetAction Φ e A = S.map (streetAction Φ e A) ≫ streetAction Φ e A := by
  dsimp only [streetAction]
  have hnat := S.μ.naturality (e.inv.app A)
  dsimp only [Monad.forget_obj, Functor.comp_obj] at hnat
  have hhi : S.map (e.hom.app A) ≫ S.map (e.inv.app A) = 𝟙 (S.obj (Φ.obj A).A) := by
    rw [← S.toFunctor.map_comp, e.hom_inv_id_app A]
    exact S.toFunctor.map_id (Φ.obj A).A
  rw [← reassoc_of% hnat, Algebra.assoc_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hhi]
  congr 2
  exact (Category.id_comp _).symm

private lemma streetAction_naturality {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra)
    (e : Φ ⋙ S.forget ≅ T.forget) {A B : T.Algebra} (f : A ⟶ B) :
    S.map f.f ≫ streetAction Φ e B = streetAction Φ e A ≫ f.f := by
  dsimp only [streetAction]
  have hinv : f.f ≫ e.inv.app B = e.inv.app A ≫ (Φ.map f).f := e.inv.naturality f
  have hhom : (Φ.map f).f ≫ e.hom.app B = e.hom.app A ≫ f.f := e.hom.naturality f
  calc
    S.map f.f ≫ S.map (e.inv.app B) ≫ (Φ.obj B).a ≫ e.hom.app B
        = S.map (f.f ≫ e.inv.app B) ≫ (Φ.obj B).a ≫ e.hom.app B := by
          rw [← Functor.map_comp_assoc]
    _ = S.map (e.inv.app A ≫ (Φ.map f).f) ≫ (Φ.obj B).a ≫ e.hom.app B := by rw [hinv]
    _ = S.map (e.inv.app A) ≫ (S.map (Φ.map f).f ≫ (Φ.obj B).a) ≫ e.hom.app B := by
          simp only [Functor.map_comp, Category.assoc]
    _ = S.map (e.inv.app A) ≫ (Φ.obj A).a ≫ (Φ.map f).f ≫ e.hom.app B := by
          rw [(Φ.map f).h]; simp only [Category.assoc]
    _ = S.map (e.inv.app A) ≫ (Φ.obj A).a ≫ e.hom.app A ≫ f.f := by rw [hhom]
    _ = (S.map (e.inv.app A) ≫ (Φ.obj A).a ≫ e.hom.app A) ≫ f.f := by simp only [Category.assoc]

private lemma streetApp_comp_a {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra)
    (e : Φ ⋙ S.forget ≅ T.forget) (A : T.Algebra) :
    (S.map (T.η.app A.A) ≫ streetAction Φ e (T.free.obj A.A)) ≫ A.a = streetAction Φ e A := by
  have hnat := streetAction_naturality Φ e (T.adj.counit.app A)
  rw [Monad.adj_counit] at hnat
  dsimp only [Functor.comp_obj, Functor.id_obj, Monad.forget_obj] at hnat
  calc
    (S.map (T.η.app A.A) ≫ streetAction Φ e (T.free.obj A.A)) ≫ A.a
        = S.map (T.η.app A.A) ≫ streetAction Φ e (T.free.obj A.A) ≫ A.a := Category.assoc _ _ _
    _ = S.map (T.η.app A.A) ≫ S.map A.a ≫ streetAction Φ e A := by rw [← hnat]
    _ = S.map (T.η.app A.A ≫ A.a) ≫ streetAction Φ e A := by rw [← Functor.map_comp_assoc]
    _ = S.map (𝟙 A.A) ≫ streetAction Φ e A := by rw [A.unit]
    _ = streetAction Φ e A := by rw [S.toFunctor.map_id, Category.id_comp]

/-- **Street's reconstruction (Theorem 6)**: given a functor `Φ : T.Algebra ⥤ S.Algebra` over `C`
witnessed by a natural isomorphism `e : Φ ⋙ S.forget ≅ T.forget`, reconstructs the canonical monad
morphism `S ⟶ T` with component
`S.map (T.η.app X) ≫ S.map (e.inv.app (T.free.obj X)) ≫ (Φ.obj (T.free.obj X)).a ≫ ...`. -/
@[expose] def monadHomOfAlgebraFunctorOverForget {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra)
    (e : Φ ⋙ S.forget ≅ T.forget) : S ⟶ T where
  app X := S.map (T.η.app X) ≫ S.map (e.inv.app (T.free.obj X)) ≫
    (Φ.obj (T.free.obj X)).a ≫ e.hom.app (T.free.obj X)
  naturality X Y f := by
    have hnat : S.map (T.map f) ≫ streetAction Φ e (T.free.obj Y) =
        streetAction Φ e (T.free.obj X) ≫ T.map f :=
      streetAction_naturality Φ e (T.free.map f)
    have hη : f ≫ T.η.app Y = T.η.app X ≫ T.map f := T.η.naturality f
    change S.map f ≫ S.map (T.η.app Y) ≫ streetAction Φ e (T.free.obj Y) =
      (S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X)) ≫ T.map f
    calc
      S.map f ≫ S.map (T.η.app Y) ≫ streetAction Φ e (T.free.obj Y)
          = S.map (f ≫ T.η.app Y) ≫ streetAction Φ e (T.free.obj Y) := by
            rw [← Functor.map_comp_assoc]
      _ = S.map (T.η.app X ≫ T.map f) ≫ streetAction Φ e (T.free.obj Y) := by rw [hη]
      _ = S.map (T.η.app X) ≫ S.map (T.map f) ≫ streetAction Φ e (T.free.obj Y) := by
            rw [Functor.map_comp, Category.assoc]
      _ = S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X) ≫ T.map f := by rw [hnat]
      _ = (S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X)) ≫ T.map f := by
            rw [Category.assoc]
  app_η X := by
    change S.η.app X ≫ S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X) = T.η.app X
    have hη : T.η.app X ≫ S.η.app (T.obj X) = S.η.app X ≫ S.map (T.η.app X) :=
      S.η.naturality (T.η.app X)
    have hunit : S.η.app (T.obj X) ≫ streetAction Φ e (T.free.obj X) = 𝟙 (T.obj X) :=
      streetAction_unit Φ e (T.free.obj X)
    rw [← reassoc_of% hη, hunit, Category.comp_id]
  app_μ X := by
    have hkey : (S.map (T.η.app (T.obj X)) ≫ streetAction Φ e (T.free.obj (T.obj X))) ≫ T.μ.app X =
        streetAction Φ e (T.free.obj X) := streetApp_comp_a Φ e (T.free.obj X)
    have hassoc : S.μ.app (T.obj X) ≫ streetAction Φ e (T.free.obj X) =
        S.map (streetAction Φ e (T.free.obj X)) ≫ streetAction Φ e (T.free.obj X) :=
      streetAction_assoc Φ e (T.free.obj X)
    have hμ : S.map (S.map (T.η.app X)) ≫ S.μ.app (T.obj X) = S.μ.app X ≫ S.map (T.η.app X) :=
      S.μ.naturality (T.η.app X)
    change S.μ.app X ≫ S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X) =
      (S.map (S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X)) ≫
        (S.map (T.η.app (T.obj X)) ≫ streetAction Φ e (T.free.obj (T.obj X)))) ≫ T.μ.app X
    calc
      S.μ.app X ≫ S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X)
          = (S.μ.app X ≫ S.map (T.η.app X)) ≫ streetAction Φ e (T.free.obj X) := by
            rw [Category.assoc]
      _ = S.map (S.map (T.η.app X)) ≫ S.μ.app (T.obj X) ≫ streetAction Φ e (T.free.obj X) := by
            rw [← hμ, Category.assoc]
      _ = S.map (S.map (T.η.app X)) ≫ S.map (streetAction Φ e (T.free.obj X)) ≫
            streetAction Φ e (T.free.obj X) := by rw [hassoc]
      _ = S.map (S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X)) ≫
            streetAction Φ e (T.free.obj X) := by
            rw [← Functor.map_comp_assoc]
      _ = (S.map (S.map (T.η.app X) ≫ streetAction Φ e (T.free.obj X)) ≫
            (S.map (T.η.app (T.obj X)) ≫ streetAction Φ e (T.free.obj (T.obj X)))) ≫ T.μ.app X := by
            rw [Category.assoc, hkey]

/-- Component formula for `monadHomOfAlgebraFunctorOverForget`. -/
lemma monadHomOfAlgebraFunctorOverForget_app {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra)
    (e : Φ ⋙ S.forget ≅ T.forget) (X : C) :
    (monadHomOfAlgebraFunctorOverForget Φ e).app X =
      S.map (T.η.app X) ≫ S.map (e.inv.app (T.free.obj X)) ≫
        (Φ.obj (T.free.obj X)).a ≫ e.hom.app (T.free.obj X) := rfl

/-- Street's first bijection identity: reconstructing from `algebraFunctorOfMonadHom ρ` with the
reflexive forgetful isomorphism recovers `ρ`. -/
@[simp] theorem monadHomOfAlgebraFunctorOverForget_algebraFunctorOfMonadHom {T S : Monad C}
    (ρ : S ⟶ T) :
    monadHomOfAlgebraFunctorOverForget (algebraFunctorOfMonadHom ρ) (Iso.refl T.forget) = ρ := by
  ext X
  change S.map (T.η.app X) ≫ S.map (𝟙 (T.obj X)) ≫ (ρ.app (T.obj X) ≫ T.μ.app X) ≫ 𝟙 (T.obj X) =
    ρ.app X
  rw [S.toFunctor.map_id, Category.id_comp, Category.comp_id, ρ.toNatTrans.naturality_assoc,
    T.right_unit X]
  exact Category.comp_id (ρ.app X)

/-- Street's second bijection identity: restricting along `monadHomOfAlgebraFunctorOverForget Φ e`
recovers `Φ` up to a canonical natural isomorphism compatible with `e`. -/
@[expose] def algebraFunctorOfMonadHomOverForgetIso {T S : Monad C}
    (Φ : T.Algebra ⥤ S.Algebra) (e : Φ ⋙ S.forget ≅ T.forget) :
    algebraFunctorOfMonadHom (monadHomOfAlgebraFunctorOverForget Φ e) ≅ Φ :=
  NatIso.ofComponents
    (fun A ↦ Algebra.isoMk (e.app A).symm (by
      change S.map (e.inv.app A) ≫ (Φ.obj A).a =
        ((monadHomOfAlgebraFunctorOverForget Φ e).app A.A ≫ A.a) ≫ e.inv.app A
      rw [show (monadHomOfAlgebraFunctorOverForget Φ e).app A.A ≫ A.a = streetAction Φ e A from
        streetApp_comp_a Φ e A]
      dsimp only [streetAction]
      have hhi : e.hom.app A ≫ e.inv.app A = 𝟙 (Φ.obj A).A := e.hom_inv_id_app A
      rw [Category.assoc, Category.assoc, hhi, Category.comp_id]))
    (fun f ↦ by
      ext
      exact e.inv.naturality f)

/-- Component underlying morphism of `(algebraFunctorOfMonadHomOverForgetIso Φ e).hom.app A`. -/
@[simp] lemma algebraFunctorOfMonadHomOverForgetIso_hom_app_f
    {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra) (e : Φ ⋙ S.forget ≅ T.forget) (A : T.Algebra) :
    ((algebraFunctorOfMonadHomOverForgetIso Φ e).hom.app A).f = e.inv.app A := rfl

private lemma monadHom_eq_of_algebraFunctor_iso_id {T S : Monad C} {ρ₁ ρ₂ : S ⟶ T}
    (i : algebraFunctorOfMonadHom ρ₁ ≅ algebraFunctorOfMonadHom ρ₂)
    (hi : ∀ A : T.Algebra, (i.hom.app A).f = 𝟙 A.A) : ρ₁ = ρ₂ := by
  ext X
  have hf : (i.hom.app (T.free.obj X)).f = 𝟙 (T.obj X) := hi (T.free.obj X)
  have h : S.map (i.hom.app (T.free.obj X)).f ≫ (ρ₂.app (T.obj X) ≫ T.μ.app X) =
      (ρ₁.app (T.obj X) ≫ T.μ.app X) ≫ (i.hom.app (T.free.obj X)).f :=
    (i.hom.app (T.free.obj X)).h
  rw [hf] at h
  change S.map (𝟙 (T.obj X)) ≫ ρ₂.app (T.obj X) ≫ T.μ.app X =
    (ρ₁.app (T.obj X) ≫ T.μ.app X) ≫ 𝟙 (T.obj X) at h
  rw [S.toFunctor.map_id, Category.id_comp, Category.comp_id] at h
  have hnat₁ : S.map (T.η.app X) ≫ ρ₁.app (T.obj X) = ρ₁.app X ≫ T.map (T.η.app X) :=
    ρ₁.toNatTrans.naturality (T.η.app X)
  have hnat₂ : S.map (T.η.app X) ≫ ρ₂.app (T.obj X) = ρ₂.app X ≫ T.map (T.η.app X) :=
    ρ₂.toNatTrans.naturality (T.η.app X)
  calc
    ρ₁.app X = ρ₁.app X ≫ T.map (T.η.app X) ≫ T.μ.app X := by
        rw [T.right_unit X, Category.comp_id]
    _ = S.map (T.η.app X) ≫ ρ₁.app (T.obj X) ≫ T.μ.app X := by rw [← reassoc_of% hnat₁]
    _ = S.map (T.η.app X) ≫ ρ₂.app (T.obj X) ≫ T.μ.app X := by rw [← h]
    _ = ρ₂.app X ≫ T.map (T.η.app X) ≫ T.μ.app X := by rw [reassoc_of% hnat₂]
    _ = ρ₂.app X := by rw [T.right_unit X, Category.comp_id]

/-- For any category `C` and monad morphism `π : T ⟶ S`, if `algebraFunctorOfMonadHom π` is an
equivalence of categories, then `π` is an isomorphism in `Monad C`. -/
theorem isIso_of_isEquivalence_algebraFunctorOfMonadHom {T S : Monad C} (π : T ⟶ S)
    [(algebraFunctorOfMonadHom π).IsEquivalence] : IsIso π := by
  let E : S.Algebra ≌ T.Algebra := (algebraFunctorOfMonadHom π).asEquivalence
  let e : E.inverse ⋙ S.forget ≅ T.forget :=
    NatIso.ofComponents (fun A ↦ T.forget.mapIso (E.counitIso.app A))
      (fun f ↦ congrArg Algebra.Hom.f (E.counitIso.hom.naturality f))
  let ρ : S ⟶ T := monadHomOfAlgebraFunctorOverForget E.inverse e
  let θ : algebraFunctorOfMonadHom ρ ≅ E.inverse :=
    algebraFunctorOfMonadHomOverForgetIso E.inverse e
  -- Step 1: prove `π ≫ ρ = 𝟙 T` by comparing their induced algebra functors.
  have hπρ : π ≫ ρ = 𝟙 T := by
    let i₁ : algebraFunctorOfMonadHom (π ≫ ρ) ≅ algebraFunctorOfMonadHom (𝟙 T) :=
      algebraFunctorOfMonadHomComp π ρ ≪≫
        Functor.isoWhiskerRight θ (algebraFunctorOfMonadHom π) ≪≫
        E.counitIso ≪≫
        algebraFunctorOfMonadHomId.symm
    refine monadHom_eq_of_algebraFunctor_iso_id i₁ fun A ↦ ?_
    have hi₁ : (i₁.hom.app A).f = (θ.hom.app A).f ≫ (E.counitIso.hom.app A).f := by
      simp only [i₁, Iso.trans_hom, NatTrans.comp_app, Algebra.comp_f,
        algebraFunctorOfMonadHomComp_hom_app_f, Functor.isoWhiskerRight_hom,
        Functor.whiskerRight_app, algebraFunctorOfMonadHom_map_f, Iso.symm_hom,
        algebraFunctorOfMonadHomId_inv_app_f, Iso.refl_hom, Iso.refl_inv]
      exact (Category.id_comp _).trans (congrArg ((θ.hom.app A).f ≫ ·) (Category.comp_id _))
    rw [hi₁, algebraFunctorOfMonadHomOverForgetIso_hom_app_f]
    exact congrArg Algebra.Hom.f (E.counitIso.inv_hom_id_app A)
  -- Step 2: prove `ρ ≫ π = 𝟙 S` via the triangle identity for `E.unit` and `E.counitInv`.
  have hρπ : ρ ≫ π = 𝟙 S := by
    let i₂ : algebraFunctorOfMonadHom (ρ ≫ π) ≅ algebraFunctorOfMonadHom (𝟙 S) :=
      algebraFunctorOfMonadHomComp ρ π ≪≫
        Functor.isoWhiskerLeft (algebraFunctorOfMonadHom π) θ ≪≫
        E.unitIso.symm ≪≫
        algebraFunctorOfMonadHomId.symm
    refine monadHom_eq_of_algebraFunctor_iso_id i₂ fun B ↦ ?_
    have hi₂ : (i₂.hom.app B).f =
        (θ.hom.app (E.functor.obj B)).f ≫ (E.unitIso.inv.app B).f := by
      simp only [i₂, Iso.trans_hom, NatTrans.comp_app, Algebra.comp_f,
        algebraFunctorOfMonadHomComp_hom_app_f, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, Iso.symm_hom, algebraFunctorOfMonadHomId_inv_app_f,
        Iso.refl_hom, Iso.refl_inv]
      exact (Category.id_comp _).trans
        (congrArg ((θ.hom.app (E.functor.obj B)).f ≫ ·) (Category.comp_id _))
    rw [hi₂, algebraFunctorOfMonadHomOverForgetIso_hom_app_f]
    have htri : E.counitInv.app (E.functor.obj B) = E.functor.map (E.unit.app B) := by
      rw [← Category.id_comp (E.counitInv.app (E.functor.obj B))]
      dsimp only [Functor.id_obj]
      rw [← E.functor_unit_comp B, Category.assoc,
        E.counitIso.hom_inv_id_app (E.functor.obj B)]
      exact Category.comp_id _
    have hf : e.inv.app (E.functor.obj B) = (E.unit.app B).f :=
      congrArg Algebra.Hom.f htri
    change e.inv.app (E.functor.obj B) ≫ (E.unitIso.inv.app B).f = 𝟙 B.A
    rw [hf]
    exact congrArg Algebra.Hom.f (E.unitIso.hom_inv_id_app B)
  exact ⟨⟨ρ, hπρ, hρπ⟩⟩

end StreetReconstruction

section QuotientAlgebraFunctor

/-- For any quotient monad morphism `π : T ⟶ S` on `Type u`, the induced algebra functor
`algebraFunctorOfMonadHom π : S.Algebra ⥤ T.Algebra` is full. -/
theorem full_algebraFunctorOfMonadHom_of_isQuotient {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π) : (algebraFunctorOfMonadHom π).Full where
  map_surjective {B₁ B₂} g := by
    refine ⟨{ f := g.f, h := ?_ }, Algebra.Hom.ext rfl⟩
    ext s
    obtain ⟨t, rfl⟩ := hπ B₁.A s
    have hnat := types_congr_hom (π.toNatTrans.naturality g.f) t
    have hg := types_congr_hom g.h t
    exact (congrArg B₂.a hnat.symm).trans hg

/-- For any quotient monad morphism `π : T ⟶ S` on `Type u`, the induced algebra functor
`algebraFunctorOfMonadHom π` is injective on objects. -/
theorem algebraFunctorOfMonadHom_obj_injective_of_isQuotient {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π) : Function.Injective (algebraFunctorOfMonadHom π).obj := by
  rintro ⟨A₁, a₁, u₁, as₁⟩ ⟨A₂, a₂, u₂, as₂⟩ h
  dsimp only [algebraFunctorOfMonadHom] at h
  injection h with hA ha
  subst hA
  have haEq : π.app A₁ ≫ a₁ = π.app A₁ ≫ a₂ := eq_of_heq ha
  have ha' : a₁ = a₂ := by
    ext s
    obtain ⟨t, rfl⟩ := hπ A₁ s
    exact types_congr_hom haEq t
  subst ha'
  rfl

/-- If `π : T ⟶ S` is a quotient monad morphism on `Type u` whose induced algebra functor
`algebraFunctorOfMonadHom π` is essentially surjective, then `π` is an isomorphism in
`Monad (Type u)`. -/
theorem isIso_of_forall_mem_essImage_of_isQuotient {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π)
    (hsurj : ∀ A : T.Algebra, ∃ B : S.Algebra, Nonempty ((algebraFunctorOfMonadHom π).obj B ≅ A)) :
    IsIso π := by
  have : (algebraFunctorOfMonadHom π).Full := full_algebraFunctorOfMonadHom_of_isQuotient hπ
  have : (algebraFunctorOfMonadHom π).EssSurj := ⟨fun A ↦ ⟨(hsurj A).choose, (hsurj A).choose_spec⟩⟩
  have : (algebraFunctorOfMonadHom π).IsEquivalence := {}
  exact isIso_of_isEquivalence_algebraFunctorOfMonadHom π

/-- Strict-equality specialization: if `π : T ⟶ S` is a quotient monad morphism on `Type u` such
that every `T`-algebra is literally in the image of `(algebraFunctorOfMonadHom π).obj`, then `π` is
an isomorphism in `Monad (Type u)`. -/
theorem isIso_of_forall_exists_eq_of_isQuotient {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π)
    (hsurj : ∀ A : T.Algebra, ∃ B : S.Algebra, (algebraFunctorOfMonadHom π).obj B = A) :
    IsIso π :=
  isIso_of_forall_mem_essImage_of_isQuotient hπ fun A ↦ by
    obtain ⟨B, hB⟩ := hsurj A
    exact ⟨B, ⟨eqToIso hB⟩⟩

end QuotientAlgebraFunctor

section ProductsAndClosure

/-- The product Eilenberg–Moore `T`-algebra `∏ i, A i` of an indexed family `A : I → T.Algebra`
for a monad `T` on `Type u`, with carrier `∀ i : I, (A i).A` and coordinatewise structure map. -/
@[expose] def piAlgebra {T : Monad (Type u)} {I : Type u} (A : I → T.Algebra) : T.Algebra where
  A := ∀ i : I, (A i).A
  a := ↾fun t i ↦ (A i).a (T.map (↾fun f : ∀ j : I, (A j).A ↦ f i) t)
  unit := by
    ext f i
    have hnat := types_congr_hom (T.η.naturality (↾fun g : ∀ j : I, (A j).A ↦ g i)) f
    have hu := types_congr_hom (A i).unit (f i)
    exact (congrArg (A i).a hnat.symm).trans hu
  assoc := by
    ext Θ i
    let p : (∀ j : I, (A j).A) ⟶ (A i).A := ↾fun g ↦ g i
    let aProd : T.obj (∀ j : I, (A j).A) ⟶ (∀ j : I, (A j).A) :=
      ↾fun t j ↦ (A j).a (T.map (↾fun g : ∀ k : I, (A k).A ↦ g j) t)
    have hpa : aProd ≫ p = T.map p ≫ (A i).a := rfl
    have hnat := types_congr_hom (T.μ.naturality p) Θ
    have hassoc := types_congr_hom (A i).assoc (T.map (T.map p) Θ)
    have hcomp1 := types_congr_hom (T.toFunctor.map_comp (T.map p) (A i).a) Θ
    have hcomp2 := types_congr_hom (T.toFunctor.map_comp aProd p) Θ
    change (A i).a (T.map p (T.μ.app _ Θ)) = (A i).a (T.map p (T.map aProd Θ))
    calc
      (A i).a (T.map p (T.μ.app _ Θ))
          = (A i).a (T.μ.app (A i).A (T.map (T.map p) Θ)) := congrArg (A i).a hnat.symm
      _ = (A i).a (T.map (A i).a (T.map (T.map p) Θ)) := hassoc
      _ = (A i).a (T.map (T.map p ≫ (A i).a) Θ) := congrArg (A i).a hcomp1.symm
      _ = (A i).a (T.map (aProd ≫ p) Θ) := by rw [hpa]
      _ = (A i).a (T.map p (T.map aProd Θ)) := congrArg (A i).a hcomp2

/-- Carrier of `piAlgebra A`. -/
@[simp, grind =] lemma piAlgebra_A {T : Monad (Type u)} {I : Type u} (A : I → T.Algebra) :
    (piAlgebra A).A = ∀ i : I, (A i).A := rfl

/-- Structure map evaluation of `piAlgebra A` at `t` and coordinate `i`. -/
@[simp, grind =] lemma piAlgebra_a_apply {T : Monad (Type u)} {I : Type u} (A : I → T.Algebra)
    (t : T.obj (∀ i : I, (A i).A)) (i : I) :
    (dsimp% (piAlgebra A).a t) i = (A i).a (T.map (↾fun f : ∀ j : I, (A j).A ↦ f i) t) := rfl

/-- Derived operations on `piAlgebra A` are computed coordinatewise. -/
@[simp, grind =] lemma piAlgebra_evalOp {T : Monad (Type u)} {I X : Type u} (A : I → T.Algebra)
    (θ : T.obj X) (v : X → ∀ i : I, (A i).A) (i : I) :
    ((piAlgebra A).evalOp θ v) i = (A i).evalOp θ (fun x ↦ v x i) := by
  have hcomp := types_congr_hom (T.toFunctor.map_comp (↾v) (↾fun f : ∀ j : I, (A j).A ↦ f i)) θ
  exact congrArg (A i).a hcomp.symm

/-- The `i`-th projection morphism `piAlgebra A ⟶ A i` in `T.Algebra`. -/
@[expose] def piAlgebraProj {T : Monad (Type u)} {I : Type u} (A : I → T.Algebra) (i : I) :
    piAlgebra A ⟶ A i where
  f := ↾fun g ↦ g i
  h := rfl

/-- Evaluation of `(piAlgebraProj A i).f` at `g : ∀ j : I, (A j).A`. -/
@[simp, grind =] lemma piAlgebraProj_f_apply {T : Monad (Type u)} {I : Type u}
    (A : I → T.Algebra) (i : I) (g : ∀ j : I, (A j).A) :
    (dsimp% (piAlgebraProj A i).f g) = g i := rfl

/-- The universal tuple morphism `B ⟶ piAlgebra A` induced by a family `f : ∀ i, B ⟶ A i`. -/
@[expose] def piAlgebraLift {T : Monad (Type u)} {I : Type u} {A : I → T.Algebra} {B : T.Algebra}
    (f : ∀ i : I, B ⟶ A i) : B ⟶ piAlgebra A where
  f := ↾fun b i ↦ (f i).f b
  h := by
    ext t
    funext i
    have hcomp := types_congr_hom
      (T.toFunctor.map_comp (↾fun b j ↦ (f j).f b) (↾fun g : ∀ j : I, (A j).A ↦ g i)) t
    have hfi := types_congr_hom (f i).h t
    exact (congrArg (A i).a hcomp.symm).trans hfi

/-- Evaluation of `(piAlgebraLift f).f` at `b : B.A` and coordinate `i`. -/
@[simp, grind =] lemma piAlgebraLift_f_apply {T : Monad (Type u)} {I : Type u}
    {A : I → T.Algebra} {B : T.Algebra} (f : ∀ i : I, B ⟶ A i) (b : B.A) (i : I) :
    (dsimp% (piAlgebraLift f).f b) i = (f i).f b := rfl

/-- Composing `piAlgebraLift f` with the `i`-th projection `piAlgebraProj A i` recovers `f i`. -/
@[reassoc (attr := simp), grind =] lemma piAlgebraLift_comp_proj {T : Monad (Type u)} {I : Type u}
    {A : I → T.Algebra} {B : T.Algebra} (f : ∀ i : I, B ⟶ A i) (i : I) :
    piAlgebraLift f ≫ piAlgebraProj A i = f i := by
  ext b
  rfl

/-- The product fan over `A : I → T.Algebra` with point `piAlgebra A` and projections
`piAlgebraProj A`. -/
@[expose] def piAlgebraFan {T : Monad (Type u)} {I : Type u} (A : I → T.Algebra) : Limits.Fan A :=
  Limits.Fan.mk (piAlgebra A) (piAlgebraProj A)

/-- `piAlgebraFan A` is a limit cone in `T.Algebra`, exhibiting `piAlgebra A` as the categorical
product of `A : I → T.Algebra`. -/
@[expose] def isLimitPiAlgebraFan {T : Monad (Type u)} {I : Type u} (A : I → T.Algebra) :
    Limits.IsLimit (piAlgebraFan A) :=
  Limits.Fan.IsLimit.mk (piAlgebraFan A)
    (fun s ↦ piAlgebraLift fun i ↦ s.proj i)
    (fun s i ↦ piAlgebraLift_comp_proj (fun j ↦ s.proj j) i)
    (fun s m hm ↦ by
      ext b
      funext i
      exact types_congr_hom (congrArg Algebra.Hom.f (hm i)) b)

/-- The `X`-fold power algebra `A^X` of a `T`-algebra `A`, defined as
`piAlgebra (fun _ : X ↦ A)`. -/
abbrev powerAlgebra {T : Monad (Type u)} (X : Type u) (A : T.Algebra) : T.Algebra :=
  piAlgebra (fun _ : X ↦ A)

/-- **Subalgebra closure**: for any quotient monad morphism `π : T ⟶ S` on `Type u`, if a
`T`-algebra `A` admits a carrier-injective `T`-algebra morphism into the restriction of an
`S`-algebra `B`, then `A` itself lies in the strict image of `algebraFunctorOfMonadHom π`. -/
theorem exists_algebraFunctorOfMonadHom_eq_of_injective {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π) {A : T.Algebra} {B : S.Algebra}
    (ι : A ⟶ (algebraFunctorOfMonadHom π).obj B) (hι : Function.Injective ι.f) :
    ∃ A' : S.Algebra, (algebraFunctorOfMonadHom π).obj A' = A := by
  -- Step 1: show `A.a` is constant on fibers of `π.app A.A` and descend to `a' : S.obj A.A ⟶ A.A`.
  have hwell : ∀ t₁ t₂ : T.obj A.A, π.app A.A t₁ = π.app A.A t₂ → A.a t₁ = A.a t₂ := by
    intro t₁ t₂ ht
    apply hι
    have h1 : B.a (π.app B.A (T.map ι.f t₁)) = ι.f (A.a t₁) := types_congr_hom ι.h t₁
    have h2 : B.a (π.app B.A (T.map ι.f t₂)) = ι.f (A.a t₂) := types_congr_hom ι.h t₂
    have hn1 : π.app B.A (T.map ι.f t₁) = S.map ι.f (π.app A.A t₁) :=
      types_congr_hom (π.toNatTrans.naturality ι.f) t₁
    have hn2 : π.app B.A (T.map ι.f t₂) = S.map ι.f (π.app A.A t₂) :=
      types_congr_hom (π.toNatTrans.naturality ι.f) t₂
    exact h1.symm.trans
      ((congrArg B.a (hn1.trans ((congrArg (S.map ι.f) ht).trans hn2.symm))).trans h2)
  let a' : S.obj A.A ⟶ A.A := ↾fun s ↦ A.a (hπ A.A s).choose
  have hπa : π.app A.A ≫ a' = A.a := by
    ext t
    exact hwell (hπ A.A (π.app A.A t)).choose t (hπ A.A (π.app A.A t)).choose_spec
  -- Step 2: verify the `S`-algebra unit and associativity axioms for `a'` by epi cancellation.
  have hunit : S.η.app A.A ≫ a' = 𝟙 A.A := by
    rw [← π.app_η A.A, Category.assoc, hπa, A.unit]
  have hassoc : S.μ.app A.A ≫ a' = S.map a' ≫ a' := by
    have hsurj : Function.Surjective (T.map (π.app A.A) ≫ π.app (S.obj A.A)) :=
      (hπ (S.obj A.A)).comp (map_surjective_of_surjective T (hπ A.A))
    have : Epi (T.map (π.app A.A) ≫ π.app (S.obj A.A)) :=
      (epi_iff_surjective _).mpr hsurj
    refine (cancel_epi (T.map (π.app A.A) ≫ π.app (S.obj A.A))).mp ?_
    calc
      (T.map (π.app A.A) ≫ π.app (S.obj A.A)) ≫ S.μ.app A.A ≫ a'
          = ((T.map (π.app A.A) ≫ π.app (S.obj A.A)) ≫ S.μ.app A.A) ≫ a' :=
            (Category.assoc _ _ _).symm
      _ = (T.μ.app A.A ≫ π.app A.A) ≫ a' := by rw [← π.app_μ A.A]
      _ = T.μ.app A.A ≫ A.a := by rw [Category.assoc, hπa]
      _ = T.map A.a ≫ A.a := A.assoc
      _ = T.map (π.app A.A ≫ a') ≫ π.app A.A ≫ a' := by rw [hπa]
      _ = T.map (π.app A.A) ≫ T.map a' ≫ π.app A.A ≫ a' := by
            rw [T.toFunctor.map_comp, Category.assoc]
      _ = T.map (π.app A.A) ≫ π.app (S.obj A.A) ≫ S.map a' ≫ a' := by
            rw [π.toNatTrans.naturality_assoc a']
      _ = (T.map (π.app A.A) ≫ π.app (S.obj A.A)) ≫ S.map a' ≫ a' := by
            rw [Category.assoc]
  refine ⟨⟨A.A, a', hunit, hassoc⟩, ?_⟩
  rcases A with ⟨X, a, u, as⟩
  dsimp only [algebraFunctorOfMonadHom]
  congr 1

/-- **Product closure**: restricting a product `S`-algebra `piAlgebra B` along any monad morphism
`π : T ⟶ S` yields the product of the restricted `T`-algebras. -/
theorem algebraFunctorOfMonadHom_piAlgebra {T S : Monad (Type u)} (π : T ⟶ S) {I : Type u}
    (B : I → S.Algebra) :
    (algebraFunctorOfMonadHom π).obj (piAlgebra B) =
      piAlgebra (fun i ↦ (algebraFunctorOfMonadHom π).obj (B i)) := by
  have ha : π.app (∀ i : I, (B i).A) ≫ (piAlgebra B).a =
      (piAlgebra (fun i ↦ (algebraFunctorOfMonadHom π).obj (B i))).a := by
    ext t
    funext i
    have hnat := types_congr_hom (π.toNatTrans.naturality (↾fun g : ∀ j : I, (B j).A ↦ g i)) t
    exact congrArg (B i).a hnat.symm
  dsimp only [algebraFunctorOfMonadHom, piAlgebra] at ha ⊢
  congr 1

/-- Combined product-and-subalgebra closure: for any quotient monad morphism `π : T ⟶ S`, every
`T`-algebra embedding injectively into a product of restricted `S`-algebras lies in the strict
image of `algebraFunctorOfMonadHom π`. -/
theorem exists_algebraFunctorOfMonadHom_eq_of_injective_pi {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π) {I : Type u} (B : I → S.Algebra) {A : T.Algebra}
    (ι : A ⟶ piAlgebra (fun i ↦ (algebraFunctorOfMonadHom π).obj (B i)))
    (hι : Function.Injective ι.f) :
    ∃ A' : S.Algebra, (algebraFunctorOfMonadHom π).obj A' = A := by
  let ι' : A ⟶ (algebraFunctorOfMonadHom π).obj (piAlgebra B) :=
    ι ≫ eqToHom (algebraFunctorOfMonadHom_piAlgebra π B).symm
  have hι' : Function.Injective ι'.f := by
    intro x y hxy
    apply hι
    have hcarrier : (eqToHom (algebraFunctorOfMonadHom_piAlgebra π B).symm).f =
        𝟙 (∀ i : I, (B i).A) := by
      have hm := eqToHom_map T.forget (algebraFunctorOfMonadHom_piAlgebra π B).symm
      change (eqToHom (algebraFunctorOfMonadHom_piAlgebra π B).symm).f =
        eqToHom (rfl : (∀ i : I, (B i).A) = ∀ i : I, (B i).A) at hm
      exact hm.trans (eqToHom_refl _ rfl)
    have hx : ι'.f x = ι.f x := by
      change (eqToHom (algebraFunctorOfMonadHom_piAlgebra π B).symm).f (ι.f x) = ι.f x
      rw [hcarrier]; rfl
    have hy : ι'.f y = ι.f y := by
      change (eqToHom (algebraFunctorOfMonadHom_piAlgebra π B).symm).f (ι.f y) = ι.f y
      rw [hcarrier]; rfl
    exact hx.symm.trans (hxy.trans hy)
  exact exists_algebraFunctorOfMonadHom_eq_of_injective hπ ι' hι'

/-- Power-and-subalgebra closure: for any quotient monad morphism `π : T ⟶ S`, every `T`-algebra
embedding injectively into a power `powerAlgebra X ((algebraFunctorOfMonadHom π).obj B)` lies in
the strict image of `algebraFunctorOfMonadHom π`. -/
theorem exists_algebraFunctorOfMonadHom_eq_of_injective_power {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π) (X : Type u) (B : S.Algebra) {A : T.Algebra}
    (ι : A ⟶ powerAlgebra X ((algebraFunctorOfMonadHom π).obj B)) (hι : Function.Injective ι.f) :
    ∃ A' : S.Algebra, (algebraFunctorOfMonadHom π).obj A' = A :=
  exists_algebraFunctorOfMonadHom_eq_of_injective_pi hπ (fun _ : X ↦ B) ι hι

end ProductsAndClosure

section Witnesses

/-- Negative witness for `IsQuotientMonadHom`: `toTerminalTypeMonad (Monad.id (Type u))` is not a
quotient monad morphism, because its component at `PEmpty.{u + 1}` maps an empty type to `PUnit`. -/
theorem not_isQuotientMonadHom_toTerminalTypeMonad_id :
    ¬ IsQuotientMonadHom (toTerminalTypeMonad (Monad.id (Type u))) := by
  intro h
  obtain ⟨x, _⟩ := h PEmpty.{u + 1} PUnit.unit
  exact PEmpty.elim x

/-- Positive witness of a proper quotient onto `terminalTypeMonad`: the canonical morphism
`toTerminalTypeMonad (endomorphismTypeMonad (ULift.{u} Bool))` is a quotient monad morphism. -/
theorem isQuotientMonadHom_toTerminalTypeMonad_endomorphismBool :
    IsQuotientMonadHom (toTerminalTypeMonad (endomorphismTypeMonad (ULift.{u} Bool))) := by
  have : Nonempty ((endomorphismTypeMonad (ULift.{u} Bool)).obj PEmpty.{u + 1}) :=
    ⟨fun _ ↦ ULift.up true⟩
  exact isQuotientMonadHom_toTerminalTypeMonad (endomorphismTypeMonad (ULift.{u} Bool))

/-- `toTerminalTypeMonad (endomorphismTypeMonad (ULift.{u} Bool))` is not an isomorphism. -/
theorem not_isIso_toTerminalTypeMonad_endomorphismBool :
    ¬ IsIso (toTerminalTypeMonad (endomorphismTypeMonad (ULift.{u} Bool))) := by
  have : Nontrivial (ULift.{u} Bool) :=
    ⟨⟨ULift.up true, ULift.up false, fun h ↦ Bool.false_ne_true (congrArg ULift.down h).symm⟩⟩
  exact not_isIso_toTerminalTypeMonad_of_isNontrivialMonad
    (isNontrivialMonad_endomorphismTypeMonad (ULift.{u} Bool))

/-- Positive witness of a proper quotient of `Monad.id (Type u)`: the image factor
`imageMonadFactor (toTerminalTypeMonad (Monad.id (Type u)))` is a quotient monad morphism. -/
theorem isQuotientMonadHom_imageMonadFactor_toTerminalTypeMonad_id :
    IsQuotientMonadHom (imageMonadFactor (toTerminalTypeMonad (Monad.id (Type u)))) :=
  isQuotientMonadHom_imageMonadFactor (toTerminalTypeMonad (Monad.id (Type u)))

/-- The image factor `imageMonadFactor (toTerminalTypeMonad (Monad.id (Type u)))` is not an
isomorphism. -/
theorem not_isIso_imageMonadFactor_toTerminalTypeMonad_id :
    ¬ IsIso (imageMonadFactor (toTerminalTypeMonad (Monad.id (Type u)))) := by
  intro hIso
  let q := imageMonadFactor (toTerminalTypeMonad (Monad.id (Type u)))
  have h1 := types_congr_hom
    (congrArg (fun φ : Monad.id (Type u) ⟶ Monad.id (Type u) ↦ φ.app (ULift.{u} Bool))
      (IsIso.hom_inv_id q)) (ULift.up true)
  have h2 := types_congr_hom
    (congrArg (fun φ : Monad.id (Type u) ⟶ Monad.id (Type u) ↦ φ.app (ULift.{u} Bool))
      (IsIso.hom_inv_id q)) (ULift.up false)
  have hq : q.app (ULift.{u} Bool) (ULift.up true) = q.app (ULift.{u} Bool) (ULift.up false) :=
    Subtype.ext rfl
  have heq : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    h1.symm.trans ((congrArg ((inv q).app (ULift.{u} Bool)) hq).trans h2)
  exact Bool.false_ne_true (congrArg ULift.down heq).symm

/-- Trivial-quotient witness: `toTerminalTypeMonad terminalTypeMonad.{u}` is an isomorphism. -/
theorem isIso_toTerminalTypeMonad_terminalTypeMonad :
    IsIso (toTerminalTypeMonad terminalTypeMonad.{u}) := by
  have h : toTerminalTypeMonad terminalTypeMonad.{u} = 𝟙 terminalTypeMonad.{u} := by
    ext X u
    rfl
  rw [h]
  infer_instance

end Witnesses

end CategoryTheory.Monad

namespace PaperLib.CategoryTheory.Monad

open _root_.CategoryTheory _root_.CategoryTheory.Monad

universe u v₁ u₁

/-- A monad morphism `π : T ⟶ S` on `Type u` is a quotient monad morphism if and only if every
component `π.app X` is surjective. -/
theorem isQuotientMonadHom_iff {T S : Monad (Type u)} (π : T ⟶ S) :
    IsQuotientMonadHom π ↔ ∀ X : Type u, Function.Surjective (π.app X) :=
  Iff.rfl

/-- Every component `π.app X` of a quotient monad morphism `π : T ⟶ S` is surjective. -/
theorem IsQuotientMonadHom.surjective {T S : Monad (Type u)} {π : T ⟶ S}
    (hπ : IsQuotientMonadHom π) (X : Type u) : Function.Surjective (π.app X) :=
  hπ X

/-- Component underlying morphism of `(algebraFunctorOfMonadHomOverForgetIso Φ e).inv.app A`. -/
@[simp] lemma algebraFunctorOfMonadHomOverForgetIso_inv_app_f
    {C : Type u₁} [Category.{v₁} C] {T S : Monad C} (Φ : T.Algebra ⥤ S.Algebra)
    (e : Φ ⋙ S.forget ≅ T.forget) (A : T.Algebra) :
    ((algebraFunctorOfMonadHomOverForgetIso Φ e).inv.app A).f = e.hom.app A := rfl

/-- The universal lift of a fan `s` through `isLimitPiAlgebraFan A` is `piAlgebraLift s.proj`. -/
@[simp] lemma isLimitPiAlgebraFan_lift {T : Monad (Type u)} {I : Type u} (A : I → T.Algebra)
    (s : Limits.Fan A) :
    (isLimitPiAlgebraFan A).lift s = piAlgebraLift fun i ↦ s.proj i := rfl

end PaperLib.CategoryTheory.Monad
