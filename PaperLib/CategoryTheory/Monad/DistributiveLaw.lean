module

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Beck Distributive Laws, Composite Monads, Strict Liftings, and Strict Extensions

Jon Beck's theory of distributive laws between monads on an arbitrary category `C`: composite
monads, canonical left/right monad morphisms and middle-law recovery identities, bijective
correspondences with strict liftings to Eilenberg–Moore categories and strict extensions to Kleisli
categories, equivalences of composite Eilenberg–Moore categories over `C`, and canonical identity
distributive laws.

## Main declarations

- `CategoryTheory.Monad.DistributiveLaw`, `CategoryTheory.Monad.DistributiveLaw.idLeft`,
  `CategoryTheory.Monad.DistributiveLaw.idRight`,
  `CategoryTheory.Monad.DistributiveLaw.compMonad`,
  `CategoryTheory.Monad.DistributiveLaw.inlMonadHom`,
  `CategoryTheory.Monad.DistributiveLaw.inrMonadHom`.
- `CategoryTheory.Monad.DistributiveLaw.liftedMonad`, `CategoryTheory.Monad.StrictLifting`,
  `CategoryTheory.Monad.DistributiveLaw.equivStrictLifting`,
  `CategoryTheory.Monad.DistributiveLaw.kleisliMonad`, `CategoryTheory.Monad.StrictExtension`,
  `CategoryTheory.Monad.DistributiveLaw.equivStrictExtension`.
- `CategoryTheory.Monad.CompositeAlgebra`,
  `CategoryTheory.Monad.DistributiveLaw.compMonadAlgebraEquivCompositeAlgebra`,
  `CategoryTheory.Monad.DistributiveLaw.compositeAlgebraEquivLiftedAlgebra`,
  `CategoryTheory.Monad.DistributiveLaw.compMonadAlgebraEquivLiftedAlgebra`.

## References

* Chris Purdy, Stefania Damato, *Distributive Laws of Monadic Containers*, arXiv:2503.17191
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.Monad
universe v u

section CompositeMonad
variable {C : Type u} [Category.{v} C]

/-- A Beck distributive law of a monad `S` over a monad `T` on `C` (forming `(S : C ⥤ C) ⋙
(T : C ⥤ C)`, `X ↦ T.obj (S.obj X)`). -/
@[ext] structure DistributiveLaw (S T : Monad C) extends
    ((T : C ⥤ C) ⋙ (S : C ⥤ C) ⟶ (S : C ⥤ C) ⋙ (T : C ⥤ C)) where
  /-- Left unit coherence: `S.η.app (T.obj X) ≫ app X = T.map (S.η.app X)`. -/
  unit_left (X : C) : S.η.app (T.obj X) ≫ app X = T.map (S.η.app X) := by cat_disch
  /-- Right unit coherence: `S.map (T.η.app X) ≫ app X = T.η.app (S.obj X)`. -/
  unit_right (X : C) : S.map (T.η.app X) ≫ app X = T.η.app (S.obj X) := by cat_disch
  /-- Left multiplication coherence for `S.μ`. -/
  mul_left (X : C) :
      S.μ.app (T.obj X) ≫ app X = S.map (app X) ≫ app (S.obj X) ≫ T.map (S.μ.app X) := by cat_disch
  /-- Right multiplication coherence for `T.μ`. -/
  mul_right (X : C) :
      S.map (T.μ.app X) ≫ app X = app (T.obj X) ≫ T.map (app X) ≫ T.μ.app (S.obj X) := by cat_disch

attribute [reassoc (attr := simp)] DistributiveLaw.unit_left DistributiveLaw.unit_right
attribute [reassoc] DistributiveLaw.mul_left DistributiveLaw.mul_right

namespace DistributiveLaw
variable {S T : Monad C}

/-- Componentwise extensionality for Beck distributive laws `l₁ l₂ : DistributiveLaw S T`. -/
@[ext] lemma ext_app {l₁ l₂ : DistributiveLaw S T} (h : ∀ X : C, l₁.app X = l₂.app X) : l₁ = l₂ :=
  DistributiveLaw.ext (funext h)

/-- Naturality of the components of `l : DistributiveLaw S T`. -/
@[reassoc] lemma app_naturality (l : DistributiveLaw S T) ⦃X Y : C⦄ (f : X ⟶ Y) :
    S.map (T.map f) ≫ l.app Y = l.app X ≫ T.map (S.map f) := l.toNatTrans.naturality f

/-- The composite monad on `(S : C ⥤ C) ⋙ (T : C ⥤ C)` (`X ↦ T.obj (S.obj X)`) induced by `l`. -/
@[simps!] def compMonad (l : DistributiveLaw S T) : Monad C where
  toFunctor := (S : C ⥤ C) ⋙ (T : C ⥤ C)
  η := { app X := S.η.app X ≫ T.η.app (S.obj X)
         naturality {_ _} _ := by dsimp; rw [Category.assoc, S.unit_naturality_assoc,
                                    T.unit_naturality] }
  μ := { app X := T.map (l.app (S.obj X)) ≫ T.μ.app (S.obj (S.obj X)) ≫ T.map (S.μ.app X)
         naturality {_ _} _ := by
           dsimp; simp only [Category.assoc]; rw [← (T : C ⥤ C).map_comp_assoc, l.app_naturality,
             (T : C ⥤ C).map_comp_assoc, T.mu_naturality_assoc, ← (T : C ⥤ C).map_comp,
             S.mu_naturality, (T : C ⥤ C).map_comp] }
  left_unit X := by dsimp; simp only [Category.assoc]; rw [← T.unit_naturality_assoc,
    T.left_unit_assoc, l.unit_left_assoc, ← (T : C ⥤ C).map_comp, S.left_unit, (T : C ⥤ C).map_id]
  right_unit X := by dsimp; simp only [Functor.map_comp, Category.assoc]; rw [
    ← (T : C ⥤ C).map_comp_assoc (S.map (T.η.app (S.obj X))), l.unit_right,
    T.right_unit_assoc (S.obj (S.obj X)), ← (T : C ⥤ C).map_comp, S.right_unit, (T : C ⥤ C).map_id]
  assoc X := by
    dsimp; simp only [Functor.map_comp, Category.assoc]
    rw [← (T : C ⥤ C).map_comp_assoc (S.map (T.map (S.μ.app X))), l.app_naturality,
      (T : C ⥤ C).map_comp_assoc, ← (T : C ⥤ C).map_comp_assoc (S.map (T.μ.app (S.obj (S.obj X))))]
    change T.map (S.map (T.map (l.app (S.obj X)))) ≫
      T.map (S.map (T.μ.app (S.obj (S.obj X))) ≫ l.app (S.obj (S.obj X))) ≫ _ = _
    rw [l.mul_right (S.obj (S.obj X))]; simp only [Functor.map_comp, Category.assoc]
    rw [← (T : C ⥤ C).map_comp_assoc (S.map (T.map (l.app (S.obj X)))),
      show S.map (T.map (l.app (S.obj X))) ≫ l.app (T.obj (S.obj (S.obj X))) =
        l.app (S.obj (T.obj (S.obj X))) ≫ T.map (S.map (l.app (S.obj X))) from
        l.app_naturality (l.app (S.obj X)), (T : C ⥤ C).map_comp_assoc]; congr 1
    have hmu1 : T.map (T.map (S.map (S.μ.app X))) ≫ T.μ.app (S.obj (S.obj X)) ≫ T.map (S.μ.app X) =
        T.μ.app (S.obj (S.obj (S.obj X))) ≫ T.map (S.map (S.μ.app X)) ≫ T.map (S.μ.app X) := by
      simpa using T.μ.naturality_assoc (S.map (S.μ.app X)) (T.map (S.μ.app X))
    have hmu2 : T.map (T.map (S.μ.app (S.obj X))) ≫ T.μ.app (S.obj (S.obj X)) ≫ T.map (S.μ.app X) =
        T.μ.app (S.obj (S.obj (S.obj X))) ≫ T.map (S.μ.app (S.obj X)) ≫ T.map (S.μ.app X) := by
      simpa using T.μ.naturality_assoc (S.μ.app (S.obj X)) (T.map (S.μ.app X))
    have hml : T.map (S.μ.app (T.obj (S.obj X))) ≫ T.map (l.app (S.obj X)) ≫
          T.μ.app (S.obj (S.obj X)) ≫ T.map (S.μ.app X) =
        T.map (S.map (l.app (S.obj X))) ≫ T.map (l.app (S.obj (S.obj X))) ≫
          T.map (T.map (S.μ.app (S.obj X))) ≫ T.μ.app (S.obj (S.obj X)) ≫ T.map (S.μ.app X) := by
      rw [← (T : C ⥤ C).map_comp_assoc (S.μ.app (T.obj (S.obj X))), l.mul_left]
      simp only [Functor.map_comp, Category.assoc]
    rw [hmu1, ← Category.assoc (T.map (T.μ.app _)), T.assoc, Category.assoc,
      ← (T : C ⥤ C).map_comp (S.map (S.μ.app X)), S.assoc, (T : C ⥤ C).map_comp, hml, hmu2,
      reassoc_of% (T.μ.naturality (l.app (S.obj (S.obj X)))),
      reassoc_of% (T.μ.naturality (S.map (l.app (S.obj X))))]

attribute [grind =] compMonad_obj compMonad_map compMonad_η_app compMonad_μ_app

/-- Definitional characterization of the underlying endofunctor of `l.compMonad`. -/
lemma compMonad_def (l : DistributiveLaw S T) : (l.compMonad : C ⥤ C) = (S : C ⥤ C) ⋙ (T : C ⥤ C) :=
  rfl

/-- The canonical left monad morphism `S ⟶ l.compMonad` with components `T.η.app (S.obj X)`. -/
def inlMonadHom (l : DistributiveLaw S T) : S ⟶ l.compMonad where
  app X := T.η.app (S.obj X)
  naturality _ _ _ := by dsimp [compMonad]; rw [T.unit_naturality]
  app_η _ := rfl
  app_μ X := by dsimp [compMonad]; simp only [Category.assoc]; rw [← T.unit_naturality_assoc,
                  T.left_unit_assoc, l.unit_right_assoc, ← T.unit_naturality]

/-- Component of `l.inlMonadHom` at `X : C`. -/
@[simp, grind =] lemma inlMonadHom_app (l : DistributiveLaw S T) (X : C) :
    l.inlMonadHom.app X = T.η.app (S.obj X) := rfl

/-- Natural-transformation formula for `l.inlMonadHom` as `(S : C ⥤ C).rightUnitor.inv` followed by
`Functor.whiskerLeft (S : C ⥤ C) T.η`. -/
lemma inlMonadHom_def (l : DistributiveLaw S T) :
    l.inlMonadHom.toNatTrans =
      (S : C ⥤ C).rightUnitor.inv ≫ Functor.whiskerLeft (S : C ⥤ C) T.η ≫
        eqToHom l.compMonad_def.symm := by
  ext X; simp [compMonad_def]

/-- The canonical right monad morphism `T ⟶ l.compMonad` with components `T.map (S.η.app X)`. -/
def inrMonadHom (l : DistributiveLaw S T) : T ⟶ l.compMonad where
  app X := T.map (S.η.app X)
  naturality _ _ _ := by
    dsimp [compMonad]; rw [← (T : C ⥤ C).map_comp, S.unit_naturality, (T : C ⥤ C).map_comp]
  app_η _ := by dsimp [compMonad]; rw [T.unit_naturality]
  app_μ X := by
    dsimp [compMonad]; simp only [Category.assoc]
    rw [← (T : C ⥤ C).map_comp_assoc (S.η.app (T.obj (S.obj X))), l.unit_left,
      ← (T : C ⥤ C).map_comp_assoc (T.map (S.η.app X)), ← (T : C ⥤ C).map_comp,
      show S.η.app X ≫ S.η.app (S.obj X) = S.η.app X ≫ S.map (S.η.app X) by
        simpa using S.η.naturality (S.η.app X),
      (T : C ⥤ C).map_comp, (T : C ⥤ C).map_comp, Category.assoc, T.mu_naturality_assoc,
      ← (T : C ⥤ C).map_comp, S.right_unit, (T : C ⥤ C).map_id, Category.comp_id, ← T.mu_naturality]

/-- Component of `l.inrMonadHom` at `X : C`. -/
@[simp, grind =] lemma inrMonadHom_app (l : DistributiveLaw S T) (X : C) :
    l.inrMonadHom.app X = T.map (S.η.app X) := rfl

/-- Natural-transformation formula for `l.inrMonadHom` as `(T : C ⥤ C).leftUnitor.inv` followed by
`Functor.whiskerRight S.η (T : C ⥤ C)`. -/
lemma inrMonadHom_def (l : DistributiveLaw S T) :
    l.inrMonadHom.toNatTrans =
      (T : C ⥤ C).leftUnitor.inv ≫ Functor.whiskerRight S.η (T : C ⥤ C) ≫
        eqToHom l.compMonad_def.symm := by
  ext X; simp [compMonad_def]

/-- First middle-law recovery identity recovering `l.app X` from `l.compMonad.μ`. -/
theorem map_inrMonadHom_inlMonadHom_μ (l : DistributiveLaw S T) (X : C) :
    S.map (l.inrMonadHom.app X) ≫ l.inlMonadHom.app (T.obj (S.obj X)) ≫
      l.compMonad.μ.app X = l.app X := by
  dsimp [compMonad, inlMonadHom, inrMonadHom]; rw [← T.unit_naturality_assoc, T.left_unit_assoc,
    l.app_naturality_assoc, ← (T : C ⥤ C).map_comp, S.right_unit, (T : C ⥤ C).map_id,
    Category.comp_id]

/-- Second middle-law identity in composite order. -/
theorem map_inlMonadHom_inrMonadHom_μ (l : DistributiveLaw S T) (X : C) :
    T.map (l.inlMonadHom.app X) ≫ l.inrMonadHom.app (T.obj (S.obj X)) ≫
      l.compMonad.μ.app X = 𝟙 (T.obj (S.obj X)) := by
  dsimp [compMonad, inlMonadHom, inrMonadHom]; rw [← (T : C ⥤ C).map_comp_assoc
    (S.η.app (T.obj (S.obj X))), l.unit_left, ← (T : C ⥤ C).map_comp_assoc (T.η.app (S.obj X)),
    ← T.unit_naturality, (T : C ⥤ C).map_comp_assoc, T.right_unit_assoc (S.obj (S.obj X)),
    ← (T : C ⥤ C).map_comp, S.left_unit]; exact (T : C ⥤ C).map_id (S.obj X)
end DistributiveLaw
end CompositeMonad

section StrictLifting
variable {C : Type u} [Category.{v} C]

namespace DistributiveLaw
variable {S T : Monad C}

/-- The strict lifting of `T` to a monad on `S.Algebra` induced by `l : DistributiveLaw S T`. -/
@[simps!] def liftedMonad (l : DistributiveLaw S T) : Monad S.Algebra where
  toFunctor :=
    { obj A := { A := T.obj A.A, a := l.app A.A ≫ T.map A.a
                 unit := by rw [l.unit_left_assoc, ← (T : C ⥤ C).map_comp, A.unit,
                              (T : C ⥤ C).map_id]
                 assoc := by rw [l.mul_left_assoc, ← (T : C ⥤ C).map_comp, A.assoc,
                               (T : C ⥤ C).map_comp, (S : C ⥤ C).map_comp, Category.assoc,
                               l.app_naturality_assoc] }
      map f := { f := T.map f.f, h := by dsimp; rw [l.app_naturality_assoc, ← (T : C ⥤ C).map_comp,
                                           f.h, (T : C ⥤ C).map_comp, Category.assoc] }
      map_id A := by ext; exact (T : C ⥤ C).map_id A.A
      map_comp f g := by ext; exact (T : C ⥤ C).map_comp f.f g.f }
  η := { app A := { f := T.η.app A.A, h := by dsimp; rw [l.unit_right_assoc, ← T.unit_naturality] }
         naturality _ _ f := by ext; exact T.η.naturality f.f }
  μ := { app A := { f := T.μ.app A.A, h := by dsimp; rw [l.mul_right_assoc, ← T.mu_naturality,
                      (T : C ⥤ C).map_comp, Category.assoc, Category.assoc] }
         naturality _ _ f := by ext; exact T.μ.naturality f.f }
  assoc A := by ext; exact T.assoc A.A
  left_unit A := by ext; exact T.left_unit A.A
  right_unit A := by ext; exact T.right_unit A.A
attribute [grind =] liftedMonad_obj_A liftedMonad_obj_a liftedMonad_map_f liftedMonad_η_app_f
  liftedMonad_μ_app_f
/-- The lifted monad `l.liftedMonad` on `S.Algebra` commutes strictly with `S.forget`. -/
theorem liftedMonad_comp_forget (l : DistributiveLaw S T) :
    (l.liftedMonad : S.Algebra ⥤ S.Algebra) ⋙ S.forget = S.forget ⋙ (T : C ⥤ C) := rfl
end DistributiveLaw

/-- A strict lifting of a monad `T` to `S.Algebra` agreeing strictly with `T` over `S.forget`. -/
@[ext] structure StrictLifting (S T : Monad C) where
  /-- The lifted `S`-algebra structure morphism on `T.obj A.A` for each `A : S.Algebra`. -/
  str (A : S.Algebra) : S.obj (T.obj A.A) ⟶ T.obj A.A
  /-- `S`-algebra unit law for `str A`. -/
  str_unit (A : S.Algebra) : S.η.app (T.obj A.A) ≫ str A = 𝟙 (T.obj A.A) := by cat_disch
  /-- `S`-algebra associativity law for `str A`. -/
  str_assoc (A : S.Algebra) : S.μ.app (T.obj A.A) ≫ str A = S.map (str A) ≫ str A := by cat_disch
  /-- Compatibility of `str` with `S`-algebra morphisms `f : A ⟶ B` via `T.map f.f`. -/
  str_hom {A B : S.Algebra} (f : A ⟶ B) :
      S.map (T.map f.f) ≫ str B = str A ≫ T.map f.f := by cat_disch
  /-- Compatibility of `str` with `T.η.app A.A`. -/
  str_η (A : S.Algebra) : S.map (T.η.app A.A) ≫ str A = A.a ≫ T.η.app A.A := by cat_disch
  /-- Compatibility of `str` with `T.μ.app A.A`. -/
  str_μ (A : S.Algebra) : S.map (T.μ.app A.A) ≫ str A =
      str { A := T.obj A.A, a := str A, unit := str_unit A, assoc := str_assoc A } ≫
        T.μ.app A.A := by cat_disch

namespace StrictLifting
variable {S T : Monad C}

/-- Extensionality for strict liftings `L₁ L₂ : StrictLifting S T` via their structure maps. -/
@[ext] lemma ext_str {L₁ L₂ : StrictLifting S T} (h : ∀ A : S.Algebra, L₁.str A = L₂.str A) :
    L₁ = L₂ := StrictLifting.ext (funext h)

/-- The monad on `S.Algebra` associated to `L : StrictLifting S T`. -/
@[simps!] def toMonad (L : StrictLifting S T) : Monad S.Algebra where
  toFunctor := { obj A := { A := T.obj A.A, a := L.str A, unit := L.str_unit A,
                            assoc := L.str_assoc A }
                 map f := { f := T.map f.f, h := L.str_hom f }
                 map_id A := by ext; exact (T : C ⥤ C).map_id A.A
                 map_comp f g := by ext; exact (T : C ⥤ C).map_comp f.f g.f }
  η := { app A := { f := T.η.app A.A, h := L.str_η A }
         naturality _ _ f := by ext; exact T.η.naturality f.f }
  μ := { app A := { f := T.μ.app A.A, h := L.str_μ A }
         naturality _ _ f := by ext; exact T.μ.naturality f.f }
  assoc A := by ext; exact T.assoc A.A
  left_unit A := by ext; exact T.left_unit A.A
  right_unit A := by ext; exact T.right_unit A.A
attribute [grind =] toMonad_obj_A toMonad_obj_a toMonad_map_f toMonad_η_app_f toMonad_μ_app_f
/-- The monad `L.toMonad` commutes strictly with `S.forget`. -/
theorem toMonad_comp_forget (L : StrictLifting S T) :
    (L.toMonad : S.Algebra ⥤ S.Algebra) ⋙ S.forget = S.forget ⋙ (T : C ⥤ C) := rfl

/-- Construct a `StrictLifting S T` from any `M : Monad S.Algebra` agreeing with `T`. -/
def ofMonad (M : Monad S.Algebra) (hobj : ∀ A : S.Algebra, (M.obj A).A = T.obj A.A)
    (hmap : ∀ {A B : S.Algebra} (f : A ⟶ B),
      eqToHom (hobj A).symm ≫ (M.map f).f ≫ eqToHom (hobj B) = T.map f.f)
    (hη : ∀ A : S.Algebra, (M.η.app A).f ≫ eqToHom (hobj A) = T.η.app A.A)
    (hμ : ∀ A : S.Algebra, eqToHom ((hobj (M.obj A)).trans (congrArg T.obj (hobj A))).symm ≫
      (M.μ.app A).f ≫ eqToHom (hobj A) = T.μ.app A.A) : StrictLifting S T :=
  have hsAlg {B : S.Algebra} {X : C} (h : B.A = X) :
      S.η.app X ≫ (S.map (eqToHom h.symm) ≫ B.a ≫ eqToHom h) = 𝟙 X ∧
        S.μ.app X ≫ (S.map (eqToHom h.symm) ≫ B.a ≫ eqToHom h) =
          S.map (S.map (eqToHom h.symm) ≫ B.a ≫ eqToHom h) ≫
            (S.map (eqToHom h.symm) ≫ B.a ≫ eqToHom h) := by subst h; simp [B.unit, B.assoc]
  have hsHom {A₁ A₂ B₁ B₂ : C} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂)
      {a₁ : S.obj A₁ ⟶ A₁} {a₂ : S.obj A₂ ⟶ A₂} {f : A₁ ⟶ A₂} {g : B₁ ⟶ B₂}
      (hf : S.map f ≫ a₂ = a₁ ≫ f) (hg : eqToHom h₁.symm ≫ f ≫ eqToHom h₂ = g) :
      S.map g ≫ (S.map (eqToHom h₂.symm) ≫ a₂ ≫ eqToHom h₂) =
        (S.map (eqToHom h₁.symm) ≫ a₁ ≫ eqToHom h₁) ≫ g := by
    subst h₁; subst h₂; subst hg; simpa using hf
  { str A := S.map (eqToHom (hobj A).symm) ≫ (M.obj A).a ≫ eqToHom (hobj A)
    str_unit A := (hsAlg (hobj A)).1
    str_assoc A := (hsAlg (hobj A)).2
    str_hom f := hsHom (hobj _) (hobj _) (M.map f).h (hmap f)
    str_η A := by simpa using hsHom rfl (hobj A) (M.η.app A).h
                    (by rw [eqToHom_refl, Category.id_comp, hη A])
    str_μ A := by
      let B₀ : S.Algebra :=
        { A := T.obj A.A, a := S.map (eqToHom (hobj A).symm) ≫ (M.obj A).a ≫ eqToHom (hobj A),
          unit := (hsAlg (hobj A)).1, assoc := (hsAlg (hobj A)).2 }
      let φ : B₀ ⟶ M.obj A :=
        { f := eqToHom (hobj A).symm
          h := by dsimp [B₀]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl,
                    Category.comp_id] }
      have hMφ := (M.map φ).h
      have hm := hmap φ; dsimp [φ] at hm; rw [eqToHom_map (T : C ⥤ C) (hobj A).symm] at hm
      let p2 := (hobj (M.obj A)).trans (congrArg T.obj (hobj A))
      have hφ : (M.map φ).f = eqToHom ((hobj B₀).trans p2.symm) := by
        calc (M.map φ).f = eqToHom (hobj B₀) ≫ (eqToHom (hobj B₀).symm ≫ (M.map φ).f ≫
                eqToHom (hobj (M.obj A))) ≫ eqToHom (hobj (M.obj A)).symm := by simp
          _ = _ := by rw [hm]; simp only [eqToHom_trans]
      rw [hφ] at hMφ
      have hB₀ : (M.obj B₀).A = T.obj (T.obj A.A) := hobj B₀
      have hB : S.map (eqToHom hB₀.symm) ≫ (M.obj B₀).a ≫ eqToHom hB₀ =
          S.map (eqToHom p2.symm) ≫ (M.obj (M.obj A)).a ≫ eqToHom p2 := by
        simpa using (hsHom hB₀ p2 hMφ (g := 𝟙 (T.obj (T.obj A.A))) (by simp)).symm
      change S.map (T.μ.app A.A) ≫ _ = (S.map (eqToHom (hobj B₀).symm) ≫ (M.obj B₀).a ≫
        eqToHom (hobj B₀)) ≫ T.μ.app A.A
      rw [hB]; exact hsHom p2 (hobj A) (M.μ.app A).h (hμ A) }

/-- Reconstructing a strict lifting via `ofMonad` from `L.toMonad` recovers `L`. -/
@[simp, grind =] lemma ofMonad_toMonad (L : StrictLifting S T) :
    ofMonad L.toMonad (fun _ ↦ rfl)
      (fun f ↦ (Category.id_comp _).trans (Category.comp_id (T.map f.f)))
      (fun A ↦ Category.comp_id (T.η.app A.A))
      (fun A ↦ (Category.id_comp _).trans (Category.comp_id (T.μ.app A.A))) = L := by
  ext A; change S.map (eqToHom rfl) ≫ L.str A ≫ eqToHom rfl = L.str A
  rw [eqToHom_refl, (S : C ⥤ C).map_id, Category.id_comp, Category.comp_id]

private lemma str_eq_free (L : StrictLifting S T) (B : S.Algebra) :
    L.str B = S.map (T.map (S.η.app B.A)) ≫ L.str (S.free.obj B.A) ≫ T.map B.a := by
  let hb : S.free.obj B.A ⟶ B := { f := B.a, h := B.assoc.symm }
  have hid : S.map (T.map (S.η.app B.A ≫ B.a)) = 𝟙 (S.obj (T.obj B.A)) := by
    rw [B.unit]; change S.map ((T : C ⥤ C).map (𝟙 B.A)) = 𝟙 _
    rw [(T : C ⥤ C).map_id, (S : C ⥤ C).map_id]
  calc L.str B = S.map (T.map (S.η.app B.A ≫ B.a)) ≫ L.str B := by
        rw [hid]; exact (Category.id_comp _).symm
    _ = S.map (T.map (S.η.app B.A)) ≫ L.str (S.free.obj B.A) ≫ T.map B.a := by
        rw [(T : C ⥤ C).map_comp, (S : C ⥤ C).map_comp, Category.assoc, L.str_hom hb]
end StrictLifting

namespace DistributiveLaw
variable {S T : Monad C}

/-- Beck's bijection between `DistributiveLaw S T` and `StrictLifting S T`. -/
def equivStrictLifting : DistributiveLaw S T ≃ StrictLifting S T where
  toFun l := { str A := l.app A.A ≫ T.map A.a, str_unit A := (l.liftedMonad.obj A).unit
               str_assoc A := (l.liftedMonad.obj A).assoc, str_hom f := (l.liftedMonad.map f).h
               str_η A := (l.liftedMonad.η.app A).h, str_μ A := (l.liftedMonad.μ.app A).h }
  invFun L :=
    { app X := S.map (T.map (S.η.app X)) ≫ L.str (S.free.obj X)
      naturality {X Y} f := by
        dsimp; have hf : S.map (T.map (S.map f)) ≫ L.str (S.free.obj Y) =
            L.str (S.free.obj X) ≫ T.map (S.map f) := L.str_hom (S.free.map f)
        rw [← (S : C ⥤ C).map_comp_assoc, ← (T : C ⥤ C).map_comp, S.unit_naturality,
          (T : C ⥤ C).map_comp, (S : C ⥤ C).map_comp, Category.assoc, hf, Category.assoc]
      unit_left X := by
        have hnat : S.η.app (T.obj X) ≫ S.map (T.map (S.η.app X)) =
            T.map (S.η.app X) ≫ S.η.app (T.obj (S.obj X)) :=
          (Monad.unit_naturality C S (T.map (S.η.app X))).symm
        have hunit : S.η.app (T.obj (S.obj X)) ≫ L.str (S.free.obj X) = 𝟙 (T.obj (S.obj X)) :=
          L.str_unit (S.free.obj X)
        rw [← Category.assoc, hnat, Category.assoc, hunit, Category.comp_id]
      unit_right X := by
        have hη : S.map (T.η.app (S.obj X)) ≫ L.str (S.free.obj X) =
            S.μ.app X ≫ T.η.app (S.obj X) := L.str_η (S.free.obj X)
        rw [← (S : C ⥤ C).map_comp_assoc, ← T.unit_naturality, (S : C ⥤ C).map_comp,
          Category.assoc, hη, S.right_unit_assoc X]
      mul_left X := by
        rw [← S.mu_naturality_assoc]
        have hassoc : S.μ.app (T.obj (S.obj X)) ≫ L.str (S.free.obj X) =
            S.map (L.str (S.free.obj X)) ≫ L.str (S.free.obj X) := L.str_assoc (S.free.obj X)
        have hfree : L.str (S.free.obj X) = S.map (T.map (S.η.app (S.obj X))) ≫
            L.str (S.free.obj (S.obj X)) ≫ T.map (S.μ.app X) :=
          StrictLifting.str_eq_free L (S.free.obj X)
        calc S.map (S.map (T.map (S.η.app X))) ≫ S.μ.app (T.obj (S.obj X)) ≫ L.str (S.free.obj X)
            = (S.map (S.map (T.map (S.η.app X))) ≫ S.map (L.str (S.free.obj X))) ≫
                (S.map (T.map (S.η.app (S.obj X))) ≫ L.str (S.free.obj (S.obj X)) ≫
                  T.map (S.μ.app X)) := by
              rw [hassoc, ← Category.assoc]
              exact congrArg
                ((S.map (S.map (T.map (S.η.app X))) ≫ S.map (L.str (S.free.obj X))) ≫ ·) hfree
          _ = _ := by simp only [(S : C ⥤ C).map_comp, Category.assoc]
      mul_right X := by
        rw [← (S : C ⥤ C).map_comp_assoc, ← T.mu_naturality, (S : C ⥤ C).map_comp, Category.assoc]
        let B₀ : S.Algebra :=
          { A := T.obj (S.obj X), a := L.str (S.free.obj X),
            unit := L.str_unit (S.free.obj X), assoc := L.str_assoc (S.free.obj X) }
        rw [show S.map (T.μ.app (S.obj X)) ≫ L.str (S.free.obj X) = L.str B₀ ≫ T.μ.app (S.obj X)
          from L.str_μ (S.free.obj X), StrictLifting.str_eq_free L B₀]; dsimp [B₀]
        have hf : S.map (T.map (S.map (T.map (S.η.app X)))) ≫ L.str (S.free.obj (T.obj (S.obj X))) =
            L.str (S.free.obj (T.obj X)) ≫ T.map (S.map (T.map (S.η.app X))) :=
          L.str_hom (S.free.map (T.map (S.η.app X)))
        have hu : T.map (S.η.app X) ≫ S.η.app (T.obj (S.obj X)) =
            S.η.app (T.obj X) ≫ S.map (T.map (S.η.app X)) :=
          Monad.unit_naturality C S (T.map (S.η.app X))
        have hnat : S.map (T.map (T.map (S.η.app X))) ≫
              S.map (T.map (S.η.app (T.obj (S.obj X)))) ≫ L.str (S.free.obj (T.obj (S.obj X))) =
            S.map (T.map (S.η.app (T.obj X))) ≫ L.str (S.free.obj (T.obj X)) ≫
              T.map (S.map (T.map (S.η.app X))) := by
          rw [← (S : C ⥤ C).map_comp_assoc, ← (T : C ⥤ C).map_comp, hu, (T : C ⥤ C).map_comp,
            (S : C ⥤ C).map_comp, Category.assoc, hf]
        calc S.map (T.map (T.map (S.η.app X))) ≫ (S.map (T.map (S.η.app (T.obj (S.obj X)))) ≫
                L.str (S.free.obj (T.obj (S.obj X))) ≫ T.map (L.str (S.free.obj X))) ≫
              T.μ.app (S.obj X)
            = (S.map (T.map (T.map (S.η.app X))) ≫ S.map (T.map (S.η.app (T.obj (S.obj X)))) ≫
                L.str (S.free.obj (T.obj (S.obj X)))) ≫ T.map (L.str (S.free.obj X)) ≫
                T.μ.app (S.obj X) := by simp only [Category.assoc]
          _ = _ := by rw [hnat]; simp only [(T : C ⥤ C).map_comp, Category.assoc] }
  left_inv l := by ext X; dsimp; rw [l.app_naturality_assoc, ← (T : C ⥤ C).map_comp, S.right_unit,
                     (T : C ⥤ C).map_id, Category.comp_id]
  right_inv L := by ext A; dsimp; rw [Category.assoc, ← StrictLifting.str_eq_free L A]

/-- Structure map of the strict lifting associated to `l : DistributiveLaw S T`. -/
@[simp, grind =] lemma equivStrictLifting_apply_str (l : DistributiveLaw S T) (A : S.Algebra) :
    (equivStrictLifting l).str A = l.app A.A ≫ T.map A.a := rfl

/-- The monad of `equivStrictLifting l` agrees definitionally with `l.liftedMonad`. -/
@[simp, grind =] lemma equivStrictLifting_apply_toMonad (l : DistributiveLaw S T) :
    (equivStrictLifting l).toMonad = l.liftedMonad := rfl

/-- Component of the distributive law recovered from a strict lifting `L : StrictLifting S T`. -/
@[simp, grind =] lemma equivStrictLifting_symm_apply_app (L : StrictLifting S T) (X : C) :
    (equivStrictLifting.symm L).app X = S.map (T.map (S.η.app X)) ≫ L.str (S.free.obj X) := rfl
end DistributiveLaw
end StrictLifting

section StrictExtension
variable {C : Type u} [Category.{v} C]

/-- A strict extension of a monad `S` to `Kleisli T` commuting strictly with `toKleisli T`. -/
@[ext] structure StrictExtension (S T : Monad C) where
  /-- Action of the extended monad on Kleisli morphisms `f : X ⟶ T.obj Y`. -/
  kmap {X Y : C} (f : X ⟶ T.obj Y) : S.obj X ⟶ T.obj (S.obj Y)
  /-- Preservation of Kleisli identities `T.η.app X`. -/
  kmap_id (X : C) : kmap (T.η.app X) = T.η.app (S.obj X) := by cat_disch
  /-- Preservation of Kleisli composition `f ≫ T.map g ≫ T.μ.app Z`. -/
  kmap_comp {X Y Z : C} (f : X ⟶ T.obj Y) (g : Y ⟶ T.obj Z) :
      kmap (f ≫ T.map g ≫ T.μ.app Z) = kmap f ≫ T.map (kmap g) ≫ T.μ.app (S.obj Z) := by cat_disch
  /-- Strict commutation with `toKleisli T` on base morphisms `u : X ⟶ Y`. -/
  kmap_pure {X Y : C} (u : X ⟶ Y) :
      kmap (u ≫ T.η.app Y) = S.map u ≫ T.η.app (S.obj Y) := by cat_disch
  /-- Kleisli naturality of the lifted unit `toKleisli.map (S.η.app X)`. -/
  kmap_η {X Y : C} (f : X ⟶ T.obj Y) : S.η.app X ≫ kmap f = f ≫ T.map (S.η.app Y) := by cat_disch
  /-- Kleisli naturality of the lifted multiplication `toKleisli.map (S.μ.app X)`. -/
  kmap_μ {X Y : C} (f : X ⟶ T.obj Y) :
      S.μ.app X ≫ kmap f = kmap (kmap f) ≫ T.map (S.μ.app Y) := by cat_disch

namespace StrictExtension
variable {S T : Monad C}

/-- Extensionality for strict extensions `E₁ E₂ : StrictExtension S T` via their Kleisli action. -/
@[ext] lemma ext_kmap {E₁ E₂ : StrictExtension S T}
    (h : ∀ {X Y : C} (f : X ⟶ T.obj Y), E₁.kmap f = E₂.kmap f) : E₁ = E₂ := by ext X Y f; exact h f

private lemma kleisli_nat_cancel {X Y : C} (g : S.obj X ⟶ T.obj (S.obj Y)) :
    T.η.app (S.obj X) ≫ T.map g ≫ T.μ.app (S.obj Y) = g := by
  rw [← Category.assoc, (Monad.unit_naturality C T g).symm, Category.assoc, T.left_unit,
    Category.comp_id]

private lemma pure_μ_comp {X Y : C} (u : X ⟶ S.obj (S.obj Y)) :
    (u ≫ T.η.app (S.obj (S.obj Y))) ≫ T.map (S.μ.app Y ≫ T.η.app (S.obj Y)) ≫ T.μ.app (S.obj Y) =
      (u ≫ S.μ.app Y) ≫ T.η.app (S.obj Y) := by
  simp only [(T : C ⥤ C).map_comp, Category.assoc]
  have hn : T.η.app (S.obj (S.obj Y)) ≫ T.map (S.μ.app Y) = S.μ.app Y ≫ T.η.app (S.obj Y) :=
    (Monad.unit_naturality C T (S.μ.app Y)).symm
  rw [T.right_unit, Category.comp_id, hn]

/-- The monad on `Kleisli T` associated to a strict extension `E : StrictExtension S T`. -/
def toMonad (E : StrictExtension S T) : Monad (Kleisli T) where
  toFunctor := { obj X := .mk T (S.obj X.of), map {_ _} f := .mk (E.kmap f.of)
                 map_id X := by ext; exact E.kmap_id X.of
                 map_comp f g := by ext; exact E.kmap_comp f.of g.of }
  η := { app X := (Kleisli.Adjunction.toKleisli T).map (S.η.app X.of)
         naturality {_ _} f := by ext; dsimp; simp only [(T : C ⥤ C).map_comp, Category.assoc]; rw [
           T.right_unit, Category.comp_id, kleisli_nat_cancel, E.kmap_η] }
  μ := { app X := (Kleisli.Adjunction.toKleisli T).map (S.μ.app X.of)
         naturality {_ _} f := by ext; dsimp; simp only [(T : C ⥤ C).map_comp, Category.assoc]; rw [
           T.right_unit, Category.comp_id, kleisli_nat_cancel, E.kmap_μ] }
  assoc X := by ext; dsimp; rw [E.kmap_pure, pure_μ_comp, pure_μ_comp, S.assoc]
  left_unit X := by ext; dsimp; rw [pure_μ_comp, S.left_unit, Category.id_comp]
  right_unit X := by ext; dsimp; rw [E.kmap_pure, pure_μ_comp, S.right_unit, Category.id_comp]

/-- Underlying object of `E.toMonad.obj X` in `C`. -/
@[simp, grind =] lemma toMonad_obj_of (E : StrictExtension S T) (X : Kleisli T) :
    (E.toMonad.obj X).of = S.obj X.of := rfl

/-- Underlying morphism of `E.toMonad.map f` in `C`. -/
@[simp, grind =] lemma toMonad_map_of (E : StrictExtension S T) {X Y : Kleisli T} (f : X ⟶ Y) :
    (E.toMonad.map f).of = E.kmap f.of := rfl

/-- Underlying morphism of the unit component `E.toMonad.η.app X` in `C`. -/
@[simp, grind =] lemma toMonad_η_app_of (E : StrictExtension S T) (X : Kleisli T) :
    (E.toMonad.η.app X).of = S.η.app X.of ≫ T.η.app (S.obj X.of) := rfl

/-- Underlying morphism of the multiplication component `E.toMonad.μ.app X` in `C`. -/
@[simp, grind =] lemma toMonad_μ_app_of (E : StrictExtension S T) (X : Kleisli T) :
    (E.toMonad.μ.app X).of = S.μ.app X.of ≫ T.η.app (S.obj X.of) := rfl

/-- Strict equality of functors `toKleisli T ⋙ E.toMonad = S ⋙ toKleisli T`. -/
theorem toKleisli_comp_toMonad (E : StrictExtension S T) :
    Kleisli.Adjunction.toKleisli T ⋙ (E.toMonad : Kleisli T ⥤ Kleisli T) =
      (S : C ⥤ C) ⋙ Kleisli.Adjunction.toKleisli T := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  let g : Kleisli.mk T (S.obj X) ⟶ Kleisli.mk T (S.obj Y) :=
    (Kleisli.Adjunction.toKleisli T).map (S.map f)
  change (Kleisli.Hom.mk (E.kmap (f ≫ T.η.app Y)) :
      Kleisli.mk T (S.obj X) ⟶ Kleisli.mk T (S.obj Y)) =
    𝟙 (Kleisli.mk T (S.obj X)) ≫ g ≫ 𝟙 (Kleisli.mk T (S.obj Y))
  rw [Category.id_comp, Category.comp_id]; exact Kleisli.Hom.ext (E.kmap_pure f)

private lemma kmap_eq_id (E : StrictExtension S T) {X Y : C} (f : X ⟶ T.obj Y) :
    E.kmap f = S.map f ≫ E.kmap (𝟙 (T.obj Y)) := by
  calc E.kmap f = E.kmap ((f ≫ T.η.app (T.obj Y)) ≫ T.map (𝟙 (T.obj Y)) ≫ T.μ.app Y) := by
        rw [(T : C ⥤ C).map_id, Category.id_comp, Category.assoc, T.left_unit, Category.comp_id]
    _ = S.map f ≫ E.kmap (𝟙 (T.obj Y)) := by
        rw [E.kmap_comp, E.kmap_pure, Category.assoc, kleisli_nat_cancel]
end StrictExtension

namespace DistributiveLaw
variable {S T : Monad C}

/-- Beck's bijection between `DistributiveLaw S T` and `StrictExtension S T`. -/
@[simps] def equivStrictExtension : DistributiveLaw S T ≃ StrictExtension S T where
  toFun l :=
    { kmap {_ Y} f := S.map f ≫ l.app Y, kmap_id X := l.unit_right X
      kmap_comp {_ _ _} _ _ := by
        simp only [(S : C ⥤ C).map_comp, (T : C ⥤ C).map_comp, Category.assoc]
        rw [l.mul_right, l.app_naturality_assoc]
      kmap_pure {_ _} _ := by rw [(S : C ⥤ C).map_comp, Category.assoc, l.unit_right]
      kmap_η {X _} f := by
        rw [← Category.assoc, ← Monad.unit_naturality C S f, Category.assoc, l.unit_left]
      kmap_μ {_ _} _ := by
        rw [← S.mu_naturality_assoc, l.mul_left]; simp only [(S : C ⥤ C).map_comp, Category.assoc] }
  invFun E :=
    { app X := E.kmap (𝟙 (T.obj X))
      naturality {X Y} f := by
        dsimp; rw [← StrictExtension.kmap_eq_id E (T.map f)]
        calc E.kmap (T.map f) = E.kmap (𝟙 (T.obj X) ≫ T.map (f ≫ T.η.app Y) ≫ T.μ.app Y) := by
              rw [Category.id_comp, (T : C ⥤ C).map_comp, Category.assoc, T.right_unit,
                Category.comp_id]
          _ = E.kmap (𝟙 (T.obj X)) ≫ T.map (S.map f) := by
              rw [E.kmap_comp, E.kmap_pure, (T : C ⥤ C).map_comp, Category.assoc, T.right_unit,
                Category.comp_id]
      unit_left X := by simpa only [Category.id_comp] using E.kmap_η (𝟙 (T.obj X))
      unit_right X := by rw [← StrictExtension.kmap_eq_id E (T.η.app X), E.kmap_id]
      mul_left X := by rw [E.kmap_μ (𝟙 (T.obj X)),
                         StrictExtension.kmap_eq_id E (E.kmap (𝟙 (T.obj X))), Category.assoc]
      mul_right X := by
        rw [← StrictExtension.kmap_eq_id E (T.μ.app X), ← E.kmap_comp]
        rw [(T : C ⥤ C).map_id, Category.id_comp, Category.id_comp] }
  left_inv l := by ext X; dsimp; rw [(S : C ⥤ C).map_id, Category.id_comp]
  right_inv E := by ext X Y f; exact (StrictExtension.kmap_eq_id E f).symm
attribute [grind =] equivStrictExtension_apply_kmap equivStrictExtension_symm_apply_app

/-- The strict extension of `S` to a monad on `Kleisli T` induced by `l : DistributiveLaw S T`. -/
def kleisliMonad (l : DistributiveLaw S T) : Monad (Kleisli T) := (equivStrictExtension l).toMonad

/-- Underlying object of `l.kleisliMonad.obj X` in `C`. -/
@[simp, grind =] lemma kleisliMonad_obj_of (l : DistributiveLaw S T) (X : Kleisli T) :
    (l.kleisliMonad.obj X).of = S.obj X.of := rfl

/-- Underlying morphism of `l.kleisliMonad.map f` in `C`. -/
@[simp, grind =] lemma kleisliMonad_map_of (l : DistributiveLaw S T) {X Y : Kleisli T} (f : X ⟶ Y) :
    (l.kleisliMonad.map f).of = S.map f.of ≫ l.app Y.of := rfl

/-- Underlying morphism of the unit component `l.kleisliMonad.η.app X` in `C`. -/
@[simp, grind =] lemma kleisliMonad_η_app_of (l : DistributiveLaw S T) (X : Kleisli T) :
    (l.kleisliMonad.η.app X).of = S.η.app X.of ≫ T.η.app (S.obj X.of) := rfl

/-- Underlying morphism of the multiplication component `l.kleisliMonad.μ.app X` in `C`. -/
@[simp, grind =] lemma kleisliMonad_μ_app_of (l : DistributiveLaw S T) (X : Kleisli T) :
    (l.kleisliMonad.μ.app X).of = S.μ.app X.of ≫ T.η.app (S.obj X.of) := rfl

/-- Strict equality on objects `(toKleisli T ⋙ l.kleisliMonad).obj = (S ⋙ toKleisli T).obj`. -/
theorem toKleisli_comp_kleisliMonad_obj (l : DistributiveLaw S T) :
    (Kleisli.Adjunction.toKleisli T ⋙ (l.kleisliMonad : Kleisli T ⥤ Kleisli T)).obj =
      ((S : C ⥤ C) ⋙ Kleisli.Adjunction.toKleisli T).obj := rfl

/-- Strict equality of functors `toKleisli T ⋙ l.kleisliMonad = S ⋙ toKleisli T`. -/
theorem toKleisli_comp_kleisliMonad (l : DistributiveLaw S T) :
    Kleisli.Adjunction.toKleisli T ⋙ (l.kleisliMonad : Kleisli T ⥤ Kleisli T) =
      (S : C ⥤ C) ⋙ Kleisli.Adjunction.toKleisli T :=
  (equivStrictExtension l).toKleisli_comp_toMonad
end DistributiveLaw
end StrictExtension

section CompositeAlgebras
variable {C : Type u} [Category.{v} C] {S T : Monad C}

/-- A distributive-compatible `(S, T)`-algebra for `l : DistributiveLaw S T` satisfying the
pentagon law `l.app A ≫ T.map sAlg ≫ tAlg = S.map tAlg ≫ sAlg`. -/
structure CompositeAlgebra (l : DistributiveLaw S T) : Type max u v where
  /-- The underlying object in `C`. -/
  A : C
  /-- The `S`-algebra structure morphism `S.obj A ⟶ A`. -/
  sAlg : S.obj A ⟶ A
  /-- The `T`-algebra structure morphism `T.obj A ⟶ A`. -/
  tAlg : T.obj A ⟶ A
  /-- Unit law for `sAlg`. -/
  s_unit : S.η.app A ≫ sAlg = 𝟙 A := by cat_disch
  /-- Associativity law for `sAlg`. -/
  s_assoc : S.μ.app A ≫ sAlg = S.map sAlg ≫ sAlg := by cat_disch
  /-- Unit law for `tAlg`. -/
  t_unit : T.η.app A ≫ tAlg = 𝟙 A := by cat_disch
  /-- Associativity law for `tAlg`. -/
  t_assoc : T.μ.app A ≫ tAlg = T.map tAlg ≫ tAlg := by cat_disch
  /-- Pentagonal distributive compatibility between `sAlg`, `tAlg`, and `l.app A`. -/
  pentagon : l.app A ≫ T.map sAlg ≫ tAlg = S.map tAlg ≫ sAlg := by cat_disch

attribute [reassoc] CompositeAlgebra.s_unit CompositeAlgebra.s_assoc
attribute [reassoc] CompositeAlgebra.t_unit CompositeAlgebra.t_assoc CompositeAlgebra.pentagon

namespace CompositeAlgebra

/-- A morphism of `l`-compatible `(S, T)`-algebras commuting with both `sAlg` and `tAlg`. -/
@[ext] structure Hom {l : DistributiveLaw S T} (X Y : CompositeAlgebra l) where
  /-- The underlying morphism in `C`. -/
  f : X.A ⟶ Y.A
  /-- Compatibility with `sAlg`. -/
  s_comm : S.map f ≫ Y.sAlg = X.sAlg ≫ f := by cat_disch
  /-- Compatibility with `tAlg`. -/
  t_comm : T.map f ≫ Y.tAlg = X.tAlg ≫ f := by cat_disch

attribute [reassoc (attr := simp)] Hom.s_comm Hom.t_comm

/-- Category instance on `CompositeAlgebra l`. -/
@[simps] instance instCategory {l : DistributiveLaw S T} : Category (CompositeAlgebra l) where
  Hom := Hom; id X := { f := 𝟙 X.A }
  comp f g := { f := f.f ≫ g.f
                s_comm := by rw [(S : C ⥤ C).map_comp, Category.assoc, g.s_comm, f.s_comm_assoc]
                t_comm := by rw [(T : C ⥤ C).map_comp, Category.assoc, g.t_comm, f.t_comm_assoc] }
attribute [grind =] id_f comp_f
/-- Extensionality for morphisms in `CompositeAlgebra l` via their underlying morphisms in `C`. -/
@[ext] lemma hom_ext {l : DistributiveLaw S T} {X Y : CompositeAlgebra l} {f g : X ⟶ Y}
    (h : f.f = g.f) : f = g := Hom.ext h

/-- Construct an isomorphism in `CompositeAlgebra l` from an isomorphism in `C` commuting with
`sAlg` and `tAlg`. -/
@[simps] def isoMk {l : DistributiveLaw S T} {X Y : CompositeAlgebra l} (h : X.A ≅ Y.A)
    (hs : S.map h.hom ≫ Y.sAlg = X.sAlg ≫ h.hom := by cat_disch)
    (ht : T.map h.hom ≫ Y.tAlg = X.tAlg ≫ h.hom := by cat_disch) : X ≅ Y where
  hom := { f := h.hom, s_comm := hs, t_comm := ht }
  inv := { f := h.inv
           s_comm := by rw [h.eq_comp_inv, Category.assoc, ← hs, ← (S : C ⥤ C).map_comp_assoc,
                          h.inv_hom_id, (S : C ⥤ C).map_id, Category.id_comp]
           t_comm := by rw [h.eq_comp_inv, Category.assoc, ← ht, ← (T : C ⥤ C).map_comp_assoc,
                          h.inv_hom_id, (T : C ⥤ C).map_id, Category.id_comp] }
attribute [grind =] isoMk_hom_f isoMk_inv_f

/-- The forgetful functor `CompositeAlgebra l ⥤ C` sending `(A, sAlg, tAlg)` to `A`. -/
@[simps] def forget (l : DistributiveLaw S T) : CompositeAlgebra l ⥤ C where
  obj X := X.A; map f := f.f
attribute [grind =] forget_obj forget_map
end CompositeAlgebra

namespace DistributiveLaw

private lemma compMonad_algebra_factor (l : DistributiveLaw S T) (A : l.compMonad.Algebra) :
    T.map (T.η.app (S.obj A.A) ≫ A.a) ≫ T.map (S.η.app A.A) ≫ A.a = A.a := by
  let γ : T.obj (S.obj A.A) ⟶ A.A := A.a
  have hassoc : (T.map (l.app (S.obj A.A)) ≫ T.μ.app (S.obj (S.obj A.A)) ≫
      T.map (S.μ.app A.A)) ≫ γ = T.map (S.map γ) ≫ γ := A.assoc
  have hnat : T.map γ ≫ T.map (S.η.app A.A) =
      T.map (S.η.app (T.obj (S.obj A.A))) ≫ T.map (S.map γ) := by
    rw [← (T : C ⥤ C).map_comp, Monad.unit_naturality C S γ, (T : C ⥤ C).map_comp]
  change T.map (T.η.app (S.obj A.A) ≫ γ) ≫ T.map (S.η.app A.A) ≫ γ = γ
  calc T.map (T.η.app (S.obj A.A) ≫ γ) ≫ T.map (S.η.app A.A) ≫ γ
      = T.map (T.η.app (S.obj A.A)) ≫ T.map (S.η.app (T.obj (S.obj A.A))) ≫
          (T.map (S.map γ) ≫ γ) := by
        rw [(T : C ⥤ C).map_comp]; simp only [Category.assoc]; rw [reassoc_of% hnat]
    _ = (T.map (T.η.app (S.obj A.A)) ≫ T.map (S.η.app (T.obj (S.obj A.A))) ≫
          (T.map (l.app (S.obj A.A)) ≫ T.μ.app (S.obj (S.obj A.A)) ≫
            T.map (S.μ.app A.A))) ≫ γ := by rw [← hassoc]; simp only [Category.assoc]
    _ = γ := by
        have hmid : T.map (T.η.app (S.obj A.A)) ≫ T.map (S.η.app (T.obj (S.obj A.A))) ≫
            (T.map (l.app (S.obj A.A)) ≫ T.μ.app (S.obj (S.obj A.A)) ≫ T.map (S.μ.app A.A)) =
            𝟙 _ := l.map_inlMonadHom_inrMonadHom_μ A.A
        rw [hmid]; exact Category.id_comp γ

/-- Canonical equivalence over `C` between `l.compMonad.Algebra` and `CompositeAlgebra l`. -/
@[simps! functor_obj_A functor_obj_sAlg functor_obj_tAlg functor_map_f inverse_obj_A inverse_obj_a
  inverse_map_f]
def compMonadAlgebraEquivCompositeAlgebra (l : DistributiveLaw S T) :
    l.compMonad.Algebra ≌ CompositeAlgebra l :=
  Equivalence.mk
    { obj A :=
        { A := A.A, sAlg := T.η.app (S.obj A.A) ≫ A.a, tAlg := T.map (S.η.app A.A) ≫ A.a
          s_unit := ((algebraFunctorOfMonadHom l.inlMonadHom).obj A).unit
          s_assoc := ((algebraFunctorOfMonadHom l.inlMonadHom).obj A).assoc
          t_unit := ((algebraFunctorOfMonadHom l.inrMonadHom).obj A).unit
          t_assoc := ((algebraFunctorOfMonadHom l.inrMonadHom).obj A).assoc
          pentagon := by
            rw [compMonad_algebra_factor l A]; let γ : T.obj (S.obj A.A) ⟶ A.A := A.a
            have hassoc : (T.map (l.app (S.obj A.A)) ≫ T.μ.app (S.obj (S.obj A.A)) ≫
                T.map (S.μ.app A.A)) ≫ γ = T.map (S.map γ) ≫ γ := A.assoc
            have hmid : S.map (T.map (S.η.app A.A)) ≫ T.η.app (S.obj (T.obj (S.obj A.A))) ≫
                (T.map (l.app (S.obj A.A)) ≫ T.μ.app (S.obj (S.obj A.A)) ≫ T.map (S.μ.app A.A)) =
                l.app A.A := l.map_inrMonadHom_inlMonadHom_μ A.A
            change l.app A.A ≫ γ = S.map (T.map (S.η.app A.A) ≫ γ) ≫ T.η.app (S.obj A.A) ≫ γ
            calc l.app A.A ≫ γ = S.map (T.map (S.η.app A.A)) ≫
                  T.η.app (S.obj (T.obj (S.obj A.A))) ≫ (T.map (S.map γ) ≫ γ) := by
                    rw [← hmid]; simp only [Category.assoc, hassoc]
              _ = S.map (T.map (S.η.app A.A) ≫ γ) ≫ T.η.app (S.obj A.A) ≫ γ := by
                  rw [← Category.assoc (T.η.app _), ← Monad.unit_naturality C T (S.map γ),
                    (S : C ⥤ C).map_comp]; simp only [Category.assoc] }
      map f := { f := f.f, s_comm := ((algebraFunctorOfMonadHom l.inlMonadHom).map f).h
                 t_comm := ((algebraFunctorOfMonadHom l.inrMonadHom).map f).h } }
    { obj X :=
        { A := X.A, a := T.map X.sAlg ≫ X.tAlg
          unit := by dsimp [compMonad]; rw [Category.assoc, T.unit_naturality_assoc,
                       ← (T : C ⥤ C).map_comp_assoc, X.s_unit, (T : C ⥤ C).map_id,
                       Category.id_comp, X.t_unit]
          assoc := by
            dsimp [compMonad]; simp only [Category.assoc]
            rw [← (T : C ⥤ C).map_comp_assoc (S.μ.app X.A), X.s_assoc, (T : C ⥤ C).map_comp_assoc,
              reassoc_of% (T.μ.naturality (S.map X.sAlg)).symm,
              ← (T : C ⥤ C).map_comp_assoc (l.app (S.obj X.A)), ← l.app_naturality X.sAlg,
              (T : C ⥤ C).map_comp_assoc, reassoc_of% (T.μ.naturality X.sAlg).symm, X.t_assoc,
              ← (T : C ⥤ C).map_comp_assoc (T.map X.sAlg), ← (T : C ⥤ C).map_comp_assoc (l.app X.A),
              X.pentagon, (S : C ⥤ C).map_comp, (T : C ⥤ C).map_comp_assoc,
              (T : C ⥤ C).map_comp_assoc] }
      map f := { f := f.f, h := by dsimp [compMonad]; rw [← (T : C ⥤ C).map_comp_assoc, f.s_comm,
                                     (T : C ⥤ C).map_comp_assoc, Category.assoc, f.t_comm] } }
    (NatIso.ofComponents
      (fun A ↦ Algebra.isoMk (Iso.refl A.A) (by
        change l.compMonad.map (𝟙 A.A) ≫ (T.map (T.η.app (S.obj A.A) ≫ A.a) ≫
          T.map (S.η.app A.A) ≫ A.a) = A.a ≫ 𝟙 A.A
        rw [l.compMonad.map_id, Category.id_comp, Category.comp_id]
        exact compMonad_algebra_factor l A))
      (fun f ↦ by ext; exact (Category.comp_id f.f).trans (Category.id_comp f.f).symm))
    (NatIso.ofComponents
      (fun X ↦ CompositeAlgebra.isoMk (Iso.refl X.A)
        (by change S.map (𝟙 X.A) ≫ X.sAlg = (T.η.app (S.obj X.A) ≫ T.map X.sAlg ≫ X.tAlg) ≫ 𝟙 X.A
            rw [(S : C ⥤ C).map_id, Category.id_comp, Category.comp_id, ← Category.assoc,
              ← Monad.unit_naturality C T X.sAlg, Category.assoc, X.t_unit, Category.comp_id])
        (by change T.map (𝟙 X.A) ≫ X.tAlg = (T.map (S.η.app X.A) ≫ T.map X.sAlg ≫ X.tAlg) ≫ 𝟙 X.A
            rw [Category.comp_id, ← (T : C ⥤ C).map_comp_assoc, X.s_unit]))
      (fun f ↦ by ext; exact (Category.comp_id f.f).trans (Category.id_comp f.f).symm))
attribute [grind =] compMonadAlgebraEquivCompositeAlgebra_functor_obj_A
  compMonadAlgebraEquivCompositeAlgebra_functor_obj_sAlg
  compMonadAlgebraEquivCompositeAlgebra_functor_obj_tAlg
  compMonadAlgebraEquivCompositeAlgebra_functor_map_f
  compMonadAlgebraEquivCompositeAlgebra_inverse_obj_A
  compMonadAlgebraEquivCompositeAlgebra_inverse_obj_a
  compMonadAlgebraEquivCompositeAlgebra_inverse_map_f
/-- Forward functor of `compMonadAlgebraEquivCompositeAlgebra` commutes strictly with forget. -/
@[simp, grind =] lemma compMonadAlgebraEquivCompositeAlgebra_functor_comp_forget
    (l : DistributiveLaw S T) : l.compMonadAlgebraEquivCompositeAlgebra.functor ⋙
      CompositeAlgebra.forget l = l.compMonad.forget := rfl

/-- Inverse functor of `compMonadAlgebraEquivCompositeAlgebra` commutes strictly with forget. -/
@[simp, grind =] lemma compMonadAlgebraEquivCompositeAlgebra_inverse_comp_forget
    (l : DistributiveLaw S T) : l.compMonadAlgebraEquivCompositeAlgebra.inverse ⋙
      l.compMonad.forget = CompositeAlgebra.forget l := rfl

/-- Canonical equivalence over `C` between `CompositeAlgebra l` and `l.liftedMonad.Algebra`. -/
@[simps! functor_obj_A_A functor_obj_A_a functor_obj_a_f functor_map_f_f inverse_obj_A
  inverse_obj_sAlg inverse_obj_tAlg inverse_map_f]
def compositeAlgebraEquivLiftedAlgebra (l : DistributiveLaw S T) :
    CompositeAlgebra l ≌ l.liftedMonad.Algebra :=
  Equivalence.mk
    { obj X := { A := { A := X.A, a := X.sAlg, unit := X.s_unit, assoc := X.s_assoc }
                 a := { f := X.tAlg, h := by dsimp [liftedMonad]; rw [Category.assoc, X.pentagon] }
                 unit := by ext; exact X.t_unit
                 assoc := by ext; exact X.t_assoc }
      map f := { f := { f := f.f, h := f.s_comm }, h := by ext; exact f.t_comm } }
    { obj Y :=
        { A := Y.A.A, sAlg := Y.A.a, tAlg := Y.a.f, s_unit := Y.A.unit, s_assoc := Y.A.assoc
          t_unit := congrArg Algebra.Hom.f Y.unit, t_assoc := congrArg Algebra.Hom.f Y.assoc
          pentagon := by
            let β : T.obj Y.A.A ⟶ Y.A.A := Y.a.f
            have hh : S.map β ≫ Y.A.a = (l.app Y.A.A ≫ T.map Y.A.a) ≫ β := Y.a.h
            exact (Category.assoc (l.app Y.A.A) (T.map Y.A.a) β).symm.trans hh.symm }
      map g := { f := g.f.f, s_comm := g.f.h, t_comm := congrArg Algebra.Hom.f g.h } }
    (NatIso.ofComponents
      (fun X ↦ CompositeAlgebra.isoMk (Iso.refl X.A)
        (by change S.map (𝟙 X.A) ≫ X.sAlg = X.sAlg ≫ 𝟙 X.A
            rw [(S : C ⥤ C).map_id, Category.id_comp, Category.comp_id])
        (by change T.map (𝟙 X.A) ≫ X.tAlg = X.tAlg ≫ 𝟙 X.A
            rw [(T : C ⥤ C).map_id, Category.id_comp, Category.comp_id]))
      (fun f ↦ by ext; exact (Category.comp_id f.f).trans (Category.id_comp f.f).symm))
    (NatIso.ofComponents
      (fun Y ↦ Algebra.isoMk (Iso.refl Y.A) (by
        ext; change T.map (𝟙 Y.A.A) ≫ Y.a.f = Y.a.f ≫ 𝟙 Y.A.A
        have h1 : T.map (𝟙 Y.A.A) ≫ Y.a.f = Y.a.f := by
          rw [(T : C ⥤ C).map_id]; exact Category.id_comp Y.a.f
        exact h1.trans (Category.comp_id Y.a.f).symm))
      (fun g ↦ by ext; exact (Category.comp_id g.f.f).trans (Category.id_comp g.f.f).symm))
attribute [grind =] compositeAlgebraEquivLiftedAlgebra_functor_obj_A_A
  compositeAlgebraEquivLiftedAlgebra_functor_obj_A_a
  compositeAlgebraEquivLiftedAlgebra_functor_obj_a_f
  compositeAlgebraEquivLiftedAlgebra_functor_map_f_f
  compositeAlgebraEquivLiftedAlgebra_inverse_obj_A
  compositeAlgebraEquivLiftedAlgebra_inverse_obj_sAlg
  compositeAlgebraEquivLiftedAlgebra_inverse_obj_tAlg
  compositeAlgebraEquivLiftedAlgebra_inverse_map_f
/-- Forward functor of `compositeAlgebraEquivLiftedAlgebra` commutes strictly with forget. -/
@[simp, grind =] lemma compositeAlgebraEquivLiftedAlgebra_functor_comp_forget
    (l : DistributiveLaw S T) : l.compositeAlgebraEquivLiftedAlgebra.functor ⋙
      l.liftedMonad.forget ⋙ S.forget = CompositeAlgebra.forget l := rfl

/-- Inverse functor of `compositeAlgebraEquivLiftedAlgebra` commutes strictly with forget. -/
@[simp, grind =] lemma compositeAlgebraEquivLiftedAlgebra_inverse_comp_forget
    (l : DistributiveLaw S T) : l.compositeAlgebraEquivLiftedAlgebra.inverse ⋙
      CompositeAlgebra.forget l = l.liftedMonad.forget ⋙ S.forget := rfl

/-- Beck's composite Eilenberg--Moore equivalence `l.compMonad.Algebra ≌ l.liftedMonad.Algebra`. -/
@[simps! functor_obj_A_A functor_obj_A_a functor_obj_a_f functor_map_f_f inverse_obj_A
  inverse_obj_a inverse_map_f]
def compMonadAlgebraEquivLiftedAlgebra (l : DistributiveLaw S T) :
    l.compMonad.Algebra ≌ l.liftedMonad.Algebra :=
  l.compMonadAlgebraEquivCompositeAlgebra.trans l.compositeAlgebraEquivLiftedAlgebra
attribute [grind =] compMonadAlgebraEquivLiftedAlgebra_functor_obj_A_A
  compMonadAlgebraEquivLiftedAlgebra_functor_obj_A_a
  compMonadAlgebraEquivLiftedAlgebra_functor_obj_a_f
  compMonadAlgebraEquivLiftedAlgebra_functor_map_f_f
  compMonadAlgebraEquivLiftedAlgebra_inverse_obj_A
  compMonadAlgebraEquivLiftedAlgebra_inverse_obj_a
  compMonadAlgebraEquivLiftedAlgebra_inverse_map_f
/-- Forward functor of `compMonadAlgebraEquivLiftedAlgebra` commutes strictly with forget. -/
@[simp, grind =] lemma compMonadAlgebraEquivLiftedAlgebra_functor_comp_forget
    (l : DistributiveLaw S T) : l.compMonadAlgebraEquivLiftedAlgebra.functor ⋙
      l.liftedMonad.forget ⋙ S.forget = l.compMonad.forget := rfl

/-- Inverse functor of `compMonadAlgebraEquivLiftedAlgebra` commutes strictly with forget. -/
@[simp, grind =] lemma compMonadAlgebraEquivLiftedAlgebra_inverse_comp_forget
    (l : DistributiveLaw S T) : l.compMonadAlgebraEquivLiftedAlgebra.inverse ⋙
      l.compMonad.forget = l.liftedMonad.forget ⋙ S.forget := rfl
end DistributiveLaw
end CompositeAlgebras

section IdentityLaws
variable {C : Type u} [Category.{v} C]

/-- Canonical distributive law of the identity monad `Monad.id C` over any monad `M`. -/
@[simps] def DistributiveLaw.idLeft (M : Monad C) : DistributiveLaw (Monad.id C) M where
  app X := 𝟙 (M.obj X)
  naturality _ _ f := by
    change M.map f ≫ 𝟙 (M.obj _) = 𝟙 (M.obj _) ≫ M.map f; rw [Category.comp_id, Category.id_comp]
  unit_left X := by
    change 𝟙 (M.obj X) ≫ 𝟙 (M.obj X) = M.map (𝟙 X); rw [Category.id_comp, (M : C ⥤ C).map_id]
  unit_right X := Category.comp_id (M.η.app X)
  mul_left X := by
    change 𝟙 (M.obj X) ≫ 𝟙 (M.obj X) = 𝟙 (M.obj X) ≫ 𝟙 (M.obj X) ≫ M.map (𝟙 X)
    rw [(M : C ⥤ C).map_id, Category.comp_id, Category.id_comp]
  mul_right X := by
    change M.μ.app X ≫ 𝟙 (M.obj X) = 𝟙 (M.obj (M.obj X)) ≫ M.map (𝟙 (M.obj X)) ≫ M.μ.app X
    rw [Category.comp_id, Category.id_comp, (M : C ⥤ C).map_id, Category.id_comp]
attribute [grind =] DistributiveLaw.idLeft_app

/-- Canonical distributive law of any monad `M` over the identity monad `Monad.id C`. -/
@[simps] def DistributiveLaw.idRight (M : Monad C) : DistributiveLaw M (Monad.id C) where
  app X := 𝟙 (M.obj X)
  naturality _ _ f := by
    change M.map f ≫ 𝟙 (M.obj _) = 𝟙 (M.obj _) ≫ M.map f; rw [Category.comp_id, Category.id_comp]
  unit_left X := Category.comp_id (M.η.app X)
  unit_right X := by
    change M.map (𝟙 X) ≫ 𝟙 (M.obj X) = 𝟙 (M.obj X); rw [(M : C ⥤ C).map_id, Category.id_comp]
  mul_left X := by
    change M.μ.app X ≫ 𝟙 (M.obj X) = M.map (𝟙 (M.obj X)) ≫ 𝟙 (M.obj (M.obj X)) ≫ M.μ.app X
    rw [Category.comp_id, (M : C ⥤ C).map_id, Category.id_comp, Category.id_comp]
  mul_right X := by
    change M.map (𝟙 X) ≫ 𝟙 (M.obj X) = 𝟙 (M.obj X) ≫ 𝟙 (M.obj X) ≫ 𝟙 (M.obj X)
    rw [(M : C ⥤ C).map_id, Category.id_comp, Category.id_comp]
attribute [grind =] DistributiveLaw.idRight_app
end IdentityLaws
end CategoryTheory.Monad
