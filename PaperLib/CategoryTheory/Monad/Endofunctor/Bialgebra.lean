module

public import PaperLib.CategoryTheory.Monad.Endofunctor.FinalSequence

/-!
# Categorical Distributive Laws, Bialgebras, and the Turi–Plotkin Free Bialgebra Theorem

This module develops functor distributive laws `PaperLib.CategoryTheory.FunctorDistributiveLaw`
between endofunctors `T S : C ⥤ C`, the category `PaperLib.CategoryTheory.Bialgebra l` of
`l`-bialgebras over an arbitrary category `C`, and Turi–Plotkin distributive laws
`PaperLib.CategoryTheory.MonadEndofunctorDistributiveLaw` of a monad `T : Monad C` over an
endofunctor `S : C ⥤ C`, culminating in the Turi–Plotkin Free Bialgebra Theorem constructing the
free bialgebra functor from `(T ⋙ S)`-coalgebras to `l`-bialgebras together with its universal
property, and its canonical specialization to the list–finset distributive law on `Type u`.

## Main declarations

- `PaperLib.CategoryTheory.FunctorDistributiveLaw`: natural transformations `S ⋙ T ⟶ T ⋙ S` with
  extensionality (`ext_app`), naturality (`app_naturality`), and identity laws (`idLeft`,
  `idRight`).
- `PaperLib.CategoryTheory.Bialgebra`: `(T, S)`-bialgebras over `l : FunctorDistributiveLaw T S`
  satisfying `alg ≫ coalg = T.map coalg ≫ l.app X ≫ S.map alg`, together with
  `Bialgebra.toAlgebra`, `Bialgebra.toCoalgebra`, `Bialgebra.Hom`, `Bialgebra.instCategory`,
  `Bialgebra.hom_ext`, `Bialgebra.isoMk`, `Bialgebra.forget` (`Faithful`, `ReflectsIsomorphisms`),
  `Bialgebra.toAlgebraFunctor`, and `Bialgebra.toCoalgebraFunctor`.
- `PaperLib.CategoryTheory.MonadEndofunctorDistributiveLaw`: functor distributive laws of a monad
  `T` over an endofunctor `S` satisfying `unit_law` and `mul_law`, with identity laws (`idLeft`,
  `idRight`).
- `PaperLib.CategoryTheory.MonadEndofunctorDistributiveLaw.freeBialgebra`,
  `PaperLib.CategoryTheory.MonadEndofunctorDistributiveLaw.freeBialgebraFunctor`,
  `PaperLib.CategoryTheory.MonadEndofunctorDistributiveLaw.freeBialgebraHomEquiv`: the
  Turi–Plotkin Free Bialgebra Theorem and its universal property.
- `PaperLib.CategoryTheory.optionFunctor`, `PaperLib.CategoryTheory.optionMonad`,
  `PaperLib.CategoryTheory.optionOptionDistributiveLaw`,
  `PaperLib.CategoryTheory.optionSetDistributiveLaw`, `PaperLib.CategoryTheory.listTailBialgebra`,
  `PaperLib.CategoryTheory.not_pentagon_listEmptyNil`,
  `PaperLib.CategoryTheory.not_unit_law_optionOptionConstNone`,
  `PaperLib.CategoryTheory.not_mul_law_listOptionUnitOnly`: concrete non-vacuity and sharpness
  witnesses on `Type u`.
- `PaperLib.CategoryTheory.listFinsetDist`, `PaperLib.CategoryTheory.listFinsetDistributiveLaw`,
  `PaperLib.CategoryTheory.listFinsetStepCoalgebra`, `PaperLib.CategoryTheory.listFinsetFreeCoalg`,
  `PaperLib.CategoryTheory.listFinsetFreeBialgebra`,
  `PaperLib.CategoryTheory.mem_listFinsetFreeBialgebra_coalg_iff`: the canonical list–finset
  Turi–Plotkin distributive law `listMonad ⋙ finsetFunctor` and its free bialgebra specialization
  with explicit `List.Forall₂`, empty, singleton, and append membership characterizations.

## References

* Alexander V. Gheorghiu, David J. Pym, *Semantic Foundations of Reductive Reasoning*,
  arXiv:2412.14758 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

universe v u

section FunctorDistributiveLaw

variable {C : Type u} [Category.{v} C]

/-- A distributive law of an endofunctor `T : C ⥤ C` over an endofunctor `S : C ⥤ C`, given by a
natural transformation `S ⋙ T ⟶ T ⋙ S` with components
`app X : T.obj (S.obj X) ⟶ S.obj (T.obj X)`. -/
@[ext]
structure FunctorDistributiveLaw (T S : C ⥤ C) extends (S ⋙ T ⟶ T ⋙ S)

namespace FunctorDistributiveLaw

variable {T S : C ⥤ C}

/-- Componentwise extensionality for functor distributive laws
`l₁ l₂ : FunctorDistributiveLaw T S`. -/
@[ext]
lemma ext_app {l₁ l₂ : FunctorDistributiveLaw T S} (h : ∀ X : C, l₁.app X = l₂.app X) :
    l₁ = l₂ :=
  FunctorDistributiveLaw.ext (funext h)

/-- Naturality of the components of `l : FunctorDistributiveLaw T S`. -/
@[reassoc]
lemma app_naturality (l : FunctorDistributiveLaw T S) ⦃X Y : C⦄ (f : X ⟶ Y) :
    T.map (S.map f) ≫ l.app Y = l.app X ≫ S.map (T.map f) :=
  l.toNatTrans.naturality f

/-- Canonical distributive law of the identity functor `𝟭 C` over any endofunctor `S`. -/
@[expose]
def idLeft (S : C ⥤ C) : FunctorDistributiveLaw (𝟭 C) S where
  app X := 𝟙 (S.obj X)
  naturality _ _ f := by
    change S.map f ≫ 𝟙 (S.obj _) = 𝟙 (S.obj _) ≫ S.map f
    rw [Category.comp_id, Category.id_comp]

/-- Component of `FunctorDistributiveLaw.idLeft S` at `X : C`. -/
@[simp, grind =]
lemma idLeft_app (S : C ⥤ C) (X : C) : (idLeft S).app X = 𝟙 (S.obj X) := rfl

/-- Canonical distributive law of any endofunctor `T` over the identity functor `𝟭 C`. -/
@[expose]
def idRight (T : C ⥤ C) : FunctorDistributiveLaw T (𝟭 C) where
  app X := 𝟙 (T.obj X)
  naturality _ _ f := by
    change T.map f ≫ 𝟙 (T.obj _) = 𝟙 (T.obj _) ≫ T.map f
    rw [Category.comp_id, Category.id_comp]

/-- Component of `FunctorDistributiveLaw.idRight T` at `X : C`. -/
@[simp, grind =]
lemma idRight_app (T : C ⥤ C) (X : C) : (idRight T).app X = 𝟙 (T.obj X) := rfl

end FunctorDistributiveLaw

end FunctorDistributiveLaw

section Bialgebra

variable {C : Type u} [Category.{v} C]

/-- A `(T, S)`-bialgebra over a distributive law `l : FunctorDistributiveLaw T S`, consisting of
a carrier `X : C`, a `T`-algebra morphism `alg : T.obj X ⟶ X`, and an `S`-coalgebra morphism
`coalg : X ⟶ S.obj X` satisfying the pentagonal compatibility
`alg ≫ coalg = T.map coalg ≫ l.app X ≫ S.map alg`. -/
structure Bialgebra {T S : C ⥤ C} (l : FunctorDistributiveLaw T S) : Type max u v where
  /-- The underlying carrier object in `C`. -/
  X : C
  /-- The `T`-algebra structure morphism `T.obj X ⟶ X`. -/
  alg : T.obj X ⟶ X
  /-- The `S`-coalgebra structure morphism `X ⟶ S.obj X`. -/
  coalg : X ⟶ S.obj X
  /-- Pentagonal compatibility between `alg`, `coalg`, and `l.app X`. -/
  pentagon : alg ≫ coalg = T.map coalg ≫ l.app X ≫ S.map alg := by cat_disch

attribute [reassoc] Bialgebra.pentagon

/-- Canonical `Inhabited` instance on bialgebras over `FunctorDistributiveLaw.idLeft (𝟭 C)` when
`C` is inhabited. -/
instance [Inhabited C] : Inhabited (Bialgebra (FunctorDistributiveLaw.idLeft (𝟭 C))) :=
  ⟨{ X := default, alg := 𝟙 default, coalg := 𝟙 default }⟩

namespace Bialgebra

variable {T S : C ⥤ C} {l : FunctorDistributiveLaw T S}

/-- The underlying `T`-algebra `(A.X, A.alg)` of a bialgebra `A : Bialgebra l`. -/
@[expose, simps]
def toAlgebra (A : Bialgebra l) : Endofunctor.Algebra T where
  a := A.X
  str := A.alg

attribute [grind =] toAlgebra_a toAlgebra_str

/-- The underlying `S`-coalgebra `(A.X, A.coalg)` of a bialgebra `A : Bialgebra l`. -/
@[expose, simps]
def toCoalgebra (A : Bialgebra l) : Endofunctor.Coalgebra S where
  V := A.X
  str := A.coalg

attribute [grind =] toCoalgebra_V toCoalgebra_str

/-- A morphism of `l`-bialgebras `A ⟶ B`, commuting with both the `T`-algebra and
`S`-coalgebra structure maps. -/
@[ext]
structure Hom (A B : Bialgebra l) where
  /-- The underlying morphism between carriers in `C`. -/
  f : A.X ⟶ B.X
  /-- Compatibility with the `T`-algebra structure maps. -/
  alg_comm : T.map f ≫ B.alg = A.alg ≫ f := by cat_disch
  /-- Compatibility with the `S`-coalgebra structure maps. -/
  coalg_comm : A.coalg ≫ S.map f = f ≫ B.coalg := by cat_disch

attribute [reassoc (attr := simp)] Hom.alg_comm Hom.coalg_comm

/-- Category instance on `Bialgebra l`. -/
@[simps]
instance instCategory : Category (Bialgebra l) where
  Hom := Hom
  id A := { f := 𝟙 A.X }
  comp f g :=
    { f := f.f ≫ g.f
      alg_comm := by rw [T.map_comp, Category.assoc, g.alg_comm, f.alg_comm_assoc]
      coalg_comm := by
        rw [S.map_comp, f.coalg_comm_assoc, g.coalg_comm, Category.assoc] }

attribute [grind =] id_f comp_f

/-- Canonical `Inhabited` instance on bialgebra endomorphisms via `𝟙 A`. -/
instance (A : Bialgebra l) : Inhabited (A ⟶ A) := ⟨𝟙 A⟩

/-- Extensionality for morphisms in `Bialgebra l` via their underlying morphisms in `C`. -/
@[ext]
lemma hom_ext {A B : Bialgebra l} {f g : A ⟶ B} (h : f.f = g.f) : f = g :=
  Hom.ext h

/-- Construct an isomorphism in `Bialgebra l` from an isomorphism of carriers in `C` commuting
with both `alg` and `coalg`. -/
@[expose, simps]
def isoMk {A B : Bialgebra l} (h : A.X ≅ B.X)
    (halg : T.map h.hom ≫ B.alg = A.alg ≫ h.hom := by cat_disch)
    (hcoalg : A.coalg ≫ S.map h.hom = h.hom ≫ B.coalg := by cat_disch) : A ≅ B where
  hom := { f := h.hom, alg_comm := halg, coalg_comm := hcoalg }
  inv :=
    { f := h.inv
      alg_comm := by
        rw [h.eq_comp_inv, Category.assoc, ← halg, ← T.map_comp_assoc, h.inv_hom_id,
          T.map_id, Category.id_comp]
      coalg_comm := by
        rw [h.eq_inv_comp, ← Category.assoc, ← hcoalg, Category.assoc, ← S.map_comp,
          h.hom_inv_id, S.map_id, Category.comp_id] }

attribute [grind =] isoMk_hom_f isoMk_inv_f

/-- The forgetful functor `Bialgebra l ⥤ C` sending `(X, alg, coalg)` to `X`. -/
@[expose, simps]
def forget (l : FunctorDistributiveLaw T S) : Bialgebra l ⥤ C where
  obj A := A.X
  map f := f.f

attribute [grind =] forget_obj forget_map

/-- A bialgebra morphism whose underlying morphism in `C` is an isomorphism is a bialgebra
isomorphism. -/
theorem iso_of_iso {A B : Bialgebra l} (f : A ⟶ B) [IsIso f.f] : IsIso f :=
  ⟨⟨{ f := inv f.f
      alg_comm := by
        rw [IsIso.eq_comp_inv f.f, Category.assoc, ← f.alg_comm, ← T.map_comp_assoc,
          IsIso.inv_hom_id, T.map_id, Category.id_comp]
      coalg_comm := by
        rw [IsIso.eq_inv_comp f.f, ← Category.assoc, ← f.coalg_comm, Category.assoc,
          ← S.map_comp, IsIso.hom_inv_id, S.map_id, Category.comp_id] },
    by ext; simp, by ext; simp⟩⟩

/-- The forgetful functor `Bialgebra.forget l` is faithful. -/
instance forget_faithful : (forget l).Faithful := {}

/-- The forgetful functor `Bialgebra.forget l` reflects isomorphisms. -/
instance forget_reflects_iso : (forget l).ReflectsIsomorphisms where
  reflects := iso_of_iso

/-- A bialgebra morphism whose underlying morphism in `C` is an epimorphism is a bialgebra
epimorphism. -/
theorem epi_of_epi {A B : Bialgebra l} (f : A ⟶ B) [Epi f.f] : Epi f :=
  ⟨fun {Z} g h eq ↦ by
    ext
    exact (cancel_epi f.f).mp (congrArg Hom.f eq)⟩

/-- A bialgebra morphism whose underlying morphism in `C` is a monomorphism is a bialgebra
monomorphism. -/
theorem mono_of_mono {A B : Bialgebra l} (f : A ⟶ B) [Mono f.f] : Mono f :=
  ⟨fun {Z} g h eq ↦ by
    ext
    exact (cancel_mono f.f).mp (congrArg Hom.f eq)⟩

/-- The forgetful functor `Bialgebra l ⥤ Endofunctor.Algebra T` forgetting the coalgebra
structure. -/
@[expose, simps!]
def toAlgebraFunctor (l : FunctorDistributiveLaw T S) : Bialgebra l ⥤ Endofunctor.Algebra T where
  obj A := A.toAlgebra
  map f := { f := f.f, h := f.alg_comm }

attribute [grind =] toAlgebraFunctor_obj_a toAlgebraFunctor_obj_str toAlgebraFunctor_map_f

/-- `toAlgebraFunctor l` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
lemma toAlgebraFunctor_comp_forget (l : FunctorDistributiveLaw T S) :
    toAlgebraFunctor l ⋙ Endofunctor.Algebra.forget T = forget l := rfl

/-- The forgetful functor `Bialgebra l ⥤ Endofunctor.Coalgebra S` forgetting the algebra
structure. -/
@[expose, simps!]
def toCoalgebraFunctor (l : FunctorDistributiveLaw T S) :
    Bialgebra l ⥤ Endofunctor.Coalgebra S where
  obj A := A.toCoalgebra
  map f := { f := f.f, h := f.coalg_comm }

attribute [grind =] toCoalgebraFunctor_obj_V toCoalgebraFunctor_obj_str toCoalgebraFunctor_map_f

/-- `toCoalgebraFunctor l` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
lemma toCoalgebraFunctor_comp_forget (l : FunctorDistributiveLaw T S) :
    toCoalgebraFunctor l ⋙ Endofunctor.Coalgebra.forget S = forget l := rfl

end Bialgebra

end Bialgebra

section MonadEndofunctorDistributiveLaw

variable {C : Type u} [Category.{v} C]

/-- A Turi–Plotkin distributive law of a monad `T : Monad C` over an endofunctor `S : C ⥤ C`,
extending `FunctorDistributiveLaw (T : C ⥤ C) S` with unit and multiplication coherence laws. -/
@[ext]
structure MonadEndofunctorDistributiveLaw (T : Monad C) (S : C ⥤ C) extends
    FunctorDistributiveLaw (T : C ⥤ C) S where
  /-- Unit coherence: `T.η.app (S.obj X) ≫ app X = S.map (T.η.app X)`. -/
  unit_law (X : C) : T.η.app (S.obj X) ≫ app X = S.map (T.η.app X) := by cat_disch
  /-- Multiplication coherence:
  `T.μ.app (S.obj X) ≫ app X = T.map (app X) ≫ app (T.obj X) ≫ S.map (T.μ.app X)`. -/
  mul_law (X : C) :
      T.μ.app (S.obj X) ≫ app X = T.map (app X) ≫ app (T.obj X) ≫ S.map (T.μ.app X) := by
    cat_disch

attribute [reassoc (attr := simp)] MonadEndofunctorDistributiveLaw.unit_law
attribute [reassoc] MonadEndofunctorDistributiveLaw.mul_law

namespace MonadEndofunctorDistributiveLaw

variable {T : Monad C} {S : C ⥤ C}

/-- Componentwise extensionality for Turi–Plotkin distributive laws
`l₁ l₂ : MonadEndofunctorDistributiveLaw T S`. -/
@[ext]
lemma ext_app {l₁ l₂ : MonadEndofunctorDistributiveLaw T S}
    (h : ∀ X : C, l₁.app X = l₂.app X) : l₁ = l₂ :=
  MonadEndofunctorDistributiveLaw.ext (funext h)

/-- Naturality of the components of `l : MonadEndofunctorDistributiveLaw T S`. -/
@[reassoc]
lemma app_naturality (l : MonadEndofunctorDistributiveLaw T S) ⦃X Y : C⦄ (f : X ⟶ Y) :
    T.map (S.map f) ≫ l.app Y = l.app X ≫ S.map (T.map f) :=
  l.toNatTrans.naturality f

/-- Canonical monad–endofunctor distributive law of the identity monad `Monad.id C` over any
endofunctor `S`. -/
@[expose]
def idLeft (S : C ⥤ C) : MonadEndofunctorDistributiveLaw (Monad.id C) S where
  toFunctorDistributiveLaw := FunctorDistributiveLaw.idLeft S
  unit_law X := by
    change 𝟙 (S.obj X) ≫ 𝟙 (S.obj X) = S.map (𝟙 X)
    rw [Category.id_comp, S.map_id]
  mul_law X := by
    change 𝟙 (S.obj X) ≫ 𝟙 (S.obj X) = 𝟙 (S.obj X) ≫ 𝟙 (S.obj X) ≫ S.map (𝟙 X)
    rw [S.map_id, Category.comp_id, Category.id_comp]

/-- Component of `MonadEndofunctorDistributiveLaw.idLeft S` at `X : C`. -/
@[simp, grind =]
lemma idLeft_app (S : C ⥤ C) (X : C) : (idLeft S).app X = 𝟙 (S.obj X) := rfl

/-- Canonical monad–endofunctor distributive law of any monad `T` over the identity functor
`𝟭 C`. -/
@[expose]
def idRight (T : Monad C) : MonadEndofunctorDistributiveLaw T (𝟭 C) where
  toFunctorDistributiveLaw := FunctorDistributiveLaw.idRight (T : C ⥤ C)
  unit_law X := Category.comp_id (T.η.app X)
  mul_law X := by
    change T.μ.app X ≫ 𝟙 (T.obj X) = T.map (𝟙 (T.obj X)) ≫ 𝟙 (T.obj (T.obj X)) ≫ T.μ.app X
    rw [Category.comp_id, (T : C ⥤ C).map_id, Category.id_comp, Category.id_comp]

/-- Component of `MonadEndofunctorDistributiveLaw.idRight T` at `X : C`. -/
@[simp, grind =]
lemma idRight_app (T : Monad C) (X : C) : (idRight T).app X = 𝟙 (T.obj X) := rfl

/-- **Turi–Plotkin Free Bialgebra Construction**: given a distributive law
`l : MonadEndofunctorDistributiveLaw T S` and a `((T : C ⥤ C) ⋙ S)`-coalgebra `V`, construct the
free `l`-bialgebra on `T.obj V.V` with algebra map `T.μ.app V.V` and coalgebra map
`T.map V.str ≫ l.app (T.obj V.V) ≫ S.map (T.μ.app V.V)`. -/
@[expose, implicit_reducible, simps]
def freeBialgebra (l : MonadEndofunctorDistributiveLaw T S)
    (V : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S)) : Bialgebra l.toFunctorDistributiveLaw where
  X := T.obj V.V
  alg := T.μ.app V.V
  coalg := T.map V.str ≫ l.app (T.obj V.V) ≫ S.map (T.μ.app V.V)
  pentagon := by
    rw [← Monad.mu_naturality_assoc C T V.str]
    dsimp only [Functor.comp_obj]
    have hnat : T.map (S.map (T.μ.app V.V)) ≫ l.app (T.obj V.V) =
        l.app (T.obj (T.obj V.V)) ≫ S.map (T.map (T.μ.app V.V)) :=
      l.app_naturality (T.μ.app V.V)
    rw [l.mul_law_assoc (T.obj V.V), ← S.map_comp, ← T.assoc V.V, S.map_comp,
      ← reassoc_of% hnat, (T : C ⥤ C).map_comp, (T : C ⥤ C).map_comp,
      Category.assoc, Category.assoc]

attribute [grind =] freeBialgebra_X freeBialgebra_alg freeBialgebra_coalg

/-- The algebra map of `l.freeBialgebra V` satisfies the monad unit axiom. -/
lemma freeBialgebra_alg_unit (l : MonadEndofunctorDistributiveLaw T S)
    (V : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S)) :
    T.η.app (l.freeBialgebra V).X ≫ (l.freeBialgebra V).alg = 𝟙 (l.freeBialgebra V).X :=
  T.left_unit V.V

/-- The algebra map of `l.freeBialgebra V` satisfies the monad associativity axiom. -/
lemma freeBialgebra_alg_assoc (l : MonadEndofunctorDistributiveLaw T S)
    (V : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S)) :
    T.μ.app (l.freeBialgebra V).X ≫ (l.freeBialgebra V).alg =
      T.map (l.freeBialgebra V).alg ≫ (l.freeBialgebra V).alg :=
  (T.assoc V.V).symm

/-- **Turi–Plotkin Free Bialgebra Functor**: functor sending a `((T : C ⥤ C) ⋙ S)`-coalgebra
`V` to `l.freeBialgebra V` and a coalgebra morphism `φ` to `T.map φ.f`. -/
@[expose]
def freeBialgebraFunctor (l : MonadEndofunctorDistributiveLaw T S) :
    Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S) ⥤ Bialgebra l.toFunctorDistributiveLaw where
  obj V := l.freeBialgebra V
  map {V W} φ :=
    { f := T.map φ.f
      alg_comm := Monad.mu_naturality C T φ.f
      coalg_comm := by
        dsimp only [freeBialgebra_X, freeBialgebra_coalg]
        rw [Category.assoc, Category.assoc, ← S.map_comp, ← Monad.mu_naturality C T φ.f,
          S.map_comp, ← l.app_naturality_assoc (T.map φ.f), ← (T : C ⥤ C).map_comp_assoc]
        have hφ : V.str ≫ S.map (T.map φ.f) = φ.f ≫ W.str := φ.h
        rw [hφ, (T : C ⥤ C).map_comp, Category.assoc] }
  map_id V := by ext; exact (T : C ⥤ C).map_id V.V
  map_comp φ ψ := by ext; exact (T : C ⥤ C).map_comp φ.f ψ.f

/-- Object action of `l.freeBialgebraFunctor`. -/
@[simp, grind =]
lemma freeBialgebraFunctor_obj (l : MonadEndofunctorDistributiveLaw T S)
    (V : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S)) :
    l.freeBialgebraFunctor.obj V = l.freeBialgebra V := rfl

/-- Underlying morphism of `l.freeBialgebraFunctor.map φ`. -/
@[simp, grind =]
lemma freeBialgebraFunctor_map_f (l : MonadEndofunctorDistributiveLaw T S)
    {V W : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S)} (φ : V ⟶ W) :
    (l.freeBialgebraFunctor.map φ).f = T.map φ.f := rfl

/-- `l.freeBialgebraFunctor` lifts `(T : C ⥤ C)` along the forgetful functors. -/
@[simp, grind =]
lemma freeBialgebraFunctor_comp_forget (l : MonadEndofunctorDistributiveLaw T S) :
    l.freeBialgebraFunctor ⋙ Bialgebra.forget l.toFunctorDistributiveLaw =
      Endofunctor.Coalgebra.forget ((T : C ⥤ C) ⋙ S) ⋙ (T : C ⥤ C) :=
  rfl

/-- **Universal Property of the Free Bialgebra** (Turi–Plotkin): for any `l`-bialgebra `A` whose
underlying `T`-algebra morphism satisfies the monad unit and associativity laws, bialgebra
morphisms `Bialgebra.Hom (l.freeBialgebra V) A` correspond bijectively to morphisms `f : V.V ⟶ A.X`
in `C` satisfying `V.str ≫ S.map (T.map f ≫ A.alg) = f ≫ A.coalg`. -/
@[expose]
def freeBialgebraHomEquiv (l : MonadEndofunctorDistributiveLaw T S)
    (V : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S))
    (A : Bialgebra l.toFunctorDistributiveLaw)
    (hunit : T.η.app A.X ≫ A.alg = 𝟙 A.X)
    (hassoc : T.μ.app A.X ≫ A.alg = T.map A.alg ≫ A.alg) :
    Bialgebra.Hom (l.freeBialgebra V) A ≃
      {f : V.V ⟶ A.X // V.str ≫ S.map (T.map f ≫ A.alg) = f ≫ A.coalg} where
  toFun φ :=
    ⟨T.η.app V.V ≫ φ.f, by
      have halg : T.map (T.η.app V.V ≫ φ.f) ≫ A.alg = φ.f := by
        rw [(T : C ⥤ C).map_comp, Category.assoc, φ.alg_comm, freeBialgebra_alg,
          ← Category.assoc, T.right_unit V.V]
        exact Category.id_comp φ.f
      rw [halg]
      have hcoalg : φ.f ≫ A.coalg = (l.freeBialgebra V).coalg ≫ S.map φ.f := φ.coalg_comm.symm
      rw [Category.assoc, hcoalg, freeBialgebra_coalg, Category.assoc, Category.assoc,
        ← Monad.unit_naturality_assoc C T V.str]
      dsimp only [Functor.comp_obj]
      rw [l.unit_law_assoc (T.obj V.V), ← S.map_comp_assoc, T.left_unit V.V, S.map_id,
        Category.id_comp]⟩
  invFun p :=
    { f := T.map p.val ≫ A.alg
      alg_comm := by
        rw [(T : C ⥤ C).map_comp, Category.assoc, ← hassoc,
          Monad.mu_naturality_assoc C T p.val, freeBialgebra_alg]
      coalg_comm := by
        dsimp only [freeBialgebra_X, freeBialgebra_coalg]
        have halg : T.map (T.map p.val ≫ A.alg) ≫ A.alg = T.μ.app V.V ≫ T.map p.val ≫ A.alg := by
          rw [(T : C ⥤ C).map_comp, Category.assoc, ← hassoc,
            Monad.mu_naturality_assoc C T p.val]
        calc (T.map V.str ≫ l.app (T.obj V.V) ≫ S.map (T.μ.app V.V)) ≫
                S.map (T.map p.val ≫ A.alg)
            = T.map V.str ≫ l.app (T.obj V.V) ≫
                S.map (T.μ.app V.V ≫ T.map p.val ≫ A.alg) := by
              rw [Category.assoc, Category.assoc, ← S.map_comp]
          _ = T.map V.str ≫ l.app (T.obj V.V) ≫ S.map (T.map (T.map p.val ≫ A.alg) ≫ A.alg) := by
              rw [halg]
          _ = T.map V.str ≫ (l.app (T.obj V.V) ≫ S.map (T.map (T.map p.val ≫ A.alg))) ≫
                S.map A.alg := by
              rw [S.map_comp, Category.assoc]
          _ = (T.map V.str ≫ T.map (S.map (T.map p.val ≫ A.alg))) ≫
                l.app A.X ≫ S.map A.alg := by
              rw [← l.app_naturality (T.map p.val ≫ A.alg), Category.assoc, Category.assoc]
          _ = T.map (V.str ≫ S.map (T.map p.val ≫ A.alg)) ≫ l.app A.X ≫ S.map A.alg := by
              rw [← (T : C ⥤ C).map_comp]
          _ = T.map (p.val ≫ A.coalg) ≫ l.app A.X ≫ S.map A.alg := by rw [p.property]
          _ = (T.map p.val ≫ A.alg) ≫ A.coalg := by
              rw [(T : C ⥤ C).map_comp, Category.assoc, ← A.pentagon, Category.assoc] }
  left_inv φ := by
    ext
    dsimp only
    rw [(T : C ⥤ C).map_comp, Category.assoc, φ.alg_comm, freeBialgebra_alg,
      ← Category.assoc, T.right_unit V.V]
    exact Category.id_comp φ.f
  right_inv p := by
    ext
    dsimp only
    rw [← Monad.unit_naturality_assoc C T p.val, hunit, Category.comp_id]

/-- Forward evaluation of `freeBialgebraHomEquiv`. -/
@[simp, grind =]
lemma freeBialgebraHomEquiv_apply (l : MonadEndofunctorDistributiveLaw T S)
    (V : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S))
    (A : Bialgebra l.toFunctorDistributiveLaw)
    (hunit : T.η.app A.X ≫ A.alg = 𝟙 A.X)
    (hassoc : T.μ.app A.X ≫ A.alg = T.map A.alg ≫ A.alg)
    (φ : Bialgebra.Hom (l.freeBialgebra V) A) :
    (l.freeBialgebraHomEquiv V A hunit hassoc φ).val = T.η.app V.V ≫ φ.f :=
  rfl

/-- Inverse evaluation of `freeBialgebraHomEquiv`. -/
@[simp, grind =]
lemma freeBialgebraHomEquiv_symm_apply_f (l : MonadEndofunctorDistributiveLaw T S)
    (V : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S))
    (A : Bialgebra l.toFunctorDistributiveLaw)
    (hunit : T.η.app A.X ≫ A.alg = 𝟙 A.X)
    (hassoc : T.μ.app A.X ≫ A.alg = T.map A.alg ≫ A.alg)
    (p : {f : V.V ⟶ A.X // V.str ≫ S.map (T.map f ≫ A.alg) = f ≫ A.coalg}) :
    ((l.freeBialgebraHomEquiv V A hunit hassoc).symm p).f = T.map p.val ≫ A.alg :=
  rfl

/-- Applying `freeBialgebraHomEquiv` to the identity bialgebra morphism on `l.freeBialgebra V`
recovers the monad unit `T.η.app V.V`. -/
theorem freeBialgebraHomEquiv_id (l : MonadEndofunctorDistributiveLaw T S)
    (V : Endofunctor.Coalgebra ((T : C ⥤ C) ⋙ S)) :
    (l.freeBialgebraHomEquiv V (l.freeBialgebra V)
      (l.freeBialgebra_alg_unit V) (l.freeBialgebra_alg_assoc V)
      (𝟙 (l.freeBialgebra V))).val = T.η.app V.V :=
  Category.comp_id (T.η.app V.V)

end MonadEndofunctorDistributiveLaw

end MonadEndofunctorDistributiveLaw

section TypeWitnesses

/-- The option endofunctor `Type u ⥤ Type u` sending `X` to `Option X` and `f` to `Option.map f`.
-/
@[expose]
def optionFunctor : Type u ⥤ Type u where
  obj X := Option X
  map f := ↾Option.map f
  map_id _ := by ext ox; cases ox <;> rfl
  map_comp _ _ := by ext ox; cases ox <;> rfl

/-- Object action of `optionFunctor`. -/
@[simp, grind =]
lemma optionFunctor_obj (X : Type u) : optionFunctor.obj X = Option X := rfl

/-- Morphism action of `optionFunctor` evaluated at `ox : Option X`. -/
@[simp, grind =]
lemma optionFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (ox : Option X) :
    (dsimp% optionFunctor.map f ox) = Option.map f ox := rfl

/-- The option monad on `Type u`, with unit `Option.some` and multiplication `Option.join`. -/
@[expose]
def optionMonad : Monad (Type u) where
  toFunctor := optionFunctor
  η :=
    { app _ := ↾Option.some
      naturality _ _ _ := rfl }
  μ :=
    { app _ := ↾Option.join
      naturality _ _ _ := by ext ox; rcases ox with _ | (_ | _) <;> rfl }
  assoc _ := by ext ox; rcases ox with _ | (_ | (_ | _)) <;> rfl
  left_unit _ := by ext ox; cases ox <;> rfl
  right_unit _ := by ext ox; cases ox <;> rfl

/-- Underlying endofunctor of `optionMonad` is `optionFunctor`. -/
@[simp, grind =]
lemma optionMonad_toFunctor : (optionMonad.{u} : Type u ⥤ Type u) = optionFunctor.{u} := rfl

/-- Evaluation of the unit component `optionMonad.η.app X` at `x : X`. -/
@[simp, grind =]
lemma optionMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% optionMonad.η.app X x) = some x := rfl

/-- Evaluation of the multiplication component `optionMonad.μ.app X` at `ox : Option (Option X)`.
-/
@[simp, grind =]
lemma optionMonad_μ_app_apply (X : Type u) (ox : Option (Option X)) :
    (dsimp% optionMonad.μ.app X ox) = Option.join ox := rfl

/-- Canonical Turi–Plotkin distributive law of `optionMonad` over `optionFunctor` swapping the two
exception layers (`none ↦ some none`, `some none ↦ none`, `some (some x) ↦ some (some x)`). -/
@[expose]
def optionOptionDistributiveLaw :
    MonadEndofunctorDistributiveLaw optionMonad.{u} optionFunctor.{u} where
  app _ := ↾fun
    | none => some none
    | some none => none
    | some (some x) => some (some x)
  naturality _ _ _ := by ext ox; rcases ox with _ | (_ | _) <;> rfl
  unit_law _ := by ext ox; cases ox <;> rfl
  mul_law _ := by ext ox; rcases ox with _ | (_ | (_ | _)) <;> rfl

/-- Evaluation of `optionOptionDistributiveLaw` at `none`. -/
@[simp, grind =]
lemma optionOptionDistributiveLaw_app_none (X : Type u) :
    (dsimp% optionOptionDistributiveLaw.app X none) = some none := rfl

/-- Evaluation of `optionOptionDistributiveLaw` at `some none`. -/
@[simp, grind =]
lemma optionOptionDistributiveLaw_app_some_none (X : Type u) :
    (dsimp% optionOptionDistributiveLaw.app X (some none)) = none := rfl

/-- Evaluation of `optionOptionDistributiveLaw` at `some (some x)`. -/
@[simp, grind =]
lemma optionOptionDistributiveLaw_app_some_some (X : Type u) (x : X) :
    (dsimp% optionOptionDistributiveLaw.app X (some (some x))) = some (some x) := rfl

/-- A nontrivial `(optionMonad ⋙ optionFunctor)`-coalgebra on `ULift.{u} Bool` terminating on
`ULift.up false` and stepping `ULift.up true` to `some (some (ULift.up false))`. -/
@[expose]
def boolOptionCoalgebra :
    Endofunctor.Coalgebra ((optionMonad.{u} : Type u ⥤ Type u) ⋙ optionFunctor.{u}) where
  V := ULift.{u} Bool
  str := ↾fun b ↦ if b.down then some (some (ULift.up false)) else none

/-- The free `optionOptionDistributiveLaw`-bialgebra generated by `boolOptionCoalgebra` on carrier
`Option (ULift.{u} Bool)`. -/
@[expose]
def freeBoolOptionBialgebra :
    Bialgebra optionOptionDistributiveLaw.{u}.toFunctorDistributiveLaw :=
  optionOptionDistributiveLaw.freeBialgebra boolOptionCoalgebra

/-- Positive non-vacuity witness: `freeBoolOptionBialgebra` is a genuine bialgebra over the
`[Nontrivial]` carrier `Option (ULift.{u} Bool)` with nontrivial `alg`, `coalg`, and `pentagon`. -/
theorem freeBoolOptionBialgebra_nontrivial :
    Nontrivial freeBoolOptionBialgebra.{u}.X ∧
      (dsimp% freeBoolOptionBialgebra.{u}.alg (some (some (ULift.up true)))) =
        some (ULift.up true) ∧
      (dsimp% freeBoolOptionBialgebra.{u}.coalg none) = some none ∧
      (dsimp% freeBoolOptionBialgebra.{u}.coalg (some (ULift.up true))) =
        some (some (ULift.up false)) ∧
      (dsimp% freeBoolOptionBialgebra.{u}.coalg (some (ULift.up false))) = none ∧
      freeBoolOptionBialgebra.{u}.alg ≫ freeBoolOptionBialgebra.{u}.coalg =
        optionMonad.map freeBoolOptionBialgebra.{u}.coalg ≫
          optionOptionDistributiveLaw.app freeBoolOptionBialgebra.{u}.X ≫
            optionFunctor.map freeBoolOptionBialgebra.{u}.alg :=
  ⟨⟨⟨(none : Option (ULift.{u} Bool)), some (ULift.up false), fun h ↦ by cases h⟩⟩,
    rfl, rfl, rfl, rfl, freeBoolOptionBialgebra.pentagon⟩

/-- A nontrivial `(optionMonad ⋙ optionFunctor)`-coalgebra on `ULift.{u} Bool` sending
`ULift.up true` to `some (some (ULift.up true))` and `ULift.up false` to `some none`. -/
@[expose]
def boolIdOptionCoalgebra :
    Endofunctor.Coalgebra ((optionMonad.{u} : Type u ⥤ Type u) ⋙ optionFunctor.{u}) where
  V := ULift.{u} Bool
  str := ↾fun b ↦ if b.down then some (some (ULift.up true)) else some none

/-- A concrete `[Nontrivial]` `optionOptionDistributiveLaw`-bialgebra on `ULift.{u} Bool` whose
algebra structure uses `ULift.up false` as default on `none` and whose coalgebra map is
`Option.some`. -/
@[expose]
def boolDefaultBialgebra :
    Bialgebra optionOptionDistributiveLaw.{u}.toFunctorDistributiveLaw where
  X := ULift.{u} Bool
  alg := ↾fun o ↦ o.getD (ULift.up false)
  coalg := ↾Option.some
  pentagon := by ext o; cases o <;> rfl

/-- Positive non-vacuity witness for `freeBialgebraHomEquiv` on `[Nontrivial]` `ULift.{u} Bool`
carriers, producing a surjective bialgebra morphism from the free bialgebra on
`boolIdOptionCoalgebra` onto `boolDefaultBialgebra`. -/
theorem exists_freeBialgebraHomEquiv_nontrivial :
    ∃ φ : Bialgebra.Hom
        (optionOptionDistributiveLaw.freeBialgebra boolIdOptionCoalgebra.{u})
        boolDefaultBialgebra.{u},
      Nontrivial boolDefaultBialgebra.{u}.X ∧
        (dsimp% φ.f none) = ULift.up false ∧
        (dsimp% φ.f (some (ULift.up true))) = ULift.up true := by
  have hunit : optionMonad.η.app boolDefaultBialgebra.{u}.X ≫ boolDefaultBialgebra.{u}.alg =
      𝟙 boolDefaultBialgebra.{u}.X := rfl
  have hassoc : optionMonad.μ.app boolDefaultBialgebra.{u}.X ≫ boolDefaultBialgebra.{u}.alg =
      optionMonad.map boolDefaultBialgebra.{u}.alg ≫ boolDefaultBialgebra.{u}.alg := by
    ext o; rcases o with _ | (_ | _) <;> rfl
  let f : boolIdOptionCoalgebra.{u}.V ⟶ boolDefaultBialgebra.{u}.X := ↾_root_.id
  have hf : boolIdOptionCoalgebra.{u}.str ≫
      optionFunctor.map (optionMonad.map f ≫ boolDefaultBialgebra.{u}.alg) =
      f ≫ boolDefaultBialgebra.{u}.coalg := by
    ext ⟨b⟩
    cases b <;> rfl
  let φ :=
    (optionOptionDistributiveLaw.freeBialgebraHomEquiv boolIdOptionCoalgebra.{u}
      boolDefaultBialgebra.{u} hunit hassoc).symm ⟨f, hf⟩
  exact ⟨φ, ⟨⟨ULift.up true, ULift.up false, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩⟩,
    rfl, rfl⟩

/-- Canonical Turi–Plotkin distributive law of `optionMonad` over `powersetFunctor` sending `none`
to `{none}` and `some A` to `Option.some '' A`. -/
@[expose]
def optionSetDistributiveLaw :
    MonadEndofunctorDistributiveLaw optionMonad.{u} powersetFunctor.{u} where
  app X := ↾(fun ox : Option (Set X) ↦ match ox with
    | none => ({none} : Set (Option X))
    | some A => Option.some '' A)
  naturality _ _ f := by
    refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ox ↦ ?_
    cases ox with
    | none =>
      refine Set.ext fun y ↦ ?_
      exact ⟨fun hy ↦ ⟨none, rfl, hy ▸ rfl⟩, fun ⟨x, hx, hxy⟩ ↦ (hx ▸ hxy).symm⟩
    | some A =>
      refine Set.ext fun y ↦ ?_
      constructor
      · rintro ⟨y', ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨some x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨ox', ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  unit_law _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  mul_law _ := by
    refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ox ↦ ?_
    rcases ox with _ | (_ | A)
    · refine Set.ext fun y ↦ ?_
      exact ⟨fun hy ↦ ⟨none, rfl, hy ▸ rfl⟩, fun ⟨x, hx, hxy⟩ ↦ (hx ▸ hxy).symm⟩
    · refine Set.ext fun y ↦ ?_
      exact ⟨fun hy ↦ ⟨some none, ⟨none, rfl, rfl⟩, hy ▸ rfl⟩,
        fun ⟨_, ⟨_, hx, hxx⟩, hxy⟩ ↦ (hx ▸ hxx ▸ hxy).symm⟩
    · refine Set.ext fun y ↦ ?_
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨some (some x), ⟨some x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨ox', ⟨ox'', ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩

/-- Evaluation of `optionSetDistributiveLaw` at `none`. -/
@[simp, grind =]
lemma optionSetDistributiveLaw_app_none (X : Type u) :
    (dsimp% optionSetDistributiveLaw.app X none) = ({none} : Set (Option X)) := rfl

/-- Evaluation of `optionSetDistributiveLaw` at `some A`. -/
@[simp, grind =]
lemma optionSetDistributiveLaw_app_some (X : Type u) (A : Set X) :
    (dsimp% optionSetDistributiveLaw.app X (some A)) = Option.some '' A := rfl

/-- Positive witness on `List (ULift.{u} Bool)`: when `coalg [] = {[]}` and
`coalg (a :: xs) = {xs}`, the list-tail structure together with `alg := Option.elim [] id`
forms a genuine `optionSetDistributiveLaw`-bialgebra. -/
@[expose]
def listTailBialgebra : Bialgebra optionSetDistributiveLaw.{u}.toFunctorDistributiveLaw where
  X := List (ULift.{u} Bool)
  alg := ↾(fun ox : Option (List (ULift.{u} Bool)) ↦ ox.elim [] _root_.id)
  coalg := ↾(fun xs : List (ULift.{u} Bool) ↦ match xs with
    | [] => ({[]} : Set (List (ULift.{u} Bool)))
    | _ :: tl => ({tl} : Set (List (ULift.{u} Bool))))
  pentagon := by
    refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ox ↦ ?_
    cases ox with
    | none =>
      refine Set.ext fun ys ↦ ?_
      exact ⟨fun hys ↦ ⟨none, rfl, hys ▸ rfl⟩, fun ⟨_, hx, hyx⟩ ↦ (hx ▸ hyx).symm⟩
    | some xs =>
      cases xs with
      | nil =>
        refine Set.ext fun ys ↦ ?_
        exact ⟨fun hys ↦ ⟨some [], ⟨[], rfl, rfl⟩, hys ▸ rfl⟩,
          fun ⟨_, ⟨_, h1, h2⟩, hy⟩ ↦ (h1 ▸ h2 ▸ hy).symm⟩
      | cons a xs =>
        refine Set.ext fun ys ↦ ?_
        exact ⟨fun hys ↦ ⟨some xs, ⟨xs, rfl, rfl⟩, hys ▸ rfl⟩,
          fun ⟨_, ⟨_, h1, h2⟩, hy⟩ ↦ (h1 ▸ h2 ▸ hy).symm⟩

/-- Negative sharpness witness for `Bialgebra.pentagon`: on `List (ULift.{u} Bool)` with the
same `optionSetDistributiveLaw` and `alg := Option.elim [] id`, replacing `coalg [] = {[]}` by
`coalg [] = ∅` breaks the bialgebra pentagon at `none`. -/
theorem not_pentagon_listEmptyNil :
    let X := List (ULift.{u} Bool)
    let alg : (optionMonad.{u} : Type u ⥤ Type u).obj X ⟶ X :=
      ↾(fun ox : Option X ↦ ox.elim [] _root_.id)
    let coalg : X ⟶ powersetFunctor.{u}.obj X :=
      ↾(fun xs : X ↦ match xs with
        | [] => (∅ : Set X)
        | _ :: tl => ({tl} : Set X))
    alg ≫ coalg ≠
      optionMonad.map coalg ≫ optionSetDistributiveLaw.app X ≫ powersetFunctor.map alg := by
  intro X alg coalg hpent
  have hnone := congrArg (fun f ↦ f (none : Option X)) hpent
  let rhs : Set X :=
    (optionMonad.map coalg ≫ optionSetDistributiveLaw.app X ≫ powersetFunctor.map alg)
      (none : Option X)
  have hEq : (∅ : Set X) = rhs := hnone
  have hmem : ([] : X) ∈ rhs := ⟨none, rfl, rfl⟩
  rw [← hEq] at hmem
  exact hmem

/-- Functor distributive law of `optionMonad` over `optionFunctor` sending every input to `none`,
satisfying naturality and `mul_law` while failing `unit_law`. -/
@[expose]
def optionOptionConstNone :
    FunctorDistributiveLaw (optionMonad.{u} : Type u ⥤ Type u) optionFunctor.{u} where
  app _ := ↾fun _ ↦ none
  naturality _ _ _ := rfl

/-- Negative sharpness witness for `MonadEndofunctorDistributiveLaw.unit_law`:
`optionOptionConstNone` is a valid `FunctorDistributiveLaw` whose `unit_law` fails on
`ULift.{u} Bool`. -/
theorem not_unit_law_optionOptionConstNone :
    ¬ ∃ l : MonadEndofunctorDistributiveLaw optionMonad.{u} optionFunctor.{u},
      l.toFunctorDistributiveLaw = optionOptionConstNone.{u} := by
  rintro ⟨l, hl⟩
  have hunit := congrArg (fun f ↦ f (some (ULift.up true))) (l.unit_law (ULift.{u} Bool))
  have happ : l.toFunctorDistributiveLaw.app (ULift.{u} Bool) =
      optionOptionConstNone.app (ULift.{u} Bool) :=
    congrArg (fun k ↦ k.app (ULift.{u} Bool)) hl
  change (l.toFunctorDistributiveLaw.app (ULift.{u} Bool))
      (optionMonad.η.app (optionFunctor.obj (ULift.{u} Bool)) (some (ULift.up true))) =
      optionFunctor.map (optionMonad.η.app (ULift.{u} Bool)) (some (ULift.up true)) at hunit
  rw [happ] at hunit
  change (none : Option (Option (ULift.{u} Bool))) = some (some (ULift.up true)) at hunit
  cases hunit

/-- Functor distributive law of `listMonad` over `optionFunctor` acting faithfully on singletons
`[ox] ↦ Option.map (fun x ↦ [x]) ox` and collapsing all other lengths to `none`. -/
@[expose]
def listOptionUnitOnly :
    FunctorDistributiveLaw (listMonad.{u} : Type u ⥤ Type u) optionFunctor.{u} where
  app X := ↾(fun xs : List (Option X) ↦ match xs with
    | [ox] => Option.map (fun x ↦ [x]) ox
    | _ => none)
  naturality _ _ _ := by
    refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun xs ↦ ?_
    rcases xs with _ | ⟨ox, _ | ⟨oy, rest⟩⟩
    · rfl
    · cases ox <;> rfl
    · rfl

/-- `listOptionUnitOnly` satisfies `unit_law` for every type `X : Type u`. -/
theorem listOptionUnitOnly_unit_law (X : Type u) :
    listMonad.η.app (optionFunctor.obj X) ≫ listOptionUnitOnly.app X =
      optionFunctor.map (listMonad.η.app X) := by
  refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ox ↦ ?_
  cases ox <;> rfl

/-- Negative sharpness witness for `MonadEndofunctorDistributiveLaw.mul_law`:
`listOptionUnitOnly` is a `FunctorDistributiveLaw` satisfying `unit_law` everywhere, yet `mul_law`
fails on `ULift.{u} Bool` at `[[], [some (ULift.up true)]]`. -/
theorem not_mul_law_listOptionUnitOnly :
    ¬ ∃ l : MonadEndofunctorDistributiveLaw listMonad.{u} optionFunctor.{u},
      l.toFunctorDistributiveLaw = listOptionUnitOnly.{u} := by
  rintro ⟨l, hl⟩
  let xss : listMonad.obj (listMonad.obj (optionFunctor.obj (ULift.{u} Bool))) :=
    ([[], [some (ULift.up true)]] : List (List (Option (ULift.{u} Bool))))
  have hmul := congrArg (fun f ↦ f xss) (l.mul_law (ULift.{u} Bool))
  have happ1 : l.toFunctorDistributiveLaw.app (ULift.{u} Bool) =
      listOptionUnitOnly.app (ULift.{u} Bool) :=
    congrArg (fun k ↦ k.app (ULift.{u} Bool)) hl
  have happ2 : l.toFunctorDistributiveLaw.app (listMonad.obj (ULift.{u} Bool)) =
      listOptionUnitOnly.app (listMonad.obj (ULift.{u} Bool)) :=
    congrArg (fun k ↦ k.app (listMonad.obj (ULift.{u} Bool))) hl
  change (l.toFunctorDistributiveLaw.app (ULift.{u} Bool))
      (listMonad.μ.app (optionFunctor.obj (ULift.{u} Bool)) xss) =
      optionFunctor.map (listMonad.μ.app (ULift.{u} Bool))
        ((l.toFunctorDistributiveLaw.app (listMonad.obj (ULift.{u} Bool)))
          (listMonad.map (l.toFunctorDistributiveLaw.app (ULift.{u} Bool)) xss)) at hmul
  rw [happ1, happ2] at hmul
  change some [ULift.up true] = (none : Option (List (ULift.{u} Bool))) at hmul
  cases hmul

end TypeWitnesses

section ListFinsetDistributiveLaw

/-- Canonical Cartesian product of a list of finite sets: `listFinsetDist X [A₁, …, Aₙ]` is the
finset of all lists `[a₁, …, aₙ]` with `aᵢ ∈ Aᵢ` for each `i`. -/
@[expose]
noncomputable def listFinsetDist (X : Type u) : List (Finset X) → Finset (List X)
  | [] => {[]}
  | A :: rest => by
    classical
    exact A.biUnion fun a ↦ (listFinsetDist X rest).image (a :: ·)

/-- `listFinsetDist` sends the empty list of finsets to the singleton `{[]}`. -/
@[simp, grind =]
lemma listFinsetDist_nil (X : Type u) : listFinsetDist X [] = ({[]} : Finset (List X)) := rfl

/-- Recursive formula for `listFinsetDist` on a cons `A :: rest`. -/
@[simp, grind =]
lemma listFinsetDist_cons (X : Type u) [DecidableEq X] (A : Finset X) (rest : List (Finset X)) :
    listFinsetDist X (A :: rest) = A.biUnion fun a ↦ (listFinsetDist X rest).image (a :: ·) := by
  classical
  ext l
  simp [listFinsetDist]

/-- Pointwise membership characterization of `listFinsetDist X As`: a list `l` belongs to
`listFinsetDist X As` if and only if `l` and `As` have the same length and `l[i] ∈ As[i]` for
every index `i`. -/
@[simp, grind =]
lemma mem_listFinsetDist_iff {X : Type u} (l : List X) (As : List (Finset X)) :
    l ∈ listFinsetDist X As ↔ List.Forall₂ (· ∈ ·) l As := by
  induction As generalizing l with
  | nil =>
    simp [listFinsetDist_nil]
  | cons A rest ih =>
    classical
    simp only [listFinsetDist_cons, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, ha, l', hl', rfl⟩
      exact List.Forall₂.cons ha hl'
    · intro h
      cases h with
      | cons ha hl' =>
        exact ⟨_, ha, _, hl', rfl⟩

/-- `listFinsetDist` on a singleton list `[A]` is the image of `A` under `fun a ↦ [a]`. -/
lemma listFinsetDist_singleton (X : Type u) [DecidableEq X] (A : Finset X) :
    listFinsetDist X [A] = A.image fun a ↦ [a] := by
  ext l
  simp only [mem_listFinsetDist_iff, Finset.mem_image]
  constructor
  · intro h
    cases h with
    | cons ha hnil =>
      cases hnil
      exact ⟨_, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact List.Forall₂.cons ha List.Forall₂.nil

/-- Membership characterization of `listFinsetDist` on concatenated lists `As ++ Bs`. -/
theorem listFinsetDist_append {X : Type u} (l : List X) (As Bs : List (Finset X)) :
    l ∈ listFinsetDist X (As ++ Bs) ↔
      ∃ l₁ ∈ listFinsetDist X As, ∃ l₂ ∈ listFinsetDist X Bs, l = l₁ ++ l₂ := by
  simp only [mem_listFinsetDist_iff]
  induction As generalizing l with
  | nil =>
    simp
  | cons A rest ih =>
    constructor
    · intro h
      cases h with
      | cons ha hrest =>
        obtain ⟨l₁, hl₁, l₂, hl₂, rfl⟩ := (ih _).mp hrest
        exact ⟨_ :: l₁, List.Forall₂.cons ha hl₁, l₂, hl₂, rfl⟩
    · rintro ⟨l₁, hl₁, l₂, hl₂, rfl⟩
      cases hl₁ with
      | cons ha hrest =>
        exact List.Forall₂.cons ha ((ih _).mpr ⟨_, hrest, l₂, hl₂, rfl⟩)

/-- Naturality of `listFinsetDist` with respect to direct images along `f : X → Y`. -/
@[simp, grind =]
lemma listFinsetDist_map {X Y : Type u} [DecidableEq Y] (f : X → Y) (As : List (Finset X)) :
    listFinsetDist Y (As.map (Finset.image f)) = (listFinsetDist X As).image (List.map f) := by
  ext l
  simp only [mem_listFinsetDist_iff, Finset.mem_image]
  induction As generalizing l with
  | nil =>
    simp
  | cons A rest ih =>
    constructor
    · intro h
      cases h with
      | cons hy hrest =>
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨xs, hxs, rfl⟩ := (ih _).mp hrest
        exact ⟨x :: xs, List.Forall₂.cons hx hxs, rfl⟩
    · rintro ⟨l₀, hl₀, rfl⟩
      cases hl₀ with
      | cons hx hrest =>
        exact List.Forall₂.cons (Finset.mem_image_of_mem f hx) ((ih _).mpr ⟨_, hrest, rfl⟩)

/-- Canonical Turi–Plotkin distributive law of `listMonad` over `finsetFunctor`, sending a list
`[A₁, …, Aₙ]` of finite sets to `listFinsetDist X [A₁, …, Aₙ]`. -/
@[expose]
noncomputable def listFinsetDistributiveLaw :
    MonadEndofunctorDistributiveLaw listMonad.{u} finsetFunctor.{u} where
  app X := ↾listFinsetDist X
  naturality X Y f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (As : List (Finset X)) ↦ by
    classical
    let mapf : List X ⟶ List Y := listMonad.map f
    have hmapf : ∀ l : List X, mapf l = List.map f l := listFunctor_map_apply f
    have hmap : As.map (fun A ↦ (dsimp% finsetFunctor.map f A)) = As.map (Finset.image f) :=
      List.map_congr_left fun A _ ↦ finsetFunctor_map_apply f A
    have hL : listFinsetDist Y (As.map fun A ↦ (dsimp% finsetFunctor.map f A)) =
        (listFinsetDist X As).image (List.map f) :=
      (congrArg (listFinsetDist Y) hmap).trans (listFinsetDist_map f As)
    have hR : (dsimp% finsetFunctor.map mapf (listFinsetDist X As)) =
        (listFinsetDist X As).image (List.map f) :=
      (finsetFunctor_map_apply mapf (listFinsetDist X As)).trans
        (Finset.image_congr fun l _ ↦ hmapf l)
    exact hL.trans hR.symm
  unit_law X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (A : Finset X) ↦ by
    classical
    let ηX : X ⟶ List X := listMonad.η.app X
    have hηX : ∀ x : X, ηX x = [x] := listMonad_η_app_apply X
    have hL : listFinsetDist X [A] = A.image fun a ↦ [a] := listFinsetDist_singleton X A
    have hR : (dsimp% finsetFunctor.map ηX A) = A.image fun a ↦ [a] :=
      (finsetFunctor_map_apply ηX A).trans (Finset.image_congr fun x _ ↦ hηX x)
    exact hL.trans hR.symm
  mul_law X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (Ass : List (List (Finset X))) ↦ by
    refine Finset.ext fun (l : List X) ↦ ?_
    let μX : List (List X) ⟶ List X := listMonad.μ.app X
    have hμX : ∀ L : List (List X), μX L = L.flatten := listMonad_μ_app_apply X
    have hR : l ∈ (dsimp% finsetFunctor.map μX
        (listFinsetDist (List X) (Ass.map (listFinsetDist X))) : Finset (List X)) ↔
        ∃ L, List.Forall₂ (· ∈ ·) L (Ass.map (listFinsetDist X)) ∧ L.flatten = l := by
      rw [mem_finsetFunctor_map_iff]
      simp only [hμX, mem_listFinsetDist_iff]
    have hL : ∀ (Bss : List (List (Finset X))) (w : List X),
        w ∈ listFinsetDist X Bss.flatten ↔
          ∃ L, List.Forall₂ (· ∈ ·) L (Bss.map (listFinsetDist X)) ∧ L.flatten = w := by
      intro Bss
      induction Bss with
      | nil =>
        intro w
        simp
      | cons As Ass' ih =>
        intro w
        simp only [List.flatten_cons, List.map_cons]
        rw [listFinsetDist_append]
        constructor
        · rintro ⟨l₁, hl₁, l₂, hl₂, rfl⟩
          obtain ⟨ls', hls', rfl⟩ := (ih l₂).mp hl₂
          exact ⟨l₁ :: ls', List.Forall₂.cons hl₁ hls', rfl⟩
        · rintro ⟨ls, hls, rfl⟩
          cases hls with
          | cons hl₁ hls' =>
            exact ⟨_, hl₁, _, (ih _).mpr ⟨_, hls', rfl⟩, rfl⟩
    exact (hL Ass l).trans hR.symm

/-- Evaluation of `listFinsetDistributiveLaw.app X` at `As : List (Finset X)`. -/
@[simp, grind =]
lemma listFinsetDistributiveLaw_app_apply (X : Type u) (As : List (Finset X)) :
    (dsimp% listFinsetDistributiveLaw.app X As) = listFinsetDist X As := rfl

/-- The `(listMonad ⋙ finsetFunctor)`-coalgebra on `G` determined by a one-step branching
transition map `step : G → Finset (List G)`. -/
@[expose]
def listFinsetStepCoalgebra {G : Type u} (step : G → Finset (List G)) :
    Endofunctor.Coalgebra ((listMonad.{u} : Type u ⥤ Type u) ⋙ finsetFunctor.{u}) where
  V := G
  str := ↾step

/-- Underlying carrier of `listFinsetStepCoalgebra step`. -/
@[simp, grind =]
lemma listFinsetStepCoalgebra_V {G : Type u} (step : G → Finset (List G)) :
    (listFinsetStepCoalgebra step).V = G := rfl

/-- Evaluation of the structure map of `listFinsetStepCoalgebra step`. -/
@[simp, grind =]
lemma listFinsetStepCoalgebra_str_apply {G : Type u} (step : G → Finset (List G)) (g : G) :
    (dsimp% (listFinsetStepCoalgebra step).str g) = step g := rfl

/-- The coalgebra structure map `List G → Finset (List G)` of the free
`listFinsetDistributiveLaw`-bialgebra generated by `step : G → Finset (List G)`. -/
@[expose]
noncomputable def listFinsetFreeCoalg {G : Type u} (step : G → Finset (List G))
    (S : List G) : Finset (List G) :=
  (listFinsetDistributiveLaw.{u}.freeBialgebra (listFinsetStepCoalgebra step)).coalg S

/-- Specialization of the Turi–Plotkin free bialgebra construction to
`listFinsetDistributiveLaw`: given a generator transition map `step : G → Finset (List G)`,
this is the free bialgebra on `List G` with algebra `List.flatten` and coalgebra
`listFinsetFreeCoalg step`. -/
@[expose]
noncomputable def listFinsetFreeBialgebra {G : Type u} (step : G → Finset (List G)) :
    Bialgebra listFinsetDistributiveLaw.{u}.toFunctorDistributiveLaw :=
  listFinsetDistributiveLaw.freeBialgebra (listFinsetStepCoalgebra step)

/-- Carrier of `listFinsetFreeBialgebra step` is `List G`. -/
@[simp, grind =]
lemma listFinsetFreeBialgebra_X {G : Type u} (step : G → Finset (List G)) :
    (listFinsetFreeBialgebra step).X = List G := rfl

/-- Algebra map of `listFinsetFreeBialgebra step` is `List.flatten`. -/
@[simp, grind =]
lemma listFinsetFreeBialgebra_alg_apply {G : Type u} (step : G → Finset (List G))
    (L : List (List G)) :
    (dsimp% (listFinsetFreeBialgebra step).alg L) = L.flatten := rfl

/-- Pointwise `List.Forall₂` characterization of `listFinsetFreeCoalg step S`: `S'` is a one-step
successor of `S` if and only if `S'` is the flattening of a list `L` of generator successors
`L[i] ∈ step S[i]`. -/
@[grind =]
lemma mem_listFinsetFreeCoalg_iff {G : Type u} (step : G → Finset (List G)) (S S' : List G) :
    S' ∈ listFinsetFreeCoalg step S ↔
      ∃ L : List (List G), List.Forall₂ (fun w g ↦ w ∈ step g) L S ∧ L.flatten = S' := by
  let μG : List (List G) ⟶ List G := listMonad.μ.app G
  have hμG : ∀ L : List (List G), μG L = L.flatten := listMonad_μ_app_apply G
  have h := mem_finsetFunctor_map_iff μG (listFinsetDist (List G) (S.map step)) S'
  simp only [hμG, mem_listFinsetDist_iff, List.forall₂_map_right_iff] at h
  exact h

/-- `listFinsetFreeCoalg step` sends the empty list `[]` to `{[]}`. -/
@[simp, grind =]
lemma listFinsetFreeCoalg_nil {G : Type u} (step : G → Finset (List G)) :
    listFinsetFreeCoalg step [] = ({[]} : Finset (List G)) := by
  ext S'
  simp [mem_listFinsetFreeCoalg_iff]

/-- `listFinsetFreeCoalg step` sends a singleton `[g]` to `step g`. -/
@[simp, grind =]
lemma listFinsetFreeCoalg_singleton {G : Type u} (step : G → Finset (List G)) (g : G) :
    listFinsetFreeCoalg step [g] = step g := by
  ext S'
  simp only [mem_listFinsetFreeCoalg_iff]
  constructor
  · rintro ⟨L, hL, rfl⟩
    cases hL with
    | cons hw hnil =>
      cases hnil
      simpa using hw
  · intro hS'
    exact ⟨[S'], List.Forall₂.cons hS' List.Forall₂.nil, List.append_nil S'⟩

/-- Explicit `List.Forall₂` membership characterization of `(listFinsetFreeBialgebra step).coalg`.
-/
theorem mem_listFinsetFreeBialgebra_coalg_iff {G : Type u} (step : G → Finset (List G))
    (S S' : List G) :
    S' ∈ (dsimp% (listFinsetFreeBialgebra step).coalg S : Finset (List G)) ↔
      ∃ L : List (List G), List.Forall₂ (fun w g ↦ w ∈ step g) L S ∧ L.flatten = S' :=
  mem_listFinsetFreeCoalg_iff step S S'

/-- Empty-list membership characterization of `(listFinsetFreeBialgebra step).coalg`. -/
theorem mem_listFinsetFreeBialgebra_coalg_nil_iff {G : Type u} (step : G → Finset (List G))
    (S' : List G) :
    S' ∈ (dsimp% (listFinsetFreeBialgebra step).coalg [] : Finset (List G)) ↔ S' = [] := by
  change S' ∈ listFinsetFreeCoalg step [] ↔ S' = []
  simp

/-- Singleton membership characterization of `(listFinsetFreeBialgebra step).coalg`. -/
theorem mem_listFinsetFreeBialgebra_coalg_singleton_iff {G : Type u} (step : G → Finset (List G))
    (g : G) (S' : List G) :
    S' ∈ (dsimp% (listFinsetFreeBialgebra step).coalg [g] : Finset (List G)) ↔ S' ∈ step g := by
  change S' ∈ listFinsetFreeCoalg step [g] ↔ S' ∈ step g
  simp

/-- Concatenation membership characterization of `(listFinsetFreeBialgebra step).coalg`. -/
theorem mem_listFinsetFreeBialgebra_coalg_append_iff {G : Type u} (step : G → Finset (List G))
    (S₁ S₂ S' : List G) :
    S' ∈ (dsimp% (listFinsetFreeBialgebra step).coalg (S₁ ++ S₂) : Finset (List G)) ↔
      ∃ S₁' ∈ (dsimp% (listFinsetFreeBialgebra step).coalg S₁ : Finset (List G)),
        ∃ S₂' ∈ (dsimp% (listFinsetFreeBialgebra step).coalg S₂ : Finset (List G)),
          S' = S₁' ++ S₂' := by
  change S' ∈ listFinsetFreeCoalg step (S₁ ++ S₂) ↔
    ∃ S₁' ∈ listFinsetFreeCoalg step S₁, ∃ S₂' ∈ listFinsetFreeCoalg step S₂, S' = S₁' ++ S₂'
  simp only [mem_listFinsetFreeCoalg_iff]
  have hmem (S : List G) (L : List (List G)) :
      List.Forall₂ (fun w g ↦ w ∈ step g) L S ↔ L ∈ listFinsetDist (List G) (S.map step) := by
    rw [mem_listFinsetDist_iff, List.forall₂_map_right_iff]
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hL' : L ∈ listFinsetDist (List G) (S₁.map step ++ S₂.map step) := by
      rw [← List.map_append]
      exact (hmem (S₁ ++ S₂) L).mp hL
    obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := (listFinsetDist_append L (S₁.map step) (S₂.map step)).mp hL'
    exact ⟨L₁.flatten, ⟨L₁, (hmem S₁ L₁).mpr hL₁, rfl⟩,
      L₂.flatten, ⟨L₂, (hmem S₂ L₂).mpr hL₂, rfl⟩, List.flatten_append⟩
  · rintro ⟨S₁', ⟨L₁, hL₁, rfl⟩, S₂', ⟨L₂, hL₂, rfl⟩, rfl⟩
    refine ⟨L₁ ++ L₂, (hmem (S₁ ++ S₂) (L₁ ++ L₂)).mpr ?_, List.flatten_append⟩
    rw [List.map_append]
    exact (listFinsetDist_append (L₁ ++ L₂) (S₁.map step) (S₂.map step)).mpr
      ⟨L₁, (hmem S₁ L₁).mp hL₁, L₂, (hmem S₂ L₂).mp hL₂, rfl⟩

/-- Coalgebra map of `listFinsetFreeBialgebra step` is `listFinsetFreeCoalg step`. -/
@[simp, grind =]
lemma listFinsetFreeBialgebra_coalg_apply {G : Type u} (step : G → Finset (List G))
    (S : List G) :
    (dsimp% (listFinsetFreeBialgebra step).coalg S) = listFinsetFreeCoalg step S := rfl

/-- Positive non-vacuity witness for `listFinsetFreeBialgebra` on `ULift.{u} Bool` with branching
generator rules `true ↦ {[], [false, true]}` and `false ↦ {[false]}`. -/
theorem listFinsetFreeBialgebra_nontrivial :
    let step : ULift.{u} Bool → Finset (List (ULift.{u} Bool)) := fun b ↦
      if b.down then {[], [ULift.up false, ULift.up true]} else {[ULift.up false]}
    let B := listFinsetFreeBialgebra step
    Nontrivial B.X ∧
      [] ∈ (dsimp% B.coalg [] : Finset (List (ULift.{u} Bool))) ∧
      [ULift.up false] ∈
        (dsimp% B.coalg [ULift.up true, ULift.up false] : Finset (List (ULift.{u} Bool))) ∧
      [ULift.up false, ULift.up true, ULift.up false] ∈
        (dsimp% B.coalg [ULift.up true, ULift.up false] : Finset (List (ULift.{u} Bool))) ∧
      B.alg ≫ B.coalg =
        listMonad.map B.coalg ≫ listFinsetDistributiveLaw.app B.X ≫ finsetFunctor.map B.alg := by
  intro step B
  refine ⟨⟨⟨([] : List (ULift.{u} Bool)), [ULift.up true], fun h ↦ by cases h⟩⟩, ?_, ?_, ?_,
    B.pentagon⟩
  · exact (mem_listFinsetFreeBialgebra_coalg_nil_iff step []).mpr rfl
  · refine (mem_listFinsetFreeBialgebra_coalg_append_iff step [ULift.up true] [ULift.up false]
      [ULift.up false]).mpr ⟨[], ?_, [ULift.up false], ?_, rfl⟩
    · exact (mem_listFinsetFreeBialgebra_coalg_singleton_iff step (ULift.up true) []).mpr (by
        simp [step])
    · exact (mem_listFinsetFreeBialgebra_coalg_singleton_iff step (ULift.up false)
        [ULift.up false]).mpr (by simp [step])
  · refine (mem_listFinsetFreeBialgebra_coalg_append_iff step [ULift.up true] [ULift.up false]
      [ULift.up false, ULift.up true, ULift.up false]).mpr
      ⟨[ULift.up false, ULift.up true], ?_, [ULift.up false], ?_, rfl⟩
    · exact (mem_listFinsetFreeBialgebra_coalg_singleton_iff step (ULift.up true)
        [ULift.up false, ULift.up true]).mpr (by simp [step])
    · exact (mem_listFinsetFreeBialgebra_coalg_singleton_iff step (ULift.up false)
        [ULift.up false]).mpr (by simp [step])

end ListFinsetDistributiveLaw

end PaperLib.CategoryTheory
