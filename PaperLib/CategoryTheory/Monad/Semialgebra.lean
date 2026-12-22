module

public import PaperLib.CategoryTheory.Monad.DistributiveLaw
public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw

/-!
# Eilenberg–Moore Semialgebras, Weak Distributive Laws, and Strict Monad Liftings

This module develops the category-theoretic foundations of Eilenberg–Moore semialgebras for a
monad `M : Monad C`, weak distributive laws `WeakDistributiveLaw S T` (dropping the left unit
coherence axiom of a Beck distributive law), and strict liftings of a monad `T` to `S.Algebra`
and `S.Semialgebra` over the respective forgetful functors to `C`, proved under standard Lean
axioms.

## Main declarations

1. **Semialgebras (`CategoryTheory.Monad.Semialgebra`)**:
   - `CategoryTheory.Monad.Semialgebra`, `CategoryTheory.Monad.Semialgebra.Hom`,
     `CategoryTheory.Monad.Semialgebra.instCategory`, `CategoryTheory.Monad.Semialgebra.hom_ext`,
     `CategoryTheory.Monad.Semialgebra.isoMk`: category of `M`-semialgebras `(A, a)` satisfying
     `M.μ.app A ≫ a = M.map a ≫ a` without requiring the unit law.
   - `CategoryTheory.Monad.Semialgebra.forget`, `CategoryTheory.Monad.Semialgebra.ofAlgebra`,
     `CategoryTheory.Monad.Semialgebra.free`: faithful isomorphism-reflecting forgetful functor,
     fully faithful inclusion `M.Algebra ⥤ M.Semialgebra`, and free semialgebra functor.
   - `CategoryTheory.Monad.Semialgebra.map_η_comp_map_a_comp_a`,
     `CategoryTheory.Monad.Semialgebra.a_comp_η_comp_a`,
     `CategoryTheory.Monad.Semialgebra.idempotent`: unit-absorption identities and idempotence
     of `M.η.app X.A ≫ X.a`.
2. **Weak distributive laws (`CategoryTheory.Monad.WeakDistributiveLaw`)**:
   - `CategoryTheory.Monad.WeakDistributiveLaw`,
     `CategoryTheory.Monad.DistributiveLaw.toWeakDistributiveLaw`,
     `CategoryTheory.Monad.WeakDistributiveLaw.IsStrong`,
     `CategoryTheory.Monad.WeakDistributiveLaw.liftedSemialgebraMonad`: natural transformations
     `S ∘ T ⟹ T ∘ S` satisfying right-unit and both multiplication coherences, characterization
     of strong laws, and induced lifted monad on `S.Semialgebra`.
3. **Monad liftings (`CategoryTheory.Monad.AlgebraMonadLifting`,
   `CategoryTheory.Monad.SemialgebraStrictLifting`,
   `CategoryTheory.Monad.SemialgebraMonadLifting`)**:
   - `CategoryTheory.Monad.AlgebraMonadLifting`,
     `CategoryTheory.Monad.StrictLifting.equivMonadLifting`: monads on `S.Algebra` commuting
     strictly with `S.forget` and their equivalence with `StrictLifting S T`.
   - `CategoryTheory.Monad.SemialgebraStrictLifting`,
     `CategoryTheory.Monad.SemialgebraMonadLifting`,
     `CategoryTheory.Monad.SemialgebraStrictLifting.equivMonadLifting`: strict liftings of `T`
     to `S.Semialgebra` and their equivalence with genuine monads on `S.Semialgebra` commuting
     strictly with `Semialgebra.forget S`.
4. **Separating witnesses on `Type 0`**:
   - `CategoryTheory.Monad.constTrueIdSemialgebra`,
     `CategoryTheory.Monad.not_essSurj_ofAlgebra_id_type`: semialgebras strictly extend
     Eilenberg–Moore algebras.
   - `CategoryTheory.Monad.setExceptWeakDistributiveLaw`,
     `CategoryTheory.Monad.not_isStrong_setExceptWeakDistributiveLaw`: weak distributive law of
     `setTypeMonad` over `exceptTypeMonad E` even when no strong Beck distributive law exists.

## References

* Daniela Petrişan, Ralph Sarkis, *Semialgebras and Weak Distributive Laws*, arXiv:2106.13489
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.Monad

universe v u

section Semialgebra

variable {C : Type u} [Category.{v} C]

/-- An Eilenberg–Moore semialgebra for a monad `M : Monad C`, consisting of an object `A : C`
and a structure morphism `a : M.obj A ⟶ A` satisfying the associativity axiom without requiring
the unit axiom. -/
structure Semialgebra (M : Monad C) : Type max u v where
  /-- The underlying object associated to a semialgebra. -/
  A : C
  /-- The structure morphism associated to a semialgebra. -/
  a : (M : C ⥤ C).obj A ⟶ A
  /-- The associativity axiom `M.μ.app A ≫ a = M.map a ≫ a`. -/
  assoc : M.μ.app A ≫ a = (M : C ⥤ C).map a ≫ a := by cat_disch

attribute [reassoc] Semialgebra.assoc

namespace Semialgebra

/-- A morphism of Eilenberg–Moore semialgebras for the monad `M`. -/
@[ext]
structure Hom {M : Monad C} (X Y : M.Semialgebra) where
  /-- The underlying morphism in `C`. -/
  f : X.A ⟶ Y.A
  /-- Compatibility with the semialgebra structure morphisms. -/
  h : (M : C ⥤ C).map f ≫ Y.a = X.a ≫ f := by cat_disch

attribute [reassoc (attr := simp)] Hom.h

/-- Default identity endomorphism on `X : M.Semialgebra`. -/
instance instInhabitedHom {M : Monad C} (X : M.Semialgebra) : Inhabited (Hom X X) :=
  ⟨{ f := 𝟙 X.A }⟩

/-- Category instance on `M.Semialgebra`. -/
@[simps]
instance instCategory {M : Monad C} : Category (M.Semialgebra) where
  Hom := Hom
  id X := { f := 𝟙 X.A }
  comp f g :=
    { f := f.f ≫ g.f
      h := by rw [(M : C ⥤ C).map_comp, Category.assoc, g.h, f.h_assoc] }

attribute [grind =] id_f comp_f

/-- Extensionality for morphisms in `M.Semialgebra` via their underlying morphisms in `C`. -/
@[ext]
lemma hom_ext {M : Monad C} {X Y : M.Semialgebra} {f g : X ⟶ Y} (h : f.f = g.f) : f = g :=
  Hom.ext h

/-- Construct an isomorphism of semialgebras from an isomorphism of carriers commuting with the
structure morphisms. -/
@[simps]
def isoMk {M : Monad C} {X Y : M.Semialgebra} (h : X.A ≅ Y.A)
    (w : (M : C ⥤ C).map h.hom ≫ Y.a = X.a ≫ h.hom := by cat_disch) : X ≅ Y where
  hom := { f := h.hom, h := w }
  inv :=
    { f := h.inv
      h := by
        rw [h.eq_comp_inv, Category.assoc, ← w, ← (M : C ⥤ C).map_comp_assoc, h.inv_hom_id,
          (M : C ⥤ C).map_id, Category.id_comp] }

attribute [grind =] isoMk_hom_f isoMk_inv_f

/-- The forgetful functor from `M.Semialgebra` to `C`, forgetting the semialgebra structure. -/
@[simps]
def forget (M : Monad C) : M.Semialgebra ⥤ C where
  obj X := X.A
  map f := f.f

attribute [grind =] forget_obj forget_map

/-- Given a semialgebra morphism whose underlying morphism is an isomorphism, the semialgebra
morphism itself is an isomorphism. -/
theorem iso_of_iso {M : Monad C} {X Y : M.Semialgebra} (f : X ⟶ Y) [IsIso f.f] : IsIso f :=
  ⟨⟨{ f := inv f.f
      h := by
        rw [IsIso.eq_comp_inv, Category.assoc, ← f.h, ← (M : C ⥤ C).map_comp_assoc,
          IsIso.inv_hom_id, (M : C ⥤ C).map_id, Category.id_comp] }, by cat_disch⟩⟩

/-- The forgetful functor `Semialgebra.forget M` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget (M : Monad C) : (forget M).ReflectsIsomorphisms where
  reflects {_ _} f [IsIso f.f] := iso_of_iso f

/-- The forgetful functor `Semialgebra.forget M` is faithful. -/
instance instFaithfulForget (M : Monad C) : (forget M).Faithful where
  map_injective h := hom_ext h

/-- Given a semialgebra morphism whose carrier morphism is an epimorphism, the semialgebra
morphism is an epimorphism. -/
theorem epi_of_epi {M : Monad C} {X Y : M.Semialgebra} (f : X ⟶ Y) [h : Epi f.f] : Epi f :=
  (forget M).epi_of_epi_map h

/-- Given a semialgebra morphism whose carrier morphism is a monomorphism, the semialgebra
morphism is a monomorphism. -/
theorem mono_of_mono {M : Monad C} {X Y : M.Semialgebra} (f : X ⟶ Y) [h : Mono f.f] : Mono f :=
  (forget M).mono_of_mono_map h

/-- Canonical inclusion of Eilenberg–Moore `M`-algebras into `M`-semialgebras, forgetting the
unit axiom. -/
@[simps]
def ofAlgebra (M : Monad C) : M.Algebra ⥤ M.Semialgebra where
  obj A := { A := A.A, a := A.a, assoc := A.assoc }
  map f := { f := f.f, h := f.h }

attribute [grind =] ofAlgebra_obj_A ofAlgebra_obj_a ofAlgebra_map_f

/-- `Semialgebra.ofAlgebra M` is fully faithful. -/
def fullyFaithfulOfAlgebra (M : Monad C) : (ofAlgebra M).FullyFaithful where
  preimage g := { f := g.f, h := g.h }
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- `Semialgebra.ofAlgebra M` is full. -/
instance instFullOfAlgebra (M : Monad C) : (ofAlgebra M).Full :=
  (fullyFaithfulOfAlgebra M).full

/-- `Semialgebra.ofAlgebra M` is faithful. -/
instance instFaithfulOfAlgebra (M : Monad C) : (ofAlgebra M).Faithful :=
  (fullyFaithfulOfAlgebra M).faithful

/-- `Semialgebra.ofAlgebra M` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem ofAlgebra_comp_forget (M : Monad C) : ofAlgebra M ⋙ forget M = M.forget := rfl

/-- The canonical functor `C ⥤ M.Semialgebra` sending an object `X` to `(M.obj X, M.μ.app X)`
(the free `M`-algebra viewed as an `M`-semialgebra). -/
@[simps]
def free (M : Monad C) : C ⥤ M.Semialgebra where
  obj X := { A := M.obj X, a := M.μ.app X, assoc := (M.assoc X).symm }
  map f := { f := M.map f, h := M.μ.naturality f }

attribute [grind =] free_obj_A free_obj_a free_map_f

/-- `Semialgebra.free M` factors strictly as `M.free ⋙ Semialgebra.ofAlgebra M`. -/
theorem free_eq_free_comp_ofAlgebra (M : Monad C) : free M = M.free ⋙ ofAlgebra M := rfl

/-- `Semialgebra.free M ⋙ Semialgebra.forget M` equals the underlying endofunctor of `M`. -/
@[simp, grind =]
theorem free_comp_forget (M : Monad C) : free M ⋙ forget M = (M : C ⥤ C) := rfl

/-- Default inhabited `M`-semialgebra when `C` is inhabited. -/
instance instInhabited [Inhabited C] (M : Monad C) : Inhabited (M.Semialgebra) :=
  ⟨(free M).obj default⟩

/-- Right-unit absorption for a semialgebra `X`:
`M.map (M.η.app X.A) ≫ M.map X.a ≫ X.a = X.a`. -/
@[reassoc]
theorem map_η_comp_map_a_comp_a {M : Monad C} (X : M.Semialgebra) :
    M.map (M.η.app X.A) ≫ M.map X.a ≫ X.a = X.a := by
  have hru : M.map (M.η.app X.A) ≫ M.μ.app X.A = 𝟙 (M.obj X.A) := M.right_unit X.A
  rw [← X.assoc, reassoc_of% hru]

/-- Left-unit absorption for a semialgebra `X`: `X.a ≫ M.η.app X.A ≫ X.a = X.a`. -/
@[reassoc]
theorem a_comp_η_comp_a {M : Monad C} (X : M.Semialgebra) :
    X.a ≫ M.η.app X.A ≫ X.a = X.a := by
  rw [← Category.assoc, Monad.unit_naturality C M X.a, Category.assoc, ← X.assoc,
    M.left_unit_assoc]

/-- For every `M`-semialgebra `X`, the endomorphism `M.η.app X.A ≫ X.a : X.A ⟶ X.A` is
idempotent. -/
@[reassoc]
theorem idempotent {M : Monad C} (X : M.Semialgebra) :
    (M.η.app X.A ≫ X.a) ≫ (M.η.app X.A ≫ X.a) = M.η.app X.A ≫ X.a := by
  rw [Category.assoc, X.a_comp_η_comp_a]

end Semialgebra

end Semialgebra

section WeakDistributiveLawAndLiftings

variable {C : Type u} [Category.{v} C]

/-- A weak distributive law of a monad `S` over a monad `T` on `C`: a natural transformation
`(T : C ⥤ C) ⋙ (S : C ⥤ C) ⟶ (S : C ⥤ C) ⋙ (T : C ⥤ C)` (`S.obj (T.obj X) ⟶ T.obj (S.obj X)`)
satisfying right-unit coherence for `T.η` and multiplication coherences for `S.μ` and `T.μ`,
dropping left-unit coherence for `S.η`. -/
@[ext]
structure WeakDistributiveLaw (S T : Monad C) extends
    ((T : C ⥤ C) ⋙ (S : C ⥤ C) ⟶ (S : C ⥤ C) ⋙ (T : C ⥤ C)) where
  /-- Right unit coherence: `S.map (T.η.app X) ≫ app X = T.η.app (S.obj X)`. -/
  unit_right (X : C) : S.map (T.η.app X) ≫ app X = T.η.app (S.obj X) := by cat_disch
  /-- Left multiplication coherence for `S.μ`. -/
  mul_left (X : C) :
      S.μ.app (T.obj X) ≫ app X =
        S.map (app X) ≫ app (S.obj X) ≫ T.map (S.μ.app X) := by cat_disch
  /-- Right multiplication coherence for `T.μ`. -/
  mul_right (X : C) :
      S.map (T.μ.app X) ≫ app X =
        app (T.obj X) ≫ T.map (app X) ≫ T.μ.app (S.obj X) := by cat_disch

attribute [reassoc (attr := simp)] WeakDistributiveLaw.unit_right
attribute [reassoc] WeakDistributiveLaw.mul_left WeakDistributiveLaw.mul_right

namespace WeakDistributiveLaw

variable {S T : Monad C}

/-- Componentwise extensionality for weak distributive laws. -/
@[ext]
lemma ext_app {l₁ l₂ : WeakDistributiveLaw S T} (h : ∀ X : C, l₁.app X = l₂.app X) : l₁ = l₂ :=
  WeakDistributiveLaw.ext (funext h)

/-- Naturality of the components of `l : WeakDistributiveLaw S T`. -/
@[reassoc]
lemma app_naturality (l : WeakDistributiveLaw S T) ⦃X Y : C⦄ (f : X ⟶ Y) :
    S.map (T.map f) ≫ l.app Y = l.app X ≫ T.map (S.map f) :=
  l.toNatTrans.naturality f

/-- A weak distributive law `l : WeakDistributiveLaw S T` is strong if it also satisfies left
unit coherence `S.η.app (T.obj X) ≫ l.app X = T.map (S.η.app X)` for every `X : C`. -/
def IsStrong (l : WeakDistributiveLaw S T) : Prop :=
  ∀ X : C, S.η.app (T.obj X) ≫ l.app X = T.map (S.η.app X)

/-- Definitional unfolding of `WeakDistributiveLaw.IsStrong`. -/
lemma isStrong_def (l : WeakDistributiveLaw S T) :
    l.IsStrong = (∀ X : C, S.η.app (T.obj X) ≫ l.app X = T.map (S.η.app X)) := rfl

/-- Characterization of `WeakDistributiveLaw.IsStrong`. -/
@[simp, grind =]
lemma isStrong_iff (l : WeakDistributiveLaw S T) :
    l.IsStrong ↔ ∀ X : C, S.η.app (T.obj X) ≫ l.app X = T.map (S.η.app X) := Iff.rfl

/-- Promote a weak distributive law satisfying `IsStrong` to a Beck `DistributiveLaw`. -/
def toDistributiveLaw (l : WeakDistributiveLaw S T) (hl : l.IsStrong) : DistributiveLaw S T where
  toNatTrans := l.toNatTrans
  unit_left X := isStrong_iff l |>.mp hl X
  unit_right X := l.unit_right X
  mul_left X := l.mul_left X
  mul_right X := l.mul_right X

/-- Component of `l.toDistributiveLaw hl` at `X`. -/
@[simp, grind =]
lemma toDistributiveLaw_app (l : WeakDistributiveLaw S T) (hl : l.IsStrong) (X : C) :
    (l.toDistributiveLaw hl).app X = l.app X := rfl

end WeakDistributiveLaw

/-- Forget the left unit coherence of a Beck `DistributiveLaw` to obtain a
`WeakDistributiveLaw`. -/
def DistributiveLaw.toWeakDistributiveLaw {S T : Monad C} (l : DistributiveLaw S T) :
    WeakDistributiveLaw S T where
  toNatTrans := l.toNatTrans
  unit_right X := l.unit_right X
  mul_left X := l.mul_left X
  mul_right X := l.mul_right X

/-- Component of `l.toWeakDistributiveLaw` at `X`. -/
@[simp, grind =]
lemma DistributiveLaw.toWeakDistributiveLaw_app {S T : Monad C} (l : DistributiveLaw S T)
    (X : C) : l.toWeakDistributiveLaw.app X = l.app X := rfl

/-- `DistributiveLaw.toWeakDistributiveLaw` is injective. -/
theorem DistributiveLaw.toWeakDistributiveLaw_injective {S T : Monad C} :
    Function.Injective (DistributiveLaw.toWeakDistributiveLaw (S := S) (T := T)) := by
  intro l₁ l₂ h
  ext X
  exact congrArg (fun w : WeakDistributiveLaw S T ↦ w.app X) h

/-- Every Beck distributive law gives a strong weak distributive law, and the image of
`DistributiveLaw.toWeakDistributiveLaw` is `{l | l.IsStrong}`. -/
theorem WeakDistributiveLaw.range_toWeakDistributiveLaw (S T : Monad C) :
    Set.range (DistributiveLaw.toWeakDistributiveLaw (S := S) (T := T)) =
      {l : WeakDistributiveLaw S T | l.IsStrong} := by
  ext l
  simp only [Set.mem_range, Set.mem_ofPred_eq, isStrong_iff]
  refine ⟨?_, fun hl ↦ ⟨l.toDistributiveLaw hl, by ext X; rfl⟩⟩
  rintro ⟨d, rfl⟩ X
  exact d.unit_left X

/-- A genuine monad on `S.Algebra` lifting `T : Monad C` strictly along `S.forget`. -/
@[ext]
structure AlgebraMonadLifting (S T : Monad C) where
  /-- The lifted monad on `S.Algebra`. -/
  lifted : Monad S.Algebra
  /-- Strict commutation of the underlying endofunctors over `S.forget`. -/
  forget_comp : (lifted : S.Algebra ⥤ S.Algebra) ⋙ S.forget = S.forget ⋙ (T : C ⥤ C)
  /-- Strict commutation of the monad units over `S.forget`. -/
  forget_η :
      Functor.whiskerRight lifted.η S.forget ≫ eqToHom forget_comp =
        Functor.whiskerLeft S.forget T.η
  /-- Strict commutation of the monad multiplications over `S.forget`. -/
  forget_μ :
      Functor.whiskerRight lifted.μ S.forget ≫ eqToHom forget_comp =
        eqToHom (by
          calc ((lifted : S.Algebra ⥤ S.Algebra) ⋙ (lifted : S.Algebra ⥤ S.Algebra)) ⋙ S.forget
              = (lifted : S.Algebra ⥤ S.Algebra) ⋙
                  ((lifted : S.Algebra ⥤ S.Algebra) ⋙ S.forget) := Functor.assoc _ _ _
            _ = (lifted : S.Algebra ⥤ S.Algebra) ⋙ (S.forget ⋙ (T : C ⥤ C)) := by
                  rw [forget_comp]
            _ = ((lifted : S.Algebra ⥤ S.Algebra) ⋙ S.forget) ⋙ (T : C ⥤ C) :=
                  (Functor.assoc _ _ _).symm
            _ = (S.forget ⋙ (T : C ⥤ C)) ⋙ (T : C ⥤ C) := by rw [forget_comp]
            _ = S.forget ⋙ ((T : C ⥤ C) ⋙ (T : C ⥤ C)) := Functor.assoc _ _ _) ≫
          Functor.whiskerLeft S.forget T.μ

private lemma algebra_eqToHom_f {S : Monad C} {A B : S.Algebra} (h : A = B) :
    (eqToHom h).f = eqToHom (congrArg Algebra.A h) := by
  subst h; rfl

private lemma monad_ext_of_functor {D : Type*} [Category D] {M₁ M₂ : Monad D}
    (hF : (M₁ : D ⥤ D) = (M₂ : D ⥤ D))
    (hη : ∀ X : D, M₁.η.app X ≫ eqToHom (Functor.congr_obj hF X) = M₂.η.app X)
    (hμ : ∀ X : D,
      eqToHom (by
        calc M₂.obj (M₂.obj X)
            = M₂.obj (M₁.obj X) := congrArg M₂.obj (Functor.congr_obj hF.symm X)
          _ = M₁.obj (M₁.obj X) := Functor.congr_obj hF.symm (M₁.obj X)) ≫
        M₁.μ.app X ≫ eqToHom (Functor.congr_obj hF X) = M₂.μ.app X) :
    M₁ = M₂ := by
  cases M₁ with | mk F₁ η₁ μ₁ a₁ l₁ r₁ =>
  cases M₂ with | mk F₂ η₂ μ₂ a₂ l₂ r₂ =>
  dsimp at hF hη hμ
  subst hF
  congr 1
  · ext X
    simpa using hη X
  · ext X
    simpa using hμ X

private lemma algebra_eq_of_fields {S : Monad C} {X Y : S.Algebra} (hA : X.A = Y.A)
    (ha : S.map (eqToHom hA.symm) ≫ X.a ≫ eqToHom hA = Y.a) : X = Y := by
  cases X with | mk A₁ a₁ u₁ asc₁ =>
  cases Y with | mk A₂ a₂ u₂ asc₂ =>
  dsimp at hA ha
  subst hA
  simp only [eqToHom_refl, (S : C ⥤ C).map_id, Category.id_comp, Category.comp_id] at ha
  subst ha
  rfl

/-- Equivalence between `StrictLifting S T` and `AlgebraMonadLifting S T`. -/
def StrictLifting.equivMonadLifting {S T : Monad C} :
    StrictLifting S T ≃ AlgebraMonadLifting S T where
  toFun L :=
    { lifted := L.toMonad
      forget_comp := L.toMonad_comp_forget
      forget_η := by
        ext A
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          CategoryTheory.eqToHom_app]
        change T.η.app A.A ≫ eqToHom rfl = T.η.app A.A
        rw [eqToHom_refl, Category.comp_id]
      forget_μ := by
        ext A
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          CategoryTheory.eqToHom_app]
        change T.μ.app A.A ≫ eqToHom rfl = eqToHom rfl ≫ T.μ.app A.A
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] }
  invFun M :=
    StrictLifting.ofMonad M.lifted
      (fun A ↦ (Functor.congr_obj M.forget_comp A : (M.lifted.obj A).A = T.obj A.A))
      (fun {A B} f ↦ by
        let hA : (M.lifted.obj A).A = T.obj A.A := Functor.congr_obj M.forget_comp A
        let hB : (M.lifted.obj B).A = T.obj B.A := Functor.congr_obj M.forget_comp B
        have hm : (M.lifted.map f).f = eqToHom hA ≫ T.map f.f ≫ eqToHom hB.symm :=
          Functor.congr_hom M.forget_comp f
        change eqToHom hA.symm ≫ (M.lifted.map f).f ≫ eqToHom hB = T.map f.f
        rw [hm, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id])
      (fun A ↦ by
        let hA : (M.lifted.obj A).A = T.obj A.A := Functor.congr_obj M.forget_comp A
        have h := NatTrans.congr_app M.forget_η A
        rw [NatTrans.comp_app, CategoryTheory.eqToHom_app] at h
        dsimp at h
        exact h)
      (fun A ↦ by
        let hA : (M.lifted.obj A).A = T.obj A.A := Functor.congr_obj M.forget_comp A
        let hAA : (M.lifted.obj (M.lifted.obj A)).A = T.obj (T.obj A.A) :=
          (Functor.congr_obj M.forget_comp (M.lifted.obj A) :
            (M.lifted.obj (M.lifted.obj A)).A = T.obj (M.lifted.obj A).A).trans
            (congrArg T.obj hA)
        have h := NatTrans.congr_app M.forget_μ A
        rw [NatTrans.comp_app, NatTrans.comp_app, CategoryTheory.eqToHom_app,
          CategoryTheory.eqToHom_app] at h
        dsimp at h
        have h' : (M.lifted.μ.app A).f ≫ eqToHom hA = eqToHom hAA ≫ T.μ.app A.A := h
        change eqToHom hAA.symm ≫ (M.lifted.μ.app A).f ≫ eqToHom hA = T.μ.app A.A
        rw [h', eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  left_inv L := StrictLifting.ofMonad_toMonad L
  right_inv M := by
    let hA (A : S.Algebra) : (M.lifted.obj A).A = T.obj A.A :=
      Functor.congr_obj M.forget_comp A
    apply AlgebraMonadLifting.ext
    refine monad_ext_of_functor ?_ ?_ ?_
    · refine Functor.ext (fun A ↦ (algebra_eq_of_fields (hA A) rfl).symm) fun A B f ↦ ?_
      ext
      simp only [StrictLifting.toMonad_map_f, Algebra.comp_f, algebra_eqToHom_f]
      have hm : (M.lifted.map f).f = eqToHom (hA A) ≫ T.map f.f ≫ eqToHom (hA B).symm :=
        Functor.congr_hom M.forget_comp f
      rw [hm]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      change T.map f.f = eqToHom rfl ≫ T.map f.f ≫ eqToHom rfl
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    · intro A
      ext
      simp only [Algebra.comp_f, StrictLifting.toMonad_η_app_f, algebra_eqToHom_f]
      have h := NatTrans.congr_app M.forget_η A
      rw [NatTrans.comp_app, CategoryTheory.eqToHom_app] at h
      dsimp at h
      have h' : (M.lifted.η.app A).f ≫ eqToHom (hA A) = T.η.app A.A := h
      change T.η.app A.A ≫ eqToHom (hA A).symm = (M.lifted.η.app A).f
      rw [← h', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · intro A
      ext
      simp only [Algebra.comp_f, StrictLifting.toMonad_μ_app_f, algebra_eqToHom_f]
      let hAA : (M.lifted.obj (M.lifted.obj A)).A = T.obj (T.obj A.A) :=
        (hA (M.lifted.obj A)).trans (congrArg T.obj (hA A))
      have h := NatTrans.congr_app M.forget_μ A
      rw [NatTrans.comp_app, NatTrans.comp_app, CategoryTheory.eqToHom_app,
        CategoryTheory.eqToHom_app] at h
      dsimp at h
      have h' : (M.lifted.μ.app A).f ≫ eqToHom (hA A) = eqToHom hAA ≫ T.μ.app A.A := h
      change eqToHom hAA ≫ T.μ.app A.A ≫ eqToHom (hA A).symm = (M.lifted.μ.app A).f
      rw [← Category.assoc, ← h', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Forward action of `StrictLifting.equivMonadLifting` on underlying monads. -/
@[simp, grind =]
lemma StrictLifting.equivMonadLifting_apply_lifted {S T : Monad C} (L : StrictLifting S T) :
    (StrictLifting.equivMonadLifting L).lifted = L.toMonad := rfl

/-- A strict lifting of a monad `T` to `S.Semialgebra` agreeing strictly with `T` over
`Semialgebra.forget S`. -/
@[ext]
structure SemialgebraStrictLifting (S T : Monad C) where
  /-- The lifted `S`-semialgebra structure morphism on `T.obj A.A` for each `A : S.Semialgebra`. -/
  str (A : S.Semialgebra) : S.obj (T.obj A.A) ⟶ T.obj A.A
  /-- `S`-semialgebra associativity law for `str A`. -/
  str_assoc (A : S.Semialgebra) :
      S.μ.app (T.obj A.A) ≫ str A = S.map (str A) ≫ str A := by cat_disch
  /-- Compatibility of `str` with `S`-semialgebra morphisms `f : A ⟶ B` via `T.map f.f`. -/
  str_hom {A B : S.Semialgebra} (f : A ⟶ B) :
      S.map (T.map f.f) ≫ str B = str A ≫ T.map f.f := by cat_disch
  /-- Compatibility of `str` with `T.η.app A.A`. -/
  str_η (A : S.Semialgebra) : S.map (T.η.app A.A) ≫ str A = A.a ≫ T.η.app A.A := by cat_disch
  /-- Compatibility of `str` with `T.μ.app A.A`. -/
  str_μ (A : S.Semialgebra) : S.map (T.μ.app A.A) ≫ str A =
      str { A := T.obj A.A, a := str A, assoc := str_assoc A } ≫ T.μ.app A.A := by cat_disch

/-- A genuine monad on `S.Semialgebra` lifting `T : Monad C` strictly along
`Semialgebra.forget S`. -/
@[ext]
structure SemialgebraMonadLifting (S T : Monad C) where
  /-- The lifted monad on `S.Semialgebra`. -/
  lifted : Monad S.Semialgebra
  /-- Strict commutation of the underlying endofunctors over `Semialgebra.forget S`. -/
  forget_comp :
      (lifted : S.Semialgebra ⥤ S.Semialgebra) ⋙ Semialgebra.forget S =
        Semialgebra.forget S ⋙ (T : C ⥤ C)
  /-- Strict commutation of the monad units over `Semialgebra.forget S`. -/
  forget_η :
      Functor.whiskerRight lifted.η (Semialgebra.forget S) ≫ eqToHom forget_comp =
        Functor.whiskerLeft (Semialgebra.forget S) T.η
  /-- Strict commutation of the monad multiplications over `Semialgebra.forget S`. -/
  forget_μ :
      Functor.whiskerRight lifted.μ (Semialgebra.forget S) ≫ eqToHom forget_comp =
        eqToHom (by
          calc ((lifted : S.Semialgebra ⥤ S.Semialgebra) ⋙
                  (lifted : S.Semialgebra ⥤ S.Semialgebra)) ⋙ Semialgebra.forget S
              = (lifted : S.Semialgebra ⥤ S.Semialgebra) ⋙
                  ((lifted : S.Semialgebra ⥤ S.Semialgebra) ⋙ Semialgebra.forget S) :=
                  Functor.assoc _ _ _
            _ = (lifted : S.Semialgebra ⥤ S.Semialgebra) ⋙
                  (Semialgebra.forget S ⋙ (T : C ⥤ C)) := by rw [forget_comp]
            _ = ((lifted : S.Semialgebra ⥤ S.Semialgebra) ⋙ Semialgebra.forget S) ⋙
                  (T : C ⥤ C) := (Functor.assoc _ _ _).symm
            _ = (Semialgebra.forget S ⋙ (T : C ⥤ C)) ⋙ (T : C ⥤ C) := by rw [forget_comp]
            _ = Semialgebra.forget S ⋙ ((T : C ⥤ C) ⋙ (T : C ⥤ C)) := Functor.assoc _ _ _) ≫
          Functor.whiskerLeft (Semialgebra.forget S) T.μ

namespace SemialgebraStrictLifting

variable {S T : Monad C}

/-- Extensionality for `SemialgebraStrictLifting S T` via structure maps. -/
@[ext]
lemma ext_str {L₁ L₂ : SemialgebraStrictLifting S T}
    (h : ∀ A : S.Semialgebra, L₁.str A = L₂.str A) : L₁ = L₂ :=
  SemialgebraStrictLifting.ext (funext h)

/-- The monad on `S.Semialgebra` associated to `L : SemialgebraStrictLifting S T`. -/
@[simps!]
def toMonad (L : SemialgebraStrictLifting S T) : Monad S.Semialgebra where
  toFunctor :=
    { obj A := { A := T.obj A.A, a := L.str A, assoc := L.str_assoc A }
      map f := { f := T.map f.f, h := L.str_hom f }
      map_id A := by ext; exact (T : C ⥤ C).map_id A.A
      map_comp f g := by ext; exact (T : C ⥤ C).map_comp f.f g.f }
  η :=
    { app A := { f := T.η.app A.A, h := L.str_η A }
      naturality _ _ f := by ext; exact T.η.naturality f.f }
  μ :=
    { app A := { f := T.μ.app A.A, h := L.str_μ A }
      naturality _ _ f := by ext; exact T.μ.naturality f.f }
  assoc A := by ext; exact T.assoc A.A
  left_unit A := by ext; exact T.left_unit A.A
  right_unit A := by ext; exact T.right_unit A.A

attribute [grind =] toMonad_obj_A toMonad_obj_a toMonad_map_f toMonad_η_app_f toMonad_μ_app_f

/-- `L.toMonad` commutes strictly with `Semialgebra.forget S`. -/
theorem toMonad_comp_forget (L : SemialgebraStrictLifting S T) :
    (L.toMonad : S.Semialgebra ⥤ S.Semialgebra) ⋙ Semialgebra.forget S =
      Semialgebra.forget S ⋙ (T : C ⥤ C) := rfl

/-- Construct a `SemialgebraStrictLifting S T` from any `M : Monad S.Semialgebra` agreeing
strictly with `T` over `Semialgebra.forget S`. -/
def ofMonad (M : Monad S.Semialgebra) (hobj : ∀ A : S.Semialgebra, (M.obj A).A = T.obj A.A)
    (hmap : ∀ {A B : S.Semialgebra} (f : A ⟶ B),
      eqToHom (hobj A).symm ≫ (M.map f).f ≫ eqToHom (hobj B) = T.map f.f)
    (hη : ∀ A : S.Semialgebra, (M.η.app A).f ≫ eqToHom (hobj A) = T.η.app A.A)
    (hμ : ∀ A : S.Semialgebra,
      eqToHom ((hobj (M.obj A)).trans (congrArg T.obj (hobj A))).symm ≫
        (M.μ.app A).f ≫ eqToHom (hobj A) = T.μ.app A.A) :
    SemialgebraStrictLifting S T :=
  have hsAlg {B : S.Semialgebra} {X : C} (h : B.A = X) :
      S.μ.app X ≫ (S.map (eqToHom h.symm) ≫ B.a ≫ eqToHom h) =
        S.map (S.map (eqToHom h.symm) ≫ B.a ≫ eqToHom h) ≫
          (S.map (eqToHom h.symm) ≫ B.a ≫ eqToHom h) := by
    subst h; simp [B.assoc]
  have hsHom {A₁ A₂ B₁ B₂ : C} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂)
      {a₁ : S.obj A₁ ⟶ A₁} {a₂ : S.obj A₂ ⟶ A₂} {f : A₁ ⟶ A₂} {g : B₁ ⟶ B₂}
      (hf : S.map f ≫ a₂ = a₁ ≫ f) (hg : eqToHom h₁.symm ≫ f ≫ eqToHom h₂ = g) :
      S.map g ≫ (S.map (eqToHom h₂.symm) ≫ a₂ ≫ eqToHom h₂) =
        (S.map (eqToHom h₁.symm) ≫ a₁ ≫ eqToHom h₁) ≫ g := by
    subst h₁; subst h₂; subst hg; simpa using hf
  { str A := S.map (eqToHom (hobj A).symm) ≫ (M.obj A).a ≫ eqToHom (hobj A)
    str_assoc A := hsAlg (hobj A)
    str_hom f := hsHom (hobj _) (hobj _) (M.map f).h (hmap f)
    str_η A := by
      simpa using hsHom rfl (hobj A) (M.η.app A).h
        (by rw [eqToHom_refl, Category.id_comp, hη A])
    str_μ A := by
      let B₀ : S.Semialgebra :=
        { A := T.obj A.A
          a := S.map (eqToHom (hobj A).symm) ≫ (M.obj A).a ≫ eqToHom (hobj A)
          assoc := hsAlg (hobj A) }
      let φ : B₀ ⟶ M.obj A :=
        { f := eqToHom (hobj A).symm
          h := by
            dsimp [B₀]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }
      have hMφ := (M.map φ).h
      have hm := hmap φ
      dsimp [φ] at hm
      rw [eqToHom_map (T : C ⥤ C) (hobj A).symm] at hm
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
      change S.map (T.μ.app A.A) ≫ _ =
        (S.map (eqToHom (hobj B₀).symm) ≫ (M.obj B₀).a ≫ eqToHom (hobj B₀)) ≫ T.μ.app A.A
      rw [hB]
      exact hsHom p2 (hobj A) (M.μ.app A).h (hμ A) }

/-- Evaluation of `(ofMonad M ...).str A`. -/
@[simp, grind =]
lemma ofMonad_str (M : Monad S.Semialgebra)
    (hobj : ∀ A : S.Semialgebra, (M.obj A).A = T.obj A.A)
    (hmap : ∀ {A B : S.Semialgebra} (f : A ⟶ B),
      eqToHom (hobj A).symm ≫ (M.map f).f ≫ eqToHom (hobj B) = T.map f.f)
    (hη : ∀ A : S.Semialgebra, (M.η.app A).f ≫ eqToHom (hobj A) = T.η.app A.A)
    (hμ : ∀ A : S.Semialgebra,
      eqToHom ((hobj (M.obj A)).trans (congrArg T.obj (hobj A))).symm ≫
        (M.μ.app A).f ≫ eqToHom (hobj A) = T.μ.app A.A)
    (A : S.Semialgebra) :
    (ofMonad M hobj hmap hη hμ).str A =
      S.map (eqToHom (hobj A).symm) ≫ (M.obj A).a ≫ eqToHom (hobj A) := rfl

/-- Reconstructing a `SemialgebraStrictLifting` via `ofMonad` from `L.toMonad` recovers `L`. -/
@[simp, grind =]
lemma ofMonad_toMonad (L : SemialgebraStrictLifting S T) :
    ofMonad L.toMonad (fun _ ↦ rfl)
      (fun f ↦ (Category.id_comp _).trans (Category.comp_id (T.map f.f)))
      (fun A ↦ Category.comp_id (T.η.app A.A))
      (fun A ↦ (Category.id_comp _).trans (Category.comp_id (T.μ.app A.A))) = L := by
  ext A
  change S.map (eqToHom rfl) ≫ L.str A ≫ eqToHom rfl = L.str A
  rw [eqToHom_refl, (S : C ⥤ C).map_id, Category.id_comp, Category.comp_id]

private lemma semialgebra_eqToHom_f {X Y : S.Semialgebra} (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg Semialgebra.A h) := by
  subst h; rfl

private lemma semialgebra_eq_of_fields {X Y : S.Semialgebra} (hA : X.A = Y.A)
    (ha : S.map (eqToHom hA.symm) ≫ X.a ≫ eqToHom hA = Y.a) : X = Y := by
  cases X with | mk A₁ a₁ asc₁ =>
  cases Y with | mk A₂ a₂ asc₂ =>
  dsimp at hA ha
  subst hA
  simp only [eqToHom_refl, (S : C ⥤ C).map_id, Category.id_comp, Category.comp_id] at ha
  subst ha
  rfl

/-- Equivalence between `SemialgebraStrictLifting S T` and `SemialgebraMonadLifting S T`. -/
def equivMonadLifting : SemialgebraStrictLifting S T ≃ SemialgebraMonadLifting S T where
  toFun L :=
    { lifted := L.toMonad
      forget_comp := L.toMonad_comp_forget
      forget_η := by
        ext A
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          CategoryTheory.eqToHom_app]
        change T.η.app A.A ≫ eqToHom rfl = T.η.app A.A
        rw [eqToHom_refl, Category.comp_id]
      forget_μ := by
        ext A
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          CategoryTheory.eqToHom_app]
        change T.μ.app A.A ≫ eqToHom rfl = eqToHom rfl ≫ T.μ.app A.A
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] }
  invFun M :=
    ofMonad M.lifted
      (fun A ↦ (Functor.congr_obj M.forget_comp A : (M.lifted.obj A).A = T.obj A.A))
      (fun {A B} f ↦ by
        let hA : (M.lifted.obj A).A = T.obj A.A := Functor.congr_obj M.forget_comp A
        let hB : (M.lifted.obj B).A = T.obj B.A := Functor.congr_obj M.forget_comp B
        have hm : (M.lifted.map f).f = eqToHom hA ≫ T.map f.f ≫ eqToHom hB.symm :=
          Functor.congr_hom M.forget_comp f
        change eqToHom hA.symm ≫ (M.lifted.map f).f ≫ eqToHom hB = T.map f.f
        rw [hm, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id])
      (fun A ↦ by
        let hA : (M.lifted.obj A).A = T.obj A.A := Functor.congr_obj M.forget_comp A
        have h := NatTrans.congr_app M.forget_η A
        rw [NatTrans.comp_app, CategoryTheory.eqToHom_app] at h
        dsimp at h
        exact h)
      (fun A ↦ by
        let hA : (M.lifted.obj A).A = T.obj A.A := Functor.congr_obj M.forget_comp A
        let hAA : (M.lifted.obj (M.lifted.obj A)).A = T.obj (T.obj A.A) :=
          (Functor.congr_obj M.forget_comp (M.lifted.obj A) :
            (M.lifted.obj (M.lifted.obj A)).A = T.obj (M.lifted.obj A).A).trans
            (congrArg T.obj hA)
        have h := NatTrans.congr_app M.forget_μ A
        rw [NatTrans.comp_app, NatTrans.comp_app, CategoryTheory.eqToHom_app,
          CategoryTheory.eqToHom_app] at h
        dsimp at h
        have h' : (M.lifted.μ.app A).f ≫ eqToHom hA = eqToHom hAA ≫ T.μ.app A.A := h
        change eqToHom hAA.symm ≫ (M.lifted.μ.app A).f ≫ eqToHom hA = T.μ.app A.A
        rw [h', eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  left_inv L := ofMonad_toMonad L
  right_inv M := by
    let hA (A : S.Semialgebra) : (M.lifted.obj A).A = T.obj A.A :=
      Functor.congr_obj M.forget_comp A
    apply SemialgebraMonadLifting.ext
    refine monad_ext_of_functor ?_ ?_ ?_
    · refine Functor.ext (fun A ↦ (semialgebra_eq_of_fields (hA A) rfl).symm) fun A B f ↦ ?_
      ext
      simp only [toMonad_map_f, Semialgebra.comp_f, semialgebra_eqToHom_f]
      have hm : (M.lifted.map f).f = eqToHom (hA A) ≫ T.map f.f ≫ eqToHom (hA B).symm :=
        Functor.congr_hom M.forget_comp f
      rw [hm]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      change T.map f.f = eqToHom rfl ≫ T.map f.f ≫ eqToHom rfl
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    · intro A
      ext
      simp only [Semialgebra.comp_f, toMonad_η_app_f, semialgebra_eqToHom_f]
      have h := NatTrans.congr_app M.forget_η A
      rw [NatTrans.comp_app, CategoryTheory.eqToHom_app] at h
      dsimp at h
      have h' : (M.lifted.η.app A).f ≫ eqToHom (hA A) = T.η.app A.A := h
      change T.η.app A.A ≫ eqToHom (hA A).symm = (M.lifted.η.app A).f
      rw [← h', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · intro A
      ext
      simp only [Semialgebra.comp_f, toMonad_μ_app_f, semialgebra_eqToHom_f]
      let hAA : (M.lifted.obj (M.lifted.obj A)).A = T.obj (T.obj A.A) :=
        (hA (M.lifted.obj A)).trans (congrArg T.obj (hA A))
      have h := NatTrans.congr_app M.forget_μ A
      rw [NatTrans.comp_app, NatTrans.comp_app, CategoryTheory.eqToHom_app,
        CategoryTheory.eqToHom_app] at h
      dsimp at h
      have h' : (M.lifted.μ.app A).f ≫ eqToHom (hA A) = eqToHom hAA ≫ T.μ.app A.A := h
      change eqToHom hAA ≫ T.μ.app A.A ≫ eqToHom (hA A).symm = (M.lifted.μ.app A).f
      rw [← Category.assoc, ← h', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Forward action of `SemialgebraStrictLifting.equivMonadLifting` on underlying monads. -/
@[simp, grind =]
lemma equivMonadLifting_apply_lifted (L : SemialgebraStrictLifting S T) :
    (equivMonadLifting L).lifted = L.toMonad := rfl

end SemialgebraStrictLifting

namespace WeakDistributiveLaw

variable {S T : Monad C}

/-- Strict lifting of `T` to `S.Semialgebra` induced by a weak distributive law `l`, sending
`(X, x)` to `(T.obj X, l.app X ≫ T.map x)`. -/
@[simps]
def toSemialgebraStrictLifting (l : WeakDistributiveLaw S T) : SemialgebraStrictLifting S T where
  str A := l.app A.A ≫ T.map A.a
  str_assoc A := by
    rw [l.mul_left_assoc, ← (T : C ⥤ C).map_comp, A.assoc, (T : C ⥤ C).map_comp,
      (S : C ⥤ C).map_comp, Category.assoc, l.app_naturality_assoc]
  str_hom f := by
    rw [l.app_naturality_assoc, ← (T : C ⥤ C).map_comp, f.h, (T : C ⥤ C).map_comp,
      Category.assoc]
  str_η A := by
    rw [← Category.assoc, l.unit_right, ← T.unit_naturality]
  str_μ A := by
    dsimp
    rw [l.mul_right_assoc, ← T.mu_naturality, (T : C ⥤ C).map_comp, Category.assoc,
      Category.assoc]

attribute [grind =] toSemialgebraStrictLifting_str

/-- The lifted monad on `S.Semialgebra` induced by a weak distributive law `l`. -/
def liftedSemialgebraMonad (l : WeakDistributiveLaw S T) : Monad S.Semialgebra :=
  l.toSemialgebraStrictLifting.toMonad

/-- Underlying object of `l.liftedSemialgebraMonad.obj A`. -/
@[simp, grind =]
lemma liftedSemialgebraMonad_obj_A (l : WeakDistributiveLaw S T) (A : S.Semialgebra) :
    (l.liftedSemialgebraMonad.obj A).A = T.obj A.A := rfl

/-- Structure map of `l.liftedSemialgebraMonad.obj A`. -/
@[simp, grind =]
lemma liftedSemialgebraMonad_obj_a (l : WeakDistributiveLaw S T) (A : S.Semialgebra) :
    (l.liftedSemialgebraMonad.obj A).a = l.app A.A ≫ T.map A.a := rfl

/-- `l.liftedSemialgebraMonad` commutes strictly with `Semialgebra.forget S`. -/
theorem liftedSemialgebraMonad_comp_forget (l : WeakDistributiveLaw S T) :
    (l.liftedSemialgebraMonad : S.Semialgebra ⥤ S.Semialgebra) ⋙ Semialgebra.forget S =
      Semialgebra.forget S ⋙ (T : C ⥤ C) := rfl

end WeakDistributiveLaw

end WeakDistributiveLawAndLiftings

section SeparatingWitnesses

/-- Concrete nontrivial semialgebra for `Monad.id (Type 0)` on `Bool` given by the constant
function `fun _ ↦ true`. It is associative (`(fun _ ↦ true) ∘ (fun _ ↦ true) = fun _ ↦ true`)
but fails the algebra unit axiom. -/
def constTrueIdSemialgebra : (Monad.id (Type 0)).Semialgebra where
  A := Bool
  a := ↾fun _ ↦ true
  assoc := rfl

@[simp, grind =]
lemma constTrueIdSemialgebra_A : constTrueIdSemialgebra.A = Bool := rfl

@[simp, grind =]
lemma constTrueIdSemialgebra_a_apply (b : Bool) :
    (dsimp% constTrueIdSemialgebra.a b) = true := rfl

/-- The constant-`true` semialgebra on `Bool` fails the `Monad.id (Type 0)`-algebra unit law
`η ≫ a = 𝟙 Bool`. -/
theorem constTrueIdSemialgebra_unit_ne :
    (Monad.id (Type 0)).η.app Bool ≫ constTrueIdSemialgebra.a ≠ 𝟙 Bool := by
  intro h
  have hfalse := congrArg (fun φ : Bool ⟶ Bool ↦ φ false) h
  cases hfalse

/-- `constTrueIdSemialgebra` does not lie in the essential image of
`Semialgebra.ofAlgebra (Monad.id (Type 0))`: no `Monad.id (Type 0)`-algebra is isomorphic to it
as a semialgebra. -/
theorem not_mem_essImage_ofAlgebra_constTrueIdSemialgebra :
    ¬ (Semialgebra.ofAlgebra (Monad.id (Type 0))).essImage constTrueIdSemialgebra := by
  rintro ⟨A, ⟨e⟩⟩
  let f : A.A ⟶ Bool := e.hom.f
  let g : Bool ⟶ A.A := e.inv.f
  have hgf : f (g false) = false :=
    congrArg (fun φ : Bool ⟶ Bool ↦ φ false) (congrArg Semialgebra.Hom.f e.inv_hom_id)
  have hunit : A.a (g false) = g false :=
    congrArg (fun φ : A.A ⟶ A.A ↦ φ (g false)) A.unit
  have hh : constTrueIdSemialgebra.a (f (g false)) = f (A.a (g false)) :=
    congrArg (fun φ : A.A ⟶ Bool ↦ φ (g false)) e.hom.h
  have hfalse : true = false :=
    (hh.trans (congrArg f hunit)).trans hgf
  cases hfalse

/-- The inclusion `Semialgebra.ofAlgebra (Monad.id (Type 0))` is not essentially surjective. -/
theorem not_essSurj_ofAlgebra_id_type :
    ¬ (Semialgebra.ofAlgebra (Monad.id (Type 0))).EssSurj := fun h ↦
  not_mem_essImage_ofAlgebra_constTrueIdSemialgebra (h.mem_essImage constTrueIdSemialgebra)

/-- Separating witness in `Type 0`: there exists an `M`-semialgebra for `M = Monad.id (Type 0)`
whose underlying map fails `M.η.app X.A ≫ X.a = 𝟙 X.A`, and which is not isomorphic to any
`M`-algebra. -/
theorem exists_semialgebra_not_algebra_type :
    ∃ X : (Monad.id (Type 0)).Semialgebra,
      (Monad.id (Type 0)).η.app X.A ≫ X.a ≠ 𝟙 X.A ∧
        ¬ (Semialgebra.ofAlgebra (Monad.id (Type 0))).essImage X :=
  ⟨constTrueIdSemialgebra, constTrueIdSemialgebra_unit_ne,
    not_mem_essImage_ofAlgebra_constTrueIdSemialgebra⟩

/-- Canonical exception-filtering weak distributive law of `setTypeMonad` over
`exceptTypeMonad E` on `Type u`, sending `S : Set (E ⊕ X)` to `Sum.inr {x | Sum.inr x ∈ S}`.
This exists unconditionally for every exception type `E` (even when `E` is nontrivial, where
no strong Beck distributive law exists). -/
def setExceptWeakDistributiveLaw (E : Type u) :
    WeakDistributiveLaw setTypeMonad (exceptTypeMonad E) where
  app X := ↾fun (S : Set (E ⊕ X)) ↦ (Sum.inr {x : X | Sum.inr x ∈ S} : E ⊕ Set X)
  naturality _ _ f := by
    ext (S : Set (E ⊕ _))
    change (Sum.inr {y | Sum.inr y ∈ Sum.map _root_.id f '' S} : E ⊕ Set _) =
      Sum.inr (f '' {x | Sum.inr x ∈ S})
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨s, hs, hsy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨Sum.inr x, hx, rfl⟩⟩
    cases s with
    | inl _ => cases hsy
    | inr x => exact ⟨x, hs, Sum.inr.inj hsy⟩
  unit_right X := by
    ext (A : Set X)
    change (Sum.inr {x : X | Sum.inr x ∈ Sum.inr '' A} : E ⊕ Set X) = Sum.inr A
    congr 1
    ext x
    simp
  mul_left X := by
    ext (𝒜 : Set (Set (E ⊕ X)))
    change (Sum.inr {x : X | Sum.inr x ∈ ⋃₀ 𝒜} : E ⊕ Set X) =
      Sum.inr (⋃₀ {B : Set X |
        Sum.inr B ∈ (fun S : Set (E ⊕ X) ↦ (Sum.inr {x | Sum.inr x ∈ S} : E ⊕ Set X)) '' 𝒜})
    congr 1
    ext x
    simp
  mul_right X := by
    ext (S : Set (E ⊕ (E ⊕ X)))
    change (Sum.inr {x : X | Sum.inr x ∈ Sum.elim Sum.inl _root_.id '' S} : E ⊕ Set X) =
      Sum.inr {x : X | Sum.inr (Sum.inr x) ∈ S}
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨s, hs, hsx⟩ ↦ ?_, fun hx ↦ ⟨Sum.inr (Sum.inr x), hx, rfl⟩⟩
    cases s with
    | inl _ => cases hsx
    | inr u => dsimp [Sum.elim] at hsx; subst hsx; exact hs

/-- Evaluation of `setExceptWeakDistributiveLaw E` at `S : Set (E ⊕ X)`. -/
@[simp, grind =]
lemma setExceptWeakDistributiveLaw_app_apply (E X : Type u) (S : Set (E ⊕ X)) :
    (dsimp% (setExceptWeakDistributiveLaw E).app X S) =
      (Sum.inr {x : X | Sum.inr x ∈ S} : E ⊕ Set X) := rfl

/-- Whenever `E` is nonempty, `setExceptWeakDistributiveLaw E` is not strong (it fails left
unit coherence for `setTypeMonad.η`). -/
theorem not_isStrong_setExceptWeakDistributiveLaw (E : Type u) [Nonempty E] :
    ¬ (setExceptWeakDistributiveLaw E).IsStrong := by
  intro hstrong
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have h := congrArg (fun φ : E ⊕ PEmpty.{u + 1} ⟶ E ⊕ Set PEmpty.{u + 1} ↦ φ (Sum.inl e₀))
    (hstrong PEmpty.{u + 1})
  cases h

end SeparatingWitnesses

end CategoryTheory.Monad
