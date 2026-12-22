module

public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import PaperLib.CategoryTheory.Monoidal.Bimonad

/-!
# Symmetric Bimonads, Fusion Operators, Hopf Monads, and Idempotence

Building on `PaperLib.CategoryTheory.Monoidal.Bimonad` and
`PaperLib.CategoryTheory.Monad.Idempotent.Basic`, this module develops the symmetric,
Cartesian, fusion-operator, Hopf-monad, and idempotent theory of bimonads in the sense of
Moerdijk, Bruguières–Virelizier, and Bruguières–Lack–Virelizier:

1. **Oplax braided functors, symmetric bimonads, and Cartesian lifting**:
   `Functor.OplaxBraided`, `Monad.IsSymmetricBimonad`, braided and symmetric monoidal structures on
   `Monad.Algebra T` with strict braided forgetful functor `Monad.forget T`, automatic braided
   oplax monoidality and uniqueness of `OplaxMonoidal`, the lifted `CartesianMonoidalCategory`
   structure on `Monad.Algebra T` in any Cartesian monoidal category, and free-algebra morphism
   extensionality (`Monad.Algebra.free_hom_ext` / `free_hom_eq_iff`).
2. **Fusion operators and Hopf monads**:
   `Monad.leftFusion` and `Monad.rightFusion`, naturality, unit/counit coherence identities,
   free-algebra homomorphisms `Monad.leftFusionHom` and `Monad.rightFusionHom`, the classes
   `Monad.IsHopfMonad` and `Monad.IsSymmetricHopfMonad`, inverse fusion calculus, and the symmetric
   equivalence between left and right fusion invertibility.
3. **Idempotent bimonads and idempotent Hopf monads**:
   tensor closure of `T`-local objects (`Monad.isLocalObj_tensor`, `Monad.inv_η_app_tensor`),
   invertibility of `T.η.app (𝟙_ C)` and `OplaxMonoidal.η T` for any idempotent bimonad, and the
   converse characterization of idempotent Hopf monads via `OplaxMonoidal.η T ≫ T.η.app (𝟙_ C) = 𝟙`.

## Main declarations

* `CategoryTheory.Functor.OplaxBraided`, `CategoryTheory.Monad.IsSymmetricBimonad`,
  `CategoryTheory.Monad.Algebra.instBraidedCategory`,
  `CategoryTheory.Monad.Algebra.instSymmetricCategory`,
  `CategoryTheory.Monad.instBraidedForget`,
  `CategoryTheory.Monad.oplaxMonoidal_eq_ofChosenFiniteProducts`,
  `CategoryTheory.Monad.Algebra.instCartesianMonoidalCategory`,
  `CategoryTheory.Monad.Algebra.free_hom_eq_iff`, `CategoryTheory.Monad.Algebra.free_hom_ext`.
* `CategoryTheory.Monad.leftFusion`, `CategoryTheory.Monad.rightFusion`,
  `CategoryTheory.Monad.leftFusionHom`, `CategoryTheory.Monad.rightFusionHom`,
  `CategoryTheory.Monad.IsHopfMonad`, `CategoryTheory.Monad.IsSymmetricHopfMonad`,
  `CategoryTheory.Monad.isHopfMonad_iff_forall_isIso_leftFusion`,
  `CategoryTheory.Monad.isHopfMonad_iff_forall_isIso_rightFusion`.
* `CategoryTheory.Monad.inv_η_app_tensor`, `CategoryTheory.Monad.oplaxMonoidal_η_comp_η_app`,
  `CategoryTheory.Monad.isIdempotent_iff_oplaxMonoidal_η_comp_η_app`.

## References

* I. Moerdijk, *Monads on tensor categories*, J. Pure Appl. Algebra 168 (2002), 189–208.
* A. Bruguières and A. Virelizier, *Hopf monads*, Adv. Math. 215 (2007), 679–733.
* A. Bruguières, S. Lack, and A. Virelizier, *Hopf monads on monoidal categories*,
  Adv. Math. 227 (2011), 745–800.
* Masahito Hasegawa, Jean-Simon Pacaud Lemay, *Traced Monads and Hopf Monads*, arXiv:2208.06529
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory.Category CategoryTheory.Functor CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal

namespace CategoryTheory

/-! ### 1. Oplax braided functors, symmetric bimonads, and Cartesian lifting -/

section OplaxBraided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- An oplax monoidal functor `F : C ⥤ D` between braided monoidal categories is **oplax braided**
if `F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom` for all `X, Y : C`. -/
class Functor.OplaxBraided (F : C ⥤ D) [BraidedCategory C] [BraidedCategory D]
    [F.OplaxMonoidal] : Prop where
  /-- Compatibility of `OplaxMonoidal.δ F` with the braidings of `C` and `D`. -/
  braided (X Y : C) :
    F.map (β_ X Y).hom ≫ OplaxMonoidal.δ F Y X =
      OplaxMonoidal.δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom := by cat_disch

variable [BraidedCategory C] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

attribute [reassoc (attr := simp)] Functor.OplaxBraided.braided

@[simp, grind =]
lemma Functor.oplaxBraided_iff (F : C ⥤ D) [F.OplaxMonoidal] :
    F.OplaxBraided ↔
      ∀ X Y : C, F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom :=
  ⟨fun h ↦ h.braided, fun h ↦ ⟨h⟩⟩

namespace Functor.OplaxBraided

/-- Inverse-braiding compatibility of an oplax braided functor. -/
@[reassoc]
lemma braided_inv (F : C ⥤ D) [F.OplaxMonoidal] [F.OplaxBraided] (X Y : C) :
    F.map (β_ X Y).inv ≫ δ F X Y = δ F Y X ≫ (β_ (F.obj X) (F.obj Y)).inv := by
  rw [← cancel_epi (F.map (β_ X Y).hom), ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, id_comp,
    braided_assoc, Iso.hom_inv_id, comp_id]

/-- The identity functor is oplax braided. -/
instance id : (𝟭 C).OplaxBraided where

/-- Composition of oplax braided functors is oplax braided. -/
instance comp (F : C ⥤ D) (G : D ⥤ E) [F.OplaxMonoidal] [G.OplaxMonoidal]
    [F.OplaxBraided] [G.OplaxBraided] : (F ⋙ G).OplaxBraided where
  braided X Y := by
    simp only [comp_obj, comp_map, comp_δ, ← G.map_comp_assoc, braided]
    simp

/-- Every braided strong monoidal functor is oplax braided. -/
instance of_braided (F : C ⥤ D) [F.Braided] : F.OplaxBraided where
  braided X Y := by
    rw [Functor.map_braiding, Category.assoc, Category.assoc, Monoidal.μ_δ, Category.comp_id]

end Functor.OplaxBraided

end OplaxBraided

section SymmetricBimonad

namespace Monad

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A **symmetric bimonad** on a symmetric monoidal category `C` is a bimonad `T` whose underlying
oplax monoidal endofunctor `(T : C ⥤ C)` is oplax braided. -/
class IsSymmetricBimonad (T : Monad C) [SymmetricCategory C]
    [(T : C ⥤ C).OplaxMonoidal] : Prop extends T.IsBimonad, (T : C ⥤ C).OplaxBraided

@[simp, grind =]
lemma isSymmetricBimonad_iff (T : Monad C) [SymmetricCategory C] [(T : C ⥤ C).OplaxMonoidal] :
    T.IsSymmetricBimonad ↔ T.IsBimonad ∧ (T : C ⥤ C).OplaxBraided :=
  ⟨fun h ↦ ⟨h.toIsBimonad, h.toOplaxBraided⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsBimonad := h₁, toOplaxBraided := h₂ }⟩

/-- The identity monad on a symmetric monoidal category is a symmetric bimonad. -/
instance instIsSymmetricBimonadId [SymmetricCategory C] :
    (Monad.id C).IsSymmetricBimonad where
  braided X Y := by
    change (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) = 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom
    rw [Category.comp_id, Category.id_comp]

namespace Algebra

section Braided

variable [BraidedCategory C] (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad]
  [(T : C ⥤ C).OplaxBraided]

/-- Eilenberg–Moore algebras over a braided bimonad form a braided monoidal category with braiding
lifted strictly from `C`. -/
instance instBraidedCategory : BraidedCategory (Monad.Algebra T) :=
  BraidedCategory.ofFaithful (Monad.forget T)
    (fun X Y ↦ Monad.Algebra.isoMk (β_ X.A Y.A) (by
      change (T : C ⥤ C).map (β_ X.A Y.A).hom ≫ δ (T : C ⥤ C) Y.A X.A ≫ (Y.a ⊗ₘ X.a) =
        (δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a)) ≫ (β_ X.A Y.A).hom
      rw [Functor.OplaxBraided.braided_assoc, ← braiding_naturality, Category.assoc]))
    (fun X Y ↦ by
      simp only [forget_μ, Category.id_comp, forget_map, Algebra.isoMk_hom_f, forget_obj,
        Category.comp_id])

/-- The forward braiding component of `Monad.Algebra T` agrees strictly with `C`. -/
@[simp]
lemma braiding_hom_f (X Y : Monad.Algebra T) : (β_ X Y).hom.f = (β_ X.A Y.A).hom := rfl

/-- The inverse braiding component of `Monad.Algebra T` agrees strictly with `C`. -/
@[simp]
lemma braiding_inv_f (X Y : Monad.Algebra T) : (β_ X Y).inv.f = (β_ X.A Y.A).inv := rfl

end Braided

end Algebra

/-- The forgetful functor `Monad.forget T : Monad.Algebra T ⥤ C` is braided when `T` is a
braided bimonad. -/
instance instBraidedForget [BraidedCategory C]
    (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] [(T : C ⥤ C).OplaxBraided] :
    (Monad.forget T).Braided where
  braided X Y := by simp

namespace Algebra

/-- Eilenberg–Moore algebras over a symmetric bimonad form a symmetric monoidal category. -/
instance instSymmetricCategory [SymmetricCategory C] (T : Monad C)
    [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] [(T : C ⥤ C).OplaxBraided] :
    SymmetricCategory (Monad.Algebra T) :=
  SymmetricCategory.ofFaithful (Monad.forget T)

end Algebra

end Monad

end SymmetricBimonad

section Cartesian

open CartesianMonoidalCategory

/-- Every oplax monoidal functor between braided Cartesian monoidal categories is automatically
oplax braided. -/
theorem Functor.OplaxBraided.of_cartesianMonoidalCategory
    {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.OplaxMonoidal] : F.OplaxBraided where
  braided X Y := by
    ext
    · rw [Category.assoc, OplaxMonoidal.δ_fst, ← F.map_comp, braiding_hom_fst,
        Category.assoc, braiding_hom_fst, OplaxMonoidal.δ_snd]
    · rw [Category.assoc, OplaxMonoidal.δ_snd, ← F.map_comp, braiding_hom_snd,
        Category.assoc, braiding_hom_snd, OplaxMonoidal.δ_fst]

/-- Equipping a functor between braided Cartesian monoidal categories with
`Functor.OplaxMonoidal.ofChosenFiniteProducts` makes it oplax braided. -/
theorem Functor.OplaxBraided.ofChosenFiniteProducts
    {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) :
    let _ := Functor.OplaxMonoidal.ofChosenFiniteProducts F
    F.OplaxBraided :=
  let _ := Functor.OplaxMonoidal.ofChosenFiniteProducts F
  Functor.OplaxBraided.of_cartesianMonoidalCategory F

/-- On a symmetric Cartesian monoidal category, any monad equipped with an oplax monoidal structure
on its underlying functor is a symmetric bimonad. -/
theorem Monad.IsSymmetricBimonad.of_cartesianMonoidalCategory
    {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [SymmetricCategory C]
    (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] : T.IsSymmetricBimonad :=
  let _ := Monad.IsBimonad.of_cartesianMonoidalCategory T
  let _ := Functor.OplaxBraided.of_cartesianMonoidalCategory (T : C ⥤ C)
  {}

/-- On a symmetric Cartesian monoidal category, equipping `(T : C ⥤ C)` with
`Functor.OplaxMonoidal.ofChosenFiniteProducts` makes `T` a symmetric bimonad. -/
theorem Monad.IsSymmetricBimonad.ofChosenFiniteProducts
    {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [SymmetricCategory C]
    (T : Monad C) :
    let _ := Functor.OplaxMonoidal.ofChosenFiniteProducts (T : C ⥤ C)
    T.IsSymmetricBimonad :=
  let _ := Functor.OplaxMonoidal.ofChosenFiniteProducts (T : C ⥤ C)
  Monad.IsSymmetricBimonad.of_cartesianMonoidalCategory T

namespace Monad

section Uniqueness

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]

/-- Uniqueness of oplax monoidal structures on a monad in a Cartesian monoidal category: every
`OplaxMonoidal` instance on `(T : C ⥤ C)` equals `Functor.OplaxMonoidal.ofChosenFiniteProducts`. -/
theorem oplaxMonoidal_eq_ofChosenFiniteProducts (T : Monad C) (h : (T : C ⥤ C).OplaxMonoidal) :
    h = Functor.OplaxMonoidal.ofChosenFiniteProducts (T : C ⥤ C) :=
  Subsingleton.elim _ _

/-- Explicit formulas and uniqueness for the Cartesian oplax monoidal (hence bimonad) structure on
a monad `T` in a Cartesian monoidal category. -/
theorem oplaxMonoidal_cartesian_spec (T : Monad C) [h : (T : C ⥤ C).OplaxMonoidal] :
    OplaxMonoidal.η (T : C ⥤ C) = toUnit (T.obj (𝟙_ C)) ∧
      (∀ A B : C, OplaxMonoidal.δ (T : C ⥤ C) A B = lift (T.map (fst A B)) (T.map (snd A B))) ∧
        h = Functor.OplaxMonoidal.ofChosenFiniteProducts (T : C ⥤ C) :=
  ⟨η_of_cartesianMonoidalCategory (T : C ⥤ C),
    fun A B ↦ δ_of_cartesianMonoidalCategory (T : C ⥤ C) A B,
    Subsingleton.elim _ _⟩

end Uniqueness

namespace Algebra

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad]

/-- Semicartesian monoidal structure on `Monad.Algebra T` lifted strictly from a Cartesian
monoidal category `C`. -/
instance instSemiCartesianMonoidalCategory : SemiCartesianMonoidalCategory (Monad.Algebra T) where
  toMonoidalCategory := Monad.Algebra.instMonoidalCategory T
  isTerminalTensorUnit :=
    Limits.IsTerminal.ofUniqueHom
      (fun X ↦ { f := toUnit X.A, h := toUnit_unique _ _ })
      (fun _ _ ↦ by ext; exact toUnit_unique _ _)
  fst X Y :=
    { f := fst X.A Y.A
      h := by
        change T.map (fst X.A Y.A) ≫ X.a = (δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a)) ≫ fst X.A Y.A
        rw [Category.assoc, tensorHom_fst, δ_fst_assoc] }
  snd X Y :=
    { f := snd X.A Y.A
      h := by
        change T.map (snd X.A Y.A) ≫ Y.a = (δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a)) ≫ snd X.A Y.A
        rw [Category.assoc, tensorHom_snd, δ_snd_assoc] }
  fst_def X Y := by ext; exact fst_def X.A Y.A
  snd_def X Y := by ext; exact snd_def X.A Y.A

/-- Eilenberg–Moore algebras for a bimonad on a Cartesian monoidal category form a Cartesian
monoidal category whose projections, lifts, and terminal morphisms lift strictly from `C`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory (Monad.Algebra T) where
  toSemiCartesianMonoidalCategory := Monad.Algebra.instSemiCartesianMonoidalCategory T
  tensorProductIsBinaryProduct X Y :=
    Limits.BinaryFan.IsLimit.mk _
      (fun f g ↦
        { f := lift f.f g.f
          h := by
            change T.map (lift f.f g.f) ≫ δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a) =
              _ ≫ lift f.f g.f
            rw [lift_δ_assoc, lift_map, f.h, g.h, comp_lift] })
      (fun _ _ ↦ by ext; exact lift_fst _ _)
      (fun _ _ ↦ by ext; exact lift_snd _ _)
      (fun _ _ _ hm₁ hm₂ ↦ by
        ext
        exact hom_ext _ _
          ((congrArg Hom.f hm₁).trans (lift_fst _ _).symm)
          ((congrArg Hom.f hm₂).trans (lift_snd _ _).symm))

/-- The first projection in `Monad.Algebra T` has underlying morphism `fst X.A Y.A`. -/
@[simp]
lemma fst_f (X Y : Monad.Algebra T) : (fst X Y).f = fst X.A Y.A := rfl

/-- The second projection in `Monad.Algebra T` has underlying morphism `snd X.A Y.A`. -/
@[simp]
lemma snd_f (X Y : Monad.Algebra T) : (snd X Y).f = snd X.A Y.A := rfl

/-- The terminal morphism in `Monad.Algebra T` has underlying morphism `toUnit X.A`. -/
@[simp]
lemma toUnit_f (X : Monad.Algebra T) : (toUnit X).f = toUnit X.A := rfl

/-- The product lift in `Monad.Algebra T` has underlying morphism `lift f.f g.f`. -/
@[simp]
lemma lift_f {Z X Y : Monad.Algebra T} (f : Z ⟶ X) (g : Z ⟶ Y) :
    (lift f g).f = lift f.f g.f := rfl

end Algebra

end Monad

end Cartesian

section FreeHomExt

variable {C : Type u₁} [Category.{v₁} C]

/-- Two `T`-algebra morphisms out of a free algebra `T.free.obj A` agree if and only if their
precompositions with the unit `T.η.app A` agree in `C`. -/
theorem Monad.Algebra.free_hom_eq_iff {T : Monad C} {A : C} {B : T.Algebra}
    (f g : T.free.obj A ⟶ B) :
    f = g ↔ T.η.app A ≫ f.f = T.η.app A ≫ g.f :=
  ⟨fun h ↦ by subst h; rfl, fun h ↦ (T.adj.homEquiv A B).injective
    (by simp only [Adjunction.homEquiv_unit, Monad.adj_unit, Monad.forget_map]; exact h)⟩

/-- Extensionality for `T`-algebra morphisms out of a free algebra `T.free.obj A`. -/
theorem Monad.Algebra.free_hom_ext {T : Monad C} {A : C} {B : T.Algebra}
    {f g : T.free.obj A ⟶ B} (h : T.η.app A ≫ f.f = T.η.app A ≫ g.f) : f = g :=
  (Monad.Algebra.free_hom_eq_iff f g).2 h

end FreeHomExt

/-! ### 2. Fusion operators and Hopf monads -/

section FusionAndHopfMonad

namespace Monad

section FusionDefs

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (T : Monad C) [(T : C ⥤ C).OplaxMonoidal]

/-- The **left fusion operator** `h^l_{A, B} : T(A ⊗ T(B)) ⟶ T(A) ⊗ T(B)` of a bimonad `T`. -/
def leftFusion (A B : C) : T.obj (A ⊗ T.obj B) ⟶ T.obj A ⊗ T.obj B :=
  δ (T : C ⥤ C) A (T.obj B) ≫ (T.obj A ◁ T.μ.app B)

/-- The **right fusion operator** `h^r_{A, B} : T(T(A) ⊗ B) ⟶ T(A) ⊗ T(B)` of a bimonad `T`. -/
def rightFusion (A B : C) : T.obj (T.obj A ⊗ B) ⟶ T.obj A ⊗ T.obj B :=
  δ (T : C ⥤ C) (T.obj A) B ≫ (T.μ.app A ▷ T.obj B)

/-- Definitional unfolding of `Monad.leftFusion`. -/
lemma leftFusion_def (A B : C) :
    T.leftFusion A B = δ (T : C ⥤ C) A (T.obj B) ≫ (T.obj A ◁ T.μ.app B) := rfl

/-- Definitional unfolding of `Monad.rightFusion`. -/
lemma rightFusion_def (A B : C) :
    T.rightFusion A B = δ (T : C ⥤ C) (T.obj A) B ≫ (T.μ.app A ▷ T.obj B) := rfl

/-- Naturality of `Monad.leftFusion` in both arguments. -/
@[reassoc]
lemma leftFusion_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    T.map (f ⊗ₘ T.map g) ≫ T.leftFusion A' B' =
      T.leftFusion A B ≫ (T.map f ⊗ₘ T.map g) := by
  rw [leftFusion_def, leftFusion_def, ← δ_natural_assoc, tensorHom_def, tensorHom_def]
  simp only [Category.assoc]
  have hμ : T.map (T.map g) ≫ T.μ.app B' = T.μ.app B ≫ T.map g := T.μ.naturality g
  rw [← MonoidalCategory.whiskerLeft_comp, hμ, MonoidalCategory.whiskerLeft_comp,
    ← whisker_exchange_assoc]

/-- Naturality of `Monad.leftFusion` in its first argument. -/
@[reassoc]
lemma leftFusion_natural_left {A A' : C} (f : A ⟶ A') (B : C) :
    T.map (f ▷ T.obj B) ≫ T.leftFusion A' B =
      T.leftFusion A B ≫ (T.map f ▷ T.obj B) := by
  simpa using T.leftFusion_natural f (𝟙 B)

/-- Naturality of `Monad.leftFusion` in its second argument. -/
@[reassoc]
lemma leftFusion_natural_right (A : C) {B B' : C} (g : B ⟶ B') :
    T.map (A ◁ T.map g) ≫ T.leftFusion A B' =
      T.leftFusion A B ≫ (T.obj A ◁ T.map g) := by
  simpa using T.leftFusion_natural (𝟙 A) g

/-- Naturality of `Monad.rightFusion` in both arguments. -/
@[reassoc]
lemma rightFusion_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    T.map (T.map f ⊗ₘ g) ≫ T.rightFusion A' B' =
      T.rightFusion A B ≫ (T.map f ⊗ₘ T.map g) := by
  rw [rightFusion_def, rightFusion_def, ← δ_natural_assoc, tensorHom_def', tensorHom_def']
  simp only [Category.assoc]
  have hμ : T.map (T.map f) ≫ T.μ.app A' = T.μ.app A ≫ T.map f := T.μ.naturality f
  rw [← comp_whiskerRight, hμ, comp_whiskerRight, whisker_exchange_assoc]

/-- Precomposing `T.leftFusion A B` with `T.map (A ◁ T.η.app B)` yields `δ T A B`. -/
@[reassoc (attr := simp)]
lemma map_whiskerLeft_η_comp_leftFusion (A B : C) :
    T.map (A ◁ T.η.app B) ≫ T.leftFusion A B = δ (T : C ⥤ C) A B := by
  rw [leftFusion_def, ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
  have hru : (T : C ⥤ C).map (T.η.app B) ≫ T.μ.app B = 𝟙 (T.obj B) := T.right_unit B
  dsimp only [Functor.id_obj] at hru ⊢
  rw [hru, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- Precomposing `T.rightFusion A B` with `T.map (T.η.app A ▷ B)` yields `δ T A B`. -/
@[reassoc (attr := simp)]
lemma map_whiskerRight_η_comp_rightFusion (A B : C) :
    T.map (T.η.app A ▷ B) ≫ T.rightFusion A B = δ (T : C ⥤ C) A B := by
  rw [rightFusion_def, ← δ_natural_left_assoc, ← comp_whiskerRight]
  have hru : (T : C ⥤ C).map (T.η.app A) ≫ T.μ.app A = 𝟙 (T.obj A) := T.right_unit A
  dsimp only [Functor.id_obj] at hru ⊢
  rw [hru, id_whiskerRight, Category.comp_id]

/-- Recovering `T.μ.app A` from `T.leftFusion (𝟙_ C) A` and `OplaxMonoidal.η T`. -/
@[reassoc]
lemma map_leftUnitor_inv_comp_leftFusion_comp_η (A : C) :
    T.map (λ_ (T.obj A)).inv ≫ T.leftFusion (𝟙_ C) A ≫
        (OplaxMonoidal.η (T : C ⥤ C) ▷ T.obj A) ≫ (λ_ (T.obj A)).hom = T.μ.app A := by
  simp only [leftFusion_def, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  have h : T.map (λ_ (T.obj A)).inv ≫ δ (T : C ⥤ C) (𝟙_ C) (T.obj A) ≫
      OplaxMonoidal.η (T : C ⥤ C) ▷ T.obj (T.obj A) = (λ_ (T.obj (T.obj A))).inv :=
    (left_unitality (T : C ⥤ C) (T.obj A)).symm
  slice_lhs 1 3 => rw [h]
  rw [Iso.inv_hom_id, Category.id_comp]

/-- Recovering `T.μ.app A` from `T.rightFusion A (𝟙_ C)` and `OplaxMonoidal.η T`. -/
@[reassoc]
lemma map_rightUnitor_inv_comp_rightFusion_comp_η (A : C) :
    T.map (ρ_ (T.obj A)).inv ≫ T.rightFusion A (𝟙_ C) ≫
        (T.obj A ◁ OplaxMonoidal.η (T : C ⥤ C)) ≫ (ρ_ (T.obj A)).hom = T.μ.app A := by
  simp only [rightFusion_def, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]
  have h : T.map (ρ_ (T.obj A)).inv ≫ δ (T : C ⥤ C) (T.obj A) (𝟙_ C) ≫
      T.obj (T.obj A) ◁ OplaxMonoidal.η (T : C ⥤ C) = (ρ_ (T.obj (T.obj A))).inv :=
    (right_unitality (T : C ⥤ C) (T.obj A)).symm
  dsimp only [Functor.comp_obj]
  slice_lhs 1 3 => rw [h]
  rw [Iso.inv_hom_id, Category.id_comp]

/-- Left fusion associativity with `δ T A B`. -/
@[reassoc]
lemma leftFusion_comp_δ_whiskerRight (A B X : C) :
    T.leftFusion (A ⊗ B) X ≫ (δ (T : C ⥤ C) A B ▷ T.obj X) ≫
        (α_ (T.obj A) (T.obj B) (T.obj X)).hom =
      T.map (α_ A B (T.obj X)).hom ≫ δ (T : C ⥤ C) A (B ⊗ T.obj X) ≫
        (T.obj A ◁ T.leftFusion B X) := by
  rw [leftFusion_def, leftFusion_def, Category.assoc, whisker_exchange_assoc,
    associator_naturality_right,
    reassoc_of% (oplax_associativity (T : C ⥤ C) A B (T.obj X)),
    MonoidalCategory.whiskerLeft_comp]

end FusionDefs

section BimonadFusion

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad]

/-- Precomposing `T.leftFusion A B` with `T.η.app (A ⊗ T.obj B)` yields `T.η.app A ▷ T.obj B`. -/
@[reassoc (attr := simp)]
lemma η_comp_leftFusion (A B : C) :
    T.η.app (A ⊗ T.obj B) ≫ T.leftFusion A B = T.η.app A ▷ T.obj B := by
  rw [leftFusion_def, Monad.η_app_tensor_comp_δ_assoc, tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  have hlu : T.η.app (T.obj B) ≫ T.μ.app B = 𝟙 (T.obj B) := T.left_unit B
  rw [hlu, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- Precomposing `T.rightFusion A B` with `T.η.app (T.obj A ⊗ B)` yields `T.obj A ◁ T.η.app B`. -/
@[reassoc (attr := simp)]
lemma η_comp_rightFusion (A B : C) :
    T.η.app (T.obj A ⊗ B) ≫ T.rightFusion A B = T.obj A ◁ T.η.app B := by
  rw [rightFusion_def, Monad.η_app_tensor_comp_δ_assoc, tensorHom_def', Category.assoc,
    ← comp_whiskerRight]
  have hlu : T.η.app (T.obj A) ≫ T.μ.app A = 𝟙 (T.obj A) := T.left_unit A
  rw [hlu, id_whiskerRight, Category.comp_id]

/-- Multiplication compatibility of `Monad.leftFusion`. -/
@[reassoc]
lemma μ_app_comp_leftFusion (A B : C) :
    T.μ.app (A ⊗ T.obj B) ≫ T.leftFusion A B =
      T.map (T.leftFusion A B) ≫ T.leftFusion (T.obj A) B ≫ (T.μ.app A ▷ T.obj B) := by
  simp only [leftFusion_def, T.map_comp, Category.assoc]
  rw [Monad.μ_app_tensor_comp_δ_assoc, ← δ_natural_right_assoc]
  have hassoc : (T : C ⥤ C).map (T.μ.app B) ≫ T.μ.app B = T.μ.app (T.obj B) ≫ T.μ.app B :=
    T.assoc B
  congr 2
  rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hassoc,
    MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, ← whisker_exchange]

/-- Multiplication compatibility of `Monad.rightFusion`. -/
@[reassoc]
lemma μ_app_comp_rightFusion (A B : C) :
    T.μ.app (T.obj A ⊗ B) ≫ T.rightFusion A B =
      T.map (T.rightFusion A B) ≫ T.rightFusion A (T.obj B) ≫ (T.obj A ◁ T.μ.app B) := by
  simp only [rightFusion_def, T.map_comp, Category.assoc]
  rw [Monad.μ_app_tensor_comp_δ_assoc, ← δ_natural_left_assoc]
  have hassoc : (T : C ⥤ C).map (T.μ.app A) ≫ T.μ.app A = T.μ.app (T.obj A) ≫ T.μ.app A :=
    T.assoc A
  congr 2
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, ← hassoc, comp_whiskerRight,
    whisker_exchange_assoc, whisker_exchange]

/-- The left fusion operator lifts to a `T`-algebra morphism
`T.free.obj (A ⊗ T.obj B) ⟶ T.free.obj A ⊗ T.free.obj B`. -/
def leftFusionHom (A B : C) :
    T.free.obj (A ⊗ T.obj B) ⟶ T.free.obj A ⊗ T.free.obj B where
  f := T.leftFusion A B
  h := by
    change (T : C ⥤ C).map (T.leftFusion A B) ≫ δ (T : C ⥤ C) (T.obj A) (T.obj B) ≫
        (T.μ.app A ⊗ₘ T.μ.app B) =
      T.μ.app (A ⊗ T.obj B) ≫ T.leftFusion A B
    have hdef : T.leftFusion (T.obj A) B =
        δ (T : C ⥤ C) (T.obj A) (T.obj B) ≫ (T.obj (T.obj A) ◁ T.μ.app B) :=
      T.leftFusion_def (T.obj A) B
    rw [T.μ_app_comp_leftFusion A B, hdef, tensorHom_def', Category.assoc]

/-- The right fusion operator lifts to a `T`-algebra morphism
`T.free.obj (T.obj A ⊗ B) ⟶ T.free.obj A ⊗ T.free.obj B`. -/
def rightFusionHom (A B : C) :
    T.free.obj (T.obj A ⊗ B) ⟶ T.free.obj A ⊗ T.free.obj B where
  f := T.rightFusion A B
  h := by
    change (T : C ⥤ C).map (T.rightFusion A B) ≫ δ (T : C ⥤ C) (T.obj A) (T.obj B) ≫
        (T.μ.app A ⊗ₘ T.μ.app B) =
      T.μ.app (T.obj A ⊗ B) ≫ T.rightFusion A B
    have hdef : T.rightFusion A (T.obj B) =
        δ (T : C ⥤ C) (T.obj A) (T.obj B) ≫ (T.μ.app A ▷ T.obj (T.obj B)) :=
      T.rightFusion_def A (T.obj B)
    rw [T.μ_app_comp_rightFusion A B, hdef, tensorHom_def, Category.assoc]

/-- Underlying morphism of `T.leftFusionHom A B`. -/
@[simp]
lemma leftFusionHom_f (A B : C) : (T.leftFusionHom A B).f = T.leftFusion A B := rfl

/-- Underlying morphism of `T.rightFusionHom A B`. -/
@[simp]
lemma rightFusionHom_f (A B : C) : (T.rightFusionHom A B).f = T.rightFusion A B := rfl

end BimonadFusion

section HopfMonadClass

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A **Hopf monad** on a monoidal category `C` is a bimonad whose left and right fusion operators
`T.leftFusion A B` and `T.rightFusion A B` are isomorphisms for all `A, B : C`. -/
class IsHopfMonad (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] : Prop where
  /-- Every left fusion operator `T.leftFusion A B` is an isomorphism. -/
  isIso_leftFusion (A B : C) : IsIso (T.leftFusion A B) := by infer_instance
  /-- Every right fusion operator `T.rightFusion A B` is an isomorphism. -/
  isIso_rightFusion (A B : C) : IsIso (T.rightFusion A B) := by infer_instance

attribute [instance] IsHopfMonad.isIso_leftFusion IsHopfMonad.isIso_rightFusion

@[simp, grind =]
lemma isHopfMonad_iff (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] :
    T.IsHopfMonad ↔
      (∀ A B : C, IsIso (T.leftFusion A B)) ∧ (∀ A B : C, IsIso (T.rightFusion A B)) :=
  ⟨fun h ↦ ⟨h.isIso_leftFusion, h.isIso_rightFusion⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A **symmetric Hopf monad** on a symmetric monoidal category `C` is a symmetric bimonad whose
underlying bimonad is a Hopf monad. -/
class IsSymmetricHopfMonad (T : Monad C) [SymmetricCategory C]
    [(T : C ⥤ C).OplaxMonoidal] [T.IsSymmetricBimonad] : Prop extends T.IsHopfMonad

@[simp, grind =]
lemma isSymmetricHopfMonad_iff (T : Monad C) [SymmetricCategory C]
    [(T : C ⥤ C).OplaxMonoidal] [T.IsSymmetricBimonad] :
    T.IsSymmetricHopfMonad ↔ T.IsHopfMonad :=
  ⟨fun h ↦ h.toIsHopfMonad, fun h ↦ { toIsHopfMonad := h }⟩

/-- The identity monad `Monad.id C` on a monoidal category is a Hopf monad. -/
instance instIsHopfMonadId : (Monad.id C).IsHopfMonad where
  isIso_leftFusion A B := by
    rw [leftFusion_def]
    change IsIso (𝟙 (A ⊗ B) ≫ (A ◁ 𝟙 B))
    simp only [Category.id_comp, MonoidalCategory.whiskerLeft_id]; infer_instance
  isIso_rightFusion A B := by
    rw [rightFusion_def]
    change IsIso (𝟙 (A ⊗ B) ≫ (𝟙 A ▷ B))
    simp only [Category.id_comp, id_whiskerRight]; infer_instance

/-- The identity monad `Monad.id C` on a symmetric monoidal category is a symmetric Hopf monad. -/
instance instIsSymmetricHopfMonadId [SymmetricCategory C] :
    (Monad.id C).IsSymmetricHopfMonad where

end HopfMonadClass

section HopfInverses

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] [T.IsHopfMonad]

/-- Naturality of the inverse left fusion operator in both arguments. -/
@[reassoc]
lemma inv_leftFusion_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (T.map f ⊗ₘ T.map g) ≫ inv (T.leftFusion A' B') =
      inv (T.leftFusion A B) ≫ T.map (f ⊗ₘ T.map g) := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, T.leftFusion_natural]

/-- Naturality of the inverse left fusion operator in its first argument. -/
@[reassoc]
lemma inv_leftFusion_natural_left {A A' : C} (f : A ⟶ A') (B : C) :
    (T.map f ▷ T.obj B) ≫ inv (T.leftFusion A' B) =
      inv (T.leftFusion A B) ≫ T.map (f ▷ T.obj B) := by
  simpa using T.inv_leftFusion_natural f (𝟙 B)

/-- Naturality of the inverse left fusion operator in its second argument. -/
@[reassoc]
lemma inv_leftFusion_natural_right (A : C) {B B' : C} (g : B ⟶ B') :
    (T.obj A ◁ T.map g) ≫ inv (T.leftFusion A B') =
      inv (T.leftFusion A B) ≫ T.map (A ◁ T.map g) := by
  simpa using T.inv_leftFusion_natural (𝟙 A) g

/-- Naturality of the inverse right fusion operator in both arguments. -/
@[reassoc]
lemma inv_rightFusion_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (T.map f ⊗ₘ T.map g) ≫ inv (T.rightFusion A' B') =
      inv (T.rightFusion A B) ≫ T.map (T.map f ⊗ₘ g) := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, T.rightFusion_natural]

/-- Compatibility of `inv (T.leftFusion A X)` with monad multiplication `T.μ.app X`. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_μ_comp_inv_leftFusion (A X : C) :
    (T.obj A ◁ T.μ.app X) ≫ inv (T.leftFusion A X) =
      inv (T.leftFusion A (T.obj X)) ≫ T.map (A ◁ T.μ.app X) := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, leftFusion_def, leftFusion_def,
    ← δ_natural_right_assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp]
  have hassoc : (T : C ⥤ C).map (T.μ.app X) ≫ T.μ.app X = T.μ.app (T.obj X) ≫ T.μ.app X :=
    T.assoc X
  rw [hassoc]

/-- Compatibility of `inv (T.leftFusion A X)` with the monad unit `T.η.app A`. -/
@[reassoc (attr := simp)]
lemma η_whiskerRight_comp_inv_leftFusion (A X : C) :
    (T.η.app A ▷ T.obj X) ≫ inv (T.leftFusion A X) = T.η.app (A ⊗ T.obj X) := by
  rw [IsIso.comp_inv_eq, T.η_comp_leftFusion]

/-- Inverse left fusion associativity with `δ T A B`. -/
@[reassoc]
lemma δ_whiskerRight_comp_associator_comp_inv_leftFusion (A B X : C) :
    (δ (T : C ⥤ C) A B ▷ T.obj X) ≫ (α_ (T.obj A) (T.obj B) (T.obj X)).hom ≫
        (T.obj A ◁ inv (T.leftFusion B X)) =
      inv (T.leftFusion (A ⊗ B) X) ≫ T.map (α_ A B (T.obj X)).hom ≫
        δ (T : C ⥤ C) A (B ⊗ T.obj X) := by
  rw [← cancel_epi (T.leftFusion (A ⊗ B) X), ← cancel_mono (T.obj A ◁ T.leftFusion B X)]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, T.leftFusion_comp_δ_whiskerRight]

/-- Compatibility of `inv (T.leftFusion A B)` with `T.μ.app A ▷ T.obj B`. -/
@[reassoc]
lemma μ_whiskerRight_comp_inv_leftFusion (A B : C) :
    (T.μ.app A ▷ T.obj B) ≫ inv (T.leftFusion A B) =
      inv (T.leftFusion (T.obj A) B) ≫ T.map (inv (T.leftFusion A B)) ≫
        T.μ.app (A ⊗ T.obj B) := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp,
    ← cancel_epi (T.map (T.leftFusion A B)), Category.assoc, ← T.map_comp_assoc,
    IsIso.hom_inv_id, T.map_id, Category.id_comp, T.μ_app_comp_leftFusion]

/-- For a Hopf monad `T`, `T.leftFusionHom A B` is an isomorphism in `Monad.Algebra T`. -/
instance instIsIsoLeftFusionHom (A B : C) : IsIso (T.leftFusionHom A B) :=
  have : IsIso (T.leftFusionHom A B).f := by rw [leftFusionHom_f]; infer_instance
  Monad.algebra_iso_of_iso T (T.leftFusionHom A B)

/-- For a Hopf monad `T`, `T.rightFusionHom A B` is an isomorphism in `Monad.Algebra T`. -/
instance instIsIsoRightFusionHom (A B : C) : IsIso (T.rightFusionHom A B) :=
  have : IsIso (T.rightFusionHom A B).f := by rw [rightFusionHom_f]; infer_instance
  Monad.algebra_iso_of_iso T (T.rightFusionHom A B)

/-- Underlying morphism of `inv (T.leftFusionHom A B)` in `C`. -/
@[simp]
lemma inv_leftFusionHom_f (A B : C) :
    (inv (T.leftFusionHom A B)).f = inv (T.leftFusion A B) := by
  rw [← cancel_epi (T.leftFusion A B), IsIso.hom_inv_id, ← leftFusionHom_f,
    ← Algebra.comp_f, IsIso.hom_inv_id, Algebra.id_f]
  rfl

/-- Underlying morphism of `inv (T.rightFusionHom A B)` in `C`. -/
@[simp]
lemma inv_rightFusionHom_f (A B : C) :
    (inv (T.rightFusionHom A B)).f = inv (T.rightFusion A B) := by
  rw [← cancel_epi (T.rightFusion A B), IsIso.hom_inv_id, ← rightFusionHom_f,
    ← Algebra.comp_f, IsIso.hom_inv_id, Algebra.id_f]
  rfl

end HopfInverses

section BraidedFusion

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [(T : C ⥤ C).OplaxBraided]

/-- In an oplax braided oplax monoidal monad, left and right fusion operators are conjugated by
the braiding. -/
@[reassoc]
lemma leftFusion_comp_braiding (A B : C) :
    T.leftFusion A B ≫ (β_ (T.obj A) (T.obj B)).hom =
      T.map (β_ A (T.obj B)).hom ≫ T.rightFusion B A := by
  rw [leftFusion_def, rightFusion_def, Category.assoc, braiding_naturality_right,
    Functor.OplaxBraided.braided_assoc]

/-- Expressing `T.rightFusion B A` via `T.leftFusion A B` and inverse braiding. -/
@[reassoc]
lemma rightFusion_eq_map_braiding_inv_comp_leftFusion (A B : C) :
    T.rightFusion B A =
      T.map (β_ A (T.obj B)).inv ≫ T.leftFusion A B ≫ (β_ (T.obj A) (T.obj B)).hom := by
  rw [T.leftFusion_comp_braiding, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id,
    Category.id_comp]

end BraidedFusion

section SymmetricFusion

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] [(T : C ⥤ C).OplaxBraided]

/-- If every left fusion operator of an oplax braided bimonad is an isomorphism, then `T` is a
Hopf monad. -/
theorem IsHopfMonad.of_isIso_leftFusion {T : Monad C} [(T : C ⥤ C).OplaxMonoidal]
    [T.IsBimonad] [(T : C ⥤ C).OplaxBraided] (h : ∀ A B : C, IsIso (T.leftFusion A B)) :
    T.IsHopfMonad where
  isIso_leftFusion := h
  isIso_rightFusion B A := by
    rw [T.rightFusion_eq_map_braiding_inv_comp_leftFusion A B]
    have := h A B
    infer_instance

/-- If every right fusion operator of an oplax braided bimonad is an isomorphism, then `T` is a
Hopf monad. -/
theorem IsHopfMonad.of_isIso_rightFusion {T : Monad C} [(T : C ⥤ C).OplaxMonoidal]
    [T.IsBimonad] [(T : C ⥤ C).OplaxBraided] (h : ∀ A B : C, IsIso (T.rightFusion A B)) :
    T.IsHopfMonad where
  isIso_leftFusion A B := by
    have : IsIso (T.leftFusion A B ≫ (β_ (T.obj A) (T.obj B)).hom) := by
      rw [T.leftFusion_comp_braiding]
      have := h B A
      infer_instance
    exact IsIso.of_isIso_comp_right (T.leftFusion A B) (β_ (T.obj A) (T.obj B)).hom
  isIso_rightFusion := h

/-- An oplax braided bimonad is a Hopf monad iff every left fusion operator is an isomorphism. -/
theorem isHopfMonad_iff_forall_isIso_leftFusion :
    T.IsHopfMonad ↔ ∀ A B : C, IsIso (T.leftFusion A B) :=
  ⟨fun _ ↦ IsHopfMonad.isIso_leftFusion, IsHopfMonad.of_isIso_leftFusion⟩

/-- An oplax braided bimonad is a Hopf monad iff every right fusion operator is an isomorphism. -/
theorem isHopfMonad_iff_forall_isIso_rightFusion :
    T.IsHopfMonad ↔ ∀ A B : C, IsIso (T.rightFusion A B) :=
  ⟨fun _ ↦ IsHopfMonad.isIso_rightFusion, IsHopfMonad.of_isIso_rightFusion⟩

end SymmetricFusion

section SymmetricHopfEquiv

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsSymmetricBimonad]

/-- A symmetric bimonad is a symmetric Hopf monad iff every left fusion operator is an
isomorphism. -/
theorem isSymmetricHopfMonad_iff_forall_isIso_leftFusion :
    T.IsSymmetricHopfMonad ↔ ∀ A B : C, IsIso (T.leftFusion A B) := by
  rw [isSymmetricHopfMonad_iff, isHopfMonad_iff_forall_isIso_leftFusion]

/-- A symmetric bimonad is a symmetric Hopf monad iff every right fusion operator is an
isomorphism. -/
theorem isSymmetricHopfMonad_iff_forall_isIso_rightFusion :
    T.IsSymmetricHopfMonad ↔ ∀ A B : C, IsIso (T.rightFusion A B) := by
  rw [isSymmetricHopfMonad_iff, isHopfMonad_iff_forall_isIso_rightFusion]

end SymmetricHopfEquiv

end Monad

end FusionAndHopfMonad

/-! ### 3. Idempotent bimonads and idempotent Hopf monads -/

section IdempotentBimonadAndHopf

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

namespace Monad

section IdempotentBimonad

variable (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] [T.IsIdempotent]

/-- For an idempotent bimonad `T`, the tensor product `A ⊗ B` of two `T`-local objects has
invertible unit component `T.η.app (A ⊗ B)`. -/
instance instIsIsoηAppTensor (A B : C) [IsIso (T.η.app A)] [IsIso (T.η.app B)] :
    IsIso (T.η.app (A ⊗ B)) :=
  Monad.instIsIsoηAppAlgebra (T.algebraOfIsLocal A ⊗ T.algebraOfIsLocal B)

/-- For an idempotent bimonad `T`, `T`-local objects are closed under tensor products. -/
theorem isLocalObj_tensor {A B : C} (hA : T.isLocalObj A) (hB : T.isLocalObj B) :
    T.isLocalObj (A ⊗ B) := by
  rw [Monad.isLocalObj_iff] at hA hB ⊢
  exact Monad.instIsIsoηAppTensor T A B

/-- Explicit inverse formula
`inv (T.η.app (A ⊗ B)) = δ T A B ≫ (inv (T.η.app A) ⊗ₘ inv (T.η.app B))`
for an idempotent bimonad `T`. -/
theorem inv_η_app_tensor (A B : C) [IsIso (T.η.app A)] [IsIso (T.η.app B)] :
    inv (T.η.app (A ⊗ B)) =
      δ (T : C ⥤ C) A B ≫ (inv (T.η.app A) ⊗ₘ inv (T.η.app B)) :=
  (Monad.Algebra.a_eq_inv_η_app (T.algebraOfIsLocal A ⊗ T.algebraOfIsLocal B)).symm

/-- For an idempotent bimonad `T`, tensoring the local algebras at `A` and `B` equals the local
algebra at `A ⊗ B`. -/
theorem algebraOfIsLocal_tensor (A B : C) [IsIso (T.η.app A)] [IsIso (T.η.app B)] :
    T.algebraOfIsLocal A ⊗ T.algebraOfIsLocal B = T.algebraOfIsLocal (A ⊗ B) :=
  Monad.Algebra.ext_of_isIdempotent rfl

/-- For an idempotent bimonad `T`, the unit at the tensor unit `T.η.app (𝟙_ C)` is an
isomorphism. -/
instance instIsIsoηAppTensorUnit : IsIso (T.η.app (𝟙_ C)) :=
  Monad.instIsIsoηAppAlgebra (𝟙_ (Monad.Algebra T))

/-- For an idempotent bimonad `T`, the tensor unit `𝟙_ C` is `T`-local. -/
theorem isLocalObj_tensorUnit : T.isLocalObj (𝟙_ C) :=
  (T.isLocalObj_iff (𝟙_ C)).2 inferInstance

/-- For an idempotent bimonad `T`, `OplaxMonoidal.η T ≫ T.η.app (𝟙_ C) = 𝟙 (T.obj (𝟙_ C))`. -/
@[reassoc]
theorem oplaxMonoidal_η_comp_η_app :
    OplaxMonoidal.η (T : C ⥤ C) ≫ T.η.app (𝟙_ C) = 𝟙 (T.obj (𝟙_ C)) :=
  Monad.Algebra.a_comp_η_app (𝟙_ (Monad.Algebra T))

/-- For an idempotent bimonad `T`, `inv (T.η.app (𝟙_ C)) = OplaxMonoidal.η (T : C ⥤ C)`. -/
theorem inv_η_app_tensorUnit :
    inv (T.η.app (𝟙_ C)) = OplaxMonoidal.η (T : C ⥤ C) :=
  (Monad.Algebra.a_eq_inv_η_app (𝟙_ (Monad.Algebra T))).symm

/-- For an idempotent bimonad `T`, the oplax counit `OplaxMonoidal.η (T : C ⥤ C)` is an
isomorphism. -/
instance instIsIsoOplaxMonoidalη : IsIso (OplaxMonoidal.η (T : C ⥤ C)) :=
  ⟨⟨T.η.app (𝟙_ C), T.oplaxMonoidal_η_comp_η_app, T.η_app_unit_comp_η⟩⟩

/-- For an idempotent bimonad `T`, `inv (OplaxMonoidal.η (T : C ⥤ C)) = T.η.app (𝟙_ C)`. -/
theorem inv_oplaxMonoidal_η :
    inv (OplaxMonoidal.η (T : C ⥤ C)) = T.η.app (𝟙_ C) :=
  IsIso.inv_eq_of_hom_inv_id (T.oplaxMonoidal_η_comp_η_app)

end IdempotentBimonad

section IdempotentHopf

variable (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] [T.IsHopfMonad]

/-- Characterization of idempotent Hopf monads: a Hopf monad `T` is idempotent if and only if
`OplaxMonoidal.η (T : C ⥤ C) ≫ T.η.app (𝟙_ C) = 𝟙 (T.obj (𝟙_ C))`. -/
theorem isIdempotent_iff_oplaxMonoidal_η_comp_η_app :
    T.IsIdempotent ↔ OplaxMonoidal.η (T : C ⥤ C) ≫ T.η.app (𝟙_ C) = 𝟙 (T.obj (𝟙_ C)) := by
  refine ⟨fun h ↦ @oplaxMonoidal_η_comp_η_app _ _ _ T _ _ h, fun h ↦ ?_⟩
  have hη : IsIso (OplaxMonoidal.η (T : C ⥤ C)) :=
    ⟨⟨T.η.app (𝟙_ C), h, T.η_app_unit_comp_η⟩⟩
  refine Monad.IsIdempotent.of_isIso_μ_app fun A ↦ ?_
  rw [← T.map_leftUnitor_inv_comp_leftFusion_comp_η A]
  infer_instance

/-- A Hopf monad `T` is idempotent if and only if its oplax counit `OplaxMonoidal.η T` is an
isomorphism. -/
theorem isIdempotent_iff_isIso_oplaxMonoidal_η :
    T.IsIdempotent ↔ IsIso (OplaxMonoidal.η (T : C ⥤ C)) := by
  rw [T.isIdempotent_iff_oplaxMonoidal_η_comp_η_app]
  refine ⟨fun h ↦ ⟨⟨T.η.app (𝟙_ C), h, T.η_app_unit_comp_η⟩⟩, fun h ↦ ?_⟩
  let _ := h
  rw [IsIso.eq_inv_of_inv_hom_id T.η_app_unit_comp_η, IsIso.hom_inv_id]

/-- A Hopf monad `T` is idempotent if and only if `T.η.app (𝟙_ C)` is an isomorphism. -/
theorem isIdempotent_iff_isIso_η_app_tensorUnit :
    T.IsIdempotent ↔ IsIso (T.η.app (𝟙_ C)) := by
  rw [T.isIdempotent_iff_isIso_oplaxMonoidal_η]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let _ := h
    rw [IsIso.eq_inv_of_inv_hom_id T.η_app_unit_comp_η]; infer_instance
  · let _ := h
    rw [IsIso.eq_inv_of_hom_inv_id T.η_app_unit_comp_η]; infer_instance

end IdempotentHopf

end Monad

end IdempotentBimonadAndHopf

end CategoryTheory
