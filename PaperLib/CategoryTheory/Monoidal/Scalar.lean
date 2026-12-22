/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Center.Preadditive
public import Mathlib.CategoryTheory.Monoidal.End
public import TauCeti.CategoryTheory.Monoidal.Center.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Eckmann–Hilton Scalar Algebra, Bernstein Center Retractions, and Central Scalars

In a monoidal category `C`, endomorphisms of the tensor unit `𝟙_ C` (scalars) commute by an
Eckmann–Hilton interchange (`TauCeti.scalar_comm`), equipping `End (𝟙_ C)` with a scoped
`IsMulCommutative` instance (hence `CommMonoid` and, when `C` is preadditive, `CommRing` via
`open scoped CategoryTheory.End IsMulCommutative`). Whiskering arbitrary objects on the left or on
the right embeds `End (𝟙_ C)` as two split retracts of the Bernstein center
`CatCenter C = End (𝟭 C)` along unit evaluation `CatCenter.evalUnit C : CatCenter C →* End (𝟙_ C)`.
Their equalizer consists of the central scalars `MonoidalCategory.IsCentralScalar`, which equals
all of `End (𝟙_ C)` when `C` is braided and canonically computes `End (𝟙_ (Center C))` of the
Drinfeld center `Center C`. All results are proved under standard Lean axioms.

## Main definitions

* `CategoryTheory.Functor.Monoidal.scalarMonoidHom`,
  `CategoryTheory.Functor.Monoidal.scalarRingHom`: scalar transport homomorphisms induced by a
  strong monoidal (and additive) functor.
* `CategoryTheory.Equivalence.scalarMulEquiv`, `CategoryTheory.Equivalence.scalarRingEquiv`:
  scalar multiplicative and ring isomorphisms induced by a monoidal equivalence.
* `CategoryTheory.CatCenter.evalUnit`, `CategoryTheory.CatCenter.evalUnitRingHom`: Bernstein
  center unit evaluation homomorphisms.
* `CategoryTheory.MonoidalCategory.leftScalarToCatCenter`,
  `CategoryTheory.MonoidalCategory.rightScalarToCatCenter`,
  `CategoryTheory.MonoidalCategory.leftScalarToCatCenterRingHom`,
  `CategoryTheory.MonoidalCategory.rightScalarToCatCenterRingHom`: left and right unit-whiskering
  embeddings of scalars into the Bernstein center.
* `CategoryTheory.MonoidalCategory.IsCentralScalar`,
  `CategoryTheory.MonoidalCategory.centralScalarSubmonoid`,
  `CategoryTheory.MonoidalCategory.centralScalarSubring`: central scalars and their submonoid /
  subring equalizer.
* `CategoryTheory.Center.unitEndMulEquiv`, `CategoryTheory.Center.unitEndRingEquiv`: canonical
  identification of `End (𝟙_ (Center C))` with central scalars.
* `CategoryTheory.MonoidalCategory.negOneEndofunctorScalar`,
  `CategoryTheory.MonoidalCategory.trivialEndofunctorIntUnits`,
  `CategoryTheory.CatCenter.actionZModTwoFlip`: non-central scalar and non-injective Bernstein
  evaluation separation witnesses.

## Main results

* `CategoryTheory.End.instIsMulCommutativeUnit`, `CategoryTheory.End.unit_mul_comm`,
  `CategoryTheory.End.subsingleton_unit_of_semiCartesian`,
  `CategoryTheory.End.unit_eq_one_of_semiCartesian`: Eckmann–Hilton commutativity and
  semi-Cartesian triviality of `End (𝟙_ C)`.
* `CategoryTheory.Functor.Monoidal.scalarMonoidHom_comp`,
  `CategoryTheory.Functor.Monoidal.scalarMonoidHom_eq_of_natIso`,
  `CategoryTheory.Equivalence.scalarMulEquiv_trans`: functoriality and natural-isomorphism
  invariance of scalar transport.
* `CategoryTheory.MonoidalCategory.evalUnit_leftScalarToCatCenter`,
  `CategoryTheory.MonoidalCategory.evalUnit_rightScalarToCatCenter`,
  `CategoryTheory.MonoidalCategory.leftScalarToCatCenter_injective`,
  `CategoryTheory.MonoidalCategory.rightScalarToCatCenter_injective`,
  `CategoryTheory.MonoidalCategory.evalUnit_surjective`: split retraction properties of
  Bernstein unit evaluation.
* `CategoryTheory.MonoidalCategory.isCentralScalar_iff_eq`,
  `CategoryTheory.MonoidalCategory.leftScalarToCatCenter_eq_rightScalarToCatCenter`,
  `CategoryTheory.MonoidalCategory.isCentralScalar_of_braided`,
  `CategoryTheory.MonoidalCategory.centralScalarSubmonoid_eq_top`,
  `CategoryTheory.MonoidalCategory.centralScalarSubring_eq_top`,
  `CategoryTheory.MonoidalCategory.isCentralScalar_scalarMulEquiv_iff`,
  `CategoryTheory.Center.unit_comm_iff_isCentralScalar`: equalizer characterization, braided
  automatic centrality, monoidal-equivalence invariance, and Drinfeld-center correspondence.
* `CategoryTheory.MonoidalCategory.not_isCentralScalar_negOneEndofunctorScalar`,
  `CategoryTheory.CatCenter.not_injective_evalUnit_action_zmod_two`: separation results for
  non-braided endofunctor scalars and Cartesian `Action` centers.

## References

* B. Eckmann and P. J. Hilton, *Group-like structures in general categories I. Multiplications and
  comultiplications*, Math. Ann. **145** (1962), 227–255, `doi:10.1007/bf01451367`.
* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs **205**, American Mathematical Society, Providence, RI, 2015, `doi:10.1090/surv/205`.
* G. M. Kelly and M. L. Laplaza, *Coherence for compact closed categories*, J. Pure Appl. Algebra
  **19** (1980), 193–213, `doi:10.1016/0022-4049(80)90101-2`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.
* Nathan Corbyn, Lukas Heidemann, Nick Hu, Chiara Sarti, Calin Tataru, et al., *homotopy.io: a
  proof assistant for finitely-presented globular $n$-categories*, arXiv:2402.13179 (2024)
  (source licensed under CC BY 4.0).

## Tags

monoidal category, scalar, Eckmann–Hilton, Bernstein center, Drinfeld center, central scalar
-/

public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory

/-! ### 1. Eckmann–Hilton commutativity and strong-monoidal scalar transport -/

namespace End

/-- Endomorphisms of the tensor unit `𝟙_ C` of any monoidal category `C` commute by the
Eckmann–Hilton argument (`TauCeti.scalar_comm`). Activating
`open scoped CategoryTheory.End IsMulCommutative` upgrades `End (𝟙_ C)` to a `CommMonoid` and,
when `[Preadditive C]`, to a `CommRing` without creating algebraic diamonds with `End.monoid` or
`Preadditive`'s `Ring (End X)`. -/
scoped instance instIsMulCommutativeUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    IsMulCommutative (End (𝟙_ C)) where
  is_comm := ⟨fun a b ↦ End.ext (TauCeti.scalar_comm b.asHom a.asHom)⟩

/-- Any two scalars `a, b : End (𝟙_ C)` in a monoidal category `C` commute under multiplication. -/
theorem unit_mul_comm {C : Type u} [Category.{v} C] [MonoidalCategory C] (a b : End (𝟙_ C)) :
    a * b = b * a := End.ext (TauCeti.scalar_comm b.asHom a.asHom)

/-- In a semi-Cartesian monoidal category `C`, the tensor unit `𝟙_ C` is terminal, so its scalar
monoid `End (𝟙_ C)` is a subsingleton. -/
theorem subsingleton_unit_of_semiCartesian (C : Type u) [Category.{v} C]
    [SemiCartesianMonoidalCategory C] : Subsingleton (End (𝟙_ C)) :=
  ⟨fun a b ↦ End.ext (SemiCartesianMonoidalCategory.toUnit_unique a.asHom b.asHom)⟩

/-- Every scalar `a : End (𝟙_ C)` in a semi-Cartesian monoidal category `C` equals `1`. -/
theorem unit_eq_one_of_semiCartesian {C : Type u} [Category.{v} C]
    [SemiCartesianMonoidalCategory C] (a : End (𝟙_ C)) : a = 1 :=
  (subsingleton_unit_of_semiCartesian C).elim a 1

end End

namespace Functor.Monoidal

section MonoidHom
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- A strong monoidal functor `F : C ⥤ D` transports scalars `End (𝟙_ C)` to `End (𝟙_ D)` by
conjugating `F.map a.asHom` with `LaxMonoidal.ε F` and `OplaxMonoidal.η F`. -/
@[expose] def scalarMonoidHom (F : C ⥤ D) [F.Monoidal] : End (𝟙_ C) →* End (𝟙_ D) where
  toFun a := End.of (LaxMonoidal.ε F ≫ F.map a.asHom ≫ OplaxMonoidal.η F)
  map_one' := End.ext <| by simp
  map_mul' a b := End.ext <| by simp

/-- Explicit formula for `scalarMonoidHom F` applied to `a : End (𝟙_ C)`. -/
theorem scalarMonoidHom_def (F : C ⥤ D) [F.Monoidal] (a : End (𝟙_ C)) :
    scalarMonoidHom F a = End.of (LaxMonoidal.ε F ≫ F.map a.asHom ≫ OplaxMonoidal.η F) := rfl

/-- Underlying morphism formula for `scalarMonoidHom F a`. -/
@[simp, grind =]
theorem scalarMonoidHom_apply_asHom (F : C ⥤ D) [F.Monoidal] (a : End (𝟙_ C)) :
    (scalarMonoidHom F a).asHom = LaxMonoidal.ε F ≫ F.map a.asHom ≫ OplaxMonoidal.η F := rfl

/-- The identity strong monoidal functor `𝟭 C` induces `MonoidHom.id (End (𝟙_ C))`. -/
@[simp, grind =]
theorem scalarMonoidHom_id : scalarMonoidHom (𝟭 C) = MonoidHom.id (End (𝟙_ C)) := by ext a; simp

/-- Composing strong monoidal functors `F : C ⥤ D` and `G : D ⥤ E` composes their induced scalar
monoid homomorphisms. -/
theorem scalarMonoidHom_comp (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal] :
    scalarMonoidHom (F ⋙ G) = (scalarMonoidHom G).comp (scalarMonoidHom F) := by ext a; simp

/-- Any monoidal natural isomorphism `α : F ≅ F'` between strong monoidal functors identifies their
induced scalar monoid homomorphisms `scalarMonoidHom F = scalarMonoidHom F'`. -/
theorem scalarMonoidHom_eq_of_natIso {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal]
    (α : F ≅ F') [NatTrans.IsMonoidal α.hom] : scalarMonoidHom F = scalarMonoidHom F' := by
  ext a
  have hη : α.hom.app (𝟙_ C) ≫ OplaxMonoidal.η F' = OplaxMonoidal.η F := by
    rw [← cancel_epi (LaxMonoidal.ε F), NatTrans.IsMonoidal.unit_assoc,
      Monoidal.ε_η, Monoidal.ε_η]
  simp only [scalarMonoidHom_apply_asHom]
  rw [← NatTrans.IsMonoidal.unit (τ := α.hom), Category.assoc, ← α.hom.naturality_assoc, hη]

end MonoidHom
section RingHom
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [Preadditive E]

/-- When `C` and `D` are preadditive monoidal categories and `F : C ⥤ D` is an additive strong
monoidal functor, `scalarMonoidHom F` promotes to `End (𝟙_ C) →+* End (𝟙_ D)`. -/
@[expose] def scalarRingHom (F : C ⥤ D) [F.Monoidal] [F.Additive] : End (𝟙_ C) →+* End (𝟙_ D) where
  __ := scalarMonoidHom F
  map_zero' := End.ext <| by simp
  map_add' _ _ := End.ext <| by simp

/-- Explicit formula for `scalarRingHom F` applied to `a : End (𝟙_ C)`. -/
theorem scalarRingHom_def (F : C ⥤ D) [F.Monoidal] [F.Additive] (a : End (𝟙_ C)) :
    scalarRingHom F a = End.of (LaxMonoidal.ε F ≫ F.map a.asHom ≫ OplaxMonoidal.η F) := rfl

/-- Applying `scalarRingHom F` agrees with applying `scalarMonoidHom F`. -/
theorem scalarRingHom_apply (F : C ⥤ D) [F.Monoidal] [F.Additive] (a : End (𝟙_ C)) :
    scalarRingHom F a = scalarMonoidHom F a := rfl

/-- Underlying morphism formula for `scalarRingHom F a`. -/
@[simp, grind =]
theorem scalarRingHom_apply_asHom (F : C ⥤ D) [F.Monoidal] [F.Additive] (a : End (𝟙_ C)) :
    (scalarRingHom F a).asHom = LaxMonoidal.ε F ≫ F.map a.asHom ≫ OplaxMonoidal.η F := rfl

/-- The identity functor `𝟭 C` induces `RingHom.id (End (𝟙_ C))`. -/
@[simp, grind =]
theorem scalarRingHom_id : scalarRingHom (𝟭 C) = RingHom.id (End (𝟙_ C)) := by ext a; simp

/-- Composing additive strong monoidal functors composes their induced scalar ring homomorphisms. -/
theorem scalarRingHom_comp (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal]
    [F.Additive] [G.Additive] :
    scalarRingHom (F ⋙ G) = (scalarRingHom G).comp (scalarRingHom F) := by ext a; simp

/-- Any monoidal natural isomorphism between additive strong monoidal functors identifies their
induced scalar ring homomorphisms. -/
theorem scalarRingHom_eq_of_natIso {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal]
    [F.Additive] [F'.Additive] (α : F ≅ F') [NatTrans.IsMonoidal α.hom] :
    scalarRingHom F = scalarRingHom F' :=
  RingHom.toMonoidHom_injective (scalarMonoidHom_eq_of_natIso α)

end RingHom
end Functor.Monoidal

namespace Equivalence

section MulEquiv
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal equivalence `e : C ≌ D` induces a canonical multiplicative isomorphism
`End (𝟙_ C) ≃* End (𝟙_ D)` with forward map `Functor.Monoidal.scalarMonoidHom e.functor` and inverse
`Functor.Monoidal.scalarMonoidHom e.inverse`. -/
@[expose] def scalarMulEquiv (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] :
    End (𝟙_ C) ≃* End (𝟙_ D) where
  toFun := Functor.Monoidal.scalarMonoidHom e.functor
  invFun := Functor.Monoidal.scalarMonoidHom e.inverse
  left_inv a := by
    have h := (Functor.Monoidal.scalarMonoidHom_eq_of_natIso e.unitIso).symm
    rw [Functor.Monoidal.scalarMonoidHom_id, Functor.Monoidal.scalarMonoidHom_comp] at h
    exact DFunLike.congr_fun h a
  right_inv b := by
    have h := Functor.Monoidal.scalarMonoidHom_eq_of_natIso e.counitIso
    rw [Functor.Monoidal.scalarMonoidHom_comp, Functor.Monoidal.scalarMonoidHom_id] at h
    exact DFunLike.congr_fun h b
  map_mul' := (Functor.Monoidal.scalarMonoidHom e.functor).map_mul

/-- Explicit formula for `e.scalarMulEquiv` on `a : End (𝟙_ C)`. -/
@[simp, grind =]
theorem scalarMulEquiv_apply (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    (a : End (𝟙_ C)) : e.scalarMulEquiv a = Functor.Monoidal.scalarMonoidHom e.functor a := rfl

/-- Explicit formula for `e.scalarMulEquiv.symm` on `b : End (𝟙_ D)`. -/
@[simp, grind =]
theorem scalarMulEquiv_symm_apply (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] (b : End (𝟙_ D)) :
    e.scalarMulEquiv.symm b = Functor.Monoidal.scalarMonoidHom e.inverse b := rfl

/-- The reflexive monoidal equivalence `Equivalence.refl` induces `MulEquiv.refl (End (𝟙_ C))`. -/
@[simp, grind =]
theorem scalarMulEquiv_refl :
    (Equivalence.refl (C := C)).scalarMulEquiv = MulEquiv.refl (End (𝟙_ C)) := by ext a; simp

/-- Composing monoidal equivalences composes their scalar multiplicative equivalences. -/
theorem scalarMulEquiv_trans {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    (e : C ≌ D) (e' : D ≌ E) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    [e'.functor.Monoidal] [e'.inverse.Monoidal] [e'.IsMonoidal] :
    (e.trans e').scalarMulEquiv = e.scalarMulEquiv.trans e'.scalarMulEquiv := by ext a; simp

end MulEquiv
section RingEquiv
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]

/-- An additive monoidal equivalence `e : C ≌ D` between preadditive monoidal categories induces
a canonical ring isomorphism `End (𝟙_ C) ≃+* End (𝟙_ D)`. -/
@[expose] def scalarRingEquiv (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] [e.functor.Additive] : End (𝟙_ C) ≃+* End (𝟙_ D) where
  __ := e.scalarMulEquiv
  map_add' := (Functor.Monoidal.scalarRingHom e.functor).map_add

/-- Explicit formula for `e.scalarRingEquiv` on `a : End (𝟙_ C)`. -/
theorem scalarRingEquiv_def (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] [e.functor.Additive] (a : End (𝟙_ C)) :
    e.scalarRingEquiv a = Functor.Monoidal.scalarRingHom e.functor a := rfl

/-- Applying `e.scalarRingEquiv` agrees with `Functor.Monoidal.scalarMonoidHom e.functor`. -/
@[simp, grind =]
theorem scalarRingEquiv_apply (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] [e.functor.Additive] (a : End (𝟙_ C)) :
    e.scalarRingEquiv a = Functor.Monoidal.scalarMonoidHom e.functor a := rfl

/-- Applying `e.scalarRingEquiv.symm` agrees with
`Functor.Monoidal.scalarMonoidHom e.inverse`. -/
@[simp, grind =]
theorem scalarRingEquiv_symm_apply (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] [e.functor.Additive] (b : End (𝟙_ D)) :
    e.scalarRingEquiv.symm b = Functor.Monoidal.scalarMonoidHom e.inverse b := rfl

/-- The underlying multiplicative equivalence of `e.scalarRingEquiv` is `e.scalarMulEquiv`. -/
@[grind =]
theorem scalarRingEquiv_toMulEquiv (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] [e.functor.Additive] :
    e.scalarRingEquiv.toMulEquiv = e.scalarMulEquiv := rfl

/-- The underlying ring homomorphism of `e.scalarRingEquiv` is
`Functor.Monoidal.scalarRingHom e.functor`. -/
@[grind =]
theorem scalarRingEquiv_toRingHom (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] [e.functor.Additive] :
    e.scalarRingEquiv.toRingHom = Functor.Monoidal.scalarRingHom e.functor := rfl

end RingEquiv
end Equivalence

/-! ### 2. Bernstein center unit evaluation and left/right scalar split retractions -/

namespace CatCenter

/-- Unit evaluation `CatCenter C →* End (𝟙_ C)` on the Bernstein center `CatCenter C = End (𝟭 C)`
of a monoidal category `C`, sending `z` to its component `End.of (z.app (𝟙_ C))` at `𝟙_ C`. -/
@[expose] def evalUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    CatCenter C →* End (𝟙_ C) where
  toFun z := End.of (z.app (𝟙_ C))
  map_one' := rfl
  map_mul' z w := End.ext (mul_app' z w (𝟙_ C))

/-- Explicit formula for `evalUnit C` on `z : CatCenter C`. -/
theorem evalUnit_def (C : Type u) [Category.{v} C] [MonoidalCategory C] (z : CatCenter C) :
    evalUnit C z = End.of (z.app (𝟙_ C)) := rfl

/-- Underlying morphism of `evalUnit C z` is `z.app (𝟙_ C)`. -/
@[simp, grind =]
theorem evalUnit_apply_asHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (z : CatCenter C) : (evalUnit C z).asHom = z.app (𝟙_ C) := rfl

/-- When `C` is preadditive, unit evaluation promotes to `CatCenter C →+* End (𝟙_ C)`. -/
@[expose] def evalUnitRingHom (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] :
    CatCenter C →+* End (𝟙_ C) where
  __ := evalUnit C
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit formula for `evalUnitRingHom C` on `z : CatCenter C`. -/
theorem evalUnitRingHom_def (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    (z : CatCenter C) : evalUnitRingHom C z = End.of (z.app (𝟙_ C)) := rfl

/-- Applying `evalUnitRingHom C` agrees with applying `evalUnit C`. -/
theorem evalUnitRingHom_apply {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    (z : CatCenter C) : evalUnitRingHom C z = evalUnit C z := rfl

/-- Underlying morphism of `evalUnitRingHom C z` is `z.app (𝟙_ C)`. -/
@[simp, grind =]
theorem evalUnitRingHom_apply_asHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] (z : CatCenter C) : (evalUnitRingHom C z).asHom = z.app (𝟙_ C) := rfl

end CatCenter

namespace MonoidalCategory

section MonoidHom
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left unit-whiskering embedding `End (𝟙_ C) →* CatCenter C` sending a scalar `a` to the natural
endomorphism `X ↦ (λ_ X).inv ≫ a.asHom ▷ X ≫ (λ_ X).hom` of `𝟭 C`. -/
@[expose] def leftScalarToCatCenter : End (𝟙_ C) →* CatCenter C where
  toFun a := End.of
    { app := fun X ↦ (λ_ X).inv ≫ a.asHom ▷ X ≫ (λ_ X).hom
      naturality := fun {X Y} f ↦ by
        dsimp
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
          Category.assoc, Category.assoc] }
  map_one' := by ext X; simp
  map_mul' a b := by
    ext X
    change (λ_ X).inv ≫ (b.asHom ≫ a.asHom) ▷ X ≫ (λ_ X).hom =
      ((λ_ X).inv ≫ b.asHom ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv ≫ a.asHom ▷ X ≫ (λ_ X).hom
    simp

/-- Explicit formula for `leftScalarToCatCenter a` at `X : C`. -/
theorem leftScalarToCatCenter_def (a : End (𝟙_ C)) (X : C) :
    (leftScalarToCatCenter a).asHom.app X = (λ_ X).inv ≫ a.asHom ▷ X ≫ (λ_ X).hom := rfl

/-- Component of `leftScalarToCatCenter a` at `X : C`. -/
@[simp, grind =]
theorem leftScalarToCatCenter_apply_app (a : End (𝟙_ C)) (X : C) :
    (leftScalarToCatCenter a).app X = (λ_ X).inv ≫ a.asHom ▷ X ≫ (λ_ X).hom := rfl

private theorem leftScalarToCatCenter_app_tensorUnit (a : End (𝟙_ C)) :
    (leftScalarToCatCenter a).app (𝟙_ C) = a.asHom := by
  rw [leftScalarToCatCenter_apply_app, unitors_equal, unitors_inv_equal, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- Right unit-whiskering embedding `End (𝟙_ C) →* CatCenter C` sending a scalar `a` to the natural
endomorphism `X ↦ (ρ_ X).inv ≫ X ◁ a.asHom ≫ (ρ_ X).hom` of `𝟭 C`. -/
@[expose] def rightScalarToCatCenter : End (𝟙_ C) →* CatCenter C where
  toFun a := End.of
    { app := fun X ↦ (ρ_ X).inv ≫ X ◁ a.asHom ≫ (ρ_ X).hom
      naturality := fun {X Y} f ↦ by
        dsimp
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
          Category.assoc, Category.assoc] }
  map_one' := by ext X; simp
  map_mul' a b := by
    ext X
    change (ρ_ X).inv ≫ X ◁ (b.asHom ≫ a.asHom) ≫ (ρ_ X).hom =
      ((ρ_ X).inv ≫ X ◁ b.asHom ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ a.asHom ≫ (ρ_ X).hom
    simp

/-- Explicit formula for `rightScalarToCatCenter a` at `X : C`. -/
theorem rightScalarToCatCenter_def (a : End (𝟙_ C)) (X : C) :
    (rightScalarToCatCenter a).asHom.app X = (ρ_ X).inv ≫ X ◁ a.asHom ≫ (ρ_ X).hom := rfl

/-- Component of `rightScalarToCatCenter a` at `X : C`. -/
@[simp, grind =]
theorem rightScalarToCatCenter_apply_app (a : End (𝟙_ C)) (X : C) :
    (rightScalarToCatCenter a).app X = (ρ_ X).inv ≫ X ◁ a.asHom ≫ (ρ_ X).hom := rfl

private theorem rightScalarToCatCenter_app_tensorUnit (a : End (𝟙_ C)) :
    (rightScalarToCatCenter a).app (𝟙_ C) = a.asHom := by
  rw [rightScalarToCatCenter_apply_app, ← unitors_equal, ← unitors_inv_equal,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Evaluating `leftScalarToCatCenter a` at `𝟙_ C` recovers `a`. -/
@[simp, grind =]
theorem evalUnit_leftScalarToCatCenter (a : End (𝟙_ C)) :
    CatCenter.evalUnit C (leftScalarToCatCenter a) = a :=
  End.ext (leftScalarToCatCenter_app_tensorUnit a)

/-- Evaluating `rightScalarToCatCenter a` at `𝟙_ C` recovers `a`. -/
@[simp, grind =]
theorem evalUnit_rightScalarToCatCenter (a : End (𝟙_ C)) :
    CatCenter.evalUnit C (rightScalarToCatCenter a) = a :=
  End.ext (rightScalarToCatCenter_app_tensorUnit a)

/-- Unit evaluation splits `leftScalarToCatCenter` as a monoid homomorphism. -/
theorem evalUnit_comp_leftScalarToCatCenter :
    (CatCenter.evalUnit C).comp leftScalarToCatCenter = MonoidHom.id (End (𝟙_ C)) :=
  MonoidHom.ext evalUnit_leftScalarToCatCenter

/-- Unit evaluation splits `rightScalarToCatCenter` as a monoid homomorphism. -/
theorem evalUnit_comp_rightScalarToCatCenter :
    (CatCenter.evalUnit C).comp rightScalarToCatCenter = MonoidHom.id (End (𝟙_ C)) :=
  MonoidHom.ext evalUnit_rightScalarToCatCenter

/-- `CatCenter.evalUnit C` is a left inverse of `leftScalarToCatCenter`. -/
theorem leftInverse_evalUnit_leftScalarToCatCenter :
    Function.LeftInverse (CatCenter.evalUnit C) leftScalarToCatCenter :=
  evalUnit_leftScalarToCatCenter

/-- `CatCenter.evalUnit C` is a left inverse of `rightScalarToCatCenter`. -/
theorem leftInverse_evalUnit_rightScalarToCatCenter :
    Function.LeftInverse (CatCenter.evalUnit C) rightScalarToCatCenter :=
  evalUnit_rightScalarToCatCenter

/-- The left scalar embedding `leftScalarToCatCenter : End (𝟙_ C) →* CatCenter C` is injective. -/
theorem leftScalarToCatCenter_injective : Function.Injective (leftScalarToCatCenter (C := C)) :=
  leftInverse_evalUnit_leftScalarToCatCenter.injective

/-- The right scalar embedding `rightScalarToCatCenter : End (𝟙_ C) →* CatCenter C` is injective. -/
theorem rightScalarToCatCenter_injective : Function.Injective (rightScalarToCatCenter (C := C)) :=
  leftInverse_evalUnit_rightScalarToCatCenter.injective

/-- Unit evaluation `CatCenter.evalUnit C : CatCenter C →* End (𝟙_ C)` is surjective. -/
theorem evalUnit_surjective : Function.Surjective (CatCenter.evalUnit C) :=
  leftInverse_evalUnit_leftScalarToCatCenter.surjective

end MonoidHom
section RingHom
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- In a preadditive monoidal category `C`, `leftScalarToCatCenter` promotes to a ring homomorphism
`End (𝟙_ C) →+* CatCenter C`. -/
@[expose] def leftScalarToCatCenterRingHom : End (𝟙_ C) →+* CatCenter C where
  __ := leftScalarToCatCenter
  map_zero' := by ext X; simp
  map_add' _ _ := by ext X; simp

/-- Explicit formula for `leftScalarToCatCenterRingHom a` at `X : C`. -/
theorem leftScalarToCatCenterRingHom_def (a : End (𝟙_ C)) (X : C) :
    (leftScalarToCatCenterRingHom a).asHom.app X = (λ_ X).inv ≫ a.asHom ▷ X ≫ (λ_ X).hom := rfl

/-- Applying `leftScalarToCatCenterRingHom` agrees with applying `leftScalarToCatCenter`. -/
theorem leftScalarToCatCenterRingHom_apply (a : End (𝟙_ C)) :
    leftScalarToCatCenterRingHom a = leftScalarToCatCenter a := rfl

/-- Component of `leftScalarToCatCenterRingHom a` at `X : C`. -/
@[simp, grind =]
theorem leftScalarToCatCenterRingHom_apply_app (a : End (𝟙_ C)) (X : C) :
    (leftScalarToCatCenterRingHom a).app X = (λ_ X).inv ≫ a.asHom ▷ X ≫ (λ_ X).hom := rfl

/-- In a preadditive monoidal category `C`, `rightScalarToCatCenter` promotes to a ring homomorphism
`End (𝟙_ C) →+* CatCenter C`. -/
@[expose] def rightScalarToCatCenterRingHom : End (𝟙_ C) →+* CatCenter C where
  __ := rightScalarToCatCenter
  map_zero' := by ext X; simp
  map_add' _ _ := by ext X; simp

/-- Explicit formula for `rightScalarToCatCenterRingHom a` at `X : C`. -/
theorem rightScalarToCatCenterRingHom_def (a : End (𝟙_ C)) (X : C) :
    (rightScalarToCatCenterRingHom a).asHom.app X = (ρ_ X).inv ≫ X ◁ a.asHom ≫ (ρ_ X).hom := rfl

/-- Applying `rightScalarToCatCenterRingHom` agrees with applying `rightScalarToCatCenter`. -/
theorem rightScalarToCatCenterRingHom_apply (a : End (𝟙_ C)) :
    rightScalarToCatCenterRingHom a = rightScalarToCatCenter a := rfl

/-- Component of `rightScalarToCatCenterRingHom a` at `X : C`. -/
@[simp, grind =]
theorem rightScalarToCatCenterRingHom_apply_app (a : End (𝟙_ C)) (X : C) :
    (rightScalarToCatCenterRingHom a).app X = (ρ_ X).inv ≫ X ◁ a.asHom ≫ (ρ_ X).hom := rfl

/-- `CatCenter.evalUnitRingHom C` splits `leftScalarToCatCenterRingHom` as a ring homomorphism. -/
theorem evalUnitRingHom_comp_leftScalarToCatCenterRingHom :
    (CatCenter.evalUnitRingHom C).comp leftScalarToCatCenterRingHom = RingHom.id (End (𝟙_ C)) :=
  RingHom.ext fun a ↦ evalUnit_leftScalarToCatCenter a

/-- `CatCenter.evalUnitRingHom C` splits `rightScalarToCatCenterRingHom` as a ring homomorphism. -/
theorem evalUnitRingHom_comp_rightScalarToCatCenterRingHom :
    (CatCenter.evalUnitRingHom C).comp rightScalarToCatCenterRingHom = RingHom.id (End (𝟙_ C)) :=
  RingHom.ext fun a ↦ evalUnit_rightScalarToCatCenter a

end RingHom

/-! ### 3. Central scalars, braided automatic centrality, and Drinfeld-center unit isomorphism -/

section CentralScalars
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A scalar `a : End (𝟙_ C)` is central if its left and right unit-whiskering actions agree at
every object `X : C` (`TauCeti.CirclesCommuteAt a.asHom X`). -/
@[expose] def IsCentralScalar (a : End (𝟙_ C)) : Prop := ∀ X : C, TauCeti.CirclesCommuteAt a.asHom X

/-- Definitional unfolding of `IsCentralScalar` in terms of `TauCeti.CirclesCommuteAt`. -/
theorem isCentralScalar_def (a : End (𝟙_ C)) :
    IsCentralScalar a ↔ ∀ X : C, TauCeti.CirclesCommuteAt a.asHom X := Iff.rfl

/-- A scalar `a : End (𝟙_ C)` is central if and only if its left and right Bernstein center
embeddings agree (`leftScalarToCatCenter a = rightScalarToCatCenter a`). -/
@[simp, grind =]
theorem isCentralScalar_iff_eq (a : End (𝟙_ C)) :
    IsCentralScalar a ↔ leftScalarToCatCenter a = rightScalarToCatCenter a := by
  rw [isCentralScalar_def, CatCenter.ext_iff]
  exact forall_congr' fun X ↦ (TauCeti.circlesCommuteAt_iff a.asHom X).trans eq_comm

namespace IsCentralScalar

/-- The identity scalar `1 : End (𝟙_ C)` is central. -/
theorem one : IsCentralScalar (1 : End (𝟙_ C)) := by simp

/-- Central scalars are closed under multiplication. -/
theorem mul {a b : End (𝟙_ C)} (ha : IsCentralScalar a) (hb : IsCentralScalar b) :
    IsCentralScalar (a * b) := by
  rw [isCentralScalar_iff_eq] at ha hb ⊢
  rw [map_mul, map_mul, ha, hb]

section Preadditive
variable [Preadditive C] [MonoidalPreadditive C]

/-- In a preadditive monoidal category, the zero scalar `0 : End (𝟙_ C)` is central. -/
theorem zero : IsCentralScalar (0 : End (𝟙_ C)) := by
  rw [isCentralScalar_iff_eq, ← leftScalarToCatCenterRingHom_apply,
    ← rightScalarToCatCenterRingHom_apply, map_zero, map_zero]

/-- In a preadditive monoidal category, central scalars are closed under addition. -/
theorem add {a b : End (𝟙_ C)} (ha : IsCentralScalar a) (hb : IsCentralScalar b) :
    IsCentralScalar (a + b) := by
  rw [isCentralScalar_iff_eq] at ha hb ⊢
  simp only [← leftScalarToCatCenterRingHom_apply, ← rightScalarToCatCenterRingHom_apply] at ha hb ⊢
  rw [map_add, map_add, ha, hb]

/-- In a preadditive monoidal category, central scalars are closed under negation. -/
theorem neg {a : End (𝟙_ C)} (ha : IsCentralScalar a) : IsCentralScalar (-a) := by
  rw [isCentralScalar_iff_eq] at ha ⊢
  simp only [← leftScalarToCatCenterRingHom_apply, ← rightScalarToCatCenterRingHom_apply] at ha ⊢
  rw [map_neg, map_neg, ha]

end Preadditive
end IsCentralScalar

variable (C) in
/-- The commutative submonoid `centralScalarSubmonoid C ≤ End (𝟙_ C)` of central scalars of a
monoidal category `C`, equal to the equalizer of `leftScalarToCatCenter` and
`rightScalarToCatCenter`. -/
@[expose] def centralScalarSubmonoid : Submonoid (End (𝟙_ C)) where
  carrier := {a | IsCentralScalar a}
  one_mem' := IsCentralScalar.one
  mul_mem' := IsCentralScalar.mul

/-- Explicit carrier characterization of `centralScalarSubmonoid C`. -/
theorem centralScalarSubmonoid_def (a : End (𝟙_ C)) :
    a ∈ centralScalarSubmonoid C ↔ IsCentralScalar a := Iff.rfl

/-- Membership in `centralScalarSubmonoid C` as agreement of left and right scalar embeddings. -/
@[simp, grind =]
theorem mem_centralScalarSubmonoid {a : End (𝟙_ C)} :
    a ∈ centralScalarSubmonoid C ↔ leftScalarToCatCenter a = rightScalarToCatCenter a :=
  isCentralScalar_iff_eq a

section Subring
variable [Preadditive C] [MonoidalPreadditive C]

variable (C) in
/-- In a preadditive monoidal category `C`, the central scalars form a commutative subring
`centralScalarSubring C ≤ End (𝟙_ C)`. -/
@[expose] def centralScalarSubring : Subring (End (𝟙_ C)) where
  __ := centralScalarSubmonoid C
  zero_mem' := IsCentralScalar.zero
  add_mem' := IsCentralScalar.add
  neg_mem' := IsCentralScalar.neg

/-- Explicit carrier characterization of `centralScalarSubring C`. -/
theorem centralScalarSubring_def (a : End (𝟙_ C)) :
    a ∈ centralScalarSubring C ↔ IsCentralScalar a := Iff.rfl

/-- Membership in `centralScalarSubring C` as agreement of left and right scalar embeddings. -/
@[simp, grind =]
theorem mem_centralScalarSubring {a : End (𝟙_ C)} :
    a ∈ centralScalarSubring C ↔ leftScalarToCatCenter a = rightScalarToCatCenter a :=
  isCentralScalar_iff_eq a

/-- The underlying submonoid of `centralScalarSubring C` is `centralScalarSubmonoid C`. -/
@[simp, grind =]
theorem centralScalarSubring_toSubmonoid :
    (centralScalarSubring C).toSubmonoid = centralScalarSubmonoid C := rfl

end Subring
section Braided
variable [BraidedCategory C]

/-- In a braided monoidal category `C`, the left and right scalar embeddings into `CatCenter C`
coincide (`leftScalarToCatCenter = rightScalarToCatCenter`). -/
theorem leftScalarToCatCenter_eq_rightScalarToCatCenter :
    leftScalarToCatCenter (C := C) = rightScalarToCatCenter (C := C) := by
  ext a X; exact TauCeti.leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom a.asHom X

/-- Every scalar in a braided monoidal category `C` is central. -/
theorem isCentralScalar_of_braided (a : End (𝟙_ C)) : IsCentralScalar a := by
  rw [isCentralScalar_iff_eq, leftScalarToCatCenter_eq_rightScalarToCatCenter]

/-- In a braided monoidal category `C`, the central scalar submonoid is all of `End (𝟙_ C)`. -/
@[simp, grind =]
theorem centralScalarSubmonoid_eq_top : centralScalarSubmonoid C = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ (centralScalarSubmonoid_def a).mpr (isCentralScalar_of_braided a)

/-- In a braided preadditive monoidal category `C`, the central scalar subring is all of
`End (𝟙_ C)`. -/
@[simp, grind =]
theorem centralScalarSubring_eq_top [Preadditive C] [MonoidalPreadditive C] :
    centralScalarSubring C = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ (centralScalarSubring_def a).mpr (isCentralScalar_of_braided a)

end Braided
section MonoidalTransport
section
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A strong monoidal functor `F : C ⥤ D` intertwines `leftScalarToCatCenter` and
`Functor.Monoidal.scalarMonoidHom F` at `F.obj X`. -/
theorem leftScalarToCatCenter_scalarMonoidHom_app (F : C ⥤ D) [F.Monoidal]
    (a : End (𝟙_ C)) (X : C) :
    (leftScalarToCatCenter (Functor.Monoidal.scalarMonoidHom F a)).app (F.obj X) =
      F.map ((leftScalarToCatCenter a).app X) := by
  simp only [leftScalarToCatCenter_apply_app, Functor.Monoidal.scalarMonoidHom_apply_asHom,
    comp_whiskerRight, Functor.OplaxMonoidal.left_unitality, Functor.LaxMonoidal.left_unitality,
    Category.assoc, F.map_comp]
  simp only [← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc]

/-- A strong monoidal functor `F : C ⥤ D` intertwines `rightScalarToCatCenter` and
`Functor.Monoidal.scalarMonoidHom F` at `F.obj X`. -/
theorem rightScalarToCatCenter_scalarMonoidHom_app (F : C ⥤ D) [F.Monoidal]
    (a : End (𝟙_ C)) (X : C) :
    (rightScalarToCatCenter (Functor.Monoidal.scalarMonoidHom F a)).app (F.obj X) =
      F.map ((rightScalarToCatCenter a).app X) := by
  simp only [rightScalarToCatCenter_apply_app, Functor.Monoidal.scalarMonoidHom_apply_asHom,
    whiskerLeft_comp, Functor.OplaxMonoidal.right_unitality, Functor.LaxMonoidal.right_unitality,
    Category.assoc, F.map_comp]
  simp only [← whiskerLeft_comp_assoc, Functor.Monoidal.η_ε, whiskerLeft_id, Category.id_comp,
    Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.δ_μ_assoc]

/-- Centrality of scalars is invariant under transport along a monoidal equivalence `e : C ≌ D`. -/
theorem isCentralScalar_scalarMulEquiv_iff (e : C ≌ D)
    [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] (a : End (𝟙_ C)) :
    IsCentralScalar (e.scalarMulEquiv a) ↔ IsCentralScalar a := by
  rw [isCentralScalar_iff_eq, isCentralScalar_iff_eq]
  refine ⟨fun h ↦ CatCenter.ext _ _ fun X ↦ ?_, fun h ↦ CatCenter.ext _ _ fun Y ↦ ?_⟩
  · have hFX := congrArg (fun z : CatCenter D ↦ e.inverse.map (z.app (e.functor.obj X))) h
    simp only [Equivalence.scalarMulEquiv_apply, leftScalarToCatCenter_scalarMonoidHom_app,
      rightScalarToCatCenter_scalarMonoidHom_app] at hFX
    exact e.functor.map_injective (e.inverse.map_injective (by simpa using hFX))
  · let φ : e.functor.obj (e.inverse.obj Y) ≅ Y := e.counitIso.app Y
    have hFY : (leftScalarToCatCenter (e.scalarMulEquiv a)).app (e.functor.obj (e.inverse.obj Y)) =
        (rightScalarToCatCenter (e.scalarMulEquiv a)).app (e.functor.obj (e.inverse.obj Y)) := by
      simp only [Equivalence.scalarMulEquiv_apply, leftScalarToCatCenter_scalarMonoidHom_app,
        rightScalarToCatCenter_scalarMonoidHom_app, h]
    rw [← cancel_epi φ.hom, (leftScalarToCatCenter _).naturality, hFY,
      ← (rightScalarToCatCenter _).naturality]

end

/-- Centrality of scalars is invariant under transport along an additive monoidal equivalence
`e : C ≌ D`. -/
theorem isCentralScalar_scalarRingEquiv_iff {D : Type u₂} [Category.{v₂} D] [Preadditive C]
    [Preadditive D] [MonoidalCategory D] (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] [e.functor.Additive] (a : End (𝟙_ C)) :
    IsCentralScalar (e.scalarRingEquiv a) ↔ IsCentralScalar a :=
  isCentralScalar_scalarMulEquiv_iff e a

end MonoidalTransport
end CentralScalars
end MonoidalCategory

namespace Center

section UnitEnd
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A scalar morphism `f : 𝟙_ C ⟶ 𝟙_ C` intertwines the canonical half-braiding
`λ_ U ≪≫ (ρ_ U).symm` of `𝟙_ (Center C)` at every `U : C` if and only if `End.of f` is a central
scalar of `C`. -/
theorem unit_comm_iff_isCentralScalar (f : 𝟙_ C ⟶ 𝟙_ C) :
    (∀ U : C, f ▷ U ≫ ((𝟙_ (Center C)).2.β U).hom = ((𝟙_ (Center C)).2.β U).hom ≫ U ◁ f) ↔
      IsCentralScalar (End.of f) := by
  rw [isCentralScalar_def]
  refine forall_congr' fun U ↦ ?_
  rw [TauCeti.circlesCommuteAt_iff]
  simp only [tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · have hU' : ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ f = f ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := hU.symm
    calc
      (ρ_ U).inv ≫ U ◁ f ≫ (ρ_ U).hom
        = (λ_ U).inv ≫ (((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ f) ≫ (ρ_ U).hom := by simp
      _ = (λ_ U).inv ≫ (f ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) ≫ (ρ_ U).hom := by rw [hU']
      _ = (λ_ U).inv ≫ f ▷ U ≫ (λ_ U).hom := by simp
  · calc
      f ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv
        = (λ_ U).hom ≫ ((λ_ U).inv ≫ f ▷ U ≫ (λ_ U).hom) ≫ (ρ_ U).inv := by simp
      _ = (λ_ U).hom ≫ ((ρ_ U).inv ≫ U ◁ f ≫ (ρ_ U).hom) ≫ (ρ_ U).inv := by rw [← hU]
      _ = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ f := by simp

variable (C) in
/-- Forgetting the half-braiding identifies unit endomorphisms `End (𝟙_ (Center C))` of the Drinfeld
center `Center C` with `centralScalarSubmonoid C`. -/
@[expose] noncomputable def unitEndMulEquiv : End (𝟙_ (Center C)) ≃* centralScalarSubmonoid C where
  toFun φ := ⟨End.of φ.asHom.f,
    (centralScalarSubmonoid_def (End.of φ.asHom.f)).mpr
      ((unit_comm_iff_isCentralScalar φ.asHom.f).mp φ.asHom.comm)⟩
  invFun a :=
    End.of (Hom.mk a.val.asHom ((unit_comm_iff_isCentralScalar a.val.asHom).mpr a.property))
  left_inv _ := End.ext (Center.ext _ _ rfl)
  right_inv _ := Subtype.ext (End.ext rfl)
  map_mul' _ _ := Subtype.ext (End.ext rfl)

/-- Explicit formula for `unitEndMulEquiv C` on `φ : End (𝟙_ (Center C))`. -/
@[simp, grind =]
theorem unitEndMulEquiv_apply (φ : End (𝟙_ (Center C))) :
    (unitEndMulEquiv C φ : End (𝟙_ C)) = End.of φ.asHom.f := rfl

/-- Underlying morphism of `(unitEndMulEquiv C).symm a` is `(a : End (𝟙_ C)).asHom`. -/
@[simp, grind =]
theorem unitEndMulEquiv_symm_apply (a : centralScalarSubmonoid C) :
    ((unitEndMulEquiv C).symm a).asHom.f = (a : End (𝟙_ C)).asHom := rfl

section Preadditive
variable [Preadditive C] [MonoidalPreadditive C]

variable (C) in
/-- When `C` is preadditive monoidal, forgetting the half-braiding identifies the unit endomorphism
ring `End (𝟙_ (Center C))` of the Drinfeld center with `centralScalarSubring C`. -/
@[expose] noncomputable def unitEndRingEquiv : End (𝟙_ (Center C)) ≃+* centralScalarSubring C where
  __ := unitEndMulEquiv C
  map_add' _ _ := Subtype.ext (End.ext rfl)

/-- Explicit formula for `unitEndRingEquiv C` on `φ : End (𝟙_ (Center C))`. -/
@[simp, grind =]
theorem unitEndRingEquiv_apply (φ : End (𝟙_ (Center C))) :
    (unitEndRingEquiv C φ : End (𝟙_ C)) = End.of φ.asHom.f := rfl

/-- Underlying morphism of `(unitEndRingEquiv C).symm a` is `(a : End (𝟙_ C)).asHom`. -/
@[simp, grind =]
theorem unitEndRingEquiv_symm_apply (a : centralScalarSubring C) :
    ((unitEndRingEquiv C).symm a).asHom.f = (a : End (𝟙_ C)).asHom := rfl

end Preadditive
end UnitEnd
end Center

/-! ### 4. Concrete separation witnesses -/

namespace MonoidalCategory

section EndofunctorSeparation
attribute [local instance] endofunctorMonoidalCategory

/-- The scalar `s : End (𝟙_ (SingleObj ℤˣ ⥤ SingleObj ℤˣ))` on the composition monoidal category of
endofunctors of `SingleObj ℤˣ` whose component at the unique object is `(-1 : ℤˣ)`. -/
@[expose] def negOneEndofunctorScalar : End (𝟙_ (SingleObj ℤˣ ⥤ SingleObj ℤˣ)) :=
  End.of
    { app := fun _ ↦ (-1 : ℤˣ)
      naturality := fun _ _ u ↦ by
        change u ≫ (-1 : ℤˣ) = (-1 : ℤˣ) ≫ u
        exact mul_comm (-1 : ℤˣ) u }

/-- Explicit natural-transformation component of `negOneEndofunctorScalar`. -/
@[simp, grind =]
theorem negOneEndofunctorScalar_asHom_app (x : SingleObj ℤˣ) :
    negOneEndofunctorScalar.asHom.app x = (-1 : ℤˣ) := rfl

/-- The scalar `negOneEndofunctorScalar` is distinct from `1`. -/
theorem negOneEndofunctorScalar_ne_one : negOneEndofunctorScalar ≠ 1 := fun h ↦
  absurd (congrArg (fun s : End (𝟙_ (SingleObj ℤˣ ⥤ SingleObj ℤˣ)) ↦
    (s.asHom.app (SingleObj.star ℤˣ)).val) h) (by decide)

/-- The scalar monoid `End (𝟙_ (SingleObj ℤˣ ⥤ SingleObj ℤˣ))` of the composition monoidal category
of endofunctors of `SingleObj ℤˣ` is nontrivial. -/
scoped instance instNontrivialEndUnitSingleObjIntUnits :
    Nontrivial (End (𝟙_ (SingleObj ℤˣ ⥤ SingleObj ℤˣ))) :=
  ⟨⟨negOneEndofunctorScalar, 1, negOneEndofunctorScalar_ne_one⟩⟩

/-- The trivial constant endofunctor of `SingleObj ℤˣ` sending every morphism to `(1 : ℤˣ)`. -/
@[expose] def trivialEndofunctorIntUnits : SingleObj ℤˣ ⥤ SingleObj ℤˣ := (1 : ℤˣ →* ℤˣ).toFunctor

/-- Explicit definition of `trivialEndofunctorIntUnits` as `(1 : ℤˣ →* ℤˣ).toFunctor`. -/
theorem trivialEndofunctorIntUnits_def :
    trivialEndofunctorIntUnits = (1 : ℤˣ →* ℤˣ).toFunctor := rfl

/-- Object action of `trivialEndofunctorIntUnits` fixes every object of `SingleObj ℤˣ`. -/
@[simp, grind =]
theorem trivialEndofunctorIntUnits_obj (x : SingleObj ℤˣ) :
    trivialEndofunctorIntUnits.obj x = x := rfl

/-- Morphism action of `trivialEndofunctorIntUnits` sends every morphism to `(1 : ℤˣ)`. -/
@[simp, grind =]
theorem trivialEndofunctorIntUnits_map {x y : SingleObj ℤˣ} (u : x ⟶ y) :
    trivialEndofunctorIntUnits.map u = (1 : ℤˣ) := rfl

/-- On `SingleObj ℤˣ ⥤ SingleObj ℤˣ`, the left and right Bernstein center embeddings disagree at
`negOneEndofunctorScalar`. -/
theorem leftScalarToCatCenter_negOne_ne_rightScalarToCatCenter :
    leftScalarToCatCenter negOneEndofunctorScalar ≠
      rightScalarToCatCenter negOneEndofunctorScalar := fun h ↦ by
  have happ := congrArg (fun z : CatCenter (SingleObj ℤˣ ⥤ SingleObj ℤˣ) ↦
    (z.app trivialEndofunctorIntUnits).app (SingleObj.star ℤˣ)) h
  simp only [leftScalarToCatCenter_apply_app, rightScalarToCatCenter_apply_app,
    endofunctorMonoidalCategory_leftUnitor_inv_app, endofunctorMonoidalCategory_whiskerRight_app,
    endofunctorMonoidalCategory_leftUnitor_hom_app, endofunctorMonoidalCategory_rightUnitor_inv_app,
    endofunctorMonoidalCategory_whiskerLeft_app, endofunctorMonoidalCategory_rightUnitor_hom_app,
    NatTrans.comp_app, trivialEndofunctorIntUnits_obj, trivialEndofunctorIntUnits_map,
    negOneEndofunctorScalar_asHom_app, SingleObj.id_as_one, SingleObj.comp_as_mul, mul_one] at happ
  exact absurd (congrArg Units.val happ) (by decide)

/-- The scalar `negOneEndofunctorScalar` on `SingleObj ℤˣ ⥤ SingleObj ℤˣ` is not central. -/
theorem not_isCentralScalar_negOneEndofunctorScalar :
    ¬ IsCentralScalar negOneEndofunctorScalar := by
  rw [isCentralScalar_iff_eq]; exact leftScalarToCatCenter_negOne_ne_rightScalarToCatCenter

/-- The central scalar submonoid of `SingleObj ℤˣ ⥤ SingleObj ℤˣ` is strictly smaller than `⊤`. -/
theorem centralScalarSubmonoid_singleObj_intUnits_ne_top :
    centralScalarSubmonoid (SingleObj ℤˣ ⥤ SingleObj ℤˣ) ≠ ⊤ := fun h ↦
  not_isCentralScalar_negOneEndofunctorScalar <|
    (centralScalarSubmonoid_def _).mp (h.symm ▸ Submonoid.mem_top negOneEndofunctorScalar)

end EndofunctorSeparation
end MonoidalCategory

namespace CatCenter

section ActionSeparation

/-- The central involution `z : CatCenter (Action (Type u) (Multiplicative (ZMod 2)))` acting on
every `Multiplicative (ZMod 2)`-set by `Multiplicative.ofAdd (1 : ZMod 2)`. -/
@[expose] def actionZModTwoFlip : CatCenter (Action (Type u) (Multiplicative (ZMod 2))) :=
  End.of
    { app := fun X ↦
        { hom := (X.ρ (Multiplicative.ofAdd (1 : ZMod 2))).asHom
          comm := fun h ↦ by
            have hcomm : X.ρ (Multiplicative.ofAdd (1 : ZMod 2)) * X.ρ h =
                X.ρ h * X.ρ (Multiplicative.ofAdd (1 : ZMod 2)) := by
              rw [← map_mul, ← map_mul, mul_comm]
            exact congrArg End.asHom hcomm }
      naturality := fun {X Y} φ ↦
        Action.hom_ext _ _ (φ.comm (Multiplicative.ofAdd (1 : ZMod 2))).symm }

/-- Explicit underlying morphism of `actionZModTwoFlip.app X`. -/
@[simp, grind =]
theorem actionZModTwoFlip_app_hom (X : Action (Type u) (Multiplicative (ZMod 2))) :
    (actionZModTwoFlip.app X).hom = (X.ρ (Multiplicative.ofAdd (1 : ZMod 2))).asHom := rfl

/-- `actionZModTwoFlip` acts nontrivially on the universe-lifted regular
`Multiplicative (ZMod 2)`-set and is therefore distinct from `1`. -/
theorem actionZModTwoFlip_ne_one : actionZModTwoFlip.{u} ≠ 1 := fun h ↦ by
  let reg : Action (Type u) (Multiplicative (ZMod 2)) :=
    { V := ULift.{u} (Multiplicative (ZMod 2))
      ρ :=
        { toFun := fun g ↦ End.of (TypeCat.ofHom fun x ↦ ULift.up (g * x.down))
          map_one' := End.ext <| by ext x; simp
          map_mul' := fun g₁ g₂ ↦ End.ext <| by ext x; simp [mul_assoc] } }
  have heval := congrArg (fun z : CatCenter (Action (Type u) (Multiplicative (ZMod 2))) ↦
    ((z.app reg).hom (ULift.up (Multiplicative.ofAdd (0 : ZMod 2)))).down) h
  simp only [actionZModTwoFlip_app_hom, app_one, Action.id_hom] at heval
  have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 0 = Multiplicative.ofAdd 0 :=
    heval
  exact absurd (by simpa using congrArg Multiplicative.toAdd hmul : (1 : ZMod 2) = 0) (by decide)

/-- The Bernstein center `CatCenter (Action (Type u) (Multiplicative (ZMod 2)))` is nontrivial. -/
scoped instance instNontrivialActionZModTwo :
    Nontrivial (CatCenter (Action (Type u) (Multiplicative (ZMod 2)))) :=
  ⟨⟨actionZModTwoFlip.{u}, 1, actionZModTwoFlip_ne_one.{u}⟩⟩

/-- Unit evaluation maps `actionZModTwoFlip` to `1` since the tensor unit is a singleton. -/
@[simp, grind =]
theorem evalUnit_actionZModTwoFlip :
    evalUnit (Action (Type u) (Multiplicative (ZMod 2))) actionZModTwoFlip.{u} = 1 := by
  ext; simp

/-- On the Cartesian monoidal category `Action (Type u) (Multiplicative (ZMod 2))`, Bernstein unit
evaluation `CatCenter.evalUnit` is not injective. -/
theorem not_injective_evalUnit_action_zmod_two :
    ¬ Function.Injective (evalUnit (Action (Type u) (Multiplicative (ZMod 2)))) := fun hinj ↦
  actionZModTwoFlip_ne_one.{u} <| hinj <| by rw [evalUnit_actionZModTwoFlip, map_one]

end ActionSeparation
end CatCenter

end CategoryTheory
