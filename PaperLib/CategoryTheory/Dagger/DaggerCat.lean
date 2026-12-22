module

public import PaperLib.CategoryTheory.Dagger.StrictIso

/-!
# The Category of Dagger Categories

This module constructs the bundled category `CategoryTheory.DaggerCat` of dagger categories and
dagger functors, together with its strict dagger isomorphism bridges, forgetful functor to `Cat`,
opposite dagger-category endofunctor, canonical self-duality isomorphism, and a concrete witness
showing that the forgetful functor to `Cat` is faithful but not full.

## Main declarations

- `CategoryTheory.DaggerCat`, `CategoryTheory.DaggerCat.of`, `CategoryTheory.DaggerCat.Hom`,
  `CategoryTheory.DaggerCat.homOfFunctor`, `CategoryTheory.DaggerCat.homOfDaggerFunctor`,
  `CategoryTheory.DaggerCat.category`, `CategoryTheory.DaggerCat.equivFunctor`.
- `CategoryTheory.DaggerCat.toStrictDaggerIso`, `CategoryTheory.DaggerCat.ofStrictDaggerIso`.
- `CategoryTheory.DaggerCat.forgetToCat`, `CategoryTheory.DaggerCat.forgetToCat_faithful`,
  `CategoryTheory.DaggerCat.opFunctor`, `CategoryTheory.DaggerCat.selfDualityIso`.
- `CategoryTheory.DaggerCat.not_full_forgetToCat`.

## References

* Jean-Simon Pacaud Lemay, *Characterizing (Co)Free Dagger Categories*, arXiv:2609.14285 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open Opposite

namespace CategoryTheory

/-- The bundled category of dagger categories and dagger functors. -/
structure DaggerCat : Type (max (u + 1) (v + 1)) where
  /-- The underlying category carrier type. -/
  α : Type u
  /-- The dagger category structure on `α`. -/
  [str : DaggerCategory.{v} α]

namespace DaggerCat

/-- Coerce a bundled `DaggerCat` object to its underlying type. -/
instance : CoeSort DaggerCat.{v, u} (Type u) := ⟨DaggerCat.α⟩

/-- Expose the `DaggerCategory` instance on the coerced carrier of `C : DaggerCat`. -/
instance strInst (C : DaggerCat.{v, u}) : DaggerCategory.{v} C := C.str

/-- Bundle a type equipped with `DaggerCategory` as an object of `DaggerCat`. -/
@[expose, implicit_reducible]
def of (C : Type u) [DaggerCategory.{v} C] : DaggerCat.{v, u} := ⟨C⟩

/-- Default inhabitant of `DaggerCat`, backed by the empty dagger category on `PEmpty`. -/
instance : Inhabited DaggerCat.{v, u} :=
  let instCat : Category.{v} PEmpty.{u + 1} :=
    { Hom _ _ := PEmpty.{v + 1}
      id x := x.elim
      comp f _ := f.elim
      id_comp f := f.elim
      comp_id f := f.elim
      assoc f _ _ := f.elim }
  let instDag : DaggerCategory.{v} PEmpty.{u + 1} :=
    { toCategory := instCat
      dagger f := f.elim
      dagger_id x := x.elim
      dagger_comp f _ := f.elim
      dagger_dagger f := f.elim }
  ⟨@DaggerCat.of PEmpty.{u + 1} instDag⟩

/-- Re-bundling the coerced carrier of `C : DaggerCat` recovers `C`. -/
@[simp]
theorem coe_of (C : DaggerCat.{v, u}) : of C = C := by rfl

/-- The `.α` field of `DaggerCat.of C` is `C`. -/
@[simp, grind =]
theorem alpha_of (C : Type u) [DaggerCategory.{v} C] : (of C).α = C := by rfl

/-- Morphisms in `DaggerCat` are dagger functors between the underlying dagger categories. -/
@[ext]
structure Hom (C D : DaggerCat.{v, u}) where
  ofFunctor ::
  /-- The underlying functor of a morphism in `DaggerCat`. -/
  toFunctor : C ⥤ D
  /-- Witness that `toFunctor` preserves daggers. -/
  isDagger : toFunctor.IsDagger

/-- Quiver structure on `DaggerCat` with dagger functors as morphisms. -/
instance : Quiver DaggerCat.{v, u} where
  Hom C D := Hom C D

/-- Package a functor `F : C ⥤ D` carrying `[F.IsDagger]` as a morphism `of C ⟶ of D`. -/
@[expose]
def homOfFunctor {C D : Type u} [DaggerCategory.{v} C] [DaggerCategory.{v} D]
    (F : C ⥤ D) [hF : F.IsDagger] : of C ⟶ of D :=
  ⟨F, hF⟩

/-- Package a bundled `DaggerFunctor C D` as a morphism `of C ⟶ of D` in `DaggerCat`. -/
def homOfDaggerFunctor {C D : Type u} [DaggerCategory.{v} C] [DaggerCategory.{v} D]
    (F : DaggerFunctor C D) : of C ⟶ of D :=
  homOfFunctor F.toFunctor

/-- Definitional formula for `DaggerCat.homOfDaggerFunctor`. -/
theorem homOfDaggerFunctor_def {C D : Type u} [DaggerCategory.{v} C] [DaggerCategory.{v} D]
    (F : DaggerFunctor C D) :
    homOfDaggerFunctor F = homOfFunctor F.toFunctor := by rfl

/-- Two morphisms in `DaggerCat` are equal when their underlying functors coincide. -/
@[ext]
theorem ext {C D : DaggerCat.{v, u}} {F G : C ⟶ D} (h : F.toFunctor = G.toFunctor) : F = G :=
  Hom.ext h

/-- The underlying functor of a morphism in `DaggerCat` carries a `Functor.IsDagger`
instance. -/
instance instIsDaggerToFunctor {C D : DaggerCat.{v, u}} (F : C ⟶ D) :
    F.toFunctor.IsDagger :=
  F.isDagger

/-- Large category structure on `DaggerCat`, inheriting identity and composition from `Cat`. -/
instance category : LargeCategory.{max v u} DaggerCat.{v, u} where
  id C := ⟨𝟭 C, inferInstance⟩
  comp F G := ⟨F.toFunctor ⋙ G.toFunctor, Functor.IsDagger.comp F.toFunctor G.toFunctor⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

/-- The underlying functor of `𝟙 C` in `DaggerCat` is `𝟭 C`. -/
@[simp, grind =]
theorem id_toFunctor (C : DaggerCat.{v, u}) : (𝟙 C : C ⟶ C).toFunctor = 𝟭 C := by rfl

/-- The underlying functor of `F ≫ G` in `DaggerCat` is `F.toFunctor ⋙ G.toFunctor`. -/
@[simp, grind =]
theorem comp_toFunctor {C D E : DaggerCat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor := by rfl

/-- Extracting `.toFunctor` from `homOfFunctor F` recovers `F`. -/
@[simp, grind =]
theorem homOfFunctor_toFunctor {C D : Type u} [DaggerCategory.{v} C] [DaggerCategory.{v} D]
    (F : C ⥤ D) [F.IsDagger] : (homOfFunctor F).toFunctor = F := by rfl

/-- Extracting `.toFunctor` from `homOfDaggerFunctor F` recovers `F.toFunctor`. -/
@[simp, grind =]
theorem homOfDaggerFunctor_toFunctor {C D : Type u} [DaggerCategory.{v} C]
    [DaggerCategory.{v} D] (F : DaggerFunctor C D) :
    (homOfDaggerFunctor F).toFunctor = F.toFunctor := by rfl

/-- `homOfFunctor` sends `𝟭 C` to `𝟙 (of C)`. -/
@[simp]
theorem homOfFunctor_id (C : Type u) [DaggerCategory.{v} C] :
    homOfFunctor (𝟭 C) = 𝟙 (of C) := by rfl

/-- `homOfFunctor` preserves functor composition. -/
@[simp]
theorem homOfFunctor_comp {C D E : Type u} [DaggerCategory.{v} C] [DaggerCategory.{v} D]
    [DaggerCategory.{v} E] (F : C ⥤ D) (G : D ⥤ E) [F.IsDagger] [G.IsDagger] :
    homOfFunctor (F ⋙ G) = homOfFunctor F ≫ homOfFunctor G := by rfl

/-- `homOfDaggerFunctor` sends `DaggerFunctor.id C` to `𝟙 (of C)`. -/
@[simp]
theorem homOfDaggerFunctor_id (C : Type u) [DaggerCategory.{v} C] :
    homOfDaggerFunctor (DaggerFunctor.id C) = 𝟙 (of C) := by rfl

/-- `homOfDaggerFunctor` preserves `DaggerFunctor` composition. -/
@[simp]
theorem homOfDaggerFunctor_comp {C D E : Type u} [DaggerCategory.{v} C]
    [DaggerCategory.{v} D] [DaggerCategory.{v} E]
    (F : DaggerFunctor C D) (G : DaggerFunctor D E) :
    homOfDaggerFunctor (F.comp G) = homOfDaggerFunctor F ≫ homOfDaggerFunctor G := by rfl

/-- Equivalence between dagger functors `C ⥤ D` and morphisms `of C ⟶ of D` in `DaggerCat`. -/
def equivFunctor (C D : Type u) [DaggerCategory.{v} C] [DaggerCategory.{v} D] :
    { F : C ⥤ D // F.IsDagger } ≃ (of C ⟶ of D) where
  toFun F := let _ := F.property; homOfFunctor F.val
  invFun F := ⟨F.toFunctor, F.isDagger⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `DaggerCat.equivFunctor`. -/
@[simp]
theorem equivFunctor_apply {C D : Type u} [DaggerCategory.{v} C] [DaggerCategory.{v} D]
    (F : { F : C ⥤ D // F.IsDagger }) :
    equivFunctor C D F = let _ := F.property; homOfFunctor F.val := by rfl

/-- Inverse evaluation of `DaggerCat.equivFunctor`. -/
@[simp]
theorem equivFunctor_symm_apply {C D : Type u} [DaggerCategory.{v} C] [DaggerCategory.{v} D]
    (F : of C ⟶ of D) :
    (equivFunctor C D).symm F = ⟨F.toFunctor, F.isDagger⟩ := by rfl

section StrictIso

variable {C D : Type u} [DaggerCategory.{v} C] [DaggerCategory.{v} D]

/-- Convert an isomorphism `of C ≅ of D` in `DaggerCat` into a `StrictDaggerIso C D`. -/
def toStrictDaggerIso (e : of C ≅ of D) : StrictDaggerIso C D where
  hom := e.hom.toFunctor
  inv := e.inv.toFunctor
  hom_inv_id := congrArg Hom.toFunctor e.hom_inv_id
  inv_hom_id := congrArg Hom.toFunctor e.inv_hom_id
  isDagger_hom := e.hom.isDagger

/-- Convert a `StrictDaggerIso C D` into an isomorphism `of C ≅ of D` in `DaggerCat`. -/
def ofStrictDaggerIso (e : StrictDaggerIso C D) : of C ≅ of D where
  hom := let _ := e.isDagger_hom; homOfFunctor e.hom
  inv := let _ := e.inv_isDagger; homOfFunctor e.inv
  hom_inv_id := ext e.hom_inv_id
  inv_hom_id := ext e.inv_hom_id

/-- The forward functor of `toStrictDaggerIso e` is `e.hom.toFunctor`. -/
@[simp]
theorem toStrictDaggerIso_hom (e : of C ≅ of D) :
    (toStrictDaggerIso e).hom = e.hom.toFunctor := by rfl

/-- The inverse functor of `toStrictDaggerIso e` is `e.inv.toFunctor`. -/
@[simp]
theorem toStrictDaggerIso_inv (e : of C ≅ of D) :
    (toStrictDaggerIso e).inv = e.inv.toFunctor := by rfl

/-- The underlying functor of `(ofStrictDaggerIso e).hom` is `e.hom`. -/
@[simp]
theorem ofStrictDaggerIso_hom_toFunctor (e : StrictDaggerIso C D) :
    (ofStrictDaggerIso e).hom.toFunctor = e.hom := by rfl

/-- The underlying functor of `(ofStrictDaggerIso e).inv` is `e.inv`. -/
@[simp]
theorem ofStrictDaggerIso_inv_toFunctor (e : StrictDaggerIso C D) :
    (ofStrictDaggerIso e).inv.toFunctor = e.inv := by rfl

/-- `toStrictDaggerIso` is left inverse to `ofStrictDaggerIso`. -/
@[simp]
theorem toStrictDaggerIso_ofStrictDaggerIso (e : StrictDaggerIso C D) :
    toStrictDaggerIso (ofStrictDaggerIso e) = e :=
  StrictDaggerIso.ext rfl rfl

/-- `ofStrictDaggerIso` is left inverse to `toStrictDaggerIso`. -/
@[simp]
theorem ofStrictDaggerIso_toStrictDaggerIso (e : of C ≅ of D) :
    ofStrictDaggerIso (toStrictDaggerIso e) = e :=
  Iso.ext (ext rfl)

/-- `toStrictDaggerIso` sends `Iso.refl (of C)` to `StrictDaggerIso.refl C`. -/
@[simp]
theorem toStrictDaggerIso_refl (C : Type u) [DaggerCategory.{v} C] :
    toStrictDaggerIso (Iso.refl (of C)) = StrictDaggerIso.refl C :=
  StrictDaggerIso.ext (by simp; rfl) (by simp; rfl)

/-- `toStrictDaggerIso` commutes with symmetry. -/
@[simp]
theorem toStrictDaggerIso_symm (e : of C ≅ of D) :
    toStrictDaggerIso e.symm = (toStrictDaggerIso e).symm :=
  StrictDaggerIso.ext (by simp) (by simp)

/-- `toStrictDaggerIso` preserves composition of isomorphisms. -/
@[simp]
theorem toStrictDaggerIso_trans {E : Type u} [DaggerCategory.{v} E]
    (e₁ : of C ≅ of D) (e₂ : of D ≅ of E) :
    toStrictDaggerIso (e₁ ≪≫ e₂) = (toStrictDaggerIso e₁).trans (toStrictDaggerIso e₂) :=
  StrictDaggerIso.ext (by simp) (by simp)

/-- `ofStrictDaggerIso` sends `StrictDaggerIso.refl C` to `Iso.refl (of C)`. -/
@[simp]
theorem ofStrictDaggerIso_refl (C : Type u) [DaggerCategory.{v} C] :
    ofStrictDaggerIso (StrictDaggerIso.refl C) = Iso.refl (of C) :=
  Iso.ext (ext (by simp; rfl))

/-- `ofStrictDaggerIso` commutes with symmetry. -/
@[simp]
theorem ofStrictDaggerIso_symm (e : StrictDaggerIso C D) :
    ofStrictDaggerIso e.symm = (ofStrictDaggerIso e).symm :=
  Iso.ext (ext (by simp))

/-- `ofStrictDaggerIso` preserves composition of strict dagger isomorphisms. -/
@[simp]
theorem ofStrictDaggerIso_trans {E : Type u} [DaggerCategory.{v} E]
    (e₁ : StrictDaggerIso C D) (e₂ : StrictDaggerIso D E) :
    ofStrictDaggerIso (e₁.trans e₂) = ofStrictDaggerIso e₁ ≪≫ ofStrictDaggerIso e₂ :=
  Iso.ext (ext (by simp))

end StrictIso

section Functors

/-- Forgetful functor from `DaggerCat` to `Cat`, forgetting the dagger involution. -/
@[expose]
def forgetToCat : DaggerCat.{v, u} ⥤ Cat.{v, u} where
  obj D := Cat.of D
  map F := F.toFunctor.toCatHom
  map_id _ := Cat.ext rfl
  map_comp _ _ := Cat.ext rfl

/-- Object action of `DaggerCat.forgetToCat`. -/
@[simp, grind =]
theorem forgetToCat_obj (D : DaggerCat.{v, u}) : forgetToCat.obj D = Cat.of D := by rfl

/-- Morphism action of `DaggerCat.forgetToCat` on underlying functors. -/
@[simp, grind =]
theorem forgetToCat_map_toFunctor {C D : DaggerCat.{v, u}} (F : C ⟶ D) :
    (forgetToCat.map F).toFunctor = F.toFunctor := by rfl

/-- `DaggerCat.forgetToCat` is faithful. -/
instance forgetToCat_faithful : forgetToCat.{v, u}.Faithful where
  map_injective h := ext (congrArg Cat.Hom.toFunctor h)

/-- Opposite endofunctor on `DaggerCat` sending `D` to `of Dᵒᵖ` and `F` to `F.toFunctor.op`. -/
@[expose]
def opFunctor : DaggerCat.{v, u} ⥤ DaggerCat.{v, u} where
  obj D := of Dᵒᵖ
  map F := homOfFunctor F.toFunctor.op
  map_id _ := ext rfl
  map_comp _ _ := ext rfl

/-- Object action of `DaggerCat.opFunctor`. -/
@[simp, grind =]
theorem opFunctor_obj (D : DaggerCat.{v, u}) : opFunctor.obj D = of Dᵒᵖ := by rfl

/-- Morphism action of `DaggerCat.opFunctor` on underlying functors. -/
@[simp, grind =]
theorem opFunctor_map_toFunctor {C D : DaggerCat.{v, u}} (F : C ⟶ D) :
    (opFunctor.map F).toFunctor = F.toFunctor.op := by rfl

/-- Canonical self-duality isomorphism `of C ≅ of Cᵒᵖ` in `DaggerCat`. -/
def selfDualityIso (C : Type u) [DaggerCategory.{v} C] : of C ≅ of Cᵒᵖ where
  hom := homOfFunctor (DaggerCategory.daggerFunctor C)
  inv := homOfFunctor (DaggerCategory.daggerOppositeFunctor C)
  hom_inv_id := ext (DaggerCategory.daggerFunctor_comp_daggerOppositeFunctor C)
  inv_hom_id := ext (DaggerCategory.daggerOppositeFunctor_comp_daggerFunctor C)

/-- Forward morphism of `DaggerCat.selfDualityIso`. -/
@[simp]
theorem selfDualityIso_hom (C : Type u) [DaggerCategory.{v} C] :
    (selfDualityIso C).hom = homOfFunctor (DaggerCategory.daggerFunctor C) := by rfl

/-- Inverse morphism of `DaggerCat.selfDualityIso`. -/
@[simp]
theorem selfDualityIso_inv (C : Type u) [DaggerCategory.{v} C] :
    (selfDualityIso C).inv = homOfFunctor (DaggerCategory.daggerOppositeFunctor C) := by rfl

end Functors

section SeparatingWitness

@[instance_reducible]
private def swapStarMulIntProd : StarMul (Multiplicative (ℤ × ℤ)) where
  star x := Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)
  star_involutive _ := rfl
  star_mul x y := by
    apply Multiplicative.toAdd.injective
    ext <;> dsimp <;> omega

private def projFstMonoidHom :
    Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (x.toAdd.1, 0)
  map_one' := rfl
  map_mul' _ _ := by
    apply Multiplicative.toAdd.injective
    ext <;> simp

/-- `DaggerCat.forgetToCat` is not full: on the single-object dagger category over
`Multiplicative (ℤ × ℤ)` with coordinate-swap involution `(a, b)⋆ = (b, a)`, the functor induced
by `(a, b) ↦ (a, 0)` does not commute with `dagger`. -/
theorem not_full_forgetToCat : ¬ forgetToCat.{0, 0}.Full := by
  intro hfull
  let _ : StarMul (Multiplicative (ℤ × ℤ)) := swapStarMulIntProd
  let _ : DaggerCategory.{0} (SingleObj (Multiplicative (ℤ × ℤ))) :=
    DaggerCategory.ofStarMonoid (Multiplicative (ℤ × ℤ))
  let F : SingleObj (Multiplicative (ℤ × ℤ)) ⥤ SingleObj (Multiplicative (ℤ × ℤ)) :=
    SingleObj.mapHom (Multiplicative (ℤ × ℤ)) (Multiplicative (ℤ × ℤ)) projFstMonoidHom
  obtain ⟨G, hG⟩ := hfull.map_surjective (X := of (SingleObj (Multiplicative (ℤ × ℤ))))
    (Y := of (SingleObj (Multiplicative (ℤ × ℤ)))) F.toCatHom
  have hGF : G.toFunctor = F :=
    (forgetToCat_map_toFunctor G).symm.trans (congrArg Cat.Hom.toFunctor hG)
  let f : SingleObj.star (Multiplicative (ℤ × ℤ)) ⟶
      SingleObj.star (Multiplicative (ℤ × ℤ)) := Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))
  have hdag := G.isDagger.map_dagger f
  rw [hGF] at hdag
  have hval := congrArg (fun x : Multiplicative (ℤ × ℤ) ↦ x.toAdd.1) hdag
  change (1 : ℤ) = 0 at hval
  exact one_ne_zero hval

end SeparatingWitness

end DaggerCat

end CategoryTheory
