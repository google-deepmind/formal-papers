module

public import PaperLib.CategoryTheory.Dagger.Involutive

/-!
# Involutive Functors, Achiral Transformations, and the Tethering Cube

This module develops involutive functors (`CategoryTheory.InvolutiveFunctor`) and achiral
transformations (`CategoryTheory.AchiralTrans`) between achiral involutive categories, together
with their strict dagger functor specialization (`Functor.IsDagger`, `DaggerFunctor`), the
three-dimensional tethering cube, split monicity and invertibility criteria for achiral
transformations, and achiral naturality of the involutor.

## Main declarations

- `CategoryTheory.InvolutiveFunctor`, `CategoryTheory.InvolutiveFunctor.preservatorIso`,
  `CategoryTheory.InvolutiveFunctor.id`, `CategoryTheory.InvolutiveFunctor.comp`: involutive
  functors `(F, γ)` between involutive categories, identity, and strictly associative horizontal
  composition.
- `CategoryTheory.InvolutiveFunctor.ofDaggerFunctor`,
  `CategoryTheory.DaggerFunctor.toInvolutiveFunctor`,
  `CategoryTheory.Functor.IsDagger.of_involutiveFunctor`: bridge between strict dagger functors
  (`Functor.IsDagger`, `DaggerFunctor`) and involutive functors with identity preservator.
- `CategoryTheory.InvolutiveCategory.daggerFunctor`,
  `CategoryTheory.InvolutiveCategory.daggerOpFunctor`,
  `CategoryTheory.InvolutiveCategory.doubleDaggerFunctor`: canonical involutive functors induced
  by `InvolutiveCategory.dagger` and `dagger.rightOp ⋙ dagger`.
- `CategoryTheory.AchiralTrans`, `CategoryTheory.AchiralTrans.tether`,
  `CategoryTheory.AchiralTrans.ofTether`, `CategoryTheory.achiralTrans_tether_iff`,
  `CategoryTheory.InvolutiveFunctor.instCategory`: achiral transformations via `bottom_sq` and
  `right_sq` of the tethering cube, equivalence with componentwise tethering, category structure,
  and whiskering.
- `CategoryTheory.AchiralTrans.retractionApp`, `CategoryTheory.AchiralTrans.isSplitMono_app`,
  `CategoryTheory.AchiralTrans.IsDualTethered`,
  `CategoryTheory.AchiralTrans.isIso_iff_forall_isSplitEpi`,
  `CategoryTheory.AchiralTrans.isIso_iff_dualTether`,
  `CategoryTheory.achiralTrans_dagger_isometry`: split monicity, invertibility criteria, and
  dagger-isometry specialization.
- `CategoryTheory.InvolutiveCategory.involutorTrans`,
  `CategoryTheory.InvolutiveCategory.isIso_involutorTrans`: achiral naturality and invertibility
  of the involutor `𝟭 C ≅ dagger.rightOp ⋙ dagger`.

## References

* Robin Cockett, Durgesh Kumar, Priyaa Varshinee Srinivasan, *Unitary, Inner product, and Dagger
  categories*, arXiv:2603.27614 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open _root_.Opposite
open scoped DaggerCategory

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-! ### Involutive functors -/

/-- An involutive functor `(F, γ)` between involutive categories `C` and `D` consists of a functor
`toFunctor : C ⥤ D` and a preservator natural isomorphism
`preservator : dagger ⋙ toFunctor ≅ toFunctor.op ⋙ dagger` (components `γ_X : F(X†) ≅ F(X)‡`)
satisfying the involutor coherence identity `F(ι_X) ≫ γ_{X†} = ι'_{F(X)} ≫ (γ_X)‡`. -/
@[ext]
structure InvolutiveFunctor (C : Type u₁) [Category.{v₁} C] [InvolutiveCategory C]
    (D : Type u₂) [Category.{v₂} D] [InvolutiveCategory D] where
  /-- The underlying functor `C ⥤ D`. -/
  toFunctor : C ⥤ D
  /-- The preservator natural isomorphism `dagger ⋙ toFunctor ≅ toFunctor.op ⋙ dagger`. -/
  preservator :
    InvolutiveCategory.dagger (C := C) ⋙ toFunctor ≅
      toFunctor.op ⋙ InvolutiveCategory.dagger (C := D)
  /-- The involutor coherence identity `F(ι_X) ≫ γ_{X†} = ι'_{F(X)} ≫ (γ_X)‡`. -/
  coherence (X : C) :
    toFunctor.map (involutorIso X).hom ≫ preservator.hom.app (op (daggerObj X)) =
      (involutorIso (toFunctor.obj X)).hom ≫ daggerMap (preservator.hom.app (op X)) := by
    cat_disch

namespace InvolutiveFunctor

variable {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
  {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
  {E : Type u₃} [Category.{v₃} E] [InvolutiveCategory E]
  {E' : Type u₄} [Category.{v₄} E'] [InvolutiveCategory E']

/-- Component `γ_X : F(X†) ≅ F(X)‡` of `F.preservator` at `X : C`. -/
def preservatorIso (F : InvolutiveFunctor C D) (X : C) :
    F.toFunctor.obj (daggerObj X) ≅ daggerObj (F.toFunctor.obj X) :=
  F.preservator.app (op X)

/-- Definitional formula for `InvolutiveFunctor.preservatorIso`. -/
lemma preservatorIso_def (F : InvolutiveFunctor C D) (X : C) :
    F.preservatorIso X = F.preservator.app (op X) := rfl

/-- Two involutive functors coincide when their underlying functors are equal and their forward
preservator components agree up to `eqToHom`. -/
theorem ext_app {F G : InvolutiveFunctor C D} (hF : F.toFunctor = G.toFunctor)
    (hγ : ∀ X : C, F.preservator.hom.app (op X) =
      eqToHom (by rw [hF]) ≫ G.preservator.hom.app (op X) ≫ eqToHom (by rw [hF])) : F = G := by
  rcases F with ⟨F₀, γ₁, _⟩
  rcases G with ⟨G₀, γ₂, _⟩
  dsimp at hF hγ
  subst hF
  congr 1
  ext ⟨X⟩
  simpa using hγ X

private theorem preservatorIso_hom_naturality (F : InvolutiveFunctor C D) {X Y : C} (f : X ⟶ Y) :
    F.toFunctor.map (daggerMap f) ≫ (F.preservatorIso X).hom =
      (F.preservatorIso Y).hom ≫ daggerMap (F.toFunctor.map f) :=
  F.preservator.hom.naturality f.op

/-- Naturality of the forward preservator components: `F(f†) ≫ γ_X = γ_Y ≫ F(f)‡`. -/
@[reassoc] theorem preservator_hom_naturality (F : InvolutiveFunctor C D) {X Y : C} (f : X ⟶ Y) :
    F.toFunctor.map (daggerMap f) ≫ F.preservator.hom.app (op X) =
      F.preservator.hom.app (op Y) ≫ daggerMap (F.toFunctor.map f) :=
  F.preservator.hom.naturality f.op

/-- Naturality of the inverse preservator components: `F(f)‡ ≫ γ_X⁻¹ = γ_Y⁻¹ ≫ F(f†)`. -/
@[reassoc] theorem preservator_inv_naturality (F : InvolutiveFunctor C D) {X Y : C} (f : X ⟶ Y) :
    daggerMap (F.toFunctor.map f) ≫ F.preservator.inv.app (op X) =
      F.preservator.inv.app (op Y) ≫ F.toFunctor.map (daggerMap f) :=
  F.preservator.inv.naturality f.op

/-- Expressing `F.toFunctor.map (daggerMap f)` via `daggerMap (F.toFunctor.map f)` and
conjugation by `F.preservator`. -/
theorem map_daggerMap (F : InvolutiveFunctor C D) {X Y : C} (f : X ⟶ Y) :
    F.toFunctor.map (daggerMap f) =
      F.preservator.hom.app (op Y) ≫ daggerMap (F.toFunctor.map f) ≫
        F.preservator.inv.app (op X) := by
  change F.toFunctor.map (daggerMap f) =
    (F.preservatorIso Y).hom ≫ daggerMap (F.toFunctor.map f) ≫ (F.preservatorIso X).inv
  rw [← Category.comp_id (F.toFunctor.map (daggerMap f)),
    ← (F.preservatorIso X).hom_inv_id, ← Category.assoc,
    F.preservatorIso_hom_naturality, Category.assoc]

private theorem coherence_iso_hom (F : InvolutiveFunctor C D) (X : C) :
    F.toFunctor.map (involutorIso X).hom ≫ (F.preservatorIso (daggerObj X)).hom =
      (involutorIso (F.toFunctor.obj X)).hom ≫ daggerMap (F.preservatorIso X).hom :=
  F.coherence X

private theorem coherence_iso_hom_assoc (F : InvolutiveFunctor C D) (X : C) {Z : D}
    (h : daggerObj (F.toFunctor.obj (daggerObj X)) ⟶ Z) :
    F.toFunctor.map (involutorIso X).hom ≫ (F.preservatorIso (daggerObj X)).hom ≫ h =
      (involutorIso (F.toFunctor.obj X)).hom ≫ daggerMap (F.preservatorIso X).hom ≫ h := by
  rw [← Category.assoc, F.coherence_iso_hom X, Category.assoc]

/-- Reassociated forward involutor coherence for an involutive functor `F`. -/
@[reassoc] theorem coherence_hom (F : InvolutiveFunctor C D) (X : C) :
    F.toFunctor.map (involutorIso X).hom ≫ F.preservator.hom.app (op (daggerObj X)) =
      (involutorIso (F.toFunctor.obj X)).hom ≫ daggerMap (F.preservator.hom.app (op X)) :=
  F.coherence X

/-- Inverse form of involutor coherence: `γ_{X†}⁻¹ ≫ F(ι_X⁻¹) = (γ_X⁻¹)‡ ≫ ι'_{F(X)}⁻¹`. -/
@[reassoc] theorem coherence_inv (F : InvolutiveFunctor C D) (X : C) :
    F.preservator.inv.app (op (daggerObj X)) ≫ F.toFunctor.map (involutorIso X).inv =
      daggerMap (F.preservator.inv.app (op X)) ≫ (involutorIso (F.toFunctor.obj X)).inv := by
  change (F.preservatorIso (daggerObj X)).inv ≫ F.toFunctor.map (involutorIso X).inv =
    daggerMap (F.preservatorIso X).inv ≫ (involutorIso (F.toFunctor.obj X)).inv
  rw [← cancel_epi (F.preservatorIso (daggerObj X)).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi (F.toFunctor.map (involutorIso X).hom), ← F.toFunctor.map_comp,
    Iso.hom_inv_id, F.toFunctor.map_id, F.coherence_iso_hom_assoc X,
    ← Category.assoc (daggerMap (F.preservatorIso X).hom), ← daggerMap_comp,
    (F.preservatorIso X).inv_hom_id, daggerMap_id, Category.id_comp, Iso.hom_inv_id]

variable (C) in
/-- The identity involutive functor `(𝟭 C, Iso.refl _)`. -/
@[implicit_reducible]
def id : InvolutiveFunctor C C where
  toFunctor := 𝟭 C
  preservator := Iso.refl (InvolutiveCategory.dagger (C := C))
  coherence X := by
    change (involutorIso X).hom ≫ 𝟙 (daggerObj (daggerObj X)) =
      (involutorIso X).hom ≫ daggerMap (𝟙 (daggerObj X))
    simp

/-- Underlying functor of `InvolutiveFunctor.id C` is `𝟭 C`. -/
@[simp, grind =] theorem id_toFunctor : (InvolutiveFunctor.id C).toFunctor = 𝟭 C := rfl

/-- Preservator of `InvolutiveFunctor.id C` is `Iso.refl _`. -/
@[simp, grind =] theorem id_preservator :
    (InvolutiveFunctor.id C).preservator = Iso.refl (InvolutiveCategory.dagger (C := C)) := rfl

/-- Horizontal composition `F.comp G` of involutive functors `F : C → D` and `G : D → E`, with
underlying functor `F.toFunctor ⋙ G.toFunctor` and preservator components `G(γ_X) ≫ γ'_{F(X)}`. -/
@[implicit_reducible]
def comp (F : InvolutiveFunctor C D) (G : InvolutiveFunctor D E) :
    InvolutiveFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  preservator :=
    Functor.isoWhiskerRight F.preservator G.toFunctor ≪≫
      Functor.isoWhiskerLeft F.toFunctor.op G.preservator
  coherence X := by
    change G.toFunctor.map (F.toFunctor.map (involutorIso X).hom) ≫
        (G.toFunctor.map (F.preservatorIso (daggerObj X)).hom ≫
          (G.preservatorIso (F.toFunctor.obj (daggerObj X))).hom) =
      (involutorIso (G.toFunctor.obj (F.toFunctor.obj X))).hom ≫
        daggerMap (G.toFunctor.map (F.preservatorIso X).hom ≫
          (G.preservatorIso (F.toFunctor.obj X)).hom)
    rw [← Category.assoc, ← G.toFunctor.map_comp, F.coherence_iso_hom X,
      G.toFunctor.map_comp, Category.assoc, G.preservatorIso_hom_naturality,
      G.coherence_iso_hom_assoc, ← daggerMap_comp]

/-- Underlying functor of `F.comp G` is `F.toFunctor ⋙ G.toFunctor`. -/
@[simp, grind =] theorem comp_toFunctor (F : InvolutiveFunctor C D) (G : InvolutiveFunctor D E) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

/-- Preservator of `F.comp G` is the whiskered composite of `F.preservator` and
`G.preservator`. -/
@[simp, grind =] theorem comp_preservator (F : InvolutiveFunctor C D)
    (G : InvolutiveFunctor D E) :
    (F.comp G).preservator =
      Functor.isoWhiskerRight F.preservator G.toFunctor ≪≫
        Functor.isoWhiskerLeft F.toFunctor.op G.preservator := rfl

/-- Left unit law for horizontal composition of involutive functors. -/
@[simp, grind =]
theorem id_comp (F : InvolutiveFunctor C D) : (InvolutiveFunctor.id C).comp F = F :=
  InvolutiveFunctor.ext rfl (heq_of_eq (by
    ext ⟨X⟩
    simp))

/-- Right unit law for horizontal composition of involutive functors. -/
@[simp, grind =]
theorem comp_id (F : InvolutiveFunctor C D) : F.comp (InvolutiveFunctor.id D) = F :=
  InvolutiveFunctor.ext rfl (heq_of_eq (by
    ext ⟨X⟩
    simp))

/-- Strict associativity for horizontal composition of involutive functors. -/
@[simp, grind =] theorem comp_assoc (F : InvolutiveFunctor C D) (G : InvolutiveFunctor D E)
    (H : InvolutiveFunctor E E') : (F.comp G).comp H = F.comp (G.comp H) :=
  InvolutiveFunctor.ext rfl (heq_of_eq (by
    ext ⟨X⟩
    simp))

end InvolutiveFunctor

/-! ### Strict dagger functors and canonical involutive functors -/

namespace InvolutiveFunctor

/-- Upgrade a strict dagger functor `F : C ⥤ D` (`[F.IsDagger]`) between dagger categories to an
`InvolutiveFunctor C D` whose preservator is componentwise `Iso.refl`. -/
def ofDaggerFunctor {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : C ⥤ D) [F.IsDagger] :
    InvolutiveFunctor C D where
  toFunctor := F
  preservator := NatIso.ofComponents (fun X ↦ Iso.refl (F.obj X.unop)) (by simp)
  coherence X := by simp

/-- Underlying functor of `InvolutiveFunctor.ofDaggerFunctor F` is `F`. -/
@[simp, grind =] theorem ofDaggerFunctor_toFunctor {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : C ⥤ D) [F.IsDagger] :
    (InvolutiveFunctor.ofDaggerFunctor F).toFunctor = F := rfl

/-- Forward preservator components of `InvolutiveFunctor.ofDaggerFunctor F` are identities. -/
@[simp, grind =] theorem ofDaggerFunctor_preservator_hom_app {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : C ⥤ D) [F.IsDagger] (X : Cᵒᵖ) :
    (InvolutiveFunctor.ofDaggerFunctor F).preservator.hom.app X = 𝟙 (F.obj X.unop) := rfl

/-- Inverse preservator components of `InvolutiveFunctor.ofDaggerFunctor F` are identities. -/
@[simp, grind =] theorem ofDaggerFunctor_preservator_inv_app {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : C ⥤ D) [F.IsDagger] (X : Cᵒᵖ) :
    (InvolutiveFunctor.ofDaggerFunctor F).preservator.inv.app X = 𝟙 (F.obj X.unop) := rfl

/-- Upgrading the identity functor `𝟭 C` yields `InvolutiveFunctor.id C`. -/
@[simp, grind =] theorem ofDaggerFunctor_id {C : Type u₁} [DaggerCategory.{v₁} C] :
    InvolutiveFunctor.ofDaggerFunctor (𝟭 C) = InvolutiveFunctor.id C :=
  InvolutiveFunctor.ext rfl (heq_of_eq (by
    ext ⟨X⟩
    simp))

/-- Upgrading a composite of dagger functors agrees with horizontal composition of involutive
functors. -/
@[simp, grind =] theorem ofDaggerFunctor_comp {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] {E : Type u₃} [DaggerCategory.{v₃} E]
    (F : C ⥤ D) (G : D ⥤ E) [F.IsDagger] [G.IsDagger] :
    InvolutiveFunctor.ofDaggerFunctor (F ⋙ G) =
      (InvolutiveFunctor.ofDaggerFunctor F).comp (InvolutiveFunctor.ofDaggerFunctor G) :=
  InvolutiveFunctor.ext rfl (heq_of_eq (by
    ext ⟨X⟩
    change 𝟙 (G.obj (F.obj X)) = G.map (𝟙 (F.obj X)) ≫ 𝟙 (G.obj (F.obj X))
    simp))

end InvolutiveFunctor

namespace DaggerFunctor

/-- Upgrade a bundled `DaggerFunctor C D` to an `InvolutiveFunctor C D` with identity
preservator. -/
def toInvolutiveFunctor {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : DaggerFunctor C D) :
    InvolutiveFunctor C D :=
  InvolutiveFunctor.ofDaggerFunctor F.toFunctor

/-- Underlying functor of `F.toInvolutiveFunctor` is `F.toFunctor`. -/
@[simp, grind =] theorem toInvolutiveFunctor_toFunctor {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : DaggerFunctor C D) :
    F.toInvolutiveFunctor.toFunctor = F.toFunctor := rfl

/-- Converting `DaggerFunctor.id C` yields `InvolutiveFunctor.id C`. -/
@[simp, grind =] theorem toInvolutiveFunctor_id {C : Type u₁} [DaggerCategory.{v₁} C] :
    (DaggerFunctor.id C).toInvolutiveFunctor = InvolutiveFunctor.id C :=
  InvolutiveFunctor.ofDaggerFunctor_id

/-- Converting `F.comp G` yields `F.toInvolutiveFunctor.comp G.toInvolutiveFunctor`. -/
@[simp, grind =] theorem toInvolutiveFunctor_comp {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] {E : Type u₃} [DaggerCategory.{v₃} E]
    (F : DaggerFunctor C D) (G : DaggerFunctor D E) :
    (F.comp G).toInvolutiveFunctor = F.toInvolutiveFunctor.comp G.toInvolutiveFunctor :=
  InvolutiveFunctor.ofDaggerFunctor_comp F.toFunctor G.toFunctor

end DaggerFunctor

namespace Functor.IsDagger

/-- An involutive functor between dagger categories whose forward preservator components are
identities has `Functor.IsDagger` on its underlying functor. -/
theorem of_involutiveFunctor {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : InvolutiveFunctor C D)
    (hγ : ∀ X : C, F.preservator.hom.app (_root_.Opposite.op X) = 𝟙 (F.toFunctor.obj X)) :
    F.toFunctor.IsDagger where
  map_dagger {X Y} f := by
    have hnat := F.preservator_hom_naturality f
    rw [hγ X, hγ Y] at hnat
    simpa using hnat

end Functor.IsDagger

namespace InvolutiveCategory

/-- The contravariant involution `dagger : Cᵒᵖ ⥤ C` upgraded to an involutive functor
`Cᵒᵖ → C` with identity preservator. -/
def daggerFunctor (C : Type u) [Category.{v} C] [InvolutiveCategory C] :
    InvolutiveFunctor Cᵒᵖ C where
  toFunctor := InvolutiveCategory.dagger (C := C)
  preservator := Iso.refl _
  coherence X := by
    change daggerMap (involutorIso X.unop).inv ≫ 𝟙 _ =
      (involutorIso (daggerObj X.unop)).hom ≫ daggerMap (𝟙 _)
    simp

/-- Underlying functor of `InvolutiveCategory.daggerFunctor C` is `InvolutiveCategory.dagger`. -/
@[simp, grind =] theorem daggerFunctor_toFunctor (C : Type u) [Category.{v} C]
    [InvolutiveCategory C] :
    (InvolutiveCategory.daggerFunctor C).toFunctor = InvolutiveCategory.dagger (C := C) := rfl

/-- Preservator of `InvolutiveCategory.daggerFunctor C` is `Iso.refl _`. -/
@[simp, grind =] theorem daggerFunctor_preservator (C : Type u) [Category.{v} C]
    [InvolutiveCategory C] :
    (InvolutiveCategory.daggerFunctor C).preservator = Iso.refl _ := rfl

/-- The right-opposite involution `dagger.rightOp : C ⥤ Cᵒᵖ` upgraded to an involutive functor
`C → Cᵒᵖ` with identity preservator. -/
def daggerOpFunctor (C : Type u) [Category.{v} C] [InvolutiveCategory C] :
    InvolutiveFunctor C Cᵒᵖ where
  toFunctor := (InvolutiveCategory.dagger (C := C)).rightOp
  preservator := Iso.refl _
  coherence X := Quiver.Hom.unop_inj (by
    change 𝟙 _ ≫ daggerMap (involutorIso X).hom =
      daggerMap (𝟙 _) ≫ (involutorIso (daggerObj X)).inv
    simp)

/-- Underlying functor of `InvolutiveCategory.daggerOpFunctor C` is `dagger.rightOp`. -/
@[simp, grind =] theorem daggerOpFunctor_toFunctor (C : Type u) [Category.{v} C]
    [InvolutiveCategory C] :
    (InvolutiveCategory.daggerOpFunctor C).toFunctor =
      (InvolutiveCategory.dagger (C := C)).rightOp := rfl

/-- Preservator of `InvolutiveCategory.daggerOpFunctor C` is `Iso.refl _`. -/
@[simp, grind =] theorem daggerOpFunctor_preservator (C : Type u) [Category.{v} C]
    [InvolutiveCategory C] :
    (InvolutiveCategory.daggerOpFunctor C).preservator = Iso.refl _ := rfl

/-- The double-dagger endofunctor `dagger.rightOp ⋙ dagger : C ⥤ C` (`X ↦ (X†)†`,
`f ↦ (f†)†`) upgraded to an involutive endofunctor on `C` with identity preservator. -/
def doubleDaggerFunctor (C : Type u) [Category.{v} C] [InvolutiveCategory C] :
    InvolutiveFunctor C C where
  toFunctor := (InvolutiveCategory.dagger (C := C)).rightOp ⋙ InvolutiveCategory.dagger (C := C)
  preservator := Iso.refl _
  coherence X := by
    change daggerMap (daggerMap (involutorIso X).hom) ≫ 𝟙 _ =
      (involutorIso (daggerObj (daggerObj X))).hom ≫ daggerMap (𝟙 _)
    simp

/-- Underlying functor of `InvolutiveCategory.doubleDaggerFunctor C` is
`dagger.rightOp ⋙ dagger`. -/
@[simp, grind =] theorem doubleDaggerFunctor_toFunctor (C : Type u) [Category.{v} C]
    [InvolutiveCategory C] :
    (InvolutiveCategory.doubleDaggerFunctor C).toFunctor =
      (InvolutiveCategory.dagger (C := C)).rightOp ⋙ InvolutiveCategory.dagger (C := C) := rfl

/-- Preservator of `InvolutiveCategory.doubleDaggerFunctor C` is `Iso.refl _`. -/
@[simp, grind =] theorem doubleDaggerFunctor_preservator (C : Type u) [Category.{v} C]
    [InvolutiveCategory C] :
    (InvolutiveCategory.doubleDaggerFunctor C).preservator = Iso.refl _ := rfl

/-- Composing `daggerOpFunctor C` with `daggerFunctor C` yields `doubleDaggerFunctor C`. -/
@[simp, grind =] theorem daggerOpFunctor_comp_daggerFunctor (C : Type u) [Category.{v} C]
    [InvolutiveCategory C] :
    (InvolutiveCategory.daggerOpFunctor C).comp (InvolutiveCategory.daggerFunctor C) =
      InvolutiveCategory.doubleDaggerFunctor C :=
  InvolutiveFunctor.ext rfl (heq_of_eq (by
    ext ⟨X⟩
    change daggerMap (𝟙 (daggerObj (daggerObj X))) ≫
        𝟙 (daggerObj (daggerObj (daggerObj X))) = 𝟙 (daggerObj (daggerObj (daggerObj X)))
    simp))

end InvolutiveCategory

/-! ### Achiral transformations and the tethering cube -/

/-- An achiral transformation `α : F ⟹ G` between involutive functors `F` and `G` is a natural
transformation `toNatTrans : F.toFunctor ⟶ G.toFunctor` whose three-dimensional tethering cube
commutes at every object `X : C`, axiomatized via its bottom and right faces. -/
@[ext]
structure AchiralTrans {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F G : InvolutiveFunctor C D) where
  /-- The underlying natural transformation `F.toFunctor ⟶ G.toFunctor`. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  /-- Bottom square of the 3D tethering cube: `α_{(X†)†} ≫ γ'_{X†} ≫ (α_{X†})‡ = γ_{X†}`. -/
  bottom_sq (X : C) :
    toNatTrans.app (daggerObj (daggerObj X)) ≫ G.preservator.hom.app (op (daggerObj X)) ≫
      daggerMap (toNatTrans.app (daggerObj X)) =
      F.preservator.hom.app (op (daggerObj X)) := by cat_disch
  /-- Right square of the 3D tethering cube: `((α_X)‡)‡ ≫ (γ'_X)‡ ≫ (α_{X†})‡ = (γ_X)‡`. -/
  right_sq (X : C) :
    daggerMap (daggerMap (toNatTrans.app X)) ≫ daggerMap (G.preservator.hom.app (op X)) ≫
      daggerMap (toNatTrans.app (daggerObj X)) =
      daggerMap (F.preservator.hom.app (op X)) := by cat_disch

variable {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
  {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
  {E : Type u₃} [Category.{v₃} E] [InvolutiveCategory E]

/-- Pointwise equivalence of the bottom and right squares of the 3D tethering cube at `X : C`. -/
theorem tether_cube_bottom_iff_right {F G : InvolutiveFunctor C D}
    (α : F.toFunctor ⟶ G.toFunctor) (X : C) :
    (α.app (daggerObj (daggerObj X)) ≫ G.preservator.hom.app (op (daggerObj X)) ≫
        daggerMap (α.app (daggerObj X)) = F.preservator.hom.app (op (daggerObj X))) ↔
    (daggerMap (daggerMap (α.app X)) ≫ daggerMap (G.preservator.hom.app (op X)) ≫
        daggerMap (α.app (daggerObj X)) = daggerMap (F.preservator.hom.app (op X))) := by
  change (α.app (daggerObj (daggerObj X)) ≫ (G.preservatorIso (daggerObj X)).hom ≫
        daggerMap (α.app (daggerObj X)) = (F.preservatorIso (daggerObj X)).hom) ↔
    (daggerMap (daggerMap (α.app X)) ≫ daggerMap (G.preservatorIso X).hom ≫
        daggerMap (α.app (daggerObj X)) = daggerMap (F.preservatorIso X).hom)
  have hLHS : F.toFunctor.map (involutorIso X).hom ≫
      (α.app (daggerObj (daggerObj X)) ≫ (G.preservatorIso (daggerObj X)).hom ≫
        daggerMap (α.app (daggerObj X))) =
      (involutorIso (F.toFunctor.obj X)).hom ≫
        (daggerMap (daggerMap (α.app X)) ≫ daggerMap (G.preservatorIso X).hom ≫
          daggerMap (α.app (daggerObj X))) := by
    rw [← Category.assoc, α.naturality (involutorIso X).hom, Category.assoc,
      G.coherence_iso_hom_assoc X, involutorIso_hom_naturality_assoc (α.app X)]
  refine ⟨fun hb ↦ ?_, fun hr ↦ ?_⟩
  · rw [hb, F.coherence_iso_hom X] at hLHS
    exact ((cancel_epi (involutorIso (F.toFunctor.obj X)).hom).mp hLHS).symm
  · rw [hr, ← F.coherence_iso_hom X] at hLHS
    exact (cancel_epi (F.toFunctor.map (involutorIso X).hom)).mp hLHS

/-- Pointwise equivalence of the right square of the 3D tethering cube and componentwise tethering
`α_{X†} ≫ γ'_X ≫ (α_X)‡ = γ_X` at `X : C`. -/
theorem tether_cube_right_iff_tether {F G : InvolutiveFunctor C D}
    (α : F.toFunctor ⟶ G.toFunctor) (X : C) :
    (daggerMap (daggerMap (α.app X)) ≫ daggerMap (G.preservator.hom.app (op X)) ≫
        daggerMap (α.app (daggerObj X)) = daggerMap (F.preservator.hom.app (op X))) ↔
    (α.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫ daggerMap (α.app X) =
      F.preservator.hom.app (op X)) := by
  change (daggerMap (daggerMap (α.app X)) ≫ daggerMap (G.preservatorIso X).hom ≫
        daggerMap (α.app (daggerObj X)) = daggerMap (F.preservatorIso X).hom) ↔
    (α.app (daggerObj X) ≫ (G.preservatorIso X).hom ≫ daggerMap (α.app X) =
      (F.preservatorIso X).hom)
  rw [← daggerMap_inj (f := α.app (daggerObj X) ≫ (G.preservatorIso X).hom ≫ daggerMap (α.app X))]
  simp only [daggerMap_comp, Category.assoc]

/-- Pointwise equivalence of the bottom square of the 3D tethering cube and componentwise
tethering at `X : C`. -/
theorem tether_cube_bottom_iff_tether {F G : InvolutiveFunctor C D}
    (α : F.toFunctor ⟶ G.toFunctor) (X : C) :
    (α.app (daggerObj (daggerObj X)) ≫ G.preservator.hom.app (op (daggerObj X)) ≫
        daggerMap (α.app (daggerObj X)) = F.preservator.hom.app (op (daggerObj X))) ↔
    (α.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫ daggerMap (α.app X) =
      F.preservator.hom.app (op X)) :=
  (tether_cube_bottom_iff_right α X).trans (tether_cube_right_iff_tether α X)

namespace AchiralTrans

private theorem tether_iso {F G : InvolutiveFunctor C D} (α : AchiralTrans F G)
    (X : C) :
    α.toNatTrans.app (daggerObj X) ≫ (G.preservatorIso X).hom ≫ daggerMap (α.toNatTrans.app X) =
      (F.preservatorIso X).hom :=
  (tether_cube_right_iff_tether α.toNatTrans X).mp (α.right_sq X)

private theorem tether_iso_assoc {F G : InvolutiveFunctor C D}
    (α : AchiralTrans F G) (X : C) {Z : D}
    (h : daggerObj (F.toFunctor.obj X) ⟶ Z) :
    α.toNatTrans.app (daggerObj X) ≫ (G.preservatorIso X).hom ≫
        daggerMap (α.toNatTrans.app X) ≫ h =
      (F.preservatorIso X).hom ≫ h := by
  simpa only [Category.assoc] using congrArg (· ≫ h) (α.tether_iso X)

/-- Componentwise tethering law `α_{X†} ≫ γ'_X ≫ (α_X)‡ = γ_X` for an achiral transformation. -/
@[reassoc]
theorem tether {F G : InvolutiveFunctor C D} (α : AchiralTrans F G) (X : C) :
    α.toNatTrans.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
      daggerMap (α.toNatTrans.app X) = F.preservator.hom.app (op X) :=
  α.tether_iso X

/-- Construct an achiral transformation from `α : F.toFunctor ⟶ G.toFunctor` satisfying
componentwise tethering `α_{X†} ≫ γ'_X ≫ (α_X)‡ = γ_X` for all `X : C`. -/
def ofTether {F G : InvolutiveFunctor C D} (α : F.toFunctor ⟶ G.toFunctor)
    (ht : ∀ X : C, α.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
      daggerMap (α.app X) = F.preservator.hom.app (op X)) : AchiralTrans F G where
  toNatTrans := α
  bottom_sq X := ht (daggerObj X)
  right_sq X := (tether_cube_right_iff_tether α X).mpr (ht X)

/-- Underlying natural transformation of `AchiralTrans.ofTether α ht` is `α`. -/
@[simp, grind =]
theorem ofTether_toNatTrans {F G : InvolutiveFunctor C D}
    (α : F.toFunctor ⟶ G.toFunctor)
    (ht : ∀ X : C, α.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
      daggerMap (α.app X) = F.preservator.hom.app (op X)) :
    (AchiralTrans.ofTether α ht).toNatTrans = α := rfl

/-- Construct an achiral transformation solely from the bottom square of the tethering cube. -/
def ofBottomSq {F G : InvolutiveFunctor C D} (α : F.toFunctor ⟶ G.toFunctor)
    (hb : ∀ X : C, α.app (daggerObj (daggerObj X)) ≫ G.preservator.hom.app (op (daggerObj X)) ≫
      daggerMap (α.app (daggerObj X)) = F.preservator.hom.app (op (daggerObj X))) :
    AchiralTrans F G :=
  AchiralTrans.ofTether α (fun X ↦ (tether_cube_bottom_iff_tether α X).mp (hb X))

/-- Underlying natural transformation of `AchiralTrans.ofBottomSq α hb` is `α`. -/
@[simp, grind =]
theorem ofBottomSq_toNatTrans {F G : InvolutiveFunctor C D}
    (α : F.toFunctor ⟶ G.toFunctor)
    (hb : ∀ X : C, α.app (daggerObj (daggerObj X)) ≫ G.preservator.hom.app (op (daggerObj X)) ≫
      daggerMap (α.app (daggerObj X)) = F.preservator.hom.app (op (daggerObj X))) :
    (AchiralTrans.ofBottomSq α hb).toNatTrans = α := rfl

end AchiralTrans

/-- Equivalence between the tethering-cube axioms (`bottom_sq` and `right_sq`) and componentwise
tethering `∀ X, α_{X†} ≫ γ'_X ≫ (α_X)‡ = γ_X`. -/
theorem achiralTrans_tether_iff {F G : InvolutiveFunctor C D} (α : F.toFunctor ⟶ G.toFunctor) :
    ((∀ X : C, α.app (daggerObj (daggerObj X)) ≫ G.preservator.hom.app (op (daggerObj X)) ≫
        daggerMap (α.app (daggerObj X)) = F.preservator.hom.app (op (daggerObj X))) ∧
      (∀ X : C, daggerMap (daggerMap (α.app X)) ≫ daggerMap (G.preservator.hom.app (op X)) ≫
        daggerMap (α.app (daggerObj X)) = daggerMap (F.preservator.hom.app (op X)))) ↔
      ∀ X : C, α.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
        daggerMap (α.app X) = F.preservator.hom.app (op X) :=
  ⟨fun ⟨_, hr⟩ X ↦ (tether_cube_right_iff_tether α X).mp (hr X),
   fun ht ↦ ⟨fun X ↦ ht (daggerObj X), fun X ↦ (tether_cube_right_iff_tether α X).mpr (ht X)⟩⟩

/-! ### Vertical composition, category of involutive functors, and whiskering -/

namespace AchiralTrans

/-- The identity achiral transformation on an involutive functor `F`. -/
def id (F : InvolutiveFunctor C D) : AchiralTrans F F :=
  AchiralTrans.ofTether (𝟙 F.toFunctor) (fun X ↦ by
    change 𝟙 _ ≫ (F.preservatorIso X).hom ≫ daggerMap (𝟙 _) = (F.preservatorIso X).hom
    simp)

/-- Underlying natural transformation of `AchiralTrans.id F` is `𝟙 F.toFunctor`. -/
@[simp, grind =]
theorem id_toNatTrans (F : InvolutiveFunctor C D) :
    (AchiralTrans.id F).toNatTrans = 𝟙 F.toFunctor := rfl

/-- Vertical composition of achiral transformations `α : F ⟹ G` and `β : G ⟹ H`. -/
def comp {F G H : InvolutiveFunctor C D} (α : AchiralTrans F G)
    (β : AchiralTrans G H) : AchiralTrans F H :=
  AchiralTrans.ofTether (α.toNatTrans ≫ β.toNatTrans) (fun X ↦ by
    change (α.toNatTrans.app (daggerObj X) ≫ β.toNatTrans.app (daggerObj X)) ≫
        (H.preservatorIso X).hom ≫ daggerMap (α.toNatTrans.app X ≫ β.toNatTrans.app X) =
      (F.preservatorIso X).hom
    simp only [daggerMap_comp, Category.assoc]
    rw [β.tether_iso_assoc X, α.tether_iso X])

/-- Underlying natural transformation of `AchiralTrans.comp α β` is
`α.toNatTrans ≫ β.toNatTrans`. -/
@[simp, grind =]
theorem comp_toNatTrans {F G H : InvolutiveFunctor C D} (α : AchiralTrans F G)
    (β : AchiralTrans G H) :
    (AchiralTrans.comp α β).toNatTrans = α.toNatTrans ≫ β.toNatTrans := rfl

end AchiralTrans

namespace InvolutiveFunctor

/-- Involutive functors `C → D` and achiral transformations form a category. -/
instance instCategory : Category (InvolutiveFunctor C D) where
  Hom := AchiralTrans
  id := AchiralTrans.id
  comp := AchiralTrans.comp
  id_comp α := AchiralTrans.ext (Category.id_comp α.toNatTrans)
  comp_id α := AchiralTrans.ext (Category.comp_id α.toNatTrans)
  assoc α β γ := AchiralTrans.ext (Category.assoc α.toNatTrans β.toNatTrans γ.toNatTrans)

/-- Two morphisms in `InvolutiveFunctor C D` coincide when their underlying natural
transformations agree. -/
@[ext]
theorem hom_ext {F G : InvolutiveFunctor C D} {α β : F ⟶ G}
    (h : α.toNatTrans = β.toNatTrans) : α = β := AchiralTrans.ext h

/-- Underlying natural transformation of `𝟙 F` in `InvolutiveFunctor C D`. -/
@[simp, grind =]
theorem id₂_toNatTrans (F : InvolutiveFunctor C D) :
    (𝟙 F : F ⟶ F).toNatTrans = 𝟙 F.toFunctor := rfl

/-- Underlying natural transformation of `α ≫ β` in `InvolutiveFunctor C D`. -/
@[simp, grind =]
theorem comp₂_toNatTrans {F G H : InvolutiveFunctor C D}
    (α : F ⟶ G) (β : G ⟶ H) : (α ≫ β).toNatTrans = α.toNatTrans ≫ β.toNatTrans := rfl

/-- Underlying natural transformation of `eqToHom h` in `InvolutiveFunctor C D`. -/
@[simp, grind =]
theorem eqToHom_toNatTrans {F G : InvolutiveFunctor C D} (h : F = G) :
    (eqToHom h : F ⟶ G).toNatTrans = eqToHom (congrArg InvolutiveFunctor.toFunctor h) := by
  cases h
  rfl

end InvolutiveFunctor

namespace AchiralTrans

/-- Left whiskering of an achiral transformation `α : F ⟹ G` along `V : C → D`. -/
def whiskerLeft (V : InvolutiveFunctor C D) {F G : InvolutiveFunctor D E}
    (α : AchiralTrans F G) : AchiralTrans (V.comp F) (V.comp G) :=
  AchiralTrans.ofTether (Functor.whiskerLeft V.toFunctor α.toNatTrans) (fun X ↦ by
    change α.toNatTrans.app (V.toFunctor.obj (daggerObj X)) ≫
        (G.toFunctor.map (V.preservatorIso X).hom ≫ (G.preservatorIso (V.toFunctor.obj X)).hom) ≫
        daggerMap (α.toNatTrans.app (V.toFunctor.obj X)) =
      F.toFunctor.map (V.preservatorIso X).hom ≫ (F.preservatorIso (V.toFunctor.obj X)).hom
    rw [Category.assoc, ← α.toNatTrans.naturality_assoc (V.preservatorIso X).hom,
      α.tether_iso (V.toFunctor.obj X)])

/-- Underlying natural transformation of `AchiralTrans.whiskerLeft V α`. -/
@[simp, grind =]
theorem whiskerLeft_toNatTrans (V : InvolutiveFunctor C D)
    {F G : InvolutiveFunctor D E} (α : AchiralTrans F G) :
    (AchiralTrans.whiskerLeft V α).toNatTrans = Functor.whiskerLeft V.toFunctor α.toNatTrans := rfl

/-- Right whiskering of an achiral transformation `α : F ⟹ G` along `W : D → E`. -/
def whiskerRight {F G : InvolutiveFunctor C D} (α : AchiralTrans F G)
    (W : InvolutiveFunctor D E) : AchiralTrans (F.comp W) (G.comp W) :=
  AchiralTrans.ofTether (Functor.whiskerRight α.toNatTrans W.toFunctor) (fun X ↦ by
    change W.toFunctor.map (α.toNatTrans.app (daggerObj X)) ≫
        (W.toFunctor.map (G.preservatorIso X).hom ≫ (W.preservatorIso (G.toFunctor.obj X)).hom) ≫
        daggerMap (W.toFunctor.map (α.toNatTrans.app X)) =
      W.toFunctor.map (F.preservatorIso X).hom ≫ (W.preservatorIso (F.toFunctor.obj X)).hom
    rw [Category.assoc, ← W.preservatorIso_hom_naturality (α.toNatTrans.app X),
      ← W.toFunctor.map_comp_assoc, ← W.toFunctor.map_comp_assoc]
    simp only [Category.assoc, α.tether_iso X])

/-- Underlying natural transformation of `AchiralTrans.whiskerRight α W`. -/
@[simp, grind =]
theorem whiskerRight_toNatTrans {F G : InvolutiveFunctor C D}
    (α : AchiralTrans F G) (W : InvolutiveFunctor D E) :
    (AchiralTrans.whiskerRight α W).toNatTrans = Functor.whiskerRight α.toNatTrans W.toFunctor :=
  rfl

/-! ### Split monicity, dual tethering, and invertibility criteria -/

/-- The explicit retraction `G(X) ⟶ F(X)` of `α.toNatTrans.app X` given by
`G(ι_X) ≫ γ'_{X†} ≫ (α_{X†})‡ ≫ γ_{X†}⁻¹ ≫ F(ι_X)⁻¹`. -/
def retractionApp {F G : InvolutiveFunctor C D} (α : AchiralTrans F G) (X : C) :
    G.toFunctor.obj X ⟶ F.toFunctor.obj X :=
  G.toFunctor.map (involutorIso X).hom ≫ G.preservator.hom.app (op (daggerObj X)) ≫
    daggerMap (α.toNatTrans.app (daggerObj X)) ≫ F.preservator.inv.app (op (daggerObj X)) ≫
    F.toFunctor.map (involutorIso X).inv

/-- Definitional formula for `AchiralTrans.retractionApp`. -/
lemma retractionApp_def {F G : InvolutiveFunctor C D} (α : AchiralTrans F G)
    (X : C) :
    α.retractionApp X =
      G.toFunctor.map (involutorIso X).hom ≫ G.preservator.hom.app (op (daggerObj X)) ≫
        daggerMap (α.toNatTrans.app (daggerObj X)) ≫ F.preservator.inv.app (op (daggerObj X)) ≫
        F.toFunctor.map (involutorIso X).inv := by
  rfl

/-- Every component `α.toNatTrans.app X` of an achiral transformation has right inverse
`α.retractionApp X`. -/
@[simp, reassoc, grind =]
theorem app_retractionApp {F G : InvolutiveFunctor C D} (α : AchiralTrans F G)
    (X : C) : α.toNatTrans.app X ≫ α.retractionApp X = 𝟙 (F.toFunctor.obj X) := by
  rw [retractionApp_def]
  change α.toNatTrans.app X ≫ G.toFunctor.map (involutorIso X).hom ≫
      (G.preservatorIso (daggerObj X)).hom ≫ daggerMap (α.toNatTrans.app (daggerObj X)) ≫
      (F.preservatorIso (daggerObj X)).inv ≫ F.toFunctor.map (involutorIso X).inv =
    𝟙 (F.toFunctor.obj X)
  rw [← α.toNatTrans.naturality_assoc (involutorIso X).hom,
    α.tether_iso_assoc (daggerObj X), (F.preservatorIso (daggerObj X)).hom_inv_id_assoc,
    ← F.toFunctor.map_comp, Iso.hom_inv_id, F.toFunctor.map_id]

/-- Every component `α.toNatTrans.app X` of an achiral transformation is a split monomorphism. -/
instance isSplitMono_app {F G : InvolutiveFunctor C D} (α : AchiralTrans F G)
    (X : C) : IsSplitMono (α.toNatTrans.app X) :=
  IsSplitMono.mk' ⟨α.retractionApp X, α.app_retractionApp X⟩

/-- An achiral transformation `α : F ⟹ G` is dual-tethered if
`(α_X)‡ ≫ γ_X⁻¹ ≫ α_{X†} = (γ'_X)⁻¹` for every `X : C`. -/
def IsDualTethered {F G : InvolutiveFunctor C D} (α : AchiralTrans F G) : Prop :=
  ∀ X : C, daggerMap (α.toNatTrans.app X) ≫ F.preservator.inv.app (op X) ≫
    α.toNatTrans.app (daggerObj X) = G.preservator.inv.app (op X)

/-- Definitional characterization of `AchiralTrans.IsDualTethered`. -/
lemma isDualTethered_def {F G : InvolutiveFunctor C D} (α : AchiralTrans F G) :
    α.IsDualTethered ↔ ∀ X : C, daggerMap (α.toNatTrans.app X) ≫ F.preservator.inv.app (op X) ≫
      α.toNatTrans.app (daggerObj X) = G.preservator.inv.app (op X) := by
  rfl

/-- An achiral transformation is a natural isomorphism iff every component is a split
epimorphism. -/
theorem isIso_iff_forall_isSplitEpi {F G : InvolutiveFunctor C D}
    (α : AchiralTrans F G) : IsIso α.toNatTrans ↔ ∀ X : C, IsSplitEpi (α.toNatTrans.app X) := by
  refine ⟨fun _ X ↦ inferInstance, fun h ↦ ?_⟩
  have happ (X : C) : IsIso (α.toNatTrans.app X) := by
    have hX := h X
    exact isIso_of_mono_of_isSplitEpi (α.toNatTrans.app X)
  exact NatIso.isIso_of_isIso_app α.toNatTrans

/-- An achiral transformation is a natural isomorphism iff every component is an epimorphism. -/
theorem isIso_iff_forall_epi {F G : InvolutiveFunctor C D}
    (α : AchiralTrans F G) : IsIso α.toNatTrans ↔ ∀ X : C, Epi (α.toNatTrans.app X) := by
  refine ⟨fun _ X ↦ inferInstance, fun h ↦ ?_⟩
  have happ (X : C) : IsIso (α.toNatTrans.app X) := by
    have hX := h X
    exact isIso_of_epi_of_isSplitMono (α.toNatTrans.app X)
  exact NatIso.isIso_of_isIso_app α.toNatTrans

/-- An achiral transformation `α : F ⟹ G` is a natural isomorphism if and only if it satisfies
the dual tethering law `(α_X)‡ ≫ γ_X⁻¹ ≫ α_{X†} = (γ'_X)⁻¹` for all `X : C`. -/
theorem isIso_iff_dualTether {F G : InvolutiveFunctor C D}
    (α : AchiralTrans F G) :
    IsIso α.toNatTrans ↔ ∀ X : C, daggerMap (α.toNatTrans.app X) ≫
      F.preservator.inv.app (op X) ≫ α.toNatTrans.app (daggerObj X) =
        G.preservator.inv.app (op X) := by
  change IsIso α.toNatTrans ↔ ∀ X : C, daggerMap (α.toNatTrans.app X) ≫
    (F.preservatorIso X).inv ≫ α.toNatTrans.app (daggerObj X) = (G.preservatorIso X).inv
  have hv (Y : C) : α.toNatTrans.app (daggerObj Y) ≫
      ((G.preservatorIso Y).hom ≫ daggerMap (α.toNatTrans.app Y) ≫ (F.preservatorIso Y).inv) =
      𝟙 _ := by
    simp only [← Category.assoc]
    rw [Category.assoc (α.toNatTrans.app (daggerObj Y)), α.tether_iso Y,
      (F.preservatorIso Y).hom_inv_id]
  refine ⟨fun _ X ↦ ?_, fun hd ↦ ?_⟩
  · have hinv := IsIso.eq_inv_of_hom_inv_id (hv X)
    have hlhs : ((G.preservatorIso X).hom ≫ daggerMap (α.toNatTrans.app X) ≫
        (F.preservatorIso X).inv) ≫ α.toNatTrans.app (daggerObj X) = 𝟙 _ := by
      rw [hinv, IsIso.inv_hom_id]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id] using
      congrArg ((G.preservatorIso X).inv ≫ ·) hlhs
  · have hIsoDagger (Y : C) : IsIso (α.toNatTrans.app (daggerObj Y)) :=
      ⟨⟨(G.preservatorIso Y).hom ≫ daggerMap (α.toNatTrans.app Y) ≫ (F.preservatorIso Y).inv,
        hv Y, by rw [Category.assoc, Category.assoc, hd Y, (G.preservatorIso Y).hom_inv_id]⟩⟩
    have hIsoApp (X : C) : IsIso (α.toNatTrans.app X) := by
      have hdd : IsIso (α.toNatTrans.app (daggerObj (daggerObj X))) := hIsoDagger (daggerObj X)
      have hfac : α.toNatTrans.app X =
          F.toFunctor.map (involutorIso X).hom ≫ α.toNatTrans.app (daggerObj (daggerObj X)) ≫
            G.toFunctor.map (involutorIso X).inv := by
        rw [← Category.assoc, α.toNatTrans.naturality (involutorIso X).hom, Category.assoc,
          ← G.toFunctor.map_comp, Iso.hom_inv_id, G.toFunctor.map_id, Category.comp_id]
      rw [hfac]
      infer_instance
    exact NatIso.isIso_of_isIso_app α.toNatTrans

/-- Construct the inverse achiral transformation `G ⟹ F` from a natural isomorphism
`e : F.toFunctor ≅ G.toFunctor` whose `hom` satisfies componentwise tethering. -/
def invOfNatIso {F G : InvolutiveFunctor C D} (e : F.toFunctor ≅ G.toFunctor)
    (ht : ∀ X : C, e.hom.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
      daggerMap (e.hom.app X) = F.preservator.hom.app (op X)) : AchiralTrans G F :=
  AchiralTrans.ofTether e.inv (fun X ↦ by
    change e.inv.app (daggerObj X) ≫ (F.preservatorIso X).hom ≫ daggerMap (e.inv.app X) =
      (G.preservatorIso X).hom
    have ht' : e.hom.app (daggerObj X) ≫ (G.preservatorIso X).hom ≫ daggerMap (e.hom.app X) =
        (F.preservatorIso X).hom := ht X
    rw [← ht', ← Category.assoc, ← Category.assoc, e.inv_hom_id_app, Category.id_comp,
      Category.assoc, ← daggerMap_comp, e.inv_hom_id_app, daggerMap_id, Category.comp_id])

/-- Underlying natural transformation of `AchiralTrans.invOfNatIso e ht` is `e.inv`. -/
@[simp, grind =]
theorem invOfNatIso_toNatTrans {F G : InvolutiveFunctor C D}
    (e : F.toFunctor ≅ G.toFunctor)
    (ht : ∀ X : C, e.hom.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
      daggerMap (e.hom.app X) = F.preservator.hom.app (op X)) :
    (AchiralTrans.invOfNatIso e ht).toNatTrans = e.inv := rfl

/-- An achiral transformation `α : F ⟶ G` is an isomorphism in `InvolutiveFunctor C D` if and only
if its underlying natural transformation `α.toNatTrans` is a natural isomorphism. -/
@[simp, grind =]
theorem isIso_toNatTrans_iff {F G : InvolutiveFunctor C D} (α : F ⟶ G) :
    IsIso α.toNatTrans ↔ IsIso α :=
  ⟨fun _ ↦ ⟨⟨AchiralTrans.invOfNatIso (asIso α.toNatTrans) α.tether,
      InvolutiveFunctor.hom_ext (IsIso.hom_inv_id α.toNatTrans),
      InvolutiveFunctor.hom_ext (IsIso.inv_hom_id α.toNatTrans)⟩⟩,
   fun ⟨⟨β, hαβ, hβα⟩⟩ ↦ ⟨⟨β.toNatTrans, congrArg AchiralTrans.toNatTrans hαβ,
      congrArg AchiralTrans.toNatTrans hβα⟩⟩⟩

end AchiralTrans

/-- Tethering equation for an achiral transformation into a strict `DaggerCategory` `D`. -/
@[reassoc]
theorem achiralTrans_dagger_tether {C' : Type u₁} [Category.{v₁} C'] [InvolutiveCategory C']
    {D' : Type u₂} [DaggerCategory.{v₂} D'] {F G : InvolutiveFunctor C' D'}
    (α : AchiralTrans F G) (X : C') :
    α.toNatTrans.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
      (α.toNatTrans.app X)† = F.preservator.hom.app (op X) := by
  simpa using α.tether X

/-- Every component of an achiral transformation between strict dagger functors `F, G : C ⥤ D` is
a dagger isometry (`α_X ≫ (α_X)† = 𝟙 (F X)`). -/
@[simp, reassoc, grind =]
theorem achiralTrans_dagger_isometry {C' : Type u₁} [DaggerCategory.{v₁} C']
    {D' : Type u₂} [DaggerCategory.{v₂} D'] {F G : C' ⥤ D'} [F.IsDagger] [G.IsDagger]
    (α : AchiralTrans (InvolutiveFunctor.ofDaggerFunctor F) (InvolutiveFunctor.ofDaggerFunctor G))
    (X : C') : α.toNatTrans.app X ≫ (α.toNatTrans.app X)† = 𝟙 (F.obj X) := by
  simpa using α.tether X

namespace AchiralTrans

/-- Construct an achiral transformation between strict dagger functors `F, G : C ⥤ D` from a
natural transformation whose components are dagger isometries. -/
def ofDaggerIsometry {C' : Type u₁} [DaggerCategory.{v₁} C']
    {D' : Type u₂} [DaggerCategory.{v₂} D'] {F G : C' ⥤ D'} [F.IsDagger] [G.IsDagger] (α : F ⟶ G)
    (hiso : ∀ X : C', α.app X ≫ (α.app X)† = 𝟙 (F.obj X)) :
    AchiralTrans (InvolutiveFunctor.ofDaggerFunctor F) (InvolutiveFunctor.ofDaggerFunctor G) :=
  AchiralTrans.ofTether α (fun X ↦ by simpa using hiso X)

/-- Underlying natural transformation of `AchiralTrans.ofDaggerIsometry α hiso` is `α`. -/
@[simp, grind =]
theorem ofDaggerIsometry_toNatTrans {C' : Type u₁} [DaggerCategory.{v₁} C']
    {D' : Type u₂} [DaggerCategory.{v₂} D'] {F G : C' ⥤ D'} [F.IsDagger] [G.IsDagger]
    (α : F ⟶ G) (hiso : ∀ X : C', α.app X ≫ (α.app X)† = 𝟙 (F.obj X)) :
    (AchiralTrans.ofDaggerIsometry α hiso).toNatTrans = α := rfl

end AchiralTrans

/-- Characterization of achiral transformations between strict dagger functors as natural
transformations with isometric components. -/
theorem achiralTrans_ofDaggerFunctor_iff {C' : Type u₁} [DaggerCategory.{v₁} C']
    {D' : Type u₂} [DaggerCategory.{v₂} D'] {F G : C' ⥤ D'} [F.IsDagger] [G.IsDagger]
    (α : F ⟶ G) :
    (∀ X : C', α.app X ≫ (InvolutiveFunctor.ofDaggerFunctor G).preservator.hom.app (op X) ≫
        daggerMap (α.app X) =
      (InvolutiveFunctor.ofDaggerFunctor F).preservator.hom.app (op X)) ↔
      ∀ X : C', α.app X ≫ (α.app X)† = 𝟙 (F.obj X) := by
  simp

/-! ### Achiral naturality of the involutor -/

namespace InvolutiveCategory

/-- The involutor `(InvolutiveCategory.involutor (C := C)).hom : 𝟭 C ⟶ dagger.rightOp ⋙ dagger`
upgraded to an achiral transformation
`InvolutiveFunctor.id C ⟹ InvolutiveCategory.doubleDaggerFunctor C`. -/
def involutorTrans (C' : Type u) [Category.{v} C'] [InvolutiveCategory C'] :
    AchiralTrans (InvolutiveFunctor.id C') (InvolutiveCategory.doubleDaggerFunctor C') :=
  AchiralTrans.ofTether (InvolutiveCategory.involutor (C := C')).hom (fun X ↦ by
    change (involutorIso (daggerObj X)).hom ≫ 𝟙 (daggerObj (daggerObj (daggerObj X))) ≫
      daggerMap (involutorIso X).hom = 𝟙 (daggerObj X)
    simp)

/-- Underlying natural transformation of `InvolutiveCategory.involutorTrans C`. -/
@[simp, grind =]
theorem involutorTrans_toNatTrans (C' : Type u) [Category.{v} C'] [InvolutiveCategory C'] :
    (InvolutiveCategory.involutorTrans C').toNatTrans =
      (InvolutiveCategory.involutor (C := C')).hom := rfl

/-- The inverse involutor `(InvolutiveCategory.involutor (C := C)).inv` upgraded to an achiral
transformation `InvolutiveCategory.doubleDaggerFunctor C ⟹ InvolutiveFunctor.id C`. -/
def involutorTransInv (C' : Type u) [Category.{v} C'] [InvolutiveCategory C'] :
    AchiralTrans (InvolutiveCategory.doubleDaggerFunctor C') (InvolutiveFunctor.id C') :=
  AchiralTrans.ofTether (InvolutiveCategory.involutor (C := C')).inv (fun X ↦ by
    change (involutorIso (daggerObj X)).inv ≫ 𝟙 (daggerObj X) ≫
      daggerMap (involutorIso X).inv = 𝟙 (daggerObj (daggerObj (daggerObj X)))
    simp)

/-- Underlying natural transformation of `InvolutiveCategory.involutorTransInv C`. -/
@[simp, grind =]
theorem involutorTransInv_toNatTrans (C' : Type u) [Category.{v} C'] [InvolutiveCategory C'] :
    (InvolutiveCategory.involutorTransInv C').toNatTrans =
      (InvolutiveCategory.involutor (C := C')).inv := rfl

/-- The underlying natural transformation of `InvolutiveCategory.involutorTrans C` is a natural
isomorphism. -/
instance instIsIsoInvolutorTransToNatTrans (C' : Type u) [Category.{v} C']
    [InvolutiveCategory C'] :
    IsIso (InvolutiveCategory.involutorTrans C').toNatTrans :=
  inferInstanceAs (IsIso (InvolutiveCategory.involutor (C := C')).hom)

/-- `InvolutiveCategory.involutorTrans C` is an invertible 2-cell in `InvolutiveFunctor C C`. -/
instance isIso_involutorTrans (C' : Type u) [Category.{v} C'] [InvolutiveCategory C'] :
    IsIso (C := InvolutiveFunctor C' C') (InvolutiveCategory.involutorTrans C') :=
  ⟨⟨InvolutiveCategory.involutorTransInv C',
    AchiralTrans.ext (InvolutiveCategory.involutor (C := C')).hom_inv_id,
    AchiralTrans.ext (InvolutiveCategory.involutor (C := C')).inv_hom_id⟩⟩

end InvolutiveCategory

end CategoryTheory
