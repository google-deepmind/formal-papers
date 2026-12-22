module

public import PaperLib.CategoryTheory.Monoidal.Convolution
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Right Comodule Objects, Monoidal Bimonoid Modules, and Concrete Hopf Bridges

This module develops internal right comodules over a comonoid object, the monoidal structure on
left modules and right comodules over a bimonoid in a braided monoidal category, antipode
invertibility for commutative or cocommutative Hopf objects, and concrete bridges from `R`-Hopf
algebras and compatible modules to `ModuleCat R`:

1. **Right comodule objects and the category `RightComod`**: `CategoryTheory.RightComodObj` with
   scoped notation `ρ` / `ρ[X]` / `ρ[H, X]` in `CategoryTheory.ComonObj`, regular coaction
   `RightComodObj.regular`, trivial-comonoid instance `RightComodObj.instTensorUnit`,
   extensionality `RightComodObj.ext`, isomorphism transport `RightComodObj.ofIso`, colinear
   morphisms `CategoryTheory.IsRightComodHom`, the category `CategoryTheory.RightComod C H`,
   its faithful conservative forgetful functor `RightComod.forget`, and corestriction
   `RightComod.scalarCorestriction` / `RightComod.comap` along a comonoid morphism.
2. **Monoidal structure on modules and comodules over a bimonoid**: trivial and unit actions
   `ModObj.trivial` and `ModObj.tensorUnit`, diagonal tensor action `ModObj.tensorObj`, the
   monoidal category structure `Mod.instMonoidalCategory` making
   `Mod.forget (D := C) B : Mod C B ⥤ C` strict monoidal (`Mod.instMonoidalForget`), and the
   dual trivial and tensor right coactions `RightComodObj.trivial` and `RightComodObj.tensorObj`.
3. **Antipode invertibility and `ModuleCat` bridges**: `HopfObj.isIso_antipode_of_isCommComonObj`
   and `HopfObj.isIso_antipode_of_comm`, `HopfAlgebra.toHopfObj`,
   `HopfAlgebra.isCommComonObj_toHopfObj_iff`, `HopfAlgebra.modObjOfModule`, and concrete
   non-vacuity witnesses.

## Main declarations

* `CategoryTheory.RightComodObj`, `CategoryTheory.RightComodObj.coaction_comul_flip`,
  `CategoryTheory.RightComodObj.regular`, `CategoryTheory.RightComodObj.instTensorUnit`,
  `CategoryTheory.RightComodObj.ext`, `CategoryTheory.RightComodObj.ofIso`,
  `CategoryTheory.IsRightComodHom`, `CategoryTheory.RightComod`, `CategoryTheory.RightComod.Hom`,
  `CategoryTheory.RightComod.Hom.mk'`, `CategoryTheory.RightComod.Hom.mk''`,
  `CategoryTheory.RightComod.regular`, `CategoryTheory.RightComod.forget`,
  `CategoryTheory.RightComod.scalarCorestriction`, `CategoryTheory.RightComod.comap`.
* `CategoryTheory.ModObj.trivial`, `CategoryTheory.ModObj.trivial_smul`,
  `CategoryTheory.ModObj.tensorUnit`, `CategoryTheory.ModObj.tensorUnit_smul`,
  `CategoryTheory.ModObj.tensorObj`, `CategoryTheory.ModObj.tensorObj_smul`,
  `CategoryTheory.Mod.instMonoidalCategory`, `CategoryTheory.Mod.instMonoidalForget`,
  `bimon_tensorUnit_X`, `bimon_tensorUnit_smul`, `bimon_tensorObj_X`, `bimon_tensorObj_smul`,
  `bimon_whiskerLeft_hom`, `bimon_whiskerRight_hom`, `bimon_tensorHom_hom`,
  `bimon_associator_hom_hom`, `bimon_associator_inv_hom`, `bimon_leftUnitor_hom_hom`,
  `bimon_leftUnitor_inv_hom`, `bimon_rightUnitor_hom_hom`, `bimon_rightUnitor_inv_hom`,
  `CategoryTheory.RightComodObj.trivial`, `CategoryTheory.RightComodObj.trivial_coaction`,
  `CategoryTheory.RightComodObj.tensorObj`, `CategoryTheory.RightComodObj.tensorObj_coaction`.
* `CategoryTheory.HopfObj.isIso_antipode_of_isCommComonObj`,
  `CategoryTheory.HopfObj.isIso_antipode_of_comm`, `HopfAlgebra.toHopfObj`,
  `HopfAlgebra.isCommComonObj_toHopfObj_iff`, `HopfAlgebra.modObjOfModule`.

## References

* Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, *On modules over a
  Hopf brace*, arXiv:2603.22932 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj HopfObj

/-! ### 1. Right Comodule Objects and the Category `RightComod` -/

section RightComodObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- A right comodule object over an internal comonoid `H` in a monoidal category `C` is an
object `X : C` equipped with a coaction `coaction : X ⟶ X ⊗ H` satisfying counitality and
coassociativity. -/
class RightComodObj (H : C) [ComonObj H] (X : C) where
  /-- The right coaction morphism `X ⟶ X ⊗ H`. -/
  coaction : X ⟶ X ⊗ H
  /-- Counitality: applying the counit on `H` recovers `(ρ_ X).inv`. -/
  coaction_counit (H X) : coaction ≫ X ◁ ε[H] = (ρ_ X).inv := by cat_disch
  /-- Coassociativity: coaction followed by `X ◁ Δ[H]` equals double coaction up to
  `(α_ X H H).hom`. -/
  coaction_comul (H X) :
      coaction ≫ X ◁ Δ[H] = coaction ≫ (coaction ▷ H) ≫ (α_ X H H).hom := by cat_disch

namespace RightComodObj

@[inherit_doc] scoped[CategoryTheory.ComonObj] notation "ρ" => RightComodObj.coaction
@[inherit_doc] scoped[CategoryTheory.ComonObj] notation "ρ[" Y "]" =>
  RightComodObj.coaction (X := Y)
@[inherit_doc] scoped[CategoryTheory.ComonObj] notation "ρ[" K ", " Y "]" =>
  RightComodObj.coaction (H := K) (X := Y)

attribute [reassoc (attr := simp)] RightComodObj.coaction_counit RightComodObj.coaction_comul

/-- Flipped coassociativity for a right comodule object:
`ρ[H, X] ≫ (ρ[H, X] ▷ H) = ρ[H, X] ≫ (X ◁ Δ[H]) ≫ (α_ X H H).inv`. -/
@[reassoc]
theorem coaction_comul_flip (H : C) [ComonObj H] (X : C) [RightComodObj H X] :
    ρ[H, X] ≫ (ρ[H, X] ▷ H) = ρ[H, X] ≫ (X ◁ Δ[H]) ≫ (α_ X H H).inv := by
  simp [coaction_comul_assoc]

/-- The regular right coaction of a comonoid object `H` on itself via `Δ[H]`. -/
abbrev regular (H : C) [ComonObj H] : RightComodObj H H where
  coaction := Δ[H]

attribute [local instance] regular in
/-- On the regular right comodule `H`, the coaction equals `Δ[H]`. -/
@[simp]
lemma coaction_eq_comul (H : C) [ComonObj H] : ρ[H, H] = Δ[H] := rfl

attribute [local instance] ComonObj.instTensorUnit in
/-- Every object `X : C` is canonically a right comodule over the trivial comonoid `𝟙_ C` via
`(ρ_ X).inv`. -/
@[simps]
instance instTensorUnit (X : C) : RightComodObj (𝟙_ C) X where
  coaction := (ρ_ X).inv
  coaction_counit := by simp
  coaction_comul := by
    simp only [ComonObj.instTensorUnit_comul]
    monoidal_coherence

/-- Two `RightComodObj H X` structures are equal when their coaction morphisms agree. -/
@[ext]
theorem ext {H X : C} [ComonObj H] (h₁ h₂ : RightComodObj H X)
    (h : h₁.coaction = h₂.coaction) : h₁ = h₂ := by
  cases h₁; cases h₂; subst h; rfl

/-- Transfer a `RightComodObj` structure along a comonoid isomorphism `e₁ : H ≅ H'` and an
ambient isomorphism `e₂ : X ≅ Y`. -/
@[simps! -isSimp, instance_reducible]
def ofIso {H H' : C} [ComonObj H] [ComonObj H'] (e₁ : H ≅ H') [IsComonHom e₁.hom]
    {X Y : C} (e₂ : X ≅ Y) [RightComodObj H X] : RightComodObj H' Y where
  coaction := e₂.inv ≫ ρ[H, X] ≫ (e₂.hom ⊗ₘ e₁.hom)
  coaction_counit := by
    rw [Category.assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, IsComonHom.hom_counit, tensorHom_def',
      RightComodObj.coaction_counit_assoc, ← rightUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  coaction_comul := by
    rw [Category.assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, IsComonHom.hom_comul]
    have hL :
        (X ◁ Δ[H]) ≫ (e₂.hom ⊗ₘ (e₁.hom ⊗ₘ e₁.hom)) =
          e₂.hom ⊗ₘ (Δ[H] ≫ (e₁.hom ⊗ₘ e₁.hom)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [← hL, RightComodObj.coaction_comul_assoc]
    have hmid : (e₂.hom ⊗ₘ e₁.hom) ≫ (e₂.inv ▷ H') = X ◁ e₁.hom := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.comp_id, id_tensorHom]
    have htail :
        (X ◁ e₁.hom) ≫ (ρ[H, X] ▷ H') ≫ ((e₂.hom ⊗ₘ e₁.hom) ▷ H') ≫ (α_ Y H' H').hom =
          (ρ[H, X] ▷ H) ≫ (α_ X H H).hom ≫ (e₂.hom ⊗ₘ (e₁.hom ⊗ₘ e₁.hom)) := by
      rw [whisker_exchange_assoc]
      congr 1
      rw [whisker_exchange_assoc, ← tensorHom_def_assoc, associator_naturality]
    simp only [Category.assoc, comp_whiskerRight, reassoc_of% hmid]
    rw [htail]

end RightComodObj

open scoped ComonObj

/-- A morphism `f : M ⟶ N` between right `H`-comodules is right `H`-colinear if it commutes
with the coaction maps. -/
class IsRightComodHom (H : C) [ComonObj H] {M N : C} [RightComodObj H M]
    [RightComodObj H N] (f : M ⟶ N) : Prop where
  /-- Compatibility of `f` with the right coaction maps. -/
  coaction_hom (f) : f ≫ ρ[H, N] = ρ[H, M] ≫ (f ▷ H) := by cat_disch

attribute [reassoc (attr := simp)] IsRightComodHom.coaction_hom

instance (H : C) [ComonObj H] (M : C) [RightComodObj H M] : IsRightComodHom H (𝟙 M) where

instance (H : C) [ComonObj H] {M N O : C} [RightComodObj H M] [RightComodObj H N]
    [RightComodObj H O] (f : M ⟶ N) (g : N ⟶ O) [IsRightComodHom H f] [IsRightComodHom H g] :
    IsRightComodHom H (f ≫ g) where

instance (H : C) [ComonObj H] {M N : C} [RightComodObj H M] [RightComodObj H N]
    (f : M ≅ N) [IsRightComodHom H f.hom] : IsRightComodHom H f.inv where
  coaction_hom := by simp [Iso.inv_comp_eq]

instance (H : C) [ComonObj H] {M N : C} [RightComodObj H M] [RightComodObj H N]
    (f : M ⟶ N) [IsRightComodHom H f] [IsIso f] : IsRightComodHom H (inv f) where
  coaction_hom := by simp [IsIso.inv_comp_eq]

variable (C) in
/-- A right comodule object for a comonoid object `H` in a monoidal category `C`. -/
structure RightComod (H : C) [ComonObj H] where
  /-- The underlying object in `C`. -/
  X : C
  [comod : RightComodObj H X]

attribute [instance] RightComod.comod

namespace RightComod

variable {H : C} [ComonObj H]

/-- A morphism of right `H`-comodule objects. -/
@[ext]
structure Hom (M N : RightComod C H) where
  /-- The underlying morphism in `C`. -/
  hom : M.X ⟶ N.X
  [isRightComodHom : IsRightComodHom H hom]

attribute [instance] Hom.isRightComodHom

/-- Construct a morphism in `RightComod C H` from a morphism `f : M.X ⟶ N.X` and an explicit
colinearity proof. -/
@[simps!]
def Hom.mk' {M N : RightComod C H} (f : M.X ⟶ N.X)
    (coaction_hom : f ≫ ρ[H, N.X] = ρ[H, M.X] ≫ (f ▷ H) := by cat_disch) : Hom M N :=
  let _ : IsRightComodHom H f := ⟨coaction_hom⟩
  ⟨f⟩

/-- Construct a morphism in `RightComod C H` between unbundled `[RightComodObj H M]` and
`[RightComodObj H N]`. -/
@[simps!]
def Hom.mk'' {M N : C} [RightComodObj H M] [RightComodObj H N] (f : M ⟶ N)
    (coaction_hom : f ≫ ρ[H, N] = ρ[H, M] ≫ (f ▷ H) := by cat_disch) :
    Hom (.mk (H := H) M) (.mk (H := H) N) :=
  let _ : IsRightComodHom H f := ⟨coaction_hom⟩
  ⟨f⟩

/-- The identity morphism on a right comodule object. -/
@[simps]
def id (M : RightComod C H) : Hom M M where
  hom := 𝟙 M.X

instance homInhabited (M : RightComod C H) : Inhabited (Hom M M) := ⟨id M⟩

/-- Composition of right comodule morphisms. -/
@[simps]
def comp {M N O : RightComod C H} (f : Hom M N) (g : Hom N O) : Hom M O where
  hom := f.hom ≫ g.hom

instance : Category (RightComod C H) where
  Hom M N := Hom M N
  id := id
  comp f g := comp f g

/-- Extensionality for morphisms in `RightComod C H`. -/
@[ext]
lemma hom_ext {M N : RightComod C H} (f₁ f₂ : M ⟶ N) (h : f₁.hom = f₂.hom) : f₁ = f₂ :=
  Hom.ext h

@[simp]
theorem id_hom' (M : RightComod C H) : (𝟙 M : M ⟶ M).hom = 𝟙 M.X := rfl

@[simp]
theorem comp_hom' {M N K : RightComod C H} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

variable (H) in
/-- A comonoid object `H` viewed as a right comodule over itself via `RightComodObj.regular`. -/
@[simps]
def regular : RightComod C H :=
  let _ : RightComodObj H H := .regular H
  ⟨H⟩

instance : Inhabited (RightComod C H) := ⟨regular H⟩

variable (H) in
/-- The forgetful functor from right `H`-comodule objects to `C`. -/
@[simps]
def forget : RightComod C H ⥤ C where
  obj M := M.X
  map f := f.hom

instance instFaithfulForget : (forget (C := C) H).Faithful where
  map_injective h := Hom.ext h

instance instReflectsIsomorphismsForget :
    (forget (C := C) H).ReflectsIsomorphisms where
  reflects f e :=
    have _ : IsIso f.hom := e
    ⟨⟨⟨inv f.hom⟩, by ext; simp, by ext; simp⟩⟩

/-- Construct an isomorphism in `RightComod C H` from a right `H`-colinear isomorphism in `C`. -/
@[simps, implicit_reducible]
def mkIso' {M N : C} [RightComodObj H M] [RightComodObj H N] (e : M ≅ N)
    [IsRightComodHom H e.hom] : mk (H := H) M ≅ mk (H := H) N where
  hom := Hom.mk e.hom
  inv := Hom.mk e.inv

/-- Construct an isomorphism in `RightComod C H` from an isomorphism `e : M.X ≅ N.X` together with
forward colinearity. -/
abbrev mkIso {M N : RightComod C H} (e : M.X ≅ N.X)
    (coaction_f : e.hom ≫ ρ[H, N.X] = ρ[H, M.X] ≫ (e.hom ▷ H) := by cat_disch) : M ≅ N :=
  have : IsRightComodHom H e.hom := ⟨coaction_f⟩
  ⟨⟨e.hom⟩, ⟨e.inv⟩, by cat_disch, by cat_disch⟩

section Corestriction

variable {H' : C} [ComonObj H'] (f : H ⟶ H') [IsComonHom f]

/-- Corestriction of scalars along a comonoid morphism `f : H ⟶ H'`: any right `H`-comodule
`M` becomes a right `H'`-comodule with coaction `ρ[H, M] ≫ (M ◁ f)`. -/
@[simps!, instance_reducible]
def scalarCorestriction (M : C) [RightComodObj H M] : RightComodObj H' M where
  coaction := ρ[H, M] ≫ (M ◁ f)
  coaction_counit := by
    rw [Category.assoc, ← whiskerLeft_comp, IsComonHom.hom_counit,
      RightComodObj.coaction_counit]
  coaction_comul := by
    rw [Category.assoc, ← whiskerLeft_comp, IsComonHom.hom_comul, whiskerLeft_comp,
      RightComodObj.coaction_comul_assoc]
    have h₁ : (M ◁ (f ⊗ₘ f)) = (M ◁ (f ▷ H)) ≫ (M ◁ (H' ◁ f)) := by
      rw [tensorHom_def, whiskerLeft_comp]
    have h₂ : (M ◁ f) ≫ ((ρ[H, M] ≫ (M ◁ f)) ▷ H') =
        (ρ[H, M] ▷ H) ≫ ((M ◁ f) ▷ H) ≫ ((M ⊗ H') ◁ f) := by
      rw [comp_whiskerRight, whisker_exchange_assoc, whisker_exchange]
    rw [Category.assoc ρ[H, M] (M ◁ f), reassoc_of% h₂]
    congr 2
    rw [← tensorHom_def_assoc, ← id_tensorHom, ← id_tensorHom, associator_naturality]

/-- A right `H`-colinear morphism `g : M ⟶ N` remains right `H'`-colinear after corestriction
along `f : H ⟶ H'`. -/
lemma scalarCorestriction_hom (M N : C) [RightComodObj H M] [RightComodObj H N] (g : M ⟶ N)
    [IsRightComodHom H g] :
    @IsRightComodHom C _ _ H' _ M N (scalarCorestriction f M) (scalarCorestriction f N) g :=
  @IsRightComodHom.mk C _ _ H' _ M N (scalarCorestriction f M) (scalarCorestriction f N) g <| by
    dsimp only [RightComodObj.coaction, scalarCorestriction]
    rw [IsRightComodHom.coaction_hom_assoc, Category.assoc, whisker_exchange]

/-- A comonoid morphism `f : H ⟶ H'` induces the corestriction functor
`RightComod C H ⥤ RightComod C H'`. -/
@[simps]
def comap : RightComod C H ⥤ RightComod C H' where
  obj M :=
    let _ := scalarCorestriction f M.X
    ⟨M.X⟩
  map {M N} g :=
    let _ := scalarCorestriction f M.X
    let _ := scalarCorestriction f N.X
    let _ := scalarCorestriction_hom f M.X N.X g.hom
    ⟨g.hom⟩

end Corestriction

end RightComod

end RightComodObj

/-! ### 2. Tensor Products and Unit Actions Over a Bimonoid -/

section BimonoidActions

open scoped MonObj ComonObj ModObj MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

namespace ModObj

/-- The trivial left `B`-module structure on an object `M : C` via `ε[B] ▷ M ≫ (λ_ M).hom`. -/
@[instance_reducible]
def trivial (B : C) [BimonObj B] (M : C) : ModObj B M where
  smul := ε[B] ▷ M ≫ (λ_ M).hom
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    rw [← comp_whiskerRight_assoc, BimonObj.one_counit, id_whiskerRight, Category.id_comp]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    rw [← comp_whiskerRight_assoc, Bimon.mul_counit, comp_whiskerRight_assoc]
    have h₁ : ((ε[B] ⊗ₘ ε[B]) ▷ M) ≫ (α_ (𝟙_ C) (𝟙_ C) M).hom =
        (α_ B B M).hom ≫ (B ◁ (ε[B] ▷ M)) ≫ (ε[B] ▷ (𝟙_ C ⊗ M)) := by
      rw [← tensorHom_id, ← tensorHom_id, associator_naturality, tensorHom_def']
    rw [unitors_equal, ← triangle_assoc, ← Category.assoc ((ε[B] ⊗ₘ ε[B]) ▷ M), h₁]
    simp only [Category.assoc, whiskerLeft_comp, ← whisker_exchange_assoc]

/-- Evaluating the trivial left `B`-action on `M` returns `ε[B] ▷ M ≫ (λ_ M).hom`. -/
@[simp]
lemma trivial_smul (B : C) [BimonObj B] (M : C) :
    (trivial B M).smul = ε[B] ▷ M ≫ (λ_ M).hom := rfl

/-- The trivial left `B`-module structure on the tensor unit `𝟙_ C` via
`ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom`. -/
@[instance_reducible]
def tensorUnit (B : C) [BimonObj B] : ModObj B (𝟙_ C) :=
  trivial B (𝟙_ C)

/-- Evaluating the unit left `B`-action on `𝟙_ C` returns `ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom`. -/
@[simp]
lemma tensorUnit_smul (B : C) [BimonObj B] :
    (tensorUnit B).smul = ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := rfl

/-- Alternative form of `ModObj.tensorUnit_smul` using the right unitor: `(ρ_ B).hom ≫ ε[B]`. -/
lemma tensorUnit_smul_eq_rightUnitor (B : C) [BimonObj B] :
    (tensorUnit B).smul = (ρ_ B).hom ≫ ε[B] := by
  rw [tensorUnit_smul, unitors_equal, rightUnitor_naturality]

/-- The diagonal tensor product left `B`-module structure on `M ⊗ N` over a bimonoid `B`:
`(Δ[B] ▷ (M ⊗ N)) ≫ tensorμ B B M N ≫ (γ[B, M] ⊗ₘ γ[B, N])`. -/
@[instance_reducible]
def tensorObj (B : C) [BimonObj B] (M N : C) [ModObj B M] [ModObj B N] :
    ModObj B (M ⊗ N) where
  smul := (Δ[B] ▷ (M ⊗ N)) ≫ tensorμ B B M N ≫ (γ[B, M] ⊗ₘ γ[B, N])
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    rw [← comp_whiskerRight_assoc, Bimon.one_comul, comp_whiskerRight_assoc,
      tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, one_smul_self, one_smul_self,
      ← tensor_left_unitality]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    rw [← comp_whiskerRight_assoc, BimonObj.mul_comul, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
    rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, mul_smul_self, mul_smul_self,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, tensor_associativity_assoc]
    have hcomm :
        tensorμ B B (B ⊗ M) (B ⊗ N) ≫ (B ◁ γ[B, M] ⊗ₘ B ◁ γ[B, N]) =
          ((B ⊗ B) ◁ (γ[B, M] ⊗ₘ γ[B, N])) ≫ tensorμ B B M N := by
      rw [← tensorμ_natural_right]
    rw [reassoc_of% hcomm]
    have hassoc :
        ((Δ[B] ⊗ₘ Δ[B]) ▷ (M ⊗ N)) ≫ (α_ (B ⊗ B) (B ⊗ B) (M ⊗ N)).hom =
          (α_ B B (M ⊗ N)).hom ≫ (B ◁ (Δ[B] ▷ (M ⊗ N))) ≫
            (Δ[B] ▷ ((B ⊗ B) ⊗ (M ⊗ N))) := by
      rw [← tensorHom_id, associator_naturality, tensorHom_def', tensorHom_id]
    rw [reassoc_of% hassoc]
    congr 1
    simp only [whiskerLeft_comp, Category.assoc]
    congr 1
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc]

/-- Evaluating the tensor-product left `B`-action on `M ⊗ N` returns
`(Δ[B] ▷ (M ⊗ N)) ≫ tensorμ B B M N ≫ (γ[B, M] ⊗ₘ γ[B, N])`. -/
@[simp]
lemma tensorObj_smul (B : C) [BimonObj B] (M N : C) [ModObj B M] [ModObj B N] :
    (tensorObj B M N).smul = (Δ[B] ▷ (M ⊗ N)) ≫ tensorμ B B M N ≫ (γ[B, M] ⊗ₘ γ[B, N]) := rfl

scoped[CategoryTheory.MonoidalMod] attribute [instance] ModObj.tensorUnit ModObj.tensorObj

/-- Every morphism `f : M ⟶ N` in `C` is `B`-linear with respect to the trivial `B`-module
structures `ModObj.trivial B M` and `ModObj.trivial B N`. -/
lemma isModHom_trivial (B : C) [BimonObj B] {M N : C} (f : M ⟶ N) :
    @IsModHom C _ _ C _ _ B _ M N (trivial B M) (trivial B N) f :=
  @IsModHom.mk C _ _ C _ _ B _ M N (trivial B M) (trivial B N) f <| by
    simp only [ModObj.smul, selfLeftAction_actionHomRight, Category.assoc,
      ← leftUnitor_naturality, ← whisker_exchange_assoc]

end ModObj

section ModMonoidalHelpers

variable (B : C) [BimonObj B]

/-- Left whiskering in `C` by a `B`-module preserves `B`-linearity for the diagonal tensor
action `ModObj.tensorObj`. -/
lemma isModHom_tensor_whiskerLeft (X : C) [ModObj B X] {Y Z : C} [ModObj B Y] [ModObj B Z]
    (g : Y ⟶ Z) [IsModHom B g] :
    @IsModHom C _ _ C _ _ B _ (X ⊗ Y) (X ⊗ Z)
      (ModObj.tensorObj B X Y) (ModObj.tensorObj B X Z) (X ◁ g) :=
  @IsModHom.mk C _ _ C _ _ B _ (X ⊗ Y) (X ⊗ Z)
      (ModObj.tensorObj B X Y) (ModObj.tensorObj B X Z) (X ◁ g) <| by
    simp only [ModObj.smul, selfLeftAction_actionHomRight, Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, IsModHom.smul_hom,
      selfLeftAction_actionHomRight]
    have h₁ :
        (γ[B, X] ⊗ₘ (B ◁ g ≫ γ[B, Z])) =
          ((B ◁ 𝟙 X) ⊗ₘ (B ◁ g)) ≫ (γ[B, X] ⊗ₘ γ[B, Z]) := by
      rw [whiskerLeft_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h₁, ← tensorμ_natural_right_assoc, id_tensorHom, ← whisker_exchange_assoc]

/-- Right whiskering in `C` by a `B`-module preserves `B`-linearity for the diagonal tensor
action `ModObj.tensorObj`. -/
lemma isModHom_tensor_whiskerRight {X Y : C} [ModObj B X] [ModObj B Y] (f : X ⟶ Y)
    [IsModHom B f] (Z : C) [ModObj B Z] :
    @IsModHom C _ _ C _ _ B _ (X ⊗ Z) (Y ⊗ Z)
      (ModObj.tensorObj B X Z) (ModObj.tensorObj B Y Z) (f ▷ Z) :=
  @IsModHom.mk C _ _ C _ _ B _ (X ⊗ Z) (Y ⊗ Z)
      (ModObj.tensorObj B X Z) (ModObj.tensorObj B Y Z) (f ▷ Z) <| by
    simp only [ModObj.smul, selfLeftAction_actionHomRight, Category.assoc]
    rw [← tensorHom_id f, tensorHom_comp_tensorHom, Category.comp_id, IsModHom.smul_hom,
      selfLeftAction_actionHomRight]
    have h₁ :
        ((B ◁ f ≫ γ[B, Y]) ⊗ₘ γ[B, Z]) =
          ((B ◁ f) ⊗ₘ (B ◁ 𝟙 Z)) ≫ (γ[B, Y] ⊗ₘ γ[B, Z]) := by
      rw [whiskerLeft_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h₁, ← tensorμ_natural_right_assoc, tensorHom_id, ← whisker_exchange_assoc]

/-- Tensor product of `B`-linear morphisms preserves `B`-linearity for `ModObj.tensorObj`. -/
lemma isModHom_tensor_hom {X₁ Y₁ X₂ Y₂ : C} [ModObj B X₁] [ModObj B Y₁] [ModObj B X₂]
    [ModObj B Y₂] (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsModHom B f] [IsModHom B g] :
    @IsModHom C _ _ C _ _ B _ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)
      (ModObj.tensorObj B X₁ X₂) (ModObj.tensorObj B Y₁ Y₂) (f ⊗ₘ g) := by
  let _ := ModObj.tensorObj B X₁ X₂
  let _ := ModObj.tensorObj B Y₁ Y₂
  let _ := ModObj.tensorObj B Y₁ X₂
  have _ : IsModHom B (f ▷ X₂) := isModHom_tensor_whiskerRight B f X₂
  have _ : IsModHom B (Y₁ ◁ g) := isModHom_tensor_whiskerLeft B Y₁ g
  rw [tensorHom_def]
  infer_instance

/-- The associator `(α_ X Y Z).hom` in `C` is `B`-linear for `ModObj.tensorObj`. -/
lemma isModHom_tensor_associator_hom (X Y Z : C) [ModObj B X] [ModObj B Y] [ModObj B Z] :
    @IsModHom C _ _ C _ _ B _ ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))
      (let _ := ModObj.tensorObj B X Y; ModObj.tensorObj B (X ⊗ Y) Z)
      (let _ := ModObj.tensorObj B Y Z; ModObj.tensorObj B X (Y ⊗ Z))
      (α_ X Y Z).hom :=
  @IsModHom.mk C _ _ C _ _ B _ ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))
      (let _ := ModObj.tensorObj B X Y; ModObj.tensorObj B (X ⊗ Y) Z)
      (let _ := ModObj.tensorObj B Y Z; ModObj.tensorObj B X (Y ⊗ Z))
      (α_ X Y Z).hom <| by
    simp only [ModObj.smul, selfLeftAction_actionHomRight]
    have hsplit :
        (((Δ[B] ▷ (X ⊗ Y)) ≫ tensorμ B B X Y ≫ (γ[B, X] ⊗ₘ γ[B, Y])) ⊗ₘ
            (γ[B, Z] : B ⊗ Z ⟶ Z)) =
          ((Δ[B] ▷ (X ⊗ Y)) ▷ (B ⊗ Z)) ≫ (tensorμ B B X Y ▷ (B ⊗ Z)) ≫
            ((γ[B, X] ⊗ₘ γ[B, Y]) ⊗ₘ (γ[B, Z] : B ⊗ Z ⟶ Z)) := by
      rw [← tensorHom_id (Δ[B] ▷ (X ⊗ Y)), ← tensorHom_id (tensorμ B B X Y),
        tensorHom_comp_tensorHom, Category.id_comp, tensorHom_comp_tensorHom, Category.id_comp]
    change (Δ[B] ▷ ((X ⊗ Y) ⊗ Z) ≫ tensorμ B B (X ⊗ Y) Z ≫
        (((Δ[B] ▷ (X ⊗ Y)) ≫ tensorμ B B X Y ≫ (γ[B, X] ⊗ₘ γ[B, Y])) ⊗ₘ
          (γ[B, Z] : B ⊗ Z ⟶ Z))) ≫ (α_ X Y Z).hom = _
    rw [Category.assoc, Category.assoc, hsplit, Category.assoc, Category.assoc,
      associator_naturality]
    have hnat :
        tensorμ B B (X ⊗ Y) Z ≫ ((Δ[B] ▷ (X ⊗ Y)) ▷ (B ⊗ Z)) =
          ((Δ[B] ▷ B) ▷ ((X ⊗ Y) ⊗ Z)) ≫ tensorμ (B ⊗ B) B (X ⊗ Y) Z := by
      rw [← tensorHom_id (Δ[B] ▷ (X ⊗ Y)), ← id_whiskerRight B Z, ← tensorμ_natural_left,
        tensorHom_id]
    rw [reassoc_of% hnat]
    have hcomp :
        (Δ[B] ▷ ((X ⊗ Y) ⊗ Z)) ≫ ((Δ[B] ▷ B) ▷ ((X ⊗ Y) ⊗ Z)) ≫
            ((α_ B B B).hom ⊗ₘ (α_ X Y Z).hom) =
          (B ◁ (α_ X Y Z).hom) ≫ (Δ[B] ▷ (X ⊗ (Y ⊗ Z))) ≫
            ((𝟙 B ⊗ₘ Δ[B]) ▷ (X ⊗ (Y ⊗ Z))) := by
      rw [← comp_whiskerRight_assoc, ← tensorHom_id (Δ[B] ≫ Δ[B] ▷ B), tensorHom_comp_tensorHom,
        Category.id_comp, Category.assoc, ← ComonObj.comul_assoc,
        ← Category.id_comp (Δ[B] ≫ B ◁ Δ[B]), ← Category.comp_id (α_ X Y Z).hom,
        ← tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id,
        Category.comp_id, comp_whiskerRight, id_tensorHom]
    rw [associator_monoidal_assoc, reassoc_of% hcomp]
    congr 2
    rw [tensorμ_natural_left_assoc, id_whiskerRight]
    have htail :
        (𝟙 (B ⊗ X) ⊗ₘ (Δ[B] ▷ (Y ⊗ Z))) ≫ ((B ⊗ X) ◁ tensorμ B B Y Z) ≫
            (γ[B, X] ⊗ₘ (γ[B, Y] ⊗ₘ γ[B, Z])) =
          (γ[B, X] ⊗ₘ ((Δ[B] ▷ (Y ⊗ Z)) ≫ tensorμ B B Y Z ≫ (γ[B, Y] ⊗ₘ γ[B, Z]))) := by
      rw [← id_tensorHom (B ⊗ X), tensorHom_comp_tensorHom_assoc, Category.id_comp,
        tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
    rw [htail]

/-- The left unitor `(λ_ X).hom` in `C` is `B`-linear with respect to `ModObj.tensorUnit B`. -/
lemma isModHom_tensor_leftUnitor_hom (X : C) [ModObj B X] :
    @IsModHom C _ _ C _ _ B _ (𝟙_ C ⊗ X) X
      (let _ := ModObj.tensorUnit B; ModObj.tensorObj B (𝟙_ C) X) _ (λ_ X).hom :=
  @IsModHom.mk C _ _ C _ _ B _ (𝟙_ C ⊗ X) X
      (let _ := ModObj.tensorUnit B; ModObj.tensorObj B (𝟙_ C) X) _ (λ_ X).hom <| by
    simp only [ModObj.smul, selfLeftAction_actionHomRight]
    have hsplit :
        (((ε[B] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ γ[B, X]) =
          ((ε[B] ▷ 𝟙_ C) ⊗ₘ (𝟙 B ▷ X)) ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (B ⊗ X)) ≫
            (𝟙 (𝟙_ C) ⊗ₘ γ[B, X]) := by
      rw [id_whiskerRight, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp, Category.id_comp]
    rw [Category.assoc, Category.assoc, hsplit, Category.assoc, ← tensorμ_natural_left_assoc,
      tensorHom_id ε[B], ← comp_whiskerRight_assoc, ComonObj.counit_comul,
      id_tensorHom, Category.assoc, tensorHom_id (λ_ (𝟙_ C)).hom,
      leftUnitor_naturality]
    have hleft :
        tensorμ (𝟙_ C) B (𝟙_ C) X ≫ ((λ_ (𝟙_ C)).hom ▷ (B ⊗ X)) ≫ (λ_ (B ⊗ X)).hom =
          (λ_ B).hom ⊗ₘ (λ_ X).hom :=
      (leftUnitor_monoidal B X).symm
    rw [reassoc_of% hleft, ← tensorHom_id (λ_ B).inv, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, id_tensorHom, Category.id_comp]

/-- The right unitor `(ρ_ X).hom` in `C` is `B`-linear with respect to `ModObj.tensorUnit B`. -/
lemma isModHom_tensor_rightUnitor_hom (X : C) [ModObj B X] :
    @IsModHom C _ _ C _ _ B _ (X ⊗ 𝟙_ C) X
      (let _ := ModObj.tensorUnit B; ModObj.tensorObj B X (𝟙_ C)) _ (ρ_ X).hom :=
  @IsModHom.mk C _ _ C _ _ B _ (X ⊗ 𝟙_ C) X
      (let _ := ModObj.tensorUnit B; ModObj.tensorObj B X (𝟙_ C)) _ (ρ_ X).hom <| by
    simp only [ModObj.smul, selfLeftAction_actionHomRight]
    have hsplit :
        (γ[B, X] ⊗ₘ ((ε[B] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom)) =
          ((𝟙 B ▷ X) ⊗ₘ (ε[B] ▷ 𝟙_ C)) ≫ (𝟙 (B ⊗ X) ⊗ₘ (λ_ (𝟙_ C)).hom) ≫
            (γ[B, X] ⊗ₘ 𝟙 (𝟙_ C)) := by
      rw [id_whiskerRight, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id, Category.id_comp]
    rw [Category.assoc, Category.assoc, hsplit, Category.assoc, ← tensorμ_natural_left_assoc,
      id_tensorHom B ε[B], ← comp_whiskerRight_assoc, ComonObj.comul_counit,
      tensorHom_id, Category.assoc, id_tensorHom (B ⊗ X) (λ_ (𝟙_ C)).hom,
      rightUnitor_naturality]
    have hright :
        tensorμ B (𝟙_ C) X (𝟙_ C) ≫ ((B ⊗ X) ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ (B ⊗ X)).hom =
          (ρ_ B).hom ⊗ₘ (ρ_ X).hom :=
      (rightUnitor_monoidal B X).symm
    rw [reassoc_of% hright, ← tensorHom_id (ρ_ B).inv, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, id_tensorHom, Category.id_comp]

end ModMonoidalHelpers

namespace Mod

section Braided

/-- The monoidal category structure data on `Mod C B` for a bimonoid `B` in a braided monoidal
category `C`, given by the trivial action on `𝟙_ C` and the diagonal tensor action on `M ⊗ N`. -/
@[instance_reducible]
def instMonoidalCategoryStruct (B : C) [BimonObj B] :
    MonoidalCategoryStruct (Mod C B) where
  tensorObj M N :=
    let _ := ModObj.tensorObj B M.X N.X
    ⟨M.X ⊗ N.X⟩
  whiskerLeft M N₁ N₂ g :=
    let _ := ModObj.tensorObj B M.X N₁.X
    let _ := ModObj.tensorObj B M.X N₂.X
    let _ := isModHom_tensor_whiskerLeft B M.X g.hom
    ⟨M.X ◁ g.hom⟩
  whiskerRight {M₁ M₂} f N :=
    let _ := ModObj.tensorObj B M₁.X N.X
    let _ := ModObj.tensorObj B M₂.X N.X
    let _ := isModHom_tensor_whiskerRight B f.hom N.X
    ⟨f.hom ▷ N.X⟩
  tensorHom {M₁ N₁ M₂ N₂} f g :=
    let _ := ModObj.tensorObj B M₁.X M₂.X
    let _ := ModObj.tensorObj B N₁.X N₂.X
    let _ := isModHom_tensor_hom B f.hom g.hom
    ⟨f.hom ⊗ₘ g.hom⟩
  tensorUnit :=
    let _ := ModObj.tensorUnit B
    ⟨𝟙_ C⟩
  associator M N P :=
    let _ := ModObj.tensorObj B M.X N.X
    let _ := ModObj.tensorObj B (M.X ⊗ N.X) P.X
    let _ := ModObj.tensorObj B N.X P.X
    let _ := ModObj.tensorObj B M.X (N.X ⊗ P.X)
    let _ := isModHom_tensor_associator_hom B M.X N.X P.X
    { hom := ⟨(α_ M.X N.X P.X).hom⟩
      inv := ⟨(α_ M.X N.X P.X).inv⟩ }
  leftUnitor M :=
    let _ := ModObj.tensorUnit B
    let _ := ModObj.tensorObj B (𝟙_ C) M.X
    let _ := isModHom_tensor_leftUnitor_hom B M.X
    { hom := ⟨(λ_ M.X).hom⟩
      inv := ⟨(λ_ M.X).inv⟩ }
  rightUnitor M :=
    let _ := ModObj.tensorUnit B
    let _ := ModObj.tensorObj B M.X (𝟙_ C)
    let _ := isModHom_tensor_rightUnitor_hom B M.X
    { hom := ⟨(ρ_ M.X).hom⟩
      inv := ⟨(ρ_ M.X).inv⟩ }

scoped[CategoryTheory.BimonObj] attribute [instance] Mod.instMonoidalCategoryStruct
open scoped CategoryTheory.BimonObj

section StructLemmas

variable {B : C} [BimonObj B]

lemma bimon_tensorUnit_X : (𝟙_ (Mod C B)).X = 𝟙_ C := rfl

lemma bimon_tensorUnit_smul :
    γ[B, (𝟙_ (Mod C B)).X] = ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := rfl

lemma bimon_tensorObj_X (M N : Mod C B) : (M ⊗ N).X = M.X ⊗ N.X := rfl

lemma bimon_tensorObj_smul (M N : Mod C B) :
    γ[B, (M ⊗ N).X] = (Δ[B] ▷ (M.X ⊗ N.X)) ≫ tensorμ B B M.X N.X ≫ (γ[B, M.X] ⊗ₘ γ[B, N.X]) :=
  rfl

lemma bimon_whiskerLeft_hom (M : Mod C B) {N₁ N₂ : Mod C B} (g : N₁ ⟶ N₂) :
    (M ◁ g).hom = M.X ◁ g.hom := rfl

lemma bimon_whiskerRight_hom {M₁ M₂ : Mod C B} (f : M₁ ⟶ M₂) (N : Mod C B) :
    (f ▷ N).hom = f.hom ▷ N.X := rfl

lemma bimon_tensorHom_hom {M₁ N₁ M₂ N₂ : Mod C B} (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

lemma bimon_associator_hom_hom (M N P : Mod C B) :
    (α_ M N P).hom.hom = (α_ M.X N.X P.X).hom := rfl

lemma bimon_associator_inv_hom (M N P : Mod C B) :
    (α_ M N P).inv.hom = (α_ M.X N.X P.X).inv := rfl

lemma bimon_leftUnitor_hom_hom (M : Mod C B) : (λ_ M).hom.hom = (λ_ M.X).hom := rfl

lemma bimon_leftUnitor_inv_hom (M : Mod C B) : (λ_ M).inv.hom = (λ_ M.X).inv := rfl

lemma bimon_rightUnitor_hom_hom (M : Mod C B) : (ρ_ M).hom.hom = (ρ_ M.X).hom := rfl

lemma bimon_rightUnitor_inv_hom (M : Mod C B) : (ρ_ M).inv.hom = (ρ_ M.X).inv := rfl

scoped[CategoryTheory.BimonObj] attribute [simp]
  Mod.bimon_tensorUnit_X Mod.bimon_tensorUnit_smul Mod.bimon_tensorObj_X Mod.bimon_tensorObj_smul
  Mod.bimon_whiskerLeft_hom Mod.bimon_whiskerRight_hom Mod.bimon_tensorHom_hom
  Mod.bimon_associator_hom_hom Mod.bimon_associator_inv_hom
  Mod.bimon_leftUnitor_hom_hom Mod.bimon_leftUnitor_inv_hom
  Mod.bimon_rightUnitor_hom_hom Mod.bimon_rightUnitor_inv_hom

end StructLemmas

private lemma mod_forget_obj (B : C) [BimonObj B] (M : Mod C B) :
    (Mod.forget (D := C) B).obj M = M.X := rfl

/-- Data exhibiting `Mod.forget (D := C) B : Mod C B ⥤ C` as a strict monoidal inducing
functor for a bimonoid `B`. -/
def bimonInducingFunctorData (B : C) [BimonObj B] :
    Monoidal.InducingFunctorData (Mod.forget (D := C) B) where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  whiskerLeft_eq := fun _ _ _ _ ↦ by simp [mod_forget_obj]
  whiskerRight_eq := fun _ _ ↦ by simp [mod_forget_obj]
  tensorHom_eq := fun _ _ ↦ by simp [mod_forget_obj]
  associator_eq := fun _ _ _ ↦ by simp [mod_forget_obj]
  leftUnitor_eq := fun _ ↦ by simp [mod_forget_obj]
  rightUnitor_eq := fun _ ↦ by simp [mod_forget_obj]

/-- The monoidal category structure on `Mod C B` for a bimonoid `B` in a braided monoidal
category `C`. -/
@[instance_reducible]
def instMonoidalCategory (B : C) [BimonObj B] : MonoidalCategory (Mod C B) :=
  let _ : (Mod.forget (D := C) B).Faithful := ⟨fun h ↦ Mod.Hom.ext h⟩
  Monoidal.induced (Mod.forget (D := C) B) (bimonInducingFunctorData B)

scoped[CategoryTheory.BimonObj] attribute [instance] Mod.instMonoidalCategory

/-- The forgetful functor `Mod.forget (D := C) B : Mod C B ⥤ C` is strict monoidal. -/
@[instance_reducible]
def instMonoidalForget (B : C) [BimonObj B] : (Mod.forget (D := C) B).Monoidal :=
  let _ : (Mod.forget (D := C) B).Faithful := ⟨fun h ↦ Mod.Hom.ext h⟩
  Functor.CoreMonoidal.toMonoidal
    (Monoidal.fromInducedCoreMonoidal (Mod.forget (D := C) B) (bimonInducingFunctorData B))

scoped[CategoryTheory.BimonObj] attribute [instance] Mod.instMonoidalForget

section Lemmas

variable {B : C} [BimonObj B]

lemma bimon_forget_ε : Functor.LaxMonoidal.ε (Mod.forget (D := C) B) = 𝟙 (𝟙_ C) := rfl

lemma bimon_forget_η : Functor.OplaxMonoidal.η (Mod.forget (D := C) B) = 𝟙 (𝟙_ C) := rfl

lemma bimon_forget_μ (M N : Mod C B) :
    Functor.LaxMonoidal.μ (Mod.forget (D := C) B) M N = 𝟙 (M.X ⊗ N.X) := rfl

lemma bimon_forget_δ (M N : Mod C B) :
    Functor.OplaxMonoidal.δ (Mod.forget (D := C) B) M N = 𝟙 (M.X ⊗ N.X) := rfl

scoped[CategoryTheory.BimonObj] attribute [simp]
  Mod.bimon_forget_ε Mod.bimon_forget_η Mod.bimon_forget_μ Mod.bimon_forget_δ

end Lemmas

end Braided

end Mod

namespace RightComodObj

/-- The trivial right `B`-comodule structure on an object `M : C` over a bimonoid `B` via
`(ρ_ M).inv ≫ M ◁ η[B]`. -/
@[instance_reducible]
def trivial (B : C) [BimonObj B] (M : C) : RightComodObj B M where
  coaction := (ρ_ M).inv ≫ M ◁ η[B]
  coaction_counit := by
    rw [Category.assoc, ← whiskerLeft_comp, BimonObj.one_counit, whiskerLeft_id, Category.comp_id]
  coaction_comul := by
    rw [Category.assoc, ← whiskerLeft_comp, Bimon.one_comul, whiskerLeft_comp, ← Category.assoc]
    have hcoh :
        (ρ_ M).inv ≫ (M ◁ (λ_ (𝟙_ C)).inv) =
          (ρ_ M).inv ≫ ((ρ_ M).inv ▷ 𝟙_ C) ≫ (α_ M (𝟙_ C) (𝟙_ C)).hom := by
      monoidal_coherence
    rw [hcoh, Category.assoc, Category.assoc, ← id_tensorHom, ← associator_naturality]
    have hswap : ((M ◁ η[B]) ▷ 𝟙_ C) ≫ ((M ⊗ B) ◁ η[B]) = (M ◁ η[B]) ⊗ₘ η[B] := by
      rw [tensorHom_def]
    rw [id_tensorHom, ← hswap]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [← whisker_exchange]
    slice_lhs 2 3 => rw [← whisker_exchange]
    simp only [Category.assoc, comp_whiskerRight]

/-- Evaluating the trivial right `B`-coaction on `M` returns `(ρ_ M).inv ≫ M ◁ η[B]`. -/
@[simp]
lemma trivial_coaction (B : C) [BimonObj B] (M : C) :
    (trivial B M).coaction = (ρ_ M).inv ≫ M ◁ η[B] := rfl

/-- Every morphism `f : M ⟶ N` in `C` is right `B`-colinear with respect to the trivial
`B`-comodule structures `RightComodObj.trivial B M` and `RightComodObj.trivial B N`. -/
lemma isRightComodHom_trivial (B : C) [BimonObj B] {M N : C} (f : M ⟶ N) :
    @IsRightComodHom C _ _ B _ M N (trivial B M) (trivial B N) f :=
  @IsRightComodHom.mk C _ _ B _ M N (trivial B M) (trivial B N) f <| by
    simp only [RightComodObj.coaction, ← rightUnitor_inv_naturality_assoc,
      Category.assoc, whisker_exchange]

/-- The tensor product right `B`-comodule structure on `M ⊗ N` over a bimonoid `B`:
`(ρ[B, M] ⊗ₘ ρ[B, N]) ≫ tensorμ M B N B ≫ ((M ⊗ N) ◁ μ[B])`. -/
@[instance_reducible]
def tensorObj (B : C) [BimonObj B] (M N : C) [RightComodObj B M] [RightComodObj B N] :
    RightComodObj B (M ⊗ N) where
  coaction := (ρ[B, M] ⊗ₘ ρ[B, N]) ≫ tensorμ M B N B ≫ ((M ⊗ N) ◁ μ[B])
  coaction_counit := by
    simp only [Category.assoc]
    rw [← whiskerLeft_comp, Bimon.mul_counit, whiskerLeft_comp]
    have hnat :
        tensorμ M B N B ≫ ((M ⊗ N) ◁ (ε[B] ⊗ₘ ε[B])) =
          ((M ◁ ε[B]) ⊗ₘ (N ◁ ε[B])) ≫ tensorμ M (𝟙_ C) N (𝟙_ C) := by
      rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, tensorμ_natural, id_tensorHom_id]
    rw [reassoc_of% hnat, tensorHom_comp_tensorHom_assoc, coaction_counit, coaction_counit]
    have hright :
        ((ρ_ M).hom ⊗ₘ (ρ_ N).hom) ≫ (ρ_ (M ⊗ N)).inv =
          tensorμ M (𝟙_ C) N (𝟙_ C) ≫ ((M ⊗ N) ◁ (λ_ (𝟙_ C)).hom) := by
      rw [rightUnitor_monoidal, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← hright, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
      id_tensorHom_id, Category.id_comp]
  coaction_comul := by
    simp only [Category.assoc]
    rw [← whiskerLeft_comp, BimonObj.mul_comul, whiskerLeft_comp, whiskerLeft_comp]
    have hnat₁ :
        tensorμ M B N B ≫ ((M ⊗ N) ◁ (Δ[B] ⊗ₘ Δ[B])) =
          ((M ◁ Δ[B]) ⊗ₘ (N ◁ Δ[B])) ≫ tensorμ M (B ⊗ B) N (B ⊗ B) := by
      rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, tensorμ_natural, id_tensorHom_id]
    rw [reassoc_of% hnat₁, tensorHom_comp_tensorHom_assoc, coaction_comul, coaction_comul,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      ← associator_monoidal_assoc]
    have hnat₂ :
        ((ρ[B, M] ▷ B) ⊗ₘ (ρ[B, N] ▷ B)) ≫ tensorμ (M ⊗ B) B (N ⊗ B) B =
          tensorμ M B N B ≫ ((ρ[B, M] ⊗ₘ ρ[B, N]) ▷ (B ⊗ B)) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorμ_natural, id_tensorHom_id, tensorHom_id]
    rw [reassoc_of% hnat₂, ← comp_whiskerRight_assoc]
    have htail :
        (α_ (M ⊗ N) (B ⊗ B) (B ⊗ B)).hom ≫ ((M ⊗ N) ◁ (μ[B] ⊗ₘ μ[B])) =
          (((M ⊗ N) ◁ μ[B]) ▷ (B ⊗ B)) ≫ (((M ⊗ N) ⊗ B) ◁ μ[B]) ≫ (α_ (M ⊗ N) B B).hom := by
      rw [← id_tensorHom, ← associator_naturality, tensorHom_def, id_tensorHom, Category.assoc]
    rw [htail, ← Category.assoc (((ρ[B, M] ⊗ₘ ρ[B, N]) ≫ tensorμ M B N B) ▷ (B ⊗ B)),
      ← comp_whiskerRight]
    have hswap :
        ((((ρ[B, M] ⊗ₘ ρ[B, N]) ≫ tensorμ M B N B) ≫ ((M ⊗ N) ◁ μ[B])) ▷ (B ⊗ B)) ≫
            (((M ⊗ N) ⊗ B) ◁ μ[B]) =
          ((M ⊗ N) ◁ μ[B]) ≫
            ((((ρ[B, M] ⊗ₘ ρ[B, N]) ≫ tensorμ M B N B) ≫ ((M ⊗ N) ◁ μ[B])) ▷ B) := by
      rw [← whisker_exchange]
    rw [← Category.assoc _ (((M ⊗ N) ⊗ B) ◁ μ[B]), hswap, Category.assoc, Category.assoc]

/-- Evaluating the tensor-product right `B`-coaction on `M ⊗ N` returns
`(ρ[B, M] ⊗ₘ ρ[B, N]) ≫ tensorμ M B N B ≫ ((M ⊗ N) ◁ μ[B])`. -/
@[simp]
lemma tensorObj_coaction (B : C) [BimonObj B] (M N : C) [RightComodObj B M] [RightComodObj B N] :
    (tensorObj B M N).coaction =
      (ρ[B, M] ⊗ₘ ρ[B, N]) ≫ tensorμ M B N B ≫ ((M ⊗ N) ◁ μ[B]) := rfl

end RightComodObj

end BimonoidActions

/-! ### 3. Antipode Invertibility and Concrete `ModuleCat` Bridges -/

section AntipodeInvertibility

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- In a braided monoidal category, the antipode of any cocommutative Hopf object
`[IsCommComonObj H]` is an isomorphism (in fact an involution). -/
theorem HopfObj.isIso_antipode_of_isCommComonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    IsIso 𝒮[H] :=
  ⟨⟨𝒮[H], HopfObj.antipode_antipode_of_isCommComonObj H,
    HopfObj.antipode_antipode_of_isCommComonObj H⟩⟩

/-- In a braided monoidal category, the antipode of any commutative Hopf object
`(β_ H H).hom ≫ μ[H] = μ[H]` is an isomorphism (in fact an involution). -/
theorem HopfObj.isIso_antipode_of_comm (H : C) [HopfObj H] (comm : (β_ H H).hom ≫ μ[H] = μ[H]) :
    IsIso 𝒮[H] :=
  ⟨⟨𝒮[H], HopfObj.antipode_antipode H comm, HopfObj.antipode_antipode H comm⟩⟩

end AntipodeInvertibility

end CategoryTheory

namespace HopfAlgebra

open CategoryTheory MonoidalCategory
open scoped TensorProduct

/-- Every `R`-Hopf algebra `H` over a commutative ring `R` yields an internal Hopf object on
`ModuleCat.of R H`, reusing `ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R H)`
and the `CoalgCat.of R H` comonoid structure. -/
@[instance_reducible]
noncomputable def toHopfObj (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H] :
    HopfObj (ModuleCat.of R H) where
  toMonObj := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R H)
  toComonObj := (CoalgCat.toComonObj (CoalgCat.of R H)).comon
  mul_comul := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    change Coalgebra.comul (R := R) (x * y) =
      (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H))
        (tensorμ (ModuleCat.of R H) (ModuleCat.of R H) (ModuleCat.of R H) (ModuleCat.of R H)
          (Coalgebra.comul x ⊗ₜ[R] Coalgebra.comul y))
    rw [Bialgebra.comul_mul, ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
    have hmul :
        (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H)) ∘ₗ
            (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap =
          TensorProduct.lift (LinearMap.mul R (H ⊗[R] H)) := by
      apply TensorProduct.ext
      apply TensorProduct.ext
      refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
      apply TensorProduct.ext
      refine LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hxy := LinearMap.congr_fun hmul (Coalgebra.comul (R := R) x ⊗ₜ[R] Coalgebra.comul y)
    exact hxy.symm
  one_comul := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun r ↦ ?_
    change Coalgebra.comul (R := R) (algebraMap R H r) =
      (algebraMap R H (1 : R) ⊗ₜ[R] algebraMap R H r)
    rw [Bialgebra.comul_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      ← TensorProduct.tmul_smul, ← Algebra.algebraMap_eq_smul_one, map_one]
  mul_counit := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    change Coalgebra.counit (R := R) (x * y) =
      (Coalgebra.counit (R := R) x) • (Coalgebra.counit (R := R) y)
    rw [Bialgebra.counit_mul, smul_eq_mul]
  one_counit := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun r ↦ ?_
    exact Bialgebra.counit_algebraMap r
  antipode := ModuleCat.ofHom (HopfAlgebra.antipode R : H →ₗ[R] H)
  antipode_left := ModuleCat.hom_ext (HopfAlgebra.mul_antipode_rTensor_comul (R := R) (A := H))
  antipode_right := ModuleCat.hom_ext (HopfAlgebra.mul_antipode_lTensor_comul (R := R) (A := H))

@[simp]
lemma toHopfObj_one (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H] :
    (toHopfObj R H).one = ModuleCat.ofHom (Algebra.linearMap R H) := rfl

@[simp]
lemma toHopfObj_mul (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H] :
    (toHopfObj R H).mul = ModuleCat.ofHom (LinearMap.mul' R H) := rfl

@[simp]
lemma toHopfObj_counit (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H] :
    (toHopfObj R H).counit = ModuleCat.ofHom (Coalgebra.counit : H →ₗ[R] R) := rfl

@[simp]
lemma toHopfObj_comul (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H] :
    (toHopfObj R H).comul = ModuleCat.ofHom (Coalgebra.comul : H →ₗ[R] H ⊗[R] H) := rfl

@[simp]
lemma toHopfObj_antipode (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H] :
    (toHopfObj R H).antipode = ModuleCat.ofHom (HopfAlgebra.antipode R : H →ₗ[R] H) := rfl

/-- The internal comonoid underlying `HopfAlgebra.toHopfObj R H` is cocommutative in
`ModuleCat R` if and only if `H` is cocommutative as an `R`-coalgebra. -/
theorem isCommComonObj_toHopfObj_iff (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H] :
    @IsCommComonObj _ _ _ _ (ModuleCat.of R H) (toHopfObj R H).toComonObj ↔
      Coalgebra.IsCocomm R H := by
  let _ := toHopfObj R H
  have hbraid :
      (β_ (ModuleCat.of R H) (ModuleCat.of R H)).hom.hom =
        (TensorProduct.comm R H H).toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    rfl
  constructor
  · intro h
    refine ⟨LinearMap.ext fun x ↦ ?_⟩
    have hcomm := ModuleCat.hom_ext_iff.mp (IsCommComonObj.comul_comm (ModuleCat.of R H))
    have hcommx := LinearMap.congr_fun hcomm x
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, toHopfObj_comul, ModuleCat.hom_ofHom,
      hbraid] at hcommx
    exact hcommx
  · intro h
    refine ⟨ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, toHopfObj_comul, ModuleCat.hom_ofHom, hbraid]
    exact Coalgebra.comm_comul R x

/-- Promote a left `A`-module `M` satisfying `[IsScalarTower R A M]` to an internal left module
object in `ModuleCat R` over `ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R A)`. -/
@[instance_reducible]
noncomputable def modObjOfModule (R A M : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] :
    @ModObj (ModuleCat R) _ _ (ModuleCat R) _ _ (ModuleCat.of R A)
      (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R A))
      (ModuleCat.of R M) :=
  let instA : MonObj (ModuleCat.of R A) :=
    ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R A)
  @ModObj.mk (ModuleCat R) _ _ (ModuleCat R) _ _ (ModuleCat.of R A) instA (ModuleCat.of R M)
    (ModuleCat.ofHom (TensorProduct.lift (Algebra.lsmul R R M).toLinearMap))
    (ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext fun r ↦ LinearMap.ext fun m ↦ by
      have hone : @MonObj.one (ModuleCat R) _ _ (ModuleCat.of R A) instA =
          ModuleCat.ofHom (Algebra.linearMap R A) :=
        ModuleCat.MonModuleEquivalenceAlgebra.inverseObj_one (AlgCat.of R A)
      rw [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso, hone]
      change (TensorProduct.lift (Algebra.lsmul R R M).toLinearMap)
          ((ModuleCat.ofHom (Algebra.linearMap R A) ▷ ModuleCat.of R M) (r ⊗ₜ[R] m)) =
        (λ_ (ModuleCat.of R M)).hom (r ⊗ₜ[R] m)
      rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
      simp)
    (ModuleCat.hom_ext <| TensorProduct.ext <| TensorProduct.ext <|
      LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ LinearMap.ext fun m ↦ by
        have hmul : @MonObj.mul (ModuleCat R) _ _ (ModuleCat.of R A) instA =
            ModuleCat.ofHom (LinearMap.mul' R A) :=
          ModuleCat.MonModuleEquivalenceAlgebra.inverseObj_mul (AlgCat.of R A)
        rw [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
          selfLeftAction_actionAssocIso, hmul]
        change (TensorProduct.lift (Algebra.lsmul R R M).toLinearMap)
            ((ModuleCat.ofHom (LinearMap.mul' R A) ▷ ModuleCat.of R M)
              ((a ⊗ₜ[R] b) ⊗ₜ[R] m)) =
          (TensorProduct.lift (Algebra.lsmul R R M).toLinearMap)
            ((ModuleCat.of R A ◁
                ModuleCat.ofHom (TensorProduct.lift (Algebra.lsmul R R M).toLinearMap))
              ((α_ (ModuleCat.of R A) (ModuleCat.of R A) (ModuleCat.of R M)).hom
                ((a ⊗ₜ[R] b) ⊗ₜ[R] m)))
        rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
          ModuleCat.MonoidalCategory.associator_hom_apply,
          ModuleCat.MonoidalCategory.whiskerLeft_apply]
        simp)

@[simp, grind =]
lemma modObjOfModule_smul (R A M : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] :
    (modObjOfModule R A M).smul =
      ModuleCat.ofHom (TensorProduct.lift (Algebra.lsmul R R M).toLinearMap) := rfl

lemma modObjOfModule_smul_tmul (R A M : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] (a : A) (m : M) :
    (modObjOfModule R A M).smul (a ⊗ₜ[R] m) = a • m := rfl

end HopfAlgebra

section Examples

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.BimonObj

private theorem example_perm3_antipode_isIso :
    let H := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    IsIso (HopfObj.antipode (X := H)) := by
  let H := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  have _ : IsCommComonObj H :=
    (HopfAlgebra.isCommComonObj_toHopfObj_iff ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))).mpr
      inferInstance
  exact HopfObj.isIso_antipode_of_isCommComonObj H

private theorem example_laurent_comod_and_mod :
    let H := ModuleCat.of ℤ (LaurentPolynomial ℤ)
    let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (LaurentPolynomial ℤ)
    let _ : RightComodObj H H := RightComodObj.regular H
    let _ : RightComodObj H (H ⊗ H) := RightComodObj.tensorObj H H H
    let _ : ModObj H H := HopfAlgebra.modObjOfModule ℤ (LaurentPolynomial ℤ) (LaurentPolynomial ℤ)
    Nonempty (RightComod (ModuleCat ℤ) H) ∧
      Nonempty (MonoidalCategory (Mod (ModuleCat ℤ) H)) := by
  let H := ModuleCat.of ℤ (LaurentPolynomial ℤ)
  let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (LaurentPolynomial ℤ)
  exact ⟨⟨RightComod.regular H⟩, ⟨inferInstance⟩⟩

end Examples

