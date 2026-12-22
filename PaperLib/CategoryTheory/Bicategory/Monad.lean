module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Lax
public import Mathlib.CategoryTheory.Bicategory.Monad.Basic
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Formal Theory of Monads, Adjunction Monads, and Eilenberg–Moore Objects in Bicategories

Following Ross Street's 1972 formal theory of monads, we formalize monads in a bicategory `B` as
monoid objects in `EndMonoidal a`, prove Bénabou's lax-functor delooping correspondence with
`LocallyDiscrete (Discrete PUnit) ⥤ᴸ B`, construct the lax and colax monad bicategories
`LaxTrans.MonadBicat B` and `OplaxTrans.MonadBicat B`, establish functorial transport of monads and
comonads along lax, oplax, and pseudofunctors, construct monads and comonads from internal
adjunctions `f ⊣ g` with componentwise `Cat` comparison, develop generalized `t`-algebras at stage
`x : B` with their faithful conservative forgetful functor and left-adjoint free-algebra functor,
prove Street's monadic adjunction recovery for universal Eilenberg–Moore objects
(`Monad.IsEilenbergMoore`), construct Eilenberg–Moore objects in `Cat`, and exhibit nontrivial
positive and negative witnesses in `Cat` and `MonoidalSingleObj (Type u)`.

## Main declarations

- `CategoryTheory.Bicategory.Monad`, `CategoryTheory.Bicategory.Monad.eta`,
  `CategoryTheory.Bicategory.Monad.mu`, `CategoryTheory.Bicategory.Monad.isMonadHom_iff`,
  `CategoryTheory.Bicategory.Monad.ofLaxFromUnit`, `CategoryTheory.Bicategory.Monad.toLax`,
  `CategoryTheory.Bicategory.LaxTrans.MonadBicat`,
  `CategoryTheory.Bicategory.OplaxTrans.MonadBicat`.
- `CategoryTheory.LaxFunctor.mapMonad`, `CategoryTheory.Pseudofunctor.mapMonad`,
  `CategoryTheory.OplaxFunctor.mapComonad`, `CategoryTheory.Pseudofunctor.mapComonad`,
  `CategoryTheory.Bicategory.Adjunction.toMonad`, `CategoryTheory.Bicategory.Adjunction.toComonad`,
  `CategoryTheory.Adjunction.toCat_toMonad_obj`,
  `CategoryTheory.Adjunction.toCat_toMonad_eta_toNatTrans`,
  `CategoryTheory.Adjunction.toCat_toMonad_mu_toNatTrans`.
- `CategoryTheory.Bicategory.Monad.RightAlgebra`, `CategoryTheory.Bicategory.Monad.selfAlgebra`,
  `CategoryTheory.Bicategory.Monad.forgetAlgebra`, `CategoryTheory.Bicategory.Monad.algebraPrecomp`,
  `CategoryTheory.Bicategory.Monad.freeAlgebra`,
  `CategoryTheory.Bicategory.Monad.freeForgetAdjunction`.
- `CategoryTheory.Bicategory.Monad.emComparison`,
  `CategoryTheory.Bicategory.Monad.IsEilenbergMoore`,
  `CategoryTheory.Bicategory.Monad.IsEilenbergMoore.freeHom`,
  `CategoryTheory.Bicategory.Monad.IsEilenbergMoore.adj`,
  `CategoryTheory.Bicategory.Monad.IsEilenbergMoore.monadIso`,
  `CategoryTheory.Bicategory.Monad.IsEilenbergMoore.isMonHom_monadIso`.
- `CategoryTheory.Monad.catEilenbergMooreAlgebra`,
  `CategoryTheory.Monad.instIsEilenbergMooreCatEilenbergMooreAlgebra`,
  `CategoryTheory.MonoidalSingleObj.uliftBoolHom`,
  `CategoryTheory.MonoidalSingleObj.not_nonempty_iso_uliftBoolHom_id`,
  `CategoryTheory.MonoidalSingleObj.not_isEilenbergMoore_selfAlgebra_uliftBoolHom`.

## References

* Guido Boccali, Andrea Laretto, Fosco Loregian, Stefano Luneia, *Bicategories of Automata,
  Automata in Bicategories*, arXiv:2303.03865 (2023) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2303.03865):
  https://github.com/iwilare/agda-categories/blob/mealy/src.
-/

public section

namespace CategoryTheory
open Category Bicategory
universe w w₁ w₂ v v₁ v₂ u u₁ u₂

namespace Bicategory
section MonadDefs
variable {B : Type u} [Bicategory.{w, v} B]

/-- A monad on `a : B` is a monoid object in the endomorphism monoidal category `EndMonoidal a`. -/
abbrev Monad {a : B} (t : a ⟶ a) := MonObj t

/-- The unit `2`-morphism `𝟙 a ⟶ t` of a monad `t` in a bicategory. -/
abbrev Monad.eta {a : B} {t : a ⟶ a} [Monad t] : 𝟙 a ⟶ t := MonObj.one

/-- The multiplication `2`-morphism `t ≫ t ⟶ t` of a monad `t` in a bicategory. -/
abbrev Monad.mu {a : B} {t : a ⟶ a} [Monad t] : t ≫ t ⟶ t := MonObj.mul

namespace Monad
section Laws
variable {a : B} (t : a ⟶ a) [Monad t]
/-- Left unit law `(Monad.eta ▷ t) ≫ Monad.mu = (λ_ t).hom` for a monad `t` in a bicategory. -/
@[reassoc (attr := simp)] theorem eta_mu : Monad.eta ▷ t ≫ Monad.mu = (λ_ t).hom := MonObj.one_mul t

/-- Right unit law `(t ◁ Monad.eta) ≫ Monad.mu = (ρ_ t).hom` for a monad `t` in a bicategory. -/
@[reassoc (attr := simp)] theorem mu_eta : t ◁ Monad.eta ≫ Monad.mu = (ρ_ t).hom := MonObj.mul_one t

/-- Associativity law `(Monad.mu ▷ t) ≫ Monad.mu = (α_ t t t).hom ≫ (t ◁ Monad.mu) ≫ Monad.mu`. -/
@[reassoc (attr := simp)]
theorem mu_assoc : Monad.mu ▷ t ≫ Monad.mu = (α_ t t t).hom ≫ t ◁ Monad.mu ≫ Monad.mu :=
  MonObj.mul_assoc t

/-- Flipped associativity `(t ◁ Monad.mu) ≫ Monad.mu = (α_ t t t).inv ≫ Monad.mu ▷ t ≫ Monad.mu`. -/
@[reassoc]
theorem mu_assoc_flip : t ◁ Monad.mu ≫ Monad.mu = (α_ t t t).inv ≫ Monad.mu ▷ t ≫ Monad.mu :=
  MonObj.mul_assoc_flip t
end Laws

/-- The identity `1`-morphism `𝟙 a` carries the canonical identity monad structure on `a`. -/
@[simps! one] instance instId {a : B} : Monad (𝟙 a) :=
  inferInstanceAs <| MonObj (MonoidalCategory.tensorUnit (a ⟶ a))

/-- Characterization of `IsMonHom` between monads in `EndMonoidal a` via `eta` and `mu`. -/
@[grind =] theorem isMonadHom_iff {a : B} {t t' : a ⟶ a} [Monad t] [Monad t'] (φ : t ⟶ t') :
    IsMonHom φ ↔ Monad.eta ≫ φ = Monad.eta ∧ (φ ▷ t ≫ t' ◁ φ) ≫ Monad.mu = Monad.mu ≫ φ :=
  ⟨fun _ ↦ ⟨IsMonHom.one_hom φ, (IsMonHom.mul_hom φ).symm⟩,
    fun ⟨h₁, h₂⟩ ↦ { one_hom := h₁, mul_hom := h₂.symm }⟩

universe u' in
/-- Bénabou delooping: every lax functor `LocallyDiscrete (Discrete PUnit) ⥤ᴸ B` equips the image
of the unique identity `1`-morphism with a monad structure in `B`. -/
@[expose, instance_reducible]
def ofLaxFromUnit (F : LocallyDiscrete (Discrete PUnit.{u' + 1}) ⥤ᴸ B) :
    Monad (F.map (𝟙 ⟨⟨PUnit.unit⟩⟩)) where
  one := F.mapId _
  mul := F.mapComp _ _ ≫ F.map₂ (ρ_ _).hom
  one_mul := by
    simp only [tensorUnit_def, tensorObj_def, whiskerRight_def, leftUnitor_def]
    rw [← unitors_equal, ← F.map₂_leftUnitor_hom]
  mul_one := by
    simp only [tensorUnit_def, tensorObj_def, whiskerLeft_def, rightUnitor_def]
    rw [← F.map₂_rightUnitor_hom]
  mul_assoc := by
    simp only [tensorObj_def, whiskerRight_def, whiskerLeft_def, associator_def,
      Bicategory.comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_comp]
    rw [← F.mapComp_naturality_left_assoc, ← F.mapComp_naturality_right_assoc,
      F.mapComp_assoc_left_assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    exact congrArg (fun x ↦ _ ≫ _ ≫ _ ≫ F.map₂ x) (Subsingleton.elim _ _)

universe u' in
/-- Bénabou delooping: every monad `t : a ⟶ a` in `B` defines a lax functor from
`LocallyDiscrete (Discrete PUnit)` to `B` sending the unique object to `a` and `1`-cells to `t`. -/
@[expose, simps] def toLax {a : B} (t : a ⟶ a) [Monad t] :
    LocallyDiscrete (Discrete PUnit.{u' + 1}) ⥤ᴸ B where
  obj _ := a; map _ := t; map₂ _ := 𝟙 _; mapId _ := Monad.eta; mapComp _ _ := Monad.mu
  map₂_associator _ _ _ := by rw [Category.comp_id]; exact Monad.mu_assoc t
  map₂_leftUnitor _ := by rw [Monad.eta_mu, Iso.inv_hom_id]
  map₂_rightUnitor _ := by rw [Monad.mu_eta, Iso.inv_hom_id]
end Monad
end MonadDefs

namespace LaxTrans
/-- Lax monad bicategory of `B`: lax functors `LocallyDiscrete (Discrete PUnit) ⥤ᴸ B` with lax
transformations and modifications. -/
abbrev MonadBicat (B : Type u) [Bicategory.{w, v} B] :=
  LocallyDiscrete (Discrete PUnit.{1}) ⥤ᴸ B

namespace MonadBicat
variable {B : Type u} [Bicategory.{w, v} B]
open scoped Lax.LaxTrans.LaxFunctor in
/-- Bicategory structure on `LaxTrans.MonadBicat B` with lax transformations and modifications. -/
scoped instance instBicategory : Bicategory (MonadBicat B) :=
  inferInstanceAs <| Bicategory (LocallyDiscrete (Discrete PUnit.{1}) ⥤ᴸ B)

/-- Underlying lax functor `LocallyDiscrete (Discrete PUnit) ⥤ᴸ B` of `m : MonadBicat B`. -/
@[expose, implicit_reducible]
def toLax (m : MonadBicat B) : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᴸ B := m

/-- Definitional unfolding of `m.toLax` for `m : LaxTrans.MonadBicat B`. -/
lemma toLax_def (m : MonadBicat B) : m.toLax = m := rfl

/-- Underlying base object in `B` of `m : MonadBicat B`. -/
@[expose, implicit_reducible] def obj (m : MonadBicat B) : B := m.toLax.obj ⟨⟨PUnit.unit⟩⟩

/-- Definitional unfolding of `m.obj` for `m : LaxTrans.MonadBicat B`. -/
lemma obj_def (m : MonadBicat B) : m.obj = m.toLax.obj ⟨⟨PUnit.unit⟩⟩ := rfl

/-- Underlying endomorphism `1`-cell `m.obj ⟶ m.obj` of `m : MonadBicat B`. -/
@[expose] def hom (m : MonadBicat B) : m.obj ⟶ m.obj :=
  m.toLax.map (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))

/-- Definitional unfolding of `m.hom` for `m : LaxTrans.MonadBicat B`. -/
lemma hom_def (m : MonadBicat B) :
    m.hom = m.toLax.map (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) := rfl

/-- Canonical `Bicategory.Monad` instance on `m.hom` for `m : LaxTrans.MonadBicat B`. -/
instance instMonadHom (m : MonadBicat B) : Monad m.hom := Monad.ofLaxFromUnit m.toLax

/-- Package a monad `t : a ⟶ a` in `B` as an object of `LaxTrans.MonadBicat B`. -/
abbrev mkOfMonad {a : B} (t : a ⟶ a) [Monad t] : MonadBicat B := Monad.toLax t

/-- Definitional unfolding of `mkOfMonad t` as `Monad.toLax t`. -/
lemma mkOfMonad_def {a : B} (t : a ⟶ a) [Monad t] : mkOfMonad t = Monad.toLax t := rfl

section SimpLemmas
variable {a : B} (t : a ⟶ a) [Monad t]
/-- The base object of `mkOfMonad t` is `a`. -/
@[simp, grind =] theorem mkOfMonad_obj : (mkOfMonad t).obj = a := rfl

/-- The underlying endomorphism `1`-cell of `mkOfMonad t` is `t`. -/
@[simp, grind =] theorem mkOfMonad_hom : (mkOfMonad t).hom = t := rfl

/-- The monad unit of `(mkOfMonad t).hom` agrees with `Monad.eta` of `t`. -/
@[simp, grind =] theorem mkOfMonad_eta :
    Monad.eta (t := (mkOfMonad t).hom) = Monad.eta (t := t) := by exact rfl

/-- The monad multiplication of `(mkOfMonad t).hom` agrees with `Monad.mu` of `t`. -/
@[simp, grind =] theorem mkOfMonad_mu : Monad.mu (t := (mkOfMonad t).hom) = Monad.mu (t := t) := by
  change Monad.mu ≫ 𝟙 t = Monad.mu; exact Category.comp_id Monad.mu
end SimpLemmas

/-- Whenever `B` has at least two distinct objects, `LaxTrans.MonadBicat B` is nontrivial. -/
instance instNontrivial [Nontrivial B] : Nontrivial (MonadBicat B) := by
  rcases exists_pair_ne B with ⟨a, b, hab⟩
  exact ⟨mkOfMonad (𝟙 a), mkOfMonad (𝟙 b), fun h ↦ hab (congrArg MonadBicat.obj h)⟩
end MonadBicat
end LaxTrans

namespace OplaxTrans
/-- Colax monad bicategory of `B`: lax functors `LocallyDiscrete (Discrete PUnit) ⥤ᴸ B` with oplax
transformations and modifications. -/
@[expose] def MonadBicat (B : Type u) [Bicategory.{w, v} B] :=
  LocallyDiscrete (Discrete PUnit.{1}) ⥤ᴸ B

namespace MonadBicat
variable {B : Type u} [Bicategory.{w, v} B]
open scoped Lax.OplaxTrans.LaxFunctor in
/-- Bicategory structure on `OplaxTrans.MonadBicat B` with oplax transformations. -/
scoped instance instBicategory : Bicategory (MonadBicat B) :=
  inferInstanceAs <| Bicategory (LocallyDiscrete (Discrete PUnit.{1}) ⥤ᴸ B)

/-- Underlying lax functor `LocallyDiscrete (Discrete PUnit) ⥤ᴸ B` of `m : MonadBicat B`. -/
@[expose] def toLax (m : MonadBicat B) : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᴸ B := m

/-- Definitional unfolding of `m.toLax` for `m : OplaxTrans.MonadBicat B`. -/
lemma toLax_def (m : MonadBicat B) : m.toLax = m := rfl

/-- Underlying base object in `B` of `m : MonadBicat B`. -/
@[expose] def obj (m : MonadBicat B) : B := m.toLax.obj ⟨⟨PUnit.unit⟩⟩

/-- Definitional unfolding of `m.obj` for `m : OplaxTrans.MonadBicat B`. -/
lemma obj_def (m : MonadBicat B) : m.obj = m.toLax.obj ⟨⟨PUnit.unit⟩⟩ := rfl

/-- Underlying endomorphism `1`-cell `m.obj ⟶ m.obj` of `m : MonadBicat B`. -/
@[expose] def hom (m : MonadBicat B) : m.obj ⟶ m.obj :=
  m.toLax.map (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))

/-- Definitional unfolding of `m.hom` for `m : OplaxTrans.MonadBicat B`. -/
lemma hom_def (m : MonadBicat B) :
    m.hom = m.toLax.map (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) := rfl

/-- Canonical `Bicategory.Monad` instance on `m.hom` for `m : OplaxTrans.MonadBicat B`. -/
instance instMonadHom (m : MonadBicat B) : Monad m.hom := Monad.ofLaxFromUnit m.toLax

/-- Package a monad `t : a ⟶ a` in `B` as an object of `OplaxTrans.MonadBicat B`. -/
@[expose] def mkOfMonad {a : B} (t : a ⟶ a) [Monad t] : MonadBicat B := Monad.toLax t

/-- Definitional unfolding of `mkOfMonad t` as `Monad.toLax t`. -/
lemma mkOfMonad_def {a : B} (t : a ⟶ a) [Monad t] : mkOfMonad t = Monad.toLax t := rfl

section SimpLemmas
variable {a : B} (t : a ⟶ a) [Monad t]
/-- The base object of `mkOfMonad t` is `a`. -/
@[simp, grind =] theorem mkOfMonad_obj : (mkOfMonad t).obj = a := rfl

/-- The underlying endomorphism `1`-cell of `mkOfMonad t` is `t`. -/
@[simp, grind =] theorem mkOfMonad_hom : (mkOfMonad t).hom = t := rfl

/-- The monad unit of `(mkOfMonad t).hom` agrees with `Monad.eta` of `t`. -/
@[simp, grind =] theorem mkOfMonad_eta :
    Monad.eta (t := (mkOfMonad t).hom) = Monad.eta (t := t) := by exact rfl

/-- The monad multiplication of `(mkOfMonad t).hom` agrees with `Monad.mu` of `t`. -/
@[simp, grind =] theorem mkOfMonad_mu : Monad.mu (t := (mkOfMonad t).hom) = Monad.mu (t := t) := by
  change Monad.mu ≫ 𝟙 t = Monad.mu; exact Category.comp_id Monad.mu
end SimpLemmas

/-- Whenever `B` has at least two distinct objects, `OplaxTrans.MonadBicat B` is nontrivial. -/
instance instNontrivial [Nontrivial B] : Nontrivial (MonadBicat B) := by
  rcases exists_pair_ne B with ⟨a, b, hab⟩
  exact ⟨mkOfMonad (𝟙 a), mkOfMonad (𝟙 b), fun h ↦ hab (congrArg MonadBicat.obj h)⟩
end MonadBicat
end OplaxTrans
end Bicategory

namespace LaxFunctor
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Every lax functor `F : B ⥤ᴸ C` transports a monad `t : a ⟶ a` to a monad `F.map t`. -/
@[expose, instance_reducible]
def mapMonad (F : B ⥤ᴸ C) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    Bicategory.Monad (F.map t) where
  one := F.mapId a ≫ F.map₂ Bicategory.Monad.eta
  mul := F.mapComp t t ≫ F.map₂ Bicategory.Monad.mu
  one_mul := by
    simp only [tensorUnit_def, tensorObj_def, whiskerRight_def, leftUnitor_def,
      Bicategory.comp_whiskerRight, Category.assoc]
    rw [← F.mapComp_naturality_left_assoc, ← F.map₂_comp, Bicategory.Monad.eta_mu,
      ← F.map₂_leftUnitor_hom]
  mul_one := by
    simp only [tensorUnit_def, tensorObj_def, whiskerLeft_def, rightUnitor_def,
      Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← F.mapComp_naturality_right_assoc, ← F.map₂_comp, Bicategory.Monad.mu_eta,
      ← F.map₂_rightUnitor_hom]
  mul_assoc := by
    simp only [tensorObj_def, whiskerRight_def, whiskerLeft_def, associator_def,
      Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← F.mapComp_naturality_left_assoc, ← F.mapComp_naturality_right_assoc,
      ← F.map₂_comp, ← F.map₂_comp, Bicategory.Monad.mu_assoc]
    simp only [PrelaxFunctor.map₂_comp, ← F.map₂_associator_assoc]

/-- The unit `2`-morphism of the transported monad `F.mapMonad t`. -/
@[simp, grind =] theorem mapMonad_eta (F : B ⥤ᴸ C) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    @Bicategory.Monad.eta _ _ _ (F.map t) (F.mapMonad t) =
      F.mapId a ≫ F.map₂ Bicategory.Monad.eta := rfl

/-- The multiplication `2`-morphism of the transported monad `F.mapMonad t`. -/
@[simp, grind =] theorem mapMonad_mu (F : B ⥤ᴸ C) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    @Bicategory.Monad.mu _ _ _ (F.map t) (F.mapMonad t) =
      F.mapComp t t ≫ F.map₂ Bicategory.Monad.mu := rfl
end LaxFunctor

namespace OplaxFunctor
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Dually, every oplax functor `G : B ⥤ᵒᵖᴸ C` transports a comonad `s : a ⟶ a` to `G.map s`. -/
@[expose, instance_reducible]
def mapComonad (G : B ⥤ᵒᵖᴸ C) {a : B} (s : a ⟶ a) [Bicategory.Comonad s] :
    Bicategory.Comonad (G.map s) where
  counit := G.map₂ Comonad.counit ≫ G.mapId a
  comul := G.map₂ Comonad.comul ≫ G.mapComp s s
  counit_comul := by
    simp only [tensorUnit_def, tensorObj_def, whiskerRight_def, leftUnitor_def,
      Bicategory.comp_whiskerRight, Category.assoc]
    rw [← G.mapComp_naturality_left_assoc, ← G.map₂_comp_assoc, Comonad.counit_comul,
      G.mapComp_id_left, G.map₂_inv_hom_assoc]
  comul_counit := by
    simp only [tensorUnit_def, tensorObj_def, whiskerLeft_def, rightUnitor_def,
      Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← G.mapComp_naturality_right_assoc, ← G.map₂_comp_assoc, Comonad.comul_counit,
      G.mapComp_id_right, G.map₂_inv_hom_assoc]
  comul_assoc := by
    simp only [tensorObj_def, whiskerRight_def, whiskerLeft_def, associator_def,
      Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← G.mapComp_naturality_right_assoc, ← G.mapComp_naturality_left_assoc,
      ← G.map₂_comp_assoc, Comonad.comul_assoc]
    simp only [PrelaxFunctor.map₂_comp, Category.assoc, G.map₂_associator]

/-- The counit `2`-morphism of the transported comonad `G.mapComonad s`. -/
@[simp, grind =] theorem mapComonad_counit (G : B ⥤ᵒᵖᴸ C) {a : B} (s : a ⟶ a)
    [Bicategory.Comonad s] :
    @Comonad.counit _ _ _ (G.map s) (G.mapComonad s) = G.map₂ Comonad.counit ≫ G.mapId a := rfl

/-- The comultiplication `2`-morphism of the transported comonad `G.mapComonad s`. -/
@[simp, grind =] theorem mapComonad_comul (G : B ⥤ᵒᵖᴸ C) {a : B} (s : a ⟶ a)
    [Bicategory.Comonad s] :
    @Comonad.comul _ _ _ (G.map s) (G.mapComonad s) = G.map₂ Comonad.comul ≫ G.mapComp s s := rfl
end OplaxFunctor

namespace Pseudofunctor
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Every pseudofunctor `P : B ⥤ᵖ C` transports a monad `t : a ⟶ a` via `P.toLax`. -/
@[expose, instance_reducible]
def mapMonad (P : B ⥤ᵖ C) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    Bicategory.Monad (P.map t) := P.toLax.mapMonad t

/-- The unit `2`-morphism of the transported monad `P.mapMonad t`. -/
@[simp, grind =] theorem mapMonad_eta (P : B ⥤ᵖ C) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    @Bicategory.Monad.eta _ _ _ (P.map t) (P.mapMonad t) =
      (P.mapId a).inv ≫ P.map₂ Bicategory.Monad.eta := rfl

/-- The multiplication `2`-morphism of the transported monad `P.mapMonad t`. -/
@[simp, grind =] theorem mapMonad_mu (P : B ⥤ᵖ C) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    @Bicategory.Monad.mu _ _ _ (P.map t) (P.mapMonad t) =
      (P.mapComp t t).inv ≫ P.map₂ Bicategory.Monad.mu := rfl

/-- Dually, every pseudofunctor `P : B ⥤ᵖ C` transports a comonad `s : a ⟶ a` via `P.toOplax`. -/
@[expose, instance_reducible]
def mapComonad (P : B ⥤ᵖ C) {a : B} (s : a ⟶ a) [Bicategory.Comonad s] :
    Bicategory.Comonad (P.map s) := P.toOplax.mapComonad s

/-- The counit `2`-morphism of the transported comonad `P.mapComonad s`. -/
@[simp, grind =] theorem mapComonad_counit (P : B ⥤ᵖ C) {a : B} (s : a ⟶ a)
    [Bicategory.Comonad s] :
    @Comonad.counit _ _ _ (P.map s) (P.mapComonad s) = P.map₂ Comonad.counit ≫ (P.mapId a).hom :=
  rfl

/-- The comultiplication `2`-morphism of the transported comonad `P.mapComonad s`. -/
@[simp, grind =] theorem mapComonad_comul (P : B ⥤ᵖ C) {a : B} (s : a ⟶ a)
    [Bicategory.Comonad s] :
    @Comonad.comul _ _ _ (P.map s) (P.mapComonad s) = P.map₂ Comonad.comul ≫ (P.mapComp s s).hom :=
  rfl
end Pseudofunctor

namespace Bicategory.Adjunction
variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Every internal adjunction `adj : f ⊣ g` induces a monad structure on `f ≫ g : a ⟶ a`. -/
@[expose, instance_reducible]
def toMonad (adj : f ⊣ g) : Bicategory.Monad (f ≫ g) where
  one := adj.unit
  mul := (α_ f g (f ≫ g)).hom ≫ f ◁ ((α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom)
  one_mul := by
    simp only [tensorUnit_def, tensorObj_def, whiskerRight_def, leftUnitor_def]
    calc
      adj.unit ▷ (f ≫ g) ≫ (α_ f g (f ≫ g)).hom ≫
          f ◁ ((α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom)
        = 𝟙 _ ⊗≫ (leftZigzag adj.unit adj.counit) ▷ g ⊗≫ 𝟙 _ := by dsimp [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ ((λ_ f).hom ≫ (ρ_ f).inv) ▷ g ⊗≫ 𝟙 _ := by rw [adj.left_triangle]
      _ = (λ_ (f ≫ g)).hom := by bicategory
  mul_one := by
    simp only [tensorUnit_def, tensorObj_def, whiskerLeft_def, rightUnitor_def]
    calc
      (f ≫ g) ◁ adj.unit ≫ (α_ f g (f ≫ g)).hom ≫
          f ◁ ((α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom)
        = 𝟙 _ ⊗≫ f ◁ (rightZigzag adj.unit adj.counit) ⊗≫ 𝟙 _ := by dsimp [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]
      _ = (ρ_ (f ≫ g)).hom := by bicategory
  mul_assoc := by
    simp only [tensorObj_def, whiskerRight_def, whiskerLeft_def, associator_def]
    calc
      _ = 𝟙 _ ⊗≫ f ◁ ((adj.counit ▷ (g ≫ f)) ≫ (𝟙 b ◁ adj.counit)) ▷ g ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ f ◁ (((g ≫ f) ◁ adj.counit) ≫ (adj.counit ▷ 𝟙 b)) ▷ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = _ := by bicategory

/-- The unit `2`-morphism of the adjunction monad `adj.toMonad` is `adj.unit`. -/
@[simp] theorem toMonad_eta (adj : f ⊣ g) : @Monad.eta _ _ _ (f ≫ g) adj.toMonad = adj.unit := rfl

/-- The multiplication `2`-morphism of the adjunction monad `adj.toMonad`. -/
@[simp] theorem toMonad_mu (adj : f ⊣ g) :
    @Monad.mu _ _ _ (f ≫ g) adj.toMonad =
      (α_ f g (f ≫ g)).hom ≫ f ◁ ((α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom) := rfl

/-- Dually, every internal adjunction `adj : f ⊣ g` induces a comonad on `g ≫ f : b ⟶ b`. -/
@[expose, instance_reducible]
def toComonad (adj : f ⊣ g) : Bicategory.Comonad (g ≫ f) where
  counit := adj.counit
  comul := g ◁ (λ_ f).inv ≫ g ◁ (adj.unit ▷ f) ≫ g ◁ (α_ f g f).hom ≫ (α_ g f (g ≫ f)).inv
  counit_comul := by
    simp only [tensorUnit_def, tensorObj_def, whiskerRight_def, leftUnitor_def]
    calc
      (g ◁ (λ_ f).inv ≫ g ◁ (adj.unit ▷ f) ≫ g ◁ (α_ f g f).hom ≫ (α_ g f (g ≫ f)).inv) ≫
          adj.counit ▷ (g ≫ f)
        = 𝟙 _ ⊗≫ (rightZigzag adj.unit adj.counit) ▷ f ⊗≫ 𝟙 _ := by dsimp [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ ((ρ_ g).hom ≫ (λ_ g).inv) ▷ f ⊗≫ 𝟙 _ := by rw [adj.right_triangle]
      _ = (λ_ (g ≫ f)).inv := by bicategory
  comul_counit := by
    simp only [tensorUnit_def, tensorObj_def, whiskerLeft_def, rightUnitor_def]
    calc
      (g ◁ (λ_ f).inv ≫ g ◁ (adj.unit ▷ f) ≫ g ◁ (α_ f g f).hom ≫ (α_ g f (g ≫ f)).inv) ≫
          (g ≫ f) ◁ adj.counit
        = 𝟙 _ ⊗≫ g ◁ (leftZigzag adj.unit adj.counit) ⊗≫ 𝟙 _ := by dsimp [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ g ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]
      _ = (ρ_ (g ≫ f)).inv := by bicategory
  comul_assoc := by
    simp only [tensorObj_def, whiskerRight_def, whiskerLeft_def, associator_def]
    calc
      _ = 𝟙 _ ⊗≫ g ◁ ((adj.unit ▷ 𝟙 a) ≫ ((f ≫ g) ◁ adj.unit)) ▷ f ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ g ◁ ((𝟙 a ◁ adj.unit) ≫ (adj.unit ▷ (f ≫ g))) ▷ f ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
      _ = _ := by bicategory

/-- The counit `2`-morphism of the adjunction comonad `adj.toComonad` is `adj.counit`. -/
@[simp] theorem toComonad_counit (adj : f ⊣ g) :
    @Comonad.counit _ _ _ (g ≫ f) adj.toComonad = adj.counit := rfl

/-- The comultiplication `2`-morphism of the adjunction comonad `adj.toComonad`. -/
@[simp] theorem toComonad_comul (adj : f ⊣ g) :
    @Comonad.comul _ _ _ (g ≫ f) adj.toComonad =
      g ◁ (λ_ f).inv ≫ g ◁ (adj.unit ▷ f) ≫ g ◁ (α_ f g f).hom ≫ (α_ g f (g ≫ f)).inv := rfl
end Bicategory.Adjunction

namespace Adjunction
section CatMonadComparison
variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- In `Cat`, `(adj.toCat).toMonad` agrees on objects with `adj.toMonad`. -/
theorem toCat_toMonad_obj (X : C) : (F.toCatHom ≫ G.toCatHom).toFunctor.obj X = adj.toMonad.obj X :=
  rfl

/-- In `Cat`, `(adj.toCat).toMonad` agrees on morphisms with `adj.toMonad`. -/
theorem toCat_toMonad_map {X Y : C} (f : X ⟶ Y) :
    (F.toCatHom ≫ G.toCatHom).toFunctor.map f = adj.toMonad.map f := rfl

/-- In `Cat`, the unit natural transformation of `(adj.toCat).toMonad` equals `adj.toMonad.η`. -/
theorem toCat_toMonad_eta_toNatTrans :
    (@Bicategory.Monad.eta _ _ _ _ adj.toCat.toMonad).toNatTrans = adj.toMonad.η := rfl

/-- Componentwise agreement of the unit of `(adj.toCat).toMonad` with `adj.toMonad.η.app X`. -/
theorem toCat_toMonad_eta_app (X : C) :
    (@Bicategory.Monad.eta _ _ _ _ adj.toCat.toMonad).toNatTrans.app X = adj.toMonad.η.app X := rfl

/-- In `Cat`, the multiplication of `(adj.toCat).toMonad` equals `adj.toMonad.μ`. -/
theorem toCat_toMonad_mu_toNatTrans :
    (@Bicategory.Monad.mu _ _ _ _ adj.toCat.toMonad).toNatTrans = adj.toMonad.μ := by ext X; simp

/-- Componentwise agreement of the multiplication of `(adj.toCat).toMonad` with `adj.toMonad.μ`. -/
theorem toCat_toMonad_mu_app (X : C) :
    (@Bicategory.Monad.mu _ _ _ _ adj.toCat.toMonad).toNatTrans.app X = adj.toMonad.μ.app X := by
  simp
end CatMonadComparison
end Adjunction

namespace Bicategory.Monad
section Algebras
variable {B : Type u} [Bicategory.{w, v} B]

/-- A generalized `t`-algebra at stage `x : B` for a monad `t : a ⟶ a` in `B`. -/
@[ext]
structure RightAlgebra (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] where
  /-- The underlying carrier `1`-morphism `x ⟶ a`. -/
  hom : x ⟶ a
  /-- The right `t`-action `2`-morphism `hom ≫ t ⟶ hom`. -/
  act : hom ≫ t ⟶ hom
  /-- Right-unit compatibility `(hom ◁ Monad.eta) ≫ act = (ρ_ hom).hom`. -/
  unit : hom ◁ Monad.eta ≫ act = (ρ_ hom).hom := by cat_disch
  /-- Associativity compatibility `(α_ hom t t).inv ≫ (act ▷ t) ≫ act = (hom ◁ Monad.mu) ≫ act`. -/
  assoc : (α_ hom t t).inv ≫ act ▷ t ≫ act = hom ◁ Monad.mu ≫ act := by cat_disch

attribute [reassoc (attr := simp)] RightAlgebra.unit
attribute [reassoc] RightAlgebra.assoc

namespace RightAlgebra
/-- Forward-associator form: `u.act ▷ t ≫ u.act = (α_ u.hom t t).hom ≫ u.hom ◁ Monad.mu ≫ u.act`. -/
@[reassoc (attr := simp)]
theorem act_act {x a : B} {t : a ⟶ a} [Bicategory.Monad t] (u : RightAlgebra x t) :
    u.act ▷ t ≫ u.act = (α_ u.hom t t).hom ≫ u.hom ◁ Monad.mu ≫ u.act := by
  rw [← Iso.inv_comp_eq, u.assoc]

/-- A morphism of generalized `t`-algebras at stage `x` is a `2`-morphism intertwining `act`. -/
@[ext]
structure Hom {x a : B} {t : a ⟶ a} [Bicategory.Monad t] (u v : RightAlgebra x t) where
  /-- The underlying `2`-morphism `u.hom ⟶ v.hom`. -/
  hom₂ : u.hom ⟶ v.hom
  /-- Equivariance with respect to the right `t`-actions. -/
  comm : hom₂ ▷ t ≫ v.act = u.act ≫ hom₂ := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- Generalized `t`-algebras at stage `x` form a category under vertical composition in `x ⟶ a`. -/
instance instCategory {x a : B} (t : a ⟶ a) [Bicategory.Monad t] : Category (RightAlgebra x t) where
  Hom := Hom
  id u := { hom₂ := 𝟙 u.hom }
  comp φ ψ := {
    hom₂ := φ.hom₂ ≫ ψ.hom₂
    comm := by rw [comp_whiskerRight_assoc, ψ.comm, φ.comm_assoc] }

/-- Two morphisms of generalized `t`-algebras are equal if their underlying `2`-morphisms agree. -/
@[ext] theorem ext_hom {x a : B} {t : a ⟶ a} [Bicategory.Monad t] {u v : RightAlgebra x t}
    {φ ψ : u ⟶ v} (h : φ.hom₂ = ψ.hom₂) : φ = ψ := Hom.ext h

/-- The underlying `2`-morphism of the identity morphism on `u : RightAlgebra x t` is `𝟙 u.hom`. -/
@[simp, grind =] theorem id_hom₂ {x a : B} {t : a ⟶ a} [Bicategory.Monad t] (u : RightAlgebra x t) :
    (𝟙 u : u ⟶ u).hom₂ = 𝟙 u.hom := by exact rfl

/-- The underlying `2`-morphism of a composite `φ ≫ ψ` in `RightAlgebra x t` is
`φ.hom₂ ≫ ψ.hom₂`. -/
@[simp, reassoc, grind =] theorem comp_hom₂ {x a : B} {t : a ⟶ a} [Bicategory.Monad t]
    {u v w : RightAlgebra x t} (φ : u ⟶ v) (ψ : v ⟶ w) :
    (φ ≫ ψ).hom₂ = φ.hom₂ ≫ ψ.hom₂ := by exact rfl

/-- Construct an isomorphism in `Monad.RightAlgebra x t` from an equivariant `2`-isomorphism. -/
@[expose, simps]
def isoMk {x a : B} {t : a ⟶ a} [Bicategory.Monad t] {u v : RightAlgebra x t}
    (e : u.hom ≅ v.hom) (hcomm : e.hom ▷ t ≫ v.act = u.act ≫ e.hom := by cat_disch) : u ≅ v where
  hom := { hom₂ := e.hom, comm := hcomm }
  inv := {
    hom₂ := e.inv
    comm := by
      rw [← cancel_mono e.hom, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id,
        ← hcomm, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp] }

/-- Pullback of a generalized `t`-algebra `u` at stage `x` along `k : y ⟶ x`. -/
@[expose, reducible, simps]
def precomp {x y : B} (k : y ⟶ x) {a : B} {t : a ⟶ a} [Bicategory.Monad t]
    (u : RightAlgebra x t) : RightAlgebra y t where
  hom := k ≫ u.hom
  act := (α_ k u.hom t).hom ≫ k ◁ u.act
  unit := by
    calc
      (k ≫ u.hom) ◁ Monad.eta ≫ (α_ k u.hom t).hom ≫ k ◁ u.act
        = (α_ k u.hom (𝟙 a)).hom ≫ k ◁ (u.hom ◁ Monad.eta ≫ u.act) := by bicategory
      _ = (α_ k u.hom (𝟙 a)).hom ≫ k ◁ (ρ_ u.hom).hom := by rw [u.unit]
      _ = (ρ_ (k ≫ u.hom)).hom := by bicategory
  assoc := by
    calc
      (α_ (k ≫ u.hom) t t).inv ≫ ((α_ k u.hom t).hom ≫ k ◁ u.act) ▷ t ≫
          (α_ k u.hom t).hom ≫ k ◁ u.act
        = 𝟙 _ ⊗≫ k ◁ ((α_ u.hom t t).inv ≫ u.act ▷ t ≫ u.act) := by bicategory
      _ = 𝟙 _ ⊗≫ k ◁ (u.hom ◁ Monad.mu ≫ u.act) := by rw [u.assoc]
      _ = (k ≫ u.hom) ◁ Monad.mu ≫ (α_ k u.hom t).hom ≫ k ◁ u.act := by bicategory
end RightAlgebra

/-- The canonical tautological `t`-algebra `(t, Monad.mu)` at the base stage `a`. -/
@[expose, reducible, simps]
def selfAlgebra {a : B} (t : a ⟶ a) [Bicategory.Monad t] : RightAlgebra a t :=
  { hom := t, act := Monad.mu, unit := Monad.mu_eta t,
    assoc := by rw [Monad.mu_assoc, Iso.inv_hom_id_assoc] }

/-- The stagewise forgetful functor `Monad.RightAlgebra x t ⥤ (x ⟶ a)` projecting `(u, ξ) ↦ u`. -/
@[expose, reducible, simps]
def forgetAlgebra (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] : RightAlgebra x t ⥤ (x ⟶ a) :=
  { obj := fun u ↦ u.hom, map := fun φ ↦ φ.hom₂ }

/-- The stagewise forgetful functor `forgetAlgebra x t` is faithful. -/
instance instFaithfulForgetAlgebra (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    (forgetAlgebra x t).Faithful where map_injective h := RightAlgebra.Hom.ext h

/-- The stagewise forgetful functor `forgetAlgebra x t` is conservative (reflects isomorphisms). -/
instance instReflectsIsomorphismsForgetAlgebra (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    (forgetAlgebra x t).ReflectsIsomorphisms where
  reflects {_ _} φ [IsIso φ.hom₂] :=
    ⟨(RightAlgebra.isoMk (asIso φ.hom₂) φ.comm).inv, by ext; simp, by ext; simp⟩

/-- Pullback functor `Monad.RightAlgebra x t ⥤ Monad.RightAlgebra y t` along `k : y ⟶ x`. -/
@[expose, reducible, simps!]
def algebraPrecomp {x y : B} (k : y ⟶ x) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    RightAlgebra x t ⥤ RightAlgebra y t where
  obj u := u.precomp k
  map φ := {
    hom₂ := k ◁ φ.hom₂
    comm := by
      dsimp
      rw [associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp, φ.comm,
        Bicategory.whiskerLeft_comp, Category.assoc] }
  map_id u := by ext; exact Bicategory.whiskerLeft_id k u.hom
  map_comp φ ψ := by ext; exact Bicategory.whiskerLeft_comp k φ.hom₂ ψ.hom₂

/-- Stagewise free generalized `t`-algebra functor `(x ⟶ a) ⥤ Monad.RightAlgebra x t`. -/
@[expose, reducible, simps!]
def freeAlgebra (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] : (x ⟶ a) ⥤ RightAlgebra x t where
  obj h := (selfAlgebra t).precomp h
  map σ := {
    hom₂ := σ ▷ t
    comm := by dsimp; rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc] }
  map_id h := by ext; exact Bicategory.id_whiskerRight h t
  map_comp σ τ := by ext; exact Bicategory.comp_whiskerRight σ τ t

private def freeForgetUnit (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    𝟭 (x ⟶ a) ⟶ freeAlgebra x t ⋙ forgetAlgebra x t where
  app h := (ρ_ h).inv ≫ h ◁ Monad.eta
  naturality _ _ σ := by dsimp; rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, assoc]

private def freeForgetCounit (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    forgetAlgebra x t ⋙ freeAlgebra x t ⟶ 𝟭 (RightAlgebra x t) where
  app u := { hom₂ := u.act, comm := by dsimp; rw [u.act_act, Category.assoc] }
  naturality _ _ φ := by ext; dsimp; exact φ.comm

/-- The stagewise free–forgetful adjunction `freeAlgebra x t ⊣ forgetAlgebra x t`. -/
def freeForgetAdjunction (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    freeAlgebra x t ⊣ forgetAlgebra x t :=
  CategoryTheory.Adjunction.mkOfUnitCounit {
    unit := freeForgetUnit x t
    counit := freeForgetCounit x t
    left_triangle := by
      ext h; dsimp [freeForgetUnit, freeForgetCounit]; rw [Category.id_comp]
      calc
        ((ρ_ h).inv ≫ h ◁ Monad.eta) ▷ t ≫ (α_ h t t).hom ≫ h ◁ Monad.mu
          = (ρ_ h).inv ▷ t ≫ (α_ h (𝟙 a) t).hom ≫ h ◁ (Monad.eta ▷ t ≫ Monad.mu) := by bicategory
        _ = (ρ_ h).inv ▷ t ≫ (α_ h (𝟙 a) t).hom ≫ h ◁ (λ_ t).hom := by rw [Monad.eta_mu]
        _ = 𝟙 (h ≫ t) := by bicategory
    right_triangle := by
      ext u; dsimp [freeForgetUnit, freeForgetCounit]
      rw [Category.id_comp, Category.assoc, u.unit, Iso.inv_hom_id] }

/-- The component of the unit of `freeForgetAdjunction x t` at `h : x ⟶ a`. -/
@[simp, grind =] theorem freeForgetAdjunction_unit_app (x : B) {a : B} (t : a ⟶ a)
    [Bicategory.Monad t] (h : x ⟶ a) :
    (freeForgetAdjunction x t).unit.app h = (ρ_ h).inv ≫ h ◁ Monad.eta := by exact rfl

/-- The underlying `2`-morphism of the counit of `freeForgetAdjunction x t` at `u`. -/
@[simp, grind =] theorem freeForgetAdjunction_counit_app_hom₂ (x : B) {a : B} (t : a ⟶ a)
    [Bicategory.Monad t] (u : RightAlgebra x t) :
    ((freeForgetAdjunction x t).counit.app u).hom₂ = u.act := by exact rfl

/-- Canonical Eilenberg–Moore comparison functor `(x ⟶ e) ⥤ Monad.RightAlgebra x t`. -/
@[expose, reducible, simps!]
def emComparison {e a : B} {t : a ⟶ a} [Bicategory.Monad t] (alg : RightAlgebra e t) (x : B) :
    (x ⟶ e) ⥤ RightAlgebra x t where
  obj k := (algebraPrecomp k t).obj alg
  map σ := {
    hom₂ := σ ▷ alg.hom
    comm := by dsimp; rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc] }
  map_id k := by ext; exact Bicategory.id_whiskerRight k alg.hom
  map_comp σ τ := by ext; exact Bicategory.comp_whiskerRight σ τ alg.hom

/-- Universal property of an Eilenberg–Moore object `(e, alg)` for `t : a ⟶ a` in `B`. -/
class IsEilenbergMoore {e a : B} {t : a ⟶ a} [Bicategory.Monad t]
    (alg : RightAlgebra e t) : Prop where
  /-- Every stagewise comparison functor `emComparison alg x` is an equivalence of categories. -/
  isEquivalence_emComparison : ∀ x : B, (emComparison alg x).IsEquivalence

/-- A generalized `t`-algebra `alg` is an Eilenberg–Moore object if and only if `emComparison alg x`
is an equivalence of categories for every stage `x : B`. -/
@[grind =] theorem isEilenbergMoore_iff {e a : B} {t : a ⟶ a} [Bicategory.Monad t]
    (alg : RightAlgebra e t) :
    IsEilenbergMoore alg ↔ ∀ x : B, (emComparison alg x).IsEquivalence :=
  ⟨fun h ↦ h.isEquivalence_emComparison, fun h ↦ ⟨h⟩⟩

namespace IsEilenbergMoore
section StreetRecovery
variable {e a : B} {t : a ⟶ a} [Bicategory.Monad t] (alg : RightAlgebra e t) [IsEilenbergMoore alg]

/-- Every stagewise comparison functor of an Eilenberg–Moore object is an equivalence. -/
instance instIsEquivalenceEmComparison (x : B) : (emComparison alg x).IsEquivalence :=
  IsEilenbergMoore.isEquivalence_emComparison x

/-- Street's free `1`-morphism `a ⟶ e`, chosen as an essential preimage of `selfAlgebra t`. -/
@[expose] noncomputable def freeHom : a ⟶ e := (emComparison alg a).objPreimage (selfAlgebra t)

/-- Definitional unfolding of `IsEilenbergMoore.freeHom alg`. -/
lemma freeHom_def : freeHom alg = (emComparison alg a).objPreimage (selfAlgebra t) := rfl

/-- Chosen isomorphism `(emComparison alg a).obj (freeHom alg) ≅ selfAlgebra t`. -/
@[expose] noncomputable def freeAlgebraIso :
    (emComparison alg a).obj (freeHom alg) ≅ selfAlgebra t :=
  (emComparison alg a).objObjPreimageIso (selfAlgebra t)

/-- Underlying `2`-isomorphism `freeHom alg ≫ alg.hom ≅ t`. -/
@[expose] noncomputable def monadIso : freeHom alg ≫ alg.hom ≅ t :=
  (forgetAlgebra a t).mapIso (freeAlgebraIso alg)

/-- Definitional unfolding of `IsEilenbergMoore.monadIso alg`. -/
lemma monadIso_def : monadIso alg = (forgetAlgebra a t).mapIso (freeAlgebraIso alg) := rfl

/-- Equivariance identity intertwining `(monadIso alg).hom` with `alg.act` and `Monad.mu`. -/
@[reassoc]
theorem monadIso_comm :
    (monadIso alg).hom ▷ t ≫ Monad.mu =
      (α_ (freeHom alg) alg.hom t).hom ≫ freeHom alg ◁ alg.act ≫ (monadIso alg).hom := by
  simpa [monadIso] using (freeAlgebraIso alg).hom.comm

private lemma precomp_associator_comm {x y z : B} (f : x ⟶ y) (g : y ⟶ z) (u : RightAlgebra z t) :
    (α_ f g u.hom).hom ▷ t ≫ (u.precomp g |>.precomp f).act =
      (u.precomp (f ≫ g)).act ≫ (α_ f g u.hom).hom := by
  dsimp
  calc
    (α_ f g u.hom).hom ▷ t ≫ (α_ f (g ≫ u.hom) t).hom ≫ f ◁ ((α_ g u.hom t).hom ≫ g ◁ u.act)
      = ((α_ f g u.hom).hom ▷ t ≫ (α_ f (g ≫ u.hom) t).hom ≫ f ◁ (α_ g u.hom t).hom) ≫
          f ◁ g ◁ u.act := by simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    _ = ((α_ (f ≫ g) u.hom t).hom ≫ (α_ f g (u.hom ≫ t)).hom) ≫ f ◁ g ◁ u.act := by
        congr 1; bicategory
    _ = ((α_ (f ≫ g) u.hom t).hom ≫ (f ≫ g) ◁ u.act) ≫ (α_ f g u.hom).hom := by
        simp only [Category.assoc, associator_naturality_right]

private lemma precomp_leftUnitor_inv_comm {x : B} (u : RightAlgebra x t) :
    (λ_ u.hom).inv ▷ t ≫ (u.precomp (𝟙 x)).act = u.act ≫ (λ_ u.hom).inv := by
  dsimp
  calc
    (λ_ u.hom).inv ▷ t ≫ (α_ (𝟙 x) u.hom t).hom ≫ 𝟙 x ◁ u.act
      = (λ_ (u.hom ≫ t)).inv ≫ 𝟙 x ◁ u.act := by bicategory
    _ = u.act ≫ (λ_ u.hom).inv := by rw [leftUnitor_inv_naturality]

private noncomputable def counitAlgHom :
    (emComparison alg e).obj (alg.hom ≫ freeHom alg) ⟶ (emComparison alg e).obj (𝟙 e) :=
  { hom₂ := (α_ alg.hom (freeHom alg) alg.hom).hom
    comm := precomp_associator_comm alg.hom (freeHom alg) alg } ≫
    (algebraPrecomp alg.hom t).map (freeAlgebraIso alg).hom ≫
    { hom₂ := alg.act, comm := by dsimp; rw [alg.act_act, Category.assoc] } ≫
    { hom₂ := (λ_ alg.hom).inv, comm := precomp_leftUnitor_inv_comm alg }

private noncomputable def counitHom : alg.hom ≫ freeHom alg ⟶ 𝟙 e :=
  (emComparison alg e).preimage (counitAlgHom alg)

private lemma counitHom_whiskerRight :
    counitHom alg ▷ alg.hom =
      (α_ alg.hom (freeHom alg) alg.hom).hom ≫ alg.hom ◁ (monadIso alg).hom ≫
        alg.act ≫ (λ_ alg.hom).inv := by
  simpa [counitHom, counitAlgHom, monadIso] using
    congrArg RightAlgebra.Hom.hom₂ ((emComparison alg e).map_preimage (counitAlgHom alg))

private noncomputable def unitHom : 𝟙 a ⟶ freeHom alg ≫ alg.hom := Monad.eta ≫ (monadIso alg).inv

/-- Street's recovery of a generating internal adjunction `freeHom alg ⊣ alg.hom` in `B`. -/
noncomputable def adj : freeHom alg ⊣ alg.hom where
  unit := unitHom alg
  counit := counitHom alg
  left_triangle := by
    apply (emComparison alg a).map_injective; ext; dsimp [leftZigzag, unitHom]
    have hact : (α_ (freeHom alg) alg.hom t).hom ≫ freeHom alg ◁ alg.act =
        (monadIso alg).hom ▷ t ≫ Monad.mu ≫ (monadIso alg).inv := by
      rw [← cancel_mono (monadIso alg).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (monadIso_comm alg).symm
    have hmid :
        (Monad.eta ≫ (monadIso alg).inv) ▷ (freeHom alg ≫ alg.hom) ≫
            (freeHom alg ≫ alg.hom) ◁ (monadIso alg).hom ≫
            ((α_ (freeHom alg) alg.hom t).hom ≫ freeHom alg ◁ alg.act) ≫
            (freeHom alg ◁ (λ_ alg.hom).inv ≫ (α_ (freeHom alg) (𝟙 e) alg.hom).inv) =
          (𝟙 a ◁ (monadIso alg).hom) ≫ (λ_ t).hom ≫ (monadIso alg).inv ≫
            (freeHom alg ◁ (λ_ alg.hom).inv ≫ (α_ (freeHom alg) (𝟙 e) alg.hom).inv) := by
      rw [← whisker_exchange_assoc, hact]
      simp only [comp_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp, Monad.eta_mu_assoc]
    calc
      ((Monad.eta ≫ (monadIso alg).inv) ▷ freeHom alg ⊗≫ freeHom alg ◁ counitHom alg) ▷ alg.hom
        = ((Monad.eta ≫ (monadIso alg).inv) ▷ freeHom alg ≫
            (α_ (freeHom alg) alg.hom (freeHom alg)).hom) ▷ alg.hom ≫
            (α_ (freeHom alg) (alg.hom ≫ freeHom alg) alg.hom).hom ≫
            freeHom alg ◁ (counitHom alg ▷ alg.hom) ≫
            (α_ (freeHom alg) (𝟙 e) alg.hom).inv := by bicategory
      _ = ((Monad.eta ≫ (monadIso alg).inv) ▷ freeHom alg ≫
            (α_ (freeHom alg) alg.hom (freeHom alg)).hom) ▷ alg.hom ≫
            (α_ (freeHom alg) (alg.hom ≫ freeHom alg) alg.hom).hom ≫
            freeHom alg ◁ ((α_ alg.hom (freeHom alg) alg.hom).hom ≫
              alg.hom ◁ (monadIso alg).hom ≫ alg.act ≫ (λ_ alg.hom).inv) ≫
            (α_ (freeHom alg) (𝟙 e) alg.hom).inv := by rw [counitHom_whiskerRight]
      _ = (α_ (𝟙 a) (freeHom alg) alg.hom).hom ≫
            ((Monad.eta ≫ (monadIso alg).inv) ▷ (freeHom alg ≫ alg.hom) ≫
              (freeHom alg ≫ alg.hom) ◁ (monadIso alg).hom ≫
              ((α_ (freeHom alg) alg.hom t).hom ≫ freeHom alg ◁ alg.act) ≫
              (freeHom alg ◁ (λ_ alg.hom).inv ≫ (α_ (freeHom alg) (𝟙 e) alg.hom).inv)) := by
          bicategory
      _ = (α_ (𝟙 a) (freeHom alg) alg.hom).hom ≫
            ((𝟙 a ◁ (monadIso alg).hom) ≫ (λ_ t).hom ≫ (monadIso alg).inv ≫
              (freeHom alg ◁ (λ_ alg.hom).inv ≫ (α_ (freeHom alg) (𝟙 e) alg.hom).inv)) := by
          rw [hmid]
      _ = (α_ (𝟙 a) (freeHom alg) alg.hom).hom ≫
            ((λ_ (freeHom alg ≫ alg.hom)).hom ≫
              (freeHom alg ◁ (λ_ alg.hom).inv ≫ (α_ (freeHom alg) (𝟙 e) alg.hom).inv)) := by
          rw [leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc]
      _ = ((λ_ (freeHom alg)).hom ≫ (ρ_ (freeHom alg)).inv) ▷ alg.hom := by bicategory
  right_triangle := by
    dsimp [rightZigzag, unitHom]
    calc
      alg.hom ◁ (Monad.eta ≫ (monadIso alg).inv) ⊗≫ counitHom alg ▷ alg.hom
        = alg.hom ◁ Monad.eta ≫ alg.hom ◁ (monadIso alg).inv ≫
            (α_ alg.hom (freeHom alg) alg.hom).inv ≫ (counitHom alg ▷ alg.hom) := by bicategory
      _ = alg.hom ◁ Monad.eta ≫ alg.hom ◁ (monadIso alg).inv ≫
            (α_ alg.hom (freeHom alg) alg.hom).inv ≫
            ((α_ alg.hom (freeHom alg) alg.hom).hom ≫ alg.hom ◁ (monadIso alg).hom ≫
              alg.act ≫ (λ_ alg.hom).inv) := by rw [counitHom_whiskerRight]
      _ = (alg.hom ◁ Monad.eta ≫ alg.act) ≫ (λ_ alg.hom).inv := by
          simp only [Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
            Bicategory.whiskerLeft_id, Category.id_comp, Category.assoc]
      _ = (ρ_ alg.hom).hom ≫ (λ_ alg.hom).inv := by rw [alg.unit]

/-- The unit of Street's monadic adjunction `adj alg` is `Monad.eta ≫ (monadIso alg).inv`. -/
@[simp, grind =] theorem adj_unit : (adj alg).unit = Monad.eta ≫ (monadIso alg).inv := by exact rfl

/-- Characterizing whiskered equation for `(adj alg).counit ▷ alg.hom`. -/
theorem adj_counit_whiskerRight :
    (adj alg).counit ▷ alg.hom =
      (α_ alg.hom (freeHom alg) alg.hom).hom ≫ alg.hom ◁ (monadIso alg).hom ≫
        alg.act ≫ (λ_ alg.hom).inv := counitHom_whiskerRight alg

/-- Street's monad comparison theorem: `monadIso alg : freeHom alg ≫ alg.hom ≅ t` is an
isomorphism of monoid objects in `EndMonoidal a` from `(adj alg).toMonad` to `t`. -/
theorem isMonHom_monadIso :
    @IsMonHom _ _ _ _ _ (adj alg).toMonad ‹_› (monadIso alg).hom := by
  refine (@isMonadHom_iff B _ a (freeHom alg ≫ alg.hom) t (adj alg).toMonad ‹_›
    (monadIso alg).hom).mpr ⟨by simp, ?_⟩
  rw [Bicategory.Adjunction.toMonad_mu, adj_counit_whiskerRight]; symm
  calc
    ((α_ (freeHom alg) alg.hom (freeHom alg ≫ alg.hom)).hom ≫
        freeHom alg ◁ ((α_ alg.hom (freeHom alg) alg.hom).inv ≫
          ((α_ alg.hom (freeHom alg) alg.hom).hom ≫
            alg.hom ◁ (monadIso alg).hom ≫ alg.act ≫ (λ_ alg.hom).inv) ≫
          (λ_ alg.hom).hom)) ≫ (monadIso alg).hom
      = (α_ (freeHom alg) alg.hom (freeHom alg ≫ alg.hom)).hom ≫
          freeHom alg ◁ (alg.hom ◁ (monadIso alg).hom) ≫
          freeHom alg ◁ alg.act ≫ (monadIso alg).hom := by bicategory
    _ = ((freeHom alg ≫ alg.hom) ◁ (monadIso alg).hom) ≫
          ((α_ (freeHom alg) alg.hom t).hom ≫ freeHom alg ◁ alg.act ≫ (monadIso alg).hom) := by
        rw [← Category.assoc, ← associator_naturality_right]; simp only [Category.assoc]
    _ = ((freeHom alg ≫ alg.hom) ◁ (monadIso alg).hom) ≫ ((monadIso alg).hom ▷ t ≫ Monad.mu) := by
        rw [← monadIso_comm]
    _ = ((monadIso alg).hom ▷ (freeHom alg ≫ alg.hom) ≫ t ◁ (monadIso alg).hom) ≫ Monad.mu := by
        rw [← Category.assoc, ← whisker_exchange, Category.assoc]
end StreetRecovery
end IsEilenbergMoore
end Algebras
end Bicategory.Monad

namespace Monad
section CatEilenbergMoore
variable {C : Type u} [Category.{u} C] (T : CategoryTheory.Monad C)

/-- Every ordinary monad `T` equips `T.toFunctor.toCatHom` in `Cat` with `Bicategory.Monad`. -/
instance instBicategoryMonadToCatHom : Bicategory.Monad T.toFunctor.toCatHom where
  one := T.η.toCatHom₂; mul := T.μ.toCatHom₂
  one_mul := by ext X; simp [whiskerRight_def, leftUnitor_def]
  mul_one := by ext X; simp [whiskerLeft_def, rightUnitor_def]
  mul_assoc := by ext X; simpa [whiskerRight_def, whiskerLeft_def, associator_def] using T.assoc X

@[simp]
theorem instBicategoryMonadToCatHom_one :
    MonObj.one (X := T.toFunctor.toCatHom) = T.η.toCatHom₂ := rfl

@[simp]
theorem instBicategoryMonadToCatHom_mul :
    MonObj.mul (X := T.toFunctor.toCatHom) = T.μ.toCatHom₂ := rfl

/-- Evaluation natural transformation `T.forget ⋙ T.toFunctor ⟶ T.forget` sending `(A, a) ↦ a`. -/
@[expose, simps]
def catEvalNatTrans : T.forget ⋙ T.toFunctor ⟶ T.forget :=
  { app := fun A ↦ A.a, naturality := fun _ _ f ↦ f.h }

/-- Classical Eilenberg–Moore category `Cat.of T.Algebra` as a generalized `T`-algebra in `Cat`. -/
@[expose, simps]
def catEilenbergMooreAlgebra :
    Bicategory.Monad.RightAlgebra (Cat.of T.Algebra) T.toFunctor.toCatHom where
  hom := T.forget.toCatHom; act := (catEvalNatTrans T).toCatHom₂
  unit := by ext A; simpa [Bicategory.Monad.eta] using A.unit
  assoc := by ext A; simpa [Bicategory.Monad.mu] using A.assoc.symm

private def catEmInverseObj {X : Cat.{u, u}}
    (u : Bicategory.Monad.RightAlgebra X T.toFunctor.toCatHom) : X ⥤ T.Algebra where
  obj x := {
    A := u.hom.toFunctor.obj x
    a := u.act.toNatTrans.app x
    unit := by simpa [Bicategory.Monad.eta] using congrArg (fun α ↦ α.toNatTrans.app x) u.unit
    assoc := by
      have h := congrArg (fun α ↦ α.toNatTrans.app x) u.assoc
      dsimp [Bicategory.Monad.mu] at h; rw [Category.id_comp] at h; exact h.symm }
  map f := { f := u.hom.toFunctor.map f, h := by simpa using u.act.toNatTrans.naturality f }
  map_id x := by ext; exact u.hom.toFunctor.map_id x
  map_comp f g := by ext; exact u.hom.toFunctor.map_comp f g

private def catEmInverse (X : Cat.{u, u}) :
    Bicategory.Monad.RightAlgebra X T.toFunctor.toCatHom ⥤ (X ⟶ Cat.of T.Algebra) where
  obj u := (catEmInverseObj T u).toCatHom
  map {u v} φ := NatTrans.toCatHom₂ {
    app x := ({ f := φ.hom₂.toNatTrans.app x, h := congrArg (fun α ↦ α.toNatTrans.app x) φ.comm } :
      (catEmInverseObj T u).obj x ⟶ (catEmInverseObj T v).obj x)
    naturality _ _ f := by apply Monad.Algebra.Hom.ext; exact φ.hom₂.toNatTrans.naturality f }
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private def catEmUnitApp {X : Cat.{u, u}} (K : X ⟶ Cat.of T.Algebra) :
    K ≅ (catEmInverse T X).obj
      ((Bicategory.Monad.emComparison (catEilenbergMooreAlgebra T) X).obj K) :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun x ↦ Monad.Algebra.isoMk (Iso.refl ((K.toFunctor.obj x).A)) (by
      change T.map (𝟙 _) ≫ (𝟙 _ ≫ (K.toFunctor.obj x).a) = (K.toFunctor.obj x).a ≫ 𝟙 _; simp))
    (fun f ↦ by
      apply Monad.Algebra.Hom.ext
      change (K.toFunctor.map f).f ≫ 𝟙 _ = 𝟙 _ ≫ (K.toFunctor.map f).f; simp))

private def catEmCounitApp {X : Cat.{u, u}}
    (u : Bicategory.Monad.RightAlgebra X T.toFunctor.toCatHom) :
    (Bicategory.Monad.emComparison (catEilenbergMooreAlgebra T) X).obj
      ((catEmInverse T X).obj u) ≅ u :=
  Bicategory.Monad.RightAlgebra.isoMk
    (Cat.Hom.isoMk (NatIso.ofComponents (fun x ↦ Iso.refl (u.hom.toFunctor.obj x)) (by
      intro _ _ f; change u.hom.toFunctor.map f ≫ 𝟙 _ = 𝟙 _ ≫ u.hom.toFunctor.map f; simp)))
    (by
      ext x; change T.map (𝟙 _) ≫ u.act.toNatTrans.app x = (𝟙 _ ≫ u.act.toNatTrans.app x) ≫ 𝟙 _
      simp)

/-- Stagewise equivalence `(X ⟶ Cat.of T.Algebra) ≌ Monad.RightAlgebra X T.toFunctor.toCatHom`. -/
def catEmComparisonEquivalence (X : Cat.{u, u}) :
    (X ⟶ Cat.of T.Algebra) ≌ Bicategory.Monad.RightAlgebra X T.toFunctor.toCatHom where
  functor := Bicategory.Monad.emComparison (catEilenbergMooreAlgebra T) X
  inverse := catEmInverse T X
  unitIso := NatIso.ofComponents (catEmUnitApp T) (fun σ ↦ by
    ext x; apply Monad.Algebra.Hom.ext
    change (σ.toNatTrans.app x).f ≫ 𝟙 _ = 𝟙 _ ≫ (σ.toNatTrans.app x).f; simp)
  counitIso := NatIso.ofComponents (catEmCounitApp T) (fun φ ↦ by
    ext x; change φ.hom₂.toNatTrans.app x ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom₂.toNatTrans.app x; simp)
  functor_unitIso_comp _ := by ext x; change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp

/-- The forward functor of `catEmComparisonEquivalence T X` is the Eilenberg–Moore comparison
functor `emComparison (catEilenbergMooreAlgebra T) X`. -/
@[simp, grind =]
theorem catEmComparisonEquivalence_functor (X : Cat.{u, u}) :
    (catEmComparisonEquivalence T X).functor =
      Bicategory.Monad.emComparison (catEilenbergMooreAlgebra T) X := by exact rfl

/-- For every ordinary monad `T : CategoryTheory.Monad C`, `Cat.of T.Algebra` satisfies
`Bicategory.Monad.IsEilenbergMoore` in `Cat`. -/
instance instIsEilenbergMooreCatEilenbergMooreAlgebra :
    Bicategory.Monad.IsEilenbergMoore (catEilenbergMooreAlgebra T) where
  isEquivalence_emComparison X := by
    rw [← catEmComparisonEquivalence_functor T X]
    exact (catEmComparisonEquivalence T X).isEquivalence_functor
end CatEilenbergMoore
end Monad

namespace MonoidalSingleObj
/-- Two-element type `ULift Bool` as an endomorphism `1`-cell in `MonoidalSingleObj (Type u)`. -/
abbrev uliftBoolHom : MonoidalSingleObj.star (Type u) ⟶ MonoidalSingleObj.star (Type u) :=
  ULift.{u} Bool

attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- Join monoid `(ULift Bool, ||, false)` as a monad in `MonoidalSingleObj (Type u)`. -/
scoped instance instBicategoryMonadULiftBoolHom : Bicategory.Monad (uliftBoolHom.{u}) where
  one := TypeCat.ofHom fun _ ↦ ULift.up false
  mul := TypeCat.ofHom fun p ↦ ULift.up (p.1.down || p.2.down)
  one_mul := ConcreteCategory.hom_ext (C := Type u) _ _ fun ⟨⟨⟩, ⟨b⟩⟩ ↦
    congrArg ULift.up (Bool.false_or b)
  mul_one := ConcreteCategory.hom_ext (C := Type u) _ _ fun ⟨⟨b⟩, ⟨⟩⟩ ↦
    congrArg ULift.up (Bool.or_false b)
  mul_assoc := ConcreteCategory.hom_ext (C := Type u) _ _ fun ⟨⟨⟨b₁⟩, ⟨b₂⟩⟩, ⟨b₃⟩⟩ ↦
    congrArg ULift.up (Bool.or_assoc b₁ b₂ b₃)

/-- Non-vacuity: `uliftBoolHom` in `MonoidalSingleObj (Type u)` is not isomorphic to `𝟙 _`. -/
theorem not_nonempty_iso_uliftBoolHom_id :
    ¬ Nonempty (uliftBoolHom.{u} ≅ 𝟙 (MonoidalSingleObj.star (Type u))) := by
  rintro ⟨e⟩
  let e' : (ULift.{u} Bool : Type u) ≅ PUnit.{u + 1} := e
  have h₁ := congrArg (fun f : ULift.{u} Bool ⟶ _ ↦ f (ULift.up false)) e'.hom_inv_id
  have h₂ := congrArg (fun f : ULift.{u} Bool ⟶ _ ↦ f (ULift.up true)) e'.hom_inv_id
  dsimp at h₁ h₂
  rw [Subsingleton.elim (e'.hom (ULift.up false)) (e'.hom (ULift.up true))] at h₁
  exact Bool.false_ne_true (congrArg ULift.down (h₁.symm.trans h₂))

private def punitTrivAlgebra :
    Bicategory.Monad.RightAlgebra (MonoidalSingleObj.star (Type u)) (uliftBoolHom.{u}) where
  hom := (PUnit.{u + 1} : MonoidalSingleObj.star (Type u) ⟶ MonoidalSingleObj.star (Type u))
  act := TypeCat.ofHom (X := PUnit.{u + 1} × ULift.{u} Bool) (Y := PUnit.{u + 1}) fun _ ↦ PUnit.unit
  unit := ConcreteCategory.hom_ext (C := Type u) _ _ fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl
  assoc := ConcreteCategory.hom_ext (C := Type u) _ _ fun ⟨⟨⟩, ⟨⟨_⟩, ⟨_⟩⟩⟩ ↦ rfl

/-- Negative witness: `selfAlgebra uliftBoolHom` does not satisfy `IsEilenbergMoore`. -/
theorem not_isEilenbergMoore_selfAlgebra_uliftBoolHom :
    ¬ Bicategory.Monad.IsEilenbergMoore (Bicategory.Monad.selfAlgebra (uliftBoolHom.{u})) := by
  intro hem
  have := hem.isEquivalence_emComparison (MonoidalSingleObj.star (Type u))
  let F := Bicategory.Monad.emComparison (Bicategory.Monad.selfAlgebra (uliftBoolHom.{u}))
    (MonoidalSingleObj.star (Type u))
  let K := F.objPreimage punitTrivAlgebra.{u}
  let hhom : (K × ULift.{u} Bool : Type u) ≅ PUnit.{u + 1} :=
    (Bicategory.Monad.forgetAlgebra _ _).mapIso (F.objObjPreimageIso punitTrivAlgebra.{u})
  let x : K := (hhom.inv PUnit.unit).1
  have hf := congrArg (fun f : (K × ULift.{u} Bool : Type u) ⟶ _ ↦ f (x, ULift.up false))
    hhom.hom_inv_id
  have ht := congrArg (fun f : (K × ULift.{u} Bool : Type u) ⟶ _ ↦ f (x, ULift.up true))
    hhom.hom_inv_id
  dsimp at hf ht
  rw [Subsingleton.elim (hhom.hom (x, ULift.up false)) (hhom.hom (x, ULift.up true))] at hf
  exact Bool.false_ne_true (congrArg (fun p ↦ p.2.down) (hf.symm.trans ht))

/-- Existential positive witness for `Bicategory.Monad.IsEilenbergMoore` on `Discrete Bool`. -/
theorem exists_isEilenbergMoore_cat :
    ∃ alg : Bicategory.Monad.RightAlgebra (Cat.of (CategoryTheory.Monad.id (Discrete Bool)).Algebra)
      (CategoryTheory.Monad.id (Discrete Bool)).toFunctor.toCatHom,
      Bicategory.Monad.IsEilenbergMoore alg :=
  ⟨CategoryTheory.Monad.catEilenbergMooreAlgebra _, inferInstance⟩

/-- Existential negative witness for `Bicategory.Monad.IsEilenbergMoore` on `ULift Bool`. -/
theorem exists_not_isEilenbergMoore :
    ∃ alg : Bicategory.Monad.RightAlgebra (MonoidalSingleObj.star (Type u)) (uliftBoolHom.{u}),
      ¬ Bicategory.Monad.IsEilenbergMoore alg :=
  ⟨_, not_isEilenbergMoore_selfAlgebra_uliftBoolHom.{u}⟩
end MonoidalSingleObj
end CategoryTheory
