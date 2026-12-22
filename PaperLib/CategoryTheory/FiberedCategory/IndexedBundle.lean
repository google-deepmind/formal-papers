module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Categories of Contravariant Indexed Bundles

For a strict contravariant indexed category `Bun : Cᵒᵖ ⥤ Cat`, this module constructs the total
bundle category `CategoryTheory.IndexedBundle Bun` ($\int \mathsf{Bun}$) and its base projection
`CategoryTheory.IndexedBundle.forget`, proves its equivalence over `C` with
`CategoryTheory.Pseudofunctor.CoGrothendieck Bun.toPseudofunctor'`, develops strict and dependent
sections together with pointwise products (`CategoryTheory.indexedCatProd`), and establishes the
Grothendieck fibration structure, vertical/cartesian factorization, and pullback criteria in
`IndexedBundle Bun`.

## Main declarations
- `CategoryTheory.IndexedBundle`, `CategoryTheory.IndexedBundle.forget`,
  `CategoryTheory.IndexedBundle.coGrothendieckEquiv`: total category $\int \mathsf{Bun}$, base
  projection to `C`, and equivalence with `Pseudofunctor.CoGrothendieck Bun.toPseudofunctor'`.
- `CategoryTheory.IndexedBundle.IsSection`, `CategoryTheory.IndexedBundle.DepSection`,
  `CategoryTheory.Cat.prodFunctor`, `CategoryTheory.indexedCatProd`,
  `CategoryTheory.IndexedBundle.prodFst`, `CategoryTheory.IndexedBundle.prodSnd`,
  `CategoryTheory.IndexedBundle.DepSection.prod`, `CategoryTheory.IndexedBundle.sectionProd`: strict
  sections, dependent sections, pointwise products, projections, and section pairing.
- `CategoryTheory.IndexedBundle.IsVertical`, `CategoryTheory.IndexedBundle.IsCartesianHom`,
  `CategoryTheory.IndexedBundle.verticalHom`, `CategoryTheory.IndexedBundle.cartesianLift`,
  `CategoryTheory.IndexedBundle.factorize_vertical_cartesian`,
  `CategoryTheory.IndexedBundle.instIsFiberedForget`: vertical/cartesian morphisms, canonical
  factorization, Grothendieck fibration structure, and pullback squares.

## References

* Chiara Sarti, Jamie Vicary, *Posetal Diagrams for Logically-Structured Semistrict Higher
  Categories*, arXiv:2305.11637 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BundleCategory
namespace CategoryTheory
open Opposite
universe v₁ u₁ v₂ u₂
private lemma Cat.map_of_functor_eq {A B : Cat.{v₂, u₂}} {F G : A ⥤ B} (h : F = G) {x y : A}
    (f : x ⟶ y) : F.map f = eqToHom (by rw [h]) ≫ G.map f ≫ eqToHom (by rw [h]) := by
  subst h; simp

private lemma comp_comp_eqToHom {D : Type u₂} [Category.{v₂} D] {a b c d e : D}
    (u : a ⟶ b) (v : b ⟶ c) (h₁ : c = d) (h₂ : d = e) (h₃ : c = e) :
    u ≫ v ≫ eqToHom h₃ = (u ≫ v ≫ eqToHom h₁) ≫ eqToHom h₂ := by subst h₁ h₂; simp

private lemma cat_eqToHom_app_eq {A B : Cat.{v₂, u₂}} {F G : A ⟶ B} (h : F = G) (x : A)
    {y : B} (h₁ : F.toFunctor.obj x = y) (h₂ : y = G.toFunctor.obj x) :
    (eqToHom h).toNatTrans.app x = eqToHom h₁ ≫ eqToHom h₂ := by subst h h₁; simp

variable {C : Type u₁} [Category.{v₁} C]

/-- Objects of the category of bundles $\int \mathsf{Bun}$ of `Bun : Cᵒᵖ ⥤ Cat`. -/
@[ext] structure IndexedBundle (Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}) where
  /-- The base context $c \in \mathcal{C}$. -/
  base : C
  /-- The fiber object $A \in \mathsf{Bun}(c)$ over `base`. -/
  fiber : Bun.obj (op base)

namespace IndexedBundle
variable {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}}

/-- A bundle morphism $\binom{g_\sharp}{g} : \binom{A}{c} \rightrightarrows \binom{A'}{c'}$ in
$\int \mathsf{Bun}$, consisting of $g : c \to c'$ and $g_\sharp : A \to g^* A'$. -/
structure Hom (X Y : IndexedBundle Bun) where
  /-- The underlying morphism $g : c \to c'$ of base contexts. -/
  base : X.base ⟶ Y.base
  /-- The forward fiber morphism $g_\sharp : A \to g^* A'$ over the domain context. -/
  fiber : X.fiber ⟶ (Bun.map base.op).toFunctor.obj Y.fiber

/-- Category structure data (identities and composition) on `IndexedBundle Bun`. -/
instance instCategoryStruct : CategoryStruct (IndexedBundle Bun) where
  Hom := Hom
  id X := { base := 𝟙 X.base, fiber := eqToHom (by simp) }
  comp f g :=
    { base := f.base ≫ g.base
      fiber := f.fiber ≫ (Bun.map f.base.op).toFunctor.map g.fiber ≫ eqToHom (by simp) }

/-- Base component of the identity morphism in `IndexedBundle Bun`. -/
@[simp, grind =] lemma id_base (X : IndexedBundle Bun) : (𝟙 X : X ⟶ X).base = 𝟙 X.base := rfl

/-- Fiber component of the identity morphism in `IndexedBundle Bun`. -/
@[simp, grind =] lemma id_fiber (X : IndexedBundle Bun) :
    (𝟙 X : X ⟶ X).fiber = eqToHom (by simp) := rfl

/-- Base component of a composite morphism in `IndexedBundle Bun`. -/
@[simp, grind =] lemma comp_base {X Y Z : IndexedBundle Bun} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = f.base ≫ g.base := rfl

/-- Fiber component of a composite morphism in `IndexedBundle Bun`. -/
@[simp, grind =] lemma comp_fiber {X Y Z : IndexedBundle Bun} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fiber = f.fiber ≫ (Bun.map f.base.op).toFunctor.map g.fiber ≫ eqToHom (by simp) := rfl

/-- Extensionality for morphisms in `IndexedBundle Bun` via base and fiber components. -/
@[ext (iff := false)] lemma hom_ext {X Y : IndexedBundle Bun} {f g : X ⟶ Y} (hb : f.base = g.base)
    (hf : f.fiber = g.fiber ≫ eqToHom (by rw [hb])) : f = g := by
  cases f; cases g; dsimp at hb; subst hb; congr; simpa using hf

private lemma id_comp_fiber {X Y : IndexedBundle Bun} (f : X ⟶ Y) :
    (𝟙 X ≫ f).fiber = f.fiber ≫ eqToHom (by simp) := by
  simp only [comp_fiber, id_fiber]; dsimp only [id_base]
  rw [Cat.map_of_functor_eq (by rw [op_id, Bun.map_id, Cat.Hom.id_toFunctor] :
    (Bun.map (𝟙 X.base).op).toFunctor = 𝟭 _)]; simp

private lemma comp_id_fiber {X Y : IndexedBundle Bun} (f : X ⟶ Y) :
    (f ≫ 𝟙 Y).fiber = f.fiber ≫ eqToHom (by simp) := by simp [comp_fiber, id_fiber, eqToHom_map]

private lemma assoc_fiber {W X Y Z : IndexedBundle Bun} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    ((f ≫ g) ≫ h).fiber = (f ≫ g ≫ h).fiber ≫ eqToHom (by simp) := by
  simp only [comp_fiber, Functor.map_comp, Category.assoc]; dsimp only [comp_base]
  rw [Cat.map_of_functor_eq (by rw [op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor] :
    (Bun.map (f.base ≫ g.base).op).toFunctor =
      (Bun.map g.base.op).toFunctor ⋙ (Bun.map f.base.op).toFunctor)]; simp [eqToHom_map]

/-- Category instance on the contravariant bundle construction `IndexedBundle Bun`. -/
instance instCategory : Category (IndexedBundle Bun) where
  toCategoryStruct := instCategoryStruct
  id_comp f := by exact hom_ext (by simp) (id_comp_fiber f)
  comp_id f := by exact hom_ext (by simp) (comp_id_fiber f)
  assoc f g h := by exact hom_ext (by simp) (assoc_fiber f g h)

/-- Fiber component equality (up to base-equality transport) from equality of bundle morphisms. -/
lemma hom_fiber_eq_of_eq {X Y : IndexedBundle Bun} {f g : X ⟶ Y} (h : f = g) :
    f.fiber = g.fiber ≫ eqToHom (by rw [congrArg (fun k : X ⟶ Y ↦ k.base) h]) := by subst h; simp

/-- Base component of `eqToHom` in `IndexedBundle Bun`. -/
@[simp] lemma eqToHom_base {X Y : IndexedBundle Bun} (h : X = Y) :
    (eqToHom h).base = eqToHom (congrArg IndexedBundle.base h) := by subst h; rfl

/-- Fiber component of `eqToHom` in `IndexedBundle Bun`. -/
@[simp] lemma eqToHom_fiber {X Y : IndexedBundle Bun} (h : X = Y) :
    (eqToHom h).fiber = eqToHom (by subst h; simp) := by subst h; rfl

variable (Bun) in
/-- Projection $\pi_{\mathsf{Bun}} : \int \mathsf{Bun} \to \mathcal{C}$ forgetting fibers. -/
@[simps] def forget : IndexedBundle Bun ⥤ C where obj X := X.base; map f := f.base

variable (Bun) in
/-- Definitional expansion of `IndexedBundle.forget`. -/
lemma forget_def : forget Bun = { obj := fun X ↦ X.base, map := fun f ↦ f.base } := rfl

variable (Bun) in
/-- Forward comparison functor to `Pseudofunctor.CoGrothendieck Bun.toPseudofunctor'`. -/
@[simps] def toCoGrothendieck :
    IndexedBundle Bun ⥤ Pseudofunctor.CoGrothendieck Bun.toPseudofunctor' where
  obj X := ⟨X.base, X.fiber⟩
  map f := ⟨f.base, f.fiber⟩
  map_id _ := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp) (by
    simp only [id_fiber, Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
      Functor.toPseudofunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]
    exact (eqToHom_trans _ _).symm)
  map_comp _ _ := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp) (by
    simp only [comp_fiber, Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
      Functor.toPseudofunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]
    exact comp_comp_eqToHom _ _ _ _ _)

variable (Bun) in
/-- Definitional expansion of `IndexedBundle.toCoGrothendieck`. -/
lemma toCoGrothendieck_def : toCoGrothendieck Bun =
    { obj := fun X ↦ ⟨X.base, X.fiber⟩, map := fun f ↦ ⟨f.base, f.fiber⟩
      map_id := (toCoGrothendieck Bun).map_id
      map_comp := (toCoGrothendieck Bun).map_comp } := rfl

variable (Bun) in
/-- Inverse comparison functor from `Pseudofunctor.CoGrothendieck Bun.toPseudofunctor'`. -/
@[simps] def fromCoGrothendieck :
    Pseudofunctor.CoGrothendieck Bun.toPseudofunctor' ⥤ IndexedBundle Bun where
  obj X := ⟨X.base, X.fiber⟩
  map f := ⟨f.base, f.fiber⟩
  map_id _ := hom_ext (by simp) (by
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, id_fiber,
      Functor.toPseudofunctor'_mapId, eqToIso.inv]
    exact cat_eqToHom_app_eq _ _ _ _)
  map_comp {X Y Z} f g := hom_ext (by simp) (by
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, comp_fiber,
      Functor.toPseudofunctor'_mapComp, eqToIso.inv]
    exact (congrArg (f.fiber ≫ (Bun.map f.base.op).toFunctor.map g.fiber ≫ ·)
      (Cat.eqToHom_app _ _ _ Z.fiber)).trans (comp_comp_eqToHom _ _ _ _ _))

variable (Bun) in
/-- Definitional expansion of `IndexedBundle.fromCoGrothendieck`. -/
lemma fromCoGrothendieck_def : fromCoGrothendieck Bun =
    { obj := fun X ↦ ⟨X.base, X.fiber⟩, map := fun f ↦ ⟨f.base, f.fiber⟩
      map_id := (fromCoGrothendieck Bun).map_id
      map_comp := (fromCoGrothendieck Bun).map_comp } := rfl

variable (Bun) in
/-- Canonical equivalence with `Pseudofunctor.CoGrothendieck Bun.toPseudofunctor'`. -/
@[simps!] def coGrothendieckEquiv :
    IndexedBundle Bun ≌ Pseudofunctor.CoGrothendieck Bun.toPseudofunctor' where
  functor := toCoGrothendieck Bun
  inverse := fromCoGrothendieck Bun
  unitIso := Iso.refl (𝟭 (IndexedBundle Bun))
  counitIso := Iso.refl (fromCoGrothendieck Bun ⋙ toCoGrothendieck Bun)
  functor_unitIso_comp X := by
    simp only [Iso.refl_hom, NatTrans.id_app]
    exact (Category.comp_id _).trans ((toCoGrothendieck Bun).map_id X)

variable (Bun) in
/-- Definitional expansion of `IndexedBundle.coGrothendieckEquiv`. -/
lemma coGrothendieckEquiv_def : coGrothendieckEquiv Bun =
    { functor := toCoGrothendieck Bun, inverse := fromCoGrothendieck Bun,
      unitIso := Iso.refl (𝟭 (IndexedBundle Bun)),
      counitIso := Iso.refl (fromCoGrothendieck Bun ⋙ toCoGrothendieck Bun),
      functor_unitIso_comp := fun X ↦ by
        simp only [Iso.refl_hom, NatTrans.id_app]
        exact (Category.comp_id _).trans ((toCoGrothendieck Bun).map_id X) } := rfl

/-- `toCoGrothendieck` commutes strictly with the base projections to `C`. -/
@[simp] lemma toCoGrothendieck_comp_forget :
    toCoGrothendieck Bun ⋙ Pseudofunctor.CoGrothendieck.forget Bun.toPseudofunctor' =
      forget Bun := rfl

/-- `fromCoGrothendieck` commutes strictly with the base projections to `C`. -/
@[simp] lemma fromCoGrothendieck_comp_forget :
    fromCoGrothendieck Bun ⋙ forget Bun =
      Pseudofunctor.CoGrothendieck.forget Bun.toPseudofunctor' := rfl

end IndexedBundle
end CategoryTheory
end BundleCategory

section SectionsAndProducts
namespace CategoryTheory
open Opposite
universe v₁ u₁ v₂ u₂ v₃ u₃
variable {C : Type u₁} [Category.{v₁} C]

namespace IndexedBundle

/-- Mixin typeclass expressing that $F : \mathcal{C} \to \int \mathsf{Bun}$ is a strict section of
$\pi_{\mathsf{Bun}} : \int \mathsf{Bun} \to \mathcal{C}$. -/
class IsSection {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (F : C ⥤ IndexedBundle Bun) : Prop where
  /-- Strict section identity $F \gg \pi_{\mathsf{Bun}} = \mathrm{id}_{\mathcal{C}}$. -/
  comp_forget : F ⋙ forget Bun = 𝟭 C

/-- A functor `F : C ⥤ IndexedBundle Bun` satisfies `IsSection F` if and only if
`F ⋙ forget Bun = 𝟭 C`. -/
@[grind =] lemma isSection_iff {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {F : C ⥤ IndexedBundle Bun} :
    IsSection F ↔ F ⋙ forget Bun = 𝟭 C := ⟨fun h ↦ h.comp_forget, fun h ↦ ⟨h⟩⟩

/-- Bundled dependent functorial section $S$ of `Bun`, assigning $S(c) \in \mathsf{Bun}(c)$ and
$S(f)_\sharp : S(c) \to f^* S(c')$ functorially. -/
@[ext (iff := false)] structure DepSection (Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}) where
  /-- Assigned fiber object $S(c) \in \mathsf{Bun}(c)$ over context $c$. -/
  obj : ∀ (c : C), Bun.obj (op c)
  /-- Assigned fiber morphism $S(f)_\sharp : S(c) \to f^* S(c')$ over $f : c \to c'$. -/
  map : ∀ {c c' : C} (f : c ⟶ c'), obj c ⟶ (Bun.map f.op).toFunctor.obj (obj c')
  /-- Preservation of identity morphisms up to canonical fiber reindexing along $\mathrm{id}_c$. -/
  map_id : ∀ (c : C), map (𝟙 c) = eqToHom (by simp) := by cat_disch
  /-- Preservation of composition up to contravariant reindexing functoriality. -/
  map_comp : ∀ {c₁ c₂ c₃ : C} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃),
    map (f ≫ g) = map f ≫ (Bun.map f.op).toFunctor.map (map g) ≫ eqToHom (by simp) := by cat_disch
attribute [simp, grind =] DepSection.map_id

/-- Strict section functor $\mathcal{C} \to \int \mathsf{Bun}$ induced by `S : DepSection Bun`. -/
@[simps] def DepSection.toFunctor {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (S : DepSection Bun) :
    C ⥤ IndexedBundle Bun where
  obj c := ⟨c, S.obj c⟩
  map f := ⟨f, S.map f⟩
  map_id c := hom_ext rfl (by simp [S.map_id c])
  map_comp f g := hom_ext rfl (by simp [S.map_comp f g])

/-- Definitional expansion of `DepSection.toFunctor`. -/
lemma DepSection.toFunctor_def {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (S : DepSection Bun) : S.toFunctor =
    { obj := fun c ↦ ⟨c, S.obj c⟩, map := fun f ↦ ⟨f, S.map f⟩,
      map_id := S.toFunctor.map_id, map_comp := S.toFunctor.map_comp } := rfl

/-- The functor induced by a dependent section `S : DepSection Bun` lies strictly over `𝟭 C`. -/
@[simp] lemma DepSection.toFunctor_comp_forget {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (S : DepSection Bun) :
    S.toFunctor ⋙ forget Bun = 𝟭 C := rfl

namespace DepSection

/-- Every bundled dependent section `S : DepSection Bun` induces a strict section `S.toFunctor`. -/
instance instIsSectionToFunctor {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (S : DepSection Bun) :
    IsSection S.toFunctor where comp_forget := rfl

end DepSection

private lemma ofFunctor_map_aux {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (F : C ⥤ IndexedBundle Bun)
    {c c' : C} (hc : c = (F.obj c).base) (hc' : c' = (F.obj c').base)
    [hF : IsSection F] (f : c ⟶ c') :
    (Bun.map (eqToHom hc).op).toFunctor.obj ((Bun.map (F.map f).base.op).toFunctor.obj
      (F.obj c').fiber) =
    (Bun.map f.op).toFunctor.obj ((Bun.map (eqToHom hc').op).toFunctor.obj (F.obj c').fiber) := by
  have hf : (F.map f).base = eqToHom hc.symm ≫ f ≫ eqToHom hc' := by
    simpa [forget] using Functor.congr_hom hF.comp_forget f
  have hFun : (Bun.map (F.map f).base.op).toFunctor ⋙ (Bun.map (eqToHom hc).op).toFunctor =
      (Bun.map (eqToHom hc').op).toFunctor ⋙ (Bun.map f.op).toFunctor := by
    rw [← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp,
      ← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp, hf]; simp
  exact congrArg (fun G ↦ G.obj (F.obj c').fiber) hFun

private lemma ofFunctor_map_comp_aux {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (F : C ⥤ IndexedBundle Bun)
    {c₁ c₂ c₃ : C} (hc₁ : c₁ = (F.obj c₁).base) (hc₂ : c₂ = (F.obj c₂).base)
    (hc₃ : c₃ = (F.obj c₃).base) [hF : IsSection F] (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃) :
    (Bun.map (eqToHom hc₁).op).toFunctor.map (F.map (f ≫ g)).fiber ≫
      eqToHom (ofFunctor_map_aux F hc₁ hc₃ (f ≫ g)) =
    ((Bun.map (eqToHom hc₁).op).toFunctor.map (F.map f).fiber ≫
      eqToHom (ofFunctor_map_aux F hc₁ hc₂ f)) ≫
      (Bun.map f.op).toFunctor.map ((Bun.map (eqToHom hc₂).op).toFunctor.map (F.map g).fiber ≫
        eqToHom (ofFunctor_map_aux F hc₂ hc₃ g)) ≫ eqToHom (by simp) := by
  have hf : (F.map f).base = eqToHom hc₁.symm ≫ f ≫ eqToHom hc₂ := by
    simpa [forget] using Functor.congr_hom hF.comp_forget f
  rw [hom_fiber_eq_of_eq (F.map_comp f g), comp_fiber]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  have hFunEq : (Bun.map (eqToHom hc₂).op).toFunctor ⋙ (Bun.map f.op).toFunctor =
      (Bun.map (F.map f).base.op).toFunctor ⋙ (Bun.map (eqToHom hc₁).op).toFunctor := by
    rw [← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp,
      ← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp, hf]; simp
  have hMapEq := Cat.map_of_functor_eq hFunEq (F.map g).fiber
  dsimp only [Functor.comp_map] at hMapEq; rw [hMapEq]; simp

/-- Bundled dependent `DepSection Bun` extracted from a strict section `F` (`[IsSection F]`). -/
@[simps] def DepSection.ofFunctor {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (F : C ⥤ IndexedBundle Bun)
    [hF : IsSection F] : DepSection Bun where
  obj c := (Bun.map (eqToHom ((congrArg (fun G ↦ G.obj c) hF.comp_forget).symm :
    c = (F.obj c).base)).op).toFunctor.obj (F.obj c).fiber
  map {c _} f := (Bun.map (eqToHom ((congrArg (fun G ↦ G.obj c) hF.comp_forget).symm :
    c = (F.obj c).base)).op).toFunctor.map (F.map f).fiber ≫
      eqToHom (by exact ofFunctor_map_aux F _ _ f)
  map_id c := by rw [hom_fiber_eq_of_eq (F.map_id c), id_fiber]; simp [eqToHom_map]
  map_comp f g := by exact ofFunctor_map_comp_aux F _ _ _ f g

/-- Definitional expansion of `DepSection.ofFunctor`. -/
lemma DepSection.ofFunctor_def {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (F : C ⥤ IndexedBundle Bun)
    [hF : IsSection F] : DepSection.ofFunctor F =
    { obj := fun c ↦ (Bun.map (eqToHom ((congrArg (fun G ↦ G.obj c) hF.comp_forget).symm :
        c = (F.obj c).base)).op).toFunctor.obj (F.obj c).fiber
      map := fun {c _} f ↦ (Bun.map (eqToHom ((congrArg (fun G ↦ G.obj c) hF.comp_forget).symm :
        c = (F.obj c).base)).op).toFunctor.map (F.map f).fiber ≫
        eqToHom (by exact ofFunctor_map_aux F _ _ f)
      map_id := (DepSection.ofFunctor F).map_id
      map_comp := (DepSection.ofFunctor F).map_comp } := rfl

end IndexedBundle

/-- Binary product functor $\times : \mathbf{Cat} \times \mathbf{Cat} \to \mathbf{Cat}$. -/
@[simps] def Cat.prodFunctor : Cat.{v₂, u₂} × Cat.{v₃, u₃} ⥤ Cat.{max v₂ v₃, max u₂ u₃} where
  obj X := Cat.of (X.1 × X.2)
  map f := (f.1.toFunctor.prod f.2.toFunctor).toCatHom
  map_id _ := by ext : 1; exact Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [Functor.prod])
  map_comp _ _ := by ext : 1; exact Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [Functor.prod])

/-- Definitional expansion of `Cat.prodFunctor`. -/
lemma Cat.prodFunctor_def : Cat.prodFunctor.{v₂, u₂, v₃, u₃} =
    { obj := fun X ↦ Cat.of (X.1 × X.2)
      map := fun f ↦ (f.1.toFunctor.prod f.2.toFunctor).toCatHom
      map_id := Cat.prodFunctor.{v₂, u₂, v₃, u₃}.map_id
      map_comp := Cat.prodFunctor.{v₂, u₂, v₃, u₃}.map_comp } := rfl

/-- Pointwise cartesian product $\mathsf{Bun}_1 \times \mathsf{Bun}_2 : \mathcal{C}^{\mathrm{op}}
\to \mathbf{Cat}$ of two contravariant indexed categories. -/
@[simps!] def indexedCatProd (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) :
    Cᵒᵖ ⥤ Cat.{max v₂ v₃, max u₂ u₃} := (Bun₁.prod' Bun₂) ⋙ Cat.prodFunctor

/-- Definitional expansion of `indexedCatProd`. -/
lemma indexedCatProd_def (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) :
    indexedCatProd Bun₁ Bun₂ = (Bun₁.prod' Bun₂) ⋙ Cat.prodFunctor := rfl

private lemma catOf_prod_eqToHom_fst (A : Cat.{v₂, u₂}) (B : Cat.{v₃, u₃})
    {x y : Cat.of (A × B)} (h : x = y) (h₁ : x.1 = y.1) :
    (@eqToHom (Cat.of (A × B)) _ x y h).1 = eqToHom h₁ := by subst h; rfl

private lemma catOf_prod_eqToHom_snd (A : Cat.{v₂, u₂}) (B : Cat.{v₃, u₃})
    {x y : Cat.of (A × B)} (h : x = y) (h₂ : x.2 = y.2) :
    (@eqToHom (Cat.of (A × B)) _ x y h).2 = eqToHom h₂ := by subst h; rfl

namespace IndexedBundle

/-- First projection functor $\int (\mathsf{Bun}_1 \times \mathsf{Bun}_2) \to \int \mathsf{Bun}_1$
commuting strictly over $\mathcal{C}$. -/
@[simps] def prodFst (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) :
    IndexedBundle (indexedCatProd Bun₁ Bun₂) ⥤ IndexedBundle Bun₁ where
  obj X := ⟨X.base, X.fiber.1⟩
  map f := ⟨f.base, f.fiber.1⟩
  map_id _ := hom_ext rfl (by
    simp only [id_fiber]
    exact (catOf_prod_eqToHom_fst _ _ _ (by simp)).trans (eqToHom_trans _ _).symm)
  map_comp f g := hom_ext rfl (by
    simp only [comp_fiber]
    exact (congrArg (f.fiber.1 ≫ (Bun₁.map f.base.op).toFunctor.map g.fiber.1 ≫ ·)
      (catOf_prod_eqToHom_fst _ _ _ (by simp))).trans (comp_comp_eqToHom _ _ _ _ _))

/-- Definitional expansion of `IndexedBundle.prodFst`. -/
lemma prodFst_def (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) : prodFst Bun₁ Bun₂ =
    { obj := fun X ↦ ⟨X.base, X.fiber.1⟩, map := fun f ↦ ⟨f.base, f.fiber.1⟩,
      map_id := (prodFst Bun₁ Bun₂).map_id, map_comp := (prodFst Bun₁ Bun₂).map_comp } := rfl

/-- Second projection functor $\int (\mathsf{Bun}_1 \times \mathsf{Bun}_2) \to \int \mathsf{Bun}_2$
commuting strictly over $\mathcal{C}$. -/
@[simps] def prodSnd (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) :
    IndexedBundle (indexedCatProd Bun₁ Bun₂) ⥤ IndexedBundle Bun₂ where
  obj X := ⟨X.base, X.fiber.2⟩
  map f := ⟨f.base, f.fiber.2⟩
  map_id _ := hom_ext rfl (by
    simp only [id_fiber]
    exact (catOf_prod_eqToHom_snd _ _ _ (by simp)).trans (eqToHom_trans _ _).symm)
  map_comp f g := hom_ext rfl (by
    simp only [comp_fiber]
    exact (congrArg (f.fiber.2 ≫ (Bun₂.map f.base.op).toFunctor.map g.fiber.2 ≫ ·)
      (catOf_prod_eqToHom_snd _ _ _ (by simp))).trans (comp_comp_eqToHom _ _ _ _ _))

/-- Definitional expansion of `IndexedBundle.prodSnd`. -/
lemma prodSnd_def (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) : prodSnd Bun₁ Bun₂ =
    { obj := fun X ↦ ⟨X.base, X.fiber.2⟩, map := fun f ↦ ⟨f.base, f.fiber.2⟩,
      map_id := (prodSnd Bun₁ Bun₂).map_id, map_comp := (prodSnd Bun₁ Bun₂).map_comp } := rfl

/-- `prodFst` commutes strictly with base projections to `C`. -/
@[simp] lemma prodFst_comp_forget (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) :
    prodFst Bun₁ Bun₂ ⋙ forget Bun₁ = forget (indexedCatProd Bun₁ Bun₂) := rfl

/-- `prodSnd` commutes strictly with base projections to `C`. -/
@[simp] lemma prodSnd_comp_forget (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) :
    prodSnd Bun₁ Bun₂ ⋙ forget Bun₂ = forget (indexedCatProd Bun₁ Bun₂) := rfl

private lemma prod_section_obj_eq {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    {c : C} {x y : (indexedCatProd Bun₁ Bun₂).obj (op c)} (f : x ⟶ y) (h : x = y)
    {h₁' : x.1 = y.1} {h₂' : x.2 = y.2} (h₁ : f.1 = eqToHom h₁') (h₂ : f.2 = eqToHom h₂') :
    f = eqToHom h :=
  CategoryTheory.Prod.hom_ext
    (h₁.trans (catOf_prod_eqToHom_fst (Bun₁.obj (op c)) (Bun₂.obj (op c)) h h₁').symm)
    (h₂.trans (catOf_prod_eqToHom_snd (Bun₁.obj (op c)) (Bun₂.obj (op c)) h h₂').symm)

private lemma prod_section_comp_eq {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    {c : C} {x y z w : (indexedCatProd Bun₁ Bun₂).obj (op c)}
    (fg : x ⟶ w) (u : x ⟶ y) (v : y ⟶ z) (h : z = w) {h₁' : z.1 = w.1} {h₂' : z.2 = w.2}
    (h₁ : fg.1 = u.1 ≫ v.1 ≫ eqToHom h₁') (h₂ : fg.2 = u.2 ≫ v.2 ≫ eqToHom h₂') :
    fg = u ≫ v ≫ eqToHom h :=
  CategoryTheory.Prod.hom_ext
    (h₁.trans (congrArg (u.1 ≫ v.1 ≫ ·)
      (catOf_prod_eqToHom_fst (Bun₁.obj (op c)) (Bun₂.obj (op c)) h h₁').symm))
    (h₂.trans (congrArg (u.2 ≫ v.2 ≫ ·)
      (catOf_prod_eqToHom_snd (Bun₁.obj (op c)) (Bun₂.obj (op c)) h h₂').symm))

/-- Pointwise pairing of two bundled dependent functorial sections `DepSection Bun₁` and
`DepSection Bun₂`. -/
@[simps] def DepSection.prod {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    (S₁ : DepSection Bun₁) (S₂ : DepSection Bun₂) : DepSection (indexedCatProd Bun₁ Bun₂) where
  obj c := (S₁.obj c, S₂.obj c)
  map f := (S₁.map f, S₂.map f)
  map_id c := by exact prod_section_obj_eq _ _ (S₁.map_id c) (S₂.map_id c)
  map_comp f g := by exact prod_section_comp_eq _ _ _ _ (S₁.map_comp f g) (S₂.map_comp f g)

/-- Definitional expansion of `DepSection.prod`. -/
lemma DepSection.prod_def {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    (S₁ : DepSection Bun₁) (S₂ : DepSection Bun₂) : S₁.prod S₂ =
    { obj := fun c ↦ (S₁.obj c, S₂.obj c), map := fun f ↦ (S₁.map f, S₂.map f),
      map_id := (S₁.prod S₂).map_id, map_comp := (S₁.prod S₂).map_comp } := rfl

/-- The paired dependent section projects strictly onto its first component along `prodFst`. -/
@[simp] lemma DepSection.prod_toFunctor_comp_prodFst
    {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    (S₁ : DepSection Bun₁) (S₂ : DepSection Bun₂) :
    (S₁.prod S₂).toFunctor ⋙ prodFst Bun₁ Bun₂ = S₁.toFunctor := rfl

/-- The paired dependent section projects strictly onto its second component along `prodSnd`. -/
@[simp] lemma DepSection.prod_toFunctor_comp_prodSnd
    {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    (S₁ : DepSection Bun₁) (S₂ : DepSection Bun₂) :
    (S₁.prod S₂).toFunctor ⋙ prodSnd Bun₁ Bun₂ = S₂.toFunctor := rfl

/-- Pointwise pairing of two strict section functors `F₁` and `F₂`. -/
@[simps!] def sectionProd {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    (F₁ : C ⥤ IndexedBundle Bun₁) (F₂ : C ⥤ IndexedBundle Bun₂) [IsSection F₁] [IsSection F₂] :
    C ⥤ IndexedBundle (indexedCatProd Bun₁ Bun₂) :=
  ((DepSection.ofFunctor F₁).prod (DepSection.ofFunctor F₂)).toFunctor

/-- Definitional expansion of `IndexedBundle.sectionProd`. -/
lemma sectionProd_def {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    (F₁ : C ⥤ IndexedBundle Bun₁) (F₂ : C ⥤ IndexedBundle Bun₂) [IsSection F₁] [IsSection F₂] :
    sectionProd F₁ F₂ = ((DepSection.ofFunctor F₁).prod (DepSection.ofFunctor F₂)).toFunctor := rfl

/-- The paired functor `sectionProd F₁ F₂` of two strict sections is again a strict section. -/
instance instIsSectionSectionProd {Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}}
    (F₁ : C ⥤ IndexedBundle Bun₁) (F₂ : C ⥤ IndexedBundle Bun₂) [IsSection F₁] [IsSection F₂] :
    IsSection (sectionProd F₁ F₂) where comp_forget := rfl

/-- Existence of an indexed category with nontrivial bundle category and nontrivial fibers admitting
a `DepSection`. -/
lemma exists_nontrivial_section :
    ∃ (Bun : (Discrete Bool)ᵒᵖ ⥤ Cat.{0, 0}) (_ : Nontrivial (IndexedBundle Bun))
      (_ : ∀ c, Nontrivial (Bun.obj c)), Nonempty (DepSection Bun) := by
  let Bun : (Discrete Bool)ᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Discrete Bool))
  refine ⟨Bun, ⟨⟨⟨true⟩, Discrete.mk true⟩, ⟨⟨false⟩, Discrete.mk true⟩, fun h ↦ by cases h⟩,
    fun _ ↦ ⟨Discrete.mk true, Discrete.mk false, fun h ↦ by cases h⟩,
    ⟨{ obj := fun _ ↦ Discrete.mk true
       map := fun _ ↦ 𝟙 (Discrete.mk true)
       map_id := fun _ ↦ by simp [Bun]
       map_comp := fun _ _ ↦ by simp [Bun] }⟩⟩

/-- Existence of an indexed category with nontrivial bundle category and nontrivial fibers admitting
`IsSection`. -/
lemma exists_nontrivial_isSection :
    ∃ (Bun : (Discrete Bool)ᵒᵖ ⥤ Cat.{0, 0}) (_ : Nontrivial (IndexedBundle Bun))
      (_ : ∀ c, Nontrivial (Bun.obj c)) (F : Discrete Bool ⥤ IndexedBundle Bun), IsSection F := by
  rcases exists_nontrivial_section with ⟨Bun, hNontriv, hFib, ⟨S⟩⟩
  exact ⟨Bun, hNontriv, hFib, S.toFunctor, inferInstance⟩

/-- Existence of an indexed category with nontrivial bundle category and nontrivial fibers together
with a functor failing `IsSection`. -/
lemma exists_nontrivial_not_isSection :
    ∃ (Bun : (Discrete Bool)ᵒᵖ ⥤ Cat.{0, 0}) (_ : Nontrivial (IndexedBundle Bun))
      (_ : ∀ c, Nontrivial (Bun.obj c)) (F : Discrete Bool ⥤ IndexedBundle Bun), ¬ IsSection F := by
  let Bun : (Discrete Bool)ᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Discrete Bool))
  refine ⟨Bun, ⟨⟨⟨true⟩, Discrete.mk true⟩, ⟨⟨false⟩, Discrete.mk true⟩, fun h ↦ by cases h⟩,
    fun _ ↦ ⟨Discrete.mk true, Discrete.mk false, fun h ↦ by cases h⟩,
    (Functor.const _).obj ⟨⟨true⟩, Discrete.mk true⟩, fun hF ↦ ?_⟩
  cases (congrArg (fun G ↦ G.obj ⟨false⟩) hF.comp_forget : (⟨true⟩ : Discrete Bool) = ⟨false⟩)

end IndexedBundle
end CategoryTheory
end SectionsAndProducts

section FactorizationAndPullbacks
namespace CategoryTheory.IndexedBundle
open Opposite Limits
universe v₁ u₁ v₂ u₂
variable {C : Type u₁} [Category.{v₁} C] {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}}

/-- A bundle morphism $g : X \to Y$ is vertical if its underlying base morphism equals the canonical
equality morphism along an equality of base contexts. -/
def IsVertical {X Y : IndexedBundle Bun} (g : X ⟶ Y) : Prop :=
  ∃ h : X.base = Y.base, g.base = eqToHom h

/-- Unfolded characterization of `IsVertical g`. -/
@[grind =] lemma isVertical_iff {X Y : IndexedBundle Bun} {g : X ⟶ Y} :
    IsVertical g ↔ ∃ h : X.base = Y.base, g.base = eqToHom h := Iff.rfl

/-- A bundle morphism $g : X \to Y$ is cartesian if its fiber component is an isomorphism. -/
def IsCartesianHom {X Y : IndexedBundle Bun} (g : X ⟶ Y) : Prop := IsIso g.fiber

/-- Characterization of `IsCartesianHom g` as `IsIso g.fiber`. -/
@[simp, grind =] lemma isCartesianHom_iff {X Y : IndexedBundle Bun} {g : X ⟶ Y} :
    IsCartesianHom g ↔ IsIso g.fiber := Iff.rfl

/-- Canonical vertical bundle morphism $\binom{u}{\mathrm{id}_c} : \binom{A}{c} \rightrightarrows
\binom{A'}{c}$ induced by $u : A \to A'$ in $\mathsf{Bun}(c)$. -/
@[simps] def verticalHom {c : C} {A A' : Bun.obj (op c)} (u : A ⟶ A') :
    (⟨c, A⟩ : IndexedBundle Bun) ⟶ ⟨c, A'⟩ where base := 𝟙 c; fiber := u ≫ eqToHom (by simp)

/-- Definitional expansion of `IndexedBundle.verticalHom`. -/
lemma verticalHom_def {c : C} {A A' : Bun.obj (op c)} (u : A ⟶ A') :
    verticalHom u = { base := 𝟙 c, fiber := u ≫ eqToHom (by simp) } := rfl

/-- Every canonical vertical bundle morphism `verticalHom u` satisfies `IsVertical`. -/
lemma isVertical_verticalHom {c : C} {A A' : Bun.obj (op c)} (u : A ⟶ A') :
    IsVertical (verticalHom u) := ⟨rfl, rfl⟩

private lemma id_comp_eqToHom_eq {D : Type u₂} [Category.{v₂} D] {a b : D} (h₁ h₂ : a = b) :
    𝟙 a ≫ eqToHom h₁ = eqToHom h₂ := by subst h₁; simp

private lemma reindex_id_comp_eqToHom {D : Type u₂} [Category.{v₂} D] {a₁ a₂ a₃ b₃ b₃' b₃'' : D}
    (u : a₁ ⟶ a₂) (v : a₂ ⟶ a₃) (F : D ⥤ D) (hF : F = 𝟭 D) (h₁ : a₂ = F.obj a₂)
    (h₂ : a₃ = b₃) (h₃ : F.obj b₃ = b₃') (h₄ : b₃' = b₃'') (h₅ : a₃ = b₃'') :
    (u ≫ v) ≫ eqToHom h₅ =
      ((u ≫ eqToHom h₁) ≫ F.map (v ≫ eqToHom h₂) ≫ eqToHom h₃) ≫ eqToHom h₄ := by
  subst hF h₂ h₃ h₄; simp

/-- `verticalHom` sends the identity morphism in `Bun.obj (op c)` to the bundle identity. -/
@[simp] lemma verticalHom_id {c : C} (A : Bun.obj (op c)) :
    verticalHom (𝟙 A) = 𝟙 (⟨c, A⟩ : IndexedBundle Bun) :=
  hom_ext rfl (by
    simp only [verticalHom_fiber, id_fiber]
    exact (id_comp_eqToHom_eq _ _).trans (eqToHom_trans _ _).symm)

/-- `verticalHom` preserves composition of morphisms in `Bun.obj (op c)`. -/
@[simp] lemma verticalHom_comp {c : C} {A₁ A₂ A₃ : Bun.obj (op c)} (u : A₁ ⟶ A₂) (v : A₂ ⟶ A₃) :
    verticalHom (u ≫ v) = verticalHom u ≫ verticalHom v :=
  hom_ext (by simp) (by
    simp only [verticalHom_fiber, comp_fiber]
    have hF : (Bun.map (𝟙 c).op).toFunctor = 𝟭 _ := by rw [op_id, Bun.map_id]; rfl
    exact reindex_id_comp_eqToHom u v _ hF _ _ _ _ _)

/-- Canonical cartesian lift $\binom{\mathrm{id}_{f^* A'}}{f} : \binom{f^* A'}{c}
\rightrightarrows \binom{A'}{c'}$ over $f : c \to c'$. -/
@[simps] def cartesianLift {c c' : C} (f : c ⟶ c') (A' : Bun.obj (op c')) :
    (⟨c, (Bun.map f.op).toFunctor.obj A'⟩ : IndexedBundle Bun) ⟶ ⟨c', A'⟩ where
  base := f; fiber := 𝟙 ((Bun.map f.op).toFunctor.obj A')

/-- Definitional expansion of `IndexedBundle.cartesianLift`. -/
lemma cartesianLift_def {c c' : C} (f : c ⟶ c') (A' : Bun.obj (op c')) :
    cartesianLift f A' = { base := f, fiber := 𝟙 ((Bun.map f.op).toFunctor.obj A') } := rfl

/-- Every canonical cartesian lift `cartesianLift f A'` satisfies `IsCartesianHom`. -/
lemma isCartesianHom_cartesianLift {c c' : C} (f : c ⟶ c') (A' : Bun.obj (op c')) :
    IsCartesianHom (cartesianLift f A') := IsIso.id ((Bun.map f.op).toFunctor.obj A')

private lemma factorize_fiber_aux {D : Type u₂} [Category.{v₂} D] {a b b' : D}
    (u : a ⟶ b) (F : D ⥤ D) (hF : F = 𝟭 D) (h₁ : b = F.obj b) (h₂ : F.obj b = b') (h₃ : b' = b) :
    u = ((u ≫ eqToHom h₁) ≫ F.map (𝟙 b) ≫ eqToHom h₂) ≫ eqToHom h₃ := by subst hF h₂; simp

/-- Canonical vertical/cartesian factorization of any bundle morphism
$\binom{g_\sharp}{g} = \binom{g_\sharp}{\mathrm{id}_c} \gg \binom{\mathrm{id}_{g^* A'}}{g}$. -/
theorem factorize_vertical_cartesian {X Y : IndexedBundle Bun} (g : X ⟶ Y) :
    g = verticalHom g.fiber ≫ cartesianLift g.base Y.fiber :=
  hom_ext (by simp) (by
    simp only [comp_fiber, verticalHom_fiber, cartesianLift_fiber]
    have hF : (Bun.map (𝟙 X.base).op).toFunctor = 𝟭 _ := by rw [op_id, Bun.map_id]; rfl
    exact factorize_fiber_aux g.fiber _ hF _ _ _)

private lemma base_eq_of_isHomLift {X Y : IndexedBundle Bun} (f : X.base ⟶ Y.base)
    (g : X ⟶ Y) [(forget Bun).IsHomLift f g] : g.base = f := by
  have h₁ : X.base = X.base := IsHomLift.domain_eq (forget Bun) f g
  have h₂ : Y.base = Y.base := IsHomLift.codomain_eq (forget Bun) f g
  have hf : g.base = eqToHom h₁ ≫ f ≫ eqToHom h₂.symm := IsHomLift.fac' (forget Bun) f g
  simpa using hf

/-- A bundle morphism `g : X ⟶ Y` satisfies `IsVertical g` if and only if it lifts `𝟙 X.base`
along `forget Bun`. -/
theorem isVertical_iff_isHomLift {X Y : IndexedBundle Bun} (g : X ⟶ Y) :
    IsVertical g ↔ (forget Bun).IsHomLift (𝟙 X.base) g := by
  constructor
  · rintro ⟨h, hg⟩
    exact IsHomLift.of_fac' (forget Bun) (𝟙 X.base) g rfl h.symm (by
      change g.base = eqToHom (rfl : X.base = X.base) ≫ 𝟙 X.base ≫ eqToHom (h : X.base = Y.base)
      rw [hg]; simp)
  · intro _
    have hcod : Y.base = X.base := IsHomLift.codomain_eq (forget Bun) (𝟙 X.base) g
    have hdom : X.base = X.base := IsHomLift.domain_eq (forget Bun) (𝟙 X.base) g
    have hf : g.base = eqToHom hdom ≫ 𝟙 X.base ≫ eqToHom hcod.symm :=
      IsHomLift.fac' (forget Bun) (𝟙 X.base) g
    exact ⟨hcod.symm, by simpa using hf⟩

private lemma map_comp_eqToHom_aux {D E : Type u₂} [Category.{v₂} D] [Category.{v₂} E]
    (F : D ⥤ E) {a b b' : D} (u : a ⟶ b) (h : b = b') (h' : F.obj b = F.obj b') :
    F.map (u ≫ eqToHom h) = F.map u ≫ eqToHom h' := by subst h; simp

private lemma map_verticalHom_fiber {c d : C} (k : d ⟶ c) {A A' : Bun.obj (op c)} (u : A ⟶ A') :
    (Bun.map k.op).toFunctor.map (verticalHom u).fiber =
      (Bun.map k.op).toFunctor.map u ≫ eqToHom (by simp) :=
  map_comp_eqToHom_aux (Bun.map k.op).toFunctor u _ _

private lemma comp_cartesianLift_fiber {c c' : C} (f : c ⟶ c') (A' : Bun.obj (op c'))
    {P : IndexedBundle Bun} (g : P ⟶ ⟨c, (Bun.map f.op).toFunctor.obj A'⟩) :
    (g ≫ cartesianLift f A').fiber = g.fiber ≫ eqToHom (by
      rw [← Functor.comp_obj, ← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp]; rfl) := by
  change g.fiber ≫ (Bun.map g.base.op).toFunctor.map (𝟙 ((Bun.map f.op).toFunctor.obj A')) ≫
    eqToHom _ = _; rw [Functor.map_id, Category.id_comp]

private lemma isStronglyCartesian_of_isCartesianHom {X Y : IndexedBundle Bun} {g : X ⟶ Y}
    (hg : IsCartesianHom g) : (forget Bun).IsStronglyCartesian g.base g where
  toIsHomLift := IsHomLift.map (forget Bun) g
  universal_property' {Z} k φ' hφ' := by
    let k₀ : Z.base ⟶ X.base := k
    have : (forget Bun).IsHomLift (k₀ ≫ g.base) φ' := hφ'
    have : IsIso g.fiber := hg
    have hk : k₀ ≫ g.base = φ'.base := (base_eq_of_isHomLift (k₀ ≫ g.base) φ').symm
    have hObj : (Bun.map φ'.base.op).toFunctor.obj Y.fiber =
        (Bun.map k₀.op).toFunctor.obj ((Bun.map g.base.op).toFunctor.obj Y.fiber) := by
      rw [← hk, op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]
    let χ : Z ⟶ X :=
      { base := k₀, fiber := φ'.fiber ≫ eqToHom hObj ≫ (Bun.map k₀.op).toFunctor.map (inv g.fiber) }
    refine ⟨χ, ⟨IsHomLift.map (forget Bun) χ, hom_ext hk ?_⟩, ?_⟩
    · change (φ'.fiber ≫ eqToHom hObj ≫ (Bun.map k₀.op).toFunctor.map (inv g.fiber)) ≫
        (Bun.map k₀.op).toFunctor.map g.fiber ≫ eqToHom _ = φ'.fiber ≫ eqToHom _
      simp only [Category.assoc, ← Functor.map_comp_assoc, IsIso.inv_hom_id, Functor.map_id,
        Category.id_comp, eqToHom_trans]
    · rintro χ' ⟨hχ'₁, hχ'₂⟩
      have : (forget Bun).IsHomLift k₀ χ' := hχ'₁
      have hχ'b : k₀ = χ'.base := (base_eq_of_isHomLift k₀ χ').symm
      rcases χ' with ⟨χ'b, χ'f⟩; change k₀ = χ'b at hχ'b; subst hχ'b
      refine hom_ext rfl ?_
      have hfib := hom_fiber_eq_of_eq hχ'₂
      change χ'f ≫ (Bun.map k₀.op).toFunctor.map g.fiber ≫ eqToHom _ = φ'.fiber ≫ eqToHom _ at hfib
      have hTarget : (Bun.map (k₀ ≫ g.base).op).toFunctor.obj Y.fiber =
          (Bun.map k₀.op).toFunctor.obj ((Bun.map g.base.op).toFunctor.obj Y.fiber) := by
        rw [op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]
      have hfib' : χ'f ≫ (Bun.map k₀.op).toFunctor.map g.fiber = φ'.fiber ≫ eqToHom hObj := by
        simpa [Category.assoc] using
          (cancel_mono (eqToHom hTarget.symm)).mp (by simpa [Category.assoc] using hfib)
      have hInv := congrArg (fun m ↦ m ≫ (Bun.map k₀.op).toFunctor.map (inv g.fiber)) hfib'
      change χ'f = (φ'.fiber ≫ eqToHom hObj ≫ (Bun.map k₀.op).toFunctor.map (inv g.fiber)) ≫
        eqToHom _
      simpa [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id] using hInv

private lemma left_inv_aux {D : Type u₂} [Category.{v₂} D] {a b a' a'' a''' : D}
    (gf : a ⟶ b) (χf : b ⟶ a') (F : D ⥤ D) (hF : F = 𝟭 D)
    (h₁ : b = F.obj b) (h₂ : F.obj a' = a'') (h₃ : a = a''') (h₄ : a''' = a'')
    (hfib : (gf ≫ eqToHom h₁) ≫ F.map χf ≫ eqToHom h₂ = eqToHom h₃ ≫ eqToHom h₄)
    (h₅ : a' = a) : gf ≫ χf ≫ eqToHom h₅ = 𝟙 a := by subst hF h₂ h₃ h₅; simpa using hfib

private lemma right_inv_aux {D : Type u₂} [Category.{v₂} D] {a b b' : D}
    (F : D ⥤ D) (hF : F = 𝟭 D) (χf : b ⟶ F.obj a) (gf : a ⟶ b) (h₁ : F.obj b = b') (h₂ : b = b')
    (hfib : χf ≫ F.map gf ≫ eqToHom h₁ = 𝟙 b ≫ eqToHom h₂) (h₃ : F.obj a = a) :
    (χf ≫ eqToHom h₃) ≫ gf = 𝟙 b := by
  subst hF h₁; simpa using (cancel_mono (eqToHom h₂.symm)).mp (by simpa [Category.assoc] using hfib)

private lemma isCartesianHom_of_isCartesian {X Y : IndexedBundle Bun} {g : X ⟶ Y}
    (hg : (forget Bun).IsCartesian g.base g) : IsCartesianHom g := by
  rcases X with ⟨c, A⟩; rcases Y with ⟨c', A'⟩; rcases g with ⟨f, gf⟩
  let gm : (⟨c, A⟩ : IndexedBundle Bun) ⟶ ⟨c', A'⟩ := ⟨f, gf⟩
  have : (forget Bun).IsCartesian f gm := hg
  let φ' : (⟨c, (Bun.map f.op).toFunctor.obj A'⟩ : IndexedBundle Bun) ⟶ ⟨c', A'⟩ :=
    cartesianLift f A'
  have : (forget Bun).IsHomLift f φ' := IsHomLift.map (forget Bun) φ'
  let χ := Functor.IsCartesian.map (forget Bun) f gm φ'
  have hχb : χ.base = 𝟙 c := base_eq_of_isHomLift (𝟙 c) χ
  have : (forget Bun).IsHomLift (𝟙 c) (verticalHom gf) :=
    IsHomLift.map (forget Bun) (verticalHom gf)
  have : (forget Bun).IsHomLift (𝟙 c) (verticalHom gf ≫ χ) :=
    IsHomLift.comp_of_lift_id (forget Bun) c (verticalHom gf) χ
  have : (forget Bun).IsHomLift (𝟙 c) (𝟙 (⟨c, A⟩ : IndexedBundle Bun)) :=
    IsHomLift.map (forget Bun) (𝟙 (⟨c, A⟩ : IndexedBundle Bun))
  have hEqHom : verticalHom gf ≫ χ = 𝟙 (⟨c, A⟩ : IndexedBundle Bun) :=
    Functor.IsCartesian.ext (forget Bun) f gm (verticalHom gf ≫ χ) (𝟙 _) (by
      rw [Category.assoc, Functor.IsCartesian.fac, Category.id_comp]
      exact (factorize_vertical_cartesian gm).symm)
  have hfac : χ ≫ gm = φ' := Functor.IsCartesian.fac (forget Bun) f gm φ'
  rcases χ with ⟨χb, χf⟩; change χb = 𝟙 c at hχb; subst hχb
  change IsIso gf; refine ⟨⟨χf ≫ eqToHom (by simp), ?_, ?_⟩⟩
  · have hfib := hom_fiber_eq_of_eq hEqHom
    simp only [comp_fiber, verticalHom_fiber, id_fiber] at hfib
    have hF : (Bun.map (𝟙 c).op).toFunctor = 𝟭 _ := by rw [op_id, Bun.map_id]; rfl
    exact left_inv_aux gf χf _ hF _ _ _ _ hfib _
  · have hfib := hom_fiber_eq_of_eq hfac
    simp only [comp_fiber, cartesianLift_fiber, gm, φ'] at hfib
    have hF : (Bun.map (𝟙 c).op).toFunctor = 𝟭 _ := by rw [op_id, Bun.map_id]; rfl
    exact right_inv_aux _ hF χf gf _ _ hfib _

/-- A bundle morphism `g : X ⟶ Y` satisfies `IsCartesianHom g` if and only if it is fiberwise
cartesian (`Functor.IsCartesian`) over `g.base` along `forget Bun`. -/
theorem isCartesianHom_iff_isCartesian {X Y : IndexedBundle Bun} (g : X ⟶ Y) :
    IsCartesianHom g ↔ (forget Bun).IsCartesian g.base g :=
  ⟨fun hg ↦
    have : (forget Bun).IsStronglyCartesian g.base g := isStronglyCartesian_of_isCartesianHom hg
    inferInstance, isCartesianHom_of_isCartesian⟩

/-- A bundle morphism `g : X ⟶ Y` satisfies `IsCartesianHom g` if and only if it is strongly
cartesian (`Functor.IsStronglyCartesian`) over `g.base` along `forget Bun`. -/
theorem isCartesianHom_iff_isStronglyCartesian {X Y : IndexedBundle Bun} (g : X ⟶ Y) :
    IsCartesianHom g ↔ (forget Bun).IsStronglyCartesian g.base g :=
  ⟨isStronglyCartesian_of_isCartesianHom, fun _ ↦ isCartesianHom_of_isCartesian inferInstance⟩

/-- The forgetful projection `forget Bun : IndexedBundle Bun ⥤ C` is a Grothendieck fibration. -/
instance instIsFiberedForget : (forget Bun).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun Y c f ↦
    ⟨⟨c, (Bun.map f.op).toFunctor.obj Y.fiber⟩, cartesianLift f Y.fiber,
      (isCartesianHom_iff_isStronglyCartesian (cartesianLift f Y.fiber)).mp
        (isCartesianHom_cartesianLift f Y.fiber)⟩

private lemma comp_map_of_functor_eq {A B D : Cat.{v₂, u₂}} {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ D}
    (h : F ⋙ G = H) {x y : A} (u : x ⟶ y) : G.map (F.map u) =
      eqToHom (by rw [← Functor.comp_obj, h]) ≫ H.map u ≫ eqToHom (by rw [← h, Functor.comp_obj]) :=
  Cat.map_of_functor_eq h u

private lemma lift_vertical_cartesian_fst {c c' : C} (f : c ⟶ c') {A₁' A₂' : Bun.obj (op c')}
    (u : A₁' ⟶ A₂') {P : IndexedBundle Bun} {fb₁ : P.base ⟶ c}
    (ff₁ : P.fiber ⟶ (Bun.map fb₁.op).toFunctor.obj ((Bun.map f.op).toFunctor.obj A₂'))
    {fb₂ : P.base ⟶ c'} (ff₂ : P.fiber ⟶ (Bun.map fb₂.op).toFunctor.obj A₁') (hs : fb₁ ≫ f = fb₂)
    (hcond : (⟨fb₁, ff₁⟩ : P ⟶ ⟨c, (Bun.map f.op).toFunctor.obj A₂'⟩) ≫ cartesianLift f A₂' =
      (⟨fb₂, ff₂⟩ : P ⟶ ⟨c', A₁'⟩) ≫ verticalHom u) :
    ((⟨fb₁, ff₂ ≫ eqToHom (by
        rw [← hs, op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj])⟩ :
        P ⟶ ⟨c, (Bun.map f.op).toFunctor.obj A₁'⟩) ≫
      verticalHom ((Bun.map f.op).toFunctor.map u)) = ⟨fb₁, ff₁⟩ := by
  subst hs; have hfib := hom_fiber_eq_of_eq hcond; rw [comp_cartesianLift_fiber] at hfib
  simp only [comp_fiber, map_verticalHom_fiber, Category.assoc] at hfib
  refine hom_ext (by simp) ?_; simp only [comp_fiber, map_verticalHom_fiber, Category.assoc]
  rw [comp_map_of_functor_eq (by rw [op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor] :
    (Bun.map f.op).toFunctor ⋙ (Bun.map fb₁.op).toFunctor = (Bun.map (fb₁ ≫ f).op).toFunctor) u]
  have hTarget : (Bun.map (fb₁ ≫ (cartesianLift f A₂').base).op).toFunctor.obj A₂' =
      (Bun.map fb₁.op).toFunctor.obj ((Bun.map f.op).toFunctor.obj A₂') := by
    rw [cartesianLift_base, op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]
  have hfib' : ff₁ = ff₂ ≫ (Bun.map (fb₁ ≫ f).op).toFunctor.map u ≫
      eqToHom (by rw [op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) :=
    (cancel_mono (eqToHom hTarget.symm)).mp (by simpa [Category.assoc] using hfib)
  rw [hfib']; simp

private lemma lift_vertical_cartesian_snd {c c' : C} (f : c ⟶ c') {A₁' : Bun.obj (op c')}
    {P : IndexedBundle Bun} {fb₁ : P.base ⟶ c} {fb₂ : P.base ⟶ c'}
    (ff₂ : P.fiber ⟶ (Bun.map fb₂.op).toFunctor.obj A₁') (hs : fb₁ ≫ f = fb₂) :
    ((⟨fb₁, ff₂ ≫ eqToHom (by
        rw [← hs, op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj])⟩ :
        P ⟶ ⟨c, (Bun.map f.op).toFunctor.obj A₁'⟩) ≫ cartesianLift f A₁') = ⟨fb₂, ff₂⟩ := by
  subst hs; refine hom_ext (by simp) ?_; rw [comp_cartesianLift_fiber]; simp

private lemma vert_cart_comm_aux {D D' : Type u₂} [Category.{v₂} D] [Category.{v₂} D']
    {a₁ a₂ b₂ : D'} (u : a₁ ⟶ a₂) (G : D' ⥤ D) (F : D ⥤ D) (hF : F = 𝟭 D)
    {b b' : D} (h₁ : G.obj a₂ = F.obj (G.obj a₂)) (h₂ : F.obj (G.obj a₂) = b)
    (h₃ : a₂ = b₂) (h₄ : G.obj b₂ = b') (h₅ : b' = b) :
    (G.map u ≫ eqToHom h₁) ≫ F.map (𝟙 (G.obj a₂)) ≫ eqToHom h₂ =
      (𝟙 (G.obj a₁) ≫ G.map (u ≫ eqToHom h₃) ≫ eqToHom h₄) ≫ eqToHom h₅ := by
  subst hF h₂ h₃ h₄; simp

/-- Pullback of a vertical morphism $\binom{u}{\mathrm{id}_{c'}}$ along a cartesian lift
$\binom{\mathrm{id}_{f^* A'_2}}{f}$ in $\int \mathsf{Bun}$. -/
theorem isPullback_vertical_cartesian {c c' : C} (f : c ⟶ c')
    {A₁' A₂' : Bun.obj (op c')} (u : A₁' ⟶ A₂') :
    IsPullback (verticalHom ((Bun.map f.op).toFunctor.map u)) (cartesianLift f A₁')
      (cartesianLift f A₂') (verticalHom u) := by
  have hw : CommSq (verticalHom ((Bun.map f.op).toFunctor.map u)) (cartesianLift f A₁')
      (cartesianLift f A₂') (verticalHom u) := ⟨hom_ext (by simp) (by
    simp only [comp_fiber, verticalHom_fiber, cartesianLift_fiber]
    have hF : (Bun.map (𝟙 c).op).toFunctor = 𝟭 _ := by rw [op_id, Bun.map_id]; rfl
    exact vert_cart_comm_aux u (Bun.map f.op).toFunctor _ hF _ _ _ _ _)⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.IsLimit.mk hw.w
    (fun s ↦
      have hs : s.fst.base ≫ f = s.snd.base := by simpa using congrArg Hom.base s.condition
      { base := s.fst.base, fiber := s.snd.fiber ≫ eqToHom (by
          rw [← hs, op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) })
    (fun s ↦ lift_vertical_cartesian_fst f u s.fst.fiber s.snd.fiber
      (by simpa using congrArg Hom.base s.condition) s.condition)
    (fun s ↦ lift_vertical_cartesian_snd f s.snd.fiber
      (by simpa using congrArg Hom.base s.condition))
    (fun s m hm₁ hm₂ ↦ by
      have hmb : m.base = s.fst.base := by simpa using congrArg Hom.base hm₁
      refine hom_ext hmb ?_; rcases m with ⟨mb, mf⟩; change mb = s.fst.base at hmb; subst hmb
      have hmf := hom_fiber_eq_of_eq hm₂; rw [comp_cartesianLift_fiber] at hmf
      have hTarget : (Bun.map (s.fst.base ≫ (cartesianLift f A₁').base).op).toFunctor.obj A₁' =
          (Bun.map s.fst.base.op).toFunctor.obj ((Bun.map f.op).toFunctor.obj A₁') := by
        rw [cartesianLift_base, op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]
      have hmf' : mf = s.snd.fiber ≫ eqToHom (by
          have hs : s.fst.base ≫ f = s.snd.base := congrArg Hom.base hm₂
          rw [← hs, op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) :=
        (cancel_mono (eqToHom hTarget.symm)).mp (by simpa [Category.assoc] using hmf)
      simpa using hmf'))

private lemma vertical_cospan_cond {c : C} {A₁ A₂ A₃ : Bun.obj (op c)} {u : A₁ ⟶ A₃}
    {v : A₂ ⟶ A₃} {P : IndexedBundle Bun} {fb₁ fb₂ : P.base ⟶ c}
    (ff₁ : P.fiber ⟶ (Bun.map fb₁.op).toFunctor.obj A₁)
    (ff₂ : P.fiber ⟶ (Bun.map fb₂.op).toFunctor.obj A₂) (hs : fb₁ = fb₂)
    (hcond : (⟨fb₁, ff₁⟩ : P ⟶ ⟨c, A₁⟩) ≫ verticalHom u =
      (⟨fb₂, ff₂⟩ : P ⟶ ⟨c, A₂⟩) ≫ verticalHom v) :
    ff₁ ≫ (Bun.map fb₁.op).toFunctor.map u =
      (ff₂ ≫ eqToHom (by rw [hs])) ≫ (Bun.map fb₁.op).toFunctor.map v := by
  subst hs; have hfib := hom_fiber_eq_of_eq hcond
  simp only [comp_fiber, map_verticalHom_fiber, Category.assoc] at hfib
  have hTarget : (Bun.map (fb₁ ≫ (verticalHom u).base).op).toFunctor.obj A₃ =
      (Bun.map fb₁.op).toFunctor.obj A₃ := by simp
  exact (cancel_mono (eqToHom hTarget.symm)).mp (by simpa [Category.assoc] using hfib)

/-- Pullback of two vertical morphisms over the same context $c$ in $\int \mathsf{Bun}$ is computed
fiberwise in $\mathsf{Bun}(c)$ whenever reindexing functors preserve that pullback. -/
theorem isPullback_vertical_vertical {c : C} {P A₁ A₂ A₃ : Bun.obj (op c)}
    {fst : P ⟶ A₁} {snd : P ⟶ A₂} {u : A₁ ⟶ A₃} {v : A₂ ⟶ A₃} (hP : IsPullback fst snd u v)
    (hPres : ∀ {d : C} (k : d ⟶ c), PreservesLimit (cospan u v) (Bun.map k.op).toFunctor) :
    IsPullback (verticalHom fst) (verticalHom snd) (verticalHom u) (verticalHom v) := by
  have hw : CommSq (verticalHom fst) (verticalHom snd) (verticalHom u) (verticalHom v) :=
    ⟨by rw [← verticalHom_comp, ← verticalHom_comp, hP.w]⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.IsLimit.mk hw.w
    (fun s ↦
      have hs : s.fst.base = s.snd.base := by simpa using congrArg Hom.base s.condition
      have : PreservesLimit (cospan u v) (Bun.map s.fst.base.op).toFunctor := hPres s.fst.base
      { base := s.fst.base
        fiber := (hP.map (Bun.map s.fst.base.op).toFunctor).lift s.fst.fiber
          (s.snd.fiber ≫ eqToHom (by rw [hs]))
          (vertical_cospan_cond s.fst.fiber s.snd.fiber hs s.condition) })
    (fun s ↦ hom_ext (by simp) (by simp only [comp_fiber, map_verticalHom_fiber]; simp))
    (fun s ↦ by
      have hs : s.fst.base = s.snd.base := by simpa using congrArg Hom.base s.condition
      exact hom_ext (by simp [hs]) (by simp only [comp_fiber, map_verticalHom_fiber]; simp))
    (fun s m hm₁ hm₂ ↦ by
      have hmb : m.base = s.fst.base := by simpa using congrArg Hom.base hm₁
      refine hom_ext hmb ?_
      have : PreservesLimit (cospan u v) (Bun.map s.fst.base.op).toFunctor := hPres s.fst.base
      let hP' := hP.map (Bun.map s.fst.base.op).toFunctor
      have hTargetM : (Bun.map m.base.op).toFunctor.obj P =
          (Bun.map s.fst.base.op).toFunctor.obj P := by rw [hmb]
      refine (cancel_mono (eqToHom hTargetM)).mp ?_
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      refine hP'.hom_ext ?_ ?_
      · rcases m with ⟨mb, mf⟩; change mb = s.fst.base at hmb; subst hmb
        have hf₁ := hom_fiber_eq_of_eq hm₁
        simp only [comp_fiber, map_verticalHom_fiber, Category.assoc, IsPullback.lift_fst] at hf₁ ⊢
        have hT₁ : (Bun.map (s.fst.base ≫ (verticalHom fst).base).op).toFunctor.obj A₁ =
            (Bun.map s.fst.base.op).toFunctor.obj A₁ := by simp
        simpa using (cancel_mono (eqToHom hT₁.symm)).mp (by simpa [Category.assoc] using hf₁)
      · rcases m with ⟨mb, mf⟩; change mb = s.fst.base at hmb; subst hmb
        have hf₂ := hom_fiber_eq_of_eq hm₂
        simp only [comp_fiber, map_verticalHom_fiber, Category.assoc, IsPullback.lift_snd] at hf₂ ⊢
        have hT₂ : (Bun.map (s.fst.base ≫ (verticalHom snd).base).op).toFunctor.obj A₂ =
            (Bun.map s.fst.base.op).toFunctor.obj A₂ := by simp
        simpa using (cancel_mono (eqToHom hT₂.symm)).mp (by simpa [Category.assoc] using hf₂)))

/-- Pullback of two cartesian lifts $\binom{\mathrm{id}_{f^* A}}{f}$ and
$\binom{\mathrm{id}_{g^* A}}{g}$ over a pullback square in $\mathcal{C}$ when reindexings of $A$
are terminal. -/
theorem isPullback_cartesian_cartesian {p c₁ c₂ c : C}
    {fst : p ⟶ c₁} {snd : p ⟶ c₂} {f : c₁ ⟶ c} {g : c₂ ⟶ c} (hbase : IsPullback fst snd f g)
    {A : Bun.obj (op c)}
    (hTerm : ∀ {d : C} (k : d ⟶ c), IsTerminal ((Bun.map k.op).toFunctor.obj A)) :
    IsPullback
      (verticalHom (eqToHom (by
        rw [← Functor.comp_obj, ← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp, ← hbase.w,
          op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj])) ≫
        cartesianLift fst ((Bun.map f.op).toFunctor.obj A))
      (cartesianLift snd ((Bun.map g.op).toFunctor.obj A))
      (cartesianLift f A) (cartesianLift g A) := by
  let top : (⟨p, (Bun.map snd.op).toFunctor.obj ((Bun.map g.op).toFunctor.obj A)⟩ :
      IndexedBundle Bun) ⟶ ⟨c₁, (Bun.map f.op).toFunctor.obj A⟩ :=
    verticalHom (eqToHom (by
      rw [← Functor.comp_obj, ← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp, ← hbase.w,
        op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj])) ≫
      cartesianLift fst ((Bun.map f.op).toFunctor.obj A)
  have hTermObj : ∀ {d : C} (k : d ⟶ c) (X : Bun.obj (op d))
      (u v : X ⟶ (Bun.map k.op).toFunctor.obj A), u = v := fun k _ u v ↦ (hTerm k).hom_ext u v
  have hcomm : CommSq top (cartesianLift snd ((Bun.map g.op).toFunctor.obj A))
      (cartesianLift f A) (cartesianLift g A) :=
    ⟨hom_ext (by simp [top, hbase.w]) (hTermObj _ _ _ _)⟩
  have hReindex : ∀ {d : C} (m : d ⟶ p), (Bun.map m.op).toFunctor.obj
      ((Bun.map snd.op).toFunctor.obj ((Bun.map g.op).toFunctor.obj A)) =
      (Bun.map (m ≫ snd ≫ g).op).toFunctor.obj A := fun _ ↦ by
    rw [← Functor.comp_obj, ← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp,
      ← Functor.comp_obj, ← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp, Category.assoc]
  have hsBase : ∀ s : PullbackCone (cartesianLift f A) (cartesianLift g A),
      s.fst.base ≫ f = s.snd.base ≫ g := fun s ↦ by simpa [top] using congrArg Hom.base s.condition
  have hLeg : ∀ {d x : C} (m n : d ⟶ x) (hm : m = n) (k : x ⟶ c),
      (Bun.map m.op).toFunctor.obj ((Bun.map k.op).toFunctor.obj A) =
      (Bun.map (n ≫ k).op).toFunctor.obj A := fun m n hm k ↦ by
    rw [hm, ← Functor.comp_obj, ← Cat.Hom.comp_toFunctor, ← Bun.map_comp, ← op_comp]
  refine IsPullback.of_isLimit' hcomm (PullbackCone.IsLimit.mk hcomm.w
    (fun s ↦
      { base := hbase.lift s.fst.base s.snd.base (hsBase s)
        fiber := (hTerm (hbase.lift s.fst.base s.snd.base (hsBase s) ≫ snd ≫ g)).from _ ≫
          eqToHom (hReindex _).symm })
    (fun s ↦
      have hb : hbase.lift s.fst.base s.snd.base (hsBase s) ≫ top.base = s.fst.base := by simp [top]
      hom_ext hb ((cancel_mono (eqToHom (hLeg _ _ hb f))).mp (hTermObj (s.fst.base ≫ f) _ _ _)))
    (fun s ↦
      have hb : hbase.lift s.fst.base s.snd.base (hsBase s) ≫ snd = s.snd.base := by simp
      hom_ext hb ((cancel_mono (eqToHom (hLeg _ _ hb g))).mp (hTermObj (s.snd.base ≫ g) _ _ _)))
    (fun s m hm₁ hm₂ ↦ hom_ext
      (hbase.hom_ext (by simpa [top] using congrArg Hom.base hm₁)
        (by simpa using congrArg Hom.base hm₂))
      ((cancel_mono (eqToHom (hReindex m.base))).mp (hTermObj (m.base ≫ snd ≫ g) _ _ _))))

/-- Existence of an indexed category with nontrivial bundle category containing a vertical morphism
that is not cartesian. -/
lemma exists_nontrivial_isVertical_not_isCartesianHom :
    ∃ (Bun : WalkingParallelPairᵒᵖ ⥤ Cat.{0, 1}) (_ : Nontrivial (IndexedBundle Bun))
      (X Y : IndexedBundle Bun) (g : X ⟶ Y) (_ : IsVertical g), ¬ IsCartesianHom g := by
  let Bun : WalkingParallelPairᵒᵖ ⥤ Cat.{0, 1} := (Functor.const _).obj (Cat.of (Type 0))
  refine ⟨Bun, ⟨⟨.zero, Bool⟩, ⟨.one, Bool⟩, fun h ↦ by cases h⟩, ⟨.zero, Bool⟩, ⟨.zero, Bool⟩,
    verticalHom (Bun := Bun) (c := .zero) (TypeCat.ofHom (fun _ : Bool ↦ true)),
    isVertical_verticalHom _, fun hIso ↦ ?_⟩
  rw [isCartesianHom_iff, verticalHom_fiber] at hIso
  have hBij := (isIso_iff_bijective (TypeCat.ofHom (fun _ : Bool ↦ true) ≫ eqToHom _)).mp hIso
  cases (hBij.1 rfl : (true : Bool) = false)

/-- Existence of an indexed category with nontrivial bundle category containing a cartesian morphism
that is not vertical. -/
lemma exists_nontrivial_isCartesianHom_not_isVertical :
    ∃ (Bun : WalkingParallelPairᵒᵖ ⥤ Cat.{0, 1}) (_ : Nontrivial (IndexedBundle Bun))
      (X Y : IndexedBundle Bun) (g : X ⟶ Y) (_ : IsCartesianHom g), ¬ IsVertical g := by
  let Bun : WalkingParallelPairᵒᵖ ⥤ Cat.{0, 1} := (Functor.const _).obj (Cat.of (Type 0))
  refine ⟨Bun, ⟨⟨.zero, Bool⟩, ⟨.one, Bool⟩, fun h ↦ by cases h⟩, ⟨.zero, Bool⟩, ⟨.one, Bool⟩,
    cartesianLift (Bun := Bun) WalkingParallelPairHom.left Bool,
    isCartesianHom_cartesianLift _ _, ?_⟩
  rintro ⟨hEq, _⟩; cases hEq

end CategoryTheory.IndexedBundle
end FactorizationAndPullbacks
