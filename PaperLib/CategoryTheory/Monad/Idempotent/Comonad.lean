module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# Idempotent Comonads and Cofixed-Subcategory Equivalence

This module develops `PaperLib`'s dual categorical doctrine of idempotent comonads on an
arbitrary category `C`:

1. **Definitions and `G`-cofixed objects**:
   `CategoryTheory.Comonad.IsIdempotent`, `CategoryTheory.Comonad.cofixedObjectProperty`,
   `CategoryTheory.Comonad.CofixedSubcategory`, and isomorphism closure of cofixed objects.
2. **Five-way characterization**:
   `CategoryTheory.Comonad.isIdempotent_tfae` characterizing idempotence of a comonad `G` via
   componentwise invertibility of `G.ε.app (G.obj X)` and `G.map (G.ε.app X)`, fullness (and
   coreflectivity) of `G.forget`, and invertibility of `G.ε.app A.A` on every `G`-coalgebra,
   together with explicit inverse formulas (`counit_app_obj_eq_inv_delta_app`,
   `map_counit_app_eq_inv_delta_app`, `counit_app_obj_eq_map_counit_app`).
3. **Coalgebra uniqueness and `G`-cofixed subcategory equivalence**:
   uniqueness of coalgebra structures on cofixed objects (`coalgebra_str_unique`,
   `existsUnique_coalgebra_iff_cofixedObjectProperty`), equivalence
   `G.Coalgebra ≌ G.CofixedSubcategory` over `C` (`coalgebraEquivCofixedSubcategory`),
   essential-image characterization (`essImage_forget_iff_cofixedObjectProperty`), and explicit
   coreflector adjunction (`coreflectorCofixedSubcategory`, `adjCofixedSubcategory`,
   `instCoreflectiveCofixedSubcategory`).

## Main declarations

- `CategoryTheory.Comonad.IsIdempotent`, `CategoryTheory.Comonad.isIdempotent_iff`,
  `CategoryTheory.Comonad.isIdempotent_iff_forall_isIso_δ_app`,
  `CategoryTheory.Comonad.cofixedObjectProperty`, `CategoryTheory.Comonad.CofixedSubcategory`,
  `CategoryTheory.Comonad.counit_app_obj_eq_map_counit_app`,
  `CategoryTheory.Comonad.isIdempotent_tfae`, `CategoryTheory.Comonad.coalgebraOfIsIsoCounit`,
  `CategoryTheory.Comonad.existsUnique_coalgebra_iff_cofixedObjectProperty`,
  `CategoryTheory.Comonad.coalgebraEquivCofixedSubcategory`,
  `CategoryTheory.Comonad.coreflectorCofixedSubcategory`,
  `CategoryTheory.Comonad.adjCofixedSubcategory`,
  `CategoryTheory.Comonad.instCoreflectiveCofixedSubcategory`.

## References

* Dario Beraldo, Kevin Lin, Wyatt Reeves, *Coherent sheaves, sheared D-modules, and Hochschild
  cochains*, arXiv:2410.10692 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

universe v₁ u₁

section ComonadTheory

variable {C : Type u₁} [Category.{v₁} C]

namespace Comonad

/-- A comonad `G` on `C` is *idempotent* if its comultiplication `G.δ` is a natural isomorphism. -/
class IsIdempotent (G : Comonad C) : Prop where
  /-- Comultiplication of an idempotent comonad is a natural isomorphism. -/
  isIso_δ : IsIso G.δ

attribute [instance] IsIdempotent.isIso_δ

/-- A comonad `G` is idempotent if and only if its comultiplication `G.δ` is a natural
isomorphism. -/
@[simp, grind =]
theorem isIdempotent_iff (G : Comonad C) : G.IsIdempotent ↔ IsIso G.δ :=
  ⟨fun h ↦ h.isIso_δ, fun h ↦ ⟨h⟩⟩

/-- A comonad `G` is idempotent iff every component `G.δ.app X` is an isomorphism in `C`. -/
theorem isIdempotent_iff_forall_isIso_δ_app (G : Comonad C) :
    G.IsIdempotent ↔ ∀ X : C, IsIso (G.δ.app X) :=
  (isIdempotent_iff G).trans (NatTrans.isIso_iff_isIso_app G.δ)

/-- Every comultiplication component `G.δ.app X` of an idempotent comonad `G` is an isomorphism. -/
instance instIsIsoDeltaApp (G : Comonad C) [G.IsIdempotent] (X : C) :
    IsIso (G.δ.app X) := inferInstance

/-- The object property of `G`-cofixed objects `X : C` satisfying `IsIso (G.ε.app X)`. -/
def cofixedObjectProperty (G : Comonad C) : ObjectProperty C := fun X ↦ IsIso (G.ε.app X)

/-- Definitional unfolding of `Comonad.cofixedObjectProperty`. -/
theorem cofixedObjectProperty_def (G : Comonad C) :
    G.cofixedObjectProperty = fun X ↦ IsIso (G.ε.app X) := rfl

/-- An object `X` is `G`-cofixed if and only if its counit component `G.ε.app X` is an
isomorphism. -/
@[simp, grind =]
theorem cofixedObjectProperty_iff (G : Comonad C) (X : C) :
    G.cofixedObjectProperty X ↔ IsIso (G.ε.app X) := Iff.rfl

/-- The property of being `G`-cofixed is closed under isomorphisms in `C`. -/
instance instIsClosedUnderIsomorphismsCofixedObjectProperty (G : Comonad C) :
    G.cofixedObjectProperty.IsClosedUnderIsomorphisms where
  of_iso e hX := (NatTrans.isIso_app_iff_of_iso G.ε e).mp hX

/-- The full subcategory `Cofix(G)` of `C` spanned by the `G`-cofixed objects. -/
abbrev CofixedSubcategory (G : Comonad C) := G.cofixedObjectProperty.FullSubcategory

/-- For every `X : G.CofixedSubcategory`, the counit component `G.ε.app X.obj` is an isomorphism. -/
instance instIsIsoCounitAppCofixedSubcategory (G : Comonad C) (X : G.CofixedSubcategory) :
    IsIso (G.ε.app X.obj) := X.property

section IdempotentIdentities

variable (G : Comonad C) [G.IsIdempotent]

/-- For an idempotent comonad `G`, `G.ε.app (G.obj X) = inv (G.δ.app X)`. -/
theorem counit_app_obj_eq_inv_delta_app (X : C) : G.ε.app (G.obj X) = inv (G.δ.app X) :=
  IsIso.eq_inv_of_hom_inv_id (G.left_counit X)

/-- For an idempotent comonad `G`, `G.map (G.ε.app X) = inv (G.δ.app X)`. -/
theorem map_counit_app_eq_inv_delta_app (X : C) : G.map (G.ε.app X) = inv (G.δ.app X) :=
  IsIso.eq_inv_of_hom_inv_id (G.right_counit X)

/-- For an idempotent comonad `G`, `G.ε.app (G.obj X) = G.map (G.ε.app X)` for every `X : C`. -/
theorem counit_app_obj_eq_map_counit_app (X : C) : G.ε.app (G.obj X) = G.map (G.ε.app X) :=
  (G.map_counit_app X).symm

/-- For an idempotent comonad `G`, `G.ε.app (G.obj X)` is an isomorphism for every `X : C`. -/
instance instIsIsoCounitAppObj (X : C) : IsIso (G.ε.app (G.obj X)) :=
  counit_app_obj_eq_inv_delta_app G X ▸ inferInstance

/-- For an idempotent comonad `G`, `G.map (G.ε.app X)` is an isomorphism for every `X : C`. -/
instance instIsIsoMapCounitApp (X : C) : IsIso (G.map (G.ε.app X)) :=
  map_counit_app_eq_inv_delta_app G X ▸ inferInstance

/-- Every cofree object `G.obj X` of an idempotent comonad `G` is `G`-cofixed. -/
theorem cofixedObjectProperty_obj (X : C) : G.cofixedObjectProperty (G.obj X) :=
  inferInstanceAs (IsIso _)

/-- For any `G`-coalgebra `A` over an idempotent comonad `G`,
`G.ε.app A.A ≫ A.a = 𝟙 (G.obj A.A)`. -/
@[reassoc]
theorem counit_app_comp_coalgebra_str (A : G.Coalgebra) :
    G.ε.app A.A ≫ A.a = 𝟙 (G.obj A.A) := by
  calc
    G.ε.app A.A ≫ A.a = G.map A.a ≫ G.ε.app (G.obj A.A) := (Comonad.counit_naturality C G A.a).symm
    _ = G.map A.a ≫ G.map (G.ε.app A.A) := by rw [G.map_counit_app]
    _ = G.map (A.a ≫ G.ε.app A.A) := (G.toFunctor.map_comp _ _).symm
    _ = G.map (𝟙 A.A) := by rw [A.counit]
    _ = 𝟙 (G.obj A.A) := G.toFunctor.map_id A.A

/-- For an idempotent comonad `G`, `G.ε.app A.A` is an isomorphism for every `A : G.Coalgebra`. -/
instance instIsIsoCounitOfCoalgebra (A : G.Coalgebra) : IsIso (G.ε.app A.A) :=
  ⟨⟨A.a, counit_app_comp_coalgebra_str G A, A.counit⟩⟩

/-- For an idempotent comonad `G`, `(A : G.Coalgebra).a = inv (G.ε.app A.A)`. -/
theorem coalgebra_str_eq_inv_counit_app (A : G.Coalgebra) : A.a = inv (G.ε.app A.A) :=
  IsIso.eq_inv_of_inv_hom_id A.counit

/-- Every `G`-coalgebra carrier `A.A` of an idempotent comonad `G` is `G`-cofixed. -/
theorem cofixedObjectProperty_coalgebra (A : G.Coalgebra) : G.cofixedObjectProperty A.A :=
  inferInstanceAs (IsIso _)

/-- On an idempotent comonad `G`, any two `G`-coalgebra structures on `X` coincide. -/
theorem coalgebra_str_unique {X : C} {a₁ a₂ : X ⟶ G.obj X}
    (hu₁ : a₁ ≫ G.ε.app X = 𝟙 X) (hδ₁ : a₁ ≫ G.δ.app X = a₁ ≫ G.map a₁)
    (hu₂ : a₂ ≫ G.ε.app X = 𝟙 X) (hδ₂ : a₂ ≫ G.δ.app X = a₂ ≫ G.map a₂) :
    a₁ = a₂ :=
  (coalgebra_str_eq_inv_counit_app G ⟨X, a₁, hu₁, hδ₁⟩).trans
    (coalgebra_str_eq_inv_counit_app G ⟨X, a₂, hu₂, hδ₂⟩).symm

/-- For an idempotent comonad `G`, the Eilenberg–Moore forgetful functor `G.forget` is full. -/
instance instFullForget : G.forget.Full where
  map_surjective {A B} f :=
    ⟨{ f := f
       h := by
         rw [← cancel_mono (G.ε.app B.A), Category.assoc, Comonad.counit_naturality C G,
           A.counit_assoc, Category.assoc, B.counit, Category.comp_id] }, rfl⟩

/-- For an idempotent comonad `G`, `G.forget` is coreflective. -/
noncomputable instance instCoreflectiveForget : Coreflective G.forget where
  R := G.cofree; adj := G.adj

end IdempotentIdentities

section Characterizations

variable (G : Comonad C)

private theorem isIdempotent_of_forall_isIso_counit_app_obj
    (h : ∀ X : C, IsIso (G.ε.app (G.obj X))) : G.IsIdempotent :=
  (isIdempotent_iff_forall_isIso_δ_app G).mpr fun X ↦
    let _ := h X; isIso_of_comp_hom_eq_id (G.ε.app (G.obj X)) (G.left_counit X)

private theorem isIdempotent_of_forall_isIso_map_counit_app
    (h : ∀ X : C, IsIso (G.map (G.ε.app X))) : G.IsIdempotent :=
  (isIdempotent_iff_forall_isIso_δ_app G).mpr fun X ↦
    let _ := h X; isIso_of_comp_hom_eq_id (G.map (G.ε.app X)) (G.right_counit X)

private theorem isIdempotent_of_full_forget (hFull : G.forget.Full) : G.IsIdempotent :=
  (isIdempotent_iff_forall_isIso_δ_app G).mpr fun X ↦ by
    have _ : G.forget.Full := hFull
    simpa using (inferInstance : IsIso (G.forget.map (G.adj.unit.app (G.cofree.obj X))))

private theorem full_forget_of_forall_coalgebra_isIso_counit_app
    (hCoalg : ∀ A : G.Coalgebra, IsIso (G.ε.app A.A)) : G.forget.Full where
  map_surjective {A B} f := by
    have _ : IsIso (G.ε.app B.A) := hCoalg B
    refine ⟨{ f := f, h := ?_ }, rfl⟩
    rw [← cancel_mono (G.ε.app B.A), Category.assoc, Comonad.counit_naturality C G,
      A.counit_assoc, Category.assoc, B.counit, Category.comp_id]

/-- `G` is idempotent iff `G.ε.app (G.obj X)` is an isomorphism for all `X : C`. -/
theorem isIdempotent_iff_forall_isIso_counit_app_obj :
    G.IsIdempotent ↔ ∀ X : C, IsIso (G.ε.app (G.obj X)) :=
  ⟨fun _ _ ↦ inferInstance, isIdempotent_of_forall_isIso_counit_app_obj G⟩

/-- `G` is idempotent iff `G.map (G.ε.app X)` is an isomorphism for all `X : C`. -/
theorem isIdempotent_iff_forall_isIso_map_counit_app :
    G.IsIdempotent ↔ ∀ X : C, IsIso (G.map (G.ε.app X)) :=
  ⟨fun _ _ ↦ inferInstance, isIdempotent_of_forall_isIso_map_counit_app G⟩

/-- `G` is idempotent iff the Eilenberg–Moore forgetful functor `G.forget` is full. -/
theorem isIdempotent_iff_full_forget : G.IsIdempotent ↔ G.forget.Full :=
  ⟨fun _ ↦ inferInstance, isIdempotent_of_full_forget G⟩

/-- `G` is idempotent iff `G.ε.app A.A` is an isomorphism for every `G`-coalgebra `A`. -/
theorem isIdempotent_iff_forall_coalgebra_isIso_counit_app :
    G.IsIdempotent ↔ ∀ A : G.Coalgebra, IsIso (G.ε.app A.A) :=
  ⟨fun _ _ ↦ inferInstance,
    fun h ↦ isIdempotent_of_forall_isIso_counit_app_obj G fun X ↦ h (G.cofree.obj X)⟩

/-- Five-way equivalence characterizing when a comonad `G` on `C` is idempotent. -/
theorem isIdempotent_tfae : List.TFAE [G.IsIdempotent, ∀ X : C, IsIso (G.ε.app (G.obj X)),
    ∀ X : C, IsIso (G.map (G.ε.app X)), G.forget.Full,
    ∀ A : G.Coalgebra, IsIso (G.ε.app A.A)] := by
  tfae_have 1 → 2 := (isIdempotent_iff_forall_isIso_counit_app_obj G).mp
  tfae_have 2 → 1 := (isIdempotent_iff_forall_isIso_counit_app_obj G).mpr
  tfae_have 1 → 3 := (isIdempotent_iff_forall_isIso_map_counit_app G).mp
  tfae_have 3 → 1 := (isIdempotent_iff_forall_isIso_map_counit_app G).mpr
  tfae_have 1 → 5 := (isIdempotent_iff_forall_coalgebra_isIso_counit_app G).mp
  tfae_have 5 → 4 := full_forget_of_forall_coalgebra_isIso_counit_app G
  tfae_have 4 → 1 := isIdempotent_of_full_forget G
  tfae_finish

end Characterizations

section CofixedSubcategoryEquivalence

variable (G : Comonad C) [G.IsIdempotent]

/-- Canonical `G`-coalgebra structure `(X, inv (G.ε.app X))` on a `G`-cofixed object `X : C`. -/
@[simps]
noncomputable def coalgebraOfIsIsoCounit (X : C) [IsIso (G.ε.app X)] : G.Coalgebra where
  A := X
  a := inv (G.ε.app X)
  counit := IsIso.inv_hom_id (G.ε.app X)
  coassoc := by
    have hmap : G.map (inv (G.ε.app X)) = G.δ.app X := by
      rw [← cancel_mono (G.ε.app (G.obj X)), G.left_counit, Comonad.counit_naturality C G]
      exact IsIso.hom_inv_id (G.ε.app X)
    rw [hmap]

/-- Definitional characterization of the carrier and structure map of
`Comonad.coalgebraOfIsIsoCounit`. -/
theorem coalgebraOfIsIsoCounit_def (X : C) [IsIso (G.ε.app X)] :
    (coalgebraOfIsIsoCounit G X).A = X ∧ (coalgebraOfIsIsoCounit G X).a = inv (G.ε.app X) :=
  ⟨rfl, rfl⟩

/-- `X : C` admits a unique `G`-coalgebra structure iff `X` is `G`-cofixed. -/
theorem existsUnique_coalgebra_iff_cofixedObjectProperty (X : C) :
    (∃! a : X ⟶ G.obj X, a ≫ G.ε.app X = 𝟙 X ∧ a ≫ G.δ.app X = a ≫ G.map a) ↔
      G.cofixedObjectProperty X := by
  rw [cofixedObjectProperty_iff]
  refine ⟨fun ⟨a, ⟨hu, hδ⟩, _⟩ ↦ instIsIsoCounitOfCoalgebra G ⟨X, a, hu, hδ⟩, fun hIso ↦ ?_⟩
  refine ⟨inv (G.ε.app X), ⟨(coalgebraOfIsIsoCounit G X).counit,
    (coalgebraOfIsIsoCounit G X).coassoc⟩, ?_⟩
  rintro a ⟨hu, hδ⟩
  exact coalgebra_str_eq_inv_counit_app G ⟨X, a, hu, hδ⟩

/-- Functor `G.Coalgebra ⥤ G.CofixedSubcategory` sending `A` to `(A.A, ...)`. -/
@[simps, implicit_reducible]
def toCofixedSubcategory : G.Coalgebra ⥤ G.CofixedSubcategory where
  obj A := ⟨A.A, cofixedObjectProperty_coalgebra G A⟩; map f := ObjectProperty.homMk f.f

/-- Functor `G.CofixedSubcategory ⥤ G.Coalgebra` equipping `X` with `inv (G.ε.app X.obj)`. -/
@[simps, implicit_reducible]
noncomputable def fromCofixedSubcategory : G.CofixedSubcategory ⥤ G.Coalgebra where
  obj X := coalgebraOfIsIsoCounit G X.obj
  map {X Y} f :=
    { f := f.hom
      h := by
        change inv (G.ε.app X.obj) ≫ G.map f.hom = f.hom ≫ inv (G.ε.app Y.obj)
        rw [← cancel_mono (G.ε.app Y.obj), Category.assoc, Category.assoc,
          Comonad.counit_naturality C G, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id,
          Category.comp_id] }

/-- Categorical equivalence `G.Coalgebra ≌ G.CofixedSubcategory` over `C` for `[G.IsIdempotent]`. -/
@[simps]
noncomputable def coalgebraEquivCofixedSubcategory : G.Coalgebra ≌ G.CofixedSubcategory where
  functor := toCofixedSubcategory G
  inverse := fromCofixedSubcategory G
  unitIso := NatIso.ofComponents
    (fun A ↦ Coalgebra.isoMk (Iso.refl A.A) (by
      change A.a ≫ G.map (𝟙 A.A) = 𝟙 A.A ≫ inv (G.ε.app A.A)
      rw [G.toFunctor.map_id, Category.id_comp, Category.comp_id, coalgebra_str_eq_inv_counit_app]))
    (fun {A B} f ↦ by ext; exact (Category.comp_id f.f).trans (Category.id_comp f.f).symm)
  counitIso := NatIso.ofComponents
    (fun X ↦ G.cofixedObjectProperty.isoMk (Iso.refl X.obj))
    (fun {X Y} f ↦ by ext; exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  functor_unitIso_comp A := by ext; exact Category.comp_id (𝟙 A.A)

/-- `toCofixedSubcategory G` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem toCofixedSubcategory_comp_ι :
    toCofixedSubcategory G ⋙ G.cofixedObjectProperty.ι = G.forget := rfl

/-- `fromCofixedSubcategory G` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem fromCofixedSubcategory_comp_forget :
    fromCofixedSubcategory G ⋙ G.forget = G.cofixedObjectProperty.ι := rfl

/-- `X : C` lies in the essential image of `G.forget` iff `X` is `G`-cofixed. -/
theorem essImage_forget_iff_cofixedObjectProperty (X : C) :
    G.forget.essImage X ↔ G.cofixedObjectProperty X :=
  ⟨fun ⟨A, ⟨e⟩⟩ ↦ G.cofixedObjectProperty.prop_of_iso e (cofixedObjectProperty_coalgebra G A),
   fun hX ↦ let _ : IsIso (G.ε.app X) := hX; ⟨coalgebraOfIsIsoCounit G X, ⟨Iso.refl X⟩⟩⟩

/-- Explicit coreflector `C ⥤ G.CofixedSubcategory` sending `X` to `(G.obj X, ...)`. -/
@[simps, implicit_reducible]
def coreflectorCofixedSubcategory : C ⥤ G.CofixedSubcategory where
  obj X := ⟨G.obj X, cofixedObjectProperty_obj G X⟩; map f := ObjectProperty.homMk (G.map f)

/-- Coreflection adjunction `G.cofixedObjectProperty.ι ⊣ coreflectorCofixedSubcategory G`. -/
@[simps! unit_app_hom counit_app]
noncomputable def adjCofixedSubcategory :
    G.cofixedObjectProperty.ι ⊣ coreflectorCofixedSubcategory G :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := ObjectProperty.homMk (inv (G.ε.app X.obj) ≫ G.map f)
          invFun g := g.hom ≫ G.ε.app Y
          left_inv f := by
            change (inv (G.ε.app X.obj) ≫ G.map f) ≫ G.ε.app Y = f
            rw [Category.assoc, Comonad.counit_naturality C G]
            change inv (G.ε.app X.obj) ≫ G.ε.app X.obj ≫ f = f
            rw [IsIso.inv_hom_id_assoc]
          right_inv g := by
            ext
            change inv (G.ε.app X.obj) ≫ G.map (g.hom ≫ G.ε.app Y) = g.hom
            have hnat : G.map g.hom ≫ G.ε.app (G.obj Y) = G.ε.app X.obj ≫ g.hom :=
              Comonad.counit_naturality C G g.hom
            rw [G.toFunctor.map_comp, G.map_counit_app Y, hnat, IsIso.inv_hom_id_assoc] }
      homEquiv_naturality_left_symm {X' X Y} h g :=
        Category.assoc h.hom g.hom (G.ε.app Y)
      homEquiv_naturality_right {X Y Y'} f k := by
        ext
        change inv (G.ε.app X.obj) ≫ G.map (f ≫ k) =
          (inv (G.ε.app X.obj) ≫ G.map f) ≫ G.map k
        rw [G.toFunctor.map_comp, Category.assoc] }

/-- `G.cofixedObjectProperty.ι` is coreflective via `coreflectorCofixedSubcategory G`. -/
noncomputable instance instCoreflectiveCofixedSubcategory :
    Coreflective G.cofixedObjectProperty.ι where
  R := coreflectorCofixedSubcategory G; adj := adjCofixedSubcategory G

attribute [grind =] coalgebraOfIsIsoCounit_A coalgebraOfIsIsoCounit_a
  toCofixedSubcategory_obj_obj toCofixedSubcategory_map
  fromCofixedSubcategory_obj fromCofixedSubcategory_map_f
  coalgebraEquivCofixedSubcategory_functor coalgebraEquivCofixedSubcategory_inverse
  coreflectorCofixedSubcategory_obj_obj coreflectorCofixedSubcategory_map

end CofixedSubcategoryEquivalence

end Comonad

end ComonadTheory

end CategoryTheory
