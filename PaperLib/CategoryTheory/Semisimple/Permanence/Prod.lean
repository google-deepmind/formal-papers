module

public import TauCeti.CategoryTheory.Products.Preadditive
public import TauCeti.CategoryTheory.Semisimple.Multiplicity

import TauCeti.CategoryTheory.Semisimple.Equivalence
import TauCeti.CategoryTheory.Semisimple.Split

/-!
# Product Abelian Structure and Product Permanence of Finite Semisimplicity

Componentwise kernels, cokernels, normal monomorphisms/epimorphisms, and abelian structure on
Cartesian product categories `C × D`, together with simple-object classification,
`TauCeti.SimpleClasses.prodEquiv`, permanence of `TauCeti.IsFiniteSemisimpleCategory`, and
coordinate formulas for `TauCeti.simpleMultiplicities`.

## Main declarations

* `CategoryTheory.mono_prod_iff`, `CategoryTheory.epi_prod_iff`,
  `CategoryTheory.isZero_prod_iff`: componentwise characterizations of monomorphisms,
  epimorphisms, and zero objects in `C × D`.
* `CategoryTheory.instHasKernelProd`, `CategoryTheory.instHasKernelsProd`,
  `CategoryTheory.kernelProdFstIso`, `CategoryTheory.kernelProdSndIso`,
  `CategoryTheory.instHasCokernelProd`, `CategoryTheory.instHasCokernelsProd`,
  `CategoryTheory.cokernelProdFstIso`, `CategoryTheory.cokernelProdSndIso`,
  `CategoryTheory.instIsNormalMonoCategoryProd`, `CategoryTheory.instIsNormalEpiCategoryProd`,
  `CategoryTheory.instAbelianProd`: componentwise kernels, cokernels, and abelian structure on
  `C × D`.
* `CategoryTheory.instSimpleProdLeft`, `CategoryTheory.instSimpleProdRight`,
  `CategoryTheory.instPreservesMonomorphismsSectLZero`,
  `CategoryTheory.instPreservesMonomorphismsSectRZero`, `CategoryTheory.simple_prod_iff`:
  classification of simple objects in `C × D`.
* `TauCeti.SimpleClasses.prodEquiv`, `TauCeti.instIsFiniteSemisimpleCategoryProd`,
  `TauCeti.isFiniteSemisimpleCategory_prod_iff`, `TauCeti.simpleMultiplicities_prod_inl`,
  `TauCeti.simpleMultiplicities_prod_inr`, `TauCeti.simpleMultiplicities_prod_classOf_left`,
  `TauCeti.simpleMultiplicities_prod_classOf_right`: product permanence of finite semisimplicity
  and simple multiplicities.
-/

public section
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory
section ProductKernelsAndAbelian
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A morphism in `C × D` is a monomorphism if and only if both components are monomorphisms. -/
@[grind =] theorem mono_prod_iff {X Y : C × D} (f : X ⟶ Y) :
    Mono f ↔ Mono f.1 ∧ Mono f.2 where
  mp hf := ⟨⟨fun {Z₁} g₁ h₁ heq ↦ congrArg _root_.Prod.fst <|
      @Mono.right_cancellation _ _ _ _ f hf (Z₁, X.2) (g₁, 𝟙 X.2) (h₁, 𝟙 X.2)
        (Prod.hom_ext heq rfl)⟩,
    ⟨fun {Z₂} g₂ h₂ heq ↦ congrArg _root_.Prod.snd <|
      @Mono.right_cancellation _ _ _ _ f hf (X.1, Z₂) (𝟙 X.1, g₂) (𝟙 X.1, h₂)
        (Prod.hom_ext rfl heq)⟩⟩
  mpr h := ⟨fun g₁ g₂ heq ↦ Prod.hom_ext
    (@Mono.right_cancellation _ _ _ _ f.1 h.1 _ g₁.1 g₂.1 (congrArg _root_.Prod.fst heq))
    (@Mono.right_cancellation _ _ _ _ f.2 h.2 _ g₁.2 g₂.2 (congrArg _root_.Prod.snd heq))⟩

/-- A morphism in `C × D` is an epimorphism if and only if both components are epimorphisms. -/
@[grind =] theorem epi_prod_iff {X Y : C × D} (f : X ⟶ Y) : Epi f ↔ Epi f.1 ∧ Epi f.2 where
  mp hf := ⟨⟨fun {Z₁} g₁ h₁ heq ↦ congrArg _root_.Prod.fst <|
      @Epi.left_cancellation _ _ _ _ f hf (Z₁, Y.2) (g₁, 𝟙 Y.2) (h₁, 𝟙 Y.2)
        (Prod.hom_ext heq rfl)⟩,
    ⟨fun {Z₂} g₂ h₂ heq ↦ congrArg _root_.Prod.snd <|
      @Epi.left_cancellation _ _ _ _ f hf (Y.1, Z₂) (𝟙 Y.1, g₂) (𝟙 Y.1, h₂)
        (Prod.hom_ext rfl heq)⟩⟩
  mpr h := ⟨fun g₁ g₂ heq ↦ Prod.hom_ext
    (@Epi.left_cancellation _ _ _ _ f.1 h.1 _ g₁.1 g₂.1 (congrArg _root_.Prod.fst heq))
    (@Epi.left_cancellation _ _ _ _ f.2 h.2 _ g₁.2 g₂.2 (congrArg _root_.Prod.snd heq))⟩

/-- An object `X : C × D` is zero if and only if both coordinates are zero. -/
@[simp, grind =] theorem isZero_prod_iff [HasZeroMorphisms C] [HasZeroMorphisms D] (X : C × D) :
    IsZero X ↔ IsZero X.1 ∧ IsZero X.2 := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h ↦ ⟨congrArg _root_.Prod.fst h, congrArg _root_.Prod.snd h⟩,
    fun ⟨h₁, h₂⟩ ↦ Prod.hom_ext h₁ h₂⟩

section ZeroMorphisms
variable [HasZeroMorphisms C] [HasZeroMorphisms D]

private noncomputable def isLimitKernelForkProd {W X Y : C × D} {i : W ⟶ X} {f : X ⟶ Y}
    (w : i ≫ f = 0) (h₁ : IsLimit (KernelFork.ofι i.1 (congrArg _root_.Prod.fst w)))
    (h₂ : IsLimit (KernelFork.ofι i.2 (congrArg _root_.Prod.snd w))) :
    IsLimit (KernelFork.ofι i w) :=
  KernelFork.IsLimit.ofι _ _
    (fun k hk ↦ ((KernelFork.IsLimit.lift' h₁ k.1 (congrArg _root_.Prod.fst hk)).val,
      (KernelFork.IsLimit.lift' h₂ k.2 (congrArg _root_.Prod.snd hk)).val))
    (fun k hk ↦
      Prod.hom_ext (KernelFork.IsLimit.lift' h₁ k.1 (congrArg _root_.Prod.fst hk)).property
      (KernelFork.IsLimit.lift' h₂ k.2 (congrArg _root_.Prod.snd hk)).property)
    (fun k hk _ hm ↦ Prod.hom_ext
      (Fork.IsLimit.hom_ext h₁ <| by
        simpa using (congrArg _root_.Prod.fst hm).trans
          (KernelFork.IsLimit.lift' h₁ k.1 (congrArg _root_.Prod.fst hk)).property.symm)
      (Fork.IsLimit.hom_ext h₂ <| by
        simpa using (congrArg _root_.Prod.snd hm).trans
          (KernelFork.IsLimit.lift' h₂ k.2 (congrArg _root_.Prod.snd hk)).property.symm))

private noncomputable def prodKernelCone {X Y : C × D} (f : X ⟶ Y) [HasKernel f.1]
    [HasKernel f.2] : LimitCone (parallelPair f 0) :=
  ⟨KernelFork.ofι ((kernel.ι f.1, kernel.ι f.2) : (kernel f.1, kernel f.2) ⟶ X)
      (by ext <;> simp),
    isLimitKernelForkProd _ (kernelIsKernel f.1) (kernelIsKernel f.2)⟩

/-- Componentwise kernel existence for morphisms in `C × D`. -/
instance instHasKernelProd {X Y : C × D} (f : X ⟶ Y) [HasKernel f.1] [HasKernel f.2] :
    HasKernel f := ⟨⟨prodKernelCone f⟩⟩

/-- A product of categories with kernels has kernels computed componentwise. -/
instance instHasKernelsProd [HasKernels C] [HasKernels D] : HasKernels (C × D) :=
  ⟨fun _ ↦ inferInstance⟩

/-- First-coordinate comparison isomorphism `(kernel f).1 ≅ kernel f.1` in `C × D`. -/
noncomputable def kernelProdFstIso {X Y : C × D} (f : X ⟶ Y) [HasKernel f.1] [HasKernel f.2] :
    (kernel f).1 ≅ kernel f.1 := (Prod.fst C D).mapIso (limit.isoLimitCone (prodKernelCone f))

/-- Second-coordinate comparison isomorphism `(kernel f).2 ≅ kernel f.2` in `C × D`. -/
noncomputable def kernelProdSndIso {X Y : C × D} (f : X ⟶ Y) [HasKernel f.1] [HasKernel f.2] :
    (kernel f).2 ≅ kernel f.2 := (Prod.snd C D).mapIso (limit.isoLimitCone (prodKernelCone f))

/-- Compatibility of `(kernelProdFstIso f).hom` with `kernel.ι`. -/
@[reassoc (attr := simp)] theorem kernelProdFstIso_hom_ι {X Y : C × D} (f : X ⟶ Y)
    [HasKernel f.1] [HasKernel f.2] :
    (kernelProdFstIso f).hom ≫ kernel.ι f.1 = (kernel.ι f).1 :=
  congrArg _root_.Prod.fst (limit.isoLimitCone_hom_π (prodKernelCone f) .zero)

/-- Compatibility of `(kernelProdFstIso f).inv` with `kernel.ι`. -/
@[reassoc (attr := simp)] theorem kernelProdFstIso_inv_ι {X Y : C × D} (f : X ⟶ Y)
    [HasKernel f.1] [HasKernel f.2] :
    (kernelProdFstIso f).inv ≫ (kernel.ι f).1 = kernel.ι f.1 :=
  congrArg _root_.Prod.fst (limit.isoLimitCone_inv_π (prodKernelCone f) .zero)

/-- Compatibility of `(kernelProdSndIso f).hom` with `kernel.ι`. -/
@[reassoc (attr := simp)] theorem kernelProdSndIso_hom_ι {X Y : C × D} (f : X ⟶ Y)
    [HasKernel f.1] [HasKernel f.2] :
    (kernelProdSndIso f).hom ≫ kernel.ι f.2 = (kernel.ι f).2 :=
  congrArg _root_.Prod.snd (limit.isoLimitCone_hom_π (prodKernelCone f) .zero)

/-- Compatibility of `(kernelProdSndIso f).inv` with `kernel.ι`. -/
@[reassoc (attr := simp)] theorem kernelProdSndIso_inv_ι {X Y : C × D} (f : X ⟶ Y)
    [HasKernel f.1] [HasKernel f.2] :
    (kernelProdSndIso f).inv ≫ (kernel.ι f).2 = kernel.ι f.2 :=
  congrArg _root_.Prod.snd (limit.isoLimitCone_inv_π (prodKernelCone f) .zero)

private noncomputable def isColimitCokernelCoforkProd {X Y Z : C × D} {f : X ⟶ Y} {p : Y ⟶ Z}
    (w : f ≫ p = 0) (h₁ : IsColimit (CokernelCofork.ofπ p.1 (congrArg _root_.Prod.fst w)))
    (h₂ : IsColimit (CokernelCofork.ofπ p.2 (congrArg _root_.Prod.snd w))) :
    IsColimit (CokernelCofork.ofπ p w) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun k hk ↦ ((CokernelCofork.IsColimit.desc' h₁ k.1 (congrArg _root_.Prod.fst hk)).val,
      (CokernelCofork.IsColimit.desc' h₂ k.2 (congrArg _root_.Prod.snd hk)).val))
    (fun k hk ↦ Prod.hom_ext
      (CokernelCofork.IsColimit.desc' h₁ k.1 (congrArg _root_.Prod.fst hk)).property
      (CokernelCofork.IsColimit.desc' h₂ k.2 (congrArg _root_.Prod.snd hk)).property)
    (fun k hk _ hm ↦ Prod.hom_ext
      (Cofork.IsColimit.hom_ext h₁ <| by
        simpa using (congrArg _root_.Prod.fst hm).trans
          (CokernelCofork.IsColimit.desc' h₁ k.1 (congrArg _root_.Prod.fst hk)).property.symm)
      (Cofork.IsColimit.hom_ext h₂ <| by
        simpa using (congrArg _root_.Prod.snd hm).trans
          (CokernelCofork.IsColimit.desc' h₂ k.2 (congrArg _root_.Prod.snd hk)).property.symm))

private noncomputable def prodCokernelCocone {X Y : C × D} (f : X ⟶ Y) [HasCokernel f.1]
    [HasCokernel f.2] : ColimitCocone (parallelPair f 0) :=
  ⟨CokernelCofork.ofπ ((cokernel.π f.1, cokernel.π f.2) : Y ⟶ (cokernel f.1, cokernel f.2))
      (by ext <;> simp),
    isColimitCokernelCoforkProd _ (cokernelIsCokernel f.1) (cokernelIsCokernel f.2)⟩

/-- Componentwise cokernel existence for morphisms in `C × D`. -/
instance instHasCokernelProd {X Y : C × D} (f : X ⟶ Y) [HasCokernel f.1] [HasCokernel f.2] :
    HasCokernel f := ⟨⟨prodCokernelCocone f⟩⟩

/-- A product of categories with cokernels has cokernels computed componentwise. -/
instance instHasCokernelsProd [HasCokernels C] [HasCokernels D] : HasCokernels (C × D) :=
  ⟨fun _ ↦ inferInstance⟩

/-- First-coordinate comparison isomorphism `(cokernel f).1 ≅ cokernel f.1` in `C × D`. -/
noncomputable def cokernelProdFstIso {X Y : C × D} (f : X ⟶ Y)
    [HasCokernel f.1] [HasCokernel f.2] : (cokernel f).1 ≅ cokernel f.1 :=
  (Prod.fst C D).mapIso (colimit.isoColimitCocone (prodCokernelCocone f))

/-- Second-coordinate comparison isomorphism `(cokernel f).2 ≅ cokernel f.2` in `C × D`. -/
noncomputable def cokernelProdSndIso {X Y : C × D} (f : X ⟶ Y)
    [HasCokernel f.1] [HasCokernel f.2] : (cokernel f).2 ≅ cokernel f.2 :=
  (Prod.snd C D).mapIso (colimit.isoColimitCocone (prodCokernelCocone f))

/-- Compatibility of `(cokernelProdFstIso f).hom` with `cokernel.π`. -/
@[reassoc (attr := simp)] theorem π_cokernelProdFstIso_hom {X Y : C × D} (f : X ⟶ Y)
    [HasCokernel f.1] [HasCokernel f.2] :
    (cokernel.π f).1 ≫ (cokernelProdFstIso f).hom = cokernel.π f.1 :=
  congrArg _root_.Prod.fst (colimit.isoColimitCocone_ι_hom (prodCokernelCocone f) .one)

/-- Compatibility of `(cokernelProdFstIso f).inv` with `cokernel.π`. -/
@[reassoc (attr := simp)] theorem π_cokernelProdFstIso_inv {X Y : C × D} (f : X ⟶ Y)
    [HasCokernel f.1] [HasCokernel f.2] :
    cokernel.π f.1 ≫ (cokernelProdFstIso f).inv = (cokernel.π f).1 :=
  congrArg _root_.Prod.fst (colimit.isoColimitCocone_ι_inv (prodCokernelCocone f) .one)

/-- Compatibility of `(cokernelProdSndIso f).hom` with `cokernel.π`. -/
@[reassoc (attr := simp)] theorem π_cokernelProdSndIso_hom {X Y : C × D} (f : X ⟶ Y)
    [HasCokernel f.1] [HasCokernel f.2] :
    (cokernel.π f).2 ≫ (cokernelProdSndIso f).hom = cokernel.π f.2 :=
  congrArg _root_.Prod.snd (colimit.isoColimitCocone_ι_hom (prodCokernelCocone f) .one)

/-- Compatibility of `(cokernelProdSndIso f).inv` with `cokernel.π`. -/
@[reassoc (attr := simp)] theorem π_cokernelProdSndIso_inv {X Y : C × D} (f : X ⟶ Y)
    [HasCokernel f.1] [HasCokernel f.2] :
    cokernel.π f.2 ≫ (cokernelProdSndIso f).inv = (cokernel.π f).2 :=
  congrArg _root_.Prod.snd (colimit.isoColimitCocone_ι_inv (prodCokernelCocone f) .one)

/-- A product of normal-mono categories is a normal-mono category. -/
instance instIsNormalMonoCategoryProd [IsNormalMonoCategory C] [IsNormalMonoCategory D] :
    IsNormalMonoCategory (C × D) := ⟨fun f _ ↦ by
  obtain ⟨hf₁, hf₂⟩ := (mono_prod_iff f).mp inferInstance
  let m₁ := normalMonoOfMono f.1; let m₂ := normalMonoOfMono f.2
  exact ⟨{ Z := (m₁.Z, m₂.Z), g := (m₁.g, m₂.g), w := Prod.hom_ext m₁.w m₂.w
           isLimit := isLimitKernelForkProd _ m₁.isLimit m₂.isLimit }⟩⟩

/-- A product of normal-epi categories is a normal-epi category. -/
instance instIsNormalEpiCategoryProd [IsNormalEpiCategory C] [IsNormalEpiCategory D] :
    IsNormalEpiCategory (C × D) := ⟨fun f _ ↦ by
  obtain ⟨hf₁, hf₂⟩ := (epi_prod_iff f).mp inferInstance
  let e₁ := normalEpiOfEpi f.1; let e₂ := normalEpiOfEpi f.2
  exact ⟨{ W := (e₁.W, e₂.W), g := (e₁.g, e₂.g), w := Prod.hom_ext e₁.w e₂.w
           isColimit := isColimitCokernelCoforkProd _ e₁.isColimit e₂.isColimit }⟩⟩

end ZeroMorphisms

/-- The Cartesian product `C × D` of two abelian categories is an abelian category. -/
noncomputable instance instAbelianProd [Abelian C] [Abelian D] : Abelian (C × D) where
  has_finite_products :=
    let _ := TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts (C := C × D); inferInstance

private theorem simple_prod_of_simple_left [HasZeroMorphisms C] [HasZeroMorphisms D]
    {X : C} {Y : D} [Simple X] (hY : IsZero Y) : Simple ((X, Y) : C × D) := ⟨fun g hg ↦ by
  obtain ⟨hg₁, hg₂⟩ := (mono_prod_iff g).mp hg; have hA₂ := IsZero.of_mono g.2 hY
  exact ⟨fun h h0 ↦ (Simple.mono_isIso_iff_nonzero g.1).mp ((isIso_prod_iff (f := g)).mp h).1
    (congrArg _root_.Prod.fst h0), fun hne ↦ (isIso_prod_iff (f := g)).mpr
      ⟨isIso_of_mono_of_ne_zero fun h₁ ↦ hne (Prod.hom_ext h₁ (hY.eq_of_tgt g.2 0)),
        hA₂.isIso hY g.2⟩⟩⟩

private theorem simple_prod_of_simple_right [HasZeroMorphisms C] [HasZeroMorphisms D]
    {X : C} {Y : D} (hX : IsZero X) [Simple Y] : Simple ((X, Y) : C × D) :=
  have : Simple ((Y, X) : D × C) := simple_prod_of_simple_left hX
  simple_obj (_root_.CategoryTheory.Prod.braiding D C).functor (Y, X)

/-- Zero-padding a simple object `X : C` on the right gives a simple object `(X, 0)` of `C × D`. -/
instance instSimpleProdLeft [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject D]
    (X : C) [Simple X] : Simple ((X, (0 : D)) : C × D) :=
  simple_prod_of_simple_left (isZero_zero D)

/-- Zero-padding a simple object `Y : D` on the left yields a simple object `(0, Y)` of `C × D`. -/
instance instSimpleProdRight [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C]
    (Y : D) [Simple Y] : Simple (((0 : C), Y) : C × D) :=
  simple_prod_of_simple_right (isZero_zero C)

/-- Inserting a zero coordinate on the right preserves monomorphisms. -/
instance instPreservesMonomorphismsSectLZero [HasZeroObject D] :
    (_root_.CategoryTheory.Prod.sectL C (0 : D)).PreservesMonomorphisms :=
  ⟨fun f _ ↦ (mono_prod_iff _).mpr
    ⟨inferInstanceAs (Mono f), inferInstanceAs (Mono (𝟙 (0 : D)))⟩⟩

/-- Inserting a zero coordinate on the left preserves monomorphisms. -/
instance instPreservesMonomorphismsSectRZero [HasZeroObject C] :
    (_root_.CategoryTheory.Prod.sectR (0 : C) D).PreservesMonomorphisms :=
  ⟨fun f _ ↦ (mono_prod_iff _).mpr
    ⟨inferInstanceAs (Mono (𝟙 (0 : C))), inferInstanceAs (Mono f)⟩⟩

private instance (Z : D) : (_root_.CategoryTheory.Prod.sectL C Z).Faithful :=
  ⟨congrArg _root_.Prod.fst⟩

private instance (Z : C) : (_root_.CategoryTheory.Prod.sectR Z D).Faithful :=
  ⟨congrArg _root_.Prod.snd⟩

private instance (Z : D) : (_root_.CategoryTheory.Prod.sectL C Z).ReflectsIsomorphisms :=
  ⟨fun f hf ↦ ((isIso_prod_iff (f := (_root_.CategoryTheory.Prod.sectL C Z).map f)).mp hf).1⟩

private instance (Z : C) : (_root_.CategoryTheory.Prod.sectR Z D).ReflectsIsomorphisms :=
  ⟨fun f hf ↦ ((isIso_prod_iff (f := (_root_.CategoryTheory.Prod.sectR Z D).map f)).mp hf).2⟩

/-- An object `X : C × D` is simple iff one coordinate is simple and the other is zero. -/
theorem simple_prod_iff [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] (X : C × D) :
    Simple X ↔ (Simple X.1 ∧ IsZero X.2) ∨ (IsZero X.1 ∧ Simple X.2) where
  mp _ := by
    rcases (indecomposable_of_simple X).2 _ _ (prod.biprodComponentsIso X).symm with h₁ | h₂
    · have hX₁ : IsZero X.1 := ((isZero_prod_iff _).mp h₁).1
      have : Simple ((_root_.CategoryTheory.Prod.sectR (0 : C) D).obj X.2) :=
        Simple.of_iso (Iso.prod ((isZero_zero C).iso hX₁) (Iso.refl X.2) ≪≫ prod.etaIso X)
      exact Or.inr
        ⟨hX₁, (_root_.CategoryTheory.Prod.sectR (0 : C) D).simple_of_simple_obj X.2⟩
    · have hX₂ : IsZero X.2 := ((isZero_prod_iff _).mp h₂).2
      have : Simple ((_root_.CategoryTheory.Prod.sectL C (0 : D)).obj X.1) :=
        Simple.of_iso (Iso.prod (Iso.refl X.1) ((isZero_zero D).iso hX₂) ≪≫ prod.etaIso X)
      exact Or.inl
        ⟨(_root_.CategoryTheory.Prod.sectL C (0 : D)).simple_of_simple_obj X.1, hX₂⟩
  mpr := by
    rintro (⟨_, h₂⟩ | ⟨h₁, _⟩)
    · have := simple_prod_of_simple_left (X := X.1) h₂; exact Simple.of_iso (prod.etaIso X).symm
    · have := simple_prod_of_simple_right (Y := X.2) h₁; exact Simple.of_iso (prod.etaIso X).symm

end ProductKernelsAndAbelian
end CategoryTheory

namespace TauCeti
section ProductSemisimple
universe v₁ v₂ u₁ u₂

namespace SimpleClasses
section Preadditive
variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- Canonical equivalence `SimpleClasses C ⊕ SimpleClasses D ≃ SimpleClasses (C × D)` via
zero-padded sections `S ↦ [(S.repr, 0)]` and `T ↦ [(0, T.repr)]`. -/
@[expose] noncomputable def prodEquiv :
    SimpleClasses C ⊕ SimpleClasses D ≃ SimpleClasses (C × D) where
  toFun | .inl S => classOf ((S.repr, (0 : D)) : C × D)
        | .inr T => classOf (((0 : C), T.repr) : C × D)
  invFun U := by
    classical
    exact if h : Simple U.repr.1 then have : Simple U.repr.1 := h; Sum.inl (classOf U.repr.1)
    else
      have : Simple U.repr.2 := ((simple_prod_iff U.repr).mp U.property).resolve_left (h ·.1) |>.2
      Sum.inr (classOf U.repr.2)
  left_inv := by
    classical
    rintro (S | T) <;> dsimp only
    · have hU : Simple (classOf ((S.repr, (0 : D)) : C × D)).repr.1 :=
        Simple.of_iso (Y := S.repr) ((_root_.CategoryTheory.Prod.fst C D).mapIso (classOfReprIso _))
      rw [dite_eq_left hU]; exact congrArg Sum.inl ((eq_iff_nonempty_iso _ _).2
        ⟨classOfReprIso _ ≪≫
          (_root_.CategoryTheory.Prod.fst C D).mapIso (classOfReprIso _)⟩)
    · have hU₁ : ¬ Simple (classOf (((0 : C), T.repr) : C × D)).repr.1 := fun h ↦
        @Simple.not_isZero _ _ _ _ h ((isZero_zero C).of_iso
          ((_root_.CategoryTheory.Prod.fst C D).mapIso
            (classOfReprIso (((0 : C), T.repr) : C × D))))
      have : Simple (classOf (((0 : C), T.repr) : C × D)).repr.2 :=
        Simple.of_iso (Y := T.repr) ((_root_.CategoryTheory.Prod.snd C D).mapIso (classOfReprIso _))
      rw [dite_eq_right hU₁]; exact congrArg Sum.inr ((eq_iff_nonempty_iso _ _).2
        ⟨classOfReprIso _ ≪≫
          (_root_.CategoryTheory.Prod.snd C D).mapIso (classOfReprIso _)⟩)
  right_inv U := by
    classical
    dsimp only; rcases (simple_prod_iff U.repr).mp U.property with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [dite_eq_left h₁]; exact (eq_iff_nonempty_iso _ _).2 ⟨classOfReprIso _ ≪≫
        Iso.prod (classOfReprIso U.repr.1) ((isZero_zero D).iso h₂) ≪≫ prod.etaIso U.repr⟩
    · rw [dite_eq_right fun hs ↦ @Simple.not_isZero _ _ _ _ hs h₁]
      exact (eq_iff_nonempty_iso _ _).2 ⟨classOfReprIso _ ≪≫
        Iso.prod ((isZero_zero C).iso h₁) (classOfReprIso U.repr.2) ≪≫ prod.etaIso U.repr⟩

/-- `SimpleClasses.prodEquiv` evaluates on `Sum.inl S` as `classOf (S.repr, 0)`. -/
@[simp, grind =] theorem prodEquiv_inl (S : SimpleClasses C) :
    prodEquiv C D (Sum.inl S) = classOf ((S.repr, (0 : D)) : C × D) := rfl

/-- `SimpleClasses.prodEquiv` evaluates on `Sum.inr T` as `classOf (0, T.repr)`. -/
@[simp, grind =] theorem prodEquiv_inr (T : SimpleClasses D) :
    prodEquiv C D (Sum.inr T) = classOf (((0 : C), T.repr) : C × D) := rfl

variable {C D}

/-- `SimpleClasses.prodEquiv` maps `Sum.inl (classOf X)` to `classOf (X, 0)`. -/
theorem prodEquiv_inl_classOf (X : C) [Simple X] :
    prodEquiv C D (Sum.inl (classOf X)) = classOf ((X, (0 : D)) : C × D) :=
  (classOf_eq_iff_nonempty_iso _ _).2 ⟨Iso.prod (classOfReprIso X) (Iso.refl (0 : D))⟩

/-- `SimpleClasses.prodEquiv` maps `Sum.inr (classOf Y)` to `classOf (0, Y)`. -/
theorem prodEquiv_inr_classOf (Y : D) [Simple Y] :
    prodEquiv C D (Sum.inr (classOf Y)) = classOf (((0 : C), Y) : C × D) :=
  (classOf_eq_iff_nonempty_iso _ _).2 ⟨Iso.prod (Iso.refl (0 : C)) (classOfReprIso Y)⟩

/-- `(SimpleClasses.prodEquiv C D).symm` maps `classOf (X, 0)` to `Sum.inl (classOf X)`. -/
@[simp, grind =] theorem prodEquiv_symm_classOf_left (X : C) [Simple X] :
    (prodEquiv C D).symm (classOf ((X, (0 : D)) : C × D)) = Sum.inl (classOf X) :=
  (prodEquiv C D).injective (by rw [Equiv.apply_symm_apply, prodEquiv_inl_classOf])

/-- `(SimpleClasses.prodEquiv C D).symm` maps `classOf (0, Y)` to `Sum.inr (classOf Y)`. -/
@[simp, grind =] theorem prodEquiv_symm_classOf_right (Y : D) [Simple Y] :
    (prodEquiv C D).symm (classOf (((0 : C), Y) : C × D)) = Sum.inr (classOf Y) :=
  (prodEquiv C D).injective (by rw [Equiv.apply_symm_apply, prodEquiv_inr_classOf])

end Preadditive
end SimpleClasses

section AbelianProd
variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- The product of two finite semisimple abelian categories is finite semisimple. -/
noncomputable instance instIsFiniteSemisimpleCategoryProd
    [IsFiniteSemisimpleCategory C] [IsFiniteSemisimpleCategory D] :
    IsFiniteSemisimpleCategory (C × D) := by
  let _ := Abelian.hasFiniteBiproducts (C := C); let _ := Abelian.hasFiniteBiproducts (C := D)
  let _ := Abelian.hasFiniteBiproducts (C := C × D)
  exact ⟨fun X ↦ by
    obtain ⟨ι, hι, f, hf, hbf, ⟨e₁⟩⟩ :=
      IsFiniteSemisimpleCategory.exists_biproduct_simples X.1
    obtain ⟨κ, hκ, g, hg, hbg, ⟨e₂⟩⟩ :=
      IsFiniteSemisimpleCategory.exists_biproduct_simples X.2
    let _ := hι; let _ := hf; let _ := hbf; let _ := hκ; let _ := hg; let _ := hbg
    obtain ⟨γ, hγ, c, hc, hbc, ⟨ec⟩⟩ :=
      IsFiniteSemisimpleCategory.exists_biproduct_simples_biprod
        ⟨ι, hι, fun i ↦ (f i, (0 : D)), fun _ ↦ inferInstance, inferInstance,
          ⟨(_root_.CategoryTheory.Prod.sectL C (0 : D)).mapIso e₁ ≪≫
            (_root_.CategoryTheory.Prod.sectL C (0 : D)).mapBiproduct f⟩⟩
        ⟨κ, hκ, fun j ↦ ((0 : C), g j), fun _ ↦ inferInstance, inferInstance,
          ⟨(_root_.CategoryTheory.Prod.sectR (0 : C) D).mapIso e₂ ≪≫
            (_root_.CategoryTheory.Prod.sectR (0 : C) D).mapBiproduct g⟩⟩
    exact ⟨γ, hγ, c, hc, hbc,
      ⟨(CategoryTheory.prod.biprodComponentsIso X).symm ≪≫ ec⟩⟩⟩

/-- For abelian categories `C` and `D`, `C × D` is finite semisimple iff both `C` and `D` are. -/
@[simp, grind =] theorem isFiniteSemisimpleCategory_prod_iff :
    IsFiniteSemisimpleCategory (C × D) ↔
      IsFiniteSemisimpleCategory C ∧ IsFiniteSemisimpleCategory D :=
  ⟨fun h ↦ by
    let _ := h
    let iC : 𝟭 C ⟶ _root_.CategoryTheory.Prod.sectL C (0 : D) ⋙
        _root_.CategoryTheory.Prod.fst C D :=
      { app := fun X ↦ 𝟙 X
        naturality := fun _ _ f ↦ (Category.comp_id f).trans (Category.id_comp f).symm }
    let iD : 𝟭 D ⟶ _root_.CategoryTheory.Prod.sectR (0 : C) D ⋙
        _root_.CategoryTheory.Prod.snd C D :=
      { app := fun Y ↦ 𝟙 Y
        naturality := fun _ _ f ↦ (Category.comp_id f).trans (Category.id_comp f).symm }
    have : ∀ X : C, IsSplitMono (iC.app X) := fun X ↦ inferInstanceAs (IsSplitMono (𝟙 X))
    have : ∀ Y : D, IsSplitMono (iD.app Y) := fun Y ↦ inferInstanceAs (IsSplitMono (𝟙 Y))
    exact ⟨.of_natTrans _ _ iC, .of_natTrans _ _ iD⟩,
   fun ⟨hC, hD⟩ ↦ by let _ := hC; let _ := hD; infer_instance⟩

/-- Left-component multiplicity formula in a product of finite semisimple abelian categories. -/
@[grind =] theorem simpleMultiplicities_prod_inl [IsFiniteSemisimpleCategory C]
    [IsFiniteSemisimpleCategory D] (X : C × D) (S : SimpleClasses C) :
    simpleMultiplicities X (SimpleClasses.prodEquiv C D (Sum.inl S)) =
      simpleMultiplicities X.1 S := by
  let _ := Abelian.hasFiniteBiproducts (C := C); let _ := Abelian.hasFiniteBiproducts (C := D)
  let _ := Abelian.hasFiniteBiproducts (C := C × D)
  obtain ⟨ι, hι, f, hf, hbf, ⟨e₁⟩⟩ :=
    IsFiniteSemisimpleCategory.exists_biproduct_simples X.1
  obtain ⟨κ, hκ, g, hg, hbg, ⟨e₂⟩⟩ :=
    IsFiniteSemisimpleCategory.exists_biproduct_simples X.2
  let _ := hι; let _ := hf; let _ := hbf; let _ := hκ; let _ := hg; let _ := hbg
  let L := _root_.CategoryTheory.Prod.sectL C (0 : D)
  let R := _root_.CategoryTheory.Prod.sectR (0 : C) D
  rw [simpleMultiplicities_eq_of_iso (CategoryTheory.prod.biprodComponentsIso X).symm,
    simpleMultiplicities_biprod, add_apply]
  change simpleMultiplicities (L.obj X.1) (SimpleClasses.prodEquiv C D (Sum.inl S)) +
      simpleMultiplicities (R.obj X.2) (SimpleClasses.prodEquiv C D (Sum.inl S)) =
    simpleMultiplicities X.1 S
  rw [simpleMultiplicities_apply_eq_card (fun i ↦ (f i, (0 : D)))
      (L.mapIso e₁ ≪≫ L.mapBiproduct f),
    simpleMultiplicities_apply_eq_card (fun j ↦ ((0 : C), g j))
      (R.mapIso e₂ ≪≫ R.mapBiproduct g),
    simpleMultiplicities_apply_eq_card f e₁]
  simp_rw [← SimpleClasses.prodEquiv_inl_classOf, ← SimpleClasses.prodEquiv_inr_classOf,
    (SimpleClasses.prodEquiv C D).injective.eq_iff, Sum.inl.injEq, reduceCtorEq]; simp

/-- Right-component multiplicity formula in a product of finite semisimple abelian categories. -/
@[grind =] theorem simpleMultiplicities_prod_inr [IsFiniteSemisimpleCategory C]
    [IsFiniteSemisimpleCategory D] (X : C × D) (T : SimpleClasses D) :
    simpleMultiplicities X (SimpleClasses.prodEquiv C D (Sum.inr T)) =
      simpleMultiplicities X.2 T := by
  have := simple_obj (_root_.CategoryTheory.Prod.braiding C D).functor (((0 : C), T.repr) : C × D)
  have heq : SimpleClasses.equiv (_root_.CategoryTheory.Prod.braiding C D)
      (SimpleClasses.prodEquiv C D (Sum.inr T)) = SimpleClasses.prodEquiv D C (Sum.inl T) := by
    rw [SimpleClasses.prodEquiv_inr, SimpleClasses.prodEquiv_inl, SimpleClasses.equiv_apply_classOf]
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).2 ⟨Iso.refl _⟩
  rw [← simpleMultiplicities_map_equivalence_apply (_root_.CategoryTheory.Prod.braiding C D) X
    (SimpleClasses.prodEquiv C D (Sum.inr T)), heq]
  exact simpleMultiplicities_prod_inl ((_root_.CategoryTheory.Prod.braiding C D).functor.obj X) T

/-- The multiplicity of `classOf (A, 0)` in `X : C × D` equals the multiplicity of `classOf A` in
`X.1`. -/
@[simp, grind =] theorem simpleMultiplicities_prod_classOf_left [IsFiniteSemisimpleCategory C]
    [IsFiniteSemisimpleCategory D] (X : C × D) (A : C) [Simple A] :
    simpleMultiplicities X (SimpleClasses.classOf ((A, (0 : D)) : C × D)) =
      simpleMultiplicities X.1 (SimpleClasses.classOf A) := by
  rw [← SimpleClasses.prodEquiv_inl_classOf, simpleMultiplicities_prod_inl]

/-- The multiplicity of `classOf (0, B)` in `X : C × D` equals the multiplicity of `classOf B` in
`X.2`. -/
@[simp, grind =] theorem simpleMultiplicities_prod_classOf_right [IsFiniteSemisimpleCategory C]
    [IsFiniteSemisimpleCategory D] (X : C × D) (B : D) [Simple B] :
    simpleMultiplicities X (SimpleClasses.classOf (((0 : C), B) : C × D)) =
      simpleMultiplicities X.2 (SimpleClasses.classOf B) := by
  rw [← SimpleClasses.prodEquiv_inr_classOf, simpleMultiplicities_prod_inr]

end AbelianProd
end ProductSemisimple
end TauCeti
