module

public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels

import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Strict Morphisms, Normal Morphism Calculus, and Semi-Abelian Equivalences

This module develops the calculus of normal monomorphisms, normal epimorphisms, strict morphisms,
semi-stable kernels and cokernels, Rump's equivalent characterizations of one- and two-sided
semi-abelian categories, and the Kopylov--Wegner bicartesianness and permanence theorems in
preabelian categories under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

All public declarations below live in `namespace PaperLib.CategoryTheory.Preabelian`:

- `kernelOpIso`, `cokernelOpIso`, `imageOpIso`, `coimageOpIso`: opposite canonical isomorphisms
  for kernels, cokernels, images, and coimages.
- `IsStrictMorphism`, `IsSemiStableKernel`, `IsSemiStableCokernel`: strict morphisms and
  semi-stable kernels and cokernels.
- `coimageIsoOfNormalEpiMonoFactorisation`, `imageIsoOfEpiNormalMonoFactorisation`,
  `kernelIsoOfIsPullback`, `cokernelIsoOfIsPushout`, `imageCompNormalMonoIso`,
  `coimageNormalEpiCompIso`: canonical uniqueness and transport isomorphisms for factorizations,
  pullbacks, pushouts, and normal compositions.

## Main results

All public declarations below live in `namespace PaperLib.CategoryTheory.Preabelian`:

- `coimageImageComparison_op`, `nonempty_normalMono_op_iff`, `nonempty_normalEpi_op_iff`,
  `isStrictMorphism_op_iff`, `isSemiStableKernel_iff_isSemiStableCokernel_op`,
  `isSemiStableCokernel_iff_isSemiStableKernel_op`: opposite duality laws.
- `nonempty_abelian_of_forall_isStrictMorphism`,
  `isNormalMonoCategory_and_isNormalEpiCategory_iff_forall_isStrictMorphism`,
  `nonempty_abelian_iff_forall_isStrictMorphism`: abelianity via universal strictness.
- `isStrictMorphism_iff_exists_normalEpi_normalMono`, `mono_factorThruCoimage`,
  `epi_factorThruImage`, `isRightSemiAbelian_iff_forall_epi_coimageImageComparison`,
  `isLeftSemiAbelian_iff_forall_mono_coimageImageComparison`,
  `isSemiAbelian_iff_forall_bimorphism_coimageImageComparison`,
  `isLeftSemiAbelian_iff_exists_normalEpi_mono`,
  `isRightSemiAbelian_iff_exists_epi_normalMono`: Rump's semi-abelian equivalences.
- `nonempty_normalMono_comp`, `nonempty_normalEpi_comp`,
  `isPullback_of_isPushout_of_normalMono`, `isPushout_of_isPullback_of_normalEpi`,
  `IsSemiStableKernel.of_comp_normalMono`, `IsSemiStableCokernel.of_normalEpi_comp`,
  `IsStrictMorphism.of_comp_normalMono`, `IsStrictMorphism.of_normalEpi_comp`,
  `IsSemiStableKernel.of_isRightQuasiAbelian`, `IsSemiStableCokernel.of_isLeftQuasiAbelian`:
  Kopylov--Wegner composition, bicartesianness, and permanence theorems.

## References

* J.-P. Schneiders, *Quasi-abelian categories and sheaves*, Mémoires de la Société Mathématique de
  France **76** (1999), doi:10.24033/msmf.389.
* W. Rump, *Almost abelian categories*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques **42** (2001), 163–225.
* Ya. A. Kopylov and S.-A. Wegner, *On the notion of a semi-abelian category in the sense of
  Palamodov*, Applied Categorical Structures **20** (2012), 531–541,
  doi:10.1007/s10485-011-9249-0.
* Yaroslav Kopylov, Max Zinchenko, *Some remarks about integral categories*, arXiv:2606.21248
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

namespace CategoryTheory.Preabelian

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite
open scoped ZeroObject

universe v u

/-! ### Opposite canonical isomorphisms and normal morphism duality -/

section OppositeIsos

variable {C : Type u} [Category.{v} C]

/-- A morphism in a category with zero morphisms is a normal epimorphism if and only if its
opposite morphism is a normal monomorphism. -/
theorem nonempty_normalMono_op_iff [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) :
    Nonempty (NormalMono f.op) ↔ Nonempty (NormalEpi f) :=
  ⟨fun ⟨hf⟩ ↦ ⟨{
    W := hf.Z.unop
    g := hf.g.unop
    w := Quiver.Hom.op_inj (by simpa using hf.w)
    isColimit := KernelFork.IsLimit.ofιUnop f.op hf.w hf.isLimit }⟩,
   fun ⟨hf⟩ ↦ ⟨normalMonoOfNormalEpiUnop f.op hf⟩⟩

/-- A morphism in a category with zero morphisms is a normal monomorphism if and only if its
opposite morphism is a normal epimorphism. -/
theorem nonempty_normalEpi_op_iff [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) :
    Nonempty (NormalEpi f.op) ↔ Nonempty (NormalMono f) :=
  ⟨fun ⟨hf⟩ ↦ ⟨{
    Z := hf.W.unop
    g := hf.g.unop
    w := Quiver.Hom.op_inj (by simpa using hf.w)
    isLimit := CokernelCofork.IsColimit.ofπUnop f.op hf.w hf.isColimit }⟩,
   fun ⟨hf⟩ ↦ ⟨normalEpiOfNormalMonoUnop f.op hf⟩⟩

variable [Preadditive C] [IsPreabelian C] {X Y : C} (f : X ⟶ Y)

/-- Canonical isomorphism identifying `kernel f.op` with `op (cokernel f)`. -/
@[expose] def kernelOpIso : kernel f.op ≅ op (cokernel f) :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel f.op)
    (CokernelCofork.IsColimit.ofπOp (cokernel.π f) (cokernel.condition f) (cokernelIsCokernel f))

/-- Compatibility of `(kernelOpIso f).inv` with `kernel.ι f.op` and `(cokernel.π f).op`. -/
@[reassoc (attr := simp)]
theorem kernelOpIso_inv_comp_kernel_ι :
    (kernelOpIso f).inv ≫ kernel.ι f.op = (cokernel.π f).op :=
  IsLimit.conePointUniqueUpToIso_inv_comp (kernelIsKernel f.op) _ WalkingParallelPair.zero

/-- Compatibility of `(kernelOpIso f).hom` with `(cokernel.π f).op` and `kernel.ι f.op`. -/
@[reassoc (attr := simp)]
theorem kernelOpIso_hom_comp_op_cokernel_π :
    (kernelOpIso f).hom ≫ (cokernel.π f).op = kernel.ι f.op :=
  IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel f.op) _ WalkingParallelPair.zero

/-- Canonical isomorphism identifying `cokernel f.op` with `op (kernel f)`. -/
@[expose] def cokernelOpIso : cokernel f.op ≅ op (kernel f) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f.op)
    (KernelFork.IsLimit.ofιOp (kernel.ι f) (kernel.condition f) (kernelIsKernel f))

/-- Compatibility of `cokernel.π f.op` and `(cokernelOpIso f).hom` with `(kernel.ι f).op`. -/
@[reassoc (attr := simp)]
theorem cokernel_π_comp_cokernelOpIso_hom :
    cokernel.π f.op ≫ (cokernelOpIso f).hom = (kernel.ι f).op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f.op) _ WalkingParallelPair.one

/-- Compatibility of `(kernel.ι f).op` and `(cokernelOpIso f).inv` with `cokernel.π f.op`. -/
@[reassoc (attr := simp)]
theorem op_kernel_ι_comp_cokernelOpIso_inv :
    (kernel.ι f).op ≫ (cokernelOpIso f).inv = cokernel.π f.op := by
  rw [Iso.comp_inv_eq, cokernel_π_comp_cokernelOpIso_hom]

/-- Canonical isomorphism identifying `Abelian.image f.op` with `op (Abelian.coimage f)`. -/
@[expose] def imageOpIso : Abelian.image f.op ≅ op (Abelian.coimage f) :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel (cokernel.π f.op)) <|
    KernelFork.isLimitOfIsLimitOfIff'
      (CokernelCofork.IsColimit.ofπOp (Abelian.coimage.π f) (cokernel.condition (kernel.ι f))
        (cokernelIsCokernel (kernel.ι f)))
      (cokernel.π f.op) fun _ _ ↦ by
        rw [← op_kernel_ι_comp_cokernelOpIso_inv, ← Category.assoc]
        exact ⟨fun h ↦ by rw [h, zero_comp], fun h ↦
          (cancel_mono (cokernelOpIso f).inv).mp (by simpa using h)⟩

/-- Compatibility of `(imageOpIso f).inv` with `Abelian.image.ι f.op`. -/
@[reassoc (attr := simp)]
theorem imageOpIso_inv_comp_image_ι :
    (imageOpIso f).inv ≫ Abelian.image.ι f.op = (Abelian.coimage.π f).op :=
  IsLimit.conePointUniqueUpToIso_inv_comp (kernelIsKernel (cokernel.π f.op)) _
    WalkingParallelPair.zero

/-- Compatibility of `(imageOpIso f).hom` with `(Abelian.coimage.π f).op`. -/
@[reassoc (attr := simp)]
theorem imageOpIso_hom_comp_op_coimage_π :
    (imageOpIso f).hom ≫ (Abelian.coimage.π f).op = Abelian.image.ι f.op :=
  IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel (cokernel.π f.op)) _
    WalkingParallelPair.zero

/-- Canonical isomorphism identifying `Abelian.coimage f.op` with `op (Abelian.image f)`. -/
@[expose] def coimageOpIso : Abelian.coimage f.op ≅ op (Abelian.image f) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι f.op)) <|
    CokernelCofork.isColimitOfIsColimitOfIff'
      (KernelFork.IsLimit.ofιOp (Abelian.image.ι f) (kernel.condition (cokernel.π f))
        (kernelIsKernel (cokernel.π f)))
      (kernel.ι f.op) fun _ _ ↦ by
        rw [← kernelOpIso_hom_comp_op_cokernel_π, Category.assoc]
        exact ⟨fun h ↦ by rw [h, comp_zero], fun h ↦
          (cancel_epi (kernelOpIso f).hom).mp (by simpa using h)⟩

/-- Compatibility of `Abelian.coimage.π f.op` and `(coimageOpIso f).hom`. -/
@[reassoc (attr := simp)]
theorem coimage_π_comp_coimageOpIso_hom :
    Abelian.coimage.π f.op ≫ (coimageOpIso f).hom = (Abelian.image.ι f).op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (kernel.ι f.op)) _
    WalkingParallelPair.one

/-- Compatibility of `(Abelian.image.ι f).op` and `(coimageOpIso f).inv`. -/
@[reassoc (attr := simp)]
theorem op_image_ι_comp_coimageOpIso_inv :
    (Abelian.image.ι f).op ≫ (coimageOpIso f).inv = Abelian.coimage.π f.op := by
  rw [Iso.comp_inv_eq, coimage_π_comp_coimageOpIso_hom]

/-- The coimage--image comparison of `f.op` is conjugate under `coimageOpIso` and `imageOpIso` to
the opposite of the coimage--image comparison of `f`. -/
theorem coimageImageComparison_op :
    Abelian.coimageImageComparison f.op =
      (coimageOpIso f).hom ≫ (Abelian.coimageImageComparison f).op ≫ (imageOpIso f).inv := by
  rw [← cancel_epi (Abelian.coimage.π f.op), ← cancel_mono (Abelian.image.ι f.op)]
  simp only [Category.assoc, Abelian.coimage_image_factorisation,
    coimage_π_comp_coimageOpIso_hom_assoc, imageOpIso_inv_comp_image_ι]
  rw [← op_comp, ← op_comp, Category.assoc, Abelian.coimage_image_factorisation]

end OppositeIsos

/-! ### Strict morphisms, semi-stable kernels and cokernels, and abelianity -/

section StrictAndSemiStable

variable {C : Type u} [Category.{v} C]

/-- A morphism `f` in a preabelian category is strict if its canonical coimage--image comparison
morphism `Abelian.coimageImageComparison f` is an isomorphism. -/
def IsStrictMorphism [Preadditive C] [IsPreabelian C] {X Y : C} (f : X ⟶ Y) : Prop :=
  IsIso (Abelian.coimageImageComparison f)

/-- Characterization of `IsStrictMorphism`. -/
@[grind =]
theorem isStrictMorphism_iff [Preadditive C] [IsPreabelian C] {X Y : C} (f : X ⟶ Y) :
    IsStrictMorphism f ↔ IsIso (Abelian.coimageImageComparison f) := Iff.rfl

/-- Definitional equality for `IsStrictMorphism`. -/
theorem isStrictMorphism_def [Preadditive C] [IsPreabelian C] {X Y : C} (f : X ⟶ Y) :
    IsStrictMorphism f = IsIso (Abelian.coimageImageComparison f) :=
  propext (isStrictMorphism_iff f)

/-- A morphism in a preabelian category is strict if and only if its opposite morphism is
strict. -/
theorem isStrictMorphism_op_iff [Preadditive C] [IsPreabelian C] {X Y : C} (f : X ⟶ Y) :
    IsStrictMorphism f.op ↔ IsStrictMorphism f := by
  rw [isStrictMorphism_iff, isStrictMorphism_iff, coimageImageComparison_op]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : IsIso ((Abelian.coimageImageComparison f).op ≫ (imageOpIso f).inv) :=
    IsIso.of_isIso_comp_left (coimageOpIso f).hom _
  have : IsIso (Abelian.coimageImageComparison f).op :=
    IsIso.of_isIso_comp_right _ (imageOpIso f).inv
  exact isIso_of_op _

/-- A morphism `f` is a semi-stable kernel if it is a normal monomorphism and every pushout of `f`
is again a normal monomorphism. -/
def IsSemiStableKernel [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Nonempty (NormalMono f) ∧
    ∀ {Z P : C} {g : X ⟶ Z} {f' : Z ⟶ P} {g' : Y ⟶ P},
      CategoryTheory.IsPushout f g g' f' → Nonempty (NormalMono f')

/-- Characterization of `IsSemiStableKernel`. -/
@[grind =]
theorem isSemiStableKernel_iff [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) :
    IsSemiStableKernel f ↔ Nonempty (NormalMono f) ∧
      ∀ {Z P : C} {g : X ⟶ Z} {f' : Z ⟶ P} {g' : Y ⟶ P},
        CategoryTheory.IsPushout f g g' f' → Nonempty (NormalMono f') := Iff.rfl

/-- Definitional equality for `IsSemiStableKernel`. -/
theorem isSemiStableKernel_def [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) :
    IsSemiStableKernel f = (Nonempty (NormalMono f) ∧
      ∀ {Z P : C} {g : X ⟶ Z} {f' : Z ⟶ P} {g' : Y ⟶ P},
        CategoryTheory.IsPushout f g g' f' → Nonempty (NormalMono f')) :=
  propext (isSemiStableKernel_iff f)

/-- Every pushout of a semi-stable kernel is again a semi-stable kernel. -/
theorem IsSemiStableKernel.of_isPushout [HasZeroMorphisms C] {X Y Z P : C} {f : X ⟶ Y}
    {g : X ⟶ Z} {g' : Y ⟶ P} {f' : Z ⟶ P} (hf : IsSemiStableKernel f)
    (sq : CategoryTheory.IsPushout f g g' f') : IsSemiStableKernel f' :=
  ⟨hf.2 sq, fun sq₂ ↦ hf.2 (sq.paste_vert sq₂)⟩

/-- A morphism `f` is a semi-stable cokernel if it is a normal epimorphism and every pullback of
`f` is again a normal epimorphism. -/
def IsSemiStableCokernel [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Nonempty (NormalEpi f) ∧
    ∀ {Z P : C} {g : Z ⟶ Y} {f' : P ⟶ Z} {g' : P ⟶ X},
      CategoryTheory.IsPullback g' f' f g → Nonempty (NormalEpi f')

/-- Characterization of `IsSemiStableCokernel`. -/
@[grind =]
theorem isSemiStableCokernel_iff [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) :
    IsSemiStableCokernel f ↔ Nonempty (NormalEpi f) ∧
      ∀ {Z P : C} {g : Z ⟶ Y} {f' : P ⟶ Z} {g' : P ⟶ X},
        CategoryTheory.IsPullback g' f' f g → Nonempty (NormalEpi f') := Iff.rfl

/-- Definitional equality for `IsSemiStableCokernel`. -/
theorem isSemiStableCokernel_def [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) :
    IsSemiStableCokernel f = (Nonempty (NormalEpi f) ∧
      ∀ {Z P : C} {g : Z ⟶ Y} {f' : P ⟶ Z} {g' : P ⟶ X},
        CategoryTheory.IsPullback g' f' f g → Nonempty (NormalEpi f')) :=
  propext (isSemiStableCokernel_iff f)

/-- Every pullback of a semi-stable cokernel is again a semi-stable cokernel. -/
theorem IsSemiStableCokernel.of_isPullback [HasZeroMorphisms C] {P X Y Z : C} {g' : P ⟶ X}
    {f' : P ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y} (hf : IsSemiStableCokernel f)
    (sq : CategoryTheory.IsPullback g' f' f g) : IsSemiStableCokernel f' :=
  ⟨hf.2 sq, fun sq₂ ↦ hf.2 (sq₂.paste_horiz sq)⟩

/-- A morphism is a semi-stable kernel if and only if its opposite is a semi-stable cokernel. -/
theorem isSemiStableKernel_iff_isSemiStableCokernel_op [HasZeroMorphisms C] {X Y : C}
    (f : X ⟶ Y) : IsSemiStableKernel f ↔ IsSemiStableCokernel f.op :=
  ⟨fun ⟨hf, hpo⟩ ↦ ⟨(nonempty_normalEpi_op_iff f).mpr hf, fun {_ _ _ f' _} sq ↦
    (nonempty_normalEpi_op_iff f'.unop).mpr (hpo sq.unop.flip)⟩,
   fun ⟨hf, hpb⟩ ↦ ⟨(nonempty_normalEpi_op_iff f).mp hf, fun {_ _ _ f' _} sq ↦
    (nonempty_normalEpi_op_iff f').mp (hpb sq.flip.op)⟩⟩

/-- A morphism is a semi-stable cokernel if and only if its opposite is a semi-stable kernel. -/
theorem isSemiStableCokernel_iff_isSemiStableKernel_op [HasZeroMorphisms C] {X Y : C}
    (f : X ⟶ Y) : IsSemiStableCokernel f ↔ IsSemiStableKernel f.op :=
  ⟨fun ⟨hf, hpb⟩ ↦ ⟨(nonempty_normalMono_op_iff f).mpr hf, fun {_ _ _ f' _} sq ↦
    (nonempty_normalMono_op_iff f'.unop).mpr (hpb sq.unop.flip)⟩,
   fun ⟨hf, hpo⟩ ↦ ⟨(nonempty_normalMono_op_iff f).mp hf, fun {_ _ _ f' _} sq ↦
    (nonempty_normalMono_op_iff f').mp (hpo sq.flip.op)⟩⟩

/-- A preabelian category in which every morphism is strict admits an abelian structure. -/
theorem nonempty_abelian_of_forall_isStrictMorphism [Preadditive C] [IsPreabelian C]
    (h : ∀ {X Y : C} (f : X ⟶ Y), IsStrictMorphism f) : Nonempty (Abelian C) :=
  have : ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := h
  ⟨Abelian.ofCoimageImageComparisonIsIso⟩

/-- A preabelian category is simultaneously a normal mono and normal epi category if and only if
every morphism is strict. -/
theorem isNormalMonoCategory_and_isNormalEpiCategory_iff_forall_isStrictMorphism [Preadditive C]
    [IsPreabelian C] :
    (IsNormalMonoCategory C ∧ IsNormalEpiCategory C) ↔
      ∀ {X Y : C} (f : X ⟶ Y), IsStrictMorphism f := by
  constructor
  · rintro ⟨_, _⟩ X Y f
    let _ : Abelian C := {}
    exact (isStrictMorphism_iff f).mpr inferInstance
  · intro h
    have : ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := h
    let hAb : Abelian C := Abelian.ofCoimageImageComparisonIsIso
    exact ⟨hAb.toIsNormalMonoCategory, hAb.toIsNormalEpiCategory⟩

/-- A preabelian category admits an abelian structure if and only if every morphism is strict. -/
theorem nonempty_abelian_iff_forall_isStrictMorphism [Preadditive C] [IsPreabelian C] :
    Nonempty (Abelian C) ↔ ∀ {X Y : C} (f : X ⟶ Y), IsStrictMorphism f := by
  refine ⟨fun ⟨hAb⟩ ↦ ?_, nonempty_abelian_of_forall_isStrictMorphism⟩
  have transportNM : ∀ {z₁ z₂ : HasZeroMorphisms C},
      @IsNormalMonoCategory C _ z₁ → @IsNormalMonoCategory C _ z₂ := by
    intro z₁ z₂ h
    cases Subsingleton.elim z₁ z₂
    exact h
  have transportNE : ∀ {z₁ z₂ : HasZeroMorphisms C},
      @IsNormalEpiCategory C _ z₁ → @IsNormalEpiCategory C _ z₂ := by
    intro z₁ z₂ h
    cases Subsingleton.elim z₁ z₂
    exact h
  have hNM : IsNormalMonoCategory C := transportNM hAb.toIsNormalMonoCategory
  have hNE : IsNormalEpiCategory C := transportNE hAb.toIsNormalEpiCategory
  exact isNormalMonoCategory_and_isNormalEpiCategory_iff_forall_isStrictMorphism.mp ⟨hNM, hNE⟩

end StrictAndSemiStable

/-! ### Normal morphism and strictness calculus -/

section NormalCalculus

variable {C : Type u} [Category.{v} C]

/-- An epimorphism that is a normal monomorphism is an isomorphism. -/
theorem isIso_of_epi_of_normalMono [HasZeroMorphisms C] {X Y : C} {f : X ⟶ Y} [Epi f]
    (hf : Nonempty (NormalMono f)) : IsIso f := by
  obtain ⟨hf⟩ := hf
  have hzero : hf.g = 0 := (cancel_epi f).mp (by rw [hf.w, comp_zero])
  exact KernelFork.IsLimit.isIso_ι _ hf.isLimit hzero

/-- A monomorphism that is a normal epimorphism is an isomorphism. -/
theorem isIso_of_mono_of_normalEpi [HasZeroMorphisms C] {X Y : C} {f : X ⟶ Y} [Mono f]
    (hf : Nonempty (NormalEpi f)) : IsIso f := by
  obtain ⟨hf⟩ := hf
  have hzero : hf.g = 0 := (cancel_mono f).mp (by rw [hf.w, zero_comp])
  exact CokernelCofork.IsColimit.isIso_π _ hf.isColimit hzero

variable [Preadditive C] [IsPreabelian C]

/-- The image inclusion `Abelian.image.ι f` is a normal monomorphism. -/
@[expose, instance_reducible]
def normalMonoImageIota {X Y : C} (f : X ⟶ Y) : NormalMono (Abelian.image.ι f) :=
  { Z := cokernel f, g := cokernel.π f, w := kernel.condition _, isLimit := kernelIsKernel _ }

/-- The coimage projection `Abelian.coimage.π f` is a normal epimorphism. -/
@[expose, instance_reducible]
def normalEpiCoimagePi {X Y : C} (f : X ⟶ Y) : NormalEpi (Abelian.coimage.π f) :=
  { W := kernel f, g := kernel.ι f, w := cokernel.condition _, isColimit := cokernelIsCokernel _ }

/-- Every identity morphism in a preabelian category is a normal monomorphism. -/
@[expose, instance_reducible]
def normalMonoId (X : C) : NormalMono (𝟙 X) :=
  { Z := 0, g := (0 : X ⟶ 0), w := by simp
    isLimit := KernelFork.IsLimit.ofId (0 : X ⟶ 0) rfl }

/-- Every identity morphism in a preabelian category is a normal epimorphism. -/
@[expose, instance_reducible]
def normalEpiId (X : C) : NormalEpi (𝟙 X) :=
  { W := 0, g := (0 : (0 : C) ⟶ X), w := by simp
    isColimit := CokernelCofork.IsColimit.ofId (0 : (0 : C) ⟶ X) rfl }

/-- A morphism in a preabelian category is a normal monomorphism if and only if it is a kernel of
its own cokernel. -/
theorem nonempty_normalMono_iff_isLimit_kernelFork_cokernel {X Y : C} (f : X ⟶ Y) :
    Nonempty (NormalMono f) ↔ Nonempty (IsLimit (KernelFork.ofι f (cokernel.condition f))) :=
  ⟨fun ⟨hf⟩ ↦ ⟨isKernelOfComp (cokernel.desc f hf.g hf.w) hf.g hf.isLimit (cokernel.condition f)
      (cokernel.π_desc f hf.g hf.w)⟩,
   fun ⟨hl⟩ ↦ ⟨{ Z := cokernel f, g := cokernel.π f, w := cokernel.condition f, isLimit := hl }⟩⟩

/-- A morphism in a preabelian category is a normal monomorphism if and only if
`Abelian.factorThruImage f` is an isomorphism. -/
theorem nonempty_normalMono_iff_isIso_factorThruImage {X Y : C} (f : X ⟶ Y) :
    Nonempty (NormalMono f) ↔ IsIso (Abelian.factorThruImage f) := by
  rw [nonempty_normalMono_iff_isLimit_kernelFork_cokernel]
  refine ⟨fun ⟨hl⟩ ↦ ?_, fun _ ↦ ⟨IsLimit.ofIsoLimit (kernelIsKernel (cokernel.π f))
    (Fork.ext (asIso (Abelian.factorThruImage f)).symm (by simp))⟩⟩
  let e := IsLimit.conePointUniqueUpToIso hl (kernelIsKernel (cokernel.π f))
  have he : Abelian.factorThruImage f = e.hom := by
    rw [← cancel_mono (Abelian.image.ι f)]
    have h1 : e.hom ≫ Abelian.image.ι f = f :=
      IsLimit.conePointUniqueUpToIso_hom_comp hl (kernelIsKernel (cokernel.π f))
        WalkingParallelPair.zero
    rw [Abelian.image.fac, h1]
  rw [he]
  infer_instance

/-- A morphism in a preabelian category is a normal epimorphism if and only if it is a cokernel of
its own kernel. -/
theorem nonempty_normalEpi_iff_isColimit_cokernelCofork_kernel {X Y : C} (f : X ⟶ Y) :
    Nonempty (NormalEpi f) ↔ Nonempty (IsColimit (CokernelCofork.ofπ f (kernel.condition f))) :=
  ⟨fun ⟨hf⟩ ↦ ⟨isCokernelOfComp (kernel.lift f hf.g hf.w) hf.g hf.isColimit (kernel.condition f)
      (kernel.lift_ι f hf.g hf.w)⟩,
   fun ⟨hc⟩ ↦ ⟨{ W := kernel f, g := kernel.ι f, w := kernel.condition f, isColimit := hc }⟩⟩

/-- A morphism in a preabelian category is a normal epimorphism if and only if
`Abelian.factorThruCoimage f` is an isomorphism. -/
theorem nonempty_normalEpi_iff_isIso_factorThruCoimage {X Y : C} (f : X ⟶ Y) :
    Nonempty (NormalEpi f) ↔ IsIso (Abelian.factorThruCoimage f) := by
  rw [nonempty_normalEpi_iff_isColimit_cokernelCofork_kernel]
  refine ⟨fun ⟨hc⟩ ↦ ?_, fun _ ↦ ⟨IsColimit.ofIsoColimit (cokernelIsCokernel (kernel.ι f))
    (Cofork.ext (asIso (Abelian.factorThruCoimage f)) (by simp))⟩⟩
  let e := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι f)) hc
  have he : Abelian.factorThruCoimage f = e.hom := by
    rw [← cancel_epi (Abelian.coimage.π f)]
    have h1 : Abelian.coimage.π f ≫ e.hom = f :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (kernel.ι f)) hc
        WalkingParallelPair.one
    rw [Abelian.coimage.fac, h1]
  rw [he]
  infer_instance

/-- If `f = f₀ ≫ f₁` with `f₀` a normal epimorphism and `f₁` a monomorphism, then `f₀` is a
cokernel of `kernel.ι f`. -/
@[expose] def isColimitOfNormalEpiCompMono {X I Y : C} {f : X ⟶ Y} (f₀ : X ⟶ I) (f₁ : I ⟶ Y)
    (hf₀ : NormalEpi f₀) [Mono f₁] (hfac : f₀ ≫ f₁ = f) :
    IsColimit (CokernelCofork.ofπ (f := kernel.ι f) f₀ (by
      rw [← cancel_mono f₁, Category.assoc, hfac, kernel.condition, zero_comp])) := by
  have hk : IsLimit (KernelFork.ofι (kernel.ι f) (by
      rw [← cancel_mono f₁, Category.assoc, hfac, kernel.condition, zero_comp]) :
      KernelFork f₀) :=
    isKernelOfComp f₁ f (kernelIsKernel f) _ hfac
  have hc0 := ((nonempty_normalEpi_iff_isColimit_cokernelCofork_kernel f₀).mp ⟨hf₀⟩).some
  let e := IsLimit.conePointUniqueUpToIso hk (kernelIsKernel f₀)
  refine CokernelCofork.isColimitOfIsColimitOfIff' hc0 (kernel.ι f) fun _ _ ↦ ?_
  have he : e.hom ≫ kernel.ι f₀ = kernel.ι f :=
    IsLimit.conePointUniqueUpToIso_hom_comp hk (kernelIsKernel f₀) WalkingParallelPair.zero
  rw [← he, Category.assoc]
  exact ⟨fun h ↦ by rw [h, comp_zero], fun h ↦ (cancel_epi e.hom).mp (by simpa using h)⟩

/-- If `f = f₀ ≫ f₁` with `f₀` an epimorphism and `f₁` a normal monomorphism, then `f₁` is a
kernel of `cokernel.π f`. -/
@[expose] def isLimitOfEpiCompNormalMono {X I Y : C} {f : X ⟶ Y} (f₀ : X ⟶ I) (f₁ : I ⟶ Y)
    [Epi f₀] (hf₁ : NormalMono f₁) (hfac : f₀ ≫ f₁ = f) :
    IsLimit (KernelFork.ofι (f := cokernel.π f) f₁ (by
      rw [← cancel_epi f₀, ← Category.assoc, hfac, cokernel.condition, comp_zero])) := by
  have hc : IsColimit (CokernelCofork.ofπ (cokernel.π f) (by
      rw [← cancel_epi f₀, ← Category.assoc, hfac, cokernel.condition, comp_zero]) :
      CokernelCofork f₁) :=
    isCokernelOfComp f₀ f (cokernelIsCokernel f) _ hfac
  have hk1 := ((nonempty_normalMono_iff_isLimit_kernelFork_cokernel f₁).mp ⟨hf₁⟩).some
  let e := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f₁) hc
  refine KernelFork.isLimitOfIsLimitOfIff' hk1 (cokernel.π f) fun _ _ ↦ ?_
  have he : cokernel.π f₁ ≫ e.hom = cokernel.π f :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f₁) hc WalkingParallelPair.one
  rw [← he, ← Category.assoc]
  exact ⟨fun h ↦ by rw [h, zero_comp], fun h ↦ (cancel_mono e.hom).mp (by simpa using h)⟩

/-- Canonical isomorphism `Abelian.coimage f ≅ I` for any factorization `f = f₀ ≫ f₁` with `f₀` a
normal epimorphism and `f₁` a monomorphism. -/
@[expose] def coimageIsoOfNormalEpiMonoFactorisation {X I Y : C} {f : X ⟶ Y} (f₀ : X ⟶ I)
    (f₁ : I ⟶ Y) (hf₀ : NormalEpi f₀) [Mono f₁] (hfac : f₀ ≫ f₁ = f) : Abelian.coimage f ≅ I :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (isColimitOfNormalEpiCompMono f₀ f₁ hf₀ hfac)

/-- Compatibility of `Abelian.coimage.π f` with `coimageIsoOfNormalEpiMonoFactorisation`. -/
@[reassoc (attr := simp)]
theorem coimage_π_comp_coimageIsoOfNormalEpiMonoFactorisation_hom {X I Y : C} {f : X ⟶ Y}
    (f₀ : X ⟶ I) (f₁ : I ⟶ Y) (hf₀ : NormalEpi f₀) [Mono f₁] (hfac : f₀ ≫ f₁ = f) :
    Abelian.coimage.π f ≫ (coimageIsoOfNormalEpiMonoFactorisation f₀ f₁ hf₀ hfac).hom = f₀ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (isColimitOfNormalEpiCompMono f₀ f₁ hf₀ hfac) WalkingParallelPair.one

/-- Canonical isomorphism `I ≅ Abelian.image f` for any factorization `f = f₀ ≫ f₁` with `f₀` an
epimorphism and `f₁` a normal monomorphism. -/
@[expose] def imageIsoOfEpiNormalMonoFactorisation {X I Y : C} {f : X ⟶ Y} (f₀ : X ⟶ I)
    (f₁ : I ⟶ Y) [Epi f₀] (hf₁ : NormalMono f₁) (hfac : f₀ ≫ f₁ = f) : I ≅ Abelian.image f :=
  IsLimit.conePointUniqueUpToIso (isLimitOfEpiCompNormalMono f₀ f₁ hf₁ hfac)
    (limit.isLimit _)

/-- Compatibility of `imageIsoOfEpiNormalMonoFactorisation` with `Abelian.image.ι f`. -/
@[reassoc (attr := simp)]
theorem imageIsoOfEpiNormalMonoFactorisation_hom_comp_image_ι {X I Y : C} {f : X ⟶ Y}
    (f₀ : X ⟶ I) (f₁ : I ⟶ Y) [Epi f₀] (hf₁ : NormalMono f₁) (hfac : f₀ ≫ f₁ = f) :
    (imageIsoOfEpiNormalMonoFactorisation f₀ f₁ hf₁ hfac).hom ≫ Abelian.image.ι f = f₁ :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitOfEpiCompNormalMono f₀ f₁ hf₁ hfac)
    (limit.isLimit _) WalkingParallelPair.zero

/-- A morphism `f` in a preabelian category is strict if and only if it admits a factorization
`f = f₀ ≫ f₁` with `f₀` a normal epimorphism and `f₁` a normal monomorphism. -/
theorem isStrictMorphism_iff_exists_normalEpi_normalMono {X Y : C} (f : X ⟶ Y) :
    IsStrictMorphism f ↔
      ∃ (I : C) (f₀ : X ⟶ I) (f₁ : I ⟶ Y),
        Nonempty (NormalEpi f₀) ∧ Nonempty (NormalMono f₁) ∧ f₀ ≫ f₁ = f := by
  constructor
  · intro hf
    rw [isStrictMorphism_iff] at hf
    refine ⟨Abelian.image f, Abelian.coimage.π f ≫ Abelian.coimageImageComparison f,
      Abelian.image.ι f, ?_, ⟨normalMonoImageIota f⟩, by simp⟩
    exact ⟨NormalEpi.ofArrowIso (normalEpiCoimagePi f)
      (Arrow.isoMk (Iso.refl X) (asIso (Abelian.coimageImageComparison f)) (by simp))⟩
  · rintro ⟨I, f₀, f₁, ⟨hf₀⟩, ⟨hf₁⟩, hfac⟩
    let e₀ := coimageIsoOfNormalEpiMonoFactorisation f₀ f₁ hf₀ hfac
    let e₁ := imageIsoOfEpiNormalMonoFactorisation f₀ f₁ hf₁ hfac
    have hcmp : Abelian.coimageImageComparison f = e₀.hom ≫ e₁.hom := by
      rw [← cancel_epi (Abelian.coimage.π f), ← cancel_mono (Abelian.image.ι f)]
      simp [e₀, e₁, hfac]
    rw [isStrictMorphism_iff, hcmp]
    infer_instance

/-- Every isomorphism in a preabelian category is strict. -/
theorem IsStrictMorphism.of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsStrictMorphism f := by
  rw [isStrictMorphism_iff_exists_normalEpi_normalMono]
  exact ⟨Y, f, 𝟙 Y, ⟨NormalEpi.ofArrowIso (normalEpiId X)
    (Arrow.isoMk (Iso.refl X) (asIso f) (by simp))⟩, ⟨normalMonoId Y⟩, Category.comp_id f⟩

/-- Every normal monomorphism in a preabelian category is strict. -/
theorem IsStrictMorphism.of_normalMono {X Y : C} {f : X ⟶ Y}
    (hf : Nonempty (NormalMono f)) : IsStrictMorphism f :=
  (isStrictMorphism_iff_exists_normalEpi_normalMono f).mpr
    ⟨X, 𝟙 X, f, ⟨normalEpiId X⟩, hf, Category.id_comp f⟩

/-- Every normal epimorphism in a preabelian category is strict. -/
theorem IsStrictMorphism.of_normalEpi {X Y : C} {f : X ⟶ Y}
    (hf : Nonempty (NormalEpi f)) : IsStrictMorphism f :=
  (isStrictMorphism_iff_exists_normalEpi_normalMono f).mpr
    ⟨Y, f, 𝟙 Y, hf, ⟨normalMonoId Y⟩, Category.comp_id f⟩

/-- Strictness is invariant under isomorphisms of arrows. -/
theorem IsStrictMorphism.of_arrowIso {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : IsStrictMorphism f) (e : Arrow.mk f ≅ Arrow.mk f') : IsStrictMorphism f' := by
  rw [isStrictMorphism_iff_exists_normalEpi_normalMono] at hf ⊢
  rcases hf with ⟨I, f₀, f₁, ⟨hf₀⟩, ⟨hf₁⟩, hfac⟩
  refine ⟨I, e.inv.left ≫ f₀, f₁ ≫ e.hom.right,
    ⟨NormalEpi.ofArrowIso hf₀
      (Arrow.isoMk (Arrow.leftFunc.mapIso e) (Iso.refl I) (by simp))⟩,
    ⟨NormalMono.ofArrowIso hf₁
      (Arrow.isoMk (Iso.refl I) (Arrow.rightFunc.mapIso e) (by simp))⟩,
    ?_⟩
  have hw := Arrow.w e.hom
  dsimp at hw
  have hli : e.inv.left ≫ e.hom.left = 𝟙 X' := congrArg CommaMorphism.left e.inv_hom_id
  rw [Category.assoc, ← Category.assoc f₀, hfac, ← hw, ← Category.assoc, hli, Category.id_comp]

/-- In a pullback square `IsPullback pE pG f t`, `kernel.ι pG ≫ pE` is a kernel of `f`. -/
@[expose] def isLimitKernelForkOfIsPullback {P E G F : C} {pE : P ⟶ E} {pG : P ⟶ G} {f : E ⟶ F}
    {t : G ⟶ F} (sq : CategoryTheory.IsPullback pE pG f t) :
    IsLimit (KernelFork.ofι (f := f) (kernel.ι pG ≫ pE)
      (by rw [Category.assoc, sq.w, kernel.condition_assoc, zero_comp])) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} u hu ↦ kernel.lift pG (sq.lift u 0 (by simpa using hu)) (by simp))
    (fun _ _ ↦ by simp)
    (fun _ _ _ hm ↦ by
      rw [← cancel_mono (kernel.ι pG)]
      exact sq.hom_ext (by simpa [Category.assoc] using hm) (by simp))

/-- Canonical isomorphism `kernel pG ≅ kernel f` for a pullback square `IsPullback pE pG f t`. -/
@[expose] def kernelIsoOfIsPullback {P E G F : C} {pE : P ⟶ E} {pG : P ⟶ G} {f : E ⟶ F}
    {t : G ⟶ F} (sq : CategoryTheory.IsPullback pE pG f t) : kernel pG ≅ kernel f :=
  IsLimit.conePointUniqueUpToIso (isLimitKernelForkOfIsPullback sq) (limit.isLimit _)

/-- Compatibility of `kernelIsoOfIsPullback` with `kernel.ι`. -/
@[reassoc (attr := simp)]
theorem kernelIsoOfIsPullback_hom_comp_ι {P E G F : C} {pE : P ⟶ E} {pG : P ⟶ G} {f : E ⟶ F}
    {t : G ⟶ F} (sq : CategoryTheory.IsPullback pE pG f t) :
    (kernelIsoOfIsPullback sq).hom ≫ kernel.ι f = kernel.ι pG ≫ pE :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitKernelForkOfIsPullback sq) (limit.isLimit _)
    WalkingParallelPair.zero

/-- In a pushout square `IsPushout g s sF sG`, `sF ≫ cokernel.π sG` is a cokernel of `g`. -/
@[expose] def isColimitCokernelCoforkOfIsPushout {E F G S : C} {g : E ⟶ F} {s : E ⟶ G}
    {sF : F ⟶ S} {sG : G ⟶ S} (sq : CategoryTheory.IsPushout g s sF sG) :
    IsColimit (CokernelCofork.ofπ (f := g) (sF ≫ cokernel.π sG)
      (by rw [← Category.assoc, sq.w, Category.assoc, cokernel.condition, comp_zero])) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} u hu ↦ cokernel.desc sG (sq.desc u 0 (by simpa using hu)) (by simp))
    (fun _ _ ↦ by simp)
    (fun _ _ _ hm ↦ by
      rw [← cancel_epi (cokernel.π sG)]
      exact sq.hom_ext (by simpa [Category.assoc] using hm) (by simp))

/-- Canonical isomorphism `cokernel g ≅ cokernel sG` for a pushout `IsPushout g s sF sG`. -/
@[expose] def cokernelIsoOfIsPushout {E F G S : C} {g : E ⟶ F} {s : E ⟶ G} {sF : F ⟶ S}
    {sG : G ⟶ S} (sq : CategoryTheory.IsPushout g s sF sG) : cokernel g ≅ cokernel sG :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (isColimitCokernelCoforkOfIsPushout sq)

/-- Compatibility of `cokernelIsoOfIsPushout` with `cokernel.π`. -/
@[reassoc (attr := simp)]
theorem π_comp_cokernelIsoOfIsPushout_hom {E F G S : C} {g : E ⟶ F} {s : E ⟶ G} {sF : F ⟶ S}
    {sG : G ⟶ S} (sq : CategoryTheory.IsPushout g s sF sG) :
    cokernel.π g ≫ (cokernelIsoOfIsPushout sq).hom = sF ≫ cokernel.π sG :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (isColimitCokernelCoforkOfIsPushout sq) WalkingParallelPair.one

end NormalCalculus

section PullbackPushoutNormal

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a pullback square `IsPullback pE pG f t`, if `f` is a kernel of `h`, then `pG` is a kernel
of `t ≫ h`. -/
@[expose] def isLimitKernelForkSndOfIsPullback {P E G F H : C} {pE : P ⟶ E} {pG : P ⟶ G} {f : E ⟶ F}
    {t : G ⟶ F} {h : F ⟶ H} (sq : CategoryTheory.IsPullback pE pG f t) (w : f ≫ h = 0)
    (hf : IsLimit (KernelFork.ofι f w)) :
    IsLimit (KernelFork.ofι (f := t ≫ h) pG
      (by rw [← Category.assoc, ← sq.w, Category.assoc, w, comp_zero])) :=
  (normalOfIsPullbackSndOfNormal (hn := { Z := H, g := h, w := w, isLimit := hf })
    sq.w sq.isLimit).isLimit

/-- Pullbacks preserve normal monomorphisms in any category with zero morphisms. -/
theorem nonempty_normalMono_snd_of_isPullback {P E G F : C} {pE : P ⟶ E} {pG : P ⟶ G} {f : E ⟶ F}
    {t : G ⟶ F} (sq : CategoryTheory.IsPullback pE pG f t) (hf : Nonempty (NormalMono f)) :
    Nonempty (NormalMono pG) :=
  ⟨normalOfIsPullbackSndOfNormal (hn := hf.some) sq.w sq.isLimit⟩

/-- In a pushout square `IsPushout g s sF sG`, if `g` is a cokernel of `h`, then `sG` is a
cokernel of `h ≫ s`. -/
@[expose] def isColimitCokernelCoforkInrOfIsPushout {H E F G S : C} {h : H ⟶ E} {g : E ⟶ F}
    {s : E ⟶ G} {sF : F ⟶ S} {sG : G ⟶ S} (sq : CategoryTheory.IsPushout g s sF sG)
    (w : h ≫ g = 0) (hg : IsColimit (CokernelCofork.ofπ g w)) :
    IsColimit (CokernelCofork.ofπ (f := h ≫ s) sG
      (by rw [Category.assoc, ← sq.w, ← Category.assoc, w, zero_comp])) :=
  let _ : NormalEpi g := { W := H, g := h, w := w, isColimit := hg }
  (normalOfIsPushoutFstOfNormal sq.w sq.isColimit).isColimit

/-- Pushouts preserve normal epimorphisms in any category with zero morphisms. -/
theorem nonempty_normalEpi_inr_of_isPushout {E F G S : C} {g : E ⟶ F} {s : E ⟶ G} {sF : F ⟶ S}
    {sG : G ⟶ S} (sq : CategoryTheory.IsPushout g s sF sG) (hg : Nonempty (NormalEpi g)) :
    Nonempty (NormalEpi sG) :=
  have := hg.some
  ⟨normalOfIsPushoutFstOfNormal sq.w sq.isColimit⟩

end PullbackPushoutNormal

/-! ### Rump's semi-abelian equivalences and Kopylov--Wegner theorems -/

section SemiAbelianEquivalences

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsPreabelian C]

/-- In a left semi-abelian category, `Abelian.factorThruCoimage f` is a monomorphism. -/
theorem mono_factorThruCoimage [IsLeftSemiAbelian C] {X Y : C} (f : X ⟶ Y) :
    Mono (Abelian.factorThruCoimage f) := by
  have : Mono (Abelian.coimageImageComparison f) :=
    mono_coimageImageComparison_of_isLeftSemiAbelian f
  have h : Abelian.factorThruCoimage f = Abelian.coimageImageComparison f ≫ Abelian.image.ι f := by
    rw [← cancel_epi (Abelian.coimage.π f)]
    simp
  rw [h]
  exact mono_comp _ _

/-- In a right semi-abelian category, `Abelian.factorThruImage f` is an epimorphism. -/
theorem epi_factorThruImage [IsRightSemiAbelian C] {X Y : C} (f : X ⟶ Y) :
    Epi (Abelian.factorThruImage f) := by
  have : Epi (Abelian.coimageImageComparison f) :=
    epi_coimageImageComparison_of_isRightSemiAbelian f
  have h : Abelian.factorThruImage f = Abelian.coimage.π f ≫ Abelian.coimageImageComparison f := by
    rw [← cancel_mono (Abelian.image.ι f)]
    simp
  rw [h]
  exact epi_comp _ _

private theorem nonempty_normalMono_comp_of_epi_factorThruImage {X Y Z : C} {j₁ : X ⟶ Y}
    {j₂ : Y ⟶ Z} (hj₁ : Nonempty (NormalMono j₁)) (hj₂ : Nonempty (NormalMono j₂))
    (hEpi : Epi (Abelian.factorThruImage (j₁ ≫ j₂))) : Nonempty (NormalMono (j₁ ≫ j₂)) := by
  rcases hj₁ with ⟨hj₁⟩
  rcases hj₂ with ⟨hj₂⟩
  rw [nonempty_normalMono_iff_isIso_factorThruImage]
  let p := Abelian.factorThruImage (j₁ ≫ j₂)
  let ι := Abelian.image.ι (j₁ ≫ j₂)
  have hq₂ : ι ≫ hj₂.g = 0 := by
    have hw : (j₁ ≫ j₂) ≫ hj₂.g = 0 := by rw [Category.assoc, hj₂.w, comp_zero]
    rw [← cokernel.π_desc (j₁ ≫ j₂) hj₂.g hw, kernel.condition_assoc, zero_comp]
  obtain ⟨k, hk⟩ := NormalMono.lift' j₂ ι hq₂
  have hpk : p ≫ k = j₁ := by
    rw [← cancel_mono j₂, Category.assoc, hk]
    exact Abelian.image.fac (j₁ ≫ j₂)
  have hkq₁ : k ≫ hj₁.g = 0 := by rw [← cancel_epi p, ← Category.assoc, hpk, hj₁.w, comp_zero]
  obtain ⟨r, hr⟩ := NormalMono.lift' j₁ k hkq₁
  refine ⟨⟨r, ?_, ?_⟩⟩
  · rw [← cancel_mono j₁, Category.assoc, hr, hpk, Category.id_comp]
  · rw [← cancel_mono ι, Category.assoc, Abelian.image.fac (j₁ ≫ j₂), ← Category.assoc, hr, hk,
      Category.id_comp]

private theorem nonempty_normalMono_biprod_map_id {X Y Z : C} {f : X ⟶ Y} (hf : NormalMono f) :
    Nonempty (NormalMono (biprod.map f (𝟙 Z))) :=
  ⟨{ Z := hf.Z, g := biprod.fst ≫ hf.g, w := by simp [hf.w]
     isLimit := KernelFork.IsLimit.ofι _ _
      (fun {W} k hk ↦ biprod.lift (NormalMono.lift' f (k ≫ biprod.fst)
        (by simpa [Category.assoc] using hk)).val (k ≫ biprod.snd))
      (fun {W} k hk ↦ by
        apply biprod.hom_ext
        · simp [(NormalMono.lift' f (k ≫ biprod.fst)
            (by simpa [Category.assoc] using hk)).property]
        · simp)
      (fun {W} k hk m hm ↦ by
        apply biprod.hom_ext
        · rw [biprod.lift_fst, ← cancel_mono f,
            (NormalMono.lift' f (k ≫ biprod.fst)
              (by simpa [Category.assoc] using hk)).property]
          simpa [Category.assoc] using congrArg (· ≫ biprod.fst) hm
        · simpa [Category.assoc] using congrArg (· ≫ biprod.snd) hm) }⟩

private theorem nonempty_normalMono_biprodLift_of_forall_epi_factorThruImage
    (hEpi : ∀ {A B : C} (u : A ⟶ B), Epi (Abelian.factorThruImage u))
    {X Y Z : C} {f : X ⟶ Y} (g : X ⟶ Z) (hf : NormalMono f) :
    Nonempty (NormalMono (biprod.lift f g)) := by
  let α : X ⊞ Z ≅ X ⊞ Z :=
    { hom := biprod.desc (biprod.lift (𝟙 X) g) biprod.inr
      inv := biprod.desc (biprod.lift (𝟙 X) (-g)) biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext' <;> (apply biprod.hom_ext <;> simp [biprod.lift_desc])
      inv_hom_id := by
        apply biprod.hom_ext' <;> (apply biprod.hom_ext <;> simp [biprod.lift_desc]) }
  have hfac : (biprod.inl ≫ α.hom) ≫ biprod.map f (𝟙 Z) = biprod.lift f g := by
    apply biprod.hom_ext <;> simp [α]
  rw [← hfac]
  have hinl : NormalMono (biprod.inl : X ⟶ X ⊞ Z) :=
    { Z := Z, g := biprod.snd, w := by simp
      isLimit := KernelFork.IsLimit.ofι _ _ (fun k _ ↦ k ≫ biprod.fst)
        (fun _ hk ↦ by apply biprod.hom_ext <;> simp [hk])
        (fun _ _ _ hm ↦ by simpa [Category.assoc] using congrArg (· ≫ biprod.fst) hm) }
  exact nonempty_normalMono_comp_of_epi_factorThruImage
    ⟨NormalMono.ofArrowIso hinl (Arrow.isoMk (Iso.refl X) α (by simp))⟩
    (nonempty_normalMono_biprod_map_id hf) (hEpi _)

private theorem isPullback_of_isPushout_of_normalMono_of_forall_epi_factorThruImage
    (hEpi : ∀ {A B : C} (u : A ⟶ B), Epi (Abelian.factorThruImage u))
    {X Y Z P : C} {f : X ⟶ Y} {g : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (sq : CategoryTheory.IsPushout f g inl inr) (hf : Nonempty (NormalMono f)) :
    CategoryTheory.IsPullback f g inl inr := by
  have hl := ((nonempty_normalMono_iff_isLimit_kernelFork_cokernel _).mp
    (nonempty_normalMono_biprodLift_of_forall_epi_factorThruImage hEpi g hf.some)).some
  have hc := IsPushout.isColimitCokernelCofork sq
  let e := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (biprod.lift f g)) hc
  refine isPullback_of_isLimit_kernelFork (KernelFork.isLimitOfIsLimitOfIff' hl
    (biprod.desc inl (-inr)) fun _ _ ↦ ?_)
  have he : cokernel.π (biprod.lift f g) ≫ e.hom = biprod.desc inl (-inr) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) hc WalkingParallelPair.one
  rw [← he, ← Category.assoc]
  exact ⟨fun h ↦ by rw [h, zero_comp], fun h ↦ (cancel_mono e.hom).mp (by simpa using h)⟩

/-- Rump's characterization of right semi-abelian categories: a preabelian category is right
semi-abelian if and only if every coimage--image comparison morphism is an epimorphism. -/
theorem isRightSemiAbelian_iff_forall_epi_coimageImageComparison :
    IsRightSemiAbelian C ↔
      ∀ {X Y : C} (f : X ⟶ Y), Epi (Abelian.coimageImageComparison f) := by
  refine ⟨fun _ _ _ f ↦ epi_coimageImageComparison_of_isRightSemiAbelian f, fun h ↦ ⟨?_⟩⟩
  have hEpi : ∀ {A B : C} (u : A ⟶ B), Epi (Abelian.factorThruImage u) := fun u ↦ by
    have := h u
    have hfac : Abelian.factorThruImage u =
        Abelian.coimage.π u ≫ Abelian.coimageImageComparison u := by
      rw [← cancel_mono (Abelian.image.ι u)]
      simp
    rw [hfac]
    exact epi_comp _ _
  intro A B D E a b c d sq ha
  have hpb := isPullback_of_isPushout_of_normalMono_of_forall_epi_factorThruImage hEpi sq ha
  have := ha.some
  exact Preadditive.mono_of_cancel_zero d fun {W} u hu ↦ by
    let l := hpb.lift 0 u (by simp [hu])
    have hl : l = 0 := (cancel_mono a).mp (by simp [l])
    have hu' : l ≫ b = u := hpb.lift_snd 0 u (by simp [hu])
    rw [← hu', hl, zero_comp]

/-- Rump's characterization of left semi-abelian categories: a preabelian category is left
semi-abelian if and only if every coimage--image comparison morphism is a monomorphism. -/
theorem isLeftSemiAbelian_iff_forall_mono_coimageImageComparison :
    IsLeftSemiAbelian C ↔
      ∀ {X Y : C} (f : X ⟶ Y), Mono (Abelian.coimageImageComparison f) := by
  rw [← isRightSemiAbelian_opposite_iff, isRightSemiAbelian_iff_forall_epi_coimageImageComparison]
  constructor
  · intro h X Y f
    have hepi : Epi (Abelian.coimageImageComparison f.op) := h f.op
    rw [coimageImageComparison_op] at hepi
    have : Epi ((Abelian.coimageImageComparison f).op ≫ (imageOpIso f).inv) :=
      epi_of_epi (coimageOpIso f).hom _
    have : Epi (Abelian.coimageImageComparison f).op := by
      have h2 : Epi (((Abelian.coimageImageComparison f).op ≫ (imageOpIso f).inv) ≫
          (imageOpIso f).hom) := epi_comp _ _
      simpa using h2
    exact (op_epi_iff _).mp this
  · intro h X Y f
    obtain ⟨f', rfl⟩ : ∃ g : Y.unop ⟶ X.unop, g.op = f := ⟨f.unop, rfl⟩
    have : Mono (Abelian.coimageImageComparison f') := h f'
    rw [coimageImageComparison_op]
    infer_instance

/-- Rump's characterization of semi-abelian categories: a preabelian category is semi-abelian if
and only if every coimage--image comparison morphism is both a monomorphism and an
epimorphism. -/
theorem isSemiAbelian_iff_forall_bimorphism_coimageImageComparison :
    IsSemiAbelian C ↔
      ∀ {X Y : C} (f : X ⟶ Y),
        Mono (Abelian.coimageImageComparison f) ∧ Epi (Abelian.coimageImageComparison f) := by
  rw [isSemiAbelian_iff, isLeftSemiAbelian_iff_forall_mono_coimageImageComparison,
    isRightSemiAbelian_iff_forall_epi_coimageImageComparison]
  exact ⟨fun ⟨hL, hR⟩ {_ _} f ↦ ⟨hL f, hR f⟩,
    fun h ↦ ⟨fun {_ _} f ↦ (h f).1, fun {_ _} f ↦ (h f).2⟩⟩

/-- A preabelian category is left semi-abelian if and only if every morphism factors as a normal
epimorphism followed by a monomorphism. -/
theorem isLeftSemiAbelian_iff_exists_normalEpi_mono :
    IsLeftSemiAbelian C ↔
      ∀ {X Y : C} (f : X ⟶ Y),
        ∃ (I : C) (p : X ⟶ I) (i : I ⟶ Y), Nonempty (NormalEpi p) ∧ Mono i ∧ p ≫ i = f := by
  refine ⟨fun _ _ _ f ↦ ⟨Abelian.coimage f, Abelian.coimage.π f, Abelian.factorThruCoimage f,
      ⟨normalEpiCoimagePi f⟩, mono_factorThruCoimage f, Abelian.coimage.fac f⟩, fun h ↦ ?_⟩
  rw [isLeftSemiAbelian_iff_forall_mono_coimageImageComparison]
  intro X Y f
  rcases h f with ⟨I, p, i, ⟨hp⟩, hi, hfac⟩
  let e := coimageIsoOfNormalEpiMonoFactorisation p i hp hfac
  have hcmp : Abelian.coimageImageComparison f ≫ Abelian.image.ι f = e.hom ≫ i := by
    rw [← cancel_epi (Abelian.coimage.π f)]
    simp [e, hfac]
  have : Mono (Abelian.coimageImageComparison f ≫ Abelian.image.ι f) := by
    rw [hcmp]
    exact mono_comp _ _
  exact mono_of_mono (Abelian.coimageImageComparison f) (Abelian.image.ι f)

/-- A preabelian category is right semi-abelian if and only if every morphism factors as an
epimorphism followed by a normal monomorphism. -/
theorem isRightSemiAbelian_iff_exists_epi_normalMono :
    IsRightSemiAbelian C ↔
      ∀ {X Y : C} (f : X ⟶ Y),
        ∃ (I : C) (p : X ⟶ I) (i : I ⟶ Y), Epi p ∧ Nonempty (NormalMono i) ∧ p ≫ i = f := by
  refine ⟨fun _ _ _ f ↦ ⟨Abelian.image f, Abelian.factorThruImage f, Abelian.image.ι f,
      epi_factorThruImage f, ⟨normalMonoImageIota f⟩, Abelian.image.fac f⟩, fun h ↦ ?_⟩
  rw [isRightSemiAbelian_iff_forall_epi_coimageImageComparison]
  intro X Y f
  rcases h f with ⟨I, p, i, hp, ⟨hi⟩, hfac⟩
  let e := imageIsoOfEpiNormalMonoFactorisation p i hi hfac
  have hcmp : Abelian.coimage.π f ≫ Abelian.coimageImageComparison f = p ≫ e.hom := by
    rw [← cancel_mono (Abelian.image.ι f)]
    simp [e, hfac]
  have : Epi (Abelian.coimage.π f ≫ Abelian.coimageImageComparison f) := by
    rw [hcmp]
    exact epi_comp _ _
  exact epi_of_epi (Abelian.coimage.π f) (Abelian.coimageImageComparison f)

/-- In a right semi-abelian category, the composition of two normal monomorphisms is a normal
monomorphism. -/
theorem nonempty_normalMono_comp [IsRightSemiAbelian C] {X Y Z : C} {j₁ : X ⟶ Y} {j₂ : Y ⟶ Z}
    (hj₁ : Nonempty (NormalMono j₁)) (hj₂ : Nonempty (NormalMono j₂)) :
    Nonempty (NormalMono (j₁ ≫ j₂)) :=
  nonempty_normalMono_comp_of_epi_factorThruImage hj₁ hj₂ (epi_factorThruImage (j₁ ≫ j₂))

/-- In a left semi-abelian category, the composition of two normal epimorphisms is a normal
epimorphism. -/
theorem nonempty_normalEpi_comp [IsLeftSemiAbelian C] {X Y Z : C} {p₁ : X ⟶ Y} {p₂ : Y ⟶ Z}
    (hp₁ : Nonempty (NormalEpi p₁)) (hp₂ : Nonempty (NormalEpi p₂)) :
    Nonempty (NormalEpi (p₁ ≫ p₂)) := by
  rw [← nonempty_normalMono_op_iff, op_comp]
  exact nonempty_normalMono_comp ((nonempty_normalMono_op_iff p₂).mpr hp₂)
    ((nonempty_normalMono_op_iff p₁).mpr hp₁)

/-- In a right semi-abelian category, if `r : Y ⟶ Z` is a normal monomorphism, then
`Abelian.image.ι f ≫ r` is a kernel of `cokernel.π (f ≫ r)`. -/
@[expose] def isLimitImageCompNormalMono [IsRightSemiAbelian C] {X Y Z : C} (f : X ⟶ Y) {r : Y ⟶ Z}
    (hr : Nonempty (NormalMono r)) :
    IsLimit (KernelFork.ofι (f := cokernel.π (f ≫ r)) (Abelian.image.ι f ≫ r) (by
      have := epi_factorThruImage f
      rw [← cancel_epi (Abelian.factorThruImage f), ← Category.assoc, ← Category.assoc,
        Abelian.image.fac, cokernel.condition, comp_zero])) := by
  have := epi_factorThruImage f
  have hl := ((nonempty_normalMono_iff_isLimit_kernelFork_cokernel _).mp
    (nonempty_normalMono_comp ⟨normalMonoImageIota f⟩ hr)).some
  have hc : IsColimit (CokernelCofork.ofπ (cokernel.π (f ≫ r)) (by
      rw [← cancel_epi (Abelian.factorThruImage f), ← Category.assoc, ← Category.assoc,
        Abelian.image.fac, cokernel.condition, comp_zero]) :
      CokernelCofork (Abelian.image.ι f ≫ r)) :=
    CokernelCofork.isColimitOfIsColimitOfIff' (cokernelIsCokernel (f ≫ r))
      (Abelian.image.ι f ≫ r) fun _ _ ↦
        ⟨fun h ↦ by
          rw [← cancel_epi (Abelian.factorThruImage f), ← Category.assoc, ← Category.assoc,
            Abelian.image.fac, h, comp_zero],
         fun h ↦ by
           rw [← Abelian.image.fac f, Category.assoc, Category.assoc,
             ← Category.assoc (Abelian.image.ι f), h, comp_zero]⟩
  let e := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (Abelian.image.ι f ≫ r)) hc
  refine KernelFork.isLimitOfIsLimitOfIff' hl (cokernel.π (f ≫ r)) fun _ _ ↦ ?_
  have he : cokernel.π (Abelian.image.ι f ≫ r) ≫ e.hom = cokernel.π (f ≫ r) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) hc WalkingParallelPair.one
  rw [← he, ← Category.assoc]
  exact ⟨fun h ↦ by rw [h, zero_comp], fun h ↦ (cancel_mono e.hom).mp (by simpa using h)⟩

/-- Canonical isomorphism `Abelian.image f ≅ Abelian.image (f ≫ r)` in a right semi-abelian
category for a normal monomorphism `r`. -/
@[expose] def imageCompNormalMonoIso [IsRightSemiAbelian C] {X Y Z : C} (f : X ⟶ Y) {r : Y ⟶ Z}
    (hr : Nonempty (NormalMono r)) : Abelian.image f ≅ Abelian.image (f ≫ r) :=
  IsLimit.conePointUniqueUpToIso (isLimitImageCompNormalMono f hr) (limit.isLimit _)

/-- Compatibility of `imageCompNormalMonoIso` with `Abelian.image.ι`. -/
@[reassoc (attr := simp)]
theorem imageCompNormalMonoIso_hom_comp_ι [IsRightSemiAbelian C] {X Y Z : C} (f : X ⟶ Y)
    {r : Y ⟶ Z} (hr : Nonempty (NormalMono r)) :
    (imageCompNormalMonoIso f hr).hom ≫ Abelian.image.ι (f ≫ r) = Abelian.image.ι f ≫ r :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitImageCompNormalMono f hr) (limit.isLimit _)
    WalkingParallelPair.zero

/-- In a left semi-abelian category, if `s : X ⟶ Y` is a normal epimorphism, then
`s ≫ Abelian.coimage.π f` is a cokernel of `kernel.ι (s ≫ f)`. -/
@[expose] def isColimitNormalEpiCompCoimage [IsLeftSemiAbelian C] {X Y Z : C} {s : X ⟶ Y}
    (hs : Nonempty (NormalEpi s)) (f : Y ⟶ Z) :
    IsColimit (CokernelCofork.ofπ (f := kernel.ι (s ≫ f)) (s ≫ Abelian.coimage.π f) (by
      have := mono_factorThruCoimage f
      rw [← cancel_mono (Abelian.factorThruCoimage f), Category.assoc, Category.assoc,
        Abelian.coimage.fac, kernel.condition, zero_comp])) := by
  have := mono_factorThruCoimage f
  have hc := ((nonempty_normalEpi_iff_isColimit_cokernelCofork_kernel _).mp
    (nonempty_normalEpi_comp hs ⟨normalEpiCoimagePi f⟩)).some
  have hk : IsLimit (KernelFork.ofι (kernel.ι (s ≫ f)) (by
      rw [← cancel_mono (Abelian.factorThruCoimage f), Category.assoc, Category.assoc,
        Abelian.coimage.fac, kernel.condition, zero_comp]) :
      KernelFork (s ≫ Abelian.coimage.π f)) :=
    KernelFork.isLimitOfIsLimitOfIff' (kernelIsKernel (s ≫ f)) (s ≫ Abelian.coimage.π f)
      fun _ _ ↦
        ⟨fun h ↦ by
          rw [← cancel_mono (Abelian.factorThruCoimage f), Category.assoc, Category.assoc,
            Abelian.coimage.fac, h, zero_comp],
         fun h ↦ by
           rw [← Abelian.coimage.fac f, reassoc_of% h, zero_comp]⟩
  let e := IsLimit.conePointUniqueUpToIso hk (kernelIsKernel (s ≫ Abelian.coimage.π f))
  refine CokernelCofork.isColimitOfIsColimitOfIff' hc (kernel.ι (s ≫ f)) fun _ _ ↦ ?_
  have he : e.hom ≫ kernel.ι (s ≫ Abelian.coimage.π f) = kernel.ι (s ≫ f) :=
    IsLimit.conePointUniqueUpToIso_hom_comp hk (kernelIsKernel _) WalkingParallelPair.zero
  rw [← he, Category.assoc]
  exact ⟨fun h ↦ by rw [h, comp_zero], fun h ↦ (cancel_epi e.hom).mp (by simpa using h)⟩

/-- Canonical isomorphism `Abelian.coimage (s ≫ f) ≅ Abelian.coimage f` in a left semi-abelian
category for a normal epimorphism `s`. -/
@[expose] def coimageNormalEpiCompIso [IsLeftSemiAbelian C] {X Y Z : C} {s : X ⟶ Y}
    (hs : Nonempty (NormalEpi s)) (f : Y ⟶ Z) : Abelian.coimage (s ≫ f) ≅ Abelian.coimage f :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (isColimitNormalEpiCompCoimage hs f)

/-- Compatibility of `coimageNormalEpiCompIso` with `Abelian.coimage.π`. -/
@[reassoc (attr := simp)]
theorem coimage_π_comp_coimageNormalEpiCompIso_hom [IsLeftSemiAbelian C] {X Y Z : C} {s : X ⟶ Y}
    (hs : Nonempty (NormalEpi s)) (f : Y ⟶ Z) :
    Abelian.coimage.π (s ≫ f) ≫ (coimageNormalEpiCompIso hs f).hom = s ≫ Abelian.coimage.π f :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (isColimitNormalEpiCompCoimage hs f) WalkingParallelPair.one

/-- In a right semi-abelian category, every pushout square of a normal monomorphism is also a
pullback square (Kopylov--Wegner). -/
theorem isPullback_of_isPushout_of_normalMono [IsRightSemiAbelian C] {X Y Z P : C} {f : X ⟶ Y}
    {g : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P} (sq : CategoryTheory.IsPushout f g inl inr)
    (hf : Nonempty (NormalMono f)) : CategoryTheory.IsPullback f g inl inr :=
  isPullback_of_isPushout_of_normalMono_of_forall_epi_factorThruImage
    (fun u ↦ epi_factorThruImage u) sq hf

/-- In a left semi-abelian category, every pullback square of a normal epimorphism is also a
pushout square (Kopylov--Wegner). -/
theorem isPushout_of_isPullback_of_normalEpi [IsLeftSemiAbelian C] {P X Y Z : C} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd f g)
    (hf : Nonempty (NormalEpi f)) : CategoryTheory.IsPushout fst snd f g :=
  (isPullback_of_isPushout_of_normalMono sq.flip.op
    ((nonempty_normalMono_op_iff f).mpr hf)).unop.flip

end SemiAbelianEquivalences

/-! ### Semi-stability and strictness permanence -/

section Permanence

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a right quasi-abelian category, every normal monomorphism is a semi-stable kernel. -/
theorem IsSemiStableKernel.of_isRightQuasiAbelian [IsRightQuasiAbelian C] {X Y : C} {f : X ⟶ Y}
    (hf : Nonempty (NormalMono f)) : IsSemiStableKernel f :=
  ⟨hf, fun sq ↦ IsRightQuasiAbelian.normalMono_of_isPushout_of_normalMono sq hf⟩

/-- In a left quasi-abelian category, every normal epimorphism is a semi-stable cokernel. -/
theorem IsSemiStableCokernel.of_isLeftQuasiAbelian [IsLeftQuasiAbelian C] {X Y : C} {f : X ⟶ Y}
    (hf : Nonempty (NormalEpi f)) : IsSemiStableCokernel f :=
  ⟨hf, fun sq ↦ normalEpi_snd_of_isPullback_of_normalEpi sq hf⟩

variable [IsPreabelian C]

/-- In a right semi-abelian category, if `j₁` and `j₂` are normal monomorphisms whose composite
`j₁ ≫ j₂` is a semi-stable kernel, then `j₁` is a semi-stable kernel. -/
theorem IsSemiStableKernel.of_comp_normalMono [IsRightSemiAbelian C]
    {X Y Z : C} {j₁ : X ⟶ Y} {j₂ : Y ⟶ Z} (hj₁ : Nonempty (NormalMono j₁))
    (hj₂ : Nonempty (NormalMono j₂)) (hcomp : IsSemiStableKernel (j₁ ≫ j₂)) :
    IsSemiStableKernel j₁ := by
  refine ⟨hj₁, fun {W P g j₁' g'} sq₁ ↦ ?_⟩
  have sq₂ := CategoryTheory.IsPushout.of_hasPushout j₂ g'
  obtain ⟨hnm⟩ := hcomp.2 (sq₁.paste_horiz sq₂)
  have : Mono (pushout.inr j₂ g') := IsRightSemiAbelian.mono_of_isPushout_of_normalMono sq₂ hj₂
  refine ⟨{ Z := hnm.Z, g := pushout.inr j₂ g' ≫ hnm.g
            w := by rw [← Category.assoc, hnm.w], isLimit := ?_ }⟩
  exact KernelFork.IsLimit.ofι _ _
    (fun {T} u hu ↦ (NormalMono.lift' (j₁' ≫ pushout.inr j₂ g') (u ≫ pushout.inr j₂ g')
      (by simpa [Category.assoc] using hu)).val)
    (fun {T} u hu ↦ by
      rw [← cancel_mono (pushout.inr j₂ g'), Category.assoc]
      exact (NormalMono.lift' (j₁' ≫ pushout.inr j₂ g') (u ≫ pushout.inr j₂ g')
        (by simpa [Category.assoc] using hu)).property)
    (fun {T} u hu m hm ↦ by
      rw [← cancel_mono (j₁' ≫ pushout.inr j₂ g'),
        (NormalMono.lift' (j₁' ≫ pushout.inr j₂ g') (u ≫ pushout.inr j₂ g')
          (by simpa [Category.assoc] using hu)).property, ← Category.assoc, hm])

/-- In a left semi-abelian category, if `p₁` and `p₂` are normal epimorphisms whose composite
`p₁ ≫ p₂` is a semi-stable cokernel, then `p₂` is a semi-stable cokernel. -/
theorem IsSemiStableCokernel.of_normalEpi_comp [IsLeftSemiAbelian C]
    {X Y Z : C} {p₁ : X ⟶ Y} {p₂ : Y ⟶ Z} (hp₁ : Nonempty (NormalEpi p₁))
    (hp₂ : Nonempty (NormalEpi p₂)) (hcomp : IsSemiStableCokernel (p₁ ≫ p₂)) :
    IsSemiStableCokernel p₂ := by
  rw [isSemiStableCokernel_iff_isSemiStableKernel_op] at hcomp ⊢
  rw [op_comp] at hcomp
  exact IsSemiStableKernel.of_comp_normalMono ((nonempty_normalMono_op_iff p₂).mpr hp₂)
    ((nonempty_normalMono_op_iff p₁).mpr hp₁) hcomp

/-- In a right semi-abelian category, if `r` is a normal monomorphism and `f ≫ r` is strict, then
`f` is strict. -/
theorem IsStrictMorphism.of_comp_normalMono [IsRightSemiAbelian C]
    {X Y Z : C} {f : X ⟶ Y} {r : Y ⟶ Z} (hr : Nonempty (NormalMono r))
    (hfr : IsStrictMorphism (f ≫ r)) : IsStrictMorphism f := by
  have := hr.some
  have hk : IsLimit (KernelFork.ofι (kernel.ι f) (by rw [kernel.condition_assoc, zero_comp]) :
      KernelFork (f ≫ r)) := isKernelCompMono (kernelIsKernel f) r rfl
  let eK := IsLimit.conePointUniqueUpToIso hk (limit.isLimit _)
  have heK : eK.hom ≫ kernel.ι (f ≫ r) = kernel.ι f :=
    IsLimit.conePointUniqueUpToIso_hom_comp hk (limit.isLimit _) WalkingParallelPair.zero
  have hc : IsColimit (CokernelCofork.ofπ (Abelian.coimage.π f)
      (by
        rw [← cancel_epi eK.hom, comp_zero]
        have h1 : (eK.hom ≫ kernel.ι (f ≫ r)) ≫ Abelian.coimage.π f = 0 := by
          rw [heK, cokernel.condition]
        simpa [Category.assoc] using h1) :
      CokernelCofork (kernel.ι (f ≫ r))) :=
    CokernelCofork.isColimitOfIsColimitOfIff' (cokernelIsCokernel (kernel.ι f))
      (kernel.ι (f ≫ r)) fun _ _ ↦ by
        rw [← heK, Category.assoc]
        exact ⟨fun h ↦ (cancel_epi eK.hom).mp (by simpa using h), fun h ↦ by rw [h, comp_zero]⟩
  let eC := IsColimit.coconePointUniqueUpToIso hc (colimit.isColimit _)
  let eI := imageCompNormalMonoIso f hr
  have hsq : Abelian.coimageImageComparison f ≫ eI.hom =
      eC.hom ≫ Abelian.coimageImageComparison (f ≫ r) := by
    rw [← cancel_epi (Abelian.coimage.π f), ← cancel_mono (Abelian.image.ι (f ≫ r))]
    have heC : Abelian.coimage.π f ≫ eC.hom = Abelian.coimage.π (f ≫ r) :=
      IsColimit.comp_coconePointUniqueUpToIso_hom hc (colimit.isColimit _) WalkingParallelPair.one
    simp only [Category.assoc, eI, imageCompNormalMonoIso_hom_comp_ι,
      Abelian.coimage_image_factorisation_assoc]
    rw [reassoc_of% heC, Abelian.coimage_image_factorisation]
  rw [isStrictMorphism_iff] at hfr ⊢
  have : IsIso (Abelian.coimageImageComparison f ≫ eI.hom) := by rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_right (Abelian.coimageImageComparison f) eI.hom

/-- In a left semi-abelian category, if `s` is a normal epimorphism and `s ≫ f` is strict, then
`f` is strict. -/
theorem IsStrictMorphism.of_normalEpi_comp [IsLeftSemiAbelian C]
    {X Y Z : C} {s : X ⟶ Y} {f : Y ⟶ Z} (hs : Nonempty (NormalEpi s))
    (hsf : IsStrictMorphism (s ≫ f)) : IsStrictMorphism f := by
  rw [← isStrictMorphism_op_iff] at hsf ⊢
  rw [op_comp] at hsf
  exact IsStrictMorphism.of_comp_normalMono ((nonempty_normalMono_op_iff s).mpr hs) hsf

end Permanence

end CategoryTheory.Preabelian

end PaperLib
