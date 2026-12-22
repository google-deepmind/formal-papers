module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.SerreClass.Torsion

import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.ObjectProperty.Equivalence
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Small
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Weak Serre Subcategories and Cohomological Subcategories of Derived Categories

Grothendieck's theory of weak Serre classes (Stacks Project Tag 02MO) in abelian categories and
the triangulated and `t`-structural geometry of cohomological subcategories `D_P(C)`, `D⁺_P(C)`,
`D⁻_P(C)`, and `Dᵇ_P(C)` inside `DerivedCategory C`:

* **Weak Serre classes and cohomological derived object properties**: `IsWeakSerreClass P` packages
  isomorphism, zero, kernel, cokernel, and extension closure in `C`; `cohomological P` cuts out
  complexes with cohomology in `P` in all degrees, with bounded variants `cohomologicalPlus P`,
  `cohomologicalMinus P`, and `cohomologicalBounded P`.
* **Permanence, images, and five-term closure**: Serre-to-weak-Serre hierarchy, intersections,
  exact preimages, two-out-of-three short-exact closure, image/coimage closure, and five-term
  exactness closure (`prop_X₃_of_exact_five`).
* **Abelianity and exact inclusion**: `P.FullSubcategory` is abelian with finite biproducts,
  created kernels/cokernels, exact additive inclusion `P.ι`, and reflected/preserved `Mono`, `Epi`,
  `Exact`, and `ShortExact`.
* **Triangulated structure, `t`-structures, heart equivalence, and exact functoriality**:
  single-complex criterion, `Q.obj` and shift invariance, triangulated two-out-of-three closure,
  truncation stability (`τ_{≤ n}`, `τ_{≥ n}`), induced `t`-structures on `D_P`, `D⁺_P`, `D⁻_P`,
  `Dᵇ_P`, heart equivalence `P.FullSubcategory ≌ D_P(C)^♡`, and transfer along exact functors.
* **Algebraic separation witnesses on `AddCommGrpCat.{0}`**: torsion derived separation between
  `(ℤ/2ℤ)[0]` and `ℤ[0]`, and failure of extension closure for `isKilledBy d` (`d ≥ 2`).

## Main declarations

* `CategoryTheory.ObjectProperty.IsWeakSerreClass`,
  `CategoryTheory.ObjectProperty.isWeakSerreClass_iff`,
  `CategoryTheory.ObjectProperty.prop_X₁_of_shortExact_of_isWeakSerreClass`,
  `CategoryTheory.ObjectProperty.prop_X₃_of_shortExact_of_isWeakSerreClass`,
  `CategoryTheory.ObjectProperty.prop_image`, `CategoryTheory.ObjectProperty.prop_coimage`,
  `CategoryTheory.ObjectProperty.prop_X₃_of_exact_five`,
  `CategoryTheory.ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass`,
  `CategoryTheory.ObjectProperty.mono_iff`, `CategoryTheory.ObjectProperty.epi_iff`,
  `CategoryTheory.ObjectProperty.exact_iff`, `CategoryTheory.ObjectProperty.shortExact_iff`.
* `DerivedCategory.cohomological`, `DerivedCategory.cohomologicalPlus`,
  `DerivedCategory.cohomologicalMinus`, `DerivedCategory.cohomologicalBounded`,
  `DerivedCategory.cohomological_singleFunctor_obj_iff`, `DerivedCategory.cohomological_Q_obj_iff`,
  `DerivedCategory.cohomological_shift_iff`, `DerivedCategory.instIsTriangulatedCohomological`,
  `DerivedCategory.cohomological_truncLE`, `DerivedCategory.cohomological_truncGE`,
  `DerivedCategory.instHasInducedTStructureCohomological`,
  `DerivedCategory.mem_cohomological_heart_iff`, `DerivedCategory.cohomologicalHeartEquiv`,
  `DerivedCategory.cohomological_mapDerivedCategory`,
  `DerivedCategory.cohomologicalBounded_mapDerivedCategory`.
* `AddCommGrpCat.torsion_derived_separation_witness`, `AddCommGrpCat.isKilledBy`,
  `AddCommGrpCat.not_isClosedUnderExtensions_isKilledBy`,
  `AddCommGrpCat.not_isWeakSerreClass_isKilledBy`, `AddCommGrpCat.isKilledBy_separation_witness`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated ZeroObject

universe w w' v v' u u'

/-! ### Weak Serre classes, permanence, short-exact closure, images, and five-term exactness -/

namespace CategoryTheory.ObjectProperty

section WeakSerreDef
variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)

/-- An object property `P` on an abelian category `C` is a *weak Serre class* (Stacks Project Tag
02MO) if `P` is closed under isomorphisms, contains a zero object, and is closed under kernels,
cokernels, and extensions in `C`. -/
class IsWeakSerreClass : Prop extends
    P.IsClosedUnderIsomorphisms, P.ContainsZero, P.IsClosedUnderKernels,
    P.IsClosedUnderCokernels, P.IsClosedUnderExtensions

/-- Explicit characterization of `ObjectProperty.IsWeakSerreClass` via its five closure axioms. -/
theorem isWeakSerreClass_iff :
    P.IsWeakSerreClass ↔
      P.IsClosedUnderIsomorphisms ∧ P.ContainsZero ∧ P.IsClosedUnderKernels ∧
        P.IsClosedUnderCokernels ∧ P.IsClosedUnderExtensions :=
  ⟨fun h ↦ ⟨h.toIsClosedUnderIsomorphisms, h.toContainsZero, h.toIsClosedUnderKernels,
      h.toIsClosedUnderCokernels, h.toIsClosedUnderExtensions⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦
      { toIsClosedUnderIsomorphisms := h₁, toContainsZero := h₂, toIsClosedUnderKernels := h₃,
        toIsClosedUnderCokernels := h₄, toIsClosedUnderExtensions := h₅ }⟩

end WeakSerreDef

section Permanence
variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Every Serre class in an abelian category is a weak Serre class. -/
instance instIsWeakSerreClassOfIsSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    P.IsWeakSerreClass where

/-- The top object property `⊤` on an abelian category is a weak Serre class. -/
instance instIsWeakSerreClassTop : (⊤ : ObjectProperty C).IsWeakSerreClass := inferInstance

/-- The zero-object property `IsZero` on an abelian category is a weak Serre class. -/
instance instIsWeakSerreClassIsZero : IsWeakSerreClass (IsZero (C := C)) := inferInstance

/-- The intersection of two kernel-closed object properties is closed under kernels. -/
instance instIsClosedUnderKernelsInf (P₁ P₂ : ObjectProperty C)
    [P₁.IsClosedUnderKernels] [P₂.IsClosedUnderKernels] :
    (P₁ ⊓ P₂).IsClosedUnderKernels where
  kernels_le := fun _ ⟨_, _, hk, ⟨hX₁, hX₂⟩, ⟨hY₁, hY₂⟩⟩ ↦
    ⟨P₁.prop_of_isLimit_kernelFork hk hX₁ hY₁, P₂.prop_of_isLimit_kernelFork hk hX₂ hY₂⟩

/-- The intersection of two cokernel-closed object properties is closed under cokernels. -/
instance instIsClosedUnderCokernelsInf (P₁ P₂ : ObjectProperty C)
    [P₁.IsClosedUnderCokernels] [P₂.IsClosedUnderCokernels] :
    (P₁ ⊓ P₂).IsClosedUnderCokernels where
  cokernels_le := fun _ ⟨_, _, hk, ⟨hX₁, hX₂⟩, ⟨hY₁, hY₂⟩⟩ ↦
    ⟨P₁.prop_of_isColimit_cokernelCofork hk hX₁ hY₁,
      P₂.prop_of_isColimit_cokernelCofork hk hX₂ hY₂⟩

/-- The intersection of two extension-closed object properties is closed under extensions. -/
instance instIsClosedUnderExtensionsInf (P₁ P₂ : ObjectProperty C)
    [P₁.IsClosedUnderExtensions] [P₂.IsClosedUnderExtensions] :
    (P₁ ⊓ P₂).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    ⟨P₁.prop_X₂_of_shortExact hS h₁.1 h₃.1, P₂.prop_X₂_of_shortExact hS h₁.2 h₃.2⟩

/-- The intersection `P₁ ⊓ P₂` of two weak Serre classes in an abelian category is a weak Serre
class. -/
instance instIsWeakSerreClassInf (P₁ P₂ : ObjectProperty C)
    [P₁.IsWeakSerreClass] [P₂.IsWeakSerreClass] : (P₁ ⊓ P₂).IsWeakSerreClass where

/-- Preimage of a kernel-closed object property along a functor preserving finite limits is closed
under kernels. -/
instance instIsClosedUnderKernelsInverseImage (P : ObjectProperty C) [P.IsClosedUnderKernels]
    (F : D ⥤ C) [PreservesFiniteLimits F] : (P.inverseImage F).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨_, k, hk, hX, hY⟩
    have : F.PreservesZeroMorphisms := inferInstance
    exact P.prop_of_isLimit_kernelFork (KernelFork.mapIsLimit k hk F) hX hY

/-- Preimage of a cokernel-closed object property along a functor preserving finite colimits is
closed under cokernels. -/
instance instIsClosedUnderCokernelsInverseImage (P : ObjectProperty C) [P.IsClosedUnderCokernels]
    (F : D ⥤ C) [PreservesFiniteColimits F] : (P.inverseImage F).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨_, k, hk, hX, hY⟩
    have : F.PreservesZeroMorphisms := inferInstance
    exact P.prop_of_isColimit_cokernelCofork (CokernelCofork.mapIsColimit k hk F) hX hY

/-- Preimage `P.inverseImage F` of a weak Serre class `P` along an exact functor `F : D ⥤ C`
between abelian categories is a weak Serre class in `D`. -/
instance instIsWeakSerreClassInverseImage (P : ObjectProperty C) [P.IsWeakSerreClass]
    (F : D ⥤ C) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (P.inverseImage F).IsWeakSerreClass := by
  have : F.PreservesZeroMorphisms := inferInstance
  exact {}

end Permanence

section ShortExactImagesAndFiveTerm
variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) [P.IsWeakSerreClass]

/-- Left two-out-of-three short-exact closure: in any short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category, if `X₂, X₃ ∈ P`, then `X₁ ∈ P`. -/
theorem prop_X₁_of_shortExact_of_isWeakSerreClass
    {S : ShortComplex C} (hS : S.ShortExact) (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁ :=
  P.prop_of_isLimit_kernelFork hS.fIsKernel h₂ h₃

/-- Right two-out-of-three short-exact closure: in any short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category, if `X₁, X₂ ∈ P`, then `X₃ ∈ P`. -/
theorem prop_X₃_of_shortExact_of_isWeakSerreClass
    {S : ShortComplex C} (hS : S.ShortExact) (h₁ : P S.X₁) (h₂ : P S.X₂) : P S.X₃ :=
  P.prop_of_isColimit_cokernelCofork hS.gIsCokernel h₁ h₂

/-- In a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `P X₁`, a weak Serre class `P` holds on
`X₂` if and only if `P` holds on `X₃`. -/
theorem prop_X₂_iff_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact) (h₁ : P S.X₁) :
    P S.X₂ ↔ P S.X₃ :=
  ⟨P.prop_X₃_of_shortExact_of_isWeakSerreClass hS h₁, P.prop_X₂_of_shortExact hS h₁⟩

/-- In a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `P X₃`, a weak Serre class `P` holds on
`X₂` if and only if `P` holds on `X₁`. -/
theorem prop_X₂_iff_of_shortExact_right {S : ShortComplex C} (hS : S.ShortExact) (h₃ : P S.X₃) :
    P S.X₂ ↔ P S.X₁ :=
  ⟨fun h₂ ↦ P.prop_X₁_of_shortExact_of_isWeakSerreClass hS h₂ h₃,
    fun h₁ ↦ P.prop_X₂_of_shortExact hS h₁ h₃⟩

/-- A weak Serre class `P` is closed under abelian images `Abelian.image f = kernel (cokernel.π f)`
of morphisms between objects in `P`. -/
theorem prop_abelianImage {X Y : C} (f : X ⟶ Y) (hX : P X) (hY : P Y) : P (Abelian.image f) :=
  P.prop_kernel (cokernel.π f) hY (P.prop_cokernel f hX hY)

/-- A weak Serre class `P` is closed under categorical images `Limits.image f` of morphisms between
objects in `P`. -/
theorem prop_image {X Y : C} (f : X ⟶ Y) (hX : P X) (hY : P Y) : P (Limits.image f) :=
  P.prop_of_iso (Abelian.imageIsoImage f) (P.prop_abelianImage f hX hY)

/-- A weak Serre class `P` is closed under abelian coimages
`Abelian.coimage f = cokernel (kernel.ι f)` of morphisms between objects in `P`. -/
theorem prop_coimage {X Y : C} (f : X ⟶ Y) (hX : P X) (hY : P Y) : P (Abelian.coimage f) :=
  P.prop_cokernel (kernel.ι f) (P.prop_kernel f hX hY) hX

/-- **Five-term exactness closure for weak Serre classes**: if `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₄ ⟶ X₅` is exact at
`X₂`, `X₃`, and `X₄` in an abelian category `C`, and `P` is a weak Serre class with
`X₁, X₂, X₄, X₅ ∈ P`, then `X₃ ∈ P`. -/
theorem prop_X₃_of_exact_five {X₁ X₂ X₃ X₄ X₅ : C}
    {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄} {f₄ : X₄ ⟶ X₅}
    (h₁₂ : f₁ ≫ f₂ = 0) (h₂₃ : f₂ ≫ f₃ = 0) (h₃₄ : f₃ ≫ f₄ = 0)
    (hex₂ : (ShortComplex.mk f₁ f₂ h₁₂).Exact)
    (hex₃ : (ShortComplex.mk f₂ f₃ h₂₃).Exact)
    (hex₄ : (ShortComplex.mk f₃ f₄ h₃₄).Exact)
    (h₁ : P X₁) (h₂ : P X₂) (h₄ : P X₄) (h₅ : P X₅) : P X₃ := by
  let d := (ShortComplex.mk f₂ f₃ h₂₃).homologyData
  have hK : P d.left.K := by
    have e₁ := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f₁) hex₂.isColimitCoimage
    have e₂ := IsLimit.conePointUniqueUpToIso hex₃.isLimitImage d.left.hi
    exact P.prop_of_iso (e₁ ≪≫ Abelian.coimageIsoImage f₂ ≪≫ e₂) (P.prop_cokernel f₁ h₁ h₂)
  have hQ : P d.right.Q := by
    have e₁ := IsColimit.coconePointUniqueUpToIso d.right.hp hex₃.isColimitCoimage
    have e₂ := IsLimit.conePointUniqueUpToIso hex₄.isLimitImage (limit.isLimit (parallelPair f₄ 0))
    exact P.prop_of_iso (e₁ ≪≫ Abelian.coimageIsoImage f₃ ≪≫ e₂).symm (P.prop_kernel f₄ h₄ h₅)
  exact P.prop_X₂_of_shortExact (hex₃.shortExact d) hK hQ

end ShortExactImagesAndFiveTerm

/-! ### Abelianity and exact inclusion of a weak Serre full subcategory -/

section AbelianFullSubcategory
variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) [P.IsWeakSerreClass]

/-- Every weak Serre class in an abelian category is closed under binary products. -/
instance instIsClosedUnderBinaryProductsOfIsWeakSerreClass : P.IsClosedUnderBinaryProducts :=
  P.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ h₁ h₂ ↦ P.prop_biprod h₁ h₂

/-- Every weak Serre class in an abelian category is closed under finite products. -/
instance instIsClosedUnderFiniteProductsOfIsWeakSerreClass : P.IsClosedUnderFiniteProducts := .mk'

/-- The full subcategory of a weak Serre class in an abelian category is an abelian category. -/
noncomputable instance instAbelianFullSubcategoryOfIsWeakSerreClass : Abelian P.FullSubcategory :=
  inferInstance

/-- The full subcategory of a weak Serre class has a zero object. -/
theorem hasZeroObject_fullSubcategory_of_isWeakSerreClass : HasZeroObject P.FullSubcategory :=
  inferInstance

/-- The full subcategory of a weak Serre class has binary biproducts. -/
theorem hasBinaryBiproducts_fullSubcategory_of_isWeakSerreClass :
    HasBinaryBiproducts P.FullSubcategory := Abelian.hasBinaryBiproducts

/-- The full subcategory of a weak Serre class has all finite biproducts. -/
theorem hasFiniteBiproducts_fullSubcategory_of_isWeakSerreClass :
    HasFiniteBiproducts P.FullSubcategory := Abelian.hasFiniteBiproducts

/-- For a weak Serre class `P`, `P.ι : P.FullSubcategory ⥤ C` creates kernels. -/
@[reducible]
noncomputable def createsKernelsOfIsWeakSerreClass {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    CreatesLimit (parallelPair f 0) P.ι := P.createsKernels f

/-- For a weak Serre class `P`, `P.ι : P.FullSubcategory ⥤ C` creates cokernels. -/
@[reducible]
noncomputable def createsCokernelsOfIsWeakSerreClass {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    CreatesColimit (parallelPair f 0) P.ι := P.createsCokernels f

/-- The canonical inclusion `P.ι : P.FullSubcategory ⥤ C` of a weak Serre class preserves finite
limits. -/
theorem preservesFiniteLimits_ι_of_isWeakSerreClass : PreservesFiniteLimits P.ι := inferInstance

/-- The canonical inclusion `P.ι : P.FullSubcategory ⥤ C` of a weak Serre class preserves finite
colimits. -/
theorem preservesFiniteColimits_ι_of_isWeakSerreClass : PreservesFiniteColimits P.ι :=
  inferInstance

/-- A morphism `f` in `P.FullSubcategory` is mono iff `P.ι.map f` is mono in `C`. -/
@[simp, grind =] theorem mono_iff {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    Mono f ↔ Mono (P.ι.map f) :=
  ⟨fun _ ↦ P.ι.map_mono f, fun _ ↦ P.ι.mono_of_mono_map ‹_›⟩

/-- A morphism `f` in `P.FullSubcategory` is epi iff `P.ι.map f` is epi in `C`. -/
@[simp, grind =] theorem epi_iff {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    Epi f ↔ Epi (P.ι.map f) :=
  ⟨fun _ ↦ P.ι.map_epi f, fun _ ↦ P.ι.epi_of_epi_map ‹_›⟩

/-- A short complex `S` in `P.FullSubcategory` is exact iff `S.map P.ι` is exact in `C`. -/
@[simp, grind =] theorem exact_iff (S : ShortComplex P.FullSubcategory) :
    S.Exact ↔ (S.map P.ι).Exact :=
  (S.exact_map_iff_of_faithful P.ι).symm

/-- A short complex `S` in `P.FullSubcategory` is short exact iff `S.map P.ι` is short exact in
`C`. -/
@[simp, grind =] theorem shortExact_iff (S : ShortComplex P.FullSubcategory) :
    S.ShortExact ↔ (S.map P.ι).ShortExact := by
  refine ⟨fun hS ↦ hS.map_of_exact P.ι, fun hS ↦ ?_⟩
  exact ShortComplex.ShortExact.mk' ((P.exact_iff S).2 hS.exact)
    ((P.mono_iff S.f).2 hS.mono_f) ((P.epi_iff S.g).2 hS.epi_g)

end AbelianFullSubcategory

end CategoryTheory.ObjectProperty

/-! ### Cohomological subcategories of derived categories, `t`-structures, and heart equivalence -/

namespace DerivedCategory

section CohomologicalDefs
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] (P : ObjectProperty C)

/-- The cohomological derived object property `D_P(C)` on `DerivedCategory C`, consisting of those
complexes `K` whose degree-`n` cohomology `(DerivedCategory.homologyFunctor C n).obj K` satisfies
`P` for every `n : ℤ`. -/
def cohomological : ObjectProperty (DerivedCategory C) :=
  fun K ↦ ∀ n : ℤ, P ((DerivedCategory.homologyFunctor C n).obj K)

/-- Definitional unfolding of `DerivedCategory.cohomological`. -/
theorem cohomological_def :
    cohomological P = fun K ↦ ∀ n : ℤ, P ((DerivedCategory.homologyFunctor C n).obj K) := rfl

/-- Membership in `cohomological P` holds on `K` iff every cohomology object
`(DerivedCategory.homologyFunctor C n).obj K` (`n : ℤ`) satisfies `P`. -/
@[grind =] theorem cohomological_iff (K : DerivedCategory C) :
    cohomological P K ↔ ∀ n : ℤ, P ((DerivedCategory.homologyFunctor C n).obj K) := Iff.rfl

/-- The bounded-below cohomological derived object property `D⁺_P(C) = D_P(C) ⊓ D⁺(C)`. -/
def cohomologicalPlus : ObjectProperty (DerivedCategory C) :=
  cohomological P ⊓ DerivedCategory.TStructure.t.plus

/-- Definitional unfolding of `DerivedCategory.cohomologicalPlus`. -/
theorem cohomologicalPlus_def :
    cohomologicalPlus P = cohomological P ⊓ DerivedCategory.TStructure.t.plus := rfl

/-- Membership in `cohomologicalPlus P` holds on `K` iff `K` lies in `cohomological P` and in
`DerivedCategory.TStructure.t.plus`. -/
@[simp, grind =] theorem cohomologicalPlus_iff (K : DerivedCategory C) :
    cohomologicalPlus P K ↔ cohomological P K ∧ DerivedCategory.TStructure.t.plus K := Iff.rfl

/-- The bounded-above cohomological derived object property `D⁻_P(C) = D_P(C) ⊓ D⁻(C)`. -/
def cohomologicalMinus : ObjectProperty (DerivedCategory C) :=
  cohomological P ⊓ DerivedCategory.TStructure.t.minus

/-- Definitional unfolding of `DerivedCategory.cohomologicalMinus`. -/
theorem cohomologicalMinus_def :
    cohomologicalMinus P = cohomological P ⊓ DerivedCategory.TStructure.t.minus := rfl

/-- Membership in `cohomologicalMinus P` holds on `K` iff `K` lies in `cohomological P` and in
`DerivedCategory.TStructure.t.minus`. -/
@[simp, grind =] theorem cohomologicalMinus_iff (K : DerivedCategory C) :
    cohomologicalMinus P K ↔ cohomological P K ∧ DerivedCategory.TStructure.t.minus K := Iff.rfl

/-- The bounded cohomological derived object property `Dᵇ_P(C) = D_P(C) ⊓ Dᵇ(C)`. -/
def cohomologicalBounded : ObjectProperty (DerivedCategory C) :=
  cohomological P ⊓ DerivedCategory.TStructure.t.bounded

/-- Definitional unfolding of `DerivedCategory.cohomologicalBounded`. -/
theorem cohomologicalBounded_def :
    cohomologicalBounded P = cohomological P ⊓ DerivedCategory.TStructure.t.bounded := rfl

/-- Membership in `cohomologicalBounded P` holds on `K` iff `K` lies in `cohomological P` and in
`DerivedCategory.TStructure.t.bounded`. -/
@[simp, grind =] theorem cohomologicalBounded_iff (K : DerivedCategory C) :
    cohomologicalBounded P K ↔ cohomological P K ∧ DerivedCategory.TStructure.t.bounded K := Iff.rfl

end CohomologicalDefs

section IsomorphismAndShiftClosure
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]

/-- Closure of `cohomological P` under isomorphisms when `P` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsCohomological :
    (cohomological P).IsClosedUnderIsomorphisms where
  of_iso e h n := P.prop_of_iso ((DerivedCategory.homologyFunctor C n).mapIso e) (h n)

/-- Closure of `cohomologicalPlus P` under isomorphisms when `P` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsCohomologicalPlus :
    (cohomologicalPlus P).IsClosedUnderIsomorphisms := by
  rw [cohomologicalPlus_def]; infer_instance

/-- Closure of `cohomologicalMinus P` under isomorphisms when `P` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsCohomologicalMinus :
    (cohomologicalMinus P).IsClosedUnderIsomorphisms := by
  rw [cohomologicalMinus_def]; infer_instance

/-- Closure of `cohomologicalBounded P` under isomorphisms when `P` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsCohomologicalBounded :
    (cohomologicalBounded P).IsClosedUnderIsomorphisms := by
  rw [cohomologicalBounded_def]; infer_instance

/-- On `DerivedCategory.Q.obj K`, membership in `cohomological P` is `∀ n : ℤ, P (K.homology n)`. -/
@[grind =] theorem cohomological_Q_obj_iff (K : CochainComplex C ℤ) :
    cohomological P (DerivedCategory.Q.obj K) ↔ ∀ n : ℤ, P (K.homology n) :=
  forall_congr' fun n ↦ P.prop_iff_of_iso ((DerivedCategory.homologyFunctorFactors C n).app K)

/-- Stability of `cohomological P` under all integer shifts `⟦k⟧` (`k : ℤ`). -/
instance instIsStableUnderShiftCohomological : (cohomological P).IsStableUnderShift ℤ where
  isStableUnderShiftBy k :=
    { le_shift K hK n :=
        P.prop_of_iso (((DerivedCategory.homologyFunctor C 0).shiftIso k n (n + k)
          (by lia)).symm.app K) (hK (n + k)) }

/-- Shift invariance of `cohomological P`: `K⟦k⟧ ∈ D_P(C) ↔ K ∈ D_P(C)` for every `k : ℤ`. -/
@[simp, grind =] theorem cohomological_shift_iff (K : DerivedCategory C) (k : ℤ) :
    cohomological P (K⟦k⟧) ↔ cohomological P K :=
  (cohomological P).prop_shift_iff_of_isStableUnderShift K k

end IsomorphismAndShiftClosure

section SingleComplexCriterion
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]

/-- `cohomological P` contains the zero object when `P` is closed under isomorphisms and contains
zero. -/
instance instContainsZeroCohomological : (cohomological P).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun n ↦
    P.prop_of_isZero ((DerivedCategory.homologyFunctor C n).map_isZero (isZero_zero _))⟩

/-- **Single-complex criterion**: for any `m : ℤ` and `E : C`, `(singleFunctor C m).obj E` lies in
`cohomological P` if and only if `P E` holds. -/
@[simp, grind =] theorem cohomological_singleFunctor_obj_iff (m : ℤ) (E : C) :
    cohomological P ((DerivedCategory.singleFunctor C m).obj E) ↔ P E where
  mp h := P.prop_of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso C m).app E) (h m)
  mpr hE n := by
    by_cases hnm : n = m
    · subst hnm
      exact P.prop_of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso C n).symm.app E) hE
    · rcases lt_or_gt_of_ne hnm with hlt | hgt
      · exact P.prop_of_isZero (DerivedCategory.isZero_of_isGE _ m n hlt)
      · exact P.prop_of_isZero (DerivedCategory.isZero_of_isLE _ m n hgt)

/-- Single complexes of objects in `P` belong to `cohomologicalBounded P`. -/
theorem cohomologicalBounded_singleFunctor_obj (m : ℤ) {E : C} (hE : P E) :
    cohomologicalBounded P ((DerivedCategory.singleFunctor C m).obj E) :=
  ⟨(cohomological_singleFunctor_obj_iff P m E).2 hE, ⟨m, inferInstance⟩, ⟨m, inferInstance⟩⟩

/-- An object `K` in `D^{≤ 0} ∩ D^{≥ 0}` lies in `cohomological P` iff `P (H^0(K))` holds. -/
theorem cohomological_iff_of_isLE_of_isGE_zero (K : DerivedCategory C)
    [DerivedCategory.IsLE K 0] [DerivedCategory.IsGE K 0] :
    cohomological P K ↔ P ((DerivedCategory.homologyFunctor C 0).obj K) where
  mp h := h 0
  mpr h₀ n := by
    by_cases hn : n = 0
    · subst hn; exact h₀
    · rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact P.prop_of_isZero (DerivedCategory.isZero_of_isGE K 0 n hlt)
      · exact P.prop_of_isZero (DerivedCategory.isZero_of_isLE K 0 n hgt)

/-- Characterization of objects in `DerivedCategory C` belonging to both `cohomological P` and the
ambient canonical heart `D^{≤ 0} ∩ D^{≥ 0}`. -/
theorem cohomological_and_isLE_and_isGE_zero_iff (K : DerivedCategory C) :
    cohomological P K ∧ DerivedCategory.IsLE K 0 ∧ DerivedCategory.IsGE K 0 ↔
      DerivedCategory.IsLE K 0 ∧ DerivedCategory.IsGE K 0 ∧
        P ((DerivedCategory.homologyFunctor C 0).obj K) where
  mp := fun ⟨hP, hLE, hGE⟩ ↦ ⟨hLE, hGE, hP 0⟩
  mpr := fun ⟨hLE, hGE, h₀⟩ ↦ ⟨(cohomological_iff_of_isLE_of_isGE_zero P K).2 h₀, hLE, hGE⟩

end SingleComplexCriterion

section TriangulatedAndTStructure
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (P : ObjectProperty C) [P.IsWeakSerreClass]

/-- Extension closure of `cohomological P` in the middle vertex of distinguished triangles, deduced
from the long exact homology sequence and five-term exactness closure for weak Serre classes. -/
instance instIsTriangulatedClosed₂Cohomological : (cohomological P).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ n ↦
    P.prop_X₃_of_exact_five
      (DerivedCategory.HomologySequence.δ_comp T hT (n - 1) n (by lia))
      (by simp only [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero])
      (DerivedCategory.HomologySequence.comp_δ T hT n (n + 1) (by lia))
      (DerivedCategory.HomologySequence.exact₁ T hT (n - 1) n (by lia))
      (DerivedCategory.HomologySequence.exact₂ T hT n)
      (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) (by lia))
      (h₃ (n - 1)) (h₁ n) (h₃ n) (h₁ (n + 1))

/-- For a weak Serre class `P`, `cohomological P` is a strictly full triangulated subcategory. -/
instance instIsTriangulatedCohomological : (cohomological P).IsTriangulated where

/-- Closure of `cohomological P` in the first vertex of distinguished triangles. -/
instance instIsTriangulatedClosed₁Cohomological : (cohomological P).IsTriangulatedClosed₁ :=
  inferInstance

/-- Closure of `cohomological P` in the third vertex of distinguished triangles. -/
instance instIsTriangulatedClosed₃Cohomological : (cohomological P).IsTriangulatedClosed₃ :=
  inferInstance

/-- First-vertex two-out-of-three closure for `cohomological P` in distinguished triangles. -/
theorem cohomological_ext₁ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (h₂ : cohomological P T.obj₂) (h₃ : cohomological P T.obj₃) : cohomological P T.obj₁ :=
  (cohomological P).ext_of_isTriangulatedClosed₁ T hT h₂ h₃

/-- Middle-vertex two-out-of-three closure for `cohomological P` in distinguished triangles. -/
theorem cohomological_ext₂ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (h₁ : cohomological P T.obj₁) (h₃ : cohomological P T.obj₃) : cohomological P T.obj₂ :=
  (cohomological P).ext_of_isTriangulatedClosed₂ T hT h₁ h₃

/-- Third-vertex two-out-of-three closure for `cohomological P` in distinguished triangles. -/
theorem cohomological_ext₃ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (h₁ : cohomological P T.obj₁) (h₂ : cohomological P T.obj₂) : cohomological P T.obj₃ :=
  (cohomological P).ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- Canonical lower truncation `τ_{≤ n}` preserves `cohomological P` for every `n : ℤ`. -/
theorem cohomological_truncLE {K : DerivedCategory C} (hK : cohomological P K) (n : ℤ) :
    cohomological P ((DerivedCategory.TStructure.t.truncLE n).obj K) := fun i ↦ by
  by_cases hi : i ≤ n
  · have hT := DerivedCategory.TStructure.t.triangleLEGT_distinguished n K
    let G := (DerivedCategory.TStructure.t.truncGT n).obj K
    let φ := (DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncLEι n).app K)
    have : Mono φ := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i
      (by lia)).2 ((DerivedCategory.isZero_of_isGE G (n + 1) (i - 1) (by lia)).eq_of_src _ _)
    have : Epi φ := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT i).2
      ((DerivedCategory.isZero_of_isGE G (n + 1) i (by lia)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi φ
    exact P.prop_of_iso (asIso φ).symm (hK i)
  · exact P.prop_of_isZero (DerivedCategory.isZero_of_isLE _ n i (by lia))

/-- Canonical upper truncation `τ_{≥ n}` preserves `cohomological P` for every `n : ℤ`. -/
theorem cohomological_truncGE {K : DerivedCategory C} (hK : cohomological P K) (n : ℤ) :
    cohomological P ((DerivedCategory.TStructure.t.truncGE n).obj K) := fun i ↦ by
  by_cases hi : n ≤ i
  · have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished n K
    let L := (DerivedCategory.TStructure.t.truncLT n).obj K
    let ψ := (DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncGEπ n).app K)
    have : Mono ψ := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT i).2
      ((DerivedCategory.isZero_of_isLE L (n - 1) i (by lia)).eq_of_src _ _)
    have : Epi ψ := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1)
      (by lia)).2 ((DerivedCategory.isZero_of_isLE L (n - 1) (i + 1) (by lia)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi ψ
    exact P.prop_of_iso (asIso ψ) (hK i)
  · exact P.prop_of_isZero (DerivedCategory.isZero_of_isGE _ n i (by lia))

/-- `cohomological P` inherits the canonical `t`-structure from `DerivedCategory.TStructure.t`. -/
instance instHasInducedTStructureCohomological :
    (cohomological P).HasInducedTStructure DerivedCategory.TStructure.t :=
  ObjectProperty.HasInducedTStructure.mk' fun _ hK n ↦
    ⟨cohomological_truncLE P hK n, cohomological_truncGE P hK n⟩

/-- `cohomologicalPlus P` is a triangulated subcategory of `DerivedCategory C`. -/
instance instIsTriangulatedCohomologicalPlus : (cohomologicalPlus P).IsTriangulated := by
  rw [cohomologicalPlus_def]; infer_instance

/-- `cohomologicalPlus P` inherits the canonical `t`-structure from
`DerivedCategory.TStructure.t`. -/
instance instHasInducedTStructureCohomologicalPlus :
    (cohomologicalPlus P).HasInducedTStructure DerivedCategory.TStructure.t :=
  inferInstanceAs ((cohomological P ⊓ DerivedCategory.TStructure.t.plus).HasInducedTStructure
    DerivedCategory.TStructure.t)

/-- `cohomologicalMinus P` is a triangulated subcategory of `DerivedCategory C`. -/
instance instIsTriangulatedCohomologicalMinus : (cohomologicalMinus P).IsTriangulated := by
  rw [cohomologicalMinus_def]; infer_instance

/-- `cohomologicalMinus P` inherits the canonical `t`-structure from
`DerivedCategory.TStructure.t`. -/
instance instHasInducedTStructureCohomologicalMinus :
    (cohomologicalMinus P).HasInducedTStructure DerivedCategory.TStructure.t :=
  inferInstanceAs ((cohomological P ⊓ DerivedCategory.TStructure.t.minus).HasInducedTStructure
    DerivedCategory.TStructure.t)

/-- `cohomologicalBounded P` is a triangulated subcategory of `DerivedCategory C`. -/
instance instIsTriangulatedCohomologicalBounded : (cohomologicalBounded P).IsTriangulated := by
  rw [cohomologicalBounded_def]; infer_instance

/-- `cohomologicalBounded P` inherits the canonical `t`-structure from
`DerivedCategory.TStructure.t`. -/
instance instHasInducedTStructureCohomologicalBounded :
    (cohomologicalBounded P).HasInducedTStructure DerivedCategory.TStructure.t :=
  inferInstanceAs ((cohomological P ⊓ DerivedCategory.TStructure.t.bounded).HasInducedTStructure
    DerivedCategory.TStructure.t)

end TriangulatedAndTStructure

/-! #### Heart characterization and equivalence `P.FullSubcategory ≌ D_P(C)^♡` -/

section HeartEquivalence
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] (P : ObjectProperty C)

/-- An object `K : (cohomological P).FullSubcategory` lies in the heart of the induced `t`-structure
on `D_P(C)` iff `K.obj` lies in `D^{≤ 0} ∩ D^{≥ 0}` and `P (H^0(K.obj))` holds. -/
theorem mem_cohomological_heart_iff [(cohomological P).IsTriangulated]
    [(cohomological P).HasInducedTStructure DerivedCategory.TStructure.t]
    (K : (cohomological P).FullSubcategory) :
    ((cohomological P).tStructure DerivedCategory.TStructure.t).heart K ↔
      DerivedCategory.IsLE K.obj 0 ∧ DerivedCategory.IsGE K.obj 0 ∧
        P ((DerivedCategory.homologyFunctor C 0).obj K.obj) := by
  rw [TStructure.mem_heart_iff,
    (cohomological P).tStructure_isLE_iff DerivedCategory.TStructure.t,
    (cohomological P).tStructure_isGE_iff DerivedCategory.TStructure.t]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂, K.property 0⟩, fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩⟩

section FromHeart
variable [(cohomological P).IsTriangulated]
  [(cohomological P).HasInducedTStructure DerivedCategory.TStructure.t]

/-- Degree-`0` cohomology restricted from the heart of `cohomological P` to `P.FullSubcategory`. -/
noncomputable def fromCohomologicalHeart :
    ((cohomological P).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory ⥤
      P.FullSubcategory :=
  P.lift ((((cohomological P).tStructure DerivedCategory.TStructure.t).heart).ι ⋙
    (cohomological P).ι ⋙ DerivedCategory.homologyFunctor C 0) (fun K ↦ K.obj.property 0)

/-- Definitional unfolding of `DerivedCategory.fromCohomologicalHeart`. -/
theorem fromCohomologicalHeart_def :
    fromCohomologicalHeart P =
      P.lift ((((cohomological P).tStructure DerivedCategory.TStructure.t).heart).ι ⋙
        (cohomological P).ι ⋙ DerivedCategory.homologyFunctor C 0) (fun K ↦ K.obj.property 0) := rfl

/-- On objects, the underlying object of `(fromCohomologicalHeart P).obj K` is
`(DerivedCategory.homologyFunctor C 0).obj K.obj.obj`. -/
@[simp, grind =] theorem fromCohomologicalHeart_obj_obj
    (K : ((cohomological P).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory) :
    ((fromCohomologicalHeart P).obj K).obj = (DerivedCategory.homologyFunctor C 0).obj K.obj.obj :=
  rfl

/-- On morphisms, the underlying morphism of `(fromCohomologicalHeart P).map f` is
`(DerivedCategory.homologyFunctor C 0).map f.hom.hom`. -/
@[simp, grind =] theorem fromCohomologicalHeart_map_hom
    {K₁ K₂ : ((cohomological P).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory}
    (f : K₁ ⟶ K₂) :
    ((fromCohomologicalHeart P).map f).hom =
      (DerivedCategory.homologyFunctor C 0).map f.hom.hom := rfl

/-- Additivity of `fromCohomologicalHeart P`. -/
instance instAdditiveFromCohomologicalHeart : (fromCohomologicalHeart P).Additive where
  map_add := ObjectProperty.hom_ext _ ((DerivedCategory.homologyFunctor C 0).map_add)

end FromHeart

section WithClosure
variable [P.IsClosedUnderIsomorphisms] [P.ContainsZero] [(cohomological P).IsTriangulated]
  [(cohomological P).HasInducedTStructure DerivedCategory.TStructure.t]

/-- Degree-`0` single complexes of objects in `P` belong to the heart of `D_P(C)`. -/
theorem single_mem_cohomological_heart (E : P.FullSubcategory) :
    ((cohomological P).tStructure DerivedCategory.TStructure.t).heart
      ((cohomological P).lift (P.ι ⋙ DerivedCategory.singleFunctor C 0)
        (fun X ↦ (cohomological_singleFunctor_obj_iff P 0 X.obj).2 X.property) |>.obj E) := by
  rw [TStructure.mem_heart_iff,
    (cohomological P).tStructure_isLE_iff DerivedCategory.TStructure.t,
    (cohomological P).tStructure_isGE_iff DerivedCategory.TStructure.t]
  exact ⟨inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor C 0).obj E.obj) 0),
    inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor C 0).obj E.obj) 0)⟩

/-- Degree-`0` single-complex functor lifted from `P.FullSubcategory` into the heart of the induced
`t`-structure on `cohomological P`. -/
noncomputable def toCohomologicalHeart :
    P.FullSubcategory ⥤
      ((cohomological P).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory :=
  (((cohomological P).tStructure DerivedCategory.TStructure.t).heart).lift
    ((cohomological P).lift (P.ι ⋙ DerivedCategory.singleFunctor C 0)
      (fun E ↦ (cohomological_singleFunctor_obj_iff P 0 E.obj).2 E.property))
    (single_mem_cohomological_heart P)

/-- Definitional unfolding of `DerivedCategory.toCohomologicalHeart`. -/
theorem toCohomologicalHeart_def :
    toCohomologicalHeart P =
      (((cohomological P).tStructure DerivedCategory.TStructure.t).heart).lift
        ((cohomological P).lift (P.ι ⋙ DerivedCategory.singleFunctor C 0)
          (fun E ↦ (cohomological_singleFunctor_obj_iff P 0 E.obj).2 E.property))
        (single_mem_cohomological_heart P) := rfl

/-- On objects, the underlying derived object of `(toCohomologicalHeart P).obj E` is
`(DerivedCategory.singleFunctor C 0).obj E.obj`. -/
@[simp, grind =] theorem toCohomologicalHeart_obj_obj_obj (E : P.FullSubcategory) :
    (((toCohomologicalHeart P).obj E).obj).obj = (DerivedCategory.singleFunctor C 0).obj E.obj :=
  rfl

/-- On morphisms, the underlying derived morphism of `(toCohomologicalHeart P).map f` is
`(DerivedCategory.singleFunctor C 0).map f.hom`. -/
@[simp, grind =] theorem toCohomologicalHeart_map_hom_hom {E₁ E₂ : P.FullSubcategory}
    (f : E₁ ⟶ E₂) :
    (((toCohomologicalHeart P).map f).hom).hom = (DerivedCategory.singleFunctor C 0).map f.hom :=
  rfl

/-- Additivity of `toCohomologicalHeart P`. -/
instance instAdditiveToCohomologicalHeart : (toCohomologicalHeart P).Additive where
  map_add := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    ((DerivedCategory.singleFunctor C 0).map_add))

/-- `toCohomologicalHeart P` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceToCohomologicalHeart :
    (toCohomologicalHeart P).IsEquivalence := by
  let tP := (cohomological P).tStructure DerivedCategory.TStructure.t
  let F := toCohomologicalHeart P
  have hF : F ⋙ (tP.heart.ι ⋙ (cohomological P).ι) = P.ι ⋙ DerivedCategory.singleFunctor C 0 := rfl
  have : (F ⋙ (tP.heart.ι ⋙ (cohomological P).ι)).Faithful := by rw [hF]; infer_instance
  have : (F ⋙ (tP.heart.ι ⋙ (cohomological P).ι)).Full := by rw [hF]; infer_instance
  have : F.Faithful := Functor.Faithful.of_comp F (tP.heart.ι ⋙ (cohomological P).ι)
  have : F.Full := Functor.Full.of_comp_faithful F (tP.heart.ι ⋙ (cohomological P).ι)
  have : F.EssSurj := ⟨fun K ↦ by
    have hle : DerivedCategory.IsLE K.obj.obj 0 :=
      ((cohomological P).tStructure_isLE_iff DerivedCategory.TStructure.t K.obj 0).1 ⟨K.property.1⟩
    have hge : DerivedCategory.IsGE K.obj.obj 0 :=
      ((cohomological P).tStructure_isGE_iff DerivedCategory.TStructure.t K.obj 0).1 ⟨K.property.2⟩
    obtain ⟨Y, ⟨eY⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K.obj.obj 0
    have hPY : P Y := P.prop_of_iso ((DerivedCategory.homologyFunctor C 0).mapIso eY ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app Y) (K.obj.property 0)
    exact ⟨⟨Y, hPY⟩, ⟨tP.heart.isoMk ((cohomological P).isoMk eY.symm)⟩⟩⟩
  exact {}

/-- **Heart equivalence for `D_P(C)`**: `toCohomologicalHeart P` and `fromCohomologicalHeart P`
form an additive equivalence between `P.FullSubcategory` and the heart of the induced canonical
`t`-structure on `cohomological P`. -/
noncomputable def cohomologicalHeartEquiv :
    P.FullSubcategory ≌
      ((cohomological P).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory :=
  let F := toCohomologicalHeart P
  let G := fromCohomologicalHeart P
  let η_inv : F ⋙ G ≅ 𝟭 P.FullSubcategory :=
    (P.fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft P.ι (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0) ≪≫
        Functor.rightUnitor P.ι ≪≫ (Functor.leftUnitor P.ι).symm)
  F.asEquivalence.changeInverse
    (Iso.inverseCompIso (G := F.asEquivalence) (η_inv ≪≫ (Functor.rightUnitor _).symm).symm)

/-- The forward functor of `cohomologicalHeartEquiv P` is `toCohomologicalHeart P`. -/
@[simp, grind =] theorem cohomologicalHeartEquiv_functor :
    (cohomologicalHeartEquiv P).functor = toCohomologicalHeart P := rfl

/-- The inverse functor of `cohomologicalHeartEquiv P` is `fromCohomologicalHeart P`. -/
@[simp, grind =] theorem cohomologicalHeartEquiv_inverse :
    (cohomologicalHeartEquiv P).inverse = fromCohomologicalHeart P := rfl

end WithClosure
end HeartEquivalence

/-! #### Exact functoriality on cohomological derived subcategories -/

section ExactFunctoriality
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor `F : C ⥤ D` commutes with cohomology on derived categories:
`H^n_D(F(K)) ≅ F(H^n_C(K))` for every `K : DerivedCategory C` and `n : ℤ`. -/
noncomputable def mapDerivedCategoryHomologyIso (K : DerivedCategory C) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).obj (F.mapDerivedCategory.obj K) ≅
      F.obj ((DerivedCategory.homologyFunctor C n).obj K) :=
  let X := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj X ≅ K := DerivedCategory.Q.objObjPreimageIso K
  (DerivedCategory.homologyFunctor D n).mapIso (F.mapDerivedCategory.mapIso e.symm) ≪≫
    (DerivedCategory.homologyFunctor D n).mapIso (F.mapDerivedCategoryFactors.app X) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app _ ≪≫
    (F.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) n).app X ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors C n).symm.app X) ≪≫
    F.mapIso ((DerivedCategory.homologyFunctor C n).mapIso e)

/-- Exact functors preserve `DerivedCategory.IsGE` in every degree. -/
theorem isGE_mapDerivedCategory (K : DerivedCategory C) (n : ℤ) [DerivedCategory.IsGE K n] :
    DerivedCategory.IsGE (F.mapDerivedCategory.obj K) n :=
  (DerivedCategory.isGE_iff _ _).2 fun i hi ↦
    (F.map_isZero (DerivedCategory.isZero_of_isGE K n i hi)).of_iso
      (mapDerivedCategoryHomologyIso F K i)

/-- Exact functors preserve `DerivedCategory.IsLE` in every degree. -/
theorem isLE_mapDerivedCategory (K : DerivedCategory C) (n : ℤ) [DerivedCategory.IsLE K n] :
    DerivedCategory.IsLE (F.mapDerivedCategory.obj K) n :=
  (DerivedCategory.isLE_iff _ _).2 fun i hi ↦
    (F.map_isZero (DerivedCategory.isZero_of_isLE K n i hi)).of_iso
      (mapDerivedCategoryHomologyIso F K i)

/-- Exact functors preserve `DerivedCategory.TStructure.t.plus`. -/
theorem plus_mapDerivedCategory {K : DerivedCategory C} (hK : DerivedCategory.TStructure.t.plus K) :
    DerivedCategory.TStructure.t.plus (F.mapDerivedCategory.obj K) :=
  let ⟨a, _⟩ := hK; ⟨a, isGE_mapDerivedCategory F K a⟩

/-- Exact functors preserve `DerivedCategory.TStructure.t.minus`. -/
theorem minus_mapDerivedCategory {K : DerivedCategory C}
    (hK : DerivedCategory.TStructure.t.minus K) :
    DerivedCategory.TStructure.t.minus (F.mapDerivedCategory.obj K) :=
  let ⟨b, _⟩ := hK; ⟨b, isLE_mapDerivedCategory F K b⟩

/-- **Exact functoriality on `D_P`**: if `F : C ⥤ D` is exact, `Q` is closed under isomorphisms, and
`∀ X, P X → Q (F.obj X)`, then `F.mapDerivedCategory` maps `cohomological P` into
`cohomological Q`. -/
theorem cohomological_mapDerivedCategory {P : ObjectProperty C} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] (hPQ : ∀ X : C, P X → Q (F.obj X))
    {K : DerivedCategory C} (hK : cohomological P K) :
    cohomological Q (F.mapDerivedCategory.obj K) := fun n ↦
  Q.prop_of_iso (mapDerivedCategoryHomologyIso F K n).symm (hPQ _ (hK n))

/-- Exact functoriality on bounded-below cohomological derived subcategories `D⁺_P ↦ D⁺_Q`. -/
theorem cohomologicalPlus_mapDerivedCategory {P : ObjectProperty C} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] (hPQ : ∀ X : C, P X → Q (F.obj X))
    {K : DerivedCategory C} (hK : cohomologicalPlus P K) :
    cohomologicalPlus Q (F.mapDerivedCategory.obj K) :=
  ⟨cohomological_mapDerivedCategory F hPQ hK.1, plus_mapDerivedCategory F hK.2⟩

/-- Exact functoriality on bounded-above cohomological derived subcategories `D⁻_P ↦ D⁻_Q`. -/
theorem cohomologicalMinus_mapDerivedCategory {P : ObjectProperty C} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] (hPQ : ∀ X : C, P X → Q (F.obj X))
    {K : DerivedCategory C} (hK : cohomologicalMinus P K) :
    cohomologicalMinus Q (F.mapDerivedCategory.obj K) :=
  ⟨cohomological_mapDerivedCategory F hPQ hK.1, minus_mapDerivedCategory F hK.2⟩

/-- Exact functoriality on bounded cohomological derived subcategories `Dᵇ_P ↦ Dᵇ_Q`. -/
theorem cohomologicalBounded_mapDerivedCategory {P : ObjectProperty C} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] (hPQ : ∀ X : C, P X → Q (F.obj X))
    {K : DerivedCategory C} (hK : cohomologicalBounded P K) :
    cohomologicalBounded Q (F.mapDerivedCategory.obj K) :=
  ⟨cohomological_mapDerivedCategory F hPQ hK.1,
    ⟨plus_mapDerivedCategory F hK.2.1, minus_mapDerivedCategory F hK.2.2⟩⟩

end ExactFunctoriality
end DerivedCategory

/-! ### Algebraic separation witnesses on `AddCommGrpCat.{0}` -/

namespace AddCommGrpCat

section TorsionWitnesses

/-- Torsion abelian groups form a weak Serre class in `AddCommGrpCat.{u}`. -/
instance instIsWeakSerreClassIsTorsion : isTorsion.{u}.IsWeakSerreClass := inferInstance

/-- `(ℤ/2ℤ)[0]` in `DerivedCategory AddCommGrpCat.{0}` belongs to
`DerivedCategory.cohomologicalBounded isTorsion`. -/
theorem cohomologicalBounded_isTorsion_singleFunctor_zmod_two
    [HasDerivedCategory.{w} AddCommGrpCat.{0}] :
    DerivedCategory.cohomologicalBounded isTorsion.{0}
      ((DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of (ZMod 2))) :=
  DerivedCategory.cohomologicalBounded_singleFunctor_obj isTorsion.{0} 0
    ((prop_isTorsion_iff _).2 isAddTorsion_of_finite)

/-- `(ℤ/2ℤ)[0]` is nonzero in `DerivedCategory AddCommGrpCat.{0}`. -/
theorem not_isZero_singleFunctor_zmod_two [HasDerivedCategory.{w} AddCommGrpCat.{0}] :
    ¬ IsZero
      ((DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of (ZMod 2))) := by
  intro h
  have h1 : 𝟙 (AddCommGrpCat.of (ZMod 2)) = 0 :=
    (DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).map_injective
      ((CategoryTheory.Functor.map_id _ _).trans
        ((h.eq_of_src _ _).trans (CategoryTheory.Functor.map_zero _ _ _).symm))
  exact one_ne_zero (ConcreteCategory.congr_hom h1 (1 : ZMod 2))

/-- `ℤ[0]` belongs to `DerivedCategory.TStructure.t.bounded` on `DerivedCategory AddCommGrpCat.{0}`.
-/
theorem bounded_singleFunctor_int [HasDerivedCategory.{w} AddCommGrpCat.{0}] :
    DerivedCategory.TStructure.t.bounded
      ((DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ)) :=
  ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩

/-- `ℤ[0]` does not belong to `DerivedCategory.cohomological isTorsion`. -/
theorem not_cohomological_isTorsion_singleFunctor_int [HasDerivedCategory.{w} AddCommGrpCat.{0}] :
    ¬ DerivedCategory.cohomological isTorsion.{0}
      ((DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ)) := by
  rw [DerivedCategory.cohomological_singleFunctor_obj_iff, prop_isTorsion_iff]
  intro h
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (h (1 : ℤ))
  simp only [nsmul_one, Nat.cast_eq_zero] at h0
  omega

/-- Combined separation witness for `isTorsion` on the standard derived category of
`AddCommGrpCat.{0}`: `(ℤ/2ℤ)[0] ∈ Dᵇ_tors(Ab)` is nonzero while `ℤ[0] ∈ Dᵇ(Ab) \ D_tors(Ab)`. -/
theorem torsion_derived_separation_witness :
    let _ := HasDerivedCategory.standard AddCommGrpCat.{0}
    ∃ K L : DerivedCategory AddCommGrpCat.{0},
      DerivedCategory.cohomologicalBounded isTorsion.{0} K ∧ ¬ IsZero K ∧
      DerivedCategory.TStructure.t.bounded L ∧
      ¬ DerivedCategory.cohomological isTorsion.{0} L := by
  let _ := HasDerivedCategory.standard AddCommGrpCat.{0}
  exact ⟨_, _, cohomologicalBounded_isTorsion_singleFunctor_zmod_two,
    not_isZero_singleFunctor_zmod_two, bounded_singleFunctor_int,
    not_cohomological_isTorsion_singleFunctor_int⟩

end TorsionWitnesses

section BoundedExponentNonWeakSerre

/-- The object property on `AddCommGrpCat.{u}` of abelian groups annihilated by `d : ℕ`. -/
def isKilledBy (d : ℕ) : ObjectProperty AddCommGrpCat.{u} :=
  fun (M : AddCommGrpCat.{u}) ↦ ∀ x : M, d • x = 0

/-- Definitional unfolding of `AddCommGrpCat.isKilledBy`. -/
theorem isKilledBy_def (d : ℕ) :
    isKilledBy.{u} d = fun (M : AddCommGrpCat.{u}) ↦ ∀ x : M, d • x = 0 := rfl

/-- An abelian group `M` satisfies `isKilledBy d` iff `d • x = 0` for every `x : M`. -/
@[grind =] theorem isKilledBy_iff (d : ℕ) (M : AddCommGrpCat.{u}) :
    isKilledBy d M ↔ ∀ x : M, d • x = 0 :=
  Iff.rfl

/-- `isKilledBy d` contains the zero abelian group for every `d : ℕ`. -/
instance instContainsZeroIsKilledBy (d : ℕ) : (isKilledBy.{u} d).ContainsZero where
  exists_zero := ⟨AddCommGrpCat.of PUnit, isZero_of_subsingleton _, fun _ ↦ Subsingleton.elim _ _⟩

/-- `isKilledBy d` is closed under subobjects in `AddCommGrpCat.{u}`. -/
instance instIsClosedUnderSubobjectsIsKilledBy (d : ℕ) :
    (isKilledBy.{u} d).IsClosedUnderSubobjects where
  prop_of_mono f hf hN x := (AddCommGrpCat.mono_iff_injective f).1 hf
    (by rw [map_nsmul, map_zero]; exact hN (f x))

/-- `isKilledBy d` is closed under quotients in `AddCommGrpCat.{u}`. -/
instance instIsClosedUnderQuotientsIsKilledBy (d : ℕ) :
    (isKilledBy.{u} d).IsClosedUnderQuotients where
  prop_of_epi f hf hM y := by
    obtain ⟨x, rfl⟩ := (AddCommGrpCat.epi_iff_surjective f).1 hf y
    rw [← map_nsmul, hM x, map_zero]

/-- `isKilledBy d` is closed under isomorphisms in `AddCommGrpCat.{u}`. -/
instance instIsClosedUnderIsomorphismsIsKilledBy (d : ℕ) :
    (isKilledBy.{u} d).IsClosedUnderIsomorphisms := inferInstance

/-- `isKilledBy d` is closed under kernels in `AddCommGrpCat.{u}`. -/
instance instIsClosedUnderKernelsIsKilledBy (d : ℕ) :
    (isKilledBy.{u} d).IsClosedUnderKernels := inferInstance

/-- `isKilledBy d` is closed under cokernels in `AddCommGrpCat.{u}`. -/
instance instIsClosedUnderCokernelsIsKilledBy (d : ℕ) :
    (isKilledBy.{u} d).IsClosedUnderCokernels := inferInstance

/-- For every `d ≥ 2`, `isKilledBy d` on `AddCommGrpCat.{0}` is *not* closed under extensions,
witnessed by the short exact sequence `0 ⟶ ℤ/dℤ ⟶ ℤ/d²ℤ ⟶ ℤ/dℤ ⟶ 0`. -/
theorem not_isClosedUnderExtensions_isKilledBy {d : ℕ} (hd : 2 ≤ d) :
    ¬ (isKilledBy.{0} d).IsClosedUnderExtensions := by
  intro h
  have : NeZero d := ⟨by omega⟩
  have : NeZero (d ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  let fHom : ZMod d →+ ZMod (d ^ 2) :=
    { toFun := fun x ↦ x.val • (d : ZMod (d ^ 2))
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [ZMod.val_add]
        have hmod := (Nat.div_add_mod (x.val + y.val) d).symm
        have hsum : (x.val + y.val) • (d : ZMod (d ^ 2)) =
            ((x.val + y.val) % d) • (d : ZMod (d ^ 2)) := by
          conv_lhs => rw [hmod]
          rw [add_nsmul, mul_nsmul]
          have hd2 : d • (d : ZMod (d ^ 2)) = 0 := by
            rw [nsmul_eq_mul, ← sq, ← Nat.cast_pow, ZMod.natCast_self]
          rw [hd2, nsmul_zero, zero_add]
        rw [← hsum, add_nsmul] }
  let f : AddCommGrpCat.of (ZMod d) ⟶ AddCommGrpCat.of (ZMod (d ^ 2)) := AddCommGrpCat.ofHom fHom
  let g : AddCommGrpCat.of (ZMod (d ^ 2)) ⟶ AddCommGrpCat.of (ZMod d) :=
    AddCommGrpCat.ofHom (ZMod.castHom (dvd_pow_self d (by decide)) (ZMod d)).toAddMonoidHom
  have hfg : f ≫ g = 0 := by
    ext x
    change ZMod.castHom (dvd_pow_self d (by decide)) (ZMod d) (x.val • (d : ZMod (d ^ 2))) = 0
    rw [map_nsmul, ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self d (by decide)),
      ZMod.natCast_self, nsmul_zero]
  let S : ShortComplex AddCommGrpCat.{0} := ShortComplex.mk f g hfg
  have hmono : Mono S.f := (AddCommGrpCat.mono_iff_injective _).2 fun x y hxy ↦ by
    change x.val • (d : ZMod (d ^ 2)) = y.val • (d : ZMod (d ^ 2)) at hxy
    have hxlt : x.val * d < d ^ 2 :=
      (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) (by omega)).trans_eq (sq d).symm
    have hylt : y.val * d < d ^ 2 :=
      (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt y) (by omega)).trans_eq (sq d).symm
    have hcast : ((x.val * d : ℕ) : ZMod (d ^ 2)) = ((y.val * d : ℕ) : ZMod (d ^ 2)) := by
      simpa [nsmul_eq_mul, Nat.cast_mul] using hxy
    have h1 := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at h1
    exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_right (by omega) h1)
  have hepi : Epi S.g := (AddCommGrpCat.epi_iff_surjective _).2 fun z ↦
    ⟨(z.val : ZMod (d ^ 2)), by
      change ZMod.castHom (dvd_pow_self d (by decide)) (ZMod d) (z.val : ZMod (d ^ 2)) = z
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hex : S.Exact := (ShortComplex.ab_exact_iff S).2 fun y hy ↦ by
    have hy0 : ((y.val : ℕ) : ZMod d) = 0 := by
      have hy' : ZMod.castHom (dvd_pow_self d (by decide)) (ZMod d) y = 0 := hy
      rwa [← ZMod.natCast_zmod_val y, map_natCast] at hy'
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff y.val d).1 hy0
    have hklt : k < d := by
      have hylt : y.val < d ^ 2 := ZMod.val_lt y
      rw [hk, sq] at hylt
      exact Nat.lt_of_mul_lt_mul_left hylt
    refine ⟨(k : ZMod d), ?_⟩
    have hkval : ((k : ZMod d)).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hklt]
    change ((k : ZMod d)).val • (d : ZMod (d ^ 2)) = y
    rw [hkval, nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  have hses : S.ShortExact := { exact := hex, mono_f := hmono, epi_g := hepi }
  have hXd : isKilledBy.{0} d (AddCommGrpCat.of (ZMod d)) := fun x ↦ by simp
  have h1 : (d : ZMod (d ^ 2)) = 0 := by
    simpa using h.prop_X₂_of_shortExact hses hXd hXd (1 : ZMod (d ^ 2))
  have hle : d ^ 2 ≤ d := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d (d ^ 2)).1 h1)
  rw [sq] at hle
  have hlt : d * 1 < d * d := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- For every `d ≥ 2`, `isKilledBy d` on `AddCommGrpCat.{0}` is *not* a weak Serre class. -/
theorem not_isWeakSerreClass_isKilledBy {d : ℕ} (hd : 2 ≤ d) :
    ¬ (isKilledBy.{0} d).IsWeakSerreClass :=
  fun h ↦ not_isClosedUnderExtensions_isKilledBy hd h.toIsClosedUnderExtensions

/-- Complete separation package for `isKilledBy d` (`d ≥ 2`): it satisfies isomorphism, zero,
subobject, quotient, kernel, and cokernel closure, yet fails `IsWeakSerreClass`. -/
theorem isKilledBy_separation_witness {d : ℕ} (hd : 2 ≤ d) :
    (isKilledBy.{0} d).IsClosedUnderIsomorphisms ∧ (isKilledBy.{0} d).ContainsZero ∧
      (isKilledBy.{0} d).IsClosedUnderSubobjects ∧ (isKilledBy.{0} d).IsClosedUnderQuotients ∧
      (isKilledBy.{0} d).IsClosedUnderKernels ∧ (isKilledBy.{0} d).IsClosedUnderCokernels ∧
      ¬ (isKilledBy.{0} d).IsWeakSerreClass :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isWeakSerreClass_isKilledBy hd⟩

end BoundedExponentNonWeakSerre

end AddCommGrpCat
