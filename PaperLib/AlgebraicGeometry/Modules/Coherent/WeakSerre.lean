module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.WeakSerre
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Basic
import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Counterexample
import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Functoriality
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.Closed
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tilde.InternalHom
import TauCeti.CategoryTheory.Monoidal.Closed.Equivalence

/-!
# Weak Serre Structure, `Coh(X)`, `Dᵇ_Coh(X)`, and Monoidal Closure of Coherent Sheaves

Building on `PaperLib.AlgebraicGeometry.Modules.Coherent.Basic`, this module establishes the
abelian, derived, and monoidal-closed structure of coherent `𝒪_X`-modules on an arbitrary scheme
`X : Scheme.{u}` (with no Noetherian, quasi-compactness, or separation hypotheses):

- **Weak Serre structure and abelianity of `Coh(X)`**: `isCoherent X` is closed under kernels,
  cokernels, and extensions (`instIsWeakSerreClassIsCoherent`), yielding `Abelian (CoherentSheaf X)`
  with exact inclusion (`preservesFiniteLimits_ι`, `preservesFiniteColimits_ι`) and closure under
  images and finite biproducts.
- **Coherent derived subcategories**: `derivedCoherent X` (`D_Coh(X)`) and
  `derivedCoherentBounded X` (`Dᵇ_Coh(X)`) are strictly full triangulated subcategories of
  `DerivedCategory X.Modules` inheriting the canonical `t`-structure.
- **Subobjects, quotients, tensor product, and internal Hom**: finite-type subobjects and finitely
  presented quotients of coherent modules are coherent, and both `F ⊗ M` and `(ihom F).obj M` are
  coherent whenever `F` is of finite presentation and `M` is coherent.

## Main declarations

- `AlgebraicGeometry.Scheme.Modules.instIsCoherentKernel`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_cokernel_of_isFiniteType`,
  `AlgebraicGeometry.Scheme.Modules.instIsWeakSerreClassIsCoherent`,
  `AlgebraicGeometry.Scheme.Modules.instIsCoherentImage`,
  `AlgebraicGeometry.Scheme.Modules.instIsCoherentBiprod`.
- `TauCeti.AlgebraicGeometry.CoherentSheaf.abelian`,
  `TauCeti.AlgebraicGeometry.CoherentSheaf.preservesFiniteLimits_ι`,
  `TauCeti.AlgebraicGeometry.CoherentSheaf.preservesFiniteColimits_ι`.
- `AlgebraicGeometry.Scheme.Modules.derivedCoherent`,
  `AlgebraicGeometry.Scheme.Modules.derivedCoherentBounded`.
- `AlgebraicGeometry.Scheme.Modules.isCoherent_iff_isFiniteType_of_mono`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_of_epi_of_isFinitePresentation`,
  `AlgebraicGeometry.Scheme.Modules.instIsCoherentTensorObj`,
  `AlgebraicGeometry.Scheme.Modules.instIsCoherentIhomObj`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
  Opposite

universe w u

/-! ### Weak Serre structure and `Coh(X)` -/

namespace AlgebraicGeometry.Scheme.Modules

section WeakSerre

private lemma shortExact_sections_of_isQuasicoherent {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) :
    let fU : Γ(S.X₁, U) →ₗ[Γ(X, U)] Γ(S.X₂, U) := ((sectionsFunctor U).map S.f).hom
    let gU : Γ(S.X₂, U) →ₗ[Γ(X, U)] Γ(S.X₃, U) := ((sectionsFunctor U).map S.g).hom
    Function.Injective fU ∧ Function.Surjective gU ∧ Function.Exact fU gU := by
  let E := sectionsFunctor U
  have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  have : E.Additive := E.additive_of_preserves_binary_products
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
  have : Epi S.g := hS.epi_g
  have hsurj : Function.Surjective (E.map S.g).hom :=
    Hom.app_surjective_of_epi_of_isAffineOpen S.g U hU
  exact ⟨(ModuleCat.mono_iff_injective (E.map S.f)).mp hleft.2, hsurj,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map E)).mp hleft.1⟩

/-- The ambient kernel of a morphism between coherent `𝒪_X`-modules is coherent. -/
instance instIsCoherentKernel {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [M.IsCoherent] [N.IsCoherent] : (kernel f).IsCoherent := by
  refine isCoherent_of_isCoherent_sections (kernel f) fun U hU ↦ ?_
  have : Module.IsCoherent Γ(X, U) Γ(M, U) := M.isCoherent_sections_of_isAffineOpen U hU
  have : Module.IsCoherent Γ(X, U) Γ(N, U) := N.isCoherent_sections_of_isAffineOpen U hU
  let E := sectionsFunctor U
  have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  let φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) := (E.map f).hom
  have : Module.IsCoherent Γ(X, U) (LinearMap.ker φ) := Module.IsCoherent.ker φ
  let e : Γ(kernel f, U) ≃ₗ[Γ(X, U)] LinearMap.ker φ :=
    (PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (E.map f)).toLinearEquiv
  exact Module.IsCoherent.of_equiv e.symm

/-- The ambient cokernel of a morphism from a quasi-coherent finite-type `𝒪_X`-module into a
coherent `𝒪_X`-module is coherent. -/
theorem isCoherent_cokernel_of_isFiniteType {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsCoherent] : (cokernel f).IsCoherent := by
  refine isCoherent_of_isCoherent_sections (cokernel f) fun U hU ↦ ?_
  have : Module.Finite Γ(X, U) Γ(M, U) := M.finite_sections_of_isAffineOpen U hU
  have : Module.IsCoherent Γ(X, U) Γ(N, U) := N.isCoherent_sections_of_isAffineOpen U hU
  let S : ShortComplex X.Modules :=
    ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f) (kernel.condition (cokernel.π f))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel (cokernel.π f))
      mono_f := inferInstance
      epi_g := inferInstance }
  have : S.X₁.IsQuasicoherent := isQuasicoherent_kernel (cokernel.π f)
  have : S.X₁.IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf) (Abelian.imageIsoImage f).symm
  have : Module.Finite Γ(X, U) Γ(S.X₁, U) :=
    S.X₁.finite_sections_of_isAffineOpen U hU
  let fU : Γ(S.X₁, U) →ₗ[Γ(X, U)] Γ(S.X₂, U) := ((sectionsFunctor U).map S.f).hom
  let gU : Γ(S.X₂, U) →ₗ[Γ(X, U)] Γ(S.X₃, U) := ((sectionsFunctor U).map S.g).hom
  obtain ⟨_, hsurj, hex⟩ := shortExact_sections_of_isQuasicoherent hS U hU
  exact Module.IsCoherent.of_exact_right fU gU hsurj hex

/-- The ambient cokernel of a morphism between coherent `𝒪_X`-modules is coherent. -/
instance instIsCoherentCokernel {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [M.IsCoherent] [N.IsCoherent] : (cokernel f).IsCoherent :=
  isCoherent_cokernel_of_isFiniteType f

/-- Left two-out-of-three short-exact closure for coherent `𝒪_X`-modules: in a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `X.Modules`, if `X₂` and `X₃` are coherent, then `X₁` is coherent. -/
theorem isCoherent_X₁_of_shortExact {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent) :
    S.X₁.IsCoherent := by
  have := h₂; have := h₃
  have : S.X₁.IsQuasicoherent := isQuasicoherent_X₁_of_shortExact hS inferInstance inferInstance
  refine isCoherent_of_isCoherent_sections S.X₁ fun U hU ↦ ?_
  have : Module.IsCoherent Γ(X, U) Γ(S.X₂, U) := S.X₂.isCoherent_sections_of_isAffineOpen U hU
  have : Module.IsCoherent Γ(X, U) Γ(S.X₃, U) := S.X₃.isCoherent_sections_of_isAffineOpen U hU
  let fU : Γ(S.X₁, U) →ₗ[Γ(X, U)] Γ(S.X₂, U) := ((sectionsFunctor U).map S.f).hom
  let gU : Γ(S.X₂, U) →ₗ[Γ(X, U)] Γ(S.X₃, U) := ((sectionsFunctor U).map S.g).hom
  obtain ⟨hinj, _, hex⟩ := shortExact_sections_of_isQuasicoherent hS U hU
  exact Module.IsCoherent.of_exact_left fU gU hinj hex

/-- Middle two-out-of-three (extension) closure for coherent `𝒪_X`-modules: in a short exact
sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `X.Modules`, if `X₁` and `X₃` are coherent, then `X₂` is
coherent. -/
theorem isCoherent_X₂_of_shortExact {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₁ : S.X₁.IsCoherent) (h₃ : S.X₃.IsCoherent) :
    S.X₂.IsCoherent := by
  have := h₁; have := h₃
  have : S.X₂.IsQuasicoherent := isQuasicoherent_X₂_of_shortExact hS inferInstance inferInstance
  refine isCoherent_of_isCoherent_sections S.X₂ fun U hU ↦ ?_
  have : Module.IsCoherent Γ(X, U) Γ(S.X₁, U) := S.X₁.isCoherent_sections_of_isAffineOpen U hU
  have : Module.IsCoherent Γ(X, U) Γ(S.X₃, U) := S.X₃.isCoherent_sections_of_isAffineOpen U hU
  let fU : Γ(S.X₁, U) →ₗ[Γ(X, U)] Γ(S.X₂, U) := ((sectionsFunctor U).map S.f).hom
  let gU : Γ(S.X₂, U) →ₗ[Γ(X, U)] Γ(S.X₃, U) := ((sectionsFunctor U).map S.g).hom
  obtain ⟨hinj, hsurj, hex⟩ := shortExact_sections_of_isQuasicoherent hS U hU
  exact Module.IsCoherent.of_exact_middle fU gU hinj hsurj hex

/-- Right two-out-of-three short-exact closure for coherent `𝒪_X`-modules: in a short exact
sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `X.Modules`, if `X₁` and `X₂` are coherent, then `X₃` is
coherent. -/
theorem isCoherent_X₃_of_shortExact {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) :
    S.X₃.IsCoherent := by
  have := h₁; have := h₂
  have : S.X₃.IsQuasicoherent := isQuasicoherent_X₃_of_shortExact hS inferInstance inferInstance
  refine isCoherent_of_isCoherent_sections S.X₃ fun U hU ↦ ?_
  have : Module.IsCoherent Γ(X, U) Γ(S.X₁, U) := S.X₁.isCoherent_sections_of_isAffineOpen U hU
  have : Module.IsCoherent Γ(X, U) Γ(S.X₂, U) := S.X₂.isCoherent_sections_of_isAffineOpen U hU
  let fU : Γ(S.X₁, U) →ₗ[Γ(X, U)] Γ(S.X₂, U) := ((sectionsFunctor U).map S.f).hom
  let gU : Γ(S.X₂, U) →ₗ[Γ(X, U)] Γ(S.X₃, U) := ((sectionsFunctor U).map S.g).hom
  obtain ⟨_, hsurj, hex⟩ := shortExact_sections_of_isQuasicoherent hS U hU
  exact Module.IsCoherent.of_exact_right fU gU hsurj hex

/-- `Scheme.Modules.isCoherent X` is closed under kernels in `X.Modules`. -/
instance instIsClosedUnderKernelsIsCoherent (X : Scheme.{u}) :
    (isCoherent X).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have hM' := (isCoherent_apply _).mp hM
    have hN' := (isCoherent_apply _).mp hN
    exact (isCoherent X).prop_of_iso (limit.isoLimitCone ⟨k, hk⟩)
      ((isCoherent_apply _).mpr (@instIsCoherentKernel X _ _ f hM' hN'))

/-- `Scheme.Modules.isCoherent X` is closed under cokernels in `X.Modules`. -/
instance instIsClosedUnderCokernelsIsCoherent (X : Scheme.{u}) :
    (isCoherent X).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have hM' := (isCoherent_apply _).mp hM
    have hN' := (isCoherent_apply _).mp hN
    exact (isCoherent X).prop_of_iso (colimit.isoColimitCocone ⟨k, hk⟩)
      ((isCoherent_apply _).mpr (@instIsCoherentCokernel X _ _ f hM' hN'))

/-- `Scheme.Modules.isCoherent X` is closed under extensions in `X.Modules`. -/
instance instIsClosedUnderExtensionsIsCoherent (X : Scheme.{u}) :
    (isCoherent X).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    (isCoherent_apply _).mpr
      (isCoherent_X₂_of_shortExact hS ((isCoherent_apply _).mp h₁) ((isCoherent_apply _).mp h₃))

/-- **Weak Serre structure of `Coh(X)`**: `Scheme.Modules.isCoherent X` is a weak Serre class in
`X.Modules` on any scheme `X`. -/
instance instIsWeakSerreClassIsCoherent (X : Scheme.{u}) :
    (isCoherent X).IsWeakSerreClass where

/-- The ambient image `Limits.image f` of a morphism between coherent `𝒪_X`-modules is coherent. -/
instance instIsCoherentImage {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [hM : M.IsCoherent] [hN : N.IsCoherent] : (Limits.image f).IsCoherent :=
  (isCoherent_apply _).mp
    ((isCoherent X).prop_image f ((isCoherent_apply _).mpr hM) ((isCoherent_apply _).mpr hN))

/-- `Scheme.Modules.isCoherent X` is closed under binary products in `X.Modules`. -/
instance instIsClosedUnderBinaryProductsIsCoherent (X : Scheme.{u}) :
    (isCoherent X).IsClosedUnderBinaryProducts :=
  inferInstance

/-- `Scheme.Modules.isCoherent X` is closed under finite products in `X.Modules`. -/
instance instIsClosedUnderFiniteProductsIsCoherent (X : Scheme.{u}) :
    (isCoherent X).IsClosedUnderFiniteProducts :=
  inferInstance

/-- The binary biproduct `M ⊞ N` of two coherent `𝒪_X`-modules is coherent. -/
instance instIsCoherentBiprod {X : Scheme.{u}} (M N : X.Modules) [hM : M.IsCoherent]
    [hN : N.IsCoherent] : (M ⊞ N).IsCoherent :=
  (isCoherent_apply _).mp
    ((isCoherent X).prop_of_isLimit (BinaryBiproduct.isLimit M N) fun
      | ⟨.left⟩ => (isCoherent_apply _).mpr hM
      | ⟨.right⟩ => (isCoherent_apply _).mpr hN)

end WeakSerre

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.CoherentSheaf

/-- **Global abelianity of `Coh(X)`**: the full subcategory `CoherentSheaf X` of coherent
`𝒪_X`-modules is an abelian category for every scheme `X`. -/
noncomputable instance abelian (X : Scheme.{u}) : Abelian (CoherentSheaf X) :=
  inferInstance

/-- The canonical inclusion `(Scheme.Modules.isCoherent X).ι : CoherentSheaf X ⥤ X.Modules`
preserves finite limits. -/
instance preservesFiniteLimits_ι (X : Scheme.{u}) :
    PreservesFiniteLimits (Scheme.Modules.isCoherent X).ι :=
  ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass (Scheme.Modules.isCoherent X)

/-- The canonical inclusion `(Scheme.Modules.isCoherent X).ι : CoherentSheaf X ⥤ X.Modules`
preserves finite colimits. -/
instance preservesFiniteColimits_ι (X : Scheme.{u}) :
    PreservesFiniteColimits (Scheme.Modules.isCoherent X).ι :=
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass (Scheme.Modules.isCoherent X)

end TauCeti.AlgebraicGeometry.CoherentSheaf

/-! ### Coherent derived subcategories, subobjects, quotients, and monoidal closure -/

namespace AlgebraicGeometry.Scheme.Modules

section DerivedCoherent

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- The cohomological derived subcategory `D_Coh(X)` of complexes in `DerivedCategory X.Modules`
whose cohomology sheaves `H^n(K)` are coherent for all `n : ℤ`. -/
def derivedCoherent : ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategory.cohomological (isCoherent X)

/-- Definitional unfolding of `Scheme.Modules.derivedCoherent`. -/
theorem derivedCoherent_def :
    derivedCoherent X = DerivedCategory.cohomological (isCoherent X) :=
  rfl

/-- Membership in `derivedCoherent X` (`D_Coh(X)`) is equivalent to every cohomology sheaf
`H^n(K)` (`n : ℤ`) being a coherent `𝒪_X`-module. -/
@[grind =]
theorem derivedCoherent_iff (K : DerivedCategory X.Modules) :
    derivedCoherent X K ↔
      ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj K).IsCoherent :=
  (DerivedCategory.cohomological_iff (isCoherent X) K).trans
    (forall_congr' fun _ ↦ isCoherent_apply _)

/-- The bounded coherent derived object property `Dᵇ_Coh(X) = D_Coh(X) ⊓ Dᵇ(X)` in
`DerivedCategory X.Modules`. -/
def derivedCoherentBounded : ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategory.cohomologicalBounded (isCoherent X)

/-- Definitional unfolding of `Scheme.Modules.derivedCoherentBounded`. -/
theorem derivedCoherentBounded_def :
    derivedCoherentBounded X = DerivedCategory.cohomologicalBounded (isCoherent X) :=
  rfl

/-- Membership in `derivedCoherentBounded X` (`Dᵇ_Coh(X)`) is equivalent to belonging to
`derivedCoherent X` and being bounded with respect to the canonical `t`-structure. -/
@[grind =]
theorem derivedCoherentBounded_iff (K : DerivedCategory X.Modules) :
    derivedCoherentBounded X K ↔
      derivedCoherent X K ∧ DerivedCategory.TStructure.t.bounded K :=
  DerivedCategory.cohomologicalBounded_iff (isCoherent X) K

/-- `derivedCoherent X` is a strictly full triangulated subcategory of
`DerivedCategory X.Modules`. -/
instance instIsTriangulatedDerivedCoherent : (derivedCoherent X).IsTriangulated :=
  DerivedCategory.instIsTriangulatedCohomological (isCoherent X)

/-- `derivedCoherent X` inherits the canonical `t`-structure on `DerivedCategory X.Modules`. -/
instance instHasInducedTStructureDerivedCoherent :
    (derivedCoherent X).HasInducedTStructure DerivedCategory.TStructure.t :=
  DerivedCategory.instHasInducedTStructureCohomological (isCoherent X)

/-- `derivedCoherentBounded X` (`Dᵇ_Coh(X)`) is a strictly full triangulated subcategory of
`DerivedCategory X.Modules`. -/
instance instIsTriangulatedDerivedCoherentBounded : (derivedCoherentBounded X).IsTriangulated :=
  DerivedCategory.instIsTriangulatedCohomologicalBounded (isCoherent X)

/-- `derivedCoherentBounded X` (`Dᵇ_Coh(X)`) inherits the canonical `t`-structure on
`DerivedCategory X.Modules`. -/
instance instHasInducedTStructureDerivedCoherentBounded :
    (derivedCoherentBounded X).HasInducedTStructure DerivedCategory.TStructure.t :=
  DerivedCategory.instHasInducedTStructureCohomologicalBounded (isCoherent X)

end DerivedCoherent

section SubobjectsQuotientsAndMonoidal

/-- A quasi-coherent finite-type subobject `i : K ⟶ M` of a coherent `𝒪_X`-module `M` is
coherent. -/
theorem isCoherent_of_mono_of_isFiniteType {X : Scheme.{u}} {K M : X.Modules} (i : K ⟶ M) [Mono i]
    [K.IsQuasicoherent] [K.IsFiniteType] [M.IsCoherent] : K.IsCoherent := by
  refine isCoherent_of_isCoherent_sections K fun U hU ↦ ?_
  have : Module.Finite Γ(X, U) Γ(K, U) := K.finite_sections_of_isAffineOpen U hU
  have : Module.IsCoherent Γ(X, U) Γ(M, U) := M.isCoherent_sections_of_isAffineOpen U hU
  have hmono : Mono (C := SheafOfModules X.ringCatSheaf) i :=
    inferInstanceAs (Mono (C := X.Modules) i)
  have hmap : Mono ((SheafOfModules.evaluation X.ringCatSheaf (op U)).map i) :=
    (SheafOfModules.evaluation X.ringCatSheaf (op U)).map_mono i
  let iU : Γ(K, U) →ₗ[Γ(X, U)] Γ(M, U) := ((sectionsFunctor U).map i).hom
  exact Module.IsCoherent.of_injective iU (by exact (ModuleCat.mono_iff_injective _).mp hmap)

/-- For a monomorphism `i : K ⟶ M` from a quasi-coherent `𝒪_X`-module `K` into a coherent
`𝒪_X`-module `M`, `K` is coherent if and only if `K` is of finite type; when this holds, the
quotient `cokernel i` is coherent as well (see `isCoherent_cokernel_of_isFiniteType`). -/
theorem isCoherent_iff_isFiniteType_of_mono {X : Scheme.{u}} {K M : X.Modules} (i : K ⟶ M) [Mono i]
    [K.IsQuasicoherent] [M.IsCoherent] : K.IsCoherent ↔ K.IsFiniteType :=
  ⟨fun h ↦ h.toIsFiniteType, fun _ ↦ isCoherent_of_mono_of_isFiniteType i⟩

/-- For a monomorphism `i : K ⟶ M` from a quasi-coherent `𝒪_X`-module `K` into a coherent
`𝒪_X`-module `M`, both `K` and `cokernel i` are coherent if and only if `K` is of finite type. -/
theorem isCoherent_and_cokernel_iff_isFiniteType_of_mono {X : Scheme.{u}} {K M : X.Modules}
    (i : K ⟶ M) [Mono i] [K.IsQuasicoherent] [M.IsCoherent] :
    (K.IsCoherent ∧ (cokernel i).IsCoherent) ↔ K.IsFiniteType :=
  ⟨fun h ↦ h.1.toIsFiniteType,
    fun _ ↦ ⟨isCoherent_of_mono_of_isFiniteType i, isCoherent_cokernel_of_isFiniteType i⟩⟩

/-- If `π : M ⟶ Q` is an epimorphism from a coherent `𝒪_X`-module `M` onto a finitely presented
`𝒪_X`-module `Q`, then `kernel π` is coherent. -/
theorem isCoherent_kernel_of_epi_of_isFinitePresentation {X : Scheme.{u}} {M Q : X.Modules}
    (π : M ⟶ Q) [Epi π] [M.IsCoherent] [Q.IsFinitePresentation] : (kernel π).IsCoherent := by
  have : Q.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation Q
  have : (kernel π).IsFiniteType := isFiniteType_kernel_of_epi π
  exact isCoherent_of_mono_of_isFiniteType (kernel.ι π)

/-- If `π : M ⟶ Q` is an epimorphism from a coherent `𝒪_X`-module `M` onto a finitely presented
`𝒪_X`-module `Q`, then `Q` is coherent. -/
theorem isCoherent_of_epi_of_isFinitePresentation {X : Scheme.{u}} {M Q : X.Modules}
    (π : M ⟶ Q) [Epi π] [hM : M.IsCoherent] [Q.IsFinitePresentation] : Q.IsCoherent := by
  have hK : (kernel π).IsCoherent := isCoherent_kernel_of_epi_of_isFinitePresentation π
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π)
      mono_f := inferInstance
      epi_g := inferInstance }
  exact isCoherent_X₃_of_shortExact hS hK hM

private lemma isCoherent_tensorObj_spec {R : CommRingCat.{u}} (F M : (Spec R).Modules)
    [F.IsFinitePresentation] [M.IsCoherent] : (F ⊗ M).IsCoherent := by
  have : F.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F
  let A : ModuleCat.{u} R := moduleSpecΓFunctor.obj F
  let B : ModuleCat.{u} R := moduleSpecΓFunctor.obj M
  let eF : (tilde A : (Spec R).Modules) ≅ F :=
    @asIso (Spec R).Modules _ _ _ ((tilde.adjunction (R := R)).counit.app F)
      (isIso_fromTildeΓ_of_isQuasicoherent F)
  let eM : (tilde B : (Spec R).Modules) ≅ M :=
    @asIso (Spec R).Modules _ _ _ ((tilde.adjunction (R := R)).counit.app M)
      (isIso_fromTildeΓ_of_isQuasicoherent M)
  have : Module.FinitePresentation R A := finitePresentation_moduleSpecΓ F
  have : Module.IsCoherent R B := (tilde_isCoherent_iff B).mp (IsCoherent.of_iso eM.symm)
  have : Module.IsCoherent R (A ⊗ B : ModuleCat.{u} R) :=
    inferInstanceAs (Module.IsCoherent R (TensorProduct R A B))
  have : (tilde.functor R).Monoidal := TauCeti.AlgebraicGeometry.tildeMonoidal
  let eμ : (tilde A : (Spec R).Modules) ⊗ tilde B ≅ tilde (A ⊗ B) :=
    Functor.Monoidal.μIso (tilde.functor R) A B
  exact IsCoherent.of_iso (eμ.symm ≪≫ tensorIso eF eM)

/-- **Tensor product stability of coherent `𝒪_X`-modules**: if `F` is of finite presentation and `M`
is coherent on `X`, then `F ⊗ M` is coherent on `X`. -/
instance instIsCoherentTensorObj {X : Scheme.{u}} (F M : X.Modules) [F.IsFinitePresentation]
    [M.IsCoherent] : (F ⊗ M).IsCoherent := by
  refine (isCoherent_iff_of_iSup_eq_top (F ⊗ M) (fun U : X.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top X)).mpr fun U ↦ ?_
  have hU : IsAffineOpen U.val := U.property
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let eμSpec : F.restrict hU.fromSpec ⊗ M.restrict hU.fromSpec ≅ (F ⊗ M).restrict hU.fromSpec :=
    asIso (Functor.LaxMonoidal.μ (restrictFunctor hU.fromSpec) F M)
  have : ((F ⊗ M).restrict hU.fromSpec).IsCoherent :=
    @IsCoherent.of_iso _ _ _ eμSpec (isCoherent_tensorObj_spec _ _)
  let eComp : ((F ⊗ M).restrict hU.fromSpec).restrict hU.isoSpec.hom ≅ (F ⊗ M).restrict U.val.ι :=
    ((restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app (F ⊗ M)).symm ≪≫
      (restrictFunctorCongr hU.isoSpec_hom_fromSpec).app (F ⊗ M)
  exact IsCoherent.of_iso eComp

/-- Symmetrical tensor product stability: if `M` is coherent and `F` is of finite presentation on
`X`, then `M ⊗ F` is coherent on `X`. -/
theorem isCoherent_tensorObj_of_left {X : Scheme.{u}} (M F : X.Modules) [M.IsCoherent]
    [F.IsFinitePresentation] : (M ⊗ F).IsCoherent :=
  IsCoherent.of_iso (β_ F M)

private lemma isCoherent_ihom_spec {R : CommRingCat.{u}} (F M : (Spec R).Modules)
    [F.IsFinitePresentation] [M.IsCoherent] : ((ihom F).obj M).IsCoherent := by
  have : F.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F
  let A : ModuleCat.{u} R := moduleSpecΓFunctor.obj F
  let B : ModuleCat.{u} R := moduleSpecΓFunctor.obj M
  let eF : (tilde A : (Spec R).Modules) ≅ F :=
    @asIso (Spec R).Modules _ _ _ ((tilde.adjunction (R := R)).counit.app F)
      (isIso_fromTildeΓ_of_isQuasicoherent F)
  let eM : (tilde B : (Spec R).Modules) ≅ M :=
    @asIso (Spec R).Modules _ _ _ ((tilde.adjunction (R := R)).counit.app M)
      (isIso_fromTildeΓ_of_isQuasicoherent M)
  have : Module.FinitePresentation R A := finitePresentation_moduleSpecΓ F
  have : Module.IsCoherent R B := (tilde_isCoherent_iff B).mp (IsCoherent.of_iso eM.symm)
  have : Module.IsCoherent R (A →ₗ[R] B) := inferInstance
  have : Module.IsCoherent R ((ihom A).obj B : ModuleCat.{u} R) :=
    Module.IsCoherent.of_equiv (ModuleCat.homLinearEquiv (M := A) (N := B)).symm
  let ePre : (ihom (tilde A : (Spec R).Modules)).obj (tilde B) ≅ (ihom F).obj (tilde B) :=
    { hom := (MonoidalClosed.pre eF.inv).app (tilde B)
      inv := (MonoidalClosed.pre eF.hom).app (tilde B)
      hom_inv_id := by simp [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      inv_hom_id := by simp [← NatTrans.comp_app, ← MonoidalClosed.pre_map] }
  let eIhom : tilde ((ihom A).obj B) ≅ (ihom F).obj M :=
    (TauCeti.AlgebraicGeometry.tildeIhomIso A).app B ≪≫ ePre ≪≫ (ihom F).mapIso eM
  exact IsCoherent.of_iso eIhom

private lemma isIso_restrictFunctor_ihomComparison_of_isIso {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsIso f] (M N : X.Modules) :
    IsIso (((restrictFunctor f).ihomComparison M).app N) := by
  let e : X ≅ Y := (asIso f).symm
  let E : X.Modules ≌ Y.Modules :=
    CategoryTheory.Equivalence.mk (restrictFunctor e.inv) (restrictFunctor e.hom)
      (restrictFunctorInvCompHomIso e).symm (restrictFunctorInvCompHomIso e.symm)
  have : (restrictFunctor f).IsEquivalence := inferInstanceAs E.functor.IsEquivalence
  have : IsIso ((restrictFunctor f).ihomComparison M) :=
    (restrictFunctor f).ihomComparison_isIso_of_equivalence M
  exact NatIso.isIso_app_of_isIso ((restrictFunctor f).ihomComparison M) N

/-- **Internal Hom stability of coherent `𝒪_X`-modules**: if `F` is of finite presentation and `M`
is coherent on `X`, then `((ihom F).obj M)` is coherent on `X`. -/
instance instIsCoherentIhomObj {X : Scheme.{u}} (F M : X.Modules) [F.IsFinitePresentation]
    [M.IsCoherent] : ((ihom F).obj M).IsCoherent := by
  refine (isCoherent_iff_of_iSup_eq_top ((ihom F).obj M) (fun U : X.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top X)).mpr fun U ↦ ?_
  have hU : IsAffineOpen U.val := U.property
  let eU : (((ihom F).obj M).restrict U.val.ι) ≅ (ihom (F.restrict U.val.ι)).obj
      (M.restrict U.val.ι) :=
    asIso (((restrictFunctor U.val.ι).ihomComparison F).app M)
  have hIsoSpec :
      IsIso (((restrictFunctor hU.isoSpec.inv).ihomComparison (F.restrict U.val.ι)).app
        (M.restrict U.val.ι)) :=
    isIso_restrictFunctor_ihomComparison_of_isIso hU.isoSpec.inv _ _
  let eSpec :
      ((ihom (F.restrict U.val.ι)).obj (M.restrict U.val.ι)).restrict hU.isoSpec.inv ≅
        (ihom ((F.restrict U.val.ι).restrict hU.isoSpec.inv)).obj
          ((M.restrict U.val.ι).restrict hU.isoSpec.inv) :=
    @asIso _ _ _ _ _ hIsoSpec
  have hCohSpec :
      (((ihom (F.restrict U.val.ι)).obj (M.restrict U.val.ι)).restrict hU.isoSpec.inv).IsCoherent :=
    @IsCoherent.of_iso _ _ _ eSpec.symm (isCoherent_ihom_spec _ _)
  have hCohU : ((ihom (F.restrict U.val.ι)).obj (M.restrict U.val.ι)).IsCoherent :=
    (isCoherent_restrict_iff_of_isIso _ hU.isoSpec.inv).mp hCohSpec
  exact @IsCoherent.of_iso _ _ _ eU.symm hCohU

end SubobjectsQuotientsAndMonoidal

end AlgebraicGeometry.Scheme.Modules
