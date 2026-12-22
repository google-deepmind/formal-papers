module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.WeakSerre
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre

import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Weak Serre Structure and Derived Categories of Quasi-Coherent Sheaves

Extension closure and weak Serre structure of quasi-coherent sheaves `QCoh(X)` on arbitrary
schemes `X : Scheme.{u}` (with no Noetherian, quasi-compactness, or separation hypotheses),
together with the triangulated, `t`-structural, heart-equivalence, Zariski-local, and exact
ambient-pullback theory of `D_QCoh(X)`, `D⁺_QCoh(X)`, `D⁻_QCoh(X)`, and `Dᵇ_QCoh(X)` inside
`DerivedCategory X.Modules`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.instIsQuasicoherentZero`,
  `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_X₁_of_shortExact`,
  `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_X₂_of_shortExact`,
  `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_X₃_of_shortExact`,
  `AlgebraicGeometry.Scheme.Modules.instIsClosedUnderExtensionsIsQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.instIsWeakSerreClassIsQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.instIsWeakSerreClassIsQuasicoherentMod`.
* `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherentPlus`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherentMinus`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherentBounded`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherent_singleFunctor_obj_iff`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherentHeartEquiv`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherent_restrictFunctor`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherent_iff_of_iSup_eq_top`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherent_pullback`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated ZeroObject

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

/-! ### Extension closure and weak Serre structure of `QCoh(X)` -/

section ExtensionClosure

/-- The zero `𝒪_X`-module on any scheme `X` is quasi-coherent, as the colimit of the empty diagram
of quasi-coherent sheaves. -/
instance instIsQuasicoherentZero (X : Scheme.{u}) : (0 : X.Modules).IsQuasicoherent :=
  TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
    (K := Functor.empty.{0} X.Modules) (fun j ↦ j.as.elim)
    (IsZero.isInitial (isZero_zero X.Modules))

private theorem isQuasicoherent_X₂_of_shortExact_spec {R : CommRingCat.{u}}
    {S : ShortComplex (Spec R).Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    S.X₂.IsQuasicoherent := by
  let ΓF := moduleSpecΓFunctor (R := R)
  have : ΓF.Additive := ΓF.additive_of_preserves_binary_products
  have : (tilde.functor R).Additive := (tilde.functor R).additive_of_preserves_binary_products
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono ΓF).1 inferInstance S hS
  have hsurj : Function.Surjective (ΓF.map S.g).hom :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hS
      (Scheme.Modules.subsingleton_cohomology_succ_of_isAffine S.X₁ 0)
  have hepi : Epi (ΓF.map S.g) := (ModuleCat.epi_iff_surjective _).2 hsurj
  have hSΓ : (S.map ΓF).ShortExact := { exact := hleft.1, mono_f := hleft.2, epi_g := hepi }
  have hStilde : ((S.map ΓF).map (tilde.functor R)).ShortExact :=
    hSΓ.map_of_exact (tilde.functor R)
  let ε := (tilde.adjunction (R := R)).counit
  let φ : (S.map ΓF).map (tilde.functor R) ⟶ S :=
    { τ₁ := ε.app S.X₁, τ₂ := ε.app S.X₂, τ₃ := ε.app S.X₃,
      comm₁₂ := (ε.naturality S.f).symm, comm₂₃ := (ε.naturality S.g).symm }
  have : IsIso φ.τ₁ := isIso_fromTildeΓ_of_isQuasicoherent S.X₁
  have : IsIso φ.τ₃ := isIso_fromTildeΓ_of_isQuasicoherent S.X₃
  have hτ₂ : IsIso φ.τ₂ := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hStilde hS
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (@asIso _ _ _ _ φ.τ₂ hτ₂)
    (inferInstanceAs ((tilde.functor R).obj (ΓF.obj S.X₂)).IsQuasicoherent)

private theorem isQuasicoherent_X₂_of_shortExact_affine {X : Scheme.{u}} [IsAffine X]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    S.X₂.IsQuasicoherent := by
  let F := restrictFunctor X.isoSpec.inv
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  have : (S.map F).X₁.IsQuasicoherent := isQuasicoherent_restrictFunctor _ S.X₁
  have : (S.map F).X₃.IsQuasicoherent := isQuasicoherent_restrictFunctor _ S.X₃
  exact (isQuasicoherent_restrict_iff_of_isIso S.X₂ X.isoSpec.inv).1
    (isQuasicoherent_X₂_of_shortExact_spec hSF)

/-- **Extension closure of quasi-coherent sheaves on an arbitrary scheme**: in any short exact
sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` in `X.Modules`, if `F₁` and `F₃` are quasi-coherent, then `F₂` is
quasi-coherent. -/
theorem isQuasicoherent_X₂_of_shortExact {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₁ : S.X₁.IsQuasicoherent) (h₃ : S.X₃.IsQuasicoherent) :
    S.X₂.IsQuasicoherent := by
  have := h₁
  have := h₃
  refine (isQuasicoherent_iff_forall_affineOpens S.X₂).2 fun U ↦ ?_
  let F := restrictFunctor U.val.ι
  have : IsAffine U.val.toScheme := U.property
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  have : (S.map F).X₁.IsQuasicoherent := isQuasicoherent_restrictFunctor _ S.X₁
  have : (S.map F).X₃.IsQuasicoherent := isQuasicoherent_restrictFunctor _ S.X₃
  exact isQuasicoherent_X₂_of_shortExact_affine hSF

/-- **Weak Serre structure of `QCoh(X)`**: `SheafOfModules.isQuasicoherent X.ringCatSheaf` is a
weak Serre class in `SheafOfModules X.ringCatSheaf` for every scheme `X`. -/
instance instIsWeakSerreClassIsQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsWeakSerreClass where

/-- Left two-out-of-three short-exact closure for `IsQuasicoherent` in `X.Modules`: in any short
exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0`, if `F₂` and `F₃` are quasi-coherent, then `F₁` is
quasi-coherent. -/
theorem isQuasicoherent_X₁_of_shortExact {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₂ : S.X₂.IsQuasicoherent) (h₃ : S.X₃.IsQuasicoherent) :
    S.X₁.IsQuasicoherent := by
  have := h₂; have := h₃; have : Mono S.f := hS.mono_f
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (limit.isoLimitCone ⟨_, hS.fIsKernel⟩) (isQuasicoherent_kernel S.g)

/-- Right two-out-of-three short-exact closure for `IsQuasicoherent` in `X.Modules`: in any short
exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0`, if `F₁` and `F₂` are quasi-coherent, then `F₃` is
quasi-coherent. -/
theorem isQuasicoherent_X₃_of_shortExact {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₁ : S.X₁.IsQuasicoherent) (h₂ : S.X₂.IsQuasicoherent) :
    S.X₃.IsQuasicoherent := by
  have := h₁; have := h₂; have : Epi S.g := hS.epi_g
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (colimit.isoColimitCocone ⟨_, hS.gIsCokernel⟩) (isQuasicoherent_cokernel S.f)

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` in `X.Modules` with `F₁` quasi-coherent, `F₂`
is quasi-coherent if and only if `F₃` is quasi-coherent. -/
theorem isQuasicoherent_X₂_iff_of_shortExact_left {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₁ : S.X₁.IsQuasicoherent) :
    S.X₂.IsQuasicoherent ↔ S.X₃.IsQuasicoherent :=
  ⟨isQuasicoherent_X₃_of_shortExact hS h₁, isQuasicoherent_X₂_of_shortExact hS h₁⟩

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` in `X.Modules` with `F₃` quasi-coherent, `F₂`
is quasi-coherent if and only if `F₁` is quasi-coherent. -/
theorem isQuasicoherent_X₂_iff_of_shortExact_right {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₃ : S.X₃.IsQuasicoherent) :
    S.X₂.IsQuasicoherent ↔ S.X₁.IsQuasicoherent :=
  ⟨fun h₂ ↦ isQuasicoherent_X₁_of_shortExact hS h₂ h₃,
    fun h₁ ↦ isQuasicoherent_X₂_of_shortExact hS h₁ h₃⟩

/-- Isomorphism closure of `SheafOfModules.isQuasicoherent X.ringCatSheaf` viewed as an object
property on `X.Modules`. -/
instance instIsClosedUnderIsomorphismsIsQuasicoherentMod (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) where
  of_iso e h := (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e h

/-- Zero-object containment of `SheafOfModules.isQuasicoherent X.ringCatSheaf` viewed as an object
property on `X.Modules`. -/
instance instContainsZeroIsQuasicoherentMod (X : Scheme.{u}) :
    ObjectProperty.ContainsZero (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) where
  exists_zero := ⟨(0 : X.Modules), isZero_zero X.Modules, instIsQuasicoherentZero X⟩

/-- Kernel closure of `SheafOfModules.isQuasicoherent X.ringCatSheaf` viewed as an object property
on `X.Modules`. -/
instance instIsClosedUnderKernelsIsQuasicoherentMod (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderKernels (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have := hM; have := hN
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (limit.isoLimitCone ⟨k, hk⟩) (isQuasicoherent_kernel f)

/-- Cokernel closure of `SheafOfModules.isQuasicoherent X.ringCatSheaf` viewed as an object
property on `X.Modules`. -/
instance instIsClosedUnderCokernelsIsQuasicoherentMod (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderCokernels (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have := hM; have := hN
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (colimit.isoColimitCocone ⟨k, hk⟩) (isQuasicoherent_cokernel f)

/-- Extension closure of `SheafOfModules.isQuasicoherent X.ringCatSheaf` viewed as an object
property on `X.Modules`. -/
instance instIsClosedUnderExtensionsIsQuasicoherentMod (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderExtensions (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) where
  prop_X₂_of_shortExact := isQuasicoherent_X₂_of_shortExact

/-- Weak Serre structure of `SheafOfModules.isQuasicoherent X.ringCatSheaf` viewed as an object
property on `X.Modules`. -/
instance instIsWeakSerreClassIsQuasicoherentMod (X : Scheme.{u}) :
    ObjectProperty.IsWeakSerreClass (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) where

end ExtensionClosure

/-! ### Derived categories of sheaves with quasi-coherent cohomology -/

section DerivedQuasicoherentDefs
variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- The quasi-coherent derived object property `D_QCoh(X)` on `DerivedCategory X.Modules`,
consisting of complexes whose cohomology sheaf `H^n(K)` is quasi-coherent for every `n : ℤ`. -/
def derivedQuasicoherent : ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategory.cohomological (C := X.Modules) (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- Definitional unfolding of `Scheme.Modules.derivedQuasicoherent`. -/
theorem derivedQuasicoherent_def :
    derivedQuasicoherent X =
      DerivedCategory.cohomological (C := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf) := rfl

/-- Membership in `derivedQuasicoherent X` holds if and only if every cohomology sheaf
`H^n(K)` is quasi-coherent. -/
@[grind =]
theorem derivedQuasicoherent_iff (K : DerivedCategory X.Modules) :
    derivedQuasicoherent X K ↔
      ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj K).IsQuasicoherent :=
  DerivedCategory.cohomological_iff (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) K

/-- The bounded-below quasi-coherent derived object property `D⁺_QCoh(X) = D_QCoh(X) ⊓ D⁺(X)`. -/
def derivedQuasicoherentPlus : ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategory.cohomologicalPlus (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- Definitional unfolding of `Scheme.Modules.derivedQuasicoherentPlus`. -/
theorem derivedQuasicoherentPlus_def :
    derivedQuasicoherentPlus X =
      DerivedCategory.cohomologicalPlus (C := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf) := rfl

/-- Membership in `derivedQuasicoherentPlus X` holds if and only if `K` lies in
`derivedQuasicoherent X` and is bounded below for `DerivedCategory.TStructure.t`. -/
@[simp, grind =]
theorem derivedQuasicoherentPlus_iff (K : DerivedCategory X.Modules) :
    derivedQuasicoherentPlus X K ↔
      derivedQuasicoherent X K ∧ DerivedCategory.TStructure.t.plus K :=
  DerivedCategory.cohomologicalPlus_iff (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) K

/-- The bounded-above quasi-coherent derived object property `D⁻_QCoh(X) = D_QCoh(X) ⊓ D⁻(X)`. -/
def derivedQuasicoherentMinus : ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategory.cohomologicalMinus (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- Definitional unfolding of `Scheme.Modules.derivedQuasicoherentMinus`. -/
theorem derivedQuasicoherentMinus_def :
    derivedQuasicoherentMinus X =
      DerivedCategory.cohomologicalMinus (C := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf) := rfl

/-- Membership in `derivedQuasicoherentMinus X` holds if and only if `K` lies in
`derivedQuasicoherent X` and is bounded above for `DerivedCategory.TStructure.t`. -/
@[simp, grind =]
theorem derivedQuasicoherentMinus_iff (K : DerivedCategory X.Modules) :
    derivedQuasicoherentMinus X K ↔
      derivedQuasicoherent X K ∧ DerivedCategory.TStructure.t.minus K :=
  DerivedCategory.cohomologicalMinus_iff (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) K

/-- The bounded quasi-coherent derived object property `Dᵇ_QCoh(X) = D_QCoh(X) ⊓ Dᵇ(X)`. -/
def derivedQuasicoherentBounded : ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategory.cohomologicalBounded (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- Definitional unfolding of `Scheme.Modules.derivedQuasicoherentBounded`. -/
theorem derivedQuasicoherentBounded_def :
    derivedQuasicoherentBounded X =
      DerivedCategory.cohomologicalBounded (C := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf) := rfl

/-- Membership in `derivedQuasicoherentBounded X` holds if and only if `K` lies in
`derivedQuasicoherent X` and is bounded for `DerivedCategory.TStructure.t`. -/
@[simp, grind =]
theorem derivedQuasicoherentBounded_iff (K : DerivedCategory X.Modules) :
    derivedQuasicoherentBounded X K ↔
      derivedQuasicoherent X K ∧ DerivedCategory.TStructure.t.bounded K :=
  DerivedCategory.cohomologicalBounded_iff (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) K

end DerivedQuasicoherentDefs

/-! ### Triangulated structure, `t`-structures, heart equivalence, and Zariski locality -/

section TriangulatedAndLocality
variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- `derivedQuasicoherent X` is closed under isomorphisms in `DerivedCategory X.Modules`. -/
instance instIsClosedUnderIsomorphismsDerivedQuasicoherent :
    (derivedQuasicoherent X).IsClosedUnderIsomorphisms :=
  DerivedCategory.instIsClosedUnderIsomorphismsCohomological (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherent X` contains the zero object of `DerivedCategory X.Modules`. -/
instance instContainsZeroDerivedQuasicoherent :
    (derivedQuasicoherent X).ContainsZero :=
  DerivedCategory.instContainsZeroCohomological (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherent X` is stable under all integer shifts `⟦k⟧` (`k : ℤ`). -/
instance instIsStableUnderShiftDerivedQuasicoherent :
    (derivedQuasicoherent X).IsStableUnderShift ℤ :=
  DerivedCategory.instIsStableUnderShiftCohomological (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherent X` is a strictly full triangulated subcategory of
`DerivedCategory X.Modules`. -/
instance instIsTriangulatedDerivedQuasicoherent :
    (derivedQuasicoherent X).IsTriangulated :=
  DerivedCategory.instIsTriangulatedCohomological (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- Canonical lower truncation `τ_{≤ n}` preserves `derivedQuasicoherent X` for every `n : ℤ`. -/
theorem derivedQuasicoherent_truncLE {K : DerivedCategory X.Modules}
    (hK : derivedQuasicoherent X K) (n : ℤ) :
    derivedQuasicoherent X ((DerivedCategory.TStructure.t.truncLE n).obj K) :=
  DerivedCategory.cohomological_truncLE (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) hK n

/-- Canonical upper truncation `τ_{≥ n}` preserves `derivedQuasicoherent X` for every `n : ℤ`. -/
theorem derivedQuasicoherent_truncGE {K : DerivedCategory X.Modules}
    (hK : derivedQuasicoherent X K) (n : ℤ) :
    derivedQuasicoherent X ((DerivedCategory.TStructure.t.truncGE n).obj K) :=
  DerivedCategory.cohomological_truncGE (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) hK n

/-- `derivedQuasicoherent X` inherits the canonical `t`-structure from
`DerivedCategory.TStructure.t`. -/
instance instHasInducedTStructureDerivedQuasicoherent :
    (derivedQuasicoherent X).HasInducedTStructure DerivedCategory.TStructure.t :=
  DerivedCategory.instHasInducedTStructureCohomological (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherentPlus X` is a strictly full triangulated subcategory of
`DerivedCategory X.Modules`. -/
instance instIsTriangulatedDerivedQuasicoherentPlus :
    (derivedQuasicoherentPlus X).IsTriangulated :=
  DerivedCategory.instIsTriangulatedCohomologicalPlus (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherentPlus X` inherits the canonical `t`-structure from
`DerivedCategory.TStructure.t`. -/
instance instHasInducedTStructureDerivedQuasicoherentPlus :
    (derivedQuasicoherentPlus X).HasInducedTStructure DerivedCategory.TStructure.t :=
  DerivedCategory.instHasInducedTStructureCohomologicalPlus (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherentMinus X` is a strictly full triangulated subcategory of
`DerivedCategory X.Modules`. -/
instance instIsTriangulatedDerivedQuasicoherentMinus :
    (derivedQuasicoherentMinus X).IsTriangulated :=
  DerivedCategory.instIsTriangulatedCohomologicalMinus (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherentMinus X` inherits the canonical `t`-structure from
`DerivedCategory.TStructure.t`. -/
instance instHasInducedTStructureDerivedQuasicoherentMinus :
    (derivedQuasicoherentMinus X).HasInducedTStructure DerivedCategory.TStructure.t :=
  DerivedCategory.instHasInducedTStructureCohomologicalMinus (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherentBounded X` is a strictly full triangulated subcategory of
`DerivedCategory X.Modules`. -/
instance instIsTriangulatedDerivedQuasicoherentBounded :
    (derivedQuasicoherentBounded X).IsTriangulated :=
  DerivedCategory.instIsTriangulatedCohomologicalBounded (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `derivedQuasicoherentBounded X` inherits the canonical `t`-structure from
`DerivedCategory.TStructure.t`. -/
instance instHasInducedTStructureDerivedQuasicoherentBounded :
    (derivedQuasicoherentBounded X).HasInducedTStructure DerivedCategory.TStructure.t :=
  DerivedCategory.instHasInducedTStructureCohomologicalBounded (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- On `DerivedCategory.Q.obj K`, membership in `derivedQuasicoherent X` is degreewise
quasi-coherence of `K.homology n`. -/
@[grind =]
theorem derivedQuasicoherent_Q_obj_iff (K : CochainComplex X.Modules ℤ) :
    derivedQuasicoherent X (DerivedCategory.Q.obj K) ↔ ∀ n : ℤ, (K.homology n).IsQuasicoherent :=
  DerivedCategory.cohomological_Q_obj_iff (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) K

/-- Shift invariance of `derivedQuasicoherent X`: `K⟦k⟧ ∈ D_QCoh(X) ↔ K ∈ D_QCoh(X)`. -/
@[simp, grind =]
theorem derivedQuasicoherent_shift_iff (K : DerivedCategory X.Modules) (k : ℤ) :
    derivedQuasicoherent X (K⟦k⟧) ↔ derivedQuasicoherent X K :=
  DerivedCategory.cohomological_shift_iff (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) K k

/-- **Single-complex criterion for `D_QCoh(X)`**: for any `m : ℤ` and `M : X.Modules`,
`(singleFunctor X.Modules m).obj M` lies in `derivedQuasicoherent X` iff `M.IsQuasicoherent`. -/
@[simp, grind =]
theorem derivedQuasicoherent_singleFunctor_obj_iff (m : ℤ) (M : X.Modules) :
    derivedQuasicoherent X ((DerivedCategory.singleFunctor X.Modules m).obj M) ↔
      M.IsQuasicoherent :=
  DerivedCategory.cohomological_singleFunctor_obj_iff (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) m M

/-- Single complexes of quasi-coherent sheaves belong to `derivedQuasicoherentBounded X`. -/
theorem derivedQuasicoherentBounded_singleFunctor_obj (m : ℤ) (M : X.Modules)
    [M.IsQuasicoherent] :
    derivedQuasicoherentBounded X ((DerivedCategory.singleFunctor X.Modules m).obj M) :=
  DerivedCategory.cohomologicalBounded_singleFunctor_obj (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) m ‹M.IsQuasicoherent›

/-- **Heart equivalence for `D_QCoh(X)`**: `QuasicoherentSheaf X` is equivalent to the heart of the
induced canonical `t`-structure on `derivedQuasicoherent X`. -/
noncomputable def derivedQuasicoherentHeartEquiv :
    TauCeti.AlgebraicGeometry.QuasicoherentSheaf X ≌
      ((derivedQuasicoherent X).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory :=
  let P_mod : ObjectProperty X.Modules := SheafOfModules.isQuasicoherent X.ringCatSheaf
  let e₀ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X ≌ P_mod.FullSubcategory :=
    { functor := { obj := fun E ↦ ⟨E.obj, E.property⟩, map := fun f ↦ P_mod.homMk f.hom },
      inverse := { obj := fun E ↦ ⟨E.obj, E.property⟩,
                   map := fun f ↦ ObjectProperty.homMk
                     (P := SheafOfModules.isQuasicoherent X.ringCatSheaf) f.hom },
      unitIso := Iso.refl _,
      counitIso := Iso.refl _ }
  e₀.trans (@DerivedCategory.cohomologicalHeartEquiv X.Modules _ _ _ P_mod
    (instIsClosedUnderIsomorphismsIsQuasicoherentMod X)
    (instContainsZeroIsQuasicoherentMod X) _ _)

/-- The forward functor of `derivedQuasicoherentHeartEquiv X` sends a quasi-coherent sheaf `E` to
`(DerivedCategory.singleFunctor X.Modules 0).obj E.obj` in the ambient derived category. -/
@[simp, grind =] theorem derivedQuasicoherentHeartEquiv_functor_obj_obj_obj
    (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X) :
    ((((derivedQuasicoherentHeartEquiv X).functor.obj E).obj).obj) =
      (DerivedCategory.singleFunctor X.Modules 0).obj E.obj := rfl

/-- The forward functor of `derivedQuasicoherentHeartEquiv X` acts on morphisms by
`DerivedCategory.singleFunctor X.Modules 0`. -/
@[simp, grind =] theorem derivedQuasicoherentHeartEquiv_functor_map_hom_hom
    {E₁ E₂ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X} (f : E₁ ⟶ E₂) :
    ((((derivedQuasicoherentHeartEquiv X).functor.map f).hom).hom) =
      (DerivedCategory.singleFunctor X.Modules 0).map f.hom := rfl

/-- The inverse functor of `derivedQuasicoherentHeartEquiv X` sends a heart object `K` to its
degree-`0` cohomology sheaf `(DerivedCategory.homologyFunctor X.Modules 0).obj K.obj.obj`. -/
@[simp, grind =] theorem derivedQuasicoherentHeartEquiv_inverse_obj_obj
    (K : ((derivedQuasicoherent X).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory) :
    (((derivedQuasicoherentHeartEquiv X).inverse.obj K).obj) =
      (DerivedCategory.homologyFunctor X.Modules 0).obj K.obj.obj := rfl

/-- The inverse functor of `derivedQuasicoherentHeartEquiv X` acts on morphisms by
`DerivedCategory.homologyFunctor X.Modules 0`. -/
@[simp, grind =] theorem derivedQuasicoherentHeartEquiv_inverse_map_hom
    {K₁ K₂ : ((derivedQuasicoherent X).tStructure
      DerivedCategory.TStructure.t).heart.FullSubcategory} (f : K₁ ⟶ K₂) :
    (((derivedQuasicoherentHeartEquiv X).inverse.map f).hom) =
      (DerivedCategory.homologyFunctor X.Modules 0).map f.hom.hom := rfl

section OpenRestriction
variable {X} {U : Scheme.{u}} [HasDerivedCategory.{w'} U.Modules] (j : U ⟶ X) [IsOpenImmersion j]

/-- Derived restriction along an open immersion `j : U ⟶ X` maps `derivedQuasicoherent X` into
`derivedQuasicoherent U`. -/
theorem derivedQuasicoherent_restrictFunctor {K : DerivedCategory X.Modules}
    (hK : derivedQuasicoherent X K) :
    derivedQuasicoherent U ((restrictFunctor j).mapDerivedCategory.obj K) :=
  @DerivedCategory.cohomological_mapDerivedCategory X.Modules _ _ _ U.Modules _ _ _
    (restrictFunctor j) _ _ _
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (SheafOfModules.isQuasicoherent U.ringCatSheaf)
    (instIsClosedUnderIsomorphismsIsQuasicoherentMod U)
    (fun M hM ↦ @isQuasicoherent_restrictFunctor _ _ j _ M hM) K hK

/-- Derived restriction along an open immersion preserves `derivedQuasicoherentPlus`. -/
theorem derivedQuasicoherentPlus_restrictFunctor {K : DerivedCategory X.Modules}
    (hK : derivedQuasicoherentPlus X K) :
    derivedQuasicoherentPlus U ((restrictFunctor j).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_restrictFunctor j hK.1,
    DerivedCategory.plus_mapDerivedCategory (restrictFunctor j) hK.2⟩

/-- Derived restriction along an open immersion preserves `derivedQuasicoherentMinus`. -/
theorem derivedQuasicoherentMinus_restrictFunctor {K : DerivedCategory X.Modules}
    (hK : derivedQuasicoherentMinus X K) :
    derivedQuasicoherentMinus U ((restrictFunctor j).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_restrictFunctor j hK.1,
    DerivedCategory.minus_mapDerivedCategory (restrictFunctor j) hK.2⟩

/-- Derived restriction along an open immersion preserves `derivedQuasicoherentBounded`. -/
theorem derivedQuasicoherentBounded_restrictFunctor {K : DerivedCategory X.Modules}
    (hK : derivedQuasicoherentBounded X K) :
    derivedQuasicoherentBounded U ((restrictFunctor j).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_restrictFunctor j hK.1,
    (restrictFunctor j).bounded_mapDerivedCategory K hK.2⟩

end OpenRestriction

/-- **Zariski open-cover locality of `D_QCoh(X)`**: for any open cover `U : ι → X.Opens` with
`⨆ i, U i = ⊤`, an object `K : DerivedCategory X.Modules` belongs to `derivedQuasicoherent X` if
and only if its restriction `(restrictFunctor (U i).ι).mapDerivedCategory.obj K` belongs to
`derivedQuasicoherent (U i)` for every `i`. -/
theorem derivedQuasicoherent_iff_of_iSup_eq_top {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] {ι : Sort*} (U : ι → X.Opens)
    [∀ i, HasDerivedCategory.{w'} (U i : Scheme.{u}).Modules] (hU : ⨆ i, U i = ⊤)
    (K : DerivedCategory X.Modules) :
    derivedQuasicoherent X K ↔
      ∀ i, derivedQuasicoherent (U i : Scheme.{u})
        ((restrictFunctor (U i).ι).mapDerivedCategory.obj K) := by
  refine ⟨fun hK i ↦ derivedQuasicoherent_restrictFunctor (U i).ι hK, fun h ↦ ?_⟩
  rw [derivedQuasicoherent_iff]
  intro n
  refine (isQuasicoherent_iff_of_iSup_eq_top
    ((DerivedCategory.homologyFunctor X.Modules n).obj K) U hU).2 fun i ↦ ?_
  have hin : (((DerivedCategory.homologyFunctor (U i : Scheme.{u}).Modules n).obj
      ((restrictFunctor (U i).ι).mapDerivedCategory.obj K))).IsQuasicoherent :=
    (derivedQuasicoherent_iff (U i : Scheme.{u}) _).1 (h i) n
  exact (SheafOfModules.isQuasicoherent (U i).toScheme.ringCatSheaf).prop_of_iso
    (DerivedCategory.mapDerivedCategoryHomologyIso
      (C := X.Modules) (D := (U i).toScheme.Modules)
      (restrictFunctor (U i).ι) K n) hin

/-- **Affine open-cover criterion for `D_QCoh(X)`**: `K : DerivedCategory X.Modules` belongs to
`derivedQuasicoherent X` iff its restriction to every affine open `U : X.affineOpens` belongs to
`derivedQuasicoherent U.1`. -/
theorem derivedQuasicoherent_iff_forall_affineOpens {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules]
    [∀ U : X.affineOpens, HasDerivedCategory.{w'} (U.val : Scheme.{u}).Modules]
    (K : DerivedCategory X.Modules) :
    derivedQuasicoherent X K ↔
      ∀ U : X.affineOpens, derivedQuasicoherent (U.val : Scheme.{u})
        ((restrictFunctor U.val.ι).mapDerivedCategory.obj K) :=
  derivedQuasicoherent_iff_of_iSup_eq_top (fun U : X.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top X) K

section AmbientPullback
variable {X} {Y : Scheme.{u}} [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y)
  [PreservesFiniteLimits (pullback f)]

/-- Whenever ambient module pullback `Scheme.Modules.pullback f` preserves finite limits, its
derived functor maps `derivedQuasicoherent Y` into `derivedQuasicoherent X`. -/
theorem derivedQuasicoherent_pullback {K : DerivedCategory Y.Modules}
    (hK : derivedQuasicoherent Y K) :
    derivedQuasicoherent X ((pullback f).mapDerivedCategory.obj K) :=
  @DerivedCategory.cohomological_mapDerivedCategory Y.Modules _ _ _ X.Modules _ _ _
    (pullback f) _ _ _
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (instIsClosedUnderIsomorphismsIsQuasicoherentMod X)
    (fun M hM ↦ @isQuasicoherent_pullback _ _ f M hM) K hK

/-- Ambient exact module pullback preserves `derivedQuasicoherentPlus`. -/
theorem derivedQuasicoherentPlus_pullback {K : DerivedCategory Y.Modules}
    (hK : derivedQuasicoherentPlus Y K) :
    derivedQuasicoherentPlus X ((pullback f).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_pullback f hK.1, DerivedCategory.plus_mapDerivedCategory (pullback f) hK.2⟩

/-- Ambient exact module pullback preserves `derivedQuasicoherentMinus`. -/
theorem derivedQuasicoherentMinus_pullback {K : DerivedCategory Y.Modules}
    (hK : derivedQuasicoherentMinus Y K) :
    derivedQuasicoherentMinus X ((pullback f).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_pullback f hK.1,
    DerivedCategory.minus_mapDerivedCategory (pullback f) hK.2⟩

/-- Ambient exact module pullback preserves `derivedQuasicoherentBounded`. -/
theorem derivedQuasicoherentBounded_pullback {K : DerivedCategory Y.Modules}
    (hK : derivedQuasicoherentBounded Y K) :
    derivedQuasicoherentBounded X ((pullback f).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_pullback f hK.1, (pullback f).bounded_mapDerivedCategory K hK.2⟩

end AmbientPullback

end TriangulatedAndLocality

end AlgebraicGeometry.Scheme.Modules
