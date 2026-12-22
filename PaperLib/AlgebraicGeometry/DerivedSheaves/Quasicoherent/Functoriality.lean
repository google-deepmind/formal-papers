module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine

import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Global Abelianity, Flat Derived Pullback, and Affine Derived Equivalence for `QCoh`

Global abelian structure on `QuasicoherentSheaf X` for arbitrary schemes `X : Scheme.{u}` (with no
Noetherian, quasi-compactness, or separation hypotheses), exactness of the canonical inclusion into
`X.Modules`, exactness and derived functors of flat pullback `derivedPullback` and
`boundedDerivedPullback`, derived inclusion into `D_QCoh(X)`, and triangulated affine derived
equivalences `affineDerivedEquiv` and `affineBoundedDerivedEquiv`.

## Main declarations

* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.abelianOfScheme`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesFiniteLimits_ι`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesFiniteColimits_ι`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.inclusionMod`.
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.instAdditivePullback`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.instPreservesFiniteColimitsPullback`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.instPreservesFiniteLimitsPullbackOfFlat`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.derivedPullback`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.boundedDerivedPullback`.
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.derivedQuasicoherent_inclusionMod`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.affineDerivedEquiv`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.affineBoundedDerivedEquiv`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

universe w w' u

namespace TauCeti.AlgebraicGeometry.QuasicoherentSheaf

open _root_.AlgebraicGeometry

/-! ### Global abelianity and exact inclusion of `QCoh(X)` -/

section GlobalAbelianAndInclusion
variable (X : Scheme.{u})

/-- **Global abelianity of `QCoh(X)`**: for an arbitrary scheme `X` (without Noetherian,
quasi-compactness, or separation assumptions), `QuasicoherentSheaf X` is an abelian category. -/
@[instance_reducible]
noncomputable def abelianOfScheme : Abelian (QuasicoherentSheaf X) := inferInstance

/-- The canonical inclusion `(_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι` from
`QuasicoherentSheaf X` to `_root_.SheafOfModules X.ringCatSheaf` preserves finite limits on every
scheme `X`. -/
theorem preservesFiniteLimits_ι :
    PreservesFiniteLimits (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι :=
  (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).preservesFiniteLimits_ι_of_isWeakSerreClass

/-- The canonical inclusion `(_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι` from
`QuasicoherentSheaf X` to `_root_.SheafOfModules X.ringCatSheaf` preserves finite colimits on every
scheme `X`. -/
theorem preservesFiniteColimits_ι :
    PreservesFiniteColimits (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι :=
  (_root_.SheafOfModules.isQuasicoherent
    X.ringCatSheaf).preservesFiniteColimits_ι_of_isWeakSerreClass

/-- The canonical exact inclusion functor `QuasicoherentSheaf X ⥤ X.Modules`. -/
def inclusionMod : QuasicoherentSheaf X ⥤ X.Modules where
  obj E := E.obj
  map f := f.hom

/-- Definitional unfolding of `QuasicoherentSheaf.inclusionMod`. -/
theorem inclusionMod_def :
    inclusionMod X = { obj := fun E ↦ E.obj, map := fun f ↦ f.hom } := rfl

/-- Object action of `inclusionMod X`: it sends a quasi-coherent sheaf `E` to its underlying
`𝒪_X`-module `E.obj`. -/
@[simp, grind =]
theorem inclusionMod_obj (E : QuasicoherentSheaf X) : (inclusionMod X).obj E = E.obj := rfl

/-- Morphism action of `inclusionMod X`: it sends a morphism `f` of quasi-coherent sheaves to its
underlying morphism `f.hom` in `X.Modules`. -/
@[simp, grind =]
theorem inclusionMod_map {E₁ E₂ : QuasicoherentSheaf X} (f : E₁ ⟶ E₂) :
    (inclusionMod X).map f = f.hom := rfl

/-- `inclusionMod X` is additive. -/
instance instAdditiveInclusionMod : (inclusionMod X).Additive :=
  inferInstanceAs (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.Additive

/-- `inclusionMod X` is faithful. -/
instance instFaithfulInclusionMod : (inclusionMod X).Faithful :=
  inferInstanceAs (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.Faithful

/-- `inclusionMod X` is full. -/
instance instFullInclusionMod : (inclusionMod X).Full :=
  inferInstanceAs (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.Full

/-- `inclusionMod X` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsInclusionMod :
    PreservesFiniteLimits (inclusionMod X) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  let P := _root_.SheafOfModules.isQuasicoherent X.ringCatSheaf
  have hlim : PreservesFiniteLimits P.ι := preservesFiniteLimits_ι X
  have hcolim : PreservesFiniteColimits P.ι := preservesFiniteColimits_ι X
  have hses : (S.map P.ι).ShortExact := hS.map_of_exact P.ι
  have hm : Mono (C := X.Modules) (P.ι.map S.f) := hses.mono_f
  exact ⟨ShortComplex.exact_of_f_is_kernel (S.map (inclusionMod X)) hses.fIsKernel, hm⟩

/-- `inclusionMod X` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsInclusionMod :
    PreservesFiniteColimits (inclusionMod X) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  let P := _root_.SheafOfModules.isQuasicoherent X.ringCatSheaf
  have hlim : PreservesFiniteLimits P.ι := preservesFiniteLimits_ι X
  have hcolim : PreservesFiniteColimits P.ι := preservesFiniteColimits_ι X
  have hses : (S.map P.ι).ShortExact := hS.map_of_exact P.ι
  have he : Epi (C := X.Modules) (P.ι.map S.g) := hses.epi_g
  exact ⟨ShortComplex.exact_of_g_is_cokernel (S.map (inclusionMod X)) hses.gIsCokernel, he⟩

end GlobalAbelianAndInclusion

/-! ### Flat pullback and derived pullback functors on `QCoh` -/

section FlatPullbackAndDerivedFunctors
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `QuasicoherentSheaf.pullback f` is an additive functor for any morphism of schemes `f`. -/
instance instAdditivePullback : (pullback f).Additive := by
  let PX := _root_.SheafOfModules.isQuasicoherent X.ringCatSheaf
  let PY := _root_.SheafOfModules.isQuasicoherent Y.ringCatSheaf
  let F_sh : _root_.SheafOfModules Y.ringCatSheaf ⥤ _root_.SheafOfModules X.ringCatSheaf :=
    Scheme.Modules.pullback f
  have : F_sh.Additive := inferInstanceAs (Scheme.Modules.pullback f).Additive
  refine { map_add := fun {E F} φ ψ ↦ PX.ι.map_injective ?_ }
  let e : pullback f ⋙ PX.ι ≅ PY.ι ⋙ F_sh := pullbackCompιIso f
  have h1 : PX.ι.map ((pullback f).map (φ + ψ)) =
      e.hom.app E ≫ F_sh.map (PY.ι.map (φ + ψ)) ≫ e.inv.app F :=
    (NatIso.naturality_2 e (φ + ψ)).symm
  have h2 : PX.ι.map ((pullback f).map φ) =
      e.hom.app E ≫ F_sh.map (PY.ι.map φ) ≫ e.inv.app F := (NatIso.naturality_2 e φ).symm
  have h3 : PX.ι.map ((pullback f).map ψ) =
      e.hom.app E ≫ F_sh.map (PY.ι.map ψ) ≫ e.inv.app F := (NatIso.naturality_2 e ψ).symm
  rw [PX.ι.map_add, h1, h2, h3, PY.ι.map_add, F_sh.map_add, Preadditive.add_comp,
    Preadditive.comp_add]

/-- `QuasicoherentSheaf.pullback f` preserves finite colimits for any morphism of schemes `f`. -/
noncomputable instance instPreservesFiniteColimitsPullback :
    PreservesFiniteColimits (pullback f) := by
  let PX := _root_.SheafOfModules.isQuasicoherent X.ringCatSheaf
  let PY := _root_.SheafOfModules.isQuasicoherent Y.ringCatSheaf
  let F_sh : _root_.SheafOfModules Y.ringCatSheaf ⥤ _root_.SheafOfModules X.ringCatSheaf :=
    Scheme.Modules.pullback f
  have : PreservesFiniteColimits PY.ι := preservesFiniteColimits_ι Y
  have : F_sh.IsLeftAdjoint := inferInstanceAs (Scheme.Modules.pullback f).IsLeftAdjoint
  have : PreservesFiniteColimits (PY.ι ⋙ F_sh) := comp_preservesFiniteColimits PY.ι F_sh
  have : PreservesFiniteColimits (pullback f ⋙ PX.ι) :=
    preservesFiniteColimits_of_natIso (pullbackCompιIso f).symm
  exact preservesFiniteColimits_of_reflects_of_preserves (pullback f) PX.ι

/-- **Exactness of flat pullback on `QCoh`**: along a flat morphism of schemes `f : X ⟶ Y`,
`QuasicoherentSheaf.pullback f` preserves finite limits (and hence is exact). -/
noncomputable instance instPreservesFiniteLimitsPullbackOfFlat [Flat f] :
    PreservesFiniteLimits (pullback f) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  let PX := _root_.SheafOfModules.isQuasicoherent X.ringCatSheaf
  let PY := _root_.SheafOfModules.isQuasicoherent Y.ringCatSheaf
  let F_sh : _root_.SheafOfModules Y.ringCatSheaf ⥤ _root_.SheafOfModules X.ringCatSheaf :=
    Scheme.Modules.pullback f
  have : F_sh.Additive := inferInstanceAs (Scheme.Modules.pullback f).Additive
  have hright := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (pullback f)).1 inferInstance S hS
  refine ⟨hright.1, (PX.mono_iff _).2 ?_⟩
  let e : pullback f ⋙ PX.ι ≅ PY.ι ⋙ F_sh := pullbackCompιIso f
  have hnat : PX.ι.map ((pullback f).map S.f) =
      e.hom.app S.X₁ ≫ F_sh.map (PY.ι.map S.f) ≫ e.inv.app S.X₂ :=
    (NatIso.naturality_2 e S.f).symm
  rw [hnat]
  have : Mono (PY.ι.map S.f) := (PY.mono_iff S.f).1 hS.mono_f
  have : F_sh.PreservesMonomorphisms := Scheme.Modules.preservesMonomorphisms_pullback_of_flat f
  have hm : Mono (C := _root_.SheafOfModules X.ringCatSheaf) (F_sh.map (PY.ι.map S.f)) :=
    F_sh.map_mono (PY.ι.map S.f)
  exact mono_comp' (IsIso.mono_of_iso _) (mono_comp' hm (IsIso.mono_of_iso _))

section DerivedFlatPullback
variable [Flat f] [HasDerivedCategory.{w} (QuasicoherentSheaf Y)]
  [HasDerivedCategory.{w'} (QuasicoherentSheaf X)]

/-- Triangulated unbounded derived pullback functor
`D(QCoh(Y)) ⥤ D(QCoh(X))` along a flat morphism of schemes `f : X ⟶ Y`. -/
noncomputable def derivedPullback :
    DerivedCategory (QuasicoherentSheaf Y) ⥤ DerivedCategory (QuasicoherentSheaf X) :=
  (pullback f).mapDerivedCategory

/-- Definitional unfolding of `QuasicoherentSheaf.derivedPullback`. -/
theorem derivedPullback_def : derivedPullback f = (pullback f).mapDerivedCategory := rfl

/-- Object action of `derivedPullback f`. -/
@[simp, grind =]
theorem derivedPullback_obj (K : DerivedCategory (QuasicoherentSheaf Y)) :
    (derivedPullback f).obj K = (pullback f).mapDerivedCategory.obj K := rfl

/-- Morphism action of `derivedPullback f`. -/
@[simp, grind =]
theorem derivedPullback_map {K L : DerivedCategory (QuasicoherentSheaf Y)} (φ : K ⟶ L) :
    (derivedPullback f).map φ = (pullback f).mapDerivedCategory.map φ := rfl

/-- `derivedPullback f` commutes with integer shifts. -/
noncomputable instance instCommShiftDerivedPullback : (derivedPullback f).CommShift ℤ :=
  inferInstanceAs ((pullback f).mapDerivedCategory.CommShift ℤ)

/-- `derivedPullback f` is a triangulated functor. -/
instance instIsTriangulatedDerivedPullback : (derivedPullback f).IsTriangulated :=
  inferInstanceAs (pullback f).mapDerivedCategory.IsTriangulated

/-- Triangulated bounded derived pullback functor `Dᵇ(QCoh(Y)) ⥤ Dᵇ(QCoh(X))` along a flat
morphism of schemes `f : X ⟶ Y`. -/
noncomputable def boundedDerivedPullback :
    DerivedCategory.Bounded (QuasicoherentSheaf Y) ⥤
      DerivedCategory.Bounded (QuasicoherentSheaf X) :=
  (pullback f).mapBoundedDerivedCategory

/-- Definitional unfolding of `QuasicoherentSheaf.boundedDerivedPullback`. -/
theorem boundedDerivedPullback_def :
    boundedDerivedPullback f = (pullback f).mapBoundedDerivedCategory := rfl

/-- Object action of `boundedDerivedPullback f`. -/
@[simp, grind =]
theorem boundedDerivedPullback_obj (K : DerivedCategory.Bounded (QuasicoherentSheaf Y)) :
    (boundedDerivedPullback f).obj K = (pullback f).mapBoundedDerivedCategory.obj K := rfl

/-- Morphism action of `boundedDerivedPullback f`. -/
@[simp, grind =]
theorem boundedDerivedPullback_map {K L : DerivedCategory.Bounded (QuasicoherentSheaf Y)}
    (φ : K ⟶ L) :
    (boundedDerivedPullback f).map φ = (pullback f).mapBoundedDerivedCategory.map φ := rfl

/-- `boundedDerivedPullback f` commutes with integer shifts. -/
noncomputable instance instCommShiftBoundedDerivedPullback :
    (boundedDerivedPullback f).CommShift ℤ :=
  inferInstanceAs ((pullback f).mapBoundedDerivedCategory.CommShift ℤ)

/-- `boundedDerivedPullback f` is a triangulated functor. -/
instance instIsTriangulatedBoundedDerivedPullback :
    Functor.IsTriangulated (boundedDerivedPullback f) :=
  inferInstanceAs (Functor.IsTriangulated (pullback f).mapBoundedDerivedCategory)

end DerivedFlatPullback

end FlatPullbackAndDerivedFunctors

/-! ### Derived inclusion and affine derived equivalences -/

section DerivedInclusionAndAffineEquiv

/-- For any scheme `X` whose category `QuasicoherentSheaf X` admits a derived category, the derived
inclusion `(inclusionMod X).mapDerivedCategory` lands inside `derivedQuasicoherent X`. -/
theorem derivedQuasicoherent_inclusionMod (X : Scheme.{u})
    [HasDerivedCategory.{w} (QuasicoherentSheaf X)] [HasDerivedCategory.{w'} X.Modules]
    (K : DerivedCategory (QuasicoherentSheaf X)) :
    Scheme.Modules.derivedQuasicoherent X ((inclusionMod X).mapDerivedCategory.obj K) :=
  @DerivedCategory.cohomological_mapDerivedCategory (QuasicoherentSheaf X) _ _ _
    X.Modules _ _ _ (inclusionMod X) _ _ _ ⊤
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (Scheme.Modules.instIsClosedUnderIsomorphismsIsQuasicoherentMod X)
    (fun E _ ↦ E.property) K ((DerivedCategory.cohomological_iff ⊤ K).2 fun _ ↦ trivial)

/-- `(inclusionMod X).mapDerivedCategory` maps `D⁺(QCoh(X))` into `derivedQuasicoherentPlus X`. -/
theorem derivedQuasicoherentPlus_inclusionMod (X : Scheme.{u})
    [HasDerivedCategory.{w} (QuasicoherentSheaf X)] [HasDerivedCategory.{w'} X.Modules]
    {K : DerivedCategory (QuasicoherentSheaf X)} (hK : DerivedCategory.TStructure.t.plus K) :
    Scheme.Modules.derivedQuasicoherentPlus X ((inclusionMod X).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_inclusionMod X K,
    DerivedCategory.plus_mapDerivedCategory (inclusionMod X) hK⟩

/-- `(inclusionMod X).mapDerivedCategory` maps `D⁻(QCoh(X))` into `derivedQuasicoherentMinus X`. -/
theorem derivedQuasicoherentMinus_inclusionMod (X : Scheme.{u})
    [HasDerivedCategory.{w} (QuasicoherentSheaf X)] [HasDerivedCategory.{w'} X.Modules]
    {K : DerivedCategory (QuasicoherentSheaf X)} (hK : DerivedCategory.TStructure.t.minus K) :
    Scheme.Modules.derivedQuasicoherentMinus X ((inclusionMod X).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_inclusionMod X K,
    DerivedCategory.minus_mapDerivedCategory (inclusionMod X) hK⟩

/-- `(inclusionMod X).mapDerivedCategory` maps `Dᵇ(QCoh(X))` into
`derivedQuasicoherentBounded X`. -/
theorem derivedQuasicoherentBounded_inclusionMod (X : Scheme.{u})
    [HasDerivedCategory.{w} (QuasicoherentSheaf X)] [HasDerivedCategory.{w'} X.Modules]
    {K : DerivedCategory (QuasicoherentSheaf X)} (hK : DerivedCategory.TStructure.t.bounded K) :
    Scheme.Modules.derivedQuasicoherentBounded X ((inclusionMod X).mapDerivedCategory.obj K) :=
  ⟨derivedQuasicoherent_inclusionMod X K, (inclusionMod X).bounded_mapDerivedCategory K hK⟩

section AffineDerived
variable (X : Scheme.{u}) [IsAffine X]

/-- Additivity of the forward functor of `QuasicoherentSheaf.affineEquiv X` on an affine scheme. -/
instance instAdditiveAffineEquivFunctor : (affineEquiv X).functor.Additive :=
  (affineEquiv X).functor.additive_of_preserves_binary_products

section AffineDerivedEquivs
variable [HasDerivedCategory.{w} (QuasicoherentSheaf X)]
  [HasDerivedCategory.{w'} (ModuleCat Γ(X, ⊤))]

/-- **Unbounded affine derived equivalence**: for an affine scheme `X`, `affineEquiv X` induces a
triangulated equivalence `D(QCoh(X)) ≌ D(Mod Γ(X, ⊤))`. -/
noncomputable def affineDerivedEquiv :
    DerivedCategory (QuasicoherentSheaf X) ≌ DerivedCategory (ModuleCat Γ(X, ⊤)) :=
  (affineEquiv X).mapDerivedCategory

/-- Definitional unfolding of `QuasicoherentSheaf.affineDerivedEquiv`. -/
theorem affineDerivedEquiv_def : affineDerivedEquiv X = (affineEquiv X).mapDerivedCategory := rfl

/-- The forward functor of `affineDerivedEquiv X` is the derived functor of
`(affineEquiv X).functor`. -/
@[simp, grind =] theorem affineDerivedEquiv_functor :
    (affineDerivedEquiv X).functor = (affineEquiv X).functor.mapDerivedCategory :=
  (affineEquiv X).mapDerivedCategory_functor

/-- The inverse functor of `affineDerivedEquiv X` is the derived functor of
`(affineEquiv X).inverse`. -/
@[simp, grind =] theorem affineDerivedEquiv_inverse :
    (affineDerivedEquiv X).inverse = (affineEquiv X).inverse.mapDerivedCategory :=
  (affineEquiv X).mapDerivedCategory_inverse

/-- Forward functor of `affineDerivedEquiv X` commutes with integer shifts. -/
noncomputable instance instCommShiftAffineDerivedEquivFunctor :
    (affineDerivedEquiv X).functor.CommShift ℤ :=
  inferInstanceAs ((affineEquiv X).mapDerivedCategory.functor.CommShift ℤ)

/-- Inverse functor of `affineDerivedEquiv X` commutes with integer shifts. -/
noncomputable instance instCommShiftAffineDerivedEquivInverse :
    (affineDerivedEquiv X).inverse.CommShift ℤ :=
  inferInstanceAs ((affineEquiv X).mapDerivedCategory.inverse.CommShift ℤ)

/-- `affineDerivedEquiv X` commutes with integer shifts. -/
instance instCommShiftAffineDerivedEquiv : (affineDerivedEquiv X).CommShift ℤ :=
  inferInstanceAs ((affineEquiv X).mapDerivedCategory.CommShift ℤ)

/-- Forward functor of `affineDerivedEquiv X` is triangulated. -/
instance instIsTriangulatedAffineDerivedEquivFunctor :
    (affineDerivedEquiv X).functor.IsTriangulated :=
  inferInstanceAs (affineEquiv X).mapDerivedCategory.functor.IsTriangulated

/-- Inverse functor of `affineDerivedEquiv X` is triangulated. -/
instance instIsTriangulatedAffineDerivedEquivInverse :
    (affineDerivedEquiv X).inverse.IsTriangulated :=
  inferInstanceAs (affineEquiv X).mapDerivedCategory.inverse.IsTriangulated

/-- `affineDerivedEquiv X` is a triangulated equivalence. -/
instance instIsTriangulatedAffineDerivedEquiv : (affineDerivedEquiv X).IsTriangulated :=
  inferInstanceAs (affineEquiv X).mapDerivedCategory.IsTriangulated

/-- **Bounded affine derived equivalence**: for an affine scheme `X`, `affineEquiv X` induces a
triangulated equivalence `Dᵇ(QCoh(X)) ≌ Dᵇ(Mod Γ(X, ⊤))`. -/
noncomputable def affineBoundedDerivedEquiv :
    DerivedCategory.Bounded (QuasicoherentSheaf X) ≌
      DerivedCategory.Bounded (ModuleCat Γ(X, ⊤)) :=
  (affineEquiv X).mapBoundedDerivedCategory

/-- Definitional unfolding of `QuasicoherentSheaf.affineBoundedDerivedEquiv`. -/
theorem affineBoundedDerivedEquiv_def :
    affineBoundedDerivedEquiv X = (affineEquiv X).mapBoundedDerivedCategory := rfl

/-- The forward functor of `affineBoundedDerivedEquiv X` is the bounded derived functor of
`(affineEquiv X).functor`. -/
@[simp, grind =] theorem affineBoundedDerivedEquiv_functor :
    (affineBoundedDerivedEquiv X).functor = (affineEquiv X).functor.mapBoundedDerivedCategory :=
  (affineEquiv X).mapBoundedDerivedCategory_functor

/-- The inverse functor of `affineBoundedDerivedEquiv X` is the bounded derived functor of
`(affineEquiv X).inverse`. -/
@[simp, grind =] theorem affineBoundedDerivedEquiv_inverse :
    (affineBoundedDerivedEquiv X).inverse = (affineEquiv X).inverse.mapBoundedDerivedCategory :=
  (affineEquiv X).mapBoundedDerivedCategory_inverse

/-- Forward functor of `affineBoundedDerivedEquiv X` commutes with integer shifts. -/
noncomputable instance instCommShiftAffineBoundedDerivedEquivFunctor :
    (affineBoundedDerivedEquiv X).functor.CommShift ℤ :=
  inferInstanceAs ((affineEquiv X).mapBoundedDerivedCategory.functor.CommShift ℤ)

/-- Forward functor of `affineBoundedDerivedEquiv X` is triangulated. -/
instance instIsTriangulatedAffineBoundedDerivedEquivFunctor :
    (affineBoundedDerivedEquiv X).functor.IsTriangulated :=
  inferInstanceAs (affineEquiv X).mapBoundedDerivedCategory.functor.IsTriangulated

end AffineDerivedEquivs
end AffineDerived

end DerivedInclusionAndAffineEquiv

end TauCeti.AlgebraicGeometry.QuasicoherentSheaf
