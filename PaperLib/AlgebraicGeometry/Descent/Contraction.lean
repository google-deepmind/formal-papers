module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.GeometricFibers
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power

import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GlueMorphisms
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Restrict
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.ULift

/-!
# Scheme Contractions, Categorical Quotients, Clopen Rigidity, and Fpqc Descent

Contraction morphisms of schemes $c : X \to Y$: topological quotient maps with section ring
isomorphisms $c^\sharp_U : \Gamma(Y, U) \xrightarrow{\sim} \Gamma(X, c^{-1}(U))$ for all opens
$U \subseteq Y$ (equivalently, $\eta_c : \mathcal{O}_Y \xrightarrow{\sim} c_* \mathcal{O}_X$).

## Main declarations

- `AlgebraicGeometry.Scheme.Hom.IsContraction`, `isContraction_def`, `isContraction_iff`,
  `forall_isIso_app_iff_isIso_unit`, `isContraction_iff_isQuotientMap_and_isIso_unit`,
  `forall_isIso_app_iff_isIso_c`, `isContraction_iff_isQuotientMap_and_isIso_c`,
  `IsContraction.isIso_c`, `IsContraction.of_isIso`, `IsContraction.comp`,
  `instIsContractionMorphismRestrict`, `instIsContractionResLE`, `IsContraction.of_isClosedMap`,
  `IsContraction.of_universallyClosed`, `IsContraction.of_universallyClosed_of_isIso_c`,
  `IsContraction.instIsStableUnderComposition`, `IsContraction.instIsMultiplicative`:
  contractions, module-unit and comorphism characterizations, and closure properties.
- `IsContraction.desc`, `IsContraction.homEquiv`, `instEpiOfIsContraction`,
  `factorsThrough_iff_forall_algClosed_points`,
  `IsContraction.existsUnique_comp_eq_of_geometricFibers`, `IsContraction.homEquivGeometricFibers`,
  `IsContraction.isoOfFibersEq`, `isIso_iff_isContraction_and_injective`: universal quotient
  bijection, epimorphism property, geometric-fiber descent, and fiber-uniqueness criteria.
- `AlgebraicGeometry.Scheme.idempotentClopensOrderIso`,
  `AlgebraicGeometry.Scheme.Hom.clopensOrderIso`, `nonempty_iff_of_isIso_appTop`,
  `preconnectedSpace_iff_of_isIso_appTop`, `connectedSpace_iff_of_isIso_appTop`: Boolean order
  isomorphisms between global idempotents and clopen subsets, and connectedness rigidity.
- `IsContraction.of_isPullback`, `instIsContractionPullbackSnd`, `IsContraction.of_fpqc`,
  `universallyClosed_and_isContraction_of_pullback_snd`, `instIsContractionProjectiveLineOver`,
  `not_injective_projectiveLine_over`, `not_isIso_projectiveLine_over`,
  `not_isContraction_affineLine_rat`, `not_isContraction_quadraticAdjoinRoot_rat`,
  `not_isContraction_coprodFold_rat`: flat base change, fpqc descent, and projective-line witnesses.
-/

public section

universe u v

open CategoryTheory Limits MonoidalCategory Opposite Topology TopologicalSpace Polynomial
open TauCeti.AlgebraicGeometry

/-! ### 1. Contraction Morphisms and Module Adjunction Unit Characterization -/

namespace AlgebraicGeometry.Scheme.Hom

/-- A scheme morphism `c : X ⟶ Y` is a contraction if `c` is a quotient map and every `c.app U` is
an isomorphism. -/
@[mk_iff]
class IsContraction {X Y : Scheme.{u}} (c : X ⟶ Y) : Prop where
  /-- The underlying continuous map is a topological quotient map. -/
  isQuotientMap : IsQuotientMap c
  /-- Pullback of sections over every open `U : Y.Opens` is an isomorphism. -/
  isIso_app (U : Y.Opens) : IsIso (c.app U)
section Basic

variable {X Y : Scheme.{u}}

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.IsContraction`. -/
theorem isContraction_def (c : X ⟶ Y) :
    IsContraction c ↔ IsQuotientMap c ∧ ∀ U : Y.Opens, IsIso (c.app U) := isContraction_iff c

attribute [simp, grind =] isContraction_iff

/-- Every contraction of schemes is surjective on underlying topological spaces. -/
instance instSurjectiveOfIsContraction (c : X ⟶ Y) [IsContraction c] : Surjective c :=
  ⟨IsContraction.isQuotientMap.surjective⟩

/-- Every contraction induces an isomorphism on sections over any open `U : Y.Opens`. -/
instance instIsIsoAppOfIsContraction (c : X ⟶ Y) [IsContraction c] (U : Y.Opens) :
    IsIso (c.app U) := IsContraction.isIso_app U

/-- Every contraction induces an isomorphism on global sections `Γ(Y, ⊤) ⟶ Γ(X, ⊤)`. -/
instance instIsIsoAppTopOfIsContraction (c : X ⟶ Y) [IsContraction c] : IsIso c.appTop :=
  IsContraction.isIso_app ⊤

/-- Every contraction induces an isomorphism `c.appLE U V e.le` whenever `V = c ⁻¹ᵁ U`. -/
instance instIsIsoAppLEOfIsContraction (c : X ⟶ Y) [IsContraction c] (U : Y.Opens) {V : X.Opens}
    (e : V = c ⁻¹ᵁ U) : IsIso (c.appLE U V e.le) := by
  subst e; rw [Scheme.Hom.appLE_eq_app]; infer_instance

/-- Every section ring map `c.app U` of `c : X ⟶ Y` is an isomorphism if and only if the unit
`(pullbackPushforwardAdjunction c).unit.app (𝟙_ Y.Modules)` is an isomorphism. -/
theorem forall_isIso_app_iff_isIso_unit (c : X ⟶ Y) : (∀ U : Y.Opens, IsIso (c.app U)) ↔
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (𝟙_ Y.Modules)) := by
  let η : 𝟙_ Y.Modules ⟶
      (Scheme.Modules.pushforward c).obj ((Scheme.Modules.pullback c).obj (𝟙_ Y.Modules)) :=
    (Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (𝟙_ Y.Modules)
  let φ : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward c).obj (𝟙_ X.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit c.toRingCatSheafHom
  have hrel : η ≫ (Scheme.Modules.pushforward c).map (Scheme.Modules.pullbackObjUnitIso c).hom =
      φ := by
    have h := (Scheme.Modules.pullbackPushforwardAdjunction c).unit_app_unit_comp_map_η
    rwa [Scheme.Modules.pullback_η, Scheme.Modules.pushforward_ε] at h
  have hiso : IsIso ((Scheme.Modules.pushforward c).map
      (Scheme.Modules.pullbackObjUnitIso c).hom) := Functor.map_isIso _ _
  have hφ : IsIso φ ↔ ∀ U : Y.Opens, IsIso (c.app U) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]; exact forall_congr' fun U ↦ by
      rw [ConcreteCategory.isIso_iff_bijective, ConcreteCategory.isIso_iff_bijective]; rfl
  exact ⟨fun hc ↦ @IsIso.of_isIso_comp_right _ _ _ _ _ η _ hiso (hrel.symm ▸ hφ.mpr hc),
    fun hη ↦ hφ.mp (hrel ▸ @IsIso.comp_isIso' _ _ _ _ _ η _ hη hiso)⟩

/-- `c : X ⟶ Y` is a contraction iff `c` is a quotient map and the module adjunction unit is iso. -/
theorem isContraction_iff_isQuotientMap_and_isIso_unit (c : X ⟶ Y) : IsContraction c ↔
    IsQuotientMap c ∧
      IsIso ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (𝟙_ Y.Modules)) := by
  rw [isContraction_iff, forall_isIso_app_iff_isIso_unit]

/-- Every section ring map `c.app U` of `c : X ⟶ Y` is an isomorphism if and only if the canonical
structure-sheaf comorphism `c.c : 𝒪_Y ⟶ c_* 𝒪_X` is an isomorphism. -/
theorem forall_isIso_app_iff_isIso_c (c : X ⟶ Y) :
    (∀ U : Y.Opens, IsIso (c.app U)) ↔ IsIso c.c := by
  refine ⟨fun h ↦ ?_, fun hc U ↦ @NatIso.isIso_app_of_isIso _ _ _ _ _ _ c.c hc (op U)⟩
  let ψ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat c.base).obj X.sheaf :=
    ObjectProperty.homMk c.c
  have hB : Opens.IsBasis (Set.range (Subtype.val : Y.affineOpens → Y.Opens)) := by
    rw [Subtype.range_coe]
    exact Y.isBasis_affineOpens
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB fun U ↦ h U.val
  exact inferInstanceAs (IsIso ((TopCat.Sheaf.forget CommRingCat Y).map ψ))

/-- `c : X ⟶ Y` is a contraction iff `c` is a quotient map and its comorphism `c.c` is iso. -/
theorem isContraction_iff_isQuotientMap_and_isIso_c (c : X ⟶ Y) :
    IsContraction c ↔ IsQuotientMap c ∧ IsIso c.c := by
  rw [isContraction_iff, forall_isIso_app_iff_isIso_c]

/-- Every contraction of schemes has an isomorphism comorphism `c.c : 𝒪_Y ⟶ c_* 𝒪_X`. -/
instance IsContraction.isIso_c (c : X ⟶ Y) [IsContraction c] : IsIso c.c :=
  (forall_isIso_app_iff_isIso_c c).mp IsContraction.isIso_app
end Basic

/-! ### 2. Closure Properties, Categorical Quotient Universal Property, and Fiber Uniqueness -/
section Closure

variable {X Y Z : Scheme.{u}}

/-- The identity morphism of any scheme is a contraction. -/
instance instIsContractionId (X : Scheme.{u}) : IsContraction (𝟙 X) :=
  ⟨IsQuotientMap.id, fun U ↦ by rw [Scheme.Hom.id_app]; exact IsIso.id _⟩

/-- Every isomorphism of schemes is a contraction. -/
theorem IsContraction.of_isIso (c : X ⟶ Y) [IsIso c] : IsContraction c :=
  ⟨c.homeomorph.isQuotientMap, fun _ ↦ inferInstance⟩

/-- Low-priority instance equipping any scheme isomorphism with `IsContraction`. -/
instance (priority := 100) instIsContractionOfIsIso (c : X ⟶ Y) [IsIso c] : IsContraction c :=
  IsContraction.of_isIso c

/-- Contractions of schemes are closed under composition. -/
theorem IsContraction.comp (c : X ⟶ Y) (d : Y ⟶ Z) [IsContraction c] [IsContraction d] :
    IsContraction (c ≫ d) :=
  ⟨(IsContraction.isQuotientMap (c := d)).comp (IsContraction.isQuotientMap (c := c)), fun U ↦ by
    rw [Scheme.Hom.comp_app]
    exact @IsIso.comp_isIso' _ _ _ _ _ (d.app U) (c.app (d ⁻¹ᵁ U))
      (IsContraction.isIso_app U) (IsContraction.isIso_app (d ⁻¹ᵁ U))⟩

/-- Instance recording closure of scheme contractions under composition. -/
instance instIsContractionComp (c : X ⟶ Y) (d : Y ⟶ Z) [IsContraction c] [IsContraction d] :
    IsContraction (c ≫ d) := IsContraction.comp c d

private theorem isQuotientMap_morphismRestrict (c : X ⟶ Y) (hq : IsQuotientMap c) (U : Y.Opens) :
    IsQuotientMap (c ∣_ U) := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨fun hs ↦ ?_,
    fun hs ↦ hs.preimage (c ∣_ U).continuous⟩, fun y ↦ ?_⟩
  · have hop : IsOpen ((c ⁻¹ᵁ U).ι '' ((c ∣_ U) ⁻¹' s)) :=
      (c ⁻¹ᵁ U).ι.isOpenEmbedding.isOpenMap _ hs
    have himg : (c ⁻¹ᵁ U).ι '' ((c ∣_ U) ⁻¹' s) = c ⁻¹' (U.ι '' s) := by
      ext x; constructor
      · rintro ⟨w, hws, rfl⟩; refine ⟨(c ∣_ U) w, hws, ?_⟩
        change (c ∣_ U ≫ U.ι) w = ((c ⁻¹ᵁ U).ι ≫ c) w; rw [morphismRestrict_ι]
      · rintro ⟨y, hys, hyx⟩
        let w : (c ⁻¹ᵁ U).toScheme := ⟨x, c.mem_preimage.mpr (hyx ▸ y.property)⟩
        have hw : (c ∣_ U) w = y := U.ι.isOpenEmbedding.injective <| by
          change (c ∣_ U ≫ U.ι) w = U.ι y; rw [morphismRestrict_ι]; exact hyx.symm
        exact ⟨w, by simpa only [Set.mem_preimage, hw] using hys, rfl⟩
    exact Set.preimage_image_eq s U.ι.isOpenEmbedding.injective ▸
      (hq.isOpen_preimage.mp (himg ▸ hop)).preimage U.ι.continuous
  · obtain ⟨x, hx⟩ := hq.surjective y.val
    let w : (c ⁻¹ᵁ U).toScheme := ⟨x, c.mem_preimage.mpr (hx.symm ▸ y.property)⟩
    exact ⟨w, Subtype.ext ((morphismRestrict_base_coe c U w).trans hx)⟩

/-- Restricting a contraction `c : X ⟶ Y` over `U : Y.Opens` yields a contraction `c ∣_ U`. -/
instance instIsContractionMorphismRestrict (c : X ⟶ Y) [IsContraction c] (U : Y.Opens) :
    IsContraction (c ∣_ U) :=
  ⟨isQuotientMap_morphismRestrict c IsContraction.isQuotientMap U, fun W ↦ by
    rw [morphismRestrict_app]
    exact @IsIso.comp_isIso' _ _ _ _ _ _ _ (IsContraction.isIso_app (U.ι ''ᵁ W))
      (Functor.map_isIso X.presheaf (eqToHom (image_morphismRestrict_preimage c U W)).op)⟩

/-- Restricting a contraction `c : X ⟶ Y` via `c.resLE U (c ⁻¹ᵁ U) (le_refl _)` is a contraction. -/
instance instIsContractionResLE (c : X ⟶ Y) [IsContraction c] (U : Y.Opens) :
    IsContraction (c.resLE U (c ⁻¹ᵁ U) (le_refl _)) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance

/-- Restricting a contraction `c : X ⟶ Y` to `V = c ⁻¹ᵁ U` over `U : Y.Opens` is a contraction. -/
theorem IsContraction.resLE_of_eq (c : X ⟶ Y) [IsContraction c] (U : Y.Opens) {V : X.Opens}
    (e : V = c ⁻¹ᵁ U) : IsContraction (c.resLE U V e.le) := by subst e; infer_instance

/-- A surjective closed morphism of schemes with `∀ U, IsIso (c.app U)` is a contraction. -/
theorem IsContraction.of_isClosedMap (c : X ⟶ Y) [Surjective c] (hc : IsClosedMap c)
    [happ : ∀ U : Y.Opens, IsIso (c.app U)] : IsContraction c :=
  ⟨hc.isQuotientMap c.continuous c.surjective, happ⟩

/-- A surjective universally closed morphism with `∀ U, IsIso (c.app U)` is a contraction. -/
theorem IsContraction.of_universallyClosed (c : X ⟶ Y) [Surjective c] [UniversallyClosed c]
    [∀ U : Y.Opens, IsIso (c.app U)] : IsContraction c :=
  IsContraction.of_isClosedMap c c.isClosedMap

/-- A surjective universally closed morphism with `[IsIso c.c]` is a contraction. -/
theorem IsContraction.of_universallyClosed_of_isIso_c (c : X ⟶ Y) [Surjective c]
    [UniversallyClosed c] [IsIso c.c] : IsContraction c := by
  have : ∀ U : Y.Opens, IsIso (c.app U) := (forall_isIso_app_iff_isIso_c c).mpr inferInstance
  exact IsContraction.of_universallyClosed c

/-- Scheme contractions form a composition-stable `MorphismProperty`. -/
instance IsContraction.instIsStableUnderComposition :
    MorphismProperty.IsStableUnderComposition @IsContraction where
  comp_mem _ _ _ _ := inferInstance

/-- Scheme contractions contain identities and are stable under composition. -/
instance IsContraction.instIsMultiplicative :
    MorphismProperty.IsMultiplicative @IsContraction where
  id_mem _ := inferInstance
end Closure

section Universal
variable {X Y Z : Scheme.{u}}

/-- Universal quotient descent of `f : X ⟶ Z` constant on the set-theoretic fibers of `c`. -/
@[expose] noncomputable def IsContraction.desc (c : X ⟶ Y) [IsContraction c] (f : X ⟶ Z)
    (hf : ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂) : Y ⟶ Z :=
  c.descOfIsQuotientMap IsContraction.isQuotientMap IsContraction.isIso_app f hf

/-- Definitional unfolding of `IsContraction.desc`. -/
theorem IsContraction.desc_def (c : X ⟶ Y) [IsContraction c] (f : X ⟶ Z)
    (hf : ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂) : IsContraction.desc c f hf =
      c.descOfIsQuotientMap IsContraction.isQuotientMap IsContraction.isIso_app f hf := rfl

@[reassoc (attr := simp), grind =]
theorem IsContraction.comp_desc (c : X ⟶ Y) [IsContraction c] (f : X ⟶ Z)
    (hf : ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂) : c ≫ IsContraction.desc c f hf = f :=
  c.comp_descOfIsQuotientMap IsContraction.isQuotientMap IsContraction.isIso_app f hf

@[simp, grind =]
theorem IsContraction.desc_apply (c : X ⟶ Y) [IsContraction c] (f : X ⟶ Z)
    (hf : ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂) (x : X) :
    IsContraction.desc c f hf (c x) = f x :=
  c.descOfIsQuotientMap_apply IsContraction.isQuotientMap IsContraction.isIso_app f hf x

/-- Uniqueness of the factorization `c ≫ g = f` through a contraction `c : X ⟶ Y`. -/
theorem IsContraction.eq_desc (c : X ⟶ Y) [IsContraction c] (f : X ⟶ Z)
    (hf : ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂) {g : Y ⟶ Z} (hg : c ≫ g = f) :
    g = IsContraction.desc c f hf :=
  c.eq_descOfIsQuotientMap IsContraction.isQuotientMap IsContraction.isIso_app f hf hg

@[simp, grind =]
theorem IsContraction.desc_comp (c : X ⟶ Y) [IsContraction c] (g : Y ⟶ Z)
    (hg : ∀ x₁ x₂ : X, c x₁ = c x₂ → (c ≫ g) x₁ = (c ≫ g) x₂) :
    IsContraction.desc c (c ≫ g) hg = g :=
  c.descOfIsQuotientMap_comp IsContraction.isQuotientMap IsContraction.isIso_app g hg

/-- Every morphism `f : X ⟶ Z` constant on the fibers of `c` factors uniquely through `c`. -/
theorem IsContraction.existsUnique_comp_eq (c : X ⟶ Y) [IsContraction c] (f : X ⟶ Z)
    (hf : ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂) : ∃! g : Y ⟶ Z, c ≫ g = f :=
  c.existsUnique_comp_eq_of_isQuotientMap IsContraction.isQuotientMap IsContraction.isIso_app f hf

/-- Categorical quotient bijection for morphisms constant on the fibers of `c : X ⟶ Y`. -/
@[expose] noncomputable def IsContraction.homEquiv (c : X ⟶ Y) [IsContraction c] (Z : Scheme.{u}) :
    (Y ⟶ Z) ≃ {f : X ⟶ Z // ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂} where
  toFun g := ⟨c ≫ g, fun x₁ x₂ hx ↦ by rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx]⟩
  invFun f := IsContraction.desc c f.val f.property
  left_inv g := IsContraction.desc_comp c g _
  right_inv f := Subtype.ext (IsContraction.comp_desc c f.val f.property)

/-- Definitional unfolding of `IsContraction.homEquiv` on `g : Y ⟶ Z`. -/
theorem IsContraction.homEquiv_def (c : X ⟶ Y) [IsContraction c] (Z : Scheme.{u}) (g : Y ⟶ Z) :
    IsContraction.homEquiv c Z g =
      ⟨c ≫ g, fun x₁ x₂ hx ↦ by rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx]⟩ := rfl

@[simp, grind =]
theorem IsContraction.homEquiv_apply (c : X ⟶ Y) [IsContraction c] (Z : Scheme.{u}) (g : Y ⟶ Z) :
    ((IsContraction.homEquiv c Z g) : X ⟶ Z) = c ≫ g := rfl

@[reassoc (attr := simp), grind =]
theorem IsContraction.comp_homEquiv_symm (c : X ⟶ Y) [IsContraction c] (Z : Scheme.{u})
    (f : {f : X ⟶ Z // ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂}) :
    c ≫ (IsContraction.homEquiv c Z).symm f = f.val := IsContraction.comp_desc c f.val f.property

/-- Naturality of `IsContraction.homEquiv` under postcomposition with `k : Z ⟶ W`. -/
theorem IsContraction.homEquiv_comp {W : Scheme.{u}} (c : X ⟶ Y) [IsContraction c] (g : Y ⟶ Z)
    (k : Z ⟶ W) : ((IsContraction.homEquiv c W (g ≫ k)) : X ⟶ W) =
      (IsContraction.homEquiv c Z g : X ⟶ Z) ≫ k := (Category.assoc c g k).symm

/-- Naturality of `(IsContraction.homEquiv c _).symm` under postcomposition with `k : Z ⟶ W`. -/
@[simp, grind =]
theorem IsContraction.homEquiv_symm_comp {W : Scheme.{u}} (c : X ⟶ Y) [IsContraction c]
    (f : {f : X ⟶ Z // ∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂}) (k : Z ⟶ W) :
    (IsContraction.homEquiv c W).symm ⟨f.val ≫ k, fun x₁ x₂ hx ↦ by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, f.property x₁ x₂ hx]⟩ =
      (IsContraction.homEquiv c Z).symm f ≫ k :=
  (IsContraction.eq_desc c (f.val ≫ k) _ (by
    rw [← Category.assoc, IsContraction.comp_homEquiv_symm])).symm

/-- Every contraction of schemes is an epimorphism in `Scheme`. -/
instance instEpiOfIsContraction (c : X ⟶ Y) [IsContraction c] : Epi c :=
  Scheme.forgetToLocallyRingedSpace.epi_of_epi_map <|
    LocallyRingedSpace.epi_of_base_surjective_of_c_app_mono c.toLRSHom c.surjective
      fun U ↦ @IsIso.mono_of_iso _ _ _ _ (c.app U.unop) (IsContraction.isIso_app U.unop)

/-- `f : X ⟶ Z` is constant on the fibers of `c` iff it agrees on all pairs of `Ω`-points over `Y`
for algebraically closed fields `Ω`. -/
theorem factorsThrough_iff_forall_algClosed_points (c : X ⟶ Y) (f : X ⟶ Z) :
    (∀ x₁ x₂ : X, c x₁ = c x₂ → f x₁ = f x₂) ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x₁ x₂ : Spec (.of Ω) ⟶ X),
        x₁ ≫ c = x₂ ≫ c → f (x₁ default) = f (x₂ default) := by
  refine ⟨fun hf Ω _ _ x₁ x₂ hxc ↦ hf _ _ (by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun φ : Spec (.of Ω) ⟶ Y ↦ φ default) hxc),
    fun h x₁ x₂ hcx ↦ ?_⟩
  let T : Scheme.Pullback.Triplet c c := Scheme.Pullback.Triplet.mk' x₁ x₂ hcx
  obtain ⟨t⟩ : Nonempty (Spec T.tensor) := inferInstance
  let Ω := AlgebraicClosure ((Spec T.tensor).residueField t)
  let j : Spec (.of Ω) ⟶ Spec T.tensor := (Spec T.tensor).fromSpecAlgebraicClosure t
  let p₁ : Spec (.of Ω) ⟶ X := j ≫ Spec.map T.tensorInl ≫ X.fromSpecResidueField T.x
  let p₂ : Spec (.of Ω) ⟶ X := j ≫ Spec.map T.tensorInr ≫ X.fromSpecResidueField T.y
  have hp : p₁ ≫ c = p₂ ≫ c := by
    simp only [p₁, p₂, Category.assoc]
    rw [← Category.assoc (Spec.map T.tensorInl), ← Category.assoc (Spec.map T.tensorInr),
      T.SpecMap_tensorInl_fromSpecResidueField]
  have hp₁ : p₁ default = x₁ := by
    simp only [p₁, Scheme.Hom.comp_apply]; exact Scheme.fromSpecResidueField_apply x₁ _
  have hp₂ : p₂ default = x₂ := by
    simp only [p₂, Scheme.Hom.comp_apply]; exact Scheme.fromSpecResidueField_apply x₂ _
  simpa only [hp₁, hp₂] using h Ω p₁ p₂ hp

/-- Geometric-fiber descent: `f : X ⟶ Z` contracting all `Ω`-fibers of `c` factors uniquely. -/
theorem IsContraction.existsUnique_comp_eq_of_geometricFibers (c : X ⟶ Y) [IsContraction c]
    (f : X ⟶ Z) (hf : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x₁ x₂ : Spec (.of Ω) ⟶ X),
      x₁ ≫ c = x₂ ≫ c → f (x₁ default) = f (x₂ default)) : ∃! g : Y ⟶ Z, c ≫ g = f :=
  IsContraction.existsUnique_comp_eq c f ((factorsThrough_iff_forall_algClosed_points c f).mpr hf)

/-- Geometric-fiber descent along `c : X ⟶ Y` via algebraic closures of residue fields of `Y`. -/
theorem IsContraction.existsUnique_comp_eq_iff_subsingleton_range_geometricFiber
    (c : X ⟶ Y) [IsContraction c] (f : X ⟶ Z) : (∃! g : Y ⟶ Z, c ≫ g = f) ↔ ∀ y : Y,
      (Set.range (pullback.fst c (Y.fromSpecAlgebraicClosure y) ≫ f)).Subsingleton :=
  c.existsUnique_comp_eq_iff_subsingleton_range_geometricFiber f
    IsContraction.isQuotientMap IsContraction.isIso_app

/-- Universal quotient bijection of a contraction `c : X ⟶ Y` in terms of geometric fibers. -/
@[expose] noncomputable def IsContraction.homEquivGeometricFibers (c : X ⟶ Y) [IsContraction c]
    (Z : Scheme.{u}) : (Y ⟶ Z) ≃ {f : X ⟶ Z //
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x₁ x₂ : Spec (.of Ω) ⟶ X),
        x₁ ≫ c = x₂ ≫ c → f (x₁ default) = f (x₂ default)} :=
  (IsContraction.homEquiv c Z).trans
    (Equiv.subtypeEquivRight fun f ↦ factorsThrough_iff_forall_algClosed_points c f)

/-- Definitional characterization of `IsContraction.homEquivGeometricFibers`. -/
theorem IsContraction.homEquivGeometricFibers_def (c : X ⟶ Y) [IsContraction c] (Z : Scheme.{u}) :
    IsContraction.homEquivGeometricFibers c Z = (IsContraction.homEquiv c Z).trans
      (Equiv.subtypeEquivRight fun f ↦ factorsThrough_iff_forall_algClosed_points c f) := rfl

@[simp, grind =]
theorem IsContraction.homEquivGeometricFibers_apply (c : X ⟶ Y) [IsContraction c]
    (Z : Scheme.{u}) (g : Y ⟶ Z) :
    ((IsContraction.homEquivGeometricFibers c Z g) : X ⟶ Z) = c ≫ g := rfl

@[reassoc (attr := simp), grind =]
theorem IsContraction.comp_homEquivGeometricFibers_symm (c : X ⟶ Y) [IsContraction c]
    (Z : Scheme.{u}) (f : {f : X ⟶ Z // ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (x₁ x₂ : Spec (.of Ω) ⟶ X), x₁ ≫ c = x₂ ≫ c → f (x₁ default) = f (x₂ default)}) :
    c ≫ (IsContraction.homEquivGeometricFibers c Z).symm f = f.val :=
  IsContraction.comp_desc c f.val
    ((factorsThrough_iff_forall_algClosed_points c f.val).mpr f.property)

/-- Canonical isomorphism `Y₁ ≅ Y₂` between contractions out of `X` with identical fibers. -/
@[expose] noncomputable def IsContraction.isoOfFibersEq {Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁)
    (c₂ : X ⟶ Y₂) [IsContraction c₁] [IsContraction c₂]
    (h : ∀ x x' : X, c₁ x = c₁ x' ↔ c₂ x = c₂ x') :
    Y₁ ≅ Y₂ where
  hom := IsContraction.desc c₁ c₂ fun x x' hx ↦ (h x x').mp hx
  inv := IsContraction.desc c₂ c₁ fun x x' hx ↦ (h x x').mpr hx
  hom_inv_id := by
    rw [← cancel_epi c₁, ← Category.assoc, IsContraction.comp_desc, IsContraction.comp_desc,
      Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi c₂, ← Category.assoc, IsContraction.comp_desc, IsContraction.comp_desc,
      Category.comp_id]

/-- Definitional unfolding of `(IsContraction.isoOfFibersEq c₁ c₂ h).hom`. -/
theorem IsContraction.isoOfFibersEq_hom_def {Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂)
    [IsContraction c₁] [IsContraction c₂] (h : ∀ x x' : X, c₁ x = c₁ x' ↔ c₂ x = c₂ x') :
    (IsContraction.isoOfFibersEq c₁ c₂ h).hom =
      IsContraction.desc c₁ c₂ fun x x' hx ↦ (h x x').mp hx := rfl

@[reassoc (attr := simp), grind =]
theorem IsContraction.comp_isoOfFibersEq_hom {Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂)
    [IsContraction c₁] [IsContraction c₂] (h : ∀ x x' : X, c₁ x = c₁ x' ↔ c₂ x = c₂ x') :
    c₁ ≫ (IsContraction.isoOfFibersEq c₁ c₂ h).hom = c₂ := IsContraction.comp_desc c₁ c₂ _

@[reassoc (attr := simp), grind =]
theorem IsContraction.comp_isoOfFibersEq_inv {Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂)
    [IsContraction c₁] [IsContraction c₂] (h : ∀ x x' : X, c₁ x = c₁ x' ↔ c₂ x = c₂ x') :
    c₂ ≫ (IsContraction.isoOfFibersEq c₁ c₂ h).inv = c₁ := IsContraction.comp_desc c₂ c₁ _

/-- Uniqueness of `u : Y₁ ⟶ Y₂` satisfying `c₁ ≫ u = c₂` between contractions with equal fibers. -/
theorem IsContraction.eq_isoOfFibersEq_hom {Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂)
    [IsContraction c₁] [IsContraction c₂] (h : ∀ x x' : X, c₁ x = c₁ x' ↔ c₂ x = c₂ x')
    {u : Y₁ ⟶ Y₂} (hu : c₁ ≫ u = c₂) :
    u = (IsContraction.isoOfFibersEq c₁ c₂ h).hom := IsContraction.eq_desc c₁ c₂ _ hu

/-- Uniqueness of `IsContraction.isoOfFibersEq` among isomorphisms `u : Y₁ ≅ Y₂` under `X`. -/
theorem IsContraction.existsUnique_iso_of_fibers_eq {Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁)
    (c₂ : X ⟶ Y₂) [IsContraction c₁] [IsContraction c₂]
    (h : ∀ x x' : X, c₁ x = c₁ x' ↔ c₂ x = c₂ x') : ∃! u : Y₁ ≅ Y₂, c₁ ≫ u.hom = c₂ :=
  ⟨IsContraction.isoOfFibersEq c₁ c₂ h, IsContraction.comp_isoOfFibersEq_hom c₁ c₂ h,
    fun _ hu ↦ Iso.ext (IsContraction.eq_isoOfFibersEq_hom c₁ c₂ h hu)⟩

/-- A scheme morphism `c : X ⟶ Y` is an isomorphism iff `c` is an injective contraction. -/
theorem isIso_iff_isContraction_and_injective (c : X ⟶ Y) :
    IsIso c ↔ IsContraction c ∧ Function.Injective c := by
  refine ⟨fun hc ↦ ⟨IsContraction.of_isIso c, c.homeomorph.injective⟩, fun ⟨hc, hinj⟩ ↦ ?_⟩
  let e := IsContraction.isoOfFibersEq (𝟙 X) c fun x x' ↦
    ⟨fun h ↦ congrArg c (show x = x' from h), fun h ↦ hinj h⟩
  have he : e.hom = c := by
    simpa only [Category.id_comp] using IsContraction.comp_isoOfFibersEq_hom (𝟙 X) c _
  exact he ▸ inferInstance
end Universal

end AlgebraicGeometry.Scheme.Hom

/-! ### 3. Idempotent, Clopen, and Connectedness Rigidity -/

namespace AlgebraicGeometry
section IdempotentClopens

variable {S : Scheme.{u}}

private theorem union_basicOpen_one_sub (e : Γ(S, ⊤)) :
    (S.basicOpen e : Set S) ∪ (S.basicOpen (1 - e) : Set S) = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]; by_contra! h
  have hmem (a : Γ(S, ⊤)) (ha : x ∉ S.basicOpen a) :
      S.presheaf.germ ⊤ x (Opens.mem_top x) a ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) :=
    (IsLocalRing.mem_maximalIdeal _).mpr <| mem_nonunits_iff.mpr fun hu ↦
      ha ((S.mem_basicOpen a x (Opens.mem_top x)).mpr hu)
  have hsum := Ideal.add_mem _ (hmem e h.1) (hmem (1 - e) h.2)
  rw [← map_add, add_sub_cancel, map_one] at hsum
  exact (IsLocalRing.maximalIdeal.isMaximal (S.presheaf.stalk x)).ne_top
    ((Ideal.eq_top_iff_one _).mpr hsum)

private theorem compl_basicOpen_of_isIdempotentElem (e : Γ(S, ⊤)) (he : IsIdempotentElem e) :
    (S.basicOpen e : Set S)ᶜ = (S.basicOpen (1 - e) : Set S) := by
  have hdisj : Disjoint (S.basicOpen e : Set S) (S.basicOpen (1 - e) : Set S) := by
    rw [Set.disjoint_left]; intro x hxe hx1
    have hmul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have hx0 : x ∈ S.basicOpen (0 : Γ(S, ⊤)) := by rw [← hmul, S.basicOpen_mul]; exact ⟨hxe, hx1⟩
    rwa [Scheme.basicOpen_zero] at hx0
  ext x; exact ⟨fun hx ↦ (Set.eq_univ_iff_forall.mp (union_basicOpen_one_sub e) x).resolve_left hx,
    fun hx hxe ↦ Set.disjoint_left.mp hdisj hxe hx⟩

/-- For any idempotent global section `e : Γ(S, ⊤)` of `S`, `S.basicOpen e` is clopen in `S`. -/
theorem Scheme.isClopen_basicOpen_of_isIdempotentElem (S : Scheme.{u}) (e : Γ(S, ⊤))
    (he : IsIdempotentElem e) : IsClopen (S.basicOpen e : Set S) :=
  ⟨isOpen_compl_iff.mp (by rw [compl_basicOpen_of_isIdempotentElem e he]; exact
    (S.basicOpen _).is_open'),
    (S.basicOpen e).is_open'⟩

private theorem eq_of_basicOpen_eq {e₁ e₂ : Γ(S, ⊤)} (he₁ : IsIdempotentElem e₁)
    (he₂ : IsIdempotentElem e₂) (h : (S.basicOpen e₁ : Set S) = S.basicOpen e₂) : e₁ = e₂ := by
  have hres1 (e : Γ(S, ⊤)) (he : IsIdempotentElem e) :
      S.presheaf.map (S.basicOpen e).leTop.op e = 1 :=
    (S.toRingedSpace.isUnit_res_basicOpen e).mul_left_cancel
      ((he.map (S.presheaf.map (S.basicOpen e).leTop.op).hom).eq.trans (mul_one _).symm)
  have hres0 (e : Γ(S, ⊤)) (he : IsIdempotentElem e) :
      S.presheaf.map (S.basicOpen (1 - e)).leTop.op e = 0 := by
    have h1 := hres1 (1 - e) he.one_sub; rwa [map_sub, map_one, sub_eq_self] at h1
  have h1 : S.basicOpen e₁ = S.basicOpen e₂ := SetLike.ext' h
  have h2 : S.basicOpen (1 - e₁) = S.basicOpen (1 - e₂) := SetLike.ext' <| by
    rw [← compl_basicOpen_of_isIdempotentElem e₁ he₁,
      ← compl_basicOpen_of_isIdempotentElem e₂ he₂, h]
  have hcov : S.basicOpen e₁ ⊔ S.basicOpen (1 - e₁) = ⊤ := SetLike.ext' (union_basicOpen_one_sub e₁)
  refine S.sheaf.eq_of_locally_eq₂ (S.basicOpen e₁).leTop (S.basicOpen (1 - e₁)).leTop
    (le_of_eq hcov.symm) (e₁ : ToType (S.sheaf.obj.obj (op ⊤)))
    (e₂ : ToType (S.sheaf.obj.obj (op ⊤))) ?_ ?_
  · change S.presheaf.map (S.basicOpen e₁).leTop.op e₁ =
      S.presheaf.map (S.basicOpen e₁).leTop.op e₂
    have heq : (S.basicOpen e₁).leTop = homOfLE h1.le ≫ (S.basicOpen e₂).leTop := rfl
    rw [hres1 e₁ he₁, heq, op_comp, S.presheaf.map_comp_apply, hres1 e₂ he₂, map_one]
  · change S.presheaf.map (S.basicOpen (1 - e₁)).leTop.op e₁ =
      S.presheaf.map (S.basicOpen (1 - e₁)).leTop.op e₂
    have heq : (S.basicOpen (1 - e₁)).leTop = homOfLE h2.le ≫ (S.basicOpen (1 - e₂)).leTop := rfl
    rw [hres0 e₁ he₁, heq, op_comp, S.presheaf.map_comp_apply, hres0 e₂ he₂, map_zero]

private theorem exists_isIdempotentElem_basicOpen_eq (C : Clopens S) :
    ∃ e : Γ(S, ⊤), IsIdempotentElem e ∧ (S.basicOpen e : Set S) = C := by
  let U : Bool → S.Opens := fun b ↦ bif b then C.toOpens else Cᶜ.toOpens
  let sf : ∀ b : Bool, Γ(S, U b) := fun b ↦ Bool.recOn b 0 1
  have hdisj : U true ⊓ U false = ⊥ := SetLike.ext' (Set.inter_compl_self (C : Set S))
  have hsup : U true ⊔ U false = ⊤ := SetLike.ext' (Set.union_compl_self (C : Set S))
  have hcompat : TopCat.Presheaf.IsCompatible S.sheaf.obj U sf := fun i j ↦ by
    have hempty {W : S.Opens} (hW : W = ⊥) : Subsingleton (S.sheaf.obj.obj (op W)) :=
      hW ▸ CommRingCat.subsingleton_of_isTerminal S.sheaf.isTerminalOfEmpty
    cases i <;> cases j
    · rfl
    · exact @Subsingleton.elim _ (hempty (inf_comm (U false) (U true) ▸ hdisj)) _ _
    · exact @Subsingleton.elim _ (hempty hdisj) _ _
    · rfl
  obtain ⟨e₀, he₀, -⟩ := S.sheaf.existsUnique_gluing' U ⊤ (fun b ↦ (U b).leTop)
    (hsup ▸ le_iSup_iff.mpr fun W hW ↦ sup_le (hW true) (hW false)) sf hcompat
  let e : Γ(S, ⊤) := e₀
  have he_spec : ∀ b : Bool, S.presheaf.map (U b).leTop.op e = sf b := he₀
  have he_idem : IsIdempotentElem e := by
    refine S.sheaf.eq_of_locally_eq₂ (U true).leTop (U false).leTop (le_of_eq hsup.symm)
      (e * e : ToType (S.sheaf.obj.obj (op ⊤))) (e : ToType (S.sheaf.obj.obj (op ⊤))) ?_ ?_
    · change S.presheaf.map (U true).leTop.op (e * e) = S.presheaf.map (U true).leTop.op e
      rw [map_mul, he_spec true]; exact mul_one 1
    · change S.presheaf.map (U false).leTop.op (e * e) = S.presheaf.map (U false).leTop.op e
      rw [map_mul, he_spec false]; exact mul_zero 0
  refine ⟨e, he_idem, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · by_contra hxC
    have h0 : S.presheaf.germ ⊤ x (Opens.mem_top x) e = 0 := by
      rw [← S.presheaf.germ_res_apply (U false).leTop x (show x ∈ U false from hxC) e,
        he_spec false]; exact map_zero _
    exact not_isUnit_zero (h0 ▸ (S.mem_basicOpen e x (Opens.mem_top x)).mp hx)
  · have h1 : S.presheaf.germ ⊤ x (Opens.mem_top x) e = 1 := by
      rw [← S.presheaf.germ_res_apply (U true).leTop x (show x ∈ U true from hx) e,
        he_spec true]; exact map_one _
    exact (S.mem_basicOpen e x (Opens.mem_top x)).mpr (h1 ▸ isUnit_one)

/-- Order isomorphism `{e : Γ(S, ⊤) // IsIdempotentElem e} ≃o Clopens S` via `e ↦ S.basicOpen e`. -/
noncomputable def Scheme.idempotentClopensOrderIso (S : Scheme.{u}) :
    {e : Γ(S, ⊤) // IsIdempotentElem e} ≃o Clopens S where
  toEquiv := Equiv.ofBijective
    (fun e ↦ (⟨S.basicOpen e.val,
      S.isClopen_basicOpen_of_isIdempotentElem e.val e.property⟩ : Clopens S))
    ⟨fun e₁ e₂ h ↦
      Subtype.ext (eq_of_basicOpen_eq e₁.property e₂.property (congrArg Clopens.carrier h)),
      fun C ↦ let ⟨e, he, hC⟩ := exists_isIdempotentElem_basicOpen_eq C
        ⟨⟨e, he⟩, Clopens.ext hC⟩⟩
  map_rel_iff' {e₁ e₂} := ⟨fun (hle : (S.basicOpen e₁.val : Set S) ⊆ S.basicOpen e₂.val) ↦ by
    change e₁.val * e₂.val =
      e₁.val; refine eq_of_basicOpen_eq (e₁.property.mul e₂.property) e₁.property ?_
    have hmul : (S.basicOpen (e₁.val * e₂.val) : Set S) =
        (S.basicOpen e₁.val : Set S) ∩ S.basicOpen e₂.val :=
      congrArg SetLike.coe (S.basicOpen_mul e₁.val e₂.val)
    rw [hmul, Set.inter_eq_left.mpr hle],
    fun (hle : e₁.val * e₂.val = e₁.val) ↦ by
      change (S.basicOpen e₁.val : Set S) ⊆ S.basicOpen e₂.val
      rw [← hle, S.basicOpen_mul]; exact Set.inter_subset_right⟩

/-- Definitional action of `Scheme.idempotentClopensOrderIso` on an idempotent global section. -/
theorem Scheme.idempotentClopensOrderIso_def (S : Scheme.{u})
    (e : {e : Γ(S, ⊤) // IsIdempotentElem e}) : S.idempotentClopensOrderIso e =
      ⟨S.basicOpen e.val, S.isClopen_basicOpen_of_isIdempotentElem e.val e.property⟩ := by rfl

@[simp, grind =]
theorem Scheme.coe_idempotentClopensOrderIso_apply (S : Scheme.{u})
    (e : {e : Γ(S, ⊤) // IsIdempotentElem e}) :
    (S.idempotentClopensOrderIso e : Set S) = S.basicOpen e.val := by rfl

@[simp, grind =]
theorem Scheme.toOpens_idempotentClopensOrderIso_apply (S : Scheme.{u})
    (e : {e : Γ(S, ⊤) // IsIdempotentElem e}) :
    (S.idempotentClopensOrderIso e).toOpens = S.basicOpen e.val := by rfl

@[simp, grind =]
theorem Scheme.basicOpen_idempotentClopensOrderIso_symm (S : Scheme.{u}) (C : Clopens S) :
    S.basicOpen (S.idempotentClopensOrderIso.symm C).val = C.toOpens := by
  rw [← S.toOpens_idempotentClopensOrderIso_apply, OrderIso.apply_symm_apply]
end IdempotentClopens

namespace Scheme.Hom

section ClopenRigidity
variable {X Y : Scheme.{u}}

private theorem preimage_idempotentClopensOrderIso (f : X ⟶ Y)
    (e : {e : Γ(Y, ⊤) // IsIdempotentElem e}) :
    (⟨f ⁻¹' (Y.idempotentClopensOrderIso e : Set Y),
        (Y.idempotentClopensOrderIso e).isClopen.preimage f.continuous⟩ : Clopens X) =
      X.idempotentClopensOrderIso ⟨f.appTop e.val, e.property.map f.appTop.hom⟩ := by
  apply Clopens.ext
  change f ⁻¹' (Y.basicOpen e.val : Set Y) = (X.basicOpen (f.app ⊤ e.val) : Set X)
  exact congrArg SetLike.coe (f.preimage_basicOpen e.val)

/-- Preimage along `f : X ⟶ Y` with `[IsIso f.appTop]` is an order isomorphism of clopens. -/
@[expose] noncomputable def clopensOrderIso (f : X ⟶ Y) [IsIso f.appTop] :
    Clopens Y ≃o Clopens X where
  toFun C := ⟨f ⁻¹' C, C.isClopen.preimage f.continuous⟩
  invFun D := Y.idempotentClopensOrderIso
    ⟨(inv f.appTop) (X.idempotentClopensOrderIso.symm D).val,
      (X.idempotentClopensOrderIso.symm D).property.map (inv f.appTop).hom⟩
  left_inv C := by
    dsimp only
    let eY := Y.idempotentClopensOrderIso.symm C
    have hC : C = Y.idempotentClopensOrderIso eY :=
      (Y.idempotentClopensOrderIso.apply_symm_apply C).symm
    have happ : (inv f.appTop) (f.appTop eY.val) = eY.val := by
      change (f.appTop ≫ inv f.appTop) eY.val = eY.val; rw [IsIso.hom_inv_id]; rfl
    have hpre : (⟨f ⁻¹' (C : Set Y), C.isClopen.preimage f.continuous⟩ : Clopens X) =
        X.idempotentClopensOrderIso ⟨f.appTop eY.val, eY.property.map f.appTop.hom⟩ := by
      rw [hC, preimage_idempotentClopensOrderIso]
    rw [hpre, OrderIso.symm_apply_apply]
    exact (congrArg Y.idempotentClopensOrderIso (Subtype.ext happ)).trans hC.symm
  right_inv D := by
    dsimp only
    let d := X.idempotentClopensOrderIso.symm D
    have hinv : f.appTop ((inv f.appTop) d.val) = d.val := by
      change ((inv f.appTop) ≫ f.appTop) d.val = d.val; rw [IsIso.inv_hom_id]; rfl
    rw [preimage_idempotentClopensOrderIso]
    exact (congrArg X.idempotentClopensOrderIso (Subtype.ext hinv)).trans
      (OrderIso.apply_symm_apply _ D)
  map_rel_iff' {C₁ C₂} := ⟨fun (hle : (⟨f ⁻¹' (C₁ : Set Y), C₁.isClopen.preimage f.continuous⟩ :
      Clopens X) ≤ ⟨f ⁻¹' (C₂ : Set Y), C₂.isClopen.preimage f.continuous⟩) ↦ by
    let e₁ := Y.idempotentClopensOrderIso.symm C₁
    let e₂ := Y.idempotentClopensOrderIso.symm C₂
    have hC₁ : C₁ = Y.idempotentClopensOrderIso e₁ :=
      (Y.idempotentClopensOrderIso.apply_symm_apply C₁).symm
    have hC₂ : C₂ = Y.idempotentClopensOrderIso e₂ :=
      (Y.idempotentClopensOrderIso.apply_symm_apply C₂).symm
    rw [hC₁, hC₂, preimage_idempotentClopensOrderIso, preimage_idempotentClopensOrderIso,
      OrderIso.le_iff_le] at hle
    change f.appTop e₁.val * f.appTop e₂.val = f.appTop e₁.val at hle
    rw [← map_mul] at hle
    have hmul : e₁.val * e₂.val = e₁.val := by
      have hc := congrArg (inv f.appTop) hle
      change (f.appTop ≫ inv f.appTop) (e₁.val * e₂.val) = (f.appTop ≫ inv f.appTop) e₁.val at hc
      rwa [IsIso.hom_inv_id, CommRingCat.id_apply, CommRingCat.id_apply] at hc
    rwa [hC₁, hC₂, OrderIso.le_iff_le],
    fun (hle : (C₁ : Set Y) ⊆ C₂) ↦ Set.preimage_mono hle⟩

/-- Definitional action of `Scheme.Hom.clopensOrderIso` on `C : Clopens Y`. -/
theorem clopensOrderIso_def (f : X ⟶ Y) [IsIso f.appTop] (C : Clopens Y) :
    f.clopensOrderIso C = ⟨f ⁻¹' C, C.isClopen.preimage f.continuous⟩ := rfl

@[simp, grind =]
theorem coe_clopensOrderIso_apply (f : X ⟶ Y) [IsIso f.appTop] (C : Clopens Y) :
    (f.clopensOrderIso C : Set X) = f ⁻¹' C := rfl

@[simp, grind =]
theorem mem_clopensOrderIso_apply (f : X ⟶ Y) [IsIso f.appTop] {C : Clopens Y} {x : X} :
    x ∈ f.clopensOrderIso C ↔ f x ∈ C := Iff.rfl

/-- If `f : X ⟶ Y` induces an isomorphism on global sections, `Nonempty X ↔ Nonempty Y`. -/
theorem nonempty_iff_of_isIso_appTop (f : X ⟶ Y) [IsIso f.appTop] : Nonempty X ↔ Nonempty Y := by
  have hcl (S : Scheme.{u}) : Nonempty S ↔ Nontrivial (Clopens S) :=
    ⟨fun ⟨x⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ by simpa using Set.ext_iff.mp (congrArg SetLike.coe h) x⟩⟩,
      fun ⟨C₁, C₂, hne⟩ ↦ by
        by_contra! hemp; exact hne (Clopens.ext (Set.ext fun x ↦ False.elim (hemp.false x)))⟩
  rw [hcl X, hcl Y]; exact f.clopensOrderIso.toEquiv.nontrivial_congr.symm

/-- Global-section isomorphism implies `PreconnectedSpace X ↔ PreconnectedSpace Y`. -/
theorem preconnectedSpace_iff_of_isIso_appTop (f : X ⟶ Y) [IsIso f.appTop] :
    PreconnectedSpace X ↔ PreconnectedSpace Y := by
  have hcl (S : Scheme.{u}) : PreconnectedSpace S ↔ ∀ C : Clopens S, C = ⊥ ∨ C = ⊤ := by
    rw [preconnectedSpace_iff_clopen]
    exact ⟨fun h C ↦ (h C C.isClopen).imp Clopens.ext Clopens.ext,
      fun h s hs ↦ (h ⟨s, hs⟩).imp (congrArg SetLike.coe) (congrArg SetLike.coe)⟩
  rw [hcl X, hcl Y]
  exact ⟨fun hX C ↦ (hX (f.clopensOrderIso C)).imp
    (fun h0 ↦ f.clopensOrderIso.injective (h0.trans (map_bot f.clopensOrderIso).symm))
    (fun h1 ↦ f.clopensOrderIso.injective (h1.trans (map_top f.clopensOrderIso).symm)),
    fun hY D ↦ (hY (f.clopensOrderIso.symm D)).imp
      (fun h0 ↦ by
        simpa only [OrderIso.apply_symm_apply, map_bot] using congrArg f.clopensOrderIso h0)
      (fun h1 ↦ by
        simpa only [OrderIso.apply_symm_apply, map_top] using congrArg f.clopensOrderIso h1)⟩

/-- Global-section isomorphism implies `ConnectedSpace X ↔ ConnectedSpace Y`. -/
theorem connectedSpace_iff_of_isIso_appTop (f : X ⟶ Y) [IsIso f.appTop] :
    ConnectedSpace X ↔ ConnectedSpace Y := by
  rw [connectedSpace_iff_clopen, connectedSpace_iff_clopen, ← preconnectedSpace_iff_clopen,
    ← preconnectedSpace_iff_clopen, f.nonempty_iff_of_isIso_appTop,
    f.preconnectedSpace_iff_of_isIso_appTop]
end ClopenRigidity

/-! ### 4. Flat Base Change, Fpqc Descent of Contractions, and Projective Line Witnesses -/

section BaseChangeAndFpqc

private theorem isIso_pullback_map_unit_iff_isIso_unit_baseChange
    {X X' Y Y' : Scheme.{u}} {q : X' ⟶ X} {c' : X' ⟶ Y'} {c : X ⟶ Y} {g : Y' ⟶ Y}
    (H : IsPullback q c' c g) [QuasiCompact c] [QuasiSeparated c] [Flat g] :
    IsIso ((Scheme.Modules.pullback g).map
      ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (𝟙_ Y.Modules))) ↔
      IsIso ((Scheme.Modules.pullbackPushforwardAdjunction c').unit.app (𝟙_ Y'.Modules)) := by
  let ηc' := (Scheme.Modules.pullbackPushforwardAdjunction c').unit.app (𝟙_ Y'.Modules)
  let e1 := Scheme.Modules.pullbackObjUnitIso g
  let α := (Scheme.Modules.pullbackComp c' g).hom.app (𝟙_ Y.Modules) ≫
    (Scheme.Modules.pullbackCongr H.w.symm).hom.app (𝟙_ Y.Modules) ≫
    (Scheme.Modules.pullbackComp q c).inv.app (𝟙_ Y.Modules)
  have hbc : IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app
      ((Scheme.Modules.pullback c).obj (𝟙_ Y.Modules))) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app H _
  have hα : IsIso α := @IsIso.comp_isIso' _ _ _ _ _ _ _ inferInstance
    (@IsIso.comp_isIso' _ _ _ _ _ _ _ inferInstance inferInstance)
  have hmapα : IsIso ((Scheme.Modules.pushforward c').map α) :=
    Functor.map_isIso (Scheme.Modules.pushforward c') α
  have hcomm := Scheme.Modules.pullback_map_unit_comp_pushforwardBaseChange_app
    H.toCommSq (𝟙_ Y.Modules)
  have hnat := (Scheme.Modules.pullbackPushforwardAdjunction c').unit.naturality e1.hom
  have he1 : IsIso e1.hom := inferInstance
  have hmape1_in : IsIso ((Scheme.Modules.pullback c').map e1.hom) :=
    Functor.map_isIso (Scheme.Modules.pullback c') e1.hom
  have hmape1 : IsIso ((Scheme.Modules.pushforward c').map
      ((Scheme.Modules.pullback c').map e1.hom)) :=
    Functor.map_isIso (Scheme.Modules.pushforward c') ((Scheme.Modules.pullback c').map e1.hom)
  exact Iff.trans ⟨fun h ↦ @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hmapα
        (hcomm ▸ @IsIso.comp_isIso' _ _ _ _ _ _ _ h hbc),
      fun h ↦ @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hbc
        (hcomm.symm ▸ @IsIso.comp_isIso' _ _ _ _ _ _ _ h hmapα)⟩
    ⟨fun h ↦ @IsIso.of_isIso_comp_left _ _ _ _ _ e1.hom ηc' he1
        (hnat.symm ▸ @IsIso.comp_isIso' _ _ _ _ _ _ _ h hmape1),
      fun h ↦ @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hmape1
        (hnat ▸ @IsIso.comp_isIso' _ _ _ _ _ e1.hom ηc' he1 h)⟩

/-- Flat base-change permanence of universally closed quasi-separated contractions. -/
theorem IsContraction.of_isPullback {X X' Y Y' : Scheme.{u}} {q : X' ⟶ X} {c' : X' ⟶ Y'}
    {c : X ⟶ Y} {g : Y' ⟶ Y} (H : IsPullback q c' c g) [UniversallyClosed c] [QuasiSeparated c]
    [IsContraction c] [Flat g] : IsContraction c' := by
  have hsurj : Surjective c' := MorphismProperty.of_isPullback (P := @Surjective) H inferInstance
  have huc : UniversallyClosed c' :=
    MorphismProperty.of_isPullback (P := @UniversallyClosed) H inferInstance
  have hηc : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (𝟙_ Y.Modules)) :=
    (forall_isIso_app_iff_isIso_unit c).mp IsContraction.isIso_app
  have happ : ∀ U : Y'.Opens, IsIso (c'.app U) := (forall_isIso_app_iff_isIso_unit c').mpr <|
    (isIso_pullback_map_unit_iff_isIso_unit_baseChange H).mp
      (Functor.map_isIso (Scheme.Modules.pullback g) _)
  exact IsContraction.of_universallyClosed c'

/-- `pullback.snd c g` is a contraction for universally closed quasi-separated `c` and flat `g`. -/
instance instIsContractionPullbackSnd {X Y Y' : Scheme.{u}} (c : X ⟶ Y) (g : Y' ⟶ Y)
    [UniversallyClosed c] [QuasiSeparated c] [IsContraction c] [Flat g] :
    IsContraction (pullback.snd c g) :=
  IsContraction.of_isPullback (IsPullback.of_hasPullback c g)

/-- Fpqc descent of universally closed quasi-separated contractions along an fpqc covering sieve. -/
theorem IsContraction.of_fpqc {X Y : Scheme.{u}} (c : X ⟶ Y) [UniversallyClosed c]
    [QuasiSeparated c] {ι : Type v} {Z : ι → Scheme.{u}} (p : ∀ i, Z i ⟶ Y)
    (hp : Sieve.ofArrows Z p ∈ Scheme.fpqcTopology Y) [∀ i, Flat (p i)]
    (hc : ∀ i, IsContraction (pullback.snd c (p i))) : IsContraction c := by
  have hflat : Sieve.ofArrows Z p ∈ Scheme.grothendieckTopology (@Flat) Y :=
    Precoverage.toGrothendieck_mono Scheme.propQCPrecoverage_le_precoverage Y hp
  have hsurj : Surjective c := ⟨fun y ↦ by
    obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hflat
    obtain ⟨j, z, rfl⟩ :=
      ((Scheme.presieve₀_mem_precoverage_iff 𝒰.toPreZeroHypercover).mp 𝒰.mem₀).1 y
    obtain ⟨i, a, hfac⟩ :=
      (Sieve.mem_ofArrows_iff Z p (𝒰.f j)).mp (h𝒰 (𝒰.X j) (𝒰.f j) (Presieve.ofArrows.mk j))
    have hci := hc i
    obtain ⟨w, hw⟩ := (pullback.snd c (p i)).surjective (a z)
    refine ⟨pullback.fst c (p i) w, ?_⟩
    calc
      c (pullback.fst c (p i) w) = (pullback.fst c (p i) ≫ c) w := rfl
      _ = (pullback.snd c (p i) ≫ p i) w := by rw [pullback.condition]
      _ = (a ≫ p i) z := by change p i (pullback.snd c (p i) w) = _; rw [hw]; rfl
      _ = 𝒰.f j z := by rw [hfac]⟩
  let η : 𝟙_ Y.Modules ⟶
      (Scheme.Modules.pushforward c).obj ((Scheme.Modules.pullback c).obj (𝟙_ Y.Modules)) :=
    (Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (𝟙_ Y.Modules)
  have happ : ∀ U : Y.Opens, IsIso (c.app U) := (forall_isIso_app_iff_isIso_unit c).mpr <|
    Scheme.Modules.Hom.isIso_of_fpqc η p hp fun i ↦ by
      have hci := hc i
      exact (isIso_pullback_map_unit_iff_isIso_unit_baseChange
        (IsPullback.of_hasPullback c (p i))).mpr
        ((forall_isIso_app_iff_isIso_unit (pullback.snd c (p i))).mp IsContraction.isIso_app)
  exact IsContraction.of_universallyClosed c

/-- Single-morphism fpqc descent of universally closed contractions along `p : Y' ⟶ Y`. -/
theorem universallyClosed_and_isContraction_of_pullback_snd {X Y Y' : Scheme.{u}}
    (c : X ⟶ Y) [QuasiSeparated c] (p : Y' ⟶ Y) [Surjective p] [Flat p] [QuasiCompact p]
    [UniversallyClosed (pullback.snd c p)] [IsContraction (pullback.snd c p)] :
    UniversallyClosed c ∧ IsContraction c := by
  let Q : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hpQ : Q p := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have huc : UniversallyClosed c :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @UniversallyClosed) (Q := Q) hpQ
      inferInstance
  have hmem : Sieve.ofArrows (fun _ : PUnit.{1} ↦ Y') (fun _ ↦ p) ∈ Scheme.fpqcTopology Y := by
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
    exact Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage p)
  exact ⟨huc, IsContraction.of_fpqc c (fun _ : PUnit.{1} ↦ p) hmem fun _ ↦ inferInstance⟩
end BaseChangeAndFpqc

section Witnesses
/-- For every commutative ring `R` and `r : R`, the structure morphism
`projectiveLine R ↘ Spec (.of R)` induces an isomorphism on sections over the distinguished basic
open `PrimeSpectrum.basicOpen r`. -/
theorem isIso_app_projectiveLine_basicOpen (R : Type u) [CommRing R] (r : R) :
    IsIso ((projectiveLine R ↘ Spec (.of R)).app (PrimeSpectrum.basicOpen r)) := by
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen r
  let S := Localization.Away r
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g : projectiveLine S ⟶ projectiveLine R := projectiveLine.baseChangeProjection R S
  let e : Spec (.of S) ≅ U.toScheme := (basicOpenIsoSpecAway (R := .of R) r).symm
  have he : e.hom ≫ U.ι = f := by
    dsimp only [e, f]; rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (basicOpenIsoSpecAway_hom_SpecMap (R := .of R) r).symm
  have hpb : IsPullback g ((projectiveLine S ↘ Spec (.of S)) ≫ e.hom)
      (projectiveLine R ↘ Spec (.of R)) U.ι :=
    (projectiveLine.isPullback_baseChangeProjection R S).of_iso (Iso.refl _) (Iso.refl _) e
      (Iso.refl _) (Category.id_comp g).symm (by simp) (Category.comp_id _)
      ((Category.comp_id f).trans he.symm)
  have hg_iso : IsIso (g.appLE ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ U) ⊤
      hpb.toCommSq.top_le_preimage_preimage) := hpb.isIso_appLE
  have hcomm : U.topIso.hom ≫ (projectiveLine R ↘ Spec (.of R)).app U ≫
      g.appLE ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ U) ⊤ hpb.toCommSq.top_le_preimage_preimage =
      ((projectiveLine S ↘ Spec (.of S)) ≫ e.hom).appTop := by
    ext x; exact hpb.toCommSq.appLE_app_topIso_hom x
  have hisoS : IsIso (projectiveLine S ↘ Spec (.of S)).appTop := by
    have hfac : CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections S (projectiveLine S)) =
        (Scheme.ΓSpecIso (.of S)).inv ≫ (projectiveLine S ↘ Spec (.of S)).appTop := by
      ext x; exact Scheme.Modules.baseRingToGlobalSections_apply S (projectiveLine S) x
    have hhom : IsIso (CommRingCat.ofHom
        (Scheme.Modules.baseRingToGlobalSections S (projectiveLine S))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (projectiveLine.bijective_baseRingToGlobalSections S)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (Scheme.ΓSpecIso (.of S)).inv _ inferInstance
      (hfac ▸ hhom)
  have hisoRHS : IsIso ((projectiveLine S ↘ Spec (.of S)) ≫ e.hom).appTop := by
    rw [Scheme.Hom.comp_appTop]
    exact @IsIso.comp_isIso' _ _ _ _ _ (e.hom.app ⊤) (projectiveLine S ↘ Spec (.of S)).appTop
      inferInstance hisoS
  have hisoMid := @IsIso.of_isIso_comp_left _ _ _ _ _ U.topIso.hom _ inferInstance
    (hcomm.symm ▸ hisoRHS)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((projectiveLine R ↘ Spec (.of R)).app U) _
    hg_iso hisoMid

/-- For every commutative ring `R`, `projectiveLine R ↘ Spec (.of R)` is proper. -/
theorem isProper_projectiveLine_over (R : Type u) [CommRing R] :
    IsProper (projectiveLine R ↘ Spec (.of R)) := inferInstance

/-- For every commutative ring `R`, `projectiveLine R ↘ Spec (.of R)` is a contraction. -/
instance instIsContractionProjectiveLineOver (R : Type u) [CommRing R] :
    IsContraction (projectiveLine R ↘ Spec (.of R)) := by
  let p := (projectiveLine R ↘ Spec (.of R))
  have hsurj : Surjective p := ⟨fun y ↦ ⟨projectiveLine.infinitySection R y,
    congrArg (fun φ : Spec (.of R) ⟶ Spec (.of R) ↦ φ y) (projectiveLine.infinitySection_over R)⟩⟩
  let ψ : (Spec (.of R)).sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat p.base).obj (projectiveLine R).sheaf :=
    ObjectProperty.homMk p.c
  have hψ : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis PrimeSpectrum.isBasis_basic_opens
    fun r ↦ isIso_app_projectiveLine_basicOpen R r
  have hc : IsIso p.c :=
    inferInstanceAs (IsIso ((TopCat.Sheaf.forget CommRingCat (Spec (.of R))).map ψ))
  have happ : ∀ U : (Spec (.of R)).Opens, IsIso (p.app U) :=
    fun U ↦ NatIso.isIso_app_of_isIso p.c (op U)
  exact IsContraction.of_universallyClosed p

/-- Over any nontrivial commutative ring `R`, `projectiveLine R ↘ Spec (.of R)` is not injective. -/
theorem not_injective_projectiveLine_over (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Function.Injective (projectiveLine R ↘ Spec (.of R)) := by
  intro hinj; let p := (projectiveLine R ↘ Spec (.of R))
  obtain ⟨y⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  let s₀ : Spec (.of R) ⟶ projectiveLine R :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) ≫
      projectiveLine.polynomialChartι R 0
  have hs₀ : s₀ ≫ p = 𝟙 (Spec (.of R)) := by
    dsimp only [s₀, p]
    rw [Category.assoc, projectiveLine.polynomialChartι_over, ← Spec.map_comp, ← Spec.map_id]
    congr 1; ext c; simp
  have heq : s₀ y = projectiveLine.infinitySection R y := hinj <| by
    change (s₀ ≫ p) y = (projectiveLine.infinitySection R ≫ p) y
    rw [hs₀, projectiveLine.infinitySection_over]
  exact projectiveLine.infinitySection_notMem_range_polynomialChartι R y
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) y, heq⟩

/-- Over nontrivial `R`, `projectiveLine R ↘ Spec (.of R)` is not an isomorphism of schemes. -/
theorem not_isIso_projectiveLine_over (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsIso (projectiveLine R ↘ Spec (.of R)) := by
  rw [isIso_iff_isContraction_and_injective, not_and]
  exact fun _ ↦ not_injective_projectiveLine_over R

/-- Over `ℚ`, `projectiveLine ℚ ↘ Spec (.of ℚ)` is a non-injective proper contraction. -/
theorem isContraction_and_not_isIso_projectiveLine_rat :
    Nontrivial (projectiveLine ℚ) ∧ IsProper (projectiveLine ℚ ↘ Spec (.of ℚ)) ∧
      IsContraction (projectiveLine ℚ ↘ Spec (.of ℚ)) ∧
      ¬ Function.Injective (projectiveLine ℚ ↘ Spec (.of ℚ)) ∧
      ¬ IsIso (projectiveLine ℚ ↘ Spec (.of ℚ)) := by
  have hnt : Nontrivial (projectiveLine ℚ) := by
    obtain ⟨y⟩ : Nonempty (Spec (.of ℚ)) := inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
    refine ⟨⟨(Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) ≫
        projectiveLine.polynomialChartι ℚ 0) y, projectiveLine.infinitySection ℚ y, fun h ↦ ?_⟩⟩
    exact projectiveLine.infinitySection_notMem_range_polynomialChartι ℚ y
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) y, h⟩
  exact ⟨hnt, inferInstance, inferInstance, not_injective_projectiveLine_over ℚ,
    not_isIso_projectiveLine_over ℚ⟩

private theorem surjective_of_isIso_specMap_appTop {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) (h : IsIso (Spec.map (CommRingCat.ofHom φ)).appTop) : Function.Surjective φ := by
  have hcomp : IsIso ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop) :=
    @IsIso.comp_isIso' _ _ _ _ _ _ _ inferInstance h
  rw [← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)] at hcomp
  have hφ : IsIso (CommRingCat.ofHom φ) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (CommRingCat.ofHom φ) _
      (inferInstance : IsIso (Scheme.ΓSpecIso (.of A)).inv) hcomp
  exact ((ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom φ)).mp hφ).2

/-- Over `ℚ`, the affine-line projection `𝔸¹_ℚ = Spec ℚ[X] ⟶ Spec ℚ` is not a contraction. -/
theorem not_isContraction_affineLine_rat :
    ¬ IsContraction (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X]))) := by
  intro hc
  obtain ⟨q, hq⟩ := surjective_of_isIso_specMap_appTop (Polynomial.C : ℚ →+* ℚ[X])
    (inferInstance : IsIso (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X]))).appTop)
    Polynomial.X
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X] at hdeg; exact zero_ne_one hdeg

/-- Over `ℚ`, `Spec (ℚ[X]/(X^2 - 2)) ⟶ Spec ℚ` is not a contraction. -/
theorem not_isContraction_quadraticAdjoinRoot_rat : ¬ IsContraction (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)))))) := by
  intro hc; let f : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C 2
  have hsurj := surjective_of_isIso_specMap_appTop (algebraMap ℚ (AdjoinRoot f))
    (inferInstance : IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AdjoinRoot f)))).appTop)
  have hf0 : f ≠ 0 := (Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide)).ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  have hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow_sub_C (R := ℚ) (n := 2) (a := 2)]
  obtain ⟨q, hq⟩ := hsurj (AdjoinRoot.root f)
  let i₀ : Fin pb.dim := ⟨0, by omega⟩; let i₁ : Fin pb.dim := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun heq ↦ by simpa [i₀, i₁] using congrArg Fin.val heq
  have hroot : AdjoinRoot.root f = pb.basis i₁ := by
    rw [pb.basis_eq_pow i₁]; change AdjoinRoot.root f = pb.gen ^ 1
    rw [pow_one, AdjoinRoot.powerBasis_gen]
  have halg : algebraMap ℚ (AdjoinRoot f) q = q • pb.basis i₀ := by
    rw [pb.basis_eq_pow i₀]; change algebraMap ℚ (AdjoinRoot f) q = q • pb.gen ^ 0
    rw [pow_zero, Algebra.algebraMap_eq_smul_one]
  rw [hroot, halg] at hq
  have hcoord := congrArg (fun x ↦ pb.basis.repr x i₁) hq
  rw [LinearEquiv.map_smul, pb.basis.repr_self, pb.basis.repr_self, smul_apply,
    Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne heq.symm)),
    Finsupp.single_eq_same, smul_zero] at hcoord
  exact zero_ne_one hcoord

/-- Over `ℚ`, the fold morphism `Spec ℚ ⨿ Spec ℚ ⟶ Spec ℚ` is not a contraction. -/
theorem not_isContraction_coprodFold_rat :
    ¬ IsContraction (Limits.coprod.desc (𝟙 (Spec (.of ℚ))) (𝟙 (Spec (.of ℚ)))) := by
  intro hc; let S := Spec (.of ℚ); let fold : S ⨿ S ⟶ S := Limits.coprod.desc (𝟙 S) (𝟙 S)
  have hconnS : ConnectedSpace S := inferInstanceAs (ConnectedSpace (PrimeSpectrum ℚ))
  have hconnCoprod : ConnectedSpace ↥(S ⨿ S) := (connectedSpace_iff_of_isIso_appTop fold).mpr hconnS
  let i₁ : S ⟶ S ⨿ S := Limits.coprod.inl; let i₂ : S ⟶ S ⨿ S := Limits.coprod.inr
  have hcompl := AlgebraicGeometry.isCompl_range_inl_inr S S
  obtain ⟨p⟩ : Nonempty S := inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
  obtain ⟨z, hz⟩ := nonempty_inter i₁.isOpenEmbedding.isOpen_range
    i₂.isOpenEmbedding.isOpen_range hcompl.sup_eq_top ⟨i₁ p, p, rfl⟩ ⟨i₂ p, p, rfl⟩
  exact Set.disjoint_left.mp hcompl.disjoint hz.1 hz.2
end Witnesses

end Scheme.Hom
end AlgebraicGeometry
