module

public import PaperLib.CategoryTheory.Preadditive.CatCenter
public import PaperLib.RepresentationTheory.Character.Filtration
public import PaperLib.RepresentationTheory.SmoothAdmissible.DiscreteBridge
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.Subcategory

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Abelian Structure on `Rep.Smooth`, Central $\mathrm{Ext}$ Annihilation, and Filtration Clearing

Abelian and $A$-linear category structure on smooth representations `Rep.Smooth A G`, central
annihilation of `CategoryTheory.Abelian.Ext` along finite filtrations (generalizing and specializing
to `Rep.Smooth A G`), and filtration denominator clearing for intertwining maps.

## Main declarations

* `Rep.Smooth.instContainsZeroIsSmooth`, `Rep.Smooth.instIsClosedUnderSubobjectsIsSmooth`,
  `Rep.Smooth.instIsClosedUnderQuotientsIsSmooth`,
  `Rep.Smooth.instIsClosedUnderBinaryProductsIsSmooth`,
  `Rep.Smooth.instIsClosedUnderFiniteProductsIsSmooth`, `Rep.Smooth.centerToCatCenter`.
* `Rep.Smooth.ofSubrepresentation`, `Rep.Smooth.ofSubquotient`,
  `Rep.Smooth.shortExact_ofSubrepresentation_ofSubquotient`.
* `CategoryTheory.Abelian.Ext.sub_smul_eq_zero_of_catCenter`,
  `CategoryTheory.Abelian.Ext.mul_smul_eq_zero_of_shortExact_left`,
  `CategoryTheory.Abelian.Ext.mul_smul_eq_zero_of_shortExact_right`,
  `CategoryTheory.Abelian.Ext.prod_smul_eq_zero_of_filtrations`,
  `CategoryTheory.Abelian.Ext.subsingleton_of_filtrations_isUnit`,
  `Rep.Smooth.ext_prod_smul_eq_zero_of_filtrations`,
  `Rep.Smooth.ext_eq_zero_of_filtrations_isUnit`.
* `Subrepresentation.liftQ`, `Subrepresentation.subquotientMk`,
  `Subrepresentation.subquotientLiftQ`, `Representation.rangeAlgebraMapSubrep`,
  `Representation.IntertwiningMap.prod_smul_apply_mem_of_filtration`,
  `Representation.IntertwiningMap.prodSmulCodRestrictOfFiltration`,
  `Representation.IntertwiningMap.prod_smul_mem_range_algebraMap_of_filtration`,
  `Representation.IntertwiningMap.prodSmulToLinearCharacterOfFiltration`.
* `Rep.Smooth.exists_central_ext_separation_zmod2`,
  `Representation.exists_filtration_denominator_clearing_zmod2`.
-/

public section
open CategoryTheory Limits
open scoped ZeroObject
universe u v w w'

/-! ### 1. Quotient and subquotient intertwining maps -/
namespace Subrepresentation
section QuotientLift
variable {A G V W : Type*} [Ring A] [Monoid G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}
/-- Descend `φ : ρ → σ` vanishing on `U` (`U ≤ φ.ker`) to `U.quotient → σ`. -/
@[expose] def liftQ (U : Subrepresentation ρ) (φ : Representation.IntertwiningMap ρ σ)
    (hU : U ≤ φ.ker) : Representation.IntertwiningMap U.quotient σ where
  toLinearMap := U.toSubmodule.liftQ φ.toLinearMap hU
  isIntertwining' g := by
    apply Submodule.linearMap_qext U.toSubmodule
    ext v; exact Representation.IntertwiningMap.isIntertwining ρ σ φ g v

theorem liftQ_def (U : Subrepresentation ρ) (φ : Representation.IntertwiningMap ρ σ)
    (hU : U ≤ φ.ker) : (liftQ U φ hU).toLinearMap = U.toSubmodule.liftQ φ.toLinearMap hU := rfl

@[simp, grind =] theorem liftQ_apply_mk (U : Subrepresentation ρ)
    (φ : Representation.IntertwiningMap ρ σ) (hU : U ≤ φ.ker) (v : V) :
    liftQ U φ hU (Submodule.Quotient.mk v) = φ v := rfl

@[simp] theorem liftQ_comp_quotientMk (U : Subrepresentation ρ)
    (φ : Representation.IntertwiningMap ρ σ) (hU : U ≤ φ.ker) :
    (liftQ U φ hU).comp U.quotientMk = φ :=
  Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ by
    simp only [Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
      Representation.IntertwiningMap.toLinearMap_apply, coe_quotientMk, Submodule.mkQ_apply,
      liftQ_apply_mk])

/-- Canonical surjection `U₂ → U₂ / U₁` onto `Subrepresentation.subquotient h`. -/
@[expose] def subquotientMk {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    Representation.IntertwiningMap U₂.toRepresentation (subquotient h) where
  toLinearMap := (ofLe h).toSubmodule.mkQ
  isIntertwining' g := LinearMap.ext fun x ↦ (subquotient_apply_mk h g x).symm

theorem subquotientMk_def {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    (subquotientMk h).toLinearMap = (ofLe h).toSubmodule.mkQ := rfl

@[simp, grind =] theorem subquotientMk_apply {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂)
    (x : U₂.toSubmodule) : subquotientMk h x = Submodule.Quotient.mk x := rfl

theorem subquotientMk_surjective {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    Function.Surjective (subquotientMk h) := Submodule.mkQ_surjective (ofLe h).toSubmodule

/-- Descend `φ : U₂ → σ` vanishing on `ofLe h` to `subquotient h → σ`. -/
@[expose] def subquotientLiftQ {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂)
    (φ : Representation.IntertwiningMap U₂.toRepresentation σ) (hker : ofLe h ≤ φ.ker) :
    Representation.IntertwiningMap (subquotient h) σ where
  toLinearMap := (ofLe h).toSubmodule.liftQ φ.toLinearMap hker
  isIntertwining' g := by
    apply Submodule.linearMap_qext (ofLe h).toSubmodule
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, subquotient_apply_mk]
    exact Representation.IntertwiningMap.isIntertwining U₂.toRepresentation σ φ g x

theorem subquotientLiftQ_def {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂)
    (φ : Representation.IntertwiningMap U₂.toRepresentation σ) (hker : ofLe h ≤ φ.ker) :
    (subquotientLiftQ h φ hker).toLinearMap = (ofLe h).toSubmodule.liftQ φ.toLinearMap hker := rfl

@[simp, grind =] theorem subquotientLiftQ_apply_mk {U₁ U₂ : Subrepresentation ρ}
    (h : U₁ ≤ U₂) (φ : Representation.IntertwiningMap U₂.toRepresentation σ)
    (hker : ofLe h ≤ φ.ker) (x : U₂.toSubmodule) :
    subquotientLiftQ h φ hker (Submodule.Quotient.mk x) = φ x := rfl
end QuotientLift
end Subrepresentation

/-! ### 2. Abelian and $A$-linear structure on `Rep.Smooth A G` -/
namespace Rep.Smooth
section AbelianStructure
variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
/-- Extensionality for morphisms in `Rep.Smooth A G` checked pointwise on vectors. -/
@[ext] theorem hom_ext_apply {M N : Rep.Smooth.{u, v, w} A G} {f g : M ⟶ N}
    (h : ∀ v : M.obj.V, f.hom.hom v = g.hom.hom v) : f = g :=
  ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext h)))

/-- The smoothness predicate on `Rep A G` contains the canonical zero representation. -/
instance instContainsZeroIsSmooth :
    ObjectProperty.ContainsZero (fun M : Rep.{w} A G ↦ M.ρ.IsSmooth) where
  exists_zero := ⟨0, isZero_zero _, ⟨fun v ↦ by
    have hzero : 𝟙 (0 : Rep.{w} A G) = 0 := (isZero_zero (Rep.{w} A G)).eq_of_src _ _
    have hv : v = 0 := congrArg (fun f : (0 : Rep.{w} A G) ⟶ 0 ↦ f.hom v) hzero
    rw [hv, Representation.stabilizer_zero, Subgroup.coe_top]
    exact isOpen_univ⟩⟩

/-- Smooth representations in `Rep A G` are closed under subobjects (hence under kernels and
isomorphisms). -/
instance instIsClosedUnderSubobjectsIsSmooth :
    ObjectProperty.IsClosedUnderSubobjects (fun M : Rep.{w} A G ↦ M.ρ.IsSmooth) where
  prop_of_mono f _ hY := hY.of_injective f.hom ((Rep.mono_iff_injective f).mp inferInstance)

/-- Smooth representations in `Rep A G` are closed under quotients (hence under cokernels). -/
instance instIsClosedUnderQuotientsIsSmooth [SeparatelyContinuousMul G] :
    ObjectProperty.IsClosedUnderQuotients (fun M : Rep.{w} A G ↦ M.ρ.IsSmooth) where
  prop_of_epi f _ hX := hX.of_surjective f.hom ((Rep.epi_iff_surjective f).mp inferInstance)

/-- Smooth representations in `Rep A G` are closed under binary products. -/
instance instIsClosedUnderBinaryProductsIsSmooth :
    ObjectProperty.IsClosedUnderBinaryProducts (fun M : Rep.{w} A G ↦ M.ρ.IsSmooth) :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' <| by
    rintro _ ⟨F, hF⟩
    let X : Rep.{w} A G := F.obj ⟨WalkingPair.left⟩
    let Y : Rep.{w} A G := F.obj ⟨WalkingPair.right⟩
    let eF : F ≅ Limits.pair X Y := Discrete.natIso fun j ↦ match j with
      | ⟨WalkingPair.left⟩ => Iso.refl X
      | ⟨WalkingPair.right⟩ => Iso.refl Y
    have hiso : limit F ≅ Rep.of (X.ρ.prod Y.ρ) :=
      (Limits.HasLimit.isoOfNatIso eF).trans (Rep.prodIsoProduct X Y).symm
    have hprod : (Rep.of (X.ρ.prod Y.ρ)).ρ.IsSmooth :=
      Representation.isSmooth_prod_iff.mpr ⟨hF ⟨WalkingPair.left⟩, hF ⟨WalkingPair.right⟩⟩
    exact ObjectProperty.prop_of_iso (P := fun M : Rep.{w} A G ↦ M.ρ.IsSmooth) hiso.symm hprod

/-- Smooth representations in `Rep A G` are closed under finite products, yielding `Abelian` and
`Linear A` structures on `Rep.Smooth A G`. -/
instance instIsClosedUnderFiniteProductsIsSmooth :
    ObjectProperty.IsClosedUnderFiniteProducts (fun M : Rep.{w} A G ↦ M.ρ.IsSmooth) :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'
end AbelianStructure
section CenterToCatCenter
variable (A : Type u) (G : Type v) [CommRing A] [Group G] [TopologicalSpace G]
/-- Canonical monoid homomorphism `Subgroup.center G →* CatCenter (Rep.Smooth A G)` acting on each
smooth representation `M` via `M.obj.ρ z`. -/
@[expose] def centerToCatCenter : Subgroup.center G →* CatCenter (Rep.Smooth.{u, v, w} A G) where
  toFun z := End.of
    { app := fun M ↦ ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap := M.obj.ρ z.val
          isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ by
            change M.obj.ρ z.val (M.obj.ρ g v) = M.obj.ρ g (M.obj.ρ z.val v)
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
              Subgroup.mem_center_iff.mp z.property g] }
      naturality := fun {M N} f ↦ hom_ext_apply fun v ↦
        (Representation.IntertwiningMap.isIntertwining M.obj.ρ N.obj.ρ f.hom.hom z.val v).symm }
  map_one' := CatCenter.ext _ _ fun M ↦ hom_ext_apply fun v ↦ by
    change M.obj.ρ (1 : G) v = v; rw [map_one, one_apply_eq_self]
  map_mul' z₁ z₂ := CatCenter.ext _ _ fun M ↦ hom_ext_apply fun v ↦ by
    change M.obj.ρ (z₁.val * z₂.val) v = _
    rw [CatCenter.mul_app']
    change M.obj.ρ (z₁.val * z₂.val) v = M.obj.ρ z₁.val (M.obj.ρ z₂.val v)
    rw [map_mul, mul_apply_eq_comp]
variable {A G}
theorem centerToCatCenter_def (z : Subgroup.center G) (M : Rep.Smooth.{u, v, w} A G) :
    ((centerToCatCenter.{u, v, w} A G z).app M).hom.hom.toLinearMap = M.obj.ρ z.val := rfl

@[simp, grind =] theorem centerToCatCenter_apply_app_hom_apply (z : Subgroup.center G)
    (M : Rep.Smooth.{u, v, w} A G) (v : M.obj.V) :
    ((centerToCatCenter.{u, v, w} A G z).app M).hom.hom v = M.obj.ρ z.val v := rfl

/-- `centerToCatCenter A G z` acts as `a • 𝟙 M` iff `M.obj.ρ z.1 v = a • v` for all `v`. -/
theorem centerToCatCenter_app_eq_smul_id_iff (z : Subgroup.center G)
    (M : Rep.Smooth.{u, v, w} A G) (a : A) :
    (centerToCatCenter.{u, v, w} A G z).app M = a • 𝟙 M ↔
      ∀ v : M.obj.V, M.obj.ρ z.val v = a • v :=
  ⟨fun h v ↦ congrArg (fun f : M ⟶ M ↦ f.hom.hom v) h, fun h ↦ hom_ext_apply h⟩
end CenterToCatCenter
section SubrepAndSubquotient
variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
/-- A subrepresentation `U` of `M : Rep.Smooth A G` bundled as an object of `Rep.Smooth A G`. -/
@[expose] def ofSubrepresentation (M : Rep.Smooth.{u, v, w} A G)
    (U : Subrepresentation M.obj.ρ) : Rep.Smooth.{u, v, w} A G :=
  ⟨Rep.of U.toRepresentation, M.property.of_injective U.subtype U.subtype_injective⟩

theorem ofSubrepresentation_def (M : Rep.Smooth.{u, v, w} A G) (U : Subrepresentation M.obj.ρ) :
    (ofSubrepresentation M U).obj = Rep.of U.toRepresentation := rfl

@[simp, grind =] theorem ofSubrepresentation_ρ_apply (M : Rep.Smooth.{u, v, w} A G)
    (U : Subrepresentation M.obj.ρ) (g : G) (x : U.toSubmodule) :
    ((ofSubrepresentation M U).obj.ρ g x : U.toSubmodule).val = M.obj.ρ g x.val := rfl

/-- A subquotient `U₂ / U₁` of `M : Rep.Smooth A G` bundled as an object of `Rep.Smooth A G`. -/
@[expose] def ofSubquotient [SeparatelyContinuousMul G] (M : Rep.Smooth.{u, v, w} A G)
    {U₁ U₂ : Subrepresentation M.obj.ρ} (h : U₁ ≤ U₂) : Rep.Smooth.{u, v, w} A G :=
  ⟨Rep.of (Subrepresentation.subquotient h),
    (M.property.of_injective U₂.subtype U₂.subtype_injective).of_surjective
      (Subrepresentation.subquotientMk h) (Subrepresentation.subquotientMk_surjective h)⟩

theorem ofSubquotient_def [SeparatelyContinuousMul G] (M : Rep.Smooth.{u, v, w} A G)
    {U₁ U₂ : Subrepresentation M.obj.ρ} (h : U₁ ≤ U₂) :
    (ofSubquotient M h).obj = Rep.of (Subrepresentation.subquotient h) := rfl

@[simp, grind =] theorem ofSubquotient_ρ_apply_mk [SeparatelyContinuousMul G]
    (M : Rep.Smooth.{u, v, w} A G)
    {U₁ U₂ : Subrepresentation M.obj.ρ} (h : U₁ ≤ U₂) (g : G) (x : U₂.toSubmodule) :
    (ofSubquotient M h).obj.ρ g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (U₂.toRepresentation g x) :=
  Subrepresentation.subquotient_apply_mk h g x

/-- The bottom subrepresentation `⊥` gives a zero object in `Rep.Smooth A G`. -/
theorem isZero_ofSubrepresentation_bot (M : Rep.Smooth.{u, v, w} A G) :
    IsZero (ofSubrepresentation M ⊥) := by
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext_apply fun (x : (⊥ : Subrepresentation M.obj.ρ).toSubmodule) ↦ Subtype.ext ?_
  have hx : x.val ∈ (⊥ : Submodule A M.obj.V) :=
    Subrepresentation.toSubmodule_bot (ρ := M.obj.ρ) ▸ x.property
  exact (Submodule.mem_bot A).mp hx

/-- Canonical isomorphism `ofSubrepresentation M ⊤ ≅ M` in `Rep.Smooth A G`. -/
@[expose] def ofSubrepresentationTopIso (M : Rep.Smooth.{u, v, w} A G) :
    ofSubrepresentation M ⊤ ≅ M where
  hom := ObjectProperty.homMk (Rep.ofHom (⊤ : Subrepresentation M.obj.ρ).subtype)
  inv := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap :=
        { toFun := fun v ↦ ⟨v, Submodule.mem_top⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  hom_inv_id := hom_ext_apply fun x ↦ Subtype.ext (by
    change (⊤ : Subrepresentation M.obj.ρ).subtype x = x.val; rw [Subrepresentation.coe_subtype])
  inv_hom_id := hom_ext_apply fun v ↦ by
    change (⊤ : Subrepresentation M.obj.ρ).subtype ⟨v, Submodule.mem_top⟩ = v
    rw [Subrepresentation.coe_subtype]

/-- Composing `U₁ ⟶ U₂` with `U₂ ⟶ U₂ / U₁` gives `0` in `Rep.Smooth A G`. -/
theorem inclusion_comp_subquotientMk_eq_zero [SeparatelyContinuousMul G]
    (M : Rep.Smooth.{u, v, w} A G)
    {U₁ U₂ : Subrepresentation M.obj.ρ} (h : U₁ ≤ U₂) :
    (ObjectProperty.homMk (Rep.ofHom (Subrepresentation.inclusion h)) :
        ofSubrepresentation M U₁ ⟶ ofSubrepresentation M U₂) ≫
      (ObjectProperty.homMk (Rep.ofHom (Subrepresentation.subquotientMk h)) :
        ofSubrepresentation M U₂ ⟶ ofSubquotient M h) = 0 :=
  hom_ext_apply fun (x : U₁.toSubmodule) ↦ by
    change Subrepresentation.subquotientMk h (Subrepresentation.inclusion h x) = 0
    rw [Subrepresentation.subquotientMk_apply, Submodule.Quotient.mk_eq_zero,
      Subrepresentation.mem_toSubmodule, Subrepresentation.mem_ofLe,
      Subrepresentation.coe_inclusion_apply]
    exact x.property

/-- Short exactness of `0 → U₁ → U₂ → U₂ / U₁ → 0` inside `Rep.Smooth A G`. -/
theorem shortExact_ofSubrepresentation_ofSubquotient [SeparatelyContinuousMul G]
    (M : Rep.Smooth.{u, v, w} A G)
    {U₁ U₂ : Subrepresentation M.obj.ρ} (h : U₁ ≤ U₂) :
    (ShortComplex.mk
      (ObjectProperty.homMk (Rep.ofHom (Subrepresentation.inclusion h)) :
        ofSubrepresentation M U₁ ⟶ ofSubrepresentation M U₂)
      (ObjectProperty.homMk (Rep.ofHom (Subrepresentation.subquotientMk h)) :
        ofSubrepresentation M U₂ ⟶ ofSubquotient M h)
      (inclusion_comp_subquotientMk_eq_zero M h)).ShortExact := by
  apply ShortExact.reflects_shortExact_of_faithful
    (ObjectProperty.ι (fun N : Rep.{w} A G ↦ N.ρ.IsSmooth))
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).mpr ?_)
    ((Rep.mono_iff_injective _).mpr (Subrepresentation.inclusion_injective h))
    ((Rep.epi_iff_surjective _).mpr (Subrepresentation.subquotientMk_surjective h))
  intro (y : U₂.toSubmodule)
  change Subrepresentation.subquotientMk h y = 0 ↔
    ∃ x : U₁.toSubmodule, Subrepresentation.inclusion h x = y
  rw [Subrepresentation.subquotientMk_apply, Submodule.Quotient.mk_eq_zero,
    Subrepresentation.mem_toSubmodule, Subrepresentation.mem_ofLe]
  refine ⟨fun hy ↦ ⟨⟨y.val, hy⟩,
      Subtype.ext (Subrepresentation.coe_inclusion_apply h ⟨y.val, hy⟩)⟩,
    fun ⟨x, hx⟩ ↦ ?_⟩
  have hval : (x : M.obj.V) = y.val := (Subrepresentation.coe_inclusion_apply h x).symm.trans
    (congrArg Subtype.val hx)
  exact hval ▸ x.property

private lemma filtrationStep [SeparatelyContinuousMul G] {M : Rep.Smooth.{u, v, w} A G} {n : ℕ}
    (V : Fin (n + 1) → Subrepresentation M.obj.ρ) (hVmono : Monotone V) (i : Fin n) :
    ∃ (f : ofSubrepresentation M (V i.castSucc) ⟶ ofSubrepresentation M (V i.succ))
      (g : ofSubrepresentation M (V i.succ) ⟶ ofSubquotient M (hVmono (Fin.castSucc_le_succ i)))
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact :=
  ⟨ObjectProperty.homMk (Rep.ofHom (Subrepresentation.inclusion
      (hVmono (Fin.castSucc_le_succ i)))),
    ObjectProperty.homMk (Rep.ofHom (Subrepresentation.subquotientMk
      (hVmono (Fin.castSucc_le_succ i)))),
    inclusion_comp_subquotientMk_eq_zero M (hVmono (Fin.castSucc_le_succ i)),
    shortExact_ofSubrepresentation_ofSubquotient M (hVmono (Fin.castSucc_le_succ i))⟩
end SubrepAndSubquotient
end Rep.Smooth

/-! ### 3. Central-element filtration annihilation on `Abelian.Ext` -/
private lemma eq_zero_of_isUnit_smul {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M]
    {a : R} {x : M} (ha : IsUnit a) (hx : a • x = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := ha
  calc x = ((u⁻¹ : Rˣ) : R) • ((u : R) • x) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [hx, smul_zero]

namespace CategoryTheory.Abelian.Ext
section Ring
variable {A : Type u} [Ring A] {C : Type*} [Category* C] [Abelian C] [Linear A C] [HasExt.{w} C]
/-- **Single-step central annihilation on `Abelian.Ext`**: if `z.app X = a • 𝟙 X` and
`z.app Y = b • 𝟙 Y`, then `(b - a) • α = 0` for all `k : ℕ` and `α : Ext X Y k`. -/
theorem sub_smul_eq_zero_of_catCenter {z : CatCenter C} {X Y : C} {a b : A}
    (hX : z.app X = a • 𝟙 X) (hY : z.app Y = b • 𝟙 Y) (k : ℕ) (α : Ext.{w} X Y k) :
    (b - a) • α = 0 := by
  have hcomm : α.comp (mk₀ (z.app Y)) (add_zero k) = (mk₀ (z.app X)).comp α (zero_add k) := by
    simpa only [id_mapExactFunctor] using mapExactFunctor_comp_mk₀_natTransApp α z.asHom
  rw [hY, hX, ← smul_eq_comp_mk₀, mk₀_smul, smul_comp, mk₀_id_comp] at hcomm
  rw [sub_smul, hcomm, sub_self]

private lemma eq_zero_of_isZero_left {X Y : C} (hX : IsZero X) (k : ℕ) (α : Ext.{w} X Y k) :
    α = 0 := by
  rw [← mk₀_id_comp α, hX.eq_of_src (𝟙 X) 0, mk₀_zero, zero_comp]

private lemma eq_zero_of_isZero_right {X Y : C} (hY : IsZero Y) (k : ℕ) (α : Ext.{w} X Y k) :
    α = 0 := by
  rw [← comp_mk₀_id α, hY.eq_of_src (𝟙 Y) 0, mk₀_zero, comp_zero]

/-- Scalar annihilation of `Abelian.Ext` transfers across isomorphisms in both arguments. -/
theorem smul_eq_zero_of_iso {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') {k : ℕ} {a : A}
    (h : ∀ β : Ext.{w} X' Y' k, a • β = 0) (α : Ext.{w} X Y k) : a • α = 0 := by
  let β : Ext.{w} X' Y' k :=
    ((mk₀ eX.inv).comp α (zero_add k)).comp (mk₀ eY.hom) (add_zero k)
  have hrecover : ((mk₀ eX.hom).comp β (zero_add k)).comp (mk₀ eY.inv) (add_zero k) = α := by
    dsimp only [β]
    rw [← comp_assoc_of_third_deg_zero (mk₀ eX.hom) _ (mk₀ eY.hom) (zero_add k),
      mk₀_comp_mk₀_assoc, eX.hom_inv_id, mk₀_id_comp,
      comp_assoc_of_third_deg_zero α (mk₀ eY.hom) (mk₀ eY.inv) (add_zero k),
      mk₀_comp_mk₀, eY.hom_inv_id, comp_mk₀_id]
  rw [← hrecover, ← smul_comp, ← comp_smul, h β, comp_zero, zero_comp]
end Ring
section CommRing
variable {A : Type u} [CommRing A] {C : Type*} [Category* C] [Abelian C] [Linear A C]
  [HasExt.{w} C]
/-- **Short-exact annihilation (first argument)**: if `S.ShortExact`, `a₁ • Ext S.X₁ Y k = 0`,
and `a₃ • Ext S.X₃ Y k = 0`, then `(a₁ * a₃) • Ext S.X₂ Y k = 0`. -/
theorem mul_smul_eq_zero_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact) (Y : C)
    (k : ℕ) {a₁ a₃ : A} (h₁ : ∀ β : Ext.{w} S.X₁ Y k, a₁ • β = 0)
    (h₃ : ∀ γ : Ext.{w} S.X₃ Y k, a₃ • γ = 0) (α : Ext.{w} S.X₂ Y k) :
    (a₁ * a₃) • α = 0 := by
  have hker : (mk₀ S.f).comp (a₁ • α) (zero_add k) = 0 := by rw [comp_smul, h₁]
  obtain ⟨γ, hγ⟩ := contravariant_sequence_exact₂ hS Y (a₁ • α) hker
  rw [mul_comm, mul_smul, ← hγ, ← comp_smul, h₃ γ, comp_zero]

/-- **Short-exact annihilation (second argument)**: if `S.ShortExact`,
`a₁ • Ext X S.X₁ k = 0`, and `a₃ • Ext X S.X₃ k = 0`, then `(a₁ * a₃) • Ext X S.X₂ k = 0`. -/
theorem mul_smul_eq_zero_of_shortExact_right (X : C) {S : ShortComplex C} (hS : S.ShortExact)
    (k : ℕ) {a₁ a₃ : A} (h₁ : ∀ β : Ext.{w} X S.X₁ k, a₁ • β = 0)
    (h₃ : ∀ γ : Ext.{w} X S.X₃ k, a₃ • γ = 0) (α : Ext.{w} X S.X₂ k) :
    (a₁ * a₃) • α = 0 := by
  have hker : (a₃ • α).comp (mk₀ S.g) (add_zero k) = 0 := by rw [smul_comp, h₃]
  obtain ⟨β, hβ⟩ := covariant_sequence_exact₂ X hS (a₃ • α) hker
  rw [mul_smul, ← hβ, ← smul_comp, h₁ β, zero_comp]

/-- **Finite-filtration annihilation (first argument)**: if `0 = V 0 → … → V n` has quotients
`QV i` with `a i • Ext (QV i) Y k = 0`, then `(∏ i, a i) • Ext (V (Fin.last n)) Y k = 0`. -/
theorem prod_smul_eq_zero_of_filtration_left {n : ℕ} (V : Fin (n + 1) → C) (QV : Fin n → C)
    (hV0 : IsZero (V 0))
    (hV : ∀ i : Fin n, ∃ (f : V i.castSucc ⟶ V i.succ) (g : V i.succ ⟶ QV i)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact)
    (Y : C) (k : ℕ) (a : Fin n → A)
    (ha : ∀ (i : Fin n) (β : Ext.{w} (QV i) Y k), a i • β = 0)
    (α : Ext.{w} (V (Fin.last n)) Y k) : (∏ i : Fin n, a i) • α = 0 := by
  induction n with
  | zero =>
    rw [Finset.prod_eq_one (fun i _ ↦ Fin.elim0 i), one_smul]
    exact eq_zero_of_isZero_left hV0 k α
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    obtain ⟨f, g, w, hS⟩ := hV (Fin.last n)
    exact mul_smul_eq_zero_of_shortExact_left hS Y k
      (ih (fun i ↦ V i.castSucc) (fun i ↦ QV i.castSucc) hV0 (fun i ↦ hV i.castSucc)
        (fun i ↦ a i.castSucc) (fun i ↦ ha i.castSucc)) (ha (Fin.last n)) α

/-- **Finite-filtration annihilation (second argument)**: if `0 = W 0 → … → W m` has quotients
`QW j` with `b j • Ext X (QW j) k = 0`, then `(∏ j, b j) • Ext X (W (Fin.last m)) k = 0`. -/
theorem prod_smul_eq_zero_of_filtration_right (X : C) {m : ℕ} (W : Fin (m + 1) → C)
    (QW : Fin m → C) (hW0 : IsZero (W 0))
    (hW : ∀ j : Fin m, ∃ (f : W j.castSucc ⟶ W j.succ) (g : W j.succ ⟶ QW j)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact)
    (k : ℕ) (b : Fin m → A)
    (hb : ∀ (j : Fin m) (β : Ext.{w} X (QW j) k), b j • β = 0)
    (α : Ext.{w} X (W (Fin.last m)) k) : (∏ j : Fin m, b j) • α = 0 := by
  induction m with
  | zero =>
    rw [Finset.prod_eq_one (fun j _ ↦ Fin.elim0 j), one_smul]
    exact eq_zero_of_isZero_right hW0 k α
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    obtain ⟨f, g, w, hS⟩ := hW (Fin.last m)
    exact mul_smul_eq_zero_of_shortExact_right X hS k
      (ih (fun j ↦ W j.castSucc) (fun j ↦ QW j.castSucc) hW0 (fun j ↦ hW j.castSucc)
        (fun j ↦ b j.castSucc) (fun j ↦ hb j.castSucc)) (hb (Fin.last m)) α
section TwoSidedFiltration
variable {n m : ℕ} (V : Fin (n + 1) → C) (QV : Fin n → C) (hV0 : IsZero (V 0))
  (hV : ∀ i : Fin n, ∃ (f : V i.castSucc ⟶ V i.succ) (g : V i.succ ⟶ QV i)
    (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact)
  (W : Fin (m + 1) → C) (QW : Fin m → C) (hW0 : IsZero (W 0))
  (hW : ∀ j : Fin m, ∃ (f : W j.castSucc ⟶ W j.succ) (g : W j.succ ⟶ QW j)
    (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact)
  (z : Fin n → Fin m → CatCenter C) (lam : Fin n → A) (mu : Fin m → A)
  (hlam : ∀ i j, (z i j).app (QV i) = lam i • 𝟙 (QV i))
  (hmu : ∀ i j, (z i j).app (QW j) = mu j • 𝟙 (QW j))
include QV hV0 hV QW hW0 hW z hlam hmu
/-- **Central-element filtration annihilation on `Abelian.Ext`**: if `0 = V 0 → … → V n` (`QV i`)
and `0 = W 0 → … → W m` (`QW j`) have `z i j : CatCenter C` acting as `lam i` on `QV i` and `mu j`
on `QW j`, then `(∏ i, ∏ j, (mu j - lam i)) • α = 0` for all `α : Ext (V n) (W m) k`. -/
theorem prod_smul_eq_zero_of_filtrations (k : ℕ)
    (α : Ext.{w} (V (Fin.last n)) (W (Fin.last m)) k) :
    (∏ i : Fin n, ∏ j : Fin m, (mu j - lam i)) • α = 0 :=
  prod_smul_eq_zero_of_filtration_left V QV hV0 hV (W (Fin.last m)) k
    (fun i ↦ ∏ j : Fin m, (mu j - lam i))
    (fun i β ↦ prod_smul_eq_zero_of_filtration_right (QV i) W QW hW0 hW k
      (fun j ↦ mu j - lam i)
      (fun j γ ↦ sub_smul_eq_zero_of_catCenter (hlam i j) (hmu i j) k γ) β) α

/-- **Unit-difference vanishing of `Abelian.Ext`**: if every `mu j - lam i` is a unit in `A`, then
every class `α : Ext (V (Fin.last n)) (W (Fin.last m)) k` vanishes. -/
theorem eq_zero_of_filtrations_isUnit (hunit : ∀ i j, IsUnit (mu j - lam i))
    (k : ℕ) (α : Ext.{w} (V (Fin.last n)) (W (Fin.last m)) k) : α = 0 :=
  eq_zero_of_isUnit_smul
    (IsUnit.prod_univ_iff.mpr fun i ↦ IsUnit.prod_univ_iff.mpr fun j ↦ hunit i j)
    (prod_smul_eq_zero_of_filtrations V QV hV0 hV W QW hW0 hW z lam mu hlam hmu k α)

/-- Subsingleton form of `eq_zero_of_filtrations_isUnit`. -/
theorem subsingleton_of_filtrations_isUnit (hunit : ∀ i j, IsUnit (mu j - lam i)) (k : ℕ) :
    Subsingleton (Ext.{w} (V (Fin.last n)) (W (Fin.last m)) k) :=
  ⟨fun α β ↦
    (eq_zero_of_filtrations_isUnit V QV hV0 hV W QW hW0 hW z lam mu hlam hmu hunit k α).trans
      (eq_zero_of_filtrations_isUnit V QV hV0 hV W QW hW0 hW z lam mu hlam hmu hunit k β).symm⟩
end TwoSidedFiltration
end CommRing
end CategoryTheory.Abelian.Ext
namespace Rep.Smooth
section SmoothExtFiltration
variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [HasExt.{w'} (Rep.Smooth.{u, v, w} A G)]
  {M N : Rep.Smooth.{u, v, w} A G} {n m : ℕ}
  (V : Fin (n + 1) → Subrepresentation M.obj.ρ) (hVmono : Monotone V)
  (hV0 : V 0 = ⊥) (hVn : V (Fin.last n) = ⊤)
  (W : Fin (m + 1) → Subrepresentation N.obj.ρ) (hWmono : Monotone W)
  (hW0 : W 0 = ⊥) (hWm : W (Fin.last m) = ⊤)
  (z : Fin n → Fin m → Subgroup.center G) (lam : Fin n → A) (mu : Fin m → A)
  (hlam : ∀ (i : Fin n) (j : Fin m)
    (x : (V i.succ).toSubmodule ⧸
      (Subrepresentation.ofLe (hVmono (Fin.castSucc_le_succ i))).toSubmodule),
    Subrepresentation.subquotient (hVmono (Fin.castSucc_le_succ i)) (z i j).val x = lam i • x)
  (hmu : ∀ (i : Fin n) (j : Fin m)
    (y : (W j.succ).toSubmodule ⧸
      (Subrepresentation.ofLe (hWmono (Fin.castSucc_le_succ j))).toSubmodule),
    Subrepresentation.subquotient (hWmono (Fin.castSucc_le_succ j)) (z i j).val y = mu j • y)
include V hVmono hV0 hVn W hWmono hW0 hWm z hlam hmu
/-- **Central-element filtration annihilation in `Rep.Smooth A G`**: given filtrations
`⊥ = V 0 ≤ … ≤ V n = ⊤` on `M` and `⊥ = W 0 ≤ … ≤ W m = ⊤` on `N` with `z i j : center G` acting
as `lam i` on `V (i+1)/V i` and `mu j` on `W (j+1)/W j`, `(∏ i, ∏ j, (mu j - lam i)) • α = 0`. -/
theorem ext_prod_smul_eq_zero_of_filtrations (k : ℕ) (α : Abelian.Ext.{w'} M N k) :
    (∏ i : Fin n, ∏ j : Fin m, (mu j - lam i)) • α = 0 := by
  let Vobj : Fin (n + 1) → Rep.Smooth.{u, v, w} A G := fun i ↦ ofSubrepresentation M (V i)
  let QV : Fin n → Rep.Smooth.{u, v, w} A G :=
    fun i ↦ ofSubquotient M (hVmono (Fin.castSucc_le_succ i))
  let Wobj : Fin (m + 1) → Rep.Smooth.{u, v, w} A G := fun j ↦ ofSubrepresentation N (W j)
  let QW : Fin m → Rep.Smooth.{u, v, w} A G :=
    fun j ↦ ofSubquotient N (hWmono (Fin.castSucc_le_succ j))
  have hV0' : IsZero (Vobj 0) := by
    dsimp only [Vobj]; rw [hV0]; exact isZero_ofSubrepresentation_bot M
  have hW0' : IsZero (Wobj 0) := by
    dsimp only [Wobj]; rw [hW0]; exact isZero_ofSubrepresentation_bot N
  have eM : M ≅ Vobj (Fin.last n) :=
    (ofSubrepresentationTopIso M).symm.trans (eqToIso (by dsimp only [Vobj]; rw [hVn]))
  have eN : N ≅ Wobj (Fin.last m) :=
    (ofSubrepresentationTopIso N).symm.trans (eqToIso (by dsimp only [Wobj]; rw [hWm]))
  exact Abelian.Ext.smul_eq_zero_of_iso eM eN
    (Abelian.Ext.prod_smul_eq_zero_of_filtrations Vobj QV hV0' (filtrationStep V hVmono)
      Wobj QW hW0' (filtrationStep W hWmono)
      (fun i j ↦ centerToCatCenter.{u, v, w} A G (z i j)) lam mu
      (fun i j ↦ (centerToCatCenter_app_eq_smul_id_iff (z i j) (QV i) (lam i)).mpr (hlam i j))
      (fun i j ↦ (centerToCatCenter_app_eq_smul_id_iff (z i j) (QW j) (mu j)).mpr (hmu i j)) k) α

/-- **Unit-difference vanishing of `Abelian.Ext` in `Rep.Smooth A G`**: if every `mu j - lam i` is
a unit in `A`, then every class `α : Abelian.Ext M N k` vanishes. -/
theorem ext_eq_zero_of_filtrations_isUnit (hunit : ∀ i j, IsUnit (mu j - lam i))
    (k : ℕ) (α : Abelian.Ext.{w'} M N k) : α = 0 :=
  eq_zero_of_isUnit_smul
    (IsUnit.prod_univ_iff.mpr fun i ↦ IsUnit.prod_univ_iff.mpr fun j ↦ hunit i j)
    (ext_prod_smul_eq_zero_of_filtrations V hVmono hV0 hVn W hWmono hW0 hWm z lam mu hlam hmu k α)

/-- Subsingleton form of `ext_eq_zero_of_filtrations_isUnit`. -/
theorem subsingleton_ext_of_filtrations_isUnit (hunit : ∀ i j, IsUnit (mu j - lam i)) (k : ℕ) :
    Subsingleton (Abelian.Ext.{w'} M N k) :=
  ⟨fun α β ↦
    (ext_eq_zero_of_filtrations_isUnit V hVmono hV0 hVn W hWmono hW0 hWm z lam mu hlam hmu
      hunit k α).trans
      (ext_eq_zero_of_filtrations_isUnit V hVmono hV0 hVn W hWmono hW0 hWm z lam mu hlam hmu
        hunit k β).symm⟩
end SmoothExtFiltration
end Rep.Smooth

/-! ### 4. Denominator clearing along filtrations -/
namespace Representation
section RangeAlgebraMapSubrep
variable (A K : Type*) [CommRing A] [CommRing K] [Algebra A K] {G : Type*} [Monoid G]
/-- `LinearMap.range (Algebra.linearMap A K)` viewed as a subrepresentation of
`(Representation.trivial A G K).charTwist η`. -/
@[expose] def rangeAlgebraMapSubrep (η : G →* Aˣ) :
    Subrepresentation ((Representation.trivial A G K).charTwist η) where
  toSubmodule := LinearMap.range (Algebra.linearMap A K)
  apply_mem_toSubmodule g _ hv := by
    rw [Representation.charTwist_apply_apply, Representation.trivial_apply]
    exact Submodule.smul_mem _ (η g : A) hv

@[simp, grind =] theorem toSubmodule_rangeAlgebraMapSubrep (η : G →* Aˣ) :
    (rangeAlgebraMapSubrep A K η).toSubmodule = LinearMap.range (Algebra.linearMap A K) := rfl

@[simp, grind =] theorem mem_rangeAlgebraMapSubrep_iff (η : G →* Aˣ) {y : K} :
    y ∈ rangeAlgebraMapSubrep A K η ↔ y ∈ Set.range (algebraMap A K) := Iff.rfl

/-- The quotient of `(Representation.trivial A G K).charTwist η` by `rangeAlgebraMapSubrep A K η`
coincides with the `η`-twisted trivial representation on
`K ⧸ LinearMap.range (Algebra.linearMap A K)`. -/
theorem quotient_rangeAlgebraMapSubrep (η : G →* Aˣ) :
    (rangeAlgebraMapSubrep A K η).quotient =
      (Representation.trivial A G
        (K ⧸ LinearMap.range (Algebra.linearMap A K))).charTwist η := by
  ext g y
  change Submodule.Quotient.mk (((Representation.trivial A G K).charTwist η) g y) =
    ((Representation.trivial A G (K ⧸ LinearMap.range (Algebra.linearMap A K))).charTwist η)
      g (Submodule.Quotient.mk y)
  rw [Representation.charTwist_apply_apply, Representation.charTwist_apply_apply,
    Representation.trivial_apply, Representation.trivial_apply]
  rfl

/-- When `algebraMap A K` is injective, `rangeAlgebraMapSubrep A K η` is equivalent to
`Representation.ofLinearCharacter η`. -/
noncomputable def rangeAlgebraMapSubrepEquivOfInjective (η : G →* Aˣ)
    (hinj : Function.Injective (algebraMap A K)) :
    (rangeAlgebraMapSubrep A K η).toRepresentation.Equiv (Representation.ofLinearCharacter η) :=
  let e : A ≃ₗ[A] (rangeAlgebraMapSubrep A K η).toSubmodule :=
    LinearEquiv.ofInjective (Algebra.linearMap A K) hinj
  Representation.Equiv.mk e.symm fun g ↦ LinearMap.ext fun y ↦ hinj <| by
    have he : ∀ z : (rangeAlgebraMapSubrep A K η).toSubmodule, algebraMap A K (e.symm z) = z.val :=
      fun z ↦ congrArg Subtype.val (e.apply_symm_apply z)
    change algebraMap A K (e.symm ((rangeAlgebraMapSubrep A K η).toRepresentation g y)) =
      algebraMap A K (Representation.ofLinearCharacter η g (e.symm y))
    rw [he, Representation.ofLinearCharacter_apply, map_mul, ← Algebra.smul_def, he]
    change (Representation.charTwist η (Representation.trivial A G K) g y.val) = (η g : A) • y.val
    rw [Representation.charTwist_apply_apply, Representation.trivial_apply]

@[grind =] theorem algebraMap_rangeAlgebraMapSubrepEquivOfInjective_apply (η : G →* Aˣ)
    (hinj : Function.Injective (algebraMap A K)) (y : (rangeAlgebraMapSubrep A K η).toSubmodule) :
    algebraMap A K (rangeAlgebraMapSubrepEquivOfInjective A K η hinj y) = y.val :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (Algebra.linearMap A K) hinj).apply_symm_apply y)
end RangeAlgebraMapSubrep
namespace IntertwiningMap
section FiltrationDenominatorClearing
variable {A G M N : Type*} [CommRing A] [Monoid G]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {ρV : Representation A G M} {ρW : Representation A G N}
private theorem prod_smul_apply_mem_of_filtration_aux {n : ℕ}
    (V : Fin (n + 1) → Subrepresentation ρV) (hVmono : Monotone V)
    (W' : Subrepresentation ρW) (x : Fin n → A)
    (hx : ∀ (i : Fin n)
      (φ : IntertwiningMap (Subrepresentation.subquotient (hVmono (Fin.castSucc_le_succ i)))
        W'.quotient), x i • φ = 0)
    (J : IntertwiningMap ρV ρW) (hJ0 : ∀ v ∈ V 0, J v ∈ W')
    {v : M} (hv : v ∈ V (Fin.last n)) : ((∏ i : Fin n, x i) • J) v ∈ W' := by
  induction n generalizing v with
  | zero => rw [Finset.prod_eq_one (fun i _ ↦ Fin.elim0 i), one_smul]; exact hJ0 v hv
  | succ n ih =>
    let a : A := ∏ i : Fin n, x i.castSucc
    have ha : ∀ u ∈ V (Fin.last n).castSucc, (a • J) u ∈ W' := fun u hu ↦
      ih (fun i ↦ V i.castSucc) (fun i j hij ↦ hVmono (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun i ↦ x i.castSucc) (fun i ↦ hx i.castSucc) hJ0 hu
    let ψ : IntertwiningMap (V (Fin.last n).succ).toRepresentation W'.quotient :=
      W'.quotientMk.comp ((a • J).comp (V (Fin.last n).succ).subtype)
    have hker : Subrepresentation.ofLe (hVmono (Fin.castSucc_le_succ (Fin.last n))) ≤ ψ.ker := by
      intro u hu
      rw [← Subrepresentation.mem_toSubmodule, IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker,
        IntertwiningMap.toLinearMap_apply]
      change W'.quotientMk ((a • J) ((V (Fin.last n).succ).subtype u)) = 0
      rw [Subrepresentation.coe_subtype, Subrepresentation.coe_quotientMk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ha u.val
        ((Subrepresentation.mem_ofLe (hVmono (Fin.castSucc_le_succ (Fin.last n))) u).mp hu)
    let φ : IntertwiningMap
        (Subrepresentation.subquotient (hVmono (Fin.castSucc_le_succ (Fin.last n))))
        W'.quotient :=
      Subrepresentation.subquotientLiftQ (hVmono (Fin.castSucc_le_succ (Fin.last n))) ψ hker
    have hval : (x (Fin.last n) • φ) (Submodule.Quotient.mk ⟨v, hv⟩) = 0 := by
      rw [hx (Fin.last n) φ]; rfl
    have hq0 : W'.toSubmodule.mkQ ((x (Fin.last n) • (a • J)) v) = 0 := by
      simpa only [φ, ψ, IntertwiningMap.smul_apply, Subrepresentation.subquotientLiftQ_apply_mk,
        IntertwiningMap.comp_apply, Subrepresentation.coe_subtype, Subrepresentation.coe_quotientMk,
        map_smul] using hval
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq0
    rw [Fin.prod_univ_castSucc, mul_comm, mul_smul]
    exact hq0
variable {n : ℕ} (V : Fin (n + 1) → Subrepresentation ρV) (hVmono : Monotone V)
  (hVtop : V (Fin.last n) = ⊤) (W' : Subrepresentation ρW) (x : Fin n → A)
  (hx : ∀ (i : Fin n)
    (φ : IntertwiningMap (Subrepresentation.subquotient (hVmono (Fin.castSucc_le_succ i)))
      W'.quotient), x i • φ = 0)
  (J : IntertwiningMap ρV ρW) (hJ0 : ∀ v ∈ V 0, J v ∈ W')
include V hVmono hVtop hx hJ0
/-- **Filtration denominator clearing for intertwining maps**: if `V 0 ≤ … ≤ V n = ⊤`, `W' ≤ ρW`,
`x i` annihilates `IntertwiningMap (V (i+1)/V i) (ρW/W')`, and `J : ρV → ρW` sends `V 0` into `W'`,
then `(∏ i, x i) • J` maps all of `M` into `W'`. -/
theorem prod_smul_apply_mem_of_filtration (v : M) : ((∏ i : Fin n, x i) • J) v ∈ W' :=
  prod_smul_apply_mem_of_filtration_aux V hVmono W' x hx J hJ0 (hVtop.symm ▸ Submodule.mem_top)

/-- Codomain-restricted intertwining map `ρV → W'.toRepresentation` from
`prod_smul_apply_mem_of_filtration`. -/
@[expose] def prodSmulCodRestrictOfFiltration : IntertwiningMap ρV W'.toRepresentation :=
  ((∏ i : Fin n, x i) • J).codRestrict W'
    (prod_smul_apply_mem_of_filtration V hVmono hVtop W' x hx J hJ0)

theorem prodSmulCodRestrictOfFiltration_def :
    prodSmulCodRestrictOfFiltration V hVmono hVtop W' x hx J hJ0 =
      ((∏ i : Fin n, x i) • J).codRestrict W'
        (prod_smul_apply_mem_of_filtration V hVmono hVtop W' x hx J hJ0) := rfl

@[simp, grind =] theorem coe_prodSmulCodRestrictOfFiltration_apply (v : M) :
    (prodSmulCodRestrictOfFiltration V hVmono hVtop W' x hx J hJ0 v : N) =
      ((∏ i : Fin n, x i) • J) v :=
  IntertwiningMap.codRestrict_apply_coe _ W' _ v
end FiltrationDenominatorClearing
section AlgebraDenominatorClearing
variable {A K G M : Type*} [CommRing A] [CommRing K] [Algebra A K] [Monoid G]
  [AddCommGroup M] [Module A M] {ρV : Representation A G M}
/-- **Denominator clearing into `Set.range (algebraMap A K)` along filtrations**: for any
$A$-algebra `K` (e.g. `FractionRing A`), `η : G →* Aˣ`, and `V 0 ≤ … ≤ V n = ⊤`, if `x i` kills
`IntertwiningMap (V (i+1)/V i) ((K/A) ⊗ η)` and `J : ρV → K ⊗ η` sends `V 0` into `range`, then
`(∏ i, x i) • J` maps all of `M` into `Set.range (algebraMap A K)`. -/
theorem prod_smul_mem_range_algebraMap_of_filtration (η : G →* Aˣ) {n : ℕ}
    (V : Fin (n + 1) → Subrepresentation ρV) (hVmono : Monotone V) (hVtop : V (Fin.last n) = ⊤)
    (x : Fin n → A)
    (hx : ∀ (i : Fin n)
      (φ : IntertwiningMap (Subrepresentation.subquotient (hVmono (Fin.castSucc_le_succ i)))
        ((Representation.trivial A G
          (K ⧸ LinearMap.range (Algebra.linearMap A K))).charTwist η)), x i • φ = 0)
    (J : IntertwiningMap ρV ((Representation.trivial A G K).charTwist η))
    (hJ0 : ∀ v ∈ V 0, J v ∈ Set.range (algebraMap A K)) (v : M) :
    ((∏ i : Fin n, x i) • J) v ∈ Set.range (algebraMap A K) :=
  prod_smul_apply_mem_of_filtration V hVmono hVtop (rangeAlgebraMapSubrep A K η) x
    (by rw [quotient_rangeAlgebraMapSubrep A K η]; exact hx) J hJ0 v
end AlgebraDenominatorClearing
section FractionRingFactor
variable {A G M : Type*} [CommRing A] [Monoid G] [AddCommGroup M] [Module A M]
  {ρV : Representation A G M} (η : G →* Aˣ) {n : ℕ}
  (V : Fin (n + 1) → Subrepresentation ρV)
  (hVmono : Monotone V) (hVtop : V (Fin.last n) = ⊤) (x : Fin n → A)
  (hx : ∀ (i : Fin n)
    (φ : IntertwiningMap (Subrepresentation.subquotient (hVmono (Fin.castSucc_le_succ i)))
      ((Representation.trivial A G
        (FractionRing A ⧸ LinearMap.range (Algebra.linearMap A (FractionRing A)))).charTwist η)),
    x i • φ = 0)
  (J : IntertwiningMap ρV ((Representation.trivial A G (FractionRing A)).charTwist η))
  (hJ0 : ∀ v ∈ V 0, J v ∈ Set.range (algebraMap A (FractionRing A)))
include V hVmono hVtop x hx J hJ0
/-- Over any commutative ring `A` with total fraction ring `FractionRing A`, `(∏ i, x i) • J`
factors canonically as an intertwining map `ρV → Representation.ofLinearCharacter η`. -/
noncomputable def prodSmulToLinearCharacterOfFiltration :
    IntertwiningMap ρV (Representation.ofLinearCharacter η) :=
  (rangeAlgebraMapSubrepEquivOfInjective A (FractionRing A) η
    (IsFractionRing.injective A (FractionRing A))).toIntertwiningMap.comp <|
    prodSmulCodRestrictOfFiltration V hVmono hVtop (rangeAlgebraMapSubrep A (FractionRing A) η) x
      (by rw [quotient_rangeAlgebraMapSubrep]; exact hx) J hJ0

@[simp, grind =] theorem algebraMap_prodSmulToLinearCharacterOfFiltration_apply (v : M) :
    algebraMap A (FractionRing A)
        (prodSmulToLinearCharacterOfFiltration η V hVmono hVtop x hx J hJ0 v) =
      ((∏ i : Fin n, x i) • J) v := by
  rw [prodSmulToLinearCharacterOfFiltration, IntertwiningMap.comp_apply]
  exact (algebraMap_rangeAlgebraMapSubrepEquivOfInjective_apply A (FractionRing A) η
    (IsFractionRing.injective A (FractionRing A)) _).trans
    (coe_prodSmulCodRestrictOfFiltration_apply V hVmono hVtop
      (rangeAlgebraMapSubrep A (FractionRing A) η) x
      (by rw [quotient_rangeAlgebraMapSubrep]; exact hx) J hJ0 v)
end FractionRingFactor
end IntertwiningMap
end Representation

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses on `Multiplicative (ZMod 2)` -/
section ZMod2Witnesses
private abbrev ZMod2Group := Multiplicative (ZMod 2)

private def zmod2Gen : ZMod2Group := Multiplicative.ofAdd (1 : ZMod 2)

private lemma zmod2_cases (g : ZMod2Group) : g = 1 ∨ g = zmod2Gen := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact (h (Multiplicative.toAdd g)).imp
    (fun h0 ↦ Multiplicative.toAdd.injective h0)
    (fun h1 ↦ Multiplicative.toAdd.injective h1)

private def zmod2SignCharRat : ZMod2Group →* ℚˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [zmod2Gen, h11, h10]

private def zmod2SwapRepInt : Representation ℤ ZMod2Group (ℤ × ℤ) where
  toFun g :=
    if Multiplicative.toAdd g = 0 then LinearMap.id
    else (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · simp [Module.End.mul_eq_comp]
    · simp [zmod2Gen, h10, Module.End.mul_eq_comp]
    · simp [zmod2Gen, h10, Module.End.mul_eq_comp]
    · refine LinearMap.ext fun p ↦ ?_; simp [zmod2Gen, h11, h10, Module.End.mul_eq_comp]

private lemma zmod2SwapRepInt_gen (p : ℤ × ℤ) : zmod2SwapRepInt zmod2Gen p = (p.2, p.1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change (if (1 : ZMod 2) = 0 then LinearMap.id
    else (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap) p = (p.2, p.1)
  simp [h10]; rfl
namespace Rep.Smooth
/-- **standard Lean axioms `[Nontrivial]` central-character $\mathrm{Ext}^\bullet$-separation
witness on
`Rep.Smooth ℚ (Multiplicative (ZMod 2))`**: the central generator acts as `1` on `triv` and `-1`
on `sign`, giving `Subsingleton (Abelian.Ext triv sign k)` for all `k`, while `𝟙 triv ≠ 0`. -/
theorem exists_central_ext_separation_zmod2
    [HasExt.{w'} (Rep.Smooth.{0, 0, 0} ℚ (Multiplicative (ZMod 2)))] :
    ∃ (triv sign : Rep.Smooth.{0, 0, 0} ℚ (Multiplicative (ZMod 2)))
      (z : Subgroup.center (Multiplicative (ZMod 2))),
      Nontrivial triv.obj.V ∧ Nontrivial sign.obj.V ∧
      (centerToCatCenter.{0, 0, 0} ℚ (Multiplicative (ZMod 2)) z).app triv =
        (1 : ℚ) • 𝟙 triv ∧
      (centerToCatCenter.{0, 0, 0} ℚ (Multiplicative (ZMod 2)) z).app sign =
        (-1 : ℚ) • 𝟙 sign ∧
      (∀ k : ℕ, Subsingleton (Abelian.Ext.{w'} triv sign k)) ∧
      (𝟙 triv ≠ (0 : triv ⟶ triv)) := by
  let triv : Rep.Smooth.{0, 0, 0} ℚ ZMod2Group :=
    ⟨Rep.of (Representation.trivial ℚ ZMod2Group ℚ), inferInstance⟩
  let sign : Rep.Smooth.{0, 0, 0} ℚ ZMod2Group :=
    ⟨Rep.of (Representation.ofLinearCharacter zmod2SignCharRat), inferInstance⟩
  let z : Subgroup.center ZMod2Group :=
    ⟨zmod2Gen, Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _⟩
  have htriv_z : (centerToCatCenter.{0, 0, 0} ℚ ZMod2Group z).app triv =
      (1 : ℚ) • 𝟙 triv := by
    rw [centerToCatCenter_app_eq_smul_id_iff]; intro v; simp [triv]
  have hsign_z : (centerToCatCenter.{0, 0, 0} ℚ ZMod2Group z).app sign =
      (-1 : ℚ) • 𝟙 sign := by
    rw [centerToCatCenter_app_eq_smul_id_iff]; intro v
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [sign, z, Representation.ofLinearCharacter_apply, zmod2SignCharRat, zmod2Gen, h10]
  have hsub : ∀ k : ℕ, Subsingleton (Abelian.Ext.{w'} triv sign k) := fun k ↦
    ⟨fun α β ↦
      have hz : ∀ γ : Abelian.Ext.{w'} triv sign k, γ = 0 := fun γ ↦
        eq_zero_of_isUnit_smul (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℚ) - 1 ≠ 0))
          (Abelian.Ext.sub_smul_eq_zero_of_catCenter htriv_z hsign_z k γ)
      (hz α).trans (hz β).symm⟩
  exact ⟨triv, sign, z, inferInstance, inferInstance, htriv_z, hsign_z, hsub,
    fun h ↦ one_ne_zero (congrArg (fun f : triv ⟶ triv ↦ f.hom.hom (1 : ℚ)) h)⟩
end Rep.Smooth
namespace Representation
/-- **standard Lean axioms `[Nontrivial]` filtration denominator-clearing witness on
`Multiplicative (ZMod 2)`
over `ℤ` and `ℚ`**: on `ℤ × ℤ` with swap action and diagonal `V 0`, `J(a, b) = (a + b) / 2` maps
`V 0` into `ℤ`, has `J(1, 0) = 1 / 2 ∉ ℤ`, and `(2 : ℤ) • J` lands in `ℤ ⊆ ℚ` via
`IntertwiningMap.prod_smul_mem_range_algebraMap_of_filtration`. -/
theorem exists_filtration_denominator_clearing_zmod2 :
    ∃ (ρV : Representation ℤ (Multiplicative (ZMod 2)) (ℤ × ℤ))
      (V : Fin 2 → Subrepresentation ρV)
      (J : IntertwiningMap ρV
        ((Representation.trivial ℤ (Multiplicative (ZMod 2)) ℚ).charTwist 1)),
      Monotone V ∧ V (Fin.last 1) = ⊤ ∧
      (∀ v ∈ V 0, J v ∈ Set.range (algebraMap ℤ ℚ)) ∧
      (∃ v₀ : ℤ × ℤ, J v₀ ∉ Set.range (algebraMap ℤ ℚ)) ∧
      (∀ v : ℤ × ℤ, ((2 : ℤ) • J) v ∈ Set.range (algebraMap ℤ ℚ)) := by
  let diag : Subrepresentation zmod2SwapRepInt :=
    { toSubmodule :=
        { carrier := {p : ℤ × ℤ | p.1 = p.2}
          add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
          zero_mem' := rfl
          smul_mem' := fun c p hp ↦ by change c * p.1 = c * p.2; rw [hp] }
      apply_mem_toSubmodule := fun g p hp ↦ by
        rcases zmod2_cases g with rfl | rfl
        · exact hp
        · change (zmod2SwapRepInt zmod2Gen p).1 = (zmod2SwapRepInt zmod2Gen p).2
          rw [zmod2SwapRepInt_gen]; exact hp.symm }
  let V : Fin 2 → Subrepresentation zmod2SwapRepInt := ![diag, ⊤]
  have hVmono : Monotone V := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact le_top | exact absurd hij (by decide)
  let J : IntertwiningMap zmod2SwapRepInt
      ((Representation.trivial ℤ ZMod2Group ℚ).charTwist 1) :=
    { toLinearMap :=
        { toFun := fun p ↦ ((p.1 + p.2 : ℤ) : ℚ) / 2
          map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
          map_smul' := fun c p ↦ by
            change ((c * p.1 + c * p.2 : ℤ) : ℚ) / 2 =
              (c : ℚ) * (((p.1 + p.2 : ℤ) : ℚ) / 2)
            push_cast; ring }
      isIntertwining' := fun g ↦ LinearMap.ext fun p ↦ by
        rcases zmod2_cases g with rfl | rfl
        · simp [zmod2SwapRepInt]
        · change (((zmod2SwapRepInt zmod2Gen p).1 +
              (zmod2SwapRepInt zmod2Gen p).2 : ℤ) : ℚ) / 2 =
            ((Representation.trivial ℤ ZMod2Group ℚ).charTwist 1 zmod2Gen)
              (((p.1 + p.2 : ℤ) : ℚ) / 2)
          rw [zmod2SwapRepInt_gen, charTwist_apply_apply, MonoidHom.one_apply, Units.val_one,
            one_smul, trivial_apply]
          change (((p.2 + p.1 : ℤ) : ℚ) / 2) = (((p.1 + p.2 : ℤ) : ℚ) / 2)
          push_cast; ring }
  have hJ0 : ∀ v ∈ V 0, J v ∈ Set.range (algebraMap ℤ ℚ) := fun p hp ↦
    ⟨p.1, by have hpeq : p.1 = p.2 := hp; change (p.1 : ℚ) = ((p.1 + p.2 : ℤ) : ℚ) / 2
             rw [hpeq]; push_cast; ring⟩
  have hnot : J (1, 0) ∉ Set.range (algebraMap ℤ ℚ) := by
    rintro ⟨k, hk⟩
    have hq : (k : ℚ) = 1 / 2 := by simpa [J] using hk
    have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * k : ℤ) : ℚ) = 1)
    omega
  have hx : ∀ (i : Fin 1)
      (φ : IntertwiningMap (Subrepresentation.subquotient (hVmono (Fin.castSucc_le_succ i)))
        ((Representation.trivial ℤ ZMod2Group
          (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))).charTwist 1)),
      ((fun _ : Fin 1 ↦ (2 : ℤ)) i) • φ = 0 := fun i φ ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine IntertwiningMap.ext (LinearMap.ext fun q ↦ ?_)
    induction q using Submodule.Quotient.induction_on with
    | H u =>
      have hmk : Submodule.Quotient.mk
          (p := (Subrepresentation.ofLe (hVmono (Fin.castSucc_le_succ (0 : Fin 1)))).toSubmodule)
          (u + (V (0 : Fin 1).succ).toRepresentation zmod2Gen u) = 0 := by
        refine (Submodule.Quotient.mk_eq_zero _).mpr ((Subrepresentation.mem_ofLe _ _).mpr ?_)
        change (u.val + zmod2SwapRepInt zmod2Gen u.val).1 =
            (u.val + zmod2SwapRepInt zmod2Gen u.val).2
        rw [zmod2SwapRepInt_gen]; simp only [Prod.fst_add, Prod.snd_add]; ring
      have hfix : φ (Submodule.Quotient.mk ((V (0 : Fin 1).succ).toRepresentation zmod2Gen u)) =
          φ (Submodule.Quotient.mk u) := by
        simpa only [Subrepresentation.subquotient_apply_mk, charTwist_apply_apply,
          MonoidHom.one_apply, Units.val_one, one_smul, trivial_apply, LinearMap.id_apply]
          using IntertwiningMap.isIntertwining _ _ φ zmod2Gen (Submodule.Quotient.mk u)
      change (2 : ℤ) • φ (Submodule.Quotient.mk u) = 0
      rw [two_zsmul]; nth_rw 2 [← hfix]; rw [← map_add, ← Submodule.Quotient.mk_add, hmk, map_zero]
  have hclear := IntertwiningMap.prod_smul_mem_range_algebraMap_of_filtration (A := ℤ) (K := ℚ)
    (1 : ZMod2Group →* ℤˣ) V hVmono rfl (fun _ : Fin 1 ↦ (2 : ℤ)) hx J hJ0
  refine ⟨zmod2SwapRepInt, V, J, hVmono, rfl, hJ0, ⟨(1, 0), hnot⟩, fun v ↦ ?_⟩
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] using hclear v
end Representation
end ZMod2Witnesses
