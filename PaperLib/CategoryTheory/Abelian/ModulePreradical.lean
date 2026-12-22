module

public import PaperLib.CategoryTheory.Abelian.Preradical

/-!
# Preradicals on Module Categories, Complete Lattice Structure, and Colon Products

This module develops preradicals on the category `ModuleCat.{v} R` of left `R`-modules over an
arbitrary associative unital ring `R` (not assumed commutative). We bridge Stenström's abelian
preradicals `CategoryTheory.Abelian.Preradical (ModuleCat.{v} R)` with concrete functorial submodule
assignments via `ModuleCat.preradicalSubmodule` and `ModuleCat.ofSubmoduleFamily`, introduce the
bundled carrier `ModuleCat.ModulePreradical.{v, u} R`, establish its order isomorphism with
`Subobject (𝟭 (ModuleCat.{v} R))` and its objectwise `CompleteLattice` structure, construct the
composition product `ModulePreradical.comp` (`*`) and colon coproduct `ModulePreradical.colon`
together with the natural quotient linear equivalence
`((σ.colon τ) X ⧸ (σ X).comap ((σ.colon τ) X).subtype) ≃ₗ[R] τ (ModuleCat.of R (X ⧸ σ X))` and
subobject compatibility with `Abelian.Preradical.colon`, and furnish `ModulePreradical` API for
`ModuleCat.torsionPreradical A r` and `ModuleCat.imagePreradical A r` over any commutative ring `A`
(Stenström, *Rings of Quotients*, Ch. VI; Bican--Kepka--Němec, *Rings, Modules, and Preradicals*,
Ch. I).

## Main declarations
- `ModuleCat.preradicalSubmodule`, `ModuleCat.ofSubmoduleFamily`,
  `ModuleCat.preradicalSubmodule_ofSubmoduleFamily`.
- `ModuleCat.ModulePreradical`, `ModuleCat.ModulePreradical.toAbelianPreradical`,
  `CategoryTheory.Abelian.Preradical.toModulePreradical`,
  `ModuleCat.ModulePreradical.orderIsoSubobjectId`.
- `ModuleCat.ModulePreradical.instCompleteLattice`, `ModuleCat.ModulePreradical.comp`,
  `ModuleCat.ModulePreradical.colon`, `ModuleCat.ModulePreradical.colonQuotientEquiv`,
  `ModuleCat.ModulePreradical.colon_toAbelianPreradical_subobject`.
- `ModuleCat.mem_toModulePreradical_torsionPreradical_iff`,
  `ModuleCat.toModulePreradical_torsionPreradical_mul_self`,
  `ModuleCat.toModulePreradical_torsionPreradical_colon`,
  `ModuleCat.toModulePreradical_torsionPreradical_zero`,
  `ModuleCat.toModulePreradical_imagePreradical_eq_top_of_divisionRing_ne_zero`,
  `ModuleCat.bot_lt_toModulePreradical_torsionPreradical_lt_colon`.

## References

* Sebastian Pardo G., Gabriel A. Silva, *A category theory approach using preradicals to model
  information flows in networks*, arXiv:2012.02886 (2020) (source licensed under CC BY 4.0).
-/
@[expose] public section

universe v u

namespace ModuleCat
open CategoryTheory Limits

section SubmoduleFamilyBridge
variable {R : Type u} [Ring R]

/-- Concrete `R`-submodule `(ModuleCat.subobjectModule X) (Φ.subobject X)` of `X : ModuleCat.{v} R`
cut out by an abelian preradical `Φ : Abelian.Preradical (ModuleCat.{v} R)`. -/
noncomputable def preradicalSubmodule
    (Φ : Abelian.Preradical (ModuleCat.{v} R)) (X : ModuleCat.{v} R) : Submodule R X :=
  (ModuleCat.subobjectModule X) (Φ.subobject X)

/-- Definitional formula for `ModuleCat.preradicalSubmodule`. -/
lemma preradicalSubmodule_def
    (Φ : Abelian.Preradical (ModuleCat.{v} R)) (X : ModuleCat.{v} R) :
    preradicalSubmodule Φ X = (ModuleCat.subobjectModule X) (Φ.subobject X) := rfl

/-- `ModuleCat.preradicalSubmodule Φ X` equals `LinearMap.range (Φ.ι.app X).hom`. -/
theorem preradicalSubmodule_eq_range
    (Φ : Abelian.Preradical (ModuleCat.{v} R)) (X : ModuleCat.{v} R) :
    preradicalSubmodule Φ X = LinearMap.range (Φ.ι.app X).hom := by
  change LinearMap.range (Subobject.mk (Φ.ι.app X)).arrow.hom = LinearMap.range (Φ.ι.app X).hom
  have h := ModuleCat.hom_ext_iff.mp (Subobject.underlyingIso_arrow (Φ.ι.app X))
  have hinv : (Subobject.underlyingIso (Φ.ι.app X)).inv =
      ofHom (Subobject.underlyingIso (Φ.ι.app X)).symm.toLinearEquiv.toLinearMap := by
    ext x; rfl
  rw [← h, hinv, hom_comp, hom_ofHom, LinearEquiv.range_comp]

/-- Membership characterization of `ModuleCat.preradicalSubmodule Φ X`. -/
@[simp, grind =] theorem mem_preradicalSubmodule_iff
    {Φ : Abelian.Preradical (ModuleCat.{v} R)} {X : ModuleCat.{v} R} {x : X} :
    x ∈ preradicalSubmodule Φ X ↔ ∃ y : Φ.r.obj X, (Φ.ι.app X).hom y = x := by
  rw [preradicalSubmodule_eq_range, LinearMap.mem_range]

/-- Every element `(Φ.ι.app X).hom y` belongs to `preradicalSubmodule Φ X`. -/
theorem preradicalSubmodule_apply_mem
    (Φ : Abelian.Preradical (ModuleCat.{v} R)) (X : ModuleCat.{v} R) (y : Φ.r.obj X) :
    (Φ.ι.app X).hom y ∈ preradicalSubmodule Φ X :=
  mem_preradicalSubmodule_iff.mpr ⟨y, rfl⟩

/-- Functoriality of `preradicalSubmodule Φ` as a submodule inclusion under `Submodule.map`. -/
theorem preradicalSubmodule_map_le
    (Φ : Abelian.Preradical (ModuleCat.{v} R)) ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) :
    (preradicalSubmodule Φ X).map f.hom ≤ preradicalSubmodule Φ Y := by
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_preradicalSubmodule_iff.mp hx with ⟨y, rfl⟩
  refine mem_preradicalSubmodule_iff.mpr ⟨(Φ.r.map f).hom y, ?_⟩
  have hnat := ModuleCat.hom_ext_iff.mp (Φ.ι.naturality f)
  exact LinearMap.congr_fun hnat y

/-- Applying `(ModuleCat.subobjectModule X).symm` to `preradicalSubmodule Φ X` recovers
`Φ.subobject X`. -/
@[simp, grind =] theorem subobjectModule_symm_preradicalSubmodule
    (Φ : Abelian.Preradical (ModuleCat.{v} R)) (X : ModuleCat.{v} R) :
    (ModuleCat.subobjectModule X).symm (preradicalSubmodule Φ X) = Φ.subobject X :=
  (ModuleCat.subobjectModule X).symm_apply_apply (Φ.subobject X)

/-- Build an abelian preradical on `ModuleCat.{v} R` over an arbitrary ring `R` from a functorial
family of submodules `S : ∀ X : ModuleCat.{v} R, Submodule R X`. -/
def ofSubmoduleFamily (S : ∀ X : ModuleCat.{v} R, Submodule R X)
    (hS : ∀ ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) ⦃x : X⦄, x ∈ S X → f.hom x ∈ S Y) :
    Abelian.Preradical (ModuleCat.{v} R) :=
  let F : ModuleCat.{v} R ⥤ ModuleCat.{v} R :=
    { obj X := ModuleCat.of R ↥(S X)
      map f := ModuleCat.ofHom <|
        (f.hom.comp (S _).subtype).codRestrict (S _) fun x ↦ hS f x.property
      map_id _ := by ext x; rfl
      map_comp _ _ := by ext x; rfl }
  let ι : F ⟶ 𝟭 (ModuleCat.{v} R) :=
    { app X := ModuleCat.ofHom (S X).subtype
      naturality _ _ _ := by ext x; rfl }
  have : Mono ι := @NatTrans.mono_of_mono_app _ _ _ _ _ _ ι
    (fun X ↦ ModuleCat.mono_as_hom'_subtype (S X))
  MonoOver.mk ι

/-- Definitional characterization of `ModuleCat.ofSubmoduleFamily` at `X`. -/
lemma ofSubmoduleFamily_def (S : ∀ X : ModuleCat.{v} R, Submodule R X)
    (hS : ∀ ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) ⦃x : X⦄, x ∈ S X → f.hom x ∈ S Y)
    (X : ModuleCat.{v} R) :
    (ofSubmoduleFamily S hS).r.obj X = ModuleCat.of R ↥(S X) ∧
      (ofSubmoduleFamily S hS).ι.app X = ModuleCat.ofHom (S X).subtype := ⟨rfl, rfl⟩

@[simp, grind =] theorem ofSubmoduleFamily_r_obj (S : ∀ X : ModuleCat.{v} R, Submodule R X)
    (hS : ∀ ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) ⦃x : X⦄, x ∈ S X → f.hom x ∈ S Y)
    (X : ModuleCat.{v} R) :
    (ofSubmoduleFamily S hS).r.obj X = ModuleCat.of R ↥(S X) := rfl

@[simp, grind =] theorem ofSubmoduleFamily_ι_app (S : ∀ X : ModuleCat.{v} R, Submodule R X)
    (hS : ∀ ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) ⦃x : X⦄, x ∈ S X → f.hom x ∈ S Y)
    (X : ModuleCat.{v} R) :
    (ofSubmoduleFamily S hS).ι.app X = ModuleCat.ofHom (S X).subtype := rfl

@[simp, grind =] theorem ofSubmoduleFamily_subobject (S : ∀ X : ModuleCat.{v} R, Submodule R X)
    (hS : ∀ ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) ⦃x : X⦄, x ∈ S X → f.hom x ∈ S Y)
    (X : ModuleCat.{v} R) :
    (ofSubmoduleFamily S hS).subobject X = (ModuleCat.subobjectModule X).symm (S X) := rfl

/-- Extracting the submodule of `ofSubmoduleFamily S hS` at `X` recovers `S X`. -/
@[simp, grind =] theorem preradicalSubmodule_ofSubmoduleFamily
    (S : ∀ X : ModuleCat.{v} R, Submodule R X)
    (hS : ∀ ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) ⦃x : X⦄, x ∈ S X → f.hom x ∈ S Y)
    (X : ModuleCat.{v} R) :
    preradicalSubmodule (ofSubmoduleFamily S hS) X = S X :=
  (ModuleCat.subobjectModule X).apply_symm_apply (S X)

end SubmoduleFamilyBridge

/-- A **module preradical** on `ModuleCat.{v} R` over a ring `R` assigns to every `R`-module `X` an
`R`-submodule `σ X ≤ X` preserved by all `R`-linear morphisms `f : X ⟶ Y`. -/
structure ModulePreradical (R : Type u) [Ring R] where
  /-- Objectwise `R`-submodule assigned to each `X : ModuleCat.{v} R`. -/
  toFun : ∀ X : ModuleCat.{v} R, Submodule R X
  /-- Functoriality: every `R`-linear morphism sends `toFun X` into `toFun Y`. -/
  map_mem' : ∀ ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) ⦃x : X⦄, x ∈ toFun X → f.hom x ∈ toFun Y

end ModuleCat

namespace CategoryTheory.Abelian.Preradical

/-- Associated concrete `ModuleCat.ModulePreradical` of an abelian preradical on
`ModuleCat.{v} R`. -/
noncomputable def toModulePreradical {R : Type u} [Ring R]
    (Φ : CategoryTheory.Abelian.Preradical (ModuleCat.{v} R)) :
    ModuleCat.ModulePreradical.{v, u} R where
  toFun := ModuleCat.preradicalSubmodule Φ
  map_mem' ⦃_ _⦄ f ⦃_⦄ hx := ModuleCat.preradicalSubmodule_map_le Φ f (Submodule.mem_map_of_mem hx)

end CategoryTheory.Abelian.Preradical

namespace ModuleCat
open CategoryTheory Limits

namespace ModulePreradical
section Basic
variable {R : Type u} [Ring R]

/-- Dependent function coercion so `σ X : Submodule R X` for `σ : ModulePreradical.{v, u} R`. -/
instance instDFunLike :
    DFunLike (ModulePreradical.{v, u} R) (ModuleCat.{v} R) (fun X ↦ Submodule R X) where
  coe := ModulePreradical.toFun
  coe_injective σ τ h := by cases σ; cases τ; congr

@[simp, grind =] lemma toFun_eq_coe (σ : ModulePreradical.{v, u} R) : σ.toFun = ⇑σ := rfl

@[simp, grind =] lemma coe_mk (toFun : ∀ X : ModuleCat.{v} R, Submodule R X)
    (map_mem' : ∀ ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) ⦃x : X⦄, x ∈ toFun X → f.hom x ∈ toFun Y)
    (X : ModuleCat.{v} R) :
    (⟨toFun, map_mem'⟩ : ModulePreradical.{v, u} R) X = toFun X := rfl

/-- Two module preradicals are equal iff they agree on every `X : ModuleCat.{v} R`. -/
@[ext] theorem ext {σ τ : ModulePreradical.{v, u} R}
    (h : ∀ X : ModuleCat.{v} R, σ X = τ X) : σ = τ :=
  DFunLike.ext σ τ h

/-- Every morphism `f : X ⟶ Y` in `ModuleCat.{v} R` sends elements of `σ X` into `σ Y`. -/
theorem map_mem (σ : ModulePreradical.{v, u} R) ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y)
    ⦃x : X⦄ (hx : x ∈ σ X) : f.hom x ∈ σ Y :=
  σ.map_mem' f hx

/-- Functoriality of `σ : ModulePreradical.{v, u} R` in `Submodule.map` form:
`(σ X).map f.hom ≤ σ Y`. -/
theorem map_le (σ : ModulePreradical.{v, u} R) ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) :
    (σ X).map f.hom ≤ σ Y := by
  rintro _ ⟨x, hx, rfl⟩
  exact σ.map_mem f hx

/-- Functoriality of `σ : ModulePreradical.{v, u} R` in `Submodule.comap` form:
`σ X ≤ (σ Y).comap f.hom`. -/
theorem le_comap (σ : ModulePreradical.{v, u} R) ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y) :
    σ X ≤ (σ Y).comap f.hom :=
  Submodule.map_le_iff_le_comap.mp (σ.map_le f)

/-- Every `R`-linear map `g : M →ₗ[R] N` sends `σ (ModuleCat.of R M)` into
`σ (ModuleCat.of R N)`. -/
theorem linearMap_mem (σ : ModulePreradical.{v, u} R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) ⦃x : M⦄ (hx : x ∈ σ (ModuleCat.of R M)) :
    g x ∈ σ (ModuleCat.of R N) :=
  σ.map_mem (ModuleCat.ofHom g) hx

/-- `Submodule.map` functoriality along an arbitrary `R`-linear map `g : M →ₗ[R] N`. -/
theorem map_linearMap_le (σ : ModulePreradical.{v, u} R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) :
    (σ (ModuleCat.of R M)).map g ≤ σ (ModuleCat.of R N) :=
  σ.map_le (ModuleCat.ofHom g)

/-- Isomorphisms in `ModuleCat.{v} R` transport `σ X` onto `σ Y`. -/
theorem mapIso_eq (σ : ModulePreradical.{v, u} R) {X Y : ModuleCat.{v} R} (e : X ≅ Y) :
    (σ X).map e.hom.hom = σ Y := by
  refine le_antisymm (σ.map_le e.hom) fun y hy ↦ ?_
  refine ⟨e.inv.hom y, σ.map_mem e.inv hy, ?_⟩
  change (e.inv ≫ e.hom).hom y = y
  rw [e.inv_hom_id]
  rfl

/-- `R`-linear equivalences transport `σ (ModuleCat.of R M)` onto `σ (ModuleCat.of R N)`. -/
theorem linearEquiv_map_eq (σ : ModulePreradical.{v, u} R)
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    (σ (ModuleCat.of R M)).map e.toLinearMap = σ (ModuleCat.of R N) :=
  σ.mapIso_eq e.toModuleIso

/-! ### Complete Lattice Structure -/

/-- Objectwise partial order `σ ≤ τ ↔ ∀ X, σ X ≤ τ X` on `ModulePreradical.{v, u} R`. -/
instance instPartialOrder : PartialOrder (ModulePreradical.{v, u} R) where
  le σ τ := ∀ X : ModuleCat.{v} R, σ X ≤ τ X
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ X := (h₁ X).trans (h₂ X)
  le_antisymm _ _ h₁ h₂ := ext fun X ↦ le_antisymm (h₁ X) (h₂ X)

/-- Definitional characterization of `σ ≤ τ` on `ModulePreradical.{v, u} R`. -/
@[grind =] theorem le_def {σ τ : ModulePreradical.{v, u} R} :
    σ ≤ τ ↔ ∀ X : ModuleCat.{v} R, σ X ≤ τ X := Iff.rfl

/-- Set-indexed infimum `sInf S` of module preradicals, given objectwise by `⨅ σ ∈ S, σ X`. -/
instance instInfSet : InfSet (ModulePreradical.{v, u} R) where
  sInf S := ⟨fun X ↦ ⨅ σ ∈ S, σ X, fun ⦃_ _⦄ f ⦃_⦄ hx ↦ by
    simp only [Submodule.mem_iInf] at hx ⊢
    exact fun σ hσ ↦ σ.map_mem f (hx σ hσ)⟩

/-- Set-indexed supremum `sSup S` of module preradicals, given objectwise by `⨆ σ ∈ S, σ X`. -/
instance instSupSet : SupSet (ModulePreradical.{v, u} R) where
  sSup S := ⟨fun X ↦ ⨆ σ ∈ S, σ X, fun ⦃X Y⦄ f ⦃x⦄ hx ↦ by
    have hmap : (⨆ σ ∈ S, σ X).map f.hom ≤ ⨆ σ ∈ S, σ Y := by
      rw [Submodule.map_iSup]
      refine iSup_le fun σ ↦ ?_
      rw [Submodule.map_iSup]
      exact iSup_le fun hσ ↦ (σ.map_le f).trans (le_biSup (fun τ : ModulePreradical R ↦ τ Y) hσ)
    exact hmap (Submodule.mem_map_of_mem hx)⟩

/-- Complete lattice structure on `ModulePreradical.{v, u} R` with objectwise operations in
`Submodule R X`. -/
instance instCompleteLattice : CompleteLattice (ModulePreradical.{v, u} R) where
  top := ⟨fun _ ↦ ⊤, fun ⦃_ _⦄ _ ⦃_⦄ _ ↦ trivial⟩
  bot := ⟨fun _ ↦ ⊥, fun ⦃_ _⦄ f ⦃_⦄ hx ↦ by
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]⟩
  inf σ τ := ⟨fun X ↦ σ X ⊓ τ X, fun ⦃_ _⦄ f ⦃_⦄ hx ↦ ⟨σ.map_mem f hx.1, τ.map_mem f hx.2⟩⟩
  sup σ τ := ⟨fun X ↦ σ X ⊔ τ X, fun ⦃_ _⦄ f ⦃_⦄ hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (σ.map_mem f hy) (τ.map_mem f hz)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ X := le_inf (h₁ X) (h₂ X)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ X := sup_le (h₁ X) (h₂ X)
  le_top _ _ := le_top
  bot_le _ _ := bot_le
  isLUB_sSup _ :=
    ⟨fun _ hσ X ↦ le_biSup (fun τ : ModulePreradical R ↦ τ X) hσ,
      fun _ h X ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ h hσ X⟩
  isGLB_sInf _ :=
    ⟨fun _ hσ X ↦ biInf_le (fun τ : ModulePreradical R ↦ τ X) hσ,
      fun _ h X ↦ le_iInf fun σ ↦ le_iInf fun hσ ↦ h hσ X⟩

@[simp, grind =] theorem bot_apply (X : ModuleCat.{v} R) :
    (⊥ : ModulePreradical.{v, u} R) X = ⊥ := rfl

@[simp, grind =] theorem top_apply (X : ModuleCat.{v} R) :
    (⊤ : ModulePreradical.{v, u} R) X = ⊤ := rfl

@[simp, grind =] theorem inf_apply (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    (σ ⊓ τ) X = σ X ⊓ τ X := rfl

@[simp, grind =] theorem sup_apply (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    (σ ⊔ τ) X = σ X ⊔ τ X := rfl

@[simp, grind =] theorem sInf_apply (S : Set (ModulePreradical.{v, u} R)) (X : ModuleCat.{v} R) :
    (sInf S) X = ⨅ σ ∈ S, σ X := rfl

@[simp, grind =] theorem sSup_apply (S : Set (ModulePreradical.{v, u} R)) (X : ModuleCat.{v} R) :
    (sSup S) X = ⨆ σ ∈ S, σ X := rfl

/-- Default inhabitant `⊥` of `ModulePreradical.{v, u} R`. -/
instance instInhabited : Inhabited (ModulePreradical.{v, u} R) := ⟨⊥⟩

@[simp, grind =] theorem iInf_apply {ι : Sort*} (τ : ι → ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    (⨅ i, τ i) X = ⨅ i, τ i X :=
  iInf_range

@[simp, grind =] theorem iSup_apply {ι : Sort*} (τ : ι → ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    (⨆ i, τ i) X = ⨆ i, τ i X :=
  iSup_range

/-! ### Correspondence with Abelian Preradicals and `Subobject (𝟭 (ModuleCat.{v} R))` -/

/-- Associated Stenström abelian preradical on `ModuleCat.{v} R` of a `ModulePreradical`. -/
def toAbelianPreradical (σ : ModulePreradical.{v, u} R) :
    Abelian.Preradical (ModuleCat.{v} R) :=
  ModuleCat.ofSubmoduleFamily σ σ.map_mem

/-- Definitional formula for `ModulePreradical.toAbelianPreradical`. -/
lemma toAbelianPreradical_def (σ : ModulePreradical.{v, u} R) :
    σ.toAbelianPreradical = ModuleCat.ofSubmoduleFamily σ σ.map_mem := rfl

@[simp, grind =] theorem toAbelianPreradical_r_obj (σ : ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    σ.toAbelianPreradical.r.obj X = ModuleCat.of R ↥(σ X) := rfl

@[simp, grind =] theorem toAbelianPreradical_ι_app (σ : ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    σ.toAbelianPreradical.ι.app X = ModuleCat.ofHom (σ X).subtype := rfl

@[simp, grind =] theorem toAbelianPreradical_subobject (σ : ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    σ.toAbelianPreradical.subobject X = (ModuleCat.subobjectModule X).symm (σ X) := rfl

@[simp, grind =] theorem preradicalSubmodule_toAbelianPreradical (σ : ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    ModuleCat.preradicalSubmodule σ.toAbelianPreradical X = σ X :=
  ModuleCat.preradicalSubmodule_ofSubmoduleFamily σ σ.map_mem X

@[simp, grind =] theorem toModulePreradical_toAbelianPreradical (σ : ModulePreradical.{v, u} R) :
    σ.toAbelianPreradical.toModulePreradical = σ :=
  ext fun X ↦ σ.preradicalSubmodule_toAbelianPreradical X

end Basic
end ModulePreradical
end ModuleCat

namespace CategoryTheory.Abelian.Preradical
variable {R : Type u} [Ring R]

/-- Definitional formula for `Abelian.Preradical.toModulePreradical`. -/
lemma toModulePreradical_def (Φ : Preradical (ModuleCat.{v} R)) :
    Φ.toModulePreradical =
      ⟨ModuleCat.preradicalSubmodule Φ,
        fun _ _ f _ hx ↦
          ModuleCat.preradicalSubmodule_map_le Φ f (Submodule.mem_map_of_mem hx)⟩ := rfl

@[simp, grind =] theorem toModulePreradical_apply (Φ : Preradical (ModuleCat.{v} R))
    (X : ModuleCat.{v} R) :
    Φ.toModulePreradical X = ModuleCat.preradicalSubmodule Φ X := rfl

/-- Canonical isomorphism `Φ ≅ Φ.toModulePreradical.toAbelianPreradical` in
`Abelian.Preradical (ModuleCat.{v} R)`. -/
noncomputable def toModulePreradicalIso (Φ : Preradical (ModuleCat.{v} R)) :
    Φ ≅ Φ.toModulePreradical.toAbelianPreradical :=
  let isoObj (X : ModuleCat.{v} R) :
      Φ.r.obj X ≅ Φ.toModulePreradical.toAbelianPreradical.r.obj X :=
    ((LinearEquiv.ofInjective (Φ.ι.app X).hom
      ((ModuleCat.mono_iff_injective (Φ.ι.app X)).mp inferInstance)).trans
      (LinearEquiv.ofEq _ _ (ModuleCat.preradicalSubmodule_eq_range Φ X).symm)).toModuleIso
  have hcomp (X : ModuleCat.{v} R) :
      (isoObj X).hom ≫ Φ.toModulePreradical.toAbelianPreradical.ι.app X = Φ.ι.app X := by
    ext x; rfl
  MonoOver.isoMk
    (NatIso.ofComponents isoObj
      (CopointedEndofunctor.naturality_of_counit_comp
        (F₁ := Φ.toCopointedEndofunctor)
        (F₂ := Φ.toModulePreradical.toAbelianPreradical.toCopointedEndofunctor)
        (fun X ↦ (isoObj X).hom) hcomp))
    (NatTrans.ext (funext hcomp))

/-- Round-trip subobject identity for `Φ.toModulePreradical.toAbelianPreradical`. -/
@[grind =] theorem toAbelianPreradical_toModulePreradical_subobject
    (Φ : Preradical (ModuleCat.{v} R)) (X : ModuleCat.{v} R) :
    Φ.toModulePreradical.toAbelianPreradical.subobject X = Φ.subobject X :=
  ModuleCat.subobjectModule_symm_preradicalSubmodule Φ X

end CategoryTheory.Abelian.Preradical

namespace ModuleCat
open CategoryTheory Limits

namespace ModulePreradical
section OperationsAndColon
variable {R : Type u} [Ring R]

/-- Order isomorphism `ModulePreradical.{v, u} R ≃o Subobject (𝟭 (ModuleCat.{v} R))` identifying
module preradicals with subobjects of the identity endofunctor on `ModuleCat.{v} R`. -/
noncomputable def orderIsoSubobjectId :
    ModulePreradical.{v, u} R ≃o Subobject (𝟭 (ModuleCat.{v} R)) where
  toFun σ := Subobject.mk σ.toAbelianPreradical.ι
  invFun P := Abelian.Preradical.toModulePreradical (Subobject.representative.obj P)
  left_inv σ := by
    refine ext fun X ↦ ?_
    let Ψ := σ.toAbelianPreradical
    let Φ : Abelian.Preradical (ModuleCat.{v} R) := Subobject.representative.obj (Subobject.mk Ψ.ι)
    let e : Φ ≅ Ψ := Subobject.representativeIso Ψ
    have : IsIso e.hom.hom.left := inferInstance
    have : IsIso (e.hom.hom.left.app X) := inferInstance
    have hsub : Abelian.Preradical.subobject Φ X = Ψ.subobject X :=
      Subobject.mk_eq_mk_of_comm _ _ (asIso (e.hom.hom.left.app X))
        (congrArg (fun η ↦ η.app X) (MonoOver.w e.hom))
    change (ModuleCat.subobjectModule X) (Abelian.Preradical.subobject Φ X) = σ X
    rw [hsub]
    exact σ.preradicalSubmodule_toAbelianPreradical X
  right_inv P := by
    let Φ : Abelian.Preradical (ModuleCat.{v} R) := Subobject.representative.obj P
    let e := (Abelian.Preradical.toModulePreradicalIso Φ).symm
    have : IsIso e.hom.hom.left := inferInstance
    have hmk : Subobject.mk (Abelian.Preradical.toModulePreradical Φ).toAbelianPreradical.ι =
        Subobject.mk Φ.ι :=
      Subobject.mk_eq_mk_of_comm _ _ (asIso e.hom.hom.left) (MonoOver.w e.hom)
    exact hmk.trans (Subobject.mk_arrow P)
  map_rel_iff' {σ τ} := by
    refine ⟨fun h X ↦ ?_, fun h ↦ ?_⟩
    · let η := Subobject.ofMkLEMk σ.toAbelianPreradical.ι τ.toAbelianPreradical.ι h
      have hcomm : η.app X ≫ ModuleCat.ofHom (τ X).subtype = ModuleCat.ofHom (σ X).subtype :=
        congrArg (fun α ↦ α.app X) (Subobject.ofMkLEMk_comp h)
      intro x hx
      have hx' : ((η.app X ≫ ModuleCat.ofHom (τ X).subtype).hom ⟨x, hx⟩) = x := by
        rw [hcomm]; rfl
      rw [← hx']
      exact ((η.app X).hom ⟨x, hx⟩).property
    · refine Subobject.mk_le_mk_of_comm
        { app X := ModuleCat.ofHom (Submodule.inclusion (h X))
          naturality _ _ _ := by ext x; rfl } ?_
      ext X x
      rfl

@[simp, grind =] theorem orderIsoSubobjectId_apply (σ : ModulePreradical.{v, u} R) :
    orderIsoSubobjectId σ = Subobject.mk σ.toAbelianPreradical.ι := rfl

@[simp, grind =] theorem orderIsoSubobjectId_symm_apply (P : Subobject (𝟭 (ModuleCat.{v} R))) :
    orderIsoSubobjectId.symm P =
      Abelian.Preradical.toModulePreradical (Subobject.representative.obj P) := rfl

/-! ### Product (`comp`, `*`) of Module Preradicals -/

/-- Product (composition) `σ.comp τ` of module preradicals, sending `X` to `σ (τ X)` mapped into
`X` along `(τ X).subtype`. -/
def comp (σ τ : ModulePreradical.{v, u} R) : ModulePreradical.{v, u} R where
  toFun X := (σ (ModuleCat.of R ↥(τ X))).map (τ X).subtype
  map_mem' ⦃X Y⦄ f ⦃_⦄ hx := by
    rcases hx with ⟨y, hy, rfl⟩
    let fτ : ModuleCat.of R ↥(τ X) ⟶ ModuleCat.of R ↥(τ Y) :=
      ModuleCat.ofHom ((f.hom.comp (τ X).subtype).codRestrict (τ Y) fun z ↦ τ.map_mem f z.property)
    exact ⟨fτ.hom y, σ.map_mem fτ hy, rfl⟩

/-- Multiplication `σ * τ` on `ModulePreradical.{v, u} R` is `ModulePreradical.comp σ τ`. -/
instance instMul : Mul (ModulePreradical.{v, u} R) := ⟨comp⟩

/-- Definitional formula for `ModulePreradical.comp`. -/
lemma comp_def (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    (σ.comp τ) X = (σ (ModuleCat.of R ↥(τ X))).map (τ X).subtype := rfl

/-- Definitional equality `σ * τ = σ.comp τ`. -/
lemma mul_def (σ τ : ModulePreradical.{v, u} R) : σ * τ = σ.comp τ := rfl

@[simp, grind =] theorem comp_apply (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    (σ.comp τ) X = (σ (ModuleCat.of R ↥(τ X))).map (τ X).subtype := rfl

@[simp, grind =] theorem mul_apply (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    (σ * τ) X = (σ (ModuleCat.of R ↥(τ X))).map (τ X).subtype := rfl

/-- Membership characterization for `(σ.comp τ) X`. -/
@[grind =] theorem mem_comp_iff {σ τ : ModulePreradical.{v, u} R} {X : ModuleCat.{v} R} {x : X} :
    x ∈ (σ.comp τ) X ↔ ∃ hx : x ∈ τ X, (⟨x, hx⟩ : ↥(τ X)) ∈ σ (ModuleCat.of R ↥(τ X)) := by
  refine ⟨?_, fun ⟨hx, hσ⟩ ↦ ⟨⟨x, hx⟩, hσ, rfl⟩⟩
  rintro ⟨⟨y, hyτ⟩, hyσ, rfl⟩
  exact ⟨hyτ, hyσ⟩

/-- Membership characterization for `(σ * τ) X`. -/
@[grind =] theorem mem_mul_iff {σ τ : ModulePreradical.{v, u} R} {X : ModuleCat.{v} R} {x : X} :
    x ∈ (σ * τ) X ↔ ∃ hx : x ∈ τ X, (⟨x, hx⟩ : ↥(τ X)) ∈ σ (ModuleCat.of R ↥(τ X)) :=
  mem_comp_iff

/-- Monotonicity of `ModulePreradical.comp` in both arguments. -/
theorem comp_mono {σ₁ σ₂ τ₁ τ₂ : ModulePreradical.{v, u} R} (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) :
    σ₁.comp τ₁ ≤ σ₂.comp τ₂ := fun X _ hx ↦ by
  rcases mem_comp_iff.mp hx with ⟨hx₁, hσ₁⟩
  let incl : ModuleCat.of R ↥(τ₁ X) ⟶ ModuleCat.of R ↥(τ₂ X) :=
    ModuleCat.ofHom (Submodule.inclusion (hτ X))
  exact mem_comp_iff.mpr ⟨hτ X hx₁, hσ (ModuleCat.of R ↥(τ₂ X)) (σ₁.map_mem incl hσ₁)⟩

/-- Monotonicity of `*` on `ModulePreradical.{v, u} R` in both arguments. -/
theorem mul_mono {σ₁ σ₂ τ₁ τ₂ : ModulePreradical.{v, u} R} (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) :
    σ₁ * τ₁ ≤ σ₂ * τ₂ :=
  comp_mono hσ hτ

/-- The product `σ.comp τ` is bounded above by `σ`. -/
theorem comp_le_left (σ τ : ModulePreradical.{v, u} R) : σ.comp τ ≤ σ :=
  fun X ↦ σ.map_le (ModuleCat.ofHom (τ X).subtype)

/-- The product `σ.comp τ` is bounded above by `τ`. -/
theorem comp_le_right (σ τ : ModulePreradical.{v, u} R) : σ.comp τ ≤ τ :=
  fun X ↦ Submodule.map_subtype_le (τ X) _

/-- The product `σ.comp τ` is bounded above by the binary meet `σ ⊓ τ`. -/
theorem comp_le_inf (σ τ : ModulePreradical.{v, u} R) : σ.comp τ ≤ σ ⊓ τ :=
  le_inf (comp_le_left σ τ) (comp_le_right σ τ)

@[simp, grind =] theorem bot_comp (τ : ModulePreradical.{v, u} R) :
    (⊥ : ModulePreradical.{v, u} R).comp τ = ⊥ := by
  ext X; simp

@[simp, grind =] theorem comp_bot (σ : ModulePreradical.{v, u} R) :
    σ.comp ⊥ = ⊥ :=
  le_bot_iff.mp (comp_le_right σ ⊥)

@[simp, grind =] theorem top_comp (τ : ModulePreradical.{v, u} R) :
    (⊤ : ModulePreradical.{v, u} R).comp τ = τ := by
  ext X; simp

@[simp, grind =] theorem comp_top (σ : ModulePreradical.{v, u} R) :
    σ.comp ⊤ = σ :=
  ext fun _ ↦ σ.linearEquiv_map_eq (LinearEquiv.ofTop ⊤ rfl)

/-! ### Coproduct / Colon (`colon`) of Module Preradicals -/

/-- Coproduct / colon `σ.colon τ` of module preradicals, sending `X` to the preimage
`(τ (ModuleCat.of R (X ⧸ σ X))).comap (σ X).mkQ`. -/
def colon (σ τ : ModulePreradical.{v, u} R) : ModulePreradical.{v, u} R where
  toFun X := (τ (ModuleCat.of R (X ⧸ σ X))).comap (σ X).mkQ
  map_mem' ⦃X Y⦄ f ⦃x⦄ hx := by
    let q : ModuleCat.of R (X ⧸ σ X) ⟶ ModuleCat.of R (Y ⧸ σ Y) :=
      ModuleCat.ofHom (Submodule.mapQ (σ X) (σ Y) f.hom (σ.le_comap f))
    change (σ Y).mkQ (f.hom x) ∈ τ (ModuleCat.of R (Y ⧸ σ Y))
    have hq : q.hom ((σ X).mkQ x) = (σ Y).mkQ (f.hom x) := rfl
    rw [← hq]
    exact τ.map_mem q hx

/-- Definitional formula for `ModulePreradical.colon`. -/
lemma colon_def (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    (σ.colon τ) X = (τ (ModuleCat.of R (X ⧸ σ X))).comap (σ X).mkQ := rfl

@[simp, grind =] theorem colon_apply (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    (σ.colon τ) X = (τ (ModuleCat.of R (X ⧸ σ X))).comap (σ X).mkQ := rfl

/-- Membership characterization for `(σ.colon τ) X`. -/
@[grind =] theorem mem_colon_iff {σ τ : ModulePreradical.{v, u} R} {X : ModuleCat.{v} R} {x : X} :
    x ∈ (σ.colon τ) X ↔ (σ X).mkQ x ∈ τ (ModuleCat.of R (X ⧸ σ X)) := Iff.rfl

/-- Every preradical `σ` is bounded above by `σ.colon τ`. -/
theorem le_colon_left (σ τ : ModulePreradical.{v, u} R) : σ ≤ σ.colon τ := fun X x hx ↦ by
  change (σ X).mkQ x ∈ τ (ModuleCat.of R (X ⧸ σ X))
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (σ X)).mpr hx]
  exact zero_mem _

/-- Every preradical `τ` is bounded above by `σ.colon τ`. -/
theorem le_colon_right (σ τ : ModulePreradical.{v, u} R) : τ ≤ σ.colon τ := fun X _ hx ↦
  τ.map_mem (ModuleCat.ofHom (σ X).mkQ) hx

/-- The binary join `σ ⊔ τ` is bounded above by `σ.colon τ`. -/
theorem sup_le_colon (σ τ : ModulePreradical.{v, u} R) : σ ⊔ τ ≤ σ.colon τ :=
  sup_le (le_colon_left σ τ) (le_colon_right σ τ)

/-- Monotonicity of `ModulePreradical.colon` in both arguments. -/
theorem colon_mono {σ₁ σ₂ τ₁ τ₂ : ModulePreradical.{v, u} R} (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) :
    σ₁.colon τ₁ ≤ σ₂.colon τ₂ := fun X x hx ↦ by
  let q : ModuleCat.of R (X ⧸ σ₁ X) ⟶ ModuleCat.of R (X ⧸ σ₂ X) :=
    ModuleCat.ofHom (Submodule.factor (hσ X))
  change (σ₂ X).mkQ x ∈ τ₂ (ModuleCat.of R (X ⧸ σ₂ X))
  have hq : q.hom ((σ₁ X).mkQ x) = (σ₂ X).mkQ x := rfl
  rw [← hq]
  exact hτ (ModuleCat.of R (X ⧸ σ₂ X)) (τ₁.map_mem q hx)

@[simp, grind =] theorem colon_bot (σ : ModulePreradical.{v, u} R) : σ.colon ⊥ = σ := by
  ext X
  simp [Submodule.ker_mkQ]

@[simp, grind =] theorem colon_top (σ : ModulePreradical.{v, u} R) : σ.colon ⊤ = ⊤ := by
  ext X
  simp

@[simp, grind =] theorem top_colon (τ : ModulePreradical.{v, u} R) :
    (⊤ : ModulePreradical.{v, u} R).colon τ = ⊤ :=
  top_le_iff.mp (le_colon_left ⊤ τ)

@[simp, grind =] theorem bot_colon (τ : ModulePreradical.{v, u} R) :
    (⊥ : ModulePreradical.{v, u} R).colon τ = τ := by
  ext X x
  let e : (X ⧸ (⊥ : Submodule R X)) ≃ₗ[R] X := Submodule.quotEquivOfEqBot ⊥ rfl
  have he : (τ (ModuleCat.of R (X ⧸ (⊥ : Submodule R X)))).map e.toLinearMap = τ X :=
    τ.linearEquiv_map_eq e
  rw [← he]
  refine ⟨fun hx ↦ ⟨(⊥ : Submodule R X).mkQ x, hx, rfl⟩, ?_⟩
  rintro ⟨q, hq, rfl⟩
  have hmk : (⊥ : Submodule R X).mkQ (e q) = q := by
    induction q using Submodule.Quotient.induction_on with | _ _ => rfl
  change (⊥ : Submodule R X).mkQ (e q) ∈ τ (ModuleCat.of R (X ⧸ (⊥ : Submodule R X)))
  rwa [hmk]

/-- Natural `R`-linear equivalence
`((σ.colon τ) X ⧸ (σ X).comap ((σ.colon τ) X).subtype) ≃ₗ[R] τ (ModuleCat.of R (X ⧸ σ X))`
induced by restricting the quotient projection `(σ X).mkQ` to `(σ.colon τ) X`. -/
noncomputable def colonQuotientEquiv (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    ((σ.colon τ) X ⧸ (σ X).comap ((σ.colon τ) X).subtype) ≃ₗ[R]
      τ (ModuleCat.of R (X ⧸ σ X)) :=
  let C := (σ.colon τ) X
  let T := τ (ModuleCat.of R (X ⧸ σ X))
  let p : ↥C →ₗ[R] ↥T := (((σ X).mkQ.comp C.subtype)).codRestrict T fun x ↦ x.property
  have hker : (σ X).comap C.subtype = LinearMap.ker p := by
    ext x
    change x.val ∈ σ X ↔ p x = 0
    rw [Subtype.ext_iff]
    exact (Submodule.Quotient.mk_eq_zero (σ X)).symm
  have hsurj : Function.Surjective p := fun y ↦ by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (σ X) y.val
    have hxC : x ∈ C := by
      change (σ X).mkQ x ∈ T
      rw [hx]
      exact y.property
    exact ⟨⟨x, hxC⟩, Subtype.ext hx⟩
  Submodule.quotEquivOfEq _ _ hker ≪≫ₗ LinearMap.quotKerEquivOfSurjective p hsurj

/-- Evaluation of `colonQuotientEquiv` on a quotient class `Submodule.Quotient.mk x`. -/
@[grind =] theorem colonQuotientEquiv_mk (σ τ : ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) (x : (σ.colon τ) X) :
    colonQuotientEquiv σ τ X (Submodule.Quotient.mk x) = ⟨(σ X).mkQ x.val, x.property⟩ := rfl

/-- Naturality of `colonQuotientEquiv` with respect to any morphism `f : X ⟶ Y` in
`ModuleCat.{v} R`. -/
theorem colonQuotientEquiv_naturality (σ τ : ModulePreradical.{v, u} R)
    ⦃X Y : ModuleCat.{v} R⦄ (f : X ⟶ Y)
    (q : (σ.colon τ) X ⧸ (σ X).comap ((σ.colon τ) X).subtype) :
    let fColon : ↥((σ.colon τ) X) →ₗ[R] ↥((σ.colon τ) Y) :=
      (f.hom.comp ((σ.colon τ) X).subtype).codRestrict ((σ.colon τ) Y) fun x ↦
        (σ.colon τ).map_mem f x.property
    let hcomap : (σ X).comap ((σ.colon τ) X).subtype ≤
        ((σ Y).comap ((σ.colon τ) Y).subtype).comap fColon := fun _ hx ↦ σ.map_mem f hx
    let fQuot : ModuleCat.of R (X ⧸ σ X) ⟶ ModuleCat.of R (Y ⧸ σ Y) :=
      ModuleCat.ofHom (Submodule.mapQ (σ X) (σ Y) f.hom (σ.le_comap f))
    let fTau : ↥(τ (ModuleCat.of R (X ⧸ σ X))) →ₗ[R] ↥(τ (ModuleCat.of R (Y ⧸ σ Y))) :=
      (fQuot.hom.comp (τ (ModuleCat.of R (X ⧸ σ X))).subtype).codRestrict
        (τ (ModuleCat.of R (Y ⧸ σ Y))) fun z ↦ τ.map_mem fQuot z.property
    colonQuotientEquiv σ τ Y (Submodule.mapQ _ _ fColon hcomap q) =
      fTau (colonQuotientEquiv σ τ X q) := by
  induction q using Submodule.Quotient.induction_on with | _ _ => rfl

/-- Canonical isomorphism `σ.toAbelianPreradical.quotient.obj X ≅ ModuleCat.of R (X ⧸ σ X)`
sending the categorical cokernel projection `π.app X` to `(σ X).mkQ`. -/
private noncomputable def toAbelianPreradicalQuotientIso (σ : ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    σ.toAbelianPreradical.quotient.obj X ≅ ModuleCat.of R (X ⧸ σ X) :=
  let Φ := σ.toAbelianPreradical
  have hexact : Function.Exact (Φ.ι.app X).hom (ModuleCat.ofHom (σ X).mkQ).hom :=
    LinearMap.exact_iff.mpr (by
      change LinearMap.ker (σ X).mkQ = LinearMap.range (σ X).subtype
      rw [Submodule.ker_mkQ, Submodule.range_subtype])
  let hcok := ModuleCat.isColimitCokernelCofork (Φ.ι.app X) (ModuleCat.ofHom (σ X).mkQ)
    hexact (Submodule.mkQ_surjective (σ X))
  (Φ.isColimitCokernelCoforkObj X).coconePointUniqueUpToIso hcok

private theorem toAbelianPreradicalQuotientIso_π_hom (σ : ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    σ.toAbelianPreradical.π.app X ≫ (toAbelianPreradicalQuotientIso σ X).hom =
      ModuleCat.ofHom (σ X).mkQ :=
  (σ.toAbelianPreradical.isColimitCokernelCoforkObj X).comp_coconePointUniqueUpToIso_hom _
    WalkingParallelPair.one

/-- Extracting `preradicalSubmodule` from Stenström's categorical pullback colon
`σ.toAbelianPreradical.colon τ.toAbelianPreradical` recovers `(σ.colon τ) X`. -/
theorem preradicalSubmodule_colon (σ τ : ModulePreradical.{v, u} R) (X : ModuleCat.{v} R) :
    ModuleCat.preradicalSubmodule
      (σ.toAbelianPreradical.colon τ.toAbelianPreradical) X = (σ.colon τ) X := by
  let Φ := σ.toAbelianPreradical
  let Ψ := τ.toAbelianPreradical
  let eQ := toAbelianPreradicalQuotientIso σ X
  have heQ : Φ.π.app X ≫ eQ.hom = ModuleCat.ofHom (σ X).mkQ :=
    toAbelianPreradicalQuotientIso_π_hom σ X
  ext x
  rw [ModuleCat.mem_preradicalSubmodule_iff, mem_colon_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    have hmk : (σ X).mkQ (((Φ.colon Ψ).ι.app X).hom w) =
        eQ.hom.hom (((Φ.colon Ψ).ι.app X ≫ Φ.π.app X).hom w) := by
      change (ModuleCat.ofHom (σ X).mkQ).hom (((Φ.colon Ψ).ι.app X).hom w) = _
      rw [← heQ]
      rfl
    rw [hmk, Abelian.Preradical.colon_ι_app_π_app]
    exact τ.map_mem eQ.hom (((Φ.colonπ Ψ).app X).hom w).property
  · have hπx : (Φ.π.app X).hom x ∈ τ (Φ.quotient.obj X) := by
      have hinv : ModuleCat.ofHom (σ X).mkQ ≫ eQ.inv = Φ.π.app X :=
        (Iso.comp_inv_eq eQ).mpr heQ.symm
      have hx' : (ModuleCat.ofHom (σ X).mkQ ≫ eQ.inv).hom x ∈ τ (Φ.quotient.obj X) :=
        τ.map_mem eQ.inv hx
      rwa [hinv] at hx'
    let S := Submodule.span R ({x} : Set X)
    let u : ModuleCat.of R ↥S ⟶ X := ModuleCat.ofHom S.subtype
    have hu : ∀ z : ↥S, (Φ.π.app X).hom z.val ∈ τ (Φ.quotient.obj X) := fun z ↦ by
      rcases Submodule.mem_span_singleton.mp z.property with ⟨r, hr⟩
      rw [← hr, map_smul]
      exact (τ (Φ.quotient.obj X)).smul_mem r hπx
    let v : ModuleCat.of R ↥S ⟶ Ψ.r.obj (Φ.quotient.obj X) :=
      ModuleCat.ofHom (((Φ.π.app X).hom.comp S.subtype).codRestrict (τ (Φ.quotient.obj X)) hu)
    have hcomm : u ≫ Φ.π.app X = v ≫ Ψ.ι.app (Φ.quotient.obj X) := by ext z; rfl
    let pb := Abelian.Preradical.isPullback_colon_obj Φ Ψ X
    let l := pb.lift u v hcomm
    refine ⟨l.hom ⟨x, Submodule.mem_span_singleton_self x⟩, ?_⟩
    have hl : (l ≫ (Φ.colon Ψ).ι.app X).hom ⟨x, Submodule.mem_span_singleton_self x⟩ = x := by
      rw [pb.lift_fst]
      rfl
    exact hl

@[simp, grind =] theorem toModulePreradical_colon (σ τ : ModulePreradical.{v, u} R) :
    Abelian.Preradical.toModulePreradical
      (σ.toAbelianPreradical.colon τ.toAbelianPreradical) = σ.colon τ :=
  ext fun X ↦ preradicalSubmodule_colon σ τ X

/-- Objectwise subobject agreement between `ModulePreradical.colon` and Stenström's categorical
pullback colon `Abelian.Preradical.colon`. -/
theorem colon_toAbelianPreradical_subobject (σ τ : ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    (σ.colon τ).toAbelianPreradical.subobject X =
      (σ.toAbelianPreradical.colon τ.toAbelianPreradical).subobject X := by
  apply (ModuleCat.subobjectModule X).injective
  change ModuleCat.preradicalSubmodule (σ.colon τ).toAbelianPreradical X =
    ModuleCat.preradicalSubmodule (σ.toAbelianPreradical.colon τ.toAbelianPreradical) X
  rw [preradicalSubmodule_toAbelianPreradical, preradicalSubmodule_colon]

/-- `σ.toAbelianPreradical` is idempotent iff `σ * σ = σ`. -/
theorem isIdempotent_toAbelianPreradical_iff (σ : ModulePreradical.{v, u} R) :
    σ.toAbelianPreradical.IsIdempotent ↔ σ * σ = σ := by
  rw [Abelian.Preradical.isIdempotent_iff_subobject_r_eq_top, ModulePreradical.ext_iff]
  refine forall_congr' fun X ↦ ?_
  let Y := ModuleCat.of R ↥(σ X)
  have hsub : Subobject.mk (σ.toAbelianPreradical.ι.app Y) = (⊤ : Subobject Y) ↔ σ Y = ⊤ := by
    rw [← (ModuleCat.subobjectModule Y).eq_iff_eq]
    change ModuleCat.preradicalSubmodule σ.toAbelianPreradical Y =
      (ModuleCat.subobjectModule Y) ⊤ ↔ σ Y = ⊤
    rw [preradicalSubmodule_toAbelianPreradical, map_top]
  rw [toAbelianPreradical_r_obj, hsub, mul_apply]
  refine ⟨fun h ↦ by rw [h, Submodule.map_top, Submodule.range_subtype], fun h ↦ ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hx' : x ∈ (σ Y).map (σ X).subtype := by rwa [h]
  rcases hx' with ⟨y, hy, hyx⟩
  have hyeq : y = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [← hyeq]

/-- `σ.toAbelianPreradical` is a radical iff `σ.colon σ = σ`. -/
theorem isRadical_toAbelianPreradical_iff (σ : ModulePreradical.{v, u} R) :
    Abelian.Preradical.isRadical (ModuleCat.{v} R) σ.toAbelianPreradical ↔ σ.colon σ = σ := by
  rw [Abelian.Preradical.isRadical_iff_forall_isZero, ModulePreradical.ext_iff]
  refine forall_congr' fun X ↦ ?_
  let eQ := toAbelianPreradicalQuotientIso σ X
  have hev : IsZero (σ.toAbelianPreradical.r.obj (σ.toAbelianPreradical.quotient.obj X)) ↔
      IsZero (ModuleCat.of R ↥(σ (ModuleCat.of R (X ⧸ σ X)))) :=
    (σ.toAbelianPreradical.r.mapIso eQ).isZero_iff
  rw [hev, colon_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hbot : σ (ModuleCat.of R (X ⧸ σ X)) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      have hid := (Limits.IsZero.iff_id_eq_zero _).mp h
      have hz : (𝟙 (ModuleCat.of R ↥(σ (ModuleCat.of R (X ⧸ σ X))))).hom ⟨y, hy⟩ = 0 := by
        rw [hid]; rfl
      exact (Submodule.mem_bot R).mpr (congrArg Subtype.val hz)
    rw [hbot, Submodule.comap_bot, Submodule.ker_mkQ]
  · have hbot : σ (ModuleCat.of R (X ⧸ σ X)) = ⊥ := by
      apply Submodule.comap_injective_of_surjective (Submodule.mkQ_surjective (σ X))
      rw [h, Submodule.comap_bot, Submodule.ker_mkQ]
    have : Subsingleton ↥(σ (ModuleCat.of R (X ⧸ σ X))) := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha : a.val = 0 := (Submodule.mem_bot R).mp (hbot ▸ a.property)
      have hb : b.val = 0 := (Submodule.mem_bot R).mp (hbot ▸ b.property)
      exact ha.trans hb.symm
    exact ModuleCat.isZero_of_subsingleton _

end OperationsAndColon
end ModulePreradical


/-! ### `ModulePreradical` API for `torsionPreradical` and `imagePreradical` -/

section TorsionAndImagePreradicals

@[grind =] theorem toModulePreradical_torsionPreradical_apply {A : Type u} [CommRing A]
    (r : A) (X : ModuleCat.{v} A) :
    (torsionPreradical.{v, u} A r).toModulePreradical X = torsionSubmodule A r X := by
  rw [Abelian.Preradical.toModulePreradical_apply, preradicalSubmodule_eq_range]
  have hι := ModuleCat.hom_ext_iff.mp (torsionPreradical_ι_app.{v, u} A r X)
  rw [hι]
  exact Submodule.range_subtype (torsionSubmodule A r X)

/-- Membership characterization for `(ModuleCat.torsionPreradical A r).toModulePreradical X`. -/
@[grind =] theorem mem_toModulePreradical_torsionPreradical_iff {A : Type u} [CommRing A]
    {r : A} {X : ModuleCat.{v} A} {x : X} :
    x ∈ (torsionPreradical.{v, u} A r).toModulePreradical X ↔ r • x = 0 := by
  rw [toModulePreradical_torsionPreradical_apply, mem_torsionSubmodule_iff]

@[grind =] theorem toModulePreradical_imagePreradical_apply {A : Type u} [CommRing A]
    (r : A) (X : ModuleCat.{v} A) :
    (imagePreradical.{v, u} A r).toModulePreradical X = imageSubmodule A r X := by
  rw [Abelian.Preradical.toModulePreradical_apply, preradicalSubmodule_eq_range]
  have hι := ModuleCat.hom_ext_iff.mp (imagePreradical_ι_app.{v, u} A r X)
  rw [hι]
  exact Submodule.range_subtype (imageSubmodule A r X)

/-- Membership characterization for `(ModuleCat.imagePreradical A r).toModulePreradical X`. -/
@[grind =] theorem mem_toModulePreradical_imagePreradical_iff {A : Type u} [CommRing A]
    {r : A} {X : ModuleCat.{v} A} {x : X} :
    x ∈ (imagePreradical.{v, u} A r).toModulePreradical X ↔ ∃ y : X, r • y = x := by
  rw [toModulePreradical_imagePreradical_apply, mem_imageSubmodule_iff]

/-- Every scalar torsion preradical is idempotent as a `ModulePreradical`:
`t_r * t_r = t_r`. -/
@[simp, grind =] theorem toModulePreradical_torsionPreradical_mul_self (A : Type u) [CommRing A]
    (r : A) :
    (torsionPreradical.{v, u} A r).toModulePreradical *
        (torsionPreradical.{v, u} A r).toModulePreradical =
      (torsionPreradical.{v, u} A r).toModulePreradical := by
  ext X x
  rw [ModulePreradical.mem_mul_iff]
  refine ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, ?_⟩⟩
  rw [mem_toModulePreradical_torsionPreradical_iff]
  exact Subtype.ext (mem_toModulePreradical_torsionPreradical_iff.mp hx)

/-- Colon of scalar torsion preradicals multiplies scalars:
`t_r.colon t_s = t_{r * s}`. -/
theorem toModulePreradical_torsionPreradical_colon (A : Type u) [CommRing A] (r s : A) :
    (torsionPreradical.{v, u} A r).toModulePreradical.colon
        (torsionPreradical.{v, u} A s).toModulePreradical =
      (torsionPreradical.{v, u} A (r * s)).toModulePreradical := by
  ext X x
  rw [ModulePreradical.mem_colon_iff, mem_toModulePreradical_torsionPreradical_iff,
    ← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_toModulePreradical_torsionPreradical_iff, mem_toModulePreradical_torsionPreradical_iff,
    ← mul_smul]

/-- The `0`-torsion preradical equals `⊤` on `ModuleCat.{v} A`. -/
@[simp, grind =] theorem toModulePreradical_torsionPreradical_zero (A : Type u) [CommRing A] :
    (torsionPreradical.{v, u} A 0).toModulePreradical = (⊤ : ModulePreradical.{v, u} A) := by
  ext X x
  rw [mem_toModulePreradical_torsionPreradical_iff, zero_smul, ModulePreradical.top_apply]
  exact iff_of_true rfl trivial

/-- Over a commutative ring `A`, `(torsionPreradical A r).toModulePreradical` vanishes on every
module `X` with `[Module.IsTorsionFree A X]` whenever `r ≠ 0` is a non-zero-divisor (in
particular, over any `[IsDomain A]`). -/
theorem toModulePreradical_torsionPreradical_eq_bot_of_isDomain_ne_zero (A : Type u) [CommRing A]
    [IsDomain A] {r : A} (hr : r ≠ 0) (X : ModuleCat.{v} A) [Module.IsTorsionFree A X] :
    (torsionPreradical.{v, u} A r).toModulePreradical X = ⊥ := by
  ext x
  rw [mem_toModulePreradical_torsionPreradical_iff, Submodule.mem_bot, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hr, fun h ↦ Or.inr h⟩

/-- Over a field `A`, `(imagePreradical A r).toModulePreradical` equals `⊤` whenever `r ≠ 0`. -/
theorem toModulePreradical_imagePreradical_eq_top_of_divisionRing_ne_zero (A : Type u)
    [Field A] {r : A} (hr : r ≠ 0) :
    (imagePreradical.{v, u} A r).toModulePreradical = (⊤ : ModulePreradical.{v, u} A) := by
  ext X x
  simp only [mem_toModulePreradical_imagePreradical_iff, ModulePreradical.top_apply,
    Submodule.mem_top, iff_true]
  exact ⟨r⁻¹ • x, by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]⟩

/-- When `r ^ 2 = 0` in `A`, the self-colon `t_r.colon t_r` equals `⊤`. -/
theorem toModulePreradical_torsionPreradical_colon_self_eq_top_of_sq_zero {A : Type u} [CommRing A]
    {r : A} (hr2 : r ^ 2 = 0) :
    (torsionPreradical.{v, u} A r).toModulePreradical.colon
        (torsionPreradical.{v, u} A r).toModulePreradical =
      (⊤ : ModulePreradical.{v, u} A) := by
  rw [toModulePreradical_torsionPreradical_colon, ← sq, hr2,
    toModulePreradical_torsionPreradical_zero]

/-- Whenever `r ≠ 0` and `r ^ 2 = 0` in a commutative ring `A`,
`(torsionPreradical A r).toModulePreradical ≠ ⊥` in `ModuleCat.{max u v} A`. -/
theorem toModulePreradical_torsionPreradical_ne_bot {A : Type u} [CommRing A] {r : A}
    (hr : r ≠ 0) (hr2 : r ^ 2 = 0) :
    (torsionPreradical.{max u v, u} A r).toModulePreradical ≠ ⊥ := by
  intro hbot
  let X : ModuleCat.{max u v} A := ModuleCat.of A (ULift.{v} A)
  have hx : (ULift.up r : X) ∈ (torsionPreradical.{max u v, u} A r).toModulePreradical X := by
    rw [mem_toModulePreradical_torsionPreradical_iff]
    ext
    change r * r = 0
    rwa [← sq]
  rw [hbot, ModulePreradical.bot_apply, Submodule.mem_bot] at hx
  exact hr (congrArg ULift.down hx)

/-- Whenever `r ≠ 0`, `(torsionPreradical A r).toModulePreradical < ⊤`. -/
theorem toModulePreradical_torsionPreradical_lt_top {A : Type u} [CommRing A]
    {r : A} (hr : r ≠ 0) :
    (torsionPreradical.{max u v, u} A r).toModulePreradical < ⊤ := by
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  let X : ModuleCat.{max u v} A := ModuleCat.of A (ULift.{v} A)
  have hx : (ULift.up (1 : A) : X) ∈ (⊤ : ModulePreradical.{max u v, u} A) X := trivial
  rw [← htop, mem_toModulePreradical_torsionPreradical_iff] at hx
  have hr1 : r = 0 := (mul_one r).symm.trans (congrArg ULift.down hx)
  exact hr hr1

/-- Whenever `r ≠ 0` and `r ^ 2 = 0`, the `r`-torsion preradical strictly separates `⊥` and its
self-colon `t_r.colon t_r = ⊤`: `⊥ < t_r < t_r.colon t_r = ⊤`. -/
theorem bot_lt_toModulePreradical_torsionPreradical_lt_colon {A : Type u} [CommRing A]
    {r : A} (hr : r ≠ 0) (hr2 : r ^ 2 = 0) :
    (⊥ : ModulePreradical.{max u v, u} A) <
        (torsionPreradical.{max u v, u} A r).toModulePreradical ∧
      (torsionPreradical.{max u v, u} A r).toModulePreradical <
        (torsionPreradical.{max u v, u} A r).toModulePreradical.colon
          (torsionPreradical.{max u v, u} A r).toModulePreradical := by
  have hne : (torsionPreradical.{max u v, u} A r).toModulePreradical ≠ ⊥ :=
    toModulePreradical_torsionPreradical_ne_bot hr hr2
  have hlt : (torsionPreradical.{max u v, u} A r).toModulePreradical < ⊤ :=
    toModulePreradical_torsionPreradical_lt_top hr
  refine ⟨lt_of_le_of_ne bot_le hne.symm, ?_⟩
  rwa [toModulePreradical_torsionPreradical_colon_self_eq_top_of_sq_zero hr2]

end TorsionAndImagePreradicals

end ModuleCat
