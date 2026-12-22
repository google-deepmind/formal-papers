module

public import PaperLib.Topology.Sheaves.SectionSupport.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Cartan--Godement Families of Supports and Supported Section Functors

This module develops Cartan--Godement families of supports on topological spaces and the
associated `Φ`-supported global section subgroups, submodules, and left-exact functors for
abelian and module-valued sheaves.

A `TopologicalSpace.FamilyOfSupports X` is a downward-closed, binary-union-closed collection of
closed subsets of `X` containing `⊥`. Families of supports form a complete lattice with `⊤` equal
to all closed sets, `⊥ = {⊥}`, principal families `FamilyOfSupports.principal S`, and on
Hausdorff spaces the compact support family `FamilyOfSupports.compact X`. Evaluating global
sections whose germ support lies in `Φ` defines the subgroup `familySupportedSections Φ F` (with
the compactly supported specialization `compactSupportedSections F`) and the `R`-submodule
`familySupportedSubmodule R Φ F` (with `compactSupportedSubmodule F`), identifies them with the
directed suprema `⨆ S ∈ Φ, F.supportedSections S ⊤` and `⨆ S ∈ Φ, F.supportedSubmodule S ⊤`, and
packages them into the additive left-exact functors `familySupportedSectionsFunctor Φ` and
`familySupportedSubmoduleFunctor R Φ`.

## Main declarations

- `TopologicalSpace.FamilyOfSupports`, `TopologicalSpace.FamilyOfSupports.instCompleteLattice`,
  `TopologicalSpace.FamilyOfSupports.principal`, `TopologicalSpace.FamilyOfSupports.compact`:
  bundled families of supports, complete lattice structure, principal families, and compact
  supports.
- `CategoryTheory.Sheaf.familySupportedSections`, `CategoryTheory.Sheaf.compactSupportedSections`,
  `CategoryTheory.Sheaf.familySupportedSections_eq_biSup`,
  `CategoryTheory.Sheaf.familySupportedSectionsFunctor`,
  `CategoryTheory.Sheaf.exact_map_familySupportedSectionsFunctor`: `Φ`-supported global section
  subgroups, directed-union identity, and additive left-exact functor on abelian sheaves.
- `CategoryTheory.Sheaf.familySupportedSubmodule`, `CategoryTheory.Sheaf.compactSupportedSubmodule`,
  `CategoryTheory.Sheaf.familySupportedSubmodule_eq_biSup`,
  `CategoryTheory.Sheaf.familySupportedSubmoduleFunctor`,
  `CategoryTheory.Sheaf.exact_map_familySupportedSubmoduleFunctor`: `Φ`-supported global section
  `R`-submodules, directed-union identity, and additive left-exact functor on module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

/-! ### Families of supports in the sense of Cartan and Godement -/

namespace TopologicalSpace

/-- A *family of supports* `Φ` on a topological space `X` is a collection of closed subsets of `X`
containing `⊥` (`∅`), closed under closed subsets (`Z ≤ S`), and closed under binary unions
(`S₁ ⊔ S₂`). -/
@[ext]
structure FamilyOfSupports (X : Type*) [TopologicalSpace X] where
  /-- The underlying set of closed subsets belonging to the family of supports. -/
  carrier : Set (Closeds X)
  /-- The empty closed set belongs to the family of supports. -/
  bot_mem' : ⊥ ∈ carrier
  /-- Closed subsets of members of the family belong to the family. -/
  mem_of_le' : ∀ {S Z : Closeds X}, S ∈ carrier → Z ≤ S → Z ∈ carrier
  /-- Binary unions of members of the family belong to the family. -/
  sup_mem' : ∀ {S₁ S₂ : Closeds X}, S₁ ∈ carrier → S₂ ∈ carrier → S₁ ⊔ S₂ ∈ carrier

namespace FamilyOfSupports

variable {X : Type*} [TopologicalSpace X]

/-- `FamilyOfSupports X` is a `SetLike` over `Closeds X`. -/
instance instSetLike : SetLike (FamilyOfSupports X) (Closeds X) where
  coe := FamilyOfSupports.carrier
  coe_injective Φ₁ Φ₂ h := by cases Φ₁; cases Φ₂; congr

/-- Partial order on `FamilyOfSupports X` given by inclusion of collections of closed subsets. -/
instance instPartialOrder : PartialOrder (FamilyOfSupports X) :=
  PartialOrder.ofSetLike (FamilyOfSupports X)

/-- The `carrier` field of `Φ : FamilyOfSupports X` equals its `SetLike` coercion. -/
@[simp] theorem carrier_eq_coe (Φ : FamilyOfSupports X) : Φ.carrier = (Φ : Set (Closeds X)) := rfl

/-- Membership in a `FamilyOfSupports` constructed from `carrier := c` reduces to membership in `c`.
-/
@[simp, grind =]
theorem mem_mk {c : Set (Closeds X)} {hb hm hs} {S : Closeds X} :
    S ∈ (⟨c, hb, hm, hs⟩ : FamilyOfSupports X) ↔ S ∈ c := Iff.rfl

/-- The empty closed set `⊥` belongs to every family of supports. -/
@[simp] theorem bot_mem (Φ : FamilyOfSupports X) : ⊥ ∈ Φ := Φ.bot_mem'

/-- A family of supports is downward-closed in `Closeds X`. -/
theorem mem_of_le (Φ : FamilyOfSupports X) {S Z : Closeds X} (hS : S ∈ Φ) (hZS : Z ≤ S) : Z ∈ Φ :=
  Φ.mem_of_le' hS hZS

/-- A family of supports is closed under binary suprema in `Closeds X`. -/
theorem sup_mem (Φ : FamilyOfSupports X) {S₁ S₂ : Closeds X} (h₁ : S₁ ∈ Φ) (h₂ : S₂ ∈ Φ) :
    S₁ ⊔ S₂ ∈ Φ := Φ.sup_mem' h₁ h₂

/-- A family of supports is closed under binary infima in `Closeds X`. -/
theorem inf_mem (Φ : FamilyOfSupports X) {S₁ S₂ : Closeds X} (h₁ : S₁ ∈ Φ) : S₁ ⊓ S₂ ∈ Φ :=
  Φ.mem_of_le h₁ inf_le_left

/-- Complete lattice structure on `FamilyOfSupports X` ordered by inclusion, with `⊤` consisting of
all closed subsets and `⊥ = {⊥}`. -/
instance instCompleteLattice : CompleteLattice (FamilyOfSupports X) where
  __ := instPartialOrder
  top := ⟨Set.univ, Set.mem_univ _, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩
  le_top _ _ _ := Set.mem_univ _
  bot :=
    { carrier := {⊥}
      bot_mem' := Set.mem_singleton _
      mem_of_le' := fun hS hZS ↦
        Set.mem_singleton_iff.mpr
          (le_bot_iff.mp (hZS.trans (le_of_eq (Set.mem_singleton_iff.mp hS))))
      sup_mem' := fun h₁ h₂ ↦ by
        rw [Set.mem_singleton_iff] at h₁ h₂ ⊢; rw [h₁, h₂, sup_idem] }
  bot_le Φ S hS := (Set.mem_singleton_iff.mp hS) ▸ Φ.bot_mem
  inf Φ₁ Φ₂ :=
    { carrier := (Φ₁ : Set (Closeds X)) ∩ Φ₂
      bot_mem' := ⟨Φ₁.bot_mem, Φ₂.bot_mem⟩
      mem_of_le' := fun ⟨h₁, h₂⟩ hZS ↦ ⟨Φ₁.mem_of_le h₁ hZS, Φ₂.mem_of_le h₂ hZS⟩
      sup_mem' := fun ⟨h₁₁, h₁₂⟩ ⟨h₂₁, h₂₂⟩ ↦ ⟨Φ₁.sup_mem h₁₁ h₂₁, Φ₂.sup_mem h₁₂ h₂₂⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup Φ₁ Φ₂ :=
    { carrier := {Z | ∃ S₁ ∈ Φ₁, ∃ S₂ ∈ Φ₂, Z ≤ S₁ ⊔ S₂}
      bot_mem' := ⟨⊥, Φ₁.bot_mem, ⊥, Φ₂.bot_mem, bot_le⟩
      mem_of_le' := fun ⟨S₁, h₁, S₂, h₂, hS⟩ hZS ↦ ⟨S₁, h₁, S₂, h₂, hZS.trans hS⟩
      sup_mem' := fun ⟨S₁, h₁, S₂, h₂, hZ₁⟩ ⟨T₁, k₁, T₂, k₂, hZ₂⟩ ↦
        ⟨S₁ ⊔ T₁, Φ₁.sup_mem h₁ k₁, S₂ ⊔ T₂, Φ₂.sup_mem h₂ k₂,
          (sup_le_sup hZ₁ hZ₂).trans
            (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
              (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)))⟩ }
  le_sup_left Φ₁ Φ₂ S hS := ⟨S, hS, ⊥, Φ₂.bot_mem, le_sup_left⟩
  le_sup_right Φ₁ Φ₂ S hS := ⟨⊥, Φ₁.bot_mem, S, hS, le_sup_right⟩
  sup_le _ _ Ψ h₁ h₂ _ := fun ⟨_, hS₁, _, hS₂, hZ⟩ ↦ Ψ.mem_of_le (Ψ.sup_mem (h₁ hS₁) (h₂ hS₂)) hZ
  sInf 𝒮 :=
    { carrier := ⋂ Φ ∈ 𝒮, (Φ : Set (Closeds X))
      bot_mem' := Set.mem_iInter₂.mpr fun Φ _ ↦ Φ.bot_mem
      mem_of_le' := fun hS hZS ↦ Set.mem_iInter₂.mpr fun Φ hΦ ↦
        Φ.mem_of_le (Set.mem_iInter₂.mp hS Φ hΦ) hZS
      sup_mem' := fun h₁ h₂ ↦ Set.mem_iInter₂.mpr fun Φ hΦ ↦
        Φ.sup_mem (Set.mem_iInter₂.mp h₁ Φ hΦ) (Set.mem_iInter₂.mp h₂ Φ hΦ) }
  isGLB_sInf _ :=
    ⟨fun Φ hΦ _ hS ↦ Set.mem_iInter₂.mp hS Φ hΦ,
     fun _ hΨ _ hS ↦ Set.mem_iInter₂.mpr fun Φ hΦ ↦ hΨ hΦ hS⟩
  sSup 𝒮 :=
    { carrier := {Z | ∀ Ψ : FamilyOfSupports X, (∀ Φ ∈ 𝒮, Φ ≤ Ψ) → Z ∈ Ψ}
      bot_mem' := fun Ψ _ ↦ Ψ.bot_mem
      mem_of_le' := fun hS hZS Ψ hΨ ↦ Ψ.mem_of_le (hS Ψ hΨ) hZS
      sup_mem' := fun h₁ h₂ Ψ hΨ ↦ Ψ.sup_mem (h₁ Ψ hΨ) (h₂ Ψ hΨ) }
  isLUB_sSup _ := ⟨fun Φ hΦ _ hZ _ hΨ ↦ hΨ Φ hΦ hZ, fun Ψ hΨ _ hZ ↦ hZ Ψ hΨ⟩

/-- `FamilyOfSupports X` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (FamilyOfSupports X) := ⟨⊥⟩

/-- Every closed subset belongs to the top family of supports `⊤`. -/
@[simp] theorem mem_top (S : Closeds X) : S ∈ (⊤ : FamilyOfSupports X) := Set.mem_univ S

/-- The only closed subset in `⊥ : FamilyOfSupports X` is `⊥`. -/
@[simp, grind =]
theorem mem_bot_iff {S : Closeds X} : S ∈ (⊥ : FamilyOfSupports X) ↔ S = ⊥ :=
  Set.mem_singleton_iff

/-- Membership in `Φ₁ ⊓ Φ₂` holds iff `S` belongs to both `Φ₁` and `Φ₂`. -/
@[simp, grind =]
theorem mem_inf_iff {Φ₁ Φ₂ : FamilyOfSupports X} {S : Closeds X} :
    S ∈ Φ₁ ⊓ Φ₂ ↔ S ∈ Φ₁ ∧ S ∈ Φ₂ := Iff.rfl

/-- Membership in `Φ₁ ⊔ Φ₂` holds iff `Z ≤ S₁ ⊔ S₂` for some `S₁ ∈ Φ₁` and `S₂ ∈ Φ₂`. -/
@[grind =]
theorem mem_sup_iff {Φ₁ Φ₂ : FamilyOfSupports X} {Z : Closeds X} :
    Z ∈ Φ₁ ⊔ Φ₂ ↔ ∃ S₁ ∈ Φ₁, ∃ S₂ ∈ Φ₂, Z ≤ S₁ ⊔ S₂ := Iff.rfl

/-- The principal family of supports `Φ_{≤ S}` generated by a closed subset `S : Closeds X`,
consisting of all closed subsets `Z ≤ S`. -/
def principal (S : Closeds X) : FamilyOfSupports X where
  carrier := Set.Iic S
  bot_mem' := Set.mem_Iic.mpr bot_le
  mem_of_le' {_ _} hS hZS := Set.mem_Iic.mpr (hZS.trans (Set.mem_Iic.mp hS))
  sup_mem' {_ _} h₁ h₂ := Set.mem_Iic.mpr (sup_le (Set.mem_Iic.mp h₁) (Set.mem_Iic.mp h₂))

/-- Definitional expansion of `FamilyOfSupports.principal`. -/
theorem principal_def (S : Closeds X) :
    principal S =
      ⟨Set.Iic S, Set.mem_Iic.mpr bot_le,
        fun {_ _} hS hZS ↦ Set.mem_Iic.mpr (hZS.trans (Set.mem_Iic.mp hS)),
        fun {_ _} h₁ h₂ ↦ Set.mem_Iic.mpr (sup_le (Set.mem_Iic.mp h₁) (Set.mem_Iic.mp h₂))⟩ :=
  rfl

/-- Membership in the principal family `principal S` holds iff `Z ≤ S`. -/
@[simp, grind =]
theorem mem_principal_iff {S Z : Closeds X} : Z ∈ principal S ↔ Z ≤ S := by
  change Z ∈ Set.Iic S ↔ Z ≤ S; exact Set.mem_Iic

/-- The principal family generated by `⊥` is `⊥`. -/
@[simp] theorem principal_bot : principal (⊥ : Closeds X) = ⊥ := by ext Z; simp

/-- The principal family generated by `⊤` is `⊤`. -/
@[simp] theorem principal_top : principal (⊤ : Closeds X) = ⊤ := by ext Z; simp

/-- The principal family `principal S` is contained in `Φ` if and only if `S ∈ Φ`. -/
theorem principal_le_iff {S : Closeds X} {Φ : FamilyOfSupports X} :
    principal S ≤ Φ ↔ S ∈ Φ :=
  ⟨fun h ↦ h (mem_principal_iff.mpr le_rfl),
   fun hS _ hZ ↦ Φ.mem_of_le hS (mem_principal_iff.mp hZ)⟩

variable (X) in
/-- The family `c(X)` of compact closed subsets of `X`, forming a family of supports (which on a
Hausdorff space `X` coincides with all compact subsets of `X`). -/
def compact : FamilyOfSupports X where
  carrier := {K : Closeds X | IsCompact (K : Set X)}
  bot_mem' := isCompact_empty
  mem_of_le' {_ Z} hK hZK := hK.of_isClosed_subset Z.isClosed hZK
  sup_mem' {_ _} h₁ h₂ := h₁.union h₂

/-- Definitional expansion of `FamilyOfSupports.compact`. -/
theorem compact_def :
    compact X =
      ⟨{K : Closeds X | IsCompact (K : Set X)}, isCompact_empty,
        fun {_ Z} hK hZK ↦ hK.of_isClosed_subset Z.isClosed hZK,
        fun {_ _} h₁ h₂ ↦ h₁.union h₂⟩ := rfl

/-- Membership in `FamilyOfSupports.compact X` holds iff the closed set `K` is compact. -/
@[simp, grind =]
theorem mem_compact_iff {K : Closeds X} :
    K ∈ compact X ↔ IsCompact (K : Set X) := by rw [compact_def]; rfl

/-- On a compact space `X`, the compact closed support family `c(X)` equals `⊤`. -/
@[simp] theorem compact_eq_top_of_compactSpace [CompactSpace X] : compact X = ⊤ := by
  ext K; simpa using K.isClosed.isCompact

end FamilyOfSupports

end TopologicalSpace

/-! ### `Φ`-supported global sections, directed unions, and left exactness -/

namespace CategoryTheory.Sheaf

open TopCat.Presheaf TopCat.Sheaf

section Abelian

variable {X : TopCat.{u}}

/-- The additive subgroup `Γ_Φ(X, F)` of global sections of an abelian sheaf `F` whose global germ
support belongs to the family of supports `Φ`. -/
def familySupportedSections (Φ : FamilyOfSupports X) (F : X.Sheaf AddCommGrpCat.{u}) :
    AddSubgroup (F.obj.obj (op ⊤)) where
  carrier := {s : F.obj.obj (op ⊤) | F.presheaf.globalSectionSupport s ∈ Φ}
  zero_mem' := by
    change F.presheaf.globalSectionSupport 0 ∈ Φ; rw [globalSectionSupport_zero]; exact Φ.bot_mem
  add_mem' {s t} hs ht :=
    Φ.mem_of_le (Φ.sup_mem hs ht) (F.presheaf.globalSectionSupport_add_le s t)
  neg_mem' {s} hs := by
    change F.presheaf.globalSectionSupport (-s) ∈ Φ; rwa [globalSectionSupport_neg]

/-- Definitional expansion of `CategoryTheory.Sheaf.familySupportedSections`. -/
theorem familySupportedSections_def (Φ : FamilyOfSupports X) (F : X.Sheaf AddCommGrpCat.{u}) :
    (familySupportedSections Φ F : Set (F.obj.obj (op ⊤))) =
      {s : F.obj.obj (op ⊤) | F.presheaf.globalSectionSupport s ∈ Φ} := rfl

/-- A global section `s` belongs to `Γ_Φ(X, F)` iff its global germ support belongs to `Φ`. -/
@[simp, grind =]
theorem mem_familySupportedSections_iff {Φ : FamilyOfSupports X}
    {F : X.Sheaf AddCommGrpCat.{u}} {s : F.obj.obj (op ⊤)} :
    s ∈ familySupportedSections Φ F ↔ F.presheaf.globalSectionSupport s ∈ Φ := by
  rw [← SetLike.mem_coe, familySupportedSections_def]; rfl

/-- The additive subgroup `Γ_c(X, F)` of global sections of an abelian sheaf `F` whose closed
global germ support is compact. -/
abbrev compactSupportedSections (F : X.Sheaf AddCommGrpCat.{u}) :
    AddSubgroup (F.obj.obj (op ⊤)) :=
  familySupportedSections (FamilyOfSupports.compact X) F

/-- A global section `s` belongs to `Γ_c(X, F)` iff its global germ support is compact. -/
theorem mem_compactSupportedSections_iff {F : X.Sheaf AddCommGrpCat.{u}}
    {s : F.obj.obj (op ⊤)} :
    s ∈ compactSupportedSections F ↔ IsCompact (F.presheaf.sectionSupport s) := by
  rw [mem_familySupportedSections_iff, FamilyOfSupports.mem_compact_iff]; rfl

/-- Monotonicity of `Γ_Φ(X, F)` in the family of supports `Φ`. -/
@[gcongr]
theorem familySupportedSections_mono {Φ₁ Φ₂ : FamilyOfSupports X} (h : Φ₁ ≤ Φ₂)
    (F : X.Sheaf AddCommGrpCat.{u}) :
    familySupportedSections Φ₁ F ≤ familySupportedSections Φ₂ F :=
  fun _ hs ↦ h (mem_familySupportedSections_iff.mp hs)

/-- A global section lies in `Γ_Φ(X, F)` iff it lies in `Γ_S(X, F)` for some `S ∈ Φ`. -/
theorem mem_familySupportedSections_iff_exists_supportedSections
    (Φ : FamilyOfSupports X) (F : X.Sheaf AddCommGrpCat.{u}) (s : F.obj.obj (op ⊤)) :
    s ∈ familySupportedSections Φ F ↔ ∃ S ∈ Φ, s ∈ F.supportedSections S ⊤ := by
  rw [mem_familySupportedSections_iff]
  exact ⟨fun hs ↦ ⟨F.presheaf.globalSectionSupport s, hs,
      (F.mem_supportedSections_top_iff_globalSectionSupport_le _ s).mpr le_rfl⟩,
    fun ⟨S, hS, hs⟩ ↦
      Φ.mem_of_le hS ((F.mem_supportedSections_top_iff_globalSectionSupport_le S s).mp hs)⟩

/-- Directed-union identification `Γ_Φ(X, F) = ⨆ S ∈ Φ, Γ_S(X, F)`. -/
theorem familySupportedSections_eq_biSup (Φ : FamilyOfSupports X)
    (F : X.Sheaf AddCommGrpCat.{u}) :
    familySupportedSections Φ F = ⨆ S ∈ Φ, F.supportedSections S ⊤ := by
  refine le_antisymm (fun s hs ↦ ?_) (iSup₂_le fun S hS s hsS ↦
    (mem_familySupportedSections_iff_exists_supportedSections Φ F s).mpr ⟨S, hS, hsS⟩)
  obtain ⟨S, hS, hsS⟩ := (mem_familySupportedSections_iff_exists_supportedSections Φ F s).mp hs
  exact AddSubgroup.mem_iSup_of_mem S (AddSubgroup.mem_iSup_of_mem hS hsS)

/-- A morphism of abelian sheaves maps `Φ`-supported global sections into `Φ`-supported global
sections. -/
theorem map_mem_familySupportedSections {Φ : FamilyOfSupports X}
    {F G : X.Sheaf AddCommGrpCat.{u}} (f : F ⟶ G) {s : F.obj.obj (op ⊤)}
    (hs : s ∈ familySupportedSections Φ F) :
    f.hom.app (op ⊤) s ∈ familySupportedSections Φ G :=
  mem_familySupportedSections_iff.mpr <|
    Φ.mem_of_le (mem_familySupportedSections_iff.mp hs) (globalSectionSupport_app_le f.hom s)

/-- The functor `Γ_Φ(X, -) : Sh(X, Ab) ⥤ Ab` sending an abelian sheaf to its group of
`Φ`-supported global sections. -/
noncomputable def familySupportedSectionsFunctor (Φ : FamilyOfSupports X) :
    X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj F := AddCommGrpCat.of (familySupportedSections Φ F)
  map {F G} f := AddCommGrpCat.ofHom <|
    ((f.hom.app (op ⊤)).hom.comp (familySupportedSections Φ F).subtype).codRestrict
      (familySupportedSections Φ G) fun s ↦ map_mem_familySupportedSections f s.property
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Object evaluation of `familySupportedSectionsFunctor Φ` at `F`. -/
@[simp] theorem familySupportedSectionsFunctor_obj (Φ : FamilyOfSupports X)
    (F : X.Sheaf AddCommGrpCat.{u}) :
    (familySupportedSectionsFunctor Φ).obj F = AddCommGrpCat.of (familySupportedSections Φ F) :=
  rfl

/-- Coercing `(familySupportedSectionsFunctor Φ).map f s` to `G(⊤)` evaluates `f.hom.app (op ⊤)`.
-/
@[simp]
theorem coe_familySupportedSectionsFunctor_map_apply (Φ : FamilyOfSupports X)
    {F G : X.Sheaf AddCommGrpCat.{u}} (f : F ⟶ G) (s : familySupportedSections Φ F) :
    dsimp% (Subtype.val (p := (· ∈ familySupportedSections Φ G))
      ((familySupportedSectionsFunctor Φ).map f s) = f.hom.app (op ⊤) s.val) := rfl

/-- `familySupportedSectionsFunctor Φ` is an additive functor. -/
instance additive_familySupportedSectionsFunctor (Φ : FamilyOfSupports X) :
    (familySupportedSectionsFunctor Φ).Additive where
  map_add {_ _ _ _} := by ext; rfl

/-- `familySupportedSectionsFunctor Φ` preserves monomorphisms of abelian sheaves. -/
instance mono_familySupportedSectionsFunctor_map (Φ : FamilyOfSupports X)
    {F G : X.Sheaf AddCommGrpCat.{u}} (f : F ⟶ G) [Mono f] :
    Mono ((familySupportedSectionsFunctor Φ).map f) := by
  rw [AddCommGrpCat.mono_iff_injective]
  intro s₁ s₂ h
  have hinj : Function.Injective (f.hom.app (op ⊤)) := by
    rw [← AddCommGrpCat.mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app f.hom).mp
      ((Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mp ‹_›) (op ⊤)
  exact Subtype.ext (hinj (congrArg Subtype.val h))

/-- **Left exactness of `Γ_Φ(X, -)`** on abelian sheaves: if `0 → F₁ → F₂ → F₃` is exact with
`Mono T.f`, then `0 → Γ_Φ(X, F₁) → Γ_Φ(X, F₂) → Γ_Φ(X, F₃)` is exact. -/
theorem exact_map_familySupportedSectionsFunctor (Φ : FamilyOfSupports X)
    {T : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hT : T.Exact) [Mono T.f] :
    (T.map (familySupportedSectionsFunctor Φ)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro s₂ hs₂
  obtain ⟨s₁, hs₁⟩ :=
    TopCat.Sheaf.sections_exact_of_left_exact hT ‹_› s₂.val (congrArg Subtype.val hs₂)
  have hstalk : ∀ x : X,
      Function.Injective ((stalkFunctor AddCommGrpCat.{u} x).map T.f.hom) := fun x ↦ by
    rw [← AddCommGrpCat.mono_iff_injective]
    exact TopCat.Presheaf.stalk_mono_of_mono T.f x
  have hsupp : T.X₁.presheaf.globalSectionSupport s₁ =
      T.X₂.presheaf.globalSectionSupport s₂.val := by
    rw [← hs₁]
    exact (globalSectionSupport_app_eq_of_stalkFunctor_map_injective T.f.hom hstalk s₁).symm
  refine ⟨⟨s₁, ?_⟩, Subtype.ext hs₁⟩
  rw [mem_familySupportedSections_iff, hsupp]
  exact mem_familySupportedSections_iff.mp s₂.property

/-- For `Φ = ⊤` (all closed subsets of `X`), `Γ_⊤(X, F) = ⊤`. -/
@[simp] theorem familySupportedSections_top (F : X.Sheaf AddCommGrpCat.{u}) :
    familySupportedSections ⊤ F = ⊤ := by ext; simp

/-- For `Φ = ⊥` (`{⊥}`), `Γ_⊥(X, F) = ⊥`. -/
@[simp] theorem familySupportedSections_bot (F : X.Sheaf AddCommGrpCat.{u}) :
    familySupportedSections ⊥ F = ⊥ := by ext; simp

/-- For the principal family `Φ_{≤ S}`, `Γ_{Φ_{≤ S}}(X, F) = F.supportedSections S ⊤`. -/
@[simp] theorem familySupportedSections_principal (S : Closeds X) (F : X.Sheaf AddCommGrpCat.{u}) :
    familySupportedSections (FamilyOfSupports.principal S) F = F.supportedSections S ⊤ := by
  ext s
  rw [mem_familySupportedSections_iff, FamilyOfSupports.mem_principal_iff,
    F.mem_supportedSections_top_iff_globalSectionSupport_le]

/-- On a compact space `X`, every global section is compactly supported:
`Γ_c(X, F) = ⊤`. -/
@[simp] theorem compactSupportedSections_eq_top_of_compactSpace [CompactSpace X]
    (F : X.Sheaf AddCommGrpCat.{u}) : compactSupportedSections F = ⊤ := by
  rw [compactSupportedSections, FamilyOfSupports.compact_eq_top_of_compactSpace,
    familySupportedSections_top]

end Abelian

section ModuleCat

variable {X : TopCat.{u}} (R : Type u) [CommRing R]

/-- The `R`-submodule `Γ_Φ(X, F)` of global sections of a sheaf of `R`-modules `F` whose global
germ support belongs to the family of supports `Φ`. -/
def familySupportedSubmodule (Φ : FamilyOfSupports X) (F : X.Sheaf (ModuleCat.{u} R)) :
    Submodule R (F.obj.obj (op ⊤)) where
  carrier := {s : F.obj.obj (op ⊤) | F.presheaf.globalSectionSupport s ∈ Φ}
  zero_mem' := by
    change F.presheaf.globalSectionSupport 0 ∈ Φ; rw [globalSectionSupport_zero]; exact Φ.bot_mem
  add_mem' {s t} hs ht :=
    Φ.mem_of_le (Φ.sup_mem hs ht) (F.presheaf.globalSectionSupport_add_le s t)
  smul_mem' r {s} hs := Φ.mem_of_le hs (F.presheaf.globalSectionSupport_smul_le r s)

variable {R}

/-- Definitional expansion of `CategoryTheory.Sheaf.familySupportedSubmodule`. -/
theorem familySupportedSubmodule_def (Φ : FamilyOfSupports X) (F : X.Sheaf (ModuleCat.{u} R)) :
    (familySupportedSubmodule R Φ F : Set (F.obj.obj (op ⊤))) =
      {s : F.obj.obj (op ⊤) | F.presheaf.globalSectionSupport s ∈ Φ} := rfl

/-- A global section `s` of a module sheaf belongs to `Γ_Φ(X, F)` iff its global germ support
belongs to `Φ`. -/
@[simp, grind =]
theorem mem_familySupportedSubmodule_iff {Φ : FamilyOfSupports X}
    {F : X.Sheaf (ModuleCat.{u} R)} {s : F.obj.obj (op ⊤)} :
    s ∈ familySupportedSubmodule R Φ F ↔ F.presheaf.globalSectionSupport s ∈ Φ := by
  rw [← SetLike.mem_coe, familySupportedSubmodule_def]; rfl

/-- The `R`-submodule `Γ_c(X, F)` of global sections of a sheaf of `R`-modules `F` whose closed
global germ support is compact. -/
abbrev compactSupportedSubmodule (F : X.Sheaf (ModuleCat.{u} R)) :
    Submodule R (F.obj.obj (op ⊤)) :=
  familySupportedSubmodule R (FamilyOfSupports.compact X) F

/-- A global section of a module sheaf lies in `Γ_Φ(X, F)` iff it lies in `F.supportedSubmodule S ⊤`
for some `S ∈ Φ`. -/
theorem mem_familySupportedSubmodule_iff_exists_supportedSubmodule
    (Φ : FamilyOfSupports X) (F : X.Sheaf (ModuleCat.{u} R)) (s : F.obj.obj (op ⊤)) :
    s ∈ familySupportedSubmodule R Φ F ↔ ∃ S ∈ Φ, s ∈ F.supportedSubmodule S ⊤ := by
  rw [mem_familySupportedSubmodule_iff]
  exact ⟨fun hs ↦ ⟨F.presheaf.globalSectionSupport s, hs,
      (F.mem_supportedSubmodule_top_iff_globalSectionSupport_le _ s).mpr le_rfl⟩,
    fun ⟨S, hS, hs⟩ ↦
      Φ.mem_of_le hS ((F.mem_supportedSubmodule_top_iff_globalSectionSupport_le S s).mp hs)⟩

/-- Directed-union identification `Γ_Φ(X, F) = ⨆ S ∈ Φ, F.supportedSubmodule S ⊤` for sheaves of
`R`-modules. -/
theorem familySupportedSubmodule_eq_biSup (Φ : FamilyOfSupports X)
    (F : X.Sheaf (ModuleCat.{u} R)) :
    familySupportedSubmodule R Φ F = ⨆ S ∈ Φ, F.supportedSubmodule S ⊤ := by
  refine le_antisymm (fun s hs ↦ ?_) (iSup₂_le fun S hS s hsS ↦
    (mem_familySupportedSubmodule_iff_exists_supportedSubmodule Φ F s).mpr ⟨S, hS, hsS⟩)
  obtain ⟨S, hS, hsS⟩ := (mem_familySupportedSubmodule_iff_exists_supportedSubmodule Φ F s).mp hs
  exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS hsS)

/-- A morphism of module sheaves maps `Φ`-supported global sections into `Φ`-supported global
sections. -/
theorem map_mem_familySupportedSubmodule {Φ : FamilyOfSupports X}
    {F G : X.Sheaf (ModuleCat.{u} R)} (f : F ⟶ G) {s : F.obj.obj (op ⊤)}
    (hs : s ∈ familySupportedSubmodule R Φ F) :
    f.hom.app (op ⊤) s ∈ familySupportedSubmodule R Φ G :=
  mem_familySupportedSubmodule_iff.mpr <|
    Φ.mem_of_le (mem_familySupportedSubmodule_iff.mp hs) (globalSectionSupport_app_le f.hom s)

variable (R) in
/-- The functor `Γ_Φ(X, -) : Sh(X, R-Mod) ⥤ R-Mod` sending a sheaf of `R`-modules to its
`R`-module of `Φ`-supported global sections. -/
noncomputable def familySupportedSubmoduleFunctor (Φ : FamilyOfSupports X) :
    X.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} R where
  obj F := ModuleCat.of R (familySupportedSubmodule R Φ F)
  map {F G} f := ModuleCat.ofHom <|
    ((f.hom.app (op ⊤)).hom.comp (familySupportedSubmodule R Φ F).subtype).codRestrict
      (familySupportedSubmodule R Φ G) fun s ↦ map_mem_familySupportedSubmodule f s.property
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Object evaluation of `familySupportedSubmoduleFunctor R Φ` at `F`. -/
@[simp] theorem familySupportedSubmoduleFunctor_obj (Φ : FamilyOfSupports X)
    (F : X.Sheaf (ModuleCat.{u} R)) :
    (familySupportedSubmoduleFunctor R Φ).obj F =
      ModuleCat.of R (familySupportedSubmodule R Φ F) := rfl

/-- Coercing `(familySupportedSubmoduleFunctor R Φ).map f s` to `G(⊤)` evaluates `f.hom.app (op ⊤)`.
-/
@[simp]
theorem coe_familySupportedSubmoduleFunctor_map_apply (Φ : FamilyOfSupports X)
    {F G : X.Sheaf (ModuleCat.{u} R)} (f : F ⟶ G) (s : familySupportedSubmodule R Φ F) :
    dsimp% (Subtype.val (p := (· ∈ familySupportedSubmodule R Φ G))
      ((familySupportedSubmoduleFunctor R Φ).map f s) = f.hom.app (op ⊤) s.val) := rfl

/-- `familySupportedSubmoduleFunctor R Φ` is an additive functor. -/
instance additive_familySupportedSubmoduleFunctor (Φ : FamilyOfSupports X) :
    (familySupportedSubmoduleFunctor R Φ).Additive where
  map_add {_ _ _ _} := by ext; rfl

/-- `familySupportedSubmoduleFunctor R Φ` preserves monomorphisms of module sheaves. -/
instance mono_familySupportedSubmoduleFunctor_map (Φ : FamilyOfSupports X)
    {F G : X.Sheaf (ModuleCat.{u} R)} (f : F ⟶ G) [Mono f] :
    Mono ((familySupportedSubmoduleFunctor R Φ).map f) := by
  rw [ModuleCat.mono_iff_injective]
  intro s₁ s₂ h
  have hinj : Function.Injective (f.hom.app (op ⊤)) := by
    rw [← ModuleCat.mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app f.hom).mp
      ((Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mp ‹_›) (op ⊤)
  exact Subtype.ext (hinj (congrArg Subtype.val h))

/-- **Left exactness of `Γ_Φ(X, -)`** on sheaves of `R`-modules. -/
theorem exact_map_familySupportedSubmoduleFunctor (Φ : FamilyOfSupports X)
    {T : ShortComplex (X.Sheaf (ModuleCat.{u} R))} (hT : T.Exact) [Mono T.f] :
    (T.map (familySupportedSubmoduleFunctor R Φ)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro s₂ hs₂
  let T' : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) := T
  let V := sheafCompose (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  have hV : (T'.map V).Exact := hT.map_of_mono_of_preservesKernel V inferInstance inferInstance
  have hfV : Mono (T'.map V).f := inferInstanceAs (Mono (V.map T'.f))
  obtain ⟨s₁, hs₁⟩ :=
    TopCat.Sheaf.sections_exact_of_left_exact hV hfV s₂.val (congrArg Subtype.val hs₂)
  let s₁' : T.X₁.obj.obj (op ⊤) := s₁
  have hs₁' : T.f.hom.app (op ⊤) s₁' = s₂.val := hs₁
  have hstalk : ∀ x : X,
      Function.Injective ((stalkFunctor (ModuleCat.{u} R) x).map T.f.hom) := fun x ↦ by
    rw [← ModuleCat.mono_iff_injective]
    exact TopCat.Presheaf.stalk_mono_of_mono T.f x
  have hsupp : T.X₁.presheaf.globalSectionSupport s₁' =
      T.X₂.presheaf.globalSectionSupport s₂.val := by
    rw [← hs₁']
    exact (globalSectionSupport_app_eq_of_stalkFunctor_map_injective T.f.hom hstalk s₁').symm
  refine ⟨⟨s₁', ?_⟩, Subtype.ext hs₁'⟩
  rw [mem_familySupportedSubmodule_iff, hsupp]
  exact mem_familySupportedSubmodule_iff.mp s₂.property

/-- For `Φ = ⊤` (all closed subsets), `Γ_⊤(X, F) = ⊤` for module sheaves. -/
@[simp] theorem familySupportedSubmodule_top (F : X.Sheaf (ModuleCat.{u} R)) :
    familySupportedSubmodule R ⊤ F = ⊤ := by ext; simp

/-- For `Φ = ⊥` (`{⊥}`), `Γ_⊥(X, F) = ⊥` for module sheaves. -/
@[simp] theorem familySupportedSubmodule_bot (F : X.Sheaf (ModuleCat.{u} R)) :
    familySupportedSubmodule R ⊥ F = ⊥ := by ext; simp

/-- For the principal family `Φ_{≤ S}`, `Γ_{≤ S}(X, F)` equals `F.supportedSubmodule S ⊤`. -/
@[simp] theorem familySupportedSubmodule_principal (S : Closeds X) (F : X.Sheaf (ModuleCat.{u} R)) :
    familySupportedSubmodule R (FamilyOfSupports.principal S) F = F.supportedSubmodule S ⊤ := by
  ext s
  rw [mem_familySupportedSubmodule_iff, FamilyOfSupports.mem_principal_iff,
    F.mem_supportedSubmodule_top_iff_globalSectionSupport_le]

/-- On a compact space `X`, every global section of a module sheaf has compact closed support. -/
@[simp] theorem compactSupportedSubmodule_eq_top_of_compactSpace [CompactSpace X]
    (F : X.Sheaf (ModuleCat.{u} R)) : compactSupportedSubmodule F = ⊤ := by
  rw [compactSupportedSubmodule, FamilyOfSupports.compact_eq_top_of_compactSpace,
    familySupportedSubmodule_top]

end ModuleCat

end CategoryTheory.Sheaf
