module

public import PaperLib.Order.Lattice.ProperPFilter
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Topology.Sets.Opens

import Mathlib.Topology.MetricSpace.Basic

/-!
# Pointfree Convergence Frames

This module develops pointfree convergence frames `Order.ConvergenceFrame L` on a frame `L`,
adherence operators `adhSet`, `adhFilter`, and `adhElem`, double-negation regularity
`IsDoubleStarRegular`, centeredness `IsCentered`, closed elements `IsClosed`, continuous frame
homomorphisms `IsContinuous` / `ContinuousHom`, the concrete category
`CategoryTheory.ConvergenceFrameCat`, and separation witnesses on `TopologicalSpace.Opens ℝ`.

## Main declarations

- `Order.ConvergenceFrame`, `Order.ConvergenceFrame.ext`, `Order.ConvergenceFrame.lim_mono`:
  convergence frames and monotonicity of limits.
- `Order.ConvergenceFrame.adhSet`, `Order.ConvergenceFrame.adhFilter`,
  `Order.ConvergenceFrame.adhElem`, `Order.ConvergenceFrame.adhFilter_eq_iSup_mesh`,
  `Order.ConvergenceFrame.adhFilter_eq_iSup_le`,
  `Order.ConvergenceFrame.adhFilter_eq_iSup_isMaximal`,
  `Order.ConvergenceFrame.adhFilter_isMaximal`, `Order.ConvergenceFrame.lim_le_adhFilter`,
  `Order.ConvergenceFrame.adhFilter_mono`, `Order.ConvergenceFrame.adhElem_bot`,
  `Order.ConvergenceFrame.adhElem_eq_adhFilter`,
  `Order.ConvergenceFrame.adhElem_eq_iSup_isMaximal`, `Order.ConvergenceFrame.adhElem_mono`:
  adherence operators and maximal-filter formulas.
- `Order.ConvergenceFrame.IsDoubleStarRegular`, `Order.ConvergenceFrame.lim_doubleStar_le`,
  `Order.ConvergenceFrame.isDoubleStarRegular_of_completeBooleanAlgebra`,
  `Order.ConvergenceFrame.IsCentered`, `Order.ConvergenceFrame.IsClosed`,
  `Order.ConvergenceFrame.isClosed_iff_adhElem_le`: regularity, centeredness, and closed elements.
- `Order.ConvergenceFrame.IsContinuous`, `Order.ConvergenceFrame.isContinuous_id`,
  `Order.ConvergenceFrame.IsContinuous.comp`, `Order.ConvergenceFrame.ContinuousHom`,
  `CategoryTheory.ConvergenceFrameCat`: continuous frame homomorphisms and the concrete category
  of convergence frames.
- `Order.ConvergenceFrame.maximalTopFrame`, `Order.ConvergenceFrame.isCentered_maximalTopFrame`,
  `Order.ConvergenceFrame.exists_isCentered_not_isDoubleStarRegular_opens_real`,
  `Order.ConvergenceFrame.exists_not_isDoubleStarRegular_opens_real`,
  `Order.ConvergenceFrame.exists_isDoubleStarRegular_not_isCentered_opens_real`,
  `Order.ConvergenceFrame.exists_not_isCentered_opens_real`: separation witnesses on
  `TopologicalSpace.Opens ℝ`.

## Formalization notes

None.

## References

* Frédéric Mynard, *On (pre)-approach spaces within convergence approach spaces*,
  arXiv:2506.10951 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

section ConvergenceFrameCore

namespace Order

/-- A *convergence frame* consists of a frame `L` together with a monotone limit operator
`lim : Order.ProperPFilter L → L`. -/
structure ConvergenceFrame (L : Type u) [Order.Frame L] where
  /-- Limit element `lim F : L` associated to a proper filter `F`. -/
  lim : Order.ProperPFilter L → L
  /-- Monotonicity of `lim` with respect to filter inclusion `F ≤ G`. -/
  monotone_lim : Monotone lim

namespace ConvergenceFrame

section Basic

variable {L : Type u} [Order.Frame L]

/-- Two `ConvergenceFrame` structures on `L` are equal iff their `lim` maps agree. -/
@[ext] lemma ext {C₁ C₂ : ConvergenceFrame L} (h : ∀ F, C₁.lim F = C₂.lim F) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; exact funext h

/-- Monotonicity of `C.lim` along proper filter inclusion `F ≤ G`. -/
lemma lim_mono (C : ConvergenceFrame L) {F G : Order.ProperPFilter L} (h : F ≤ G) :
    C.lim F ≤ C.lim G := C.monotone_lim h

/-- In any convergence frame `C`, `C.lim F.doubleStar ≤ C.lim F`. -/
lemma lim_doubleStar_le (C : ConvergenceFrame L) (F : Order.ProperPFilter L) :
    C.lim F.doubleStar ≤ C.lim F :=
  C.lim_mono (Order.ProperPFilter.doubleStar_le F)

/-- Set adherence `adhSet C S = ⨆ F # S, C.lim F` for `S : Set L`. -/
def adhSet (C : ConvergenceFrame L) (S : Set L) : L :=
  ⨆ F : Order.ProperPFilter L, ⨆ (_ : F.MeshSet S), C.lim F

/-- Definitional unfolding of `ConvergenceFrame.adhSet`. -/
lemma adhSet_def (C : ConvergenceFrame L) (S : Set L) :
    C.adhSet S = ⨆ F : Order.ProperPFilter L, ⨆ (_ : F.MeshSet S), C.lim F := rfl

/-- Filter adherence `adhFilter C F = adhSet C F` for a proper filter `F`. -/
def adhFilter (C : ConvergenceFrame L) (F : Order.ProperPFilter L) : L := C.adhSet (F : Set L)

/-- Definitional unfolding of `ConvergenceFrame.adhFilter`. -/
lemma adhFilter_def (C : ConvergenceFrame L) (F : Order.ProperPFilter L) :
    C.adhFilter F = C.adhSet (F : Set L) := rfl

/-- Element adherence `adhElem C l = adhSet C {m | l ≤ m}` (with `adhElem ⊥ = ⊥`). -/
def adhElem (C : ConvergenceFrame L) (l : L) : L := C.adhSet {m : L | l ≤ m}

/-- Definitional unfolding of `ConvergenceFrame.adhElem`. -/
lemma adhElem_def (C : ConvergenceFrame L) (l : L) :
    C.adhElem l = C.adhSet {m : L | l ≤ m} := rfl

/-- Characterization of `adhFilter` via meshing proper filters. -/
lemma adhFilter_eq_iSup_mesh (C : ConvergenceFrame L) (F : Order.ProperPFilter L) :
    C.adhFilter F = ⨆ G : Order.ProperPFilter L, ⨆ (_ : G.Mesh F), C.lim G := rfl

/-- Characterization of `adhFilter` as the supremum of limits of finer proper filters `F ≤ G`. -/
theorem adhFilter_eq_iSup_le (C : ConvergenceFrame L) (F : Order.ProperPFilter L) :
    C.adhFilter F = ⨆ G : Order.ProperPFilter L, ⨆ (_ : F ≤ G), C.lim G := by
  rw [adhFilter_eq_iSup_mesh]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun G hG ↦ ?_
    let H := Order.ProperPFilter.supOfMesh hG
    exact (C.lim_mono (Order.ProperPFilter.le_supOfMesh_left hG)).trans
      (le_iSup_of_le H (le_iSup_of_le (Order.ProperPFilter.le_supOfMesh_right hG) le_rfl))
  · refine iSup₂_le fun G hFG ↦ le_iSup_of_le G (le_iSup_of_le ?_ le_rfl)
    exact (Order.ProperPFilter.Mesh_comm G F).mpr (Order.ProperPFilter.Mesh_of_le hFG)

/-- Characterization of `adhFilter` as the supremum of limits of maximal extensions `F ≤ U`. -/
theorem adhFilter_eq_iSup_isMaximal (C : ConvergenceFrame L) (F : Order.ProperPFilter L) :
    C.adhFilter F =
      ⨆ U : Order.ProperPFilter L, ⨆ (_ : U.IsMaximal), ⨆ (_ : F ≤ U), C.lim U := by
  rw [adhFilter_eq_iSup_le]
  refine le_antisymm (iSup₂_le fun G hFG ↦ ?_)
    (iSup₂_le fun U _ ↦ iSup_le fun hFU ↦ le_iSup_of_le U (le_iSup_of_le hFU le_rfl))
  obtain ⟨U, hGU, hU⟩ := G.exists_le_isMaximal
  exact (C.lim_mono hGU).trans
    (le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le (hFG.trans hGU) le_rfl)))

/-- At a maximal proper filter `U`, `C.adhFilter U = C.lim U`. -/
lemma adhFilter_isMaximal (C : ConvergenceFrame L) {U : Order.ProperPFilter L}
    (hU : U.IsMaximal) : C.adhFilter U = C.lim U := by
  rw [adhFilter_eq_iSup_le]
  exact le_antisymm (iSup₂_le fun G hUG ↦ by rw [hU G hUG])
    (le_iSup_of_le U (le_iSup_of_le le_rfl le_rfl))

/-- Every filter limit is bounded above by its filter adherence. -/
lemma lim_le_adhFilter (C : ConvergenceFrame L) (F : Order.ProperPFilter L) :
    C.lim F ≤ C.adhFilter F := by
  rw [adhFilter_eq_iSup_le]; exact le_iSup_of_le F (le_iSup_of_le le_rfl le_rfl)

/-- Antitonicity of `adhFilter`: if `F ≤ G`, then `C.adhFilter G ≤ C.adhFilter F`. -/
lemma adhFilter_mono (C : ConvergenceFrame L) {F G : Order.ProperPFilter L} (h : F ≤ G) :
    C.adhFilter G ≤ C.adhFilter F := by
  rw [adhFilter_eq_iSup_le, adhFilter_eq_iSup_le]
  exact iSup₂_le fun H hGH ↦ le_iSup_of_le H (le_iSup_of_le (h.trans hGH) le_rfl)

/-- Element adherence at `⊥` is `⊥`. -/
@[simp] lemma adhElem_bot (C : ConvergenceFrame L) : C.adhElem ⊥ = ⊥ := by
  rw [adhElem_def, adhSet_def]
  refine le_bot_iff.mp (iSup₂_le fun F hF ↦ ?_)
  obtain ⟨a, ha⟩ := F.nonempty
  exact absurd (hF a ha ⊥ (bot_le : (⊥ : L) ≤ ⊥)) (by simp)

/-- For nonzero `l ≠ ⊥`, element adherence equals adherence of `principal l hl`. -/
lemma adhElem_eq_adhFilter (C : ConvergenceFrame L) {l : L} (hl : l ≠ ⊥) :
    C.adhElem l = C.adhFilter (Order.ProperPFilter.principal l hl) := rfl

/-- Characterization of `adhElem` as the supremum over maximal proper filters containing `l`. -/
theorem adhElem_eq_iSup_isMaximal (C : ConvergenceFrame L) (l : L) :
    C.adhElem l =
      ⨆ U : Order.ProperPFilter L, ⨆ (_ : U.IsMaximal), ⨆ (_ : l ∈ U), C.lim U := by
  by_cases hl : l = ⊥
  · subst hl
    rw [adhElem_bot]
    exact (eq_bot_iff.mpr (iSup_le fun U ↦ iSup_le fun _ ↦
      iSup_le fun hbot ↦ absurd hbot U.bot_notMem)).symm
  · rw [adhElem_eq_adhFilter C hl, adhFilter_eq_iSup_isMaximal]
    simp only [Order.ProperPFilter.principal_le_iff]

/-- Monotonicity of element adherence `adhElem`. -/
lemma adhElem_mono (C : ConvergenceFrame L) {l₁ l₂ : L} (h : l₁ ≤ l₂) :
    C.adhElem l₁ ≤ C.adhElem l₂ := by
  rw [adhElem_eq_iSup_isMaximal, adhElem_eq_iSup_isMaximal]
  refine iSup₂_le fun U hU ↦ iSup_le fun hl₁ ↦ ?_
  exact le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le (U.mem_of_le h hl₁) le_rfl))

/-- A convergence frame `C` is `**`-regular if `C.lim F.doubleStar = C.lim F` for all proper
filters `F`. -/
def IsDoubleStarRegular (C : ConvergenceFrame L) : Prop :=
  ∀ F : Order.ProperPFilter L, C.lim F.doubleStar = C.lim F

/-- Unfolding characterization of `ConvergenceFrame.IsDoubleStarRegular`. -/
lemma isDoubleStarRegular_iff (C : ConvergenceFrame L) :
    C.IsDoubleStarRegular ↔ ∀ F : Order.ProperPFilter L, C.lim F.doubleStar = C.lim F := Iff.rfl

/-- Every convergence frame on a complete Boolean algebra is `**`-regular. -/
lemma isDoubleStarRegular_of_completeBooleanAlgebra {M : Type u} [CompleteBooleanAlgebra M]
    (C : ConvergenceFrame M) : C.IsDoubleStarRegular := by
  intro F
  have hds : F.doubleStar = F := by
    ext x
    rw [Order.ProperPFilter.mem_doubleStar_iff]
    exact ⟨fun ⟨m, hm, hmx⟩ ↦ F.mem_of_le (compl_compl m ▸ hmx) hm,
      fun hx ↦ ⟨x, hx, (compl_compl x).le⟩⟩
  rw [hds]

/-- A convergence frame `C` is centered if `l ≤ C.adhElem l` for all `l : L`. -/
def IsCentered (C : ConvergenceFrame L) : Prop := ∀ l : L, l ≤ C.adhElem l

/-- Unfolding characterization of `ConvergenceFrame.IsCentered`. -/
lemma isCentered_iff (C : ConvergenceFrame L) :
    C.IsCentered ↔ ∀ l : L, l ≤ C.adhElem l := Iff.rfl

/-- An element `l : L` is closed in `C` if `C.lim F ≤ l` whenever `l ∈ F`. -/
def IsClosed (C : ConvergenceFrame L) (l : L) : Prop :=
  ∀ F : Order.ProperPFilter L, l ∈ F → C.lim F ≤ l

/-- Unfolding characterization of `ConvergenceFrame.IsClosed`. -/
lemma isClosed_iff (C : ConvergenceFrame L) (l : L) :
    C.IsClosed l ↔ ∀ F : Order.ProperPFilter L, l ∈ F → C.lim F ≤ l := Iff.rfl

/-- Closedness of `l` is equivalent to `C.adhElem l ≤ l`. -/
lemma isClosed_iff_adhElem_le (C : ConvergenceFrame L) (l : L) :
    C.IsClosed l ↔ C.adhElem l ≤ l := by
  by_cases hl : l = ⊥
  · subst hl
    rw [isClosed_iff, adhElem_bot]
    exact ⟨fun _ ↦ bot_le, fun _ F hbot ↦ absurd hbot F.bot_notMem⟩
  · rw [isClosed_iff, adhElem_eq_adhFilter C hl, adhFilter_eq_iSup_le]
    simp only [Order.ProperPFilter.principal_le_iff]
    exact ⟨fun h ↦ iSup₂_le h,
      fun h F hF ↦ (le_iSup_of_le F (le_iSup (fun _ : l ∈ F ↦ C.lim F) hF)).trans h⟩

end Basic

section Continuity

/-- A frame homomorphism `φ : FrameHom L L'` is convergence-continuous from `C` to `C'` if
`C'.lim F ≤ φ (C.lim (F.comap φ))` for every proper filter `F` on `L'`. -/
def IsContinuous {L : Type u} {L' : Type v} [Order.Frame L] [Order.Frame L']
    (C : ConvergenceFrame L) (C' : ConvergenceFrame L') (φ : FrameHom L L') : Prop :=
  ∀ F : Order.ProperPFilter L', C'.lim F ≤ φ (C.lim (F.comap φ))

/-- Unfolding characterization of `ConvergenceFrame.IsContinuous`. -/
lemma isContinuous_iff {L : Type u} {L' : Type v} [Order.Frame L] [Order.Frame L']
    (C : ConvergenceFrame L) (C' : ConvergenceFrame L') (φ : FrameHom L L') :
    C.IsContinuous C' φ ↔ ∀ F : Order.ProperPFilter L', C'.lim F ≤ φ (C.lim (F.comap φ)) :=
  Iff.rfl

/-- The identity frame homomorphism on `C` is convergence-continuous. -/
lemma isContinuous_id {L : Type u} [Order.Frame L] (C : ConvergenceFrame L) :
    C.IsContinuous C (FrameHom.id L) := fun _ ↦ by simp

/-- Composition of convergence-continuous frame homomorphisms is convergence-continuous. -/
lemma IsContinuous.comp {L : Type u} {L' : Type v} {L'' : Type w}
    [Order.Frame L] [Order.Frame L'] [Order.Frame L'']
    {C : ConvergenceFrame L} {C' : ConvergenceFrame L'} {C'' : ConvergenceFrame L''}
    {ψ : FrameHom L' L''} {φ : FrameHom L L'}
    (hψ : C'.IsContinuous C'' ψ) (hφ : C.IsContinuous C' φ) :
    C.IsContinuous C'' (ψ.comp φ) := fun F ↦ by
  rw [Order.ProperPFilter.comap_comp, FrameHom.comp_apply]
  exact (hψ F).trans (OrderHomClass.mono ψ (hφ (F.comap ψ)))

/-- Bundled continuous frame homomorphism between convergence frames `C₁` and `C₂`. -/
structure ContinuousHom {L₁ : Type u} {L₂ : Type v} [Order.Frame L₁] [Order.Frame L₂]
    (C₁ : ConvergenceFrame L₁) (C₂ : ConvergenceFrame L₂) where
  /-- Underlying frame homomorphism. -/
  toFrameHom : FrameHom L₁ L₂
  /-- Convergence-continuity condition. -/
  continuous' : C₁.IsContinuous C₂ toFrameHom

namespace ContinuousHom

variable {L₁ : Type u} {L₂ : Type v} {L₃ : Type w}
variable [Order.Frame L₁] [Order.Frame L₂] [Order.Frame L₃]
variable {C₁ : ConvergenceFrame L₁} {C₂ : ConvergenceFrame L₂} {C₃ : ConvergenceFrame L₃}

/-- Function coercion of `ContinuousHom C₁ C₂` to `L₁ → L₂`. -/
instance instFunLike : FunLike (ContinuousHom C₁ C₂) L₁ L₂ where
  coe f := f.toFrameHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Frame-homomorphism class instance for `ContinuousHom C₁ C₂`. -/
instance instFrameHomClass : FrameHomClass (ContinuousHom C₁ C₂) L₁ L₂ where
  map_sSup f := map_sSup f.toFrameHom
  map_inf f := map_inf f.toFrameHom
  map_top f := map_top f.toFrameHom

/-- Two continuous frame homomorphisms are equal iff they agree pointwise. -/
@[ext] lemma ext {f g : ContinuousHom C₁ C₂} (h : ∀ x : L₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of `f.toFrameHom` agrees with coercion of `f`. -/
@[simp] lemma coe_toFrameHom (f : ContinuousHom C₁ C₂) : ⇑f.toFrameHom = f := rfl

/-- Coercion of `ContinuousHom.mk φ hφ` is `φ`. -/
@[simp] lemma coe_mk (φ : FrameHom L₁ L₂) (hφ : C₁.IsContinuous C₂ φ) : ⇑(mk φ hφ) = φ := rfl

/-- Extract the continuity proof of a `ContinuousHom`. -/
lemma continuous (f : ContinuousHom C₁ C₂) : C₁.IsContinuous C₂ f.toFrameHom := f.continuous'

/-- Identity continuous frame homomorphism on `C`. -/
def id (C : ConvergenceFrame L₁) : ContinuousHom C C where
  toFrameHom := FrameHom.id L₁
  continuous' := isContinuous_id C

/-- Composition of continuous frame homomorphisms. -/
def comp (g : ContinuousHom C₂ C₃) (f : ContinuousHom C₁ C₂) : ContinuousHom C₁ C₃ where
  toFrameHom := g.toFrameHom.comp f.toFrameHom
  continuous' := g.continuous'.comp f.continuous'

/-- Coercion of the identity continuous frame homomorphism is `id`. -/
@[simp] lemma coe_id (C : ConvergenceFrame L₁) : ⇑(ContinuousHom.id C) = _root_.id := rfl

/-- Coercion of a composition of continuous frame homomorphisms is `g ∘ f`. -/
@[simp] lemma coe_comp (g : ContinuousHom C₂ C₃) (f : ContinuousHom C₁ C₂) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Evaluation of `ContinuousHom.id`. -/
@[simp] lemma id_apply (C : ConvergenceFrame L₁) (x : L₁) : ContinuousHom.id C x = x := rfl

/-- Evaluation of `ContinuousHom.comp`. -/
@[simp] lemma comp_apply (g : ContinuousHom C₂ C₃) (f : ContinuousHom C₁ C₂) (x : L₁) :
    g.comp f x = g (f x) := rfl

/-- Underlying `FrameHom` of `ContinuousHom.id`. -/
@[simp] lemma toFrameHom_id (C : ConvergenceFrame L₁) :
    (ContinuousHom.id C).toFrameHom = FrameHom.id L₁ := rfl

/-- Underlying `FrameHom` of `ContinuousHom.comp`. -/
@[simp] lemma toFrameHom_comp (g : ContinuousHom C₂ C₃) (f : ContinuousHom C₁ C₂) :
    (g.comp f).toFrameHom = g.toFrameHom.comp f.toFrameHom := rfl

end ContinuousHom

end Continuity

end ConvergenceFrame

end Order

namespace CategoryTheory

open Order

/-- Bundled category `ConvergenceFrameCat` of convergence frames and continuous frame
homomorphisms. -/
structure ConvergenceFrameCat where
  /-- Underlying frame type. -/
  carrier : Type u
  /-- Frame structure on the carrier. -/
  [frame : Order.Frame carrier]
  /-- Convergence frame structure on the carrier. -/
  str : ConvergenceFrame carrier

attribute [instance] ConvergenceFrameCat.frame

namespace ConvergenceFrameCat

/-- Type coercion of a `ConvergenceFrameCat` object to its underlying frame carrier. -/
instance instCoeSort : CoeSort ConvergenceFrameCat.{u} (Type u) := ⟨ConvergenceFrameCat.carrier⟩

/-- Construct a `ConvergenceFrameCat` object from a convergence frame. -/
abbrev of {L : Type u} [Order.Frame L] (C : ConvergenceFrame L) : ConvergenceFrameCat.{u} :=
  ⟨L, C⟩

/-- Category instance on `ConvergenceFrameCat`. -/
instance category : Category.{u} ConvergenceFrameCat.{u} where
  Hom C₁ C₂ := ConvergenceFrame.ContinuousHom C₁.str C₂.str
  id C := ConvergenceFrame.ContinuousHom.id C.str
  comp f g := ConvergenceFrame.ContinuousHom.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Concrete category instance for `ConvergenceFrameCat`. -/
instance concreteCategory :
    ConcreteCategory ConvergenceFrameCat.{u}
      (fun C₁ C₂ ↦ ConvergenceFrame.ContinuousHom C₁.str C₂.str) where
  hom f := f
  ofHom f := f

/-- Coercion of the identity morphism in `ConvergenceFrameCat` is `id`. -/
@[simp] lemma coe_id (C : ConvergenceFrameCat.{u}) : ((𝟙 C : C ⟶ C) : C → C) = id := rfl

/-- Coercion of a composition in `ConvergenceFrameCat` is `g ∘ f`. -/
@[simp] lemma coe_comp {C₁ C₂ C₃ : ConvergenceFrameCat.{u}} (f : C₁ ⟶ C₂) (g : C₂ ⟶ C₃) :
    ((f ≫ g : C₁ ⟶ C₃) : C₁ → C₃) = g ∘ f := rfl

/-- Extensionality for morphisms in `ConvergenceFrameCat`. -/
@[ext] lemma hom_ext {C₁ C₂ : ConvergenceFrameCat.{u}} {f g : C₁ ⟶ C₂}
    (h : ∀ x : C₁, f x = g x) : f = g := ConvergenceFrame.ContinuousHom.ext h

end ConvergenceFrameCat

end CategoryTheory

end ConvergenceFrameCore

section SeparationWitnesses

namespace Order.ConvergenceFrame

/-- The convergence frame on `L` sending maximal proper filters to `⊤` and all non-maximal proper
filters to `⊥`. -/
noncomputable def maximalTopFrame (L : Type u) [Order.Frame L] : ConvergenceFrame L where
  lim F := by classical exact if F.IsMaximal then ⊤ else ⊥
  monotone_lim F G hFG := by
    classical
    dsimp only
    split_ifs with hF hG
    · exact le_rfl
    · exact absurd ((hF G hFG) ▸ hF) hG
    · exact bot_le
    · exact le_rfl

/-- `maximalTopFrame L` is always centered. -/
lemma isCentered_maximalTopFrame (L : Type u) [Order.Frame L] :
    (maximalTopFrame L).IsCentered := by
  intro l
  by_cases hl : l = ⊥
  · subst hl; exact bot_le
  · obtain ⟨U, hFU, hU⟩ := (Order.ProperPFilter.principal l hl).exists_le_isMaximal
    have hlU : l ∈ U := Order.ProperPFilter.principal_le_iff.mp hFU
    have hlim : (maximalTopFrame L).lim U = ⊤ := by classical exact ite_eq_left hU
    rw [adhElem_eq_iSup_isMaximal]
    exact le_top.trans (hlim ▸ le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le hlU le_rfl)))

private lemma open_union_doubleCompl_eq :
    (⟨Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2, isOpen_Ioo.union isOpen_Ioo⟩ :
        TopologicalSpace.Opens ℝ)ᶜᶜ = ⟨Set.Ioo (0 : ℝ) 2, isOpen_Ioo⟩ := by
  let U : TopologicalSpace.Opens ℝ :=
    ⟨Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2, isOpen_Ioo.union isOpen_Ioo⟩
  let W : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 2, isOpen_Ioo⟩
  change Uᶜᶜ = W
  refine le_antisymm ?_ ?_
  · intro x hx
    let L' : TopologicalSpace.Opens ℝ := ⟨Set.Iio (0 : ℝ), isOpen_Iio⟩
    let R' : TopologicalSpace.Opens ℝ := ⟨Set.Ioi (2 : ℝ), isOpen_Ioi⟩
    have hdisjL : Disjoint Uᶜᶜ L' := disjoint_compl_compl_left_iff.mpr <|
      (disjoint_iff.mpr <| TopologicalSpace.Opens.ext <| Set.eq_empty_of_forall_notMem
        fun (y : ℝ) ⟨hy0, hyU⟩ ↦ by
          change y < 0 at hy0; change y ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2 at hyU
          rcases hyU with ⟨hy1, _⟩ | ⟨hy2, _⟩ <;> linarith).symm
    have hdisjR : Disjoint Uᶜᶜ R' := disjoint_compl_compl_left_iff.mpr <|
      (disjoint_iff.mpr <| TopologicalSpace.Opens.ext <| Set.eq_empty_of_forall_notMem
        fun (y : ℝ) ⟨hy2, hyU⟩ ↦ by
          change (2 : ℝ) < y at hy2; change y ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2 at hyU
          rcases hyU with ⟨_, hy1⟩ | ⟨_, hy2'⟩ <;> linarith).symm
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Uᶜᶜ.isOpen x hx
    have hx0 : 0 < x := by
      by_contra hle; push Not at hle
      have hpt : x - ε / 2 ∈ Uᶜᶜ ⊓ L' :=
        ⟨hball (by simp only [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hε)]; linarith), by change x - ε / 2 < 0; linarith⟩
      rw [hdisjL.eq_bot] at hpt; exact hpt
    have hx2 : x < 2 := by
      by_contra hle; push Not at hle
      have hpt : x + ε / 2 ∈ Uᶜᶜ ⊓ R' :=
        ⟨hball (by simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hε)]; linarith), by change (2 : ℝ) < x + ε / 2; linarith⟩
      rw [hdisjR.eq_bot] at hpt; exact hpt
    exact ⟨hx0, hx2⟩
  · refine Disjoint.le_compl_right (disjoint_iff.mpr <| TopologicalSpace.Opens.ext <|
      Set.eq_empty_of_forall_notMem fun x ⟨hxW, hxUc⟩ ↦ ?_)
    have hxUc' : x ∈ interior (U : Set ℝ)ᶜ := by
      rwa [← TopologicalSpace.Opens.coe_compl_eq_interior_compl]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxUc'
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact (interior_subset hxUc') (Or.inl ⟨hxW.1, hx1⟩)
    · let δ := min (ε / 2) (1 / 2)
      have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hball_pt : 1 + δ ∈ Metric.ball 1 ε := by
        simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      exact (interior_subset (hball hball_pt))
        (Or.inr ⟨by linarith, by linarith [min_le_right (ε / 2) (1 / 2)]⟩)
    · exact (interior_subset hxUc') (Or.inr ⟨hx1, hxW.2⟩)

/-- Separation witness on `TopologicalSpace.Opens ℝ`: `IsCentered` does not imply
`IsDoubleStarRegular`, using `((0, 1) ∪ (1, 2))ᶜᶜ = (0, 2) ≠ (0, 1) ∪ (1, 2)`. -/
theorem exists_isCentered_not_isDoubleStarRegular_opens_real :
    ∃ C : ConvergenceFrame (TopologicalSpace.Opens ℝ),
      C.IsCentered ∧ ¬ C.IsDoubleStarRegular := by
  let U : TopologicalSpace.Opens ℝ :=
    ⟨Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2, isOpen_Ioo.union isOpen_Ioo⟩
  let W : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 2, isOpen_Ioo⟩
  let C : ConvergenceFrame (TopologicalSpace.Opens ℝ) :=
    { lim := fun F ↦ by classical exact if U ∈ F ∨ F.IsMaximal then ⊤ else ⊥
      monotone_lim := fun F G hFG ↦ by
        classical
        dsimp only
        split_ifs with hF hG
        · exact le_rfl
        · rcases hF with hUF | hmaxF
          · exact absurd (Or.inl (hFG hUF)) hG
          · exact absurd (Or.inr ((hmaxF G hFG) ▸ hmaxF)) hG
        · exact bot_le
        · exact le_rfl }
  refine ⟨C, ?_, fun hreg ↦ ?_⟩
  · intro l
    by_cases hl : l = ⊥
    · subst hl; exact bot_le
    · obtain ⟨M, hFM, hM⟩ := (Order.ProperPFilter.principal l hl).exists_le_isMaximal
      have hlim : C.lim M = ⊤ := by classical exact ite_eq_left (Or.inr hM)
      rw [adhElem_eq_iSup_isMaximal]
      exact le_top.trans (hlim ▸ le_iSup_of_le M (le_iSup_of_le hM
        (le_iSup_of_le (Order.ProperPFilter.principal_le_iff.mp hFM) le_rfl)))
  · have hU : U ≠ ⊥ := fun h ↦ by
      have hm : (1 / 2 : ℝ) ∈ U := Or.inl ⟨by norm_num, by norm_num⟩; rw [h] at hm; exact hm
    have hW : W ≠ ⊥ := fun h ↦ by
      have hm : (1 : ℝ) ∈ W := ⟨by norm_num, by norm_num⟩; rw [h] at hm; exact hm
    let F := Order.ProperPFilter.principal U hU
    have hF_lim : C.lim F = ⊤ := by
      classical exact ite_eq_left (Or.inl (Order.ProperPFilter.mem_principal.mpr le_rfl))
    have hUW : Uᶜᶜ = W := open_union_doubleCompl_eq
    have hds_eq : F.doubleStar = Order.ProperPFilter.principal W hW := by
      rw [Order.ProperPFilter.doubleStar_principal]
      ext V; simp only [Order.ProperPFilter.mem_principal, hUW]
    have hU_notMem : U ∉ F.doubleStar := by
      rw [hds_eq, Order.ProperPFilter.mem_principal]
      intro hWU
      rcases hWU (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ W) with ⟨_, hlt1⟩ | ⟨hgt1, _⟩ <;>
        linarith
    have hnotmax : ¬ F.doubleStar.IsMaximal := fun hmax ↦ by
      let V : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      have hV : V ≠ ⊥ := fun h ↦ by
        have hm : (1 / 2 : ℝ) ∈ V := ⟨by norm_num, by norm_num⟩; rw [h] at hm; exact hm
      have hle : F.doubleStar ≤ Order.ProperPFilter.principal V hV := by
        rw [hds_eq, Order.ProperPFilter.principal_le_principal_iff]
        exact fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
      have hmem : V ∈ F.doubleStar := by
        rw [hmax (Order.ProperPFilter.principal V hV) hle]
        exact Order.ProperPFilter.mem_principal.mpr le_rfl
      rw [hds_eq, Order.ProperPFilter.mem_principal] at hmem
      linarith [(hmem (⟨by norm_num, by norm_num⟩ : (3 / 2 : ℝ) ∈ W)).2]
    have hds_lim : C.lim F.doubleStar = ⊥ := by
      classical exact ite_eq_right (not_or.mpr ⟨hU_notMem, hnotmax⟩)
    have h0 : (0 : ℝ) ∈ (⊤ : TopologicalSpace.Opens ℝ) := trivial
    rw [← (hds_lim.symm.trans ((hreg F).trans hF_lim))] at h0; exact h0

/-- Separation witness on `TopologicalSpace.Opens ℝ`: there exists a `ConvergenceFrame` failing
`IsDoubleStarRegular`. -/
theorem exists_not_isDoubleStarRegular_opens_real :
    ∃ C : ConvergenceFrame (TopologicalSpace.Opens ℝ), ¬ C.IsDoubleStarRegular :=
  let ⟨C, _, h⟩ := exists_isCentered_not_isDoubleStarRegular_opens_real; ⟨C, h⟩

/-- Separation witness on `TopologicalSpace.Opens ℝ`: `IsDoubleStarRegular` does not imply
`IsCentered` (the constant-`⊥` convergence frame). -/
theorem exists_isDoubleStarRegular_not_isCentered_opens_real :
    ∃ C : ConvergenceFrame (TopologicalSpace.Opens ℝ),
      C.IsDoubleStarRegular ∧ ¬ C.IsCentered := by
  let C : ConvergenceFrame (TopologicalSpace.Opens ℝ) :=
    { lim := fun _ ↦ ⊥
      monotone_lim := fun _ _ _ ↦ le_rfl }
  refine ⟨C, fun _ ↦ rfl, fun hc ↦ ?_⟩
  have htop : (⊤ : TopologicalSpace.Opens ℝ) ≤ C.adhElem ⊤ := hc ⊤
  have hadh : C.adhElem ⊤ = ⊥ := by
    rw [adhElem_def, adhSet_def]
    exact le_bot_iff.mp (iSup₂_le fun _ _ ↦ le_rfl)
  rw [hadh] at htop; exact @htop (0 : ℝ) trivial

/-- Separation witness on `TopologicalSpace.Opens ℝ`: there exists a `ConvergenceFrame` failing
`IsCentered`. -/
theorem exists_not_isCentered_opens_real :
    ∃ C : ConvergenceFrame (TopologicalSpace.Opens ℝ), ¬ C.IsCentered :=
  let ⟨C, _, h⟩ := exists_isDoubleStarRegular_not_isCentered_opens_real; ⟨C, h⟩

end Order.ConvergenceFrame

end SeparationWitnesses
