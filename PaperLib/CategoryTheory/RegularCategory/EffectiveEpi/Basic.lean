module

public import PaperLib.CategoryTheory.MorphismProperty.StrongEpiMono
public import Mathlib.CategoryTheory.Sites.Coherent.Basic
public import TauCeti.CategoryTheory.Action.Basic

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Sites.Coherent.RegularTopology
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.EffectiveEpi.Action
import TauCeti.CategoryTheory.EffectiveEpi.Types

/-!
# Effective Epimorphisms, Effective Monomorphisms, and Hierarchy Separation

This module develops the morphism-property and duality theory of effective epimorphisms
(`EffectiveEpi`, `PaperLib.CategoryTheory.MorphismProperty.effectiveEpimorphisms`) and effective
monomorphisms (`PaperLib.CategoryTheory.EffectiveMono`,
`PaperLib.CategoryTheory.MorphismProperty.effectiveMonomorphisms`), establishes closure, retract,
pushout/pullback, coproduct/product, cancellation, multiplicative, lattice, and family lemmas,
specializes single-morphism criteria to types and `G`-sets, and proves sharp separation theorems
across all four steps of the epimorphism hierarchy.

## Main declarations
- `PaperLib.CategoryTheory.EffectiveMonoStruct`, `PaperLib.CategoryTheory.EffectiveMono`,
  `PaperLib.CategoryTheory.EffectiveMono.getStruct`, `PaperLib.CategoryTheory.EffectiveMono.lift`,
  `PaperLib.CategoryTheory.EffectiveMono.fac`, `PaperLib.CategoryTheory.EffectiveMono.uniq`,
  `PaperLib.CategoryTheory.isRegularMono_iff_effectiveMono`: joint-equalizer characterization of
  effective monomorphisms and agreement with `IsRegularMono` under cokernel pairs.
- `PaperLib.CategoryTheory.MorphismProperty.effectiveEpimorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.effectiveMonomorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.IsStableUnderProducts`: morphism properties of
  effective epimorphisms and monomorphisms and universe-polymorphic product stability.
- `PaperLib.CategoryTheory.EffectiveEpiStruct.op`,
  `PaperLib.CategoryTheory.EffectiveEpiStruct.unop`,
  `PaperLib.CategoryTheory.EffectiveMonoStruct.op`,
  `PaperLib.CategoryTheory.EffectiveMonoStruct.unop`,
  `PaperLib.CategoryTheory.effectiveMono_op_iff`, `PaperLib.CategoryTheory.effectiveEpi_op_iff`,
  `PaperLib.CategoryTheory.effectiveMono_unop_iff`,
  `PaperLib.CategoryTheory.effectiveEpi_unop_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.effectiveEpimorphisms_op`,
  `PaperLib.CategoryTheory.MorphismProperty.effectiveMonomorphisms_op`: opposite-category duality.
- `PaperLib.CategoryTheory.RetractArrow.effectiveEpi`,
  `PaperLib.CategoryTheory.RetractArrow.effectiveMono`,
  `PaperLib.CategoryTheory.EffectiveEpi.of_arrowIso`,
  `PaperLib.CategoryTheory.effectiveEpi_iff_of_arrowIso`,
  `PaperLib.CategoryTheory.IsPushout.effectiveEpi`,
  `PaperLib.CategoryTheory.IsPullback.effectiveMono`,
  `PaperLib.CategoryTheory.effectiveEpiFamily_of_isEmpty_iff_isInitial`,
  `PaperLib.CategoryTheory.EffectiveEpiFamily.surjective_reindex`,
  `PaperLib.CategoryTheory.EffectiveEpiFamily.of_surjective_reindex`,
  `PaperLib.CategoryTheory.effectiveEpiFamily_reindex_iff_of_surjective`,
  `PaperLib.CategoryTheory.EffectiveEpiFamily.of_subfamily_factors`: stability, lattice, and family
  theorems.
- `PaperLib.CategoryTheory.Types.effectiveEpi_iff_surjective`,
  `PaperLib.Action.effectiveEpi_iff_surjective`,
  `PaperLib.CategoryTheory.exists_epi_not_strongEpi`,
  `PaperLib.CategoryTheory.exists_strongEpi_not_effectiveEpi`,
  `PaperLib.CategoryTheory.exists_effectiveEpi_not_isRegularEpi`,
  `PaperLib.CategoryTheory.exists_isRegularEpi_not_isSplitEpi`: surjectivity criteria and hierarchy
  separations.

## References

* George Janelidze, Manuela Sobral, *Strict monadic topology II: descent for closure spaces*,
  arXiv:2310.16636 (2023) (source licensed under CC0 1.0).
-/

public section

universe w v u

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits Opposite

section EffectiveMonoAndDuality

variable {C : Type*} [Category* C]

/-- Data exhibiting `f : X ⟶ Y` as an effective monomorphism (joint equalizer of all pairs
`g₁ g₂ : Y ⟶ Z` with `f ≫ g₁ = f ≫ g₂`). -/
structure EffectiveMonoStruct {X Y : C} (f : X ⟶ Y) where
  /-- Lift a morphism `e : W ⟶ Y` equalizing every pair equalized by `f`. -/
  lift : ∀ {W : C} (e : W ⟶ Y),
    (∀ {Z : C} (g₁ g₂ : Y ⟶ Z), f ≫ g₁ = f ≫ g₂ → e ≫ g₁ = e ≫ g₂) → (W ⟶ X)
  /-- `lift e h` followed by `f` recovers `e`. -/
  fac : ∀ {W : C} (e : W ⟶ Y)
    (h : ∀ {Z : C} (g₁ g₂ : Y ⟶ Z), f ≫ g₁ = f ≫ g₂ → e ≫ g₁ = e ≫ g₂),
    lift e h ≫ f = e
  /-- `lift e h` is the unique morphism `W ⟶ X` factoring `e` through `f`. -/
  uniq : ∀ {W : C} (e : W ⟶ Y)
    (h : ∀ {Z : C} (g₁ g₂ : Y ⟶ Z), f ≫ g₁ = f ≫ g₂ → e ≫ g₁ = e ≫ g₂)
    (m : W ⟶ X), m ≫ f = e → m = lift e h

/-- A morphism `f : X ⟶ Y` is an effective monomorphism if `EffectiveMonoStruct f` is nonempty. -/
class EffectiveMono {X Y : C} (f : X ⟶ Y) : Prop where
  /-- Existence of an `EffectiveMonoStruct` witnessing `EffectiveMono f`. -/
  effectiveMono : Nonempty (EffectiveMonoStruct f)

/-- A chosen `EffectiveMonoStruct` associated to an effective monomorphism `f`. -/
@[expose] noncomputable def EffectiveMono.getStruct {X Y : C} (f : X ⟶ Y) [EffectiveMono f] :
    EffectiveMonoStruct f :=
  EffectiveMono.effectiveMono.some

/-- Lift a compatible morphism `e : W ⟶ Y` along an effective monomorphism `f : X ⟶ Y`. -/
@[expose] noncomputable def EffectiveMono.lift {X Y W : C} (f : X ⟶ Y) [EffectiveMono f]
    (e : W ⟶ Y) (h : ∀ {Z : C} (g₁ g₂ : Y ⟶ Z), f ≫ g₁ = f ≫ g₂ → e ≫ g₁ = e ≫ g₂) :
    W ⟶ X :=
  (EffectiveMono.getStruct f).lift e h

/-- `EffectiveMono.lift f e h` followed by `f` recovers `e`. -/
@[reassoc (attr := simp)]
lemma EffectiveMono.fac {X Y W : C} (f : X ⟶ Y) [EffectiveMono f]
    (e : W ⟶ Y) (h : ∀ {Z : C} (g₁ g₂ : Y ⟶ Z), f ≫ g₁ = f ≫ g₂ → e ≫ g₁ = e ≫ g₂) :
    EffectiveMono.lift f e h ≫ f = e := (EffectiveMono.getStruct f).fac e h

/-- Uniqueness of the lift `EffectiveMono.lift f e h` along an effective monomorphism `f`. -/
lemma EffectiveMono.uniq {X Y W : C} (f : X ⟶ Y) [EffectiveMono f]
    (e : W ⟶ Y) (h : ∀ {Z : C} (g₁ g₂ : Y ⟶ Z), f ≫ g₁ = f ≫ g₂ → e ≫ g₁ = e ≫ g₂)
    (m : W ⟶ X) (hm : m ≫ f = e) :
    m = EffectiveMono.lift f e h :=
  (EffectiveMono.getStruct f).uniq e h m hm

/-- An `EffectiveEpiStruct` on `f : Y ⟶ X` in `C` induces an `EffectiveMonoStruct` on `f.op`. -/
@[expose] def EffectiveEpiStruct.op {X Y : C} {f : Y ⟶ X} (hf : EffectiveEpiStruct f) :
    EffectiveMonoStruct f.op where
  lift e h := (hf.desc e.unop fun g₁ g₂ hg ↦
    Quiver.Hom.op_inj (h g₁.op g₂.op (Quiver.Hom.unop_inj hg))).op
  fac e h := Quiver.Hom.unop_inj (hf.fac e.unop
    fun g₁ g₂ hg ↦ Quiver.Hom.op_inj (h g₁.op g₂.op (Quiver.Hom.unop_inj hg)))
  uniq e h m hm := Quiver.Hom.unop_inj (hf.uniq e.unop
    (fun g₁ g₂ hg ↦ Quiver.Hom.op_inj (h g₁.op g₂.op (Quiver.Hom.unop_inj hg)))
    m.unop (Quiver.Hom.op_inj hm))

/-- An `EffectiveEpiStruct` on `f : Y ⟶ X` in `Cᵒᵖ` induces an `EffectiveMonoStruct` on `f.unop`. -/
@[expose] def EffectiveEpiStruct.unop {X Y : Cᵒᵖ} {f : Y ⟶ X} (hf : EffectiveEpiStruct f) :
    EffectiveMonoStruct f.unop where
  lift e h := (hf.desc e.op fun g₁ g₂ hg ↦
    Quiver.Hom.unop_inj (h g₁.unop g₂.unop (Quiver.Hom.op_inj hg))).unop
  fac e h := Quiver.Hom.op_inj (hf.fac e.op
    fun g₁ g₂ hg ↦ Quiver.Hom.unop_inj (h g₁.unop g₂.unop (Quiver.Hom.op_inj hg)))
  uniq e h m hm := Quiver.Hom.op_inj (hf.uniq e.op
    (fun g₁ g₂ hg ↦ Quiver.Hom.unop_inj (h g₁.unop g₂.unop (Quiver.Hom.op_inj hg)))
    m.op (Quiver.Hom.unop_inj hm))

/-- An `EffectiveMonoStruct` on `f : X ⟶ Y` in `C` induces an `EffectiveEpiStruct` on `f.op`. -/
@[expose] def EffectiveMonoStruct.op {X Y : C} {f : X ⟶ Y} (hf : EffectiveMonoStruct f) :
    EffectiveEpiStruct f.op where
  desc e h := (hf.lift e.unop fun g₁ g₂ hg ↦
    Quiver.Hom.op_inj (h g₁.op g₂.op (Quiver.Hom.unop_inj hg))).op
  fac e h := Quiver.Hom.unop_inj (hf.fac e.unop
    fun g₁ g₂ hg ↦ Quiver.Hom.op_inj (h g₁.op g₂.op (Quiver.Hom.unop_inj hg)))
  uniq e h m hm := Quiver.Hom.unop_inj (hf.uniq e.unop
    (fun g₁ g₂ hg ↦ Quiver.Hom.op_inj (h g₁.op g₂.op (Quiver.Hom.unop_inj hg)))
    m.unop (Quiver.Hom.op_inj hm))

/-- An `EffectiveMonoStruct` on `f : X ⟶ Y` in `Cᵒᵖ` induces an `EffectiveEpiStruct` on `f.unop`. -/
@[expose] def EffectiveMonoStruct.unop {X Y : Cᵒᵖ} {f : X ⟶ Y} (hf : EffectiveMonoStruct f) :
    EffectiveEpiStruct f.unop where
  desc e h := (hf.lift e.op fun g₁ g₂ hg ↦
    Quiver.Hom.unop_inj (h g₁.unop g₂.unop (Quiver.Hom.op_inj hg))).unop
  fac e h := Quiver.Hom.op_inj (hf.fac e.op
    fun g₁ g₂ hg ↦ Quiver.Hom.unop_inj (h g₁.unop g₂.unop (Quiver.Hom.op_inj hg)))
  uniq e h m hm := Quiver.Hom.op_inj (hf.uniq e.op
    (fun g₁ g₂ hg ↦ Quiver.Hom.unop_inj (h g₁.unop g₂.unop (Quiver.Hom.op_inj hg)))
    m.op (Quiver.Hom.unop_inj hm))

/-- `f.op` in `Cᵒᵖ` is an effective monomorphism if and only if `f` in `C` is an effective epi. -/
@[grind =] theorem effectiveMono_op_iff {X Y : C} (f : Y ⟶ X) :
    EffectiveMono f.op ↔ EffectiveEpi f :=
  ⟨fun ⟨⟨s⟩⟩ ↦ ⟨⟨EffectiveMonoStruct.unop s⟩⟩, fun ⟨⟨s⟩⟩ ↦ ⟨⟨EffectiveEpiStruct.op s⟩⟩⟩

/-- `f.op` in `Cᵒᵖ` is an effective epimorphism if and only if `f` in `C` is an effective mono. -/
@[grind =] theorem effectiveEpi_op_iff {X Y : C} (f : X ⟶ Y) :
    EffectiveEpi f.op ↔ EffectiveMono f :=
  ⟨fun ⟨⟨s⟩⟩ ↦ ⟨⟨EffectiveEpiStruct.unop s⟩⟩, fun ⟨⟨s⟩⟩ ↦ ⟨⟨EffectiveMonoStruct.op s⟩⟩⟩

/-- `f.unop` in `C` is an effective monomorphism if and only if `f` in `Cᵒᵖ` is an effective epi. -/
@[grind =] theorem effectiveMono_unop_iff {X Y : Cᵒᵖ} (f : Y ⟶ X) :
    EffectiveMono f.unop ↔ EffectiveEpi f :=
  ⟨fun ⟨⟨s⟩⟩ ↦ ⟨⟨EffectiveMonoStruct.op s⟩⟩, fun ⟨⟨s⟩⟩ ↦ ⟨⟨EffectiveEpiStruct.unop s⟩⟩⟩

/-- `f.unop` in `C` is an effective epimorphism if and only if `f` in `Cᵒᵖ` is an effective mono. -/
@[grind =] theorem effectiveEpi_unop_iff {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    EffectiveEpi f.unop ↔ EffectiveMono f :=
  ⟨fun ⟨⟨s⟩⟩ ↦ ⟨⟨EffectiveEpiStruct.op s⟩⟩, fun ⟨⟨s⟩⟩ ↦ ⟨⟨EffectiveMonoStruct.unop s⟩⟩⟩

/-- Typeclass instance transferring `EffectiveEpi f` to `EffectiveMono f.op`. -/
instance instEffectiveMonoOp {X Y : C} (f : Y ⟶ X) [hf : EffectiveEpi f] : EffectiveMono f.op :=
  (effectiveMono_op_iff f).mpr hf

/-- Typeclass instance transferring `EffectiveMono f` to `EffectiveEpi f.op`. -/
scoped instance instEffectiveEpiOp {X Y : C} (f : X ⟶ Y) [hf : EffectiveMono f] :
    EffectiveEpi f.op :=
  (effectiveEpi_op_iff f).mpr hf

/-- Typeclass instance transferring `EffectiveEpi f` in `Cᵒᵖ` to `EffectiveMono f.unop` in `C`. -/
instance instEffectiveMonoUnop {X Y : Cᵒᵖ} (f : Y ⟶ X) [hf : EffectiveEpi f] :
    EffectiveMono f.unop := (effectiveMono_unop_iff f).mpr hf

/-- Typeclass instance transferring `EffectiveMono f` in `Cᵒᵖ` to `EffectiveEpi f.unop` in `C`. -/
scoped instance instEffectiveEpiUnop {X Y : Cᵒᵖ} (f : X ⟶ Y) [hf : EffectiveMono f] :
    EffectiveEpi f.unop := (effectiveEpi_unop_iff f).mpr hf

/-- Every effective monomorphism is a monomorphism. -/
scoped instance instMonoOfEffectiveMono {X Y : C} (f : X ⟶ Y) [EffectiveMono f] : Mono f where
  right_cancellation m₁ m₂ h := by
    rw [show m₂ = EffectiveMono.lift f (m₂ ≫ f)
      (fun _ _ hg ↦ by simp [assoc, hg]) from EffectiveMono.uniq _ _ _ _ rfl]
    exact EffectiveMono.uniq _ _ _ _ h

/-- Every effective monomorphism is a strong monomorphism. -/
scoped instance (priority := 100) instStrongMonoOfEffectiveMono {X Y : C} (f : X ⟶ Y)
    [EffectiveMono f] : StrongMono f :=
  (strongEpi_of_effectiveEpi f.op).unop

/-- Explicit `EffectiveMonoStruct` on any isomorphism. -/
@[expose] noncomputable def effectiveMonoStructOfIsIso {X Y : C} (f : X ⟶ Y) [IsIso f] :
    EffectiveMonoStruct f :=
  EffectiveEpiStruct.unop (effectiveEpiStructOfIsIso f.op)

/-- Every isomorphism is an effective monomorphism. -/
instance instEffectiveMonoOfIsIso {X Y : C} (f : X ⟶ Y) [IsIso f] : EffectiveMono f :=
  ⟨⟨effectiveMonoStructOfIsIso f⟩⟩

/-- Explicit `EffectiveMonoStruct` on any regular monomorphism. -/
@[expose] def effectiveMonoStructOfRegularMono {X Y : C} {f : X ⟶ Y} (hf : RegularMono f) :
    EffectiveMonoStruct f where
  lift _ h := Fork.IsLimit.lift hf.isLimit _ (h _ _ hf.w)
  fac _ _ := Fork.IsLimit.lift_ι' hf.isLimit _ _
  uniq _ _ _ hm := Fork.IsLimit.hom_ext hf.isLimit
    (hm.trans (Fork.IsLimit.lift_ι' _ _ _).symm)

/-- Every `RegularMono` structure induces `EffectiveMono`. -/
lemma RegularMono.effectiveMono {X Y : C} {f : X ⟶ Y} (h : RegularMono f) : EffectiveMono f :=
  ⟨⟨effectiveMonoStructOfRegularMono h⟩⟩

namespace IsRegularMono

/-- Every regular monomorphism is an effective monomorphism. -/
instance (priority := 100) instEffectiveMono {X Y : C} (f : X ⟶ Y) [IsRegularMono f] :
    EffectiveMono f :=
  RegularMono.effectiveMono (_root_.CategoryTheory.IsRegularMono.getStruct f)

end IsRegularMono

namespace IsSplitMono

/-- Every split monomorphism is an effective monomorphism. -/
instance instEffectiveMono {X Y : C} (f : X ⟶ Y) [IsSplitMono f] : EffectiveMono f :=
  inferInstance

end IsSplitMono

/-- Given a cokernel pair `PushoutCocone f f` of an effective monomorphism `f : X ⟶ Y`, the induced
fork is an equalizer. -/
@[expose] noncomputable def isLimitForkOfEffectiveMono {X Y : C} (f : X ⟶ Y) [EffectiveMono f]
    (c : PushoutCocone f f) (hc : IsColimit c) :
    IsLimit (Fork.ofι f c.condition) :=
  Fork.IsLimit.mk _
    (fun s ↦ EffectiveMono.lift f s.ι fun g₁ g₂ hg ↦ by
      rw [← PushoutCocone.IsColimit.inl_desc hc g₁ g₂ hg, ← assoc, s.condition, assoc,
        PushoutCocone.IsColimit.inr_desc])
    (fun s ↦ EffectiveMono.fac f s.ι _)
    (fun s m hm ↦ EffectiveMono.uniq f s.ι _ m hm)

/-- An effective monomorphism admitting a cokernel pair `HasPushout f f` is a regular
monomorphism. -/
@[expose] noncomputable def regularMonoOfEffectiveMono {X Y : C} (f : X ⟶ Y) [HasPushout f f]
    [EffectiveMono f] : RegularMono f :=
  { Z := pushout f f, left := pushout.inl f f, right := pushout.inr f f
    w := pushout.condition, isLimit := isLimitForkOfEffectiveMono f _ (pushout.isColimit _ _) }

/-- In the presence of `HasPushout f f`, every effective monomorphism is a regular monomorphism. -/
scoped instance instIsRegularMonoOfEffectiveMono {X Y : C} (f : X ⟶ Y) [HasPushout f f]
    [EffectiveMono f] : IsRegularMono f :=
  isRegularMono_of_regularMono (regularMonoOfEffectiveMono f)

/-- Whenever `f` admits a cokernel pair `HasPushout f f`, `f` is a regular monomorphism if and only
if `f` is an effective monomorphism. -/
theorem isRegularMono_iff_effectiveMono {X Y : C} (f : X ⟶ Y) [HasPushout f f] :
    IsRegularMono f ↔ EffectiveMono f :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- Left cancellation of effective monomorphisms along monomorphisms: if `f ≫ g` is an effective
monomorphism and `g` is a monomorphism, then `f` is an effective monomorphism. -/
theorem effectiveMono_of_effectiveMono_mono_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Mono g] [EffectiveMono (f ≫ g)] : EffectiveMono f := by
  have : EffectiveEpi (g.op ≫ f.op) := by rw [← op_comp]; infer_instance
  exact (effectiveEpi_op_iff f).mp (effectiveEpi_of_effectiveEpi_epi_comp f.op g.op)

end EffectiveMonoAndDuality

section RetractsPushoutsAndFamilies

variable {C : Type*} [Category* C]

/-- Effective epimorphisms are closed under retracts in `Arrow C`. -/
theorem RetractArrow.effectiveEpi {A B C' D' : C} {f : A ⟶ B} {g : C' ⟶ D'}
    (h : RetractArrow f g) [EffectiveEpi g] : EffectiveEpi f := by
  have hcompat : ∀ {W : C} (e : A ⟶ W),
      (∀ {Z : C} (g₁ g₂ : Z ⟶ A), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e) →
      ∀ {Z : C} (g₁ g₂ : Z ⟶ C'), g₁ ≫ g = g₂ ≫ g → g₁ ≫ (h.r.left ≫ e) = g₂ ≫ (h.r.left ≫ e) := by
    intro W e he Z g₁ g₂ hg
    have hg' : (g₁ ≫ h.r.left) ≫ f = (g₂ ≫ h.r.left) ≫ f := by
      simpa only [assoc, h.r_w] using congrArg (· ≫ h.r.right) hg
    simpa only [assoc] using he (g₁ ≫ h.r.left) (g₂ ≫ h.r.left) hg'
  refine ⟨⟨{
    desc := fun {W} e he ↦ h.i.right ≫ EffectiveEpi.desc g (h.r.left ≫ e) (hcompat e he)
    fac := fun {W} e _ ↦ by
      rw [← assoc, ← h.i_w, assoc, EffectiveEpi.fac, ← assoc, h.retract_left, id_comp]
    uniq := fun {W} e he m hm ↦ by
      have hm' : g ≫ (h.r.right ≫ m) = h.r.left ≫ e := by
        rw [← assoc, ← h.r_w, assoc, hm]
      have hdesc := EffectiveEpi.uniq g (h.r.left ≫ e) (hcompat e he) (h.r.right ≫ m) hm'
      rw [← id_comp m, ← h.retract_right, assoc, hdesc] }⟩⟩

/-- Effective monomorphisms are closed under retracts in `Arrow C`. -/
theorem RetractArrow.effectiveMono {A B C' D' : C} {f : A ⟶ B} {g : C' ⟶ D'}
    (h : RetractArrow f g) [EffectiveMono g] : EffectiveMono f :=
  (effectiveEpi_op_iff f).mp (RetractArrow.effectiveEpi h.op)

/-- Effective epimorphisms are preserved along isomorphisms in `Arrow C`. -/
theorem EffectiveEpi.of_arrowIso {A B C' D' : C} {f : A ⟶ B} {g : C' ⟶ D'}
    (e : Arrow.mk f ≅ Arrow.mk g) [EffectiveEpi f] : EffectiveEpi g :=
  RetractArrow.effectiveEpi e.symm.retract

/-- Isomorphic arrows in `Arrow C` are simultaneously effective epimorphisms. -/
theorem effectiveEpi_iff_of_arrowIso {A B C' D' : C} {f : A ⟶ B} {g : C' ⟶ D'}
    (e : Arrow.mk f ≅ Arrow.mk g) : EffectiveEpi f ↔ EffectiveEpi g :=
  ⟨fun _ ↦ EffectiveEpi.of_arrowIso e, fun _ ↦ EffectiveEpi.of_arrowIso e.symm⟩

/-- Effective monomorphisms are preserved along isomorphisms in `Arrow C`. -/
theorem EffectiveMono.of_arrowIso {A B C' D' : C} {f : A ⟶ B} {g : C' ⟶ D'}
    (e : Arrow.mk f ≅ Arrow.mk g) [EffectiveMono f] : EffectiveMono g :=
  RetractArrow.effectiveMono e.symm.retract

/-- Isomorphic arrows in `Arrow C` are simultaneously effective monomorphisms. -/
theorem effectiveMono_iff_of_arrowIso {A B C' D' : C} {f : A ⟶ B} {g : C' ⟶ D'}
    (e : Arrow.mk f ≅ Arrow.mk g) : EffectiveMono f ↔ EffectiveMono g :=
  ⟨fun _ ↦ EffectiveMono.of_arrowIso e, fun _ ↦ EffectiveMono.of_arrowIso e.symm⟩

/-- Effective epimorphisms are stable under cobase change along pushout squares (`inl` leg). -/
theorem IsPushout.effectiveEpi {X Y Z W : C} {s : X ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ W} {t : Y ⟶ W}
    (h : IsPushout s f g t) [EffectiveEpi f] : EffectiveEpi g := by
  have hcompat : ∀ {V : C} (e : Z ⟶ V),
      (∀ {U : C} (g₁ g₂ : U ⟶ Z), g₁ ≫ g = g₂ ≫ g → g₁ ≫ e = g₂ ≫ e) →
      ∀ {U : C} (u₁ u₂ : U ⟶ X), u₁ ≫ f = u₂ ≫ f → u₁ ≫ (s ≫ e) = u₂ ≫ (s ≫ e) := by
    intro V e he U u₁ u₂ hu
    have hw : (u₁ ≫ s) ≫ g = (u₂ ≫ s) ≫ g := by
      rw [assoc, assoc, h.w, ← assoc, hu, assoc]
    simpa only [assoc] using he (u₁ ≫ s) (u₂ ≫ s) hw
  refine ⟨⟨{
    desc := fun {V} e he ↦ h.desc e
      (EffectiveEpi.desc f (s ≫ e) (hcompat e he))
      (EffectiveEpi.fac f (s ≫ e) (hcompat e he)).symm
    fac := fun {V} e _ ↦ h.inl_desc _ _ _
    uniq := fun {V} e he m hm ↦ h.hom_ext
      (hm.trans (h.inl_desc _ _ _).symm)
      ((EffectiveEpi.uniq f (s ≫ e) (hcompat e he) (t ≫ m)
        (by rw [← assoc, ← h.w, assoc, hm])).trans (h.inr_desc _ _ _).symm) }⟩⟩

/-- Effective epimorphisms are stable under cobase change along pushout squares (`inr` leg). -/
theorem IsPushout.effectiveEpi_inl {X Y Z W : C} {f : X ⟶ Y} {s : X ⟶ Z} {t : Y ⟶ W} {g : Z ⟶ W}
    (h : IsPushout f s t g) [EffectiveEpi f] : EffectiveEpi g :=
  IsPushout.effectiveEpi h.flip

/-- Effective monomorphisms are stable under base change along pullback squares (`snd` leg). -/
theorem IsPullback.effectiveMono {X Y Z W : C} {s : X ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ W} {t : Y ⟶ W}
    (h : IsPullback s f g t) [EffectiveMono g] : EffectiveMono f :=
  (effectiveEpi_op_iff f).mp (IsPushout.effectiveEpi h.op)

/-- Effective monomorphisms are stable under base change along pullback squares (`fst` leg). -/
theorem IsPullback.effectiveMono_snd {X Y Z W : C} {f : X ⟶ Z} {s : X ⟶ Y} {g : Z ⟶ W} {t : Y ⟶ W}
    (h : IsPullback f s g t) [EffectiveMono t] : EffectiveMono f :=
  IsPullback.effectiveMono h.flip

/-- An empty family of morphisms into `B` is an `EffectiveEpiFamily` if and only if `B` is an
initial object. -/
theorem effectiveEpiFamily_of_isEmpty_iff_isInitial {α : Type*} [IsEmpty α] {B : C}
    (X : α → C) (π : (a : α) → X a ⟶ B) :
    EffectiveEpiFamily X π ↔ Nonempty (IsInitial B) :=
  ⟨fun _ ↦ ⟨IsInitial.ofUniqueHom
    (fun _ ↦ EffectiveEpiFamily.desc X π (fun a ↦ isEmptyElim a) (fun a₁ ↦ isEmptyElim a₁))
    (fun _ m ↦ EffectiveEpiFamily.uniq X π (fun a ↦ isEmptyElim a)
      (fun a₁ ↦ isEmptyElim a₁) m (fun a ↦ isEmptyElim a))⟩,
   fun ⟨hB⟩ ↦ ⟨⟨{
    desc := fun _ _ ↦ hB.to _
    fac := fun _ _ a ↦ isEmptyElim a
    uniq := fun _ _ m _ ↦ hB.hom_ext m _ }⟩⟩⟩

/-- Descending effectiveness from a surjectively reindexed family `π ∘ e` back to `π`. -/
theorem EffectiveEpiFamily.of_surjective_reindex {B : C} {α α' : Type*}
    (X : α → C) (π : (a : α) → X a ⟶ B) {e : α' → α} (he : Function.Surjective e)
    [EffectiveEpiFamily (fun a' ↦ X (e a')) (fun a' ↦ π (e a'))] :
    EffectiveEpiFamily X π :=
  ⟨⟨{
    desc := fun φ hφ ↦ EffectiveEpiFamily.desc
      (fun a' ↦ X (e a')) (fun a' ↦ π (e a')) (fun a' ↦ φ (e a'))
      (fun a₁' a₂' g₁ g₂ hg ↦ hφ (e a₁') (e a₂') g₁ g₂ hg)
    fac := fun φ _ a ↦ by
      obtain ⟨a', rfl⟩ := he a
      exact EffectiveEpiFamily.fac
        (fun b' ↦ X (e b')) (fun b' ↦ π (e b')) (fun b' ↦ φ (e b')) _ a'
    uniq := fun φ _ m hm ↦ EffectiveEpiFamily.uniq
      (fun b' ↦ X (e b')) (fun b' ↦ π (e b')) (fun b' ↦ φ (e b')) _ m
      (fun a' ↦ hm (e a')) }⟩⟩

/-- Adjoining morphisms that factor through an effective epimorphic subfamily preserves
`EffectiveEpiFamily`: if `π₀ : (i : β) → Y i ⟶ B` is effective epimorphic, embeds into `π` via
`j : β → α` and `u : ∀ i, Y i ⟶ X (j i)` with `u i ≫ π (j i) = π₀ i`, and every `π a` factors
through some `π₀ (k a)` via `v a : X a ⟶ Y (k a)`, then `π` is an effective epimorphic family. -/
theorem EffectiveEpiFamily.of_subfamily_factors {B : C} {α β : Type*}
    (X : α → C) (π : (a : α) → X a ⟶ B)
    (Y : β → C) (π₀ : (i : β) → Y i ⟶ B) [EffectiveEpiFamily Y π₀]
    (j : β → α) (u : ∀ i, Y i ⟶ X (j i)) (hu : ∀ i, u i ≫ π (j i) = π₀ i)
    (k : α → β) (v : ∀ a, X a ⟶ Y (k a)) (hv : ∀ a, v a ≫ π₀ (k a) = π a) :
    EffectiveEpiFamily X π := by
  have hcompat : ∀ {W : C} (e : (a : α) → X a ⟶ W),
      (∀ {Z : C} (a₁ a₂ : α) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂),
        g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂) →
      ∀ {Z : C} (i₁ i₂ : β) (g₁ : Z ⟶ Y i₁) (g₂ : Z ⟶ Y i₂),
        g₁ ≫ π₀ i₁ = g₂ ≫ π₀ i₂ → g₁ ≫ (u i₁ ≫ e (j i₁)) = g₂ ≫ (u i₂ ≫ e (j i₂)) := by
    intro W e he Z i₁ i₂ g₁ g₂ hg
    simpa only [assoc] using he (j i₁) (j i₂) (g₁ ≫ u i₁) (g₂ ≫ u i₂)
      (by simp only [assoc, hu, hg])
  refine ⟨⟨{
    desc := fun {W} e he ↦
      EffectiveEpiFamily.desc Y π₀ (fun i ↦ u i ≫ e (j i)) (hcompat e he)
    fac := fun {W} e he a ↦ by
      rw [← hv a, assoc, EffectiveEpiFamily.fac, ← assoc]
      simpa only [id_comp] using he (j (k a)) a (v a ≫ u (k a)) (𝟙 (X a))
        (by rw [assoc, hu, hv, id_comp])
    uniq := fun {W} e he m hm ↦
      EffectiveEpiFamily.uniq Y π₀ (fun i ↦ u i ≫ e (j i)) (hcompat e he) m
        (fun i ↦ by rw [← hu i, assoc, hm]) }⟩⟩

private lemma eqToHom_comp_pi {B : C} {α α' : Type*} (X : α → C) (π : (a : α) → X a ⟶ B)
    {e : α' → α} {a : α} {a' : α'} (ha : e a' = a) :
    eqToHom (congrArg X ha.symm) ≫ π (e a') = π a := by subst ha; exact id_comp _

/-- Reindexing an effective epimorphic family `π` along a surjective map `e : α' → α` preserves
`EffectiveEpiFamily`. -/
theorem EffectiveEpiFamily.surjective_reindex {B : C} {α α' : Type*}
    (X : α → C) (π : (a : α) → X a ⟶ B) {e : α' → α} (he : Function.Surjective e)
    [EffectiveEpiFamily X π] :
    EffectiveEpiFamily (fun a' ↦ X (e a')) (fun a' ↦ π (e a')) :=
  EffectiveEpiFamily.of_subfamily_factors (fun a' ↦ X (e a')) (fun a' ↦ π (e a')) X π
    (fun a ↦ (he a).choose) (fun a ↦ eqToHom (congrArg X (he a).choose_spec.symm))
    (fun a ↦ eqToHom_comp_pi X π (he a).choose_spec)
    e (fun a' ↦ 𝟙 (X (e a'))) (fun a' ↦ id_comp (π (e a')))

/-- For any surjective map `e : α' → α`, the reindexed family `π ∘ e` is effective epimorphic if
and only if `π` is effective epimorphic. -/
theorem effectiveEpiFamily_reindex_iff_of_surjective {B : C} {α α' : Type*}
    (X : α → C) (π : (a : α) → X a ⟶ B) {e : α' → α} (he : Function.Surjective e) :
    EffectiveEpiFamily (fun a' ↦ X (e a')) (fun a' ↦ π (e a')) ↔ EffectiveEpiFamily X π :=
  ⟨fun _ ↦ EffectiveEpiFamily.of_surjective_reindex X π he,
   fun _ ↦ EffectiveEpiFamily.surjective_reindex X π he⟩

end RetractsPushoutsAndFamilies

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

section Definitions

/-- The `MorphismProperty C` satisfied by effective epimorphisms in `C`. -/
@[expose] def effectiveEpimorphisms (C : Type*) [Category* C] : MorphismProperty C :=
  fun _ _ f ↦ EffectiveEpi f

/-- The `MorphismProperty C` satisfied by effective monomorphisms in `C`. -/
@[expose] def effectiveMonomorphisms (C : Type*) [Category* C] : MorphismProperty C :=
  fun _ _ f ↦ EffectiveMono f

/-- Definitional unfolding lemma for `effectiveEpimorphisms`. -/
lemma effectiveEpimorphisms_def (C : Type*) [Category* C] :
    effectiveEpimorphisms C = fun _ _ f ↦ EffectiveEpi f := rfl

/-- Definitional unfolding lemma for `effectiveMonomorphisms`. -/
lemma effectiveMonomorphisms_def (C : Type*) [Category* C] :
    effectiveMonomorphisms C = fun _ _ f ↦ EffectiveMono f := rfl

/-- Universe-polymorphic stability of a `MorphismProperty C` under categorical products indexed by
arbitrary types in `Type w` (dual to `MorphismProperty.IsStableUnderCoproducts`). -/
@[pp_with_univ]
class IsStableUnderProducts {C : Type u} [Category.{v} C] (W : MorphismProperty C) : Prop where
  /-- Stability under products indexed by `J : Type w`. -/
  isStableUnderProductsOfShape (J : Type w) : W.IsStableUnderProductsOfShape J := by
    infer_instance

scoped[PaperLib.CategoryTheory] attribute [instance]
  MorphismProperty.IsStableUnderProducts.isStableUnderProductsOfShape

end Definitions

section StabilityAndLattice

variable {C : Type u} [Category.{v} C]

/-- Membership in `effectiveEpimorphisms C` is equivalent to `EffectiveEpi f`. -/
@[simp, grind =]
theorem effectiveEpimorphisms.iff {X Y : C} (f : X ⟶ Y) :
    effectiveEpimorphisms C f ↔ EffectiveEpi f := Iff.rfl

/-- Membership in `effectiveMonomorphisms C` is equivalent to `EffectiveMono f`. -/
@[simp, grind =]
theorem effectiveMonomorphisms.iff {X Y : C} (f : X ⟶ Y) :
    effectiveMonomorphisms C f ↔ EffectiveMono f := Iff.rfl

/-- Typeclass inference helper for membership in `effectiveEpimorphisms C`. -/
theorem effectiveEpimorphisms.infer_property {X Y : C} (f : X ⟶ Y) [hf : EffectiveEpi f] :
    effectiveEpimorphisms C f := hf

/-- Typeclass inference helper for membership in `effectiveMonomorphisms C`. -/
theorem effectiveMonomorphisms.infer_property {X Y : C} (f : X ⟶ Y) [hf : EffectiveMono f] :
    effectiveMonomorphisms C f := hf

/-- Opposite morphism property of `effectiveEpimorphisms C` is `effectiveMonomorphisms Cᵒᵖ`. -/
@[simp, grind =] theorem effectiveEpimorphisms_op :
    (effectiveEpimorphisms C).op = effectiveMonomorphisms Cᵒᵖ := by
  ext _ _ f; exact effectiveEpi_unop_iff f

/-- Opposite morphism property of `effectiveMonomorphisms C` is `effectiveEpimorphisms Cᵒᵖ`. -/
@[simp, grind =] theorem effectiveMonomorphisms_op :
    (effectiveMonomorphisms C).op = effectiveEpimorphisms Cᵒᵖ := by
  ext _ _ f; exact effectiveMono_unop_iff f

/-- Un-opposing `effectiveEpimorphisms Cᵒᵖ` recovers `effectiveMonomorphisms C`. -/
@[simp, grind =] theorem effectiveEpimorphisms_unop :
    (effectiveEpimorphisms Cᵒᵖ).unop = effectiveMonomorphisms C := by
  ext _ _ f; exact effectiveEpi_op_iff f

/-- Un-opposing `effectiveMonomorphisms Cᵒᵖ` recovers `effectiveEpimorphisms C`. -/
@[simp, grind =] theorem effectiveMonomorphisms_unop :
    (effectiveMonomorphisms Cᵒᵖ).unop = effectiveEpimorphisms C := by
  ext _ _ f; exact effectiveMono_op_iff f

/-- `effectiveEpimorphisms C` contains all identity morphisms. -/
instance instContainsIdentitiesEffectiveEpimorphisms :
    (effectiveEpimorphisms C).ContainsIdentities where
  id_mem X := effectiveEpimorphisms.infer_property (𝟙 X)

/-- `effectiveMonomorphisms C` contains all identity morphisms. -/
instance instContainsIdentitiesEffectiveMonomorphisms :
    (effectiveMonomorphisms C).ContainsIdentities where
  id_mem X := effectiveMonomorphisms.infer_property (𝟙 X)

/-- `effectiveEpimorphisms C` is stable under retracts in `Arrow C`. -/
instance instIsStableUnderRetractsEffectiveEpimorphisms :
    (effectiveEpimorphisms C).IsStableUnderRetracts where
  of_retract h (_ : EffectiveEpi _) := RetractArrow.effectiveEpi h

/-- `effectiveMonomorphisms C` is stable under retracts in `Arrow C`. -/
instance instIsStableUnderRetractsEffectiveMonomorphisms :
    (effectiveMonomorphisms C).IsStableUnderRetracts where
  of_retract h (_ : EffectiveMono _) := RetractArrow.effectiveMono h

/-- `effectiveEpimorphisms C` is stable under cobase change along pushouts. -/
instance instIsStableUnderCobaseChangeEffectiveEpimorphisms :
    (effectiveEpimorphisms C).IsStableUnderCobaseChange where
  of_isPushout h (_ : EffectiveEpi _) := IsPushout.effectiveEpi h

/-- `effectiveMonomorphisms C` is stable under base change along pullbacks. -/
instance instIsStableUnderBaseChangeEffectiveMonomorphisms :
    (effectiveMonomorphisms C).IsStableUnderBaseChange where
  of_isPullback h (_ : EffectiveMono _) := IsPullback.effectiveMono h

/-- Right cancellation of `effectiveEpimorphisms C` along `epimorphisms C`. -/
instance instHasOfPrecompPropertyEffectiveEpimorphismsEpimorphisms :
    (effectiveEpimorphisms C).HasOfPrecompProperty (epimorphisms C) where
  of_precomp f g (_ : Epi f) (_ : EffectiveEpi (f ≫ g)) :=
    effectiveEpi_of_effectiveEpi_epi_comp g f

/-- Self-cancellation instance for `effectiveEpimorphisms C`. -/
instance instHasOfPrecompPropertyEffectiveEpimorphismsSelf :
    (effectiveEpimorphisms C).HasOfPrecompProperty (effectiveEpimorphisms C) :=
  .of_le _ (epimorphisms C) fun _ _ f (_ : EffectiveEpi f) ↦ inferInstanceAs (Epi f)

/-- Left cancellation of `effectiveMonomorphisms C` along `monomorphisms C`. -/
instance instHasOfPostcompPropertyEffectiveMonomorphismsMonomorphisms :
    (effectiveMonomorphisms C).HasOfPostcompProperty (monomorphisms C) where
  of_postcomp f g (_ : Mono g) (_ : EffectiveMono (f ≫ g)) :=
    effectiveMono_of_effectiveMono_mono_comp f g

/-- Self-cancellation instance for `effectiveMonomorphisms C`. -/
instance instHasOfPostcompPropertyEffectiveMonomorphismsSelf :
    (effectiveMonomorphisms C).HasOfPostcompProperty (effectiveMonomorphisms C) :=
  .of_le _ (monomorphisms C) fun _ _ f (_ : EffectiveMono f) ↦ inferInstanceAs (Mono f)

/-- In a `Preregular` category, `effectiveEpimorphisms C` is multiplicative. -/
instance instIsMultiplicativeEffectiveEpimorphisms [Preregular C] :
    (effectiveEpimorphisms C).IsMultiplicative where
  comp_mem f g (_ : EffectiveEpi f) (_ : EffectiveEpi g) :=
    inferInstanceAs (EffectiveEpi (f ≫ g))

/-- `effectiveEpimorphisms C` is stable under coproducts indexed by `J`. -/
instance instIsStableUnderCoproductsOfShapeEffectiveEpimorphisms (J : Type*) :
    (effectiveEpimorphisms C).IsStableUnderCoproductsOfShape J := by
  apply IsStableUnderCoproductsOfShape.mk
  intro X₁ X₂ _ _ f hf
  have : ∀ j, EffectiveEpi (f j) := hf
  refine ⟨⟨{
    desc := fun {W} e he ↦ Sigma.desc fun j ↦
      EffectiveEpi.desc (f j) (Sigma.ι X₁ j ≫ e) fun {Z} g₁ g₂ hg ↦ by
        simpa only [assoc] using he (g₁ ≫ Sigma.ι X₁ j) (g₂ ≫ Sigma.ι X₁ j)
          (by simp only [assoc, Limits.Sigma.ι_map, reassoc_of% hg])
    fac := fun {W} e _ ↦ Sigma.hom_ext _ _ fun j ↦ by
      rw [Limits.Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_ι_app, EffectiveEpi.fac]
    uniq := fun {W} e _ m hm ↦ Sigma.hom_ext _ _ fun j ↦ by
      rw [colimit.ι_desc, Cofan.mk_ι_app]
      refine EffectiveEpi.uniq (f j) (Sigma.ι X₁ j ≫ e) _ (Sigma.ι X₂ j ≫ m) ?_
      rw [← assoc, ← Limits.Sigma.ι_map, assoc, hm] }⟩⟩

/-- `effectiveEpimorphisms C` is stable under arbitrary coproducts in universe `w`. -/
instance instIsStableUnderCoproductsEffectiveEpimorphisms :
    IsStableUnderCoproducts.{w} (effectiveEpimorphisms C) where

/-- `effectiveMonomorphisms C` is stable under products indexed by `J`. -/
instance instIsStableUnderProductsOfShapeEffectiveMonomorphisms (J : Type*) :
    (effectiveMonomorphisms C).IsStableUnderProductsOfShape J := by
  apply IsStableUnderProductsOfShape.mk
  intro X₁ X₂ _ _ f hf
  have : ∀ j, EffectiveMono (f j) := hf
  refine ⟨⟨{
    lift := fun {W} e he ↦ Pi.lift fun j ↦
      EffectiveMono.lift (f j) (e ≫ Pi.π X₂ j) fun {Z} g₁ g₂ hg ↦ by
        simpa only [assoc] using he (Pi.π X₂ j ≫ g₁) (Pi.π X₂ j ≫ g₂)
          (by rw [← assoc, Limits.Pi.map_π, assoc, hg, ← assoc, ← Limits.Pi.map_π, assoc])
    fac := fun {W} e _ ↦ Pi.hom_ext _ _ fun j ↦ by
      rw [assoc, Limits.Pi.map_π, limit.lift_π_assoc, Fan.mk_π_app, EffectiveMono.fac]
    uniq := fun {W} e _ m hm ↦ Pi.hom_ext _ _ fun j ↦ by
      rw [limit.lift_π, Fan.mk_π_app]
      refine EffectiveMono.uniq (f j) (e ≫ Pi.π X₂ j) _ (m ≫ Pi.π X₁ j) ?_
      rw [assoc, ← Limits.Pi.map_π, ← assoc, hm] }⟩⟩

/-- `effectiveMonomorphisms C` is stable under arbitrary products in universe `w`. -/
instance instIsStableUnderProductsEffectiveMonomorphisms :
    IsStableUnderProducts.{w} (effectiveMonomorphisms C) where

/-- Every regular epimorphism is an effective epimorphism. -/
theorem regularEpi_le_effectiveEpimorphisms : regularEpi C ≤ effectiveEpimorphisms C :=
  fun _ _ f (_ : IsRegularEpi f) ↦ effectiveEpimorphisms.infer_property f

/-- Every effective epimorphism is a strong epimorphism. -/
theorem effectiveEpimorphisms_le_strongEpimorphisms :
    effectiveEpimorphisms C ≤ strongEpimorphisms C :=
  fun _ _ f (_ : EffectiveEpi f) ↦ strongEpimorphisms.infer_property f

/-- Every effective epimorphism is an epimorphism. -/
theorem effectiveEpimorphisms_le_epimorphisms : effectiveEpimorphisms C ≤ epimorphisms C :=
  effectiveEpimorphisms_le_strongEpimorphisms.trans strongEpimorphisms_le_epimorphisms

/-- Every isomorphism is an effective epimorphism. -/
theorem isomorphisms_le_effectiveEpimorphisms : isomorphisms C ≤ effectiveEpimorphisms C :=
  isomorphisms_le_of_containsIdentities (effectiveEpimorphisms C)

/-- Every regular monomorphism is an effective monomorphism. -/
theorem regularMono_le_effectiveMonomorphisms : regularMono C ≤ effectiveMonomorphisms C :=
  fun _ _ f (_ : IsRegularMono f) ↦ effectiveMonomorphisms.infer_property f

/-- Every effective monomorphism is a strong monomorphism. -/
theorem effectiveMonomorphisms_le_strongMonomorphisms :
    effectiveMonomorphisms C ≤ strongMonomorphisms C :=
  fun _ _ f (_ : EffectiveMono f) ↦ strongMonomorphisms.infer_property f

/-- Every effective monomorphism is a monomorphism. -/
theorem effectiveMonomorphisms_le_monomorphisms : effectiveMonomorphisms C ≤ monomorphisms C :=
  effectiveMonomorphisms_le_strongMonomorphisms.trans strongMonomorphisms_le_monomorphisms

/-- Every isomorphism is an effective monomorphism. -/
theorem isomorphisms_le_effectiveMonomorphisms : isomorphisms C ≤ effectiveMonomorphisms C :=
  isomorphisms_le_of_containsIdentities (effectiveMonomorphisms C)

/-- Any morphism that is both an effective epimorphism and a monomorphism is an isomorphism. -/
@[simp, grind =] theorem effectiveEpimorphisms_inf_monomorphisms :
    effectiveEpimorphisms C ⊓ monomorphisms C = isomorphisms C :=
  le_antisymm ((inf_le_inf_right _ effectiveEpimorphisms_le_strongEpimorphisms).trans
    strongEpimorphisms_inf_monomorphisms.le)
    (le_inf isomorphisms_le_effectiveEpimorphisms (isomorphisms_le_of_containsIdentities _))

/-- Any morphism that is both a monomorphism and an effective epimorphism is an isomorphism. -/
@[simp, grind =] theorem monomorphisms_inf_effectiveEpimorphisms :
    monomorphisms C ⊓ effectiveEpimorphisms C = isomorphisms C := by
  rw [inf_comm, effectiveEpimorphisms_inf_monomorphisms]

/-- Any morphism that is both an epimorphism and an effective monomorphism is an isomorphism. -/
@[simp, grind =] theorem epimorphisms_inf_effectiveMonomorphisms :
    epimorphisms C ⊓ effectiveMonomorphisms C = isomorphisms C :=
  le_antisymm ((inf_le_inf_left _ effectiveMonomorphisms_le_strongMonomorphisms).trans
    epimorphisms_inf_strongMonomorphisms.le)
    (le_inf (isomorphisms_le_of_containsIdentities _) isomorphisms_le_effectiveMonomorphisms)

/-- Any morphism that is both an effective monomorphism and an epimorphism is an isomorphism. -/
@[simp, grind =] theorem effectiveMonomorphisms_inf_epimorphisms :
    effectiveMonomorphisms C ⊓ epimorphisms C = isomorphisms C := by
  rw [inf_comm, epimorphisms_inf_effectiveMonomorphisms]

/-- Any morphism that is both an effective epimorphism and an effective monomorphism is an
isomorphism. -/
@[simp, grind =] theorem effectiveEpimorphisms_inf_effectiveMonomorphisms :
    effectiveEpimorphisms C ⊓ effectiveMonomorphisms C = isomorphisms C :=
  le_antisymm ((inf_le_inf_left _ effectiveMonomorphisms_le_monomorphisms).trans
    effectiveEpimorphisms_inf_monomorphisms.le)
    (le_inf isomorphisms_le_effectiveEpimorphisms isomorphisms_le_effectiveMonomorphisms)

/-- When `C` has pullbacks, `regularEpi C` coincides with `effectiveEpimorphisms C`. -/
@[simp, grind =] theorem regularEpi_eq_effectiveEpimorphisms [HasPullbacks C] :
    regularEpi C = effectiveEpimorphisms C := by ext _ _ f; exact isRegularEpi_iff_effectiveEpi f

/-- When `C` has pushouts, `regularMono C` coincides with `effectiveMonomorphisms C`. -/
@[simp, grind =] theorem regularMono_eq_effectiveMonomorphisms [HasPushouts C] :
    regularMono C = effectiveMonomorphisms C := by
  ext _ _ f; exact isRegularMono_iff_effectiveMono f

end StabilityAndLattice

end MorphismProperty

namespace Types

/-- In `Type u`, a morphism is an effective epimorphism if and only if it is surjective. -/
@[grind =]
theorem effectiveEpi_iff_surjective {X Y : Type u} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Function.Surjective f :=
  (effectiveEpi_iff_effectiveEpiFamily f).trans <|
    (_root_.CategoryTheory.Types.effectiveEpiFamily_iff (fun _ : Unit ↦ X) (fun _ ↦ f)).trans
      ⟨fun h y ↦ let ⟨_, x, hx⟩ := h y; ⟨x, hx⟩, fun h y ↦ let ⟨x, hx⟩ := h y; ⟨(), x, hx⟩⟩

end Types

end CategoryTheory

namespace Action

open _root_.Action

/-- In `Action (Type u) G`, a morphism of `G`-sets is an effective epimorphism if and only if its
underlying map of types is surjective. -/
@[grind =]
theorem effectiveEpi_iff_surjective {G : Type u} [Monoid G] {X Y : _root_.Action (Type u) G}
    (f : X ⟶ Y) :
    EffectiveEpi f ↔ Function.Surjective f.hom :=
  (effectiveEpi_iff_effectiveEpiFamily f).trans <|
    (_root_.Action.effectiveEpiFamily_iff (fun _ : Unit ↦ X) (fun _ ↦ f)).trans
      ⟨fun h y ↦ let ⟨_, x, hx⟩ := h y; ⟨x, hx⟩, fun h y ↦ let ⟨x, hx⟩ := h y; ⟨(), x, hx⟩⟩

end Action

namespace CategoryTheory

open _root_.CategoryTheory.Limits

section WitnessesAndSeparation

private instance instNontrivialULiftFin2 : Nontrivial (ULift.{u} (Fin 2)) :=
  ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩

private instance instNontrivialULiftFin3 : Nontrivial (ULift.{u} (Fin 3)) :=
  ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩

private def uliftFin3ToFin2 : ULift.{u} (Fin 3) ⟶ ULift.{u} (Fin 2) :=
  TypeCat.ofHom fun x ↦ ULift.up (if x.down.val = 0 then 0 else 1)

private def uliftFin2ToFin3 : ULift.{u} (Fin 2) ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up ⟨x.down.val, by omega⟩

private def uliftFin3Retraction : ULift.{u} (Fin 3) ⟶ ULift.{u} (Fin 2) :=
  TypeCat.ofHom fun y ↦ ULift.up (if hy : y.down.val < 2 then ⟨y.down.val, hy⟩ else 0)

private def uliftFin2Const : ULift.{u} (Fin 2) ⟶ ULift.{u} (Fin 2) :=
  TypeCat.ofHom fun _ ↦ ULift.up 0

private lemma surjective_uliftFin3ToFin2 : Function.Surjective uliftFin3ToFin2.{u}
  | ⟨0, _⟩ => ⟨ULift.up 0, rfl⟩
  | ⟨1, _⟩ => ⟨ULift.up 1, rfl⟩

private lemma not_injective_uliftFin3ToFin2 : ¬ Function.Injective uliftFin3ToFin2.{u} :=
  fun hinj ↦ absurd (congrArg Fin.val (ULift.up.inj (@hinj (ULift.up 1) (ULift.up 2) rfl)))
    (by decide)

private lemma not_surjective_uliftFin2ToFin3 : ¬ Function.Surjective uliftFin2ToFin3.{u} :=
  fun hsurj ↦ by
    obtain ⟨⟨⟨k, hk⟩⟩, hx⟩ := hsurj (ULift.up 2)
    have hval : k = 2 := congrArg Fin.val (ULift.up.inj hx)
    omega

private lemma not_surjective_uliftFin2Const : ¬ Function.Surjective uliftFin2Const.{u} :=
  fun hsurj ↦ let ⟨_, hx⟩ := hsurj (ULift.up 1)
    absurd (congrArg Fin.val (ULift.up.inj hx)) (by decide)

private instance instIsSplitMonoUliftFin2ToFin3 : IsSplitMono uliftFin2ToFin3.{u} := IsSplitMono.mk'
  { retraction := uliftFin3Retraction.{u}
    id := ConcreteCategory.hom_ext _ _ fun ⟨⟨k, hk⟩⟩ ↦ by
      rcases k with _ | _ | _ <;> [rfl; rfl; omega] }

/-- Positive `[Nontrivial]` non-isomorphism witness for `MorphismProperty.effectiveEpimorphisms` in
`Type u`: a surjection `ULift (Fin 3) ⟶ ULift (Fin 2)` is an effective epimorphism and not an
isomorphism. -/
theorem MorphismProperty.exists_nontrivial_mem_effectiveEpimorphisms :
    ∃ (X Y : Type u) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ IsIso f ∧ effectiveEpimorphisms (Type u) f :=
  ⟨ULift.{u} (Fin 3), ULift.{u} (Fin 2), uliftFin3ToFin2, inferInstance, inferInstance,
    fun _ ↦ not_injective_uliftFin3ToFin2 ((mono_iff_injective _).mp inferInstance),
    (Types.effectiveEpi_iff_surjective _).mpr surjective_uliftFin3ToFin2⟩

/-- Positive `[Nontrivial]` non-isomorphism witness for `MorphismProperty.effectiveMonomorphisms`
in `Type u`: an injection `ULift (Fin 2) ⟶ ULift (Fin 3)` is an effective monomorphism and not an
isomorphism. -/
theorem MorphismProperty.exists_nontrivial_mem_effectiveMonomorphisms :
    ∃ (X Y : Type u) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ IsIso f ∧ effectiveMonomorphisms (Type u) f :=
  ⟨ULift.{u} (Fin 2), ULift.{u} (Fin 3), uliftFin2ToFin3, inferInstance, inferInstance,
    fun _ ↦ not_surjective_uliftFin2ToFin3 ((epi_iff_surjective _).mp inferInstance),
    effectiveMonomorphisms.infer_property uliftFin2ToFin3⟩

/-- Negative `[Nontrivial]` witness for `MorphismProperty.effectiveEpimorphisms` in `Type u`: the
constant map `ULift (Fin 2) ⟶ ULift (Fin 2)` is not an effective epimorphism. -/
theorem MorphismProperty.exists_not_mem_effectiveEpimorphisms :
    ∃ (X Y : Type u) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ effectiveEpimorphisms (Type u) f :=
  ⟨ULift.{u} (Fin 2), ULift.{u} (Fin 2), uliftFin2Const, inferInstance, inferInstance,
    fun hf ↦ not_surjective_uliftFin2Const ((Types.effectiveEpi_iff_surjective _).mp hf)⟩

/-- Negative `[Nontrivial]` witness for `MorphismProperty.effectiveMonomorphisms` in `Type u`: a
non-injective map `ULift (Fin 3) ⟶ ULift (Fin 2)` is not an effective monomorphism. -/
theorem MorphismProperty.exists_not_mem_effectiveMonomorphisms :
    ∃ (X Y : Type u) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ effectiveMonomorphisms (Type u) f :=
  ⟨ULift.{u} (Fin 3), ULift.{u} (Fin 2), uliftFin3ToFin2, inferInstance, inferInstance,
    fun (_ : EffectiveMono uliftFin3ToFin2) ↦
      not_injective_uliftFin3ToFin2 ((mono_iff_injective _).mp inferInstance)⟩

/-- Hierarchy separation 1 (`Epi` vs `StrongEpi`): on the `[Nontrivial]` walking-arrow category
`Fin 2`, the unique non-identity morphism `0 ⟶ 1` is both an epimorphism and a monomorphism, yet
neither a strong epimorphism nor an effective epimorphism. -/
theorem exists_epi_not_strongEpi :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Fintype C) (_ : Nontrivial C) (X Y : C) (f : X ⟶ Y),
      Epi f ∧ Mono f ∧ ¬ StrongEpi f ∧ ¬ EffectiveEpi f := by
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hepi : Epi f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hmono : Mono f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hnotIso : ¬ IsIso f := fun _ ↦ absurd (leOfHom (inv f)) (by decide)
  have hnotStrong : ¬ StrongEpi f := fun _ ↦ hnotIso (isIso_of_mono_of_strongEpi f)
  exact ⟨Fin 2, inferInstance, inferInstance, inferInstance, 0, 1, f,
    hepi, hmono, hnotStrong, fun _ ↦ hnotStrong inferInstance⟩

private inductive StrongNotEffObj : Type
  | o0 | o1 | o2 | o3
  deriving DecidableEq

private instance instFintypeStrongNotEffObj : Fintype StrongNotEffObj :=
  ⟨{.o0, .o1, .o2, .o3}, fun x ↦ by cases x <;> decide⟩

private instance instNontrivialStrongNotEffObj : Nontrivial StrongNotEffObj :=
  ⟨⟨.o0, .o1, fun h ↦ by cases h⟩⟩

private inductive StrongNotEffHom : StrongNotEffObj → StrongNotEffObj → Type
  | id (x : StrongNotEffObj) : StrongNotEffHom x x
  | aHom : StrongNotEffHom .o0 .o1 | bHom : StrongNotEffHom .o0 .o1
  | fHom : StrongNotEffHom .o1 .o2 | eHom : StrongNotEffHom .o1 .o3
  | cHom : StrongNotEffHom .o0 .o2 | dHom : StrongNotEffHom .o0 .o3
  deriving DecidableEq

private def strongNotEffComp :
    ∀ {X Y Z : StrongNotEffObj}, StrongNotEffHom X Y → StrongNotEffHom Y Z → StrongNotEffHom X Z
  | _, _, _, .id _, g => g | _, _, _, g, .id _ => g
  | _, _, _, .aHom, .fHom => .cHom | _, _, _, .bHom, .fHom => .cHom
  | _, _, _, .aHom, .eHom => .dHom | _, _, _, .bHom, .eHom => .dHom

private instance instCategoryStrongNotEffObj : Category StrongNotEffObj where
  Hom := StrongNotEffHom
  id := .id
  comp := strongNotEffComp
  id_comp g := by cases g <;> rfl
  comp_id g := by cases g <;> rfl
  assoc g₁ g₂ g₃ := by cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl

/-- Hierarchy separation 2 (`StrongEpi` vs `EffectiveEpi`): there exists a `[Nontrivial]` 4-object
finite category `{0, 1, 2, 3}` with `a ≠ b : 0 ⇉ 1` coequalized by `f : 1 ⟶ 2` and `e : 1 ⟶ 3` and
empty `Hom 2 3`, in which `f` is a strong epimorphism yet not an effective epimorphism. -/
theorem exists_strongEpi_not_effectiveEpi :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Fintype C) (_ : Nontrivial C) (X Y : C) (f : X ⟶ Y),
      StrongEpi f ∧ ¬ EffectiveEpi f := by
  let f : StrongNotEffObj.o1 ⟶ .o2 := StrongNotEffHom.fHom
  let e : StrongNotEffObj.o1 ⟶ .o3 := StrongNotEffHom.eHom
  let a : StrongNotEffObj.o0 ⟶ .o1 := StrongNotEffHom.aHom
  let b : StrongNotEffObj.o0 ⟶ .o1 := StrongNotEffHom.bHom
  have hepi : Epi f := ⟨fun g₁ g₂ _ ↦ by cases g₁; cases g₂; rfl⟩
  have hstrong : StrongEpi f := StrongEpi.mk' fun {A B} z hz u v sq ↦ by
    have hw := sq.w
    cases v with
    | id _ =>
      cases z with
      | id _ => exact CommSq.HasLift.mk' ⟨𝟙 _, by cases u; cases hw; rfl, rfl⟩
      | fHom =>
        exact absurd
          (show StrongNotEffHom.aHom = .bHom from
            @Mono.right_cancellation _ _ _ _ f hz _ a b rfl)
          (by decide)
      | cHom => cases u
  have hnotEff : ¬ EffectiveEpi f := fun _ ↦ by
    have hcoeq : ∀ {Z : StrongNotEffObj} (g₁ g₂ : Z ⟶ .o1),
        g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e := fun g₁ g₂ _ ↦ by cases g₁ <;> cases g₂ <;> rfl
    let m : StrongNotEffObj.o2 ⟶ .o3 := EffectiveEpi.desc f e hcoeq
    cases m
  exact ⟨StrongNotEffObj, inferInstance, inferInstance, inferInstance, .o1, .o2, f,
    hstrong, hnotEff⟩

private inductive EffNotRegObj : Type
  | o0 | o1 | o2 | o3 | o4 | o5
  deriving DecidableEq

private instance instFintypeEffNotRegObj : Fintype EffNotRegObj :=
  ⟨{.o0, .o1, .o2, .o3, .o4, .o5}, fun x ↦ by cases x <;> decide⟩

private instance instNontrivialEffNotRegObj : Nontrivial EffNotRegObj :=
  ⟨⟨.o0, .o1, fun h ↦ by cases h⟩⟩

private inductive EffNotRegHom : EffNotRegObj → EffNotRegObj → Type
  | id (x : EffNotRegObj) : EffNotRegHom x x
  | a₁Hom : EffNotRegHom .o0 .o2 | b₁Hom : EffNotRegHom .o0 .o2
  | a₂Hom : EffNotRegHom .o1 .o2 | b₂Hom : EffNotRegHom .o1 .o2
  | fHom : EffNotRegHom .o2 .o3 | e₁Hom : EffNotRegHom .o2 .o4 | e₂Hom : EffNotRegHom .o2 .o5
  | c₁Hom : EffNotRegHom .o0 .o3 | c₂Hom : EffNotRegHom .o1 .o3 | p₁Hom : EffNotRegHom .o0 .o4
  | p₂aHom : EffNotRegHom .o1 .o4 | p₂bHom : EffNotRegHom .o1 .o4
  | q₁aHom : EffNotRegHom .o0 .o5 | q₁bHom : EffNotRegHom .o0 .o5 | q₂Hom : EffNotRegHom .o1 .o5
  deriving DecidableEq

private def effNotRegComp :
    ∀ {X Y Z : EffNotRegObj}, EffNotRegHom X Y → EffNotRegHom Y Z → EffNotRegHom X Z
  | _, _, _, .id _, g => g | _, _, _, g, .id _ => g
  | _, _, _, .a₁Hom, .fHom => .c₁Hom | _, _, _, .b₁Hom, .fHom => .c₁Hom
  | _, _, _, .a₂Hom, .fHom => .c₂Hom | _, _, _, .b₂Hom, .fHom => .c₂Hom
  | _, _, _, .a₁Hom, .e₁Hom => .p₁Hom | _, _, _, .b₁Hom, .e₁Hom => .p₁Hom
  | _, _, _, .a₂Hom, .e₁Hom => .p₂aHom | _, _, _, .b₂Hom, .e₁Hom => .p₂bHom
  | _, _, _, .a₁Hom, .e₂Hom => .q₁aHom | _, _, _, .b₁Hom, .e₂Hom => .q₁bHom
  | _, _, _, .a₂Hom, .e₂Hom => .q₂Hom | _, _, _, .b₂Hom, .e₂Hom => .q₂Hom

private instance instCategoryEffNotRegObj : Category EffNotRegObj where
  Hom := EffNotRegHom
  id := .id
  comp := effNotRegComp
  id_comp g := by cases g <;> rfl
  comp_id g := by cases g <;> rfl
  assoc g₁ g₂ g₃ := by cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl

/-- Hierarchy separation 3 (`EffectiveEpi` vs `IsRegularEpi`): there exists a `[Nontrivial]`
6-object finite category `{0, 1, 2, 3, 4, 5}` with two parallel pairs `a₁ ≠ b₁ : 0 ⇉ 2` and
`a₂ ≠ b₂ : 1 ⇉ 2` jointly coequalized by `f : 2 ⟶ 3` while `e₁ : 2 ⟶ 4` coequalizes only
`(a₁, b₁)` and `e₂ : 2 ⟶ 5` coequalizes only `(a₂, b₂)`, in which `f` is an effective epimorphism
yet not a regular epimorphism. -/
theorem exists_effectiveEpi_not_isRegularEpi :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Fintype C) (_ : Nontrivial C) (X Y : C) (f : X ⟶ Y),
      EffectiveEpi f ∧ ¬ IsRegularEpi f := by
  let f : EffNotRegObj.o2 ⟶ .o3 := EffNotRegHom.fHom
  let e₁ : EffNotRegObj.o2 ⟶ .o4 := EffNotRegHom.e₁Hom
  let e₂ : EffNotRegObj.o2 ⟶ .o5 := EffNotRegHom.e₂Hom
  have habs₁ : ∀ {W : EffNotRegObj} (e : EffNotRegObj.o2 ⟶ W),
      (EffNotRegHom.a₁Hom : EffNotRegObj.o0 ⟶ .o2) ≫ e ≠
        (EffNotRegHom.b₁Hom : EffNotRegObj.o0 ⟶ .o2) ≫ e →
      (∀ {Z : EffNotRegObj} (g₁ g₂ : Z ⟶ .o2), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e) → False :=
    fun _ hne h ↦ hne (h EffNotRegHom.a₁Hom EffNotRegHom.b₁Hom rfl)
  have habs₂ : ∀ {W : EffNotRegObj} (e : EffNotRegObj.o2 ⟶ W),
      (EffNotRegHom.a₂Hom : EffNotRegObj.o1 ⟶ .o2) ≫ e ≠
        (EffNotRegHom.b₂Hom : EffNotRegObj.o1 ⟶ .o2) ≫ e →
      (∀ {Z : EffNotRegObj} (g₁ g₂ : Z ⟶ .o2), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e) → False :=
    fun _ hne h ↦ hne (h EffNotRegHom.a₂Hom EffNotRegHom.b₂Hom rfl)
  refine ⟨EffNotRegObj, inferInstance, inferInstance, inferInstance, .o2, .o3, f, ⟨⟨{
    desc := fun e h ↦ by
      cases e with
      | fHom => exact 𝟙 _
      | id _ | e₂Hom => exact False.elim (habs₁ _ (fun heq ↦ by cases heq) h)
      | e₁Hom => exact False.elim (habs₂ _ (fun heq ↦ by cases heq) h)
    fac := fun e h ↦ by
      cases e with
      | fHom => rfl
      | id _ | e₂Hom => exact False.elim (habs₁ _ (fun heq ↦ by cases heq) h)
      | e₁Hom => exact False.elim (habs₂ _ (fun heq ↦ by cases heq) h)
    uniq := fun e h m _ ↦ by
      cases e with
      | fHom => cases m; rfl
      | id _ | e₂Hom => exact False.elim (habs₁ _ (fun heq ↦ by cases heq) h)
      | e₁Hom => exact False.elim (habs₂ _ (fun heq ↦ by cases heq) h) }⟩⟩, ?_⟩
  rintro ⟨⟨W, l, r', _, hc⟩⟩
  cases W with
  | o0 => cases Cofork.IsColimit.desc hc e₁ (by cases l <;> cases r' <;> rfl)
  | o1 => cases Cofork.IsColimit.desc hc e₂ (by cases l <;> cases r' <;> rfl)
  | o2 => cases Cofork.IsColimit.desc hc e₁ (by cases l; cases r'; rfl)
  | o3 | o4 | o5 => cases l

/-- Hierarchy separation 4 (`IsRegularEpi` vs `IsSplitEpi`): in the `[Nontrivial]` abelian category
`AddCommGrpCat.{0}`, the quotient homomorphism `ℤ ⟶ ZMod 2` is a regular epimorphism that admits no
homomorphic section, hence is not a split epimorphism. -/
theorem exists_isRegularEpi_not_isSplitEpi :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Nontrivial C) (X Y : C) (f : X ⟶ Y),
      IsRegularEpi f ∧ ¬ IsSplitEpi f := by
  let f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 2) :=
    AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))
  have hNt : Nontrivial AddCommGrpCat.{0} :=
    ⟨AddCommGrpCat.of PUnit, AddCommGrpCat.of ℤ, fun h ↦ by
      let e := (forget AddCommGrpCat.{0}).mapIso (eqToIso h)
      have hu : e.inv (0 : ℤ) = e.inv (1 : ℤ) := Subsingleton.elim _ _
      exact absurd (show (0 : ℤ) = 1 by simpa using congrArg e.hom hu) (by decide)⟩
  have hepi : Epi f := ⟨fun _ _ hg ↦ AddCommGrpCat.ext fun (y : ZMod 2) ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
    exact ConcreteCategory.congr_hom hg n⟩
  have hnotSplit : ¬ IsSplitEpi f := fun ⟨⟨s, hs⟩⟩ ↦ by
    have h2 : (2 : ℤ) * s.hom (1 : ZMod 2) = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc (2 : ℤ) * s.hom 1 = s.hom 1 + s.hom 1 := two_mul _
        _ = s.hom (1 + 1) := (map_add s.hom 1 1).symm
        _ = 0 := by rw [h11, map_zero]
    have hs0 : s.hom (1 : ZMod 2) = 0 := (mul_eq_zero.mp h2).resolve_left (by decide)
    have hid : f.hom (s.hom (1 : ZMod 2)) = 1 := ConcreteCategory.congr_hom hs (1 : ZMod 2)
    rw [hs0, map_zero] at hid
    exact absurd hid (by decide)
  exact ⟨AddCommGrpCat.{0}, inferInstance, hNt, AddCommGrpCat.of ℤ, AddCommGrpCat.of (ZMod 2), f,
    IsRegularEpiCategory.regularEpiOfEpi f, hnotSplit⟩

end WitnessesAndSeparation

end CategoryTheory

end PaperLib
