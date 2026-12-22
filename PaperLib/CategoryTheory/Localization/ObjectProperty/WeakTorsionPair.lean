module

public import PaperLib.CategoryTheory.Localization.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Data.ZMod.Basic

/-!
# Weak Torsion Pairs, Subcategory-Relative Orthogonals, and Additive Closure

Weak torsion pairs in categories with zero morphisms, generalizing
`CategoryTheory.Abelian.TorsionTheory` beyond abelian categories and extending
`PaperLib.CategoryTheory.Localization.ObjectProperty.Orthogonal` and `TauCeti.additiveClosure`.

## Main declarations

- `PaperLib.CategoryTheory.IsPseudoKernel`, `PaperLib.CategoryTheory.IsPseudoCokernel`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_of_isPseudoKernel`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_of_isPseudoCokernel`.
- `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_biprod_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_biprod_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_biproduct_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_biproduct_iff`.
- `PaperLib.CategoryTheory.ObjectProperty.IsWeakTorsionPair`,
  `PaperLib.CategoryTheory.ObjectProperty.weakTorsionPairs`,
  `PaperLib.CategoryTheory.ObjectProperty.torsion_part_weakTorsionPair_tfae`,
  `PaperLib.CategoryTheory.ObjectProperty.torsionfree_part_weakTorsionPair_tfae`,
  `PaperLib.CategoryTheory.ObjectProperty.isWeakTorsionPair_iff_torsionTheory`.
- `PaperLib.CategoryTheory.ObjectProperty.pairInter`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalIn`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalIn`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalIn_rightOrthogonal_leftOrthogonalIn`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalIn_leftOrthogonal_rightOrthogonalIn`,
  `PaperLib.CategoryTheory.ObjectProperty.IsWeakTorsionPairIn`,
  `PaperLib.CategoryTheory.ObjectProperty.weakTorsionPairsIn`,
  `PaperLib.CategoryTheory.ObjectProperty.weakTorsionPairsInEquivFullSubcategory`.
- `PaperLib.CategoryTheory.ObjectProperty.weakTorsionPairLeft`,
  `PaperLib.CategoryTheory.ObjectProperty.weakTorsionPairRight`,
  `PaperLib.CategoryTheory.ObjectProperty.weakTorsionPairLeftIn`,
  `PaperLib.CategoryTheory.ObjectProperty.weakTorsionPairRightIn`,
  `PaperLib.CategoryTheory.ObjectProperty.pairInter_weakTorsionPairLeftIn_eq_self_of_le`,
  `PaperLib.CategoryTheory.ObjectProperty.pairInter_weakTorsionPairRightIn_eq_self_of_le`,
  `PaperLib.CategoryTheory.ObjectProperty.exists_mem_weakTorsionPairs_pairInter_eq`.
- `PaperLib.CategoryTheory.ObjectProperty.addClosure`,
  `PaperLib.CategoryTheory.ObjectProperty.addClosure_le_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.addClosure_singleton_eq_additiveClosure`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_addClosure`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_addClosure`.
- `PaperLib.CategoryTheory.ObjectProperty.exists_nontrivial_isPseudoKernel_and_not`,
  `PaperLib.CategoryTheory.ObjectProperty.exists_nontrivial_isWeakTorsionPairIn`,
  `PaperLib.CategoryTheory.ObjectProperty.exists_nontrivial_not_isWeakTorsionPairIn`,
  `PaperLib.CategoryTheory.ObjectProperty.exists_nontrivial_addClosure`.
-/

public section

namespace PaperLib.CategoryTheory
open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject
universe w v u

section PseudoKernel
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {A B Z : C}

/-- `f : A ⟶ B` is a **pseudo-kernel** of `g : B ⟶ Z` if `f ≫ g = 0` and every `h : X ⟶ B`
with `h ≫ g = 0` factors (not necessarily uniquely) through `f`. -/
@[expose] def IsPseudoKernel (f : A ⟶ B) (g : B ⟶ Z) : Prop :=
  f ≫ g = 0 ∧ ∀ ⦃X : C⦄ (h : X ⟶ B), h ≫ g = 0 → ∃ u : X ⟶ A, u ≫ f = h

lemma isPseudoKernel_def (f : A ⟶ B) (g : B ⟶ Z) : IsPseudoKernel f g =
    (f ≫ g = 0 ∧ ∀ ⦃X : C⦄ (h : X ⟶ B), h ≫ g = 0 → ∃ u : X ⟶ A, u ≫ f = h) := rfl

@[grind =] lemma isPseudoKernel_iff (f : A ⟶ B) (g : B ⟶ Z) : IsPseudoKernel f g ↔
    f ≫ g = 0 ∧ ∀ ⦃X : C⦄ (h : X ⟶ B), h ≫ g = 0 → ∃ u : X ⟶ A, u ≫ f = h := Iff.rfl

lemma IsPseudoKernel.zero {f : A ⟶ B} {g : B ⟶ Z} (h : IsPseudoKernel f g) : f ≫ g = 0 := h.1

lemma IsPseudoKernel.exists_lift {f : A ⟶ B} {g : B ⟶ Z} (h : IsPseudoKernel f g) {X : C}
    (k : X ⟶ B) (hk : k ≫ g = 0) : ∃ u : X ⟶ A, u ≫ f = k := h.2 k hk

/-- Every categorical kernel fork limit is a pseudo-kernel. -/
theorem IsPseudoKernel.of_isLimit {f : A ⟶ B} {g : B ⟶ Z} {w : f ≫ g = 0}
    (hf : IsLimit (KernelFork.ofι f w)) : IsPseudoKernel f g :=
  ⟨w, fun _ k hk ↦ ⟨(KernelFork.IsLimit.lift' hf k hk).val,
    (KernelFork.IsLimit.lift' hf k hk).property⟩⟩

/-- `g : B ⟶ Z` is a **pseudo-cokernel** of `f : A ⟶ B` if `f ≫ g = 0` and every `h : B ⟶ Y`
with `f ≫ h = 0` factors (not necessarily uniquely) through `g`. -/
@[expose] def IsPseudoCokernel (f : A ⟶ B) (g : B ⟶ Z) : Prop :=
  f ≫ g = 0 ∧ ∀ ⦃Y : C⦄ (h : B ⟶ Y), f ≫ h = 0 → ∃ u : Z ⟶ Y, g ≫ u = h

lemma isPseudoCokernel_def (f : A ⟶ B) (g : B ⟶ Z) : IsPseudoCokernel f g =
    (f ≫ g = 0 ∧ ∀ ⦃Y : C⦄ (h : B ⟶ Y), f ≫ h = 0 → ∃ u : Z ⟶ Y, g ≫ u = h) := rfl

@[grind =] lemma isPseudoCokernel_iff (f : A ⟶ B) (g : B ⟶ Z) : IsPseudoCokernel f g ↔
    f ≫ g = 0 ∧ ∀ ⦃Y : C⦄ (h : B ⟶ Y), f ≫ h = 0 → ∃ u : Z ⟶ Y, g ≫ u = h := Iff.rfl

lemma IsPseudoCokernel.zero {f : A ⟶ B} {g : B ⟶ Z} (h : IsPseudoCokernel f g) : f ≫ g = 0 := h.1

lemma IsPseudoCokernel.exists_desc {f : A ⟶ B} {g : B ⟶ Z} (h : IsPseudoCokernel f g) {Y : C}
    (k : B ⟶ Y) (hk : f ≫ k = 0) : ∃ u : Z ⟶ Y, g ≫ u = k := h.2 k hk

/-- Every categorical cokernel cofork colimit is a pseudo-cokernel. -/
theorem IsPseudoCokernel.of_isColimit {f : A ⟶ B} {g : B ⟶ Z} {w : f ≫ g = 0}
    (hg : IsColimit (CokernelCofork.ofπ g w)) : IsPseudoCokernel f g :=
  ⟨w, fun _ k hk ↦ ⟨(CokernelCofork.IsColimit.desc' hg k hk).val,
    (CokernelCofork.IsColimit.desc' hg k hk).property⟩⟩

/-- `D.rightOrthogonal` is closed under extensions by pseudo-kernels. -/
theorem ObjectProperty.rightOrthogonal_of_isPseudoKernel (D : ObjectProperty C)
    {f : A ⟶ B} {g : B ⟶ Z} (hfg : IsPseudoKernel f g)
    (hA : D.rightOrthogonal A) (hZ : D.rightOrthogonal Z) : D.rightOrthogonal B := fun _ h hX ↦ by
  obtain ⟨u, rfl⟩ := hfg.exists_lift h (hZ (h ≫ g) hX); rw [hA u hX, zero_comp]

/-- `D.leftOrthogonal` is closed under extensions by pseudo-cokernels. -/
theorem ObjectProperty.leftOrthogonal_of_isPseudoCokernel (D : ObjectProperty C)
    {f : A ⟶ B} {g : B ⟶ Z} (hfg : IsPseudoCokernel f g)
    (hA : D.leftOrthogonal A) (hZ : D.leftOrthogonal Z) : D.leftOrthogonal B := fun _ h hY ↦ by
  obtain ⟨u, rfl⟩ := hfg.exists_desc h (hA (f ≫ h) hY); rw [hZ u hY, comp_zero]
end PseudoKernel

namespace ObjectProperty
open _root_.CategoryTheory.ObjectProperty

section BiproductOrthogonal
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (D : ObjectProperty C)

/-- A binary biproduct `X ⊞ Y` lies in `D.rightOrthogonal` iff both `X` and `Y` do. -/
@[simp] theorem rightOrthogonal_biprod_iff {X Y : C} [HasBinaryBiproduct X Y] :
    D.rightOrthogonal (X ⊞ Y) ↔ D.rightOrthogonal X ∧ D.rightOrthogonal Y :=
  ⟨fun h ↦ ⟨IsStableUnderRetracts.of_biprod_left _ h, IsStableUnderRetracts.of_biprod_right _ h⟩,
    fun ⟨hX, hY⟩ _ f hZ ↦ biprod.hom_ext _ _ (by rw [zero_comp]; exact hX (f ≫ biprod.fst) hZ)
      (by rw [zero_comp]; exact hY (f ≫ biprod.snd) hZ)⟩

/-- A binary biproduct `X ⊞ Y` lies in `D.leftOrthogonal` iff both `X` and `Y` do. -/
@[simp] theorem leftOrthogonal_biprod_iff {X Y : C} [HasBinaryBiproduct X Y] :
    D.leftOrthogonal (X ⊞ Y) ↔ D.leftOrthogonal X ∧ D.leftOrthogonal Y :=
  ⟨fun h ↦ ⟨IsStableUnderRetracts.of_biprod_left _ h, IsStableUnderRetracts.of_biprod_right _ h⟩,
    fun ⟨hX, hY⟩ _ f hZ ↦ biprod.hom_ext' _ _ (by rw [comp_zero]; exact hX (biprod.inl ≫ f) hZ)
      (by rw [comp_zero]; exact hY (biprod.inr ≫ f) hZ)⟩

/-- Arbitrary-universe biproduct `⨁ X` (`J : Type w`) lies in `D.rightOrthogonal` iff all
summands do. -/
theorem rightOrthogonal_biproduct_iff {J : Type w} (X : J → C) [HasBiproduct X] :
    D.rightOrthogonal (⨁ X) ↔ ∀ j : J, D.rightOrthogonal (X j) :=
  ⟨fun h j ↦ IsStableUnderRetracts.of_biproduct _ X h j, fun h _ f hZ ↦
    biproduct.hom_ext _ _ fun j ↦ by rw [zero_comp]; exact h j (f ≫ biproduct.π X j) hZ⟩

/-- Arbitrary-universe biproduct `⨁ X` (`J : Type w`) lies in `D.leftOrthogonal` iff all
summands do. -/
theorem leftOrthogonal_biproduct_iff {J : Type w} (X : J → C) [HasBiproduct X] :
    D.leftOrthogonal (⨁ X) ↔ ∀ j : J, D.leftOrthogonal (X j) :=
  ⟨fun h j ↦ IsStableUnderRetracts.of_biproduct _ X h j, fun h _ f hZ ↦
    biproduct.hom_ext' _ _ fun j ↦ by rw [comp_zero]; exact h j (biproduct.ι X j ≫ f) hZ⟩
end BiproductOrthogonal

section WeakTorsionPair
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- `(T, F)` is a **weak torsion pair** if `T.rightOrthogonal = F` and `F.leftOrthogonal = T`. -/
@[expose] def IsWeakTorsionPair (T F : ObjectProperty C) : Prop :=
  T.rightOrthogonal = F ∧ F.leftOrthogonal = T

lemma isWeakTorsionPair_def (T F : ObjectProperty C) :
    IsWeakTorsionPair T F = (T.rightOrthogonal = F ∧ F.leftOrthogonal = T) := rfl

@[simp, grind =] lemma isWeakTorsionPair_iff (T F : ObjectProperty C) :
    IsWeakTorsionPair T F ↔ T.rightOrthogonal = F ∧ F.leftOrthogonal = T := Iff.rfl

namespace IsWeakTorsionPair
section
variable {T F : ObjectProperty C} (h : IsWeakTorsionPair T F)
include h
lemma rightOrthogonal_eq : T.rightOrthogonal = F := h.1

lemma leftOrthogonal_eq : F.leftOrthogonal = T := h.2

/-- Every morphism from `T` to `F` vanishes. -/
theorem hom_eq_zero {X Y : C} (f : X ⟶ Y) (hX : T X) (hY : F Y) : f = 0 :=
  (h.rightOrthogonal_eq ▸ hY) f hX

/-- Every object belonging to both `T` and `F` is a zero object. -/
theorem isZero_of_mem {X : C} (hT : T X) (hF : F X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr (h.hom_eq_zero (𝟙 X) hT hF)

/-- Every zero object belongs to `T`. -/
theorem left_of_isZero {X : C} (hX : IsZero X) : T X :=
  h.leftOrthogonal_eq ▸ fun _ f _ ↦ hX.eq_of_src f 0

/-- Every zero object belongs to `F`. -/
theorem right_of_isZero {Y : C} (hY : IsZero Y) : F Y :=
  h.rightOrthogonal_eq ▸ fun _ f _ ↦ hY.eq_of_tgt f 0

/-- The intersection `T ⊓ F` of a weak torsion pair equals `Limits.IsZero`. -/
theorem inf_eq_isZero : T ⊓ F = IsZero (C := C) := by
  ext X
  exact ⟨fun ⟨a, b⟩ ↦ h.isZero_of_mem a b, fun z ↦ ⟨h.left_of_isZero z, h.right_of_isZero z⟩⟩

/-- Opposite duality: `(F.op, T.op)` is a weak torsion pair in `Cᵒᵖ`. -/
theorem op : IsWeakTorsionPair F.op T.op :=
  ⟨by rw [rightOrthogonal_op, h.leftOrthogonal_eq],
    by rw [leftOrthogonal_op, h.rightOrthogonal_eq]⟩

/-- `T` is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_left : T.IsClosedUnderIsomorphisms :=
  h.leftOrthogonal_eq ▸ inferInstance

/-- `F` is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_right : F.IsClosedUnderIsomorphisms :=
  h.rightOrthogonal_eq ▸ inferInstance

/-- `T` is stable under retracts. -/
theorem isStableUnderRetracts_left : T.IsStableUnderRetracts :=
  h.leftOrthogonal_eq ▸ inferInstance

/-- `F` is stable under retracts. -/
theorem isStableUnderRetracts_right : F.IsStableUnderRetracts :=
  h.rightOrthogonal_eq ▸ inferInstance

/-- `T` is closed under quotients. -/
theorem isClosedUnderQuotients_left : T.IsClosedUnderQuotients :=
  h.leftOrthogonal_eq ▸ inferInstance

/-- `F` is closed under subobjects. -/
theorem isClosedUnderSubobjects_right : F.IsClosedUnderSubobjects :=
  h.rightOrthogonal_eq ▸ inferInstance
end
/-- Un-opposite duality: `(F.unop, T.unop)` is a weak torsion pair in `C`. -/
theorem unop {T F : ObjectProperty Cᵒᵖ} (h : IsWeakTorsionPair T F) :
    IsWeakTorsionPair F.unop T.unop :=
  ⟨by rw [rightOrthogonal_unop, h.leftOrthogonal_eq],
    by rw [leftOrthogonal_unop, h.rightOrthogonal_eq]⟩
end IsWeakTorsionPair

/-- The weak torsion pair `({}^⊥(D^⊥), D^⊥)` generated by `D`. -/
theorem isWeakTorsionPair_rightOrthogonal (D : ObjectProperty C) :
    IsWeakTorsionPair D.rightOrthogonal.leftOrthogonal D.rightOrthogonal :=
  ⟨D.rightOrthogonal_leftOrthogonal_rightOrthogonal, rfl⟩

/-- The weak torsion pair `({}^⊥ D, ({}^⊥ D)^⊥)` cogenerated by `D`. -/
theorem isWeakTorsionPair_leftOrthogonal (D : ObjectProperty C) :
    IsWeakTorsionPair D.leftOrthogonal D.leftOrthogonal.rightOrthogonal :=
  ⟨rfl, D.leftOrthogonal_rightOrthogonal_leftOrthogonal⟩

/-- The extremal pair `(⊤, IsZero)` is a weak torsion pair. -/
theorem isWeakTorsionPair_top_isZero :
    IsWeakTorsionPair (⊤ : ObjectProperty C) (IsZero (C := C)) := by
  refine ⟨?_, ?_⟩ <;> ext X
  · exact ⟨fun h ↦ (IsZero.iff_id_eq_zero X).mpr (h (𝟙 X) trivial),
      fun hX _ f _ ↦ hX.eq_of_tgt f 0⟩
  · exact ⟨fun _ ↦ trivial, fun _ _ f hY ↦ hY.eq_of_tgt f 0⟩

/-- The extremal pair `(IsZero, ⊤)` is a weak torsion pair. -/
theorem isWeakTorsionPair_isZero_top :
    IsWeakTorsionPair (IsZero (C := C)) (⊤ : ObjectProperty C) := by
  refine ⟨?_, ?_⟩ <;> ext X
  · exact ⟨fun _ ↦ trivial, fun _ _ f hY ↦ hY.eq_of_src f 0⟩
  · exact ⟨fun h ↦ (IsZero.iff_id_eq_zero X).mpr (h (𝟙 X) trivial),
      fun hX _ f _ ↦ hX.eq_of_src f 0⟩

variable (C) in
/-- The set of all weak torsion pairs `(T, F)` in `C`. -/
@[expose] def weakTorsionPairs : Set (ObjectProperty C × ObjectProperty C) :=
  {p | IsWeakTorsionPair p.1 p.2}

variable (C) in
lemma weakTorsionPairs_def : weakTorsionPairs C = {p | IsWeakTorsionPair p.1 p.2} := rfl

@[simp, grind =] lemma mem_weakTorsionPairs_iff (p : ObjectProperty C × ObjectProperty C) :
    p ∈ weakTorsionPairs C ↔ IsWeakTorsionPair p.1 p.2 := Iff.rfl

/-- Four-way `List.TFAE` characterization of the torsion part of a weak torsion pair. -/
theorem torsion_part_weakTorsionPair_tfae (D : ObjectProperty C) :
    List.TFAE [∃ F : ObjectProperty C, (D, F) ∈ weakTorsionPairs C,
      ∃ E : ObjectProperty C, D = E.leftOrthogonal,
      D.rightOrthogonal.leftOrthogonal = D, (D, D.rightOrthogonal) ∈ weakTorsionPairs C] := by
  tfae_have 1 → 2 := fun ⟨F, hF⟩ ↦ ⟨F, hF.leftOrthogonal_eq.symm⟩
  tfae_have 2 → 3 := by rintro ⟨E, rfl⟩; exact E.leftOrthogonal_rightOrthogonal_leftOrthogonal
  tfae_have 3 → 4 := fun h ↦ ⟨rfl, h⟩
  tfae_have 4 → 1 := fun h ↦ ⟨D.rightOrthogonal, h⟩
  tfae_finish

/-- Four-way `List.TFAE` characterization of the torsion-free part of a weak torsion pair. -/
theorem torsionfree_part_weakTorsionPair_tfae (D : ObjectProperty C) :
    List.TFAE [∃ T : ObjectProperty C, (T, D) ∈ weakTorsionPairs C,
      ∃ E : ObjectProperty C, D = E.rightOrthogonal,
      D.leftOrthogonal.rightOrthogonal = D, (D.leftOrthogonal, D) ∈ weakTorsionPairs C] := by
  tfae_have 1 → 2 := fun ⟨T, hT⟩ ↦ ⟨T, hT.rightOrthogonal_eq.symm⟩
  tfae_have 2 → 3 := by rintro ⟨E, rfl⟩; exact E.rightOrthogonal_leftOrthogonal_rightOrthogonal
  tfae_have 3 → 4 := fun h ↦ ⟨h, rfl⟩
  tfae_have 4 → 1 := fun h ↦ ⟨D.leftOrthogonal, h⟩
  tfae_finish
end WeakTorsionPair

section AbelianBridge
variable {C : Type u} [Category.{v} C] [Abelian C]
/-- In an abelian category, a weak torsion pair is precisely an `Abelian.TorsionTheory`. -/
theorem isWeakTorsionPair_iff_torsionTheory (T F : ObjectProperty C) :
    IsWeakTorsionPair T F ↔ Abelian.TorsionTheory T F :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩, fun h ↦ ⟨h.rightOrthogonal_eq, h.leftOrthogonal_eq⟩⟩

/-- In an abelian category, `T` is a weak torsion part iff `Abelian.IsTorsionClass T`. -/
theorem exists_isWeakTorsionPair_iff_isTorsionClass (T : ObjectProperty C) :
    (∃ F : ObjectProperty C, IsWeakTorsionPair T F) ↔ Abelian.IsTorsionClass T :=
  ⟨fun ⟨_, h⟩ ↦ ⟨by rw [h.rightOrthogonal_eq, h.leftOrthogonal_eq]⟩,
    fun h ↦ ⟨T.rightOrthogonal, rfl, h.leftOrthogonal_rightOrthogonal_eq⟩⟩

/-- In an abelian category, `F` is a weak torsion-free part iff `Abelian.IsTorsionFreeClass F`. -/
theorem exists_isWeakTorsionPair_iff_isTorsionFreeClass (F : ObjectProperty C) :
    (∃ T : ObjectProperty C, IsWeakTorsionPair T F) ↔ Abelian.IsTorsionFreeClass F :=
  ⟨fun ⟨_, h⟩ ↦ ⟨by rw [h.leftOrthogonal_eq, h.rightOrthogonal_eq]⟩,
    fun h ↦ ⟨F.leftOrthogonal, h.rightOrthogonal_leftOrthogonal_eq, rfl⟩⟩
end AbelianBridge

section PairInter
variable {C : Type u} [Category.{v} C]
/-- Componentwise intersection `(T ⊓ X, F ⊓ X)` of a pair of object properties with `X`. -/
@[expose] def pairInter (X : ObjectProperty C) (p : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C := (p.1 ⊓ X, p.2 ⊓ X)
section
variable (X : ObjectProperty C) (p : ObjectProperty C × ObjectProperty C)
lemma pairInter_def : pairInter X p = (p.1 ⊓ X, p.2 ⊓ X) := rfl

@[simp, grind =] lemma pairInter_fst : (pairInter X p).1 = p.1 ⊓ X := rfl

@[simp, grind =] lemma pairInter_snd : (pairInter X p).2 = p.2 ⊓ X := rfl

@[simp] lemma pairInter_idem : pairInter X (pairInter X p) = pairInter X p :=
  Prod.ext (by simp) (by simp)
end
@[simp] lemma pairInter_top (p : ObjectProperty C × ObjectProperty C) : pairInter ⊤ p = p :=
  Prod.ext (inf_top_eq p.1) (inf_top_eq p.2)

lemma pairInter_eq_self_of_le {X : ObjectProperty C} {p : ObjectProperty C × ObjectProperty C}
    (h1 : p.1 ≤ X) (h2 : p.2 ≤ X) : pairInter X p = p :=
  Prod.ext (inf_of_le_left h1) (inf_of_le_left h2)
end PairInter

section RelativeOrthogonal
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Right Hom-orthogonal of `D` restricted to `X`: `D.rightOrthogonal ⊓ X`. -/
@[expose] def rightOrthogonalIn (X D : ObjectProperty C) : ObjectProperty C := D.rightOrthogonal ⊓ X

/-- Left Hom-orthogonal of `D` restricted to `X`: `D.leftOrthogonal ⊓ X`. -/
@[expose] def leftOrthogonalIn (X D : ObjectProperty C) : ObjectProperty C := D.leftOrthogonal ⊓ X

section
variable (X D : ObjectProperty C)
lemma rightOrthogonalIn_def : rightOrthogonalIn X D = D.rightOrthogonal ⊓ X := rfl

@[simp, grind =] lemma rightOrthogonalIn_iff (Y : C) :
    rightOrthogonalIn X D Y ↔ D.rightOrthogonal Y ∧ X Y := Iff.rfl

lemma rightOrthogonalIn_le : rightOrthogonalIn X D ≤ X := inf_le_right

lemma rightOrthogonalIn_le_rightOrthogonal : rightOrthogonalIn X D ≤ D.rightOrthogonal :=
  inf_le_left

/-- When `X` is closed under isomorphisms, so is `rightOrthogonalIn X D`. -/
instance instIsClosedUnderIsomorphismsRightOrthogonalIn [X.IsClosedUnderIsomorphisms] :
    (rightOrthogonalIn X D).IsClosedUnderIsomorphisms := rightOrthogonalIn_def X D ▸ inferInstance

lemma leftOrthogonalIn_def : leftOrthogonalIn X D = D.leftOrthogonal ⊓ X := rfl

@[simp, grind =] lemma leftOrthogonalIn_iff (Y : C) :
    leftOrthogonalIn X D Y ↔ D.leftOrthogonal Y ∧ X Y := Iff.rfl

lemma leftOrthogonalIn_le : leftOrthogonalIn X D ≤ X := inf_le_right

lemma leftOrthogonalIn_le_leftOrthogonal : leftOrthogonalIn X D ≤ D.leftOrthogonal := inf_le_left

/-- When `X` is closed under isomorphisms, so is `leftOrthogonalIn X D`. -/
instance instIsClosedUnderIsomorphismsLeftOrthogonalIn [X.IsClosedUnderIsomorphisms] :
    (leftOrthogonalIn X D).IsClosedUnderIsomorphisms := leftOrthogonalIn_def X D ▸ inferInstance
end

@[simp] lemma rightOrthogonalIn_top (D : ObjectProperty C) :
    rightOrthogonalIn ⊤ D = D.rightOrthogonal := inf_top_eq _

@[simp] lemma leftOrthogonalIn_top (D : ObjectProperty C) :
    leftOrthogonalIn ⊤ D = D.leftOrthogonal := inf_top_eq _

lemma rightOrthogonalIn_antitone (X : ObjectProperty C) {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    rightOrthogonalIn X D₂ ≤ rightOrthogonalIn X D₁ :=
  inf_le_inf_right X (antitone_rightOrthogonal h)

lemma leftOrthogonalIn_antitone (X : ObjectProperty C) {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    leftOrthogonalIn X D₂ ≤ leftOrthogonalIn X D₁ :=
  inf_le_inf_right X (antitone_leftOrthogonal h)

/-- Relative right Hom-orthogonal closure under pseudo-kernels inside `X`. -/
theorem rightOrthogonalIn_of_isPseudoKernel (X D : ObjectProperty C) {A B Z : C}
    {f : A ⟶ B} {g : B ⟶ Z} (hfg : IsPseudoKernel f g)
    (hA : rightOrthogonalIn X D A) (hZ : rightOrthogonalIn X D Z) (hB : X B) :
    rightOrthogonalIn X D B := ⟨rightOrthogonal_of_isPseudoKernel D hfg hA.1 hZ.1, hB⟩

/-- Relative left Hom-orthogonal closure under pseudo-cokernels inside `X`. -/
theorem leftOrthogonalIn_of_isPseudoCokernel (X D : ObjectProperty C) {A B Z : C}
    {f : A ⟶ B} {g : B ⟶ Z} (hfg : IsPseudoCokernel f g)
    (hA : leftOrthogonalIn X D A) (hZ : leftOrthogonalIn X D Z) (hB : X B) :
    leftOrthogonalIn X D B := ⟨leftOrthogonal_of_isPseudoCokernel D hfg hA.1 hZ.1, hB⟩

/-- Relative Galois adjunction between `leftOrthogonalIn X` and `rightOrthogonalIn X`. -/
theorem le_leftOrthogonalIn_iff_le_rightOrthogonalIn {X P Q : ObjectProperty C}
    (hP : P ≤ X) (hQ : Q ≤ X) : P ≤ leftOrthogonalIn X Q ↔ Q ≤ rightOrthogonalIn X P := by
  rw [leftOrthogonalIn_def, rightOrthogonalIn_def, le_inf_iff, le_inf_iff,
    and_iff_left hP, and_iff_left hQ, le_leftOrthogonal_iff_le_rightOrthogonal]

/-- Relative triple-orthogonal stabilization for `rightOrthogonalIn` on `D ≤ X`. -/
theorem rightOrthogonalIn_leftOrthogonalIn_rightOrthogonalIn {X D : ObjectProperty C}
    (hD : D ≤ X) :
    rightOrthogonalIn X (leftOrthogonalIn X (rightOrthogonalIn X D)) = rightOrthogonalIn X D :=
  le_antisymm (rightOrthogonalIn_antitone X
      ((le_leftOrthogonalIn_iff_le_rightOrthogonalIn hD (rightOrthogonalIn_le X D)).mpr le_rfl))
    ((le_leftOrthogonalIn_iff_le_rightOrthogonalIn (leftOrthogonalIn_le X _)
      (rightOrthogonalIn_le X D)).mp le_rfl)

/-- Relative triple-orthogonal stabilization for `leftOrthogonalIn` on `D ≤ X`. -/
theorem leftOrthogonalIn_rightOrthogonalIn_leftOrthogonalIn {X D : ObjectProperty C}
    (hD : D ≤ X) :
    leftOrthogonalIn X (rightOrthogonalIn X (leftOrthogonalIn X D)) = leftOrthogonalIn X D :=
  le_antisymm (leftOrthogonalIn_antitone X
      ((le_leftOrthogonalIn_iff_le_rightOrthogonalIn (leftOrthogonalIn_le X D) hD).mp le_rfl))
    ((le_leftOrthogonalIn_iff_le_rightOrthogonalIn (leftOrthogonalIn_le X D)
      (rightOrthogonalIn_le X _)).mpr le_rfl)

/-- Mixed triple-orthogonal stabilization (`leftOrthogonalIn`). -/
@[simp] theorem leftOrthogonalIn_rightOrthogonal_leftOrthogonalIn (X D : ObjectProperty C) :
    leftOrthogonalIn X (leftOrthogonalIn X D).rightOrthogonal = leftOrthogonalIn X D :=
  le_antisymm ((leftOrthogonalIn_antitone X
    (antitone_rightOrthogonal (leftOrthogonalIn_le_leftOrthogonal X D))).trans_eq
    (by rw [leftOrthogonalIn_def, D.leftOrthogonal_rightOrthogonal_leftOrthogonal]; rfl))
    (le_inf (leftOrthogonalIn X D).le_leftOrthogonal_rightOrthogonal (leftOrthogonalIn_le X D))

/-- Mixed triple-orthogonal stabilization (`rightOrthogonalIn`). -/
@[simp] theorem rightOrthogonalIn_leftOrthogonal_rightOrthogonalIn (X D : ObjectProperty C) :
    rightOrthogonalIn X (rightOrthogonalIn X D).leftOrthogonal = rightOrthogonalIn X D :=
  le_antisymm ((rightOrthogonalIn_antitone X
    (antitone_leftOrthogonal (rightOrthogonalIn_le_rightOrthogonal X D))).trans_eq
    (by rw [rightOrthogonalIn_def, D.rightOrthogonal_leftOrthogonal_rightOrthogonal]; rfl))
    (le_inf (rightOrthogonalIn X D).le_rightOrthogonal_leftOrthogonal (rightOrthogonalIn_le X D))

/-- `(T, F)` is a **weak torsion pair in `X`** if `T ≤ X`, `F ≤ X`, `rightOrthogonalIn X T = F`,
and `leftOrthogonalIn X F = T`. -/
@[expose] def IsWeakTorsionPairIn (X T F : ObjectProperty C) : Prop :=
  T ≤ X ∧ F ≤ X ∧ rightOrthogonalIn X T = F ∧ leftOrthogonalIn X F = T

lemma isWeakTorsionPairIn_def (X T F : ObjectProperty C) : IsWeakTorsionPairIn X T F =
    (T ≤ X ∧ F ≤ X ∧ rightOrthogonalIn X T = F ∧ leftOrthogonalIn X F = T) := rfl

@[grind =] lemma isWeakTorsionPairIn_iff (X T F : ObjectProperty C) :
    IsWeakTorsionPairIn X T F ↔
      T ≤ X ∧ F ≤ X ∧ rightOrthogonalIn X T = F ∧ leftOrthogonalIn X F = T := Iff.rfl

/-- Containment `T ≤ X` and `F ≤ X` follows from the relative orthogonal equations. -/
theorem isWeakTorsionPairIn_iff_orthogonalIn_eq (X T F : ObjectProperty C) :
    IsWeakTorsionPairIn X T F ↔ rightOrthogonalIn X T = F ∧ leftOrthogonalIn X F = T :=
  ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₂ ▸ leftOrthogonalIn_le X F, h₁ ▸ rightOrthogonalIn_le X T, h₁, h₂⟩⟩

namespace IsWeakTorsionPairIn
section
variable {X T F : ObjectProperty C} (h : IsWeakTorsionPairIn X T F)
include h
lemma left_le : T ≤ X := h.1

lemma right_le : F ≤ X := h.2.1

lemma rightOrthogonalIn_eq : rightOrthogonalIn X T = F := h.2.2.1

lemma leftOrthogonalIn_eq : leftOrthogonalIn X F = T := h.2.2.2

/-- Every morphism from `T` to `F` vanishes in a weak torsion pair in `X`. -/
theorem hom_eq_zero {A B : C} (f : A ⟶ B) (hA : T A) (hB : F B) : f = 0 :=
  ((h.rightOrthogonalIn_eq ▸ hB).1) f hA

/-- Every object belonging to both `T` and `F` is a zero object. -/
theorem isZero_of_mem {A : C} (hT : T A) (hF : F A) : IsZero A :=
  (IsZero.iff_id_eq_zero A).mpr (h.hom_eq_zero (𝟙 A) hT hF)

/-- In a weak torsion pair `(T, F)` in `X`, `T ⊓ F = IsZero ⊓ X`. -/
theorem inf_eq_isZero_inf : T ⊓ F = IsZero (C := C) ⊓ X := by
  ext A; exact ⟨fun ⟨hT, hF⟩ ↦ ⟨h.isZero_of_mem hT hF, h.left_le A hT⟩, fun ⟨h0, hXA⟩ ↦
    ⟨h.leftOrthogonalIn_eq ▸ ⟨fun _ f _ ↦ h0.eq_of_src f 0, hXA⟩,
      h.rightOrthogonalIn_eq ▸ ⟨fun _ f _ ↦ h0.eq_of_tgt f 0, hXA⟩⟩⟩

/-- When `X` is closed under isomorphisms, so is `T`. -/
theorem isClosedUnderIsomorphisms_left [X.IsClosedUnderIsomorphisms] :
    T.IsClosedUnderIsomorphisms := h.leftOrthogonalIn_eq ▸ inferInstance

/-- When `X` is closed under isomorphisms, so is `F`. -/
theorem isClosedUnderIsomorphisms_right [X.IsClosedUnderIsomorphisms] :
    F.IsClosedUnderIsomorphisms := h.rightOrthogonalIn_eq ▸ inferInstance
end
end IsWeakTorsionPairIn

/-- A weak torsion pair inside `⊤` is precisely a weak torsion pair in `C`. -/
theorem isWeakTorsionPairIn_top_iff (T F : ObjectProperty C) :
    IsWeakTorsionPairIn ⊤ T F ↔ IsWeakTorsionPair T F := by
  simp [isWeakTorsionPairIn_iff, rightOrthogonalIn_top, leftOrthogonalIn_top]

/-- The set of weak torsion pairs inside `X`. -/
@[expose] def weakTorsionPairsIn (X : ObjectProperty C) :
    Set (ObjectProperty C × ObjectProperty C) :=
  {p | IsWeakTorsionPairIn X p.1 p.2}

lemma weakTorsionPairsIn_def (X : ObjectProperty C) :
    weakTorsionPairsIn X = {p | IsWeakTorsionPairIn X p.1 p.2} := rfl

@[simp, grind =] lemma mem_weakTorsionPairsIn_iff (X : ObjectProperty C)
    (p : ObjectProperty C × ObjectProperty C) :
    p ∈ weakTorsionPairsIn X ↔ IsWeakTorsionPairIn X p.1 p.2 := Iff.rfl

@[simp] theorem weakTorsionPairsIn_top :
    weakTorsionPairsIn (⊤ : ObjectProperty C) = weakTorsionPairs C := by
  ext p; exact isWeakTorsionPairIn_top_iff p.1 p.2

private lemma rightOrthogonal_inverseImage_ι (X D : ObjectProperty C) :
    (D.inverseImage X.ι).rightOrthogonal = (rightOrthogonalIn X (D ⊓ X)).inverseImage X.ι := by
  rw [← inverseImage_ι_rightOrthogonal_strictMap_ι, strictMap_ι_inverseImage_ι_eq_inf]
  ext B; exact ⟨fun h ↦ ⟨h, B.property⟩, fun h ↦ h.1⟩

private lemma leftOrthogonal_inverseImage_ι (X D : ObjectProperty C) :
    (D.inverseImage X.ι).leftOrthogonal = (leftOrthogonalIn X (D ⊓ X)).inverseImage X.ι := by
  rw [← inverseImage_ι_leftOrthogonal_strictMap_ι, strictMap_ι_inverseImage_ι_eq_inf]
  ext A; exact ⟨fun h ↦ ⟨h, A.property⟩, fun h ↦ h.1⟩

/-- `(T, F)` is a weak torsion pair in `X` iff `T ≤ X`, `F ≤ X`, and their inverse images along
`X.ι` form a weak torsion pair in `X.FullSubcategory`. -/
theorem isWeakTorsionPairIn_iff_fullSubcategory (X T F : ObjectProperty C) :
    IsWeakTorsionPairIn X T F ↔
      T ≤ X ∧ F ≤ X ∧ IsWeakTorsionPair (T.inverseImage X.ι) (F.inverseImage X.ι) := by
  refine ⟨fun h ↦ ⟨h.left_le, h.right_le, ?_, ?_⟩, fun ⟨hT, hF, hTF, hFT⟩ ↦ ⟨hT, hF, ?_, ?_⟩⟩
  · rw [rightOrthogonal_inverseImage_ι, inf_of_le_left h.left_le, h.rightOrthogonalIn_eq]
  · rw [leftOrthogonal_inverseImage_ι, inf_of_le_left h.right_le, h.leftOrthogonalIn_eq]
  · rw [rightOrthogonalIn_def, ← strictMap_ι_inverseImage_ι_eq_inf,
      ← strictMap_ι_inverseImage_ι hT, inverseImage_ι_rightOrthogonal_strictMap_ι, hTF,
      strictMap_ι_inverseImage_ι hF]
  · rw [leftOrthogonalIn_def, ← strictMap_ι_inverseImage_ι_eq_inf,
      ← strictMap_ι_inverseImage_ι hF, inverseImage_ι_leftOrthogonal_strictMap_ι, hFT,
      strictMap_ι_inverseImage_ι hT]

/-- Canonical bijection between `weakTorsionPairsIn X` and `weakTorsionPairs X.FullSubcategory`
via `inverseImage X.ι` and `strictMap X.ι`. -/
@[expose] def weakTorsionPairsInEquivFullSubcategory (X : ObjectProperty C) :
    weakTorsionPairsIn X ≃ weakTorsionPairs X.FullSubcategory where
  toFun p := ⟨(p.val.1.inverseImage X.ι, p.val.2.inverseImage X.ι),
    ((isWeakTorsionPairIn_iff_fullSubcategory X p.val.1 p.val.2).mp p.property).2.2⟩
  invFun q := ⟨(q.val.1.strictMap X.ι, q.val.2.strictMap X.ι), by
    rw [mem_weakTorsionPairsIn_iff, isWeakTorsionPairIn_iff_fullSubcategory,
      inverseImage_ι_strictMap_ι, inverseImage_ι_strictMap_ι]
    exact ⟨strictMap_ι_le q.val.1, strictMap_ι_le q.val.2, q.property⟩⟩
  left_inv p := Subtype.ext (Prod.ext
    (strictMap_ι_inverseImage_ι p.property.left_le)
      (strictMap_ι_inverseImage_ι p.property.right_le))
  right_inv q := Subtype.ext (Prod.ext
    (inverseImage_ι_strictMap_ι q.val.1) (inverseImage_ι_strictMap_ι q.val.2))

@[simp, grind =] lemma weakTorsionPairsInEquivFullSubcategory_apply_coe (X : ObjectProperty C)
    (p : weakTorsionPairsIn X) : ((weakTorsionPairsInEquivFullSubcategory X p) :
      ObjectProperty X.FullSubcategory × ObjectProperty X.FullSubcategory) =
      (p.val.1.inverseImage X.ι, p.val.2.inverseImage X.ι) := rfl

@[simp, grind =] lemma weakTorsionPairsInEquivFullSubcategory_symm_apply_coe (X : ObjectProperty C)
    (q : weakTorsionPairs X.FullSubcategory) : ((weakTorsionPairsInEquivFullSubcategory X).symm q :
      ObjectProperty C × ObjectProperty C) = (q.val.1.strictMap X.ι, q.val.2.strictMap X.ι) := rfl

/-- Weak torsion pair `({}^⊥(T^⊥), T^⊥)` generated by the first component (`f_C`). -/
@[expose] def weakTorsionPairLeft (p : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C := (p.1.rightOrthogonal.leftOrthogonal, p.1.rightOrthogonal)

/-- Weak torsion pair `({}^⊥ F, ({}^⊥ F)^⊥)` cogenerated by the second component (`g_C`). -/
@[expose] def weakTorsionPairRight (p : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C := (p.2.leftOrthogonal, p.2.leftOrthogonal.rightOrthogonal)

/-- Relative transfer map generated by the first component inside `X` (`f^X_C`). -/
@[expose] def weakTorsionPairLeftIn (X : ObjectProperty C) (p : ObjectProperty C × ObjectProperty C)
  :
    ObjectProperty C × ObjectProperty C :=
  (leftOrthogonalIn X (rightOrthogonalIn X (p.1 ⊓ X)), rightOrthogonalIn X (p.1 ⊓ X))

/-- Relative transfer map cogenerated by the second component inside `X` (`g^X_C`). -/
@[expose] def weakTorsionPairRightIn (X : ObjectProperty C)
    (p : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C :=
  (leftOrthogonalIn X (p.2 ⊓ X), rightOrthogonalIn X (leftOrthogonalIn X (p.2 ⊓ X)))

section TransferAPI
variable (X : ObjectProperty C) (p : ObjectProperty C × ObjectProperty C)
lemma weakTorsionPairLeft_def :
    weakTorsionPairLeft p = (p.1.rightOrthogonal.leftOrthogonal, p.1.rightOrthogonal) := rfl

@[simp, grind =] lemma weakTorsionPairLeft_fst :
    (weakTorsionPairLeft p).1 = p.1.rightOrthogonal.leftOrthogonal := rfl

@[simp, grind =] lemma weakTorsionPairLeft_snd :
    (weakTorsionPairLeft p).2 = p.1.rightOrthogonal := rfl

/-- `weakTorsionPairLeft p` lies in `weakTorsionPairs C`. -/
theorem weakTorsionPairLeft_mem : weakTorsionPairLeft p ∈ weakTorsionPairs C :=
  isWeakTorsionPair_rightOrthogonal p.1

lemma weakTorsionPairRight_def :
    weakTorsionPairRight p = (p.2.leftOrthogonal, p.2.leftOrthogonal.rightOrthogonal) := rfl

@[simp, grind =] lemma weakTorsionPairRight_fst :
    (weakTorsionPairRight p).1 = p.2.leftOrthogonal := rfl

@[simp, grind =] lemma weakTorsionPairRight_snd :
    (weakTorsionPairRight p).2 = p.2.leftOrthogonal.rightOrthogonal := rfl

/-- `weakTorsionPairRight p` lies in `weakTorsionPairs C`. -/
theorem weakTorsionPairRight_mem : weakTorsionPairRight p ∈ weakTorsionPairs C :=
  isWeakTorsionPair_leftOrthogonal p.2

lemma weakTorsionPairLeftIn_def : weakTorsionPairLeftIn X p =
    (leftOrthogonalIn X (rightOrthogonalIn X (p.1 ⊓ X)), rightOrthogonalIn X (p.1 ⊓ X)) := rfl

@[simp, grind =] lemma weakTorsionPairLeftIn_fst :
    (weakTorsionPairLeftIn X p).1 = leftOrthogonalIn X (rightOrthogonalIn X (p.1 ⊓ X)) := rfl

@[simp, grind =] lemma weakTorsionPairLeftIn_snd :
    (weakTorsionPairLeftIn X p).2 = rightOrthogonalIn X (p.1 ⊓ X) := rfl

@[simp] lemma weakTorsionPairLeftIn_pairInter :
    weakTorsionPairLeftIn X (pairInter X p) = weakTorsionPairLeftIn X p :=
  Prod.ext (by simp) (by simp)

/-- `weakTorsionPairLeftIn X p` lies in `weakTorsionPairsIn X`. -/
theorem weakTorsionPairLeftIn_mem : weakTorsionPairLeftIn X p ∈ weakTorsionPairsIn X := by
  rw [mem_weakTorsionPairsIn_iff, isWeakTorsionPairIn_iff_orthogonalIn_eq]
  exact ⟨rightOrthogonalIn_leftOrthogonalIn_rightOrthogonalIn inf_le_right, rfl⟩

lemma weakTorsionPairRightIn_def : weakTorsionPairRightIn X p =
    (leftOrthogonalIn X (p.2 ⊓ X), rightOrthogonalIn X (leftOrthogonalIn X (p.2 ⊓ X))) := rfl

@[simp, grind =] lemma weakTorsionPairRightIn_fst :
    (weakTorsionPairRightIn X p).1 = leftOrthogonalIn X (p.2 ⊓ X) := rfl

@[simp, grind =] lemma weakTorsionPairRightIn_snd :
    (weakTorsionPairRightIn X p).2 = rightOrthogonalIn X (leftOrthogonalIn X (p.2 ⊓ X)) := rfl

@[simp] lemma weakTorsionPairRightIn_pairInter :
    weakTorsionPairRightIn X (pairInter X p) = weakTorsionPairRightIn X p :=
  Prod.ext (by simp) (by simp)

/-- `weakTorsionPairRightIn X p` lies in `weakTorsionPairsIn X`. -/
theorem weakTorsionPairRightIn_mem : weakTorsionPairRightIn X p ∈ weakTorsionPairsIn X := by
  rw [mem_weakTorsionPairsIn_iff, isWeakTorsionPairIn_iff_orthogonalIn_eq]
  exact ⟨rfl, leftOrthogonalIn_rightOrthogonalIn_leftOrthogonalIn inf_le_right⟩
end TransferAPI

@[simp] lemma weakTorsionPairLeftIn_top (p : ObjectProperty C × ObjectProperty C) :
    weakTorsionPairLeftIn ⊤ p = weakTorsionPairLeft p := Prod.ext (by simp) (by simp)

@[simp] lemma weakTorsionPairRightIn_top (p : ObjectProperty C × ObjectProperty C) :
    weakTorsionPairRightIn ⊤ p = weakTorsionPairRight p := Prod.ext (by simp) (by simp)

section FixedAndNested
variable {X Y : ObjectProperty C} {p : ObjectProperty C × ObjectProperty C}
/-- `weakTorsionPairLeft` fixes every weak torsion pair in `C`. -/
theorem weakTorsionPairLeft_eq_self_of_mem (hp : p ∈ weakTorsionPairs C) :
    weakTorsionPairLeft p = p :=
  Prod.ext (by rw [weakTorsionPairLeft_fst, hp.rightOrthogonal_eq, hp.leftOrthogonal_eq])
    (by rw [weakTorsionPairLeft_snd, hp.rightOrthogonal_eq])

/-- `weakTorsionPairRight` fixes every weak torsion pair in `C`. -/
theorem weakTorsionPairRight_eq_self_of_mem (hp : p ∈ weakTorsionPairs C) :
    weakTorsionPairRight p = p :=
  Prod.ext (by rw [weakTorsionPairRight_fst, hp.leftOrthogonal_eq])
    (by rw [weakTorsionPairRight_snd, hp.leftOrthogonal_eq, hp.rightOrthogonal_eq])

/-- If `pairInter X p ∈ weakTorsionPairsIn X`, then `weakTorsionPairLeftIn X p = pairInter X p`. -/
theorem weakTorsionPairLeftIn_eq_pairInter_of_mem (hp : pairInter X p ∈ weakTorsionPairsIn X) :
    weakTorsionPairLeftIn X p = pairInter X p := by
  have hTF := hp.rightOrthogonalIn_eq; have hFT := hp.leftOrthogonalIn_eq
  rw [pairInter_fst, pairInter_snd] at hTF hFT
  exact Prod.ext (by rw [weakTorsionPairLeftIn_fst, pairInter_fst, hTF, hFT])
    (by rw [weakTorsionPairLeftIn_snd, pairInter_snd, hTF])

/-- If `pairInter X p ∈ weakTorsionPairsIn X`, then `weakTorsionPairRightIn X p = pairInter X p`. -/
theorem weakTorsionPairRightIn_eq_pairInter_of_mem (hp : pairInter X p ∈ weakTorsionPairsIn X) :
    weakTorsionPairRightIn X p = pairInter X p := by
  have hTF := hp.rightOrthogonalIn_eq; have hFT := hp.leftOrthogonalIn_eq
  rw [pairInter_fst, pairInter_snd] at hTF hFT
  exact Prod.ext (by rw [weakTorsionPairRightIn_fst, pairInter_fst, hFT])
    (by rw [weakTorsionPairRightIn_snd, pairInter_snd, hFT, hTF])

/-- Nested retraction: for `X ≤ Y` and `p ∈ weakTorsionPairsIn X`,
`pairInter X (weakTorsionPairLeftIn Y p) = p`. -/
theorem pairInter_weakTorsionPairLeftIn_eq_self_of_le (hXY : X ≤ Y)
    (hp : p ∈ weakTorsionPairsIn X) : pairInter X (weakTorsionPairLeftIn Y p) = p := by
  have h1Y : p.1 ⊓ Y = p.1 := inf_of_le_left (hp.left_le.trans hXY)
  refine Prod.ext ?_ ?_
  · rw [pairInter_fst, weakTorsionPairLeftIn_fst, h1Y, leftOrthogonalIn_def, inf_assoc,
      inf_of_le_right hXY, ← leftOrthogonalIn_def]
    exact le_antisymm ((leftOrthogonalIn_antitone X
      (hp.rightOrthogonalIn_eq ▸ inf_le_inf_left _ hXY)).trans (le_of_eq hp.leftOrthogonalIn_eq))
      (le_inf ((le_leftOrthogonal_iff_le_rightOrthogonal _ _).mpr
        (rightOrthogonalIn_le_rightOrthogonal Y p.1)) hp.left_le)
  · rw [pairInter_snd, weakTorsionPairLeftIn_snd, h1Y, rightOrthogonalIn_def, inf_assoc,
      inf_of_le_right hXY, ← rightOrthogonalIn_def, hp.rightOrthogonalIn_eq]

/-- Nested retraction: for `X ≤ Y` and `p ∈ weakTorsionPairsIn X`,
`pairInter X (weakTorsionPairRightIn Y p) = p`. -/
theorem pairInter_weakTorsionPairRightIn_eq_self_of_le (hXY : X ≤ Y)
    (hp : p ∈ weakTorsionPairsIn X) : pairInter X (weakTorsionPairRightIn Y p) = p := by
  have h2Y : p.2 ⊓ Y = p.2 := inf_of_le_left (hp.right_le.trans hXY)
  refine Prod.ext ?_ ?_
  · rw [pairInter_fst, weakTorsionPairRightIn_fst, h2Y, leftOrthogonalIn_def, inf_assoc,
      inf_of_le_right hXY, ← leftOrthogonalIn_def, hp.leftOrthogonalIn_eq]
  · rw [pairInter_snd, weakTorsionPairRightIn_snd, h2Y, rightOrthogonalIn_def, inf_assoc,
      inf_of_le_right hXY, ← rightOrthogonalIn_def]
    exact le_antisymm ((rightOrthogonalIn_antitone X
      (hp.leftOrthogonalIn_eq ▸ inf_le_inf_left _ hXY)).trans (le_of_eq hp.rightOrthogonalIn_eq))
      (le_inf ((le_leftOrthogonal_iff_le_rightOrthogonal _ _).mp
        (leftOrthogonalIn_le_leftOrthogonal Y p.2)) hp.right_le)

/-- For `X ≤ Y` and `p ∈ weakTorsionPairsIn X`, `f^X (f^Y p) = p`. -/
theorem weakTorsionPairLeftIn_of_mem_of_le (hXY : X ≤ Y) (hp : p ∈ weakTorsionPairsIn X) :
    weakTorsionPairLeftIn X (weakTorsionPairLeftIn Y p) = p := by
  have h := pairInter_weakTorsionPairLeftIn_eq_self_of_le hXY hp
  rw [weakTorsionPairLeftIn_eq_pairInter_of_mem (h.symm ▸ hp), h]

/-- For `X ≤ Y` and `p ∈ weakTorsionPairsIn X`, `g^X (f^Y p) = p`. -/
theorem weakTorsionPairRightIn_leftIn_of_le (hXY : X ≤ Y) (hp : p ∈ weakTorsionPairsIn X) :
    weakTorsionPairRightIn X (weakTorsionPairLeftIn Y p) = p := by
  have h := pairInter_weakTorsionPairLeftIn_eq_self_of_le hXY hp
  rw [weakTorsionPairRightIn_eq_pairInter_of_mem (h.symm ▸ hp), h]

/-- For `X ≤ Y` and `p ∈ weakTorsionPairsIn X`, `f^X (g^Y p) = p`. -/
theorem weakTorsionPairLeftIn_rightIn_of_le (hXY : X ≤ Y) (hp : p ∈ weakTorsionPairsIn X) :
    weakTorsionPairLeftIn X (weakTorsionPairRightIn Y p) = p := by
  have h := pairInter_weakTorsionPairRightIn_eq_self_of_le hXY hp
  rw [weakTorsionPairLeftIn_eq_pairInter_of_mem (h.symm ▸ hp), h]

/-- For `X ≤ Y` and `p ∈ weakTorsionPairsIn X`, `g^X (g^Y p) = p`. -/
theorem weakTorsionPairRightIn_of_mem_of_le (hXY : X ≤ Y) (hp : p ∈ weakTorsionPairsIn X) :
    weakTorsionPairRightIn X (weakTorsionPairRightIn Y p) = p := by
  have h := pairInter_weakTorsionPairRightIn_eq_self_of_le hXY hp
  rw [weakTorsionPairRightIn_eq_pairInter_of_mem (h.symm ▸ hp), h]

@[simp] lemma pairInter_weakTorsionPairLeft_eq_self (hp : p ∈ weakTorsionPairsIn X) :
    pairInter X (weakTorsionPairLeft p) = p :=
  weakTorsionPairLeftIn_top p ▸ pairInter_weakTorsionPairLeftIn_eq_self_of_le le_top hp

@[simp] lemma pairInter_weakTorsionPairRight_eq_self (hp : p ∈ weakTorsionPairsIn X) :
    pairInter X (weakTorsionPairRight p) = p :=
  weakTorsionPairRightIn_top p ▸ pairInter_weakTorsionPairRightIn_eq_self_of_le le_top hp

@[simp] lemma weakTorsionPairLeftIn_left_eq_self (hp : p ∈ weakTorsionPairsIn X) :
    weakTorsionPairLeftIn X (weakTorsionPairLeft p) = p :=
  weakTorsionPairLeftIn_top p ▸ weakTorsionPairLeftIn_of_mem_of_le le_top hp

@[simp] lemma weakTorsionPairRightIn_left_eq_self (hp : p ∈ weakTorsionPairsIn X) :
    weakTorsionPairRightIn X (weakTorsionPairLeft p) = p :=
  weakTorsionPairLeftIn_top p ▸ weakTorsionPairRightIn_leftIn_of_le le_top hp

@[simp] lemma weakTorsionPairLeftIn_right_eq_self (hp : p ∈ weakTorsionPairsIn X) :
    weakTorsionPairLeftIn X (weakTorsionPairRight p) = p :=
  weakTorsionPairRightIn_top p ▸ weakTorsionPairLeftIn_rightIn_of_le le_top hp

@[simp] lemma weakTorsionPairRightIn_right_eq_self (hp : p ∈ weakTorsionPairsIn X) :
    weakTorsionPairRightIn X (weakTorsionPairRight p) = p :=
  weakTorsionPairRightIn_top p ▸ weakTorsionPairRightIn_of_mem_of_le le_top hp

/-- Every weak torsion pair in `X` (`X ≤ Y`) arises by intersecting a weak torsion pair in `Y`. -/
theorem exists_mem_weakTorsionPairsIn_pairInter_eq_of_le (hXY : X ≤ Y)
    (hp : p ∈ weakTorsionPairsIn X) : ∃ q ∈ weakTorsionPairsIn Y, pairInter X q = p :=
  ⟨weakTorsionPairLeftIn Y p, weakTorsionPairLeftIn_mem Y p,
    pairInter_weakTorsionPairLeftIn_eq_self_of_le hXY hp⟩

/-- Every weak torsion pair in `X` arises by intersecting an ambient weak torsion pair in `C`. -/
theorem exists_mem_weakTorsionPairs_pairInter_eq (hp : p ∈ weakTorsionPairsIn X) :
    ∃ q ∈ weakTorsionPairs C, pairInter X q = p :=
  ⟨weakTorsionPairLeft p, weakTorsionPairLeft_mem p, pairInter_weakTorsionPairLeft_eq_self hp⟩
end FixedAndNested
end RelativeOrthogonal

section AddClosure
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteBiproducts C]

/-- The **additive closure** `addClosure D` of `D`: retracts (direct summands) of finite biproducts
`⨁ (f : Fin n → C)` of objects in `D`. -/
@[expose] def addClosure (D : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∃ (n : ℕ) (f : Fin n → C), (∀ i, D (f i)) ∧ Nonempty (Retract X (⨁ f))

lemma addClosure_def (D : ObjectProperty C) : addClosure D = fun X ↦
    ∃ (n : ℕ) (f : Fin n → C), (∀ i, D (f i)) ∧ Nonempty (Retract X (⨁ f)) := rfl

@[grind =] lemma addClosure_iff (D : ObjectProperty C) (X : C) : addClosure D X ↔
    ∃ (n : ℕ) (f : Fin n → C), (∀ i, D (f i)) ∧ Nonempty (Retract X (⨁ f)) := Iff.rfl

/-- Every `Fin n`-indexed biproduct of objects in `D` belongs to `addClosure D`. -/
theorem biproduct_mem_addClosure {D : ObjectProperty C} {n : ℕ} (f : Fin n → C)
    (hf : ∀ i, D (f i)) : addClosure D (⨁ f) := ⟨n, f, hf, ⟨Retract.refl _⟩⟩

/-- Every finite-indexed biproduct (universe `w`) of objects in `D` lies in `addClosure D`. -/
theorem biproduct_mem_addClosure_of_finite {D : ObjectProperty C} {J : Type w} [Finite J]
    (f : J → C) [HasBiproduct f] (hf : ∀ j, D (f j)) : addClosure D (⨁ f) :=
  let ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  ⟨n, f ∘ e.symm, fun i ↦ hf (e.symm i),
    ⟨(biproduct.whiskerEquiv e fun _ ↦ eqToIso (by simp)).retract⟩⟩

/-- Every object property `D` is contained in `addClosure D`. -/
theorem le_addClosure (D : ObjectProperty C) : D ≤ addClosure D := fun X hX ↦
  ⟨1, fun _ ↦ X, fun _ ↦ hX,
    ⟨⟨biproduct.ι (fun _ : Fin 1 ↦ X) 0, biproduct.π (fun _ : Fin 1 ↦ X) 0, by simp⟩⟩⟩

/-- `addClosure` is monotone with respect to inclusion of object properties. -/
theorem addClosure_mono {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    addClosure D₁ ≤ addClosure D₂ := fun _ ⟨n, f, hf, r⟩ ↦ ⟨n, f, fun i ↦ h _ (hf i), r⟩

/-- `addClosure D` is stable under retracts (and hence automatically closed under isomorphisms). -/
instance instIsStableUnderRetractsAddClosure (D : ObjectProperty C) :
    (addClosure D).IsStableUnderRetracts where
  of_retract r := fun ⟨n, f, hf, ⟨r'⟩⟩ ↦ ⟨n, f, hf, ⟨r.trans r'⟩⟩

/-- `addClosure D` contains a zero object (the empty biproduct `⨁ Fin.elim0`). -/
instance instContainsZeroAddClosure (D : ObjectProperty C) : (addClosure D).ContainsZero where
  exists_zero := ⟨⨁ (Fin.elim0 : Fin 0 → C), TauCeti.isZero_biproduct_of_isEmpty _,
    0, Fin.elim0, fun i ↦ i.elim0, ⟨Retract.refl _⟩⟩

/-- `addClosure D` is closed under binary biproducts. -/
theorem biprod_mem_addClosure {D : ObjectProperty C} {X Y : C} [HasBinaryBiproduct X Y]
    (hX : addClosure D X) (hY : addClosure D Y) : addClosure D (X ⊞ Y) := by
  let _ : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  obtain ⟨n, f, hf, ⟨e⟩⟩ := hX; obtain ⟨m, g, hg, ⟨e'⟩⟩ := hY
  let fg : Fin (n + m) → C := Sum.elim f g ∘ finSumFinEquiv.symm
  have hfg : ∀ k, D (fg k) := fun k ↦ by
    cases h : finSumFinEquiv.symm k with
    | inl i => simpa [fg, h] using hf i
    | inr j => simpa [fg, h] using hg j
  have : HasBiproduct (Sum.elim f g) := TauCeti.hasBiproduct_sum_elim f g
  exact ⟨n + m, fg, hfg, ⟨Retract.trans { i := biprod.map e.i e'.i, r := biprod.map e.r e'.r }
    ((TauCeti.biproductSumIso f g).symm ≪≫ biproduct.whiskerEquiv finSumFinEquiv
      fun _ ↦ eqToIso (by simp [fg])).retract⟩⟩

/-- `addClosure D` is closed under finite products (equivalently, finite biproducts). -/
instance instIsClosedUnderFiniteProductsAddClosure (D : ObjectProperty C) :
    (addClosure D).IsClosedUnderFiniteProducts := by
  let _ : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have : (addClosure D).IsClosedUnderBinaryProducts :=
    isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ ↦ biprod_mem_addClosure
  exact .mk'

/-- Universal property: `addClosure D` is the smallest retract-stable, finite-product-closed
object property containing `D`. -/
theorem addClosure_le_iff {D Q : ObjectProperty C} [Q.IsStableUnderRetracts]
    [Q.IsClosedUnderFiniteProducts] : addClosure D ≤ Q ↔ D ≤ Q :=
  ⟨(le_addClosure D).trans, fun h _ ⟨_, f, hf, ⟨r⟩⟩ ↦
    Q.prop_of_retract r (Q.prop_of_isLimit (biproduct.isLimit f) fun j ↦ h _ (hf j.as))⟩

/-- `addClosure` is idempotent. -/
@[simp] theorem addClosure_idem (D : ObjectProperty C) :
    addClosure (addClosure D) = addClosure D :=
  le_antisymm (addClosure_le_iff.mpr le_rfl) (le_addClosure _)

/-- A retract-stable, finite-product-closed property equals its own `addClosure`. -/
theorem addClosure_eq_self (D : ObjectProperty C) [D.IsStableUnderRetracts]
    [D.IsClosedUnderFiniteProducts] : addClosure D = D :=
  le_antisymm (addClosure_le_iff.mpr le_rfl) (le_addClosure _)

/-- The additive closure of `⊥` is `Limits.IsZero`. -/
@[simp] theorem addClosure_bot : addClosure (⊥ : ObjectProperty C) = IsZero (C := C) := by
  ext X; refine ⟨fun ⟨n, f, hf, ⟨r⟩⟩ ↦ ?_, fun hX ↦ ?_⟩
  · have : IsEmpty (Fin n) := ⟨fun i ↦ hf i⟩
    exact _root_.CategoryTheory.ObjectProperty.prop_of_retract (IsZero (C := C)) r
      (TauCeti.isZero_biproduct_of_isEmpty f)
  · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, ⟨⟨0, 0, by rw [zero_comp]; exact hX.eq_of_src _ _⟩⟩⟩

/-- The additive closure of `⊤` is `⊤`. -/
@[simp] theorem addClosure_top : addClosure (⊤ : ObjectProperty C) = ⊤ :=
  le_antisymm le_top (le_addClosure ⊤)

/-- Replacing `D` by `addClosure D` does not change `D.rightOrthogonal`. -/
@[simp] theorem rightOrthogonal_addClosure (D : ObjectProperty C) :
    (addClosure D).rightOrthogonal = D.rightOrthogonal := by
  refine le_antisymm (antitone_rightOrthogonal (le_addClosure D))
    fun Y hY X g ⟨_, f, hf, ⟨r⟩⟩ ↦ ?_
  have hrg : r.r ≫ g = 0 := biproduct.hom_ext' _ _ fun i ↦ by
    rw [comp_zero]; exact hY (biproduct.ι f i ≫ r.r ≫ g) (hf i)
  rw [← Category.id_comp g, ← r.retract, Category.assoc, hrg, comp_zero]

/-- Replacing `D` by `addClosure D` does not change `D.leftOrthogonal`. -/
@[simp] theorem leftOrthogonal_addClosure (D : ObjectProperty C) :
    (addClosure D).leftOrthogonal = D.leftOrthogonal := by
  refine le_antisymm (antitone_leftOrthogonal (le_addClosure D))
    fun X hX Y g ⟨_, f, hf, ⟨r⟩⟩ ↦ ?_
  have hgi : g ≫ r.i = 0 := biproduct.hom_ext _ _ fun i ↦ by
    rw [zero_comp, Category.assoc]; exact hX (g ≫ r.i ≫ biproduct.π f i) (hf i)
  rw [← Category.comp_id g, ← r.retract, ← Category.assoc, hgi, zero_comp]
end AddClosure

section AddClosurePreadditive
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
/-- Bridge to `TauCeti.additiveClosure`: `addClosure (singleton M) = TauCeti.additiveClosure M`. -/
theorem addClosure_singleton_eq_additiveClosure (M : C) :
    addClosure (singleton M) = TauCeti.additiveClosure M :=
  le_antisymm
    (addClosure_le_iff.mpr fun _ hX ↦ by
      rw [singleton_iff] at hX; subst hX; exact TauCeti.additiveClosure_self M)
    (TauCeti.additiveClosure_le_iff.mpr
      (le_addClosure (singleton M) M ((singleton_iff M M).mpr rfl)))
end AddClosurePreadditive

section Witnesses
private abbrev zmodGrp (n : ℕ) : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod n)

private abbrev intGrp : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

private lemma nontriv_addCommGrp : Nontrivial AddCommGrpCat.{0} :=
  ⟨⟨zmodGrp 2, intGrp, fun h ↦ by
    have : Finite ℤ := Eq.mp (congrArg (fun G : AddCommGrpCat.{0} ↦ Finite G) h)
      (inferInstance : Finite (ZMod 2))
    exact not_finite ℤ⟩⟩

private def nsmulKerSubgroup (M : AddCommGrpCat.{0}) (n : ℕ) : AddSubgroup M where
  carrier := {z : M | n • z = 0}
  add_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [nsmul_add, ha, hb, add_zero]
  zero_mem' := by rw [Set.mem_ofPred_eq, nsmul_zero]
  neg_mem' {a} ha := by rw [Set.mem_ofPred_eq] at ha ⊢; rw [smul_neg, ha, neg_zero]

private lemma nsmul_id_eq_zero_iff (M : AddCommGrpCat.{0}) (n : ℕ) :
    n • 𝟙 M = 0 ↔ ∀ x : M, n • x = 0 :=
  ⟨fun h x ↦ congrArg (fun f : M ⟶ M ↦ f.hom x) h, fun h ↦ by ext x; exact h x⟩

private lemma nsmul_id_of_retract {X Y : AddCommGrpCat.{0}} (r : Retract X Y) {n : ℕ}
    (hY : n • 𝟙 Y = 0) : n • 𝟙 X = 0 := by
  calc n • 𝟙 X = n • (r.i ≫ r.r) := by rw [r.retract]
    _ = r.i ≫ (n • 𝟙 Y) ≫ r.r := by
        rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
    _ = 0 := by rw [hY, zero_comp, comp_zero]

private lemma six_nsmul_int_ne_zero : ¬ ∀ x : intGrp, 6 • x = 0 := fun h ↦ by
  have h1 := h (1 : ℤ); rw [nsmul_eq_mul, mul_one] at h1
  exact (by decide : ((6 : ℕ) : ℤ) ≠ 0) h1

/-- Concrete witness for `IsPseudoKernel` / `IsPseudoCokernel` in `AddCommGrpCat.{0}`. -/
theorem exists_nontrivial_isPseudoKernel_and_not :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Preadditive C) (_ : Nontrivial C)
      (A : C) (f g : A ⟶ A),
      IsPseudoKernel (0 : A ⟶ A) (𝟙 A) ∧ ¬ IsPseudoKernel f g ∧
      IsPseudoCokernel (𝟙 A) (0 : A ⟶ A) ∧ ¬ IsPseudoCokernel f g := by
  have hne : (𝟙 (zmodGrp 2) : zmodGrp 2 ⟶ zmodGrp 2) ≠ 0 := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun φ : zmodGrp 2 ⟶ zmodGrp 2 ↦ φ.hom 1) h)
  exact ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, nontriv_addCommGrp, zmodGrp 2, 0, 0,
    ⟨zero_comp, fun _ h hh ↦ ⟨0, by rw [zero_comp]; simpa using hh.symm⟩⟩,
    fun h ↦ let ⟨_, hu⟩ := h.exists_lift (𝟙 _) comp_zero; hne (by simpa using hu.symm),
    ⟨comp_zero, fun _ h hh ↦ ⟨0, by rw [comp_zero]; simpa using hh.symm⟩⟩,
    fun h ↦ let ⟨_, hu⟩ := h.exists_desc (𝟙 _) zero_comp; hne (by simpa using hu.symm)⟩

/-- Concrete witness in `AddCommGrpCat.{0}`: `X = {6-torsion}`, `T = {2-torsion}`, `F = {3-torsion}`
witness `IsWeakTorsionPairIn X T F`, `(T, F) ∉ weakTorsionPairs`, lifting & retracting back. -/
theorem exists_nontrivial_isWeakTorsionPairIn :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Preadditive C) (_ : Nontrivial C)
      (X T F : ObjectProperty C) (_ : T < X) (_ : F < X) (_ : X < ⊤)
      (_ : (T, F) ∉ weakTorsionPairs C) (_ : weakTorsionPairLeft (T, F) ∈ weakTorsionPairs C)
      (_ : weakTorsionPairRight (T, F) ∈ weakTorsionPairs C)
      (_ : pairInter X (weakTorsionPairLeft (T, F)) = (T, F))
      (_ : weakTorsionPairLeftIn X (weakTorsionPairLeft (T, F)) = (T, F))
      (_ : weakTorsionPairRightIn X (weakTorsionPairRight (T, F)) = (T, F)),
      IsWeakTorsionPairIn X T F := by
  let X : ObjectProperty AddCommGrpCat.{0} := fun M ↦ ∀ x : M, 6 • x = 0
  let T : ObjectProperty AddCommGrpCat.{0} := fun M ↦ ∀ x : M, 2 • x = 0
  let F : ObjectProperty AddCommGrpCat.{0} := fun M ↦ ∀ x : M, 3 • x = 0
  have hTX : T ≤ X := fun _ hM x ↦ by change (3 * 2) • x = 0; rw [mul_nsmul', hM x, nsmul_zero]
  have hFX : F ≤ X := fun _ hM x ↦ by change (2 * 3) • x = 0; rw [mul_nsmul', hM x, nsmul_zero]
  have hCop : ∀ {M N : AddCommGrpCat.{0}} (f : N ⟶ M), T N → F M → f = 0 := fun f hN hM ↦ by
    ext x; have h2 : 2 • f.hom x = 0 := by rw [← map_nsmul, hN x, map_zero]
    have hs := succ_nsmul (f.hom x) 2; rw [hM (f.hom x), h2, zero_add] at hs; exact hs.symm
  have hTFIn : rightOrthogonalIn X T = F := by
    ext M; refine ⟨fun ⟨hO, hXM⟩ y ↦ ?_, fun hFM ↦ ⟨fun _ f hTN ↦ hCop f hTN hFM, hFX M hFM⟩⟩
    let K₂ := nsmulKerSubgroup M 2
    have hy : 3 • y ∈ K₂ := by change 2 • (3 • y) = 0; rw [← mul_nsmul']; exact hXM y
    exact congrArg (fun g : AddCommGrpCat.of K₂ ⟶ M ↦ g.hom ⟨3 • y, hy⟩)
      (hO (AddCommGrpCat.ofHom K₂.subtype) (fun z ↦ Subtype.ext z.property))
  have hFTIn : leftOrthogonalIn X F = T := by
    ext M; refine ⟨fun ⟨hO, hXM⟩ x ↦ ?_, fun hTM ↦ ⟨fun _ f hFN ↦ hCop f hTM hFN, hTX M hTM⟩⟩
    let K₃ := nsmulKerSubgroup M 3
    let ψ : M →+ K₃ :=
      { toFun z := ⟨2 • z, by change 3 • (2 • z) = 0; rw [← mul_nsmul']; exact hXM z⟩
        map_zero' := Subtype.ext (nsmul_zero 2)
        map_add' a b := Subtype.ext (nsmul_add a b 2) }
    exact congrArg Subtype.val (congrArg (fun g : M ⟶ AddCommGrpCat.of K₃ ↦ g.hom x)
      (hO (AddCommGrpCat.ofHom ψ) (fun z ↦ Subtype.ext z.property)))
  have hWtpIn : IsWeakTorsionPairIn X T F := ⟨hTX, hFX, hTFIn, hFTIn⟩
  have hNotWtp : (T, F) ∉ weakTorsionPairs AddCommGrpCat.{0} := fun h ↦ by
    have hM₀ : T.rightOrthogonal intGrp := fun _ f hTN ↦ by
      ext x; have hx := congrArg f.hom (hTN x)
      rw [map_nsmul, map_zero, nsmul_eq_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by decide)
    have hTF : T.rightOrthogonal = F := h.1
    exact six_nsmul_int_ne_zero (hFX intGrp (hTF ▸ hM₀))
  have hnXM₀ : ¬ X intGrp := six_nsmul_int_ne_zero
  exact ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, nontriv_addCommGrp, X, T, F,
    lt_of_le_of_ne hTX (fun h ↦ (by decide : ¬ T (zmodGrp 3)) (h.symm ▸ hFX _ (by decide))),
    lt_of_le_of_ne hFX (fun h ↦ (by decide : ¬ F (zmodGrp 2)) (h.symm ▸ hTX _ (by decide))),
    lt_of_le_of_ne le_top (fun h ↦ hnXM₀ (h.symm ▸ trivial)),
    hNotWtp, weakTorsionPairLeft_mem (T, F), weakTorsionPairRight_mem (T, F),
    pairInter_weakTorsionPairLeft_eq_self hWtpIn, weakTorsionPairLeftIn_left_eq_self hWtpIn,
    weakTorsionPairRightIn_right_eq_self hWtpIn, hWtpIn⟩

/-- Negative witness in `AddCommGrpCat.{0}`: `(⊤, ⊤)` fails to be a weak torsion pair. -/
theorem exists_nontrivial_not_isWeakTorsionPairIn :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Preadditive C) (_ : Nontrivial C)
      (X : ObjectProperty C), ¬ IsWeakTorsionPairIn X X X ∧ ¬ IsWeakTorsionPair X X := by
  have hnot : ¬ IsWeakTorsionPair (⊤ : ObjectProperty AddCommGrpCat.{0}) ⊤ := fun h ↦
    one_ne_zero (congrArg (fun f : intGrp ⟶ intGrp ↦ f.hom (1 : ℤ))
      ((h.isZero_of_mem trivial trivial).eq_of_src (𝟙 intGrp) 0))
  exact ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, nontriv_addCommGrp, ⊤,
    fun h ↦ hnot ((isWeakTorsionPairIn_top_iff ⊤ ⊤).mp h), hnot⟩

/-- Concrete witness for `addClosure` in `AddCommGrpCat.{0}`: for `D = {ℤ/2, ℤ/3}`,
`D < addClosure D < ⊤`, with `ℤ/2 ⊞ ℤ/3 ∈ addClosure D \ D` and `ℤ ∉ addClosure D`. -/
theorem exists_nontrivial_addClosure :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Preadditive C) (_ : HasFiniteBiproducts C)
      (_ : Nontrivial C) (D : ObjectProperty C) (X Y : C),
      D < addClosure D ∧ addClosure D < ⊤ ∧ addClosure D X ∧ ¬ D X ∧ ¬ addClosure D Y := by
  let D : ObjectProperty AddCommGrpCat.{0} := singleton (zmodGrp 2) ⊔ singleton (zmodGrp 3)
  have h2 : (2 : ℕ) • 𝟙 (zmodGrp 2) = 0 := (nsmul_id_eq_zero_iff (zmodGrp 2) 2).mpr (by decide)
  have h3 : (3 : ℕ) • 𝟙 (zmodGrp 3) = 0 := (nsmul_id_eq_zero_iff (zmodGrp 3) 3).mpr (by decide)
  have h6₂ : (6 : ℕ) • 𝟙 (zmodGrp 2) = 0 := by
    change (3 * 2) • 𝟙 _ = 0; rw [mul_nsmul', h2, nsmul_zero]
  have h6₃ : (6 : ℕ) • 𝟙 (zmodGrp 3) = 0 := by
    change (2 * 3) • 𝟙 _ = 0; rw [mul_nsmul', h3, nsmul_zero]
  let _ : HasBinaryBiproducts AddCommGrpCat.{0} := hasBinaryBiproducts_of_finite_biproducts _
  have hXmem : addClosure D (zmodGrp 2 ⊞ zmodGrp 3) := biprod_mem_addClosure
    (le_addClosure D _ (Or.inl ((singleton_iff _ _).mpr rfl)))
    (le_addClosure D _ (Or.inr ((singleton_iff _ _).mpr rfl)))
  have hXnotD : ¬ D (zmodGrp 2 ⊞ zmodGrp 3) := by
    rintro (h | h) <;> rw [singleton_iff] at h
    · exact mt (nsmul_id_eq_zero_iff (zmodGrp 3) 2).mp (by decide)
        (nsmul_id_of_retract ⟨biprod.inr, biprod.snd, by simp⟩ (h ▸ h2))
    · exact mt (nsmul_id_eq_zero_iff (zmodGrp 2) 3).mp (by decide)
        (nsmul_id_of_retract ⟨biprod.inl, biprod.fst, by simp⟩ (h ▸ h3))
  have hYnot : ¬ addClosure D intGrp := fun ⟨_, f, hf, ⟨r⟩⟩ ↦
    mt (nsmul_id_eq_zero_iff intGrp 6).mp six_nsmul_int_ne_zero
      (nsmul_id_of_retract r (biproduct.hom_ext _ _ fun i ↦ by
        have h6i : (6 : ℕ) • 𝟙 (f i) = 0 := by
          rcases hf i with h | h <;> rw [singleton_iff] at h
          · exact h ▸ h6₂
          · exact h ▸ h6₃
        rw [zero_comp, Preadditive.nsmul_comp, Category.id_comp,
          ← Category.comp_id (biproduct.π f i), ← Preadditive.comp_nsmul, h6i, comp_zero]))
  exact ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, inferInstance, nontriv_addCommGrp,
    D, zmodGrp 2 ⊞ zmodGrp 3, intGrp,
    lt_of_le_of_ne (le_addClosure D) (fun h ↦ hXnotD (h ▸ hXmem)),
    lt_of_le_of_ne le_top (fun h ↦ hYnot (h.symm ▸ trivial)), hXmem, hXnotD, hYnot⟩
end Witnesses

end ObjectProperty
end PaperLib.CategoryTheory
