module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Data.ZMod.Defs

/-!
# Categorical Divisibility, LCMs, Complementation, Noetherianity, Presentations, and Ore Criterion

Foundational categorical divisibility, complementation, Noetherianity, presentation, and Ore
theory underlying Garside categories and groupoids (Dehornoy et al., Chapter II).

## Main declarations

* `LeftDiv`, `RightDiv`, `IsFactor`, `ProperLeftDiv`, `ProperRightDiv`, `ProperFactor`,
  `IsCommonRightMultiple`, `IsCommonLeftMultiple`, `IsRightLcm`, `IsLeftLcm`, `IsFinsetRightLcm`,
  `IsFinsetLeftLcm`, `HasCondRightLcms`, `HasUniqueCondRightLcms`, `HasRightLcms`,
  `HasCondLeftLcms`, `HasUniqueCondLeftLcms`, `HasLeftLcms`
* `IsLeftCancellative`, `IsRightCancellative`, `IsCancellative`, `HasNoNontrivialIso`,
  `RightIsoEquiv`, `LeftIsoEquiv`, `IsRightLcm.rightIsoEquiv`, `IsLeftLcm.leftIsoEquiv`,
  `hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso`,
  `hasUniqueCondLeftLcms_iff_hasCondLeftLcms_and_hasNoNontrivialIso`
* `IsRightCompl`, `IsLeftCompl`, `IsRightCompl.unique`, `existsUnique_isRightCompl`,
  `isRightCompl_comp_left`, `isRightCompl_rightLcm`, `isRightCompl_finsetRightLcm`, and duals
* `IsAtom`, `pathNonIsoCount`, `isAtom_iff_forall_composePath`, `IsLeftNoetherian`,
  `IsRightNoetherian`, `IsNoetherian`, and `Cᵒᵖ` duality transport
* `HasNoEpsRel`, `hasNoNontrivialIso_quotient_of_hasNoEpsRel`, `IsHomogeneousRel`, `quotientLength`,
  `isNoetherian_quotient_of_isHomogeneousRel`, `isAtom_quotient_iff_length_eq_one`
* `PresentedGroupoidRel`, `PresentedGroupoid`, `PresentedGroupoid.of`, `PresentedGroupoid.lift`,
  `PresentedGroupoid.toFreeGroupoidQuotient`, `PresentedGroupoid.ofFreeGroupoidQuotient`,
  `PresentedGroupoid.map`, `PresentedGroupoid.toFreeGroupoidQuotient_naturality`
* `IsLeftOre`, `IsRightOre`, `IsOre`, `IsLeftOre.hasRightCalculusOfFractions_top`,
  `IsRightOre.hasLeftCalculusOfFractions_top`, `isLeftOre_iff_freeGroupoid`,
  `isRightOre_iff_freeGroupoid`

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace CategoryTheory.Garside

open CategoryTheory Opposite

universe u v u' v'

/-! ### Section 1: Divisibility, Multiples, and LCMs -/

section Divisibility

variable {C : Type u} [Category.{v} C]

/-- `LeftDiv f g` states that `f : X ⟶ Y` left-divides `g : X ⟶ Z`. -/
def LeftDiv {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : Prop := ∃ h : Y ⟶ Z, f ≫ h = g
theorem leftDiv_def {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    LeftDiv f g ↔ ∃ h : Y ⟶ Z, f ≫ h = g := Iff.rfl
@[simp, grind =] theorem leftDiv_iff {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    LeftDiv f g ↔ ∃ h : Y ⟶ Z, f ≫ h = g := Iff.rfl

/-- `RightDiv f g` states that `f : Y ⟶ Z` right-divides `g : X ⟶ Z`. -/
def RightDiv {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Z) : Prop := ∃ h : X ⟶ Y, h ≫ f = g
theorem rightDiv_def {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Z) :
    RightDiv f g ↔ ∃ h : X ⟶ Y, h ≫ f = g := Iff.rfl
@[simp, grind =] theorem rightDiv_iff {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Z) :
    RightDiv f g ↔ ∃ h : X ⟶ Y, h ≫ f = g := Iff.rfl

/-- `IsFactor f g` states that `f : X ⟶ Y` is a factor of `g : A ⟶ B`. -/
def IsFactor {X Y A B : C} (f : X ⟶ Y) (g : A ⟶ B) : Prop :=
  ∃ (u : A ⟶ X) (v : Y ⟶ B), u ≫ f ≫ v = g
theorem isFactor_def {X Y A B : C} (f : X ⟶ Y) (g : A ⟶ B) :
    IsFactor f g ↔ ∃ (u : A ⟶ X) (v : Y ⟶ B), u ≫ f ≫ v = g := Iff.rfl
@[simp, grind =] theorem isFactor_iff {X Y A B : C} (f : X ⟶ Y) (g : A ⟶ B) :
    IsFactor f g ↔ ∃ (u : A ⟶ X) (v : Y ⟶ B), u ≫ f ≫ v = g := Iff.rfl

/-- `ProperLeftDiv f g` states that `f ≫ h = g` for a non-isomorphism `h`. -/
def ProperLeftDiv {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : Prop :=
  ∃ h : Y ⟶ Z, f ≫ h = g ∧ ¬ IsIso h
theorem properLeftDiv_def {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    ProperLeftDiv f g ↔ ∃ h : Y ⟶ Z, f ≫ h = g ∧ ¬ IsIso h := Iff.rfl
@[simp, grind =] theorem properLeftDiv_iff {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    ProperLeftDiv f g ↔ ∃ h : Y ⟶ Z, f ≫ h = g ∧ ¬ IsIso h := Iff.rfl

/-- `ProperRightDiv f g` states that `h ≫ f = g` for a non-isomorphism `h`. -/
def ProperRightDiv {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Z) : Prop :=
  ∃ h : X ⟶ Y, h ≫ f = g ∧ ¬ IsIso h
theorem properRightDiv_def {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Z) :
    ProperRightDiv f g ↔ ∃ h : X ⟶ Y, h ≫ f = g ∧ ¬ IsIso h := Iff.rfl
@[simp, grind =] theorem properRightDiv_iff {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Z) :
    ProperRightDiv f g ↔ ∃ h : X ⟶ Y, h ≫ f = g ∧ ¬ IsIso h := Iff.rfl

/-- `ProperFactor f g` states that `u ≫ f ≫ v = g` with at least one of `u`, `v` non-invertible. -/
def ProperFactor {X Y A B : C} (f : X ⟶ Y) (g : A ⟶ B) : Prop :=
  ∃ (u : A ⟶ X) (v : Y ⟶ B), u ≫ f ≫ v = g ∧ (¬ IsIso u ∨ ¬ IsIso v)
theorem properFactor_def {X Y A B : C} (f : X ⟶ Y) (g : A ⟶ B) :
    ProperFactor f g ↔ ∃ (u : A ⟶ X) (v : Y ⟶ B), u ≫ f ≫ v = g ∧ (¬ IsIso u ∨ ¬ IsIso v) :=
  Iff.rfl
@[simp, grind =] theorem properFactor_iff {X Y A B : C} (f : X ⟶ Y) (g : A ⟶ B) :
    ProperFactor f g ↔ ∃ (u : A ⟶ X) (v : Y ⟶ B), u ≫ f ≫ v = g ∧ (¬ IsIso u ∨ ¬ IsIso v) :=
  Iff.rfl

theorem leftDiv_refl {X Y : C} (f : X ⟶ Y) : LeftDiv f f := ⟨𝟙 Y, Category.comp_id f⟩
theorem leftDiv_id_left {X Y : C} (f : X ⟶ Y) : LeftDiv (𝟙 X) f := ⟨f, Category.id_comp f⟩
theorem leftDiv_comp_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : LeftDiv f (f ≫ g) := ⟨g, rfl⟩
theorem leftDiv_of_isIso {X Y Z : C} (e : X ⟶ Y) [IsIso e] (g : X ⟶ Z) : LeftDiv e g :=
  ⟨inv e ≫ g, by simp⟩
theorem leftDiv_trans {X Y Z W : C} {f : X ⟶ Y} {g : X ⟶ Z} {k : X ⟶ W}
    (h₁ : LeftDiv f g) (h₂ : LeftDiv g k) : LeftDiv f k :=
  let ⟨u, hu⟩ := h₁; let ⟨v, hv⟩ := h₂; ⟨u ≫ v, by rw [← Category.assoc, hu, hv]⟩
theorem rightDiv_refl {X Y : C} (f : X ⟶ Y) : RightDiv f f := ⟨𝟙 X, Category.id_comp f⟩
theorem rightDiv_id_left {X Y : C} (f : X ⟶ Y) : RightDiv (𝟙 Y) f := ⟨f, Category.comp_id f⟩
theorem rightDiv_comp_left {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : RightDiv g (f ≫ g) := ⟨f, rfl⟩
theorem rightDiv_of_isIso {X Y Z : C} (e : Y ⟶ Z) [IsIso e] (g : X ⟶ Z) : RightDiv e g :=
  ⟨g ≫ inv e, by simp⟩
theorem rightDiv_trans {X Y Z W : C} {f : Z ⟶ W} {g : Y ⟶ W} {k : X ⟶ W}
    (h₁ : RightDiv f g) (h₂ : RightDiv g k) : RightDiv f k :=
  let ⟨u, hu⟩ := h₁; let ⟨v, hv⟩ := h₂; ⟨v ≫ u, by rw [Category.assoc, hu, hv]⟩

/-- `IsCommonRightMultiple f g m`: `m : X ⟶ W` is a common right-multiple of `f, g`. -/
def IsCommonRightMultiple {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) : Prop :=
  LeftDiv f m ∧ LeftDiv g m
theorem isCommonRightMultiple_def {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) :
    IsCommonRightMultiple f g m ↔ LeftDiv f m ∧ LeftDiv g m := Iff.rfl
@[simp, grind =] theorem isCommonRightMultiple_iff {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z)
    (m : X ⟶ W) : IsCommonRightMultiple f g m ↔ LeftDiv f m ∧ LeftDiv g m := Iff.rfl

/-- `IsCommonLeftMultiple f g m`: `m : X ⟶ Z` is a common left-multiple of `f, g`. -/
def IsCommonLeftMultiple {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z) : Prop :=
  RightDiv f m ∧ RightDiv g m
theorem isCommonLeftMultiple_def {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z) :
    IsCommonLeftMultiple f g m ↔ RightDiv f m ∧ RightDiv g m := Iff.rfl
@[simp, grind =] theorem isCommonLeftMultiple_iff {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z)
    (m : X ⟶ Z) : IsCommonLeftMultiple f g m ↔ RightDiv f m ∧ RightDiv g m := Iff.rfl

/-- `IsRightLcm f g m`: `m : X ⟶ W` is a right-lcm of `f : X ⟶ Y` and `g : X ⟶ Z`. -/
def IsRightLcm {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) : Prop :=
  IsCommonRightMultiple f g m ∧
    ∀ ⦃W' : C⦄ (m' : X ⟶ W'), IsCommonRightMultiple f g m' → LeftDiv m m'
theorem isRightLcm_def {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) :
    IsRightLcm f g m ↔ IsCommonRightMultiple f g m ∧
      ∀ ⦃W' : C⦄ (m' : X ⟶ W'), IsCommonRightMultiple f g m' → LeftDiv m m' := Iff.rfl
@[simp, grind =] theorem isRightLcm_iff {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) :
    IsRightLcm f g m ↔ IsCommonRightMultiple f g m ∧
      ∀ ⦃W' : C⦄ (m' : X ⟶ W'), IsCommonRightMultiple f g m' → LeftDiv m m' := Iff.rfl
theorem IsRightLcm.symm {X Y Z W : C} {f : X ⟶ Y} {g : X ⟶ Z} {m : X ⟶ W}
    (h : IsRightLcm f g m) : IsRightLcm g f m :=
  ⟨⟨h.1.2, h.1.1⟩, fun _ m' hm' ↦ h.2 m' ⟨hm'.2, hm'.1⟩⟩

/-- `IsLeftLcm f g m`: `m : X ⟶ Z` is a left-lcm of `f : Y ⟶ Z` and `g : W ⟶ Z`. -/
def IsLeftLcm {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z) : Prop :=
  IsCommonLeftMultiple f g m ∧
    ∀ ⦃X' : C⦄ (m' : X' ⟶ Z), IsCommonLeftMultiple f g m' → RightDiv m m'
theorem isLeftLcm_def {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z) :
    IsLeftLcm f g m ↔ IsCommonLeftMultiple f g m ∧
      ∀ ⦃X' : C⦄ (m' : X' ⟶ Z), IsCommonLeftMultiple f g m' → RightDiv m m' := Iff.rfl
@[simp, grind =] theorem isLeftLcm_iff {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z) :
    IsLeftLcm f g m ↔ IsCommonLeftMultiple f g m ∧
      ∀ ⦃X' : C⦄ (m' : X' ⟶ Z), IsCommonLeftMultiple f g m' → RightDiv m m' := Iff.rfl
theorem IsLeftLcm.symm {X Y Z W : C} {f : Y ⟶ Z} {g : W ⟶ Z} {m : X ⟶ Z}
    (h : IsLeftLcm f g m) : IsLeftLcm g f m :=
  ⟨⟨h.1.2, h.1.1⟩, fun _ m' hm' ↦ h.2 m' ⟨hm'.2, hm'.1⟩⟩

/-- Conditional right-lcms: co-initial pairs with a common right-multiple admit a right-lcm. -/
class HasCondRightLcms (C : Type u) [Category.{v} C] : Prop where
  exists_isRightLcm : ∀ ⦃X Y Z W : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W),
    IsCommonRightMultiple f g m → ∃ (W₀ : C) (m₀ : X ⟶ W₀), IsRightLcm f g m₀
/-- Unique conditional right-lcms in `Quiver.Star X`. -/
class HasUniqueCondRightLcms (C : Type u) [Category.{v} C] : Prop where
  existsUnique_isRightLcm : ∀ ⦃X Y Z W : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W),
    IsCommonRightMultiple f g m → ∃! m₀ : Quiver.Star X, IsRightLcm f g m₀.2
/-- All right-lcms: every co-initial pair admits a right-lcm. -/
class HasRightLcms (C : Type u) [Category.{v} C] : Prop where
  exists_isRightLcm : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : X ⟶ Z),
    ∃ (W₀ : C) (m₀ : X ⟶ W₀), IsRightLcm f g m₀
/-- Conditional left-lcms: co-terminal pairs with a common left-multiple admit a left-lcm. -/
class HasCondLeftLcms (C : Type u) [Category.{v} C] : Prop where
  exists_isLeftLcm : ∀ ⦃X Y Z W : C⦄ (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z),
    IsCommonLeftMultiple f g m → ∃ (X₀ : C) (m₀ : X₀ ⟶ Z), IsLeftLcm f g m₀
/-- Unique conditional left-lcms in `Quiver.Costar Z`. -/
class HasUniqueCondLeftLcms (C : Type u) [Category.{v} C] : Prop where
  existsUnique_isLeftLcm : ∀ ⦃X Y Z W : C⦄ (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z),
    IsCommonLeftMultiple f g m → ∃! m₀ : Quiver.Costar Z, IsLeftLcm f g m₀.2
/-- All left-lcms: every co-terminal pair admits a left-lcm. -/
class HasLeftLcms (C : Type u) [Category.{v} C] : Prop where
  exists_isLeftLcm : ∀ ⦃Y Z W : C⦄ (f : Y ⟶ Z) (g : W ⟶ Z),
    ∃ (X₀ : C) (m₀ : X₀ ⟶ Z), IsLeftLcm f g m₀

/-- Unique conditional right-lcms imply conditional right-lcms. -/
instance HasUniqueCondRightLcms.toHasCondRightLcms [HasUniqueCondRightLcms C] :
    HasCondRightLcms C where
  exists_isRightLcm _ _ _ _ f g m hm :=
    let ⟨m₀, hm₀, _⟩ := HasUniqueCondRightLcms.existsUnique_isRightLcm f g m hm; ⟨m₀.1, m₀.2, hm₀⟩
/-- Global right-lcms imply conditional right-lcms. -/
instance HasRightLcms.toHasCondRightLcms [HasRightLcms C] : HasCondRightLcms C where
  exists_isRightLcm _ _ _ _ f g _ _ := HasRightLcms.exists_isRightLcm f g
/-- Unique conditional left-lcms imply conditional left-lcms. -/
instance HasUniqueCondLeftLcms.toHasCondLeftLcms [HasUniqueCondLeftLcms C] :
    HasCondLeftLcms C where
  exists_isLeftLcm _ _ _ _ f g m hm :=
    let ⟨m₀, hm₀, _⟩ := HasUniqueCondLeftLcms.existsUnique_isLeftLcm f g m hm; ⟨m₀.1, m₀.2, hm₀⟩
/-- Global left-lcms imply conditional left-lcms. -/
instance HasLeftLcms.toHasCondLeftLcms [HasLeftLcms C] : HasCondLeftLcms C where
  exists_isLeftLcm _ _ _ _ f g _ _ := HasLeftLcms.exists_isLeftLcm f g

/-- `IsFinsetRightLcm I m`: `m : X ⟶ W` is a right-lcm of `I : Finset (Quiver.Star X)`. -/
def IsFinsetRightLcm {X : C} (I : Finset (Quiver.Star X)) {W : C} (m : X ⟶ W) : Prop :=
  (∀ x ∈ I, LeftDiv x.2 m) ∧
    ∀ ⦃W' : C⦄ (m' : X ⟶ W'), (∀ x ∈ I, LeftDiv x.2 m') → LeftDiv m m'
theorem isFinsetRightLcm_def {X : C} (I : Finset (Quiver.Star X)) {W : C} (m : X ⟶ W) :
    IsFinsetRightLcm I m ↔ (∀ x ∈ I, LeftDiv x.2 m) ∧
      ∀ ⦃W' : C⦄ (m' : X ⟶ W'), (∀ x ∈ I, LeftDiv x.2 m') → LeftDiv m m' := Iff.rfl
@[simp, grind =] theorem isFinsetRightLcm_iff {X : C} (I : Finset (Quiver.Star X)) {W : C}
    (m : X ⟶ W) : IsFinsetRightLcm I m ↔ (∀ x ∈ I, LeftDiv x.2 m) ∧
      ∀ ⦃W' : C⦄ (m' : X ⟶ W'), (∀ x ∈ I, LeftDiv x.2 m') → LeftDiv m m' := Iff.rfl
theorem isFinsetRightLcm_empty (X : C) : IsFinsetRightLcm (∅ : Finset (Quiver.Star X)) (𝟙 X) :=
  ⟨fun _ hx ↦ (Finset.notMem_empty _ hx).elim, fun _ m' _ ↦ leftDiv_id_left m'⟩
theorem isFinsetRightLcm_singleton {X Y : C} (f : X ⟶ Y) :
    IsFinsetRightLcm ({Quiver.Star.mk f} : Finset (Quiver.Star X)) f :=
  ⟨fun _ hx ↦ by rw [Finset.mem_singleton.mp hx]; exact leftDiv_refl f,
    fun _ m' hm' ↦ hm' _ (Finset.mem_singleton_self _)⟩
theorem isFinsetRightLcm_union {X W₁ W₂ W : C} [DecidableEq (Quiver.Star X)]
    {I J : Finset (Quiver.Star X)} {m₁ : X ⟶ W₁} {m₂ : X ⟶ W₂} {m : X ⟶ W}
    (hI : IsFinsetRightLcm I m₁) (hJ : IsFinsetRightLcm J m₂) (hm : IsRightLcm m₁ m₂ m) :
    IsFinsetRightLcm (I ∪ J) m :=
  ⟨fun x hx ↦ (Finset.mem_union.mp hx).elim
      (fun h ↦ leftDiv_trans (hI.1 x h) hm.1.1) (fun h ↦ leftDiv_trans (hJ.1 x h) hm.1.2),
    fun _ m' hm' ↦ hm.2 m' ⟨hI.2 m' (fun x hx ↦ hm' x (Finset.mem_union_left J hx)),
      hJ.2 m' (fun x hx ↦ hm' x (Finset.mem_union_right I hx))⟩⟩

/-- `IsFinsetLeftLcm I m`: `m : X ⟶ Z` is a left-lcm of `I : Finset (Quiver.Costar Z)`. -/
def IsFinsetLeftLcm {Z : C} (I : Finset (Quiver.Costar Z)) {X : C} (m : X ⟶ Z) : Prop :=
  (∀ x ∈ I, RightDiv x.2 m) ∧
    ∀ ⦃X' : C⦄ (m' : X' ⟶ Z), (∀ x ∈ I, RightDiv x.2 m') → RightDiv m m'
theorem isFinsetLeftLcm_def {Z : C} (I : Finset (Quiver.Costar Z)) {X : C} (m : X ⟶ Z) :
    IsFinsetLeftLcm I m ↔ (∀ x ∈ I, RightDiv x.2 m) ∧
      ∀ ⦃X' : C⦄ (m' : X' ⟶ Z), (∀ x ∈ I, RightDiv x.2 m') → RightDiv m m' := Iff.rfl
@[simp, grind =] theorem isFinsetLeftLcm_iff {Z : C} (I : Finset (Quiver.Costar Z)) {X : C}
    (m : X ⟶ Z) : IsFinsetLeftLcm I m ↔ (∀ x ∈ I, RightDiv x.2 m) ∧
      ∀ ⦃X' : C⦄ (m' : X' ⟶ Z), (∀ x ∈ I, RightDiv x.2 m') → RightDiv m m' := Iff.rfl
theorem isFinsetLeftLcm_empty (Z : C) : IsFinsetLeftLcm (∅ : Finset (Quiver.Costar Z)) (𝟙 Z) :=
  ⟨fun _ hx ↦ (Finset.notMem_empty _ hx).elim, fun _ m' _ ↦ rightDiv_id_left m'⟩
theorem isFinsetLeftLcm_singleton {X Z : C} (f : X ⟶ Z) :
    IsFinsetLeftLcm ({Quiver.Costar.mk f} : Finset (Quiver.Costar Z)) f :=
  ⟨fun _ hx ↦ by rw [Finset.mem_singleton.mp hx]; exact rightDiv_refl f,
    fun _ m' hm' ↦ hm' _ (Finset.mem_singleton_self _)⟩
theorem isFinsetLeftLcm_union {X₁ X₂ X Z : C} [DecidableEq (Quiver.Costar Z)]
    {I J : Finset (Quiver.Costar Z)} {m₁ : X₁ ⟶ Z} {m₂ : X₂ ⟶ Z} {m : X ⟶ Z}
    (hI : IsFinsetLeftLcm I m₁) (hJ : IsFinsetLeftLcm J m₂) (hm : IsLeftLcm m₁ m₂ m) :
    IsFinsetLeftLcm (I ∪ J) m :=
  ⟨fun x hx ↦ (Finset.mem_union.mp hx).elim
      (fun h ↦ rightDiv_trans (hI.1 x h) hm.1.1) (fun h ↦ rightDiv_trans (hJ.1 x h) hm.1.2),
    fun _ m' hm' ↦ hm.2 m' ⟨hI.2 m' (fun x hx ↦ hm' x (Finset.mem_union_left J hx)),
      hJ.2 m' (fun x hx ↦ hm' x (Finset.mem_union_right I hx))⟩⟩

end Divisibility

/-! ### Section 2: Cancellativity, Invertibles, and Uniqueness of LCMs -/

section Cancellativity

variable {C : Type u} [Category.{v} C]

/-- A category is left-cancellative if `f ≫ g₁ = f ≫ g₂ → g₁ = g₂` for all composable morphisms. -/
class IsLeftCancellative (C : Type u) [Category.{v} C] : Prop where
  cancel_left : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z}, f ≫ g₁ = f ≫ g₂ → g₁ = g₂
/-- A category is right-cancellative if `f₁ ≫ g = f₂ ≫ g → f₁ = f₂`. -/
class IsRightCancellative (C : Type u) [Category.{v} C] : Prop where
  cancel_right : ∀ ⦃X Y Z : C⦄ {f₁ f₂ : X ⟶ Y} (g : Y ⟶ Z), f₁ ≫ g = f₂ ≫ g → f₁ = f₂
/-- A category is cancellative if it is both left- and right-cancellative. -/
class IsCancellative (C : Type u) [Category.{v} C] : Prop
    extends IsLeftCancellative C, IsRightCancellative C

/-- Every morphism in a left-cancellative category is an epimorphism. -/
instance IsLeftCancellative.epi [IsLeftCancellative C] {X Y : C} (f : X ⟶ Y) : Epi f where
  left_cancellation _ _ h := IsLeftCancellative.cancel_left f h
/-- Every morphism in a right-cancellative category is a monomorphism. -/
instance IsRightCancellative.mono [IsRightCancellative C] {X Y : C} (f : X ⟶ Y) : Mono f where
  right_cancellation _ _ h := IsRightCancellative.cancel_right f h
theorem isLeftCancellative_iff_forall_epi :
    IsLeftCancellative C ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Epi f :=
  ⟨fun _ _ _ f ↦ IsLeftCancellative.epi f,
    fun h ↦ ⟨fun _ _ _ f _ _ eq ↦ (h f).left_cancellation _ _ eq⟩⟩
theorem isRightCancellative_iff_forall_mono :
    IsRightCancellative C ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f :=
  ⟨fun _ _ _ f ↦ IsRightCancellative.mono f,
    fun h ↦ ⟨fun _ _ _ _ _ g eq ↦ (h g).right_cancellation _ _ eq⟩⟩
/-- Every groupoid is cancellative. -/
instance isCancellative_of_groupoid {G : Type u} [Groupoid.{v} G] : IsCancellative G where
  cancel_left _ _ _ f _ _ h := (cancel_epi f).mp h
  cancel_right _ _ _ _ _ g h := (cancel_mono g).mp h

/-- In a left-cancellative category, `f ≫ g = 𝟙 X` implies both `f` and `g` are isomorphisms. -/
theorem isIso_and_isIso_of_comp_eq_id [IsLeftCancellative C] {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 X) : IsIso f ∧ IsIso g := by
  have hgf : g ≫ f = 𝟙 Y := IsLeftCancellative.cancel_left f
    (by rw [← Category.assoc, h, Category.id_comp, Category.comp_id])
  exact ⟨⟨⟨g, h, hgf⟩⟩, ⟨⟨f, hgf, h⟩⟩⟩

/-- In a right-cancellative category, `f ≫ g = 𝟙 X` implies both `f` and `g` are isomorphisms. -/
theorem isIso_and_isIso_of_comp_eq_id_right [IsRightCancellative C] {X Y : C}
    {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) : IsIso f ∧ IsIso g := by
  have hgf : g ≫ f = 𝟙 Y := IsRightCancellative.cancel_right g
    (by rw [Category.assoc, h, Category.comp_id, Category.id_comp])
  exact ⟨⟨⟨g, h, hgf⟩⟩, ⟨⟨f, hgf, h⟩⟩⟩

/-- A category has no nontrivial isomorphisms if every isomorphism `e : X ⟶ Y` coincides in
`Quiver.Star X` with `𝟙 X`. -/
class HasNoNontrivialIso (C : Type u) [Category.{v} C] : Prop where
  eq_id_of_isIso : ∀ ⦃X Y : C⦄ (e : X ⟶ Y), IsIso e → Quiver.Star.mk e = Quiver.Star.mk (𝟙 X)

theorem HasNoNontrivialIso.obj_eq_of_isIso [HasNoNontrivialIso C] {X Y : C} (e : X ⟶ Y)
    [IsIso e] : Y = X := congrArg Sigma.fst (HasNoNontrivialIso.eq_id_of_isIso e ‹IsIso e›)
theorem HasNoNontrivialIso.hom_eq_id_of_isIso [HasNoNontrivialIso C] {X : C} (e : X ⟶ X)
    [IsIso e] : e = 𝟙 X :=
  eq_of_heq (Sigma.mk.inj (HasNoNontrivialIso.eq_id_of_isIso e ‹IsIso e›)).2

/-- Antisymmetry of `LeftDiv` on `Quiver.Star X` under left-cancellativity and absence of
nontrivial isomorphisms. -/
theorem leftDiv_antisymm [IsLeftCancellative C] [HasNoNontrivialIso C] {X : C}
    {x y : Quiver.Star X} (h₁ : LeftDiv x.2 y.2) (h₂ : LeftDiv y.2 x.2) : x = y := by
  obtain ⟨u, hu⟩ := h₁; obtain ⟨v, hv⟩ := h₂
  have huv : u ≫ v = 𝟙 x.1 :=
    IsLeftCancellative.cancel_left x.2 (by rw [← Category.assoc, hu, hv, Category.comp_id])
  have ⟨hiu, _⟩ := isIso_and_isIso_of_comp_eq_id huv
  rcases x with ⟨Y, f⟩; rcases y with ⟨Z, g⟩; dsimp at u hu hiu
  obtain rfl : Z = Y := HasNoNontrivialIso.obj_eq_of_isIso u
  rw [HasNoNontrivialIso.hom_eq_id_of_isIso u, Category.comp_id] at hu; subst hu; rfl

/-- Antisymmetry of `RightDiv` on `Quiver.Costar Z` under right-cancellativity and absence of
nontrivial isomorphisms. -/
theorem rightDiv_antisymm [IsRightCancellative C] [HasNoNontrivialIso C] {Z : C}
    {x y : Quiver.Costar Z} (h₁ : RightDiv x.2 y.2) (h₂ : RightDiv y.2 x.2) : x = y := by
  obtain ⟨u, hu⟩ := h₁; obtain ⟨v, hv⟩ := h₂
  have hvu : v ≫ u = 𝟙 x.1 :=
    IsRightCancellative.cancel_right x.2 (by rw [Category.assoc, hu, hv, Category.id_comp])
  have ⟨_, hiu⟩ := isIso_and_isIso_of_comp_eq_id_right hvu
  rcases x with ⟨X, f⟩; rcases y with ⟨Y, g⟩; dsimp at u hu hiu
  obtain rfl : X = Y := HasNoNontrivialIso.obj_eq_of_isIso u
  rw [HasNoNontrivialIso.hom_eq_id_of_isIso u, Category.id_comp] at hu; subst hu; rfl

/-- `RightIsoEquiv` (`=^×`) on `Quiver.Star X`: `x.2 ≫ e.hom = y.2` for `e : x.1 ≅ y.1`. -/
def RightIsoEquiv {X : C} (x y : Quiver.Star X) : Prop := ∃ e : x.1 ≅ y.1, x.2 ≫ e.hom = y.2
theorem rightIsoEquiv_def {X : C} (x y : Quiver.Star X) :
    RightIsoEquiv x y ↔ ∃ e : x.1 ≅ y.1, x.2 ≫ e.hom = y.2 := Iff.rfl
@[simp, grind =] theorem rightIsoEquiv_iff {X : C} (x y : Quiver.Star X) :
    RightIsoEquiv x y ↔ ∃ e : x.1 ≅ y.1, x.2 ≫ e.hom = y.2 := Iff.rfl
theorem equivalence_rightIsoEquiv (X : C) : _root_.Equivalence (@RightIsoEquiv C _ X) where
  refl x := ⟨Iso.refl x.1, Category.comp_id x.2⟩
  symm := fun ⟨e, h⟩ ↦ ⟨e.symm, by
    rw [← h, Category.assoc, Iso.symm_hom, e.hom_inv_id, Category.comp_id]⟩
  trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, ← Category.assoc, h₁, h₂]⟩

/-- `LeftIsoEquiv` (`^×=`) on `Quiver.Costar Z`: `e.hom ≫ x.2 = y.2` for `e : y.1 ≅ x.1`. -/
def LeftIsoEquiv {Z : C} (x y : Quiver.Costar Z) : Prop := ∃ e : y.1 ≅ x.1, e.hom ≫ x.2 = y.2
theorem leftIsoEquiv_def {Z : C} (x y : Quiver.Costar Z) :
    LeftIsoEquiv x y ↔ ∃ e : y.1 ≅ x.1, e.hom ≫ x.2 = y.2 := Iff.rfl
@[simp, grind =] theorem leftIsoEquiv_iff {Z : C} (x y : Quiver.Costar Z) :
    LeftIsoEquiv x y ↔ ∃ e : y.1 ≅ x.1, e.hom ≫ x.2 = y.2 := Iff.rfl
theorem equivalence_leftIsoEquiv (Z : C) : _root_.Equivalence (@LeftIsoEquiv C _ Z) where
  refl x := ⟨Iso.refl x.1, Category.id_comp x.2⟩
  symm := fun ⟨e, h⟩ ↦ ⟨e.symm, by
    rw [← h, ← Category.assoc, Iso.symm_hom, e.inv_hom_id, Category.id_comp]⟩
  trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₂ ≪≫ e₁, by rw [Iso.trans_hom, Category.assoc, h₁, h₂]⟩

/-- In a left-cancellative category, any two right-lcms of `f` and `g` are `RightIsoEquiv`. -/
theorem IsRightLcm.rightIsoEquiv [IsLeftCancellative C] {X Y Z W₁ W₂ : C}
    {f : X ⟶ Y} {g : X ⟶ Z} {m₁ : X ⟶ W₁} {m₂ : X ⟶ W₂}
    (h₁ : IsRightLcm f g m₁) (h₂ : IsRightLcm f g m₂) :
    RightIsoEquiv (Quiver.Star.mk m₁) (Quiver.Star.mk m₂) := by
  obtain ⟨u, hu⟩ := h₁.2 m₂ h₂.1; obtain ⟨v, hv⟩ := h₂.2 m₁ h₁.1
  have ⟨_, _⟩ := isIso_and_isIso_of_comp_eq_id
    (show u ≫ v = 𝟙 W₁ from IsLeftCancellative.cancel_left m₁
      (by rw [← Category.assoc, hu, hv, Category.comp_id]))
  exact ⟨asIso u, hu⟩

/-- In a right-cancellative category, any two left-lcms of `f` and `g` are `LeftIsoEquiv`. -/
theorem IsLeftLcm.leftIsoEquiv [IsRightCancellative C] {X₁ X₂ Y Z W : C}
    {f : Y ⟶ Z} {g : W ⟶ Z} {m₁ : X₁ ⟶ Z} {m₂ : X₂ ⟶ Z}
    (h₁ : IsLeftLcm f g m₁) (h₂ : IsLeftLcm f g m₂) :
    LeftIsoEquiv (Quiver.Costar.mk m₁) (Quiver.Costar.mk m₂) := by
  obtain ⟨u, hu⟩ := h₁.2 m₂ h₂.1; obtain ⟨v, hv⟩ := h₂.2 m₁ h₁.1
  have ⟨_, _⟩ := isIso_and_isIso_of_comp_eq_id_right
    (show v ≫ u = 𝟙 X₁ from IsRightCancellative.cancel_right m₁
      (by rw [Category.assoc, hu, hv, Category.id_comp]))
  exact ⟨asIso u, hu⟩

/-- In a left-cancellative category, unique conditional right-lcms are equivalent to conditional
right-lcms together with absence of nontrivial isomorphisms. -/
theorem hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso
    [IsLeftCancellative C] :
    HasUniqueCondRightLcms C ↔ HasCondRightLcms C ∧ HasNoNontrivialIso C := by
  refine ⟨fun hU ↦ ⟨inferInstance, ⟨fun X Y e he ↦ ?_⟩⟩, fun ⟨hC, hN⟩ ↦ ⟨fun X Y Z W f g m hm ↦ ?_⟩⟩
  · have hm : IsCommonRightMultiple (𝟙 X) (𝟙 X) (𝟙 X) := ⟨leftDiv_refl _, leftDiv_refl _⟩
    obtain ⟨m₀, _, huniq⟩ := hU.existsUnique_isRightLcm (𝟙 X) (𝟙 X) (𝟙 X) hm
    exact (huniq (Quiver.Star.mk e)
      ⟨⟨leftDiv_id_left e, leftDiv_id_left e⟩, fun _ m' _ ↦ leftDiv_of_isIso e m'⟩).trans
      (huniq (Quiver.Star.mk (𝟙 X)) ⟨hm, fun _ m' _ ↦ leftDiv_id_left m'⟩).symm
  · obtain ⟨W₀, m₀, hm₀⟩ := hC.exists_isRightLcm f g m hm
    exact ⟨Quiver.Star.mk m₀, hm₀, fun x hx ↦ leftDiv_antisymm (hx.2 m₀ hm₀.1) (hm₀.2 x.2 hx.1)⟩

/-- In a right-cancellative category, unique conditional left-lcms are equivalent to conditional
left-lcms together with absence of nontrivial isomorphisms. -/
theorem hasUniqueCondLeftLcms_iff_hasCondLeftLcms_and_hasNoNontrivialIso
    [IsRightCancellative C] :
    HasUniqueCondLeftLcms C ↔ HasCondLeftLcms C ∧ HasNoNontrivialIso C := by
  refine ⟨fun hU ↦ ⟨inferInstance, ⟨fun X Y e he ↦ ?_⟩⟩, fun ⟨hC, hN⟩ ↦ ⟨fun X Y Z W f g m hm ↦ ?_⟩⟩
  · have hm : IsCommonLeftMultiple (𝟙 Y) (𝟙 Y) (𝟙 Y) := ⟨rightDiv_refl _, rightDiv_refl _⟩
    obtain ⟨m₀, _, huniq⟩ := hU.existsUnique_isLeftLcm (𝟙 Y) (𝟙 Y) (𝟙 Y) hm
    have hc : Quiver.Costar.mk e = Quiver.Costar.mk (𝟙 Y) :=
      (huniq (Quiver.Costar.mk e)
        ⟨⟨rightDiv_id_left e, rightDiv_id_left e⟩, fun _ m' _ ↦ rightDiv_of_isIso e m'⟩).trans
        (huniq (Quiver.Costar.mk (𝟙 Y)) ⟨hm, fun _ m' _ ↦ rightDiv_id_left m'⟩).symm
    obtain rfl : X = Y := congrArg Sigma.fst hc; rw [eq_of_heq (Sigma.mk.inj hc).2]
  · obtain ⟨X₀, m₀, hm₀⟩ := hC.exists_isLeftLcm f g m hm
    exact ⟨Quiver.Costar.mk m₀, hm₀, fun x hx ↦ rightDiv_antisymm (hx.2 m₀ hm₀.1) (hm₀.2 x.2 hx.1)⟩

end Cancellativity

/-! ### Section 3: Right and Left Complementation -/

section Complementation

variable {C : Type u} [Category.{v} C]

/-- Right complement `f \ᵣ g`: `f ≫ h` is a right-lcm of `f : X ⟶ Y` and `g : X ⟶ Z`. -/
def IsRightCompl {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W) : Prop :=
  IsRightLcm f g (f ≫ h)
theorem isRightCompl_def {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W) :
    IsRightCompl f g h ↔ IsRightLcm f g (f ≫ h) := Iff.rfl
@[simp, grind =] theorem isRightCompl_iff {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W) :
    IsRightCompl f g h ↔ IsRightLcm f g (f ≫ h) := Iff.rfl

/-- Left complement `f \ₗ g`: `h ≫ f` is a left-lcm of `f : Y ⟶ Z` and `g : W ⟶ Z`. -/
def IsLeftCompl {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (h : X ⟶ Y) : Prop :=
  IsLeftLcm f g (h ≫ f)
theorem isLeftCompl_def {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (h : X ⟶ Y) :
    IsLeftCompl f g h ↔ IsLeftLcm f g (h ≫ f) := Iff.rfl
@[simp, grind =] theorem isLeftCompl_iff {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (h : X ⟶ Y) :
    IsLeftCompl f g h ↔ IsLeftLcm f g (h ≫ f) := Iff.rfl

/-- Right complements are unique in `Quiver.Star Y` under left-cancellativity and absence of
nontrivial isomorphisms. -/
theorem IsRightCompl.unique [IsLeftCancellative C] [HasNoNontrivialIso C]
    {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z} {h₁ h₂ : Quiver.Star Y}
    (hh₁ : IsRightCompl f g h₁.2) (hh₂ : IsRightCompl f g h₂.2) : h₁ = h₂ := by
  have hs : Quiver.Star.mk (f ≫ h₁.2) = Quiver.Star.mk (f ≫ h₂.2) :=
    leftDiv_antisymm (hh₁.2 (f ≫ h₂.2) hh₂.1) (hh₂.2 (f ≫ h₁.2) hh₁.1)
  rcases h₁ with ⟨W₁, k₁⟩; rcases h₂ with ⟨W₂, k₂⟩; dsimp at hs
  obtain rfl : W₁ = W₂ := congrArg Sigma.fst hs
  rw [IsLeftCancellative.cancel_left f (eq_of_heq (Sigma.mk.inj hs).2)]

/-- Existence and uniqueness of right complements under `[IsLeftCancellative C]` and
`[HasUniqueCondRightLcms C]`. -/
theorem existsUnique_isRightCompl [IsLeftCancellative C] [HasUniqueCondRightLcms C]
    {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) (hm : IsCommonRightMultiple f g m) :
    ∃! h : Quiver.Star Y, IsRightCompl f g h.2 := by
  have : HasNoNontrivialIso C :=
    (hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mp inferInstance).2
  obtain ⟨⟨W₀, m₀⟩, hm₀, _⟩ := HasUniqueCondRightLcms.existsUnique_isRightLcm f g m hm
  obtain ⟨h, hh⟩ := hm₀.1.1
  refine ⟨Quiver.Star.mk h, ?_, fun h' hh' ↦ IsRightCompl.unique hh' ?_⟩ <;>
    simpa [IsRightCompl, hh] using hm₀

theorem isRightCompl_self {X Y : C} (f : X ⟶ Y) : IsRightCompl f f (𝟙 Y) := by
  rw [isRightCompl_iff, Category.comp_id]
  exact ⟨⟨leftDiv_refl f, leftDiv_refl f⟩, fun _ _ h ↦ h.1⟩
theorem isRightCompl_id_left {X Z : C} (g : X ⟶ Z) : IsRightCompl (𝟙 X) g g := by
  rw [isRightCompl_iff, Category.id_comp]
  exact ⟨⟨leftDiv_id_left g, leftDiv_refl g⟩, fun _ _ h ↦ h.2⟩
theorem isRightCompl_id_right {X Y : C} (f : X ⟶ Y) : IsRightCompl f (𝟙 X) (𝟙 Y) := by
  rw [isRightCompl_iff, Category.comp_id]
  exact ⟨⟨leftDiv_refl f, leftDiv_id_left f⟩, fun _ _ h ↦ h.1⟩

/-- Composition law for right complementation: `(f₁ ≫ f₂) \ᵣ g = f₂ \ᵣ (f₁ \ᵣ g)`. -/
theorem isRightCompl_comp_left [IsLeftCancellative C]
    {X Y₁ Y₂ Z W₁ W₂ : C} {f₁ : X ⟶ Y₁} {f₂ : Y₁ ⟶ Y₂} {g : X ⟶ Z}
    {h₁ : Y₁ ⟶ W₁} {h₂ : Y₂ ⟶ W₂}
    (hh₁ : IsRightCompl f₁ g h₁) (hh₂ : IsRightCompl f₂ h₁ h₂) :
    IsRightCompl (f₁ ≫ f₂) g h₂ := by
  rw [isRightCompl_iff] at hh₁ hh₂ ⊢
  refine ⟨⟨leftDiv_comp_right (f₁ ≫ f₂) h₂, ?_⟩, fun W' m' hm' ↦ ?_⟩
  · rw [Category.assoc]
    exact leftDiv_trans hh₁.1.2 (let ⟨k, hk⟩ := hh₂.1.2; ⟨k, by rw [Category.assoc, hk]⟩)
  · obtain ⟨u, hu⟩ := hm'.1
    obtain ⟨v, hv⟩ := hh₁.2 m' ⟨⟨f₂ ≫ u, by rw [← Category.assoc, hu]⟩, hm'.2⟩
    obtain ⟨w, hw⟩ := hh₂.2 (f₂ ≫ u) ⟨leftDiv_comp_right f₂ u,
      ⟨v, IsLeftCancellative.cancel_left f₁ (by rw [← Category.assoc, ← Category.assoc, hu, hv])⟩⟩
    exact ⟨w, by rw [Category.assoc, Category.assoc, ← Category.assoc f₂ h₂ w, hw,
      ← Category.assoc, hu]⟩

/-- Right complementation distributes over binary right-lcms. -/
theorem isRightCompl_rightLcm [IsLeftCancellative C]
    {X Y₁ Y₂ Z W W₁ W₂ U : C} {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂} {m : X ⟶ W} {g : X ⟶ Z}
    {h₁ : Z ⟶ W₁} {h₂ : Z ⟶ W₂} {h : Z ⟶ U} (hm : IsRightLcm f₁ f₂ m)
    (hh₁ : IsRightCompl g f₁ h₁) (hh₂ : IsRightCompl g f₂ h₂) (hh : IsRightLcm h₁ h₂ h) :
    IsRightCompl g m h := by
  rw [isRightCompl_iff] at hh₁ hh₂ ⊢
  refine ⟨⟨leftDiv_comp_right g h, hm.2 (g ≫ h)
    ⟨leftDiv_trans hh₁.1.2 (let ⟨u, hu⟩ := hh.1.1; ⟨u, by rw [Category.assoc, hu]⟩),
      leftDiv_trans hh₂.1.2 (let ⟨u, hu⟩ := hh.1.2; ⟨u, by rw [Category.assoc, hu]⟩)⟩⟩,
    fun W' m' hm' ↦ ?_⟩
  obtain ⟨u, hu⟩ := hm'.1
  obtain ⟨v₁, hv₁⟩ := hh₁.2 m' ⟨hm'.1, leftDiv_trans hm.1.1 hm'.2⟩
  obtain ⟨v₂, hv₂⟩ := hh₂.2 m' ⟨hm'.1, leftDiv_trans hm.1.2 hm'.2⟩
  obtain ⟨w, hw⟩ := hh.2 u
    ⟨⟨v₁, IsLeftCancellative.cancel_left g (by rw [← Category.assoc, hv₁, hu])⟩,
      ⟨v₂, IsLeftCancellative.cancel_left g (by rw [← Category.assoc, hv₂, hu])⟩⟩
  exact ⟨w, by rw [Category.assoc, hw, hu]⟩

/-- Right complementation distributes over finite-set right-lcms. -/
theorem isRightCompl_finsetRightLcm [IsLeftCancellative C]
    {X Z W U : C} [DecidableEq (Quiver.Star Z)] {I : Finset (Quiver.Star X)} {m : X ⟶ W}
    {g : X ⟶ Z} (c : Quiver.Star X → Quiver.Star Z) {h : Z ⟶ U}
    (hm : IsFinsetRightLcm I m) (hc : ∀ x ∈ I, IsRightCompl g x.2 (c x).2)
    (hh : IsFinsetRightLcm (I.image c) h) : IsRightCompl g m h := by
  rw [isRightCompl_iff]
  refine ⟨⟨leftDiv_comp_right g h, hm.2 (g ≫ h) fun x hx ↦ ?_⟩, fun W' m' hm' ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hh.1 (c x) (Finset.mem_image_of_mem c hx)
    exact leftDiv_trans (hc x hx).1.2 ⟨u, by rw [Category.assoc, hu]⟩
  · obtain ⟨u, hu⟩ := hm'.1
    obtain ⟨w, hw⟩ := hh.2 u fun y hy ↦ by
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv⟩ := (hc x hxI).2 m' ⟨hm'.1, leftDiv_trans (hm.1 x hxI) hm'.2⟩
      exact ⟨v, IsLeftCancellative.cancel_left g (by rw [← Category.assoc, hv, hu])⟩
    exact ⟨w, by rw [Category.assoc, hw, hu]⟩

/-- Left complements are unique in `Quiver.Costar Y` under right-cancellativity and absence of
nontrivial isomorphisms. -/
theorem IsLeftCompl.unique [IsRightCancellative C] [HasNoNontrivialIso C]
    {Y Z W : C} {f : Y ⟶ Z} {g : W ⟶ Z} {h₁ h₂ : Quiver.Costar Y}
    (hh₁ : IsLeftCompl f g h₁.2) (hh₂ : IsLeftCompl f g h₂.2) : h₁ = h₂ := by
  have hc : Quiver.Costar.mk (h₁.2 ≫ f) = Quiver.Costar.mk (h₂.2 ≫ f) :=
    rightDiv_antisymm (hh₁.2 (h₂.2 ≫ f) hh₂.1) (hh₂.2 (h₁.2 ≫ f) hh₁.1)
  rcases h₁ with ⟨X₁, k₁⟩; rcases h₂ with ⟨X₂, k₂⟩; dsimp at hc
  obtain rfl : X₁ = X₂ := congrArg Sigma.fst hc
  rw [IsRightCancellative.cancel_right f (eq_of_heq (Sigma.mk.inj hc).2)]

/-- Existence and uniqueness of left complements under `[IsRightCancellative C]` and
`[HasUniqueCondLeftLcms C]`. -/
theorem existsUnique_isLeftCompl [IsRightCancellative C] [HasUniqueCondLeftLcms C]
    {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z) (hm : IsCommonLeftMultiple f g m) :
    ∃! h : Quiver.Costar Y, IsLeftCompl f g h.2 := by
  have : HasNoNontrivialIso C :=
    (hasUniqueCondLeftLcms_iff_hasCondLeftLcms_and_hasNoNontrivialIso.mp inferInstance).2
  obtain ⟨⟨X₀, m₀⟩, hm₀, _⟩ := HasUniqueCondLeftLcms.existsUnique_isLeftLcm f g m hm
  obtain ⟨h, hh⟩ := hm₀.1.1
  refine ⟨Quiver.Costar.mk h, ?_, fun h' hh' ↦ IsLeftCompl.unique hh' ?_⟩ <;>
    simpa [IsLeftCompl, hh] using hm₀

theorem isLeftCompl_self {X Y : C} (f : X ⟶ Y) : IsLeftCompl f f (𝟙 X) := by
  rw [isLeftCompl_iff, Category.id_comp]
  exact ⟨⟨rightDiv_refl f, rightDiv_refl f⟩, fun _ _ h ↦ h.1⟩
theorem isLeftCompl_id_left {W Z : C} (g : W ⟶ Z) : IsLeftCompl (𝟙 Z) g g := by
  rw [isLeftCompl_iff, Category.comp_id]
  exact ⟨⟨rightDiv_id_left g, rightDiv_refl g⟩, fun _ _ h ↦ h.2⟩
theorem isLeftCompl_id_right {Y Z : C} (f : Y ⟶ Z) : IsLeftCompl f (𝟙 Z) (𝟙 Y) := by
  rw [isLeftCompl_iff, Category.id_comp]
  exact ⟨⟨rightDiv_refl f, rightDiv_id_left f⟩, fun _ _ h ↦ h.1⟩

/-- Composition law for left complementation: `(f₁ ≫ f₂) \ₗ g = f₁ \ₗ (f₂ \ₗ g)`. -/
theorem isLeftCompl_comp_right [IsRightCancellative C]
    {X₁ X₂ Y₁ Y₂ Z W : C} {f₁ : Y₁ ⟶ Y₂} {f₂ : Y₂ ⟶ Z} {g : W ⟶ Z}
    {h₂ : X₂ ⟶ Y₂} {h₁ : X₁ ⟶ Y₁}
    (hh₂ : IsLeftCompl f₂ g h₂) (hh₁ : IsLeftCompl f₁ h₂ h₁) :
    IsLeftCompl (f₁ ≫ f₂) g h₁ := by
  rw [isLeftCompl_iff] at hh₁ hh₂ ⊢
  refine ⟨⟨rightDiv_comp_left h₁ (f₁ ≫ f₂), ?_⟩, fun X' m' hm' ↦ ?_⟩
  · exact rightDiv_trans hh₂.1.2
      (let ⟨k, hk⟩ := hh₁.1.2; ⟨k, by rw [← Category.assoc, hk, Category.assoc]⟩)
  · obtain ⟨u, hu⟩ := hm'.1
    obtain ⟨v, hv⟩ := hh₂.2 m' ⟨⟨u ≫ f₁, by rw [Category.assoc, hu]⟩, hm'.2⟩
    obtain ⟨w, hw⟩ := hh₁.2 (u ≫ f₁) ⟨rightDiv_comp_left u f₁,
      ⟨v, IsRightCancellative.cancel_right f₂ (by rw [Category.assoc, Category.assoc, hu, hv])⟩⟩
    exact ⟨w, by rw [← Category.assoc, ← Category.assoc, Category.assoc w h₁ f₁, hw,
      Category.assoc, hu]⟩

/-- Left complementation distributes over binary left-lcms. -/
theorem isLeftCompl_leftLcm [IsRightCancellative C]
    {X₁ X₂ Y₁ Y₂ Z W U V : C} {f₁ : Y₁ ⟶ Z} {f₂ : Y₂ ⟶ Z} {m : W ⟶ Z} {g : V ⟶ Z}
    {h₁ : X₁ ⟶ V} {h₂ : X₂ ⟶ V} {h : U ⟶ V} (hm : IsLeftLcm f₁ f₂ m)
    (hh₁ : IsLeftCompl g f₁ h₁) (hh₂ : IsLeftCompl g f₂ h₂) (hh : IsLeftLcm h₁ h₂ h) :
    IsLeftCompl g m h := by
  rw [isLeftCompl_iff] at hh₁ hh₂ ⊢
  refine ⟨⟨rightDiv_comp_left h g, hm.2 (h ≫ g)
    ⟨rightDiv_trans hh₁.1.2 (let ⟨u, hu⟩ := hh.1.1; ⟨u, by rw [← Category.assoc, hu]⟩),
      rightDiv_trans hh₂.1.2 (let ⟨u, hu⟩ := hh.1.2; ⟨u, by rw [← Category.assoc, hu]⟩)⟩⟩,
    fun X' m' hm' ↦ ?_⟩
  obtain ⟨u, hu⟩ := hm'.1
  obtain ⟨v₁, hv₁⟩ := hh₁.2 m' ⟨hm'.1, rightDiv_trans hm.1.1 hm'.2⟩
  obtain ⟨v₂, hv₂⟩ := hh₂.2 m' ⟨hm'.1, rightDiv_trans hm.1.2 hm'.2⟩
  obtain ⟨w, hw⟩ := hh.2 u
    ⟨⟨v₁, IsRightCancellative.cancel_right g (by rw [Category.assoc, hv₁, hu])⟩,
      ⟨v₂, IsRightCancellative.cancel_right g (by rw [Category.assoc, hv₂, hu])⟩⟩
  exact ⟨w, by rw [← Category.assoc, hw, hu]⟩

/-- Left complementation distributes over finite-set left-lcms. -/
theorem isLeftCompl_finsetLeftLcm [IsRightCancellative C]
    {Z W U V : C} [DecidableEq (Quiver.Costar V)] {I : Finset (Quiver.Costar Z)} {m : W ⟶ Z}
    {g : V ⟶ Z} (c : Quiver.Costar Z → Quiver.Costar V) {h : U ⟶ V}
    (hm : IsFinsetLeftLcm I m) (hc : ∀ x ∈ I, IsLeftCompl g x.2 (c x).2)
    (hh : IsFinsetLeftLcm (I.image c) h) : IsLeftCompl g m h := by
  rw [isLeftCompl_iff]
  refine ⟨⟨rightDiv_comp_left h g, hm.2 (h ≫ g) fun x hx ↦ ?_⟩, fun X' m' hm' ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hh.1 (c x) (Finset.mem_image_of_mem c hx)
    exact rightDiv_trans (hc x hx).1.2 ⟨u, by rw [← Category.assoc, hu]⟩
  · obtain ⟨u, hu⟩ := hm'.1
    obtain ⟨w, hw⟩ := hh.2 u fun y hy ↦ by
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv⟩ := (hc x hxI).2 m' ⟨hm'.1, rightDiv_trans (hm.1 x hxI) hm'.2⟩
      exact ⟨v, IsRightCancellative.cancel_right g (by rw [Category.assoc, hv, hu])⟩
    exact ⟨w, by rw [← Category.assoc, hw, hu]⟩

end Complementation

/-! ### Section 4: Atoms, Noetherianity, and Opposite-Category Duality -/

section AtomsNoetherian

variable {C : Type u} [Category.{v} C]

/-- A morphism `a : X ⟶ Y` is an atom if it is not an isomorphism and every binary factorization
`u ≫ v = a` has `IsIso u ∨ IsIso v`. -/
def IsAtom {X Y : C} (a : X ⟶ Y) : Prop :=
  ¬ IsIso a ∧ ∀ ⦃Z : C⦄ (u : X ⟶ Z) (v : Z ⟶ Y), u ≫ v = a → IsIso u ∨ IsIso v
theorem isAtom_def {X Y : C} (a : X ⟶ Y) :
    IsAtom a ↔ ¬ IsIso a ∧ ∀ ⦃Z : C⦄ (u : X ⟶ Z) (v : Z ⟶ Y), u ≫ v = a → IsIso u ∨ IsIso v :=
  Iff.rfl
@[simp, grind =] theorem isAtom_iff {X Y : C} (a : X ⟶ Y) :
    IsAtom a ↔ ¬ IsIso a ∧ ∀ ⦃Z : C⦄ (u : X ⟶ Z) (v : Z ⟶ Y), u ≫ v = a → IsIso u ∨ IsIso v :=
  Iff.rfl

/-- Number of non-isomorphism edges along a finite path `p` in `C`. -/
noncomputable def pathNonIsoCount {X : C} : ∀ {Y : C}, Quiver.Path X Y → ℕ
  | _, .nil => 0
  | _, .cons p e =>
    have := Classical.propDecidable (IsIso e)
    pathNonIsoCount p + if IsIso e then 0 else 1

@[simp, grind =] theorem pathNonIsoCount_nil {X : C} :
    pathNonIsoCount (Quiver.Path.nil : Quiver.Path X X) = 0 := rfl
@[simp] theorem pathNonIsoCount_cons_of_isIso {X Y Z : C} (p : Quiver.Path X Y) (e : Y ⟶ Z)
    [IsIso e] : pathNonIsoCount (p.cons e) = pathNonIsoCount p := by
  classical simp [pathNonIsoCount, ‹IsIso e›]
@[simp] theorem pathNonIsoCount_cons_of_not_isIso {X Y Z : C} (p : Quiver.Path X Y) (e : Y ⟶ Z)
    (he : ¬ IsIso e) : pathNonIsoCount (p.cons e) = pathNonIsoCount p + 1 := by
  classical simp [pathNonIsoCount, he]

private lemma pathNonIsoCount_eq_zero_of_isIso [IsLeftCancellative C] {X Y : C}
    (p : Quiver.Path X Y) (hp : IsIso (composePath p)) : pathNonIsoCount p = 0 := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    have _ : IsIso (composePath p ≫ e) := hp
    have ⟨hp', _⟩ := isIso_and_isIso_of_comp_eq_id
      (show composePath p ≫ (e ≫ inv (composePath p ≫ e)) = 𝟙 X by
        rw [← Category.assoc, IsIso.hom_inv_id])
    have _ : IsIso e := by
      have : e = inv (composePath p) ≫ (composePath p ≫ e) := by simp
      rw [this]; infer_instance
    rw [pathNonIsoCount_cons_of_isIso, ih hp']

/-- In a left-cancellative category, `a` is an atom iff every finite path composing to `a` has
exactly one non-isomorphism edge. -/
theorem isAtom_iff_forall_composePath [IsLeftCancellative C] {X Y : C} (a : X ⟶ Y) :
    IsAtom a ↔ ∀ (p : Quiver.Path X Y), composePath p = a → pathNonIsoCount p = 1 := by
  constructor
  · intro ha p hp
    induction p with
    | nil => exact (ha.1 (hp ▸ (inferInstance : IsIso (𝟙 X)))).elim
    | cons p e ih =>
      dsimp [composePath] at hp
      rcases ha.2 (composePath p) e hp with hpIso | heIso
      · have heNotIso : ¬ IsIso e :=
          fun _ ↦ ha.1 (hp ▸ (inferInstance : IsIso (composePath p ≫ e)))
        rw [pathNonIsoCount_cons_of_not_isIso p e heNotIso,
          pathNonIsoCount_eq_zero_of_isIso p hpIso]
      · have hpa : IsAtom (composePath p) := by
          refine ⟨fun _ ↦ ha.1 (hp ▸ inferInstance), fun Z u v huv ↦ ?_⟩
          rcases ha.2 u (v ≫ e) (by rw [← Category.assoc, huv, hp]) with hu | hve
          · exact Or.inl hu
          · have hv : v = (v ≫ e) ≫ inv e := by simp
            exact Or.inr (hv ▸ inferInstance)
        rw [pathNonIsoCount_cons_of_isIso, ih (composePath p) hpa rfl]
  · intro hall
    refine ⟨fun ha ↦ ?_, fun Z u v huv ↦ ?_⟩
    · have h1 := hall a.toPath (composePath_toPath a); simp [Quiver.Hom.toPath] at h1
    · have h1 := hall ((Quiver.Path.nil.cons u).cons v) (by simp [huv])
      by_contra h; push Not at h; simp [h.1, h.2] at h1

/-- Proper left-divisibility lifted to `Quiver.Total C`. -/
def TotalProperLeftDiv (x y : Quiver.Total C) : Prop :=
  ∃ h : x.left = y.left, ProperLeftDiv (eqToHom h.symm ≫ x.hom) y.hom
/-- Proper right-divisibility lifted to `Quiver.Total C`. -/
def TotalProperRightDiv (x y : Quiver.Total C) : Prop :=
  ∃ h : x.right = y.right, ProperRightDiv (x.hom ≫ eqToHom h) y.hom
/-- Proper factoriality lifted to `Quiver.Total C`. -/
def TotalProperFactor (x y : Quiver.Total C) : Prop := ProperFactor x.hom y.hom

/-- A category is left-Noetherian if `TotalProperLeftDiv` is well-founded. -/
class IsLeftNoetherian (C : Type u) [Category.{v} C] : Prop where
  wf_leftDiv : WellFounded (@TotalProperLeftDiv C _)
/-- A category is right-Noetherian if `TotalProperRightDiv` is well-founded. -/
class IsRightNoetherian (C : Type u) [Category.{v} C] : Prop where
  wf_rightDiv : WellFounded (@TotalProperRightDiv C _)
/-- A category is Noetherian if `TotalProperFactor` is well-founded. -/
class IsNoetherian (C : Type u) [Category.{v} C] : Prop where
  wf_factor : WellFounded (@TotalProperFactor C _)

/-- Every Noetherian category is left-Noetherian. -/
instance IsNoetherian.toIsLeftNoetherian [IsNoetherian C] : IsLeftNoetherian C where
  wf_leftDiv := Subrelation.wf (r := @TotalProperFactor C _)
    (fun ⟨hleft, k, hk, hni⟩ ↦ ⟨eqToHom hleft.symm, k, by simpa using hk, Or.inr hni⟩)
    IsNoetherian.wf_factor

/-- Every Noetherian category is right-Noetherian. -/
instance IsNoetherian.toIsRightNoetherian [IsNoetherian C] : IsRightNoetherian C where
  wf_rightDiv := Subrelation.wf (r := @TotalProperFactor C _)
    (fun ⟨hright, k, hk, hni⟩ ↦ ⟨k, eqToHom hright, by simpa [Category.assoc] using hk, Or.inl hni⟩)
    IsNoetherian.wf_factor

/-! #### Opposite-category duality transport -/

theorem leftDiv_op_iff {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Z) :
    LeftDiv f.op g.op ↔ RightDiv f g :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨h.unop, Quiver.Hom.op_inj (by simpa [op_comp] using hh)⟩,
    fun ⟨h, hh⟩ ↦ ⟨h.op, by rw [← op_comp, hh]⟩⟩
theorem rightDiv_op_iff {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    RightDiv f.op g.op ↔ LeftDiv f g :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨h.unop, Quiver.Hom.op_inj (by simpa [op_comp] using hh)⟩,
    fun ⟨h, hh⟩ ↦ ⟨h.op, by rw [← op_comp, hh]⟩⟩
theorem isRightLcm_op_iff {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z) :
    IsRightLcm f.op g.op m.op ↔ IsLeftLcm f g m :=
  ⟨fun ⟨⟨hf, hg⟩, hmin⟩ ↦ ⟨⟨(leftDiv_op_iff f m).mp hf, (leftDiv_op_iff g m).mp hg⟩,
      fun _ m' hm' ↦ (leftDiv_op_iff m m').mp (hmin m'.op
        ⟨(leftDiv_op_iff f m').mpr hm'.1, (leftDiv_op_iff g m').mpr hm'.2⟩)⟩,
    fun ⟨⟨hf, hg⟩, hmin⟩ ↦ ⟨⟨(leftDiv_op_iff f m).mpr hf, (leftDiv_op_iff g m).mpr hg⟩,
      fun _ m' hm' ↦ by simpa using (leftDiv_op_iff m m'.unop).mpr (hmin m'.unop
        ⟨(leftDiv_op_iff f m'.unop).mp (by simpa using hm'.1),
          (leftDiv_op_iff g m'.unop).mp (by simpa using hm'.2)⟩)⟩⟩
theorem isLeftLcm_op_iff {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) :
    IsLeftLcm f.op g.op m.op ↔ IsRightLcm f g m :=
  ⟨fun ⟨⟨hf, hg⟩, hmin⟩ ↦ ⟨⟨(rightDiv_op_iff f m).mp hf, (rightDiv_op_iff g m).mp hg⟩,
      fun _ m' hm' ↦ (rightDiv_op_iff m m').mp (hmin m'.op
        ⟨(rightDiv_op_iff f m').mpr hm'.1, (rightDiv_op_iff g m').mpr hm'.2⟩)⟩,
    fun ⟨⟨hf, hg⟩, hmin⟩ ↦ ⟨⟨(rightDiv_op_iff f m).mpr hf, (rightDiv_op_iff g m).mpr hg⟩,
      fun _ m' hm' ↦ by simpa using (rightDiv_op_iff m m'.unop).mpr (hmin m'.unop
        ⟨(rightDiv_op_iff f m'.unop).mp (by simpa using hm'.1),
          (rightDiv_op_iff g m'.unop).mp (by simpa using hm'.2)⟩)⟩⟩
theorem isRightCompl_op_iff {X Y Z W : C} (f : Y ⟶ Z) (g : W ⟶ Z) (h : X ⟶ Y) :
    IsRightCompl f.op g.op h.op ↔ IsLeftCompl f g h := by
  rw [isRightCompl_iff, isLeftCompl_iff, ← op_comp, isRightLcm_op_iff]
theorem isLeftCompl_op_iff {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W) :
    IsLeftCompl f.op g.op h.op ↔ IsRightCompl f g h := by
  rw [isLeftCompl_iff, isRightCompl_iff, ← op_comp, isLeftLcm_op_iff]

/-- The opposite of a right-cancellative category is left-cancellative. -/
instance isLeftCancellative_op [IsRightCancellative C] : IsLeftCancellative Cᵒᵖ where
  cancel_left _ _ _ f _ _ h :=
    Quiver.Hom.unop_inj (IsRightCancellative.cancel_right f.unop
      (Quiver.Hom.op_inj (by simpa using h)))
/-- The opposite of a left-cancellative category is right-cancellative. -/
instance isRightCancellative_op [IsLeftCancellative C] : IsRightCancellative Cᵒᵖ where
  cancel_right _ _ _ _ _ g h :=
    Quiver.Hom.unop_inj (IsLeftCancellative.cancel_left g.unop
      (Quiver.Hom.op_inj (by simpa using h)))
/-- Having no nontrivial isomorphisms passes to the opposite category. -/
instance hasNoNontrivialIso_op [HasNoNontrivialIso C] : HasNoNontrivialIso Cᵒᵖ where
  eq_id_of_isIso X Y e _ := by
    have : IsIso e.unop := (isIso_unop_iff e).mpr ‹IsIso e›
    have hXY : Y = X := Opposite.unop_injective (HasNoNontrivialIso.obj_eq_of_isIso e.unop).symm
    subst hXY
    rw [show e = 𝟙 Y from Quiver.Hom.unop_inj (HasNoNontrivialIso.hom_eq_id_of_isIso e.unop)]
/-- The opposite of a right-Noetherian category is left-Noetherian. -/
instance isLeftNoetherian_op [IsRightNoetherian C] : IsLeftNoetherian Cᵒᵖ where
  wf_leftDiv := Subrelation.wf
    (r := InvImage (@TotalProperRightDiv C _) fun x : Quiver.Total Cᵒᵖ ↦
      Quiver.Total.mk x.right.unop x.left.unop x.hom.unop)
    (fun {x y} h ↦ by
      rcases x with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩
      rcases h with ⟨hleft, k, hk, hni⟩; dsimp at hleft k hk hni; subst hleft
      simp only [eqToHom_refl, Category.id_comp] at hk
      exact ⟨rfl, k.unop, by simpa using congrArg Quiver.Hom.unop hk,
        fun _ ↦ hni ((isIso_unop_iff k).mp inferInstance)⟩)
    (InvImage.wf _ IsRightNoetherian.wf_rightDiv)
/-- The opposite of a left-Noetherian category is right-Noetherian. -/
instance isRightNoetherian_op [IsLeftNoetherian C] : IsRightNoetherian Cᵒᵖ where
  wf_rightDiv := Subrelation.wf
    (r := InvImage (@TotalProperLeftDiv C _) fun x : Quiver.Total Cᵒᵖ ↦
      Quiver.Total.mk x.right.unop x.left.unop x.hom.unop)
    (fun {x y} h ↦ by
      rcases x with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩
      rcases h with ⟨hright, k, hk, hni⟩; dsimp at hright k hk hni; subst hright
      simp only [eqToHom_refl, Category.comp_id] at hk
      exact ⟨rfl, k.unop, by simpa using congrArg Quiver.Hom.unop hk,
        fun _ ↦ hni ((isIso_unop_iff k).mp inferInstance)⟩)
    (InvImage.wf _ IsLeftNoetherian.wf_leftDiv)

end AtomsNoetherian

/-! ### Section 5: Presented Categories, Homogeneous Presentations, and Presented Groupoids -/

section Presentations

variable {V : Type u} [Quiver.{v} V]

/-- Length functor `Paths V ⥤ SingleObj (Multiplicative ℕ)` sending every arrow to `1`. -/
def pathLengthFunctor (V : Type u) [Quiver.{v} V] : Paths V ⥤ SingleObj (Multiplicative ℕ) :=
  Paths.lift { obj := fun _ ↦ SingleObj.star _, map := fun _ ↦ Multiplicative.ofAdd 1 }

/-- Length of a morphism in `Paths V`, computed functorially via `pathLengthFunctor`. -/
def pathsLength {X Y : Paths V} (p : X ⟶ Y) : ℕ :=
  Multiplicative.toAdd ((pathLengthFunctor V).map p)

@[simp, grind =] theorem pathsLength_id (X : Paths V) : pathsLength (𝟙 X) = 0 := rfl
@[simp, grind =] theorem pathsLength_comp {X Y Z : Paths V} (p : X ⟶ Y) (q : Y ⟶ Z) :
    pathsLength (p ≫ q) = pathsLength p + pathsLength q := by
  dsimp only [pathsLength]; rw [Functor.map_comp]; exact Nat.add_comm _ _
@[simp, grind =] theorem pathsLength_of_map {X Y : V} (e : X ⟶ Y) :
    pathsLength ((Paths.of V).map e) = 1 := rfl
theorem pathsLength_eq_path_length {X Y : V} (p : Quiver.Path X Y) :
    pathsLength (p : (Paths.of V).obj X ⟶ (Paths.of V).obj Y) = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    have h1 : (pathLengthFunctor V).map ((p.cons e : Quiver.Path X _) :
        (Paths.of V).obj X ⟶ (Paths.of V).obj _) =
        (pathLengthFunctor V).map (p : (Paths.of V).obj X ⟶ _) ≫ Multiplicative.ofAdd 1 := rfl
    change Multiplicative.toAdd ((pathLengthFunctor V).map _) = p.length + 1
    rw [h1]; change 1 + pathsLength (p : (Paths.of V).obj X ⟶ _) = p.length + 1
    rw [ih, Nat.add_comm]

private lemma paths_eq_id_of_length_zero {X Y : Paths V} (p : X ⟶ Y) (h : pathsLength p = 0) :
    Quiver.Star.mk p = Quiver.Star.mk (𝟙 X) := by
  induction p using Paths.induction_fixed_source with
  | id => rfl
  | comp q e _ => rw [pathsLength_comp, pathsLength_of_map] at h; omega

/-- A relation `R` on `Paths V` has no `ε`-relations if `R p q → (p.length = 0 ↔ q.length = 0)`. -/
def HasNoEpsRel (R : HomRel (Paths V)) : Prop :=
  ∀ ⦃X Y : V⦄ (p q : Quiver.Path X Y), R p q → (p.length = 0 ↔ q.length = 0)
theorem hasNoEpsRel_def (R : HomRel (Paths V)) :
    HasNoEpsRel R ↔ ∀ ⦃X Y : V⦄ (p q : Quiver.Path X Y), R p q → (p.length = 0 ↔ q.length = 0) :=
  Iff.rfl
@[simp, grind =] theorem hasNoEpsRel_iff (R : HomRel (Paths V)) :
    HasNoEpsRel R ↔ ∀ ⦃X Y : V⦄ (p q : Quiver.Path X Y), R p q → (p.length = 0 ↔ q.length = 0) :=
  Iff.rfl

private lemma hasNoEpsRel_pathsLength {R : HomRel (Paths V)} (hR : HasNoEpsRel R)
    {X Y : Paths V} {p q : X ⟶ Y} (h : R p q) : pathsLength p = 0 ↔ pathsLength q = 0 :=
  (show ∀ (a b : V) (r s : Quiver.Path a b),
      R (r : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
        (s : (Paths.of V).obj a ⟶ (Paths.of V).obj b) →
      (pathsLength (r : (Paths.of V).obj a ⟶ (Paths.of V).obj b) = 0 ↔
        pathsLength (s : (Paths.of V).obj a ⟶ (Paths.of V).obj b) = 0) from fun a b r s hrs ↦ by
    rw [pathsLength_eq_path_length r, pathsLength_eq_path_length s]; exact hR r s hrs) X Y p q h

/-- If a presentation relation `R` on `Paths V` contains no `ε`-relations, then `Quotient R` has
no nontrivial isomorphisms. -/
theorem hasNoNontrivialIso_quotient_of_hasNoEpsRel {R : HomRel (Paths V)} (hR : HasNoEpsRel R) :
    HasNoNontrivialIso (Quotient R) := by
  refine ⟨fun X Y e _ ↦ ?_⟩
  rcases X with ⟨x⟩; rcases Y with ⟨y⟩
  obtain ⟨p, rfl⟩ := (Quotient.functor R).map_surjective e
  obtain ⟨q, hq⟩ := (Quotient.functor R).map_surjective (inv ((Quotient.functor R).map p))
  have hcomp : (Quotient.functor R).map (p ≫ q) = (Quotient.functor R).map (𝟙 x) := by
    rw [(Quotient.functor R).map_comp, hq, IsIso.hom_inv_id, Functor.map_id]
  have heqv := (Quotient.functor_homRel_eq_compClosure_eqvGen R (p ≫ q) (𝟙 x)).mp hcomp
  have hlen : ∀ {u v : x ⟶ x},
      Relation.EqvGen (@HomRel.CompClosure (Paths V) _ R x x) u v →
        (pathsLength u = 0 ↔ pathsLength v = 0) := by
    intro u v huv
    induction huv with
    | rel _ _ hr =>
      rcases hr with ⟨_, _, _, _, _, _, hr⟩
      simp only [pathsLength_comp, Nat.add_eq_zero_iff, hasNoEpsRel_pathsLength hR hr]
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hpq0 : pathsLength (p ≫ q) = 0 := (hlen heqv).mpr (pathsLength_id x)
  rw [pathsLength_comp] at hpq0
  have hstar := paths_eq_id_of_length_zero p (Nat.eq_zero_of_add_eq_zero_right hpq0)
  obtain rfl : y = x := congrArg Sigma.fst hstar
  have hp : p = 𝟙 y := eq_of_heq (Sigma.mk.inj hstar).2
  rw [hp, Functor.map_id]; rfl

/-- A relation `R` on `Paths V` is homogeneous if `R p q → p.length = q.length`. -/
def IsHomogeneousRel (R : HomRel (Paths V)) : Prop :=
  ∀ ⦃X Y : V⦄ (p q : Quiver.Path X Y), R p q → p.length = q.length
theorem isHomogeneousRel_def (R : HomRel (Paths V)) :
    IsHomogeneousRel R ↔ ∀ ⦃X Y : V⦄ (p q : Quiver.Path X Y), R p q → p.length = q.length :=
  Iff.rfl
@[simp, grind =] theorem isHomogeneousRel_iff (R : HomRel (Paths V)) :
    IsHomogeneousRel R ↔ ∀ ⦃X Y : V⦄ (p q : Quiver.Path X Y), R p q → p.length = q.length :=
  Iff.rfl
theorem IsHomogeneousRel.hasNoEpsRel {R : HomRel (Paths V)} (hR : IsHomogeneousRel R) :
    HasNoEpsRel R := fun _ _ p q h ↦ by rw [hR p q h]

private lemma isHomogeneousRel_pathsLength {R : HomRel (Paths V)} (hR : IsHomogeneousRel R)
    {X Y : Paths V} {p q : X ⟶ Y} (h : R p q) : pathsLength p = pathsLength q :=
  (show ∀ (a b : V) (r s : Quiver.Path a b),
      R (r : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
        (s : (Paths.of V).obj a ⟶ (Paths.of V).obj b) →
      pathsLength (r : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
        pathsLength (s : (Paths.of V).obj a ⟶ (Paths.of V).obj b) from fun a b r s hrs ↦ by
    rw [pathsLength_eq_path_length r, pathsLength_eq_path_length s]; exact hR r s hrs) X Y p q h

/-- Path length of a morphism in `Quotient R` for a homogeneous relation `R`. -/
def quotientLength {R : HomRel (Paths V)} (hR : IsHomogeneousRel R)
    {X Y : Quotient R} (f : X ⟶ Y) : ℕ :=
  Quot.liftOn f (fun p ↦ pathsLength p) (fun _ _ h ↦ by
    rcases h with ⟨_, _, u, m₁, m₂, v, hr⟩
    simp only [pathsLength_comp, isHomogeneousRel_pathsLength hR hr])

theorem quotientLength_def {R : HomRel (Paths V)} (hR : IsHomogeneousRel R)
    {X Y : Paths V} (p : X ⟶ Y) :
    quotientLength hR ((Quotient.functor R).map p) = pathsLength p := rfl
@[simp, grind =] theorem quotientLength_mk {R : HomRel (Paths V)} (hR : IsHomogeneousRel R)
    {X Y : V} (p : Quiver.Path X Y) :
    quotientLength hR ((Quotient.functor R).map (p : (Paths.of V).obj X ⟶ (Paths.of V).obj Y)) =
      p.length := pathsLength_eq_path_length p
@[simp, grind =] theorem quotientLength_id {R : HomRel (Paths V)} (hR : IsHomogeneousRel R)
    (X : Quotient R) : quotientLength hR (𝟙 X) = 0 := rfl
@[simp, grind =] theorem quotientLength_comp {R : HomRel (Paths V)} (hR : IsHomogeneousRel R)
    {X Y Z : Quotient R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    quotientLength hR (f ≫ g) = quotientLength hR f + quotientLength hR g := by
  rcases X with ⟨x⟩; rcases Y with ⟨y⟩; rcases Z with ⟨z⟩
  obtain ⟨p, rfl⟩ := (Quotient.functor R).map_surjective f
  obtain ⟨q, rfl⟩ := (Quotient.functor R).map_surjective g
  rw [← (Quotient.functor R).map_comp, quotientLength_def, quotientLength_def, quotientLength_def,
    pathsLength_comp]

/-- In a homogeneously presented category, `quotientLength hR f = 0 ↔ IsIso f`. -/
theorem quotientLength_eq_zero_iff_isIso {R : HomRel (Paths V)} (hR : IsHomogeneousRel R)
    {X Y : Quotient R} (f : X ⟶ Y) : quotientLength hR f = 0 ↔ IsIso f := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩
  · rcases X with ⟨x⟩; rcases Y with ⟨y⟩
    obtain ⟨p, rfl⟩ := (Quotient.functor R).map_surjective f
    have hstar := paths_eq_id_of_length_zero p h0
    obtain rfl : y = x := congrArg Sigma.fst hstar
    have hp : p = 𝟙 y := eq_of_heq (Sigma.mk.inj hstar).2
    rw [hp, Functor.map_id]; infer_instance
  · have : HasNoNontrivialIso (Quotient R) :=
      hasNoNontrivialIso_quotient_of_hasNoEpsRel hR.hasNoEpsRel
    obtain rfl : Y = X := HasNoNontrivialIso.obj_eq_of_isIso f
    rw [HasNoNontrivialIso.hom_eq_id_of_isIso f, quotientLength_id]

/-- Every homogeneously presented category `Quotient R` is Noetherian. -/
theorem isNoetherian_quotient_of_isHomogeneousRel {R : HomRel (Paths V)}
    (hR : IsHomogeneousRel R) : IsNoetherian (Quotient R) :=
  ⟨Subrelation.wf
    (r := InvImage (· < ·) fun x : Quiver.Total (Quotient R) ↦ quotientLength hR x.hom)
    (fun {x y} ⟨u, v, huv, hni⟩ ↦ by
      have hlen : quotientLength hR y.hom =
          quotientLength hR u + quotientLength hR x.hom + quotientLength hR v := by
        rw [← huv, quotientLength_comp, quotientLength_comp, Nat.add_assoc]
      have hpos : 0 < quotientLength hR u ∨ 0 < quotientLength hR v := by
        refine hni.imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
          exact Nat.pos_of_ne_zero fun h0 ↦ h ((quotientLength_eq_zero_iff_isIso hR _).mp h0)
      change quotientLength hR x.hom < quotientLength hR y.hom; lia)
    (InvImage.wf _ wellFounded_lt)⟩

/-- In a homogeneously presented category `Quotient R`, a morphism is an atom iff its length
is `1`. -/
theorem isAtom_quotient_iff_length_eq_one {R : HomRel (Paths V)} (hR : IsHomogeneousRel R)
    {X Y : Quotient R} (f : X ⟶ Y) : IsAtom f ↔ quotientLength hR f = 1 := by
  constructor
  · intro hf
    have hpos : 0 < quotientLength hR f :=
      Nat.pos_of_ne_zero (fun h0 ↦ hf.1 ((quotientLength_eq_zero_iff_isIso hR f).mp h0))
    rcases X with ⟨x⟩; rcases Y with ⟨y⟩
    obtain ⟨p, rfl⟩ := (Quotient.functor R).map_surjective f
    rw [quotientLength_def] at hpos ⊢
    induction p using Paths.induction_fixed_source with
    | id => simp at hpos
    | comp q e _ =>
      have hdecomp : (Quotient.functor R).map q ≫ (Quotient.functor R).map ((Paths.of V).map e) =
          (Quotient.functor R).map (q ≫ (Paths.of V).map e) :=
        ((Quotient.functor R).map_comp q ((Paths.of V).map e)).symm
      rcases hf.2 _ _ hdecomp with hqIso | heIso
      · have hq0 : pathsLength q = 0 := (quotientLength_eq_zero_iff_isIso hR _).mpr hqIso
        rw [pathsLength_comp, hq0, pathsLength_of_map, Nat.zero_add]
      · have he0 : pathsLength ((Paths.of V).map e) = 0 :=
          (quotientLength_eq_zero_iff_isIso hR _).mpr heIso
        rw [pathsLength_of_map] at he0; omega
  · intro h1
    refine ⟨fun hf ↦ ?_, fun Z u v huv ↦ ?_⟩
    · have := (quotientLength_eq_zero_iff_isIso hR f).mpr hf; lia
    · have hsum : quotientLength hR u + quotientLength hR v = 1 := by
        rw [← quotientLength_comp, huv, h1]
      rcases Nat.eq_zero_or_pos (quotientLength hR u) with hu0 | _
      · exact Or.inl ((quotientLength_eq_zero_iff_isIso hR u).mp hu0)
      · exact Or.inr ((quotientLength_eq_zero_iff_isIso hR v).mp (by lia))

/-! #### Presented Groupoids and Identification with `FreeGroupoid (Quotient R)` -/

/-- The relation on `Paths (Quiver.Symmetrify V)` defining the presented groupoid `⟨V | R⟩`. -/
inductive PresentedGroupoidRel (R : HomRel (Paths V)) :
    HomRel (Paths (Quiver.Symmetrify V)) where
  | rel {X Y : Paths V} {p q : X ⟶ Y} (h : R p q) :
    PresentedGroupoidRel R
      ((Paths.lift (Quiver.Symmetrify.of ⋙q Paths.of (Quiver.Symmetrify V))).map p)
      ((Paths.lift (Quiver.Symmetrify.of ⋙q Paths.of (Quiver.Symmetrify V))).map q)
  | pos_neg {X Y : V} (e : X ⟶ Y) :
    PresentedGroupoidRel R
      ((Paths.of (Quiver.Symmetrify V)).map (Quiver.Symmetrify.of.map e) ≫
        (Paths.of (Quiver.Symmetrify V)).map (Quiver.reverse (Quiver.Symmetrify.of.map e)))
      (𝟙 ((Paths.of (Quiver.Symmetrify V)).obj (Quiver.Symmetrify.of.obj X)))
  | neg_pos {X Y : V} (e : X ⟶ Y) :
    PresentedGroupoidRel R
      ((Paths.of (Quiver.Symmetrify V)).map (Quiver.reverse (Quiver.Symmetrify.of.map e)) ≫
        (Paths.of (Quiver.Symmetrify V)).map (Quiver.Symmetrify.of.map e))
      (𝟙 ((Paths.of (Quiver.Symmetrify V)).obj (Quiver.Symmetrify.of.obj Y)))

/-- The presented groupoid `⟨V | R⟩ := Quotient (PresentedGroupoidRel R)`. -/
abbrev PresentedGroupoid (R : HomRel (Paths V)) :=
  CategoryTheory.Quotient (PresentedGroupoidRel R)

namespace PresentedGroupoid

variable {R : HomRel (Paths V)}

private lemma quotient_edge_comp_reverse (R : HomRel (Paths V))
    {X Y : Quiver.Symmetrify V} (e : X ⟶ Y) :
    (Quotient.functor (PresentedGroupoidRel R)).map ((Paths.of (Quiver.Symmetrify V)).map e) ≫
      (Quotient.functor (PresentedGroupoidRel R)).map
        ((Paths.of (Quiver.Symmetrify V)).map (Quiver.reverse e)) = 𝟙 _ := by
  rw [← (Quotient.functor (PresentedGroupoidRel R)).map_comp]
  rcases e with e | e
  · exact Quotient.sound _ (PresentedGroupoidRel.pos_neg e)
  · exact Quotient.sound _ (PresentedGroupoidRel.neg_pos e)

private lemma isIso_quotient_map {X Y : Paths (Quiver.Symmetrify V)} (p : X ⟶ Y) :
    IsIso ((Quotient.functor (PresentedGroupoidRel R)).map p) := by
  let Q := Quotient.functor (PresentedGroupoidRel R)
  induction p using Paths.induction_fixed_source with
  | id => rw [Q.map_id]; infer_instance
  | comp q e ih =>
    rw [Q.map_comp]
    have he : IsIso (Q.map ((Paths.of (Quiver.Symmetrify V)).map e)) :=
      ⟨⟨Q.map ((Paths.of (Quiver.Symmetrify V)).map (Quiver.reverse e)),
        quotient_edge_comp_reverse R e,
        by simpa using quotient_edge_comp_reverse R (Quiver.reverse e)⟩⟩
    infer_instance

/-- Every morphism in `PresentedGroupoid R` is an isomorphism, inducing a `Groupoid` instance. -/
noncomputable instance instGroupoid : Groupoid (PresentedGroupoid R) :=
  Groupoid.ofIsIso (fun {X Y} f ↦ by
    rcases X with ⟨x⟩; rcases Y with ⟨y⟩
    obtain ⟨p, rfl⟩ := (Quotient.functor (PresentedGroupoidRel R)).map_surjective f
    exact isIso_quotient_map p)

/-- The canonical prefunctor `V ⥤q PresentedGroupoid R`. -/
def of (R : HomRel (Paths V)) : V ⥤q PresentedGroupoid R :=
  Quiver.Symmetrify.of ⋙q (Paths.of (Quiver.Symmetrify V)) ⋙q
    (Quotient.functor (PresentedGroupoidRel R)).toPrefunctor

@[simp, grind =] theorem of_obj (R : HomRel (Paths V)) (X : V) :
    (of R).obj X = (Quotient.functor (PresentedGroupoidRel R)).obj
      ((Paths.of (Quiver.Symmetrify V)).obj (Quiver.Symmetrify.of.obj X)) := rfl
@[simp, grind =] theorem of_map (R : HomRel (Paths V)) {X Y : V} (e : X ⟶ Y) :
    (of R).map e = (Quotient.functor (PresentedGroupoidRel R)).map
      ((Paths.of (Quiver.Symmetrify V)).map (Quiver.Symmetrify.of.map e)) := rfl

private lemma pathsLift_symmetrify_eq {G : Type u'} [Groupoid.{v'} G] (φ : V ⥤q G) :
    Paths.lift (Quiver.Symmetrify.of ⋙q Paths.of (Quiver.Symmetrify V)) ⋙
      Paths.lift (Quiver.Symmetrify.lift φ) = Paths.lift φ := by
  apply Paths.lift_unique
  change (Paths.of V ⋙q
      (Paths.lift (Quiver.Symmetrify.of ⋙q Paths.of (Quiver.Symmetrify V))).toPrefunctor) ⋙q
      (Paths.lift (Quiver.Symmetrify.lift φ)).toPrefunctor = φ
  rw [Paths.lift_spec]
  change Quiver.Symmetrify.of ⋙q (Paths.of (Quiver.Symmetrify V) ⋙q
      (Paths.lift (Quiver.Symmetrify.lift φ)).toPrefunctor) = φ
  rw [Paths.lift_spec, Quiver.Symmetrify.lift_spec]

/-- Universal lift of an `R`-respecting prefunctor `φ : V ⥤q G` into a groupoid `G`. -/
def lift {G : Type u'} [Groupoid.{v'} G] (φ : V ⥤q G)
    (hφ : ∀ ⦃X Y : Paths V⦄ {p q : X ⟶ Y}, R p q → (Paths.lift φ).map p = (Paths.lift φ).map q) :
    PresentedGroupoid R ⥤ G :=
  Quotient.lift (PresentedGroupoidRel R) (Paths.lift (Quiver.Symmetrify.lift φ)) (by
    intro X Y f₁ f₂ hr
    let L := Paths.lift (Quiver.Symmetrify.lift φ)
    induction hr with
    | rel h =>
      change (Paths.lift (Quiver.Symmetrify.of ⋙q Paths.of (Quiver.Symmetrify V)) ⋙ L).map _ =
        (Paths.lift (Quiver.Symmetrify.of ⋙q Paths.of (Quiver.Symmetrify V)) ⋙ L).map _
      rw [pathsLift_symmetrify_eq φ]; exact hφ h
    | pos_neg e | neg_pos e =>
      have h1 : L.map ((Paths.of (Quiver.Symmetrify V)).map (Quiver.Symmetrify.of.map e)) =
          φ.map e := Category.id_comp _
      have h2 : L.map ((Paths.of (Quiver.Symmetrify V)).map
          (Quiver.reverse (Quiver.Symmetrify.of.map e))) = Groupoid.inv (φ.map e) :=
        Category.id_comp _
      rw [L.map_comp, L.map_id, h1, h2]
      first | exact Groupoid.comp_inv (φ.map e) | exact Groupoid.inv_comp (φ.map e))

/-- `lift φ hφ` extends `φ` along `PresentedGroupoid.of R`. -/
theorem lift_spec {G : Type u'} [Groupoid.{v'} G] (φ : V ⥤q G)
    (hφ : ∀ ⦃X Y : Paths V⦄ {p q : X ⟶ Y}, R p q → (Paths.lift φ).map p = (Paths.lift φ).map q) :
    of R ⋙q (lift φ hφ).toPrefunctor = φ :=
  Prefunctor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Category.id_comp _)

/-- Uniqueness of the lifted functor `PresentedGroupoid R ⥤ G`. -/
theorem lift_unique {G : Type u'} [Groupoid.{v'} G] (φ : V ⥤q G)
    (hφ : ∀ ⦃X Y : Paths V⦄ {p q : X ⟶ Y}, R p q → (Paths.lift φ).map p = (Paths.lift φ).map q)
    (Φ : PresentedGroupoid R ⥤ G) (hΦ : of R ⋙q Φ.toPrefunctor = φ) :
    Φ = lift φ hφ := by
  apply Quotient.lift_unique; apply Paths.lift_unique; apply Quiver.Symmetrify.lift_unique
  · exact hΦ
  · intro X Y e
    let Q := Quotient.functor (PresentedGroupoidRel R)
    let me := (Paths.of (Quiver.Symmetrify V)).map e
    let mre := (Paths.of (Quiver.Symmetrify V)).map (Quiver.reverse e)
    change Φ.map (Q.map mre) = Groupoid.inv (Φ.map (Q.map me))
    have hΦcomp : Φ.map (Q.map me) ≫ Φ.map (Q.map mre) = 𝟙 _ := by
      rw [← Φ.map_comp, quotient_edge_comp_reverse R e, Φ.map_id]
    simpa [Category.assoc] using congrArg (Groupoid.inv (Φ.map (Q.map me)) ≫ ·) hΦcomp

/-- `Paths.lift (of R)` identifies `R`-related paths in `PresentedGroupoid R`. -/
theorem pathsLift_of_rel (R : HomRel (Paths V)) {X Y : Paths V} {p q : X ⟶ Y} (h : R p q) :
    (Paths.lift (of R)).map p = (Paths.lift (of R)).map q := by
  have hfac : Paths.lift (of R) =
      Paths.lift (Quiver.Symmetrify.of ⋙q Paths.of (Quiver.Symmetrify V)) ⋙
        Quotient.functor (PresentedGroupoidRel R) := by
    symm; apply Paths.lift_unique
    change (Paths.of V ⋙q
        (Paths.lift (Quiver.Symmetrify.of ⋙q Paths.of (Quiver.Symmetrify V))).toPrefunctor) ⋙q
        (Quotient.functor (PresentedGroupoidRel R)).toPrefunctor = of R
    rw [Paths.lift_spec]; rfl
  rw [hfac]; exact Quotient.sound _ (PresentedGroupoidRel.rel h)

/-- The canonical functor `Quotient R ⥤ PresentedGroupoid R`. -/
def ofQuotient (R : HomRel (Paths V)) : Quotient R ⥤ PresentedGroupoid R :=
  Quotient.lift R (Paths.lift (of R)) (fun _ _ _ _ h ↦ pathsLift_of_rel R h)

/-- Canonical functor from `PresentedGroupoid R` to the enveloping groupoid
`FreeGroupoid (Quotient R)`. -/
noncomputable def toFreeGroupoidQuotient (R : HomRel (Paths V)) :
    PresentedGroupoid R ⥤ FreeGroupoid (Quotient R) :=
  lift (Paths.of V ⋙q (Quotient.functor R ⋙ FreeGroupoid.of (Quotient R)).toPrefunctor)
    (fun _ _ p q h ↦ by
      have hlift :
          Paths.lift (Paths.of V ⋙q
              (Quotient.functor R ⋙ FreeGroupoid.of (Quotient R)).toPrefunctor) =
            Quotient.functor R ⋙ FreeGroupoid.of (Quotient R) :=
        (Paths.lift_unique _ (Quotient.functor R ⋙ FreeGroupoid.of (Quotient R)) rfl).symm
      rw [hlift]
      change (FreeGroupoid.of (Quotient R)).map ((Quotient.functor R).map p) =
        (FreeGroupoid.of (Quotient R)).map ((Quotient.functor R).map q)
      rw [Quotient.sound R h])

/-- Canonical inverse functor `FreeGroupoid (Quotient R) ⥤ PresentedGroupoid R`. -/
noncomputable def ofFreeGroupoidQuotient (R : HomRel (Paths V)) :
    FreeGroupoid (Quotient R) ⥤ PresentedGroupoid R :=
  FreeGroupoid.lift (ofQuotient R)

/-- `toFreeGroupoidQuotient R ⋙ ofFreeGroupoidQuotient R = 𝟭 (PresentedGroupoid R)`. -/
theorem toFreeGroupoidQuotient_comp_ofFreeGroupoidQuotient (R : HomRel (Paths V)) :
    toFreeGroupoidQuotient R ⋙ ofFreeGroupoidQuotient R = 𝟭 (PresentedGroupoid R) := by
  have hid :
      of R ⋙q (toFreeGroupoidQuotient R ⋙ ofFreeGroupoidQuotient R).toPrefunctor = of R := by
    change (of R ⋙q (toFreeGroupoidQuotient R).toPrefunctor) ⋙q
      (ofFreeGroupoidQuotient R).toPrefunctor = of R
    dsimp only [toFreeGroupoidQuotient]; rw [lift_spec]
    refine Prefunctor.ext (fun _ ↦ rfl) (fun X Y e ↦ ?_)
    change (FreeGroupoid.lift (ofQuotient R)).map
        (FreeGroupoid.homMk ((Quotient.functor R).map ((Paths.of V).map e))) = (of R).map e
    rw [FreeGroupoid.lift_map_homMk]
    exact Prefunctor.congr_hom (Paths.lift_spec (of R)) e
  rw [lift_unique (of R) (fun _ _ _ _ h ↦ pathsLift_of_rel R h) _ hid]
  exact (lift_unique (of R) (fun _ _ _ _ h ↦ pathsLift_of_rel R h) (𝟭 _) rfl).symm

/-- `ofFreeGroupoidQuotient R ⋙ toFreeGroupoidQuotient R = 𝟭 (FreeGroupoid (Quotient R))`. -/
theorem ofFreeGroupoidQuotient_comp_toFreeGroupoidQuotient (R : HomRel (Paths V)) :
    ofFreeGroupoidQuotient R ⋙ toFreeGroupoidQuotient R = 𝟭 (FreeGroupoid (Quotient R)) := by
  apply FreeGroupoid.lift_unique'; rw [← Functor.assoc]
  dsimp only [ofFreeGroupoidQuotient]; rw [FreeGroupoid.lift_spec, Functor.comp_id]
  apply Quotient.lift_unique'; rw [← Functor.assoc]
  dsimp only [ofQuotient]; rw [Quotient.lift_spec]
  have h1 : Paths.lift (of R) ⋙ toFreeGroupoidQuotient R =
      Paths.lift (of R ⋙q (toFreeGroupoidQuotient R).toPrefunctor) := by
    apply Paths.lift_unique
    change (Paths.of V ⋙q (Paths.lift (of R)).toPrefunctor) ⋙q
      (toFreeGroupoidQuotient R).toPrefunctor = _
    rw [Paths.lift_spec]
  rw [h1]; dsimp only [toFreeGroupoidQuotient]; rw [lift_spec]
  exact (Paths.lift_unique _ (Quotient.functor R ⋙ FreeGroupoid.of (Quotient R)) rfl).symm

/-- Functoriality of `PresentedGroupoid` for a relation-preserving prefunctor. -/
noncomputable def map {W : Type u'} [Quiver.{v'} W] {R : HomRel (Paths V)} {S : HomRel (Paths W)}
    (φ : V ⥤q W)
    (hφ : ∀ ⦃X Y : Paths V⦄ {p q : X ⟶ Y}, R p q →
      (Quotient.functor S).map ((Paths.lift (φ ⋙q Paths.of W)).map p) =
        (Quotient.functor S).map ((Paths.lift (φ ⋙q Paths.of W)).map q)) :
    PresentedGroupoid R ⥤ PresentedGroupoid S :=
  lift (φ ⋙q of S) (fun _ _ p q h ↦ by
    have h1 : Paths.lift (φ ⋙q of S) =
        Paths.lift (φ ⋙q Paths.of W) ⋙ Quotient.functor S ⋙ ofQuotient S := by
      symm; apply Paths.lift_unique
      change (Paths.of V ⋙q (Paths.lift (φ ⋙q Paths.of W)).toPrefunctor) ⋙q
        (Quotient.functor S ⋙ ofQuotient S).toPrefunctor = φ ⋙q of S
      rw [Paths.lift_spec]
      change φ ⋙q (Paths.of W ⋙q (Quotient.functor S ⋙ ofQuotient S).toPrefunctor) = φ ⋙q of S
      rw [show Quotient.functor S ⋙ ofQuotient S = Paths.lift (of S) from
        Quotient.lift_spec S (Paths.lift (of S)) _, Paths.lift_spec]
    rw [h1]; exact congrArg (ofQuotient S).map (hφ h))

/-- Naturality of the canonical isomorphism `PresentedGroupoid R ≅ FreeGroupoid (Quotient R)`. -/
theorem toFreeGroupoidQuotient_naturality {W : Type u'} [Quiver.{v'} W]
    {R : HomRel (Paths V)} {S : HomRel (Paths W)} (φ : V ⥤q W)
    (hφ : ∀ ⦃X Y : Paths V⦄ {p q : X ⟶ Y}, R p q →
      (Quotient.functor S).map ((Paths.lift (φ ⋙q Paths.of W)).map p) =
        (Quotient.functor S).map ((Paths.lift (φ ⋙q Paths.of W)).map q)) :
    map φ hφ ⋙ toFreeGroupoidQuotient S =
      toFreeGroupoidQuotient R ⋙
        FreeGroupoid.map (Quotient.lift R (Paths.lift (φ ⋙q Paths.of W) ⋙ Quotient.functor S)
          (fun _ _ _ _ h ↦ hφ h)) := by
  let qMap := Quotient.lift R (Paths.lift (φ ⋙q Paths.of W) ⋙ Quotient.functor S)
    (fun _ _ _ _ h ↦ hφ h)
  let ψ : V ⥤q FreeGroupoid (Quotient S) :=
    φ ⋙q (Paths.of W ⋙q (Quotient.functor S ⋙ FreeGroupoid.of (Quotient S)).toPrefunctor)
  have hrel : ∀ ⦃X Y : Paths V⦄ {p q : X ⟶ Y},
      R p q → (Paths.lift ψ).map p = (Paths.lift ψ).map q := fun _ _ p q h ↦ by
    have hf : Paths.lift ψ =
        Paths.lift (φ ⋙q Paths.of W) ⋙ Quotient.functor S ⋙ FreeGroupoid.of (Quotient S) := by
      symm; apply Paths.lift_unique
      change (Paths.of V ⋙q (Paths.lift (φ ⋙q Paths.of W)).toPrefunctor) ⋙q
        (Quotient.functor S ⋙ FreeGroupoid.of (Quotient S)).toPrefunctor = ψ
      rw [Paths.lift_spec]; rfl
    rw [hf]; exact congrArg (FreeGroupoid.of (Quotient S)).map (hφ h)
  have hL : of R ⋙q (map φ hφ ⋙ toFreeGroupoidQuotient S).toPrefunctor = ψ := by
    change (of R ⋙q (map φ hφ).toPrefunctor) ⋙q (toFreeGroupoidQuotient S).toPrefunctor = ψ
    dsimp only [map]; rw [lift_spec]
    change φ ⋙q (of S ⋙q (toFreeGroupoidQuotient S).toPrefunctor) = ψ
    dsimp only [toFreeGroupoidQuotient]; rw [lift_spec]
  have hR : of R ⋙q (toFreeGroupoidQuotient R ⋙ FreeGroupoid.map qMap).toPrefunctor = ψ := by
    change (of R ⋙q (toFreeGroupoidQuotient R).toPrefunctor) ⋙q
      (FreeGroupoid.map qMap).toPrefunctor = ψ
    dsimp only [toFreeGroupoidQuotient]; rw [lift_spec]
    refine Prefunctor.ext (fun _ ↦ rfl) (fun X Y e ↦ ?_)
    change (FreeGroupoid.map qMap).map (FreeGroupoid.homMk ((Quotient.functor R).map
        ((Paths.of V).map e))) =
      FreeGroupoid.homMk ((Quotient.functor S).map ((Paths.of W).map (φ.map e)))
    rw [FreeGroupoid.map_map_homMk]
    exact congrArg (FreeGroupoid.of (Quotient S)).map
      (congrArg (Quotient.functor S).map (Category.id_comp _))
  rw [lift_unique ψ hrel _ hL, lift_unique ψ hrel _ hR]

end PresentedGroupoid

end Presentations

/-! ### Section 6: Ore Categories and the Ore Criterion -/

section OreCategories

variable {C : Type u} [Category.{v} C]

/-- A category is left-Ore if it is cancellative and every co-terminal pair admits a common
left-multiple. -/
class IsLeftOre (C : Type u) [Category.{v} C] : Prop extends IsCancellative C where
  exists_common_left_multiple : ∀ ⦃Y Z W : C⦄ (f : Y ⟶ Z) (g : W ⟶ Z),
    ∃ (X : C) (m : X ⟶ Z), IsCommonLeftMultiple f g m
/-- A category is right-Ore if it is cancellative and every co-initial pair admits a common
right-multiple. -/
class IsRightOre (C : Type u) [Category.{v} C] : Prop extends IsCancellative C where
  exists_common_right_multiple : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : X ⟶ Z),
    ∃ (W : C) (m : X ⟶ W), IsCommonRightMultiple f g m
/-- A category is Ore if it is both left- and right-Ore. -/
class IsOre (C : Type u) [Category.{v} C] : Prop extends IsLeftOre C, IsRightOre C

/-- In a left-Ore category, `⊤ : MorphismProperty C` admits a right calculus of fractions. -/
instance IsLeftOre.hasRightCalculusOfFractions_top [IsLeftOre C] :
    (⊤ : MorphismProperty C).HasRightCalculusOfFractions where
  exists_rightFraction X Y φ := by
    obtain ⟨X', m, ⟨u, hu⟩, ⟨v, hv⟩⟩ := IsLeftOre.exists_common_left_multiple φ.f φ.s
    exact ⟨MorphismProperty.RightFraction.mk u trivial v, hu.trans hv.symm⟩
  ext X Y Y' f₁ f₂ s _ h := ⟨X, 𝟙 X, trivial, by
    rw [Category.id_comp, Category.id_comp, IsRightCancellative.cancel_right s h]⟩

/-- In a right-Ore category, `⊤ : MorphismProperty C` admits a left calculus of fractions. -/
instance IsRightOre.hasLeftCalculusOfFractions_top [IsRightOre C] :
    (⊤ : MorphismProperty C).HasLeftCalculusOfFractions where
  exists_leftFraction X Y φ := by
    obtain ⟨Y', m, ⟨u, hu⟩, ⟨v, hv⟩⟩ := IsRightOre.exists_common_right_multiple φ.f φ.s
    exact ⟨MorphismProperty.LeftFraction.mk v u trivial, hu.trans hv.symm⟩
  ext X' X Y f₁ f₂ s _ h := ⟨Y, 𝟙 Y, trivial, by
    rw [Category.comp_id, Category.comp_id, IsLeftCancellative.cancel_left s h]⟩

private lemma isCancellative_of_faithful_freeGroupoid (hF : (FreeGroupoid.of C).Faithful) :
    IsCancellative C :=
  { cancel_left := fun X Y Z f g₁ g₂ eq ↦ hF.map_injective (by
      have hm := congrArg (FreeGroupoid.of C).map eq
      rw [Functor.map_comp, Functor.map_comp] at hm
      exact (cancel_epi ((FreeGroupoid.of C).map f)).mp hm)
    cancel_right := fun X Y Z f₁ f₂ g eq ↦ hF.map_injective (by
      have hm := congrArg (FreeGroupoid.of C).map eq
      rw [Functor.map_comp, Functor.map_comp] at hm
      exact (cancel_mono ((FreeGroupoid.of C).map g)).mp hm) }

/-- Ore criterion: `C` is left-Ore if and only if `FreeGroupoid.of C` is faithful and every
morphism in `FreeGroupoid C` has the form `inv (homMk s) ≫ homMk t`. -/
theorem isLeftOre_iff_freeGroupoid :
    IsLeftOre C ↔
      (FreeGroupoid.of C).Faithful ∧
        ∀ ⦃X Y : C⦄ (f : FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y),
          ∃ (W : C) (s : W ⟶ X) (t : W ⟶ Y),
            f = inv (FreeGroupoid.homMk s) ≫ FreeGroupoid.homMk t := by
  constructor
  · intro _
    have : (⊤ : MorphismProperty C).HasRightCalculusOfFractions := inferInstance
    refine ⟨⟨fun {X Y} {f₁ f₂} h ↦ ?_⟩, fun X Y f ↦ ?_⟩
    · obtain ⟨Z, s, _, hs⟩ :=
        (MorphismProperty.map_eq_iff_precomp (FreeGroupoid.of C) ⊤ f₁ f₂).mp h
      exact IsLeftCancellative.cancel_left s hs
    · obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction (FreeGroupoid.of C) ⊤ f
      exact ⟨φ.X', φ.s, φ.f, hφ⟩
  · rintro ⟨hF, hfrac⟩
    have := isCancellative_of_faithful_freeGroupoid hF
    refine ⟨fun Y Z W f g ↦ ?_⟩
    obtain ⟨X, u, v, huv⟩ := hfrac (FreeGroupoid.homMk f ≫ inv (FreeGroupoid.homMk g))
    have hufvg : u ≫ f = v ≫ g := hF.map_injective (by
      simp only [Functor.map_comp]
      simpa [Category.assoc] using
        congrArg (fun k ↦ FreeGroupoid.homMk u ≫ k ≫ FreeGroupoid.homMk g) huv)
    exact ⟨X, u ≫ f, ⟨u, rfl⟩, ⟨v, hufvg.symm⟩⟩

/-- Dual Ore criterion: `C` is right-Ore if and only if `FreeGroupoid.of C` is faithful and every
morphism in `FreeGroupoid C` has the form `homMk t ≫ inv (homMk s)`. -/
theorem isRightOre_iff_freeGroupoid :
    IsRightOre C ↔
      (FreeGroupoid.of C).Faithful ∧
        ∀ ⦃X Y : C⦄ (f : FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y),
          ∃ (W : C) (t : X ⟶ W) (s : Y ⟶ W),
            f = FreeGroupoid.homMk t ≫ inv (FreeGroupoid.homMk s) := by
  constructor
  · intro _
    have : (⊤ : MorphismProperty C).HasLeftCalculusOfFractions := inferInstance
    refine ⟨⟨fun {X Y} {f₁ f₂} h ↦ ?_⟩, fun X Y f ↦ ?_⟩
    · obtain ⟨Z, s, _, hs⟩ :=
        (MorphismProperty.map_eq_iff_postcomp (FreeGroupoid.of C) ⊤ f₁ f₂).mp h
      exact IsRightCancellative.cancel_right s hs
    · obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction (FreeGroupoid.of C) ⊤ f
      exact ⟨φ.Y', φ.f, φ.s, hφ⟩
  · rintro ⟨hF, hfrac⟩
    have := isCancellative_of_faithful_freeGroupoid hF
    refine ⟨fun X Y Z f g ↦ ?_⟩
    obtain ⟨W, u, v, huv⟩ := hfrac (inv (FreeGroupoid.homMk f) ≫ FreeGroupoid.homMk g)
    have hfugv : f ≫ u = g ≫ v := hF.map_injective (by
      simp only [Functor.map_comp]
      simpa [Category.assoc] using
        (congrArg (fun k ↦ FreeGroupoid.homMk f ≫ k ≫ FreeGroupoid.homMk v) huv).symm)
    exact ⟨W, f ≫ u, ⟨u, rfl⟩, ⟨v, hfugv.symm⟩⟩

end OreCategories

/-! ### Section 7: Nontrivial Witnesses -/

section Witnesses

private def mulNatToNat {X Y : SingleObj (Multiplicative ℕ)} (f : X ⟶ Y) : ℕ :=
  Multiplicative.toAdd f

private lemma isIso_singleObj_mulNat_iff {X Y : SingleObj (Multiplicative ℕ)} (f : X ⟶ Y) :
    IsIso f ↔ mulNatToNat f = 0 := by
  refine ⟨fun hf ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨g, hfg, _⟩ := hf.out
    have : mulNatToNat g + mulNatToNat f = 0 := congrArg mulNatToNat hfg; lia
  · have hYX : Y = X := Subsingleton.elim Y X; subst hYX
    rw [show f = 𝟙 Y from Multiplicative.toAdd.injective h0]; infer_instance

/-- Positive witness: `SingleObj (Multiplicative ℕ)` has nontrivial morphism monoid, is
cancellative, has no nontrivial isomorphisms, admits unique conditional right-lcms, is Noetherian,
and is an Ore category. -/
theorem witness_singleObj_multiplicative_nat :
    Nontrivial (SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) ∧
      IsCancellative (SingleObj (Multiplicative ℕ)) ∧
      HasNoNontrivialIso (SingleObj (Multiplicative ℕ)) ∧
      HasUniqueCondRightLcms (SingleObj (Multiplicative ℕ)) ∧
      IsNoetherian (SingleObj (Multiplicative ℕ)) ∧ IsOre (SingleObj (Multiplicative ℕ)) := by
  have hnt : Nontrivial (SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      fun h ↦ Nat.zero_ne_one (congrArg mulNatToNat h)⟩⟩
  have hC : IsCancellative (SingleObj (Multiplicative ℕ)) :=
    { cancel_left := fun _ _ _ _ _ _ h ↦ Multiplicative.toAdd.injective
        (Nat.add_right_cancel (congrArg mulNatToNat h))
      cancel_right := fun _ _ _ _ _ _ h ↦ Multiplicative.toAdd.injective
        (Nat.add_left_cancel (congrArg mulNatToNat h)) }
  have hN : HasNoNontrivialIso (SingleObj (Multiplicative ℕ)) := ⟨fun X Y e he ↦ by
    have h0 := (isIso_singleObj_mulNat_iff e).mp he
    have hYX : Y = X := Subsingleton.elim Y X; subst hYX
    rw [show e = 𝟙 Y from Multiplicative.toAdd.injective h0]⟩
  have hRL : HasRightLcms (SingleObj (Multiplicative ℕ)) := ⟨fun X _ _ f g ↦ by
    let a := mulNatToNat f; let b := mulNatToNat g
    refine ⟨X, Multiplicative.ofAdd (max a b),
      ⟨⟨Multiplicative.ofAdd (max a b - a),
          Multiplicative.toAdd.injective (show (max a b - a) + a = max a b by lia)⟩,
        ⟨Multiplicative.ofAdd (max a b - b),
          Multiplicative.toAdd.injective (show (max a b - b) + b = max a b by lia)⟩⟩,
      fun _ m' ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ?_⟩
    have : mulNatToNat u + a = mulNatToNat m' := congrArg mulNatToNat hu
    have : mulNatToNat v + b = mulNatToNat m' := congrArg mulNatToNat hv
    exact ⟨Multiplicative.ofAdd (mulNatToNat m' - max a b),
      Multiplicative.toAdd.injective (show (mulNatToNat m' - max a b) + max a b =
        mulNatToNat m' by lia)⟩⟩
  have hUR : HasUniqueCondRightLcms (SingleObj (Multiplicative ℕ)) :=
    hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mpr ⟨inferInstance, hN⟩
  have hNoeth : IsNoetherian (SingleObj (Multiplicative ℕ)) :=
    ⟨Subrelation.wf (r := InvImage (· < ·) fun x : Quiver.Total (SingleObj (Multiplicative ℕ)) ↦
        mulNatToNat x.hom)
      (fun {x y} ⟨u, v, huv, hni⟩ ↦ by
        have hsum : (mulNatToNat v + mulNatToNat x.hom) + mulNatToNat u = mulNatToNat y.hom :=
          congrArg mulNatToNat huv
        have hpos : mulNatToNat u ≠ 0 ∨ mulNatToNat v ≠ 0 :=
          hni.imp (fun hu h0 ↦ hu ((isIso_singleObj_mulNat_iff u).mpr h0))
            (fun hv h0 ↦ hv ((isIso_singleObj_mulNat_iff v).mpr h0))
        change mulNatToNat x.hom < mulNatToNat y.hom; lia)
      (InvImage.wf _ wellFounded_lt)⟩
  have hOre : IsOre (SingleObj (Multiplicative ℕ)) :=
    { toIsCancellative := hC
      exists_common_left_multiple := fun _ Z _ f g ↦
        ⟨Z, Multiplicative.ofAdd (mulNatToNat f + mulNatToNat g),
          ⟨g, Multiplicative.toAdd.injective rfl⟩,
          ⟨f, Multiplicative.toAdd.injective (Nat.add_comm _ _)⟩⟩
      exists_common_right_multiple := fun X _ _ f g ↦
        ⟨X, Multiplicative.ofAdd (mulNatToNat f + mulNatToNat g),
          ⟨g, Multiplicative.toAdd.injective (Nat.add_comm _ _)⟩,
          ⟨f, Multiplicative.toAdd.injective rfl⟩⟩ }
  exact ⟨hnt, hC, hN, hUR, hNoeth, hOre⟩

/-- Negative witness: `Codiscrete Bool` is nontrivial and cancellative yet fails
`HasNoNontrivialIso` and `HasUniqueCondRightLcms`. -/
theorem witness_codiscrete_bool_not_hasNoNontrivialIso :
    Nontrivial (Codiscrete Bool) ∧ ¬ HasNoNontrivialIso (Codiscrete Bool) ∧
      ¬ HasUniqueCondRightLcms (Codiscrete Bool) := by
  have hC : IsCancellative (Codiscrete Bool) :=
    { cancel_left := fun _ _ _ _ _ _ _ ↦ rfl, cancel_right := fun _ _ _ _ _ _ _ ↦ rfl }
  have hnotN : ¬ HasNoNontrivialIso (Codiscrete Bool) := fun _ ↦ by
    cases HasNoNontrivialIso.obj_eq_of_isIso
      (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)).hom
  exact ⟨⟨⟨Codiscrete.mk false, Codiscrete.mk true, fun h ↦ by cases h⟩⟩, hnotN, fun hU ↦
    hnotN (hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mp hU).2⟩

/-- Negative witness: `SingleObj (ZMod 4)` has nontrivial morphism monoid `ZMod 4`, is neither
left- nor right-cancellative, and fails `IsLeftOre`. -/
theorem witness_singleObj_zmod4_not_cancellative :
    Nontrivial (SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4)) ∧
      ¬ IsLeftCancellative (SingleObj (ZMod 4)) ∧ ¬ IsRightCancellative (SingleObj (ZMod 4)) ∧
      ¬ IsLeftOre (SingleObj (ZMod 4)) := by
  let z0 : SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) := (0 : ZMod 4)
  let z1 : SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) := (1 : ZMod 4)
  let z2 : SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) := (2 : ZMod 4)
  have h02 : z0 ≠ z2 := fun h ↦ absurd (show (0 : Fin 4) = 2 from h) (by decide)
  have hnotL : ¬ IsLeftCancellative (SingleObj (ZMod 4)) := fun _ ↦
    h02 (IsLeftCancellative.cancel_left z2 (show (0 : ZMod 4) * 2 = 2 * 2 by decide))
  have hnotR : ¬ IsRightCancellative (SingleObj (ZMod 4)) := fun _ ↦
    h02 (IsRightCancellative.cancel_right z2 (show (2 : ZMod 4) * 0 = 2 * 2 by decide))
  exact ⟨⟨⟨z0, z1, fun h ↦ absurd (show (0 : Fin 4) = 1 from h) (by decide)⟩⟩,
    hnotL, hnotR, fun _ ↦ hnotL inferInstance⟩

end Witnesses

end CategoryTheory.Garside
