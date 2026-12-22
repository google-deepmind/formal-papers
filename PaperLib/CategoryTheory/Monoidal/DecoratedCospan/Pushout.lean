module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Concrete Pushouts and Standard Finite Objects in `FintypeCat.{u}`

This module constructs explicit universe-polymorphic quotient pushouts `X +_Y Z` in
`FintypeCat.{u}`, establishes their universal colimit property, proves canonical equivalences and
isomorphisms for symmetry, identity legs, equal surjective legs, and empty apexes, characterizes
monic-span pushout equivalence classes and leg injectivity, proves the inclusion–exclusion
cardinality formula `Nat.card (pushoutObj f g) = Nat.card X + Nat.card Z - Nat.card Y`, and
provides universe-lifted standard finite objects `finObj.{u} n`.

## Main declarations

* `PaperLib.FintypeCat.PushoutType`, `PaperLib.FintypeCat.pushoutObj`,
  `PaperLib.FintypeCat.pushoutInl`, `PaperLib.FintypeCat.pushoutInr`,
  `PaperLib.FintypeCat.pushout_sound`, `PaperLib.FintypeCat.pushout_condition`,
  `PaperLib.FintypeCat.pushoutDesc`, `PaperLib.FintypeCat.pushoutInl_desc`,
  `PaperLib.FintypeCat.pushoutInr_desc`, `PaperLib.FintypeCat.pushout_jointly_surjective`,
  `PaperLib.FintypeCat.pushout_hom_ext`, `PaperLib.FintypeCat.isPushout_pushoutObj`: concrete
  pushouts in `FintypeCat.{u}` and their universal property.
* `PaperLib.FintypeCat.pushoutSymmEquiv`, `PaperLib.FintypeCat.pushoutLeftIdEquiv`,
  `PaperLib.FintypeCat.pushoutLeftIdIso`, `PaperLib.FintypeCat.pushoutRightIdEquiv`,
  `PaperLib.FintypeCat.pushoutRightIdIso`, `PaperLib.FintypeCat.pushoutSurjectiveSelfEquiv`,
  `PaperLib.FintypeCat.pushoutSurjectiveSelfIso`, `PaperLib.FintypeCat.pushoutEmptyEquiv`,
  `PaperLib.FintypeCat.pushoutEmptyIso`: structural pushout equivalences and categorical
  isomorphisms.
* `PaperLib.FintypeCat.PushoutMonicRel`, `PaperLib.FintypeCat.equivalence_pushoutMonicRel`,
  `PaperLib.FintypeCat.pushout_quot_mk_eq_iff_of_injective`,
  `PaperLib.FintypeCat.pushoutMonicEquiv`, `PaperLib.FintypeCat.pushoutInl_injective_of_injective`,
  `PaperLib.FintypeCat.pushoutInr_injective_of_injective`,
  `PaperLib.FintypeCat.natCard_le_of_injective`,
  `PaperLib.FintypeCat.natCard_pushoutObj_of_injective`: monic-span characterization, leg
  injectivity, and cardinality formula.
* `PaperLib.FintypeCat.finObj`, `PaperLib.FintypeCat.finObjEquiv`,
  `PaperLib.FintypeCat.instIsEmptyFinObjZero`, `PaperLib.FintypeCat.instUniqueFinObjOne`,
  `PaperLib.FintypeCat.initialHom`, `PaperLib.FintypeCat.terminalHom`,
  `PaperLib.FintypeCat.from_finObj_zero_ext`, `PaperLib.FintypeCat.to_finObj_one_ext`,
  `PaperLib.FintypeCat.isoFinObj`: universe-lifted standard finite objects and canonical
  initial/terminal morphisms in `FintypeCat.{u}`.

## References

* Benjamin Merlin Bumpus, Sophie Libkind, Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka,
  *Additive Invariants of Open Petri Nets*, arXiv:2303.01643 (2023) (source licensed under CC BY
  4.0).
-/

public section

open CategoryTheory Category Limits FintypeCat

namespace PaperLib.FintypeCat

universe u

/-! ### Part 1: Concrete pushouts in `FintypeCat.{u}` -/

section ConcretePushout

variable {Y X Z W : FintypeCat.{u}}

/-- Underlying quotient type of the concrete pushout of `f : Y ⟶ X` and `g : Y ⟶ Z` in
`FintypeCat.{u}`, identifying `Sum.inl (f y)` with `Sum.inr (g y)` for each `y : Y`. -/
@[expose]
def PushoutType (f : Y ⟶ X) (g : Y ⟶ Z) : Type u :=
  Quot (fun a b : X ⊕ Z ↦ ∃ y : Y, a = Sum.inl (f y) ∧ b = Sum.inr (g y))

/-- Unfolding equation for `PaperLib.FintypeCat.PushoutType`. -/
theorem pushoutType_def (f : Y ⟶ X) (g : Y ⟶ Z) :
    PushoutType f g =
      Quot (fun a b : X ⊕ Z ↦ ∃ y : Y, a = Sum.inl (f y) ∧ b = Sum.inr (g y)) := rfl

/-- `PushoutType f g` is finite as a quotient of the finite sum `X ⊕ Z`. -/
instance instFinitePushoutType (f : Y ⟶ X) (g : Y ⟶ Z) : Finite (PushoutType f g) :=
  Quot.finite _

/-- Concrete pushout object `X +_Y Z` in `FintypeCat.{u}`. -/
@[expose]
def pushoutObj (f : Y ⟶ X) (g : Y ⟶ Z) : FintypeCat.{u} :=
  FintypeCat.of (PushoutType f g)

/-- Unfolding equation for `PaperLib.FintypeCat.pushoutObj`. -/
theorem pushoutObj_def (f : Y ⟶ X) (g : Y ⟶ Z) :
    pushoutObj f g = FintypeCat.of (PushoutType f g) := rfl

@[grind =]
theorem coe_pushoutObj (f : Y ⟶ X) (g : Y ⟶ Z) :
    (pushoutObj f g : Type u) = PushoutType f g := rfl

/-- Left canonical injection `X ⟶ pushoutObj f g` into the concrete pushout in
`FintypeCat.{u}`. -/
def pushoutInl (f : Y ⟶ X) (g : Y ⟶ Z) : X ⟶ pushoutObj f g :=
  homMk (fun x ↦ Quot.mk _ (Sum.inl x))

/-- Unfolding equation for `PaperLib.FintypeCat.pushoutInl`. -/
theorem pushoutInl_def (f : Y ⟶ X) (g : Y ⟶ Z) :
    pushoutInl f g = homMk (fun x ↦ Quot.mk _ (Sum.inl x)) := (rfl)

/-- Right canonical injection `Z ⟶ pushoutObj f g` into the concrete pushout in
`FintypeCat.{u}`. -/
def pushoutInr (f : Y ⟶ X) (g : Y ⟶ Z) : Z ⟶ pushoutObj f g :=
  homMk (fun z ↦ Quot.mk _ (Sum.inr z))

/-- Unfolding equation for `PaperLib.FintypeCat.pushoutInr`. -/
theorem pushoutInr_def (f : Y ⟶ X) (g : Y ⟶ Z) :
    pushoutInr f g = homMk (fun z ↦ Quot.mk _ (Sum.inr z)) := (rfl)

@[simp, grind =] theorem pushoutInl_apply (f : Y ⟶ X) (g : Y ⟶ Z) (x : X) :
    pushoutInl f g x = Quot.mk _ (Sum.inl x) := (rfl)

@[simp, grind =] theorem pushoutInr_apply (f : Y ⟶ X) (g : Y ⟶ Z) (z : Z) :
    pushoutInr f g z = Quot.mk _ (Sum.inr z) := (rfl)

/-- Quotient relation identification `Quot.mk _ (Sum.inl (f y)) = Quot.mk _ (Sum.inr (g y))`
in `PushoutType f g`. -/
theorem pushout_sound (f : Y ⟶ X) (g : Y ⟶ Z) (y : Y) :
    (Quot.mk _ (Sum.inl (f y)) : PushoutType f g) = Quot.mk _ (Sum.inr (g y)) :=
  Quot.sound ⟨y, rfl, rfl⟩

/-- Pointwise pushout gluing equality `pushoutInl f g (f y) = pushoutInr f g (g y)`. -/
theorem pushoutInl_apply_eq_pushoutInr_apply (f : Y ⟶ X) (g : Y ⟶ Z) (y : Y) :
    pushoutInl f g (f y) = pushoutInr f g (g y) := pushout_sound f g y

/-- Commutation of the concrete pushout square `f ≫ pushoutInl f g = g ≫ pushoutInr f g`. -/
@[reassoc] theorem pushout_condition (f : Y ⟶ X) (g : Y ⟶ Z) :
    f ≫ pushoutInl f g = g ≫ pushoutInr f g := hom_ext _ _ fun y ↦ pushout_sound f g y

/-- Universal cocone descent morphism out of `pushoutObj f g` in `FintypeCat.{u}`. -/
def pushoutDesc {f : Y ⟶ X} {g : Y ⟶ Z} (h : X ⟶ W) (k : Z ⟶ W) (w : f ≫ h = g ≫ k) :
    pushoutObj f g ⟶ W :=
  homMk <| Quot.lift (Sum.elim h k) <| by rintro _ _ ⟨y, rfl, rfl⟩; exact congr($w y)

/-- Unfolding equation for `PaperLib.FintypeCat.pushoutDesc`. -/
theorem pushoutDesc_def {f : Y ⟶ X} {g : Y ⟶ Z} (h : X ⟶ W) (k : Z ⟶ W)
    (w : f ≫ h = g ≫ k) :
    pushoutDesc h k w =
      homMk (Quot.lift (Sum.elim h k) fun _ _ ⟨y, hy₁, hy₂⟩ ↦ by
        subst hy₁ hy₂; exact congr($w y)) := (rfl)

@[simp, grind =] theorem pushoutDesc_mk_inl {f : Y ⟶ X} {g : Y ⟶ Z} (h : X ⟶ W) (k : Z ⟶ W)
    (w : f ≫ h = g ≫ k) (x : X) : pushoutDesc h k w (Quot.mk _ (Sum.inl x)) = h x := (rfl)

@[simp, grind =] theorem pushoutDesc_mk_inr {f : Y ⟶ X} {g : Y ⟶ Z} (h : X ⟶ W) (k : Z ⟶ W)
    (w : f ≫ h = g ≫ k) (z : Z) : pushoutDesc h k w (Quot.mk _ (Sum.inr z)) = k z := (rfl)

/-- Precomposing `pushoutDesc h k w` with `pushoutInl f g` recovers `h`. -/
@[reassoc (attr := simp), grind =]
theorem pushoutInl_desc {f : Y ⟶ X} {g : Y ⟶ Z} (h : X ⟶ W) (k : Z ⟶ W) (w : f ≫ h = g ≫ k) :
    pushoutInl f g ≫ pushoutDesc h k w = h :=
  hom_ext _ _ fun _ ↦ rfl

/-- Precomposing `pushoutDesc h k w` with `pushoutInr f g` recovers `k`. -/
@[reassoc (attr := simp), grind =]
theorem pushoutInr_desc {f : Y ⟶ X} {g : Y ⟶ Z} (h : X ⟶ W) (k : Z ⟶ W) (w : f ≫ h = g ≫ k) :
    pushoutInr f g ≫ pushoutDesc h k w = k :=
  hom_ext _ _ fun _ ↦ rfl

/-- Joint surjectivity of the pushout injections `pushoutInl f g` and `pushoutInr f g`. -/
theorem pushout_jointly_surjective (f : Y ⟶ X) (g : Y ⟶ Z) (q : PushoutType f g) :
    (∃ x : X, pushoutInl f g x = q) ∨ (∃ z : Z, pushoutInr f g z = q) := by
  induction q using Quot.ind with
  | _ s => rcases s with x | z; exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨z, rfl⟩]

/-- Morphisms out of `pushoutObj f g` are uniquely determined by their restrictions along
`pushoutInl f g` and `pushoutInr f g`. -/
theorem pushout_hom_ext {f : Y ⟶ X} {g : Y ⟶ Z} {u v : pushoutObj f g ⟶ W}
    (hl : pushoutInl f g ≫ u = pushoutInl f g ≫ v)
    (hr : pushoutInr f g ≫ u = pushoutInr f g ≫ v) : u = v :=
  hom_ext _ _ fun q ↦ by
    induction q using Quot.ind with
    | _ s => rcases s with x | z; exacts [congr($hl x), congr($hr z)]

/-- The concrete pushout square `(f, g, pushoutInl f g, pushoutInr f g)` is a colimit pushout
square in `FintypeCat.{u}`. -/
theorem isPushout_pushoutObj (f : Y ⟶ X) (g : Y ⟶ Z) :
    IsPushout f g (pushoutInl f g) (pushoutInr f g) :=
  IsPushout.of_isColimit <|
    PushoutCocone.IsColimit.mk (pushout_condition f g)
      (fun s ↦ pushoutDesc s.inl s.inr s.condition)
      (fun s ↦ pushoutInl_desc s.inl s.inr s.condition)
      (fun s ↦ pushoutInr_desc s.inl s.inr s.condition)
      (fun s _ hl hr ↦ pushout_hom_ext (by simp [hl]) (by simp [hr]))

/-- Symmetry equivalence `PushoutType f g ≃ PushoutType g f` swapping the two legs of a span. -/
def pushoutSymmEquiv (f : Y ⟶ X) (g : Y ⟶ Z) : PushoutType f g ≃ PushoutType g f where
  toFun := Quot.lift (Sum.elim (pushoutInr g f) (pushoutInl g f)) <| by
    rintro _ _ ⟨y, rfl, rfl⟩; exact (pushout_sound g f y).symm
  invFun := Quot.lift (Sum.elim (pushoutInr f g) (pushoutInl f g)) <| by
    rintro _ _ ⟨y, rfl, rfl⟩; exact (pushout_sound f g y).symm
  left_inv q := by induction q using Quot.ind with | _ s => rcases s with x | z <;> rfl
  right_inv q := by induction q using Quot.ind with | _ s => rcases s with z | x <;> rfl

@[simp, grind =] theorem pushoutSymmEquiv_mk_inl (f : Y ⟶ X) (g : Y ⟶ Z) (x : X) :
    pushoutSymmEquiv f g (Quot.mk _ (Sum.inl x)) = Quot.mk _ (Sum.inr x) := (rfl)

@[simp, grind =] theorem pushoutSymmEquiv_mk_inr (f : Y ⟶ X) (g : Y ⟶ Z) (z : Z) :
    pushoutSymmEquiv f g (Quot.mk _ (Sum.inr z)) = Quot.mk _ (Sum.inl z) := (rfl)

@[simp, grind =] theorem pushoutSymmEquiv_symm (f : Y ⟶ X) (g : Y ⟶ Z) :
    (pushoutSymmEquiv f g).symm = pushoutSymmEquiv g f := (rfl)

/-- Canonical equivalence `PushoutType (𝟙 Y) g ≃ Z` for a pushout along an identity left
leg. -/
def pushoutLeftIdEquiv (g : Y ⟶ Z) : PushoutType (𝟙 Y) g ≃ Z where
  toFun := Quot.lift (Sum.elim g id) <| by rintro _ _ ⟨y, rfl, rfl⟩; rfl
  invFun z := Quot.mk _ (Sum.inr z)
  left_inv q := by
    induction q using Quot.ind with
    | _ s => rcases s with y | z; exacts [(pushout_sound (𝟙 Y) g y).symm, rfl]
  right_inv _ := rfl

@[simp, grind =] theorem pushoutLeftIdEquiv_mk_inl (g : Y ⟶ Z) (y : Y) :
    pushoutLeftIdEquiv g (dsimp% Quot.mk _ (Sum.inl y)) = g y := (rfl)

@[simp, grind =] theorem pushoutLeftIdEquiv_mk_inr (g : Y ⟶ Z) (z : Z) :
    pushoutLeftIdEquiv g (dsimp% Quot.mk _ (Sum.inr z)) = z := (rfl)

@[simp, grind =] theorem pushoutLeftIdEquiv_symm_apply (g : Y ⟶ Z) (z : Z) :
    (pushoutLeftIdEquiv g).symm z = Quot.mk _ (Sum.inr z) := (rfl)

/-- Canonical isomorphism `pushoutObj (𝟙 Y) g ≅ Z` in `FintypeCat.{u}`. -/
def pushoutLeftIdIso (g : Y ⟶ Z) : pushoutObj (𝟙 Y) g ≅ Z := equivEquivIso (pushoutLeftIdEquiv g)

@[simp, grind =] theorem pushoutLeftIdIso_hom (g : Y ⟶ Z) :
    (pushoutLeftIdIso g).hom = homMk (pushoutLeftIdEquiv g) := (rfl)

@[simp, grind =] theorem pushoutLeftIdIso_inv (g : Y ⟶ Z) :
    (pushoutLeftIdIso g).inv = homMk (pushoutLeftIdEquiv g).symm := (rfl)

/-- Canonical equivalence `PushoutType f (𝟙 Y) ≃ X` for a pushout along an identity right
leg. -/
def pushoutRightIdEquiv (f : Y ⟶ X) : PushoutType f (𝟙 Y) ≃ X where
  toFun := Quot.lift (Sum.elim id f) <| by rintro _ _ ⟨y, rfl, rfl⟩; rfl
  invFun x := Quot.mk _ (Sum.inl x)
  left_inv q := by
    induction q using Quot.ind with
    | _ s => rcases s with x | y; exacts [rfl, pushout_sound f (𝟙 Y) y]
  right_inv _ := rfl

@[simp, grind =] theorem pushoutRightIdEquiv_mk_inl (f : Y ⟶ X) (x : X) :
    pushoutRightIdEquiv f (dsimp% Quot.mk _ (Sum.inl x)) = x := (rfl)

@[simp, grind =] theorem pushoutRightIdEquiv_mk_inr (f : Y ⟶ X) (y : Y) :
    pushoutRightIdEquiv f (dsimp% Quot.mk _ (Sum.inr y)) = f y := (rfl)

@[simp, grind =] theorem pushoutRightIdEquiv_symm_apply (f : Y ⟶ X) (x : X) :
    (pushoutRightIdEquiv f).symm x = Quot.mk _ (Sum.inl x) := (rfl)

/-- Canonical isomorphism `pushoutObj f (𝟙 Y) ≅ X` in `FintypeCat.{u}`. -/
def pushoutRightIdIso (f : Y ⟶ X) : pushoutObj f (𝟙 Y) ≅ X :=
  equivEquivIso (pushoutRightIdEquiv f)

@[simp, grind =] theorem pushoutRightIdIso_hom (f : Y ⟶ X) :
    (pushoutRightIdIso f).hom = homMk (pushoutRightIdEquiv f) := (rfl)

@[simp, grind =] theorem pushoutRightIdIso_inv (f : Y ⟶ X) :
    (pushoutRightIdIso f).inv = homMk (pushoutRightIdEquiv f).symm := (rfl)

/-- Canonical equivalence `PushoutType h h ≃ X` for the pushout of a surjective morphism
`h : Y ⟶ X` along itself. -/
def pushoutSurjectiveSelfEquiv (h : Y ⟶ X) (hh : Function.Surjective h) :
    PushoutType h h ≃ X where
  toFun := Quot.lift (Sum.elim id id) <| by rintro _ _ ⟨y, rfl, rfl⟩; rfl
  invFun x := Quot.mk _ (Sum.inl x)
  left_inv q := by
    induction q using Quot.ind with
    | _ s =>
      rcases s with x | x
      · rfl
      · obtain ⟨y, rfl⟩ := hh x; exact pushout_sound h h y
  right_inv _ := rfl

@[simp, grind =] theorem pushoutSurjectiveSelfEquiv_mk_inl (h : Y ⟶ X)
    (hh : Function.Surjective h) (x : X) :
    pushoutSurjectiveSelfEquiv h hh (Quot.mk _ (Sum.inl x)) = x := (rfl)

@[simp, grind =] theorem pushoutSurjectiveSelfEquiv_mk_inr (h : Y ⟶ X)
    (hh : Function.Surjective h) (x : X) :
    pushoutSurjectiveSelfEquiv h hh (Quot.mk _ (Sum.inr x)) = x := (rfl)

@[simp, grind =] theorem pushoutSurjectiveSelfEquiv_symm_apply (h : Y ⟶ X)
    (hh : Function.Surjective h) (x : X) :
    (pushoutSurjectiveSelfEquiv h hh).symm x = Quot.mk _ (Sum.inl x) := (rfl)

/-- Canonical isomorphism `pushoutObj h h ≅ X` in `FintypeCat.{u}` when `h` is surjective. -/
def pushoutSurjectiveSelfIso (h : Y ⟶ X) (hh : Function.Surjective h) : pushoutObj h h ≅ X :=
  equivEquivIso (pushoutSurjectiveSelfEquiv h hh)

@[simp, grind =] theorem pushoutSurjectiveSelfIso_hom (h : Y ⟶ X) (hh : Function.Surjective h) :
    (pushoutSurjectiveSelfIso h hh).hom = homMk (pushoutSurjectiveSelfEquiv h hh) := (rfl)

@[simp, grind =] theorem pushoutSurjectiveSelfIso_inv (h : Y ⟶ X) (hh : Function.Surjective h) :
    (pushoutSurjectiveSelfIso h hh).inv = homMk (pushoutSurjectiveSelfEquiv h hh).symm := (rfl)

/-- Canonical equivalence `PushoutType f g ≃ X ⊕ Z` when the span apex `Y` is empty. -/
def pushoutEmptyEquiv (f : Y ⟶ X) (g : Y ⟶ Z) [IsEmpty Y] : PushoutType f g ≃ X ⊕ Z where
  toFun := Quot.lift id <| by rintro _ _ ⟨y, -⟩; exact IsEmpty.elim ‹IsEmpty Y› y
  invFun s := Quot.mk _ s
  left_inv q := by induction q using Quot.ind with | _ _ => rfl
  right_inv _ := rfl

@[simp, grind =] theorem pushoutEmptyEquiv_mk (f : Y ⟶ X) (g : Y ⟶ Z) [IsEmpty Y] (s : X ⊕ Z) :
    pushoutEmptyEquiv f g (Quot.mk _ s) = s := (rfl)

@[simp, grind =] theorem pushoutEmptyEquiv_symm_apply (f : Y ⟶ X) (g : Y ⟶ Z) [IsEmpty Y]
    (s : X ⊕ Z) : (pushoutEmptyEquiv f g).symm s = Quot.mk _ s := (rfl)

/-- Canonical isomorphism `pushoutObj f g ≅ FintypeCat.of (X ⊕ Z)` when `Y` is empty. -/
def pushoutEmptyIso (f : Y ⟶ X) (g : Y ⟶ Z) [IsEmpty Y] :
    pushoutObj f g ≅ FintypeCat.of (X ⊕ Z) :=
  equivEquivIso (pushoutEmptyEquiv f g)

@[simp, grind =] theorem pushoutEmptyIso_hom (f : Y ⟶ X) (g : Y ⟶ Z) [IsEmpty Y] :
    (pushoutEmptyIso f g).hom = homMk (pushoutEmptyEquiv f g) := (rfl)

@[simp, grind =] theorem pushoutEmptyIso_inv (f : Y ⟶ X) (g : Y ⟶ Z) [IsEmpty Y] :
    (pushoutEmptyIso f g).inv = homMk (pushoutEmptyEquiv f g).symm := (rfl)

/-- Explicit relation on `X ⊕ Z` characterizing pushout equivalence classes when both legs of the
span `X ← Y → Z` are injective. -/
def PushoutMonicRel (f : Y ⟶ X) (g : Y ⟶ Z) : X ⊕ Z → X ⊕ Z → Prop
  | Sum.inl x₁, Sum.inl x₂ => x₁ = x₂
  | Sum.inr z₁, Sum.inr z₂ => z₁ = z₂
  | Sum.inl x, Sum.inr z => ∃ y : Y, f y = x ∧ g y = z
  | Sum.inr z, Sum.inl x => ∃ y : Y, f y = x ∧ g y = z

/-- Unfolding characterization of `PaperLib.FintypeCat.PushoutMonicRel`. -/
theorem PushoutMonicRel_def (f : Y ⟶ X) (g : Y ⟶ Z) (a b : X ⊕ Z) :
    PushoutMonicRel f g a b ↔
      match a, b with
      | Sum.inl x₁, Sum.inl x₂ => x₁ = x₂
      | Sum.inr z₁, Sum.inr z₂ => z₁ = z₂
      | Sum.inl x, Sum.inr z => ∃ y : Y, f y = x ∧ g y = z
      | Sum.inr z, Sum.inl x => ∃ y : Y, f y = x ∧ g y = z := by
  rcases a with x₁ | z₁ <;> rcases b with x₂ | z₂ <;> rfl

@[simp, grind =] theorem pushoutMonicRel_inl_inl (f : Y ⟶ X) (g : Y ⟶ Z) (x₁ x₂ : X) :
    PushoutMonicRel f g (Sum.inl x₁) (Sum.inl x₂) ↔ x₁ = x₂ := Iff.rfl

@[simp, grind =] theorem pushoutMonicRel_inr_inr (f : Y ⟶ X) (g : Y ⟶ Z) (z₁ z₂ : Z) :
    PushoutMonicRel f g (Sum.inr z₁) (Sum.inr z₂) ↔ z₁ = z₂ := Iff.rfl

@[simp, grind =] theorem pushoutMonicRel_inl_inr (f : Y ⟶ X) (g : Y ⟶ Z) (x : X) (z : Z) :
    PushoutMonicRel f g (Sum.inl x) (Sum.inr z) ↔ ∃ y : Y, f y = x ∧ g y = z := Iff.rfl

@[simp, grind =] theorem pushoutMonicRel_inr_inl (f : Y ⟶ X) (g : Y ⟶ Z) (z : Z) (x : X) :
    PushoutMonicRel f g (Sum.inr z) (Sum.inl x) ↔ ∃ y : Y, f y = x ∧ g y = z := Iff.rfl

/-- When both `f` and `g` are injective, `PushoutMonicRel f g` is an equivalence relation on
`X ⊕ Z`. -/
theorem equivalence_pushoutMonicRel {f : Y ⟶ X} {g : Y ⟶ Z}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Equivalence (PushoutMonicRel f g) where
  refl s := by rcases s with x | z <;> rfl
  symm {a b} h := by
    rcases a with x₁ | z₁ <;> rcases b with x₂ | z₂ <;> first | exact h.symm | exact h
  trans {a b c} hab hbc := by
    rcases a with x₁ | z₁ <;> rcases b with x₂ | z₂ <;> rcases c with x₃ | z₃
    · exact hab.trans hbc
    · rwa [hab]
    · obtain ⟨y₁, rfl, h₁⟩ := hab; obtain ⟨y₂, rfl, h₂⟩ := hbc
      exact congrArg f (hg (h₁.trans h₂.symm))
    · rwa [← hbc]
    · rwa [← hbc]
    · obtain ⟨y₁, h₁, rfl⟩ := hab; obtain ⟨y₂, h₂, rfl⟩ := hbc
      exact congrArg g (hf (h₁.trans h₂.symm))
    · rwa [hab]
    · exact hab.trans hbc

/-- For a monic span `X ← Y → Z`, two elements of `X ⊕ Z` become equal in `PushoutType f g` if and
only if they satisfy `PushoutMonicRel f g`. -/
theorem pushout_quot_mk_eq_iff_of_injective {f : Y ⟶ X} {g : Y ⟶ Z}
    (hf : Function.Injective f) (hg : Function.Injective g) {a b : X ⊕ Z} :
    (Quot.mk _ a : PushoutType f g) = Quot.mk _ b ↔ PushoutMonicRel f g a b := by
  have hEqv := equivalence_pushoutMonicRel hf hg
  constructor
  · intro h
    let P : PushoutType f g → Prop :=
      Quot.lift (PushoutMonicRel f g a) fun u v ⟨y, hu, hv⟩ ↦ by
        subst hu hv
        exact propext ⟨fun hau ↦ hEqv.trans hau ⟨y, rfl, rfl⟩,
          fun hav ↦ hEqv.trans hav (hEqv.symm ⟨y, rfl, rfl⟩)⟩
    have ha : P (Quot.mk _ a) := hEqv.refl a
    rwa [h] at ha
  · intro h
    rcases a with x₁ | z₁ <;> rcases b with x₂ | z₂
    · exact congrArg (fun x ↦ Quot.mk _ (Sum.inl x)) h
    · obtain ⟨y, rfl, rfl⟩ := h; exact pushout_sound f g y
    · obtain ⟨y, rfl, rfl⟩ := h; exact (pushout_sound f g y).symm
    · exact congrArg (fun z ↦ Quot.mk _ (Sum.inr z)) h

/-- Explicit decomposition `PushoutType f g ≃ X ⊕ { z : Z // z ∉ Set.range g }` when `g` is
injective, gluing `Z` onto `X` along `Set.range g`. -/
noncomputable def pushoutMonicEquiv (f : Y ⟶ X) {g : Y ⟶ Z} (hg : Function.Injective g) :
    PushoutType f g ≃ X ⊕ { z : Z // z ∉ Set.range g } := by
  classical
  refine
    { toFun := Quot.lift
        (Sum.elim Sum.inl fun z ↦
          if hz : z ∈ Set.range g then Sum.inl (f (Set.mem_range.mp hz).choose)
          else Sum.inr ⟨z, hz⟩) ?_
      invFun := Sum.elim (fun x ↦ Quot.mk _ (Sum.inl x)) (fun z ↦ Quot.mk _ (Sum.inr z.val))
      left_inv := ?_
      right_inv := ?_ }
  · rintro _ _ ⟨y, rfl, rfl⟩
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    split_ifs with hz
    · exact congrArg (Sum.inl ∘ f) (hg ((Set.mem_range.mp hz).choose_spec).symm)
    · exact False.elim (hz ⟨y, rfl⟩)
  · intro q
    induction q using Quot.ind with
    | _ s =>
      rcases s with x | z
      · rfl
      · change Sum.elim (fun x ↦ Quot.mk _ (Sum.inl x))
            (fun z : { z : Z // z ∉ Set.range g } ↦ Quot.mk _ (Sum.inr z.val))
            (if hz' : z ∈ Set.range g then
              Sum.inl (f (Set.mem_range.mp hz').choose) else Sum.inr ⟨z, hz'⟩) = _
        split_ifs with hz'
        · have hSpec := (Set.mem_range.mp hz').choose_spec
          exact (pushoutInl_apply_eq_pushoutInr_apply f g (Set.mem_range.mp hz').choose).trans
            (congrArg (pushoutInr f g) hSpec)
        · rfl
  · rintro (x | ⟨z, hz⟩)
    · rfl
    · change (if hz' : z ∈ Set.range g then Sum.inl (f (Set.mem_range.mp hz').choose)
        else Sum.inr (⟨z, hz'⟩ : { z : Z // z ∉ Set.range g })) = Sum.inr ⟨z, hz⟩
      split_ifs; rfl

@[simp, grind =] theorem pushoutMonicEquiv_mk_inl (f : Y ⟶ X) {g : Y ⟶ Z}
    (hg : Function.Injective g) (x : X) :
    pushoutMonicEquiv f hg (Quot.mk _ (Sum.inl x)) = Sum.inl x := (rfl)

@[simp, grind =] theorem pushoutMonicEquiv_mk_inr_of_notMem (f : Y ⟶ X) {g : Y ⟶ Z}
    (hg : Function.Injective g) {z : Z} (hz : z ∉ Set.range g) :
    pushoutMonicEquiv f hg (Quot.mk _ (Sum.inr z)) = Sum.inr ⟨z, hz⟩ := by
  classical
  change (if hz' : z ∈ Set.range g then Sum.inl (f (Set.mem_range.mp hz').choose)
    else Sum.inr (⟨z, hz'⟩ : { z : Z // z ∉ Set.range g })) = Sum.inr ⟨z, hz⟩
  split_ifs; rfl

@[simp, grind =] theorem pushoutMonicEquiv_mk_inr_apply (f : Y ⟶ X) {g : Y ⟶ Z}
    (hg : Function.Injective g) (y : Y) :
    pushoutMonicEquiv f hg (Quot.mk _ (Sum.inr (g y))) = Sum.inl (f y) := by
  rw [← pushoutInr_apply, ← pushoutInl_apply_eq_pushoutInr_apply]; rfl

@[simp, grind =] theorem pushoutMonicEquiv_symm_inl (f : Y ⟶ X) {g : Y ⟶ Z}
    (hg : Function.Injective g) (x : X) :
    (pushoutMonicEquiv f hg).symm (Sum.inl x) = Quot.mk _ (Sum.inl x) := (rfl)

@[simp, grind =] theorem pushoutMonicEquiv_symm_inr (f : Y ⟶ X) {g : Y ⟶ Z}
    (hg : Function.Injective g) (z : { z : Z // z ∉ Set.range g }) :
    (pushoutMonicEquiv f hg).symm (Sum.inr z) = Quot.mk _ (Sum.inr z.val) := (rfl)

/-- Injectivity of `g : Y ⟶ Z` implies injectivity of its pushout cobase-change
`pushoutInl f g`. -/
theorem pushoutInl_injective_of_injective (f : Y ⟶ X) {g : Y ⟶ Z} (hg : Function.Injective g) :
    Function.Injective (pushoutInl f g) := fun _ _ h ↦
  Sum.inl.inj (congrArg (pushoutMonicEquiv f hg) h)

/-- Injectivity of `f : Y ⟶ X` implies injectivity of its pushout cobase-change
`pushoutInr f g`. -/
theorem pushoutInr_injective_of_injective {f : Y ⟶ X} (hf : Function.Injective f) (g : Y ⟶ Z) :
    Function.Injective (pushoutInr f g) := fun _ _ h ↦
  pushoutInl_injective_of_injective g hf (congrArg (pushoutSymmEquiv f g) h)

/-- An injective morphism `f : Y ⟶ X` in `FintypeCat.{u}` yields `Nat.card Y ≤ Nat.card X`. -/
theorem natCard_le_of_injective {f : Y ⟶ X} (hf : Function.Injective f) :
    Nat.card Y ≤ Nat.card X :=
  Nat.card_le_card_of_injective f hf

/-- Inclusion–exclusion cardinality formula
`Nat.card (pushoutObj f g) = Nat.card X + Nat.card Z - Nat.card Y` when `g : Y ⟶ Z` is
injective. -/
theorem natCard_pushoutObj_of_injective (f : Y ⟶ X) {g : Y ⟶ Z} (hg : Function.Injective g) :
    Nat.card (pushoutObj f g) = Nat.card X + Nat.card Z - Nat.card Y := by
  classical
  have hCompl :
      Nat.card Z = Nat.card (Set.range g) + Nat.card { z : Z // z ∉ Set.range g } := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (· ∈ Set.range g))).symm
  have hRange : Nat.card (Set.range g) = Nat.card Y := Nat.card_range_of_injective hg
  have hPush : Nat.card (pushoutObj f g) =
      Nat.card X + Nat.card { z : Z // z ∉ Set.range g } := by
    rw [coe_pushoutObj, Nat.card_congr (pushoutMonicEquiv f hg), Nat.card_sum]
  omega

end ConcretePushout

/-! ### Part 2: Standard lifted finite objects in `FintypeCat.{u}` -/

section StandardFinObj

/-- The universe-lifted standard finite set `ULift.{u} (Fin n)` bundled as an object of
`FintypeCat.{u}`. -/
@[expose]
def finObj (n : ℕ) : FintypeCat.{u} := FintypeCat.of (ULift.{u} (Fin n))

/-- Unfolding equation for `PaperLib.FintypeCat.finObj`. -/
theorem finObj_def (n : ℕ) : finObj.{u} n = FintypeCat.of (ULift.{u} (Fin n)) := rfl

@[simp, grind =] theorem coe_finObj (n : ℕ) :
    (finObj.{u} n : Type u) = ULift.{u} (Fin n) := rfl

/-- Canonical equivalence `finObj.{u} n ≃ Fin n` forgetting the universe lift. -/
def finObjEquiv (n : ℕ) : finObj.{u} n ≃ Fin n := Equiv.ulift

/-- Unfolding equation for `PaperLib.FintypeCat.finObjEquiv`. -/
theorem finObjEquiv_def (n : ℕ) : finObjEquiv.{u} n = Equiv.ulift := (rfl)

@[grind =] theorem finObjEquiv_apply (n : ℕ) (x : finObj.{u} n) :
    finObjEquiv.{u} n x = x.down := (rfl)

@[grind =] theorem finObjEquiv_symm_apply (n : ℕ) (i : Fin n) :
    (finObjEquiv.{u} n).symm i = ULift.up i := (rfl)

@[grind =] theorem natCard_finObj (n : ℕ) : Nat.card (finObj.{u} n) = n :=
  (Nat.card_congr (finObjEquiv.{u} n)).trans (Nat.card_fin n)

/-- `finObj.{u} 0` is empty. -/
instance instIsEmptyFinObjZero : IsEmpty (finObj.{u} 0) :=
  ⟨fun x ↦ Fin.elim0 x.down⟩

/-- `finObj.{u} 1` has a unique inhabitant. -/
instance instUniqueFinObjOne : Unique (finObj.{u} 1) where
  default := ULift.up 0
  uniq x := ULift.ext (Subsingleton.elim x.down 0)

/-- Unique initial morphism `finObj.{u} 0 ⟶ X` in `FintypeCat.{u}`. -/
def initialHom (X : FintypeCat.{u}) : finObj.{u} 0 ⟶ X :=
  homMk (fun x : finObj.{u} 0 ↦ Fin.elim0 x.down)

/-- Unfolding equation for `PaperLib.FintypeCat.initialHom`. -/
theorem initialHom_def (X : FintypeCat.{u}) :
    initialHom X = homMk (fun x : finObj.{u} 0 ↦ Fin.elim0 x.down) := (rfl)

@[grind =] theorem initialHom_apply (X : FintypeCat.{u}) (x : finObj.{u} 0) :
    initialHom X x = Fin.elim0 x.down := (rfl)

/-- Unique terminal morphism `X ⟶ finObj.{u} 1` in `FintypeCat.{u}`. -/
def terminalHom (X : FintypeCat.{u}) : X ⟶ finObj.{u} 1 := homMk (fun _ ↦ ULift.up (0 : Fin 1))

/-- Unfolding equation for `PaperLib.FintypeCat.terminalHom`. -/
theorem terminalHom_def (X : FintypeCat.{u}) :
    terminalHom X = homMk (fun _ ↦ ULift.up (0 : Fin 1)) := (rfl)

@[grind =] theorem terminalHom_apply (X : FintypeCat.{u}) (x : X) :
    terminalHom X x = ULift.up (0 : Fin 1) := (rfl)

/-- Extensionality for morphisms out of the initial object `finObj.{u} 0` in
`FintypeCat.{u}`. -/
@[ext]
theorem from_finObj_zero_ext {X : FintypeCat.{u}} (f g : finObj.{u} 0 ⟶ X) : f = g :=
  hom_ext _ _ fun i ↦ Fin.elim0 i.down

/-- Extensionality for morphisms into the terminal object `finObj.{u} 1` in
`FintypeCat.{u}`. -/
@[ext]
theorem to_finObj_one_ext {X : FintypeCat.{u}} (f g : X ⟶ finObj.{u} 1) : f = g :=
  hom_ext _ _ fun _ ↦ Subsingleton.elim _ _

/-- Noncomputable isomorphism `X ≅ finObj.{u} (Nat.card X)` for any object
`X : FintypeCat.{u}`. -/
noncomputable def isoFinObj (X : FintypeCat.{u}) : X ≅ finObj.{u} (Nat.card X) := by
  let _ : Fintype X := X.fintype
  exact equivEquivIso ((Fintype.equivFinOfCardEq Fintype.card_eq_nat_card).trans Equiv.ulift.symm)

end StandardFinObj

end PaperLib.FintypeCat
