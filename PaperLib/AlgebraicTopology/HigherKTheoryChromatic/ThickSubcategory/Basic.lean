module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Dense

import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-!
# Thick Triangulated Subcategories, Lattice Structure, Verdier Kernels, and $K_0$ Subgroups

This module develops the lattice, functorial, Verdier-localization, and $K$-theoretic theory of
thick subcategories in pretriangulated and triangulated categories, building on
`CategoryTheory.ObjectProperty`, `TauCeti.TriangulatedK0`, and
`TauCeti.CategoryTheory.Triangulated.VerdierLocalization`.

In a pretriangulated category $\mathcal{C}$, `CategoryTheory.ObjectProperty.IsThick` packages
`IsTriangulated` and `IsStableUnderRetracts` (inheriting `IsClosedUnderIsomorphisms` via
`Iso.retract`). We endow `CategoryTheory.Triangulated.ThickSubcategory` with a complete lattice
structure, prove `S.thickClosure = S.triangEnvelope` when $\mathcal{C}$ is triangulated and $S$ is
nonempty (and `Limits.IsZero` when $S$ is empty), establish functorial pullback and Verdier
localization kernel equality `ker L = P`, and construct `TauCeti.TriangulatedK0.thickAddSubgroup`
directly from the image of object classes in `TauCeti.TriangulatedK0`.

## Main declarations

- `CategoryTheory.ObjectProperty.IsThick`, `CategoryTheory.ObjectProperty.isThick_iff`,
  `CategoryTheory.ObjectProperty.thickClosure`,
  `CategoryTheory.ObjectProperty.thickClosure_le_iff`,
  `CategoryTheory.ObjectProperty.thickClosure_eq_triangEnvelope`,
  `CategoryTheory.ObjectProperty.thickClosure_eq_isZero_of_not_nonempty`: thick object properties,
  thick closure, and identification with `triangEnvelope`.
- `CategoryTheory.ObjectProperty.instIsThickInverseImage`,
  `CategoryTheory.ObjectProperty.instIsThickKernel`,
  `CategoryTheory.ObjectProperty.isZero_obj_iff_of_isThick`,
  `CategoryTheory.ObjectProperty.inverseImage_isZero_eq_self`: triangulated pullbacks and Verdier
  localization kernel equality.
- `CategoryTheory.Triangulated.ThickSubcategory`,
  `CategoryTheory.Triangulated.ThickSubcategory.instCompleteLattice`,
  `CategoryTheory.Triangulated.ThickSubcategory.comap`,
  `CategoryTheory.Triangulated.ThickSubcategory.ker`,
  `CategoryTheory.Triangulated.ThickSubcategory.ker_eq_of_isLocalization`: complete lattice of
  bundled thick subcategories and functorial pullback.
- `TauCeti.TriangulatedK0.thickAddSubgroup`, `TauCeti.TriangulatedK0.mem_thickAddSubgroup_iff`,
  `TauCeti.TriangulatedK0.thickAddSubgroup_mono`, `TauCeti.TriangulatedK0.map_thickAddSubgroup_le`:
  decategorified additive subgroups in triangulated $K_0$.
-/

public section

universe w w' v v' v'' u u' u''

namespace CategoryTheory

open Category Limits Preadditive ZeroObject Pretriangulated Triangulated

namespace ObjectProperty

section IsThick

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object property `P` on a pretriangulated category `C` is a **thick subcategory** if it is a
triangulated subcategory (`P.IsTriangulated`) and is closed under retracts
(`P.IsStableUnderRetracts`). Closure under isomorphisms is inherited via `Iso.retract`. -/
class IsThick (P : ObjectProperty C) : Prop extends P.IsTriangulated, P.IsStableUnderRetracts

/-- Characterization of `ObjectProperty.IsThick` as `IsTriangulated` and `IsStableUnderRetracts`. -/
theorem isThick_iff (P : ObjectProperty C) :
    P.IsThick ↔ P.IsTriangulated ∧ P.IsStableUnderRetracts :=
  ⟨fun h ↦ ⟨h.toIsTriangulated, h.toIsStableUnderRetracts⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsTriangulated := h₁, toIsStableUnderRetracts := h₂ }⟩

/-- `(⊤ : ObjectProperty C)` is a thick subcategory of `C`. -/
instance instIsThickTop : (⊤ : ObjectProperty C).IsThick where
  toIsTriangulatedClosed₂ := .mk' fun _ _ _ _ ↦ trivial

/-- The class `Limits.IsZero` of zero objects in a pretriangulated category is thick. -/
instance instIsThickIsZero : IsThick (IsZero (C := C)) where

/-- Every thick subcategory contains all zero objects of `C`. -/
theorem IsThick.prop_of_isZero {P : ObjectProperty C} [P.IsThick] {Z : C} (hZ : IsZero Z) : P Z :=
  ObjectProperty.prop_of_isZero P hZ

/-- Every thick subcategory contains `0 : C`. -/
theorem IsThick.prop_zero (P : ObjectProperty C) [P.IsThick] : P (0 : C) :=
  ObjectProperty.prop_zero P

/-- `Limits.IsZero` is contained in every thick subcategory of `C`. -/
theorem isZero_le_of_isThick (P : ObjectProperty C) [P.IsThick] :
    (IsZero (C := C) : ObjectProperty C) ≤ P := fun _ hZ ↦ IsThick.prop_of_isZero hZ

/-- A binary biproduct belongs to a thick subcategory `P` if and only if both summands do. -/
theorem prop_biprod_iff_of_isThick (P : ObjectProperty C) [P.IsThick] (X Y : C) :
    P (X ⊞ Y) ↔ P X ∧ P Y :=
  ⟨fun h ↦ ⟨P.prop_of_retract ⟨biprod.inl, biprod.fst, by simp⟩ h,
      P.prop_of_retract ⟨biprod.inr, biprod.snd, by simp⟩ h⟩,
    fun ⟨hX, hY⟩ ↦
      P.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished X Y) hX hY⟩

/-- Binary intersection of thick subcategories is thick. -/
instance instIsThickInf (P Q : ObjectProperty C) [P.IsThick] [Q.IsThick] : (P ⊓ Q).IsThick where
  of_retract r h := ⟨P.prop_of_retract r h.1, Q.prop_of_retract r h.2⟩

/-- Indexed infimum of thick subcategories is thick. -/
instance instIsThickIInf {ι : Sort*} (P : ι → ObjectProperty C) [∀ i, (P i).IsThick] :
    (⨅ i, P i).IsThick where
  exists_zero := ⟨0, isZero_zero C, by simp [IsThick.prop_zero]⟩
  isStableUnderShiftBy a :=
    { le_shift := fun X hX ↦ by
        rw [prop_shift_iff]; simp only [iInf_apply, iInf_Prop_eq] at hX ⊢
        exact fun i ↦ (P i).le_shift a X (hX i) }
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    simp only [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
    exact fun i ↦ (P i).ext_of_isTriangulatedClosed₂ T hT (h₁ i) (h₃ i)

/-- Arbitrary set infima of thick object properties are thick. -/
theorem isThick_sInf {S : Set (ObjectProperty C)} (hS : ∀ P ∈ S, P.IsThick) :
    (sInf S).IsThick := by
  rw [sInf_eq_iInf]; have (P : S) : P.val.IsThick := hS P.val P.property
  simpa [iInf_subtype] using (inferInstance : (⨅ P : S, P.val).IsThick)

/-- The **thick closure** of an object property `S` on `C`: the intersection of all thick
subcategories of `C` containing `S`. -/
def thickClosure (S : ObjectProperty C) : ObjectProperty C :=
  sInf {P : ObjectProperty C | S ≤ P ∧ P.IsThick}

/-- Definitional unfolding of `ObjectProperty.thickClosure`. -/
theorem thickClosure_def (S : ObjectProperty C) :
    S.thickClosure = sInf {P : ObjectProperty C | S ≤ P ∧ P.IsThick} :=
  (rfl)

/-- An object `X` belongs to `S.thickClosure` iff it belongs to every thick subcategory
containing `S`. -/
theorem prop_thickClosure_iff (S : ObjectProperty C) (X : C) :
    S.thickClosure X ↔ ∀ P : ObjectProperty C, S ≤ P → P.IsThick → P X := by
  simp [thickClosure]

/-- The thick closure of any object property is a thick subcategory. -/
instance instIsThickThickClosure (S : ObjectProperty C) : S.thickClosure.IsThick :=
  isThick_sInf fun _ hP ↦ hP.2

/-- Every object property is contained in its thick closure. -/
theorem le_thickClosure (S : ObjectProperty C) : S ≤ S.thickClosure :=
  fun X hX ↦ (S.prop_thickClosure_iff X).2 fun _ hSQ _ ↦ hSQ X hX

/-- Universal property of `ObjectProperty.thickClosure`: `S.thickClosure ≤ P ↔ S ≤ P`. -/
@[simp, grind =]
theorem thickClosure_le_iff {S P : ObjectProperty C} [P.IsThick] :
    S.thickClosure ≤ P ↔ S ≤ P :=
  ⟨S.le_thickClosure.trans,
    fun hSP X hX ↦ (S.prop_thickClosure_iff X).1 hX P hSP inferInstance⟩

/-- Monotonicity of `ObjectProperty.thickClosure`. -/
theorem thickClosure_mono {S T : ObjectProperty C} (h : S ≤ T) :
    S.thickClosure ≤ T.thickClosure :=
  thickClosure_le_iff.2 (h.trans T.le_thickClosure)

/-- A thick subcategory equals its own thick closure. -/
@[simp, grind =]
theorem thickClosure_eq_self (P : ObjectProperty C) [P.IsThick] : P.thickClosure = P :=
  le_antisymm (thickClosure_le_iff.2 le_rfl) P.le_thickClosure

/-- Idempotence of `ObjectProperty.thickClosure`. -/
@[grind =]
theorem thickClosure_thickClosure (S : ObjectProperty C) :
    S.thickClosure.thickClosure = S.thickClosure := thickClosure_eq_self S.thickClosure

/-- The thick closure of `⊥ : ObjectProperty C` is `Limits.IsZero`. -/
@[simp, grind =]
theorem thickClosure_bot : (⊥ : ObjectProperty C).thickClosure = IsZero (C := C) :=
  le_antisymm (thickClosure_le_iff.2 bot_le) (isZero_le_of_isThick _)

/-- When `S` is empty (`¬ S.Nonempty`), its thick closure is `Limits.IsZero`. -/
theorem thickClosure_eq_isZero_of_not_nonempty {S : ObjectProperty C} (hS : ¬ S.Nonempty) :
    S.thickClosure = IsZero (C := C) := by
  rw [S.not_nonempty_iff_eq_bot.1 hS, thickClosure_bot]

/-- In a triangulated category, the triangulated envelope of any nonempty `S` is thick. -/
instance instIsThickTriangEnvelope [IsTriangulated C] (S : ObjectProperty C) [S.Nonempty] :
    S.triangEnvelope.IsThick where

/-- In a triangulated category, for every nonempty `S`, `S.thickClosure = S.triangEnvelope`. -/
theorem thickClosure_eq_triangEnvelope [IsTriangulated C] (S : ObjectProperty C) [S.Nonempty] :
    S.thickClosure = S.triangEnvelope :=
  le_antisymm (thickClosure_le_iff.2 S.le_triangEnvelope)
    (S.triangEnvelope_le_iff.2 S.le_thickClosure)

end IsThick

section PullbackAndVerdier

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The inverse image of a thick subcategory along a triangulated functor is thick. -/
instance instIsThickInverseImage (Q : ObjectProperty D) [Q.IsThick]
    (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated] : (Q.inverseImage F).IsThick where

/-- The kernel `F.kernel` of any triangulated functor `F` is a thick subcategory. -/
instance instIsThickKernel (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated] :
    F.kernel.IsThick := inferInstanceAs (ObjectProperty.inverseImage (IsZero (C := D)) F).IsThick

/-- For a thick subcategory `P` of a triangulated category `C` and any Verdier localization
`L : C ⥤ E` inverting `P.trW`, `IsZero (L.obj X) ↔ P X`. -/
theorem isZero_obj_iff_of_isThick [IsTriangulated C] (P : ObjectProperty C) [P.IsThick]
    {E : Type u''} [Category.{v''} E] [HasZeroMorphisms E]
    (L : C ⥤ E) [L.IsLocalization P.trW] [L.PreservesZeroMorphisms] (X : C) :
    IsZero (L.obj X) ↔ P X := TrWLocalization.isZero_obj_iff P L X

/-- **Verdier localization kernel identity**: for any thick subcategory `P` of a triangulated
category `C` and any Verdier localization `L : C ⥤ E` at `P.trW`, `L.kernel = P`. -/
theorem inverseImage_isZero_eq_self [IsTriangulated C] (P : ObjectProperty C) [P.IsThick]
    {E : Type u''} [Category.{v''} E] [HasZeroMorphisms E]
    (L : C ⥤ E) [L.IsLocalization P.trW] [L.PreservesZeroMorphisms] :
    ObjectProperty.inverseImage (IsZero (C := E)) L = P := by
  ext X; exact isZero_obj_iff_of_isThick P L X

end PullbackAndVerdier

end ObjectProperty

namespace Triangulated

section ThickSubcategory

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Bundled **thick subcategory** `{P : ObjectProperty C // P.IsThick}` of `C`. -/
@[expose]
def ThickSubcategory : Type u := {P : ObjectProperty C // P.IsThick}

namespace ThickSubcategory

variable {C}

/-- The underlying `ObjectProperty C` of a bundled `ThickSubcategory C`. -/
@[expose]
def carrier (P : ThickSubcategory C) : ObjectProperty C := P.val

/-- Every bundled `ThickSubcategory C` has a thick underlying `ObjectProperty C`. -/
instance instIsThickCarrier (P : ThickSubcategory C) : P.carrier.IsThick := P.property

/-- The carrier of `⟨P, hP⟩` is `P`. -/
@[simp, grind =]
theorem carrier_mk (P : ObjectProperty C) (hP : P.IsThick) : carrier ⟨P, hP⟩ = P := rfl

/-- Constructor for `ThickSubcategory C` from `[P.IsThick]`. -/
def ofObjectProperty (P : ObjectProperty C) [hP : P.IsThick] : ThickSubcategory C := ⟨P, hP⟩

/-- The carrier of `ofObjectProperty P` is `P`. -/
@[simp, grind =]
theorem carrier_ofObjectProperty (P : ObjectProperty C) [P.IsThick] :
    (ofObjectProperty P).carrier = P := (rfl)

/-- Two bundled thick subcategories are equal iff their carriers agree on all objects. -/
@[ext]
theorem ext {P Q : ThickSubcategory C} (h : ∀ X : C, P.carrier X ↔ Q.carrier X) : P = Q :=
  Subtype.ext (funext fun X ↦ propext (h X))

/-- `SetLike` membership on `ThickSubcategory C`. -/
instance instSetLike : SetLike (ThickSubcategory C) C where
  coe P := {X : C | P.carrier X}
  coe_injective _ _ h := ext fun X ↦ Set.ext_iff.1 h X

/-- Inclusion partial order on `ThickSubcategory C`. -/
instance instPartialOrder : PartialOrder (ThickSubcategory C) :=
  PartialOrder.ofSetLike (ThickSubcategory C)

/-- Membership in `P.carrier` agrees with `SetLike` membership `X ∈ P`. -/
@[simp, grind =]
theorem mem_carrier_iff (P : ThickSubcategory C) (X : C) : P.carrier X ↔ X ∈ P := Iff.rfl

/-- Inclusion of carriers agrees with the partial order on `ThickSubcategory C`. -/
@[simp, grind =]
theorem carrier_le_carrier_iff {P Q : ThickSubcategory C} : P.carrier ≤ Q.carrier ↔ P ≤ Q :=
  ⟨fun h _ hX ↦ h _ hX, fun h _ hX ↦ h hX⟩

/-- The zero object `0 : C` belongs to every bundled `ThickSubcategory C`. -/
@[simp]
theorem zero_mem (P : ThickSubcategory C) : (0 : C) ∈ P :=
  ObjectProperty.IsThick.prop_zero P.carrier

/-- Every zero object belongs to any bundled `ThickSubcategory C`. -/
theorem mem_of_isZero (P : ThickSubcategory C) {Z : C} (hZ : IsZero Z) : Z ∈ P :=
  ObjectProperty.IsThick.prop_of_isZero (P := P.carrier) hZ

/-- Isomorphic objects have equivalent membership in any `ThickSubcategory C`. -/
theorem mem_iff_of_iso (P : ThickSubcategory C) {X Y : C} (e : X ≅ Y) : X ∈ P ↔ Y ∈ P :=
  P.carrier.prop_iff_of_iso e

/-- Shift invariance of membership in a bundled `ThickSubcategory C`. -/
@[simp, grind =]
theorem shift_mem_iff (P : ThickSubcategory C) (X : C) (n : ℤ) : X⟦n⟧ ∈ P ↔ X ∈ P :=
  P.carrier.prop_shift_iff_of_isStableUnderShift X n

/-- A binary biproduct belongs to `P : ThickSubcategory C` iff both summands belong to `P`. -/
@[simp, grind =]
theorem biprod_mem_iff (P : ThickSubcategory C) (X Y : C) :
    (X ⊞ Y : C) ∈ P ↔ X ∈ P ∧ Y ∈ P :=
  ObjectProperty.prop_biprod_iff_of_isThick P.carrier X Y

/-- Retract stability for bundled `ThickSubcategory C`. -/
theorem mem_of_retract (P : ThickSubcategory C) {X Y : C} (r : Retract X Y) (hY : Y ∈ P) :
    X ∈ P := P.carrier.prop_of_retract r hY

/-- The thick closure of `S : ObjectProperty C` as a bundled `ThickSubcategory C`. -/
def closure (S : ObjectProperty C) : ThickSubcategory C := ⟨S.thickClosure, inferInstance⟩

/-- The carrier of `closure S` is `S.thickClosure`. -/
@[simp, grind =]
theorem carrier_closure (S : ObjectProperty C) : (closure S).carrier = S.thickClosure := (rfl)

/-- Universal property of `closure`: `closure S ≤ P ↔ S ≤ P.carrier`. -/
@[simp, grind =]
theorem closure_le_iff {S : ObjectProperty C} {P : ThickSubcategory C} :
    closure S ≤ P ↔ S ≤ P.carrier := by
  rw [← carrier_le_carrier_iff, carrier_closure, ObjectProperty.thickClosure_le_iff]

/-- Taking the thick closure of the carrier of a `ThickSubcategory C` recovers it. -/
@[simp, grind =]
theorem closure_carrier (P : ThickSubcategory C) : closure P.carrier = P := by
  ext X; rw [carrier_closure, ObjectProperty.thickClosure_eq_self]

/-- Complete-lattice structure on `ThickSubcategory C` (`⊥ = IsZero`, `⊤ = ⊤`,
pointwise `⊓`, and thick-closure joins). -/
instance instCompleteLattice : CompleteLattice (ThickSubcategory C) where
  sup P Q := closure (P.carrier ⊔ Q.carrier)
  le_sup_left P Q := by
    rw [← carrier_le_carrier_iff, carrier_closure]
    exact le_sup_left.trans (ObjectProperty.le_thickClosure _)
  le_sup_right P Q := by
    rw [← carrier_le_carrier_iff, carrier_closure]
    exact le_sup_right.trans (ObjectProperty.le_thickClosure _)
  sup_le _ _ _ hPR hQR :=
    closure_le_iff.2 (sup_le (carrier_le_carrier_iff.2 hPR) (carrier_le_carrier_iff.2 hQR))
  inf P Q := ⟨P.carrier ⊓ Q.carrier, inferInstance⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ hPQ hPR _ hX := ⟨hPQ hX, hPR hX⟩
  sSup S := closure (⨆ P ∈ S, P.carrier)
  isLUB_sSup S :=
    { left := fun P hP ↦ by
        rw [← carrier_le_carrier_iff, carrier_closure]
        exact (le_iSup₂ (f := fun (Q : ThickSubcategory C) (_ : Q ∈ S) ↦ Q.carrier)
          P hP).trans (ObjectProperty.le_thickClosure _)
      right := fun _ hR ↦
        closure_le_iff.2 (iSup₂_le fun _ hQ ↦ carrier_le_carrier_iff.2 (hR hQ)) }
  sInf S := ⟨⨅ P ∈ S, P.carrier, by
    have (P : ThickSubcategory C) : (⨅ (_ : P ∈ S), P.carrier).IsThick := inferInstance
    infer_instance⟩
  isGLB_sInf S :=
    { left := fun P hP X hX ↦ by
        change (⨅ Q ∈ S, Q.carrier) X at hX; simp only [iInf_apply, iInf_Prop_eq] at hX
        exact hX P hP
      right := fun _ hR X hX ↦ by
        change (⨅ Q ∈ S, Q.carrier) X; simp only [iInf_apply, iInf_Prop_eq]
        exact fun Q hQ ↦ hR hQ hX }
  top := ⟨⊤, inferInstance⟩
  le_top _ _ _ := trivial
  bot := ⟨IsZero (C := C), inferInstance⟩
  bot_le P _ hX := P.mem_of_isZero hX

/-- The bottom thick subcategory has underlying carrier `Limits.IsZero`. -/
@[simp, grind =]
theorem carrier_bot : (⊥ : ThickSubcategory C).carrier = IsZero (C := C) := rfl

/-- An object belongs to `⊥ : ThickSubcategory C` iff it is a zero object. -/
@[simp, grind =]
theorem mem_bot_iff (X : C) : X ∈ (⊥ : ThickSubcategory C) ↔ IsZero X := Iff.rfl

/-- The top thick subcategory has underlying carrier `⊤`. -/
@[simp, grind =]
theorem carrier_top : (⊤ : ThickSubcategory C).carrier = ⊤ := rfl

/-- Every object belongs to `⊤ : ThickSubcategory C`. -/
@[simp]
theorem mem_top (X : C) : X ∈ (⊤ : ThickSubcategory C) := trivial

/-- The carrier of `P ⊓ Q` is `P.carrier ⊓ Q.carrier`. -/
@[simp, grind =]
theorem carrier_inf (P Q : ThickSubcategory C) : (P ⊓ Q).carrier = P.carrier ⊓ Q.carrier := rfl

/-- An object belongs to `P ⊓ Q` iff it belongs to both `P` and `Q`. -/
@[simp, grind =]
theorem mem_inf_iff (P Q : ThickSubcategory C) (X : C) :
    X ∈ P ⊓ Q ↔ X ∈ P ∧ X ∈ Q := Iff.rfl

/-- The carrier of `P ⊔ Q` is the thick closure of `P.carrier ⊔ Q.carrier`. -/
@[simp, grind =]
theorem carrier_sup (P Q : ThickSubcategory C) :
    (P ⊔ Q).carrier = (P.carrier ⊔ Q.carrier).thickClosure := carrier_closure _

/-- The carrier of `sInf S` is the indexed infimum of the carriers of elements of `S`. -/
@[simp, grind =]
theorem carrier_sInf (S : Set (ThickSubcategory C)) :
    (sInf S).carrier = ⨅ P ∈ S, P.carrier := rfl

/-- An object belongs to `sInf S` iff it belongs to every `P ∈ S`. -/
@[simp, grind =]
theorem mem_sInf_iff (S : Set (ThickSubcategory C)) (X : C) :
    X ∈ sInf S ↔ ∀ P ∈ S, X ∈ P := by rw [← mem_carrier_iff, carrier_sInf]; simp

section Comap

variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Order-preserving pullback of thick subcategories along a triangulated functor `F : C ⥤ D`. -/
def comap (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated] :
    ThickSubcategory D →o ThickSubcategory C where
  toFun Q := ⟨Q.carrier.inverseImage F, inferInstance⟩
  monotone' _ _ h _ hX := h hX

/-- Definitional unfolding of `comap F Q`. -/
theorem comap_def (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated]
    (Q : ThickSubcategory D) : comap F Q = ⟨Q.carrier.inverseImage F, inferInstance⟩ := (rfl)

/-- The carrier of `comap F Q` is `Q.carrier.inverseImage F`. -/
@[simp, grind =]
theorem carrier_comap (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated]
    (Q : ThickSubcategory D) : (comap F Q).carrier = Q.carrier.inverseImage F := by
  rw [comap_def, carrier_mk]

/-- An object `X` belongs to `comap F Q` iff `F.obj X ∈ Q`. -/
@[simp, grind =]
theorem mem_comap_iff (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated]
    (Q : ThickSubcategory D) (X : C) : X ∈ comap F Q ↔ F.obj X ∈ Q := by
  rw [← mem_carrier_iff, carrier_comap]; rfl

/-- Pulling back along the identity functor fixes every thick subcategory. -/
@[simp, grind =]
theorem comap_id (P : ThickSubcategory C) : comap (𝟭 C) P = P := by ext X; simp

/-- Functoriality of `comap` with respect to composition of triangulated functors. -/
@[simp, grind =]
theorem comap_comp {E : Type u''} [Category.{v''} E] [HasZeroObject E] [HasShift E ℤ]
    [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (F : C ⥤ D) (G : D ⥤ E) [Functor.CommShift F ℤ] [F.IsTriangulated]
    [Functor.CommShift G ℤ] [G.IsTriangulated] (R : ThickSubcategory E) :
    comap (F ⋙ G) R = comap F (comap G R) := by ext X; simp

/-- The kernel thick subcategory `{X : C | IsZero (F.obj X)}` of a triangulated functor `F`. -/
def ker (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated] :
    ThickSubcategory C := comap F ⊥

/-- Definitional unfolding of `ker F` as `comap F ⊥`. -/
theorem ker_def (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated] :
    ker F = comap F ⊥ := (rfl)

/-- The carrier of `ker F` is `F.kernel`. -/
@[simp, grind =]
theorem carrier_ker (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated] :
    (ker F).carrier = F.kernel := by rw [ker_def, carrier_comap, carrier_bot]

/-- An object `X` belongs to `ker F` iff `IsZero (F.obj X)`. -/
@[simp, grind =]
theorem mem_ker_iff (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated] (X : C) :
    X ∈ ker F ↔ IsZero (F.obj X) := by rw [← mem_carrier_iff, carrier_ker]; rfl

/-- For a thick subcategory `P` of a triangulated category `C` and any Verdier localization
`L : C ⥤ D` at `P.carrier.trW` that is a triangulated functor, `ker L = P`. -/
theorem ker_eq_of_isLocalization [IsTriangulated C] (P : ThickSubcategory C)
    (L : C ⥤ D) [Functor.CommShift L ℤ] [L.IsTriangulated] [L.IsLocalization P.carrier.trW] :
    ker L = P := by
  ext X; rw [carrier_ker]; exact ObjectProperty.isZero_obj_iff_of_isThick P.carrier L X

end Comap

end ThickSubcategory

end ThickSubcategory

end Triangulated

end CategoryTheory

namespace TauCeti.TriangulatedK0

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

section Decategorification

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

/-- For any triangulated subcategory `P : ObjectProperty C`, the bare image
`{[X] ∈ K₀^△(C) | P X}` is already an additive subgroup of `TauCeti.TriangulatedK0 C` without
passing to `AddSubgroup.closure`: `0 = [Z₀]`, `[X] + [Y] = [W]` via split extensions, and
`-[X] = [X⟦1⟧]`. -/
noncomputable def thickAddSubgroup (P : ObjectProperty C) [P.IsTriangulated] :
    AddSubgroup (TriangulatedK0 C) where
  carrier := {x : TriangulatedK0 C | ∃ X : C, P X ∧ of X = x}
  zero_mem' := by
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    exact ⟨Z, hPZ, of_eq_zero_of_isZero hZ⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    obtain ⟨W, hPW, ⟨e⟩⟩ :=
      P.ext_of_isTriangulatedClosed₂' _ (binaryBiproductTriangle_distinguished X Y) hX hY
    exact ⟨W, hPW, (of_congr e.symm).trans (of_biprod X Y)⟩
  neg_mem' := by
    rintro _ ⟨X, hX, rfl⟩; exact ⟨X⟦(1 : ℤ)⟧, P.le_shift 1 X hX, of_shift_one X⟩

/-- Definitional unfolding of the underlying set of `thickAddSubgroup P`. -/
theorem thickAddSubgroup_def (P : ObjectProperty C) [P.IsTriangulated] :
    (thickAddSubgroup P : Set (TriangulatedK0 C)) =
      {x : TriangulatedK0 C | ∃ X : C, P X ∧ of X = x} := (rfl)

/-- Membership in `thickAddSubgroup P` holds iff the class is represented by an object in `P`. -/
@[grind =]
theorem mem_thickAddSubgroup_iff (P : ObjectProperty C) [P.IsTriangulated]
    (x : TriangulatedK0 C) : x ∈ thickAddSubgroup P ↔ ∃ X : C, P X ∧ of X = x := by
  change x ∈ (thickAddSubgroup P : Set (TriangulatedK0 C)) ↔ _; rw [thickAddSubgroup_def]; rfl

/-- If `P X` holds, `[X]` lies in `thickAddSubgroup P`. -/
theorem of_mem_thickAddSubgroup {P : ObjectProperty C} [P.IsTriangulated] {X : C} (hX : P X) :
    (of X : TriangulatedK0 C) ∈ thickAddSubgroup P :=
  (mem_thickAddSubgroup_iff P _).2 ⟨X, hX, rfl⟩

/-- Monotonicity of `thickAddSubgroup` with respect to containment of triangulated subcategories. -/
theorem thickAddSubgroup_mono {P Q : ObjectProperty C} [P.IsTriangulated] [Q.IsTriangulated]
    (h : P ≤ Q) : thickAddSubgroup P ≤ thickAddSubgroup Q := by
  intro x hx; obtain ⟨X, hX, rfl⟩ := (mem_thickAddSubgroup_iff P x).1 hx
  exact (mem_thickAddSubgroup_iff Q _).2 ⟨X, h X hX, rfl⟩

/-- The `K₀` subgroup of zero objects is `⊥`. -/
@[simp, grind =]
theorem thickAddSubgroup_isZero : thickAddSubgroup (IsZero (C := C)) = ⊥ := by
  ext x; simp only [mem_thickAddSubgroup_iff, AddSubgroup.mem_bot]
  exact ⟨by rintro ⟨X, hX, rfl⟩; exact of_eq_zero_of_isZero hX,
    fun hx ↦ ⟨0, isZero_zero C, hx ▸ of_zero⟩⟩

/-- The `K₀` subgroup of `⊤ : ObjectProperty C` is `⊤`. -/
@[simp, grind =]
theorem thickAddSubgroup_top : thickAddSubgroup (⊤ : ObjectProperty C) = ⊤ := by
  rw [eq_top_iff, ← closure_range_of, AddSubgroup.closure_le]
  rintro _ ⟨X, rfl⟩; exact of_mem_thickAddSubgroup trivial

/-- Functoriality of `thickAddSubgroup`: if a triangulated functor `F : C ⥤ D` maps `P` into `Q`,
then `map F` maps `thickAddSubgroup P` into `thickAddSubgroup Q`. -/
theorem map_thickAddSubgroup_le {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [EssentiallySmall.{w'} D] (F : C ⥤ D) [Functor.CommShift F ℤ] [F.IsTriangulated]
    {P : ObjectProperty C} [P.IsTriangulated] {Q : ObjectProperty D} [Q.IsTriangulated]
    (hPQ : ∀ X : C, P X → Q (F.obj X)) :
    (thickAddSubgroup P).map (map F) ≤ thickAddSubgroup Q := by
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨X, hX, rfl⟩ := (mem_thickAddSubgroup_iff P x).1 hx
  exact (mem_thickAddSubgroup_iff Q _).2 ⟨F.obj X, hPQ X hX, (map_of F X).symm⟩

end Decategorification

end TauCeti.TriangulatedK0

end
