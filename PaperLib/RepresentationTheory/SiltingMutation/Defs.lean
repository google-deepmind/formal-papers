module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

/-!
# Additive Closure, Presilting, Silting, and Tilting Objects

This module develops the foundational categorical theory of additive closures
`TauCeti.additiveClosure`, presilting, pretilting, silting, and tilting objects in pretriangulated
and triangulated categories, full-subcategory transfer along fully faithful additive and
shift-commuting functors, symmetric Hom-duality criteria equating silting and tilting, and the full
faithfulness and pretilting shift-orthogonality of single-degree complexes in the homotopy
category.

## Main declarations

* `CategoryTheory.Functor.finrank_hom_eq`: preservation of Hom-space vector-space dimension along
  any fully faithful scalar-linear additive functor over a division ring.
* `TauCeti.additiveClosure_zero`, `TauCeti.instContainsZeroAdditiveClosure`,
  `TauCeti.additiveClosure_biprod`, `TauCeti.additiveClosure_biproduct_of_finite`,
  `TauCeti.hom_eq_zero_of_additiveClosure_right`, `TauCeti.hom_eq_zero_of_additiveClosure_left`,
  `TauCeti.additiveClosure_mono`, `TauCeti.additiveClosure_shift`,
  `TauCeti.additiveClosure_le_triangEnvelope`, `TauCeti.additiveClosure_map_iff`: closure,
  vanishing, monotonicity, shift, triangulated-envelope, and fully faithful transfer properties for
  `TauCeti.additiveClosure`.
* `ModuleCat.not_isZero_int`, `ModuleCat.not_isZero_int_biprod`,
  `ModuleCat.isEmpty_iso_int_biprod`, `ModuleCat.hom_zmod_two_int_eq_zero`,
  `TauCeti.additiveClosure_int_biprod`, `TauCeti.not_additiveClosure_zero_int`,
  `TauCeti.exists_nontrivial_additiveClosure`, `TauCeti.exists_nontrivial_not_additiveClosure`:
  concrete `ModuleCat ℤ` propositions and nontrivial positive and negative witnesses for
  `TauCeti.additiveClosure`.
* `CategoryTheory.Triangulated.IsPresilting`, `CategoryTheory.Triangulated.IsPretilting`,
  `CategoryTheory.Triangulated.IsSilting`, `CategoryTheory.Triangulated.IsTilting`: presilting,
  pretilting, silting, and tilting objects in categories with `ℤ`-shifts and pretriangulated
  categories, together with retract, isomorphism, and binary-biproduct characterizations
  (`CategoryTheory.Triangulated.isPresilting_biprod_iff`,
  `CategoryTheory.Triangulated.isPretilting_biprod_iff`).
* `CategoryTheory.Triangulated.isPresilting_map_iff`,
  `CategoryTheory.Triangulated.isPretilting_map_iff`,
  `CategoryTheory.Triangulated.isClassicalGenerator_singleton_fullSubcategory_iff`,
  `CategoryTheory.Triangulated.isSilting_fullSubcategory_iff`,
  `CategoryTheory.Triangulated.isTilting_fullSubcategory_iff`: functorial and full-subcategory
  transfer of presilting, pretilting, classical generation, silting, and tilting.
* `CategoryTheory.Triangulated.isPretilting_iff_isPresilting_of_subsingleton_hom_symm`,
  `CategoryTheory.Triangulated.isTilting_iff_isSilting_of_subsingleton_hom_symm`,
  `CategoryTheory.Triangulated.isPretilting_iff_isPresilting_of_linearEquiv_dual`,
  `CategoryTheory.Triangulated.isTilting_iff_isSilting_of_linearEquiv_dual`: coincidence of
  pretilting with presilting and tilting with silting under symmetric Hom-vanishing or linear
  Hom-duality.
* `HomotopyCategory.not_isZero_single_int`,
  `CategoryTheory.Triangulated.isTilting_single_int_zero_triangEnvelope`,
  `CategoryTheory.Triangulated.not_isPresilting_single_int_biprod_shift`,
  `CategoryTheory.Triangulated.exists_nontrivial_isTilting`,
  `CategoryTheory.Triangulated.exists_nontrivial_isSilting`,
  `CategoryTheory.Triangulated.exists_nontrivial_isPresilting`,
  `CategoryTheory.Triangulated.exists_nontrivial_isPretilting`,
  `CategoryTheory.Triangulated.exists_nontrivial_not_isPresilting`,
  `CategoryTheory.Triangulated.exists_nontrivial_not_isPretilting`,
  `CategoryTheory.Triangulated.exists_nontrivial_not_isSilting`,
  `CategoryTheory.Triangulated.exists_nontrivial_not_isTilting`: concrete `K(Mod-ℤ)` tilting and
  non-presilting propositions and nontrivial witnesses in triangulated categories.
* `HomotopyCategory.singleFunctor_map_surjective`,
  `HomotopyCategory.singleFunctor_map_injective`,
  `HomotopyCategory.singleFunctorFullyFaithful`,
  `HomotopyCategory.instFullSingleFunctor`, `HomotopyCategory.instFaithfulSingleFunctor`,
  `HomotopyCategory.isPretilting_singleFunctor_obj`,
  `HomotopyCategory.isPresilting_singleFunctor_obj`: full faithfulness and pretilting/presilting
  shift-orthogonality of `HomotopyCategory.singleFunctor`.
-/

@[expose] public section

section SharedRetractHelper

open CategoryTheory

private noncomputable def retractOfFullyFaithful {C D : Type*} [Category* C] [Category* D]
    (ι : D ⥤ C) [ι.Full] [ι.Faithful] {X Y : D} (r : Retract (ι.obj X) (ι.obj Y)) :
    Retract X Y where
  i := ι.preimage r.i
  r := ι.preimage r.r
  retract := ι.map_injective (by simp [r.retract])

end SharedRetractHelper

namespace CategoryTheory.Functor

/-- Along any fully faithful `K`-linear additive functor over a division ring `K`, morphism spaces
have equal `K`-dimension (`Module.finrank K (ι.obj X ⟶ ι.obj Y) = Module.finrank K (X ⟶ Y)`). -/
theorem finrank_hom_eq (K : Type*) [DivisionRing K]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear K C] [CategoryTheory.Linear K D]
    (ι : D ⥤ C) [ι.Additive] [ι.Linear K] [ι.Full] [ι.Faithful] (X Y : D) :
    Module.finrank K (ι.obj X ⟶ ι.obj Y) = Module.finrank K (X ⟶ Y) :=
  (ι.homLinearEquiv K X Y).symm.finrank_eq

end CategoryTheory.Functor

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

/-- Any zero object belongs to `TauCeti.additiveClosure M`. -/
theorem additiveClosure_zero {M Z : C} (hZ : IsZero Z) : additiveClosure M Z :=
  additiveClosure_iff.mpr ⟨0, ⟨hZ.retract _⟩⟩

/-- `TauCeti.additiveClosure M` contains a zero object when `C` has a zero object. -/
instance instContainsZeroAdditiveClosure [HasZeroObject C] (M : C) :
    (additiveClosure M).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, additiveClosure_zero (isZero_zero C)⟩

/-- Binary biproducts preserve membership in `TauCeti.additiveClosure M`. -/
theorem additiveClosure_biprod {M X Y : C} [HasBinaryBiproduct X Y]
    (hX : additiveClosure M X) (hY : additiveClosure M Y) : additiveClosure M (X ⊞ Y) :=
  (additiveClosure M).prop_biprod_of_isClosedUnderBinaryProducts hX hY

/-- Finite biproducts preserve membership in `TauCeti.additiveClosure M`. -/
theorem additiveClosure_biproduct_of_finite {M : C} {J : Type*} [Finite J] (F : J → C)
    (hF : ∀ j : J, additiveClosure M (F j)) : additiveClosure M (⨁ F) :=
  (additiveClosure M).prop_of_isLimit (biproduct.isLimit F) fun ⟨j⟩ ↦ hF j

/-- If every morphism `A ⟶ M` vanishes and `W` lies in `TauCeti.additiveClosure M`, then every
morphism `A ⟶ W` vanishes. -/
theorem hom_eq_zero_of_additiveClosure_right {M A W : C} (hW : additiveClosure M W)
    (h0 : ∀ f : A ⟶ M, f = 0) (g : A ⟶ W) : g = 0 := by
  obtain ⟨m, ⟨r⟩⟩ := additiveClosure_iff.mp hW
  have hgm : g ≫ r.i = 0 := biproduct.hom_ext _ _ fun _ ↦ (h0 _).trans zero_comp.symm
  rw [← Category.comp_id g, ← r.retract, ← Category.assoc, hgm, zero_comp]

/-- If every morphism `M ⟶ B` vanishes and `W` lies in `TauCeti.additiveClosure M`, then every
morphism `W ⟶ B` vanishes. -/
theorem hom_eq_zero_of_additiveClosure_left {M W B : C} (hW : additiveClosure M W)
    (h0 : ∀ f : M ⟶ B, f = 0) (g : W ⟶ B) : g = 0 := by
  obtain ⟨m, ⟨r⟩⟩ := additiveClosure_iff.mp hW
  have hgm : r.r ≫ g = 0 := biproduct.hom_ext' _ _ fun _ ↦ (h0 _).trans comp_zero.symm
  rw [← Category.id_comp g, ← r.retract, Category.assoc, hgm, comp_zero]

/-- Monotonicity of `TauCeti.additiveClosure` with respect to generator membership. -/
theorem additiveClosure_mono {M₁ M₂ : C} (h : additiveClosure M₂ M₁) :
    additiveClosure M₁ ≤ additiveClosure M₂ :=
  additiveClosure_le_iff.mpr h

/-- Additive shift functors map `TauCeti.additiveClosure M` into
`TauCeti.additiveClosure (M⟦n⟧)`. -/
theorem additiveClosure_shift [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {M X : C}
    (hX : additiveClosure M X) (n : ℤ) : additiveClosure (M⟦n⟧) (X⟦n⟧) := by
  obtain ⟨k, ⟨r⟩⟩ := additiveClosure_iff.mp hX
  exact additiveClosure_iff.mpr ⟨k, ⟨(r.map (shiftFunctor C n)).trans
    ((shiftFunctor C n).mapBiproduct (fun _ : Fin k ↦ M)).retract⟩⟩

end Preadditive

/-- In a triangulated category with finite biproducts, if `M` belongs to the triangulated envelope
of a nonempty object property `P`, then `TauCeti.additiveClosure M ≤ P.triangEnvelope`. -/
theorem additiveClosure_le_triangEnvelope {C : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C]
    [Pretriangulated C] [IsTriangulated C] {P : ObjectProperty C} [P.Nonempty] {M : C}
    (hM : P.triangEnvelope M) : additiveClosure M ≤ P.triangEnvelope :=
  additiveClosure_le_iff.mpr hM

/-- Membership in `TauCeti.additiveClosure` is preserved and reflected by any fully faithful
additive functor between preadditive categories with finite biproducts. -/
theorem additiveClosure_map_iff {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (ι : D ⥤ C) [ι.Full] [ι.Faithful] [ι.Additive] (M X : D) :
    additiveClosure (ι.obj M) (ι.obj X) ↔ additiveClosure M X := by
  constructor
  · intro h
    obtain ⟨m, ⟨r⟩⟩ := additiveClosure_iff.mp h
    let e : ι.obj (⨁ fun _ : Fin m ↦ M) ≅ ⨁ fun _ : Fin m ↦ ι.obj M :=
      ι.mapBiproduct (fun _ : Fin m ↦ M)
    exact additiveClosure_iff.mpr ⟨m, ⟨retractOfFullyFaithful ι (r.trans e.symm.retract)⟩⟩
  · intro h
    obtain ⟨m, ⟨r⟩⟩ := additiveClosure_iff.mp h
    let e : ι.obj (⨁ fun _ : Fin m ↦ M) ≅ ⨁ fun _ : Fin m ↦ ι.obj M :=
      ι.mapBiproduct (fun _ : Fin m ↦ M)
    exact additiveClosure_iff.mpr ⟨m, ⟨(r.map ι).trans e.retract⟩⟩

end TauCeti

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

section ShiftOrthogonalityDefs

variable {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroMorphisms C]

/-- An object `T` of a category with `ℤ`-shift and zero morphisms is *presilting* if
`Hom(T, T⟦n⟧) = 0` for every positive integer `n > 0`. -/
def IsPresilting (T : C) : Prop :=
  ∀ (n : ℤ), 0 < n → ∀ (f : T ⟶ T⟦n⟧), f = 0

/-- Propositional equality unfolding `CategoryTheory.Triangulated.IsPresilting`. -/
lemma isPresilting_def (T : C) :
    IsPresilting T = ∀ (n : ℤ), 0 < n → ∀ (f : T ⟶ T⟦n⟧), f = 0 := rfl

/-- An object `T` is presilting if and only if every morphism `T ⟶ T⟦n⟧` vanishes for `n > 0`. -/
@[simp, grind =]
lemma isPresilting_iff (T : C) :
    IsPresilting T ↔ ∀ (n : ℤ), 0 < n → ∀ (f : T ⟶ T⟦n⟧), f = 0 := Iff.rfl

/-- An object `T` of a category with `ℤ`-shift and zero morphisms is *pretilting* if
`Hom(T, T⟦n⟧) = 0` for every nonzero integer `n ≠ 0`. -/
def IsPretilting (T : C) : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ (f : T ⟶ T⟦n⟧), f = 0

/-- Propositional equality unfolding `CategoryTheory.Triangulated.IsPretilting`. -/
lemma isPretilting_def (T : C) :
    IsPretilting T = ∀ (n : ℤ), n ≠ 0 → ∀ (f : T ⟶ T⟦n⟧), f = 0 := rfl

/-- An object `T` is pretilting if and only if every morphism `T ⟶ T⟦n⟧` vanishes for `n ≠ 0`. -/
@[simp, grind =]
lemma isPretilting_iff (T : C) :
    IsPretilting T ↔ ∀ (n : ℤ), n ≠ 0 → ∀ (f : T ⟶ T⟦n⟧), f = 0 := Iff.rfl

/-- Every pretilting object is presilting. -/
theorem IsPretilting.isPresilting {T : C} (h : IsPretilting T) : IsPresilting T :=
  fun n hn ↦ h n (ne_of_gt hn)

private lemma hom_shift_eq_zero_of_retract {X T : C} (r : Retract X T) {n : ℤ}
    (hT : ∀ g : T ⟶ T⟦n⟧, g = 0) (f : X ⟶ X⟦n⟧) : f = 0 := by
  have hmid : r.r ≫ f ≫ r.i⟦n⟧' = 0 := hT (r.r ≫ f ≫ r.i⟦n⟧')
  calc
    f = 𝟙 X ≫ f ≫ 𝟙 (X⟦n⟧) := by simp
    _ = r.i ≫ (r.r ≫ f ≫ r.i⟦n⟧') ≫ r.r⟦n⟧' := by
      rw [← r.retract, ← Functor.map_id, ← r.retract, Functor.map_comp]
      simp only [Category.assoc]
    _ = 0 := by rw [hmid, zero_comp, comp_zero]

/-- Any retract of a presilting object is presilting. -/
theorem IsPresilting.of_retract {X T : C} (r : Retract X T) (hT : IsPresilting T) :
    IsPresilting X :=
  fun n hn f ↦ hom_shift_eq_zero_of_retract r (hT n hn) f

/-- Any retract of a pretilting object is pretilting. -/
theorem IsPretilting.of_retract {X T : C} (r : Retract X T) (hT : IsPretilting T) :
    IsPretilting X :=
  fun n hn f ↦ hom_shift_eq_zero_of_retract r (hT n hn) f

/-- `IsPresilting` is invariant under isomorphism. -/
theorem isPresilting_iff_of_iso {X Y : C} (e : X ≅ Y) : IsPresilting X ↔ IsPresilting Y :=
  ⟨IsPresilting.of_retract e.symm.retract, IsPresilting.of_retract e.retract⟩

/-- `IsPretilting` is invariant under isomorphism. -/
theorem isPretilting_iff_of_iso {X Y : C} (e : X ≅ Y) : IsPretilting X ↔ IsPretilting Y :=
  ⟨IsPretilting.of_retract e.symm.retract, IsPretilting.of_retract e.retract⟩

end ShiftOrthogonalityDefs

section ShiftOrthogonalityBiprod

private lemma biprod_shift_proj_eq_zero {C : Type*} [Category* C] [HasShift C ℤ]
    [HasZeroMorphisms C] {A B X Y : C} [HasBinaryBiproduct X Y] {n : ℤ}
    (p : X ⊞ Y ⟶ A) (i : B ⟶ X ⊞ Y) (f : A ⟶ B⟦n⟧)
    (hp : ∃ j : A ⟶ X ⊞ Y, j ≫ p = 𝟙 A) (hi : ∃ q : X ⊞ Y ⟶ B, i ≫ q = 𝟙 B)
    (hf : p ≫ f ≫ i⟦n⟧' = 0) : f = 0 := by
  obtain ⟨j, hj⟩ := hp
  obtain ⟨q, hq⟩ := hi
  calc
    f = (j ≫ p) ≫ f ≫ (i ≫ q)⟦n⟧' := by simp [hj, hq]
    _ = j ≫ (p ≫ f ≫ i⟦n⟧') ≫ q⟦n⟧' := by
      rw [CategoryTheory.Functor.map_comp]
      simp only [Category.assoc]
    _ = 0 := by rw [hf, zero_comp, comp_zero]

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

private lemma comp_shift_biprod_eq_zero {A X Y : C} [HasBinaryBiproduct X Y] {n : ℤ}
    (g : A ⟶ (X ⊞ Y)⟦n⟧) (hX : g ≫ (biprod.fst : X ⊞ Y ⟶ X)⟦n⟧' = 0)
    (hY : g ≫ (biprod.snd : X ⊞ Y ⟶ Y)⟦n⟧' = 0) : g = 0 := by
  have htot : (biprod.fst : X ⊞ Y ⟶ X)⟦n⟧' ≫ (biprod.inl : X ⟶ X ⊞ Y)⟦n⟧' +
      (biprod.snd : X ⊞ Y ⟶ Y)⟦n⟧' ≫ (biprod.inr : Y ⟶ X ⊞ Y)⟦n⟧' = 𝟙 ((X ⊞ Y)⟦n⟧) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total, Functor.map_id]
  rw [← Category.comp_id g, ← htot, Preadditive.comp_add, ← Category.assoc g, ← Category.assoc g,
    hX, hY, zero_comp, zero_comp, add_zero]

private lemma biprod_hom_shift_eq_zero {X Y : C} [HasBinaryBiproduct X Y] {n : ℤ}
    (f : X ⊞ Y ⟶ (X ⊞ Y)⟦n⟧)
    (hXX : biprod.inl ≫ f ≫ (biprod.fst : X ⊞ Y ⟶ X)⟦n⟧' = 0)
    (hXY : biprod.inl ≫ f ≫ (biprod.snd : X ⊞ Y ⟶ Y)⟦n⟧' = 0)
    (hYX : biprod.inr ≫ f ≫ (biprod.fst : X ⊞ Y ⟶ X)⟦n⟧' = 0)
    (hYY : biprod.inr ≫ f ≫ (biprod.snd : X ⊞ Y ⟶ Y)⟦n⟧' = 0) : f = 0 :=
  biprod.hom_ext' _ _
    ((comp_shift_biprod_eq_zero (biprod.inl ≫ f) (by simpa using hXX) (by simpa using hXY)).trans
      comp_zero.symm)
    ((comp_shift_biprod_eq_zero (biprod.inr ≫ f) (by simpa using hYX) (by simpa using hYY)).trans
      comp_zero.symm)

private lemma forall_biprod_hom_shift_eq_zero_iff (P : ℤ → Prop) (X Y : C)
    [HasBinaryBiproduct X Y] :
    (∀ n : ℤ, P n → ∀ f : X ⊞ Y ⟶ (X ⊞ Y)⟦n⟧, f = 0) ↔
      (∀ n : ℤ, P n → ∀ f : X ⟶ X⟦n⟧, f = 0) ∧
      (∀ n : ℤ, P n → ∀ f : Y ⟶ Y⟦n⟧, f = 0) ∧
      (∀ n : ℤ, P n → ∀ f : X ⟶ Y⟦n⟧, f = 0) ∧
      (∀ n : ℤ, P n → ∀ f : Y ⟶ X⟦n⟧, f = 0) := by
  constructor
  · intro h
    refine ⟨fun n hn f ↦
        biprod_shift_proj_eq_zero biprod.fst biprod.inl f ⟨biprod.inl, biprod.inl_fst⟩
          ⟨biprod.fst, biprod.inl_fst⟩ (h n hn _),
      fun n hn f ↦
        biprod_shift_proj_eq_zero biprod.snd biprod.inr f ⟨biprod.inr, biprod.inr_snd⟩
          ⟨biprod.snd, biprod.inr_snd⟩ (h n hn _),
      fun n hn f ↦
        biprod_shift_proj_eq_zero biprod.fst biprod.inr f ⟨biprod.inl, biprod.inl_fst⟩
          ⟨biprod.snd, biprod.inr_snd⟩ (h n hn _),
      fun n hn f ↦
        biprod_shift_proj_eq_zero biprod.snd biprod.inl f ⟨biprod.inr, biprod.inr_snd⟩
          ⟨biprod.fst, biprod.inl_fst⟩ (h n hn _)⟩
  · rintro ⟨hX, hY, hXY, hYX⟩ n hn f
    exact biprod_hom_shift_eq_zero f (hX n hn _) (hXY n hn _) (hYX n hn _) (hY n hn _)

/-- Characterization of `CategoryTheory.Triangulated.IsPresilting` on a binary biproduct
`X ⊞ Y`. -/
theorem isPresilting_biprod_iff (X Y : C) [HasBinaryBiproduct X Y] :
    IsPresilting (X ⊞ Y) ↔
      IsPresilting X ∧ IsPresilting Y ∧
        (∀ n : ℤ, 0 < n → ∀ f : X ⟶ Y⟦n⟧, f = 0) ∧
        (∀ n : ℤ, 0 < n → ∀ f : Y ⟶ X⟦n⟧, f = 0) :=
  forall_biprod_hom_shift_eq_zero_iff (0 < ·) X Y

/-- Characterization of `CategoryTheory.Triangulated.IsPretilting` on a binary biproduct
`X ⊞ Y`. -/
theorem isPretilting_biprod_iff (X Y : C) [HasBinaryBiproduct X Y] :
    IsPretilting (X ⊞ Y) ↔
      IsPretilting X ∧ IsPretilting Y ∧
        (∀ n : ℤ, n ≠ 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0) ∧
        (∀ n : ℤ, n ≠ 0 → ∀ f : Y ⟶ X⟦n⟧, f = 0) :=
  forall_biprod_hom_shift_eq_zero_iff (· ≠ 0) X Y

end ShiftOrthogonalityBiprod

section SiltingAndTiltingDefs

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object `T` of a pretriangulated category is *silting* if it is presilting and `{T}` is a
classical triangulated generator (`(ObjectProperty.singleton T).triangEnvelope = ⊤`). -/
def IsSilting (T : C) : Prop :=
  IsPresilting T ∧ (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator

/-- Propositional equality unfolding `CategoryTheory.Triangulated.IsSilting`. -/
lemma isSilting_def (T : C) :
    IsSilting T =
      (IsPresilting T ∧ (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator) := rfl

/-- An object `T` is silting if and only if it is presilting and `{T}` is a classical triangulated
generator. -/
@[simp, grind =]
lemma isSilting_iff (T : C) :
    IsSilting T ↔
      IsPresilting T ∧ (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator := Iff.rfl

/-- An object `T` of a pretriangulated category is *tilting* if it is pretilting and `{T}` is a
classical triangulated generator (`(ObjectProperty.singleton T).triangEnvelope = ⊤`). -/
def IsTilting (T : C) : Prop :=
  IsPretilting T ∧ (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator

/-- Propositional equality unfolding `CategoryTheory.Triangulated.IsTilting`. -/
lemma isTilting_def (T : C) :
    IsTilting T =
      (IsPretilting T ∧ (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator) := rfl

/-- An object `T` is tilting if and only if it is pretilting and `{T}` is a classical triangulated
generator. -/
@[simp, grind =]
lemma isTilting_iff (T : C) :
    IsTilting T ↔
      IsPretilting T ∧ (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator := Iff.rfl

/-- A silting object is presilting. -/
lemma IsSilting.isPresilting {T : C} (h : IsSilting T) : IsPresilting T := h.1

/-- A silting object generates the ambient category as a classical triangulated generator. -/
lemma IsSilting.generates {T : C} (h : IsSilting T) :
    (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator := h.2

/-- A tilting object is pretilting. -/
lemma IsTilting.isPretilting {T : C} (h : IsTilting T) : IsPretilting T := h.1

/-- A tilting object generates the ambient category as a classical triangulated generator. -/
lemma IsTilting.generates {T : C} (h : IsTilting T) :
    (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator := h.2

/-- Every tilting object is silting. -/
theorem IsTilting.isSilting {T : C} (h : IsTilting T) : IsSilting T :=
  ⟨h.1.isPresilting, h.2⟩

private lemma triangEnvelope_singleton_le_of_iso [IsTriangulated C] {X Y : C} (e : X ≅ Y) :
    (ObjectProperty.singleton X).triangEnvelope ≤
      (ObjectProperty.singleton Y).triangEnvelope := by
  rw [ObjectProperty.triangEnvelope_le_iff]
  intro Z hZ
  rw [ObjectProperty.singleton_iff] at hZ
  subst hZ
  exact (ObjectProperty.singleton Y).triangEnvelope.prop_of_iso e.symm
    ((ObjectProperty.singleton Y).le_triangEnvelope Y
      ((ObjectProperty.singleton_iff Y Y).mpr rfl))

/-- Isomorphic objects generate the same triangulated envelope. -/
theorem triangEnvelope_singleton_eq_of_iso [IsTriangulated C] {X Y : C} (e : X ≅ Y) :
    (ObjectProperty.singleton X).triangEnvelope =
      (ObjectProperty.singleton Y).triangEnvelope :=
  le_antisymm (triangEnvelope_singleton_le_of_iso e) (triangEnvelope_singleton_le_of_iso e.symm)

/-- `IsSilting` is invariant under isomorphism in a triangulated category. -/
theorem isSilting_iff_of_iso [IsTriangulated C] {X Y : C} (e : X ≅ Y) :
    IsSilting X ↔ IsSilting Y := by
  simp only [isSilting_iff, isPresilting_iff_of_iso e,
    ObjectProperty.isClassicalTriangulatedGenerator_iff, triangEnvelope_singleton_eq_of_iso e]

/-- `IsTilting` is invariant under isomorphism in a triangulated category. -/
theorem isTilting_iff_of_iso [IsTriangulated C] {X Y : C} (e : X ≅ Y) :
    IsTilting X ↔ IsTilting Y := by
  simp only [isTilting_iff, isPretilting_iff_of_iso e,
    ObjectProperty.isClassicalTriangulatedGenerator_iff, triangEnvelope_singleton_eq_of_iso e]

end SiltingAndTiltingDefs

section FunctorAndFullSubcategoryTransfer

private lemma forall_hom_shift_eq_zero_map_iff
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (ι : D ⥤ C)
    [ι.Full] [ι.Faithful] [ι.PreservesZeroMorphisms] [ι.CommShift ℤ]
    (P : ℤ → Prop) (X Y : D) :
    (∀ n : ℤ, P n → ∀ g : ι.obj X ⟶ (ι.obj Y)⟦n⟧, g = 0) ↔
      (∀ n : ℤ, P n → ∀ f : X ⟶ Y⟦n⟧, f = 0) := by
  constructor
  · intro h n hn f
    apply ι.map_injective
    rw [ι.map_zero, ← cancel_mono ((ι.commShiftIso n).hom.app Y), zero_comp]
    exact h n hn _
  · intro h n hn g
    rw [← cancel_mono ((ι.commShiftIso n).inv.app Y), zero_comp]
    rw [← ι.map_preimage (g ≫ (ι.commShiftIso n).inv.app Y),
      h n hn (ι.preimage (g ≫ (ι.commShiftIso n).inv.app Y)), ι.map_zero]

/-- `CategoryTheory.Triangulated.IsPresilting` is preserved and reflected by any fully faithful
zero-morphism-preserving functor commuting with `ℤ`-shifts. -/
theorem isPresilting_map_iff
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (ι : D ⥤ C)
    [ι.Full] [ι.Faithful] [ι.PreservesZeroMorphisms] [ι.CommShift ℤ] (T : D) :
    IsPresilting (ι.obj T) ↔ IsPresilting T :=
  forall_hom_shift_eq_zero_map_iff ι (0 < ·) T T

/-- `CategoryTheory.Triangulated.IsPretilting` is preserved and reflected by any fully faithful
zero-morphism-preserving functor commuting with `ℤ`-shifts. -/
theorem isPretilting_map_iff
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (ι : D ⥤ C)
    [ι.Full] [ι.Faithful] [ι.PreservesZeroMorphisms] [ι.CommShift ℤ] (T : D) :
    IsPretilting (ι.obj T) ↔ IsPretilting T :=
  forall_hom_shift_eq_zero_map_iff ι (· ≠ 0) T T

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- In a triangulated full subcategory `P` stable under retracts, `{T}` is a classical
triangulated generator of `P.FullSubcategory` if and only if `P` is contained in the triangulated
envelope of `{P.ι.obj T}` in `C`. -/
theorem isClassicalGenerator_singleton_fullSubcategory_iff
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts] (T : P.FullSubcategory) :
    (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator ↔
      P ≤ (ObjectProperty.singleton (P.ι.obj T)).triangEnvelope := by
  constructor
  · intro hGen X hX
    let E : ObjectProperty C := (ObjectProperty.singleton (P.ι.obj T)).triangEnvelope
    have : (ObjectProperty.singleton (P.ι.obj T)).Nonempty :=
      ⟨P.ι.obj T, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
    let Q : ObjectProperty P.FullSubcategory := E.inverseImage P.ι
    have : Q.IsStableUnderRetracts := ⟨fun r hY ↦ E.prop_of_retract (r.map P.ι) hY⟩
    have hTop : ⊤ ≤ Q := by
      rw [← hGen, ObjectProperty.triangEnvelope_le_iff]
      rintro Z hZ; rw [ObjectProperty.singleton_iff] at hZ; subst hZ
      exact (ObjectProperty.singleton (P.ι.obj T)).le_triangEnvelope _
        ((ObjectProperty.singleton_iff _ _).mpr rfl)
    exact hTop ⟨X, hX⟩ trivial
  · intro hLe
    let S : ObjectProperty P.FullSubcategory := (ObjectProperty.singleton T).triangEnvelope
    have : (ObjectProperty.singleton T).Nonempty := ⟨T, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
    have : (S.map P.ι).IsStableUnderRetracts :=
      { of_retract := fun {X Y} r ⟨y, hy, ⟨ey⟩⟩ ↦
          let x : P.FullSubcategory := ⟨X, P.prop_of_retract r (P.prop_of_iso ey y.property)⟩
          ⟨x, S.prop_of_retract (retractOfFullyFaithful P.ι (r.trans ey.symm.retract)) hy,
            ⟨Iso.refl X⟩⟩ }
    have hEnv : (ObjectProperty.singleton (P.ι.obj T)).triangEnvelope ≤ S.map P.ι :=
      (ObjectProperty.triangEnvelope_le_iff _).mpr fun Z hZ ↦ by
        rw [ObjectProperty.singleton_iff] at hZ; subst hZ
        exact ⟨T, (ObjectProperty.singleton T).le_triangEnvelope T
          ((ObjectProperty.singleton_iff _ _).mpr rfl), ⟨Iso.refl _⟩⟩
    rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
    intro x _
    rcases hEnv _ (hLe _ x.property) with ⟨y, hy, ⟨ey⟩⟩
    exact S.prop_of_iso (P.fullyFaithfulι.preimageIso ey) hy

/-- Characterization of `CategoryTheory.Triangulated.IsSilting` in a retract-stable triangulated
full subcategory `P.FullSubcategory`. -/
theorem isSilting_fullSubcategory_iff
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts] (T : P.FullSubcategory) :
    IsSilting T ↔
      IsPresilting (P.ι.obj T) ∧ P ≤ (ObjectProperty.singleton (P.ι.obj T)).triangEnvelope := by
  rw [isSilting_iff, isPresilting_map_iff P.ι,
    isClassicalGenerator_singleton_fullSubcategory_iff]

/-- Characterization of `CategoryTheory.Triangulated.IsTilting` in a retract-stable triangulated
full subcategory `P.FullSubcategory`. -/
theorem isTilting_fullSubcategory_iff
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts] (T : P.FullSubcategory) :
    IsTilting T ↔
      IsPretilting (P.ι.obj T) ∧ P ≤ (ObjectProperty.singleton (P.ι.obj T)).triangEnvelope := by
  rw [isTilting_iff, isPretilting_map_iff P.ι,
    isClassicalGenerator_singleton_fullSubcategory_iff]

end FunctorAndFullSubcategoryTransfer

section SymmetricHomDuality

/-- If vanishing of morphism spaces is symmetric (`Subsingleton (U ⟶ V) ↔ Subsingleton (V ⟶ U)`),
then `CategoryTheory.Triangulated.IsPretilting` and `CategoryTheory.Triangulated.IsPresilting`
coincide. -/
theorem isPretilting_iff_isPresilting_of_subsingleton_hom_symm
    {D : Type*} [Category* D] [HasShift D ℤ] [HasZeroMorphisms D]
    (hSym : ∀ U V : D, Subsingleton (U ⟶ V) ↔ Subsingleton (V ⟶ U)) (T : D) :
    IsPretilting T ↔ IsPresilting T := by
  refine ⟨IsPretilting.isPresilting, fun hPre n hn f ↦ ?_⟩
  by_cases hpos : 0 < n
  · exact hPre n hpos f
  · have hneg : 0 < -n := by omega
    have hSub1 : Subsingleton (T ⟶ T⟦-n⟧) :=
      ⟨fun u v ↦ (hPre (-n) hneg u).trans (hPre (-n) hneg v).symm⟩
    have : Subsingleton (T⟦-n⟧ ⟶ T) := (hSym T (T⟦-n⟧)).mp hSub1
    let e : (T⟦-n⟧)⟦n⟧ ≅ T := (shiftFunctorCompIsoId D (-n) n (by omega)).app T
    obtain ⟨g, hg⟩ := (shiftFunctor D n).map_surjective (e.hom ≫ f)
    have hef : e.hom ≫ f = 0 := by rw [← hg, Subsingleton.elim g 0, Functor.map_zero]
    rw [← e.inv_hom_id_assoc f, hef, comp_zero]

/-- In a pretriangulated category with symmetric Hom-vanishing,
`CategoryTheory.Triangulated.IsTilting` and `CategoryTheory.Triangulated.IsSilting` coincide. -/
theorem isTilting_iff_isSilting_of_subsingleton_hom_symm
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (hSym : ∀ U V : D, Subsingleton (U ⟶ V) ↔ Subsingleton (V ⟶ U)) (T : D) :
    IsTilting T ↔ IsSilting T := by
  rw [isTilting_iff, isSilting_iff, isPretilting_iff_isPresilting_of_subsingleton_hom_symm hSym]

private lemma subsingleton_hom_symm_of_linearEquiv_dual (K : Type*) [CommSemiring K]
    {D : Type*} [Category* D] [Preadditive D] [CategoryTheory.Linear K D]
    (hDual : ∀ U V : D, Nonempty ((U ⟶ V) ≃ₗ[K] Module.Dual K (V ⟶ U))) (U V : D) :
    Subsingleton (U ⟶ V) ↔ Subsingleton (V ⟶ U) := by
  have imp : ∀ A B : D, Subsingleton (A ⟶ B) → Subsingleton (B ⟶ A) := fun A B _ ↦ by
    obtain ⟨e⟩ := hDual B A
    have : Subsingleton (Module.Dual K (A ⟶ B)) :=
      ⟨fun φ ψ ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact e.toEquiv.subsingleton
  exact ⟨imp U V, imp V U⟩

/-- In a `K`-linear category admitting `K`-linear Hom-duality
`Hom(U, V) ≃ₗ[K] Module.Dual K (V ⟶ U)`, `CategoryTheory.Triangulated.IsPretilting` and
`CategoryTheory.Triangulated.IsPresilting` coincide. -/
theorem isPretilting_iff_isPresilting_of_linearEquiv_dual (K : Type*) [CommSemiring K]
    {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D] [CategoryTheory.Linear K D]
    (hDual : ∀ U V : D, Nonempty ((U ⟶ V) ≃ₗ[K] Module.Dual K (V ⟶ U))) (T : D) :
    IsPretilting T ↔ IsPresilting T :=
  isPretilting_iff_isPresilting_of_subsingleton_hom_symm
    (subsingleton_hom_symm_of_linearEquiv_dual K hDual) T

/-- In a `K`-linear pretriangulated category admitting `K`-linear Hom-duality
`Hom(U, V) ≃ₗ[K] Module.Dual K (V ⟶ U)`, `CategoryTheory.Triangulated.IsTilting` and
`CategoryTheory.Triangulated.IsSilting` coincide. -/
theorem isTilting_iff_isSilting_of_linearEquiv_dual (K : Type*) [CommSemiring K]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [CategoryTheory.Linear K D] [Pretriangulated D]
    (hDual : ∀ U V : D, Nonempty ((U ⟶ V) ≃ₗ[K] Module.Dual K (V ⟶ U))) (T : D) :
    IsTilting T ↔ IsSilting T :=
  isTilting_iff_isSilting_of_subsingleton_hom_symm
    (subsingleton_hom_symm_of_linearEquiv_dual K hDual) T

end SymmetricHomDuality

end CategoryTheory.Triangulated

namespace HomotopyCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- `HomotopyCategory.singleFunctor` is surjective on morphisms. -/
theorem singleFunctor_map_surjective (n : ℤ) {X Y : C}
    (φ : (HomotopyCategory.singleFunctor C n).obj X ⟶
      (HomotopyCategory.singleFunctor C n).obj Y) :
    ∃ f : X ⟶ Y, (HomotopyCategory.singleFunctor C n).map f = φ := by
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective φ
  obtain ⟨f, rfl⟩ := (CochainComplex.singleFunctor C n).map_surjective ψ
  exact ⟨f, rfl⟩

/-- `HomotopyCategory.singleFunctor` is injective on morphisms. -/
theorem singleFunctor_map_injective (n : ℤ) {X Y : C} :
    Function.Injective ((HomotopyCategory.singleFunctor C n).map (X := X) (Y := Y)) := by
  intro f g hfg
  have H := HomotopyCategory.homotopyOfEq _ _ hfg
  apply (CochainComplex.singleFunctor C n).map_injective
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : i = n
  · subst hi
    have hc := H.comm i
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (i - 1) i by simp),
      CochainComplex.singleFunctor_obj_d, CochainComplex.singleFunctor_obj_d,
      zero_comp, comp_zero, add_zero, zero_add] at hc
    exact hc
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n X i hi).eq_of_src _ _

variable (C) in
/-- `HomotopyCategory.singleFunctor` is fully faithful. -/
noncomputable def singleFunctorFullyFaithful (n : ℤ) :
    (HomotopyCategory.singleFunctor C n).FullyFaithful where
  preimage φ := (HomotopyCategory.singleFunctor_map_surjective n φ).choose
  map_preimage φ := (HomotopyCategory.singleFunctor_map_surjective n φ).choose_spec
  preimage_map f := HomotopyCategory.singleFunctor_map_injective n
    ((HomotopyCategory.singleFunctor_map_surjective n
      ((HomotopyCategory.singleFunctor C n).map f)).choose_spec)

variable (C) in
/-- The preimage of a morphism `φ` under `HomotopyCategory.singleFunctorFullyFaithful C n` is the
witness chosen from `HomotopyCategory.singleFunctor_map_surjective`. -/
@[simp]
lemma singleFunctorFullyFaithful_preimage (n : ℤ) {X Y : C}
    (φ : (HomotopyCategory.singleFunctor C n).obj X ⟶
      (HomotopyCategory.singleFunctor C n).obj Y) :
    (HomotopyCategory.singleFunctorFullyFaithful C n).preimage φ =
      (HomotopyCategory.singleFunctor_map_surjective n φ).choose := rfl

variable (C) in
/-- Definitional unfolding of `HomotopyCategory.singleFunctorFullyFaithful`. -/
lemma singleFunctorFullyFaithful_def (n : ℤ) :
    HomotopyCategory.singleFunctorFullyFaithful C n =
      { preimage := fun φ ↦ (HomotopyCategory.singleFunctor_map_surjective n φ).choose
        map_preimage := fun φ ↦ (HomotopyCategory.singleFunctor_map_surjective n φ).choose_spec
        preimage_map := fun f ↦ HomotopyCategory.singleFunctor_map_injective n
          ((HomotopyCategory.singleFunctor_map_surjective n
            ((HomotopyCategory.singleFunctor C n).map f)).choose_spec) } := rfl

/-- `HomotopyCategory.singleFunctor` is a full functor. -/
instance instFullSingleFunctor (n : ℤ) : (HomotopyCategory.singleFunctor C n).Full :=
  (HomotopyCategory.singleFunctorFullyFaithful C n).full

/-- `HomotopyCategory.singleFunctor` is a faithful functor. -/
instance instFaithfulSingleFunctor (n : ℤ) : (HomotopyCategory.singleFunctor C n).Faithful :=
  (HomotopyCategory.singleFunctorFullyFaithful C n).faithful

/-- Every single-degree object `(HomotopyCategory.singleFunctor C n).obj X` in the homotopy
category is pretilting. -/
theorem isPretilting_singleFunctor_obj (X : C) (n : ℤ) :
    IsPretilting ((HomotopyCategory.singleFunctor C n).obj X) := by
  intro m hm φ
  let e : ((HomotopyCategory.singleFunctor C n).obj X)⟦m⟧ ≅
      (HomotopyCategory.singleFunctor C (n - m)).obj X :=
    ((HomotopyCategory.singleFunctors C).shiftIso m (n - m) n (by omega)).app X
  have h1 : φ ≫ e.hom = 0 := by
    obtain ⟨ψ, hψ⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective (φ ≫ e.hom)
    have hψ0 : ψ = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
      by_cases hi : i = n
      · subst hi
        exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) (i - m) X i (by omega)).eq_of_tgt _ _
      · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n X i hi).eq_of_src _ _
    exact hψ.symm.trans ((congrArg (HomotopyCategory.quotient C (.up ℤ)).map hψ0).trans
      ((HomotopyCategory.quotient C (.up ℤ)).map_zero _ _))
  rw [← Category.comp_id φ, ← e.hom_inv_id, ← Category.assoc, h1, zero_comp]

/-- Every single-degree object `(HomotopyCategory.singleFunctor C n).obj X` in the homotopy
category is presilting. -/
theorem isPresilting_singleFunctor_obj (X : C) (n : ℤ) :
    IsPresilting ((HomotopyCategory.singleFunctor C n).obj X) :=
  (HomotopyCategory.isPretilting_singleFunctor_obj X n).isPresilting

end HomotopyCategory

section NonVacuityWitnesses

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

private lemma not_isZero_of_biprod_left {C : Type*} [Category* C] [Preadditive C]
    {A B : C} [HasBinaryBiproduct A B] (hA : ¬ IsZero A) : ¬ IsZero (A ⊞ B) := fun h0 ↦
  hA ((IsZero.iff_id_eq_zero A).mpr (by
    simpa using biprod.inl ≫= h0.eq_of_src (𝟙 (A ⊞ B)) 0 =≫ biprod.fst))

namespace ModuleCat

/-- The regular `ℤ`-module `ℤ` in `ModuleCat.{0} ℤ` is nonzero. -/
theorem not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h0 ↦
  one_ne_zero (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
    (h0.eq_of_src (𝟙 (ModuleCat.of ℤ ℤ)) 0)) 1)

/-- The binary biproduct `ℤ ⊞ ℤ` in `ModuleCat.{0} ℤ` is nonzero. -/
theorem not_isZero_int_biprod : ¬ IsZero ((ModuleCat.of ℤ ℤ) ⊞ (ModuleCat.of ℤ ℤ)) :=
  not_isZero_of_biprod_left not_isZero_int

/-- The `ℤ`-modules `ℤ` and `ℤ ⊞ ℤ` are non-isomorphic in `ModuleCat.{0} ℤ`. -/
theorem isEmpty_iso_int_biprod :
    IsEmpty (ModuleCat.of ℤ ℤ ≅ (ModuleCat.of ℤ ℤ) ⊞ (ModuleCat.of ℤ ℤ)) :=
  ⟨fun e ↦ by
    let Q := ModuleCat.of ℤ ℤ
    have hcomm : ∀ f g : Q ⟶ Q, f ≫ g = g ≫ f := fun f g ↦
      ModuleCat.hom_ext (LinearMap.ext_ring (by
        change g.hom (f.hom 1) = f.hom (g.hom 1)
        have hf := f.hom.map_smul (g.hom 1) 1
        have hg := g.hom.map_smul (f.hom 1) 1
        simp only [smul_eq_mul, mul_one] at hf hg
        rw [hg, hf, mul_comm]))
    have hc : ∀ f g : Q ⊞ Q ⟶ Q ⊞ Q, f ≫ g = g ≫ f := fun f g ↦ by
      rw [← cancel_epi e.hom, ← cancel_mono e.inv]
      calc
        e.hom ≫ (f ≫ g) ≫ e.inv = (e.hom ≫ f ≫ e.inv) ≫ (e.hom ≫ g ≫ e.inv) := by simp
        _ = (e.hom ≫ g ≫ e.inv) ≫ (e.hom ≫ f ≫ e.inv) := hcomm _ _
        _ = e.hom ≫ (g ≫ f) ≫ e.inv := by simp
    have heq := biprod.inl ≫= hc (biprod.fst ≫ biprod.inr) (biprod.snd ≫ biprod.inl) =≫ biprod.fst
    simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_snd_assoc, biprod.inl_fst,
      biprod.inr_fst, comp_zero] at heq
    exact not_isZero_int ((IsZero.iff_id_eq_zero Q).mpr heq)⟩

/-- Every `ℤ`-linear homomorphism `ZMod 2 ⟶ ℤ` vanishes because `ℤ` is torsion-free. -/
theorem hom_zmod_two_int_eq_zero (f : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ ℤ) : f = 0 := by
  ext x
  have h2 : (2 : ℤ) • f.hom x = 0 := by
    rw [← f.hom.map_smul, two_zsmul, CharTwo.add_self_eq_zero, map_zero]
  simp only [zsmul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

end ModuleCat

private lemma nontrivial_moduleCat_int : Nontrivial (ModuleCat.{0} ℤ) :=
  ⟨⟨0, ModuleCat.of ℤ ℤ, fun h ↦ ModuleCat.not_isZero_int (h ▸ isZero_zero _)⟩⟩

private lemma isEmpty_iso_int_zmod_two :
    IsEmpty (ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ (ZMod 2)) :=
  ⟨fun e ↦ mt ModuleCat.isZero_iff_subsingleton.mp (not_subsingleton _)
    ((IsZero.iff_id_eq_zero _).mpr
      (by simpa using ModuleCat.hom_zmod_two_int_eq_zero e.inv =≫ e.hom))⟩

namespace TauCeti

/-- In `ModuleCat.{0} ℤ`, `ℤ ⊞ ℤ` belongs to `TauCeti.additiveClosure ℤ`. -/
theorem additiveClosure_int_biprod :
    additiveClosure (ModuleCat.of ℤ ℤ) ((ModuleCat.of ℤ ℤ) ⊞ (ModuleCat.of ℤ ℤ)) :=
  additiveClosure_biprod (additiveClosure_self _) (additiveClosure_self _)

/-- In `ModuleCat.{0} ℤ`, `ℤ` does not belong to `TauCeti.additiveClosure 0`. -/
theorem not_additiveClosure_zero_int :
    ¬ additiveClosure (0 : ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) := fun h ↦
  ModuleCat.not_isZero_int ((IsZero.iff_id_eq_zero _).mpr
    (hom_eq_zero_of_additiveClosure_right h (fun f ↦ (isZero_zero _).eq_of_tgt f 0) (𝟙 _)))

/-- Nontrivial positive witness for `TauCeti.additiveClosure` on `ModuleCat ℤ` with non-isomorphic
nonzero objects `M` and `X`. -/
theorem exists_nontrivial_additiveClosure :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Preadditive C) (_ : HasFiniteBiproducts C)
      (_ : Nontrivial C) (M X : C),
      M ≠ X ∧ IsEmpty (M ≅ X) ∧ ¬ IsZero M ∧ ¬ IsZero X ∧ additiveClosure M X :=
  ⟨ModuleCat.{0} ℤ, inferInstance, inferInstance, inferInstance, nontrivial_moduleCat_int,
    ModuleCat.of ℤ ℤ, (ModuleCat.of ℤ ℤ) ⊞ (ModuleCat.of ℤ ℤ),
    fun h ↦ ModuleCat.isEmpty_iso_int_biprod.false (eqToIso h),
    ModuleCat.isEmpty_iso_int_biprod, ModuleCat.not_isZero_int, ModuleCat.not_isZero_int_biprod,
    additiveClosure_int_biprod⟩

/-- Nontrivial negative witness for `TauCeti.additiveClosure` on `ModuleCat ℤ` with non-isomorphic
nonzero objects `M` and `X`. -/
theorem exists_nontrivial_not_additiveClosure :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Preadditive C) (_ : HasFiniteBiproducts C)
      (_ : Nontrivial C) (M X : C),
      M ≠ X ∧ IsEmpty (M ≅ X) ∧ ¬ IsZero M ∧ ¬ IsZero X ∧ ¬ additiveClosure M X :=
  ⟨ModuleCat.{0} ℤ, inferInstance, inferInstance, inferInstance, nontrivial_moduleCat_int,
    ModuleCat.of ℤ ℤ, ModuleCat.of ℤ (ZMod 2),
    fun h ↦ isEmpty_iso_int_zmod_two.false (eqToIso h), isEmpty_iso_int_zmod_two,
    ModuleCat.not_isZero_int, mt ModuleCat.isZero_iff_subsingleton.mp (not_subsingleton _),
    fun h ↦ mt ModuleCat.isZero_iff_subsingleton.mp (not_subsingleton _)
      ((IsZero.iff_id_eq_zero _).mpr
        (hom_eq_zero_of_additiveClosure_right h ModuleCat.hom_zmod_two_int_eq_zero (𝟙 _)))⟩

end TauCeti

namespace HomotopyCategory

/-- For every `n : ℤ`, the single-degree complex `ℤ[n]` in `HomotopyCategory (ModuleCat.{0} ℤ)` is
nonzero. -/
theorem not_isZero_single_int (n : ℤ) :
    ¬ IsZero ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)) :=
  fun hz ↦ by
    have hid := hz.eq_of_src (𝟙 _) 0
    rw [← (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) n).map_id,
      ← (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) n).map_zero] at hid
    exact ModuleCat.not_isZero_int ((IsZero.iff_id_eq_zero _).mpr
      (HomotopyCategory.singleFunctor_map_injective n hid))

end HomotopyCategory

namespace CategoryTheory.Triangulated

/-- In `K(Mod-ℤ)`, `ℤ[0]` is a nonzero tilting object of the nontrivial triangulated full
subcategory `thick(ℤ[0])`. -/
theorem isTilting_single_int_zero_triangEnvelope :
    let R0 := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
    let P : ObjectProperty (HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)) :=
      (ObjectProperty.singleton R0).triangEnvelope
    have : (ObjectProperty.singleton R0).Nonempty :=
      ⟨R0, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
    let T : P.FullSubcategory :=
      ⟨R0, (ObjectProperty.singleton R0).le_triangEnvelope _
        ((ObjectProperty.singleton_iff _ _).mpr rfl)⟩
    Nontrivial P.FullSubcategory ∧ ¬ IsZero T ∧ IsTilting T := by
  let R0 := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  let P : ObjectProperty (HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)) :=
    (ObjectProperty.singleton R0).triangEnvelope
  have : (ObjectProperty.singleton R0).Nonempty := ⟨R0, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  let T : P.FullSubcategory :=
    ⟨R0, (ObjectProperty.singleton R0).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl)⟩
  have hT0 : ¬ IsZero T := fun hz ↦ HomotopyCategory.not_isZero_single_int 0 (P.ι.map_isZero hz)
  exact ⟨⟨⟨0, T, fun h ↦ hT0 (h ▸ isZero_zero _)⟩⟩, hT0,
    (isTilting_fullSubcategory_iff P T).mpr
      ⟨HomotopyCategory.isPretilting_singleFunctor_obj _ 0, le_rfl⟩⟩

/-- In `K(Mod-ℤ)`, the object `ℤ[0] ⊞ ℤ[0]⟦-1⟧` is nonzero and not presilting. -/
theorem not_isPresilting_single_int_biprod_shift :
    let R0 := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
    ¬ IsZero (R0 ⊞ (R0⟦(-1 : ℤ)⟧)) ∧ ¬ IsPresilting (R0 ⊞ (R0⟦(-1 : ℤ)⟧)) := by
  let R0 := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  refine ⟨not_isZero_of_biprod_left (HomotopyCategory.not_isZero_single_int 0), fun hPre ↦ ?_⟩
  let e : R0 ≅ (R0⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    ((shiftFunctorCompIsoId _ (-1 : ℤ) (1 : ℤ) (by omega)).app R0).symm
  have hXY : e.hom = 0 := ((isPresilting_biprod_iff _ _).mp hPre).2.2.1 1 (by omega) e.hom
  exact HomotopyCategory.not_isZero_single_int 0
    ((IsZero.iff_id_eq_zero _).mpr (by rw [← e.hom_inv_id, hXY, zero_comp]))

/-- Nontrivial positive witness for `CategoryTheory.Triangulated.IsTilting` in a nontrivial
triangulated category. -/
theorem exists_nontrivial_isTilting :
    ∃ (D : Type 1) (_ : LargeCategory D) (_ : HasZeroObject D) (_ : HasShift D ℤ)
      (_ : Preadditive D) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D)
      (_ : IsTriangulated D) (_ : Nontrivial D) (T : D),
      ¬ IsZero T ∧ IsTilting T := by
  let R0 := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  have : (ObjectProperty.singleton R0).Nonempty := ⟨R0, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  obtain ⟨hNt, hT0, hTilt⟩ := isTilting_single_int_zero_triangEnvelope
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hNt, _, hT0, hTilt⟩

/-- Nontrivial positive witness for `CategoryTheory.Triangulated.IsSilting` in a nontrivial
triangulated category. -/
theorem exists_nontrivial_isSilting :
    ∃ (D : Type 1) (_ : LargeCategory D) (_ : HasZeroObject D) (_ : HasShift D ℤ)
      (_ : Preadditive D) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D)
      (_ : IsTriangulated D) (_ : Nontrivial D) (T : D),
      ¬ IsZero T ∧ IsSilting T := by
  obtain ⟨D, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hTilt⟩ := exists_nontrivial_isTilting
  exact ⟨D, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hTilt.isSilting⟩

/-- Nontrivial positive witness for `CategoryTheory.Triangulated.IsPresilting` in a nontrivial
triangulated category. -/
theorem exists_nontrivial_isPresilting :
    ∃ (D : Type 1) (_ : LargeCategory D) (_ : HasZeroObject D) (_ : HasShift D ℤ)
      (_ : Preadditive D) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D)
      (_ : IsTriangulated D) (_ : Nontrivial D) (T : D),
      ¬ IsZero T ∧ IsPresilting T := by
  obtain ⟨D, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hTilt⟩ := exists_nontrivial_isTilting
  exact ⟨D, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hTilt.isSilting.isPresilting⟩

/-- Nontrivial positive witness for `CategoryTheory.Triangulated.IsPretilting` in a nontrivial
triangulated category. -/
theorem exists_nontrivial_isPretilting :
    ∃ (D : Type 1) (_ : LargeCategory D) (_ : HasZeroObject D) (_ : HasShift D ℤ)
      (_ : Preadditive D) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D)
      (_ : IsTriangulated D) (_ : Nontrivial D) (T : D),
      ¬ IsZero T ∧ IsPretilting T := by
  obtain ⟨D, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hTilt⟩ := exists_nontrivial_isTilting
  exact ⟨D, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hTilt.isPretilting⟩

/-- Nontrivial negative witness for `CategoryTheory.Triangulated.IsPresilting` in a nontrivial
triangulated category. -/
theorem exists_nontrivial_not_isPresilting :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : IsTriangulated C) (_ : Nontrivial C) (T : C),
      ¬ IsZero T ∧ ¬ IsPresilting T := by
  let R0 := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  obtain ⟨hNZ, hNP⟩ := not_isPresilting_single_int_biprod_shift
  exact ⟨HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨0, R0, fun h ↦ HomotopyCategory.not_isZero_single_int 0
      (by dsimp [R0] at h; rw [← h]; exact isZero_zero _)⟩⟩, _, hNZ, hNP⟩

/-- Nontrivial negative witness for `CategoryTheory.Triangulated.IsPretilting` in a nontrivial
triangulated category. -/
theorem exists_nontrivial_not_isPretilting :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : IsTriangulated C) (_ : Nontrivial C) (T : C),
      ¬ IsZero T ∧ ¬ IsPretilting T := by
  obtain ⟨C, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hNotPre⟩ :=
    exists_nontrivial_not_isPresilting
  exact ⟨C, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, fun h ↦ hNotPre h.isPresilting⟩

/-- Nontrivial negative witness for `CategoryTheory.Triangulated.IsSilting` in a nontrivial
triangulated category. -/
theorem exists_nontrivial_not_isSilting :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : IsTriangulated C) (_ : Nontrivial C) (T : C),
      ¬ IsZero T ∧ ¬ IsSilting T := by
  obtain ⟨C, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hNotPre⟩ :=
    exists_nontrivial_not_isPresilting
  exact ⟨C, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, fun h ↦ hNotPre h.isPresilting⟩

/-- Nontrivial negative witness for `CategoryTheory.Triangulated.IsTilting` in a nontrivial
triangulated category. -/
theorem exists_nontrivial_not_isTilting :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : IsTriangulated C) (_ : Nontrivial C) (T : C),
      ¬ IsZero T ∧ ¬ IsTilting T := by
  obtain ⟨C, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0, hNotPre⟩ :=
    exists_nontrivial_not_isPresilting
  exact ⟨C, hCat, hZ, hS, hPre, hAdd, hPt, hTr, hNt, T, hT0,
    fun hTilt ↦ hNotPre hTilt.isSilting.isPresilting⟩

end CategoryTheory.Triangulated

end NonVacuityWitnesses
