module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

/-!
# Right, Left, and Positive `Ext`-Orthogonal Object Classes

This module complements `TauCeti.CategoryTheory.Exact.ExtOrthogonal` by providing:

* Finite-product and binary-product closure instances for `extRightOrthogonal`,
  `positiveExtRightOrthogonal`, and `positiveExtLeftOrthogonal`.
* Single-object orthogonals `extRightOrthogonalObj`, `posExtRightOrthogonalObj`,
  `extLeftOrthogonalObj`, and `posExtLeftOrthogonalObj`, with their closure instances.
* Degree-`0` identifications (`extRightOrthogonal_zero_eq_rightOrthogonal`,
  `extLeftOrthogonal_zero_eq_leftOrthogonal`), contravariance in the indexing property for
  fixed degree (`extRightOrthogonal_anti`, `extLeftOrthogonal_anti`), and invariance under
  `TauCeti.additiveClosure`.
* Dimension-bounded quotient/subobject closures
  (`extRightOrthogonal_X₃_of_shortExact_of_hasProjectiveDimensionLE`,
  `isClosedUnderQuotients_extRightOrthogonalObj_one`,
  `extLeftOrthogonal_X₁_of_shortExact_of_hasInjectiveDimensionLE`,
  `isClosedUnderSubobjects_extLeftOrthogonalObj_one`).
-/

@[expose] public section

universe w v u

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace CategoryTheory.ObjectProperty

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti ZeroObject

section ExtOrthogonal

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- `P.positiveExtRightOrthogonal` is the infimum of `P.extRightOrthogonal (k + 1)` over
`k : ℕ`. -/
theorem positiveExtRightOrthogonal_eq_iInf (P : ObjectProperty C) :
    P.positiveExtRightOrthogonal = ⨅ k : ℕ, P.extRightOrthogonal (k + 1) := by
  ext Y; simp [positiveExtRightOrthogonal_iff]

/-- `P.positiveExtLeftOrthogonal` is the infimum of `P.extLeftOrthogonal (k + 1)` over
`k : ℕ`. -/
theorem positiveExtLeftOrthogonal_eq_iInf (P : ObjectProperty C) :
    P.positiveExtLeftOrthogonal = ⨅ k : ℕ, P.extLeftOrthogonal (k + 1) := by
  ext X; simp [positiveExtLeftOrthogonal_iff]

section ClosureInstances

variable (P : ObjectProperty C) (n : ℕ)

/-- Every right `Ext`-orthogonal is closed under binary products. -/
instance instIsClosedUnderBinaryProductsExtRightOrthogonal :
    (P.extRightOrthogonal n).IsClosedUnderBinaryProducts :=
  (P.extRightOrthogonal n).isClosedUnderBinaryProducts_of_prop_biprod fun _ _ h₁ h₂ ↦
    (P.extRightOrthogonal n).prop_biprod h₁ h₂

/-- Every positive right `Ext`-orthogonal is closed under binary products. -/
instance instIsClosedUnderBinaryProductsPositiveExtRightOrthogonal :
    P.positiveExtRightOrthogonal.IsClosedUnderBinaryProducts :=
  P.positiveExtRightOrthogonal.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ h₁ h₂ ↦
    P.positiveExtRightOrthogonal.prop_biprod h₁ h₂

/-- Every positive left `Ext`-orthogonal is closed under binary products. -/
instance instIsClosedUnderBinaryProductsPositiveExtLeftOrthogonal :
    P.positiveExtLeftOrthogonal.IsClosedUnderBinaryProducts :=
  P.positiveExtLeftOrthogonal.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ h₁ h₂ ↦
    P.positiveExtLeftOrthogonal.prop_biprod h₁ h₂

/-- Every right `Ext`-orthogonal is closed under finite products. -/
instance instIsClosedUnderFiniteProductsExtRightOrthogonal :
    (P.extRightOrthogonal n).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Every left `Ext`-orthogonal is closed under finite products. -/
instance instIsClosedUnderFiniteProductsExtLeftOrthogonal :
    (P.extLeftOrthogonal n).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Every positive right `Ext`-orthogonal is closed under finite products. -/
instance instIsClosedUnderFiniteProductsPositiveExtRightOrthogonal :
    P.positiveExtRightOrthogonal.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Every positive left `Ext`-orthogonal is closed under finite products. -/
instance instIsClosedUnderFiniteProductsPositiveExtLeftOrthogonal :
    P.positiveExtLeftOrthogonal.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

end ClosureInstances

/-- Single-object degree-`n` right `Ext`-orthogonal $T^{\perp_n} := \{T\}^{\perp_n}$. -/
def extRightOrthogonalObj (T : C) (n : ℕ) : ObjectProperty C := (singleton T).extRightOrthogonal n

/-- Definitional equation for `extRightOrthogonalObj`. -/
lemma extRightOrthogonalObj_def (T : C) (n : ℕ) :
    extRightOrthogonalObj T n = (singleton T).extRightOrthogonal n := rfl

/-- Membership characterization for `extRightOrthogonalObj T n`. -/
@[simp, grind =] lemma extRightOrthogonalObj_iff (T : C) (n : ℕ) (Y : C) :
    extRightOrthogonalObj T n Y ↔ ∀ e : Ext.{w} T Y n, e = 0 := by
  simp [extRightOrthogonalObj_def, extRightOrthogonal_iff]

/-- `extRightOrthogonalObj T n` contains a zero object. -/
instance instContainsZeroExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).ContainsZero :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).ContainsZero

/-- `extRightOrthogonalObj T n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsClosedUnderIsomorphisms

/-- `extRightOrthogonalObj T n` is stable under retracts. -/
instance instIsStableUnderRetractsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsStableUnderRetracts :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsStableUnderRetracts

/-- `extRightOrthogonalObj T n` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsClosedUnderExtensions :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsClosedUnderExtensions

/-- `extRightOrthogonalObj T n` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsClosedUnderBinaryProducts

/-- `extRightOrthogonalObj T n` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsClosedUnderFiniteProducts :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsClosedUnderFiniteProducts

/-- Single-object positive right `Ext`-orthogonal $T^{\perp_{>0}} := \{T\}^{\perp_{>0}}$. -/
def posExtRightOrthogonalObj (T : C) : ObjectProperty C :=
  (singleton T).positiveExtRightOrthogonal

/-- Definitional equation for `posExtRightOrthogonalObj`. -/
lemma posExtRightOrthogonalObj_def (T : C) :
    posExtRightOrthogonalObj T = (singleton T).positiveExtRightOrthogonal := rfl

/-- Membership characterization for `posExtRightOrthogonalObj T`. -/
@[simp, grind =] lemma posExtRightOrthogonalObj_iff (T : C) (Y : C) :
    posExtRightOrthogonalObj T Y ↔ ∀ (k : ℕ) (e : Ext.{w} T Y (k + 1)), e = 0 := by
  simp [posExtRightOrthogonalObj_def, positiveExtRightOrthogonal_iff, extRightOrthogonal_iff]

/-- `posExtRightOrthogonalObj T` contains a zero object. -/
instance instContainsZeroPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).ContainsZero :=
  inferInstanceAs ((singleton T).positiveExtRightOrthogonal).ContainsZero

/-- `posExtRightOrthogonalObj T` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((singleton T).positiveExtRightOrthogonal).IsClosedUnderIsomorphisms

/-- `posExtRightOrthogonalObj T` is stable under retracts. -/
instance instIsStableUnderRetractsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsStableUnderRetracts :=
  inferInstanceAs ((singleton T).positiveExtRightOrthogonal).IsStableUnderRetracts

/-- `posExtRightOrthogonalObj T` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsClosedUnderExtensions :=
  inferInstanceAs ((singleton T).positiveExtRightOrthogonal).IsClosedUnderExtensions

/-- `posExtRightOrthogonalObj T` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((singleton T).positiveExtRightOrthogonal).IsClosedUnderBinaryProducts

/-- `posExtRightOrthogonalObj T` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsClosedUnderFiniteProducts :=
  inferInstanceAs ((singleton T).positiveExtRightOrthogonal).IsClosedUnderFiniteProducts

/-- Single-object degree-`n` left `Ext`-orthogonal ${}^{\perp_n}T := {}^{\perp_n}\{T\}$. -/
def extLeftOrthogonalObj (T : C) (n : ℕ) : ObjectProperty C := (singleton T).extLeftOrthogonal n

/-- Definitional equation for `extLeftOrthogonalObj`. -/
lemma extLeftOrthogonalObj_def (T : C) (n : ℕ) :
    extLeftOrthogonalObj T n = (singleton T).extLeftOrthogonal n := rfl

/-- Membership characterization for `extLeftOrthogonalObj T n`. -/
@[simp, grind =] lemma extLeftOrthogonalObj_iff (T : C) (n : ℕ) (X : C) :
    extLeftOrthogonalObj T n X ↔ ∀ e : Ext.{w} X T n, e = 0 := by
  simp [extLeftOrthogonalObj_def, extLeftOrthogonal_iff]

/-- `extLeftOrthogonalObj T n` contains a zero object. -/
instance instContainsZeroExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).ContainsZero :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).ContainsZero

/-- `extLeftOrthogonalObj T n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsClosedUnderIsomorphisms

/-- `extLeftOrthogonalObj T n` is stable under retracts. -/
instance instIsStableUnderRetractsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsStableUnderRetracts :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsStableUnderRetracts

/-- `extLeftOrthogonalObj T n` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsClosedUnderExtensions :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsClosedUnderExtensions

/-- `extLeftOrthogonalObj T n` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsClosedUnderBinaryProducts

/-- `extLeftOrthogonalObj T n` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsClosedUnderFiniteProducts :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsClosedUnderFiniteProducts

/-- Single-object positive left `Ext`-orthogonal ${}^{\perp_{>0}}T := {}^{\perp_{>0}}\{T\}$. -/
def posExtLeftOrthogonalObj (T : C) : ObjectProperty C :=
  (singleton T).positiveExtLeftOrthogonal

/-- Definitional equation for `posExtLeftOrthogonalObj`. -/
lemma posExtLeftOrthogonalObj_def (T : C) :
    posExtLeftOrthogonalObj T = (singleton T).positiveExtLeftOrthogonal := rfl

/-- Membership characterization for `posExtLeftOrthogonalObj T`. -/
@[simp, grind =] lemma posExtLeftOrthogonalObj_iff (T : C) (X : C) :
    posExtLeftOrthogonalObj T X ↔ ∀ (k : ℕ) (e : Ext.{w} X T (k + 1)), e = 0 := by
  simp [posExtLeftOrthogonalObj_def, positiveExtLeftOrthogonal_iff, extLeftOrthogonal_iff]

/-- `posExtLeftOrthogonalObj T` contains a zero object. -/
instance instContainsZeroPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).ContainsZero :=
  inferInstanceAs ((singleton T).positiveExtLeftOrthogonal).ContainsZero

/-- `posExtLeftOrthogonalObj T` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((singleton T).positiveExtLeftOrthogonal).IsClosedUnderIsomorphisms

/-- `posExtLeftOrthogonalObj T` is stable under retracts. -/
instance instIsStableUnderRetractsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsStableUnderRetracts :=
  inferInstanceAs ((singleton T).positiveExtLeftOrthogonal).IsStableUnderRetracts

/-- `posExtLeftOrthogonalObj T` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsClosedUnderExtensions :=
  inferInstanceAs ((singleton T).positiveExtLeftOrthogonal).IsClosedUnderExtensions

/-- `posExtLeftOrthogonalObj T` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((singleton T).positiveExtLeftOrthogonal).IsClosedUnderBinaryProducts

/-- `posExtLeftOrthogonalObj T` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsClosedUnderFiniteProducts :=
  inferInstanceAs ((singleton T).positiveExtLeftOrthogonal).IsClosedUnderFiniteProducts

/-- Contravariance of `extRightOrthogonal` in `P`. -/
theorem extRightOrthogonal_anti {P Q : ObjectProperty C} (hPQ : P ≤ Q) (n : ℕ) :
    Q.extRightOrthogonal n ≤ P.extRightOrthogonal n :=
  fun _ hY ↦ extRightOrthogonal_iff.mpr fun X hPX ↦ (extRightOrthogonal_iff.mp hY) (hPQ X hPX)

/-- Contravariance of `extLeftOrthogonal` in `P`. -/
theorem extLeftOrthogonal_anti {P Q : ObjectProperty C} (hPQ : P ≤ Q) (n : ℕ) :
    Q.extLeftOrthogonal n ≤ P.extLeftOrthogonal n :=
  fun _ hX ↦ extLeftOrthogonal_iff.mpr fun Y hPY ↦ (extLeftOrthogonal_iff.mp hX) (hPQ Y hPY)

/-- In degree `0`, `P.extRightOrthogonal 0 = P.rightOrthogonal`. -/
theorem extRightOrthogonal_zero_eq_rightOrthogonal (P : ObjectProperty C) :
    P.extRightOrthogonal 0 = P.rightOrthogonal := by
  ext Y; simp only [extRightOrthogonal_iff, rightOrthogonal_iff]
  exact ⟨fun h X f hX ↦ Ext.addEquiv₀.symm.injective (by simpa using h hX (Ext.mk₀ f)),
    fun h X hX e ↦ Ext.addEquiv₀.injective (by rw [map_zero]; exact h (Ext.addEquiv₀ e) hX)⟩

/-- In degree `0`, `P.extLeftOrthogonal 0 = P.leftOrthogonal`. -/
theorem extLeftOrthogonal_zero_eq_leftOrthogonal (P : ObjectProperty C) :
    P.extLeftOrthogonal 0 = P.leftOrthogonal := by
  ext X; simp only [extLeftOrthogonal_iff, leftOrthogonal_iff]
  exact ⟨fun h Y f hY ↦ Ext.addEquiv₀.symm.injective (by simpa using h hY (Ext.mk₀ f)),
    fun h Y hY e ↦ Ext.addEquiv₀.injective (by rw [map_zero]; exact h (Ext.addEquiv₀ e) hY)⟩

/-- `TauCeti.additiveClosure T` has the same degree-`n` right `Ext`-orthogonal as `T`. -/
theorem extRightOrthogonal_additiveClosure (T : C) (n : ℕ) :
    (additiveClosure T).extRightOrthogonal n = extRightOrthogonalObj T n := by
  ext Y; simp only [extRightOrthogonal_iff, extRightOrthogonalObj_iff]
  exact ⟨fun h ↦ h (additiveClosure_self T), fun h X hX ↦ (extLeftOrthogonalObj_iff Y n X).mp
    (additiveClosure_le_iff.mpr ((extLeftOrthogonalObj_iff Y n T).mpr h) X hX)⟩

/-- `TauCeti.additiveClosure T` has the same degree-`n` left `Ext`-orthogonal as `T`. -/
theorem extLeftOrthogonal_additiveClosure (T : C) (n : ℕ) :
    (additiveClosure T).extLeftOrthogonal n = extLeftOrthogonalObj T n := by
  ext X; simp only [extLeftOrthogonal_iff, extLeftOrthogonalObj_iff]
  exact ⟨fun h ↦ h (additiveClosure_self T), fun h Y hY ↦ (extRightOrthogonalObj_iff X n Y).mp
    (additiveClosure_le_iff.mpr ((extRightOrthogonalObj_iff X n T).mpr h) Y hY)⟩

/-- `TauCeti.additiveClosure T` has the same positive right `Ext`-orthogonal as `T`. -/
theorem positiveExtRightOrthogonal_additiveClosure (T : C) :
    (additiveClosure T).positiveExtRightOrthogonal = posExtRightOrthogonalObj T := by
  rw [positiveExtRightOrthogonal_eq_iInf, posExtRightOrthogonalObj_def,
    positiveExtRightOrthogonal_eq_iInf]
  exact iInf_congr fun k ↦ extRightOrthogonal_additiveClosure T (k + 1)

/-- `TauCeti.additiveClosure T` has the same positive left `Ext`-orthogonal as `T`. -/
theorem positiveExtLeftOrthogonal_additiveClosure (T : C) :
    (additiveClosure T).positiveExtLeftOrthogonal = posExtLeftOrthogonalObj T := by
  rw [positiveExtLeftOrthogonal_eq_iInf, posExtLeftOrthogonalObj_def,
    positiveExtLeftOrthogonal_eq_iInf]
  exact iInf_congr fun k ↦ extLeftOrthogonal_additiveClosure T (k + 1)

/-- If every object satisfying `P` has projective dimension `≤ d`, then for `k ≥ d` and any short
exact sequence `S`, `P.extRightOrthogonal k S.X₂` implies `P.extRightOrthogonal k S.X₃`. -/
theorem extRightOrthogonal_X₃_of_shortExact_of_hasProjectiveDimensionLE
    {P : ObjectProperty C} {d k : ℕ} (hP : ∀ X, P X → HasProjectiveDimensionLE X d)
    {S : ShortComplex C} (hS : S.ShortExact) (hdk : d ≤ k)
    (h₂ : P.extRightOrthogonal k S.X₂) : P.extRightOrthogonal k S.X₃ := by
  rw [extRightOrthogonal_iff] at h₂ ⊢; intro X hX e; have := hP X hX
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X hS e rfl
    (Ext.eq_zero_of_hasProjectiveDimensionLT _ (d + 1) (by lia))
  rw [h₂ hX y, Ext.zero_comp]

/-- When `HasProjectiveDimensionLE T 1`, `extRightOrthogonalObj T 1` is closed under quotients. -/
instance isClosedUnderQuotients_extRightOrthogonalObj_one (T : C)
    [HasProjectiveDimensionLE T 1] : (extRightOrthogonalObj T 1).IsClosedUnderQuotients where
  prop_of_epi g _ hY := extRightOrthogonal_X₃_of_shortExact_of_hasProjectiveDimensionLE
    (P := singleton T) (fun X hX ↦ by obtain rfl := (singleton_iff _ _).mp hX; infer_instance)
    (kernelSequence_shortExact g) le_rfl hY

/-- Dual kernel closure: if every object satisfying `P` has injective dimension `≤ d`, then for
`k ≥ d` and any short exact sequence `S`, `P.extLeftOrthogonal k S.X₂` implies
`P.extLeftOrthogonal k S.X₁`. -/
theorem extLeftOrthogonal_X₁_of_shortExact_of_hasInjectiveDimensionLE
    {P : ObjectProperty C} {d k : ℕ} (hP : ∀ Y, P Y → HasInjectiveDimensionLE Y d)
    {S : ShortComplex C} (hS : S.ShortExact) (hdk : d ≤ k)
    (h₂ : P.extLeftOrthogonal k S.X₂) : P.extLeftOrthogonal k S.X₁ := by
  rw [extLeftOrthogonal_iff] at h₂ ⊢; intro Y hY e; have := hP Y hY
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y e (Nat.add_comm 1 k)
    (Ext.eq_zero_of_hasInjectiveDimensionLT _ (d + 1) (by lia))
  rw [h₂ hY y, Ext.comp_zero]

/-- When `HasInjectiveDimensionLE C₀ 1`, `extLeftOrthogonalObj C₀ 1` is closed under subobjects. -/
instance isClosedUnderSubobjects_extLeftOrthogonalObj_one (C₀ : C)
    [HasInjectiveDimensionLE C₀ 1] : (extLeftOrthogonalObj C₀ 1).IsClosedUnderSubobjects where
  prop_of_mono f _ hY := extLeftOrthogonal_X₁_of_shortExact_of_hasInjectiveDimensionLE
    (P := singleton C₀) (fun Z hZ ↦ by obtain rfl := (singleton_iff _ _).mp hZ; infer_instance)
    (cokernelSequence_shortExact f) le_rfl hY

end ExtOrthogonal

end CategoryTheory.ObjectProperty
