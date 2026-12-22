module

public import PaperLib.RepresentationTheory.Tilting.Defs.ExtOrthogonal
public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective

/-!
# Finite Coresolution Hulls and Injective Dimension

This module develops length-`n` and finite coresolution hulls of object properties in categories
with zero morphisms and abelian categories, dual to `hasFiniteResolutionOfLength` and
`hasFiniteResolution`, together with opposite-category duality, exact-functor preservation, length
monotonicity, binary-biproduct closure, dimension-shifting acyclicity, and the injective-dimension
characterization under `[EnoughInjectives C]`.

## Main declarations

* `CategoryTheory.ObjectProperty.hasFiniteCoresolutionOfLength`,
  `CategoryTheory.ObjectProperty.hasFiniteCoresolution`: length-`n` and finite coresolution hulls.
* `CategoryTheory.ObjectProperty.hasFiniteCoresolutionOfLength_zero_eq`,
  `hasFiniteCoresolutionOfLength_iff_op`, `hasFiniteCoresolution_iff_op`: length-`0` and
  opposite-category duality identifications.
* `CategoryTheory.ObjectProperty.hasFiniteCoresolutionOfLength.monotone`,
  `hasFiniteCoresolution.monotone`, `hasFiniteCoresolutionOfLength.map_exactFunctor`,
  `hasFiniteCoresolution.map_exactFunctor`: monotonicity and exact-functor functoriality.
* `CategoryTheory.ObjectProperty.hasFiniteCoresolutionOfLength.mono_length`,
  `hasFiniteResolutionOfLength.mono_length`, `hasFiniteCoresolutionOfLength.prop_biprod`,
  `hasFiniteResolutionOfLength.prop_biprod`: length padding and biproduct permanence.
* `CategoryTheory.ObjectProperty.hasFiniteResolution_le_positiveExtRightOrthogonal`,
  `hasFiniteCoresolution_le_positiveExtLeftOrthogonal`: dimension-shifting acyclicity along finite
  resolutions and coresolutions.
* `CategoryTheory.ObjectProperty.hasFiniteCoresolutionOfLength.hasInjectiveDimensionLE`,
  `hasFiniteCoresolutionOfLength.iff_hasInjectiveDimensionLE`: injective-dimension characterization
  by finite injective coresolutions.
-/

@[expose] public section

universe w v' v u' u

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace CategoryTheory.ObjectProperty

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti ZeroObject

section CoresolutionGeneral

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Length-`n` finite coresolution hull $\widehat{\mathrm{cores}}_n(\mathcal{P})$ of `P`, dual to
`CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength`. -/
inductive hasFiniteCoresolutionOfLength (P : ObjectProperty C) : ℕ → ObjectProperty C
  | /-- Every object satisfying `P` admits a `P`-coresolution of length `0`. -/
    zero (X : C) (hX : P X) : hasFiniteCoresolutionOfLength P 0 X
  | /-- Extending a length-`n` `P`-coresolution of `S.X₃` along a short exact sequence `S` with
    `P S.X₂` produces a length-`(n + 1)` `P`-coresolution of `S.X₁`. -/
    succ (S : ShortComplex C) (n : ℕ) (hS : S.ShortExact) (h₂ : P S.X₂)
      (h₃ : hasFiniteCoresolutionOfLength P n S.X₃) : hasFiniteCoresolutionOfLength P (n + 1) S.X₁

/-- Finite coresolution hull $\widehat{\mathrm{cores}}(\mathcal{P}) := \bigcup_{n \in \mathbb{N}}
\widehat{\mathrm{cores}}_n(\mathcal{P})$ of an object property `P`. -/
def hasFiniteCoresolution (P : ObjectProperty C) : ObjectProperty C :=
  ⨆ n : ℕ, P.hasFiniteCoresolutionOfLength n

/-- Definitional equation for `hasFiniteCoresolution`. -/
lemma hasFiniteCoresolution_def (P : ObjectProperty C) :
    P.hasFiniteCoresolution = ⨆ n : ℕ, P.hasFiniteCoresolutionOfLength n := rfl

/-- `X` belongs to `P.hasFiniteCoresolution` iff it belongs to `P.hasFiniteCoresolutionOfLength n`
for some `n : ℕ`. -/
@[simp, grind =] theorem hasFiniteCoresolution_iff {P : ObjectProperty C} {X : C} :
    P.hasFiniteCoresolution X ↔ ∃ n : ℕ, P.hasFiniteCoresolutionOfLength n X := prop_iSup_iff _ X

/-- In length `0`, `P.hasFiniteCoresolutionOfLength 0 = P`. -/
@[simp] theorem hasFiniteCoresolutionOfLength_zero_eq (P : ObjectProperty C) :
    P.hasFiniteCoresolutionOfLength 0 = P :=
  le_antisymm (fun _ hX ↦ match hX with | .zero _ hX => hX) hasFiniteCoresolutionOfLength.zero

/-- Opposite-category duality between `hasFiniteCoresolutionOfLength` and
`hasFiniteResolutionOfLength`. -/
theorem hasFiniteCoresolutionOfLength_iff_op {P : ObjectProperty C} {n : ℕ} {X : C} :
    P.hasFiniteCoresolutionOfLength n X ↔
      P.op.hasFiniteResolutionOfLength n (Opposite.op X) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | zero X hX => exact .zero (Opposite.op X) hX
    | succ S n hS h₂ _ ih => exact .succ S.op n hS.op h₂ ih
  · generalize hY : Opposite.op X = Y; intro h; induction h generalizing X with
    | zero Y hY' =>
      obtain rfl : X = Y.unop := congrArg Opposite.unop hY; exact .zero Y.unop hY'
    | succ S n hS h₂ _ ih =>
      obtain rfl : X = S.X₃.unop := congrArg Opposite.unop hY
      exact .succ S.unop n hS.unop h₂ (ih rfl)

/-- Opposite-category duality between `hasFiniteCoresolution` and `hasFiniteResolution`. -/
theorem hasFiniteCoresolution_iff_op {P : ObjectProperty C} {X : C} :
    P.hasFiniteCoresolution X ↔ P.op.hasFiniteResolution (Opposite.op X) := by
  simp [hasFiniteCoresolution_iff, hasFiniteCoresolutionOfLength_iff_op]

namespace hasFiniteCoresolutionOfLength

/-- Monotonicity of `hasFiniteCoresolutionOfLength n` in `P`. -/
theorem monotone {P Q : ObjectProperty C} {n : ℕ} (hPQ : P ≤ Q) :
    P.hasFiniteCoresolutionOfLength n ≤ Q.hasFiniteCoresolutionOfLength n := by
  intro X hX; induction hX with
  | zero X hX => exact .zero X (hPQ X hX)
  | succ S n hS h₂ _ ih => exact .succ S n hS (hPQ S.X₂ h₂) ih

/-- When `P` is closed under subobjects, `P.hasFiniteCoresolutionOfLength n ≤ P`. -/
theorem property_of_isClosedUnderSubobjects {P : ObjectProperty C} {n : ℕ}
    [P.IsClosedUnderSubobjects] : P.hasFiniteCoresolutionOfLength n ≤ P := fun _ hX ↦
  match hX with | .zero _ hX => hX | .succ S _ hS h₂ _ => P.prop_X₁_of_shortExact hS h₂

/-- When `P` is closed under isomorphisms, so is `P.hasFiniteCoresolutionOfLength n`. -/
instance instIsClosedUnderIsomorphisms {P : ObjectProperty C} {n : ℕ}
    [P.IsClosedUnderIsomorphisms] :
    (P.hasFiniteCoresolutionOfLength n).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := match hX with
    | .zero _ hX => .zero Y (P.prop_of_iso e hX)
    | .succ S n hS h₂ h₃ =>
      let T : ShortComplex C := ShortComplex.mk (e.inv ≫ S.f) S.g (by simp)
      let eS : S ≅ T := ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (by simp [T]) (by simp [T])
      .succ T n (ShortComplex.shortExact_of_iso eS hS) h₂ h₃

/-- Exact functors preserving zero morphisms map `P.hasFiniteCoresolutionOfLength n` into
`(Q.hasFiniteCoresolutionOfLength n).inverseImage F`. -/
theorem map_exactFunctor {P : ObjectProperty C} {n : ℕ}
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] {Q : ObjectProperty D}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : P ≤ Q.inverseImage F) :
    P.hasFiniteCoresolutionOfLength n ≤ (Q.hasFiniteCoresolutionOfLength n).inverseImage F := by
  intro X hX; induction hX with
  | zero X hX => exact .zero (F.obj X) (hF X hX)
  | succ S n hS h₂ _ ih => exact .succ (S.map F) n (hS.map_of_exact F) (hF S.X₂ h₂) ih

/-- Every length-`n` coresolution hull is contained in `P.hasFiniteCoresolution`. -/
theorem le_hasFiniteCoresolution {P : ObjectProperty C} {n : ℕ} :
    P.hasFiniteCoresolutionOfLength n ≤ P.hasFiniteCoresolution := le_iSup _ n

end hasFiniteCoresolutionOfLength

namespace hasFiniteCoresolution

/-- Every object satisfying `P` belongs to `P.hasFiniteCoresolution`. -/
theorem le {P : ObjectProperty C} : P ≤ P.hasFiniteCoresolution := fun X hX ↦
  hasFiniteCoresolutionOfLength.le_hasFiniteCoresolution X (.zero X hX)

/-- Monotonicity of `hasFiniteCoresolution` in `P`. -/
theorem monotone {P Q : ObjectProperty C} (hPQ : P ≤ Q) :
    P.hasFiniteCoresolution ≤ Q.hasFiniteCoresolution :=
  iSup_mono fun _ ↦ hasFiniteCoresolutionOfLength.monotone hPQ

/-- When `P` is closed under subobjects, `P.hasFiniteCoresolution = P`. -/
theorem eq_of_isClosedUnderSubobjects {P : ObjectProperty C} [P.IsClosedUnderSubobjects] :
    P.hasFiniteCoresolution = P :=
  le_antisymm (iSup_le fun _ ↦ hasFiniteCoresolutionOfLength.property_of_isClosedUnderSubobjects) le

/-- When `P` is closed under isomorphisms, so is `P.hasFiniteCoresolution`. -/
instance instIsClosedUnderIsomorphisms {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] :
    P.hasFiniteCoresolution.IsClosedUnderIsomorphisms :=
  inferInstanceAs (⨆ n : ℕ, P.hasFiniteCoresolutionOfLength n).IsClosedUnderIsomorphisms

/-- One-step coresolution closure along a short exact sequence `S`. -/
theorem of_shortExact {P : ObjectProperty C} {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : P S.X₂) (h₃ : P.hasFiniteCoresolution S.X₃) : P.hasFiniteCoresolution S.X₁ := by
  obtain ⟨n, h₃⟩ := hasFiniteCoresolution_iff.mp h₃
  exact hasFiniteCoresolutionOfLength.le_hasFiniteCoresolution _ (.succ S n hS h₂ h₃)

/-- Exact functors preserving zero morphisms map `P.hasFiniteCoresolution` into
`Q.hasFiniteCoresolution.inverseImage F`. -/
theorem map_exactFunctor {P : ObjectProperty C}
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] {Q : ObjectProperty D}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : P ≤ Q.inverseImage F) :
    P.hasFiniteCoresolution ≤ Q.hasFiniteCoresolution.inverseImage F := by
  intro X hX; obtain ⟨n, hX⟩ := hasFiniteCoresolution_iff.mp hX
  exact hasFiniteCoresolutionOfLength.le_hasFiniteCoresolution _
    (hasFiniteCoresolutionOfLength.map_exactFunctor F hF X hX)

end hasFiniteCoresolution

end CoresolutionGeneral

section CoresolutionAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category, a length-`n` `P`-coresolution pads to length `n + 1` via
`0 ⟶ X ⟶ X ⟶ 0 ⟶ 0` when `P` contains zero objects and is closed under isomorphisms. -/
theorem hasFiniteCoresolutionOfLength.le_succ (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] (n : ℕ) :
    P.hasFiniteCoresolutionOfLength n ≤ P.hasFiniteCoresolutionOfLength (n + 1) := by
  intro X hX; induction hX with
  | zero X hX =>
    exact .succ (ShortComplex.mk (𝟙 X) (0 : X ⟶ (0 : C)) (by simp)) 0
      (ShortComplex.Splitting.ofIsIsoOfIsZero _ inferInstance (isZero_zero C)).shortExact
      hX (.zero 0 P.prop_zero)
  | succ S n hS h₂ _ ih => exact .succ S (n + 1) hS h₂ ih

/-- Length monotonicity of `hasFiniteCoresolutionOfLength` when `P` is replete and contains zero. -/
theorem hasFiniteCoresolutionOfLength.mono_length (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] {n m : ℕ} (hnm : n ≤ m) :
    P.hasFiniteCoresolutionOfLength n ≤ P.hasFiniteCoresolutionOfLength m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (hasFiniteCoresolutionOfLength.le_succ P (n + k))

/-- Dual length padding for `hasFiniteResolutionOfLength` in an abelian category. -/
theorem hasFiniteResolutionOfLength.le_succ (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] (n : ℕ) :
    P.hasFiniteResolutionOfLength n ≤ P.hasFiniteResolutionOfLength (n + 1) := by
  intro X hX; induction hX with
  | zero X hX =>
    let S : ShortComplex C := ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) (by simp)
    exact .succ S 0
      (ShortComplex.Splitting.ofIsZeroOfIsIso S (isZero_zero C) inferInstance).shortExact
      hX (.zero 0 P.prop_zero)
  | succ S n hS h₂ _ ih => exact .succ S (n + 1) hS h₂ ih

/-- Length monotonicity of `hasFiniteResolutionOfLength` when `P` is replete and contains zero. -/
theorem hasFiniteResolutionOfLength.mono_length (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] {n m : ℕ} (hnm : n ≤ m) :
    P.hasFiniteResolutionOfLength n ≤ P.hasFiniteResolutionOfLength m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (hasFiniteResolutionOfLength.le_succ P (n + k))

/-- Componentwise binary biproducts preserve `P.hasFiniteCoresolutionOfLength n`. -/
theorem hasFiniteCoresolutionOfLength.prop_biprod (P : ObjectProperty C)
    [P.IsClosedUnderBinaryProducts] {n : ℕ} {X Y : C}
    (hX : P.hasFiniteCoresolutionOfLength n X) (hY : P.hasFiniteCoresolutionOfLength n Y) :
    P.hasFiniteCoresolutionOfLength n (X ⊞ Y) := by
  induction n generalizing X Y with
  | zero =>
    rw [hasFiniteCoresolutionOfLength_zero_eq] at hX hY ⊢
    exact P.prop_biprod_of_isClosedUnderBinaryProducts hX hY
  | succ n ih =>
    cases hX with | succ S _ hS hS₂ hS₃ => cases hY with | succ T _ hT hT₂ hT₃ =>
      exact .succ (S.biprod T) n (hS.biprod hT)
        (P.prop_biprod_of_isClosedUnderBinaryProducts hS₂ hT₂) (ih hS₃ hT₃)

/-- Componentwise binary biproducts preserve `P.hasFiniteResolutionOfLength n`. -/
theorem hasFiniteResolutionOfLength.prop_biprod (P : ObjectProperty C)
    [P.IsClosedUnderBinaryProducts] {n : ℕ} {X Y : C}
    (hX : P.hasFiniteResolutionOfLength n X) (hY : P.hasFiniteResolutionOfLength n Y) :
    P.hasFiniteResolutionOfLength n (X ⊞ Y) := by
  induction n generalizing X Y with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property] at hX hY ⊢
    exact P.prop_biprod_of_isClosedUnderBinaryProducts hX hY
  | succ n ih =>
    cases hX with | succ S _ hS hS₂ hS₁ => cases hY with | succ T _ hT hT₂ hT₁ =>
      exact .succ (S.biprod T) n (hS.biprod hT)
        (P.prop_biprod_of_isClosedUnderBinaryProducts hS₂ hT₂) (ih hS₁ hT₁)

section CoresolutionInstances

variable (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero] (n : ℕ)

/-- `P.hasFiniteCoresolutionOfLength n` contains a zero object when `P` does and is replete. -/
instance instContainsZeroHasFiniteCoresolutionOfLength :
    (P.hasFiniteCoresolutionOfLength n).ContainsZero :=
  ⟨0, isZero_zero C, hasFiniteCoresolutionOfLength.mono_length P (Nat.zero_le n) 0
    (.zero 0 P.prop_zero)⟩

/-- `P.hasFiniteCoresolution` contains a zero object when `P` does and is replete. -/
instance instContainsZeroHasFiniteCoresolution : P.hasFiniteCoresolution.ContainsZero :=
  ⟨0, isZero_zero C, hasFiniteCoresolution.le 0 P.prop_zero⟩

/-- `P.hasFiniteResolutionOfLength n` contains a zero object when `P` does and is replete. -/
instance instContainsZeroHasFiniteResolutionOfLength :
    (P.hasFiniteResolutionOfLength n).ContainsZero :=
  ⟨0, isZero_zero C, hasFiniteResolutionOfLength.mono_length P (Nat.zero_le n) 0
    (.zero 0 P.prop_zero)⟩

/-- `P.hasFiniteResolution` contains a zero object when `P` does and is replete. -/
instance instContainsZeroHasFiniteResolution : P.hasFiniteResolution.ContainsZero :=
  ⟨0, isZero_zero C, hasFiniteResolution.le 0 P.prop_zero⟩

variable [P.IsClosedUnderBinaryProducts]

/-- `P.hasFiniteCoresolutionOfLength n` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsHasFiniteCoresolutionOfLength :
    (P.hasFiniteCoresolutionOfLength n).IsClosedUnderBinaryProducts :=
  (P.hasFiniteCoresolutionOfLength n).isClosedUnderBinaryProducts_of_prop_biprod
    fun _ _ ↦ hasFiniteCoresolutionOfLength.prop_biprod P

/-- `P.hasFiniteCoresolution` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsHasFiniteCoresolution :
    P.hasFiniteCoresolution.IsClosedUnderBinaryProducts :=
  P.hasFiniteCoresolution.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦ by
    obtain ⟨a, hX⟩ := hasFiniteCoresolution_iff.mp hX
    obtain ⟨b, hY⟩ := hasFiniteCoresolution_iff.mp hY
    exact hasFiniteCoresolutionOfLength.le_hasFiniteCoresolution _
      (hasFiniteCoresolutionOfLength.prop_biprod P
        (hasFiniteCoresolutionOfLength.mono_length P (Nat.le_max_left a b) X hX)
        (hasFiniteCoresolutionOfLength.mono_length P (Nat.le_max_right a b) Y hY))

/-- `P.hasFiniteResolutionOfLength n` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsHasFiniteResolutionOfLength :
    (P.hasFiniteResolutionOfLength n).IsClosedUnderBinaryProducts :=
  (P.hasFiniteResolutionOfLength n).isClosedUnderBinaryProducts_of_prop_biprod
    fun _ _ ↦ hasFiniteResolutionOfLength.prop_biprod P

/-- `P.hasFiniteResolution` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsHasFiniteResolution :
    P.hasFiniteResolution.IsClosedUnderBinaryProducts :=
  P.hasFiniteResolution.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦ by
    obtain ⟨a, hX⟩ := hasFiniteResolution_iff.mp hX
    obtain ⟨b, hY⟩ := hasFiniteResolution_iff.mp hY
    exact hasFiniteResolutionOfLength.le_hasFiniteResolution _
      (hasFiniteResolutionOfLength.prop_biprod P
        (hasFiniteResolutionOfLength.mono_length P (Nat.le_max_left a b) X hX)
        (hasFiniteResolutionOfLength.mono_length P (Nat.le_max_right a b) Y hY))

end CoresolutionInstances

/-- Dimension-shifting acyclicity: `P ≤ Q.positiveExtRightOrthogonal` implies
`P.hasFiniteResolution ≤ Q.positiveExtRightOrthogonal`. -/
theorem hasFiniteResolution_le_positiveExtRightOrthogonal [HasExt.{w} C]
    {P Q : ObjectProperty C} (hPQ : P ≤ Q.positiveExtRightOrthogonal) :
    P.hasFiniteResolution ≤ Q.positiveExtRightOrthogonal := by
  intro X hX; obtain ⟨n, hn⟩ := hasFiniteResolution_iff.mp hX; clear hX
  induction hn with
  | zero X hPX => exact hPQ X hPX
  | succ S _ hS h₂ _ ih =>
    exact positiveExtRightOrthogonal_prop_X₃_of_shortExact hS ih (hPQ S.X₂ h₂)

/-- Dual dimension-shifting acyclicity: `P ≤ Q.positiveExtLeftOrthogonal` implies
`P.hasFiniteCoresolution ≤ Q.positiveExtLeftOrthogonal`. -/
theorem hasFiniteCoresolution_le_positiveExtLeftOrthogonal [HasExt.{w} C]
    {P Q : ObjectProperty C} (hPQ : P ≤ Q.positiveExtLeftOrthogonal) :
    P.hasFiniteCoresolution ≤ Q.positiveExtLeftOrthogonal := by
  intro X hX; obtain ⟨n, hn⟩ := hasFiniteCoresolution_iff.mp hX; clear hX
  induction hn with
  | zero X hPX => exact hPQ X hPX
  | succ S _ hS h₂ _ ih =>
    exact positiveExtLeftOrthogonal_prop_X₁_of_shortExact hS (hPQ S.X₂ h₂) ih

/-- Every object admitting an injective coresolution of length `n` has injective dimension `≤ n`. -/
theorem hasFiniteCoresolutionOfLength.hasInjectiveDimensionLE {X : C} {n : ℕ}
    (hX : (isInjective C).hasFiniteCoresolutionOfLength n X) : HasInjectiveDimensionLE X n := by
  induction hX with
  | zero X hX => have : Injective X := hX; infer_instance
  | succ S n hS h₂ _ ih => exact (hS.hasInjectiveDimensionLT_X₃_iff n h₂).1 ih

/-- Under `[EnoughInjectives C]`, `X` admits an injective coresolution of length `n` if and only if
`HasInjectiveDimensionLE X n`. -/
theorem hasFiniteCoresolutionOfLength.iff_hasInjectiveDimensionLE [EnoughInjectives C]
    {X : C} {n : ℕ} :
    (isInjective C).hasFiniteCoresolutionOfLength n X ↔ HasInjectiveDimensionLE X n := by
  refine ⟨fun hX ↦ hX.hasInjectiveDimensionLE, fun hX ↦ ?_⟩
  induction n generalizing X with
  | zero => exact .zero X ((injective_iff_hasInjectiveDimensionLE_zero X).mpr hX)
  | succ n ih =>
    let f : X ⟶ Injective.under X := Injective.ι X
    have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      cokernelSequence_shortExact f
    exact .succ _ n hS inferInstance
      (ih ((hS.hasInjectiveDimensionLT_X₃_iff n inferInstance).2 hX))

end CoresolutionAbelian

end CategoryTheory.ObjectProperty
