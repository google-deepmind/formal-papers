module

public import PaperLib.RepresentationTheory.SiltingMutation.Defs
public import PaperLib.RingTheory.DerivedMorita.AdditiveEnvelope
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Idempotents.HomologicalComplex
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.MappingCone
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.FullSubcategory
public import TauCeti.CategoryTheory.Exact.HomologicalComplex.HomotopyCategory
public import TauCeti.CategoryTheory.Exact.Karoubi.Stable
public import TauCeti.CategoryTheory.Exact.Stable.FullSubcategory
public import TauCeti.CategoryTheory.Exact.Stable.Triangulated
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear

import PaperLib.RingTheory.DerivedMorita.PerfectEquivalence
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# Algebraic Triangulated Categories and Frobenius Enhancements

This module formalizes Keller's notion of an `R`-linear *algebraic triangulated category*
(`CategoryTheory.Triangulated.FrobeniusEnhancement` and
`CategoryTheory.Triangulated.IsAlgebraicTriangulated`) via Frobenius exact enhancements and
constructs the componentwise-split Frobenius enhancement of the bounded homotopy category
`TauCeti.HomotopyCategory.Bounded C` for every `R`-linear preadditive category `C` with a zero
object and binary biproducts.

## Main declarations

* `CategoryTheory.Triangulated.FrobeniusEnhancement`,
  `CategoryTheory.Triangulated.IsAlgebraicTriangulated`,
  `CategoryTheory.Triangulated.FrobeniusEnhancement.isTriangulatedTarget`: bundled `R`-linear
  Frobenius exact enhancement `(ExactCat, exact, isFrobenius, toTarget)` of a pretriangulated
  category `T`, its propositional existence predicate `IsAlgebraicTriangulated`, and transport of
  Verdier's octahedral axiom `IsTriangulated T` from Happel's theorem.
* `CategoryTheory.Triangulated.FrobeniusEnhancement.ofFrobenius`,
  `CategoryTheory.Triangulated.FrobeniusEnhancement.transEquiv`,
  `CategoryTheory.Triangulated.FrobeniusEnhancement.karoubi`,
  `CategoryTheory.Triangulated.FrobeniusEnhancement.fullSubcategory`: tautological enhancement of
  any Frobenius projective stable category, invariance under `R`-linear triangulated equivalences,
  upgrade of the Frobenius carrier to its idempotent-complete Karoubi envelope when
  `[IsIdempotentComplete T]`, and restriction to any isomorphism-closed triangulated full
  subcategory `P.FullSubcategory` (covering thick subcategories `thick_T(S)`).
* `CochainComplex.instContainsZeroBounded`, `CochainComplex.isExtensionClosed_bounded`,
  `CochainComplex.instIsClosedUnderBinaryProductsBounded`,
  `CochainComplex.Bounded.splitExactStructure`,
  `CochainComplex.Bounded.splitExactStructure_isFrobenius`: extension closure of bounded cochain
  complexes in the componentwise-split exact structure on `CochainComplex C ℤ` and proof that the
  induced componentwise-split exact structure on `CochainComplex.Bounded C` is Frobenius, with
  projective-injective objects precisely the contractible bounded complexes.
* `CochainComplex.Bounded.splitStableToHomotopy`,
  `CochainComplex.Bounded.splitStableToHomotopyCommShift`,
  `CochainComplex.Bounded.splitStableToHomotopy_isTriangulated`,
  `TauCeti.HomotopyCategory.Bounded.frobeniusEnhancement`,
  `TauCeti.HomotopyCategory.Bounded.isAlgebraicTriangulated`,
  `TauCeti.HomotopyCategory.Bounded.boundedProjectiveFrobeniusEnhancement`,
  `TauCeti.HomotopyCategory.Bounded.isAlgebraicTriangulated_bounded_finiteProjectiveModules`,
  `TauCeti.HomotopyCategory.Bounded.boundedAdditiveClosureFrobeniusEnhancement`,
  `TauCeti.HomotopyCategory.Bounded.isAlgebraicTriangulated_bounded_additiveClosure`:
  `R`-linear triangulated equivalence identifying
  `(CochainComplex.Bounded.splitExactStructure C).ProjectiveStableCategory` with
  `TauCeti.HomotopyCategory.Bounded C`, yielding the canonical `R`-linear Frobenius enhancement of
  `K^b(C)` and its specializations to `K^b(proj-A)` and `K^b(add(M))`.
* `CategoryTheory.Triangulated.exists_nontrivial_algebraic_bounded_finiteProjectiveModules`:
  concrete example on `K^b(proj-ℤ)` combining `IsAlgebraicTriangulated`,
  `IsIdempotentComplete`, and a nonzero classical tilting generator.

## References

* Jing He, Panyue Zhou, *A negative answer to a question on tilting objects and two-term
  complexes*, arXiv:2609.02023 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Idempotents HomologicalComplex ZeroObject

universe w vE uE v v' u u'

namespace CategoryTheory.Triangulated

/-! ### 1. Frobenius Enhancements and Algebraic Triangulated Categories -/

/-- An `R`-linear *Frobenius enhancement* of an `R`-linear pretriangulated category `T` consists of
an `R`-linear additive category `ExactCat` with a zero object and binary biproducts, a Frobenius
Quillen exact structure `exact : TauCeti.ExactStructure ExactCat`
(`isFrobenius : exact.IsFrobenius`), and an `R`-linear additive equivalence
`toTarget : exact.ProjectiveStableCategory ⥤ T` equipped with a `ℤ`-shift compatibility
`commShiftToTarget` making `toTarget` a triangulated functor for Happel's pretriangulated structure
on `exact.ProjectiveStableCategory`. -/
structure FrobeniusEnhancement (R : Type w) [CommSemiring R] (T : Type u) [Category.{v} T]
    [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] where
  /-- Underlying `R`-linear additive carrier category of the Frobenius enhancement. -/
  ExactCat : Type uE
  [instCategory : Category.{vE} ExactCat]
  [instPreadditive : Preadditive ExactCat]
  [instHasZeroObject : HasZeroObject ExactCat]
  [instHasBinaryBiproducts : HasBinaryBiproducts ExactCat]
  [instLinear : Linear R ExactCat]
  /-- Quillen exact structure on `ExactCat`. -/
  exact : TauCeti.ExactStructure ExactCat
  /-- Proof that `exact` is a Frobenius exact structure. -/
  isFrobenius : exact.IsFrobenius
  /-- Underlying functor of the `R`-linear triangulated equivalence from Happel's projective stable
  category `exact.ProjectiveStableCategory` to `T`. -/
  toTarget : exact.ProjectiveStableCategory ⥤ T
  [instAdditiveToTarget : toTarget.Additive]
  [instLinearToTarget : toTarget.Linear R]
  [instIsEquivalenceToTarget : toTarget.IsEquivalence]
  /-- Compatibility of `toTarget` with the `ℤ`-shifts on `exact.ProjectiveStableCategory` and
  `T`. -/
  commShiftToTarget :
    let := isFrobenius.stableHasShift
    toTarget.CommShift ℤ
  /-- Preservation of distinguished triangles along `toTarget`. -/
  isTriangulatedToTarget :
    let := isFrobenius.stableHasShift
    let := isFrobenius.stableShiftFunctor_additive
    let := isFrobenius.stablePretriangulated
    let := commShiftToTarget
    toTarget.IsTriangulated

attribute [instance]
  FrobeniusEnhancement.instCategory FrobeniusEnhancement.instPreadditive
  FrobeniusEnhancement.instHasZeroObject FrobeniusEnhancement.instHasBinaryBiproducts
  FrobeniusEnhancement.instLinear FrobeniusEnhancement.instAdditiveToTarget
  FrobeniusEnhancement.instLinearToTarget FrobeniusEnhancement.instIsEquivalenceToTarget

/-- An `R`-linear pretriangulated category `T` is *algebraic* (in Keller's sense, at enhancement
universes `vE, uE`) if it admits an `R`-linear Frobenius enhancement
`FrobeniusEnhancement.{w, vE, uE, v, u} R T`. -/
def IsAlgebraicTriangulated (R : Type w) [CommSemiring R] (T : Type u) [Category.{v} T]
    [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] : Prop :=
  Nonempty (FrobeniusEnhancement.{w, vE, uE, v, u} R T)

theorem isAlgebraicTriangulated_def (R : Type w) [CommSemiring R] (T : Type u) [Category.{v} T]
    [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] :
    IsAlgebraicTriangulated.{w, vE, uE, v, u} R T =
      Nonempty (FrobeniusEnhancement.{w, vE, uE, v, u} R T) := rfl

theorem isAlgebraicTriangulated_iff (R : Type w) [CommSemiring R] (T : Type u) [Category.{v} T]
    [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] :
    IsAlgebraicTriangulated.{w, vE, uE, v, u} R T ↔
      Nonempty (FrobeniusEnhancement.{w, vE, uE, v, u} R T) := Iff.rfl

namespace FrobeniusEnhancement

section Basic
variable {R : Type w} [CommSemiring R] {T : Type u} [Category.{v} T]
  [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (enh : FrobeniusEnhancement.{w, vE, uE, v, u} R T)

include enh in
theorem isAlgebraicTriangulated : IsAlgebraicTriangulated.{w, vE, uE, v, u} R T := ⟨enh⟩

/-- Bundled equivalence `enh.exact.ProjectiveStableCategory ≌ T` of a Frobenius enhancement. -/
noncomputable def equivalence : enh.exact.ProjectiveStableCategory ≌ T :=
  enh.toTarget.asEquivalence

theorem equivalence_def : enh.equivalence = enh.toTarget.asEquivalence := rfl

@[simp, grind =]
theorem equivalence_functor : enh.equivalence.functor = enh.toTarget := rfl

instance instAdditiveEquivalenceFunctor : enh.equivalence.functor.Additive := by
  rw [equivalence_functor]; infer_instance

instance instLinearEquivalenceFunctor : enh.equivalence.functor.Linear R := by
  rw [equivalence_functor]; infer_instance

/-- `ℤ`-shift structure on `enh.exact.ProjectiveStableCategory` from `enh.isFrobenius`. -/
@[instance_reducible]
noncomputable def stableHasShift : HasShift enh.exact.ProjectiveStableCategory ℤ :=
  enh.isFrobenius.stableHasShift

theorem stableShiftFunctor_additive (n : ℤ) :
    let := enh.stableHasShift; (shiftFunctor enh.exact.ProjectiveStableCategory n).Additive :=
  enh.isFrobenius.stableShiftFunctor_additive n

/-- Happel's pretriangulated structure on `enh.exact.ProjectiveStableCategory`. -/
@[instance_reducible]
noncomputable def stablePretriangulated :
    let := enh.stableHasShift; let := enh.stableShiftFunctor_additive
    Pretriangulated enh.exact.ProjectiveStableCategory :=
  enh.isFrobenius.stablePretriangulated

/-- `ℤ`-shift commutation structure on `enh.equivalence.functor`. -/
@[instance_reducible]
noncomputable def commShiftEquivalenceFunctor :
    let := enh.stableHasShift; enh.equivalence.functor.CommShift ℤ :=
  enh.commShiftToTarget

/-- `ℤ`-shift commutation structure on `enh.equivalence.inverse`. -/
@[instance_reducible]
noncomputable def commShiftEquivalenceInverse :
    let := enh.stableHasShift; let := enh.commShiftEquivalenceFunctor
    enh.equivalence.inverse.CommShift ℤ :=
  let := enh.stableHasShift; let := enh.commShiftEquivalenceFunctor
  enh.equivalence.commShiftInverse ℤ

theorem commShiftEquivalence :
    let := enh.stableHasShift; let := enh.commShiftEquivalenceFunctor
    let := enh.commShiftEquivalenceInverse
    enh.equivalence.CommShift ℤ := by
  let := enh.stableHasShift; let := enh.commShiftEquivalenceFunctor
  exact enh.equivalence.commShift_of_functor ℤ

/-- `enh.equivalence` is a triangulated equivalence (`Equivalence.IsTriangulated`). -/
theorem isTriangulatedEquivalence :
    let := enh.stableHasShift; let := enh.stableShiftFunctor_additive
    let := enh.stablePretriangulated; let := enh.commShiftEquivalenceFunctor
    let := enh.commShiftEquivalenceInverse; let := enh.commShiftEquivalence
    enh.equivalence.IsTriangulated := by
  let := enh.stableHasShift; let := enh.stableShiftFunctor_additive
  let := enh.stablePretriangulated; let := enh.commShiftEquivalenceFunctor
  let := enh.commShiftEquivalenceInverse; let := enh.commShiftEquivalence
  exact Equivalence.IsTriangulated.mk' enh.equivalence enh.isTriangulatedToTarget

include enh in
/-- **Octahedral Axiom from a Frobenius Enhancement**: every pretriangulated category admitting a
Frobenius enhancement satisfies Verdier's octahedral axiom (`IsTriangulated T`), transported from
Happel's theorem on `enh.exact.ProjectiveStableCategory`. -/
theorem isTriangulatedTarget : IsTriangulated T := by
  let := enh.stableHasShift; let := enh.stableShiftFunctor_additive
  let := enh.stablePretriangulated; let := enh.commShiftEquivalenceFunctor
  let := enh.commShiftEquivalenceInverse; let := enh.commShiftEquivalence
  have := enh.isFrobenius.stableIsTriangulated; have := enh.isTriangulatedEquivalence
  exact IsTriangulated.of_fully_faithful_triangulated_functor enh.equivalence.inverse

end Basic

/-- Every algebraic pretriangulated category satisfies Verdier's octahedral axiom. -/
theorem IsAlgebraicTriangulated.isTriangulated
    {R : Type w} [CommSemiring R] {T : Type u} [Category.{v} T]
    [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (h : IsAlgebraicTriangulated.{w, vE, uE, v, u} R T) : IsTriangulated T :=
  h.some.isTriangulatedTarget

/-! ### 2. Tautological Enhancement, Equivalences, Karoubi Completion, and Full Subcategories -/

section Self
variable (R : Type w) [CommSemiring R] {E₀ : Type uE} [Category.{vE} E₀]
  [Preadditive E₀] [HasZeroObject E₀] [HasBinaryBiproducts E₀] [Linear R E₀]
  {exact : TauCeti.ExactStructure E₀} (hE : exact.IsFrobenius)

/-- Tautological `R`-linear Frobenius enhancement of `exact.ProjectiveStableCategory`. -/
noncomputable def ofFrobenius :
    let := hE.stableHasShift; let := hE.stableShiftFunctor_additive
    let := hE.stablePretriangulated
    FrobeniusEnhancement.{w, vE, uE, vE, uE} R exact.ProjectiveStableCategory :=
  let := hE.stableHasShift; let := hE.stableShiftFunctor_additive
  let := hE.stablePretriangulated
  { ExactCat := E₀, exact := exact, isFrobenius := hE
    toTarget := 𝟭 exact.ProjectiveStableCategory
    commShiftToTarget := inferInstance, isTriangulatedToTarget := inferInstance }

/-- Happel's projective stable category of any `R`-linear Frobenius exact category is algebraic. -/
theorem _root_.TauCeti.ExactStructure.IsFrobenius.isAlgebraicTriangulated :
    let := hE.stableHasShift; let := hE.stableShiftFunctor_additive
    let := hE.stablePretriangulated
    IsAlgebraicTriangulated.{w, vE, uE, vE, uE} R exact.ProjectiveStableCategory :=
  let := hE.stableHasShift; let := hE.stableShiftFunctor_additive
  let := hE.stablePretriangulated
  ⟨ofFrobenius R hE⟩

end Self

section Equiv
variable {R : Type w} [CommSemiring R]
  {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {T' : Type u'} [Category.{v'} T'] [HasZeroObject T'] [HasShift T' ℤ] [Preadditive T']
  [Linear R T'] [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']
  (enh : FrobeniusEnhancement.{w, vE, uE, v, u} R T)
  (e : T ≌ T') [e.functor.Additive] [e.functor.Linear R] [e.functor.CommShift ℤ]
  [e.functor.IsTriangulated]

/-- Transport of an `R`-linear Frobenius enhancement along an `R`-linear triangulated equivalence
`e : T ≌ T'`. -/
noncomputable def transEquiv : FrobeniusEnhancement.{w, vE, uE, v', u'} R T' where
  ExactCat := enh.ExactCat
  exact := enh.exact
  isFrobenius := enh.isFrobenius
  toTarget := enh.toTarget ⋙ e.functor
  commShiftToTarget := by
    let := enh.isFrobenius.stableHasShift; let := enh.commShiftToTarget; infer_instance
  isTriangulatedToTarget := by
    let := enh.isFrobenius.stableHasShift; let := enh.isFrobenius.stableShiftFunctor_additive
    let := enh.isFrobenius.stablePretriangulated; let := enh.commShiftToTarget
    have := enh.isTriangulatedToTarget; infer_instance

@[simp] theorem transEquiv_ExactCat : (enh.transEquiv e).ExactCat = enh.ExactCat := rfl

@[simp, grind =] theorem transEquiv_toTarget :
    (enh.transEquiv e).toTarget = enh.toTarget ⋙ e.functor := rfl

end Equiv

/-- `IsAlgebraicTriangulated` is preserved along any `R`-linear triangulated equivalence
`e : T ≌ T'`. -/
theorem IsAlgebraicTriangulated.of_equivalence
    {R : Type w} [CommSemiring R]
    {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {T' : Type u'} [Category.{v'} T'] [HasZeroObject T'] [HasShift T' ℤ] [Preadditive T']
    [Linear R T'] [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']
    (h : IsAlgebraicTriangulated.{w, vE, uE, v, u} R T)
    (e : T ≌ T') [e.functor.Additive] [e.functor.Linear R] [e.functor.CommShift ℤ]
    [e.functor.IsTriangulated] :
    IsAlgebraicTriangulated.{w, vE, uE, v', u'} R T' :=
  ⟨h.some.transEquiv e⟩

/-- Bidirectional invariance of `IsAlgebraicTriangulated` along an `R`-linear triangulated
equivalence `e : T ≌ T'`. -/
theorem isAlgebraicTriangulated_iff_of_equivalence
    {R : Type w} [CommSemiring R]
    {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {T' : Type u'} [Category.{v'} T'] [HasZeroObject T'] [HasShift T' ℤ] [Preadditive T']
    [Linear R T'] [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']
    (e : T ≌ T') [e.functor.Additive] [e.functor.Linear R] [e.functor.CommShift ℤ]
    [e.functor.IsTriangulated] :
    IsAlgebraicTriangulated.{w, vE, uE, v, u} R T ↔
      IsAlgebraicTriangulated.{w, vE, uE, v', u'} R T' := by
  let : e.symm.functor.Additive := e.inverse_additive
  let : e.symm.functor.Linear R := e.inverseLinear R
  let := e.commShiftInverse ℤ; let := e.commShift_of_functor ℤ
  have : e.IsTriangulated := Equivalence.IsTriangulated.mk' e inferInstance
  exact ⟨fun h => IsAlgebraicTriangulated.of_equivalence h e,
    fun h => IsAlgebraicTriangulated.of_equivalence h e.symm⟩

section Karoubi
variable {R : Type w} [CommSemiring R] {T : Type u} [Category.{v} T]
  [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (enh : FrobeniusEnhancement.{w, vE, uE, v, u} R T) [IsIdempotentComplete T]

theorem isIdempotentComplete_projectiveStableCategory :
    IsIdempotentComplete enh.exact.ProjectiveStableCategory :=
  CategoryTheory.Idempotents.Equivalence.isIdempotentComplete
    enh.toTarget.asEquivalence.symm inferInstance

/-- When `T` is idempotent complete, `enh.isFrobenius.karoubiStableFunctor` is an equivalence. -/
theorem isEquivalence_karoubiStableFunctor :
    enh.isFrobenius.karoubiStableFunctor.IsEquivalence := by
  let := enh.isIdempotentComplete_projectiveStableCategory
  have := enh.isFrobenius.karoubiStableFunctorFullyFaithful.full
  have : enh.isFrobenius.karoubiStableFunctor.EssSurj :=
    { mem_essImage Y := by
        obtain ⟨X, ⟨r⟩⟩ := enh.isFrobenius.nonempty_retract_karoubiStableFunctor_obj Y
        exact enh.isFrobenius.karoubiStableFunctor.essImage.prop_of_retract r
          (Functor.obj_mem_essImage _ X) }
  exact {}

omit [IsIdempotentComplete T] in
instance instAdditiveKaroubiStableFunctor : enh.isFrobenius.karoubiStableFunctor.Additive := by
  have hEq : enh.isFrobenius.karoubiStableFunctor =
      enh.exact.projectiveStableIdeal.map enh.exact.karoubi.projectiveStableIdeal
        (toKaroubi enh.ExactCat)
        (enh.exact.stableConflationExact_toKaroubi.projectiveStableIdeal_le_comap
          enh.isFrobenius) :=
    TauCeti.StableConflationExact.stableFunctor_eq_map _ _
  rw [hEq]; infer_instance

omit [IsIdempotentComplete T] in
instance instLinearKaroubiStableFunctor : enh.isFrobenius.karoubiStableFunctor.Linear R := by
  have : (toKaroubi enh.ExactCat).Linear R := { map_smul := fun f r => by ext; simp }
  have hEq : enh.isFrobenius.karoubiStableFunctor =
      enh.exact.projectiveStableIdeal.map enh.exact.karoubi.projectiveStableIdeal
        (toKaroubi enh.ExactCat)
        (enh.exact.stableConflationExact_toKaroubi.projectiveStableIdeal_le_comap
          enh.isFrobenius) :=
    TauCeti.StableConflationExact.stableFunctor_eq_map _ _
  rw [hEq]; infer_instance

/-- **Karoubi-Complete Upgrade of a Frobenius Enhancement**: when `T` is idempotent complete, `enh`
upgrades canonically to an `R`-linear Frobenius enhancement `enh.karoubi` with idempotent-complete
carrier `Karoubi enh.ExactCat`. -/
noncomputable def karoubi : FrobeniusEnhancement.{w, vE, max uE vE, v, u} R T :=
  let _ := enh.isEquivalence_karoubiStableFunctor
  let eK := enh.isFrobenius.karoubiStableFunctor.asEquivalence
  let _ : eK.functor.Additive := inferInstanceAs enh.isFrobenius.karoubiStableFunctor.Additive
  let _ : eK.functor.Linear R := inferInstanceAs (enh.isFrobenius.karoubiStableFunctor.Linear R)
  let _ : eK.inverse.Additive := eK.inverse_additive
  let _ : eK.inverse.Linear R := eK.inverseLinear R
  { ExactCat := Karoubi enh.ExactCat
    exact := enh.exact.karoubi
    isFrobenius := enh.isFrobenius.karoubi
    toTarget := eK.inverse ⋙ enh.toTarget
    commShiftToTarget := by
      let := enh.isFrobenius.stableHasShift; let := enh.isFrobenius.karoubi.stableHasShift
      let : eK.functor.CommShift ℤ :=
        enh.exact.stableConflationExact_toKaroubi.stableFunctorCommShift
          enh.isFrobenius enh.isFrobenius.karoubi
      let := eK.commShiftInverse ℤ; let := enh.commShiftToTarget; infer_instance
    isTriangulatedToTarget := by
      let := enh.isFrobenius.stableHasShift; let := enh.isFrobenius.stableShiftFunctor_additive
      let := enh.isFrobenius.stablePretriangulated; let := enh.isFrobenius.karoubi.stableHasShift
      let := enh.isFrobenius.karoubi.stableShiftFunctor_additive
      let := enh.isFrobenius.karoubi.stablePretriangulated
      let : eK.functor.CommShift ℤ :=
        enh.exact.stableConflationExact_toKaroubi.stableFunctorCommShift
          enh.isFrobenius enh.isFrobenius.karoubi
      let := eK.commShiftInverse ℤ; let := eK.commShift_of_functor ℤ
      let := enh.commShiftToTarget; have := enh.isTriangulatedToTarget
      have : eK.IsTriangulated :=
        Equivalence.IsTriangulated.mk' eK enh.isFrobenius.karoubiStableFunctor_isTriangulated
      infer_instance }

@[simp] theorem karoubi_ExactCat : (enh.karoubi).ExactCat = Karoubi enh.ExactCat := rfl

instance instIsIdempotentCompleteKaroubiExactCat : IsIdempotentComplete (enh.karoubi).ExactCat :=
  inferInstanceAs (IsIdempotentComplete (Karoubi enh.ExactCat))

end Karoubi

section Subcategory
variable {R : Type w} [CommSemiring R] {T : Type u} [Category.{v} T]
  [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (enh : FrobeniusEnhancement.{w, vE, uE, v, u} R T)

/-- Inverse image in `enh.ExactCat` of `P : ObjectProperty T` along
`enh.exact.projectiveStableFunctor ⋙ enh.toTarget`. -/
def preimageObjProp (P : ObjectProperty T) : ObjectProperty enh.ExactCat :=
  P.inverseImage (enh.exact.projectiveStableFunctor ⋙ enh.toTarget)

theorem preimageObjProp_def (P : ObjectProperty T) :
    enh.preimageObjProp P = P.inverseImage (enh.exact.projectiveStableFunctor ⋙ enh.toTarget) :=
  rfl

@[simp, grind =]
theorem preimageObjProp_iff (P : ObjectProperty T) (X : enh.ExactCat) :
    enh.preimageObjProp P X ↔
      P (enh.toTarget.obj (enh.exact.projectiveStableFunctor.obj X)) := Iff.rfl

private theorem map_stableConflationTriangle_mem {S : ShortComplex enh.ExactCat}
    (hS : enh.exact.Conflation S) :
    let := enh.isFrobenius.stableHasShift
    let := enh.commShiftToTarget
    enh.toTarget.mapTriangle.obj (enh.isFrobenius.stableConflationTriangle S hS) ∈
      distTriang T := by
  let := enh.isFrobenius.stableHasShift; let := enh.isFrobenius.stableShiftFunctor_additive
  let := enh.isFrobenius.stablePretriangulated; let := enh.commShiftToTarget
  have := enh.isTriangulatedToTarget
  exact enh.toTarget.map_distinguished _ (by
    rw [enh.isFrobenius.stablePretriangulated_distinguishedTriangles]
    exact enh.isFrobenius.stableConflationTriangle_mem S hS)

variable (P : ObjectProperty T) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

omit [P.IsTriangulated] in
instance instIsClosedUnderIsomorphismsPreimageObjProp :
    (enh.preimageObjProp P).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((P.inverseImage _).IsClosedUnderIsomorphisms)

theorem preimageObjProp_of_isZero {X : enh.ExactCat} (hX : IsZero X) :
    enh.preimageObjProp P X :=
  P.prop_of_isZero (enh.toTarget.map_isZero (enh.exact.projectiveStableFunctor.map_isZero hX))

instance instContainsZeroPreimageObjProp : (enh.preimageObjProp P).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, enh.preimageObjProp_of_isZero P (isZero_zero _)⟩

theorem preimageObjProp_of_isProjective {X : enh.ExactCat} (hX : enh.exact.isProjective X) :
    enh.preimageObjProp P X :=
  P.prop_of_isZero (enh.toTarget.map_isZero
    ((enh.exact.isZero_projectiveStableFunctor_obj_iff X).2 hX))

/-- `enh.preimageObjProp P` is extension-closed in `enh.exact`. -/
theorem isExtensionClosed_preimageObjProp :
    enh.exact.IsExtensionClosed (enh.preimageObjProp P) where
  prop_X₂ {S} hS h₁ h₃ := by
    let := enh.isFrobenius.stableHasShift; let := enh.commShiftToTarget
    have hmem := enh.map_stableConflationTriangle_mem hS
    have h₁' := P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₁ S hS).symm)) h₁
    have h₃' := P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₃ S hS).symm)) h₃
    exact P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₂ S hS)))
      (P.ext_of_isTriangulatedClosed₂ _ hmem h₁' h₃')

instance instIsClosedUnderBinaryProductsPreimageObjProp :
    (enh.preimageObjProp P).IsClosedUnderBinaryProducts :=
  (enh.isExtensionClosed_preimageObjProp P).isClosedUnderBinaryProducts

/-- `enh.preimageObjProp P` satisfies `TauCeti.ExactStructure.IsFrobeniusSubcategory`. -/
theorem isFrobeniusSubcategory_preimageObjProp :
    enh.exact.IsFrobeniusSubcategory (enh.preimageObjProp P) where
  extensionClosed := enh.isExtensionClosed_preimageObjProp P
  contains_projectiveInjective X hX :=
    enh.preimageObjProp_of_isProjective P ((enh.exact.projectiveInjective_iff X).1 hX).1
  kernel_mem {S} hS hX₂ h₃ := by
    let := enh.isFrobenius.stableHasShift; let := enh.commShiftToTarget
    have hmem := enh.map_stableConflationTriangle_mem hS
    have h₂' := P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₂ S hS).symm))
      (enh.preimageObjProp_of_isProjective P ((enh.exact.projectiveInjective_iff S.X₂).1 hX₂).1)
    have h₃' := P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₃ S hS).symm)) h₃
    exact P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₁ S hS)))
      (P.ext_of_isTriangulatedClosed₁ _ hmem h₂' h₃')
  cokernel_mem {S} hS hX₂ h₁ := by
    let := enh.isFrobenius.stableHasShift; let := enh.commShiftToTarget
    have hmem := enh.map_stableConflationTriangle_mem hS
    have h₁' := P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₁ S hS).symm)) h₁
    have h₂' := P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₂ S hS).symm))
      (enh.preimageObjProp_of_isProjective P ((enh.exact.projectiveInjective_iff S.X₂).1 hX₂).1)
    exact P.prop_of_iso (enh.toTarget.mapIso (eqToIso
      (enh.isFrobenius.stableConflationTriangle_obj₃ S hS)))
      (P.ext_of_isTriangulatedClosed₃ _ hmem h₁' h₂')

/-- Exact structure on `(enh.preimageObjProp P).FullSubcategory` inherited from `enh.exact`. -/
noncomputable abbrev preimageExact :
    TauCeti.ExactStructure (enh.preimageObjProp P).FullSubcategory :=
  enh.exact.fullSubcategory (enh.preimageObjProp P) (enh.isExtensionClosed_preimageObjProp P)

theorem preimageExact_isFrobenius : (enh.preimageExact P).IsFrobenius :=
  (enh.isFrobeniusSubcategory_preimageObjProp P).isFrobenius enh.isFrobenius

omit [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] in
instance instIsIdempotentCompletePreimageFullSubcategory [IsIdempotentComplete enh.ExactCat]
    [P.IsStableUnderRetracts] :
    IsIdempotentComplete (enh.preimageObjProp P).FullSubcategory := by
  have : (enh.preimageObjProp P).IsStableUnderRetracts :=
    { of_retract r hY := P.prop_of_retract
        (r.map (enh.exact.projectiveStableFunctor ⋙ enh.toTarget)) hY }
  exact CategoryTheory.ObjectProperty.isIdempotentComplete_fullSubcategory
    (enh.preimageObjProp P)

/-- Fully faithful stable inclusion from `(enh.preimageExact P).ProjectiveStableCategory` into
`enh.exact.ProjectiveStableCategory`. -/
noncomputable abbrev preimageStableInclusion :
    (enh.preimageExact P).ProjectiveStableCategory ⥤ enh.exact.ProjectiveStableCategory :=
  ((enh.isFrobeniusSubcategory_preimageObjProp P).stableConflationExact_ι
    enh.isFrobenius).stableFunctor (enh.preimageExact_isFrobenius P)

instance instFullPreimageStableInclusion : (enh.preimageStableInclusion P).Full :=
  TauCeti.StableConflationExact.stableFunctor_full _ _

instance instFaithfulPreimageStableInclusion : (enh.preimageStableInclusion P).Faithful :=
  (enh.isFrobeniusSubcategory_preimageObjProp P).stableFunctor_ι_faithful enh.isFrobenius

instance instAdditivePreimageStableInclusion : (enh.preimageStableInclusion P).Additive := by
  have hEq : enh.preimageStableInclusion P =
      (enh.preimageExact P).projectiveStableIdeal.map enh.exact.projectiveStableIdeal
        (enh.preimageObjProp P).ι
        (((enh.isFrobeniusSubcategory_preimageObjProp P).stableConflationExact_ι
          enh.isFrobenius).projectiveStableIdeal_le_comap (enh.preimageExact_isFrobenius P)) :=
    TauCeti.StableConflationExact.stableFunctor_eq_map _ _
  rw [hEq]; infer_instance

instance instLinearPreimageStableInclusion : (enh.preimageStableInclusion P).Linear R := by
  have hEq : enh.preimageStableInclusion P =
      (enh.preimageExact P).projectiveStableIdeal.map enh.exact.projectiveStableIdeal
        (enh.preimageObjProp P).ι
        (((enh.isFrobeniusSubcategory_preimageObjProp P).stableConflationExact_ι
          enh.isFrobenius).projectiveStableIdeal_le_comap (enh.preimageExact_isFrobenius P)) :=
    TauCeti.StableConflationExact.stableFunctor_eq_map _ _
  rw [hEq]; infer_instance

/-- Canonical comparison functor `(enh.preimageExact P).ProjectiveStableCategory ⥤
P.FullSubcategory` lifting `enh.preimageStableInclusion P ⋙ enh.toTarget` along `P.ι`. -/
noncomputable def preimageToFullSubcategory :
    (enh.preimageExact P).ProjectiveStableCategory ⥤ P.FullSubcategory :=
  P.lift (enh.preimageStableInclusion P ⋙ enh.toTarget) (by
    rintro ⟨X⟩
    have hobj := TauCeti.StableConflationExact.stableFunctor_obj_projectiveStableFunctor_obj
      ((enh.isFrobeniusSubcategory_preimageObjProp P).stableConflationExact_ι enh.isFrobenius)
      (enh.preimageExact_isFrobenius P) X
    change P (enh.toTarget.obj ((enh.preimageStableInclusion P).obj
      ((enh.preimageExact P).projectiveStableFunctor.obj X)))
    rw [hobj]
    exact X.property)

/-- Natural isomorphism identifying `enh.preimageToFullSubcategory P ⋙ P.ι` with
`enh.preimageStableInclusion P ⋙ enh.toTarget`. -/
noncomputable def preimageToFullSubcategoryCompιIso :
    enh.preimageToFullSubcategory P ⋙ P.ι ≅ enh.preimageStableInclusion P ⋙ enh.toTarget :=
  P.liftCompιIso _ _

instance instFullPreimageToFullSubcategory : (enh.preimageToFullSubcategory P).Full :=
  Functor.Full.of_comp_faithful_iso (enh.preimageToFullSubcategoryCompιIso P)

instance instFaithfulPreimageToFullSubcategory : (enh.preimageToFullSubcategory P).Faithful :=
  Functor.Faithful.of_comp_iso (enh.preimageToFullSubcategoryCompιIso P)

instance instEssSurjPreimageToFullSubcategory : (enh.preimageToFullSubcategory P).EssSurj where
  mem_essImage Y := by
    obtain ⟨Z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage enh.toTarget Y.obj
    obtain ⟨X⟩ := Z
    let X' : (enh.preimageObjProp P).FullSubcategory := ⟨X, P.prop_of_iso e.symm Y.property⟩
    have hobj := TauCeti.StableConflationExact.stableFunctor_obj_projectiveStableFunctor_obj
      ((enh.isFrobeniusSubcategory_preimageObjProp P).stableConflationExact_ι enh.isFrobenius)
      (enh.preimageExact_isFrobenius P) X'
    refine ⟨(enh.preimageExact P).projectiveStableFunctor.obj X',
      ⟨P.fullyFaithfulι.preimageIso ?_⟩⟩
    exact ((enh.preimageToFullSubcategoryCompιIso P).app _) ≪≫
      enh.toTarget.mapIso (eqToIso hobj) ≪≫ e

instance instIsEquivalencePreimageToFullSubcategory :
    (enh.preimageToFullSubcategory P).IsEquivalence := {}

instance instAdditivePreimageToFullSubcategory : (enh.preimageToFullSubcategory P).Additive := by
  dsimp [preimageToFullSubcategory]; infer_instance

instance instLinearPreimageToFullSubcategory : (enh.preimageToFullSubcategory P).Linear R := by
  have : (enh.preimageToFullSubcategory P ⋙ P.ι).Linear R :=
    Functor.linear_of_iso R (enh.preimageToFullSubcategoryCompιIso P).symm
  exact Functor.linear_of_comp_faithful R _ P.ι

/-- **Restriction of a Frobenius Enhancement to a Triangulated Full Subcategory**: every
isomorphism-closed triangulated full subcategory `P.FullSubcategory` of `T` inherits an `R`-linear
Frobenius enhancement from `enh`. -/
noncomputable def fullSubcategory : FrobeniusEnhancement.{w, vE, uE, v, u} R P.FullSubcategory where
  ExactCat := (enh.preimageObjProp P).FullSubcategory
  exact := enh.preimageExact P
  isFrobenius := enh.preimageExact_isFrobenius P
  toTarget := enh.preimageToFullSubcategory P
  commShiftToTarget := by
    let := (enh.preimageExact_isFrobenius P).stableHasShift
    let := enh.isFrobenius.stableHasShift; let := enh.commShiftToTarget
    let := ((enh.isFrobeniusSubcategory_preimageObjProp P).stableConflationExact_ι
      enh.isFrobenius).stableFunctorCommShift (enh.preimageExact_isFrobenius P) enh.isFrobenius
    exact inferInstanceAs ((P.lift _ _).CommShift ℤ)
  isTriangulatedToTarget := by
    let := (enh.preimageExact_isFrobenius P).stableHasShift
    let := (enh.preimageExact_isFrobenius P).stableShiftFunctor_additive
    let := (enh.preimageExact_isFrobenius P).stablePretriangulated
    let := enh.isFrobenius.stableHasShift; let := enh.isFrobenius.stableShiftFunctor_additive
    let := enh.isFrobenius.stablePretriangulated; let := enh.commShiftToTarget
    have := enh.isTriangulatedToTarget
    let := ((enh.isFrobeniusSubcategory_preimageObjProp P).stableConflationExact_ι
      enh.isFrobenius).stableFunctorCommShift (enh.preimageExact_isFrobenius P) enh.isFrobenius
    have := ((enh.isFrobeniusSubcategory_preimageObjProp P).stableConflationExact_ι
      enh.isFrobenius).stableFunctorIsTriangulated
      (enh.preimageExact_isFrobenius P) enh.isFrobenius
    exact inferInstanceAs ((P.lift _ _).IsTriangulated)

end Subcategory

/-- Every isomorphism-closed triangulated full subcategory of an algebraic pretriangulated category
is algebraic. -/
theorem _root_.CategoryTheory.Triangulated.IsAlgebraicTriangulated.fullSubcategory
    {R : Type w} [CommSemiring R] {T : Type u} [Category.{v} T]
    [HasZeroObject T] [HasShift T ℤ] [Preadditive T] [Linear R T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (h : IsAlgebraicTriangulated.{w, vE, uE, v, u} R T)
    (P : ObjectProperty T) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    IsAlgebraicTriangulated.{w, vE, uE, v, u} R P.FullSubcategory :=
  ⟨h.some.fullSubcategory P⟩

end FrobeniusEnhancement

end CategoryTheory.Triangulated

/-! ### 3. Componentwise-Split Frobenius Enhancement of Bounded Homotopy Categories -/

namespace CochainComplex

section BoundedClosure
variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]

instance instContainsZeroBounded : (CochainComplex.bounded C).ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero _, (CochainComplex.bounded_iff C 0).2 ⟨0, 0, inferInstance, inferInstance⟩⟩

variable [HasBinaryBiproducts C]

/-- `CochainComplex.bounded C` is extension-closed in the componentwise-split exact structure on
`CochainComplex C ℤ`. -/
theorem isExtensionClosed_bounded :
    ((TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)).IsExtensionClosed
      (CochainComplex.bounded C) where
  prop_X₂ {S} hS h₁ h₃ := by
    obtain ⟨s₁, hs₁⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X C S.X₁).1 h₁
    obtain ⟨s₃, hs₃⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X C S.X₃).1 h₃
    classical
    refine (CochainComplex.bounded_iff_exists_finset_isZero_X C S.X₂).2 ⟨s₁ ∪ s₃, fun i hi => ?_⟩
    rw [Finset.mem_union, not_or] at hi
    obtain ⟨σ⟩ := (TauCeti.ExactStructure.split_conflation _).1
      ((TauCeti.ExactStructure.homologicalComplex_conflation_iff _ _ _).1 hS i)
    refine IsZero.of_iso ?_ σ.isoBinaryBiproduct
    rw [biprod_isZero_iff]
    exact ⟨hs₁ i hi.1, hs₃ i hi.2⟩

instance instIsClosedUnderBinaryProductsBounded :
    (CochainComplex.bounded C).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_bounded C).isClosedUnderBinaryProducts

end BoundedClosure

namespace Bounded

section ExactStructure
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

variable (C) in
/-- **Componentwise-Split Exact Structure on Bounded Cochain Complexes**: inherited from
`(TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)` on `CochainComplex C ℤ`. -/
noncomputable def splitExactStructure : TauCeti.ExactStructure (CochainComplex.Bounded C) :=
  ((TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)).fullSubcategory
    (CochainComplex.bounded C) (isExtensionClosed_bounded C)

variable (C) in
theorem splitExactStructure_def :
    splitExactStructure C =
      ((TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)).fullSubcategory
        (CochainComplex.bounded C) (isExtensionClosed_bounded C) := rfl

@[simp, grind =]
theorem splitExactStructure_conflation_iff (S : ShortComplex (CochainComplex.Bounded C)) :
    (splitExactStructure C).Conflation S ↔
      ∀ n : ℤ, Nonempty (((S.map (ι C)).map (eval C (.up ℤ) n)).Splitting) := by
  rw [splitExactStructure_def, TauCeti.ExactStructure.fullSubcategory_conflation_iff,
    TauCeti.ExactStructure.homologicalComplex_conflation_iff]
  exact forall_congr' fun n => TauCeti.ExactStructure.split_conflation _

section NoZero
omit [HasZeroObject C]

private theorem ι_map_mappingConeTriangle_mor₃ {K L : CochainComplex.Bounded C} (φ : K ⟶ L) :
    (ι C).map (mappingConeTriangle φ).mor₃ =
      (CochainComplex.mappingCone.triangle φ.hom).mor₃ ≫
        ((ι C).commShiftIso (1 : ℤ)).inv.app K := by
  have h := (ιMapTriangleMappingConeTriangleIso φ).hom.comm₃
  rw [← cancel_mono (((ι C).commShiftIso (1 : ℤ)).hom.app K)]
  simpa using h

/-- Degreewise-split deflation `mappingCone φ ⟶ K⟦1⟧` (`-(mappingConeTriangle φ).mor₃`). -/
noncomputable def coneProjection {K L : CochainComplex.Bounded C} (φ : K ⟶ L) :
    mappingCone φ ⟶ K⟦(1 : ℤ)⟧ :=
  -(mappingConeTriangle φ).mor₃

theorem coneProjection_def {K L : CochainComplex.Bounded C} (φ : K ⟶ L) :
    coneProjection φ = -(mappingConeTriangle φ).mor₃ := rfl

@[reassoc]
theorem inr_comp_coneProjection {K L : CochainComplex.Bounded C} (φ : K ⟶ L) :
    (mappingConeTriangle φ).mor₂ ≫ coneProjection φ = 0 := by
  apply (ι C).map_injective
  rw [Functor.map_comp, coneProjection_def, Functor.map_neg, Functor.map_zero, Preadditive.comp_neg,
    neg_eq_zero, ι_map_mappingConeTriangle_mor₃]
  change CochainComplex.mappingCone.inr φ.hom ≫ _ = 0
  rw [CochainComplex.mappingCone.inr_triangleδ_assoc, zero_comp]

/-- Standard short complex `L ⟶ mappingCone φ ⟶ K⟦1⟧` of bounded cochain complexes. -/
@[implicit_reducible, simps]
noncomputable def coneSequence {K L : CochainComplex.Bounded C} (φ : K ⟶ L) :
    ShortComplex (CochainComplex.Bounded C) :=
  ShortComplex.mk (mappingConeTriangle φ).mor₂ (coneProjection φ) (inr_comp_coneProjection φ)

/-- Induced morphism `mappingCone φ₁ ⟶ mappingCone φ₂` of bounded mapping cones. -/
noncomputable def mappingConeMap {K₁ L₁ K₂ L₂ : CochainComplex.Bounded C}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    mappingCone φ₁ ⟶ mappingCone φ₂ :=
  ObjectProperty.homMk (CochainComplex.mappingCone.map φ₁.hom φ₂.hom a.hom b.hom
    (congrArg InducedCategory.Hom.hom comm))

@[reassoc]
theorem inr_comp_mappingConeMap {K₁ L₁ K₂ L₂ : CochainComplex.Bounded C}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (mappingConeTriangle φ₁).mor₂ ≫ mappingConeMap φ₁ φ₂ a b comm =
      b ≫ (mappingConeTriangle φ₂).mor₂ := by
  apply (ι C).map_injective
  have h := (CochainComplex.mappingCone.triangleMap φ₁.hom φ₂.hom a.hom b.hom
    (congrArg InducedCategory.Hom.hom comm)).comm₂
  have h₁ : (ι C).map (mappingConeTriangle φ₁).mor₂ = CochainComplex.mappingCone.inr φ₁.hom := rfl
  have h₂ : (ι C).map (mappingConeTriangle φ₂).mor₂ = CochainComplex.mappingCone.inr φ₂.hom := rfl
  have hm : (ι C).map (mappingConeMap φ₁ φ₂ a b comm) =
      CochainComplex.mappingCone.map φ₁.hom φ₂.hom a.hom b.hom
        (congrArg InducedCategory.Hom.hom comm) := rfl
  rw [Functor.map_comp, Functor.map_comp, h₁, h₂, hm]
  exact h

@[reassoc]
theorem mappingConeMap_comp_mor₃ {K₁ L₁ K₂ L₂ : CochainComplex.Bounded C}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    mappingConeMap φ₁ φ₂ a b comm ≫ (mappingConeTriangle φ₂).mor₃ =
      (mappingConeTriangle φ₁).mor₃ ≫ a⟦(1 : ℤ)⟧' := by
  apply (ι C).map_injective
  rw [Functor.map_comp, Functor.map_comp, ι_map_mappingConeTriangle_mor₃,
    ι_map_mappingConeTriangle_mor₃]
  have h : CochainComplex.mappingCone.map φ₁.hom φ₂.hom a.hom b.hom
      (congrArg InducedCategory.Hom.hom comm) ≫ (CochainComplex.mappingCone.triangle φ₂.hom).mor₃ =
      (CochainComplex.mappingCone.triangle φ₁.hom).mor₃ ≫ ((ι C).map a)⟦(1 : ℤ)⟧' :=
    ((CochainComplex.mappingCone.triangleMap φ₁.hom φ₂.hom a.hom b.hom
      (congrArg InducedCategory.Hom.hom comm)).comm₃).symm
  have hmap : (ι C).map (mappingConeMap φ₁ φ₂ a b comm) =
      CochainComplex.mappingCone.map φ₁.hom φ₂.hom a.hom b.hom
        (congrArg InducedCategory.Hom.hom comm) := rfl
  rw [hmap, reassoc_of% h, Category.assoc]
  congr 1
  exact ((ι C).commShiftIso (1 : ℤ)).inv.naturality a

@[reassoc]
theorem mappingConeMap_comp_coneProjection {K₁ L₁ K₂ L₂ : CochainComplex.Bounded C}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    mappingConeMap φ₁ φ₂ a b comm ≫ coneProjection φ₂ =
      coneProjection φ₁ ≫ a⟦(1 : ℤ)⟧' := by
  simp only [coneProjection_def, Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
  exact mappingConeMap_comp_mor₃ φ₁ φ₂ a b comm

end NoZero

/-- Every `coneSequence φ` (`L ⟶ mappingCone φ ⟶ K⟦1⟧`) is a conflation for
`splitExactStructure C`. -/
theorem conflation_coneSequence {K L : CochainComplex.Bounded C} (φ : K ⟶ L) :
    (splitExactStructure C).Conflation (coneSequence φ) := by
  rw [splitExactStructure_def, TauCeti.ExactStructure.fullSubcategory_conflation_iff]
  have hS₀ : ((TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)).Conflation
      (CochainComplex.mappingCone.triangleRotateShortComplex φ.hom) := by
    rw [TauCeti.ExactStructure.homologicalComplex_conflation_iff]
    exact fun n => (TauCeti.ExactStructure.split C).conflation_of_splitting
      (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ.hom n)
  refine ((TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)).conflation_of_iso ?_ hS₀
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (-((ι C).commShiftIso (1 : ℤ)).symm.app K) ?_ ?_
  · change 𝟙 L.obj ≫ (ι C).map (mappingConeTriangle φ).mor₂ =
      CochainComplex.mappingCone.inr φ.hom ≫ 𝟙 (CochainComplex.mappingCone φ.hom)
    simp
  · change 𝟙 (CochainComplex.mappingCone φ.hom) ≫ (ι C).map (coneProjection φ) =
      (CochainComplex.mappingCone.triangle φ.hom).mor₃ ≫ (-((ι C).commShiftIso (1 : ℤ)).inv.app K)
    rw [Category.id_comp, coneProjection_def, Functor.map_neg, ι_map_mappingConeTriangle_mor₃,
      Preadditive.comp_neg]

theorem isInjective_of_homotopy {K : CochainComplex.Bounded C} (h : Homotopy (𝟙 K.obj) 0) :
    (splitExactStructure C).isInjective K :=
  TauCeti.ExactStructure.isInjective_fullSubcategory_of_isInjective (isExtensionClosed_bounded C) K
    (TauCeti.ExactStructure.homologicalComplex_split_isInjective_of_homotopy h)

theorem isProjective_of_homotopy {K : CochainComplex.Bounded C} (h : Homotopy (𝟙 K.obj) 0) :
    (splitExactStructure C).isProjective K :=
  TauCeti.ExactStructure.isProjective_fullSubcategory_of_isProjective
    (isExtensionClosed_bounded C) K
    (TauCeti.ExactStructure.homologicalComplex_split_isProjective_of_homotopy h)

theorem conflation_map_shiftFunctor (S : ShortComplex (CochainComplex.Bounded C))
    (hS : (splitExactStructure C).Conflation S) (n : ℤ) :
    (splitExactStructure C).Conflation (S.map (CategoryTheory.shiftFunctor _ n)) := by
  rw [splitExactStructure_def, TauCeti.ExactStructure.fullSubcategory_conflation_iff] at hS ⊢
  have hcomm : (S.map (CategoryTheory.shiftFunctor _ n)).map (ι C) ≅
      (S.map (ι C)).map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) :=
    eqToIso (by rw [← ShortComplex.map_comp]) ≪≫
      S.mapNatIso ((ι C).commShiftIso n) ≪≫
      eqToIso (ShortComplex.map_comp S (ι C) _)
  refine ((TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)).conflation_of_iso
    hcomm.symm ?_
  rw [TauCeti.ExactStructure.homologicalComplex_conflation_iff] at hS ⊢
  intro i
  obtain ⟨σ⟩ := (TauCeti.ExactStructure.split_conflation _).1 (hS (i + n))
  exact (TauCeti.ExactStructure.split_conflation _).2 ⟨σ⟩

/-- Canonical injective presentation `K ⟶ mappingCone (𝟙 K) ⟶ K⟦1⟧` of `K`. -/
noncomputable def coneInjectivePresentation (K : CochainComplex.Bounded C) :
    (splitExactStructure C).InjectivePresentation K where
  I := mappingCone (𝟙 K)
  K := K⟦(1 : ℤ)⟧
  i := (mappingConeTriangle (𝟙 K)).mor₂
  p := coneProjection (𝟙 K)
  zero := inr_comp_coneProjection (𝟙 K)
  conflation := conflation_coneSequence (𝟙 K)
  isInjective := isInjective_of_homotopy (CochainComplex.mappingCone.homotopyToZeroOfId K.obj)

variable (C) in
theorem splitExactStructure_enoughInjectives :
    (splitExactStructure C).EnoughInjectives :=
  ⟨fun K => ⟨coneInjectivePresentation K⟩⟩

@[simp, grind =]
theorem splitExactStructure_isInjective_iff (K : CochainComplex.Bounded C) :
    (splitExactStructure C).isInjective K ↔ Nonempty (Homotopy (𝟙 K.obj) 0) := by
  refine ⟨fun hK => ?_, fun ⟨h⟩ => isInjective_of_homotopy h⟩
  have hinf : (splitExactStructure C).IsInflation ((mappingConeTriangle (𝟙 K)).mor₂) :=
    (splitExactStructure C).isInflation_f (conflation_coneSequence (𝟙 K))
  obtain ⟨r, hr⟩ := TauCeti.ExactStructure.isInjective_iff.1 hK hinf (𝟙 K)
  have hr' : CochainComplex.mappingCone.inr (𝟙 K.obj) ≫ r.hom = 𝟙 K.obj :=
    congrArg InducedCategory.Hom.hom hr
  exact ⟨(Homotopy.ofEq (by simp [hr'])).trans
    ((((CochainComplex.mappingCone.homotopyToZeroOfId K.obj).compRight r.hom).compLeft
      (CochainComplex.mappingCone.inr (𝟙 K.obj))).trans (Homotopy.ofEq (by simp)))⟩

private theorem exists_splitExactStructure_isDeflation (K : CochainComplex.Bounded C) :
    ∃ (P : CochainComplex.Bounded C) (p : P ⟶ K),
      (splitExactStructure C).IsDeflation p ∧ Nonempty (Homotopy (𝟙 P.obj) 0) := by
  let S := (coneSequence (𝟙 K)).map (CategoryTheory.shiftFunctor _ (-1 : ℤ))
  have hS : (splitExactStructure C).Conflation S :=
    conflation_map_shiftFunctor _ (conflation_coneSequence (𝟙 K)) (-1 : ℤ)
  have hX₃ : S.X₃ = (CategoryTheory.shiftFunctor _ (1 : ℤ) ⋙
      CategoryTheory.shiftFunctor _ (-1 : ℤ)).obj K := by simp [S]
  let isoK : S.X₃ ≅ K :=
    eqToIso hX₃ ≪≫
      (shiftFunctorCompIsoId (CochainComplex.Bounded C) (1 : ℤ) (-1) (by omega)).app K
  let S' : ShortComplex (CochainComplex.Bounded C) :=
    ShortComplex.mk S.f (S.g ≫ isoK.hom) (by simp)
  have hS' : (splitExactStructure C).Conflation S' :=
    (splitExactStructure C).conflation_of_iso
      (ShortComplex.isoMk (S₁ := S) (S₂ := S') (Iso.refl _) (Iso.refl _) isoK (by simp [S'])
        (by simp [S'])) hS
  refine ⟨S.X₂, S.g ≫ isoK.hom, (splitExactStructure C).isDeflation_g hS', ?_⟩
  let X := mappingCone (𝟙 K)
  have h₀ : Homotopy (𝟙 X.obj) 0 := CochainComplex.mappingCone.homotopyToZeroOfId _
  let e : (X⟦(-1 : ℤ)⟧).obj ≅ X.obj⟦(-1 : ℤ)⟧ := ((ι C).commShiftIso (-1 : ℤ)).app X
  have he : S.X₂ = X⟦(-1 : ℤ)⟧ := by simp [S, X]
  let e' : S.X₂.obj ≅ X.obj⟦(-1 : ℤ)⟧ :=
    eqToIso (congrArg ObjectProperty.FullSubcategory.obj he) ≪≫ e
  have h₁ : Homotopy (𝟙 (X.obj⟦(-1 : ℤ)⟧)) 0 :=
    (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans
      ((h₀.shift (-1 : ℤ)).trans (Homotopy.ofEq (Functor.map_zero _ _ _)))
  exact ⟨(Homotopy.ofEq (by simp)).trans
    (((h₁.compLeft e'.hom).compRight e'.inv).trans (Homotopy.ofEq (by simp)))⟩

variable (C) in
theorem splitExactStructure_enoughProjectives :
    (splitExactStructure C).EnoughProjectives := by
  refine ⟨fun K => ?_⟩
  obtain ⟨P, p, hp, ⟨h⟩⟩ := exists_splitExactStructure_isDeflation K
  obtain ⟨Z, i, zero, hS⟩ := (TauCeti.ConflationClass.isDeflation_iff _ _).1 hp
  exact ⟨⟨Z, P, i, p, zero, hS, isProjective_of_homotopy h⟩⟩

@[simp, grind =]
theorem splitExactStructure_isProjective_iff (K : CochainComplex.Bounded C) :
    (splitExactStructure C).isProjective K ↔ Nonempty (Homotopy (𝟙 K.obj) 0) := by
  refine ⟨fun hK => ?_, fun ⟨h⟩ => isProjective_of_homotopy h⟩
  obtain ⟨P, p, hp, ⟨h⟩⟩ := exists_splitExactStructure_isDeflation K
  obtain ⟨s, hs⟩ := TauCeti.ExactStructure.isProjective_iff.1 hK hp (𝟙 K)
  have hs' : s.hom ≫ p.hom = 𝟙 K.obj := congrArg InducedCategory.Hom.hom hs
  exact ⟨(Homotopy.ofEq (by simp [hs'])).trans
    (((h.compRight p.hom).compLeft s.hom).trans (Homotopy.ofEq (by simp)))⟩

variable (C) in
/-- **Frobenius Theorem for Bounded Cochain Complexes**: `splitExactStructure C` is Frobenius, with
projective-injective objects precisely the contractible bounded cochain complexes. -/
theorem splitExactStructure_isFrobenius :
    (splitExactStructure C).IsFrobenius where
  enoughProjectives := splitExactStructure_enoughProjectives C
  enoughInjectives := splitExactStructure_enoughInjectives C
  projective_iff_injective K := by
    rw [splitExactStructure_isProjective_iff, splitExactStructure_isInjective_iff]

theorem splitExactStructure_factorsThrough_of_homotopy
    {K L : CochainComplex.Bounded C} {f : K ⟶ L} (h : Homotopy f.hom 0) :
    (splitExactStructure C).isProjective.FactorsThrough f := by
  classical
  obtain ⟨P⟩ := (splitExactStructure_enoughProjectives C).presentation L
  have hp_def : ((TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)).IsDeflation P.p.hom :=
    (((TauCeti.ExactStructure.split C).homologicalComplex (.up ℤ)).isConflationExact_ι
      (isExtensionClosed_bounded C)).map_isDeflation
      ((splitExactStructure C).isDeflation_g P.conflation)
  have s n : SplitEpi (P.p.hom.f n) :=
    (TauCeti.ExactStructure.isSplitEpi_of_split_isDeflation
      ((TauCeti.ExactStructure.homologicalComplex_isDeflation_iff _ _ _).1
        hp_def n)).exists_splitEpi.some
  refine (ObjectProperty.factorsThrough_iff _ _).2
    ⟨P.P, P.isProjective,
      ObjectProperty.homMk (Homotopy.nullHomotopicMap fun i j => h.hom i j ≫ (s j).section_),
      P.p, ?_⟩
  apply ObjectProperty.hom_ext
  symm
  change (Homotopy.nullHomotopicMap fun i j => h.hom i j ≫ (s j).section_) ≫ P.p.hom = f.hom
  rw [Homotopy.nullHomotopicMap_comp]
  simp_rw [Category.assoc, SplitEpi.id, Category.comp_id]
  rw [← h.sub_eq_nullHomotopicMap, sub_zero]

@[grind =]
theorem splitExactStructure_factorsThrough_iff_homotopy
    {K L : CochainComplex.Bounded C} (f : K ⟶ L) :
    (splitExactStructure C).isProjective.FactorsThrough f ↔ Nonempty (Homotopy f.hom 0) := by
  constructor
  · intro hf
    obtain ⟨P, hP, i, p, rfl⟩ := (ObjectProperty.factorsThrough_iff _ _).1 hf
    obtain ⟨h⟩ := (splitExactStructure_isProjective_iff P).1 hP
    exact ⟨by simpa using (h.compLeft i.hom).compRight p.hom⟩
  · rintro ⟨h⟩
    exact splitExactStructure_factorsThrough_of_homotopy h

section QuotientComparison
variable (C)

section PureQuotient
omit [HasZeroObject C] [HasBinaryBiproducts C]

instance instAdditiveBoundedQuotient : (TauCeti.HomotopyCategory.Bounded.quotient C).Additive := by
  have : (TauCeti.HomotopyCategory.Bounded.quotient C ⋙
      TauCeti.HomotopyCategory.Bounded.ι C).Additive :=
    Functor.additive_of_iso (TauCeti.HomotopyCategory.Bounded.quotientCompιIso C).symm
  exact Functor.additive_of_comp_faithful _ (TauCeti.HomotopyCategory.Bounded.ι C)

instance instLinearBoundedQuotient (R : Type w) [Semiring R] [Linear R C] :
    (TauCeti.HomotopyCategory.Bounded.quotient C).Linear R := by
  have : (TauCeti.HomotopyCategory.Bounded.quotient C ⋙
      TauCeti.HomotopyCategory.Bounded.ι C).Linear R :=
    Functor.linear_of_iso R (TauCeti.HomotopyCategory.Bounded.quotientCompιIso C).symm
  exact Functor.linear_of_comp_faithful R _ (TauCeti.HomotopyCategory.Bounded.ι C)

end PureQuotient

theorem splitExactStructure_projectiveStableIdeal_eq_kerIdeal :
    (splitExactStructure C).projectiveStableIdeal =
      (TauCeti.HomotopyCategory.Bounded.quotient C).kerIdeal := by
  ext K L f
  rw [TauCeti.ExactStructure.mem_projectiveStableIdeal_iff,
    splitExactStructure_factorsThrough_iff_homotopy,
    Functor.mem_kerIdeal_hom]
  constructor
  · rintro ⟨h⟩
    apply (TauCeti.HomotopyCategory.Bounded.ι C).map_injective
    simp [TauCeti.HomotopyCategory.Bounded.quotient_map_hom,
      (HomotopyCategory.quotient_map_eq_zero_iff f.hom).2 ⟨h⟩]
  · intro hf
    have hf' := congrArg InducedCategory.Hom.hom hf
    rw [← HomotopyCategory.quotient_map_eq_zero_iff]
    simpa [TauCeti.HomotopyCategory.Bounded.quotient_map_hom] using hf'

/-- Canonical comparison functor from Happel's projective stable category of
`CochainComplex.Bounded.splitExactStructure C` to `TauCeti.HomotopyCategory.Bounded C`. -/
noncomputable def splitStableToHomotopy :
    (splitExactStructure C).ProjectiveStableCategory ⥤ TauCeti.HomotopyCategory.Bounded C :=
  (splitExactStructure C).projectiveStableIdeal.lift
    (TauCeti.HomotopyCategory.Bounded.quotient C)
    (splitExactStructure_projectiveStableIdeal_eq_kerIdeal C).le

theorem splitStableToHomotopy_def :
    splitStableToHomotopy C =
      (splitExactStructure C).projectiveStableIdeal.lift
        (TauCeti.HomotopyCategory.Bounded.quotient C)
        (splitExactStructure_projectiveStableIdeal_eq_kerIdeal C).le := rfl

theorem projectiveStableFunctor_comp_splitStableToHomotopy :
    (splitExactStructure C).projectiveStableFunctor ⋙ splitStableToHomotopy C =
      TauCeti.HomotopyCategory.Bounded.quotient C := by
  rw [splitStableToHomotopy_def, Quotient.lift_spec]

@[simp, grind =]
theorem splitStableToHomotopy_obj (K : CochainComplex.Bounded C) :
    (splitStableToHomotopy C).obj ((splitExactStructure C).projectiveStableFunctor.obj K) =
      (TauCeti.HomotopyCategory.Bounded.quotient C).obj K := by
  rw [splitStableToHomotopy_def, Quotient.lift_obj_functor_obj]

@[simp]
theorem splitStableToHomotopy_map {K L : CochainComplex.Bounded C} (f : K ⟶ L) :
    (splitStableToHomotopy C).map ((splitExactStructure C).projectiveStableFunctor.map f) ≫
        eqToHom (splitStableToHomotopy_obj C L) =
      eqToHom (splitStableToHomotopy_obj C K) ≫
        (TauCeti.HomotopyCategory.Bounded.quotient C).map f := by
  rw [← Functor.comp_map,
    Functor.congr_hom (projectiveStableFunctor_comp_splitStableToHomotopy C) f]
  simp

instance instAdditiveSplitStableToHomotopy : (splitStableToHomotopy C).Additive := by
  unfold splitStableToHomotopy; infer_instance

instance instLinearSplitStableToHomotopy (R : Type w) [Semiring R] [Linear R C] :
    (splitStableToHomotopy C).Linear R := by
  unfold splitStableToHomotopy; infer_instance

instance instIsEquivalenceSplitStableToHomotopy : (splitStableToHomotopy C).IsEquivalence := by
  unfold splitStableToHomotopy
  exact TauCeti.MorphismIdeal.isEquivalence_lift _ _ _
    (splitExactStructure_projectiveStableIdeal_eq_kerIdeal C).ge

@[simp]
theorem projectiveStableFunctor_map_coneInjectivePresentation_cokernelMap
    {X Y : CochainComplex.Bounded C} (f : X ⟶ Y) :
    (splitExactStructure C).projectiveStableFunctor.map
        ((coneInjectivePresentation X).cokernelMap (coneInjectivePresentation Y) f) =
      (splitExactStructure C).projectiveStableFunctor.map (f⟦(1 : ℤ)⟧') := by
  apply TauCeti.ExactStructure.projectiveStableFunctor_map_cokernelMap_eq
    (coneInjectivePresentation X) (coneInjectivePresentation Y)
    ((splitExactStructure_isFrobenius C).isProjective_I (coneInjectivePresentation Y)) f
    (mappingConeMap (𝟙 X) (𝟙 Y) f f (by simp))
    (f⟦(1 : ℤ)⟧')
  · dsimp only [coneInjectivePresentation]
    exact inr_comp_mappingConeMap (𝟙 X) (𝟙 Y) f f (by simp)
  · dsimp only [coneInjectivePresentation]
    exact (mappingConeMap_comp_coneProjection (𝟙 X) (𝟙 Y) f f (by simp)).symm

theorem projectiveStableFunctor_map_coneInjectivePresentation_cokernelMap_comp
    {X Y : CochainComplex.Bounded C} (f : X ⟶ Y) :
    (splitExactStructure C).projectiveStableFunctor.map
        ((coneInjectivePresentation X).cokernelMap (coneInjectivePresentation Y) f) ≫
        (Iso.refl ((splitExactStructure C).projectiveStableFunctor.obj (Y⟦(1 : ℤ)⟧))).hom =
      (Iso.refl ((splitExactStructure C).projectiveStableFunctor.obj (X⟦(1 : ℤ)⟧))).hom ≫
        (splitExactStructure C).projectiveStableFunctor.map (f⟦(1 : ℤ)⟧') :=
  (Category.comp_id _).trans
    ((projectiveStableFunctor_map_coneInjectivePresentation_cokernelMap C f).trans
      (Category.id_comp _).symm)

/-- Natural isomorphism comparing Happel's stable suspension with `shiftFunctor _ 1`. -/
noncomputable def splitStableSuspensionIsoShift :
    (splitExactStructure C).projectiveStableFunctor ⋙
        (splitExactStructure_isFrobenius C).stableSuspension ≅
      CategoryTheory.shiftFunctor (CochainComplex.Bounded C) (1 : ℤ) ⋙
        (splitExactStructure C).projectiveStableFunctor :=
  (splitExactStructure_isFrobenius C).stableSuspensionIsoOfPresentations _
    coneInjectivePresentation (fun _ => Iso.refl _)
    (projectiveStableFunctor_map_coneInjectivePresentation_cokernelMap_comp C)

@[simp]
theorem splitStableSuspensionIsoShift_hom_app (X : CochainComplex.Bounded C) :
    (splitStableSuspensionIsoShift C).hom.app X =
      eqToHom
          ((splitExactStructure_isFrobenius C).stableSuspension_obj_projectiveStableFunctor_obj X) ≫
        (splitExactStructure C).projectiveStableFunctor.map
          (((splitExactStructure_isFrobenius C).suspensionPresentation X).cokernelMap
            (coneInjectivePresentation X) (𝟙 X)) :=
  ((splitExactStructure_isFrobenius C).stableSuspensionIsoOfPresentations_hom_app _ _ _
    (projectiveStableFunctor_map_coneInjectivePresentation_cokernelMap_comp C) X).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

@[simp]
theorem splitStableSuspensionIsoShift_inv_app (X : CochainComplex.Bounded C) :
    (splitStableSuspensionIsoShift C).inv.app X =
      (splitExactStructure C).projectiveStableFunctor.map
          ((coneInjectivePresentation X).cokernelMap
            ((splitExactStructure_isFrobenius C).suspensionPresentation X) (𝟙 X)) ≫
        eqToHom
          ((splitExactStructure_isFrobenius C).stableSuspension_obj_projectiveStableFunctor_obj
            X).symm :=
  ((splitExactStructure_isFrobenius C).stableSuspensionIsoOfPresentations_inv_app _ _ _
    (projectiveStableFunctor_map_coneInjectivePresentation_cokernelMap_comp C) X).trans
    (Category.id_comp _)

/-- Intertwining isomorphism between stable suspension and `shiftFunctor _ 1`. -/
noncomputable def stableSuspensionCompSplitStableToHomotopyIso :
    (splitExactStructure_isFrobenius C).stableSuspension ⋙ splitStableToHomotopy C ≅
      splitStableToHomotopy C ⋙
        CategoryTheory.shiftFunctor (TauCeti.HomotopyCategory.Bounded C) (1 : ℤ) :=
  (splitExactStructure_isFrobenius C).stableSuspensionCompIsoOfFactorization
    (projectiveStableFunctor_comp_splitStableToHomotopy C)
    (splitStableSuspensionIsoShift C)
    ((TauCeti.HomotopyCategory.Bounded.quotient C).commShiftIso (1 : ℤ))

/-- `ℤ`-shift commutation structure on `splitStableToHomotopy C`. -/
@[instance_reducible]
noncomputable def splitStableToHomotopyCommShift :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    (splitStableToHomotopy C).CommShift ℤ :=
  (splitExactStructure_isFrobenius C).commShiftOfIntertwiningStableSuspensionShift _
    (stableSuspensionCompSplitStableToHomotopyIso C)

theorem splitStableToHomotopyCommShift_iso_one :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    let := splitStableToHomotopyCommShift C
    (splitStableToHomotopy C).commShiftIso (1 : ℤ) =
      Functor.isoWhiskerRight (splitExactStructure_isFrobenius C).stableShiftFunctorOneIso _ ≪≫
        stableSuspensionCompSplitStableToHomotopyIso C :=
  (splitExactStructure_isFrobenius C).commShiftOfIntertwiningStableSuspensionShift_iso_one _
    (stableSuspensionCompSplitStableToHomotopyIso C)

/-- Canonical isomorphism comparing the stable image of `X⟦1⟧` with the shift of the image. -/
noncomputable def splitStableShiftObjIso (X : CochainComplex.Bounded C) :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    (splitExactStructure C).projectiveStableFunctor.obj (X⟦(1 : ℤ)⟧) ≅
      ((splitExactStructure C).projectiveStableFunctor.obj X)⟦(1 : ℤ)⟧ :=
  let := (splitExactStructure_isFrobenius C).stableHasShift
  ((splitStableSuspensionIsoShift C).symm.app X) ≪≫
    ((splitExactStructure_isFrobenius C).stableShiftFunctorOneIso.app
      ((splitExactStructure C).projectiveStableFunctor.obj X)).symm

theorem splitStableShiftObjIso_hom (X : CochainComplex.Bounded C) :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    (splitStableShiftObjIso C X).hom =
      (splitStableSuspensionIsoShift C).inv.app X ≫
        (splitExactStructure_isFrobenius C).stableShiftFunctorOneIso.inv.app
          ((splitExactStructure C).projectiveStableFunctor.obj X) := rfl

theorem splitStableShiftObjIso_inv (X : CochainComplex.Bounded C) :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    (splitStableShiftObjIso C X).inv =
      (splitExactStructure_isFrobenius C).stableShiftFunctorOneIso.hom.app
          ((splitExactStructure C).projectiveStableFunctor.obj X) ≫
        (splitStableSuspensionIsoShift C).hom.app X := rfl

end QuotientComparison

@[reassoc]
private theorem splitStableShiftObjIso_hom_naturality {X Y : CochainComplex.Bounded C}
    (f : X ⟶ Y) :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    (splitExactStructure C).projectiveStableFunctor.map (f⟦(1 : ℤ)⟧') ≫
        (splitStableShiftObjIso C Y).hom =
      (splitStableShiftObjIso C X).hom ≫
        ((splitExactStructure C).projectiveStableFunctor.map f)⟦(1 : ℤ)⟧' := by
  let := (splitExactStructure_isFrobenius C).stableHasShift
  have h := (splitStableSuspensionIsoShift C).inv.naturality f
  simp only [Functor.comp_map] at h
  simp only [splitStableShiftObjIso_hom, ← Category.assoc]
  rw [h, Category.assoc]
  simpa only [Category.assoc] using
    congrArg ((splitStableSuspensionIsoShift C).inv.app X ≫ ·)
      ((splitExactStructure_isFrobenius C).stableShiftFunctorOneIso.inv.naturality
        ((splitExactStructure C).projectiveStableFunctor.map f))

private theorem projectiveStableFunctor_map_comp_splitStableShiftObjIso
    {T : ShortComplex (CochainComplex.Bounded C)} (hT : (splitExactStructure C).Conflation T)
    (a : T.X₂ ⟶ mappingCone (𝟙 T.X₁)) (δ : T.X₃ ⟶ T.X₁⟦(1 : ℤ)⟧)
    (ha : T.f ≫ a = (mappingConeTriangle (𝟙 T.X₁)).mor₂)
    (hδ : T.g ≫ δ = a ≫ coneProjection (𝟙 T.X₁)) :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    (splitExactStructure C).projectiveStableFunctor.map δ ≫
        (splitStableShiftObjIso C T.X₁).hom =
      (splitExactStructure C).projectiveStableFunctor.map
          ((splitExactStructure_isFrobenius C).connectingMap hT) ≫
        ((splitExactStructure_isFrobenius C).stableSuspensionObjIsoShift T.X₁).hom := by
  let := (splitExactStructure_isFrobenius C).stableHasShift
  have h := (splitExactStructure_isFrobenius C).projectiveStableFunctor_map_eq_connectingMap_comp hT
    (coneInjectivePresentation T.X₁) a δ ha hδ
  dsimp only [coneInjectivePresentation] at h
  rw [h, splitStableShiftObjIso_hom, splitStableSuspensionIsoShift_inv_app,
    TauCeti.ExactStructure.IsFrobenius.stableSuspensionObjIsoShift_hom,
    TauCeti.ExactStructure.IsFrobenius.projectiveStableIsoSuspensionObj_inv]
  dsimp only [coneInjectivePresentation]
  simp only [Category.assoc]
  erw [← reassoc_of% (TauCeti.ExactStructure.projectiveStableFunctor_map_cokernelMap_comp
    ((splitExactStructure_isFrobenius C).suspensionPresentation T.X₁)
    (coneInjectivePresentation T.X₁)
    ((splitExactStructure_isFrobenius C).suspensionPresentation T.X₁)
    ((splitExactStructure_isFrobenius C).isProjective_I _) (𝟙 _) (𝟙 _))]
  erw [TauCeti.ExactStructure.projectiveStableFunctor_map_cokernelMap_id
    _ ((splitExactStructure_isFrobenius C).isProjective_I _), Category.id_comp]

private theorem coneSequence_distinguished {X Y : CochainComplex.Bounded C} (f : X ⟶ Y) :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    let := (splitExactStructure_isFrobenius C).stableShiftFunctor_additive
    let := (splitExactStructure_isFrobenius C).stablePretriangulated
    Triangle.mk ((splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle f).mor₂)
      ((splitExactStructure C).projectiveStableFunctor.map (coneProjection f))
      ((splitExactStructure C).projectiveStableFunctor.map (f⟦(1 : ℤ)⟧') ≫
        (splitStableShiftObjIso C Y).hom) ∈
      distTriang (splitExactStructure C).ProjectiveStableCategory := by
  let := (splitExactStructure_isFrobenius C).stableHasShift
  let := (splitExactStructure_isFrobenius C).stableShiftFunctor_additive
  let := (splitExactStructure_isFrobenius C).stablePretriangulated
  have hconn := projectiveStableFunctor_map_comp_splitStableShiftObjIso
    (conflation_coneSequence f)
    (mappingConeMap f (𝟙 Y) f (𝟙 Y) (by simp))
    (f⟦(1 : ℤ)⟧')
    (by dsimp [coneSequence]; simpa using inr_comp_mappingConeMap f (𝟙 Y) f (𝟙 Y) (by simp))
    (by
      dsimp [coneSequence]
      exact (mappingConeMap_comp_coneProjection f (𝟙 Y) f (𝟙 Y) (by simp)).symm)
  have hmem := (splitExactStructure_isFrobenius C).stableConflationTriangle_mem _
    (conflation_coneSequence f)
  rw [TauCeti.ExactStructure.IsFrobenius.stableConflationTriangle_eq_mk,
    ← TauCeti.ExactStructure.IsFrobenius.stableSuspensionObjIsoShift_hom] at hmem
  dsimp only [coneSequence] at hmem hconn
  rw [← hconn] at hmem
  change _ ∈ distinguishedTriangles
  rwa [TauCeti.ExactStructure.IsFrobenius.stablePretriangulated_distinguishedTriangles]

/-- Every bounded mapping-cone triangle is distinguished in Happel's pretriangulated structure on
`(splitExactStructure C).ProjectiveStableCategory`. -/
theorem mappingCone_distinguished {X Y : CochainComplex.Bounded C} (f : X ⟶ Y) :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    let := (splitExactStructure_isFrobenius C).stableShiftFunctor_additive
    let := (splitExactStructure_isFrobenius C).stablePretriangulated
    Triangle.mk ((splitExactStructure C).projectiveStableFunctor.map f)
      ((splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle f).mor₂)
      ((splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle f).mor₃ ≫
        (splitStableShiftObjIso C X).hom) ∈
      distTriang (splitExactStructure C).ProjectiveStableCategory := by
  let := (splitExactStructure_isFrobenius C).stableHasShift
  let := (splitExactStructure_isFrobenius C).stableShiftFunctor_additive
  let := (splitExactStructure_isFrobenius C).stablePretriangulated
  have hneg : (splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle f).mor₃ =
      -(splitExactStructure C).projectiveStableFunctor.map (coneProjection f) := by
    simp [coneProjection_def]
  rw [hneg, rotate_distinguished_triangle]
  refine isomorphic_distinguished _ (coneSequence_distinguished f) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      (-(splitStableShiftObjIso C X).symm) ?_ ?_ ?_)
  · dsimp only [Triangle.rotate, Triangle.mk, Iso.refl_hom]
    simp only [Category.id_comp, Category.comp_id]
  · dsimp only [Triangle.rotate, Triangle.mk, Iso.refl_hom]
    simp only [Preadditive.neg_iso_hom, Iso.symm_hom, Category.id_comp,
      Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · dsimp only [Triangle.rotate, Triangle.mk, Iso.refl_hom]
    simp only [Preadditive.neg_iso_hom, Iso.symm_hom, Preadditive.neg_comp,
      splitStableShiftObjIso_hom_naturality, Iso.inv_hom_id_assoc]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Triangle isomorphism identifying the `splitStableToHomotopy C` image of the bounded mapping-cone
triangle with the homotopy mapping-cone triangle. -/
noncomputable def mapTriangleStableMappingConeIso {X Y : CochainComplex.Bounded C} (f : X ⟶ Y) :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    let := splitStableToHomotopyCommShift C
    (splitStableToHomotopy C).mapTriangle.obj
        (Triangle.mk ((splitExactStructure C).projectiveStableFunctor.map f)
          ((splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle f).mor₂)
          ((splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle f).mor₃ ≫
            (splitStableShiftObjIso C X).hom)) ≅
      (TauCeti.HomotopyCategory.Bounded.quotient C).mapTriangle.obj (mappingConeTriangle f) := by
  let := (splitExactStructure_isFrobenius C).stableHasShift
  let := splitStableToHomotopyCommShift C
  refine Triangle.isoMk _ _
    (eqToIso (splitStableToHomotopy_obj C X))
    (eqToIso (splitStableToHomotopy_obj C Y))
    (eqToIso (splitStableToHomotopy_obj C (mappingCone f))) ?_ ?_ ?_
  · dsimp; exact splitStableToHomotopy_map C f
  · dsimp; exact splitStableToHomotopy_map C (mappingConeTriangle f).mor₂
  · dsimp only [Functor.mapTriangle_obj, Triangle.mk_obj₁, Triangle.mk_obj₃, Triangle.mk_mor₃,
      mappingConeTriangle_obj₁, mappingConeTriangle_obj₃, eqToIso.hom]
    simp only [Functor.map_comp, Category.assoc, splitStableToHomotopyCommShift_iso_one,
      Iso.trans_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.comp_obj,
      Functor.whiskerRight_app, splitStableShiftObjIso_hom,
      TauCeti.ExactStructure.IsFrobenius.stableSuspensionCompIsoOfFactorization_hom_app,
      stableSuspensionCompSplitStableToHomotopyIso]
    rw [Iso.inv_hom_id_app_map_assoc, Iso.inv_hom_id_app_map_assoc]
    have hmap : (splitStableToHomotopy C).map
        ((splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle f).mor₃) =
      eqToHom (splitStableToHomotopy_obj C (mappingCone f)) ≫
        (TauCeti.HomotopyCategory.Bounded.quotient C).map (mappingConeTriangle f).mor₃ ≫
        eqToHom (splitStableToHomotopy_obj C (X⟦(1 : ℤ)⟧)).symm := by
      rw [← cancel_mono (eqToHom (splitStableToHomotopy_obj C (X⟦(1 : ℤ)⟧)))]
      simp
    rw [hmap]
    simp [eqToHom_map]

variable (C) in
/-- **Keller's Stable-to-Homotopy Triangulated Equivalence Theorem for Bounded Complexes**:
`splitStableToHomotopy C` is a triangulated functor (and hence a triangulated equivalence). -/
theorem splitStableToHomotopy_isTriangulated :
    let := (splitExactStructure_isFrobenius C).stableHasShift
    let := (splitExactStructure_isFrobenius C).stableShiftFunctor_additive
    let := (splitExactStructure_isFrobenius C).stablePretriangulated
    let := splitStableToHomotopyCommShift C
    (splitStableToHomotopy C).IsTriangulated := by
  let := (splitExactStructure_isFrobenius C).stableHasShift
  let := (splitExactStructure_isFrobenius C).stableShiftFunctor_additive
  let := (splitExactStructure_isFrobenius C).stablePretriangulated
  let e := (splitStableToHomotopy C).asEquivalence
  let : e.functor.CommShift ℤ := splitStableToHomotopyCommShift C
  let := e.commShiftInverse ℤ
  let := e.commShift_of_functor ℤ
  have hinv : e.inverse.IsTriangulated := by
    apply TauCeti.HomotopyCategory.Bounded.isTriangulated_of_mappingConeTriangle
    intro K L φ
    let T_stab : Triangle (splitExactStructure C).ProjectiveStableCategory :=
      Triangle.mk ((splitExactStructure C).projectiveStableFunctor.map φ)
        ((splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle φ).mor₂)
        ((splitExactStructure C).projectiveStableFunctor.map (mappingConeTriangle φ).mor₃ ≫
          (splitStableShiftObjIso C K).hom)
    let iso₁ : e.inverse.mapTriangle.obj (e.functor.mapTriangle.obj T_stab) ≅ T_stab :=
      ((Functor.mapTriangleCompIso e.functor e.inverse).symm.app T_stab) ≪≫
        ((Functor.mapTriangleIso e.unitIso.symm).app T_stab) ≪≫
        ((Functor.mapTriangleIdIso _).app T_stab)
    exact isomorphic_distinguished _ (mappingCone_distinguished φ) _
      (e.inverse.mapTriangle.mapIso (mapTriangleStableMappingConeIso φ).symm ≪≫ iso₁)
  exact (Equivalence.IsTriangulated.mk'' e hinv).leftAdjoint_isTriangulated

end ExactStructure

end Bounded

end CochainComplex

/-! ### 4. Canonical Frobenius Enhancements of `K^b(C)`, `K^b(proj-A)`, and `K^b(add(M))` -/

namespace TauCeti.HomotopyCategory.Bounded

section Enhancement
variable (R : Type w) [CommSemiring R] (C : Type u) [Category.{v} C]
  [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] [Linear R C]

/-- **Canonical Frobenius Enhancement of `K^b(C)`**: `(CochainComplex.Bounded C,
CochainComplex.Bounded.splitExactStructure C)` and
`CochainComplex.Bounded.splitStableToHomotopy C`. -/
noncomputable def frobeniusEnhancement :
    CategoryTheory.Triangulated.FrobeniusEnhancement.{w, v, max u v, v, max u v} R
      (TauCeti.HomotopyCategory.Bounded C) where
  ExactCat := CochainComplex.Bounded C
  exact := CochainComplex.Bounded.splitExactStructure C
  isFrobenius := CochainComplex.Bounded.splitExactStructure_isFrobenius C
  toTarget := CochainComplex.Bounded.splitStableToHomotopy C
  commShiftToTarget := CochainComplex.Bounded.splitStableToHomotopyCommShift C
  isTriangulatedToTarget := CochainComplex.Bounded.splitStableToHomotopy_isTriangulated C

@[simp]
theorem frobeniusEnhancement_ExactCat :
    (frobeniusEnhancement R C).ExactCat = CochainComplex.Bounded C := rfl

omit [Linear R C] [HasZeroObject C] [HasBinaryBiproducts C] in
instance instIsIdempotentCompleteBoundedCochainComplex [IsIdempotentComplete C] :
    IsIdempotentComplete (CochainComplex.Bounded C) := by
  have : (CochainComplex.bounded C).IsStableUnderRetracts :=
    { of_retract {K L} r hL := by
        obtain ⟨s, hs⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X C L).1 hL
        exact (CochainComplex.bounded_iff_exists_finset_isZero_X C K).2
          ⟨s, fun i hi => (hs i hi).of_mono (r.i.f i)⟩ }
  exact CategoryTheory.ObjectProperty.isIdempotentComplete_fullSubcategory
    (CochainComplex.bounded C)

/-- **Algebraicity of `K^b(C)`** over `R`. -/
theorem isAlgebraicTriangulated :
    CategoryTheory.Triangulated.IsAlgebraicTriangulated.{w, v, max u v, v, max u v} R
      (TauCeti.HomotopyCategory.Bounded C) :=
  ⟨frobeniusEnhancement R C⟩

end Enhancement

section Specializations

/-- Canonical `R`-linear Frobenius enhancement of `K^b(proj-A)`. -/
noncomputable def boundedProjectiveFrobeniusEnhancement
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Linear R (ModuleCat.{u} A)] :
    CategoryTheory.Triangulated.FrobeniusEnhancement.{w, u, u + 1, u, u + 1} R
      (TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules A).FullSubcategory) :=
  frobeniusEnhancement R (TauCeti.finiteProjectiveModules A).FullSubcategory

/-- `K^b(proj-A)` is an `R`-linear algebraic triangulated category whenever `ModuleCat.{u} A` is
`R`-linear. -/
theorem isAlgebraicTriangulated_bounded_finiteProjectiveModules
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Linear R (ModuleCat.{u} A)] :
    CategoryTheory.Triangulated.IsAlgebraicTriangulated.{w, u, u + 1, u, u + 1} R
      (TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules A).FullSubcategory) :=
  ⟨boundedProjectiveFrobeniusEnhancement R A⟩

/-- Canonical `R`-linear Frobenius enhancement of `K^b(add(M))` for any `M : C`. -/
noncomputable def boundedAdditiveClosureFrobeniusEnhancement
    (R : Type w) [CommSemiring R] {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts C] [Linear R C] (M : C) :
    CategoryTheory.Triangulated.FrobeniusEnhancement.{w, v, max u v, v, max u v} R
      (TauCeti.HomotopyCategory.Bounded (TauCeti.additiveClosure M).FullSubcategory) :=
  frobeniusEnhancement R (TauCeti.additiveClosure M).FullSubcategory

/-- `K^b(add(M))` is an `R`-linear algebraic triangulated category for every `M : C`. -/
theorem isAlgebraicTriangulated_bounded_additiveClosure
    (R : Type w) [CommSemiring R] {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts C] [Linear R C] (M : C) :
    CategoryTheory.Triangulated.IsAlgebraicTriangulated.{w, v, max u v, v, max u v} R
      (TauCeti.HomotopyCategory.Bounded (TauCeti.additiveClosure M).FullSubcategory) :=
  ⟨boundedAdditiveClosureFrobeniusEnhancement R M⟩

end Specializations

end TauCeti.HomotopyCategory.Bounded

namespace CategoryTheory.Triangulated

open scoped ModuleCat.Algebra in
/-- Domain-authentic non-vacuity witness: `K^b(proj-ℤ)` is simultaneously a `ℤ`-linear algebraic
triangulated category, idempotent complete, and equipped with a nonzero classical tilting generator
`ℤ[0]` (`TauCeti.boundedProjectiveRegularGenerator ℤ`). -/
theorem exists_nontrivial_algebraic_bounded_finiteProjectiveModules :
    IsAlgebraicTriangulated.{0, 0, 1, 0, 1} ℤ
      (TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules ℤ).FullSubcategory) ∧
    IsIdempotentComplete
      (TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules ℤ).FullSubcategory) ∧
    ∃ T : TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules ℤ).FullSubcategory,
      ¬ IsZero T ∧ IsTilting T := by
  have hsub : ∀ l₁ l₂ : CategoryTheory.Linear ℤ
      (TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules ℤ).FullSubcategory),
      l₁ = l₂ := fun ⟨m₁, _, _⟩ ⟨m₂, _, _⟩ => by
    congr; funext X Y; exact Subsingleton.elim (m₁ X Y) (m₂ X Y)
  have halg : IsAlgebraicTriangulated.{0, 0, 1, 0, 1} ℤ
      (TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules ℤ).FullSubcategory) := by
    convert TauCeti.HomotopyCategory.Bounded.isAlgebraicTriangulated_bounded_finiteProjectiveModules
      ℤ ℤ; exact hsub _ _
  refine ⟨halg, inferInstance, TauCeti.boundedProjectiveRegularGenerator ℤ, ?_,
    TauCeti.isTilting_boundedProjectiveRegularGenerator ℤ⟩
  intro hZ
  have hZ0 : IsZero (TauCeti.finiteProjectiveRegularObj ℤ) :=
    IsZero.of_full_of_faithful_of_isZero
      (TauCeti.HomotopyCategory.Bounded.singleFunctor
        (TauCeti.finiteProjectiveModules ℤ).FullSubcategory 0) _ hZ
  have hid : (TauCeti.finiteProjectiveModules ℤ).ι.map
      (𝟙 (TauCeti.finiteProjectiveRegularObj ℤ)) = 0 := by
    rw [hZ0.eq_of_src (𝟙 _) 0, Functor.map_zero]
  rw [CategoryTheory.Functor.map_id] at hid
  have h10 : (1 : ℤ) = 0 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hid) (1 : ℤ)
  exact one_ne_zero h10
end CategoryTheory.Triangulated
