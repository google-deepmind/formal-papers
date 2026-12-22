module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Linear Triangulated Equivalences

Let `R` be a commutative semiring and let `C` and `D` be `R`-linear pretriangulated categories.
This module defines `PaperLib.Triangulated.LinearTriangulatedEquivalence R C D`, packaging an
equivalence `C ≌ D` whose forward functor commutes with `ℤ`-shifts, preserves distinguished
triangles, and is `R`-linear, together with its inverse functor instances (`Additive`,
`CommShift ℤ`, `IsTriangulated`, `Linear R`), identity (`refl`), inversion (`symm`), and
composition (`trans`).

## Main definitions

* `PaperLib.Triangulated.LinearTriangulatedEquivalence`: `R`-linear triangulated equivalence
  between `R`-linear pretriangulated categories `C` and `D`.
* `PaperLib.Triangulated.LinearTriangulatedEquivalence.{refl, refl_eqv, symm, symm_eqv, trans,
  trans_eqv}`: identity, inversion, and composition of `R`-linear triangulated equivalences.

## Main results

* `PaperLib.Triangulated.LinearTriangulatedEquivalence.{instAdditiveFunctor, instAdditiveInverse,
  instCommShiftInverse, instCommShiftEquivalence, instIsTriangulatedEquivalence,
  instIsTriangulatedInverse, instLinearInverse}`: induced additivity, shift commutation,
  triangulation, and `R`-linearity instances on the inverse functor and equivalence.
* `PaperLib.Triangulated.LinearTriangulatedEquivalence.{symm_symm_eqv, assoc_eqv, refl_trans_eqv,
  trans_refl_eqv}`: categorical equivalence laws on underlying functors and non-vacuous examples.

## References

* A. Neeman (2001), *Triangulated Categories*, Princeton University Press,
  doi:10.1515/9781400837212.
* D. Huybrechts (2006), *Fourier-Mukai Transforms in Algebraic Geometry*, Oxford University Press,
  doi:10.1093/acprof:oso/9780199296866.001.0001.
* A. Yekutieli (2019), *Derived Categories*, Cambridge University Press,
  doi:10.1017/9781108292825.
* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Pretriangulated

universe w u u' u'' v v' v''

namespace PaperLib.Triangulated

/-- An `R`-linear triangulated equivalence between two `R`-linear pretriangulated categories. -/
structure LinearTriangulatedEquivalence (R : Type w) [CommSemiring R]
    (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [_root_.CategoryTheory.Linear R C]
    (D : Type u') [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [_root_.CategoryTheory.Linear R D] where
  /-- Underlying equivalence `C ≌ D`. -/
  eqv : C ≌ D
  /-- Shift commutation on forward functor. -/
  commShift : eqv.functor.CommShift ℤ := by infer_instance
  /-- Triangulated forward functor. -/
  isTriangulated : eqv.functor.IsTriangulated := by infer_instance
  /-- `R`-linear forward functor. -/
  linear : eqv.functor.Linear R := by infer_instance

namespace LinearTriangulatedEquivalence

attribute [instance] commShift isTriangulated linear

section Refl

variable (R : Type w) [CommSemiring R]
  (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [_root_.CategoryTheory.Linear R C]

/-- The identity `R`-linear triangulated equivalence on `C`. -/
@[expose]
noncomputable def refl : LinearTriangulatedEquivalence R C C :=
  { eqv := CategoryTheory.Equivalence.refl
    linear := inferInstanceAs ((𝟭 C).Linear R) }

/-- The underlying equivalence of `refl R C` is `CategoryTheory.Equivalence.refl`. -/
@[simp, grind =]
theorem refl_eqv : (refl R C).eqv = CategoryTheory.Equivalence.refl := rfl

end Refl

section Instances

variable {R : Type w} [CommSemiring R]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [_root_.CategoryTheory.Linear R C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [_root_.CategoryTheory.Linear R D]

/-- Forward functor of a `LinearTriangulatedEquivalence` is additive. -/
instance instAdditiveFunctor (E : LinearTriangulatedEquivalence R C D) : E.eqv.functor.Additive :=
  inferInstance

/-- Inverse functor of a `LinearTriangulatedEquivalence` is additive. -/
instance instAdditiveInverse (E : LinearTriangulatedEquivalence R C D) : E.eqv.inverse.Additive :=
  E.eqv.inverse_additive

/-- Inverse functor of a `LinearTriangulatedEquivalence` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftInverse (E : LinearTriangulatedEquivalence R C D) :
    E.eqv.inverse.CommShift ℤ :=
  E.eqv.commShiftInverse ℤ

/-- Underlying equivalence of a `LinearTriangulatedEquivalence` commutes with `ℤ`-shifts. -/
instance instCommShiftEquivalence (E : LinearTriangulatedEquivalence R C D) : E.eqv.CommShift ℤ :=
  E.eqv.commShift_of_functor ℤ

/-- Underlying equivalence of a `LinearTriangulatedEquivalence` is triangulated. -/
instance instIsTriangulatedEquivalence (E : LinearTriangulatedEquivalence R C D) :
    E.eqv.IsTriangulated :=
  Equivalence.IsTriangulated.mk' E.eqv inferInstance

/-- Inverse functor of a `LinearTriangulatedEquivalence` is triangulated. -/
instance instIsTriangulatedInverse (E : LinearTriangulatedEquivalence R C D) :
    E.eqv.inverse.IsTriangulated :=
  inferInstance

/-- Inverse functor of a `LinearTriangulatedEquivalence` is `R`-linear. -/
instance instLinearInverse (E : LinearTriangulatedEquivalence R C D) : E.eqv.inverse.Linear R :=
  E.eqv.inverseLinear R

/-- Inversion of an `R`-linear triangulated equivalence. -/
@[expose]
noncomputable def symm (E : LinearTriangulatedEquivalence R C D) :
    LinearTriangulatedEquivalence R D C :=
  { eqv := E.eqv.symm
    linear := E.eqv.inverseLinear R }

/-- The underlying equivalence of `E.symm` is `E.eqv.symm`. -/
@[simp, grind =]
theorem symm_eqv (E : LinearTriangulatedEquivalence R C D) : E.symm.eqv = E.eqv.symm := rfl

/-- Composition of two `R`-linear triangulated equivalences. -/
@[expose]
noncomputable def trans {E : Type u''} [Category.{v''} E] [HasZeroObject E] [HasShift E ℤ]
    [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    [_root_.CategoryTheory.Linear R E]
    (e₁ : LinearTriangulatedEquivalence R C D) (e₂ : LinearTriangulatedEquivalence R D E) :
    LinearTriangulatedEquivalence R C E :=
  { eqv := e₁.eqv.trans e₂.eqv
    linear := inferInstanceAs ((e₁.eqv.functor ⋙ e₂.eqv.functor).Linear R) }

/-- The underlying equivalence of `e₁.trans e₂` is `e₁.eqv.trans e₂.eqv`. -/
@[simp, grind =]
theorem trans_eqv
    {E : Type u''} [Category.{v''} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [_root_.CategoryTheory.Linear R E]
    (e₁ : LinearTriangulatedEquivalence R C D) (e₂ : LinearTriangulatedEquivalence R D E) :
    (e₁.trans e₂).eqv = e₁.eqv.trans e₂.eqv := rfl

/-- Double inversion restores the forward and inverse functors of `E`. -/
theorem symm_symm_eqv (E : LinearTriangulatedEquivalence R C D) :
    Nonempty (E.symm.symm.eqv.functor ≅ E.eqv.functor) :=
  ⟨Iso.refl _⟩

/-- Left identity law on forward functors of `LinearTriangulatedEquivalence`. -/
theorem refl_trans_eqv (E : LinearTriangulatedEquivalence R C D) :
    Nonempty (((refl R C).trans E).eqv.functor ≅ E.eqv.functor) :=
  ⟨Functor.leftUnitor _⟩

/-- Right identity law on forward functors of `LinearTriangulatedEquivalence`. -/
theorem trans_refl_eqv (E : LinearTriangulatedEquivalence R C D) :
    Nonempty ((E.trans (refl R D)).eqv.functor ≅ E.eqv.functor) :=
  ⟨Functor.rightUnitor _⟩

/-- Associativity on forward functors of `LinearTriangulatedEquivalence`. -/
theorem assoc_eqv
    {E : Type u''} [Category.{v''} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [_root_.CategoryTheory.Linear R E]
    {F : Type*} [Category* F] [HasZeroObject F] [HasShift F ℤ] [Preadditive F]
    [∀ n : ℤ, (shiftFunctor F n).Additive] [Pretriangulated F] [_root_.CategoryTheory.Linear R F]
    (e₁ : LinearTriangulatedEquivalence R C D)
    (e₂ : LinearTriangulatedEquivalence R D E)
    (e₃ : LinearTriangulatedEquivalence R E F) :
    Nonempty (((e₁.trans e₂).trans e₃).eqv.functor ≅ (e₁.trans (e₂.trans e₃)).eqv.functor) :=
  ⟨Functor.associator _ _ _⟩

end Instances

section Witness

example (R : Type w) [CommSemiring R]
    (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [_root_.CategoryTheory.Linear R C] :
    Nonempty (LinearTriangulatedEquivalence R C C) :=
  ⟨refl R C⟩

end Witness

end LinearTriangulatedEquivalence

end PaperLib.Triangulated
