module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent

import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-!
# Dynamic Big-Cell Multiplication Comorphism

For a finite-type commutative Hopf algebra `H` over an algebraically closed field `C` and a
cocharacter `l : H →ₐc[C] C[T, T⁻¹]`, this module defines the dynamic big-cell multiplication
comorphism `PaperLib.AlgebraicGroup.bigCellMulHom H l : H →ₐ[C] U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` and
establishes counit compatibility.

## Main definitions

* `PaperLib.AlgebraicGroup.bigCellMulHom`: the multiplication comorphism
  `H →ₐ[C] U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` associated to a cocharacter `l`.

## Main results

* `PaperLib.AlgebraicGroup.bigCellMulHom_def`: definitional expansion of `bigCellMulHom`.
* `PaperLib.AlgebraicGroup.counitAlgHom_comp_bigCellMulHom`: counit compatibility
  `ε_B ∘ bigCellMulHom = ε_H`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §14.14.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Progress in Mathematics 9, Birkhäuser, 1998,
  Theorem 8.3.6 and §13.4.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge Studies in Advanced Mathematics 170, Cambridge University Press, 2017, Theorem 21.84.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGroup

open TauCeti
open Bialgebra (counitAlgHom comulAlgHom counitAlgHom_apply comulAlgHom_apply)
open scoped TensorProduct

universe u

private abbrev FTG (C : Type u) [Field C] := FiniteTypeCommHopfAlgCat.{u, u} C

private noncomputable abbrev negIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.oppositeCocharacter.unipotentDefiningHopfIdeal

private noncomputable abbrev leviIdeal {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  (Cocharacter.leviDefiningHopfIdeal l).identityComponent

private noncomputable abbrev posIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.unipotentDefiningHopfIdeal

private noncomputable def πNeg {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (negIdeal H l).toIdeal

private noncomputable def πZero {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (leviIdeal H l).toIdeal

private noncomputable def πPos {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (posIdeal H l).toIdeal

/-- The multiplication comorphism `H →ₐ[C] U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` associated to a cocharacter `l`
of `H`. -/
noncomputable def bigCellMulHom {C : Type u} [Field C] [IsAlgClosed C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    H →ₐ[C] (H ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) ⊗[C]
      ((H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal) ⊗[C]
        (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) :=
  (Algebra.TensorProduct.map (πNeg H l).toAlgHom
    (Algebra.TensorProduct.map (πZero H l).toAlgHom (πPos H l).toAlgHom)).comp
    ((Algebra.TensorProduct.lTensor (H : Type u) (comulAlgHom C H)).comp (comulAlgHom C H))

/-- Definitional equation for `bigCellMulHom`. -/
theorem bigCellMulHom_def {C : Type u} [Field C] [IsAlgClosed C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    bigCellMulHom H l =
      (Algebra.TensorProduct.map (Bialgebra.Quotient.mkBialgHom (R := C)
          (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal).toAlgHom
        (Algebra.TensorProduct.map
          (Bialgebra.Quotient.mkBialgHom (R := C)
            (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal).toAlgHom
          (Bialgebra.Quotient.mkBialgHom (R := C)
            l.unipotentDefiningHopfIdeal.toIdeal).toAlgHom)).comp
        ((Algebra.TensorProduct.lTensor (H : Type u) (comulAlgHom C H)).comp
          (comulAlgHom C H)) := by
  rw [bigCellMulHom, πNeg, πZero, πPos]

private lemma counitAlgHom_comp_tensorMap {C A₁ A₂ B₁ B₂ : Type u} [Field C] [CommRing A₁]
    [Bialgebra C A₁] [CommRing A₂] [Bialgebra C A₂] [CommRing B₁] [Bialgebra C B₁]
    [CommRing B₂] [Bialgebra C B₂] (f : A₁ →ₐ[C] B₁) (g : A₂ →ₐ[C] B₂)
    (hf : (counitAlgHom C B₁).comp f = counitAlgHom C A₁)
    (hg : (counitAlgHom C B₂).comp g = counitAlgHom C A₂) :
    (counitAlgHom C (B₁ ⊗[C] B₂)).comp (Algebra.TensorProduct.map f g) =
      counitAlgHom C (A₁ ⊗[C] A₂) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change counitAlgHom C (B₁ ⊗[C] B₂) (f a ⊗ₜ[C] g b) = counitAlgHom C (A₁ ⊗[C] A₂) (a ⊗ₜ[C] b)
  rw [counitAlgHom_apply, counitAlgHom_apply, TensorProduct.counit_tmul,
    TensorProduct.counit_tmul]
  have ha : Coalgebra.counit (R := C) (f a) = Coalgebra.counit (R := C) a := by
    simpa [counitAlgHom_apply] using AlgHom.congr_fun hf a
  have hb : Coalgebra.counit (R := C) (g b) = Coalgebra.counit (R := C) b := by
    simpa [counitAlgHom_apply] using AlgHom.congr_fun hg b
  rw [ha, hb]

private lemma counitAlgHom_comp_comulAlgHom {C H : Type u} [CommRing C] [CommRing H]
    [Bialgebra C H] :
    (counitAlgHom C (H ⊗[C] H)).comp (comulAlgHom C H) = counitAlgHom C H := by
  ext b
  have hL : Coalgebra.counit (R := C) (A := H ⊗[C] H) = Coalgebra.counit (R := C) (A := H) ∘ₗ
      (TensorProduct.lid C H).toLinearMap ∘ₗ (Coalgebra.counit (R := C) (A := H)).rTensor H :=
    TensorProduct.ext' fun x y ↦ by simp [TensorProduct.counit_tmul, smul_eq_mul, mul_comm]
  rw [AlgHom.comp_apply, counitAlgHom_apply, counitAlgHom_apply, comulAlgHom_apply]
  have h1 := LinearMap.congr_fun hL (Coalgebra.comul (R := C) b)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, one_smul] at h1

/-- Composing `bigCellMulHom` with the counit of `U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` recovers the counit of
`H`. -/
theorem counitAlgHom_comp_bigCellMulHom {C : Type u} [Field C] [IsAlgClosed C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    (Bialgebra.counitAlgHom C
      ((H ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) ⊗[C]
        ((H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal) ⊗[C]
          (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)))).comp (bigCellMulHom H l) =
      Bialgebra.counitAlgHom C H := by
  have hneg : (counitAlgHom C _).comp (πNeg H l).toAlgHom = counitAlgHom C H :=
    BialgHom.counitAlgHom_comp (πNeg H l)
  have hzero : (counitAlgHom C _).comp (πZero H l).toAlgHom = counitAlgHom C H :=
    BialgHom.counitAlgHom_comp (πZero H l)
  have hpos : (counitAlgHom C _).comp (πPos H l).toAlgHom = counitAlgHom C H :=
    BialgHom.counitAlgHom_comp (πPos H l)
  have hm23 := counitAlgHom_comp_tensorMap (πZero H l).toAlgHom (πPos H l).toAlgHom hzero hpos
  have hm123 := counitAlgHom_comp_tensorMap (πNeg H l).toAlgHom _ hneg hm23
  have hlt : (counitAlgHom C ((H : Type u) ⊗[C] (H ⊗[C] H))).comp
      (Algebra.TensorProduct.lTensor (H : Type u) (comulAlgHom C H)) =
      counitAlgHom C (H ⊗[C] H) := by
    change (counitAlgHom C _).comp (Algebra.TensorProduct.map (AlgHom.id C (H : Type u))
      (comulAlgHom C H)) = _
    exact counitAlgHom_comp_tensorMap (AlgHom.id C (H : Type u)) (comulAlgHom C H)
      (by ext; rfl) counitAlgHom_comp_comulAlgHom
  rw [bigCellMulHom, ← AlgHom.comp_assoc, hm123, ← AlgHom.comp_assoc, hlt,
    counitAlgHom_comp_comulAlgHom]

end PaperLib.AlgebraicGroup
