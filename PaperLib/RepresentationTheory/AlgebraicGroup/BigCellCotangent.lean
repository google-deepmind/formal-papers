module

public import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellMaps
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic

import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellLie
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Cotangent Surjectivity of the Dynamic Big-Cell Multiplication Comorphism

For a finite-type commutative Hopf algebra `H` over an algebraically closed field `C` and a
cocharacter `l : H →ₐc[C] C[T, T⁻¹]`, this module shows that the dynamic big-cell multiplication
comorphism `PaperLib.AlgebraicGroup.bigCellMulHom H l : H →ₐ[C] U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` induces a
surjective map on cotangent spaces at the identity.

## Main results

* `PaperLib.AlgebraicGroup.cotangentMapBigCell_surjective`: surjectivity of the cotangent map
  induced by `bigCellMulHom` at the augmentation ideal.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §14.14.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Progress in Mathematics 9, Birkhäuser, 1998,
  Theorem 8.3.6 and §13.4.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge Studies in Advanced Mathematics 170, Cambridge University Press, 2017, Chapter 21.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGroup

open TauCeti
open TauCeti.Bialgebra (AugmentationIdeal CounitAlgebra cotangentMap)
open TauCeti.Bialgebra.CounitAlgebra (algEquivSelf)
open TauCeti.Bialgebra.TensorProduct (includeLeft includeRight projectLeft projectRight
  includeLeft_toAlgHom includeRight_toAlgHom projectLeft_tmul projectRight_tmul)
open Bialgebra (counitAlgHom comulAlgHom counitAlgHom_apply comulAlgHom_apply)
open Ideal.Quotient (eq_zero_iff_mem mk_surjective)
open scoped TensorProduct

universe u

private abbrev FTG (C : Type u) [Field C] := FiniteTypeCommHopfAlgCat.{u, u} C

private abbrev Der (C X : Type u) [Field C] [CommRing X] [Bialgebra C X] :=
  Derivation C X (CounitAlgebra C X C)

private noncomputable abbrev cotEqv (C H : Type u) [Field C] [CommRing H] [Bialgebra C H] :=
  Derivation.cotangentLinearEquiv (R := C) (A := H) (B := C)

private noncomputable abbrev negIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.oppositeCocharacter.unipotentDefiningHopfIdeal

private noncomputable abbrev leviIdeal {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  (Cocharacter.leviDefiningHopfIdeal l).identityComponent

private noncomputable abbrev posIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.unipotentDefiningHopfIdeal

private noncomputable abbrev BigCellAlg {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := (H ⧸ (negIdeal H l).toIdeal) ⊗[C]
  ((H ⧸ (leviIdeal H l).toIdeal) ⊗[C] (H ⧸ (posIdeal H l).toIdeal))

private noncomputable def πNeg {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (negIdeal H l).toIdeal

private noncomputable def πZero {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (leviIdeal H l).toIdeal

private noncomputable def πPos {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (posIdeal H l).toIdeal

section TensorDerivations

private noncomputable def tensorDerivLeft {C X Y : Type u} [Field C] [CommRing X] [Bialgebra C X]
    [CommRing Y] [Bialgebra C Y] (D : Der C (X ⊗[C] Y)) :=
  derivationComp (R := C) (B := C) includeLeft D

private noncomputable def tensorDerivRight {C X Y : Type u} [Field C] [CommRing X] [Bialgebra C X]
    [CommRing Y] [Bialgebra C Y] (D : Der C (X ⊗[C] Y)) :=
  derivationComp (R := C) (B := C) includeRight D

private lemma algEquivSelf_tensor_eq {C X Y : Type u} [Field C] [CommRing X] [Bialgebra C X]
    [CommRing Y] [Bialgebra C Y] (D : Der C (X ⊗[C] Y)) (t : X ⊗[C] Y) :
    algEquivSelf C (X ⊗[C] Y) C (D t) = algEquivSelf C X C (tensorDerivLeft D (projectLeft t)) +
      algEquivSelf C Y C (tensorDerivRight D (projectRight t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have hc1 : ∀ {Z : Type u} [CommRing Z] [Bialgebra C Z],
        Coalgebra.counit (R := C) (1 : Z) = 1 :=
      fun {_} _ _ ↦ by simpa only [counitAlgHom_apply] using map_one (counitAlgHom C _)
    have hD := CounitAlgebra.algEquivSelf_apply_mul D (x ⊗ₜ[C] (1 : Y)) ((1 : X) ⊗ₜ[C] y)
    rw [show (x ⊗ₜ[C] (1 : Y)) * ((1 : X) ⊗ₜ[C] y) = x ⊗ₜ[C] y by simp] at hD
    rw [hD, projectLeft_tmul, projectRight_tmul, Derivation.map_smul, Derivation.map_smul,
      map_smul, map_smul, tensorDerivLeft, tensorDerivRight, algEquivSelf_derivationComp_apply,
      algEquivSelf_derivationComp_apply, TensorProduct.counit_tmul, TensorProduct.counit_tmul,
      hc1, hc1, Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]
    simp only [smul_eq_mul, one_mul, mul_one, includeLeft_toAlgHom, includeRight_toAlgHom,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, add_comm]
  | add _ _ hx hy => simp only [map_add, hx, hy]; exact add_add_add_comm _ _ _ _

private lemma derivation_eq_zero_of_tensorDeriv {C X Y : Type u} [Field C] [CommRing X]
    [Bialgebra C X] [CommRing Y] [Bialgebra C Y] (D : Der C (X ⊗[C] Y))
    (hL : tensorDerivLeft D = 0) (hR : tensorDerivRight D = 0) : D = 0 := by
  ext t; apply (algEquivSelf C (X ⊗[C] Y) C).injective
  rw [algEquivSelf_tensor_eq D t, hL, hR, zero_apply, zero_apply, zero_apply, map_zero,
    map_zero, map_zero, add_zero]

private lemma projectLeft_map {C A₁ A₂ B₁ B₂ : Type u} [CommRing C] [CommRing A₁] [Bialgebra C A₁]
    [CommRing A₂] [Bialgebra C A₂] [CommRing B₁] [Bialgebra C B₁] [CommRing B₂] [Bialgebra C B₂]
    (f : A₁ →ₐ[C] B₁) (g : A₂ →ₐ[C] B₂)
    (hg : ∀ y, Coalgebra.counit (R := C) (g y) = Coalgebra.counit (R := C) y) (z : A₁ ⊗[C] A₂) :
    projectLeft (Algebra.TensorProduct.map f g z) = f (projectLeft z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => change projectLeft (f a ⊗ₜ[C] g b) = _; simp [projectLeft_tmul, hg b]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]

private lemma projectRight_map {C A₁ A₂ B₁ B₂ : Type u} [CommRing C] [CommRing A₁] [Bialgebra C A₁]
    [CommRing A₂] [Bialgebra C A₂] [CommRing B₁] [Bialgebra C B₁] [CommRing B₂] [Bialgebra C B₂]
    (f : A₁ →ₐ[C] B₁) (g : A₂ →ₐ[C] B₂)
    (hf : ∀ x, Coalgebra.counit (R := C) (f x) = Coalgebra.counit (R := C) x) (z : A₁ ⊗[C] A₂) :
    projectRight (Algebra.TensorProduct.map f g z) = g (projectRight z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => change projectRight (f a ⊗ₜ[C] g b) = _; simp [projectRight_tmul, hf a]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]

private lemma projectLeft_comul {C H : Type u} [CommRing C] [CommRing H] [Bialgebra C H] (h : H) :
    projectLeft (comulAlgHom C H h) = h := by
  have hL : (projectLeft : H ⊗[C] H →ₐc[C] H).toLinearMap =
      (TensorProduct.rid C H).toLinearMap ∘ₗ (Coalgebra.counit (R := C) (A := H)).lTensor H :=
    TensorProduct.ext' fun a b ↦ by change projectLeft (a ⊗ₜ[C] b) = _; simp [projectLeft_tmul]
  have h1 := LinearMap.congr_fun hL (Coalgebra.comul (R := C) h)
  rw [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, one_smul] at h1; rwa [comulAlgHom_apply]

private lemma projectRight_comul {C H : Type u} [CommRing C] [CommRing H] [Bialgebra C H] (h : H) :
    projectRight (comulAlgHom C H h) = h := by
  have hL : (projectRight : H ⊗[C] H →ₐc[C] H).toLinearMap =
      (TensorProduct.lid C H).toLinearMap ∘ₗ (Coalgebra.counit (R := C) (A := H)).rTensor H :=
    TensorProduct.ext' fun a b ↦ by change projectRight (a ⊗ₜ[C] b) = _; simp [projectRight_tmul]
  have h1 := LinearMap.congr_fun hL (Coalgebra.comul (R := C) h)
  rw [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, one_smul] at h1; rwa [comulAlgHom_apply]

private lemma counit_comul_eq {C H : Type u} [CommRing C] [CommRing H] [Bialgebra C H] (b : H) :
    Coalgebra.counit (R := C) (A := H ⊗[C] H) (comulAlgHom C H b) =
      Coalgebra.counit (R := C) b := by
  have hL : Coalgebra.counit (R := C) (A := H ⊗[C] H) = Coalgebra.counit (R := C) (A := H) ∘ₗ
      (TensorProduct.lid C H).toLinearMap ∘ₗ (Coalgebra.counit (R := C) (A := H)).rTensor H :=
    TensorProduct.ext' fun x y ↦ by simp [TensorProduct.counit_tmul, smul_eq_mul, mul_comm]
  rw [comulAlgHom_apply]; have h1 := LinearMap.congr_fun hL (Coalgebra.comul (R := C) b)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, one_smul] at h1

private lemma algEquivSelf_bigCellMulHom_eq {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) (D : Der C (BigCellAlg H l)) (h : H) :
    algEquivSelf C (BigCellAlg H l) C (D (bigCellMulHom H l h)) =
      algEquivSelf C H C ((derivationComp (R := C) (B := C) (πNeg H l) (tensorDerivLeft D) +
        derivationComp (R := C) (B := C) (πZero H l) (tensorDerivLeft (tensorDerivRight D)) +
        derivationComp (R := C) (B := C) (πPos H l)
          (tensorDerivRight (tensorDerivRight D))) h) := by
  have hbc : ∀ {A B : Type u} [CommRing A] [Bialgebra C A] [CommRing B] [Bialgebra C B]
      (f : A →ₐc[C] B) (x : A), Coalgebra.counit (R := C) (f x) = Coalgebra.counit (R := C) x :=
    fun {_ _} _ _ _ _ f x ↦ by simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      counitAlgHom_apply] using AlgHom.congr_fun (BialgHom.counitAlgHom_comp f) x
  have hc23 : ∀ y, Coalgebra.counit (R := C)
      (Algebra.TensorProduct.map (πZero H l).toAlgHom (πPos H l).toAlgHom y) =
      Coalgebra.counit (R := C) y := fun y ↦ by induction y using TensorProduct.inductionOn with
    | tmul a b =>
      change Coalgebra.counit (R := C) (πZero H l a ⊗ₜ[C] πPos H l b) = _
      rw [TensorProduct.counit_tmul, TensorProduct.counit_tmul, hbc (πPos H l), hbc (πZero H l)]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  have hltL : ∀ z : H ⊗[C] H, projectLeft (Algebra.TensorProduct.lTensor (R := C) (S := C)
      (H : Type u) (comulAlgHom C H) z) = projectLeft z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => change projectLeft (a ⊗ₜ[C] comulAlgHom C H b) = _
                  rw [projectLeft_tmul, projectLeft_tmul, counit_comul_eq]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  have hltR : ∀ z : H ⊗[C] H, projectRight (Algebra.TensorProduct.lTensor (R := C) (S := C)
      (H : Type u) (comulAlgHom C H) z) = comulAlgHom C H (projectRight z) :=
    fun z ↦ by induction z using TensorProduct.inductionOn with
    | tmul a b => change projectRight (a ⊗ₜ[C] comulAlgHom C H b) = _; simp [projectRight_tmul]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  have hpL : projectLeft (bigCellMulHom H l h) = (πNeg H l).toAlgHom h := by
    rw [bigCellMulHom_def, AlgHom.comp_apply, AlgHom.comp_apply]
    change projectLeft ((Algebra.TensorProduct.map (πNeg H l).toAlgHom
      (Algebra.TensorProduct.map (πZero H l).toAlgHom (πPos H l).toAlgHom)) _) = _
    rw [projectLeft_map (πNeg H l).toAlgHom _ hc23, hltL, projectLeft_comul]
  have hpR : projectRight (bigCellMulHom H l h) =
      Algebra.TensorProduct.map (πZero H l).toAlgHom (πPos H l).toAlgHom (comulAlgHom C H h) := by
    rw [bigCellMulHom_def, AlgHom.comp_apply, AlgHom.comp_apply]
    change projectRight ((Algebra.TensorProduct.map (πNeg H l).toAlgHom
      (Algebra.TensorProduct.map (πZero H l).toAlgHom (πPos H l).toAlgHom)) _) = _
    rw [projectRight_map (πNeg H l).toAlgHom _ (hbc (πNeg H l)), hltR, projectRight_comul]
  rw [algEquivSelf_tensor_eq D (bigCellMulHom H l h), hpL,
    algEquivSelf_tensor_eq (tensorDerivRight D),
    hpR, projectLeft_map (πZero H l).toAlgHom (πPos H l).toAlgHom (hbc (πPos H l)),
      projectLeft_comul,
    projectRight_map (πZero H l).toAlgHom (πPos H l).toAlgHom (hbc (πZero H l)), projectRight_comul]
  simp only [add_apply, map_add, algEquivSelf_derivationComp_apply]; rw [add_assoc]

end TensorDerivations

section CotangentSurjectivity

private lemma derivation_eq_zero_of_comp_bigCellMulHom {C : Type u} [Field C] [IsAlgClosed C]
    (H : FTG C) (l : H.obj →ₐc[C] LaurentPolynomial C) (D : Der C (BigCellAlg H l))
    (hD : ∀ h : H, D (bigCellMulHom H l h) = 0) : D = 0 := by
  let D₁ := tensorDerivLeft D; let DR := tensorDerivRight D; let D₂ := tensorDerivLeft DR
  let D₃ := tensorDerivRight DR; let d₁ := derivationComp (R := C) (B := C) (πNeg H l) D₁
  let d₂ := derivationComp (R := C) (B := C) (πZero H l) D₂
  let d₃ := derivationComp (R := C) (B := C) (πPos H l) D₃
  have hsum0 : d₁ + d₂ + d₃ = 0 := by
    ext h; apply (algEquivSelf C H C).injective
    have heq := algEquivSelf_bigCellMulHom_eq H l D h; rw [hD h, map_zero] at heq
    exact heq.symm.trans (map_zero _).symm
  have hd_mem : ∀ {I : HopfIdeal C H} {K : Type u} [CommRing K] [Bialgebra C K]
      (π : H.obj →ₐc[C] K) (_ : ∀ y ∈ I.toIdeal, π y = 0) (DK : Der C K),
      derivationComp (R := C) (B := C) π DK ∈ (I.lieSubalgebra (B := C)).toSubmodule :=
    fun {_ _} _ _ π hπ DK ↦ by
      rw [LieSubalgebra.mem_toSubmodule, HopfIdeal.mem_lieSubalgebra_iff]
      intro y hy; apply (algEquivSelf C H C).injective
      simp only [algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, hπ y hy, map_zero]
  have hd₁ := hd_mem (πNeg H l) (fun _ hy ↦ eq_zero_iff_mem.mpr hy) D₁
  have hd₂ := hd_mem (πZero H l) (fun _ hy ↦ eq_zero_iff_mem.mpr hy) D₂
  have hd₃ := hd_mem (πPos H l) (fun _ hy ↦ eq_zero_iff_mem.mpr hy) D₃
  obtain ⟨hd₁0, hd₂0, hd₃0⟩ := eq_zero_of_add_mem_bigCell_lieSubalgebras H l hd₁ hd₂ hd₃ hsum0
  have hker : ∀ {K : Type u} [CommRing K] [Bialgebra C K] (π : H.obj →ₐc[C] K)
      (_ : Function.Surjective π) (DK : Der C K),
      derivationComp (R := C) (B := C) π DK = 0 → DK = 0 :=
    fun {_} _ _ π hsurj DK hd ↦ derivationComp_injective_of_surjective π hsurj
      (by rw [map_zero]; exact hd)
  exact derivation_eq_zero_of_tensorDeriv D (hker (πNeg H l) mk_surjective D₁ hd₁0)
    (derivation_eq_zero_of_tensorDeriv DR (hker (πZero H l) mk_surjective D₂ hd₂0)
      (hker (πPos H l) mk_surjective D₃ hd₃0))

/-- The dynamic big-cell multiplication comorphism `bigCellMulHom H l` induces a surjective map
on cotangent spaces at the identity (counit). -/
theorem cotangentMapBigCell_surjective {C : Type u} [Field C] [IsAlgClosed C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (l : H.obj →ₐc[C] LaurentPolynomial C)
    (b : (H ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) ⊗[C]
      ((H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal) ⊗[C]
        (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)))
    (hb : b ∈ AugmentationIdeal C _) : ∃ (x : H) (_ : x ∈ AugmentationIdeal C H)
      (hx' : bigCellMulHom H l x ∈ AugmentationIdeal C _),
      (AugmentationIdeal C _).toCotangent ⟨bigCellMulHom H l x, hx'⟩ =
        (AugmentationIdeal C _).toCotangent ⟨b, hb⟩ := by
  let fCot := Ideal.mapCotangent (AugmentationIdeal C H) (AugmentationIdeal C (BigCellAlg H l))
    (bigCellMulHom H l) fun x hx ↦ by
      rw [Ideal.mem_comap]; change counitAlgHom C (BigCellAlg H l) (bigCellMulHom H l x) = 0
      rw [← AlgHom.comp_apply, counitAlgHom_comp_bigCellMulHom]; exact hx
  have hsurj : Function.Surjective fCot := by
    rw [← LinearMap.dualMap_injective_iff]; intro y₁ y₂ hy
    rw [← sub_eq_zero, ← map_sub] at hy; rw [← sub_eq_zero]; generalize y₁ - y₂ = y at hy ⊢
    let D := cotEqv C (BigCellAlg H l) y
    have hD : ∀ h : H, D (bigCellMulHom H l h) = 0 := fun h ↦ by
      have heq := LinearMap.congr_fun hy (cotangentMap C H h)
      rw [LinearMap.dualMap_apply', LinearMap.comp_apply, LinearMap.zero_apply] at heq
      have hcot : fCot (cotangentMap C H h) =
        cotangentMap C (BigCellAlg H l) (bigCellMulHom H l h) := by
        rw [TauCeti.Bialgebra.cotangentMap_apply, TauCeti.Bialgebra.cotangentMap_apply,
          Ideal.mapCotangent_toCotangent]; congr 1; apply Subtype.ext
        have hc := AlgHom.congr_fun (counitAlgHom_comp_bigCellMulHom H l) h
        simp only [AlgHom.comp_apply, counitAlgHom_apply] at hc; simp [hc]
      rw [hcot] at heq; apply (algEquivSelf C (BigCellAlg H l) C).injective; rw [map_zero]
      exact (Derivation.algEquivSelf_cotangentLinearEquiv_apply (R := C) (B := C) y
        (bigCellMulHom H l h)).trans heq
    exact (cotEqv C (BigCellAlg H l)).injective
      ((derivation_eq_zero_of_comp_bigCellMulHom H l D hD).trans (map_zero _).symm)
  obtain ⟨w, hcot⟩ := hsurj ((AugmentationIdeal C (BigCellAlg H l)).toCotangent ⟨b, hb⟩)
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ w
  rw [Ideal.mapCotangent_toCotangent] at hcot; refine ⟨x, hx, ?_, hcot⟩
  change counitAlgHom C (BigCellAlg H l) (bigCellMulHom H l x) = 0
  rw [← AlgHom.comp_apply, counitAlgHom_comp_bigCellMulHom H l]; exact hx

end CotangentSurjectivity

end PaperLib.AlgebraicGroup
