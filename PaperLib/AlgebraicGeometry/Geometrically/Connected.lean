module

public import PaperLib.AlgebraicGeometry.Geometrically.ClosureReduction
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.FieldTheory.PurelyInseparable.BaseChange
import TauCeti.RingTheory.Idempotents.Connected.ScalarExtension
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Geometrically Connected Algebras, Rational Points, and Fiber Products

Commutative-algebraic geometric connectedness (`Algebra.IsGeometricallyConnected`), its equivalence
with `AlgebraicGeometry.GeometricallyConnected`, permanence under injective maps over a field,
tensor products over a field, and polynomial extensions over any commutative ring, and rational or
purely inseparable point criteria for geometric connectedness and fiber products over a field (with
**zero** finiteness, quasi-compactness, or reducedness hypotheses):

1. **Geometrically connected algebras**:
   `Algebra.IsGeometricallyConnected R A`, universe-polymorphic field base change
   `Algebra.IsGeometricallyConnected.connectedSpace_tensorProduct`, and residue-field closure
   criteria.
2. **Affine bridge, idempotents, and permanence**:
   `AlgebraicGeometry.geometricallyConnected_Spec_iff`, idempotent characterization, 4-way
   `List.TFAE` over fields, separably/algebraically closed criteria, injective descent, tensor
   products across arbitrary universes, and `MvPolynomial σ A` / `A[X]` over any `CommRing R`.
3. **Rational points and fiber products**:
   geometrically connected point, purely inseparable residue field, and `k`-rational section
   criteria, plus connectedness and geometric connectedness of `pullback f g` over `Spec (.of k)`.
4. **Nontrivial witnesses**: `ℚ[X]` and `(AdjoinRoot (X ^ 2 + 1: ℚ[X]))[X]` over `ℚ`.

## Main declarations
* `Algebra.IsGeometricallyConnected`, `Algebra.isGeometricallyConnected_iff`,
  `Algebra.IsGeometricallyConnected.connectedSpace_tensorProduct`,
  `Algebra.isGeometricallyConnected_iff_forall_algebraicClosure_residueField`,
  `Algebra.isGeometricallyConnected_iff_forall_separableClosure_residueField`,
  `Algebra.IsGeometricallyConnected.self`, `Algebra.IsGeometricallyConnected.connectedSpace`
* `AlgebraicGeometry.geometricallyConnected_Spec_iff`,
  `AlgebraicGeometry.geometricallyConnected_specAlgebraMap_iff`,
  `AlgebraicGeometry.instGeometricallyConnectedSpecMapAlgebraMap`,
  `AlgebraicGeometry.instGeometricallyConnectedSpecAlgebraMap`
* `Algebra.isGeometricallyConnected_iff_nontrivial_and_idempotent`,
  `Algebra.IsGeometricallyConnected.tfae_over_field`,
  `Algebra.isGeometricallyConnected_iff_connectedSpace_algebraicClosure`,
  `Algebra.isGeometricallyConnected_iff_connectedSpace_separableClosure`,
  `Algebra.isGeometricallyConnected_iff_nontrivial_and_idempotent_separableClosure`,
  `Algebra.isGeometricallyConnected_iff_connectedSpace_of_isSepClosed`,
  `Algebra.IsGeometricallyConnected.of_isSepClosed`,
  `Algebra.isGeometricallyConnected_iff_connectedSpace_of_isAlgClosed`,
  `Algebra.IsGeometricallyConnected.of_injective`,
  `Algebra.IsGeometricallyConnected.tensorProduct`,
  `Algebra.IsGeometricallyConnected.mvPolynomial`,
  `Algebra.IsGeometricallyConnected.polynomial`
* `AlgebraicGeometry.GeometricallyConnected.of_geometricallyConnected_fromSpecResidueField`,
  `AlgebraicGeometry.GeometricallyConnected.of_isPurelyInseparable_residueField`,
  `AlgebraicGeometry.isIso_fromSpecResidueField_comp_of_section`,
  `AlgebraicGeometry.GeometricallyConnected.of_section`,
  `AlgebraicGeometry.GeometricallyConnected.connectedSpace_pullback_of_field`,
  `AlgebraicGeometry.GeometricallyConnected.connectedSpace_pullback_of_field'`,
  `AlgebraicGeometry.connectedSpace_pullback_of_geometricallyConnected_fromSpecResidueField`,
  `AlgebraicGeometry.connectedSpace_pullback_of_section`,
  `AlgebraicGeometry.GeometricallyConnected.pullback_comp_of_field`,
  `AlgebraicGeometry.GeometricallyConnected.pullback_snd_comp_of_field`,
  `AlgebraicGeometry.geometricallyConnected_pullback_of_fromSpecResidueField`,
  `AlgebraicGeometry.geometricallyConnected_pullback_of_section`
* `AlgebraicGeometry.rat_quadratic_geometricallyReduced_not_geometricallyConnected`,
  `AlgebraicGeometry.ratFunc_zmod2_geometricallyIrreducible_not_geometricallyReduced`,
  `AlgebraicGeometry.rat_polynomial_geometricallyConnected_witness`,
  `AlgebraicGeometry.rat_quadratic_connected_not_isGeometricallyConnected_witness`
-/

@[expose] public section

open scoped TensorProduct Polynomial
open CategoryTheory Limits

universe u v w

/-! ### Private Commutative-Algebra Helpers for Idempotents and Connected Spectra -/

section PrivateAlgebraHelpers
private theorem connectedSpace_primeSpectrum_iff_nontrivial_and_idempotent {C : Type*}
    [CommRing C] :
    ConnectedSpace (PrimeSpectrum C) ↔
      Nontrivial C ∧ ∀ e : C, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hidem⟩ ↦
    TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr hidem⟩
  have : Nontrivial C := PrimeSpectrum.nonempty_iff_nontrivial.mp h.toNonempty
  exact ⟨this, TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp h⟩

private theorem connectedSpace_primeSpectrum_of_ringEquiv {A B : Type*}
    [CommSemiring A] [CommSemiring B] (e : A ≃+* B) :
    ConnectedSpace (PrimeSpectrum A) ↔ ConnectedSpace (PrimeSpectrum B) :=
  (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff

private theorem connectedSpace_primeSpectrum_of_algEquiv {R A B : Type*} [CommSemiring R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    ConnectedSpace (PrimeSpectrum A) ↔ ConnectedSpace (PrimeSpectrum B) :=
  connectedSpace_primeSpectrum_of_ringEquiv e.toRingEquiv

private theorem connectedSpace_primeSpectrum_of_isPurelyInseparable_left {k Ω A : Type*} [Field k]
    [Field Ω] [Algebra k Ω] [IsPurelyInseparable k Ω] [CommRing A] [Algebra k A] :
    ConnectedSpace (PrimeSpectrum (Ω ⊗[k] A)) ↔ ConnectedSpace (PrimeSpectrum A) := by
  have h : (Algebra.TensorProduct.includeRight.toRingHom : A →+* Ω ⊗[k] A) =
      (Algebra.TensorProduct.comm k A Ω).toRingHom.comp (algebraMap A (A ⊗[k] Ω)) := by
    ext a; simp
  have hhomeo : IsHomeomorph
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight.toRingHom : A →+* Ω ⊗[k] A)) := by
    rw [h, PrimeSpectrum.comap_comp]
    exact (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k Ω A).comp
      (PrimeSpectrum.isHomeomorph_comap_of_bijective (Algebra.TensorProduct.comm k A Ω).bijective)
  exact (hhomeo.homeomorph _).connectedSpace_iff

private theorem mvPolynomial_eq_C_constantCoeff_of_isIdempotentElem {C : Type*} [CommRing C]
    {σ : Type*} {P : MvPolynomial σ C} (hP : IsIdempotentElem P) :
    P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
  let e₀ : C := MvPolynomial.constantCoeff P
  have he₀ : IsIdempotentElem e₀ := hP.map MvPolynomial.constantCoeff
  let Q : MvPolynomial σ C := P - MvPolynomial.C e₀
  have hQ_nil : IsNilpotent Q := by
    rw [MvPolynomial.isNilpotent_iff]
    intro m
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    have : p.IsPrime := hp
    let q : C →+* C ⧸ p := Ideal.Quotient.mk p
    have hPq : IsIdempotentElem (MvPolynomial.map q P) := hP.map (MvPolynomial.map q)
    have hdiff : MvPolynomial.map q Q = 0 := by
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp hPq with h0 | h1
      · have hc : q e₀ = 0 := by simpa [e₀] using congrArg MvPolynomial.constantCoeff h0
        simp [Q, h0, hc]
      · have hc : q e₀ = 1 := by simpa [e₀] using congrArg MvPolynomial.constantCoeff h1
        simp [Q, h1, hc]
    have hm : q (Q.coeff m) = 0 := by
      simpa [MvPolynomial.coeff_map] using
        congrArg (fun f : MvPolynomial σ (C ⧸ p) ↦ f.coeff m) hdiff
    exact Ideal.Quotient.eq_zero_iff_mem.mp hm
  have hQ_cube : Q ^ 3 = Q := by
    have hP2 : P * P = P := hP.eq
    let Cσ : C →+* MvPolynomial σ C := MvPolynomial.C
    have hC2 : Cσ e₀ * Cσ e₀ = Cσ e₀ := (he₀.map Cσ).eq
    calc Q ^ 3
        = P * (P * P) - 3 * (P * P) * Cσ e₀ + 3 * P * (Cσ e₀ * Cσ e₀) -
            Cσ e₀ * (Cσ e₀ * Cσ e₀) := by dsimp [Q, Cσ]; ring
      _ = P - Cσ e₀ := by rw [hP2, hP2, hC2, hC2]; ring
  obtain ⟨n, hn⟩ := hQ_nil
  have hQ_odd : ∀ k : ℕ, Q ^ (2 * k + 1) = Q := fun k ↦ Nat.recOn k (pow_one Q) fun k ih ↦ by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih, ← pow_succ', hQ_cube]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ 2 * n + 1)
  exact sub_eq_zero.mp ((hQ_odd n).symm.trans (by rw [hd, pow_add, hn, zero_mul]))

private theorem connectedSpace_primeSpectrum_mvPolynomial {C : Type*} [CommRing C]
    [ConnectedSpace (PrimeSpectrum C)] (σ : Type*) :
    ConnectedSpace (PrimeSpectrum (MvPolynomial σ C)) := by
  obtain ⟨_, hc⟩ := connectedSpace_primeSpectrum_iff_nontrivial_and_idempotent.mp ‹_›
  refine connectedSpace_primeSpectrum_iff_nontrivial_and_idempotent.mpr
    ⟨inferInstance, fun P hP ↦ ?_⟩
  have hPeq := mvPolynomial_eq_C_constantCoeff_of_isIdempotentElem hP
  rcases hc _ (hP.map MvPolynomial.constantCoeff) with h0 | h1
  · left; rw [hPeq, h0, map_zero]
  · right; rw [hPeq, h1, map_one]

private theorem connectedSpace_tensorProduct_of_isAlgClosed_aux
    {F : Type u} {A : Type v} {B : Type w} [Field F] [IsAlgClosed F]
    [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum B)] :
    ConnectedSpace (PrimeSpectrum (A ⊗[F] B)) := by
  let : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  let : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  let : Nontrivial (A ⊗[F] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left F A B
      (FaithfulSMul.algebraMap_injective F B)
  refine TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he ↦ ?_
  obtain ⟨A₀, hA₀, x, hx⟩ := _root_.TensorProduct.Algebra.exists_of_fg e
  obtain ⟨B₀, hB₀, y, hy⟩ :=
    _root_.TensorProduct.Algebra.exists_of_fg (Algebra.TensorProduct.comm F A₀ B x)
  let : Algebra.FiniteType F A₀ := A₀.fg_iff_finiteType.mp hA₀
  let : Algebra.FiniteType F B₀ := B₀.fg_iff_finiteType.mp hB₀
  have : Small.{u} A₀ := Algebra.FiniteType.small.{u} (R := F) (S := A₀)
  have : Small.{u} B₀ := Algebra.FiniteType.small.{u} (R := F) (S := B₀)
  let A₀' : Type u := Shrink.{u} A₀; let B₀' : Type u := Shrink.{u} B₀
  let eA : A₀' ≃ₐ[F] A₀ := Shrink.algEquiv F A₀; let eB : B₀' ≃ₐ[F] B₀ := Shrink.algEquiv F B₀
  have : ConnectedSpace (PrimeSpectrum A₀) :=
    A₀.val.toRingHom.connectedSpace_primeSpectrum_of_injective Subtype.val_injective
  have : ConnectedSpace (PrimeSpectrum B₀) :=
    B₀.val.toRingHom.connectedSpace_primeSpectrum_of_injective Subtype.val_injective
  have : ConnectedSpace (PrimeSpectrum A₀') :=
    (connectedSpace_primeSpectrum_of_algEquiv eA).mpr inferInstance
  have : ConnectedSpace (PrimeSpectrum B₀') :=
    (connectedSpace_primeSpectrum_of_algEquiv eB).mpr inferInstance
  have hgcA : AlgebraicGeometry.GeometricallyConnected
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap F A₀'))) :=
    (AlgebraicGeometry.geometricallyConnected_iff_connectedSpace_of_isAlgClosed _).mpr
      ‹ConnectedSpace (PrimeSpectrum A₀')›
  have hgcB : AlgebraicGeometry.GeometricallyConnected
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap F B₀'))) :=
    (AlgebraicGeometry.geometricallyConnected_iff_connectedSpace_of_isAlgClosed _).mpr
      ‹ConnectedSpace (PrimeSpectrum B₀')›
  have hgcAB : AlgebraicGeometry.GeometricallyConnected
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap F (A₀' ⊗[F] B₀')))) :=
    TauCeti.geometricallyConnected_tensorProduct A₀' B₀' hgcA hgcB
  have hconn' : ConnectedSpace (PrimeSpectrum (A₀' ⊗[F] B₀')) :=
    (AlgebraicGeometry.geometricallyConnected_iff_connectedSpace_of_isAlgClosed _).mp hgcAB
  have : ConnectedSpace (PrimeSpectrum (A₀ ⊗[F] B₀)) :=
    (connectedSpace_primeSpectrum_of_algEquiv (Algebra.TensorProduct.congr eA eB)).mp hconn'
  let y' : A₀ ⊗[F] B₀ := Algebra.TensorProduct.comm F B₀ A₀ y
  let ιA : A₀ ⊗[F] B →ₐ[F] A ⊗[F] B := Algebra.TensorProduct.map A₀.val (AlgHom.id F B)
  let ιB : A₀ ⊗[F] B₀ →ₐ[F] A₀ ⊗[F] B := Algebra.TensorProduct.map (AlgHom.id F A₀) B₀.val
  have hιA : Function.Injective ιA :=
    Module.Flat.rTensor_preserves_injective_linearMap A₀.val.toLinearMap Subtype.val_injective
  have hιB : Function.Injective ιB :=
    Module.Flat.lTensor_preserves_injective_linearMap B₀.val.toLinearMap Subtype.val_injective
  have hy'x : ιB y' = x := by
    apply (Algebra.TensorProduct.comm F A₀ B).injective
    have hcomm : (Algebra.TensorProduct.comm F A₀ B).toLinearMap.comp
        (ιB.toLinearMap.comp (Algebra.TensorProduct.comm F B₀ A₀).toLinearMap) =
        LinearMap.rTensor A₀ B₀.val.toLinearMap := by ext b a; rfl
    exact (DFunLike.congr_fun hcomm y).trans hy
  have hy'e : ιA (ιB y') = e := by rw [hy'x]; exact hx
  have hy'_id : IsIdempotentElem y' :=
    hιB (hιA (by rw [map_mul, map_mul, hy'e]; exact he.eq))
  rcases hy'_id.eq_zero_or_eq_one_of_preconnectedSpace with hy0 | hy1
  · left; rw [← hy'e, hy0, map_zero, map_zero]
  · right; rw [← hy'e, hy1, map_one, map_one]

end PrivateAlgebraHelpers
/-! ### Geometrically Connected Algebras, Idempotent Criteria, and Permanence -/

namespace Algebra

/-- A commutative `R`-algebra `A` is **geometrically connected** over `R : Type u` if for every
field `K : Type u` equipped with a commutative `R`-algebra structure, the prime spectrum
`PrimeSpectrum (K ⊗[R] A)` is a connected topological space. -/
class IsGeometricallyConnected (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] : Prop where
  /-- Base change to any field `K : Type u` over `R` has connected prime spectrum. -/
  connectedSpace_primeSpectrum :
    ∀ (K : Type u) [Field K] [Algebra R K], ConnectedSpace (PrimeSpectrum (K ⊗[R] A))

/-- Unfolded characterization of `Algebra.IsGeometricallyConnected R A`. -/
@[grind =]
theorem isGeometricallyConnected_iff {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] :
    IsGeometricallyConnected R A ↔
      ∀ (K : Type u) [Field K] [Algebra R K], ConnectedSpace (PrimeSpectrum (K ⊗[R] A)) :=
  ⟨fun h ↦ h.connectedSpace_primeSpectrum, fun h ↦ ⟨h⟩⟩

private theorem connectedSpace_field_of_algebraicClosure_residueField {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A]
    (hΩ : ∀ (p : Ideal R) [p.IsPrime],
      ConnectedSpace (PrimeSpectrum (AlgebraicClosure p.ResidueField ⊗[R] A)))
    (K : Type w) [Field K] [Algebra R K] :
    ConnectedSpace (PrimeSpectrum (K ⊗[R] A)) := by
  let p : Ideal R := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime (algebraMap R K)
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower p rfl
  let κ : Type u := p.ResidueField; let Ω : Type u := AlgebraicClosure κ
  let ΩK : Type w := AlgebraicClosure K; let ι : Ω →ₐ[κ] ΩK := IsAlgClosed.lift
  let _ : Algebra Ω ΩK := ι.toRingHom.toAlgebra
  have : IsScalarTower κ Ω ΩK := .of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  have : IsScalarTower R κ ΩK := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R K ΩK, IsScalarTower.algebraMap_apply R κ K,
      ← IsScalarTower.algebraMap_apply κ K ΩK]
  have : IsScalarTower R Ω ΩK := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R κ ΩK, IsScalarTower.algebraMap_apply κ Ω ΩK,
      ← IsScalarTower.algebraMap_apply R κ Ω]
  have : ConnectedSpace (PrimeSpectrum (Ω ⊗[R] A)) := hΩ p
  have hΩA : ConnectedSpace (PrimeSpectrum ((Ω ⊗[R] A) ⊗[Ω] ΩK)) :=
    TauCeti.connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed Ω (Ω ⊗[R] A) ΩK
  let eΩK : ΩK ⊗[R] A ≃ₐ[Ω] (Ω ⊗[R] A) ⊗[Ω] ΩK :=
    (Algebra.TensorProduct.cancelBaseChange R Ω Ω ΩK A).symm.trans
      (Algebra.TensorProduct.comm Ω ΩK (Ω ⊗[R] A))
  have : ConnectedSpace (PrimeSpectrum (ΩK ⊗[R] A)) :=
    (connectedSpace_primeSpectrum_of_algEquiv eΩK).mpr hΩA
  have : ConnectedSpace (PrimeSpectrum (ΩK ⊗[K] (K ⊗[R] A))) :=
    (connectedSpace_primeSpectrum_of_algEquiv
      (Algebra.TensorProduct.cancelBaseChange R K ΩK ΩK A)).mpr this
  let inc : K ⊗[R] A →ₐ[K] ΩK ⊗[K] (K ⊗[R] A) := Algebra.TensorProduct.includeRight
  exact inc.toRingHom.connectedSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.includeRight_injective (algebraMap K ΩK).injective)

/-- **Universe-polymorphic field base change for geometrically connected algebras**: if `A` is a
geometrically connected `R`-algebra (`R : Type u`, `A : Type v`), then `PrimeSpectrum (K ⊗[R] A)` is
connected for every field `K : Type w` over `R` in *any* universe `w`. -/
theorem IsGeometricallyConnected.connectedSpace_tensorProduct {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [IsGeometricallyConnected R A]
    (K : Type w) [Field K] [Algebra R K] :
    ConnectedSpace (PrimeSpectrum (K ⊗[R] A)) :=
  connectedSpace_field_of_algebraicClosure_residueField
    (fun p _ ↦
      IsGeometricallyConnected.connectedSpace_primeSpectrum (AlgebraicClosure p.ResidueField))
    K

/-- Over any commutative ring `R`, a commutative `R`-algebra `A` is geometrically connected if and
only if `PrimeSpectrum (AlgebraicClosure p.ResidueField ⊗[R] A)` is connected for every prime ideal
`p` of `R`. -/
theorem isGeometricallyConnected_iff_forall_algebraicClosure_residueField
    (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    IsGeometricallyConnected R A ↔
      ∀ (p : Ideal R) [p.IsPrime],
        ConnectedSpace (PrimeSpectrum (AlgebraicClosure p.ResidueField ⊗[R] A)) :=
  ⟨fun _ _ _ ↦ IsGeometricallyConnected.connectedSpace_primeSpectrum _,
    fun h ↦ ⟨fun K _ _ ↦ connectedSpace_field_of_algebraicClosure_residueField h K⟩⟩

/-- Over any commutative ring `R`, a commutative `R`-algebra `A` is geometrically connected if and
only if `PrimeSpectrum (SeparableClosure p.ResidueField ⊗[R] A)` is connected for every prime ideal
`p` of `R`. -/
theorem isGeometricallyConnected_iff_forall_separableClosure_residueField
    (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    IsGeometricallyConnected R A ↔
      ∀ (p : Ideal R) [p.IsPrime],
        ConnectedSpace (PrimeSpectrum (SeparableClosure p.ResidueField ⊗[R] A)) := by
  rw [isGeometricallyConnected_iff_forall_algebraicClosure_residueField]
  have hiff (p : Ideal R) [p.IsPrime] :
      ConnectedSpace (PrimeSpectrum (AlgebraicClosure p.ResidueField ⊗[R] A)) ↔
        ConnectedSpace (PrimeSpectrum (SeparableClosure p.ResidueField ⊗[R] A)) := by
    let κ := p.ResidueField; let ks := SeparableClosure κ; let Ω := AlgebraicClosure κ
    have : IsScalarTower R ks Ω := IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R κ Ω, IsScalarTower.algebraMap_apply κ ks Ω,
        ← IsScalarTower.algebraMap_apply R κ ks]
    exact (connectedSpace_primeSpectrum_of_algEquiv
      (Algebra.TensorProduct.cancelBaseChange R ks Ω Ω A)).symm.trans
      (connectedSpace_primeSpectrum_of_isPurelyInseparable_left (k := ks) (Ω := Ω) (A := ks ⊗[R] A))
  exact ⟨fun h p _ ↦ (hiff p).mp (h p), fun h p _ ↦ (hiff p).mpr (h p)⟩

/-- Every commutative ring `R` is geometrically connected as an algebra over itself. -/
instance IsGeometricallyConnected.self (R : Type u) [CommRing R] :
    IsGeometricallyConnected R R where
  connectedSpace_primeSpectrum K _ _ :=
    (connectedSpace_primeSpectrum_of_algEquiv (Algebra.TensorProduct.rid R R K)).mpr inferInstance

/-- If `A` is a geometrically connected algebra over a field `k`, then `PrimeSpectrum A` is
connected. -/
theorem IsGeometricallyConnected.connectedSpace (k : Type u) {A : Type v} [Field k] [CommRing A]
    [Algebra k A] [IsGeometricallyConnected k A] :
    ConnectedSpace (PrimeSpectrum A) :=
  (connectedSpace_primeSpectrum_of_algEquiv (Algebra.TensorProduct.lid k A)).mp
    (IsGeometricallyConnected.connectedSpace_primeSpectrum k)

/-- **Idempotent criterion for geometrically connected algebras**: over any commutative ring
`R : Type u`, a commutative `R`-algebra `A` is geometrically connected if and only if for every
field `K : Type u` over `R`, `K ⊗[R] A` is nontrivial and its only idempotent elements are `0` and
`1`. -/
theorem isGeometricallyConnected_iff_nontrivial_and_idempotent (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] :
    IsGeometricallyConnected R A ↔
      ∀ (K : Type u) [Field K] [Algebra R K],
        Nontrivial (K ⊗[R] A) ∧ ∀ e : K ⊗[R] A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [isGeometricallyConnected_iff]
  exact ⟨fun h K _ _ ↦ connectedSpace_primeSpectrum_iff_nontrivial_and_idempotent.mp (h K),
    fun h K _ _ ↦ connectedSpace_primeSpectrum_iff_nontrivial_and_idempotent.mpr (h K)⟩

/-- **Four-way characterization of geometrically connected algebras over a field**: for a field `k`
and a commutative `k`-algebra `A`, the following are equivalent:
1. `Algebra.IsGeometricallyConnected k A`;
2. `PrimeSpectrum (AlgebraicClosure k ⊗[k] A)` is connected;
3. `PrimeSpectrum (SeparableClosure k ⊗[k] A)` is connected;
4. `SeparableClosure k ⊗[k] A` is nontrivial and its only idempotents are `0` and `1`. -/
theorem IsGeometricallyConnected.tfae_over_field (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Algebra k A] :
    List.TFAE
      [IsGeometricallyConnected k A,
       ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] A)),
       ConnectedSpace (PrimeSpectrum (SeparableClosure k ⊗[k] A)),
       Nontrivial (SeparableClosure k ⊗[k] A) ∧
         ∀ e : SeparableClosure k ⊗[k] A, IsIdempotentElem e → e = 0 ∨ e = 1] := by
  tfae_have 1 → 2 := fun h ↦ h.connectedSpace_primeSpectrum (AlgebraicClosure k)
  tfae_have 2 ↔ 3 := by
    let ks := SeparableClosure k
    let Ω := AlgebraicClosure k
    exact (connectedSpace_primeSpectrum_of_algEquiv
      (Algebra.TensorProduct.cancelBaseChange k ks Ω Ω A)).symm.trans
      (connectedSpace_primeSpectrum_of_isPurelyInseparable_left
        (k := ks) (Ω := Ω) (A := ks ⊗[k] A))
  tfae_have 3 ↔ 4 :=
    connectedSpace_primeSpectrum_iff_nontrivial_and_idempotent (C := SeparableClosure k ⊗[k] A)
  tfae_have 2 → 1 := fun hΩ ↦ by
    rw [isGeometricallyConnected_iff_forall_algebraicClosure_residueField]
    intro p hp
    have := p.algEquivResidueFieldOfField.isAlgebraic
    let e : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure p.ResidueField := IsAlgClosure.equiv k _ _
    exact (connectedSpace_primeSpectrum_of_algEquiv
      (Algebra.TensorProduct.congr e AlgEquiv.refl)).mp hΩ
  tfae_finish

/-- Over a field `k`, `A` is geometrically connected over `k` iff
`PrimeSpectrum (AlgebraicClosure k ⊗[k] A)` is connected. -/
theorem isGeometricallyConnected_iff_connectedSpace_algebraicClosure (k : Type u) (A : Type v)
    [Field k] [CommRing A] [Algebra k A] :
    IsGeometricallyConnected k A ↔ ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] A)) :=
  (IsGeometricallyConnected.tfae_over_field k A).out 1 2

/-- Over a field `k`, `A` is geometrically connected over `k` iff
`PrimeSpectrum (SeparableClosure k ⊗[k] A)` is connected. -/
theorem isGeometricallyConnected_iff_connectedSpace_separableClosure (k : Type u) (A : Type v)
    [Field k] [CommRing A] [Algebra k A] :
    IsGeometricallyConnected k A ↔ ConnectedSpace (PrimeSpectrum (SeparableClosure k ⊗[k] A)) :=
  (IsGeometricallyConnected.tfae_over_field k A).out 1 3

/-- Over a field `k`, `A` is geometrically connected over `k` iff `SeparableClosure k ⊗[k] A` is
nontrivial and has only trivial idempotents `0` and `1`. -/
theorem isGeometricallyConnected_iff_nontrivial_and_idempotent_separableClosure
    (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    IsGeometricallyConnected k A ↔
      Nontrivial (SeparableClosure k ⊗[k] A) ∧
        ∀ e : SeparableClosure k ⊗[k] A, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  (IsGeometricallyConnected.tfae_over_field k A).out 1 4

/-- Over a separably closed field `k`, a commutative `k`-algebra `A` is geometrically connected
over `k` if and only if `PrimeSpectrum A` is connected. -/
theorem isGeometricallyConnected_iff_connectedSpace_of_isSepClosed (k : Type u) (A : Type v)
    [Field k] [IsSepClosed k] [CommRing A] [Algebra k A] :
    IsGeometricallyConnected k A ↔ ConnectedSpace (PrimeSpectrum A) := by
  rw [isGeometricallyConnected_iff_connectedSpace_algebraicClosure]
  exact connectedSpace_primeSpectrum_of_isPurelyInseparable_left (k := k) (Ω := AlgebraicClosure k)

/-- Over a separably closed field `k`, any commutative `k`-algebra with connected prime spectrum is
geometrically connected over `k`. -/
instance (priority := low) IsGeometricallyConnected.of_isSepClosed (k : Type u) (A : Type v)
    [Field k] [IsSepClosed k] [CommRing A] [Algebra k A] [ConnectedSpace (PrimeSpectrum A)] :
    IsGeometricallyConnected k A :=
  (isGeometricallyConnected_iff_connectedSpace_of_isSepClosed k A).mpr inferInstance

/-- Over an algebraically closed field `k`, a commutative `k`-algebra `A` is geometrically connected
over `k` if and only if `PrimeSpectrum A` is connected. -/
theorem isGeometricallyConnected_iff_connectedSpace_of_isAlgClosed (k : Type u) (A : Type v)
    [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] :
    IsGeometricallyConnected k A ↔ ConnectedSpace (PrimeSpectrum A) :=
  isGeometricallyConnected_iff_connectedSpace_of_isSepClosed k A

/-- **Descent of geometric connectedness along injective `k`-algebra homomorphisms**: if `k` is a
field, `φ : A →ₐ[k] B` is injective, and `B` is geometrically connected over `k`, then `A` is
geometrically connected over `k`. -/
theorem IsGeometricallyConnected.of_injective {k : Type u} {A : Type v} {B : Type w}
    [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (hφ : Function.Injective φ) [IsGeometricallyConnected k B] :
    IsGeometricallyConnected k A := by
  rw [isGeometricallyConnected_iff_nontrivial_and_idempotent]
  intro K _ _
  have : ConnectedSpace (PrimeSpectrum (K ⊗[k] B)) :=
    IsGeometricallyConnected.connectedSpace_primeSpectrum K
  obtain ⟨hNB, hidemB⟩ := connectedSpace_primeSpectrum_iff_nontrivial_and_idempotent.mp this
  let ψ : K ⊗[k] A →ₐ[K] K ⊗[k] B := Algebra.TensorProduct.map (AlgHom.id K K) φ
  have hψ : Function.Injective ψ :=
    Module.Flat.lTensor_preserves_injective_linearMap φ.toLinearMap hφ
  refine ⟨ψ.toRingHom.domain_nontrivial, fun e he ↦ ?_⟩
  rcases hidemB (ψ e) (he.map ψ) with h0 | h1
  · left; exact hψ (h0.trans (map_zero ψ).symm)
  · right; exact hψ (h1.trans (map_one ψ).symm)

/-- **Tensor product permanence over a field**: if `k` is a field and `A` and `B` are geometrically
connected `k`-algebras (in arbitrary universes), then `A ⊗[k] B` is a geometrically connected
`k`-algebra. -/
instance IsGeometricallyConnected.tensorProduct {k : Type u} {A : Type v} {B : Type w}
    [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [IsGeometricallyConnected k A] [IsGeometricallyConnected k B] :
    IsGeometricallyConnected k (A ⊗[k] B) := by
  rw [isGeometricallyConnected_iff_connectedSpace_algebraicClosure]
  let F := AlgebraicClosure k
  have : ConnectedSpace (PrimeSpectrum (F ⊗[k] A)) :=
    IsGeometricallyConnected.connectedSpace_primeSpectrum F
  have : ConnectedSpace (PrimeSpectrum (F ⊗[k] B)) :=
    IsGeometricallyConnected.connectedSpace_primeSpectrum F
  have hFAB : ConnectedSpace (PrimeSpectrum ((F ⊗[k] A) ⊗[F] (F ⊗[k] B))) :=
    connectedSpace_tensorProduct_of_isAlgClosed_aux (F := F) (A := F ⊗[k] A) (B := F ⊗[k] B)
  let e : (F ⊗[k] A) ⊗[F] (F ⊗[k] B) ≃+* F ⊗[k] (A ⊗[k] B) :=
    (Algebra.TensorProduct.cancelBaseChange k F F (F ⊗[k] A) B).toRingEquiv.trans
      (Algebra.TensorProduct.assoc k k k F A B).toRingEquiv
  exact (connectedSpace_primeSpectrum_of_ringEquiv e).mp hFAB

/-- **Multivariate polynomial permanence over any commutative ring**: for any commutative ring `R`,
any geometrically connected `R`-algebra `A`, and any indexing type `σ`, the multivariate polynomial
algebra `MvPolynomial σ A` is a geometrically connected `R`-algebra. -/
instance IsGeometricallyConnected.mvPolynomial {R : Type u} {A : Type v} {σ : Type w}
    [CommRing R] [CommRing A] [Algebra R A] [IsGeometricallyConnected R A] :
    IsGeometricallyConnected R (MvPolynomial σ A) where
  connectedSpace_primeSpectrum K _ _ := by
    have : ConnectedSpace (PrimeSpectrum (K ⊗[R] A)) :=
      IsGeometricallyConnected.connectedSpace_primeSpectrum K
    have : ConnectedSpace (PrimeSpectrum (MvPolynomial σ (K ⊗[R] A))) :=
      connectedSpace_primeSpectrum_mvPolynomial σ
    let e : K ⊗[R] MvPolynomial σ A ≃ₐ[K] MvPolynomial σ (K ⊗[R] A) :=
      MvPolynomial.rTensorAlgEquiv
    exact (connectedSpace_primeSpectrum_of_algEquiv e).mpr this

/-- **Univariate polynomial permanence over any commutative ring**: for any commutative ring `R` and
any geometrically connected `R`-algebra `A`, the univariate polynomial algebra `A[X]` is a
geometrically connected `R`-algebra. -/
instance IsGeometricallyConnected.polynomial {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [IsGeometricallyConnected R A] :
    IsGeometricallyConnected R A[X] where
  connectedSpace_primeSpectrum K _ _ := by
    have : ConnectedSpace (PrimeSpectrum (K ⊗[R] MvPolynomial Unit A)) :=
      IsGeometricallyConnected.connectedSpace_primeSpectrum K
    let e : K ⊗[R] A[X] ≃ₐ[R] K ⊗[R] MvPolynomial Unit A :=
      Algebra.TensorProduct.congr AlgEquiv.refl
        ((MvPolynomial.uniqueAlgEquiv A Unit).symm.restrictScalars R)
    exact (connectedSpace_primeSpectrum_of_algEquiv e).mpr this

end Algebra

/-! ### Affine-Scheme Bridge, Rational Points, and Fiber Products over a Field -/

namespace AlgebraicGeometry

section AffineBridge
/-- Over any commutative ring `R : Type u` and commutative `R`-algebra `A : Type u`, the affine
morphism `Spec.map (CommRingCat.ofHom (algebraMap R A)) : Spec (.of A) ⟶ Spec (.of R)` is
geometrically connected if and only if `A` is a geometrically connected `R`-algebra. -/
@[simp, grind =]
theorem geometricallyConnected_Spec_iff {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap R A))) ↔
      Algebra.IsGeometricallyConnected R A := by
  rw [geometricallyConnected_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms,
    Algebra.isGeometricallyConnected_iff]
  have hiff (K : Type u) [Field K] [Algebra R K] :
      ConnectedSpace ↥(pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ↔
        ConnectedSpace (PrimeSpectrum (K ⊗[R] A)) :=
    (pullbackSpecIso R A K).hom.homeomorph.connectedSpace_iff.trans
      (connectedSpace_primeSpectrum_of_algEquiv (Algebra.TensorProduct.comm R A K))
  exact ⟨fun h K _ _ ↦ (hiff K).mp (h K), fun h K _ _ ↦ (hiff K).mpr (h K)⟩

/-- `Spec.algebraMap R A` is geometrically connected if and only if `A` is a geometrically connected
`R`-algebra. -/
theorem geometricallyConnected_specAlgebraMap_iff (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] :
    GeometricallyConnected (Spec.algebraMap R A) ↔ Algebra.IsGeometricallyConnected R A :=
  geometricallyConnected_Spec_iff

/-- When `A` is a geometrically connected `R`-algebra,
`Spec.map (CommRingCat.ofHom (algebraMap R A))` is geometrically connected. -/
instance instGeometricallyConnectedSpecMapAlgebraMap {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyConnected R A] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  geometricallyConnected_Spec_iff.mpr inferInstance

/-- When `A` is a geometrically connected `R`-algebra, `Spec.algebraMap R A` is geometrically
connected. -/
instance instGeometricallyConnectedSpecAlgebraMap (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyConnected R A] :
    GeometricallyConnected (Spec.algebraMap R A) :=
  instGeometricallyConnectedSpecMapAlgebraMap

end AffineBridge
section RationalPointAndFiberProducts

private lemma geometricallyConnected_of_isIso_aux {X Y : Scheme.{u}} (h : X ⟶ Y) [IsIso h] :
    GeometricallyConnected h :=
  ⟨fun _ _ _ _ _ snd sq ↦
    have := sq.isIso_snd_of_isIso
    (Scheme.homeoOfIso (asIso snd)).connectedSpace_iff.mpr inferInstance⟩

private lemma universallyClosed_pullback_fst_of_isAlgebraic_aux {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (L : Type u) [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] :
    UniversallyClosed (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) := by
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    rw [IsIntegralHom.SpecMap_iff]
    exact Algebra.isIntegral_def.mp inferInstance
  infer_instance

section SingleScheme

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Geometrically connected residue-field point criterion**: if `X` is a connected scheme and
`f : X ⟶ Spec (.of k)` possesses a point `x₀ : X` whose residue-field morphism
`X.fromSpecResidueField x₀ ≫ f : Spec κ(x₀) ⟶ Spec k` is geometrically connected, then `f` is
geometrically connected (with zero finiteness, quasi-compactness, or reducedness assumptions on
`X`). -/
theorem GeometricallyConnected.of_geometricallyConnected_fromSpecResidueField
    [ConnectedSpace X] (x₀ : X)
    (hx₀ : GeometricallyConnected (X.fromSpecResidueField x₀ ≫ f)) :
    GeometricallyConnected f := by
  rw [geometricallyConnected_iff_connectedSpace_algebraicClosure]
  let Ω := AlgebraicClosure k; let sΩ := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let π : pullback f sΩ ⟶ X := pullback.fst f sΩ
  have : UniversallyClosed π := universallyClosed_pullback_fst_of_isAlgebraic_aux f Ω
  let ι₀ : Spec (X.residueField x₀) ⟶ X := X.fromSpecResidueField x₀
  let q : pullback ι₀ π ⟶ pullback f sΩ := pullback.snd ι₀ π
  have : ConnectedSpace ↥(pullback ι₀ π) :=
    (pullbackRightPullbackFstIso f sΩ ι₀).inv.homeomorph.connectedSpace_iff.mp
      (pullback_of_geometrically hx₀.geometrically_connectedSpace Ω sΩ)
  obtain ⟨w₀⟩ : Nonempty ↥(pullback ι₀ π) := inferInstance
  have hsat : ∀ {U : Set ↥(pullback f sΩ)}, IsClopen U → q ⁻¹' U = ∅ → U = ∅ := by
    intro U hU hqU
    have himg : IsClopen (π '' U) := ⟨π.isClosedMap U hU.1, π.isOpenMap U hU.2⟩
    rcases isClopen_iff.mp himg with hemp | huniv
    · exact Set.image_eq_empty.mp hemp
    · refine False.elim ?_
      obtain ⟨z, hzU, hzx₀⟩ : x₀ ∈ π '' U := huniv ▸ Set.mem_univ x₀
      obtain ⟨w, rfl⟩ : z ∈ Set.range q := by
        rwa [Scheme.Pullback.range_snd, Scheme.range_fromSpecResidueField, Set.mem_preimage,
          Set.mem_singleton_iff]
      exact Set.eq_empty_iff_forall_notMem.mp hqU w hzU
  refine connectedSpace_iff_clopen.mpr ⟨⟨q w₀⟩, fun W hW ↦ ?_⟩
  rcases isClopen_iff.mp (hW.preimage q.continuous) with hq_emp | hq_univ
  · exact Or.inl (hsat hW hq_emp)
  · refine Or.inr (compl_compl W ▸ ?_)
    have hqc : q ⁻¹' Wᶜ = ∅ := by rw [Set.preimage_compl, hq_univ, Set.compl_univ]
    rw [hsat hW.compl hqc, Set.compl_empty]

/-- **Purely inseparable residue-field point criterion**: if `X` is a connected scheme and `x₀ : X`
has residue field `X.residueField x₀` purely inseparable over `k` under the algebra structure
induced by `X.fromSpecResidueField x₀ ≫ f`, then `f : X ⟶ Spec (.of k)` is geometrically
connected. -/
theorem GeometricallyConnected.of_isPurelyInseparable_residueField
    [ConnectedSpace X] (x₀ : X)
    (hx₀ : @IsPurelyInseparable k (X.residueField x₀) _ _
      (Spec.preimage (X.fromSpecResidueField x₀ ≫ f)).hom.toAlgebra) :
    GeometricallyConnected f := by
  let φ := Spec.preimage (X.fromSpecResidueField x₀ ≫ f)
  let _ : Algebra k (X.residueField x₀) := φ.hom.toAlgebra
  have hmap : X.fromSpecResidueField x₀ ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x₀))) :=
    (Spec.map_preimage _).symm
  have hgc : GeometricallyConnected (X.fromSpecResidueField x₀ ≫ f) := by
    rw [hmap]
    exact geometricallyConnected_Spec_of_isPurelyInseparable
  exact GeometricallyConnected.of_geometricallyConnected_fromSpecResidueField f x₀ hgc

/-- If `s : Spec (.of k) ⟶ X` is a `k`-rational section of `f : X ⟶ Spec (.of k)` (`s ≫ f = 𝟙 _`),
then the residue-field morphism `X.fromSpecResidueField (s (IsLocalRing.closedPoint k)) ≫ f` is an
isomorphism of schemes. -/
theorem isIso_fromSpecResidueField_comp_of_section
    {s : Spec (.of k) ⟶ X} (hs : s ≫ f = 𝟙 (Spec (.of k))) :
    IsIso (X.fromSpecResidueField (s (IsLocalRing.closedPoint k)) ≫ f) := by
  let ψ := X.descResidueField (Scheme.stalkClosedPointTo s)
  have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective _).mpr
    (TauCeti.AlgebraicGeometry.descResidueField_bijective_of_section hs)
  have hcomp : Spec.map ψ ≫ (X.fromSpecResidueField (s (IsLocalRing.closedPoint k)) ≫ f) =
      𝟙 (Spec (.of k)) := by
    rw [← Category.assoc, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField, hs]
  have : IsIso (Spec.map ψ ≫ (X.fromSpecResidueField (s (IsLocalRing.closedPoint k)) ≫ f)) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_left (Spec.map ψ) _

/-- **Rational-point criterion for geometric connectedness**: if `X` is a connected scheme and
`f : X ⟶ Spec (.of k)` admits a `k`-rational point `s : Spec (.of k) ⟶ X` satisfying
`s ≫ f = 𝟙 (Spec (.of k))`, then `f` is geometrically connected. -/
theorem GeometricallyConnected.of_section [ConnectedSpace X]
    {s : Spec (.of k) ⟶ X} (hs : s ≫ f = 𝟙 (Spec (.of k))) :
    GeometricallyConnected f := by
  have : IsIso (X.fromSpecResidueField (s (IsLocalRing.closedPoint k)) ≫ f) :=
    isIso_fromSpecResidueField_comp_of_section f hs
  exact GeometricallyConnected.of_geometricallyConnected_fromSpecResidueField f
    (s (IsLocalRing.closedPoint k))
    (geometricallyConnected_of_isIso_aux
      (X.fromSpecResidueField (s (IsLocalRing.closedPoint k)) ≫ f))

end SingleScheme

section FiberProducts

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- **Connectedness of fiber products over a field**: if `f : X ⟶ Spec (.of k)` is geometrically
connected and `Y` is a connected `k`-scheme (`g : Y ⟶ Spec (.of k)`), then `pullback f g` is a
connected scheme (with zero finiteness, quasi-compactness, or reducedness assumptions on `X` or
`Y`). -/
theorem GeometricallyConnected.connectedSpace_pullback_of_field
    [GeometricallyConnected f] [ConnectedSpace Y] : ConnectedSpace ↥(pullback f g) := inferInstance

/-- Symmetric form of `GeometricallyConnected.connectedSpace_pullback_of_field`: if `X` is connected
and `g : Y ⟶ Spec (.of k)` is geometrically connected, then `pullback f g` is connected. -/
theorem GeometricallyConnected.connectedSpace_pullback_of_field'
    [ConnectedSpace X] [GeometricallyConnected g] : ConnectedSpace ↥(pullback f g) := inferInstance

/-- If `X` and `Y` are connected `k`-schemes and `X` possesses a geometrically connected point `x₀`,
then `pullback f g` is a connected scheme. -/
theorem connectedSpace_pullback_of_geometricallyConnected_fromSpecResidueField
    [ConnectedSpace X] [ConnectedSpace Y] (x₀ : X)
    (hx₀ : GeometricallyConnected (X.fromSpecResidueField x₀ ≫ f)) :
    ConnectedSpace ↥(pullback f g) := by
  have : GeometricallyConnected f :=
    GeometricallyConnected.of_geometricallyConnected_fromSpecResidueField f x₀ hx₀
  exact GeometricallyConnected.connectedSpace_pullback_of_field f g

/-- If `X` and `Y` are connected `k`-schemes and `f : X ⟶ Spec (.of k)` admits a `k`-rational
section `s : Spec (.of k) ⟶ X` (`s ≫ f = 𝟙 _`), then `pullback f g` is a connected scheme. -/
theorem connectedSpace_pullback_of_section
    [ConnectedSpace X] [ConnectedSpace Y] {s : Spec (.of k) ⟶ X}
    (hs : s ≫ f = 𝟙 (Spec (.of k))) :
    ConnectedSpace ↥(pullback f g) := by
  have : GeometricallyConnected f := GeometricallyConnected.of_section f hs
  exact GeometricallyConnected.connectedSpace_pullback_of_field f g

/-- If `f : X ⟶ Spec (.of k)` and `g : Y ⟶ Spec (.of k)` are both geometrically connected over a
field `k`, then the composite `pullback.fst f g ≫ f : pullback f g ⟶ Spec (.of k)` is geometrically
connected. -/
theorem GeometricallyConnected.pullback_comp_of_field
    [GeometricallyConnected f] [GeometricallyConnected g] :
    GeometricallyConnected (pullback.fst f g ≫ f) :=
  GeometricallyConnected.comp (pullback.fst f g) f

/-- Symmetric form of `GeometricallyConnected.pullback_comp_of_field` along the second projection
`pullback.snd f g ≫ g`. -/
theorem GeometricallyConnected.pullback_snd_comp_of_field
    [GeometricallyConnected f] [GeometricallyConnected g] :
    GeometricallyConnected (pullback.snd f g ≫ g) := by
  rw [← pullback.condition]
  exact GeometricallyConnected.pullback_comp_of_field f g

/-- If `X` and `Y` are connected `k`-schemes possessing geometrically connected points `x₀ : X` and
`y₀ : Y`, then `pullback.fst f g ≫ f : pullback f g ⟶ Spec (.of k)` is geometrically connected. -/
theorem geometricallyConnected_pullback_of_fromSpecResidueField
    [ConnectedSpace X] [ConnectedSpace Y] (x₀ : X) (y₀ : Y)
    (hx₀ : GeometricallyConnected (X.fromSpecResidueField x₀ ≫ f))
    (hy₀ : GeometricallyConnected (Y.fromSpecResidueField y₀ ≫ g)) :
    GeometricallyConnected (pullback.fst f g ≫ f) := by
  have : GeometricallyConnected f :=
    GeometricallyConnected.of_geometricallyConnected_fromSpecResidueField f x₀ hx₀
  have : GeometricallyConnected g :=
    GeometricallyConnected.of_geometricallyConnected_fromSpecResidueField g y₀ hy₀
  exact GeometricallyConnected.pullback_comp_of_field f g

/-- If `X` and `Y` are connected `k`-schemes admitting `k`-rational sections `sX` of `f` and `sY`
of `g`, then `pullback.fst f g ≫ f : pullback f g ⟶ Spec (.of k)` is geometrically connected. -/
theorem geometricallyConnected_pullback_of_section
    [ConnectedSpace X] [ConnectedSpace Y]
    {sX : Spec (.of k) ⟶ X} {sY : Spec (.of k) ⟶ Y}
    (hsX : sX ≫ f = 𝟙 (Spec (.of k))) (hsY : sY ≫ g = 𝟙 (Spec (.of k))) :
    GeometricallyConnected (pullback.fst f g ≫ f) := by
  have : GeometricallyConnected f := GeometricallyConnected.of_section f hsX
  have : GeometricallyConnected g := GeometricallyConnected.of_section g hsY
  exact GeometricallyConnected.pullback_comp_of_field f g

end FiberProducts

end RationalPointAndFiberProducts

/-! ### Explicit Nontrivial Separation Witnesses -/

section SeparationWitnesses

open Polynomial

private lemma polynomial_spec_nontrivial (F : Type*) [Field F] : Nontrivial ↥(Spec (.of F[X])) := by
  let p₁ : PrimeSpectrum F[X] :=
    ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr irreducible_X.prime⟩
  let p₀ : PrimeSpectrum F[X] := ⟨⊥, Ideal.isPrime_bot⟩
  have hne : p₁ ≠ p₀ := fun h ↦ by
    have hX : (X : F[X]) ∈ p₁.asIdeal := Ideal.subset_span rfl
    rw [congrArg PrimeSpectrum.asIdeal h] at hX
    exact X_ne_zero (Ideal.mem_bot.mp hX)
  exact ⟨⟨p₁, p₀, hne⟩⟩

private lemma polynomial_const_tensor_injective (k F : Type*) [CommSemiring k] [CommSemiring F]
    [Algebra k F] : Function.Injective
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k F F[X]) (AlgHom.id k F)) := by
  refine Function.LeftInverse.injective
    (g := Algebra.TensorProduct.map ((aeval (0 : F)).restrictScalars k) (AlgHom.id k F)) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change aeval (0 : F) (algebraMap F F[X] a) ⊗ₜ[k] b = a ⊗ₜ[k] b
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  | add x y hx hy => simp [map_add, hx, hy]

/-- **Separable quadratic witness over `ℚ`**: for `K₁ = AdjoinRoot (X ^ 2 + 1 : ℚ[X])` and
`X₁ = Spec (.of K₁[X])` over `Spec (.of ℚ)`, `X₁` is nontrivial, integral, and geometrically reduced
over `ℚ`, yet neither geometrically connected, geometrically irreducible, nor geometrically
integral. -/
theorem rat_quadratic_geometricallyReduced_not_geometricallyConnected :
    let p : ℚ[X] := X ^ 2 + 1; let K₁ := AdjoinRoot p; let X₁ : Scheme.{0} := Spec (.of K₁[X])
    let f₁ : X₁ ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ K₁[X]))
    Nontrivial X₁ ∧ IsIntegral X₁ ∧ GeometricallyReduced f₁ ∧
      ¬ GeometricallyConnected f₁ ∧ ¬ GeometricallyIrreducible f₁ ∧
      ¬ GeometricallyIntegral f₁ := by
  intro p K₁ X₁ f₁
  have hdeg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hirr : Irreducible p :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr ↦ by
      rw [IsRoot.def] at hr; simp only [p, eval_add, eval_pow, eval_X, eval_one] at hr; nlinarith
  let _ : Fact (Irreducible p) := ⟨hirr⟩; have hmonic : p.Monic := by dsimp [p]; monicity!
  have hnot_conn : ¬ GeometricallyConnected f₁ := fun hconn ↦ by
    have hprime_conn : ConnectedSpace (PrimeSpectrum (K₁[X] ⊗[ℚ] K₁)) :=
      (pullbackSpecIso ℚ K₁[X] K₁).inv.homeomorph.connectedSpace_iff.mpr
        (pullback_of_geometrically hconn.geometrically_connectedSpace K₁ _)
    let i : K₁ := AdjoinRoot.root p
    have hi_mul : i * i = -1 := by
      have h0 := AdjoinRoot.eval₂_root p; simp only [p, eval₂_add, eval₂_X_pow, eval₂_one] at h0
      exact sq i ▸ eq_neg_of_add_eq_zero_left h0
    let e₀ : K₁ ⊗[ℚ] K₁ := (2⁻¹ : ℚ) • ((1 : K₁) ⊗ₜ[ℚ] (1 : K₁) - i ⊗ₜ[ℚ] i)
    have he₀_idem : IsIdempotentElem e₀ := by
      change e₀ * e₀ = e₀; dsimp [e₀]; rw [smul_mul_smul, sub_mul, mul_sub, mul_sub]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hi_mul,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
      have hcalc : (1 : K₁) ⊗ₜ[ℚ] (1 : K₁) - i ⊗ₜ[ℚ] i - (i ⊗ₜ[ℚ] i - (1 : K₁) ⊗ₜ[ℚ] (1 : K₁)) =
          (2 : ℚ) • ((1 : K₁) ⊗ₜ[ℚ] (1 : K₁) - i ⊗ₜ[ℚ] i) := by rw [two_smul]; abel
      rw [hcalc, smul_smul]; norm_num
    let pb := AdjoinRoot.powerBasis hmonic.ne_zero
    have hpb_dim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hdeg]
    let φ1 : K₁ →ₗ[ℚ] ℚ := pb.basis.coord ⟨1, by omega⟩
    have hφ1_one : φ1 1 = 0 := by
      have hb0 : pb.basis ⟨0, by omega⟩ = 1 := by simp [pb, AdjoinRoot.powerBasis_gen]
      rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      exact fun h ↦ by cases Fin.ext_iff.mp h
    have hφ1_i : φ1 i = 1 := by
      have hb1 : pb.basis ⟨1, by omega⟩ = i := by simp [pb, i, AdjoinRoot.powerBasis_gen]
      rw [← hb1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    have heval : (φ1 ∘ TensorProduct.lid ℚ K₁ ∘ LinearMap.rTensor K₁ φ1) e₀ = -(2⁻¹ : ℚ) := by
      simp [Function.comp_apply, e₀, hφ1_one, hφ1_i]
    let inc : K₁ ⊗[ℚ] K₁ →ₐ[ℚ] K₁[X] ⊗[ℚ] K₁ :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ K₁ K₁[X]) (AlgHom.id ℚ K₁)
    have hinc_inj : Function.Injective inc := polynomial_const_tensor_injective ℚ K₁
    have : Nontrivial (K₁[X] ⊗[ℚ] K₁) := hinc_inj.nontrivial
    rcases (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp hprime_conn)
        (inc e₀) (he₀_idem.map inc) with h0 | h1
    · rw [hinc_inj (h0.trans (map_zero inc).symm)] at heval; simp at heval
    · rw [hinc_inj (h1.trans (map_one inc).symm), Algebra.TensorProduct.one_def] at heval
      simp [hφ1_one] at heval
  exact ⟨polynomial_spec_nontrivial K₁, inferInstance, inferInstance, hnot_conn,
    fun _ ↦ hnot_conn inferInstance, fun _ ↦ hnot_conn inferInstance⟩

/-- **Purely inseparable quadratic witness over `RatFunc (ZMod 2)`**: for `k₂ = RatFunc (ZMod 2)`,
`K₂ = AdjoinRoot (X ^ 2 - C (RatFunc.X : k₂))`, and `X₂ = Spec (.of K₂[X])` over `Spec (.of k₂)`,
`X₂` is nontrivial, integral, geometrically irreducible, and geometrically connected over `k₂`, yet
neither geometrically reduced nor geometrically integral. -/
theorem ratFunc_zmod2_geometricallyIrreducible_not_geometricallyReduced :
    let k₂ := RatFunc (ZMod 2); let p : k₂[X] := X ^ 2 - C (RatFunc.X : k₂)
    let K₂ := AdjoinRoot p; let X₂ : Scheme.{0} := Spec (.of K₂[X])
    let f₂ : X₂ ⟶ Spec (.of k₂) := Spec.map (CommRingCat.ofHom (algebraMap k₂ K₂[X]))
    Nontrivial X₂ ∧ IsIntegral X₂ ∧ GeometricallyIrreducible f₂ ∧ GeometricallyConnected f₂ ∧
      ¬ GeometricallyReduced f₂ ∧ ¬ GeometricallyIntegral f₂ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; intro k₂ p K₂ X₂ f₂
  have hnot_sq : ¬ IsSquare (RatFunc.X : k₂) := fun ⟨r, hr⟩ ↦ by
    have hr0 : r ≠ 0 := fun h0 ↦ RatFunc.X_ne_zero (by simpa [h0] using hr)
    have hdeg := congrArg RatFunc.intDegree hr
    rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hr0 hr0] at hdeg; omega
  have hdeg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hirr : Irreducible p :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr ↦ by
      rw [IsRoot.def] at hr; simp only [p, eval_sub, eval_C, sub_eq_zero, sq] at hr
      exact hnot_sq ⟨r, by simpa using hr.symm⟩
  let _ : Fact (Irreducible p) := ⟨hirr⟩; have hmonic : p.Monic := by dsimp [p]; monicity!
  have : CharP k₂ 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) k₂) 2 (by decide)
  have : ExpChar k₂ 2 := ExpChar.prime Nat.prime_two
  have : CharP K₂ 2 := charP_of_injective_algebraMap (algebraMap k₂ K₂).injective 2
  have : Module.Finite k₂ K₂ := (AdjoinRoot.powerBasis hmonic.ne_zero).finite
  have : IsPurelyInseparable k₂ K₂ := by
    rw [isPurelyInseparable_iff_pow_mem k₂ 2]
    rintro x; obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x; refine ⟨1, ?_⟩; rw [pow_one]
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, add_pow_char]; exact Subring.add_mem _ hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      have hroot_sq : (AdjoinRoot.root p) ^ 2 = algebraMap k₂ K₂ RatFunc.X := by
        have h0 := AdjoinRoot.eval₂_root p; simp only [p, eval₂_sub, eval₂_X_pow, eval₂_C] at h0
        exact sub_eq_zero.mp h0
      rw [hroot_sq, ← AdjoinRoot.algebraMap_eq]
      exact ⟨a ^ 2 * RatFunc.X ^ n, by rw [map_mul, map_pow, map_pow]⟩
  have : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap K₂ K₂[X]))) := by
    rw [geometricallyIrreducible_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro M _ _
    let e : K₂[X] ⊗[K₂] M ≃ₐ[K₂] M[X] :=
      (Algebra.TensorProduct.comm K₂ K₂[X] M).trans ((polyEquivTensor K₂ M).symm.restrictScalars K₂)
    have : IsDomain (K₂[X] ⊗[K₂] M) := e.toMulEquiv.isDomain M[X]
    exact (pullbackSpecIso K₂ K₂[X] M).inv.homeomorph.irreducibleSpace_iff.mp inferInstance
  have hf₂_eq : f₂ = Spec.map (CommRingCat.ofHom (algebraMap K₂ K₂[X])) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k₂ K₂)) := by rw [← Spec.map_comp]; rfl
  have hgi : GeometricallyIrreducible f₂ := hf₂_eq ▸ GeometricallyIrreducible.comp _ _
  have hnot_red : ¬ GeometricallyReduced f₂ := fun hred ↦ by
    have : IsReduced (pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap k₂ K₂)))) :=
      pullback_of_geometrically hred.geometrically_isReduced K₂ _
    have : _root_.IsReduced (K₂[X] ⊗[k₂] K₂) :=
      (affine_isReduced_iff (.of (K₂[X] ⊗[k₂] K₂))).mp
        (isReduced_of_isOpenImmersion (pullbackSpecIso k₂ K₂[X] K₂).inv)
    have hK₂_red : _root_.IsReduced (K₂ ⊗[k₂] K₂) :=
      isReduced_of_injective _ (polynomial_const_tensor_injective k₂ K₂)
    have : Module.finrank k₂ K₂ = 2 := by
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis hmonic.ne_zero),
        AdjoinRoot.powerBasis_dim, hdeg]
    have : Nonempty (K₂ →ₐ[k₂] K₂) := ⟨AlgHom.id k₂ K₂⟩
    exact TauCeti.IsPurelyInseparable.not_isReduced_tensorProduct k₂ K₂ K₂ (by omega) hK₂_red
  exact ⟨polynomial_spec_nontrivial K₂, inferInstance, hgi, inferInstance, hnot_red,
    fun _ ↦ hnot_red inferInstance⟩

/-- **Positive `[Nontrivial]` witness over `ℚ`**: `ℚ[X]` has nontrivial spectrum, satisfies
`Algebra.IsGeometricallyConnected ℚ ℚ[X]`, and `Spec (.of ℚ[X])` admits the `ℚ`-section `X ↦ 0`
certifying `GeometricallyConnected` and connectedness of its self-fiber-product over `ℚ`. -/
theorem rat_polynomial_geometricallyConnected_witness :
    let A := ℚ[X]; let X₀ : Scheme.{0} := Spec (.of A)
    let f₀ : X₀ ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
    let s₀ : Spec (.of ℚ) ⟶ X₀ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
    Nontrivial (PrimeSpectrum A) ∧ Algebra.IsGeometricallyConnected ℚ A ∧ ConnectedSpace X₀ ∧
      s₀ ≫ f₀ = 𝟙 (Spec (.of ℚ)) ∧ GeometricallyConnected f₀ ∧
      ConnectedSpace ↥(pullback f₀ f₀) := by
  intro A X₀ f₀ s₀
  have hs₀ : s₀ ≫ f₀ = 𝟙 (Spec (.of ℚ)) := by
    dsimp [s₀, f₀]; rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext r; simp
  exact ⟨polynomial_spec_nontrivial ℚ, inferInstance, inferInstance, hs₀,
    GeometricallyConnected.of_section f₀ hs₀, connectedSpace_pullback_of_section f₀ f₀ hs₀⟩

/-- **Negative `[Nontrivial]` witness over `ℚ`**: `B = (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))[X]` has
nontrivial connected spectrum yet `¬ Algebra.IsGeometricallyConnected ℚ B`. -/
theorem rat_quadratic_connected_not_isGeometricallyConnected_witness :
    let B := (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))[X]
    Nontrivial B ∧ Nontrivial (PrimeSpectrum B) ∧ ConnectedSpace (PrimeSpectrum B) ∧
      ¬ Algebra.IsGeometricallyConnected ℚ B := by
  intro B
  obtain ⟨hNontrivScheme, hInt, _, hNotGC, _, _⟩ :=
    rat_quadratic_geometricallyReduced_not_geometricallyConnected
  have : IrreducibleSpace (PrimeSpectrum B) :=
    ((isIntegral_iff_irreducibleSpace_and_isReduced _).mp hInt).1
  have hConnSpec : ConnectedSpace (PrimeSpectrum B) := inferInstance
  exact ⟨PrimeSpectrum.nonempty_iff_nontrivial.mp hConnSpec.toNonempty, hNontrivScheme, hConnSpec,
    fun h ↦ hNotGC (geometricallyConnected_Spec_iff.mpr h)⟩

end SeparationWitnesses

end AlgebraicGeometry
