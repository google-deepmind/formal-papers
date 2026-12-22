module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic

import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellLie
import PaperLib.RepresentationTheory.AlgebraicGroup.CartanSubgroupSolvable
import PaperLib.RepresentationTheory.AlgebraicGroup.DynamicBigCell
import PaperLib.RepresentationTheory.AlgebraicGroup.SolvableRationality
import PaperLib.RepresentationTheory.AlgebraicGroup.UnipotentExponential
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Birational Rationality and Principal Rational Charts for Connected Groups

For a connected finite-type commutative Hopf algebra `H` over an algebraically closed field `C`
of characteristic zero, dynamic big-cell birationality combined with unipotent exponential
coordinates and solvable rationality produces `Frac(H) ≃ₐ[C] Frac(C[T₀, …, T_{d-1}])`
(`d = dim_C Lie(H)`), which shrinks and translates to a principal rational chart at the identity.

## Main results

* `PaperLib.AlgebraicGroup.connected_fractionRing_algEquiv_mvPolynomial`: `C`-algebra isomorphism
  `Frac(H) ≃ₐ[C] Frac(C[T₀, …, T_{d-1}])`.
* `PaperLib.AlgebraicGroup.exists_principal_chart_at_counit_of_fractionRing_algEquiv`: translation
  and denominator-clearing reduction from a fraction-field isomorphism to a principal chart at `ε`.

## References

* M. van der Put and M. F. Singer, *Galois Theory of Difference Equations*, Lecture Notes in
  Mathematics 1666, Springer, 1997, Proposition 3.3(2).
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §14.14.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Progress in Mathematics 9, Birkhäuser, 1998,
  Theorem 8.3.6 and Corollary 8.5.4.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge Studies in Advanced Mathematics 170, Cambridge University Press, 2017, Theorem 21.84.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGroup

open TauCeti
open TauCeti.Bialgebra (CounitAlgebra)
open Bialgebra (counitAlgHom counitAlgHom_apply)
open IsLocalization.Away (liftAlgHom liftAlgHom_apply lift_eq invSelf mul_invSelf surj)
open MvPolynomial (aeval aeval_X aeval_C C_eq_algebraMap coe_aeval_eq_eval renameEquiv
  tensorEquivSum)
open TauCeti.HopfAlgebra (rightTranslationAlgAut counitAlgHom_comp_rightTranslationAlgHom
  rightTranslationAlgAut_toAlgHom)
open scoped TensorProduct

universe u

private abbrev FTG (C : Type u) [Field C] := FiniteTypeCommHopfAlgCat.{u, u} C

private abbrev Der (C X : Type u) [Field C] [CommRing X] [Bialgebra C X] :=
  Derivation C X (CounitAlgebra C X C)

private abbrev LocA {A : Type u} [CommRing A] (a : A) := Localization.Away a

private noncomputable abbrev negIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.oppositeCocharacter.unipotentDefiningHopfIdeal

private noncomputable abbrev leviIdeal {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  (Cocharacter.leviDefiningHopfIdeal l).identityComponent

private noncomputable abbrev posIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.unipotentDefiningHopfIdeal

private lemma tDom {C X Y : Type u} [Field C] [IsAlgClosed C] [CommRing X] [IsDomain X]
    [Algebra C X] [CommRing Y] [IsDomain Y] [Algebra C Y] : IsDomain (X ⊗[C] Y) :=
  isDomain_tensorProduct_of_isAlgClosed (K := C) _ _

private lemma unipQuot_connected {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (m : H.obj →ₐc[C] LaurentPolynomial C) :
    ConnectedSpace (PrimeSpectrum
      (FiniteTypeCommHopfAlgCat.quotient H m.unipotentDefiningHopfIdeal)) :=
  (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace C _).mp
    (Cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal m)

private lemma leviQuot_connected {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H (leviIdeal H l))) :=
  (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace C _).mp
    (HopfIdeal.geometricallyConnected_identityComponent _)

section ConnectedRationality

private noncomputable def fracEquivOfAlgEquiv {C A B : Type u} [Field C] [CommRing A]
    [Algebra C A] [CommRing B] [Algebra C B] (e : A ≃ₐ[C] B) :
    FractionRing A ≃ₐ[C] FractionRing B := IsFractionRing.algEquivOfAlgEquiv e

private lemma fractionRingTensorBaseEquiv {C R S : Type u} [Field C] [IsAlgClosed C] [CommRing R]
    [IsDomain R] [Algebra C R] [CommRing S] [IsDomain S] [Algebra C S] :
    Nonempty (FractionRing (R ⊗[C] S) ≃ₐ[C] FractionRing (FractionRing R ⊗[C] S)) := by
  have : IsDomain (R ⊗[C] S) := tDom (C := C)
  have : IsDomain (FractionRing R ⊗[C] S) := tDom (C := C)
  let φ : R ⊗[C] S →ₐ[C] FractionRing R ⊗[C] S :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom C R (FractionRing R)) (AlgHom.id C S)
  have hφ_inj : Function.Injective φ := TensorProduct.map_injective_of_flat_flat
    (IsScalarTower.toAlgHom C R (FractionRing R)).toLinearMap (LinearMap.id : S →ₗ[C] S)
    (IsFractionRing.injective R (FractionRing R)) Function.injective_id
  let K := FractionRing (FractionRing R ⊗[C] S)
  let ι : R ⊗[C] S →ₐ[C] K := (IsScalarTower.toAlgHom C (FractionRing R ⊗[C] S) K).comp φ
  have hι_inj : Function.Injective ι := by
    simpa [ι] using (IsFractionRing.injective (FractionRing R ⊗[C] S) K).comp hφ_inj
  have h_tmul_ne : ∀ r : R, r ≠ 0 → φ (r ⊗ₜ[C] 1) ≠ 0 := fun r hr h0 ↦ hr (by
    have htm : r ⊗ₜ[C] (1 : S) = 0 := hφ_inj (h0.trans (map_zero φ).symm)
    exact Algebra.TensorProduct.includeLeft_injective (R := C) (S := C) (A := R) (B := S)
      (RingHom.injective (algebraMap C S)) (htm.trans (map_zero _).symm))
  have hclear : ∀ z : FractionRing R ⊗[C] S, ∃ s : R, s ≠ 0 ∧
      ∃ w : R ⊗[C] S, φ (s ⊗ₜ[C] 1) * z = φ w := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
      refine ⟨b, nonZeroDivisors.ne_zero hb, a ⊗ₜ[C] y, ?_⟩
      simp only [φ, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 1; exact mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
    | add z₁ z₂ hz₁ hz₂ =>
      obtain ⟨s₁, hs₁, w₁, hw₁⟩ := hz₁; obtain ⟨s₂, hs₂, w₂, hw₂⟩ := hz₂
      refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, w₁ * (s₂ ⊗ₜ[C] 1) + (s₁ ⊗ₜ[C] 1) * w₂, ?_⟩
      have hmul : φ ((s₁ * s₂) ⊗ₜ[C] 1) = φ (s₁ ⊗ₜ[C] 1) * φ (s₂ ⊗ₜ[C] 1) := by
        rw [← map_mul]; simp
      rw [hmul, mul_add, map_add, map_mul, map_mul, ← hw₁, ← hw₂]; ring
  let : Algebra (R ⊗[C] S) K := ι.toRingHom.toAlgebra
  have : IsScalarTower C (R ⊗[C] S) K := .of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have : FaithfulSMul (R ⊗[C] S) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hι_inj
  have : IsFractionRing (R ⊗[C] S) K := IsFractionRing.of_field (R ⊗[C] S) K fun z ↦ by
    obtain ⟨z₁, z₂, hz₂, rfl⟩ := IsFractionRing.div_surjective (FractionRing R ⊗[C] S) z
    obtain ⟨s₁, hs₁, w₁, hw₁⟩ := hclear z₁; obtain ⟨s₂, hs₂, w₂, hw₂⟩ := hclear z₂
    refine ⟨w₁ * (s₂ ⊗ₜ[C] 1), w₂ * (s₁ ⊗ₜ[C] 1), ?_⟩
    simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ι,
      AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    have hs₁K : algebraMap _ K (φ (s₁ ⊗ₜ[C] 1)) ≠ 0 :=
      fun h0 ↦ h_tmul_ne s₁ hs₁ (IsFractionRing.injective _ K (h0.trans (map_zero _).symm))
    have hs₂K : algebraMap _ K (φ (s₂ ⊗ₜ[C] 1)) ≠ 0 :=
      fun h0 ↦ h_tmul_ne s₂ hs₂ (IsFractionRing.injective _ K (h0.trans (map_zero _).symm))
    have hz₂K : algebraMap _ K z₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz₂
    have hw₁' := congrArg (algebraMap (FractionRing R ⊗[C] S) K) hw₁
    have hw₂' := congrArg (algebraMap (FractionRing R ⊗[C] S) K) hw₂
    simp only [map_mul] at hw₁' hw₂' ⊢; rw [← hw₁', ← hw₂']; field_simp [hs₁K, hs₂K, hz₂K]
  exact ⟨(FractionRing.algEquiv (A := R ⊗[C] S) K).restrictScalars C⟩

private lemma fractionRingTensorLeftEquiv {C A₁ B₁ A₂ : Type u} [Field C] [IsAlgClosed C]
    [CommRing A₁] [IsDomain A₁] [Algebra C A₁] [CommRing B₁] [IsDomain B₁] [Algebra C B₁]
    [CommRing A₂] [IsDomain A₂] [Algebra C A₂] (e : FractionRing A₁ ≃ₐ[C] FractionRing B₁) :
    Nonempty (FractionRing (A₁ ⊗[C] A₂) ≃ₐ[C] FractionRing (B₁ ⊗[C] A₂)) := by
  have : IsDomain (FractionRing A₁ ⊗[C] A₂) := tDom (C := C)
  have : IsDomain (FractionRing B₁ ⊗[C] A₂) := tDom (C := C)
  obtain ⟨eb1⟩ := fractionRingTensorBaseEquiv (C := C) (R := A₁) (S := A₂)
  obtain ⟨eb2⟩ := fractionRingTensorBaseEquiv (C := C) (R := B₁) (S := A₂)
  exact ⟨(eb1.trans (fracEquivOfAlgEquiv
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : A₂ ≃ₐ[C] A₂)))).trans eb2.symm⟩

private lemma fractionRingTensorRightEquiv {C A₁ A₂ B₂ : Type u} [Field C] [IsAlgClosed C]
    [CommRing A₁] [IsDomain A₁] [Algebra C A₁] [CommRing A₂] [IsDomain A₂] [Algebra C A₂]
    [CommRing B₂] [IsDomain B₂] [Algebra C B₂] (e : FractionRing A₂ ≃ₐ[C] FractionRing B₂) :
    Nonempty (FractionRing (A₁ ⊗[C] A₂) ≃ₐ[C] FractionRing (A₁ ⊗[C] B₂)) := by
  have : IsDomain (A₁ ⊗[C] A₂) := tDom (C := C); have : IsDomain (A₁ ⊗[C] B₂) := tDom (C := C)
  have : IsDomain (A₂ ⊗[C] A₁) := tDom (C := C); have : IsDomain (B₂ ⊗[C] A₁) := tDom (C := C)
  obtain ⟨eL⟩ := fractionRingTensorLeftEquiv (A₁ := A₂) (B₁ := B₂) (A₂ := A₁) e
  exact ⟨((fracEquivOfAlgEquiv (Algebra.TensorProduct.comm C A₁ A₂)).trans eL).trans
    (fracEquivOfAlgEquiv (Algebra.TensorProduct.comm C B₂ A₁))⟩

private lemma unipotent_quotient_of_cocharacter {C : Type u} [Field C] [CharZero C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) : geometricallyUnipotentPointsCommHopfAlgProperty C
      (FiniteTypeCommHopfAlgCat.quotient H l.unipotentDefiningHopfIdeal).obj := by
  rw [geometricallyUnipotentPointsCommHopfAlgProperty_iff]; intro g
  exact Cocharacter.isUnipotentPoint_quotient_of_le_unipotent (_root_.CommHopfAlgCat.of C H)
    l.unipotentDefiningHopfIdeal l (AlgebraicClosure C)
    (by rw [BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]) g

/-- **Birational rationality of connected affine algebraic groups.**
Over an algebraically closed field `C` of characteristic zero, every connected finite-type affine
algebraic group `G = Spec(H)` has function field `Frac(H)` isomorphic as a `C`-algebra to the
rational function field `Frac(C[T₀, …, T_{d-1}])` where `d = dim_C Lie(G)`. -/
theorem connected_fractionRing_algEquiv_mvPolynomial
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C) (hconn : ConnectedSpace (PrimeSpectrum H)) :
    Nonempty (FractionRing H ≃ₐ[C] FractionRing
      (MvPolynomial (Fin (Module.finrank C
        (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)) := by
  obtain ⟨l, hl_solv⟩ := exists_regular_cocharacter_of_connected H
  obtain ⟨eBig⟩ := dynamicBigCell_fractionRing_algEquiv H hconn l
  let U_neg := FiniteTypeCommHopfAlgCat.quotient H (negIdeal H l)
  let Z_zero := FiniteTypeCommHopfAlgCat.quotient H (leviIdeal H l)
  let U_pos := FiniteTypeCommHopfAlgCat.quotient H (posIdeal H l)
  have hconn1 := unipQuot_connected H l.oppositeCocharacter
  have hconn2 := leviQuot_connected H l
  have hconn3 := unipQuot_connected H l
  have : IsDomain U_neg := isDomain_of_charZero_of_connected U_neg hconn1
  have : IsDomain Z_zero := isDomain_of_charZero_of_connected Z_zero hconn2
  have : IsDomain U_pos := isDomain_of_charZero_of_connected U_pos hconn3
  have : IsDomain (Z_zero ⊗[C] U_pos) := tDom (C := C)
  let e1 := unipotentFractionRingAlgEquiv U_neg hconn1
    (unipotent_quotient_of_cocharacter H l.oppositeCocharacter)
  obtain ⟨e2⟩ := solvable_fractionRing_algEquiv_mvPolynomial Z_zero hconn2 hl_solv
  let e3 := unipotentFractionRingAlgEquiv U_pos hconn3 (unipotent_quotient_of_cocharacter H l)
  let d1 := Module.finrank C (Der C U_neg); let d2 := Module.finrank C (Der C Z_zero)
  let d3 := Module.finrank C (Der C U_pos)
  have : IsDomain (MvPolynomial (Fin d2) C ⊗[C] U_pos) := tDom (C := C)
  have : IsDomain (MvPolynomial (Fin d2) C ⊗[C] MvPolynomial (Fin d3) C) := tDom (C := C)
  have : IsDomain (MvPolynomial (Fin d1) C ⊗[C]
      (MvPolynomial (Fin d2) C ⊗[C] MvPolynomial (Fin d3) C)) := tDom (C := C)
  obtain ⟨e23a⟩ := fractionRingTensorLeftEquiv (A₂ := (U_pos : Type u)) e2
  obtain ⟨e23b⟩ := fractionRingTensorRightEquiv (A₁ := MvPolynomial (Fin d2) C) e3
  obtain ⟨e123a⟩ := fractionRingTensorLeftEquiv (A₂ := (Z_zero ⊗[C] U_pos)) e1
  obtain ⟨e123b⟩ := fractionRingTensorRightEquiv (A₁ := MvPolynomial (Fin d1) C) (e23a.trans e23b)
  let eSum23 := (tensorEquivSum C (Fin d2) (Fin d3) C).trans (renameEquiv C finSumFinEquiv)
  let eSum123 := ((Algebra.TensorProduct.congr (AlgEquiv.refl : MvPolynomial (Fin d1) C ≃ₐ[C] _)
    eSum23).trans (tensorEquivSum C (Fin d1) (Fin (d2 +
      d3)) C)).trans (renameEquiv C finSumFinEquiv)
  have hdim : d1 + (d2 + d3) = Module.finrank C (Der C H) := finrank_bigCell_eq_finrank_lie H l
  exact ⟨((eBig.trans (e123a.trans e123b)).trans (fracEquivOfAlgEquiv eSum123)).trans
    (fracEquivOfAlgEquiv (renameEquiv C (finCongr hdim)))⟩

end ConnectedRationality

section PrincipalChartAtCounit

private noncomputable def awayToFrac {C A : Type u} [CommRing C] [CommRing A] [IsDomain A]
    [Algebra C A] {a : A} (ha : a ≠ 0) : LocA a →ₐ[C] FractionRing A :=
  liftAlgHom (f := IsScalarTower.toAlgHom C A (FractionRing A)) a (IsUnit.mk0 _ fun h0 ↦
    ha (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm)))

private lemma awayToFrac_algebraMap {C A : Type u} [CommRing C] [CommRing A] [IsDomain A]
    [Algebra C A] {a : A} (ha : a ≠ 0) (r : A) :
    awayToFrac (C := C) ha (algebraMap A (LocA a) r) = algebraMap A (FractionRing A) r := by
  simp [awayToFrac, lift_eq]

private lemma awayToFrac_injective {C A : Type u} [CommRing C] [CommRing A] [IsDomain A]
    [Algebra C A] {a : A} (ha : a ≠ 0) : Function.Injective (awayToFrac (C := C) ha) := by
  refine (RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun x hx ↦ ?_)
  obtain ⟨m, r, hxr⟩ := surj a x; have hmap := congrArg (awayToFrac (C := C) ha) hxr
  have hx0 : awayToFrac (C := C) ha x = 0 := RingHom.mem_ker.mp hx
  rw [map_mul, hx0, zero_mul, awayToFrac_algebraMap] at hmap
  have hr : r = 0 := IsFractionRing.injective A (FractionRing A) (hmap.symm.trans (map_zero _).symm)
  subst hr; rw [map_zero] at hxr
  exact ((IsLocalization.Away.algebraMap_isUnit a).pow m).mul_left_eq_zero.mp hxr

private lemma mem_away_of_dvd {C A : Type u} [CommRing C] [CommRing A] [IsDomain A] [Algebra C A]
    {a : A} (ha : a ≠ 0) (z : FractionRing A)
    (hdvd : (IsLocalization.sec (nonZeroDivisors A) z).2.val ∣ a) :
    ∃ w : LocA a, awayToFrac (C := C) ha w = z := by
  obtain ⟨t, ht⟩ := hdvd; let num : A := (IsLocalization.sec (nonZeroDivisors A) z).1
  let den : A := (IsLocalization.sec (nonZeroDivisors A) z).2
  refine ⟨algebraMap A (LocA a) (num * t) * invSelf a, ?_⟩
  have hden0 : algebraMap A (FractionRing A) den ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (IsLocalization.sec (nonZeroDivisors A) z).2.property
  have haF : algebraMap A (FractionRing A) a ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  apply mul_right_cancel₀ hden0; rw [IsLocalization.sec_spec (nonZeroDivisors A) z]
  apply mul_right_cancel₀ haF
  have hmul_inv : awayToFrac (C := C) ha (algebraMap A (LocA a) (num * t) * invSelf a) *
      algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) (num * t) := by
    rw [← awayToFrac_algebraMap (C := C) ha a, ← map_mul, mul_assoc, mul_comm (invSelf a),
      mul_invSelf, mul_one, awayToFrac_algebraMap]
  rw [mul_right_comm, hmul_inv, ← map_mul, ← map_mul, show num * t * den =
    num * (den * t) by ring, ← ht]

private noncomputable def locAwayEquiv {C A B : Type u} [CommRing C] [CommRing A] [Algebra C A]
    [CommRing B] [Algebra C B] (σ : A ≃ₐ[C] B) (a : A) : LocA a ≃ₐ[C] LocA (σ a) :=
  let fwd : LocA a →ₐ[C] LocA (σ a) := liftAlgHom
    (f := (IsScalarTower.toAlgHom C B (LocA (σ a))).comp σ.toAlgHom) a
    (by simpa using IsLocalization.Away.algebraMap_isUnit (σ a))
  let bwd : LocA (σ a) →ₐ[C] LocA a := liftAlgHom
    (f := (IsScalarTower.toAlgHom C A (LocA a)).comp σ.symm.toAlgHom) (σ a)
    (by simpa using IsLocalization.Away.algebraMap_isUnit a)
  AlgEquiv.ofAlgHom fwd bwd
    (IsLocalization.algHom_ext (Submonoid.powers (σ a)) (AlgHom.ext fun y ↦ by
      change fwd (bwd (algebraMap B (LocA (σ a)) y)) = _; simp [fwd, bwd, lift_eq]; rfl))
    (IsLocalization.algHom_ext (Submonoid.powers a) (AlgHom.ext fun x ↦ by
      change bwd (fwd (algebraMap A (LocA a) x)) = _; simp [fwd, bwd, lift_eq]; rfl))

private lemma locAwayEquiv_map {C A B : Type u} [CommRing C] [CommRing A] [Algebra C A] [CommRing B]
    [Algebra C B] (σ : A ≃ₐ[C] B) (a r : A) :
    locAwayEquiv σ a (algebraMap A (LocA a) r) = algebraMap B (LocA (σ a)) (σ r) := by
  simp [locAwayEquiv, lift_eq]

private lemma surj_coeff_ne_zero {C A B : Type u} [CommRing C] [CommRing A] [IsDomain A]
    [Algebra C A] [CommRing B] {a₀ : A} (ha₀ : a₀ ≠ 0)
    (e : FractionRing B ≃+* FractionRing A) (φ : B →+* LocA a₀)
    (hspec : ∀ b, awayToFrac (C := C) ha₀ (φ b) = e (algebraMap B (FractionRing B) b)) {b : B}
    (hb : b ≠ 0) {m : ℕ} {r : A} (hmr : φ b * algebraMap A (LocA a₀) a₀ ^ m =
      algebraMap A (LocA a₀) r) :
    r ≠ 0 := by
  intro hr; subst hr; have hmap := congrArg (awayToFrac (C := C) ha₀) hmr
  rw [map_zero, map_zero, map_mul, map_pow, hspec b, awayToFrac_algebraMap, mul_eq_zero] at hmap
  rcases hmap with h1 | h2
  · exact hb (IsFractionRing.injective B (FractionRing B) (e.injective (h1.trans (by
      rw [map_zero, map_zero]))))
  · exact pow_ne_zero m ha₀ (IsFractionRing.injective A (FractionRing A) (by
      rw [map_pow, h2, map_zero]))

private noncomputable def awayLiftMul {C A : Type u} [CommRing C] [CommRing A] [Algebra C A]
    (a b : A) : LocA a →ₐ[C] LocA (a * b) :=
  liftAlgHom (f := IsScalarTower.toAlgHom C A (LocA (a * b))) a
    (IsUnit.mul_iff.mp (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (a * b))).1

private lemma awayLiftMul_map {C A : Type u} [CommRing C] [CommRing A] [Algebra C A] (a b x : A) :
    awayLiftMul (C := C) a b (algebraMap A (LocA a) x) = algebraMap A (LocA (a * b)) x := by
  simp [awayLiftMul, liftAlgHom_apply, lift_eq]

private lemma awayToFrac_comp_awayLiftMul {C A : Type u} [CommRing C] [CommRing A] [IsDomain A]
    [Algebra C A] {a b : A} (ha : a ≠ 0) (hab : a * b ≠ 0) :
    (awayToFrac (C := C) hab).comp (awayLiftMul (C := C) a b) = awayToFrac (C := C) ha :=
  IsLocalization.algHom_ext (Submonoid.powers a) (AlgHom.ext fun x ↦ by
    change awayToFrac (C := C) hab (awayLiftMul (C := C) a b (algebraMap A (LocA a) x)) =
      awayToFrac (C := C) ha (algebraMap A (LocA a) x)
    rw [awayLiftMul_map, awayToFrac_algebraMap, awayToFrac_algebraMap])

private lemma isUnit_awayLiftMul_of_surj {C A B : Type u} [CommRing C] [CommRing A] [Algebra C A]
    [CommRing B] [Algebra C B] (a r : A) {b : B} {m : ℕ} (φ : B →ₐ[C] LocA a)
    (hmr : φ b * algebraMap A (LocA a) a ^ m = algebraMap A (LocA a) r) :
    IsUnit (awayLiftMul (C := C) a r (φ b)) := by
  have hu : IsUnit (algebraMap A (LocA (a * r)) r) :=
    (IsUnit.mul_iff.mp (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (a * r))).2
  have h1 := congrArg (awayLiftMul (C := C) a r) hmr
  rw [map_mul, map_pow, awayLiftMul_map,
    awayLiftMul_map] at h1; exact (IsUnit.mul_iff.mp (h1.symm ▸ hu)).1

private lemma exists_algHom_away_of_fractionRing {C A B : Type u} [Field C] [CommRing A]
    [Algebra C A] (S : Finset A) (hS : Algebra.adjoin C (S : Set A) = ⊤) [CommRing B] [IsDomain B]
    [Algebra C B] (e : FractionRing A →ₐ[C] FractionRing B) :
    ∃ (b₀ : B) (hb₀ : b₀ ≠ 0) (φ : A →ₐ[C] LocA b₀),
      ∀ a, awayToFrac (C := C) hb₀ (φ a) = e (algebraMap A (FractionRing A) a) := by
  classical
  let b₀ : B := ∏ s : S,
    (IsLocalization.sec (nonZeroDivisors B) (e (algebraMap A (FractionRing A) s.val))).2.val
  have hb₀ : b₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦
    mem_nonZeroDivisors_iff_ne_zero.mp (IsLocalization.sec (nonZeroDivisors B) _).2.property
  let ιB := awayToFrac (C := C) hb₀; have hιB := awayToFrac_injective (C := C) hb₀
  have hmem : ∀ a : A, ∃ w : LocA b₀, ιB w = e (algebraMap A (FractionRing A) a) := fun a ↦ by
    induction (hS ▸ Algebra.mem_top : a ∈ Algebra.adjoin C (S : Set A)) using
      Algebra.adjoin_induction with
    | mem x hx =>
      exact mem_away_of_dvd hb₀ (e (algebraMap A (FractionRing A) x))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨x, hx⟩ : S)))
    | algebraMap c =>
      exact ⟨algebraMap C (LocA b₀) c, by
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply C A (FractionRing A), e.commutes]⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨wx, hwx⟩ := hx; obtain ⟨wy, hwy⟩ := hy
      exact ⟨wx + wy, by rw [map_add, map_add, map_add, hwx, hwy]⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨wx, hwx⟩ := hx; obtain ⟨wy, hwy⟩ := hy
      exact ⟨wx * wy, by rw [map_mul, map_mul, map_mul, hwx, hwy]⟩
  choose val hspec using hmem
  refine ⟨b₀, hb₀,
    { toFun := val
      map_one' := hιB (by rw [hspec, map_one, map_one, map_one])
      map_mul' := fun _ _ ↦ hιB (by rw [hspec, map_mul, map_mul, map_mul, hspec, hspec])
      map_zero' := hιB (by rw [hspec, map_zero, map_zero, map_zero])
      map_add' := fun _ _ ↦ hιB (by rw [hspec, map_add, map_add, map_add, hspec, hspec])
      commutes' := fun c ↦ hιB (by
        rw [hspec, AlgHom.commutes, ← IsScalarTower.algebraMap_apply C A (FractionRing A),
          e.commutes]) }, hspec⟩

private lemma exists_commonDenom_chart_of_fractionRing {C H : Type u} [Field C] [CommRing H]
    [IsDomain H] [Algebra C H] [Algebra.FiniteType C H] {d : ℕ}
    (e : FractionRing H ≃ₐ[C] FractionRing (MvPolynomial (Fin d) C)) :
    ∃ g₁ : H, g₁ ≠ 0 ∧ ∃ q₁ : MvPolynomial (Fin d) C, q₁ ≠ 0 ∧
      Nonempty (LocA g₁ ≃ₐ[C] LocA q₁) := by
  classical
  let R := MvPolynomial (Fin d) C; obtain ⟨SH, hSH⟩ := ‹Algebra.FiniteType C H›
  obtain ⟨q₀, hq₀, φ₀, hφ₀⟩ := exists_algHom_away_of_fractionRing SH hSH e.toAlgHom
  let SR : Finset R := Finset.univ.image MvPolynomial.X
  have hSR : Algebra.adjoin C (SR : Set R) = ⊤ := by
    rw [show (SR : Set R) = Set.range (MvPolynomial.X : Fin d → R) by ext; simp [SR]]
    exact MvPolynomial.adjoin_range_X
  obtain ⟨g₀, hg₀, ψ₀, hψ₀⟩ := exists_algHom_away_of_fractionRing SR hSR e.symm.toAlgHom
  obtain ⟨m, r, hmr⟩ := surj q₀ (φ₀ g₀)
  have hr0 : r ≠ 0 := surj_coeff_ne_zero hq₀ e.toRingEquiv φ₀.toRingHom hφ₀ hg₀ hmr
  let q₁ := q₀ * r; have hq₁ : q₁ ≠ 0 := mul_ne_zero hq₀ hr0
  obtain ⟨k, h, hkh⟩ := surj g₀ (ψ₀ q₁)
  have hh0 : h ≠ 0 := surj_coeff_ne_zero hg₀ e.symm.toRingEquiv ψ₀.toRingHom hψ₀ hq₁ hkh
  let g₁ := g₀ * h; have hg₁ : g₁ ≠ 0 := mul_ne_zero hg₀ hh0
  refine ⟨g₁, hg₁, q₁, hq₁, ⟨?_⟩⟩
  let φ₁ : H →ₐ[C] LocA q₁ := (awayLiftMul (C := C) q₀ r).comp φ₀
  let ψ₁ : R →ₐ[C] LocA g₁ := (awayLiftMul (C := C) g₀ h).comp ψ₀
  let ιR₁ := awayToFrac (C := C) hq₁; let ιH₁ := awayToFrac (C := C) hg₁
  have hφ₁g₀ : IsUnit (φ₁ g₀) := isUnit_awayLiftMul_of_surj (C := C) q₀ r φ₀ hmr
  have hψ₁q₁ : IsUnit (ψ₁ q₁) := isUnit_awayLiftMul_of_surj (C := C) g₀ h ψ₀ hkh
  have hφ₁ : ∀ x, ιR₁ (φ₁ x) = e (algebraMap H _ x) := fun x ↦ by
    change (ιR₁.comp (awayLiftMul (C := C) q₀ r)) (φ₀ x) = _
    rw [awayToFrac_comp_awayLiftMul hq₀ hq₁, hφ₀]; rfl
  have hψ₁ : ∀ p, ιH₁ (ψ₁ p) = e.symm (algebraMap R _ p) := fun p ↦ by
    change (ιH₁.comp (awayLiftMul (C := C) g₀ h)) (ψ₀ p) = _
    rw [awayToFrac_comp_awayLiftMul hg₀ hg₁, hψ₀]; rfl
  have hφ₁h : IsUnit (φ₁ h) := by
    have heq : φ₁ h = algebraMap R (LocA q₁) q₁ * φ₁ g₀ ^ k := awayToFrac_injective (C := C) hq₁ (by
      rw [hφ₁ h, map_mul, map_pow, awayToFrac_algebraMap, hφ₁ g₀]
      have hk := congrArg (awayToFrac (C := C) hg₀) hkh
      rw [map_mul, map_pow, hψ₀, awayToFrac_algebraMap, awayToFrac_algebraMap] at hk
      simpa [map_mul, map_pow] using (congrArg e hk).symm)
    rw [heq]; exact (IsLocalization.Away.algebraMap_isUnit q₁).mul (hφ₁g₀.pow k)
  have hφ₁g₁ : IsUnit (φ₁ g₁) := by rw [show g₁ = g₀ * h from rfl, map_mul]; exact hφ₁g₀.mul hφ₁h
  let fwd : LocA g₁ →ₐ[C] LocA q₁ := liftAlgHom (S := LocA g₁) (f := φ₁) g₁
    (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hφ₁g₁)
  let bwd : LocA q₁ →ₐ[C] LocA g₁ := liftAlgHom (S := LocA q₁) (f := ψ₁) q₁
    (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hψ₁q₁)
  have hfwd : ιR₁.comp fwd = e.toAlgHom.comp ιH₁ := IsLocalization.algHom_ext (Submonoid.powers g₁)
    (AlgHom.ext fun x ↦ by
      change ιR₁ (fwd (algebraMap H (LocA g₁) x)) = e (ιH₁ (algebraMap H (LocA g₁) x))
      rw [show fwd (algebraMap H (LocA g₁) x) = φ₁ x from by rw [liftAlgHom_apply, lift_eq g₁]; rfl,
        hφ₁, awayToFrac_algebraMap])
  have hbwd : ιH₁.comp bwd = e.symm.toAlgHom.comp ιR₁ :=
    IsLocalization.algHom_ext (Submonoid.powers q₁)
    (AlgHom.ext fun p ↦ by
      change ιH₁ (bwd (algebraMap R (LocA q₁) p)) = e.symm (ιR₁ (algebraMap R (LocA q₁) p))
      rw [show bwd (algebraMap R (LocA q₁) p) = ψ₁ p from by rw [liftAlgHom_apply, lift_eq q₁]; rfl,
        hψ₁, awayToFrac_algebraMap])
  refine AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun y ↦ awayToFrac_injective (C := C) hq₁ (by
      change ιR₁ (fwd (bwd y)) = ιR₁ y
      exact (AlgHom.congr_fun hfwd (bwd y)).trans
        ((congrArg e (AlgHom.congr_fun hbwd y)).trans (e.apply_symm_apply _))))
    (AlgHom.ext fun x ↦ awayToFrac_injective (C := C) hg₁ (by
      change ιH₁ (bwd (fwd x)) = ιH₁ x
      exact (AlgHom.congr_fun hbwd (fwd x)).trans
        ((congrArg e.symm (AlgHom.congr_fun hfwd x)).trans (e.symm_apply_apply _))))

/-- **Existence of a principal rational chart at the identity from a fraction-field isomorphism.**
Given a `C`-algebra isomorphism `Frac(H) ≃ₐ[C] Frac(C[T₀, …, T_{d-1}])` for a connected finite-type
commutative Hopf algebra `H` over an algebraically closed field `C` of characteristic zero,
shrinking denominators and translating both `H` (to the counit) and `C[T₀, …, T_{d-1}]` (to the
origin `0`) yields a principal affine open isomorphism `H_f ≃ₐ[C] C[T₀, …, T_{d-1}]_q` with
`ε(f) ≠ 0`, `q(0) ≠ 0`, `H ↪ H_f` injective, and evaluation at `0` intertwined with `ε`. -/
theorem exists_principal_chart_at_counit_of_fractionRing_algEquiv
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum H))
    {d : ℕ} (e : FractionRing H ≃ₐ[C] FractionRing (MvPolynomial (Fin d) C)) :
    ∃ (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
      (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
      (φ : Localization.Away f ≃ₐ[C] Localization.Away q),
      Function.Injective (algebraMap H (Localization.Away f)) ∧
        (IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval (0 : Fin d → C)) q
          (by simpa only [← MvPolynomial.coe_aeval_eq_eval, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe] using hq)).comp φ.toAlgHom =
          IsLocalization.Away.liftAlgHom (f := Bialgebra.counitAlgHom C H) f
            (by simpa only [Bialgebra.counitAlgHom_apply] using hf) := by
  have : IsDomain H := isDomain_of_charZero_of_connected H hconn
  obtain ⟨g₁, hg₁, q₁, _, ⟨φ₀₁⟩⟩ := exists_commonDenom_chart_of_fractionRing e
  obtain ⟨x₀, hx₀⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := C) (K := C) hg₁
  let x : WithConv ((H : Type u) →ₐ[C] C) := WithConv.toConv x₀
  let τ : (H : Type u) ≃ₐ[C] (H : Type u) := rightTranslationAlgAut x; let f : H := τ g₁
  have hf_ne : f ≠ 0 := fun h0 ↦ hg₁ (τ.injective (h0.trans (map_zero τ).symm))
  have hf_unit : IsUnit (Coalgebra.counit (R := C) f) := by
    have hc : Coalgebra.counit (R := C) f = x₀ g₁ := by
      have h1 := AlgHom.congr_fun (counitAlgHom_comp_rightTranslationAlgHom x) g₁
      change counitAlgHom C H ((rightTranslationAlgAut x).toAlgHom g₁) = x.ofConv g₁
      rw [rightTranslationAlgAut_toAlgHom]; exact h1
    rw [hc]; exact IsUnit.mk0 _ hx₀
  have hf_inj : Function.Injective (algebraMap (H : Type u) (LocA f)) :=
    IsLocalization.injective (LocA f)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hf_ne))
  let φ₁ : LocA f ≃ₐ[C] LocA q₁ := (locAwayEquiv τ g₁).symm.trans φ₀₁
  let εLoc : LocA f →ₐ[C] C := liftAlgHom (f := counitAlgHom C H) f
    (by simpa only [counitAlgHom_apply] using hf_unit)
  let ψ : LocA q₁ →ₐ[C] C := εLoc.comp φ₁.symm.toAlgHom
  let a : Fin d → C := fun i ↦ ψ (algebraMap (MvPolynomial (Fin d) C) (LocA q₁) (MvPolynomial.X i))
  let σ : MvPolynomial (Fin d) C ≃ₐ[C] MvPolynomial (Fin d) C := AlgEquiv.ofAlgHom
    (aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i))
    (aeval fun i ↦ MvPolynomial.X i - MvPolynomial.C (a i))
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_sub, aeval_X, aeval_C,
        ← C_eq_algebraMap, add_sub_cancel_right])
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_add, aeval_X, aeval_C,
        ← C_eq_algebraMap, sub_add_cancel])
  have haeval0 : (aeval (0 : Fin d → C)).comp σ.toAlgHom =
      ψ.comp (IsScalarTower.toAlgHom C (MvPolynomial (Fin d) C) (LocA q₁)) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
      change (aeval (0 : Fin d → C)) ((aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i))
        (MvPolynomial.X i)) = _
      rw [aeval_X, map_add, aeval_X, aeval_C, Algebra.algebraMap_self_apply, Pi.zero_apply,
        zero_add]
  let q : MvPolynomial (Fin d) C := σ q₁
  have hq_unit : IsUnit (MvPolynomial.eval 0 q) := by
    have hev : MvPolynomial.eval 0 q = ψ (algebraMap _ (LocA q₁) q₁) := by
      rw [show MvPolynomial.eval 0 q = (aeval (0 : Fin d →
        C)) (σ q₁) by rw [← coe_aeval_eq_eval]; rfl]
      exact AlgHom.congr_fun haeval0 q₁
    rw [hev]; exact (IsLocalization.Away.algebraMap_isUnit q₁).map ψ.toRingHom
  have hq_aeval : IsUnit ((aeval (0 : Fin d → C)).toRingHom q) := by
    simpa only [← coe_aeval_eq_eval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq_unit
  let ePoly : LocA q₁ ≃ₐ[C] LocA q := locAwayEquiv σ q₁
  refine ⟨f, hf_unit, q, hq_unit, φ₁.trans ePoly, hf_inj, ?_⟩
  let evLoc : LocA q →ₐ[C] C := liftAlgHom (S := LocA q) (f := aeval (0 : Fin d → C)) q hq_aeval
  have hev_ePoly : evLoc.comp ePoly.toAlgHom = ψ := IsLocalization.algHom_ext (Submonoid.powers q₁)
    (AlgHom.ext fun r ↦ by
      change evLoc (ePoly (algebraMap (MvPolynomial (Fin d) C) (LocA q₁) r)) =
        ψ (algebraMap (MvPolynomial (Fin d) C) (LocA q₁) r)
      rw [show ePoly (algebraMap _ (LocA q₁) r) = algebraMap _ (LocA q) (σ r) from
        locAwayEquiv_map σ q₁ r]
      change (liftAlgHom (S := LocA q) (f := aeval (0 : Fin d → C)) q hq_aeval)
        (algebraMap _ (LocA q) (σ r)) = _
      rw [liftAlgHom_apply, lift_eq q hq_aeval (σ r)]; exact AlgHom.congr_fun haeval0 r)
  apply AlgHom.ext; intro z; change (evLoc.comp ePoly.toAlgHom) (φ₁ z) =
    εLoc z; rw [hev_ePoly]; simp [ψ]

end PrincipalChartAtCounit

section Witness

/-- Non-degenerate witness (`B₂`): the upper-triangular Borel group `B₂ ⊂ GL₂` is connected,
non-cocommutative, three-dimensional, birational to `𝔸³`, and admits a principal chart. -/
private theorem exists_nonabelian_principalRationalChart_witness
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C),
      ConnectedSpace (PrimeSpectrum H) ∧
      ¬ Coalgebra.IsCocomm C H ∧
      Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) = 3 ∧
      Nonempty (FractionRing H ≃ₐ[C] FractionRing (MvPolynomial (Fin 3) C)) ∧
      ∃ (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
        (q : MvPolynomial (Fin 3) C) (hq : IsUnit (MvPolynomial.eval 0 q))
        (φ : Localization.Away f ≃ₐ[C] Localization.Away q),
        Function.Injective (algebraMap H (Localization.Away f)) ∧
          (IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval (0 : Fin 3 → C)) q
            (by simpa only [← MvPolynomial.coe_aeval_eq_eval, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe] using hq)).comp φ.toAlgHom =
            IsLocalization.Away.liftAlgHom (f := Bialgebra.counitAlgHom C H) f
              (by simpa only [Bialgebra.counitAlgHom_apply] using hf) := by
  obtain ⟨H, hconn, _, hncocomm, hdim, ⟨e3⟩⟩ :=
    exists_nonabelian_connected_solvable_rational (C := C)
  exact ⟨H, hconn, hncocomm, hdim, ⟨e3⟩,
    exists_principal_chart_at_counit_of_fractionRing_algEquiv H hconn e3⟩

end Witness

end PaperLib.AlgebraicGroup
