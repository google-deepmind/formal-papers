module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic

import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterKernel
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Tangent
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Solvable.Lie
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced
import TauCeti.Algebra.AlgebraicGroup.Solvable.Tangent
import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Basic
import TauCeti.Algebra.AlgebraicGroup.Solvable.UpperTriangular
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Ideal
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.Lie.GeneralLinear.Borel
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Birational Rationality of Connected Solvable Algebraic Groups

Over an algebraically closed field $C$ of characteristic zero, every connected solvable affine
algebraic group of finite type has function field purely transcendental over $C$ of transcendence
degree equal to the dimension of its Lie algebra. Equivalently, its coordinate Hopf algebra $H$
has fraction field $C$-algebra isomorphic to $\mathrm{Frac}(C[X_1, \dots, X_d])$, where
$d = \dim_C \mathrm{Lie}(H)$.

The proof proceeds by strong induction on $d$:
1. Local slice rationality for nonzero locally nilpotent derivations on characteristic-zero integral
   domains produces $\mathrm{Frac}(A) \simeq_k \mathrm{Frac}(\ker(D)[X])$.
2. If $\mathrm{Lie}(R_u(H)) = 0$, then $H$ is a split torus of rank $d$, whose coordinate ring is
   birationally equivalent to $C[X_1, \dots, X_d]$.
3. Otherwise $\mathrm{Lie}(R_u(H)) \neq 0$, Lie's theorem gives a 1-dimensional central Lie ideal
   $C \cdot v \subseteq \mathrm{Lie}(R_u(H))$ whose exponential cuts out a normal $\mathbb{G}_a$
   with coinvariant quotient $Q = \ker(\delta_v)$ of dimension $d - 1$.
4. The 3-dimensional upper-triangular Borel group $B_2 \subset \mathrm{GL}_2$ witnesses non-abelian
   birational rationality.

All proofs are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.AlgebraicGroup.fractionRing_algEquiv_polynomial_kerSubalgebra_of_isLocallyNilpotent`
- `PaperLib.AlgebraicGroup.solvable_fractionRing_algEquiv_mvPolynomial`
- `PaperLib.AlgebraicGroup.exists_nonabelian_connected_solvable_rational`

## References

- M. Rosenlicht, *Some basic theorems on algebraic groups*, Amer. J. Math. 78 (1956), 401–443.
- A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126, Springer, 1991, §14–15.
- T. A. Springer, *Linear Algebraic Groups*, 2nd ed., PM 9, Birkhäuser, 1998, §14.
- G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, 2nd ed., Springer, 2017.
-/

public section

namespace PaperLib.AlgebraicGroup

universe u

section SliceRationality

open Polynomial

private lemma algebraMap_away_injective {A : Type*} [CommRing A] [IsDomain A]
    {a : A} (ha : a ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away a)) := by
  have hle : Submonoid.powers a ≤ nonZeroDivisors A := fun _ ⟨n, hn⟩ ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr (hn ▸ pow_ne_zero n ha)
  exact IsLocalization.injective (Localization.Away a) hle

private lemma localization_away_pow_eq_zero {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : Derivation k A A) {a : A} (hDa : D a = 0) (m : ℕ) :
    (D.localization (Submonoid.powers a) (Localization.Away a))
      (algebraMap A (Localization.Away a) a ^ m) = 0 := by
  let Dₐ := D.localization (Submonoid.powers a) (Localization.Away a)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Dₐ.leibniz, ih, smul_zero, add_zero,
      show Dₐ (algebraMap A _ a) = algebraMap A _ (D a) from D.localization_algebraMap _ _ a,
      hDa, map_zero, smul_zero]

private noncomputable def fractionRingAwayAlgEquiv {k A : Type*} [CommSemiring k] [CommRing A]
    [IsDomain A] [Algebra k A] {a : A} (ha : a ≠ 0) :
    FractionRing A ≃ₐ[k] FractionRing (Localization.Away a) := by
  let Aₐ := Localization.Away a
  have hle : Submonoid.powers a ≤ nonZeroDivisors A := fun _ ⟨n, hn⟩ ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr (hn ▸ pow_ne_zero n ha)
  have : IsDomain Aₐ := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have hu : IsUnit ((IsScalarTower.toAlgHom k A (FractionRing A)) a) :=
    IsLocalization.map_units (FractionRing A) ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩
  let g : Aₐ →ₐ[k] FractionRing A :=
    IsLocalization.Away.liftAlgHom (A := k) (f := IsScalarTower.toAlgHom k A (FractionRing A)) a hu
  let : Algebra Aₐ (FractionRing A) := g.toRingHom.toAlgebra
  have : IsScalarTower k Aₐ (FractionRing A) := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : FaithfulSMul Aₐ (FractionRing A) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y hxy
    rw [← sub_eq_zero, ← map_sub] at hxy
    rw [← sub_eq_zero]
    generalize x - y = z at hxy ⊢
    obtain ⟨m, c, hmul⟩ := IsLocalization.Away.surj a z
    have h0 : algebraMap A (FractionRing A) c = 0 := by
      have h1 := congrArg g hmul
      rw [map_mul, show g z = 0 from hxy, zero_mul] at h1
      dsimp only [g] at h1
      rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq] at h1
      exact h1.symm
    have hc0 : c = 0 :=
      IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm)
    rw [hc0, map_zero] at hmul
    exact ((IsLocalization.Away.algebraMap_isUnit a).pow m).mul_left_eq_zero.mp hmul
  have : IsFractionRing Aₐ (FractionRing A) :=
    IsFractionRing.of_field Aₐ (FractionRing A) fun z ↦ by
      obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective A z
      refine ⟨algebraMap A Aₐ x, algebraMap A Aₐ y, ?_⟩
      rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      dsimp only [g]
      rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq,
        IsLocalization.Away.lift_eq]; rfl
  exact (FractionRing.algEquiv (A := Aₐ) (FractionRing A)).symm.restrictScalars k

private lemma clearDenominators_polynomial {k R A : Type*} [CommSemiring k]
    [CommRing R] [IsDomain R] [CommRing A] [Algebra k R] [Algebra k A] (ι : R →ₐ[k] A)
    (hclear : ∀ y : A, ∃ r : R, r ≠ 0 ∧ ∃ c : R, ι r * y = ι c) :
    ∀ (S : Finset ℕ) (p : Polynomial A), p.support ⊆ S →
      ∃ d : R, d ≠ 0 ∧ ∃ q : Polynomial R,
        Polynomial.C (ι d) * p = Polynomial.map ι q := by
  intro S
  classical
  induction S using Finset.induction with
  | empty =>
    intro p hp
    exact ⟨1, one_ne_zero, 0, by
      simp [Polynomial.support_eq_empty.mp (Finset.subset_empty.mp hp)]⟩
  | insert i S hi ih =>
    intro p hp
    let p' := p - Polynomial.monomial i (p.coeff i)
    have hp'_supp : p'.support ⊆ S := fun j hj ↦ by
      have hj' := Polynomial.mem_support_iff.mp hj
      have hjp : j ∈ p.support := by
        by_contra hnot
        have hc : p.coeff j = 0 := Polynomial.notMem_support_iff.mp hnot
        by_cases hji : j = i
        · subst hji; exact hj' (by simp [p'])
        · exact hj' (by simp [p', hc, hji])
      rcases Finset.mem_insert.mp (hp hjp) with rfl | hjS
      · exact False.elim (hj' (by simp [p']))
      · exact hjS
    obtain ⟨d₁, hd₁, q₁, hq₁⟩ := ih p' hp'_supp
    obtain ⟨d₂, hd₂, c₂, hc₂⟩ := hclear (p.coeff i)
    refine ⟨d₂ * d₁, mul_ne_zero hd₂ hd₁,
      Polynomial.C d₂ * q₁ + Polynomial.monomial i (d₁ * c₂), ?_⟩
    conv_lhs => rw [(sub_add_cancel p (Polynomial.monomial i (p.coeff i))).symm]
    rw [map_mul, mul_add, show Polynomial.C (ι d₂ * ι d₁) =
      Polynomial.C (ι d₂) * Polynomial.C (ι d₁) by simp [map_mul],
      mul_assoc (Polynomial.C (ι d₂)) _ p', hq₁,
      mul_comm (Polynomial.C (ι d₂)) (Polynomial.C (ι d₁)),
      mul_assoc (Polynomial.C (ι d₁)) (Polynomial.C (ι d₂)),
      Polynomial.C_mul_monomial, hc₂, Polynomial.C_mul_monomial, ← map_mul]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_monomial,
      RingHom.coe_coe, map_mul]

private noncomputable def fractionRingPolyOfClearing {k R A : Type*} [CommSemiring k]
    [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra k R] [Algebra k A]
    (ι : R →ₐ[k] A) (hι : Function.Injective ι)
    (base : A →ₐ[k] FractionRing (Polynomial R))
    (hbase : ∀ r : R, base (ι r) = algebraMap (Polynomial R) (FractionRing (Polynomial R)) (C r))
    (hclear : ∀ y : A, ∃ r : R, r ≠ 0 ∧ ∃ c : R, ι r * y = ι c) :
    FractionRing (Polynomial R) ≃ₐ[k] FractionRing (Polynomial A) := by
  let mapR : A[X] →ₐ[k] FractionRing R[X] :=
    Polynomial.eval₂AlgHom base (algebraMap R[X] (FractionRing R[X]) X) (fun _ ↦ Commute.all _ _)
  have hmapR_comp (p : R[X]) :
      mapR (Polynomial.map ι p) = algebraMap R[X] (FractionRing R[X]) p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
    | monomial n r =>
      simp only [Polynomial.map_monomial, RingHom.coe_coe, mapR,
        Polynomial.eval₂AlgHom_apply, eval₂_monomial, hbase, ← map_pow, ← map_mul,
        C_mul_X_pow_eq_monomial]
  have hmapR_inj : Function.Injective mapR := by
    intro p q hpq
    rw [← sub_eq_zero, ← map_sub] at hpq
    rw [← sub_eq_zero]
    generalize p - q = r at hpq ⊢
    obtain ⟨d, hd0, q₀, hq₀⟩ := clearDenominators_polynomial ι hclear r.support r subset_rfl
    have hq0 : q₀ = 0 := IsFractionRing.injective R[X] (FractionRing R[X])
      (by rw [← hmapR_comp q₀, ← hq₀, map_mul, hpq, mul_zero, map_zero])
    rw [hq0, Polynomial.map_zero] at hq₀
    exact (mul_eq_zero.mp hq₀).resolve_left
      (C_ne_zero.mpr fun h0 ↦ hd0 (hι (h0.trans (map_zero ι).symm)))
  let : Algebra A[X] (FractionRing R[X]) := mapR.toRingHom.toAlgebra
  have : IsScalarTower k A[X] (FractionRing R[X]) :=
    .of_algebraMap_eq fun r ↦ (mapR.commutes r).symm
  have : FaithfulSMul A[X] (FractionRing R[X]) :=
    (faithfulSMul_iff_algebraMap_injective A[X] _).mpr hmapR_inj
  have : IsFractionRing A[X] (FractionRing R[X]) :=
    IsFractionRing.of_field A[X] (FractionRing R[X]) fun z ↦ by
      obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective R[X] z
      exact ⟨Polynomial.map ι x, Polynomial.map ι y, by
        rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe]
        simp [hmapR_comp]⟩
  exact (FractionRing.algEquiv (A := A[X]) (FractionRing R[X])).symm.restrictScalars k

private noncomputable def fractionRingPolyAway {k R : Type*} [CommSemiring k] [CommRing R]
    [IsDomain R] [Algebra k R] {a : R} (ha : a ≠ 0) :
    FractionRing (Polynomial R) ≃ₐ[k] FractionRing (Polynomial (Localization.Away a)) := by
  let Kₐ := Localization.Away a
  have hle : Submonoid.powers a ≤ nonZeroDivisors R := fun _ ⟨n, hn⟩ ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr (hn ▸ pow_ne_zero n ha)
  have : IsDomain Kₐ := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have hu : IsUnit ((IsScalarTower.toAlgHom k R (FractionRing R[X])) a) := by
    have h0 : (C a : R[X]) ≠ 0 := C_ne_zero.mpr ha
    simpa [IsScalarTower.algebraMap_apply R R[X] (FractionRing R[X])] using
      IsLocalization.map_units (FractionRing R[X]) ⟨C a, mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩
  let base : Kₐ →ₐ[k] FractionRing R[X] :=
    IsLocalization.Away.liftAlgHom (A := k) (f := IsScalarTower.toAlgHom k R (FractionRing R[X]))
      a hu
  refine fractionRingPolyOfClearing (IsScalarTower.toAlgHom k R Kₐ) (algebraMap_away_injective ha)
    base (fun r ↦ ?_) (fun y ↦ ?_)
  · dsimp only [base]
    rw [IsLocalization.Away.coe_liftAlgHom, IsScalarTower.coe_toAlgHom',
      IsLocalization.Away.lift_eq]
    exact IsScalarTower.algebraMap_apply R R[X] (FractionRing R[X]) r
  · obtain ⟨m, c, hc⟩ := IsLocalization.Away.surj a y
    refine ⟨a ^ m, pow_ne_zero m ha, c, ?_⟩
    simpa [mul_comm, map_pow] using hc

private noncomputable def fractionRingPolyFrac {k R : Type*} [CommSemiring k] [CommRing R]
    [IsDomain R] [Algebra k R] :
    FractionRing (Polynomial R) ≃ₐ[k] FractionRing (Polynomial (FractionRing R)) := by
  have hinj : Function.Injective (algebraMap R (FractionRing R[X])) := by
    rw [IsScalarTower.algebraMap_eq R R[X] (FractionRing R[X])]
    exact (IsFractionRing.injective R[X] (FractionRing R[X])).comp fun _ _ h ↦ C_inj.mp h
  let base : FractionRing R →ₐ[k] FractionRing R[X] :=
    { __ := IsFractionRing.lift hinj
      commutes' := fun c ↦ by
        simp [IsScalarTower.algebraMap_apply k R (FractionRing R),
          IsScalarTower.algebraMap_apply k R (FractionRing R[X])] }
  refine fractionRingPolyOfClearing (IsScalarTower.toAlgHom k R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R)) base (fun r ↦ ?_) (fun y ↦ ?_)
  · simp [base, IsScalarTower.algebraMap_apply R R[X] (FractionRing R[X])]
  · obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective R y
    refine ⟨d, nonZeroDivisors.ne_zero hd, c, ?_⟩
    have hd0 : algebraMap R (FractionRing R) d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hd
    simp [mul_div_cancel₀ _ hd0]

private lemma exists_iterate_ne_zero_and_map_eq_zero {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : Derivation k A A) (hD : D.IsLocallyNilpotent) (hne : D ≠ 0) :
    ∃ a y : A, a ≠ 0 ∧ D a = 0 ∧ D y = a := by
  classical
  have hx : ∃ x : A, D x ≠ 0 := by by_contra h; push Not at h; exact hne (Derivation.ext h)
  obtain ⟨x, hx⟩ := hx
  let m := Nat.find (hD x)
  have hm0 : m ≠ 0 := fun h0 ↦ hx (by
    have hs : (⇑D)^[m] x = 0 := Nat.find_spec (hD x)
    rw [h0, Function.iterate_zero_apply] at hs; rw [hs, map_zero])
  have hm1 : m ≠ 1 := fun h1 ↦ hx (by
    have hs : (⇑D)^[m] x = 0 := Nat.find_spec (hD x); simpa [h1] using hs)
  have hm2 : 2 ≤ m := by omega
  refine ⟨D ((⇑D)^[m - 2] x), (⇑D)^[m - 2] x, ?_, ?_, rfl⟩
  · have hmin := Nat.find_min (hD x) (by omega : m - 1 < m)
    change (⇑D)^[m - 1] x ≠ 0 at hmin
    rwa [show m - 1 = (m - 2) + 1 by omega, Function.iterate_succ_apply'] at hmin
  · have hs := Nat.find_spec (hD x)
    change (⇑D)^[m] x = 0 at hs
    rwa [show m = (m - 2) + 1 + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply'] at hs

private lemma isLocallyNilpotent_localization_away {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : Derivation k A A) (hD : D.IsLocallyNilpotent)
    {a : A} (hDa : D a = 0) :
    (D.localization (Submonoid.powers a) (Localization.Away a)).IsLocallyNilpotent := by
  let Dₐ := D.localization (Submonoid.powers a) (Localization.Away a)
  let j := algebraMap A (Localization.Away a)
  have hiter_mul : ∀ (n m : ℕ) (w : Localization.Away a),
      (⇑Dₐ)^[n] (w * j a ^ m) = (⇑Dₐ)^[n] w * j a ^ m := fun n m w ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Dₐ.leibniz,
        localization_away_pow_eq_zero D hDa m, smul_zero, zero_add, smul_eq_mul, mul_comm]
  intro w
  obtain ⟨m, z, hmul⟩ := IsLocalization.Away.surj a w
  obtain ⟨n, hn⟩ := hD z
  refine ⟨n, ?_⟩
  have h0 : (⇑Dₐ)^[n] w * j a ^ m = 0 := by
    rw [← hiter_mul n m w, hmul,
      D.iterate_localization_algebraMap (Submonoid.powers a) (Localization.Away a) n z,
      hn, map_zero]
  exact ((IsLocalization.Away.algebraMap_isUnit a).pow m).mul_left_eq_zero.mp h0

private noncomputable def kerLocalizationAlgEquiv {k A : Type*} [CommRing k] [CommRing A]
    [IsDomain A] [Algebra k A] (D : Derivation k A A) {a : A} (ha : a ≠ 0) (hDa : D a = 0) :
    Localization.Away (⟨a, hDa⟩ : D.kerSubalgebra) ≃ₐ[k]
      (D.localization (Submonoid.powers a) (Localization.Away a)).kerSubalgebra := by
  let a₀ : D.kerSubalgebra := ⟨a, hDa⟩
  let Aₐ := Localization.Away a
  let Kₐ := Localization.Away a₀
  let Dₐ := D.localization (Submonoid.powers a) Aₐ
  let j := algebraMap A Aₐ
  have hj_inj : Function.Injective j := algebraMap_away_injective ha
  have hu : IsUnit (j a) := IsLocalization.Away.algebraMap_isUnit a
  let ι : D.kerSubalgebra →ₐ[k] Aₐ := (IsScalarTower.toAlgHom k A Aₐ).comp D.kerSubalgebra.val
  have hu_ι : IsUnit (ι a₀) := by simpa [ι, a₀, j] using hu
  let φ : Kₐ →ₐ[k] Aₐ := IsLocalization.Away.liftAlgHom (x := a₀) (f := ι) hu_ι
  have hφ_ker : ∀ y : Kₐ, φ y ∈ Dₐ.kerSubalgebra := fun y ↦ by
    rw [Derivation.mem_kerSubalgebra_iff]
    obtain ⟨m, c, hmul⟩ := IsLocalization.Away.surj a₀ y
    have hmap := congrArg φ hmul
    rw [map_mul, map_pow] at hmap
    dsimp only [φ] at hmap
    rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq a₀ hu_ι a₀,
      IsLocalization.Away.lift_eq a₀ hu_ι c] at hmap
    change φ y * j a ^ m = j c.val at hmap
    have hD_map := congrArg Dₐ hmap
    rw [Dₐ.leibniz, localization_away_pow_eq_zero D hDa m, smul_zero, zero_add, smul_eq_mul,
      show Dₐ (j c.val) = j (D c.val) from D.localization_algebraMap _ _ c.val,
      (D.mem_kerSubalgebra_iff _).mp c.property, map_zero] at hD_map
    exact (hu.pow m).mul_right_eq_zero.mp hD_map
  let φ' : Kₐ →ₐ[k] Dₐ.kerSubalgebra :=
    { toFun := fun y ↦ ⟨φ y, hφ_ker y⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
      commutes' := fun r ↦ Subtype.ext (φ.commutes r) }
  refine AlgEquiv.ofBijective φ' ⟨?_, ?_⟩
  · intro x y hxy
    rw [← sub_eq_zero]
    have h0 : φ (x - y) = 0 := by simpa [φ'] using congrArg Subtype.val (sub_eq_zero.mpr hxy)
    generalize x - y = z at h0 ⊢
    obtain ⟨m, c, hmul⟩ := IsLocalization.Away.surj a₀ z
    have hmap := congrArg φ hmul
    rw [map_mul, h0, zero_mul] at hmap
    dsimp only [φ] at hmap
    rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq a₀ hu_ι c] at hmap
    change 0 = j c.val at hmap
    have hc0 : c = 0 := Subtype.ext (hj_inj (hmap.symm.trans (map_zero j).symm))
    rw [hc0, map_zero] at hmul
    exact ((IsLocalization.Away.algebraMap_isUnit a₀).pow m).mul_left_eq_zero.mp hmul
  · rintro ⟨w, hw⟩
    obtain ⟨m, z, hmul⟩ := IsLocalization.Away.surj a w
    have hDz : D z = 0 := by
      apply hj_inj
      rw [← D.localization_algebraMap (Submonoid.powers a) Aₐ z, ← hmul, Dₐ.leibniz,
        localization_away_pow_eq_zero D hDa m, smul_zero, zero_add,
        (Dₐ.mem_kerSubalgebra_iff _).mp hw, smul_zero, map_zero]
    let y : Kₐ := IsLocalization.Away.invSelf a₀ ^ m * algebraMap D.kerSubalgebra Kₐ ⟨z, hDz⟩
    refine ⟨y, Subtype.ext ?_⟩
    have hy_mul :
        y * algebraMap D.kerSubalgebra Kₐ a₀ ^ m = algebraMap D.kerSubalgebra Kₐ ⟨z, hDz⟩ := by
      rw [mul_comm, show y = IsLocalization.Away.invSelf a₀ ^ m *
        algebraMap D.kerSubalgebra Kₐ ⟨z, hDz⟩ from rfl, ← mul_assoc, ← mul_pow,
        IsLocalization.Away.mul_invSelf, one_pow, one_mul]
    have hmap := congrArg φ hy_mul
    rw [map_mul, map_pow] at hmap
    dsimp only [φ] at hmap
    rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq a₀ hu_ι a₀,
      IsLocalization.Away.lift_eq a₀ hu_ι ⟨z, hDz⟩] at hmap
    change φ y * j a ^ m = j z at hmap
    exact (hu.pow m).mul_right_cancel (hmap.trans hmul.symm)

private noncomputable def fractionRingOfAwaySliceEquiv {k A R : Type*} [CommSemiring k]
    [CommRing A] [IsDomain A] [Algebra k A] [CommRing R] [IsDomain R] [Algebra k R]
    {a : A} (ha : a ≠ 0) {r : R} (hr : r ≠ 0)
    (e : Localization.Away a ≃ₐ[k] Polynomial (Localization.Away r)) :
    FractionRing A ≃ₐ[k] FractionRing (Polynomial R) := by
  have hleA : Submonoid.powers a ≤ nonZeroDivisors A := fun _ ⟨n, hn⟩ ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr (hn ▸ pow_ne_zero n ha)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hleA
  have hleR : Submonoid.powers r ≤ nonZeroDivisors R := fun _ ⟨n, hn⟩ ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr (hn ▸ pow_ne_zero n hr)
  have : IsDomain (Localization.Away r) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hleR
  exact ((fractionRingAwayAlgEquiv (k := k) ha).trans
    (IsFractionRing.algEquivOfAlgEquiv e)).trans (fractionRingPolyAway hr).symm

/-- **Local slice rationality**: if $D$ is a nonzero locally nilpotent $k$-derivation on an
integral domain $A$ over a field $k$ of characteristic zero, then $\mathrm{Frac}(A)$ is
$k$-algebra isomorphic to $\mathrm{Frac}(\ker(D)[X])$. -/
theorem fractionRing_algEquiv_polynomial_kerSubalgebra_of_isLocallyNilpotent
    {k : Type u} {A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
    (D : Derivation k A A) (hD : D.IsLocallyNilpotent) (hne : D ≠ 0) :
    Nonempty (FractionRing A ≃ₐ[k] FractionRing (Polynomial D.kerSubalgebra)) := by
  obtain ⟨a, y, ha, hDa, hDy⟩ := exists_iterate_ne_zero_and_map_eq_zero D hD hne
  let Aₐ := Localization.Away a
  let a₀ : D.kerSubalgebra := ⟨a, hDa⟩
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ ha (congrArg Subtype.val h0)
  let Dₐ := D.localization (Submonoid.powers a) Aₐ
  have hDₐ : Dₐ.IsLocallyNilpotent := isLocallyNilpotent_localization_away D hD hDa
  have hu : IsUnit (algebraMap A Aₐ a) := IsLocalization.Away.algebraMap_isUnit a
  have hD_inv : Dₐ (IsLocalization.Away.invSelf a) = 0 := by
    have h1 := congrArg Dₐ (IsLocalization.Away.mul_invSelf a)
    rw [Dₐ.leibniz, Dₐ.map_one_eq_zero,
      show Dₐ (algebraMap A Aₐ a) = algebraMap A Aₐ (D a) from D.localization_algebraMap _ _ a,
      hDa, map_zero, smul_zero, add_zero, smul_eq_mul] at h1
    exact hu.mul_right_eq_zero.mp h1
  let s : Aₐ := IsLocalization.Away.invSelf a * algebraMap A Aₐ y
  have hs : Dₐ s = 1 := by
    rw [Dₐ.leibniz, hD_inv, smul_zero, add_zero, smul_eq_mul,
      show Dₐ (algebraMap A Aₐ y) = algebraMap A Aₐ (D y) from D.localization_algebraMap _ _ y,
      hDy, mul_comm, IsLocalization.Away.mul_invSelf]
  let e_slice : Aₐ ≃ₐ[k] Polynomial Dₐ.kerSubalgebra :=
    ((Derivation.slicePolyAlgEquiv hDₐ hs).symm).restrictScalars k
  let e_ker0 := Polynomial.mapAlgEquiv (kerLocalizationAlgEquiv D ha hDa).symm
  exact ⟨fractionRingOfAwaySliceEquiv ha ha₀ (e_slice.trans e_ker0)⟩

end SliceRationality

section TorusAndExtension

open Polynomial TauCeti

private lemma isDomain_of_connected {C : Type u} [Field C] [CharZero C]
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (_hconn : ConnectedSpace (PrimeSpectrum G)) : IsDomain G := by
  have : IsReduced G := TauCeti.HopfAlgebra.isReduced_of_charZero C G
  have : IrreducibleSpace (PrimeSpectrum G) :=
    CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace C G.obj
  have hprime : (⊥ : Ideal G).IsPrime := by
    simpa [nilradical_eq_zero] using
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical (R := G)).mp inferInstance
  exact IsDomain.of_bot_isPrime G

private noncomputable def bialgEquivOfCommHopfAlgEq {C : Type u} [CommRing C]
    {A B : _root_.CommHopfAlgCat.{u} C} (h : A = B) : A ≃ₐc[C] B :=
  h ▸ BialgEquiv.refl C A

private noncomputable def tangentLieEquivOfBialgEquiv {C : Type u} [CommRing C]
    {H K : Type u} [CommRing H] [CommRing K] [_root_.Bialgebra C H] [_root_.Bialgebra C K]
    (e : H ≃ₐc[C] K) :
    Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C) ≃ₗ⁅C⁆
      Derivation C K (TauCeti.Bialgebra.CounitAlgebra C K C) where
  toFun := derivationCompLieHom (B := C) e.symm.toBialgHom
  invFun := derivationCompLieHom (B := C) e.toBialgHom
  map_add' := map_add _
  map_smul' := map_smul _
  map_lie' := fun {x y} ↦ LieHom.map_lie _ x y
  left_inv d := by
    rw [← LieHom.comp_apply, ← derivationCompLieHom_comp, BialgEquiv.symm_comp,
      derivationCompLieHom_id, LieHom.id_apply]
  right_inv d := by
    rw [← LieHom.comp_apply, ← derivationCompLieHom_comp, BialgEquiv.comp_symm,
      derivationCompLieHom_id, LieHom.id_apply]

private noncomputable def torusGen {C : Type u} [CommRing C] (r : ℕ) (i : Fin r) :
    MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1

private noncomputable def torusExpEmb (r : ℕ) :
    (Fin r →₀ ℕ) →+ (ULift.{u} (Fin r) →₀ ℤ) :=
  (Finsupp.embDomain.addMonoidHom ⟨ULift.up, fun _ _ h ↦ congrArg ULift.down h⟩).comp
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

private lemma torusExpEmb_injective (r : ℕ) : Function.Injective (torusExpEmb.{u} r) := by
  intro m₁ m₂ h
  have h1 :
      Finsupp.embDomain ⟨ULift.up, fun _ _ h ↦ congrArg ULift.down h⟩ (m₁.mapRange Nat.cast rfl) =
        Finsupp.embDomain ⟨ULift.up, fun _ _ h ↦ congrArg ULift.down h⟩
          (m₂.mapRange Nat.cast rfl) := h
  have h2 := Finsupp.embDomain_injective _ h1
  ext i
  exact Nat.cast_injective (Finsupp.ext_iff.mp h2 i)

private lemma aeval_torusGen_monomial {C : Type u} [CommRing C] (r : ℕ)
    (m : Fin r →₀ ℕ) (c : C) :
    MvPolynomial.aeval (R := C) (torusGen.{u} (C := C) r) (MvPolynomial.monomial m c) =
      MonoidAlgebra.single (Multiplicative.ofAdd (torusExpEmb r m)) c := by
  have hpow (i : Fin r) (k : ℕ) :
      torusGen.{u} (C := C) r i ^ k =
        MonoidAlgebra.single (Multiplicative.ofAdd (torusExpEmb r (Finsupp.single i k))) 1 := by
    induction k with
    | zero => simp [torusExpEmb]; rfl
    | succ k ih =>
      rw [pow_succ, ih, torusGen, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
      have h1 : Finsupp.single (ULift.up i) (1 : ℤ) = torusExpEmb r (Finsupp.single i 1) := by
        simp [torusExpEmb, Finsupp.mapRange_single, Finsupp.embDomain_single]; rfl
      rw [h1, ← map_add, Finsupp.single_add]
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
  simp only [map_pow, MvPolynomial.aeval_X, hpow]
  have hprod :
      (m.prod fun i k ↦
          MonoidAlgebra.single (Multiplicative.ofAdd (torusExpEmb r (Finsupp.single i k)))
            (1 : C)) =
        MonoidAlgebra.single (Multiplicative.ofAdd (torusExpEmb r m)) 1 := by
    induction m using Finsupp.induction with
    | zero => simp; rfl
    | single_add a b f ha hb ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ by simp; rfl)
        (fun _ _ _ ↦ by rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, ← map_add,
          Finsupp.single_add]),
        Finsupp.prod_single_index (by simp; rfl), ih, MonoidAlgebra.single_mul_single, one_mul,
        ← ofAdd_add, ← map_add, add_comm]
  rw [hprod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

private lemma aeval_torusGen_injective {C : Type u} [CommRing C] (r : ℕ) :
    Function.Injective (MvPolynomial.aeval (R := C) (torusGen.{u} (C := C) r)) := by
  intro p q hpq
  rw [← sub_eq_zero, ← map_sub] at hpq
  rw [← sub_eq_zero]
  generalize p - q = s at hpq ⊢
  ext m
  change s.coeff m = 0
  have hval :
      (MvPolynomial.aeval (R := C) (torusGen.{u} (C := C) r) s).coeff
          (Multiplicative.ofAdd (torusExpEmb r m)) = 0 := by
    rw [hpq, MonoidAlgebra.coeff_zero]; rfl
  have hcoeff_sum : ∀ (S : Finset (Fin r →₀ ℕ))
      (g : (Fin r →₀ ℕ) → MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
      (x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      (∑ n ∈ S, g n).coeff x = ∑ n ∈ S, (g n).coeff x := by
    classical
    intro S g x
    induction S using Finset.induction with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, add_apply, ih,
        Finset.sum_insert ha]
  conv_lhs at hval => rw [s.as_sum, map_sum, hcoeff_sum]
  simp only [aeval_torusGen_monomial, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hval
  have heq : ∀ n ∈ s.support,
      (if Multiplicative.ofAdd (torusExpEmb.{u} r m) =
          Multiplicative.ofAdd (torusExpEmb.{u} r n) then s.coeff n else 0) =
        if m = n then s.coeff n else 0 := fun n _ ↦ by
    by_cases hmn : m = n
    · simp [hmn]
    · have hne : Multiplicative.ofAdd (torusExpEmb.{u} r m) ≠
          Multiplicative.ofAdd (torusExpEmb.{u} r n) :=
        (Multiplicative.ofAdd.injective.comp (torusExpEmb_injective.{u} r)).ne hmn
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]
  rw [Finset.sum_congr rfl heq] at hval
  by_cases hm : m ∈ s.support
  · simpa [hm] using hval
  · exact MvPolynomial.notMem_support_iff.mp hm

private lemma clearNegPowers_monoidAlgebra {C : Type u} [CommRing C] (r : ℕ) :
    ∀ t : MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      ∃ (m : Fin r →₀ ℕ) (q : MvPolynomial (Fin r) C),
        MvPolynomial.aeval (R := C) (torusGen.{u} (C := C) r) (MvPolynomial.monomial m 1) * t =
          MvPolynomial.aeval (R := C) (torusGen.{u} (C := C) r) q := by
  let φ₀ := MvPolynomial.aeval (R := C) (torusGen.{u} (C := C) r)
  intro t
  induction t using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨m₁, q₁, hq₁⟩ := h₁
    obtain ⟨m₂, q₂, hq₂⟩ := h₂
    refine ⟨m₁ + m₂, MvPolynomial.monomial m₂ 1 * q₁ + MvPolynomial.monomial m₁ 1 * q₂, ?_⟩
    rw [show MvPolynomial.monomial (m₁ + m₂) (1 : C) =
        MvPolynomial.monomial m₁ 1 * MvPolynomial.monomial m₂ 1 by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]]
    simp only [map_mul, map_add, mul_add]
    rw [mul_right_comm _ _ t₁, hq₁,
      mul_comm _ (MvPolynomial.aeval (torusGen.{u} r) (MvPolynomial.monomial m₂ 1)),
      mul_assoc, hq₂]
  | single g c =>
    let g' := Multiplicative.toAdd g
    let m₁ : Fin r →₀ ℕ := (g'.mapRange (fun z : ℤ ↦ (-z).toNat) rfl).mapDomain ULift.down
    let f' : ULift.{u} (Fin r) →₀ ℤ :=
      Finsupp.embDomain ⟨ULift.up, fun _ _ h ↦ congrArg ULift.down h⟩ (m₁.mapRange Nat.cast rfl) +
        g'
    let m₂ : Fin r →₀ ℕ := (f'.mapRange Int.toNat rfl).mapDomain ULift.down
    have h_emb : ∀ (g0 : Fin r →₀ ℤ) (i : Fin r),
        Finsupp.embDomain ⟨ULift.up, fun _ _ h ↦ congrArg ULift.down h⟩ g0 ⟨i⟩ = g0 i :=
      fun g0 i ↦ Finsupp.embDomain_apply_self _ g0 i
    have h_dom : ∀ (u : ULift.{u} (Fin r) →₀ ℕ) (i : Fin r),
        u.mapDomain ULift.down i = u ⟨i⟩ := fun u i ↦
      Finsupp.mapDomain_apply_of_injective ULift.down_injective u ⟨i⟩
    have hm_eq :
        Multiplicative.ofAdd (torusExpEmb.{u} r m₁) * g =
          Multiplicative.ofAdd (torusExpEmb.{u} r m₂) := by
      apply Multiplicative.toAdd.injective
      ext ⟨i⟩
      have htor : ∀ m : Fin r →₀ ℕ, (torusExpEmb.{u} r m) ⟨i⟩ = (m i : ℤ) := fun m ↦ by
        rw [torusExpEmb, AddMonoidHom.comp_apply, Finsupp.embDomain.addMonoidHom_apply,
          Finsupp.mapRange.addMonoidHom_apply, h_emb, Finsupp.mapRange_apply,
          Nat.coe_castAddMonoidHom]
      let z : ℤ := g' ⟨i⟩
      have hm1 : m₁ i = (-z).toNat := by rw [h_dom, Finsupp.mapRange_apply]
      have hf' : f' ⟨i⟩ = (m₁ i : ℤ) + z := by
        rw [FunLike.coe_add, Pi.add_apply, h_emb, Finsupp.mapRange_apply]
      have hm2 : m₂ i = (f' ⟨i⟩).toNat := by rw [h_dom, Finsupp.mapRange_apply]
      change (torusExpEmb.{u} r m₁) ⟨i⟩ + z = (torusExpEmb.{u} r m₂) ⟨i⟩
      rw [htor m₁, htor m₂, hm1, hm2, hf']
      omega
    refine ⟨m₁, MvPolynomial.monomial m₂ c, ?_⟩
    rw [aeval_torusGen_monomial, aeval_torusGen_monomial, MonoidAlgebra.single_mul_single,
      one_mul, hm_eq]

private noncomputable def fractionRingMonoidAlgebraEquivMvPolynomial {C : Type u} [Field C]
    (r : ℕ) [IsDomain (MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))] :
    FractionRing (MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) ≃ₐ[C]
      FractionRing (MvPolynomial (Fin r) C) := by
  let T := MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
  let P := MvPolynomial (Fin r) C
  let φ₀ : P →ₐ[C] T := MvPolynomial.aeval (R := C) (torusGen.{u} (C := C) r)
  have hφ₀_inj : Function.Injective φ₀ := aeval_torusGen_injective r
  let fwd0 : P →ₐ[C] FractionRing T := (IsScalarTower.toAlgHom C T (FractionRing T)).comp φ₀
  have hfwd0_inj : Function.Injective fwd0 := (IsFractionRing.injective T _).comp hφ₀_inj
  let : Algebra P (FractionRing T) := fwd0.toRingHom.toAlgebra
  have : IsScalarTower C P (FractionRing T) :=
    .of_algebraMap_eq fun c ↦ (fwd0.commutes c).symm
  have : FaithfulSMul P (FractionRing T) :=
    (faithfulSMul_iff_algebraMap_injective P _).mpr hfwd0_inj
  have : IsFractionRing P (FractionRing T) :=
    IsFractionRing.of_field P (FractionRing T) fun z ↦ by
      obtain ⟨t₁, t₂, ht₂, rfl⟩ := IsFractionRing.div_surjective T z
      obtain ⟨m₁, q₁, hq₁⟩ := clearNegPowers_monoidAlgebra r t₁
      obtain ⟨m₂, q₂, hq₂⟩ := clearNegPowers_monoidAlgebra r t₂
      have hmono : ∀ m : Fin r →₀ ℕ,
          algebraMap T (FractionRing T) (φ₀ (MvPolynomial.monomial m 1)) ≠ 0 := fun m ↦
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ (one_ne_zero : (1 : C) ≠ 0) (by
            simpa using congrArg (fun x : P ↦ x.coeff m) (hφ₀_inj (h0.trans (map_zero φ₀).symm))))
      have hne1 := hmono m₁; have hne2 := hmono m₂
      have ht₂0 : algebraMap T (FractionRing T) t₂ ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht₂
      have H1 := congrArg (algebraMap T (FractionRing T)) hq₁
      have H2 := congrArg (algebraMap T (FractionRing T)) hq₂
      rw [map_mul] at H1 H2
      refine ⟨q₁ * MvPolynomial.monomial m₂ 1, q₂ * MvPolynomial.monomial m₁ 1, ?_⟩
      simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fwd0,
        AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', map_mul]
      dsimp only [φ₀] at hne1 hne2 ⊢; rw [← H1, ← H2]
      field_simp [hne1, hne2, ht₂0]
  exact (FractionRing.algEquiv (A := P) (FractionRing T)).symm.restrictScalars C

private noncomputable def fractionRingPolyMapEquiv {C A B : Type u} [Field C]
    [CommRing A] [Algebra C A] [CommRing B] [Algebra C B]
    (e : A ≃ₐ[C] B) : FractionRing (Polynomial A) ≃ₐ[C] FractionRing (Polynomial B) :=
  let e_poly : Polynomial A ≃ₐ[C] Polynomial B := { __ := Polynomial.mapAlgEquiv e }
  IsFractionRing.algEquivOfAlgEquiv e_poly

private noncomputable def fractionRingPolyMvPolynomialEquiv {C : Type u} [Field C]
    {Q : Type u} [CommRing Q] [IsDomain Q] [Algebra C Q] {m d : ℕ} (hd : m + 1 = d)
    (eQ : FractionRing Q ≃ₐ[C] FractionRing (MvPolynomial (Fin m) C)) :
    FractionRing (Polynomial Q) ≃ₐ[C] FractionRing (MvPolynomial (Fin d) C) := by
  subst hd
  let e2 : FractionRing (Polynomial (FractionRing Q)) ≃ₐ[C]
      FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) C))) :=
    fractionRingPolyMapEquiv eQ
  let e4 : Polynomial (MvPolynomial (Fin m) C) ≃ₐ[C] MvPolynomial (Fin (m + 1)) C :=
    { __ := (MvPolynomial.optionEquivLeft C (Fin m)).symm.trans
        (MvPolynomial.renameEquiv C (finSuccEquiv m).symm) }
  exact ((fractionRingPolyFrac.trans e2).trans fractionRingPolyFrac.symm).trans
    (IsFractionRing.algEquivOfAlgEquiv e4)

private noncomputable def bialgEquivOfFiniteTypeIso {C : Type u} [CommRing C]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} C} (e : H ≅ K) : H.obj ≃ₐc[C] K.obj :=
  BialgEquiv.ofBialgHom (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
    (FiniteTypeCommHopfAlgCat.toBialgHom e.inv)
    (by rw [← FiniteTypeCommHopfAlgCat.toBialgHom_comp, e.inv_hom_id,
      FiniteTypeCommHopfAlgCat.toBialgHom_id])
    (by rw [← FiniteTypeCommHopfAlgCat.toBialgHom_comp, e.hom_inv_id,
      FiniteTypeCommHopfAlgCat.toBialgHom_id])

private theorem solvable_torus_case {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum H))
    (hsolv : TauCeti.geometricallySolvablePointsCommHopfAlgProperty C H.obj)
    (hbot : (TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H).lieSubalgebra
      (B := C) = ⊥) :
    Nonempty (FractionRing H ≃ₐ[C] FractionRing (MvPolynomial
      (Fin (Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)) := by
  let I_u := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H
  have hI_u_norm : I_u.IsNormal :=
    FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H
  have hI_u_bot : I_u = HopfIdeal.augmentation C H := by
    let Q_u := FiniteTypeCommHopfAlgCat.unipotentRadical H
    have hQ_u_geo : geometricallyConnectedCommHopfAlgProperty C Q_u.obj :=
      FiniteTypeCommHopfAlgCat.geometricallyConnected_unipotentRadical H
    have : ConnectedSpace (PrimeSpectrum Q_u) := hQ_u_geo.connectedSpace
    have : IsDomain Q_u := isDomain_of_connected Q_u inferInstance
    have : IsReduced (H ⧸ I_u.toIdeal) :=
      TauCeti.HopfAlgebra.isReduced_of_charZero C (H ⧸ I_u.toIdeal)
    have hlie_fin : Module.finrank C
        (Derivation C (H ⧸ I_u.toIdeal) (Bialgebra.CounitAlgebra C (H ⧸ I_u.toIdeal) C)) = 0 := by
      rw [(HopfIdeal.quotientLieEquiv (B := C) I_u).toLinearEquiv.finrank_eq, hbot]
      exact finrank_bot C _
    have hdim_u : ringKrullDim Q_u.obj = (0 : WithBot ℕ∞) := by
      have hlie_Q : Module.finrank C
          (Derivation C Q_u.obj (Bialgebra.CounitAlgebra C Q_u.obj C)) = 0 := hlie_fin
      rw [← TauCeti.HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero C Q_u.obj, hlie_Q,
        Nat.cast_zero]
    have haug_bot : HopfIdeal.augmentation C Q_u.obj = ⊥ := by
      by_contra hne
      have hdim_drop := HopfIdeal.ringKrullDim_quotient_add_one_le
        (HopfIdeal.augmentation C Q_u.obj) hQ_u_geo hne
      have : Nontrivial (Q_u.obj ⧸ (HopfIdeal.augmentation C Q_u.obj).toIdeal) :=
        Ideal.Quotient.nontrivial_iff.mpr (HopfIdeal.augmentation_toIdeal_ne_top C Q_u.obj)
      have hnonneg : 0 ≤ ringKrullDim (Q_u.obj ⧸ (HopfIdeal.augmentation C Q_u.obj).toIdeal) :=
        ringKrullDim_nonneg_of_nontrivial
      rw [hdim_u] at hdim_drop
      have hle : (1 : WithBot ℕ∞) ≤
          ringKrullDim (Q_u.obj ⧸ (HopfIdeal.augmentation C Q_u.obj).toIdeal) + 1 := by
        simpa using add_le_add hnonneg (le_refl (1 : WithBot ℕ∞))
      exact not_lt_of_ge (hle.trans hdim_drop) (by decide)
    apply le_antisymm (HopfIdeal.le_augmentation C (↑H.obj) I_u)
    intro x hx
    rw [← HopfIdeal.mem_toIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
    have hmk : Ideal.Quotient.mk I_u.toIdeal x ∈ HopfIdeal.augmentation C Q_u.obj := by
      change Ideal.Quotient.mk I_u.toIdeal x ∈ HopfIdeal.augmentation C (H ⧸ I_u.toIdeal)
      rw [HopfIdeal.mem_augmentation] at hx ⊢
      exact hx
    rw [haug_bot, HopfIdeal.mem_bot] at hmk
    exact hmk
  have hcoinv_top : I_u.coinvariants = ⊤ := by rw [hI_u_bot, HopfIdeal.coinvariants_augmentation]
  have : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero C H
  have : IsDomain H := isDomain_of_connected H hconn
  have hgeo : geometricallyConnectedCommHopfAlgProperty C H.obj :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace C H.obj).mpr hconn
  have : LieAlgebra.IsSolvable (Derivation C H (Bialgebra.CounitAlgebra C H C)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_iff_isSolvable_lieAlgebra hgeo).mp hsolv
  have : Group.IsSolvable (WithConv (H →ₐ[C] C)) :=
    TauCeti.isSolvable_points_of_isSolvable_lie C
  let := hI_u_norm.isHopfSubalgebra_coinvariants.hopfAlgebra
  let Q : FiniteTypeCommHopfAlgCat.{u, u} C :=
    ⟨CommHopfAlgCat.coinvariants hI_u_norm,
      (finiteTypeCommHopfAlgProperty_iff _).mpr hI_u_norm.finiteType_coinvariants⟩
  have hQ_torus : torusCommHopfAlgProperty C Q :=
    FiniteTypeCommHopfAlgCat.torus_coinvariants_unipotentRadical H
  have hQ_split : splitTorusCommHopfAlgProperty C Q :=
    torusCommHopfAlgProperty.split C Q hQ_torus
  obtain ⟨r, ⟨eTQ⟩⟩ := (splitTorusCommHopfAlgProperty_iff C Q).mp hQ_split
  let ιQ : Q.obj →ₐc[C] H.obj := (CommHopfAlgCat.coinvariantsι hI_u_norm).hom
  have hιQ_bij : Function.Bijective ιQ := by
    refine ⟨CommHopfAlgCat.hopfSubalgebraι_injective _, fun x ↦ ?_⟩
    exact ⟨⟨x, hcoinv_top ▸ Algebra.mem_top⟩, rfl⟩
  let eQH_bialg : Q.obj ≃ₐc[C] H.obj := BialgEquiv.ofBijective ιQ hιQ_bij
  let T_r := DiagonalizableGroup.coordinateRing C (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  let eTH_bialg : T_r.obj ≃ₐc[C] H.obj := (bialgEquivOfFiniteTypeIso eTQ).trans eQH_bialg
  have hrank : r = Module.finrank C (Derivation C H (Bialgebra.CounitAlgebra C H C)) := by
    rw [(tangentLieEquivOfBialgEquiv eTH_bialg).toLinearEquiv.finrank_eq.symm]
    have he := (SplitTorus.tangentLinearEquiv (R := C) (B := C) (I := ULift.{u} (Fin r))).finrank_eq
    simpa [T_r] using he.symm
  subst hrank
  have : IsDomain T_r :=
    Function.Injective.isDomain eTH_bialg.toAlgEquiv.toAlgHom eTH_bialg.toAlgEquiv.injective
  exact ⟨(IsFractionRing.algEquivOfAlgEquiv eTH_bialg.toAlgEquiv.symm).trans
    (fractionRingMonoidAlgebraEquivMvPolynomial _)⟩

end TorusAndExtension

section UnipotentStep

open CategoryTheory Polynomial TauCeti
open scoped TensorProduct

private lemma coordinateMap_genericMatrix_eq_zero {C : Type u} [CommRing C] (m : ℕ)
    {i j : Fin m} (hij : j < i) :
    (GeneralLinear.UpperTriangular.coordinateMap C m).hom
      (GeneralLinear.genericMatrix C m i j) = 0 := by
  rw [GeneralLinear.UpperTriangular.coordinateMap_def, CommHopfAlgCat.hom_mkQuotient]
  change Ideal.Quotient.mk (GeneralLinear.UpperTriangular.definingHopfIdeal C m).toIdeal _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal]
  exact Ideal.subset_span ((GeneralLinear.UpperTriangular.mem_definingRelationSet_iff C m _).mpr
    ⟨i, j, hij, by rw [GeneralLinear.genericMatrix_apply]⟩)

private lemma isNilpotent_of_mem_strictUpperTriangular {C : Type*} [CommRing C] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) C} (hM : M ∈ TauCeti.strictUpperTriangular C (Fin m)) :
    IsNilpotent M := by
  have hpow : ∀ k : ℕ, ∀ i j : Fin m, (j : ℕ) < (i : ℕ) + k → (M ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      rw [pow_zero, Matrix.one_apply]
      split_ifs with heq
      · subst heq; omega
      · rfl
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlj : l < j
      · rw [ih i l (by omega), zero_mul]
      · rw [TauCeti.mem_strictUpperTriangular_iff.mp hM l j (not_lt.mp hlj), mul_zero]
  exact ⟨m, Matrix.ext fun i j ↦ hpow m i j (by omega)⟩

private lemma diag_isGroupLikeElem_upperTriangular {C : Type u} [CommRing C] (m : ℕ)
    (i : Fin m) :
    IsGroupLikeElem C ((GeneralLinear.UpperTriangular.coordinateMap C m).hom
      (GeneralLinear.genericMatrix C m i i)) := by
  let p := GeneralLinear.UpperTriangular.coordinateMap C m
  refine ⟨?_, ?_⟩
  · rw [CoalgHomClass.counit_comp_apply, GeneralLinear.genericMatrix_apply,
      GeneralLinear.coordinateHopfAlgebra_counit_X]
    simp
  · rw [← CoalgHomClass.map_comp_comul_apply, GeneralLinear.genericMatrix_apply,
      GeneralLinear.coordinateHopfAlgebra_comul_X, map_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      change p.hom _ ⊗ₜ[C] p.hom _ = 0
      rcases lt_or_gt_of_ne hki with hki | hik
      · have hzero : p.hom (GeneralLinear.genericMatrix C m i k) = 0 :=
          coordinateMap_genericMatrix_eq_zero m hki
        rw [GeneralLinear.genericMatrix_apply] at hzero
        rw [hzero, TensorProduct.zero_tmul]
      · have hzero : p.hom (GeneralLinear.genericMatrix C m k i) = 0 :=
          coordinateMap_genericMatrix_eq_zero m hik
        rw [GeneralLinear.genericMatrix_apply] at hzero
        rw [hzero, TensorProduct.tmul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma lieSubalgebra_unipotentRadical_isNilpotent_and_locallyNilpotent
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    [ConnectedSpace (PrimeSpectrum H)]
    [LieAlgebra.IsSolvable (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))] :
    LieRing.IsNilpotent
        ((TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H).lieSubalgebra
          (B := C)) ∧
      ∀ e ∈ (TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H).lieSubalgebra
          (B := C),
        (TauCeti.Bialgebra.leftInvariantDerivation e).IsLocallyNilpotent := by
  let I_u := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H
  obtain ⟨m, f, hf⟩ := TauCeti.exists_upperTriangular_surjective_of_isSolvable_lie (H := H)
  let φ : GeneralLinear.coordinateHopfAlgebra C m ⟶ H.obj :=
    GeneralLinear.UpperTriangular.coordinateMap C m ≫ f
  have hφ_surj : Function.Surjective φ.hom := by
    rw [CommHopfAlgCat.hom_comp]
    refine hf.comp ?_
    rw [GeneralLinear.UpperTriangular.coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  have : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero C H
  have hgeo : geometricallyConnectedCommHopfAlgProperty C H.obj :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace C H.obj).mpr inferInstance
  have : Group.IsSolvable (WithConv (H →ₐ[C] C)) :=
    TauCeti.isSolvable_points_of_isSolvable_lie C
  have hI_u_char : I_u = _root_.CommHopfAlgCat.characterKernelIdeal H.obj :=
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_characterKernelIdeal H
  have hmatrix : ∀ e ∈ I_u.lieSubalgebra (B := C),
      GeneralLinear.tangentMatrix m (derivationCompLieHom (B := C) φ.hom e) ∈
        TauCeti.strictUpperTriangular C (Fin m) := by
    intro e he
    rw [TauCeti.mem_strictUpperTriangular_iff]
    intro i j hij
    rw [GeneralLinear.tangentMatrix_apply, derivationCompLieHom_apply,
      ← GeneralLinear.genericMatrix_apply]
    rcases hij.lt_or_eq with hlt | hji
    · have hzero : φ.hom (GeneralLinear.genericMatrix C m i j) = 0 := by
        dsimp only [φ]
        rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
          coordinateMap_genericMatrix_eq_zero m hlt, map_zero]
      rw [algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, hzero, map_zero, map_zero]
    · rw [hji]
      have hgl : IsGroupLikeElem C (φ.hom (GeneralLinear.genericMatrix C m i i)) := by
        dsimp only [φ]
        rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
        exact (diag_isGroupLikeElem_upperTriangular m i).map f.hom
      have hmem : φ.hom (GeneralLinear.genericMatrix C m i i) - 1 ∈ I_u := by
        rw [hI_u_char]
        exact _root_.CommHopfAlgCat.sub_one_mem_characterKernelIdeal H.obj ⟨_, hgl⟩
      have hkill := (HopfIdeal.mem_lieSubalgebra_iff I_u e).mp he _ (HopfIdeal.mem_toIdeal.mpr hmem)
      rw [map_sub, e.map_one_eq_zero, sub_zero] at hkill
      rw [algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, hkill, map_zero]
  refine ⟨?_, ?_⟩
  · let : LieRing (Matrix (Fin m) (Fin m) C) := LieRing.ofAssociativeRing
    let : LieAlgebra C (Matrix (Fin m) (Fin m) C) := LieAlgebra.ofAssociativeAlgebra
    let ψ : I_u.lieSubalgebra (B := C) →ₗ⁅C⁆ TauCeti.strictUpperTriangular C (Fin m) :=
      { toFun := fun e ↦
          ⟨GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) m
              (derivationCompLieHom (B := C) φ.hom e.val),
            by simpa [GeneralLinear.tangentLieEquivMatrix_apply] using hmatrix e.val e.property⟩
        map_add' := fun x y ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun c x ↦ Subtype.ext (by
          change GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) m
              (derivationCompLieHom (B := C) φ.hom (c • x).val) =
            c • GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) m
              (derivationCompLieHom (B := C) φ.hom x.val)
          rw [show (c • x : I_u.lieSubalgebra).val = c • x.val from rfl, map_smul, map_smul])
        map_lie' := fun {x y} ↦ Subtype.ext (by
          simp only [LieSubalgebra.coe_bracket, LieHom.map_lie, LieEquiv.map_lie]) }
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy; apply Subtype.ext
      apply derivationCompLieHom_injective_of_surjective (B := C) φ.hom hφ_surj
      apply (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) m).injective
      exact congrArg Subtype.val hxy
    exact Function.Injective.lieAlgebra_isNilpotent (R := C) (f := ψ) hψ_inj
  · intro e he
    have hnilp : IsNilpotent (GeneralLinear.tangentMatrix m (derivationComp φ.hom e)) :=
      isNilpotent_of_mem_strictUpperTriangular (by
        simpa [derivationCompLieHom_apply] using hmatrix e he)
    exact BialgHom.exists_iterate_leftInvariantDerivation_eq_zero_of_surjective φ.hom hφ_surj e
      (GeneralLinear.exists_iterate_leftInvariantDerivation_eq_zero m
        (derivationComp φ.hom e) hnilp)

private theorem exists_weight_vector_in_unipotentRadical_lie
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    [LieAlgebra.IsSolvable (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))]
    (_hJ_nilp : LieRing.IsNilpotent
      ((TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H).lieSubalgebra
        (B := C)))
    (hne : (TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H).lieSubalgebra
      (B := C) ≠ ⊥) :
    ∃ (v : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))
      (χ : Module.Dual C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))),
      v ≠ 0 ∧ v ∈ (TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H).lieSubalgebra
        (B := C) ∧ ∀ d, ⁅d, v⁆ = χ d • v := by
  let L := Derivation C H (Bialgebra.CounitAlgebra C H C)
  let I_u := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H
  have hI_u_norm : I_u.IsNormal := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H
  let J : LieIdeal C L := hI_u_norm.lieIdeal (B := C)
  have hJ_sub : LieIdeal.toLieSubalgebra C L J = I_u.lieSubalgebra (B := C) :=
    hI_u_norm.lieIdeal_toLieSubalgebra
  have hJ_ne_bot : J ≠ ⊥ := fun h0 ↦ hne (by rw [← hJ_sub, h0]; rfl)
  have : Nontrivial J := by
    have hJ_sub_ne : (J : Submodule C L) ≠ ⊥ := fun h0 ↦ hJ_ne_bot (by
      ext x; exact Submodule.ext_iff.mp h0 x)
    obtain ⟨v, hvJ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_sub_ne
    exact nontrivial_of_ne ⟨v, hvJ⟩ 0 (fun h ↦ hv0 (congrArg Subtype.val h))
  let eJ : J ≃ₗ⁅C⁆ I_u.lieSubalgebra (B := C) :=
    LieEquiv.ofEq (LieIdeal.toLieSubalgebra C L J) (I_u.lieSubalgebra (B := C))
      (congrArg (fun S : LieSubalgebra C L ↦ (S : Set L)) hJ_sub)
  have : LieRing.IsNilpotent J :=
    Function.Injective.lieAlgebra_isNilpotent (R := C) (f := eJ.toLieHom) eJ.injective
  have hZ_nontriv : Nontrivial (LieModule.maxTrivSubmodule C J J) :=
    LieModule.nontrivial_max_triv_of_isNilpotent C J J
  let Z : LieIdeal C L :=
    { carrier := {x : L | x ∈ J ∧ ∀ y ∈ J, ⁅y, x⁆ = 0}
      zero_mem' := ⟨J.zero_mem, fun _ _ ↦ lie_zero _⟩
      add_mem' := fun {a b} ha hb ↦ ⟨J.add_mem ha.1 hb.1, fun y hy ↦ by
        rw [lie_add, ha.2 y hy, hb.2 y hy, add_zero]⟩
      smul_mem' := fun c {a} ha ↦ ⟨J.smul_mem c ha.1, fun y hy ↦ by
        rw [lie_smul, ha.2 y hy]; exact smul_zero c⟩
      lie_mem := fun {d x} hx ↦ ⟨J.lie_mem hx.1, fun y hy ↦ by
        have hyd : ⁅y, d⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hy)
        rw [leibniz_lie, hx.2 ⁅y, d⁆ hyd, hx.2 y hy, lie_zero, zero_add]⟩ }
  have : Nontrivial Z := by
    obtain ⟨⟨⟨z, hzJ⟩, hz_triv⟩, hz0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule C J J)
    refine nontrivial_of_ne ⟨z, hzJ, fun y hy ↦ ?_⟩ 0 fun h ↦
      hz0 (Subtype.ext (Subtype.ext (congrArg (fun w : Z ↦ (w : L)) h)))
    exact congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule C J J _).mp hz_triv ⟨y, hy⟩)
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable C L Z
  obtain ⟨⟨v, hvZ⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace Z χ)
  have hv_in : v.val ∈ I_u.lieSubalgebra (B := C) := by
    have hmem : v.val ∈ LieIdeal.toLieSubalgebra C L J := v.property.1; rwa [hJ_sub] at hmem
  refine ⟨v.val, χ, fun h0 ↦ hv0 (Subtype.ext (Subtype.ext h0)), hv_in, fun d ↦ ?_⟩
  exact congrArg Subtype.val ((LieModule.mem_weightSpace χ v).mp hvZ d)

private noncomputable def polyEquivSymm (C : Type u) [CommRing C] :
    Polynomial C ≃ₐ[C] SymmetricAlgebra C C :=
  let fwd : Polynomial C →ₐ[C] SymmetricAlgebra C C :=
    Polynomial.aeval (SymmetricAlgebra.ι C C 1)
  let bwd : SymmetricAlgebra C C →ₐ[C] Polynomial C :=
    SymmetricAlgebra.lift (LinearMap.toSpanSingleton C (Polynomial C) Polynomial.X)
  AlgEquiv.ofAlgHom fwd bwd
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun r ↦ by
      change fwd (bwd (SymmetricAlgebra.ι C C r)) = SymmetricAlgebra.ι C C r
      dsimp only [bwd, fwd]
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply, map_smul,
        Polynomial.aeval_X, ← (SymmetricAlgebra.ι C C).map_smul, smul_eq_mul, mul_one]))
    (Polynomial.algHom_ext (by simp [fwd, bwd]))

private lemma polyEquivSymm_X {C : Type u} [CommRing C] :
    polyEquivSymm C Polynomial.X = SymmetricAlgebra.ι C C 1 := by simp [polyEquivSymm]

private noncomputable def expPointBialgHom {C : Type u} [Field C] [CharZero C]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra C H]
    (v : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))
    (hv : (TauCeti.Bialgebra.leftInvariantDerivation v).IsLocallyNilpotent) :
    H →ₐc[C] SymmetricAlgebra C C :=
  let : Algebra ℚ H := ((algebraMap C H).comp (algebraMap ℚ C)).toAlgebra
  let hv' : ∀ h : H, ∃ n : ℕ, (TauCeti.Bialgebra.leftInvariantDerivation v)^[n] h = 0 := hv
  let f : H →ₐ[C] SymmetricAlgebra C C :=
    (polyEquivSymm C).toAlgHom.comp (TauCeti.Bialgebra.expPointPolynomial v hv')
  BialgHom.ofAlgHom f
    (by
      have he : (Bialgebra.counitAlgHom C (SymmetricAlgebra C C)).comp
          (polyEquivSymm C).toAlgHom = Polynomial.aeval (0 : C) :=
        Polynomial.algHom_ext (by simp [polyEquivSymm_X, SymmetricAlgebra.algebraMapInv_ι])
      dsimp only [f]; rw [← AlgHom.comp_assoc, he]
      exact TauCeti.Bialgebra.aeval_zero_comp_expPointPolynomial v hv')
    (by
      let B := SymmetricAlgebra C C ⊗[C] SymmetricAlgebra C C
      let r : B := SymmetricAlgebra.ι C C 1 ⊗ₜ[C] 1
      let s : B := 1 ⊗ₜ[C] SymmetricAlgebra.ι C C 1
      have hlhs : (Bialgebra.comulAlgHom C (SymmetricAlgebra C C)).comp f =
          (TauCeti.Bialgebra.expPointAt v hv' (r + s)).ofConv := by
        have he : (Bialgebra.comulAlgHom C (SymmetricAlgebra C C)).comp
            (polyEquivSymm C).toAlgHom = Polynomial.aeval (r + s) :=
          Polynomial.algHom_ext (by simp [polyEquivSymm_X, SymmetricAlgebra.comul_ι, r, s])
        dsimp only [f]
        rw [← AlgHom.comp_assoc, he, TauCeti.Bialgebra.expPointAt_def, WithConv.ofConv_toConv]
      have hincl : (Algebra.TensorProduct.includeLeft : SymmetricAlgebra C C →ₐ[C] B).comp
          (polyEquivSymm C).toAlgHom = Polynomial.aeval r :=
        Polynomial.algHom_ext (by simp [polyEquivSymm_X, r])
      have hincr : (Algebra.TensorProduct.includeRight : SymmetricAlgebra C C →ₐ[C] B).comp
          (polyEquivSymm C).toAlgHom = Polynomial.aeval s :=
        Polynomial.algHom_ext (by simp [polyEquivSymm_X, s])
      have hmul : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom C H) =
          (TauCeti.Bialgebra.expPointAt v hv' r * TauCeti.Bialgebra.expPointAt v hv' s).ofConv :=
        by
        ext h; rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, AlgHom.convMul_apply]
        have hl : (Algebra.TensorProduct.includeLeft : SymmetricAlgebra C C →ₐ[C] B).comp f =
            (TauCeti.Bialgebra.expPointAt v hv' r).ofConv := by
          dsimp only [f]
          rw [← AlgHom.comp_assoc, hincl, TauCeti.Bialgebra.expPointAt_def, WithConv.ofConv_toConv]
        have hr : (Algebra.TensorProduct.includeRight : SymmetricAlgebra C C →ₐ[C] B).comp f =
            (TauCeti.Bialgebra.expPointAt v hv' s).ofConv := by
          dsimp only [f]
          rw [← AlgHom.comp_assoc, hincr, TauCeti.Bialgebra.expPointAt_def, WithConv.ofConv_toConv]
        rw [← hl, ← hr]
        have hmap : (Algebra.TensorProduct.lift
            ((Algebra.TensorProduct.includeLeft : SymmetricAlgebra C C →ₐ[C] B).comp f)
            ((Algebra.TensorProduct.includeRight : SymmetricAlgebra C C →ₐ[C] B).comp f)
            fun _ _ ↦ Commute.all _ _) = Algebra.TensorProduct.map f f := by ext x <;> simp
        rw [hmap]
      exact (hmul.trans (congrArg WithConv.ofConv
        (TauCeti.Bialgebra.expPointAt_add v hv' r s).symm)).trans hlhs.symm)

private lemma expPointBialgHom_apply {C : Type u} [Field C] [CharZero C]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra C H]
    (v : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))
    (hv : (TauCeti.Bialgebra.leftInvariantDerivation v).IsLocallyNilpotent) (h : H) :
    expPointBialgHom v hv h =
      let : Algebra ℚ H := ((algebraMap C H).comp (algebraMap ℚ C)).toAlgebra
      polyEquivSymm C (TauCeti.Bialgebra.expPointPolynomial v hv h) := rfl

private lemma derivationComp_pointConjugationBialgEquiv {C : Type u} [CommRing C]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra C H]
    (g : WithConv (H →ₐ[C] C))
    (d : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) :
    derivationComp (TauCeti.HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom d =
      Derivation.adDerivation C (Derivation.pointInCounitAlgebra C g) d := by
  let B := TauCeti.Bialgebra.CounitAlgebra C H C
  let g' := Derivation.pointInCounitAlgebra C g
  let p := (derivationMulEquivTangentKer C H C (Multiplicative.ofAdd d)).val
  have hofId : Algebra.ofId C (DualNumber B) = (TrivSqZeroExt.inlAlgHom C B B).comp
      (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).symm.toAlgHom := by ext
  have hconj := TauCeti.HopfAlgebra.comp_pointConjugationAlgHom g p
  have hmap : AlgHom.mapValue (H := H) (Algebra.ofId C (DualNumber B)) g =
      AlgHom.mapValue (H := H) (TrivSqZeroExt.inlAlgHom C B B) g' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro h
    simp only [AlgHom.mapValue_apply, hofId, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]
    exact congrArg (TrivSqZeroExt.inlAlgHom C B B)
      (Derivation.pointInCounitAlgebra_apply C g h).symm
  rw [hmap] at hconj; ext a
  apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).injective
  have h_alg : ((TauCeti.HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom : H →ₐ[C] H) =
      TauCeti.HopfAlgebra.pointConjugationAlgHom g :=
    TauCeti.HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g
  rw [algEquivSelf_derivationComp_apply, h_alg]
  have hsnd := congrArg (fun x : WithConv (H →ₐ[C] DualNumber B) ↦
    TrivSqZeroExt.snd (x.ofConv a)) hconj
  simp only [AlgHom.comp_apply] at hsnd
  have hp_snd : TrivSqZeroExt.snd (p.ofConv (TauCeti.HopfAlgebra.pointConjugationAlgHom g a)) =
      d (TauCeti.HopfAlgebra.pointConjugationAlgHom g a) :=
    derivationMulEquivTangentKer_apply_snd (Multiplicative.ofAdd d) _
  rw [hp_snd, Derivation.snd_conjugate_tangentPoint d g' a] at hsnd
  exact (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_apply C H C _).symm ▸
    congrArg (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C) hsnd

private lemma adDerivation_mem_span_singleton {C : Type u} [Field C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    [ConnectedSpace (PrimeSpectrum H)] [CharZero C] [IsAlgClosed C]
    {v : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)}
    {χ : Module.Dual C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))}
    (hv_eigen : ∀ d, ⁅d, v⁆ = χ d • v) (g : WithConv (H →ₐ[C] C)) :
    ∃ c : C, Derivation.adDerivation C (Derivation.pointInCounitAlgebra C g) v = c • v := by
  let M := Module.Dual C (Bialgebra.CotangentSpace C H)
  let e : M ≃ₗ⁅C⁆ Derivation C H (Bialgebra.CounitAlgebra C H C) :=
    Derivation.cotangentDualLieEquiv
  let v₀ : M := e.symm v
  let Mv : LieIdeal C M :=
    { carrier := (C ∙ v₀ : Set M)
      zero_mem' := Submodule.zero_mem _, add_mem' := Submodule.add_mem _
      smul_mem' := fun c {x} hx ↦ Submodule.smul_mem _ c hx
      lie_mem := fun {d x} hx ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        have hlie : ⁅d, a • v₀⁆ = (a * χ (e d)) • v₀ := by
          rw [lie_smul, ← smul_smul]; congr 1; apply e.injective
          change e ⁅d, v₀⁆ = e (χ (e d) • v₀)
          rw [e.map_lie, LieEquiv.apply_symm_apply, hv_eigen (e d), map_smul,
            LieEquiv.apply_symm_apply]
        rw [hlie]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _) }
  let := Derivation.adjointComodule (R := C) (H := H)
  let N : Subcomodule C H M := LieIdeal.toAdjointSubcomodule (H := H) Mv
  have hv₀N : v₀ ∈ N := (LieIdeal.mem_toAdjointSubcomodule Mv v₀).mpr
    (Submodule.mem_span_singleton_self v₀)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((LieIdeal.mem_toAdjointSubcomodule Mv _).mp (Comodule.basePointsRepresentation_mem N g hv₀N))
  refine ⟨c, ?_⟩
  have hmap : AlgHom.mapValue (H := H) (Algebra.ofId C C) g = g := by
    apply WithConv.ofConv_injective; ext h; simp
  have h_end := Comodule.endOfPoint_mapValue_algebraOfId_tmul (A := C) (M := M) g (1 : C) v₀
  rw [hmap, ← hc] at h_end
  have hten := Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint
    (R := C) (H := H) (CommAlgCat.of C C) g (1 ⊗ₜ[C] v₀)
  rw [h_end, TensorProduct.tmul_smul, map_smul] at hten
  have hv_ten : Derivation.tangentScalarExtensionEquiv (R := C) (A := H) (B := C) (1 ⊗ₜ[C] v₀) =
      v := by
    ext a; apply (Bialgebra.CounitAlgebra.algEquivSelf C H C).injective
    rw [Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, one_mul,
      Algebra.algebraMap_self_apply, ← Derivation.algEquivSelf_cotangentLinearEquiv_apply,
      ← Derivation.cotangentDualLieEquiv_apply]
    exact congrArg (fun d : Derivation C H (Bialgebra.CounitAlgebra C H C) ↦
      Bialgebra.CounitAlgebra.algEquivSelf C H C (d a)) (e.apply_symm_apply v)
  rw [hv_ten] at hten; exact hten.symm

private theorem isNormal_ker_expPointBialgHom {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C) [ConnectedSpace (PrimeSpectrum H)]
    (v : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))
    (hv : (TauCeti.Bialgebra.leftInvariantDerivation v).IsLocallyNilpotent)
    {χ : Module.Dual C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))}
    (hv_eigen : ∀ d, ⁅d, v⁆ = χ d • v) :
    (TauCeti.HopfIdeal.ker (expPointBialgHom v hv)).IsNormal := by
  let hv' : ∀ z : H, ∃ n : ℕ, (TauCeti.Bialgebra.leftInvariantDerivation v)^[n] z = 0 := hv
  let φ := expPointBialgHom v hv
  let I_v := HopfIdeal.ker φ
  let q_inj : (H ⧸ I_v.toIdeal) →ₐ[C] SymmetricAlgebra C C :=
    Ideal.Quotient.liftₐ I_v.toIdeal φ.toAlgHom fun a ha ↦ by
      rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_ker] at ha; exact ha
  have hq_inj : Function.Injective q_inj := RingHom.lift_injective_of_ker_le_ideal _ _
    fun a ha ↦ by rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_ker]; exact ha
  have : IsDomain (SymmetricAlgebra C C) :=
    Function.Injective.isDomain (polyEquivSymm C).symm.toAlgHom (polyEquivSymm C).symm.injective
  have : IsDomain (H ⧸ I_v.toIdeal) := Function.Injective.isDomain q_inj hq_inj
  have : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero C H
  apply HopfIdeal.isNormal_of_forall_le_conjugate I_v
  intro g x hx; rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_ker]; rw [HopfIdeal.mem_ker] at hx
  obtain ⟨c, hc⟩ := adDerivation_mem_span_singleton H hv_eigen g
  have hder : derivationComp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom v = c • v :=
    (derivationComp_pointConjugationBialgEquiv g v).trans hc
  let : Algebra ℚ H := ((algebraMap C H).comp (algebraMap ℚ C)).toAlgebra
  have hiter : ∀ (n : ℕ) (h : H), (Bialgebra.leftInvariantDerivation (c • v))^[n] h =
      c ^ n • (Bialgebra.leftInvariantDerivation v)^[n] h := by
    intro n h; rw [map_smul]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, smul_apply, Derivation.map_smul, smul_smul,
        pow_succ', Function.iterate_succ_apply']
  have hconj_nilp : ∀ z, ∃ n, (Bialgebra.leftInvariantDerivation (c • v))^[n] z = 0 := by
    intro z; obtain ⟨n, hn⟩ := hv z; exact ⟨n, by rw [hiter, hn, smul_zero]⟩
  have hcomp_exp := BialgHom.expPointPolynomial_comp
    (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom v hv' (by rwa [hder])
  have hscale : Bialgebra.expPointPolynomial (c • v) hconj_nilp =
      (Polynomial.aeval (c • Polynomial.X)).comp (Bialgebra.expPointPolynomial v hv') := by
    ext h n
    have h1 := Bialgebra.coeff_expPointPolynomial (c • v) hconj_nilp h n
    have h2 := Bialgebra.coeff_expPointPolynomial v hv' h n
    rw [h1, hiter]
    have hrat : (n.factorial : ℚ)⁻¹ • (c ^ n • (Bialgebra.leftInvariantDerivation v)^[n] h) =
        c ^ n • ((n.factorial : ℚ)⁻¹ • (Bialgebra.leftInvariantDerivation v)^[n] h) :=
      smul_comm _ _ _
    rw [hrat, Coalgebra.counit.map_smul, ← h2]
    have haeval : (Polynomial.aeval (c • Polynomial.X)
        (Bialgebra.expPointPolynomial v hv' h)).coeff n =
        c ^ n * (Bialgebra.expPointPolynomial v hv' h).coeff n := by
      rw [← Polynomial.comp_eq_aeval]
      clear h1 h2 hrat
      induction (Bialgebra.expPointPolynomial v hv' h) using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
      | monomial k a =>
        rw [Polynomial.monomial_comp, Polynomial.smul_eq_C_mul, mul_pow, ← Polynomial.C_pow,
          ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with hk <;> [ (subst hk; ring); simp ]
    exact (smul_eq_mul _ _).trans haeval.symm
  have hx0 : Bialgebra.expPointPolynomial v hv' x = 0 :=
    (polyEquivSymm C).injective ((hx : polyEquivSymm C _ = 0).trans (map_zero _).symm)
  have hpt : (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom x =
      HopfAlgebra.pointConjugationAlgHom g x := by
    rw [← BialgHom.coe_toAlgHom, HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
  have hpx := AlgHom.congr_fun hcomp_exp x
  rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom, hpt] at hpx
  change φ (HopfAlgebra.pointConjugationAlgHom g x) = 0
  dsimp only [φ]; rw [expPointBialgHom_apply]; dsimp only
  rw [show Bialgebra.expPointPolynomial v hv (HopfAlgebra.pointConjugationAlgHom g x) =
      Bialgebra.expPointPolynomial v hv' (HopfAlgebra.pointConjugationAlgHom g x) from rfl, hpx]
  have hzero : Bialgebra.expPointPolynomial
      (derivationComp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom v)
      (by rwa [hder]) x = 0 := by
    have hsub : ∀ (p : Derivation C H (Bialgebra.CounitAlgebra C H C))
        (hp : ∀ z, ∃ n, (Bialgebra.leftInvariantDerivation p)^[n] z = 0), p = c • v →
        Bialgebra.expPointPolynomial p hp x =
          Polynomial.aeval (c • Polynomial.X) (Bialgebra.expPointPolynomial v hv' x) :=
      fun p hp heqp ↦ by subst heqp; exact AlgHom.congr_fun hscale x
    rw [hsub _ _ hder, hx0, map_zero]
  rw [hzero, map_zero]

private theorem coinvariants_ker_expPointBialgHom {C : Type u} [Field C] [CharZero C]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra C H]
    (v : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))
    (hv : (TauCeti.Bialgebra.leftInvariantDerivation v).IsLocallyNilpotent) :
    (TauCeti.HopfIdeal.ker (expPointBialgHom v hv)).coinvariants =
      (TauCeti.Bialgebra.leftInvariantDerivation v).kerSubalgebra := by
  let : Algebra ℚ H := ((algebraMap C H).comp (algebraMap ℚ C)).toAlgebra
  let hv' : ∀ h : H, ∃ n : ℕ, (TauCeti.Bialgebra.leftInvariantDerivation v)^[n] h = 0 := hv
  let φ := expPointBialgHom v hv
  let D_v := TauCeti.Bialgebra.leftInvariantDerivation v
  let e := polyEquivSymm C
  ext h
  rw [HopfIdeal.mem_coinvariants_ker_iff φ, Derivation.mem_kerSubalgebra_iff]
  let E : H ⊗[C] SymmetricAlgebra C C ≃ₐ[C] H ⊗[C] Polynomial C :=
    Algebra.TensorProduct.congr AlgEquiv.refl e.symm
  have hE_lhs : E (Algebra.TensorProduct.map (AlgHom.id C H) φ.toAlgHom (Coalgebra.comul h)) =
      Algebra.TensorProduct.map (AlgHom.id C H) (Bialgebra.expPointPolynomial v hv')
        (Coalgebra.comul h) := by
    rw [← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply]
    congr 1; ext x <;> simp [E, φ, expPointBialgHom_apply, e]
  have hE_rhs : E (h ⊗ₜ[C] (1 : SymmetricAlgebra C C)) = h ⊗ₜ[C] (1 : Polynomial C) := by simp [E]
  rw [← E.injective.eq_iff, hE_lhs, hE_rhs]
  let P : Polynomial H ≃ₐ[C] H ⊗[C] Polynomial C := _root_.polyEquivTensor C H
  rw [← P.symm.injective.eq_iff]
  have hP_rhs : P.symm (h ⊗ₜ[C] (1 : Polynomial C)) = Polynomial.C h := by
    rw [show P.symm (h ⊗ₜ[C] (1 : Polynomial C)) = h • 1 from by simp [P],
      Algebra.smul_def, mul_one]; rfl
  have hP_lhs : P.symm (Algebra.TensorProduct.map (AlgHom.id C H)
      (Bialgebra.expPointPolynomial v hv') (Coalgebra.comul h)) =
      D_v.taylorExpPolynomial hv' h := by
    ext n
    rw [D_v.coeff_taylorExpPolynomial hv' h n,
      Bialgebra.iterate_leftInvariantDerivation_apply v n h]
    have hcoeff : ∀ t : H ⊗[C] H,
        (P.symm (Algebra.TensorProduct.map (AlgHom.id C H)
          (Bialgebra.expPointPolynomial v hv') t)).coeff n =
        (n.factorial : ℚ)⁻¹ •
          LinearMap.tensorComponent (Coalgebra.counit (R := C) ∘ₗ D_v.toLinearMap ^ n) t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [P, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          _root_.polyEquivTensor_symm_apply_tmul_eq_smul, AddMonoidAlgebra.coeff_smul_apply,
          Polynomial.coeff_map, Bialgebra.coeff_expPointPolynomial,
          LinearMap.tensorComponent_tmul, LinearMap.comp_apply,
          Derivation.coeFn_coe, FunLike.coe_pow_eq_iterate]
        dsimp only [D_v]
        have hrat : (n.factorial : ℚ)⁻¹ • ((⇑(Bialgebra.leftInvariantDerivation v))^[n] b) =
            (algebraMap ℚ C (n.factorial : ℚ)⁻¹) •
              ((⇑(Bialgebra.leftInvariantDerivation v))^[n] b) := by
          rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
        rw [hrat, Coalgebra.counit.map_smul]
        simp only [smul_eq_mul, Algebra.smul_def, map_mul,
          RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
        ring
      | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
    exact hcoeff (Coalgebra.comul h)
  rw [hP_lhs, hP_rhs]
  refine ⟨fun heq ↦ ?_, fun hDv ↦ ?_⟩
  · have h1 := congrArg (fun p : Polynomial H ↦ p.coeff 1) heq
    rw [D_v.coeff_taylorExpPolynomial hv' h 1, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      Function.iterate_one, Polynomial.coeff_C_succ] at h1
    exact h1
  · ext n
    rw [D_v.coeff_taylorExpPolynomial hv' h n]
    rcases n with _ | n
    · simp
    · have hn : (⇑D_v)^[n + 1] h = 0 := by
        rw [Function.iterate_succ_apply, hDv, iterate_map_zero]
      rw [hn, smul_zero, Polynomial.coeff_C_succ]

end UnipotentStep

section MainTheorem

open Polynomial TauCeti GeneralLinear.UpperTriangular

private lemma finrank_lie_add_one_eq_of_frac_poly_equiv {C : Type u} [Field C] [CharZero C]
    (H Q : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C) [IsDomain H] [IsDomain Q]
    (e_HQ : FractionRing H ≃ₐ[C] FractionRing (Polynomial Q)) :
    Module.finrank C (Derivation C Q (TauCeti.Bialgebra.CounitAlgebra C Q C)) + 1 =
      Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) := by
  have hdimH : (Module.finrank C (Derivation C H (Bialgebra.CounitAlgebra C H C)) :
      WithBot ℕ∞) = ringKrullDim H :=
    TauCeti.HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero C H
  have hdimQ : (Module.finrank C (Derivation C Q (Bialgebra.CounitAlgebra C Q C)) :
      WithBot ℕ∞) = ringKrullDim Q :=
    TauCeti.HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero C Q
  have : IsNoetherianRing Q := FiniteTypeCommHopfAlgCat.isNoetherianRing Q
  have htr_H : ringKrullDim H = (Algebra.trdeg C (FractionRing H)).toNat :=
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing C H (FractionRing H)
  have htr_PQ : ringKrullDim (Polynomial Q) =
      (Algebra.trdeg C (FractionRing (Polynomial Q))).toNat :=
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing C (Polynomial Q)
      (FractionRing (Polynomial Q))
  have hdim_eq : ringKrullDim H = ringKrullDim (Polynomial Q) := by
    rw [htr_H, htr_PQ, e_HQ.trdeg_eq]
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ← hdimH, ← hdimQ] at hdim_eq
  have hcast : ((Module.finrank C (Derivation C H (Bialgebra.CounitAlgebra C H C)) : ℕ) :
      WithBot ℕ∞) = ((Module.finrank C (Derivation C Q
        (Bialgebra.CounitAlgebra C Q C)) + 1 : ℕ) : WithBot ℕ∞) := by
    simpa [Nat.cast_add] using hdim_eq
  exact (Nat.cast_injective hcast).symm

private theorem solvable_fractionRing_aux {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] :
    ∀ d : ℕ, ∀ (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C),
      ConnectedSpace (PrimeSpectrum H) →
      TauCeti.geometricallySolvablePointsCommHopfAlgProperty C H.obj →
      Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) = d →
      Nonempty (FractionRing H ≃ₐ[C] FractionRing (MvPolynomial (Fin d) C)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro H hconn hsolv hd
    let I_u := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H
    by_cases hbot : I_u.lieSubalgebra (B := C) = ⊥
    · subst hd; exact solvable_torus_case H hconn hsolv hbot
    · have : IsDomain H := isDomain_of_connected H hconn
      have hgeo : geometricallyConnectedCommHopfAlgProperty C H.obj :=
        (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace C H.obj).mpr hconn
      have : LieAlgebra.IsSolvable (Derivation C H (Bialgebra.CounitAlgebra C H C)) :=
        (geometricallySolvablePointsCommHopfAlgProperty_iff_isSolvable_lieAlgebra hgeo).mp hsolv
      obtain ⟨hJ_nilp, hloc_nilp⟩ :=
        lieSubalgebra_unipotentRadical_isNilpotent_and_locallyNilpotent H
      obtain ⟨v, χ, hv_ne, hv_mem, hv_eigen⟩ :=
        exists_weight_vector_in_unipotentRadical_lie H hJ_nilp hbot
      have hv_nilp : (Bialgebra.leftInvariantDerivation v).IsLocallyNilpotent :=
        hloc_nilp v hv_mem
      let D_v := Bialgebra.leftInvariantDerivation v
      have hD_v_ne : D_v ≠ 0 := fun h0 ↦ hv_ne (by
        ext a; apply (Bialgebra.CounitAlgebra.algEquivSelf C H C).injective
        rw [← Bialgebra.counit_leftInvariantDerivation v a,
          show Bialgebra.leftInvariantDerivation v = D_v from rfl, h0,
          zero_apply, map_zero, zero_apply, map_zero])
      obtain ⟨e_slice⟩ :=
        fractionRing_algEquiv_polynomial_kerSubalgebra_of_isLocallyNilpotent D_v hv_nilp hD_v_ne
      have hI_v_norm : (HopfIdeal.ker (expPointBialgHom v hv_nilp)).IsNormal :=
        isNormal_ker_expPointBialgHom H v hv_nilp hv_eigen
      let := hI_v_norm.isHopfSubalgebra_coinvariants.hopfAlgebra
      let Q : FiniteTypeCommHopfAlgCat.{u, u} C :=
        ⟨CommHopfAlgCat.coinvariants hI_v_norm,
          (finiteTypeCommHopfAlgProperty_iff _).mpr hI_v_norm.finiteType_coinvariants⟩
      have hQ_eq : (HopfIdeal.ker (expPointBialgHom v hv_nilp)).coinvariants = D_v.kerSubalgebra :=
        coinvariants_ker_expPointBialgHom v hv_nilp
      let e_coinv : D_v.kerSubalgebra ≃ₐ[C] Q := (Subalgebra.equivOfEq _ _ hQ_eq).symm
      have : IsDomain Q :=
        Function.Injective.isDomain (CommHopfAlgCat.coinvariantsι hI_v_norm).hom.toAlgHom
          (CommHopfAlgCat.hopfSubalgebraι_injective _)
      let e_HQ : FractionRing H ≃ₐ[C] FractionRing (Polynomial Q) :=
        e_slice.trans (IsFractionRing.algEquivOfAlgEquiv (Polynomial.mapAlgEquiv e_coinv))
      have hQ_irr : IrreducibleSpace (PrimeSpectrum Q) := inferInstance
      have hQ_conn : ConnectedSpace (PrimeSpectrum Q) := inferInstance
      have : Algebra.Smooth C H := (smoothCommHopfAlgProperty_iff _).mp
        (smoothCommHopfAlgProperty_of_charZero C H.obj)
      have hQ_solv : geometricallySolvablePointsCommHopfAlgProperty C Q.obj :=
        geometricallySolvablePointsCommHopfAlgProperty.of_injective_of_smooth
          (CommHopfAlgCat.coinvariantsι hI_v_norm)
          (CommHopfAlgCat.hopfSubalgebraι_injective _) inferInstance hsolv
      have htrdeg : Module.finrank C (Derivation C Q (Bialgebra.CounitAlgebra C Q C)) + 1 = d := by
        rw [← hd]; exact finrank_lie_add_one_eq_of_frac_poly_equiv H Q e_HQ
      have hlt : Module.finrank C (Derivation C Q (Bialgebra.CounitAlgebra C Q C)) < d := by omega
      obtain ⟨eQ⟩ := ih _ hlt Q hQ_conn hQ_solv rfl
      exact ⟨e_HQ.trans (fractionRingPolyMvPolynomialEquiv htrdeg eQ)⟩

/-- **Birational rationality of connected solvable algebraic groups**: over an algebraically
closed field $C$ of characteristic zero, the coordinate Hopf algebra $H$ of any connected
solvable finite-type affine algebraic group has fraction field $C$-algebra isomorphic to the
function field $\mathrm{Frac}(C[X_1, \dots, X_d])$, where $d = \dim_C \mathrm{Lie}(H)$. -/
theorem solvable_fractionRing_algEquiv_mvPolynomial
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum H))
    (hsolv : TauCeti.geometricallySolvablePointsCommHopfAlgProperty C H.obj) :
    Nonempty (FractionRing H ≃ₐ[C]
      FractionRing (MvPolynomial (Fin (Module.finrank C
        (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)) :=
  solvable_fractionRing_aux _ H hconn hsolv rfl

/-- **Non-degenerate witness**: over any algebraically closed field $C$ of characteristic zero,
the 2-by-2 upper-triangular Borel group $B_2 \subset \mathrm{GL}_2$ is connected, solvable,
non-abelian (its coordinate Hopf algebra is not cocommutative), 3-dimensional, and birationally
rational over $C$. -/
theorem exists_nonabelian_connected_solvable_rational
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C,
      ConnectedSpace (PrimeSpectrum H) ∧
      TauCeti.geometricallySolvablePointsCommHopfAlgProperty C H.obj ∧
      ¬ Coalgebra.IsCocomm C H ∧
      Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) = 3 ∧
      Nonempty (FractionRing H ≃ₐ[C] FractionRing (MvPolynomial (Fin 3) C)) := by
  let H := finiteTypeCoordinateHopfAlgebra C 2
  have hobj : H.obj = coordinateHopfAlgebra C 2 := finiteTypeCoordinateHopfAlgebra_obj C 2
  have hgeo : geometricallyConnectedCommHopfAlgProperty C H.obj := by
    rw [hobj]; exact geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra 2 C
  have hconn : ConnectedSpace (PrimeSpectrum H) := hgeo.connectedSpace
  have hsolv : geometricallySolvablePointsCommHopfAlgProperty C H.obj := by
    rw [hobj]; exact geometricallySolvablePointsCommHopfAlgProperty_coordinateHopfAlgebra C 2
  let e_mat : Derivation C H (Bialgebra.CounitAlgebra C H C) ≃ₗ⁅C⁆
      lieSubalgebraOfSubalgebra C (Matrix (Fin 2) (Fin 2) C)
        (Matrix.blockTriangularSubalgebra C C (OrderDual.toDual ∘ weights 2)) :=
    (tangentLieEquivOfBialgEquiv (bialgEquivOfCommHopfAlgEq hobj)).trans
      (GeneralLinear.weightParabolicTangentLieEquiv (R := C) (B := C) (weights 2))
  have hblk : ∀ E : Matrix (Fin 2) (Fin 2) C, E 1 0 = 0 →
      E ∈ Matrix.blockTriangularSubalgebra C C (OrderDual.toDual ∘ weights 2) := by
    intro E h10 i j hij
    simp only [Function.comp_apply, OrderDual.toDual_lt_toDual, weights_lt_weights_iff] at hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hnot_cocomm : ¬ Coalgebra.IsCocomm C H := by
    intro hcocomm
    have : IsLieAbelian (Derivation C H (Bialgebra.CounitAlgebra C H C)) :=
      Derivation.instIsLieAbelianCounitAlgebra
    let E00 : Matrix (Fin 2) (Fin 2) C := Matrix.single 0 0 1
    let E01 : Matrix (Fin 2) (Fin 2) C := Matrix.single 0 1 1
    let x := e_mat.symm ⟨E00, hblk E00 (by simp [E00])⟩
    let y := e_mat.symm ⟨E01, hblk E01 (by simp [E01])⟩
    have hbr0 : e_mat ⁅x, y⁆ = 0 := by rw [trivial_lie_zero _ _ x y, map_zero]
    rw [e_mat.map_lie, e_mat.apply_symm_apply, e_mat.apply_symm_apply] at hbr0
    have h1 : (E00 * E01 - E01 * E00) 0 1 = 0 := by
      have := congrArg (fun M : lieSubalgebraOfSubalgebra C (Matrix (Fin 2) (Fin 2) C) _ ↦
        (M : Matrix (Fin 2) (Fin 2) C) 0 1) hbr0
      simpa [Ring.lie_def] using this
    have h2 : (E00 * E01 - E01 * E00) 0 1 = 1 := by simp [E00, E01]
    exact one_ne_zero (h2.symm.trans h1)
  have hfin : Module.finrank C (Derivation C H (Bialgebra.CounitAlgebra C H C)) = 3 := by
    let e3 : lieSubalgebraOfSubalgebra C (Matrix (Fin 2) (Fin 2) C)
        (Matrix.blockTriangularSubalgebra C C (OrderDual.toDual ∘ weights 2)) ≃ₗ[C]
        (Fin 3 → C) :=
      { toFun := fun M ↦ ![(M : Matrix (Fin 2) (Fin 2) C) 0 0,
          (M : Matrix (Fin 2) (Fin 2) C) 0 1, (M : Matrix (Fin 2) (Fin 2) C) 1 1]
        invFun := fun v ↦ ⟨!![v 0, v 1; 0, v 2], hblk _ rfl⟩
        map_add' := fun M N ↦ by ext k; fin_cases k <;> rfl
        map_smul' := fun c M ↦ by ext k; fin_cases k <;> rfl
        left_inv := fun M ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> first
            | rfl
            | exact (M.property (i := 1) (j := 0) (by
                simp only [Function.comp_apply, OrderDual.toDual_lt_toDual,
                  weights_lt_weights_iff]; decide)).symm
        right_inv := fun v ↦ by ext k; fin_cases k <;> rfl }
    rw [(e_mat.toLinearEquiv.trans e3).finrank_eq]; simp
  exact ⟨H, hconn, hsolv, hnot_cocomm, hfin,
    hfin ▸ solvable_fractionRing_algEquiv_mvPolynomial H hconn hsolv⟩

end MainTheorem

end PaperLib.AlgebraicGroup
