module

public import PaperLib.RingTheory.Jacobian.PolyMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PolynomialLuroth
import PaperLib.RingTheory.Jacobian.PolyImageDim
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.Content
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Birational Polynomial Maps, Formanek's and Keller's Theorems, and the Jacobian Conjecture

This module develops left-to-two-sided polynomial invertibility over Noetherian commutative rings,
Formanek's rational-field generation theorem for polynomial maps with unit Jacobian determinant in
characteristic zero, birational square polynomial maps `MvPolynomial.IsBirationalPolyMap` and
Keller's birational invertibility theorem, the canonical standard Lean axioms `Prop` formulation of
the
Jacobian conjecture (`MvPolynomial.JacobianConjectureFor`,
`MvPolynomial.PlaneJacobianConjectureFor`, `MvPolynomial.JacobianConjecture`), equivalent
reductions, unconditional dimension-`0`, dimension-`1`, and affine (`totalDegree ≤ 1`) special
cases, a nonlinear planar shear witness over `ℚ`, and Frobenius sharpness counterexamples in prime
characteristic.

## Main declarations

- `RingHom.injective_of_surjective_of_isNoetherianRing`,
  `MvPolynomial.isPolyInverse_of_compPoly_eq_X`,
  `MvPolynomial.hasPolyInverse_iff_exists_compPoly_eq_X`: left-invertible polynomial maps over
  Noetherian commutative rings are two-sided polynomially invertible.
- `MvPolynomial.formanek_adjoin_fin_succ_eq_top`, `MvPolynomial.formanek_adjoin_fin_two_eq_top`:
  Formanek's rational-field generation theorem (`[Formanek94, Theorem 2]`).
- `MvPolynomial.IsBirationalPolyMap`, `MvPolynomial.isBirationalPolyMap_def`,
  `MvPolynomial.isBirationalPolyMap_X`, `MvPolynomial.HasPolyInverse.isBirationalPolyMap`,
  `MvPolynomial.isBirationalPolyMap_iff_exists_mul_eq`,
  `MvPolynomial.hasPolyInverse_of_isBirationalPolyMap`,
  `MvPolynomial.hasPolyInverse_iff_isBirationalPolyMap_and_isUnit_det`: birational polynomial maps
  and Keller's birational invertibility theorem (`[Keller39, Satz 3]`).
- `MvPolynomial.JacobianConjectureFor`, `MvPolynomial.jacobianConjectureFor_def`,
  `MvPolynomial.PlaneJacobianConjectureFor`, `MvPolynomial.planeJacobianConjectureFor_def`,
  `MvPolynomial.JacobianConjecture`, `MvPolynomial.jacobianConjecture_def`,
  `MvPolynomial.JacobianConjecture.planeJacobianConjectureFor`,
  `MvPolynomial.jacobianConjectureFor_congr`,
  `MvPolynomial.jacobianConjecture_iff_forall_fintype`,
  `MvPolynomial.jacobianConjectureFor_iff_det_eq_one`,
  `MvPolynomial.jacobianConjectureFor_iff_isBirationalPolyMap`: canonical standard Lean axioms
  `Prop`
  predicates for the Jacobian conjecture and equivalent reductions.
- `MvPolynomial.jacobianConjectureFor_of_isEmpty`,
  `MvPolynomial.jacobianConjectureFor_of_subsingleton`,
  `MvPolynomial.hasPolyInverse_of_totalDegree_le_one`,
  `MvPolynomial.det_jacobianMatrix_shear_rat`, `MvPolynomial.isPolyInverse_shear_rat`,
  `MvPolynomial.hasPolyInverse_shear_rat`, `MvPolynomial.totalDegree_shear_rat_zero`,
  `MvPolynomial.not_jacobianConjectureFor_zmod_prime`,
  `MvPolynomial.not_planeJacobianConjectureFor_zmod_prime`,
  `MvPolynomial.not_jacobianConjecture_zmod_prime`: unconditional base cases, nonlinear shear
  witness over `ℚ`, and positive-characteristic sharpness counterexamples.

## References

* Lázaro O. Rodríguez Díaz, *On the origin of the Jacobian conjecture*, arXiv:2512.23614 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped nonZeroDivisors Polynomial

namespace MvPolynomial

/-! ### 1. Left-to-two-sided polynomial invertibility over Noetherian rings -/

section LeftInverseNoetherian

/-- Every surjective ring endomorphism of a Noetherian commutative ring is injective. -/
theorem _root_.RingHom.injective_of_surjective_of_isNoetherianRing {A : Type*}
    [CommRing A] [IsNoetherianRing A] (φ : A →+* A) (hφ : Function.Surjective φ) :
    Function.Injective φ := by
  let I : ℕ → Ideal A := fun n ↦ Nat.rec ⊥ (fun _ J ↦ J.comap φ) n
  have hmem : ∀ (n : ℕ) (x : A), x ∈ I n ↔ φ^[n] x = 0 := fun n ↦ by
    induction n with
    | zero => simp [I]
    | succ n ih => intro x; change φ x ∈ I n ↔ φ^[n + 1] x = 0; rw [ih, Function.iterate_succ_apply]
  have hmono : Monotone I := monotone_nat_of_le_succ fun n x hx ↦ by
    rw [hmem n x] at hx; rw [hmem (n + 1) x, Function.iterate_succ_apply', hx, map_zero]
  obtain ⟨N, hN⟩ :=
    monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian A A) ⟨I, hmono⟩
  have hstab : I N = I (N + 1) := hN (N + 1) (Nat.le_succ N)
  refine (injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := hφ.iterate N x
  exact (hmem N y).mp (hstab ▸ by rw [hmem (N + 1) y, Function.iterate_succ_apply', hx])

/-- Over a Noetherian commutative ring `R` in finitely many variables `σ`, any left polynomial
inverse `Q` of `P` (`compPoly Q P = X`) is automatically a two-sided polynomial inverse
(`IsPolyInverse P Q`). -/
theorem isPolyInverse_of_compPoly_eq_X {R σ : Type*} [CommRing R] [IsNoetherianRing R] [Finite σ]
    {P Q : σ → MvPolynomial σ R} (hQP : compPoly Q P = X) :
    IsPolyInverse P Q := by
  have hcomp : (aeval P).comp (aeval Q) = AlgHom.id R (MvPolynomial σ R) :=
    MvPolynomial.algHom_ext fun i ↦ by simpa [AlgHom.comp_apply] using congrFun hQP i
  have hsurj : Function.Surjective (aeval P : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) :=
    fun f ↦ ⟨aeval Q f, DFunLike.congr_fun hcomp f⟩
  have hinj : Function.Injective (aeval P : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) :=
    RingHom.injective_of_surjective_of_isNoetherianRing (aeval P).toRingHom hsurj
  refine (isPolyInverse_def P Q).mpr ⟨hQP, _root_.funext fun i ↦ hinj ?_⟩
  simpa [AlgHom.comp_apply] using DFunLike.congr_fun hcomp (P i)

/-- Over a Noetherian commutative ring `R` in finitely many variables `σ`, a square polynomial map
`P` has a two-sided polynomial inverse if and only if it admits a left polynomial inverse `Q`
satisfying `compPoly Q P = X`. -/
theorem hasPolyInverse_iff_exists_compPoly_eq_X {R σ : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite σ] (P : σ → MvPolynomial σ R) :
    HasPolyInverse P ↔ ∃ Q : σ → MvPolynomial σ R, compPoly Q P = X := by
  rw [hasPolyInverse_def]
  exact ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q, ((isPolyInverse_def P Q).mp hQ).1⟩,
    fun ⟨Q, hQP⟩ ↦ ⟨Q, isPolyInverse_of_compPoly_eq_X hQP⟩⟩

end LeftInverseNoetherian

/-! ### 2. Formanek's rational-field generation theorem -/

section Formanek

private lemma algebraMap_aeval_mem_intermediateField {k σ ι L : Type*} [Field k] [Field L]
    [Algebra k L] [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    (F : IntermediateField k L) (g : ι → MvPolynomial σ k)
    (hg : ∀ i, algebraMap (MvPolynomial σ k) L (g i) ∈ F) (f : MvPolynomial ι k) :
    algebraMap (MvPolynomial σ k) L (aeval g f) ∈ F := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, ← IsScalarTower.algebraMap_apply k (MvPolynomial σ k) L]
    exact F.algebraMap_mem r
  | add p q hp hq => rw [map_add, map_add]; exact F.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X, map_mul]; exact F.mul_mem hp (hg i)

private lemma algebraMap_mem_intermediateField_of_X {k σ L : Type*} [Field k] [Field L]
    [Algebra k L] [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    (F : IntermediateField k L) (hX : ∀ i : σ, algebraMap (MvPolynomial σ k) L (X i) ∈ F)
    (f : MvPolynomial σ k) :
    algebraMap (MvPolynomial σ k) L f ∈ F := by
  have h := algebraMap_aeval_mem_intermediateField F X hX f
  rwa [aeval_X_left_apply] at h

private lemma mem_adjoin_singleton_iff_exists_comp {κ : Type*} [Field κ] (w p : κ[X]) :
    p ∈ Algebra.adjoin κ ({w} : Set κ[X]) ↔ ∃ Q : κ[X], Q.comp w = p := by
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx => exact Set.mem_singleton_iff.mp hx ▸ ⟨Polynomial.X, Polynomial.X_comp⟩
    | algebraMap r => exact ⟨Polynomial.C r, Polynomial.C_comp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨A, rfl⟩ := hx; obtain ⟨B, rfl⟩ := hy; exact ⟨A + B, Polynomial.add_comp⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨A, rfl⟩ := hx; obtain ⟨B, rfl⟩ := hy; exact ⟨A * B, Polynomial.mul_comp A B w⟩
  · rintro ⟨Q, rfl⟩
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.add_comp]; exact Subalgebra.add_mem _ ha hb
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) m)

private noncomputable def fractionRingPolyToRatFunc (A : Type*) [CommRing A] [IsDomain A] :
    FractionRing A[X] →+* RatFunc (FractionRing A) :=
  IsFractionRing.lift (g := (algebraMap (FractionRing A)[X] (RatFunc (FractionRing A))).comp
    (Polynomial.mapRingHom (algebraMap A (FractionRing A))))
    ((IsFractionRing.injective (FractionRing A)[X] (RatFunc (FractionRing A))).comp
      (Polynomial.map_injective _ (IsFractionRing.injective A (FractionRing A))))

private lemma fractionRingPolyToRatFunc_algebraMap {A : Type*} [CommRing A] [IsDomain A]
    (p : A[X]) :
    fractionRingPolyToRatFunc A (algebraMap A[X] (FractionRing A[X]) p) =
      algebraMap (FractionRing A)[X] (RatFunc (FractionRing A))
        (p.map (algebraMap A (FractionRing A))) :=
  IsLocalization.lift_eq _ p

private lemma fractionRingPolyToRatFunc_surjective (A : Type*) [CommRing A] [IsDomain A] :
    Function.Surjective (fractionRingPolyToRatFunc A) := fun z ↦ by
  let κ := FractionRing A
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := κ[X]) z
  let p' : A[X] := IsLocalization.integerNormalization A⁰ p
  let q' : A[X] := IsLocalization.integerNormalization A⁰ q
  obtain ⟨c, hc, hp'⟩ := IsLocalization.integerNormalization_spec A⁰ p
  obtain ⟨d, hd, hq'⟩ := IsLocalization.integerNormalization_spec A⁰ q
  have hc_ne : algebraMap A κ c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  have hd_ne : algebraMap A κ d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hcd_ne : algebraMap κ[X] (RatFunc κ)
      (Polynomial.C (algebraMap A κ c) * Polynomial.C (algebraMap A κ d)) ≠ 0 := fun h0 ↦ by
    have h1 := IsFractionRing.injective κ[X] (RatFunc κ) (h0.trans (map_zero _).symm)
    rw [← Polynomial.C_mul, Polynomial.C_eq_zero] at h1
    exact mul_ne_zero hc_ne hd_ne h1
  refine ⟨algebraMap A[X] (FractionRing A[X]) (Polynomial.C d * p') /
    algebraMap A[X] (FractionRing A[X]) (Polynomial.C c * q'), ?_⟩
  have hp'' : p'.map (algebraMap A κ) = Polynomial.C (algebraMap A κ c) * p := by
    simpa [Algebra.smul_def, Polynomial.algebraMap_eq] using hp'
  have hq'' : q'.map (algebraMap A κ) = Polynomial.C (algebraMap A κ d) * q := by
    simpa [Algebra.smul_def, Polynomial.algebraMap_eq] using hq'
  rw [map_div₀, fractionRingPolyToRatFunc_algebraMap, fractionRingPolyToRatFunc_algebraMap,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hp'', hq'']
  have hnum : Polynomial.C (algebraMap A κ d) * (Polynomial.C (algebraMap A κ c) * p) =
      (Polynomial.C (algebraMap A κ c) * Polynomial.C (algebraMap A κ d)) * p := by ring
  have hden : Polynomial.C (algebraMap A κ c) * (Polynomial.C (algebraMap A κ d) * q) =
      (Polynomial.C (algebraMap A κ c) * Polynomial.C (algebraMap A κ d)) * q := by ring
  rw [hnum, hden, RingHom.map_mul _ _ p, RingHom.map_mul _ _ q, mul_div_mul_left _ _ hcd_ne]

private noncomputable def fractionRingPolyEquivRatFunc (A : Type*) [CommRing A] [IsDomain A] :
    FractionRing A[X] ≃+* RatFunc (FractionRing A) :=
  RingEquiv.ofBijective (fractionRingPolyToRatFunc A)
    ⟨(fractionRingPolyToRatFunc A).injective, fractionRingPolyToRatFunc_surjective A⟩

private lemma fractionRingPolyEquivRatFunc_algebraMap {A : Type*} [CommRing A] [IsDomain A]
    (p : A[X]) :
    fractionRingPolyEquivRatFunc A (algebraMap A[X] (FractionRing A[X]) p) =
      algebraMap (FractionRing A)[X] (RatFunc (FractionRing A))
        (p.map (algebraMap A (FractionRing A))) :=
  fractionRingPolyToRatFunc_algebraMap p

private lemma exists_poly_comp_of_mem_adjoin_ufd {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {w f : A[X]} (hw_prim : w.IsPrimitive) (hw0 : w.coeff 0 = 0)
    {Q : (FractionRing A)[X]}
    (hQ : Q.comp (w.map (algebraMap A (FractionRing A))) =
      f.map (algebraMap A (FractionRing A))) :
    ∃ R : A[X], R.comp w = f := by
  classical
  let κ := FractionRing A
  let : NormalizedGCDMonoid A := Nonempty.some inferInstance
  let S₀ : A[X] := IsLocalization.integerNormalization A⁰ Q
  obtain ⟨d₀, hd₀_mem, hS₀⟩ := IsLocalization.integerNormalization_spec A⁰ Q
  have hd₀_ne : d₀ ≠ 0 := nonZeroDivisors.ne_zero hd₀_mem
  have hS₀_comp : S₀.comp w = Polynomial.C d₀ * f := by
    apply Polynomial.map_injective _ (IsFractionRing.injective A κ)
    have hS₀' : S₀.map (algebraMap A κ) = Polynomial.C (algebraMap A κ d₀) * Q := by
      simpa [Algebra.smul_def, Polynomial.algebraMap_eq] using hS₀
    rw [Polynomial.map_comp, hS₀', Polynomial.mul_comp, Polynomial.C_comp, hQ,
      Polynomial.map_mul, Polynomial.map_C]
  by_cases hS₀_zero : S₀ = 0
  · rw [hS₀_zero, Polynomial.zero_comp] at hS₀_comp
    exact ⟨0, by simp [(mul_eq_zero.mp hS₀_comp.symm).resolve_left
      (Polynomial.C_ne_zero.mpr hd₀_ne)]⟩
  · set g : A := GCDMonoid.gcd d₀ S₀.content
    have hg_ne : g ≠ 0 := fun h ↦ hd₀_ne (zero_dvd_iff.mp (h ▸ GCDMonoid.gcd_dvd_left d₀ _))
    obtain ⟨d, hd_eq⟩ := GCDMonoid.gcd_dvd_left d₀ S₀.content
    obtain ⟨S, hS_eq⟩ := Polynomial.dvd_content_iff_C_dvd.mp (GCDMonoid.gcd_dvd_right d₀ S₀.content)
    have hd_ne : d ≠ 0 := fun h ↦ hd₀_ne (by rw [hd_eq, h, mul_zero])
    have hS_comp : S.comp w = Polynomial.C d * f := by
      refine mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hg_ne) ?_
      calc Polynomial.C g * S.comp w
          = (Polynomial.C g * S).comp w := by rw [Polynomial.mul_comp, Polynomial.C_comp]
        _ = S₀.comp w := by rw [← hS_eq]
        _ = Polynomial.C g * (Polynomial.C d * f) := by
          rw [hS₀_comp, hd_eq, Polynomial.C_mul, mul_assoc]
    have hd_unit : IsUnit d := by
      by_contra hnd
      obtain ⟨π, hπ_irr, hπ_d⟩ := WfDvdMonoid.exists_irreducible_factor hnd hd_ne
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      let Iπ : Ideal A := Ideal.span ({π} : Set A)
      have : Iπ.IsPrime := (Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime
      have : IsDomain (A ⧸ Iπ) := Ideal.Quotient.isDomain Iπ
      let mk : A →+* A ⧸ Iπ := Ideal.Quotient.mk Iπ
      have hmk_d : mk d = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hπ_d)
      have hw_mk_ne : w.map mk ≠ 0 := fun hw_z ↦ by
        have hC_dvd : Polynomial.C π ∣ w := (Polynomial.C_dvd_iff_dvd_coeff π w).mpr fun m ↦ by
          have hm := congrArg (fun q : (A ⧸ Iπ)[X] ↦ q.coeff m) hw_z
          simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
        exact hπ_irr.not_isUnit (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hw_prim π hC_dvd)
      have hw_mk_c0 : (w.map mk).coeff 0 = 0 := by rw [Polynomial.coeff_map, hw0, map_zero]
      have hcomp_mk : (S.map mk).comp (w.map mk) = 0 := by
        have hmap := congrArg (Polynomial.map mk) hS_comp
        rwa [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, hmk_d, map_zero,
          zero_mul] at hmap
      have hS_mk_zero : S.map mk = 0 :=
        (Polynomial.comp_eq_zero_iff.mp hcomp_mk).resolve_right fun ⟨_, hconst⟩ ↦
          hw_mk_ne (by rwa [hw_mk_c0, map_zero] at hconst)
      have hgp_S₀ : g * π ∣ S₀.content := by
        rw [Polynomial.dvd_content_iff_C_dvd, Polynomial.C_dvd_iff_dvd_coeff]
        intro m
        have hm := congrArg (fun q : (A ⧸ Iπ)[X] ↦ q.coeff m) hS_mk_zero
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
        rw [hS_eq, Polynomial.coeff_C_mul]
        exact mul_dvd_mul_left g
          (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm))
      have hgp_g : g * π ∣ g := GCDMonoid.dvd_gcd (hd_eq ▸ mul_dvd_mul_left g hπ_d) hgp_S₀
      exact hπ_irr.not_isUnit (isUnit_of_dvd_one
        ((mul_dvd_mul_iff_left hg_ne).mp (by simpa only [mul_one] using hgp_g)))
    let u : Aˣ := hd_unit.unit
    refine ⟨Polynomial.C (↑u⁻¹ : A) * S, ?_⟩
    have hu : (↑u⁻¹ : A) * d = 1 := Units.inv_mul u
    rw [Polynomial.mul_comp, Polynomial.C_comp, hS_comp, ← mul_assoc, ← Polynomial.C_mul,
      hu, map_one, one_mul]

private lemma finSuccEquiv_symm_C_eq_rename {R : Type*} [CommSemiring R] (n : ℕ)
    (a : MvPolynomial (Fin n) R) :
    (finSuccEquiv R n).symm (Polynomial.C a) = rename Fin.succ a := by
  apply (finSuccEquiv R n).injective
  rw [AlgEquiv.apply_symm_apply]
  have hhom : (finSuccEquiv R n).toAlgHom.comp (rename Fin.succ) =
      IsScalarTower.toAlgHom R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)[X] :=
    MvPolynomial.algHom_ext fun j ↦ by simp [finSuccEquiv_X_succ, Polynomial.algebraMap_eq]
  simpa [Polynomial.algebraMap_eq] using (DFunLike.congr_fun hhom a).symm

private lemma aeval_finCases_finSuccEquiv_symm_eq_comp {k : Type*} [Field k] (n : ℕ)
    (w q : (MvPolynomial (Fin n) k)[X]) :
    aeval (Fin.cases ((finSuccEquiv k n).symm w) (fun j ↦ X j.succ))
        ((finSuccEquiv k n).symm q) =
      (finSuccEquiv k n).symm (q.comp w) := by
  let W_map : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k :=
    Fin.cases ((finSuccEquiv k n).symm w) (fun j ↦ X j.succ)
  apply (finSuccEquiv k n).injective
  rw [AlgEquiv.apply_symm_apply]
  let lhs : (MvPolynomial (Fin n) k)[X] →+* (MvPolynomial (Fin n) k)[X] :=
    (finSuccEquiv k n).toRingHom.comp
      ((aeval W_map).toRingHom.comp (finSuccEquiv k n).symm.toRingHom)
  let rhs : (MvPolynomial (Fin n) k)[X] →+* (MvPolynomial (Fin n) k)[X] :=
    Polynomial.eval₂RingHom Polynomial.C w
  have heq : lhs = rhs := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro c
        change finSuccEquiv k n (aeval W_map ((finSuccEquiv k n).symm (Polynomial.C (C c)))) =
          Polynomial.eval₂ Polynomial.C w (Polynomial.C (C c))
        rw [finSuccEquiv_symm_C_eq_rename, rename_C, aeval_C, Polynomial.eval₂_C,
          AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)[X],
          Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      · intro j; simp [lhs, rhs, finSuccEquiv_symm_C_eq_rename, W_map, finSuccEquiv_X_succ]
    · have hX0 : (finSuccEquiv k n).symm Polynomial.X = X 0 :=
        (finSuccEquiv k n).injective (by simp [finSuccEquiv_X_zero])
      simp [lhs, rhs, hX0, W_map]
  simpa [lhs, rhs, Polynomial.comp] using RingHom.congr_fun heq q

private lemma formanek_adjoin_fin_succ_zero_eq_top {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k} (hJ : IsUnit
      (PaperLib.MvPolynomial.jacobianMatrix P).det) :
    IntermediateField.adjoin k
      ({algebraMap (MvPolynomial (Fin (n + 1)) k)
          (FractionRing (MvPolynomial (Fin (n + 1)) k)) (X i) | i ≠ 0} ∪
        Set.range (algebraMap (MvPolynomial (Fin (n + 1)) k)
          (FractionRing (MvPolynomial (Fin (n + 1)) k)) ∘ P)) = ⊤ := by
  classical
  let R := MvPolynomial (Fin (n + 1)) k
  let K := FractionRing R
  let A := MvPolynomial (Fin n) k
  let κ := FractionRing A
  have : CharZero A := charZero_of_injective_algebraMap (R := k)
    ((MvPolynomial.algebraMap_eq k (Fin n)).symm ▸ C_injective (Fin n) k)
  have : CharZero κ := charZero_of_injective_algebraMap (IsFractionRing.injective A κ)
  set S_gen : Set K := {algebraMap R K (X i) | i ≠ 0} ∪ Set.range (algebraMap R K ∘ P)
  set F_adj : IntermediateField k K := IntermediateField.adjoin k S_gen
  let e₁ : K ≃+* FractionRing A[X] :=
    IsFractionRing.ringEquivOfRingEquiv (finSuccEquiv k n).toRingEquiv
  let Φ : K ≃+* RatFunc κ := e₁.trans (fractionRingPolyEquivRatFunc A)
  have hΦ_alg : ∀ r : R, Φ (algebraMap R K r) =
      algebraMap κ[X] (RatFunc κ) ((finSuccEquiv k n r).map (algebraMap A κ)) := fun r ↦ by
    change fractionRingPolyEquivRatFunc A (e₁ (algebraMap R K r)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, AlgEquiv.coe_toRingEquiv,
      fractionRingPolyEquivRatFunc_algebraMap]
  have hA_mem : ∀ a : A,
      algebraMap κ (RatFunc κ) (algebraMap A κ a) ∈ F_adj.toSubfield.map Φ.toRingHom := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap k K c, F_adj.algebraMap_mem c, ?_⟩
      change Φ (algebraMap k K c) = _
      rw [IsScalarTower.algebraMap_apply k R K, hΦ_alg, AlgEquiv.commutes,
        IsScalarTower.algebraMap_apply k A A[X], Polynomial.algebraMap_eq, Polynomial.map_C,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply κ κ[X] (RatFunc κ),
        MvPolynomial.algebraMap_eq]
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add]; exact Subfield.add_mem _ hp₁ hp₂
    | mul_X p₁ j hp₁ =>
      rw [map_mul, map_mul]
      refine Subfield.mul_mem _ hp₁ ⟨algebraMap R K (X j.succ),
        IntermediateField.subset_adjoin k S_gen (Or.inl ⟨j.succ, Fin.succ_ne_zero j, rfl⟩), ?_⟩
      change Φ (algebraMap R K (X j.succ)) = _
      rw [hΦ_alg, finSuccEquiv_X_succ, Polynomial.map_C, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply κ κ[X] (RatFunc κ)]
  let K₀ : IntermediateField κ (RatFunc κ) :=
    { F_adj.toSubfield.map Φ.toRingHom with
      algebraMap_mem' := fun x ↦ by
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
        rw [map_div₀]; exact Subfield.div_mem _ (hA_mem a) (hA_mem b) }
  let f : Fin (n + 1) → A[X] := fun i ↦ finSuccEquiv k n (P i)
  have hf_mem : ∀ i, algebraMap κ[X] (RatFunc κ) ((f i).map (algebraMap A κ)) ∈ K₀ := fun i ↦
    ⟨algebraMap R K (P i), IntermediateField.subset_adjoin k S_gen (Or.inr ⟨i, rfl⟩), hΦ_alg (P i)⟩
  have hex_pos : ∃ i₀ : Fin (n + 1), 0 < ((f i₀).map (algebraMap A κ)).natDegree := by
    by_contra hno; push Not at hno
    have hcol0 : ∀ i : Fin (n + 1), PaperLib.MvPolynomial.jacobianMatrix P i 0 = 0 := fun i ↦ by
      have hdeg0 : (f i).natDegree = 0 := by
        have h1 := hno i
        rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A κ),
          Nat.le_zero] at h1
      have hPi : P i = rename Fin.succ ((f i).coeff 0) :=
        ((finSuccEquiv k n).symm_apply_apply (P i)).symm.trans
          ((congrArg (finSuccEquiv k n).symm
            (Polynomial.eq_C_of_natDegree_eq_zero hdeg0)).trans
            (finSuccEquiv_symm_C_eq_rename n _))
      rw [jacobianMatrix_apply, hPi]
      refine pderiv_eq_zero_of_notMem_vars fun h0v ↦ ?_
      obtain ⟨j, hj⟩ := Finset.mem_image.mp (vars_rename Fin.succ ((f i).coeff 0) h0v)
      exact Fin.succ_ne_zero j hj.2
    exact not_isUnit_zero (Matrix.det_eq_zero_of_column_eq_zero 0 hcol0 ▸ hJ)
  obtain ⟨i₀, hi₀_deg⟩ := hex_pos
  obtain ⟨w₀, hw₀_deg, hw₀_mem, hw₀_iff⟩ :=
    Polynomial.PlaneFibration.exists_poly_generator_of_intermediateField_ratFunc
      K₀ hi₀_deg (hf_mem i₀)
  let w₀' : κ[X] := w₀ - Polynomial.C (w₀.coeff 0)
  have hw₀'_deg : w₀'.natDegree = w₀.natDegree := by
    have hne : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀_deg
    apply Polynomial.natDegree_eq_of_degree_eq
    change (w₀ - Polynomial.C (w₀.coeff 0)).degree = w₀.degree
    rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.degree_add_eq_left_of_degree_lt (lt_of_le_of_lt Polynomial.degree_C_le
      (by rw [Polynomial.degree_eq_natDegree hne]; exact WithBot.coe_lt_coe.mpr hw₀_deg))
  have hw₀'_ne : w₀' ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hw₀'_deg; omega
  have hw₀'_c0 : w₀'.coeff 0 = 0 := by simp [w₀']
  have hw₀'_mem : algebraMap κ[X] (RatFunc κ) w₀' ∈ K₀ := by
    rw [show w₀' = w₀ - Polynomial.C (w₀.coeff 0) from rfl, map_sub]
    exact K₀.sub_mem hw₀_mem (K₀.algebraMap_mem (w₀.coeff 0))
  let : NormalizedGCDMonoid A := Nonempty.some inferInstance
  let w₁ : A[X] := IsLocalization.integerNormalization A⁰ w₀'
  obtain ⟨bw, hbw_mem, hbw_eq⟩ := IsLocalization.integerNormalization_spec A⁰ w₀'
  have hbw_κ_ne : algebraMap A κ bw ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbw_mem
  have hw₁_map : w₁.map (algebraMap A κ) = Polynomial.C (algebraMap A κ bw) * w₀' := by
    simpa [Algebra.smul_def, Polynomial.algebraMap_eq] using hbw_eq
  have hw₁_ne : w₁ ≠ 0 := fun h ↦
    mul_ne_zero (Polynomial.C_ne_zero.mpr hbw_κ_ne) hw₀'_ne
      (by simpa [h] using hw₁_map.symm)
  have hw₁_c0 : w₁.coeff 0 = 0 := IsFractionRing.injective A κ <| by
    simpa [hw₀'_c0] using congrArg (fun q : κ[X] ↦ q.coeff 0) hw₁_map
  let w : A[X] := w₁.primPart
  have hw_prim : w.IsPrimitive := w₁.isPrimitive_primPart
  have hw_c0 : w.coeff 0 = 0 := by
    have hc := congrArg (fun q : A[X] ↦ q.coeff 0) w₁.eq_C_content_mul_primPart
    rw [hw₁_c0, Polynomial.coeff_C_mul] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (Polynomial.content_eq_zero_iff.not.mpr hw₁_ne)
  have hw_content_ne : algebraMap A κ w₁.content ≠ 0 := fun h ↦
    Polynomial.content_eq_zero_iff.not.mpr hw₁_ne
      (IsFractionRing.injective A κ (h.trans (map_zero _).symm))
  set u_w : κ := (algebraMap A κ w₁.content)⁻¹ * algebraMap A κ bw
  have hu_w_ne : u_w ≠ 0 := mul_ne_zero (inv_ne_zero hw_content_ne) hbw_κ_ne
  have hw_map_eq : w.map (algebraMap A κ) = Polynomial.C u_w * w₀' := by
    have hmul := congrArg (Polynomial.map (algebraMap A κ)) w₁.eq_C_content_mul_primPart
    rw [hw₁_map, Polynomial.map_mul, Polynomial.map_C] at hmul
    calc w.map (algebraMap A κ)
        = Polynomial.C (algebraMap A κ w₁.content)⁻¹ *
            (Polynomial.C (algebraMap A κ w₁.content) * w.map (algebraMap A κ)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hw_content_ne, map_one, one_mul]
      _ = Polynomial.C u_w * w₀' := by rw [← hmul, ← mul_assoc, ← Polynomial.C_mul]
  have hw_mem_K0 : algebraMap κ[X] (RatFunc κ) (w.map (algebraMap A κ)) ∈ K₀ := by
    rw [hw_map_eq, map_mul]; exact K₀.mul_mem (K₀.algebraMap_mem u_w) hw₀'_mem
  have hadj_eq : Algebra.adjoin κ ({w₀} : Set κ[X]) =
      Algebra.adjoin κ ({w.map (algebraMap A κ)} : Set κ[X]) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      have h1 : Polynomial.C u_w⁻¹ * w.map (algebraMap A κ) = w₀' := by
        rw [hw_map_eq, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hu_w_ne, map_one, one_mul]
      have hw₀'_in : w₀' ∈ Algebra.adjoin κ ({w.map (algebraMap A κ)} : Set κ[X]) :=
        h1 ▸ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ u_w⁻¹) (Algebra.subset_adjoin rfl)
      rw [show w₀ = w₀' + Polynomial.C (w₀.coeff 0) by simp [w₀']]
      exact Subalgebra.add_mem _ hw₀'_in (Subalgebra.algebraMap_mem _ _)
    · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, hw_map_eq]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ u_w)
        (Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ _))
  have hex_R : ∀ i : Fin (n + 1), ∃ R_i : A[X], R_i.comp w = f i := fun i ↦ by
    obtain ⟨Q_i, hQ_i⟩ := (mem_adjoin_singleton_iff_exists_comp _ _).mp
      (hadj_eq ▸ (hw₀_iff _).mp (hf_mem i))
    exact exists_poly_comp_of_mem_adjoin_ufd hw_prim hw_c0 hQ_i
  choose R_poly hR_poly using hex_R
  let W_map : Fin (n + 1) → R := Fin.cases ((finSuccEquiv k n).symm w) (fun j ↦ X j.succ)
  let R_map : Fin (n + 1) → R := fun i ↦ (finSuccEquiv k n).symm (R_poly i)
  have hP_comp : P = compPoly R_map W_map := _root_.funext fun i ↦ by
    rw [compPoly_apply, show R_map i = (finSuccEquiv k n).symm (R_poly i) from rfl,
      aeval_finCases_finSuccEquiv_symm_eq_comp, hR_poly i]
    exact ((finSuccEquiv k n).symm_apply_apply (P i)).symm
  have hW_unit : IsUnit (PaperLib.MvPolynomial.jacobianMatrix W_map).det :=
    isUnit_of_mul_isUnit_right ((hP_comp ▸ det_jacobianMatrix_compPoly R_map W_map) ▸ hJ)
  have hW_upper : (PaperLib.MvPolynomial.jacobianMatrix W_map).BlockTriangular id := fun i l hil ↦
    by
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero
      (fun h : i = 0 ↦ by subst h; exact Nat.not_lt_zero _ hil)
    rw [jacobianMatrix_apply]; exact pderiv_X_of_ne (ne_of_gt hil)
  have hW_det : (PaperLib.MvPolynomial.jacobianMatrix W_map).det = pderiv 0 (W_map 0) := by
    rw [Matrix.det_of_isUpperTriangular hW_upper, Fin.prod_univ_succ]
    rw [Finset.prod_eq_one fun j _ ↦ by simp [W_map, jacobianMatrix_apply], mul_one,
      jacobianMatrix_apply]
  obtain ⟨hpderiv_C, hc_unit⟩ := eq_C_of_isUnit (hW_det ▸ hW_unit)
  set c : k := eval 0 (pderiv 0 (W_map 0))
  have hc_ne : c ≠ 0 := hc_unit.ne_zero
  have hw_eq_linear : w = Polynomial.C (C c) * Polynomial.X := by
    have hcoeff_rel : ∀ (d : ℕ) (m : Fin n →₀ ℕ),
        (w.coeff (d + 1)).coeff m * ((d + 1 : ℕ) : k) = (C c : R).coeff (m.cons d) := fun d m ↦ by
      have hcons : m.cons d + Finsupp.single 0 1 = m.cons (d + 1) := by
        ext l; refine Fin.cases ?_ (fun j ↦ ?_) l <;> simp
      have hw_W0 : finSuccEquiv k n (W_map 0) = w := (finSuccEquiv k n).apply_symm_apply w
      calc (w.coeff (d + 1)).coeff m * ((d + 1 : ℕ) : k)
          = (W_map 0).coeff (m.cons (d + 1)) * ((m.cons d 0 + 1 : ℕ) : k) := by
            rw [← hw_W0, finSuccEquiv_coeff_coeff, Finsupp.cons_zero]
        _ = (pderiv 0 (W_map 0)).coeff (m.cons d) := by
            rw [coeff_pderiv, hcons, Nat.cast_add, Nat.cast_one]
        _ = (C c : R).coeff (m.cons d) := by rw [hpderiv_C]
    ext d m
    rcases d with _ | _ | d
    · simp [hw_c0]
    · have h0 := hcoeff_rel 0 m
      simp only [Nat.zero_add, Nat.cast_one, mul_one] at h0
      rw [h0, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
      by_cases hm : m = 0
      · subst hm
        have hzero_cons : (0 : Fin n →₀ ℕ).cons 0 = 0 := by
          ext l; refine Fin.cases ?_ (fun j ↦ ?_) l <;> simp
        rw [hzero_cons, coeff_C, coeff_C]; rfl
      · have hne_cons : m.cons 0 ≠ 0 := fun h ↦ hm <| by
          ext j; simpa using congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g j.succ) h
        simp [coeff_C, hne_cons, hm]
    · have hd := hcoeff_rel (d + 1) m
      have hne_cons : m.cons (d + 1) ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g 0) h; simp at h0
      simp only [coeff_C, hne_cons, ↓reduceIte] at hd
      have hzero := (mul_eq_zero.mp hd).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      simp [hzero]
  have hX_mem_K0 : algebraMap κ[X] (RatFunc κ) Polynomial.X ∈ K₀ := by
    have hw_map_lin : w.map (algebraMap A κ) =
        Polynomial.C (algebraMap k κ c) * Polynomial.X := by
      rw [hw_eq_linear, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        IsScalarTower.algebraMap_apply k A κ, MvPolynomial.algebraMap_eq]
    rw [hw_map_lin, map_mul] at hw_mem_K0
    have hc_κ_ne : algebraMap k κ c ≠ 0 :=
      fun h ↦ hc_ne ((algebraMap k κ).injective (h.trans (map_zero _).symm))
    have hc_rf_ne : algebraMap κ[X] (RatFunc κ) (Polynomial.C (algebraMap k κ c)) ≠ 0 := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply κ κ[X] (RatFunc κ)]
      exact fun h ↦ hc_κ_ne ((algebraMap κ (RatFunc κ)).injective (h.trans (map_zero _).symm))
    have hinv_mem : (algebraMap κ[X] (RatFunc κ) (Polynomial.C (algebraMap k κ c)))⁻¹ ∈ K₀ :=
      K₀.inv_mem (K₀.algebraMap_mem (algebraMap k κ c))
    simpa [inv_mul_cancel_left₀ hc_rf_ne] using K₀.mul_mem hinv_mem hw_mem_K0
  have hX0_mem : algebraMap R K (X 0) ∈ F_adj := by
    obtain ⟨z, hz_mem, hz_eq⟩ := hX_mem_K0
    have hΦ_X0 : Φ (algebraMap R K (X 0)) = algebraMap κ[X] (RatFunc κ) Polynomial.X := by
      rw [hΦ_alg, finSuccEquiv_X_zero, Polynomial.map_X]
    exact Φ.injective (hz_eq.trans hΦ_X0.symm) ▸ hz_mem
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R z
  have hX_all : ∀ i : Fin (n + 1), algebraMap R K (X i) ∈ F_adj := fun i ↦ by
    by_cases hi : i = 0
    · exact hi ▸ hX0_mem
    · exact IntermediateField.subset_adjoin k S_gen (Or.inl ⟨i, hi, rfl⟩)
  exact F_adj.div_mem (algebraMap_mem_intermediateField_of_X F_adj hX_all a)
    (algebraMap_mem_intermediateField_of_X F_adj hX_all b)

/-- **Formanek's Rational-Field Generation Theorem** (`[Formanek94, Theorem 2]`): over a field `k`
of characteristic zero, if a square polynomial map `P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k`
has unit formal Jacobian determinant, then `X 0, …, X (n - 1)` together with `P 0, …, P n`
generate the full rational function field `FractionRing (MvPolynomial (Fin (n + 1)) k)` over `k`. -/
theorem formanek_adjoin_fin_succ_eq_top {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k} (hJ : IsUnit
      (PaperLib.MvPolynomial.jacobianMatrix P).det) :
    IntermediateField.adjoin k
      ({algebraMap (MvPolynomial (Fin (n + 1)) k)
          (FractionRing (MvPolynomial (Fin (n + 1)) k)) (X i) | i ≠ Fin.last n} ∪
        Set.range (algebraMap (MvPolynomial (Fin (n + 1)) k)
          (FractionRing (MvPolynomial (Fin (n + 1)) k)) ∘ P)) = ⊤ := by
  let R := MvPolynomial (Fin (n + 1)) k
  let K := FractionRing R
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 (Fin.last n)
  let P' : Fin (n + 1) → R := conjPermPoly e P
  have hJ' : IsUnit (PaperLib.MvPolynomial.jacobianMatrix P').det := by
    rw [det_jacobianMatrix_conjPermPoly]
    exact (rename e.symm).toRingHom.isUnit_map hJ
  have h0 := formanek_adjoin_fin_succ_zero_eq_top hJ'
  let E : K ≃ₐ[k] K := IsFractionRing.algEquivOfAlgEquiv (renameEquiv k e)
  set S_src : Set K := {algebraMap R K (X i) | i ≠ 0} ∪ Set.range (algebraMap R K ∘ P')
  set S_dst : Set K := {algebraMap R K (X i) | i ≠ Fin.last n} ∪ Set.range (algebraMap R K ∘ P)
  have hle : IntermediateField.map E.toAlgHom (IntermediateField.adjoin k S_src) ≤
      IntermediateField.adjoin k S_dst := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, hmem, rfl⟩
    refine IntermediateField.subset_adjoin k S_dst ?_
    rcases hmem with ⟨i, hi0, rfl⟩ | ⟨i, rfl⟩
    · refine Or.inl ⟨e i, fun hlast ↦ hi0 (by simpa [e] using congrArg e hlast), ?_⟩
      change algebraMap R K (X (e i)) = E (algebraMap R K (X i))
      rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap, renameEquiv_apply, rename_X]
    · refine Or.inr ⟨e i, ?_⟩
      change algebraMap R K (P (e i)) = E (algebraMap R K (rename e.symm (P (e i))))
      rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap, renameEquiv_apply, rename_rename]
      simp; rfl
  rw [eq_top_iff]
  intro z _
  have hz_src : E.symm z ∈ IntermediateField.adjoin k S_src := by rw [h0]; trivial
  exact hle ⟨E.symm z, hz_src, E.apply_symm_apply z⟩

/-- Bivariate specialization of Formanek's theorem: over a characteristic-zero field `k`, if
`p, q : MvPolynomial (Fin 2) k` have unit formal Jacobian determinant, then `X 0, p, q` generate
`FractionRing (MvPolynomial (Fin 2) k)` over `k`. -/
theorem formanek_adjoin_fin_two_eq_top {k : Type*} [Field k] [CharZero k]
    {p q : MvPolynomial (Fin 2) k} (hJ : IsUnit (PaperLib.MvPolynomial.jacobianMatrix ![p,
      q]).det) :
    IntermediateField.adjoin k
      ({algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) (X 0),
        algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) p,
        algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) q} :
          Set (FractionRing (MvPolynomial (Fin 2) k))) = ⊤ := by
  let α := algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
  have h1 := formanek_adjoin_fin_succ_eq_top (n := 1) hJ
  have hset : ({α (X i) | i ≠ Fin.last 1} ∪ Set.range (α ∘ ![p, q])) = {α (X 0), α p, α q} := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi, rfl⟩ | rfl | rfl)
      · fin_cases i
        · exact Or.inl rfl
        · exact (hi rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨0, by decide, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rwa [hset] at h1

end Formanek

/-! ### 3. Birational polynomial maps and Keller's birational invertibility theorem -/

section Keller

/-- A square polynomial map `P : σ → MvPolynomial σ k` over a field `k` is birational if the images
of its coordinate polynomials generate the full fraction field `FractionRing (MvPolynomial σ k)`
over `k`. -/
def IsBirationalPolyMap {k σ : Type*} [Field k] (P : σ → MvPolynomial σ k) : Prop :=
  IntermediateField.adjoin k
    (Set.range (fun i ↦ algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (P i))) = ⊤

/-- Definitional expansion of `MvPolynomial.IsBirationalPolyMap`. -/
theorem isBirationalPolyMap_def {k σ : Type*} [Field k] (P : σ → MvPolynomial σ k) :
    IsBirationalPolyMap P ↔
      IntermediateField.adjoin k
        (Set.range (fun i ↦
          algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (P i))) = ⊤ :=
  Iff.rfl

/-- The coordinate identity polynomial map `X` is birational. -/
@[simp]
theorem isBirationalPolyMap_X {k σ : Type*} [Field k] :
    IsBirationalPolyMap (X : σ → MvPolynomial σ k) := by
  let B := MvPolynomial σ k; let K := FractionRing B
  rw [isBirationalPolyMap_def, eq_top_iff]; intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B z
  set F := IntermediateField.adjoin k (Set.range fun i : σ ↦ algebraMap B K (X i))
  have hX : ∀ i : σ, algebraMap B K (X i) ∈ F :=
    fun i ↦ IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  exact F.div_mem (algebraMap_mem_intermediateField_of_X F hX a)
    (algebraMap_mem_intermediateField_of_X F hX b)

/-- Every polynomially invertible square polynomial map over a field `k` is birational. -/
theorem HasPolyInverse.isBirationalPolyMap {k σ : Type*} [Field k] {P : σ → MvPolynomial σ k}
    (h : HasPolyInverse P) : IsBirationalPolyMap P := by
  let B := MvPolynomial σ k; let K := FractionRing B
  obtain ⟨Q, hQ⟩ := (hasPolyInverse_def P).mp h
  have hQP : compPoly Q P = X := ((isPolyInverse_def P Q).mp hQ).1
  rw [isBirationalPolyMap_def, eq_top_iff]; intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B z
  set F := IntermediateField.adjoin k (Set.range fun i : σ ↦ algebraMap B K (P i))
  have hP : ∀ i : σ, algebraMap B K (P i) ∈ F :=
    fun i ↦ IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  have hX : ∀ i : σ, algebraMap B K (X i) ∈ F := fun i ↦ by
    rw [show X i = aeval P (Q i) by simpa [compPoly_apply] using (congrFun hQP i).symm]
    exact algebraMap_aeval_mem_intermediateField F P hP (Q i)
  exact F.div_mem (algebraMap_mem_intermediateField_of_X F hX a)
    (algebraMap_mem_intermediateField_of_X F hX b)

/-- Fraction characterization of birationality: `P : σ → MvPolynomial σ k` is birational if and
only if each coordinate variable `X i` is a quotient `aeval P a / aeval P b` with
`aeval P b ≠ 0`. -/
theorem isBirationalPolyMap_iff_exists_mul_eq {k σ : Type*} [Field k]
    (P : σ → MvPolynomial σ k) :
    IsBirationalPolyMap P ↔
      ∀ i : σ, ∃ a b : MvPolynomial σ k, aeval P b ≠ 0 ∧ aeval P b * X i = aeval P a := by
  let B := MvPolynomial σ k; let K := FractionRing B
  set F := IntermediateField.adjoin k (Set.range fun i : σ ↦ algebraMap B K (P i))
  let S_sub : Subfield K :=
    { carrier := {x : K | ∃ a b : B, aeval P b ≠ 0 ∧
        x = algebraMap B K (aeval P a) / algebraMap B K (aeval P b)}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        have h1 : algebraMap B K (aeval P b₁) ≠ 0 :=
          fun h ↦ hb₁ (IsFractionRing.injective B K (h.trans (map_zero _).symm))
        have h2 : algebraMap B K (aeval P b₂) ≠ 0 :=
          fun h ↦ hb₂ (IsFractionRing.injective B K (h.trans (map_zero _).symm))
        simp only [map_add, map_mul]; field_simp [h1, h2]
      neg_mem' := by rintro x ⟨a, b, hb, rfl⟩; exact ⟨-a, b, hb, by rw [map_neg, map_neg, neg_div]⟩
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂,
          by simp only [map_mul, div_mul_div_comm]⟩
      inv_mem' := by
        rintro x ⟨a, b, _, rfl⟩
        by_cases ha : aeval P a = 0
        · exact ⟨0, 1, by simp, by rw [ha]; simp⟩
        · exact ⟨b, a, ha, inv_div _ _⟩ }
  let L : IntermediateField k K :=
    { S_sub with
      algebraMap_mem' := fun r ↦ ⟨algebraMap k B r, 1, by simp, by
        rw [IsScalarTower.algebraMap_apply k B K, (aeval P).commutes, map_one, map_one, div_one]⟩ }
  have hP_F : ∀ i : σ, algebraMap B K (P i) ∈ F :=
    fun i ↦ IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  have hFL : F = L := le_antisymm
    (by rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact ⟨X i, 1, by simp, by simp⟩)
    (fun _ ⟨a, b, _, hx⟩ ↦ hx ▸ F.div_mem (algebraMap_aeval_mem_intermediateField F P hP_F a)
        (algebraMap_aeval_mem_intermediateField F P hP_F b))
  rw [isBirationalPolyMap_def, show IntermediateField.adjoin k _ = F from rfl, hFL]
  constructor
  · intro htop i
    have hXi : algebraMap B K (X i) ∈ L := by rw [htop]; trivial
    obtain ⟨a, b, hb, hdiv⟩ := hXi
    have hbK : algebraMap B K (aeval P b) ≠ 0 :=
      fun h ↦ hb (IsFractionRing.injective B K (h.trans (map_zero _).symm))
    exact ⟨a, b, hb, IsFractionRing.injective B K
      (by rw [map_mul, hdiv, mul_div_cancel₀ _ hbK])⟩
  · intro hex
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective B z
    have hX_L : ∀ i : σ, algebraMap B K (X i) ∈ L := fun i ↦ by
      obtain ⟨a, b, hb, hmul⟩ := hex i
      have hbK : algebraMap B K (aeval P b) ≠ 0 :=
        fun h ↦ hb (IsFractionRing.injective B K (h.trans (map_zero _).symm))
      exact ⟨a, b, hb, by rw [eq_div_iff hbK, mul_comm, ← map_mul, hmul]⟩
    exact L.div_mem (algebraMap_mem_intermediateField_of_X L hX_L f)
      (algebraMap_mem_intermediateField_of_X L hX_L g)

private lemma pderiv_eval₂_subvars {k σ : Type*} [Field k] [DecidableEq σ] {S : Finset σ}
    (Q : Polynomial (MvPolynomial S k)) (u l : σ) :
    pderiv l (Polynomial.eval₂
        (aeval (fun s : S ↦ (X s.val : MvPolynomial σ k))).toRingHom (X u) Q) =
      (∑ s : S, (Q.sum fun m c ↦
          aeval (fun t : S ↦ (X t.val : MvPolynomial σ k)) (pderiv s c) * X u ^ m) *
          pderiv l (X s.val : MvPolynomial σ k)) +
        (if l = u then
          Polynomial.eval₂ (aeval (fun s : S ↦ (X s.val : MvPolynomial σ k))).toRingHom
            (X u) Q.derivative
        else 0) := by
  classical
  let g : S → MvPolynomial σ k := fun s ↦ X s.val
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.eval₂_add, map_add, ih₁, ih₂, Polynomial.derivative_add, Polynomial.eval₂_add]
    have hsum : ∀ s : S, ((P₁ + P₂).sum fun m c ↦ aeval g (pderiv s c) * X u ^ m) =
        (P₁.sum fun m c ↦ aeval g (pderiv s c) * X u ^ m) +
        (P₂.sum fun m c ↦ aeval g (pderiv s c) * X u ^ m) := fun s ↦
      Polynomial.sum_add_index P₁ P₂ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])
    simp only [g, hsum, add_mul, Finset.sum_add_distrib]
    split_ifs <;> ring
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
    have hsum : ∀ s : S, ((Polynomial.monomial m c).sum fun n d ↦ aeval g (pderiv s d) * X u ^ n) =
        aeval g (pderiv s c) * X u ^ m := fun s ↦ by
      by_cases hc : c = 0 <;> simp [Polynomial.sum_def, Polynomial.support_monomial, hc]
    simp only [g] at hsum ⊢
    simp only [hsum]
    change pderiv l (aeval g c * X u ^ m) = _
    rw [pderiv_mul, pderiv_aeval, Derivation.leibniz_pow, pderiv_X, Finset.sum_mul]
    by_cases hlu : l = u
    · subst hlu
      simp only [↓reduceIte, Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul, mul_one,
        map_mul, map_natCast, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
    · simp only [hlu, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hlu), smul_zero, mul_zero,
        add_zero, g]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_mem_prime_pderiv_ne_zero_of_not_algebraicIndependent {k σ : Type*}
    [Field k] [CharZero k] [DecidableEq σ] {q : Ideal (MvPolynomial σ k)}
    {S : Finset σ} (hS_ind : AlgebraicIndependent k (fun s : S ↦ Ideal.Quotient.mk q (X s.val)))
    {u : σ} (hu : u ∉ S)
    (h_dep : ¬ AlgebraicIndependent k (fun j : ↥(insert u S) ↦ Ideal.Quotient.mk q (X j.val))) :
    ∃ H ∈ q, Ideal.Quotient.mk q (pderiv u H) ≠ 0 ∧ ∀ v, v ∉ insert u S → pderiv v H = 0 := by
  classical
  let B := MvPolynomial σ k
  let g_S : S → B := fun s ↦ X s.val
  let liftQ : Polynomial (MvPolynomial S k) → B :=
    fun Q ↦ Polynomial.eval₂ (aeval g_S).toRingHom (X u) Q
  have hmk_liftQ : ∀ Q : Polynomial (MvPolynomial S k),
      Ideal.Quotient.mk q (liftQ Q) =
        Polynomial.eval₂ (aeval (fun s : S ↦ Ideal.Quotient.mk q (X s.val))).toRingHom
          (Ideal.Quotient.mk q (X u)) Q := fun Q ↦ by
    rw [Polynomial.hom_eval₂]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r
      change Ideal.Quotient.mk q (aeval g_S (C r)) = aeval _ (C r)
      rw [aeval_C, aeval_C]
      exact (IsScalarTower.algebraMap_apply k B (B ⧸ q) r).symm
    · intro s; simp [g_S]
  rw [algebraicIndependent_iff] at h_dep
  push Not at h_dep
  obtain ⟨P₀, hP₀_ev, hP₀_ne⟩ := h_dep
  let e_opt : Option S ≃ ↥(insert u S) :=
    { toFun := Option.elim' ⟨u, Finset.mem_insert_self u S⟩
        (fun s ↦ ⟨s.val, Finset.mem_insert_of_mem s.property⟩)
      invFun := fun x ↦ if hx : x.val = u then none else
        some ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some s =>
          have hne : s.val ≠ u := fun h ↦ hu (h ▸ s.property)
          simp [hne]
      right_inv := fun x ↦ by
        by_cases hx : x.val = u <;> (apply Subtype.ext; simp [hx]) }
  let eqv_poly : MvPolynomial ↥(insert u S) k ≃ₐ[k] Polynomial (MvPolynomial S k) :=
    (renameEquiv k e_opt.symm).trans (optionEquivLeft k S)
  let Q₀ : Polynomial (MvPolynomial S k) := eqv_poly P₀
  have hQ₀_ne : Q₀ ≠ 0 := fun h ↦ hP₀_ne (eqv_poly.injective (h.trans (map_zero _).symm))
  have hQ₀_mem : liftQ Q₀ ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_liftQ]
    have hhom : (Polynomial.eval₂RingHom
        (aeval (fun s : S ↦ Ideal.Quotient.mk q (X s.val))).toRingHom
        (Ideal.Quotient.mk q (X u))).comp eqv_poly.toRingHom =
        (aeval (fun j : ↥(insert u S) ↦ Ideal.Quotient.mk q (X j.val))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change Polynomial.eval₂ _ _ (eqv_poly (C r)) = aeval _ (C r)
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply k (MvPolynomial S k) (MvPolynomial S k)[X],
          Polynomial.algebraMap_eq, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes, AlgHom.commutes]
      · intro j
        change Polynomial.eval₂ _ _ (optionEquivLeft k S (rename e_opt.symm (X j))) = _
        rw [rename_X]
        by_cases hj : j.val = u
        · have hj_eq : e_opt.symm j = none := by simp [e_opt, hj]
          rw [hj_eq, optionEquivLeft_X_none, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, aeval_X, hj]
        · have hs_mem : j.val ∈ S := (Finset.mem_insert.mp j.property).resolve_left hj
          have hj_eq : e_opt.symm j = some ⟨j.val, hs_mem⟩ := by simp [e_opt, hj]
          rw [hj_eq, optionEquivLeft_X_some, Polynomial.eval₂_C]
          simp
    simpa [Q₀] using (RingHom.congr_fun hhom P₀).trans hP₀_ev
  let Pred : ℕ → Prop := fun m ↦ ∃ Q : Polynomial (MvPolynomial S k),
    Q ≠ 0 ∧ Q.natDegree = m ∧ liftQ Q ∈ q
  have hPred_ne : ∃ m, Pred m := ⟨Q₀.natDegree, Q₀, hQ₀_ne, rfl, hQ₀_mem⟩
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_mem⟩ := Nat.find_spec hPred_ne
  have hdeg_pos : 0 < Q.natDegree := by
    by_contra h0
    have hQC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    have hmk0 : Ideal.Quotient.mk q (liftQ Q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hQ_mem
    rw [hmk_liftQ, hQC, Polynomial.eval₂_C] at hmk0
    exact hQ_ne (by rw [hQC, hS_ind.eq_zero_of_aeval_eq_zero _ hmk0, map_zero])
  have : CharZero (MvPolynomial S k) := charZero_of_injective_algebraMap (R := k)
    ((MvPolynomial.algebraMap_eq k (↥S)).symm ▸ C_injective (↥S) k)
  have hd_ne : Q.derivative ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun r ↦ r.coeff (Q.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg_pos,
      show ((Q.natDegree - 1 : ℕ) : MvPolynomial S k) + 1 = Q.natDegree by
        exact_mod_cast Nat.sub_add_cancel hdeg_pos, ← Polynomial.leadingCoeff] at hc
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
      (Nat.cast_ne_zero.mpr hdeg_pos.ne') hc
  have hd_notMem : liftQ Q.derivative ∉ q := fun hd_mem ↦
    Nat.find_min hPred_ne (hQ_deg ▸ Polynomial.natDegree_derivative_lt hdeg_pos.ne')
      ⟨Q.derivative, hd_ne, rfl, hd_mem⟩
  refine ⟨liftQ Q, hQ_mem, ?_, fun v hv ↦ ?_⟩
  · have hp_u : pderiv u (liftQ Q) = liftQ Q.derivative := by
      change pderiv u (Polynomial.eval₂ (aeval g_S).toRingHom (X u) Q) = _
      rw [pderiv_eval₂_subvars]
      have hsum0 : (∑ s : S, (Q.sum fun m c ↦
          aeval (fun t : S ↦ (X t.val : B)) (pderiv s c) * X u ^ m) *
          pderiv u (X s.val : B)) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          have hsu : s.val ≠ u := fun h ↦ hu (h ▸ s.property)
          rw [pderiv_X_of_ne hsu, mul_zero]
      rw [hsum0, zero_add, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    rw [hp_u]
    exact fun h0 ↦ hd_notMem (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  · change pderiv v (Polynomial.eval₂ (aeval g_S).toRingHom (X u) Q) = 0
    rw [pderiv_eval₂_subvars]
    have hvu : v ≠ u := fun h ↦ hv (h ▸ Finset.mem_insert_self u S)
    have hsum0 : (∑ s : S, (Q.sum fun m c ↦
        aeval (fun t : S ↦ (X t.val : B)) (pderiv s c) * X u ^ m) *
        pderiv v (X s.val : B)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        have hsv : s.val ≠ v := fun h ↦ hv (Finset.mem_insert_of_mem (h ▸ s.property))
        rw [pderiv_X_of_ne hsv, mul_zero]
    rw [hsum0, zero_add, ite_eq_right_iff.mpr fun h ↦ (hvu h).elim]

/-- **Keller's Birational Invertibility Theorem** (`[Keller39, Satz 3]`): over a field `k` of
characteristic zero and finite index set `σ`, every birational polynomial map
`P : σ → MvPolynomial σ k` with unit formal Jacobian determinant admits a two-sided polynomial
inverse. -/
theorem hasPolyInverse_of_isBirationalPolyMap {k σ : Type*} [Field k] [CharZero k]
    [Fintype σ] [DecidableEq σ] {P : σ → MvPolynomial σ k}
    (hbir : IsBirationalPolyMap P) (hJ : IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det) :
    HasPolyInverse P := by
  classical
  let B := MvPolynomial σ k
  have hmap_at0 : (eval (0 : σ → k)).mapMatrix (PaperLib.MvPolynomial.jacobianMatrix P)
    = TauCeti.jacobiMatrixAt P 0 := by
    ext a b; simp [jacobianMatrix_apply]
  have hdet_at0 : IsUnit (TauCeti.jacobiMatrixAt P 0).det := by
    rw [← hmap_at0, ← RingHom.map_det]
    exact (eval (0 : σ → k)).isUnit_map hJ
  have hsurj_at0 : (TauCeti.jacobiMatrixAt P 0).mulVec.Surjective := fun y ↦
    ⟨(TauCeti.jacobiMatrixAt P 0)⁻¹.mulVec y, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_at0, Matrix.one_mulVec]⟩
  have hP_ind : AlgebraicIndependent k P :=
    TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hsurj_at0
  have hinj : Function.Injective (aeval P : B →ₐ[k] B) := hP_ind
  have hex_inv : ∀ i : σ, ∃ qi : B, aeval P qi = X i := by
    intro i
    obtain ⟨a₀, b₀, hb₀_ev, hmul₀⟩ := (isBirationalPolyMap_iff_exists_mul_eq P).mp hbir i
    have hb₀_ne : b₀ ≠ 0 := fun h ↦ hb₀_ev (by rw [h, map_zero])
    let : NormalizedGCDMonoid B := Nonempty.some inferInstance
    set g : B := GCDMonoid.gcd a₀ b₀
    have hg_ne : g ≠ 0 := fun h ↦ hb₀_ne (zero_dvd_iff.mp (h ▸ GCDMonoid.gcd_dvd_right a₀ b₀))
    obtain ⟨a, ha_eq⟩ := GCDMonoid.gcd_dvd_left a₀ b₀
    obtain ⟨b, hb_eq⟩ := GCDMonoid.gcd_dvd_right a₀ b₀
    have hb_ne : b ≠ 0 := fun h ↦ hb₀_ne (by rw [hb_eq, h, mul_zero])
    have hg_ev_ne : aeval P g ≠ 0 := fun h ↦ hg_ne (hinj (h.trans (map_zero _).symm))
    have hmul : aeval P b * X i = aeval P a := mul_left_cancel₀ hg_ev_ne <| by
      calc aeval P g * (aeval P b * X i)
          = aeval P b₀ * X i := by rw [← mul_assoc, ← map_mul, ← hb_eq]
        _ = aeval P g * aeval P a := by rw [hmul₀, ha_eq, map_mul]
    have hb_unit : IsUnit b := by
      by_contra hnb
      obtain ⟨π, hπ_irr, hπ_b⟩ := WfDvdMonoid.exists_irreducible_factor hnb hb_ne
      have hπ_not_a : ¬ π ∣ a := fun hπ_a ↦ by
        have hπ_one : π ∣ 1 := (mul_dvd_mul_iff_left hg_ne).mp (by
          simpa only [mul_one] using
            GCDMonoid.dvd_gcd (ha_eq ▸ mul_dvd_mul_left g hπ_a) (hb_eq ▸ mul_dvd_mul_left g hπ_b))
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one hπ_one)
      have hπ_ev_ne : aeval P π ≠ 0 := fun h ↦ hπ_irr.ne_zero (hinj (h.trans (map_zero _).symm))
      have hπ_ev_nunit : ¬ IsUnit (aeval P π) := fun hu ↦ by
        obtain ⟨hC, hr⟩ := eq_C_of_isUnit hu
        have hπ_C : π = C (eval 0 (aeval P π)) := hinj (by
          rw [aeval_C, MvPolynomial.algebraMap_eq]; exact hC)
        exact hπ_irr.not_isUnit (hπ_C ▸ hr.map C)
      obtain ⟨p₀, hp₀_irr, hp₀_π⟩ := WfDvdMonoid.exists_irreducible_factor hπ_ev_nunit hπ_ev_ne
      have hp₀_prime : Prime p₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp₀_irr
      let I₀ : Ideal B := Ideal.span ({p₀} : Set B)
      have : I₀.IsPrime := (Ideal.span_singleton_prime hp₀_prime.ne_zero).mpr hp₀_prime
      have : IsDomain (B ⧸ I₀) := Ideal.Quotient.isDomain I₀
      let ψ : B →ₐ[k] B ⧸ I₀ := (Ideal.Quotient.mkₐ k I₀).comp (aeval P)
      let q : Ideal B := RingHom.ker ψ.toRingHom
      have : q.IsPrime := RingHom.ker_isPrime ψ.toRingHom
      have hmem_q : ∀ f : B, f ∈ q ↔ p₀ ∣ aeval P f := fun f ↦ by
        change Ideal.Quotient.mk I₀ (aeval P f) = 0 ↔ p₀ ∣ aeval P f
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      let q₁ : Ideal B := Ideal.span ({π} : Set B)
      have : q₁.IsPrime := (Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime
      have hbot_lt_q₁ : (⊥ : Ideal B) < q₁ :=
        lt_of_le_of_ne bot_le fun h ↦
          hπ_irr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self π))
      have hq₁_lt_q : q₁ < q := by
        refine lt_of_le_of_ne (q.span_singleton_le_iff_mem.mpr ((hmem_q π).mpr hp₀_π)) fun heq ↦ ?_
        have ha_q : a ∈ q := (hmem_q a).mpr <| by
          rw [← hmul]; exact dvd_mul_of_dvd_left (hp₀_π.trans (map_dvd (aeval P) hπ_b)) (X i)
        rw [← heq] at ha_q
        exact hπ_not_a (Ideal.mem_span_singleton.mp ha_q)
      have hht1 : 1 ≤ q₁.height := by
        simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_q₁
      have hht2 : (2 : ℕ∞) ≤ q.height := by
        calc (2 : ℕ∞) = 1 + 1 := rfl
          _ ≤ q₁.height + 1 := by gcongr
          _ ≤ q.height := Ideal.height_add_one_le_of_lt_of_isPrime hq₁_lt_q
      have : IsDomain (B ⧸ q) := Ideal.Quotient.isDomain q
      have hdim_eq := Ideal.height_add_ringKrullDim_quotient_of_finiteType k q
      have hdim_B : ringKrullDim B = (Fintype.card σ : WithBot ℕ∞) := by
        rw [TauCeti.ringKrullDim_eq_toNat_trdeg k B, MvPolynomial.trdeg_of_isDomain]
        simp
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg k (B ⧸ q), hdim_B] at hdim_eq
      set d_q : ℕ := (Algebra.trdeg k (B ⧸ q)).toNat
      have hle_wb : ((2 + d_q : ℕ) : WithBot ℕ∞) ≤ (Fintype.card σ : WithBot ℕ∞) := by
        calc ((2 + d_q : ℕ) : WithBot ℕ∞)
            = ((2 : ℕ∞) : WithBot ℕ∞) + (d_q : WithBot ℕ∞) := by push_cast; rfl
          _ ≤ (q.height : WithBot ℕ∞) + (d_q : WithBot ℕ∞) :=
              add_le_add (WithBot.coe_le_coe.mpr hht2) le_rfl
          _ = (Fintype.card σ : WithBot ℕ∞) := hdim_eq
      have hcard_ge : 2 + d_q ≤ Fintype.card σ := by exact_mod_cast hle_wb
      let indSets : Finset (Finset σ) :=
        Finset.univ.filter fun S ↦ AlgebraicIndependent k (fun s : S ↦ Ideal.Quotient.mk q
            (X s.val))
      have hind_nonempty : indSets.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
      obtain ⟨S, hS_mem, hS_max⟩ := indSets.exists_max_image Finset.card hind_nonempty
      have hS_ind : AlgebraicIndependent k (fun s : S ↦ Ideal.Quotient.mk q (X s.val)) :=
        (Finset.mem_filter.mp hS_mem).2
      have hS_card_le : S.card ≤ d_q := by
        simpa [d_q] using Cardinal.toNat_le_toNat hS_ind.lift_cardinalMk_le_trdeg
          (Cardinal.lift_lt_aleph0.mpr (trdeg_lt_aleph0_of_finiteType (R := k) (S := B ⧸ q)))
      have hsdiff_card : 1 < (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega
      obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁₂⟩ := Finset.one_lt_card.mp hsdiff_card
      have hu₁ : u₁ ∉ S := (Finset.mem_sdiff.mp hu₁_mem).2
      have hu₂ : u₂ ∉ S := (Finset.mem_sdiff.mp hu₂_mem).2
      have hdep_of_notMem : ∀ u ∉ S,
          ¬ AlgebraicIndependent k (fun j : ↥(insert u S) ↦ Ideal.Quotient.mk q (X j.val)) :=
        fun u hu h_ind ↦ by
          have hle := hS_max (insert u S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_ind⟩)
          rw [Finset.card_insert_of_notMem hu] at hle; omega
      obtain ⟨H₁, hH₁_q, hH₁_u₁, hH₁_van⟩ :=
        exists_mem_prime_pderiv_ne_zero_of_not_algebraicIndependent hS_ind hu₁
          (hdep_of_notMem u₁ hu₁)
      obtain ⟨H₂, hH₂_q, hH₂_u₂, _⟩ :=
        exists_mem_prime_pderiv_ne_zero_of_not_algebraicIndependent hS_ind hu₂
          (hdep_of_notMem u₂ hu₂)
      have hH₁_u₂ : pderiv u₂ H₁ = 0 :=
        hH₁_van u₂ (Finset.mem_insert.not.mpr (not_or.mpr ⟨hu₁₂.symm, hu₂⟩))
      let F_quot := FractionRing (B ⧸ I₀)
      let π_q : B →+* F_quot := (algebraMap (B ⧸ I₀) F_quot).comp (Ideal.Quotient.mk I₀)
      let M_F : Matrix σ σ F_quot := π_q.mapMatrix (PaperLib.MvPolynomial.jacobianMatrix P)
      have hM_F_det : IsUnit M_F.det := by
        rw [← RingHom.map_det]; exact π_q.isUnit_map hJ
      let w_p₀ : σ → F_quot := fun j ↦ π_q (pderiv j p₀)
      let z_vec : σ → F_quot := w_p₀ ᵥ* M_F⁻¹
      have hgrad_collinear : ∀ H ∈ q, ∃ c_H : F_quot,
          (fun l : σ ↦ algebraMap (B ⧸ I₀) F_quot (ψ (pderiv l H))) = c_H • z_vec := by
        intro H hH
        obtain ⟨G, hG⟩ := (hmem_q H).mp hH
        have hp₀_πq : π_q p₀ = 0 := by
          change algebraMap (B ⧸ I₀) F_quot (Ideal.Quotient.mk I₀ p₀) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p₀), map_zero]
        have hvec : (fun l : σ ↦ algebraMap (B ⧸ I₀) F_quot (ψ (pderiv l H))) ᵥ* M_F =
            π_q G • w_p₀ := by
          ext j
          have hdiff := congrArg (fun f : B ↦ π_q (pderiv j f)) hG
          rw [pderiv_aeval, pderiv_mul, map_sum, map_add, map_mul, map_mul,
            hp₀_πq, zero_mul, add_zero] at hdiff
          simp only [Matrix.vecMul, dotProduct, M_F, RingHom.mapMatrix_apply, Matrix.map_apply,
            jacobianMatrix_apply, Pi.smul_apply, smul_eq_mul, w_p₀]
          rw [mul_comm (π_q G)]
          simpa only [π_q, ψ, RingHom.comp_apply, AlgHom.coe_comp, Ideal.Quotient.mkₐ_eq_mk,
            Function.comp_apply, map_mul] using hdiff
        refine ⟨π_q G, ?_⟩
        calc (fun l : σ ↦ algebraMap (B ⧸ I₀) F_quot (ψ (pderiv l H)))
            = ((fun l : σ ↦ algebraMap (B ⧸ I₀) F_quot (ψ (pderiv l H))) ᵥ* M_F) ᵥ* M_F⁻¹ := by
              rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM_F_det, Matrix.vecMul_one]
          _ = π_q G • z_vec := by rw [hvec, Matrix.smul_vecMul]
      have hmk_q_iff : ∀ f : B, Ideal.Quotient.mk q f ≠ 0 ↔
          algebraMap (B ⧸ I₀) F_quot (ψ f) ≠ 0 := fun f ↦ by
        rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem,
          (IsFractionRing.injective (B ⧸ I₀) F_quot).ne_iff' (map_zero _)]
        rfl
      obtain ⟨c₁, hc₁⟩ := hgrad_collinear H₁ hH₁_q
      obtain ⟨c₂, hc₂⟩ := hgrad_collinear H₂ hH₂_q
      have hv₁_u₁ : c₁ * z_vec u₁ ≠ 0 := by
        have h := (hmk_q_iff _).mp hH₁_u₁
        rwa [congrFun hc₁ u₁, Pi.smul_apply, smul_eq_mul] at h
      have hv₁_u₂ : c₁ * z_vec u₂ = 0 := by
        simpa [Pi.smul_apply, smul_eq_mul, hH₁_u₂] using (congrFun hc₁ u₂).symm
      have hz_u₂ : z_vec u₂ = 0 :=
        (mul_eq_zero.mp hv₁_u₂).resolve_left (left_ne_zero_of_mul hv₁_u₁)
      have hv₂_u₂ : c₂ * z_vec u₂ ≠ 0 := by
        have h := (hmk_q_iff _).mp hH₂_u₂
        rwa [congrFun hc₂ u₂, Pi.smul_apply, smul_eq_mul] at h
      exact hv₂_u₂ (by rw [hz_u₂, mul_zero])
    obtain ⟨hbC, hr_unit⟩ := eq_C_of_isUnit hb_unit
    set r : k := eval 0 b
    refine ⟨C r⁻¹ * a, ?_⟩
    rw [map_mul, aeval_C, ← hmul, hbC, aeval_C, MvPolynomial.algebraMap_eq,
      ← mul_assoc, ← C_mul, inv_mul_cancel₀ hr_unit.ne_zero, map_one, one_mul]
  choose Q hQ using hex_inv
  exact (hasPolyInverse_iff_exists_compPoly_eq_X P).mpr
    ⟨Q, _root_.funext fun i ↦ by simpa [compPoly_apply] using hQ i⟩

/-- Over a characteristic-zero field `k` and finite index set `σ`, a square polynomial map `P` has a
polynomial inverse if and only if it is birational and has unit formal Jacobian determinant. -/
theorem hasPolyInverse_iff_isBirationalPolyMap_and_isUnit_det {k σ : Type*} [Field k] [CharZero k]
    [Fintype σ] [DecidableEq σ] (P : σ → MvPolynomial σ k) :
    HasPolyInverse P ↔ IsBirationalPolyMap P ∧ IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det
      :=
  ⟨fun h ↦ ⟨h.isBirationalPolyMap, h.isUnit_det_jacobianMatrix⟩,
    fun ⟨hbir, hJ⟩ ↦ hasPolyInverse_of_isBirationalPolyMap hbir hJ⟩

end Keller

/-! ### 4. Canonical Jacobian Conjecture (`Prop`), unconditional cases, and sharpness -/

section ConjectureAndSpecialCases

/-- **The Jacobian Conjecture** on index set `σ` over a commutative ring `R` (stated as a canonical
standard Lean axioms `Prop`): every square polynomial map `P : σ → MvPolynomial σ R` whose formal
Jacobian
determinant `(jacobianMatrix P).det` is a unit admits a two-sided polynomial inverse
`HasPolyInverse P`. -/
def JacobianConjectureFor (R σ : Type*) [CommRing R] [Fintype σ] [DecidableEq σ] : Prop :=
  ∀ P : σ → MvPolynomial σ R, IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det → HasPolyInverse P

/-- Definitional expansion of `MvPolynomial.JacobianConjectureFor`. -/
theorem jacobianConjectureFor_def (R σ : Type*) [CommRing R] [Fintype σ] [DecidableEq σ] :
    JacobianConjectureFor R σ ↔
      ∀ P : σ → MvPolynomial σ R, IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det
        → HasPolyInverse P :=
  Iff.rfl

/-- **The Plane Jacobian Conjecture** over a commutative ring `R`:
`JacobianConjectureFor R (Fin 2)`. -/
def PlaneJacobianConjectureFor (R : Type*) [CommRing R] : Prop :=
  JacobianConjectureFor R (Fin 2)

/-- Definitional expansion of `MvPolynomial.PlaneJacobianConjectureFor`. -/
theorem planeJacobianConjectureFor_def (R : Type*) [CommRing R] :
    PlaneJacobianConjectureFor R ↔ JacobianConjectureFor R (Fin 2) :=
  Iff.rfl

/-- **The Global Jacobian Conjecture** over a commutative ring `R`:
`JacobianConjectureFor R (Fin n)` for all dimensions `n : ℕ`. -/
def JacobianConjecture (R : Type*) [CommRing R] : Prop :=
  ∀ n : ℕ, JacobianConjectureFor R (Fin n)

/-- Definitional expansion of `MvPolynomial.JacobianConjecture`. -/
theorem jacobianConjecture_def (R : Type*) [CommRing R] :
    JacobianConjecture R ↔ ∀ n : ℕ, JacobianConjectureFor R (Fin n) :=
  Iff.rfl

/-- `JacobianConjecture R` implies `PlaneJacobianConjectureFor R` (`n = 2`). -/
theorem JacobianConjecture.planeJacobianConjectureFor {R : Type*} [CommRing R]
    (h : JacobianConjecture R) : PlaneJacobianConjectureFor R :=
  h 2

private lemma jacobianConjectureFor_of_equiv {R α β : Type*} [CommRing R] [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (f : α ≃ β) (hα : JacobianConjectureFor R α) :
    JacobianConjectureFor R β := by
  rw [jacobianConjectureFor_def] at hα ⊢
  intro P hJ
  let P_α : α → MvPolynomial α R := fun i ↦ rename f.symm (P (f i))
  have hJ_mat : PaperLib.MvPolynomial.jacobianMatrix P_α =
      (rename f.symm).toRingHom.mapMatrix ((PaperLib.MvPolynomial.jacobianMatrix P).submatrix f f)
        := by
    apply Matrix.ext; intro i j
    simp only [jacobianMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.submatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P_α]
    simpa using pderiv_rename (R := R) f.symm.injective (f j) (P (f i))
  have hJ_α : IsUnit (PaperLib.MvPolynomial.jacobianMatrix P_α).det := by
    rw [hJ_mat, ← RingHom.map_det, Matrix.det_submatrix_equiv_self]
    exact (rename f.symm).toRingHom.isUnit_map hJ
  obtain ⟨Q_α, hQ_α⟩ := (hasPolyInverse_def P_α).mp (hα P_α hJ_α)
  obtain ⟨hQP, hPQ⟩ := (isPolyInverse_def P_α Q_α).mp hQ_α
  let Q : β → MvPolynomial β R := fun j ↦ rename f (Q_α (f.symm j))
  refine (hasPolyInverse_def P).mpr ⟨Q, (isPolyInverse_def P Q).mpr ⟨?_, ?_⟩⟩
  · refine _root_.funext fun j ↦ ?_
    have hcomp : (rename f).comp (aeval P_α) = aeval (P ∘ f) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [P_α, rename_rename]
    calc compPoly Q P j
        = aeval (P ∘ f) (Q_α (f.symm j)) := by rw [compPoly_apply]; exact aeval_rename f P _
      _ = rename f (aeval P_α (Q_α (f.symm j))) :=
          (DFunLike.congr_fun hcomp (Q_α (f.symm j))).symm
      _ = rename f (X (f.symm j)) := congrArg (rename f) (congrFun hQP (f.symm j))
      _ = X j := by simp
  · refine _root_.funext fun j ↦ ?_
    have hcomp : (rename f).comp (aeval Q_α) = aeval (Q ∘ f) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [Q]
    calc compPoly P Q j
        = aeval Q (rename f (P_α (f.symm j))) := by simp [compPoly_apply, P_α, rename_rename]
      _ = aeval (Q ∘ f) (P_α (f.symm j)) := aeval_rename f Q _
      _ = rename f (aeval Q_α (P_α (f.symm j))) :=
          (DFunLike.congr_fun hcomp (P_α (f.symm j))).symm
      _ = rename f (X (f.symm j)) := congrArg (rename f) (congrFun hPQ (f.symm j))
      _ = X j := by simp

/-- Invariance of `JacobianConjectureFor R σ` under bijection `e : σ ≃ τ` of finite index sets. -/
theorem jacobianConjectureFor_congr {R σ τ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] (e : σ ≃ τ) :
    JacobianConjectureFor R σ ↔ JacobianConjectureFor R τ :=
  ⟨jacobianConjectureFor_of_equiv e, jacobianConjectureFor_of_equiv e.symm⟩

/-- `JacobianConjecture R` holds if and only if `JacobianConjectureFor R σ` holds for every finite
decidable index type `σ`. -/
theorem jacobianConjecture_iff_forall_fintype (R : Type*) [CommRing R] :
    JacobianConjecture R ↔
      ∀ (σ : Type) [Fintype σ] [DecidableEq σ], JacobianConjectureFor R σ :=
  ⟨fun h σ _ _ ↦ (jacobianConjectureFor_congr (Fintype.equivFin σ)).mpr (h (Fintype.card σ)),
    fun h n ↦ h (Fin n)⟩

/-- Over a field `k`, `JacobianConjectureFor k σ` is equivalent to invertibility of all square
polynomial maps with Jacobian determinant equal to `1`. -/
theorem jacobianConjectureFor_iff_det_eq_one {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ] :
    JacobianConjectureFor k σ ↔
      ∀ P : σ → MvPolynomial σ k, (PaperLib.MvPolynomial.jacobianMatrix P).det = 1
        → HasPolyInverse P := by
  rw [jacobianConjectureFor_def]
  refine ⟨fun h P h1 ↦ h P (h1 ▸ isUnit_one), fun h P hJ ↦ ?_⟩
  by_cases hσ : Nonempty σ
  · obtain ⟨i₀⟩ := hσ
    obtain ⟨hC, hc_unit⟩ := eq_C_of_isUnit hJ
    set c : k := eval 0 (PaperLib.MvPolynomial.jacobianMatrix P).det
    have hc_ne : c ≠ 0 := hc_unit.ne_zero
    let D : σ → MvPolynomial σ k := fun i ↦ C (if i = i₀ then c⁻¹ else 1) * X i
    let D_inv : σ → MvPolynomial σ k := fun i ↦ C (if i = i₀ then c else 1) * X i
    have hD_inv : IsPolyInverse D_inv D := by
      refine (isPolyInverse_def D_inv D).mpr ⟨_root_.funext fun i ↦ ?_, _root_.funext fun i ↦ ?_⟩
      · rw [compPoly_apply]
        simp only [D, D_inv, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← C_mul]; by_cases hi : i = i₀ <;> simp [hi, inv_mul_cancel₀ hc_ne]
      · rw [compPoly_apply]
        simp only [D, D_inv, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← C_mul]; by_cases hi : i = i₀ <;> simp [hi, mul_inv_cancel₀ hc_ne]
    have hdet_D : (PaperLib.MvPolynomial.jacobianMatrix D).det = C c⁻¹ := by
      rw [jacobianMatrix_C_mul_X, Matrix.det_diagonal, Finset.prod_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
    have hdet_DP : (PaperLib.MvPolynomial.jacobianMatrix (compPoly D P)).det = 1 := by
      rw [det_jacobianMatrix_compPoly, hdet_D, hC, aeval_C, MvPolynomial.algebraMap_eq,
        ← C_mul, inv_mul_cancel₀ hc_ne, map_one]
    have hP_eq : P = compPoly D_inv (compPoly D P) := by
      rw [compPoly_assoc, ((isPolyInverse_def D_inv D).mp hD_inv).2, X_compPoly]
    exact hP_eq ▸ HasPolyInverse.comp ((hasPolyInverse_def D_inv).mpr ⟨D, hD_inv⟩)
      (h (compPoly D P) hdet_DP)
  · have : IsEmpty σ := not_nonempty_iff.mp hσ; exact h P Matrix.det_isEmpty

/-- Over a characteristic-zero field `k`, by Keller's theorem, `JacobianConjectureFor k σ` is
equivalent to every square polynomial map with unit Jacobian determinant being birational. -/
theorem jacobianConjectureFor_iff_isBirationalPolyMap {k σ : Type*} [Field k] [CharZero k]
    [Fintype σ] [DecidableEq σ] :
    JacobianConjectureFor k σ ↔
      ∀ P : σ → MvPolynomial σ k, IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det
        → IsBirationalPolyMap P := by
  rw [jacobianConjectureFor_def]
  exact ⟨fun h P hJ ↦ (h P hJ).isBirationalPolyMap,
    fun h P hJ ↦ hasPolyInverse_of_isBirationalPolyMap (h P hJ) hJ⟩

/-- Unconditional dimension-`0` base case: `JacobianConjectureFor R σ` holds over any commutative
ring `R` when `σ` is empty. -/
theorem jacobianConjectureFor_of_isEmpty {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    [IsEmpty σ] : JacobianConjectureFor R σ := by
  rw [jacobianConjectureFor_def]
  intro P _
  have hPX : P = X := _root_.funext fun i ↦ isEmptyElim i
  exact hPX ▸ HasPolyInverse.id

/-- Unconditional dimension-`≤ 1` base case: over a field `k` of characteristic zero,
`JacobianConjectureFor k σ` holds whenever `σ` has at most one element (`[Subsingleton σ]`). -/
theorem jacobianConjectureFor_of_subsingleton {k σ : Type*} [Field k] [CharZero k]
    [Fintype σ] [DecidableEq σ] [Subsingleton σ] : JacobianConjectureFor k σ := by
  rcases isEmpty_or_nonempty σ with h_empty | h_ne
  · exact jacobianConjectureFor_of_isEmpty
  · obtain ⟨i₀⟩ := h_ne
    rw [jacobianConjectureFor_def]
    intro P hJ
    let : Unique σ := uniqueOfSubsingleton i₀
    have hdet_u : (PaperLib.MvPolynomial.jacobianMatrix P).det = pderiv i₀ (P i₀) := by
      rw [Matrix.det_unique]; exact jacobianMatrix_apply P i₀ i₀
    obtain ⟨hpC, hc_unit⟩ := eq_C_of_isUnit (hdet_u ▸ hJ)
    set c : k := eval 0 (pderiv i₀ (P i₀))
    have hc_ne : c ≠ 0 := hc_unit.ne_zero
    set a₀ : k := (P i₀).coeff 0
    let g : MvPolynomial σ k := P i₀ - (C c * X i₀ + C a₀)
    have hpg : pderiv i₀ g = 0 := by simp [g, hpC]
    have hg_vars : g.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      rw [Subsingleton.elim j i₀] at hj
      exact pderiv_eq_zero_iff_notMem_vars.mp hpg hj
    have hg0 : g = 0 := by
      rw [vars_eq_empty_iff_eq_C.mp hg_vars,
        show g.coeff 0 = 0 by simp [g, a₀, coeff_zero_X], map_zero]
    have hPi₀ : P i₀ = C c * X i₀ + C a₀ := sub_eq_zero.mp hg0
    let Q : σ → MvPolynomial σ k := fun _ ↦ C c⁻¹ * (X i₀ - C a₀)
    refine (hasPolyInverse_def P).mpr ⟨Q, (isPolyInverse_def P Q).mpr ⟨?_, ?_⟩⟩
    · refine _root_.funext fun j ↦ ?_
      rw [Subsingleton.elim j i₀, compPoly_apply]
      simp only [Q, hPi₀, map_mul, map_sub, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
        add_sub_cancel_right]
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
    · refine _root_.funext fun j ↦ ?_
      rw [Subsingleton.elim j i₀, compPoly_apply, hPi₀]
      simp only [Q, map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul, sub_add_cancel]

/-- Unconditional affine (`totalDegree ≤ 1`) case: over any field `k`, every square polynomial map
`P : σ → MvPolynomial σ k` with `(P i).totalDegree ≤ 1` for all `i` and unit Jacobian determinant
admits a two-sided polynomial inverse. -/
theorem hasPolyInverse_of_totalDegree_le_one {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ k} (hdeg : ∀ i, (P i).totalDegree ≤ 1)
    (hJ : IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det) : HasPolyInverse P := by
  let a : σ → k := fun i ↦ (P i).coeff 0
  let M : Matrix σ σ k := TauCeti.jacobiMatrixAt P 0
  have hM_entry : ∀ i j : σ, M i j = (P i).coeff (Finsupp.single j 1) := fun i j ↦ by
    simp only [M, TauCeti.jacobiMatrixAt_apply, MvPolynomial.eval_zero, constantCoeff_eq,
      coeff_pderiv, zero_add]
    simp
  have hP_aff : ∀ i : σ, P i = C (a i) + ∑ j : σ, C (M i j) * X j := fun i ↦ by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp [a, coeff_C_mul, coeff_zero_X]
    · by_cases hm1 : ∃ j, m = Finsupp.single j 1
      · obtain ⟨j₀, rfl⟩ := hm1
        rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_C,
          ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim, zero_add, coeff_sum, Finset.sum_eq_single j₀]
        · rw [coeff_C_mul, coeff_X_same, mul_one, hM_entry]
        · intro j _ hj
          have hsing_ne : Finsupp.single j₀ 1 ≠ Finsupp.single j 1 := fun h ↦ hj <| by
            have h1 := congrArg (fun f : σ →₀ ℕ ↦ f j) h
            rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj] at h1
            exact absurd h1.symm one_ne_zero
          rw [coeff_C_mul, coeff_X, ite_eq_right_iff.mpr fun h ↦ (hsing_ne h).elim, mul_zero]
        · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
      · push Not at hm1
        have hm_deg : 2 ≤ m.sum fun _ e ↦ e := by
          by_contra hlt
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : m.sum (fun _ e ↦ e) ≤ 1) with
            hs0 | hs1
          · refine hm0 (Finsupp.ext fun j ↦ ?_)
            by_contra hmj
            exact hmj (Finset.sum_eq_zero_iff.mp hs0 j (Finsupp.mem_support_iff.mpr hmj))
          · obtain ⟨j, hj⟩ : m.support.Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [Finsupp.sum, hemp] at hs1
            rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hj] at hs1
            have hmj_pos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            have hmj_1 : m j = 1 := by omega
            have herase : ∑ l ∈ m.support.erase j, m l = 0 := by omega
            refine hm1 j (Finsupp.ext fun l ↦ ?_)
            by_cases hlj : l = j
            · subst hlj; simp [hmj_1]
            · rw [Finsupp.single_eq_of_ne hlj]; by_contra hml
              exact hml (Finset.sum_eq_zero_iff.mp herase l
                (Finset.mem_erase.mpr ⟨hlj, Finsupp.mem_support_iff.mpr hml⟩))
        have hnotMem : m ∉ (P i).support := fun hm_sup ↦
          not_le_of_gt (lt_of_lt_of_le Nat.one_lt_two hm_deg)
            ((le_totalDegree hm_sup).trans (hdeg i))
        rw [notMem_support_iff.mp hnotMem, AddMonoidAlgebra.coeff_add, add_apply, coeff_C,
          ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim, zero_add, coeff_sum]
        exact (Finset.sum_eq_zero fun j _ ↦ by
          rw [coeff_C_mul, coeff_X, ite_eq_right_iff.mpr fun h ↦ (hm1 j h).elim,
            mul_zero]).symm
  have hM_map : (eval (0 : σ → k)).mapMatrix (PaperLib.MvPolynomial.jacobianMatrix P) = M := by
    ext i j; simp [M, jacobianMatrix_apply]
  have hM_det : IsUnit M.det := by
    rw [← hM_map, ← RingHom.map_det]; exact (eval (0 : σ → k)).isUnit_map hJ
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hM_det
  have hmul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hM_det
  let Q : σ → MvPolynomial σ k := fun j ↦ ∑ l : σ, C (M⁻¹ j l) * (X l - C (a l))
  refine (hasPolyInverse_def P).mpr ⟨Q, (isPolyInverse_def P Q).mpr ⟨?_, ?_⟩⟩
  · refine _root_.funext fun j ↦ ?_
    rw [compPoly_apply]
    simp only [Q, map_sum, map_mul, map_sub, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
    have hsub : ∀ l : σ, P l - C (a l) = ∑ m : σ, C (M l m) * X m :=
      fun l ↦ by rw [hP_aff l, add_sub_cancel_left]
    simp only [hsub, Finset.mul_sum]
    have hmulC : ∀ (l m : σ), C (M⁻¹ j l) * (C (M l m) * X m) = C (M⁻¹ j l * M l m) * X m :=
      fun l m ↦ by rw [← mul_assoc, ← C_mul]
    simp only [hmulC]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hinv_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm; rw [Matrix.one_apply_ne' hm, map_zero, zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · refine _root_.funext fun i ↦ ?_
    rw [compPoly_apply, hP_aff i]
    simp only [Q, map_add, map_sum, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
      Finset.mul_sum]
    have hmulC : ∀ (j l : σ), C (M i j) * (C (M⁻¹ j l) * (X l - C (a l))) =
        C (M i j * M⁻¹ j l) * (X l - C (a l)) := fun j l ↦ by rw [← mul_assoc, ← C_mul]
    simp only [hmulC]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hmul_inv]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl; rw [Matrix.one_apply_ne hl.symm, map_zero, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### 5. Nonlinear shear witness over `ℚ` and positive-characteristic sharpness -/

/-- The nonlinear planar shear `![X 0 + X 1 ^ 2, X 1]` over `ℚ` has formal Jacobian determinant
equal to `1`. -/
theorem det_jacobianMatrix_shear_rat :
    (PaperLib.MvPolynomial.jacobianMatrix (![X 0 + X 1 ^ 2, X 1] : Fin 2 → MvPolynomial
      (Fin 2) ℚ)).det = 1 := by
  rw [Matrix.det_fin_two]; simp [jacobianMatrix_apply]

/-- Explicit two-sided polynomial inverse `![X 0 - X 1 ^ 2, X 1]` for the nonlinear planar shear
`![X 0 + X 1 ^ 2, X 1]` over `ℚ`. -/
theorem isPolyInverse_shear_rat :
    IsPolyInverse
      (![X 0 + X 1 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)
      (![X 0 - X 1 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) := by
  refine (isPolyInverse_def _ _).mpr ⟨_root_.funext fun i ↦ ?_, _root_.funext fun i ↦ ?_⟩ <;>
    (fin_cases i <;> simp [compPoly_apply])

/-- The nonlinear planar shear `![X 0 + X 1 ^ 2, X 1]` over `ℚ` admits a polynomial inverse. -/
theorem hasPolyInverse_shear_rat :
    HasPolyInverse (![X 0 + X 1 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) :=
  (hasPolyInverse_def _).mpr ⟨_, isPolyInverse_shear_rat⟩

/-- The `0`-th coordinate of the planar shear `![X 0 + X 1 ^ 2, X 1]` over `ℚ` has total degree `2`,
confirming genuine nonlinearity beyond `hasPolyInverse_of_totalDegree_le_one`. -/
theorem totalDegree_shear_rat_zero :
    ((![X 0 + X 1 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) 0).totalDegree = 2 := by
  change (X (0 : Fin 2) + X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).totalDegree = 2
  apply le_antisymm
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; decide
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])
  · have hsq : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 =
        monomial (Finsupp.single 1 2) 1 := by
      rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    have hne : (X (0 : Fin 2) + X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 1 2) ≠ 0 := by
      rw [AddMonoidAlgebra.coeff_add, add_apply, hsq, coeff_X, coeff_monomial]
      have hne_s : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      simp [hne_s]
    simpa [Finsupp.degree] using le_totalDegree (mem_support_iff.mpr hne)

/-- **Characteristic-zero sharpness in dimension `1`**: for every prime `p`, the univariate
Frobenius perturbation `P(X₀) = X₀ - X₀^p` over `ZMod p` has formal Jacobian determinant `1`
(`pderiv 0 P = 1 - p X₀^{p-1} = 1`), yet maps both `0` and `1` to `0`, refuting
`JacobianConjectureFor (ZMod p) (Fin 1)`. -/
theorem not_jacobianConjectureFor_zmod_prime (p : ℕ) [Fact p.Prime] :
    ¬ JacobianConjectureFor (ZMod p) (Fin 1) := by
  have hp_pos : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro hJC
  let P : Fin 1 → MvPolynomial (Fin 1) (ZMod p) := fun _ ↦ X 0 - X 0 ^ p
  have hdet : (PaperLib.MvPolynomial.jacobianMatrix P).det = 1 := by
    rw [Matrix.det_fin_one, jacobianMatrix_apply]
    simp [P, Derivation.leibniz_pow]
  obtain ⟨Q, hQ⟩ := (hasPolyInverse_def P).mp
    (((jacobianConjectureFor_def (ZMod p) (Fin 1)).mp hJC) P (hdet ▸ isUnit_one))
  have hQP : compPoly Q P = X := ((isPolyInverse_def P Q).mp hQ).1
  have hev0 := congrArg (eval (0 : Fin 1 → ZMod p)) (congrFun hQP 0)
  have hev1 := congrArg (eval (fun _ : Fin 1 ↦ (1 : ZMod p))) (congrFun hQP 0)
  rw [eval_compPoly, eval_X] at hev0 hev1
  have hP0 : (fun i : Fin 1 ↦ eval (0 : Fin 1 → ZMod p) (P i)) = 0 := by
    ext i; simp [P, zero_pow hp_pos]
  have hP1 : (fun i : Fin 1 ↦ eval (fun _ : Fin 1 ↦ (1 : ZMod p)) (P i)) = 0 := by
    ext i; simp [P]
  rw [hP0] at hev0; rw [hP1] at hev1
  exact zero_ne_one (hev0.symm.trans hev1 : (0 : ZMod p) = 1)

/-- **Characteristic-zero sharpness in dimension `2`**: for every prime `p`, the planar polynomial
map `![X 0 - X 0 ^ p, X 1]` over `ZMod p` has formal Jacobian determinant `1`, yet fails to be
polynomially invertible, refuting `PlaneJacobianConjectureFor (ZMod p)`. -/
theorem not_planeJacobianConjectureFor_zmod_prime (p : ℕ) [Fact p.Prime] :
    ¬ PlaneJacobianConjectureFor (ZMod p) := by
  have hp_pos : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro hPJC
  let P : Fin 2 → MvPolynomial (Fin 2) (ZMod p) := ![X 0 - X 0 ^ p, X 1]
  have hdet : (PaperLib.MvPolynomial.jacobianMatrix P).det = 1 := by
    rw [Matrix.det_fin_two]; simp [P, jacobianMatrix_apply, Derivation.leibniz_pow]
  have hJC2 := (planeJacobianConjectureFor_def (ZMod p)).mp hPJC
  obtain ⟨Q, hQ⟩ := (hasPolyInverse_def P).mp
    (((jacobianConjectureFor_def (ZMod p) (Fin 2)).mp hJC2) P (hdet ▸ isUnit_one))
  have hQP : compPoly Q P = X := ((isPolyInverse_def P Q).mp hQ).1
  let x₀ : Fin 2 → ZMod p := ![0, 0]
  let x₁ : Fin 2 → ZMod p := ![1, 0]
  have hev0 := congrArg (eval x₀) (congrFun hQP 0)
  have hev1 := congrArg (eval x₁) (congrFun hQP 0)
  rw [eval_compPoly, eval_X] at hev0 hev1
  have hPx : (fun i : Fin 2 ↦ eval x₀ (P i)) = (fun i : Fin 2 ↦ eval x₁ (P i)) := by
    ext i; fin_cases i <;> simp [P, x₀, x₁, zero_pow hp_pos]
  rw [hPx] at hev0; exact zero_ne_one (hev0.symm.trans hev1 : (0 : ZMod p) = 1)

/-- For every prime `p`, the global `JacobianConjecture (ZMod p)` is false. -/
theorem not_jacobianConjecture_zmod_prime (p : ℕ) [Fact p.Prime] :
    ¬ JacobianConjecture (ZMod p) :=
  fun h ↦ not_planeJacobianConjectureFor_zmod_prime p h.planeJacobianConjectureFor

end ConjectureAndSpecialCases

end MvPolynomial
