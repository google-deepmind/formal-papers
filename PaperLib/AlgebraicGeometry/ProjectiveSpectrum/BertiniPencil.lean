/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.ZeroDimPoints
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.Jacobian.VerticalJacobian
import PaperLib.RingTheory.Regular.Permutability
import PaperLib.RingTheory.Regular.Transformation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Derivation.Algebraic
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.Quotient
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.SerreCondition.Basic

/-!
# Bertini / Thom–Sard Complete-Intersection Slicing in Projective Space

Characteristic-zero Bertini / Thom–Sard perturbation of homogeneous regular sequences in
`K[X_0, ..., X_n]` over algebraically closed fields:
1. Irrelevant saturation of homogeneous ideals extended by a positive-degree regular element
   (`isSaturated_of_isRegular_snoc`) and affine chart transfer of height and radicality.
2. Generic Jacobian smoothness at minimal primes of radical polynomial ideals in characteristic
   zero via separable derivation vanishing (`exists_jacobianMinor_notMem_of_isRadical_charZero`).
3. One-step Bertini pencil slicing (`exists_bertini_pencil_isRadical`), iterated
   complete-intersection perturbation (`exists_reduced_completeIntersection_perturbation`), and
   concrete witnesses.

## Main declarations

* `MvPolynomial.isSaturated_of_isRegular_snoc`
* `MvPolynomial.exists_bertini_pencil_isRadical`
* `MvPolynomial.exists_reduced_completeIntersection_perturbation`
* `MvPolynomial.isSaturated_and_isRadical_projLine_rat`

## References

* Meghana Bhat, Ronnie Sebastian, *On the variety of sum of powers of certain complete
  intersection forms*, arXiv:2610.21544 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset RingTheory.Sequence AlgebraicGeometry.Parahoric PaperLib.MvPolynomial
open scoped Matrix

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Affine chart transfer of height and radicality -/

section ChartTransfer

variable {K : Type*} [Field K] {n : ℕ}

private noncomputable def homogToPoly (m : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  aeval (m.insertNth Polynomial.X fun j ↦ Polynomial.C (X j) * Polynomial.X)

private lemma homogToPoly_of_isHomogeneous (m : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    homogToPoly m p = Polynomial.C (TauCeti.dehomogenize m p) * Polynomial.X ^ d := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_deg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hs)
  rw [TauCeti.dehomogenize_monomial, monomial_eq, monomial_eq, map_mul, map_mul, homogToPoly,
    algHom_C, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    map_prod, Fin.prod_univ_succAbove _ m, map_pow, aeval_X, Fin.insertNth_apply_same, map_prod]
  have hprod : (∏ j : Fin n, aeval (m.insertNth (α := fun _ ↦ Polynomial (MvPolynomial (Fin n) K))
      Polynomial.X fun j ↦ Polynomial.C (X j : MvPolynomial (Fin n) K) * Polynomial.X)
      ((X (m.succAbove j) : MvPolynomial (Fin (n + 1)) K) ^ s (m.succAbove j))) =
      Polynomial.C (∏ j : Fin n, (X j : MvPolynomial (Fin n) K) ^
        (Finsupp.equivFunOnFinite.symm (s ∘ m.succAbove)) j) *
      Polynomial.X ^ (∑ j : Fin n, s (m.succAbove j)) := by
    simp only [map_pow, aeval_X, Fin.insertNth_apply_succAbove, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, map_prod]
    rfl
  have hsum_deg : s m + ∑ j : Fin n, s (m.succAbove j) = d := by
    rw [← hs_deg, Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ m]
  rw [hprod, map_prod, ← hsum_deg, pow_add, show Polynomial.C (C (p.coeff s)) =
    algebraMap K (Polynomial (MvPolynomial (Fin n) K)) (p.coeff s) from rfl]
  ring

private noncomputable def dehomogAwayFwd (m : Fin (n + 1)) :
    Localization.Away (X m : MvPolynomial (Fin (n + 1)) K) →ₐ[K]
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) :=
  let Pm := Polynomial (MvPolynomial (Fin n) K)
  let Lt := Localization.Away (Polynomial.X : Pm)
  IsLocalization.liftAlgHom (M := Submonoid.powers (X m : MvPolynomial (Fin (n + 1)) K))
    (f := (IsScalarTower.toAlgHom K Pm Lt).comp (homogToPoly m)) (by
      rintro ⟨_, k, rfl⟩; rw [map_pow]
      have hu_t : IsUnit ((algebraMap Pm Lt).comp (homogToPoly m).toRingHom (X m)) := by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, homogToPoly,
          aeval_X, Fin.insertNth_apply_same]
        exact IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Pm)
      exact hu_t.pow k)

private noncomputable def dehomogAwayEquiv (m : Fin (n + 1)) :
    Localization.Away (X m : MvPolynomial (Fin (n + 1)) K) ≃ₐ[K]
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) := by
  let T := MvPolynomial (Fin (n + 1)) K; let Tm := MvPolynomial (Fin n) K
  let Pm := Polynomial Tm
  let LX := Localization.Away (X m : T); let Lt := Localization.Away (Polynomial.X : Pm)
  let fwd : LX →ₐ[K] Lt := dehomogAwayFwd m
  let tX : LX := algebraMap T LX (X m)
  have htX_unit : IsUnit tX := IsLocalization.Away.algebraMap_isUnit (X m : T)
  let tX_inv : LX := ↑htX_unit.unit⁻¹
  let ψTm : Tm →ₐ[K] LX := aeval fun j ↦ algebraMap T LX (X (m.succAbove j)) * tX_inv
  let ψPm : Pm →ₐ[K] LX := Polynomial.eval₂AlgHom ψTm tX fun _ ↦ Commute.all _ _
  have hψC : ∀ q : Tm, ψPm (Polynomial.C q) = ψTm q := fun q ↦ Polynomial.eval₂_C _ _
  have hψX : ψPm Polynomial.X = tX := Polynomial.eval₂_X _ _
  let bwd : Lt →ₐ[K] LX :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (Polynomial.X : Pm)) (f := ψPm) (by
      rintro ⟨_, k, rfl⟩; rw [map_pow, hψX]; exact htX_unit.pow k)
  have hfwd_eq : ∀ p : T, fwd (algebraMap T LX p) = algebraMap Pm Lt (homogToPoly m p) :=
    fun p ↦ (IsLocalization.lift_eq _ p).trans rfl
  have hbwd_eq : ∀ q : Pm, bwd (algebraMap Pm Lt q) = ψPm q := fun q ↦ IsLocalization.lift_eq _ q
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Pm))
    ext1
    · ext j
      have h2 : fwd tX_inv * algebraMap Pm Lt Polynomial.X = 1 := by
        have hmul : fwd tX_inv * fwd tX = 1 := by
          rw [← map_mul, show tX_inv * tX = 1 from htX_unit.val_inv_mul, map_one]
        rwa [show fwd tX = algebraMap Pm Lt Polynomial.X by
          rw [hfwd_eq]; simp [homogToPoly]] at hmul
      change fwd (bwd (algebraMap Pm Lt (Polynomial.C (X j)))) =
        algebraMap Pm Lt (Polynomial.C (X j))
      rw [hbwd_eq, hψC, show ψTm (X j) = algebraMap T LX (X (m.succAbove j)) * tX_inv from
        aeval_X _ j, map_mul, hfwd_eq]
      simp only [homogToPoly, aeval_X, Fin.insertNth_apply_succAbove, map_mul]
      rw [mul_assoc, mul_comm (algebraMap Pm Lt Polynomial.X), h2, mul_one]
    · change fwd (bwd (algebraMap Pm Lt Polynomial.X)) = algebraMap Pm Lt Polynomial.X
      rw [hbwd_eq, hψX, hfwd_eq]; simp [homogToPoly]
  · apply IsLocalization.algHom_ext (Submonoid.powers (X m : T))
    ext i; refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i
    · change bwd (fwd (algebraMap T LX (X m))) = algebraMap T LX (X m)
      rw [hfwd_eq]; simp [homogToPoly, hbwd_eq, hψX, tX]
    · change bwd (fwd (algebraMap T LX (X (m.succAbove j)))) = algebraMap T LX (X (m.succAbove j))
      rw [hfwd_eq, show homogToPoly m (X (m.succAbove j)) = Polynomial.C (X j) * Polynomial.X by
        simp [homogToPoly], map_mul, map_mul, hbwd_eq, hbwd_eq, hψC, hψX,
        show ψTm (X j) = algebraMap T LX (X (m.succAbove j)) * tX_inv from aeval_X _ j,
        mul_assoc, show tX_inv * tX = 1 from htX_unit.val_inv_mul, mul_one]

private lemma dehomogAwayEquiv_algebraMap (m : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) K) :
    dehomogAwayEquiv m (algebraMap _ (Localization.Away (X m)) p) =
      algebraMap (Polynomial (MvPolynomial (Fin n) K))
        (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)))
        (homogToPoly m p) := by
  change dehomogAwayFwd m (algebraMap _ _ p) = _
  change IsLocalization.lift _ (algebraMap _ _ p) = _
  rw [IsLocalization.lift_eq]; rfl

private lemma map_dehomogAwayEquiv_homogeneous (m : Fin (n + 1))
    (J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)) :
    (J.toIdeal.map (algebraMap _ (Localization.Away (X m)))).map
        (dehomogAwayEquiv m).toRingHom =
      (J.toIdeal.map (TauCeti.dehomogenize m).toRingHom).map
        ((algebraMap (Polynomial (MvPolynomial (Fin n) K))
          (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)))).comp
          Polynomial.C) := by
  let T := MvPolynomial (Fin (n + 1)) K; let Pm := Polynomial (MvPolynomial (Fin n) K)
  let LX := Localization.Away (X m : T); let Lt := Localization.Away (Polynomial.X : Pm)
  have hu_t : IsUnit (algebraMap Pm Lt Polynomial.X) :=
    IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Pm)
  have hfwd_hom : ∀ {p : T} {d : ℕ}, p.IsHomogeneous d →
      dehomogAwayEquiv m (algebraMap T LX p) =
        algebraMap Pm Lt (Polynomial.C (TauCeti.dehomogenize m p)) *
          algebraMap Pm Lt Polynomial.X ^ d := fun hp ↦ by
    rw [dehomogAwayEquiv_algebraMap, homogToPoly_of_isHomogeneous m hp, map_mul, map_pow]
  apply le_antisymm
  · rw [Ideal.map_map, Ideal.map_le_iff_le_comap]; intro p hp
    rw [Ideal.mem_comap, ← sum_homogeneousComponent p, map_sum]
    refine Ideal.sum_mem _ fun d _ ↦ ?_
    have hdp := homogeneousComponent_mem_of_mem J.isHomogeneous hp d
    change dehomogAwayEquiv m (algebraMap T LX (homogeneousComponent d p)) ∈ _
    rw [hfwd_hom (homogeneousComponent_isHomogeneous d p)]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hdp))
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]; intro p hp
    rw [Ideal.mem_comap, Ideal.mem_comap, ← sum_homogeneousComponent p, map_sum, map_sum]
    refine Ideal.sum_mem _ fun d _ ↦ ?_
    have hdp := homogeneousComponent_mem_of_mem J.isHomogeneous hp d
    have hpow_u : IsUnit (algebraMap Pm Lt Polynomial.X ^ d) := hu_t.pow d
    have hmem_lhs : algebraMap Pm Lt
        (Polynomial.C (TauCeti.dehomogenize m (homogeneousComponent d p))) *
        algebraMap Pm Lt Polynomial.X ^ d ∈
        (J.toIdeal.map (algebraMap T LX)).map (dehomogAwayEquiv m).toRingHom := by
      rw [← hfwd_hom (homogeneousComponent_isHomogeneous d p)]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hdp)
    simpa [mul_assoc, hpow_u.mul_val_inv, mul_one] using
      Ideal.mul_mem_right (↑hpow_u.unit⁻¹ : Lt) _ hmem_lhs

private lemma ringKrullDim_mvPoly_fin (F : Type*) [Field F] (k : ℕ) :
    ringKrullDim (MvPolynomial (Fin k) F) = (k : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma height_le_height_map_dehomogenize (m : Fin (n + 1))
    (J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)) :
    J.toIdeal.height ≤ (J.toIdeal.map (TauCeti.dehomogenize m).toRingHom).height := by
  let T := MvPolynomial (Fin (n + 1)) K; let Tm := MvPolynomial (Fin n) K; let Pm := Polynomial Tm
  let LX := Localization.Away (X m : T); let Lt := Localization.Away (Polynomial.X : Pm)
  rw [(J.toIdeal.map (TauCeti.dehomogenize m).toRingHom).height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP ↦ ?_
  have hP_prime : P.IsPrime := hP.1.1
  let Ppoly : Ideal Pm := P.map Polynomial.C
  have eQuot : Pm ⧸ Ppoly ≃+* Polynomial (Tm ⧸ P) :=
    (Ideal.polynomialQuotientEquivQuotientPolynomial P).symm
  have hPpoly_prime : Ppoly.IsPrime := by
    have : IsDomain (Tm ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP_prime
    exact (Ideal.Quotient.isDomain_iff_prime Ppoly).mp (eQuot.isDomain_iff.mpr inferInstance)
  have hdisj : Disjoint (Submonoid.powers (Polynomial.X : Pm) : Set Pm) (Ppoly : Set Pm) := by
    rw [Ideal.disjoint_powers_iff_notMem_of_isPrime]
    exact fun hX ↦ hP_prime.ne_top
      (Ideal.eq_top_of_isUnit_mem P (by simpa using (Ideal.mem_map_C_iff.mp hX) 1) isUnit_one)
  let PL : Ideal Lt := Ppoly.map (algebraMap Pm Lt)
  have hPL_prime : PL.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ Ppoly hPpoly_prime hdisj
  have hPL_ht : PL.height = Ppoly.height := by
    rw [← IsLocalization.height_under (Submonoid.powers (Polynomial.X : Pm)) PL,
      IsLocalization.under_map_of_isPrime_disjoint _ _ hPpoly_prime hdisj]
  have hPpoly_ht : Ppoly.height = P.height := by
    have h1 := Ideal.height_add_ringKrullDim_quotient_of_finiteType K Ppoly
    have h2 := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_mvPoly_fin K n,
      ringKrullDim_eq_of_ringEquiv eQuot, Polynomial.ringKrullDim_of_isNoetherianRing] at h1
    rw [ringKrullDim_mvPoly_fin K n] at h2
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (Tm ⧸ P) = d :=
      ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg K (Tm ⧸ P)⟩
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hPpoly_prime.ne_top)
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hP_prime.ne_top)
    rw [hd, ← ha] at h1; rw [hd, ← hb] at h2
    have ha_eq : a + d + 1 = n + 1 := by exact_mod_cast h1
    have hb_eq : b + d = n := by exact_mod_cast h2
    rw [← ha, ← hb]; exact_mod_cast (by omega : a = b)
  let QX : Ideal LX := PL.comap (dehomogAwayEquiv m).toRingHom
  have : QX.IsPrime := hPL_prime.comap _
  have hQ_ht : (QX.under T).height = P.height := by
    rw [IsLocalization.height_under (Submonoid.powers (X m : T)) QX,
      show QX.height = PL.height from RingEquiv.height_comap (dehomogAwayEquiv m).toRingEquiv PL,
      hPL_ht, hPpoly_ht]
  have hJQ : J.toIdeal ≤ QX.under T := fun x hx ↦
    (show (J.toIdeal.map (algebraMap T LX)).map (dehomogAwayEquiv m).toRingHom ≤ PL by
      rw [map_dehomogAwayEquiv_homogeneous m J, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_mono hP.1.2))
      (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
  exact hQ_ht ▸ Ideal.height_mono hJQ

private lemma isRadical_map_dehomogenize (m : Fin (n + 1))
    {J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)}
    (hrad : J.toIdeal.IsRadical) :
    (J.toIdeal.map (TauCeti.dehomogenize m).toRingHom).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced] at hrad ⊢
  have : IsReduced (Localization.Away (Ideal.Quotient.mk J.toIdeal (X m))) :=
    isReduced_localizationPreserves (Submonoid.powers (Ideal.Quotient.mk J.toIdeal (X m))) _ hrad
  have : IsReduced (HomogeneousLocalization.Away J.quotientGrading
      (Ideal.Quotient.mk J.toIdeal (X m))) :=
    isReduced_of_injective (algebraMap _ _) (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (J.awayEquivDehomogenize m).symm.toRingHom
    (J.awayEquivDehomogenize m).symm.injective

private lemma sup_pow_le_pow_sup_pow {R : Type*} [CommSemiring R] (I J : Ideal R)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (I ⊔ J) ^ (a + b - 1) ≤ I ^ a ⊔ J ^ b := by
  suffices ∀ k a b : ℕ, 1 ≤ a → 1 ≤ b → a + b - 1 = k → (I ⊔ J) ^ k ≤ I ^ a ⊔ J ^ b from
    this (a + b - 1) a b ha hb rfl
  intro k; induction k with
  | zero => intro _ _ _ _ _; omega
  | succ k ih =>
    intro a b ha' hb' hk; rw [pow_succ' (I ⊔ J) k, Ideal.sup_mul]
    refine sup_le ?_ ?_
    · rcases eq_or_lt_of_le ha' with rfl | ha_gt
      · rw [pow_one]; exact le_sup_of_le_left Ideal.mul_le_left
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        refine (Ideal.mul_mono_right (ih a' b (by omega) hb' (by omega))).trans ?_
        rw [Ideal.mul_sup, pow_succ' I a']
        exact sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right)
    · rcases eq_or_lt_of_le hb' with rfl | hb_gt
      · rw [pow_one]; exact le_sup_of_le_right Ideal.mul_le_left
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        refine (Ideal.mul_mono_right (ih a b' ha' (by omega) (by omega))).trans ?_
        rw [Ideal.mul_sup, pow_succ' J b']
        exact sup_le (le_sup_of_le_left Ideal.mul_le_right) le_sup_right

private lemma isRadical_of_isSaturated_of_forall_dehomogenize
    {J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)}
    (hsat : J.IsSaturated)
    (hdeh : ∀ m : Fin (n + 1), (J.toIdeal.map (TauCeti.dehomogenize m).toRingHom).IsRadical) :
    J.toIdeal.IsRadical := by
  classical
  let T := MvPolynomial (Fin (n + 1)) K
  intro p hp
  rw [← sum_homogeneousComponent p]
  refine J.toIdeal.sum_mem fun d _ ↦ ?_
  rcases homogeneousComponent_mem_of_mem J.isHomogeneous.radical hp d with ⟨k, hdp_k⟩
  choose N hN using fun m : Fin (n + 1) ↦
    MvPolynomial.exists_X_pow_mul_mem_of_dehomogenize_mem J m
      (homogeneousComponent_isHomogeneous d p)
      (hdeh m ⟨k, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hdp_k⟩)
  let M : ℕ := (∑ m : Fin (n + 1), N m) + 1
  have hfin_pow : ∀ S : Finset (Fin (n + 1)), S.Nonempty →
      (S.sup fun m ↦ Ideal.span {(X m : T)}) ^ ((∑ m ∈ S, N m) + 1) ≤
        S.sup fun m ↦ Ideal.span {(X m : T) ^ (N m + 1)} := fun S hS ↦ by
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a => simp [Ideal.span_singleton_pow]
    | cons a S haS hSne ih =>
      rw [Finset.sum_cons, Finset.sup_cons, Finset.sup_cons]
      have h := sup_pow_le_pow_sup_pow (Ideal.span {(X a : T)}) (S.sup fun m ↦ Ideal.span {X m})
        (a := N a + 1) (b := ∑ m ∈ S, N m + 1) (Nat.succ_pos _) (Nat.succ_pos _)
      rw [show (N a + 1) + (∑ m ∈ S, N m + 1) - 1 = N a + ∑ m ∈ S, N m + 1 by omega] at h
      exact h.trans (sup_le_sup (by rw [Ideal.span_singleton_pow]) ih)
  have hM_mul : ∀ g ∈ (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K) ^ M :
      HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)),
      g * homogeneousComponent d p ∈ J.toIdeal := fun g hg ↦ by
    have hspan_le : Ideal.span (Set.range (X : Fin (n + 1) → T)) ≤
        (Finset.univ : Finset (Fin (n + 1))).sup fun m ↦ Ideal.span {X m} :=
      Ideal.span_le.mpr fun _ ⟨m, hm⟩ ↦ hm ▸
        (Finset.le_sup (f := fun m : Fin (n + 1) ↦ Ideal.span {X m}) (Finset.mem_univ m))
          (Ideal.mem_span_singleton_self _)
    have hg' := hfin_pow Finset.univ Finset.univ_nonempty
      ((Ideal.pow_right_mono (MvPolynomial.irrelevant_le_span_X.trans hspan_le) M) hg)
    have hle : ((Finset.univ : Finset (Fin (n + 1))).sup fun m ↦
        Ideal.span {(X m : T) ^ (N m + 1)}) ≤ J.toIdeal.colon {homogeneousComponent d p} :=
      Finset.sup_le fun m _ ↦ (Ideal.span_singleton_le_iff_mem _).mpr <|
        Submodule.mem_colon_singleton.mpr (by
          rw [smul_eq_mul, _root_.pow_succ', mul_assoc]; exact J.toIdeal.mul_mem_left (X m) (hN m))
    exact Submodule.mem_colon_singleton.mp (hle hg')
  have hsat_mem : homogeneousComponent d p ∈ J.irrelevantSaturation :=
    HomogeneousIdeal.mem_irrelevantSaturation_iff.mpr ⟨M, hM_mul⟩
  rwa [HomogeneousIdeal.isSaturated_iff_irrelevantSaturation_eq_self.mp hsat] at hsat_mem

end ChartTransfer

/-! ### 2. Generic Jacobian smoothness in characteristic zero -/

section GenericJacobianSmoothness

private lemma det_submatrix_id_ne_zero_of_rank_ge {K : Type*} [Field K] {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) K) (hrank : s ≤ M.rank) :
    ∃ col : Fin s ↪ Fin n, (M.submatrix id col).det ≠ 0 := by
  obtain ⟨r, col, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank
  let er : Fin s ≃ Fin s :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, by simp⟩)
  refine ⟨col, fun h0 ↦ hdet ?_⟩
  rw [show M.submatrix r col = (M.submatrix id col).submatrix er id by ext i j; rfl]
  have hperm : ((M.submatrix id col).submatrix er id).det =
      Equiv.Perm.sign er * (M.submatrix id col).det := by
    simpa using Matrix.det_permute er (M.submatrix id col)
  rw [hperm, h0, mul_zero]

private noncomputable def dirDerivation {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype σ] [Algebra (MvPolynomial σ K) L] [IsScalarTower K (MvPolynomial σ K) L]
    (v : σ → L) : Derivation K (MvPolynomial σ K) L where
  toFun p := ∑ j : σ, algebraMap (MvPolynomial σ K) L (pderiv j p) * v j
  map_add' p q := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [RingHom.id_apply, Algebra.smul_def (R := K) (A := L), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(pderiv j).map_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]; ring
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change ∑ j : σ, algebraMap (MvPolynomial σ K) L (pderiv j (p * q)) * v j =
      p • (∑ j : σ, algebraMap (MvPolynomial σ K) L (pderiv j q) * v j) +
        q • (∑ j : σ, algebraMap (MvPolynomial σ K) L (pderiv j p) * v j)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Algebra.smul_def, Finset.mul_sum, mul_assoc]

private lemma dirDerivation_apply {K L σ : Type*} [Field K] [Field L] [Algebra K L] [Fintype σ]
    [Algebra (MvPolynomial σ K) L] [IsScalarTower K (MvPolynomial σ K) L]
    (v : σ → L) (p : MvPolynomial σ K) :
    dirDerivation (K := K) v p =
      ∑ j : σ, algebraMap (MvPolynomial σ K) L (pderiv j p) * v j := rfl

private lemma exists_jacobianMinor_notMem_of_isRadical_charZero
    {K : Type*} [Field K] [CharZero K] {n s : ℕ}
    (g : Fin s → MvPolynomial (Fin n) K)
    (hrad : (Ideal.ofList (List.ofFn g)).IsRadical)
    {P : Ideal (MvPolynomial (Fin n) K)} (hP : P ∈ (Ideal.ofList (List.ofFn g)).minimalPrimes)
    (hP_ht : P.height = s) :
    ∃ col : Fin s ↪ Fin n, jacobianMinor g col ∉ P := by
  classical
  have hP_prime : P.IsPrime := hP.1.1
  let R := MvPolynomial (Fin n) K; let I : Ideal R := Ideal.ofList (List.ofFn g)
  let Q := R ⧸ P; let L := FractionRing Q
  let φ : R →ₐ[K] L := (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K P)
  have halg_RL : ∀ p : R, algebraMap R L p = φ p := fun _ ↦ rfl
  have hφ_ker : ∀ p : R, φ p = 0 ↔ p ∈ P := fun p ↦ by
    change algebraMap Q L (Ideal.Quotient.mk P p) = 0 ↔ p ∈ P
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q L), Ideal.Quotient.eq_zero_iff_mem]
  have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  have hI_eq_inf : I = ⨅ P' ∈ hfin.toFinset, P' := by
    conv_lhs => rw [show I = I.radical from hrad.radical.symm, ← Ideal.sInf_minimalPrimes]
    rw [sInf_eq_iInf]; exact iInf_congr fun P' ↦ iInf_congr_Prop hfin.mem_toFinset.symm fun _ ↦ rfl
  obtain ⟨u, hu_other, hu_notP⟩ := MvPolynomial.exists_mem_other_minimalPrimes_notMem hP hfin
  have hu_mul : ∀ p ∈ P, u * p ∈ I := fun p hp ↦ by
    rw [hI_eq_inf]; simp only [Ideal.mem_iInf]; intro P' hP'S
    by_cases hEq : P' = P
    · rw [hEq]; exact Ideal.mul_mem_left P u hp
    · exact Ideal.mul_mem_right p P' (hu_other P' (Finset.mem_erase.mpr ⟨hEq, hP'S⟩))
  let JL : Matrix (Fin s) (Fin n) L := Matrix.of fun i j ↦ φ (pderiv j (g i))
  obtain ⟨t, η, hη_inj, hη_int⟩ := exists_integral_inj_algHom_of_fg K Q
  have ht_eq : s + t = n := by
    have hdim_Q : ringKrullDim Q = (t : WithBot ℕ∞) := by
      simpa [Nat.card_eq_fintype_card] using
        TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial η.toRingHom hη_inj hη_int
    have hadd := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
    rw [hP_ht, hdim_Q, ringKrullDim_mvPoly_fin K n] at hadd; exact_mod_cast hadd
  choose z hz using fun l : Fin t ↦ Ideal.Quotient.mk_surjective (η (X l))
  let Ψ : LinearMap.ker JL.mulVecLin →ₗ[L] (Fin t → L) :=
    { toFun := fun v l ↦ ∑ j : Fin n, φ (pderiv j (z l)) * v.val j
      map_add' := fun v w ↦ by ext l; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext l; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv_ker
    let Dv : Derivation K R L := dirDerivation (K := K) v.val
    have hv_zero : ∀ l : Fin t, Dv (z l) = 0 := fun l ↦ congr_fun (LinearMap.mem_ker.mp hv_ker) l
    have hDv_I : ∀ p ∈ I, Dv p = 0 := fun p hp ↦ (Submodule.span_induction
      (p := fun p _ ↦ p ∈ P ∧ Dv p = 0)
      (fun _ hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact ⟨hP.1.2 (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)),
          congr_fun (LinearMap.mem_ker.mp v.property) i⟩)
      ⟨P.zero_mem, map_zero Dv⟩
      (fun _ _ _ _ hx hy ↦ ⟨P.add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩)
      (fun r x _ hx ↦ ⟨Ideal.mul_mem_left P r hx.1, by
        rw [smul_eq_mul, Dv.leibniz, hx.2, smul_zero, zero_add, Algebra.smul_def, halg_RL,
          (hφ_ker x).mpr hx.1, zero_mul]⟩) hp).2
    have hDv_P : ∀ p ∈ P, Dv p = 0 := fun p hp ↦ by
      have h0 : Dv (u * p) = 0 := hDv_I (u * p) (hu_mul p hp)
      rw [Dv.leibniz, Algebra.smul_def, Algebra.smul_def, halg_RL, halg_RL,
        (hφ_ker p).mpr hp, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left fun hu0 ↦ hu_notP ((hφ_ker u).mp hu0)
    let DL : Derivation K L L := (Derivation.liftQuotient P Dv hDv_P).extendOfIsLocalization
      (nonZeroDivisors Q)
    have hDL_mk : ∀ p : R, DL (φ p) = Dv p := fun p ↦ by
      change DL (algebraMap Q L (Ideal.Quotient.mk P p)) = Dv p
      rw [Derivation.extendOfIsLocalization_algebraMap, Derivation.liftQuotient_mk]
    have hDL_η : ∀ h : MvPolynomial (Fin t) K, DL (algebraMap Q L (η h)) = 0 := fun h ↦ by
      induction h using MvPolynomial.induction_on with
      | C c =>
        rw [show algebraMap Q L (η (C c)) = algebraMap K L c by
          rw [← MvPolynomial.algebraMap_eq, η.commutes, ← IsScalarTower.algebraMap_apply K Q L],
          Derivation.map_algebraMap]
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_zero]
      | mul_X p l hp =>
        rw [map_mul, map_mul, DL.leibniz, hp, smul_zero, add_zero,
          show DL (algebraMap Q L (η (X l))) = 0 by
            rw [← hz l]; exact (hDL_mk (z l)).trans (hv_zero l), smul_zero]
    let fη : MvPolynomial (Fin t) K →ₐ[K] L := (IsScalarTower.toAlgHom K Q L).comp η
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    apply Subtype.ext; ext j
    have halg_j : IsAlgebraic (↥fη.range) (φ (X j)) := by
      obtain ⟨p, hp_monic, hp_eval⟩ := hη_int (Ideal.Quotient.mk P (X j))
      refine ⟨p.map fη.rangeRestrict.toRingHom, (hp_monic.map _).ne_zero, ?_⟩
      change Polynomial.eval₂ (algebraMap (↥fη.range) L) (φ (X j))
        (p.map fη.rangeRestrict.toRingHom) = 0
      rw [Polynomial.eval₂_map, show (algebraMap (↥fη.range) L).comp fη.rangeRestrict.toRingHom =
        (algebraMap Q L).comp η.toRingHom from RingHom.ext fun _ ↦ rfl]
      exact (Polynomial.hom_eval₂ p η.toRingHom (algebraMap Q L)
        (Ideal.Quotient.mk P (X j))).symm.trans (by rw [hp_eval, map_zero])
    have hDv_Xj : Dv (X j) = v.val j := by
      rw [show Dv (X j) = dirDerivation (K := K) v.val (X j) from rfl, dirDerivation_apply,
        Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [pderiv_X, Pi.single_eq_of_ne hj'.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp
    exact hDv_Xj.symm.trans ((hDL_mk (X j)).symm.trans
      (DL.apply_eq_zero_of_isAlgebraic (B := fη.range) (fun _ ⟨h, hh⟩ ↦ hh ▸ hDL_η h) halg_j))
  have hker_le : Module.finrank L (LinearMap.ker JL.mulVecLin) ≤ t := by
    simpa [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hΨ_inj
  have hrank_add : JL.rank + Module.finrank L (LinearMap.ker JL.mulVecLin) = n := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_pi, Fintype.card_fin]
  obtain ⟨col, hdet_id⟩ := det_submatrix_id_ne_zero_of_rank_ge JL (by omega)
  refine ⟨col, fun hmem ↦ hdet_id ?_⟩
  have hφ_det : φ (jacobianMinor g col) = (JL.submatrix id col)ᵀ.det := by
    change φ.toRingHom (jacobianMinor g col) = _; rw [jacobianMinor_def, RingHom.map_det]; rfl
  rw [← Matrix.det_transpose, ← hφ_det]; exact (hφ_ker _).mpr hmem

end GenericJacobianSmoothness

/-! ### 3. Bertini / Thom–Sard pencil slicing and iterated perturbation -/

section BertiniMain

private lemma isHomogeneous_ofList {K : Type*} [Field K] {n : ℕ}
    {rs : List (MvPolynomial (Fin (n + 1)) K)}
    (hrs : ∀ r ∈ rs, ∃ d : ℕ, r.IsHomogeneous d) :
    Ideal.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) (Ideal.ofList rs) :=
  Ideal.homogeneous_span _ _ fun r hr ↦ hrs r hr

private lemma map_ofList_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (rs : List R) :
    (Ideal.ofList rs).map φ = Ideal.ofList (rs.map φ) := by
  rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext y; simp

private lemma height_ofList_of_isRegular {K : Type*} [Field K] {n : ℕ}
    {rs : List (MvPolynomial (Fin (n + 1)) K)}
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) rs) :
    (Ideal.ofList rs).height = rs.length :=
  (TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_isRegular hreg).height_eq fun htop ↦
    hreg.top_ne_smul (by rw [Ideal.smul_eq_mul, Ideal.mul_top, htop])

private lemma one_le_deg_of_isRegular {K : Type*} [Field K] {n : ℕ}
    {rs : List (MvPolynomial (Fin (n + 1)) K)}
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) rs)
    {r : MvPolynomial (Fin (n + 1)) K} (hr : r ∈ rs) {d : ℕ} (hd : r.IsHomogeneous d) :
    1 ≤ d := by
  let T := MvPolynomial (Fin (n + 1)) K
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  obtain ⟨c, rfl⟩ : ∃ c : K, r = C c := by
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hd
    exact ⟨r.coeff 0, hd⟩
  by_cases hc : c = 0
  · subst hc; rw [map_zero] at hr
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hr
    have hreg0 : IsSMulRegular (T ⧸ (Ideal.ofList u • (⊤ : Submodule T T))) (0 : T) :=
      ((isWeaklyRegular_cons_iff _ 0 v).mp
        ((isWeaklyRegular_append_iff _ u (0 :: v)).mp hreg.toIsWeaklyRegular).2).1
    have htop_ne : (⊤ : Submodule T T) ≠ Ideal.ofList u • ⊤ := fun heq ↦
      hreg.top_ne_smul (top_unique (heq.le.trans (Submodule.smul_mono_left
        (Ideal.span_mono fun _ hx ↦ List.mem_append_left _ hx)))).symm
    have : Nontrivial (T ⧸ (Ideal.ofList u • (⊤ : Submodule T T))) :=
      Submodule.Quotient.nontrivial_iff.mpr htop_ne.symm
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (T ⧸ (Ideal.ofList u • (⊤ : Submodule T T)))
    exact hxy (hreg0 (by simp))
  · exact hreg.top_ne_smul (by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.eq_top_of_isUnit_mem (Ideal.ofList rs)
        (Ideal.subset_span hr) (IsUnit.map C (isUnit_iff_ne_zero.mpr hc))])

/-- If a homogeneous ideal `I` of `K[X_0, ..., X_n]` equals `Ideal.ofList rs` and `rs ++ [q]` is a
regular sequence with `q` homogeneous of positive degree `e ≥ 1`, then `I` is saturated. -/
theorem isSaturated_of_isRegular_snoc {K : Type*} [Field K] {n : ℕ}
    {I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)}
    {rs : List (MvPolynomial (Fin (n + 1)) K)} {q : MvPolynomial (Fin (n + 1)) K} {e : ℕ}
    (hI : I.toIdeal = Ideal.ofList rs) (hq : q.IsHomogeneous e) (he : 1 ≤ e)
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (rs ++ [q])) :
    I.IsSaturated := by
  let T := MvPolynomial (Fin (n + 1)) K
  intro x hx
  have hq_irr : q ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    change ((_root_.DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) q 0 :
      homogeneousSubmodule (Fin (n + 1)) K 0) : T) = 0
    erw [decomposition.decompose'_apply]
    rw [homogeneousComponent_of_mem hq]
    simp [show 0 ≠ e by omega]
  have hreg_q : IsSMulRegular (T ⧸ (Ideal.ofList rs • (⊤ : Submodule T T))) q :=
    (isWeaklyRegular_singleton_iff _ q).mp
      ((isWeaklyRegular_append_iff _ rs [q]).mp hreg.toIsWeaklyRegular).2
  have hsmul : (Ideal.ofList rs • (⊤ : Submodule T T)) = Ideal.ofList rs := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hx0 := hreg_q (show q • (Submodule.Quotient.mk x :
      T ⧸ (Ideal.ofList rs • (⊤ : Submodule T T))) = q • 0 by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hsmul]
    exact hI ▸ hx q hq_irr)
  rw [Submodule.Quotient.mk_eq_zero, hsmul] at hx0
  change x ∈ I.toIdeal; rwa [hI]

private lemma ofList_append_singleton_eq_span_snoc {R : Type*} [CommRing R] {s : ℕ}
    (g : Fin s → R) (h : R) :
    Ideal.ofList (List.ofFn g ++ [h]) = Ideal.span (Set.range (Fin.snoc g h)) := by
  rw [Ideal.ofList]; congr 1; ext x
  simp only [List.mem_append, List.mem_ofFn, List.mem_singleton, Set.mem_range]
  refine ⟨fun h' ↦ h'.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by rw [Fin.snoc_castSucc, hi]⟩)
      (fun hx ↦ ⟨Fin.last s, by rw [Fin.snoc_last, hx]⟩),
    fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (Or.inr (by rw [Fin.snoc_last]))
      (fun j ↦ Or.inl ⟨j, by rw [Fin.snoc_castSucc]⟩) i⟩

private lemma pderiv_inr_rename_inl {K : Type*} [CommSemiring K] {n : ℕ}
    (m : Fin (n + 1)) (p : MvPolynomial (Fin n) K) :
    pderiv (Sum.inr m) (rename (Sum.inl : Fin n → Fin n ⊕ Fin (n + 1)) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X p j hp => simp [map_mul, Derivation.leibniz, hp, pderiv_X]

private lemma extend_derivation_of_mvPoly_integral
    {K F L : Type*} [Field K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] {t : ℕ}
    (D_F : Derivation K F F) (η : MvPolynomial (Fin t) F →ₐ[F] L) (hη : Function.Injective η)
    (hint : ∀ x : L,
      letI : Algebra (FractionRing (MvPolynomial (Fin t) F)) L :=
        (IsFractionRing.lift hη).toAlgebra
      IsIntegral (FractionRing (MvPolynomial (Fin t) F)) x) :
    ∃ D : Derivation K L L, ∀ y : F, D (algebraMap F L y) = algebraMap F L (D_F y) := by
  let Rt := MvPolynomial (Fin t) F; let E := FractionRing Rt
  let ι_EL : E →+* L := IsFractionRing.lift hη
  let _ : Algebra E L := ι_EL.toAlgebra; let _ : Algebra Rt L := η.toRingHom.toAlgebra
  have hEL : ∀ r : Rt, algebraMap E L (algebraMap Rt E r) = algebraMap Rt L r :=
    IsLocalization.lift_eq _
  have : IsScalarTower Rt E L := IsScalarTower.of_algebraMap_eq fun r ↦ (hEL r).symm
  have : IsScalarTower K Rt L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K L c = η (algebraMap K Rt c)
    rw [IsScalarTower.algebraMap_apply K F Rt, η.commutes, ← IsScalarTower.algebraMap_apply K F L]
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K Rt E, hEL, IsScalarTower.algebraMap_apply K Rt L]
  have : Algebra.IsIntegral E L := ⟨hint⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsSeparable E L := Algebra.IsSeparable.of_integral E L
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  let gF : F →ₐ[K] TrivSqZeroExt L L :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift K F L ((Algebra.linearMap F L).compDer D_F)).val
  let gRt : Rt →ₐ[K] TrivSqZeroExt L L :=
    { eval₂Hom gF.toRingHom (fun u ↦ TrivSqZeroExt.inl (η (X u))) with
      commutes' := fun c ↦ by
        change eval₂Hom gF.toRingHom _ (C (algebraMap K F c)) = _
        rw [eval₂Hom_C]; exact gF.commutes c }
  have hfst : (TrivSqZeroExt.fstHom K L L).comp gRt = IsScalarTower.toAlgHom K Rt L := by
    apply AlgHom.toRingHom_injective; apply MvPolynomial.ringHom_ext
    · intro y
      change (eval₂Hom gF.toRingHom _ (C y)).fst = η (C y)
      rw [eval₂Hom_C, ← MvPolynomial.algebraMap_eq, η.commutes]
      exact AlgHom.congr_fun
        (TauCeti.derivationToTrivSqZeroExtEquivLift K F L
          ((Algebra.linearMap F L).compDer D_F)).prop y
    · intro u; change (eval₂Hom gF.toRingHom _ (X u)).fst = η (X u); rw [eval₂Hom_X']; rfl
  let D_Rt : Derivation K Rt L :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift K Rt L).symm ⟨gRt, hfst⟩
  let D_E : Derivation K E L := D_Rt.extendOfIsLocalization (nonZeroDivisors Rt)
  refine ⟨D_E.extendOfFormallyEtale L, fun y ↦ ?_⟩
  have hy : algebraMap F L y = algebraMap E L (algebraMap Rt E (C y)) := by
    rw [hEL]; change algebraMap F L y = η (C y); rw [← MvPolynomial.algebraMap_eq, η.commutes]
  rw [hy, Derivation.extendOfFormallyEtale_algebraMap, Derivation.extendOfIsLocalization_algebraMap,
    TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply]
  change (eval₂Hom gF.toRingHom _ (C y)).snd = algebraMap F L (D_F y)
  rw [eval₂Hom_C]
  exact TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd ((Algebra.linearMap F L).compDer D_F) y

private lemma exists_derivation_pderiv_inr_of_comap_eq_bot
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (m : Fin (n + 1))
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin (n + 1)) K)} [P.IsPrime]
    (hbot : P.comap (rename (Sum.inr : Fin (n + 1) → Fin n ⊕ Fin (n + 1))).toRingHom = ⊥) :
    let Q := MvPolynomial (Fin n ⊕ Fin (n + 1)) K ⧸ P
    let L := FractionRing Q
    let φ : MvPolynomial (Fin n ⊕ Fin (n + 1)) K →ₐ[K] L :=
      (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K P)
    ∃ D : Derivation K L L, ∀ l : Fin (n + 1), D (φ (X (Sum.inr l))) = if l = m then 1 else 0 := by
  classical
  intro Q L φ
  let S := MvPolynomial (Fin n ⊕ Fin (n + 1)) K
  let Aa := MvPolynomial (Fin (n + 1)) K; let F := FractionRing Aa
  let ι_AaQ : Aa →+* Q := (Ideal.Quotient.mk P).comp (rename Sum.inr).toRingHom
  have hι_AaQ_inj : Function.Injective ι_AaQ :=
    (RingHom.injective_iff_ker_eq_bot _).mpr <| eq_bot_iff.mpr fun a ha ↦
      hbot ▸ (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp ha
  let ι_FL : F →+* L := IsFractionRing.map (A := Aa) (K := F) (B := Q) (L := L) hι_AaQ_inj
  have hι_FL_eq : ∀ a : Aa, ι_FL (algebraMap Aa F a) = φ (rename Sum.inr a) :=
    IsLocalization.map_eq _
  let _ : Algebra F L := ι_FL.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change φ (C c) = ι_FL (algebraMap Aa F (C c)); rw [hι_FL_eq, rename_C]
  let B : Subalgebra F L := Algebra.adjoin F (Set.range fun j : Fin n ↦ φ (X (Sum.inl j)))
  have : Algebra.FiniteType F B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨t, ηB, hηB_inj, hηB_int⟩ := exists_integral_inj_algHom_of_fg F B
  let η : MvPolynomial (Fin t) F →ₐ[F] L := B.val.comp ηB
  have hη_inj : Function.Injective η := Subtype.val_injective.comp hηB_inj
  let D_F : Derivation K F F :=
    ((Algebra.linearMap Aa F).compDer (pderiv m)).extendOfIsLocalization (nonZeroDivisors Aa)
  obtain ⟨D, hD⟩ := extend_derivation_of_mvPoly_integral D_F η hη_inj (fun x ↦ by
    let Rt := MvPolynomial (Fin t) F; let E := FractionRing Rt
    let ι_EL : E →+* L := IsFractionRing.lift hη_inj
    let _ : Algebra E L := ι_EL.toAlgebra
    have hEL : ∀ r : Rt, ι_EL (algebraMap Rt E r) = η r := IsLocalization.lift_eq _
    have hint_φ : ∀ p : S, IsIntegral E (φ p) := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [show φ (C c) = algebraMap E L (algebraMap Rt E (C (algebraMap K F c))) by
          change φ (C c) = ι_EL _; rw [hEL, ← MvPolynomial.algebraMap_eq (R := F) (σ := Fin t),
            η.commutes, ← IsScalarTower.algebraMap_apply K F L, ← MvPolynomial.algebraMap_eq,
            φ.commutes]]
        exact isIntegral_algebraMap
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add h₂
      | mul_X p idx hp =>
        rw [map_mul]; refine hp.mul ?_
        cases idx with
        | inr l =>
          rw [show φ (X (Sum.inr l)) =
              algebraMap E L (algebraMap Rt E (C (algebraMap Aa F (X l)))) by
            change φ (X (Sum.inr l)) = ι_EL _; rw [hEL, ← MvPolynomial.algebraMap_eq, η.commutes]
            change φ (X (Sum.inr l)) = ι_FL (algebraMap Aa F (X l)); rw [hι_FL_eq, rename_X]]
          exact isIntegral_algebraMap
        | inl j =>
          obtain ⟨q, hq_monic, hq_eval⟩ :=
            hηB_int ⟨φ (X (Sum.inl j)), Algebra.subset_adjoin ⟨j, rfl⟩⟩
          refine ⟨q.map (algebraMap Rt E), hq_monic.map _, ?_⟩
          change Polynomial.eval₂ ι_EL (φ (X (Sum.inl j))) (q.map (algebraMap Rt E)) = 0
          rw [Polynomial.eval₂_map, show ι_EL.comp (algebraMap Rt E) =
            B.val.toRingHom.comp ηB.toRingHom from RingHom.ext hEL]
          exact (Polynomial.hom_eval₂ q ηB.toRingHom B.val.toRingHom
            ⟨φ (X (Sum.inl j)), Algebra.subset_adjoin ⟨j, rfl⟩⟩).symm.trans
            (by rw [hq_eval, map_zero])
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Q) x
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← isAlgebraic_iff_isIntegral, div_eq_mul_inv]
    exact (hint_φ pa).isAlgebraic.mul (hint_φ pb).isAlgebraic.inv)
  refine ⟨D, fun l ↦ ?_⟩
  rw [show φ (X (Sum.inr l)) = algebraMap F L (algebraMap Aa F (X l)) by
      change φ (X (Sum.inr l)) = ι_FL (algebraMap Aa F (X l)); rw [hι_FL_eq, rename_X],
    hD, Derivation.extendOfIsLocalization_algebraMap]
  change algebraMap F L (algebraMap Aa F (pderiv m (X l))) = _
  rw [pderiv_X]; by_cases hlm : l = m <;> simp [hlm]

private lemma exists_ne_zero_bertini_jacobianMinor
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n s : ℕ}
    (m : Fin (n + 1)) (gm : Fin s → MvPolynomial (Fin n) K) (fm qm : MvPolynomial (Fin n) K)
    (k : ℕ) (col : Fin s ↪ Fin n) :
    let ψDeh (a : Fin (n + 1) → K) : MvPolynomial (Fin n) K :=
      C (a m) + ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k
    ∃ h : MvPolynomial (Fin (n + 1)) K, h ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a h ≠ 0 →
        ∀ x : Fin n → K, eval x (jacobianMinor gm col) ≠ 0 → eval x qm ≠ 0 →
          (∀ j : Fin s, eval x (gm j) = 0) → eval x (fm - ψDeh a * qm) = 0 →
          ∃ col' : Fin (s + 1) ↪ Fin n,
            eval x (jacobianMinor (Fin.snoc gm (fm - ψDeh a * qm)) col') ≠ 0 := by
  classical
  intro ψDeh
  let S := MvPolynomial (Fin n ⊕ Fin (n + 1)) K
  let ψParam : S := X (Sum.inr m) + ∑ j : Fin n, X (Sum.inr (m.succAbove j)) * X (Sum.inl j) ^ k
  let Φm : Fin (s + 1) → S :=
    Fin.snoc (fun j ↦ rename Sum.inl (gm j)) (rename Sum.inl fm - ψParam * rename Sum.inl qm)
  let minorOf (c : Fin (s + 1) ↪ Fin n) : S :=
    (Matrix.of fun i j ↦ pderiv (Sum.inl (c j)) (Φm i)).det
  let Icrit : Ideal S := Ideal.span (Set.range Φm) ⊔ Ideal.span (Set.range minorOf)
  let g0 : S := rename Sum.inl (jacobianMinor gm col * qm)
  have hg0_mul : g0 = rename Sum.inl (jacobianMinor gm col) * rename Sum.inl qm := map_mul _ _ _
  have hcomap_ne_bot : ∀ P : Ideal S, P.IsPrime → Icrit ≤ P → g0 ∉ P →
      P.comap (rename Sum.inr).toRingHom ≠ ⊥ := by
    intro P hP_prime hIP hg0 hbot
    let Q := S ⧸ P; let L := FractionRing Q
    let φ : S →ₐ[K] L := (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K P)
    have hφ_ker : ∀ p : S, φ p = 0 ↔ p ∈ P := fun p ↦ by
      change algebraMap Q L (Ideal.Quotient.mk P p) = 0 ↔ p ∈ P
      rw [map_eq_zero_iff _ (IsFractionRing.injective Q L), Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨D_L, hDL_inr⟩ := exists_derivation_pderiv_inr_of_comap_eq_bot m hbot
    have hDL_inr : ∀ l : Fin (n + 1), D_L (φ (X (Sum.inr l))) = if l = m then 1 else 0 := hDL_inr
    let D₁ : Derivation K S L :=
      { toFun := fun p ↦ D_L (φ p), map_add' := fun _ _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ by simp, map_one_eq_zero' := by simp
        leibniz' := fun p q ↦ by simp [map_mul, D_L.leibniz, Algebra.smul_def]; rfl }
    have hD₁_eq : D₁ = dirDerivation (K := K) (fun i ↦ D_L (φ (X i))) :=
      MvPolynomial.derivation_ext fun i ↦ by
        rw [dirDerivation_apply, Finset.sum_eq_single i (fun j _ hj ↦ by
          simp [pderiv_X, Pi.single_eq_of_ne hj.symm]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
        simp [D₁]
    have hDL_eval : ∀ p : S, D_L (φ p) =
        ∑ j : Fin n, φ (pderiv (Sum.inl j) p) * D_L (φ (X (Sum.inl j))) +
          φ (pderiv (Sum.inr m) p) := fun p ↦ by
      have h : D_L (φ p) = ∑ i : Fin n ⊕ Fin (n + 1), φ (pderiv i p) * D_L (φ (X i)) :=
        congrArg (fun d : Derivation K S L ↦ d p) hD₁_eq
      rw [h, Fintype.sum_sum_type]; congr 1; simp [hDL_inr]
    let M : Matrix (Fin (s + 1)) (Fin n) L := Matrix.of fun i j ↦ φ (pderiv (Sum.inl j) (Φm i))
    have hM_not_li : ¬ LinearIndependent L M.row := by
      rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]; push Not; intro c
      have hdet : (M.submatrix id c).det = φ (minorOf c) := by
        change _ = φ.toRingHom (minorOf c); rw [RingHom.map_det]; rfl
      rw [hdet, hφ_ker]; exact hIP (Ideal.mem_sup_right (Ideal.subset_span ⟨c, rfl⟩))
    obtain ⟨w, hw_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hM_not_li
    have hrow_v : ∀ i : Fin (s + 1),
        ∑ j : Fin n, M i j * D_L (φ (X (Sum.inl j))) = - φ (pderiv (Sum.inr m) (Φm i)) := fun i ↦
      eq_neg_of_add_eq_zero_left <| (hDL_eval (Φm i)).symm.trans <| by
        rw [(hφ_ker _).mpr (hIP (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))), map_zero]
    have hpd_last : pderiv (Sum.inr m) (Φm (Fin.last s)) = - rename Sum.inl qm := by
      simp only [Φm, Fin.snoc_last, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_inr_rename_inl]
      have hψ1 : pderiv (Sum.inr m) ψParam = 1 := by
        simp only [ψParam, map_add, pderiv_X_self, map_sum, Derivation.leibniz, smul_eq_mul]
        rw [Finset.sum_eq_zero fun j _ ↦ by
          rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne (by simp), pderiv_X,
            Pi.single_eq_of_ne (by simp [Fin.succAbove_ne])]; simp, add_zero]
      rw [hψ1, mul_zero, zero_add, mul_one, zero_sub]
    have hdot : ∑ i : Fin (s + 1), w i * (- φ (pderiv (Sum.inr m) (Φm i))) = 0 := by
      calc ∑ i, w i * (- φ (pderiv (Sum.inr m) (Φm i)))
          = ∑ i, w i * ∑ j : Fin n, M i j * D_L (φ (X (Sum.inl j))) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hrow_v]
        _ = ∑ j : Fin n, (∑ i, w i * M i j) * D_L (φ (X (Sum.inl j))) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
            have hj := congr_fun hw_sum j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
              Pi.zero_apply] at hj
            rw [hj, zero_mul]
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ ↦ by
      simp [Φm, Fin.snoc_castSucc, pderiv_inr_rename_inl], zero_add, hpd_last, map_neg,
      neg_neg] at hdot
    have hw_last : w (Fin.last s) = 0 :=
      (mul_eq_zero.mp hdot).resolve_right fun hq0 ↦
        hg0 (hg0_mul ▸ Ideal.mul_mem_left P _ ((hφ_ker _).mp hq0))
    let J₀ : Matrix (Fin s) (Fin s) L := Matrix.of fun i j ↦ M i.castSucc (col j)
    have hJ₀_det : J₀.det ≠ 0 := by
      have hdet : J₀.det = φ (rename Sum.inl (jacobianMinor gm col)) := by
        rw [← Matrix.det_transpose, jacobianMinor_def]
        change _ = (φ.comp (rename Sum.inl)).toRingHom (Matrix.of _).det
        rw [RingHom.map_det]; congr 1; ext i j
        simp only [Matrix.transpose_apply, J₀, Matrix.of_apply, M, Φm, Fin.snoc_castSucc,
          RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply]
        rw [pderiv_rename Sum.inl_injective (col i) (gm j)]
      rw [hdet]; intro h0; exact hg0 (hg0_mul ▸ Ideal.mul_mem_right _ P ((hφ_ker _).mp h0))
    have hvec : (fun i : Fin s ↦ w i.castSucc) ᵥ* J₀ = 0 := by
      ext j; have hj := congr_fun hw_sum (col j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply,
        Fin.sum_univ_castSucc, hw_last, zero_mul, add_zero] at hj
      exact hj
    have hw_cast : ∀ i : Fin s, w i.castSucc = 0 := fun i ↦ by
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv J₀ (isUnit_iff_ne_zero.mpr hJ₀_det)] using
        congr_fun (congrArg (· ᵥ* J₀⁻¹) hvec) i
    exact hi₀ (Fin.lastCases hw_last hw_cast i₀)
  have hfin : Icrit.minimalPrimes.Finite := Icrit.finite_minimalPrimes_of_isNoetherianRing
  let S_min : Finset (Ideal S) := hfin.toFinset.filter fun P ↦ g0 ∉ P
  choose hP hhP_ne hhP_mem using (fun P hPS ↦ by
    have hP_min : P ∈ Icrit.minimalPrimes := hfin.mem_toFinset.mp (Finset.mem_filter.mp hPS).1
    obtain ⟨hP, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (hcomap_ne_bot P hP_min.1.1 hP_min.1.2 (Finset.mem_filter.mp hPS).2)
    exact ⟨hP, hne, hmem⟩ : ∀ P ∈ S_min, ∃ hP : MvPolynomial (Fin (n + 1)) K,
      hP ≠ 0 ∧ rename Sum.inr hP ∈ P)
  let h : MvPolynomial (Fin (n + 1)) K := ∏ P ∈ S_min.attach, hP P.val P.property
  refine ⟨h, Finset.prod_ne_zero_iff.mpr fun P _ ↦ hhP_ne P.val P.property,
    fun a ha x hxM hxq hgx hfx ↦ ?_⟩
  by_contra hall; push Not at hall
  have haeval_inl : ∀ p : MvPolynomial (Fin n) K,
      aeval (Sum.elim X (C ∘ a)) (rename Sum.inl p) = p := fun p ↦ by
    rw [aeval_rename, show Sum.elim X (C ∘ a) ∘ Sum.inl = X from rfl, aeval_X_left_apply]
  have hΦm_aeval : ∀ i : Fin (s + 1), aeval (Sum.elim X (C ∘ a)) (Φm i) =
      Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) K) gm (fm - ψDeh a * qm) i := fun i ↦
    Fin.lastCases (by simp [Φm, haeval_inl, ψParam, ψDeh])
      (fun j ↦ by simp [Φm, haeval_inl]) i
  have hI_le : Icrit ≤ vanishingIdeal K {Sum.elim x a} := sup_le
    (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ by
      rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff, aeval_eq_eval,
        ← eval_aeval_sumElim_X_C, hΦm_aeval i]
      exact Fin.lastCases (by simpa using hfx) (fun j ↦ by simpa using hgx j) i)
    (Ideal.span_le.mpr fun _ ⟨c, hc⟩ ↦ hc ▸ by
      rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
      have hdet : eval (Sum.elim x a) (minorOf c) =
          eval x (jacobianMinor (Fin.snoc gm (fm - ψDeh a * qm)) c) := by
        rw [show eval (Sum.elim x a) (minorOf c) =
          (Matrix.of fun i j ↦ eval (Sum.elim x a) (pderiv (Sum.inl (c j)) (Φm i))).det by
            simp only [minorOf, RingHom.map_det]; rfl, ← Matrix.det_transpose]
        rw [jacobianMinor_def, RingHom.map_det]; congr 1; ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, ← eval_aeval_sumElim_X_C, aeval_sumElim_X_C_pderiv_inl, hΦm_aeval]
      rw [hdet]; exact hall c)
  obtain ⟨P, hP_min, hP_le⟩ := Ideal.exists_minimalPrimes_le hI_le
  have hg_not_P : g0 ∉ P := fun hgP ↦ mul_ne_zero hxM hxq <| by
    have h0 := hP_le hgP
    rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_rename] at h0
    simpa [Function.comp_def] using h0
  have hP_S : P ∈ S_min := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hP_min, hg_not_P⟩
  have hhP_eval : eval a (hP P hP_S) = 0 := by
    have hmem := hP_le (hhP_mem P hP_S)
    rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_rename] at hmem
    simpa [Function.comp_def] using hmem
  exact ha (by
    simp only [h, map_prod]; exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨P, hP_S⟩) hhP_eval)

private lemma exists_bertini_prime_avoid_poly
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n s : ℕ}
    (m : Fin (n + 1)) (gm : Fin s → MvPolynomial (Fin n) K) (fm qm : MvPolynomial (Fin n) K)
    (k : ℕ) {P0 : Ideal (MvPolynomial (Fin n) K)} (col : Fin s ↪ Fin n) :
    let ψDeh (a : Fin (n + 1) → K) : MvPolynomial (Fin n) K :=
      C (a m) + ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k
    ∃ H : MvPolynomial (Fin (n + 1)) K, H ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a H ≠ 0 →
        (∀ Q ∈ (P0 ⊔ Ideal.span {jacobianMinor gm col}).minimalPrimes, qm ∉ Q →
          fm - ψDeh a * qm ∉ Q) ∧
        (∀ x : Fin n → K, eval x (jacobianMinor gm col) ≠ 0 → eval x qm ≠ 0 →
          (∀ j : Fin s, eval x (gm j) = 0) → eval x (fm - ψDeh a * qm) = 0 →
          ∃ col' : Fin (s + 1) ↪ Fin n,
            eval x (jacobianMinor (Fin.snoc gm (fm - ψDeh a * qm)) col') ≠ 0) := by
  classical
  intro ψDeh
  let Tm := MvPolynomial (Fin n) K; let MP0 : Tm := jacobianMinor gm col
  let B0 : Ideal Tm := P0 ⊔ Ideal.span {MP0}
  have hfin_Q : B0.minimalPrimes.Finite := B0.finite_minimalPrimes_of_isNoetherianRing
  let SQ : Finset (Ideal Tm) := hfin_Q.toFinset.filter fun Q ↦ qm ∉ Q
  choose hQ hhQ_ne hhQ_ok using (fun Q hQS ↦ by
    have : Q.IsPrime := (hfin_Q.mem_toFinset.mp (Finset.mem_filter.mp hQS).1).1.1
    have hqm_van : qm ∉ vanishingIdeal K (zeroLocus K Q) := by
      rw [IsPrime.vanishingIdeal_zeroLocus Q]; exact (Finset.mem_filter.mp hQS).2
    rw [mem_vanishingIdeal_iff] at hqm_van; push Not at hqm_van
    obtain ⟨xQ, hxQ_Q, hxQ_qm⟩ := hqm_van
    simp only [aeval_eq_eval] at hxQ_qm
    let hQ : MvPolynomial (Fin (n + 1)) K :=
      C (eval xQ fm) - (X m + ∑ j : Fin n, X (m.succAbove j) * C (xQ j ^ k)) * C (eval xQ qm)
    have hhQ_ne : hQ ≠ 0 := fun h0 ↦ by
      have h00 : eval xQ fm = 0 := by simpa [hQ] using congrArg (eval 0) h0
      exact hxQ_qm (by simpa [hQ, h00] using congrArg (eval (Pi.single m 1)) h0)
    exact ⟨hQ, hhQ_ne, fun a ha hmem ↦ ha <|
      (show eval a hQ = eval xQ (fm - ψDeh a * qm) by simp [hQ, ψDeh, mul_comm]).trans
        (by simpa [aeval_eq_eval] using hxQ_Q _ hmem)⟩ :
    ∀ Q ∈ SQ, ∃ hQ : MvPolynomial (Fin (n + 1)) K, hQ ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a hQ ≠ 0 → fm - ψDeh a * qm ∉ Q)
  obtain ⟨hTS, hhTS_ne, hhTS_ok⟩ := exists_ne_zero_bertini_jacobianMinor m gm fm qm k col
  refine ⟨hTS * ∏ Q ∈ SQ.attach, hQ Q.val Q.property,
    mul_ne_zero hhTS_ne (Finset.prod_ne_zero_iff.mpr fun Q _ ↦ hhQ_ne Q.val Q.property), fun a ha
        ↦ ?_⟩
  simp only [map_mul, map_prod] at ha
  refine ⟨fun Q hQmin hqm_notQ ↦ ?_, hhTS_ok a (left_ne_zero_of_mul ha)⟩
  have hQS : Q ∈ SQ := Finset.mem_filter.mpr ⟨hfin_Q.mem_toFinset.mpr hQmin, hqm_notQ⟩
  exact hhQ_ok Q hQS a fun h0 ↦
    ha (by rw [Finset.prod_eq_zero (Finset.mem_attach SQ ⟨Q, hQS⟩) h0, mul_zero])

private lemma isRadical_dehomog_of_bertini_good
    {K : Type*} [Field K] [IsAlgClosed K] {n s : ℕ}
    (gm : Fin s → MvPolynomial (Fin n) K) (fm qm ψDeh : MvPolynomial (Fin n) K)
    (hIgm_unm : (Ideal.ofList (List.ofFn gm)).IsHeightUnmixed s)
    (hfin_P0 : (Ideal.ofList (List.ofFn gm)).minimalPrimes.Finite)
    (colP0 : ∀ P0 ∈ hfin_P0.toFinset, Fin s ↪ Fin n)
    (hcolP0 : ∀ P0 (h : P0 ∈ hfin_P0.toFinset), jacobianMinor gm (colP0 P0 h) ∉ P0)
    (hgood : ∀ P0 (h : P0 ∈ hfin_P0.toFinset),
      (∀ Q ∈ (P0 ⊔ Ideal.span {jacobianMinor gm (colP0 P0 h)}).minimalPrimes, qm ∉ Q →
        fm - ψDeh * qm ∉ Q) ∧
      (∀ x : Fin n → K, eval x (jacobianMinor gm (colP0 P0 h)) ≠ 0 → eval x qm ≠ 0 →
        (∀ j : Fin s, eval x (gm j) = 0) → eval x (fm - ψDeh * qm) = 0 →
        ∃ col' : Fin (s + 1) ↪ Fin n,
          eval x (jacobianMinor (Fin.snoc gm (fm - ψDeh * qm)) col') ≠ 0))
    (hht_Ia : ((s + 1 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (Fin.snoc gm (fm - ψDeh * qm)))).height)
    (hht_Iaq : ((s + 2 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (Fin.snoc gm (fm - ψDeh * qm))) ⊔ Ideal.span {qm}).height) :
    (Ideal.span (Set.range (Fin.snoc gm (fm - ψDeh * qm)))).IsRadical := by
  classical
  let Tm := MvPolynomial (Fin n) K
  let fs : Fin (s + 1) → Tm := Fin.snoc gm (fm - ψDeh * qm)
  let Iam : Ideal Tm := Ideal.span (Set.range fs)
  change Iam.IsRadical
  change ((s + 1 : ℕ) : ℕ∞) ≤ Iam.height at hht_Ia
  change ((s + 2 : ℕ) : ℕ∞) ≤ (Iam ⊔ Ideal.span {qm}).height at hht_Iaq
  by_cases hIam_top : Iam = ⊤
  · rw [hIam_top]; intro _ _; exact Submodule.mem_top
  have hIam_ofList : Iam = Ideal.ofList (List.ofFn gm ++ [fm - ψDeh * qm]) :=
    (ofList_append_singleton_eq_span_snoc gm _).symm
  have hIam_ht_le : ((List.ofFn gm ++ [fm - ψDeh * qm]).length : ℕ∞) ≤ Iam.height := by
    simpa [List.length_append, List.length_ofFn] using hht_Ia
  have hcm_quot : TauCeti.Ring.IsCohenMacaulay (Tm ⧸ Iam) := by
    rw [hIam_ofList] at hIam_top hIam_ht_le ⊢
    exact TauCeti.Ring.IsCohenMacaulay.quotient_ofList_of_le_height hIam_top hIam_ht_le
  have hIam_unm : Iam.IsHeightUnmixed (s + 1) := by
    rw [hIam_ofList] at hIam_top hIam_ht_le ⊢
    simpa using TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_le_height hIam_top hIam_ht_le
  rw [Ideal.isRadical_iff_quotient_reduced,
    TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one]
  refine ⟨?_, TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hcm_quot 1⟩
  rw [Ring.satisfiesSerreR_iff]; intro Pbar hPbar_prime hPbar_ht
  let P : Ideal Tm := Pbar.comap (Ideal.Quotient.mk Iam)
  have hP_prime : P.IsPrime := hPbar_prime.comap _
  have hP_min : P ∈ Iam.minimalPrimes := (Ideal.minimalPrimes_eq_comap (I := Iam)).symm ▸
    ⟨Pbar, Ideal.height_eq_zero_iff.mp (le_antisymm (by simpa using hPbar_ht) bot_le), rfl⟩
  have hP_ht : P.height = (s + 1 : ℕ) := hIam_unm.height_eq_of_mem_minimalPrimes hP_min
  have hqm_notP : qm ∉ P := fun hqmP ↦ by
    have h1 := hht_Iaq.trans (Ideal.height_mono
      (sup_le hP_min.1.2 ((Ideal.span_singleton_le_iff_mem P).mpr hqmP)))
    rw [hP_ht] at h1; have : s + 2 ≤ s + 1 := by exact_mod_cast h1
    omega
  obtain ⟨P0, hP0_min, hP0_le⟩ := Ideal.exists_minimalPrimes_le
    ((show Ideal.ofList (List.ofFn gm) ≤ Iam by
      rw [hIam_ofList]; exact Ideal.span_mono fun _ h ↦ List.mem_append_left _ h).trans hP_min.1.2)
  have hP0S : P0 ∈ hfin_P0.toFinset := hfin_P0.mem_toFinset.mpr hP0_min
  obtain ⟨hAvoid, hTS⟩ := hgood P0 hP0S
  have hMP0_notP : jacobianMinor gm (colP0 P0 hP0S) ∉ P := fun hMP ↦ by
    obtain ⟨Q, hQ_min, hQ_le⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hP0_le ((Ideal.span_singleton_le_iff_mem P).mpr hMP))
    have : Q.IsPrime := hQ_min.1.1; have : P0.IsPrime := hP0_min.1.1
    have hP0_lt_Q : P0 < Q := lt_of_le_of_ne (le_sup_left.trans hQ_min.1.2) fun heq ↦ by
      have hmem := hQ_min.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      rw [← heq] at hmem; exact hcolP0 P0 hP0S hmem
    have hQ_ge : (s + 1 : ℕ∞) ≤ Q.height := by
      have hlt := Ideal.height_strict_mono_of_isPrime hP0_lt_Q
      rw [hIgm_unm.height_eq_of_mem_minimalPrimes hP0_min] at hlt
      exact Order.add_one_le_of_lt hlt
    have hQ_eq_P : Q = P := by
      by_contra hne
      have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hQ_le hne)
      rw [hP_ht] at hlt; exact lt_irrefl _ (lt_of_le_of_lt hQ_ge hlt)
    exact hAvoid Q hQ_min (hQ_eq_P ▸ hqm_notP)
      (hQ_eq_P ▸ hP_min.1.2 (Ideal.subset_span ⟨Fin.last s, Fin.snoc_last _ _⟩))
  have hprod_van : jacobianMinor gm (colP0 P0 hP0S) * qm ∉ vanishingIdeal K (zeroLocus K P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus P]; exact hP_prime.mul_notMem hMP0_notP hqm_notP
  rw [mem_vanishingIdeal_iff] at hprod_van; push Not at hprod_van
  obtain ⟨x, hxP, hx_prod⟩ := hprod_van
  simp only [aeval_eq_eval, map_mul, mul_ne_zero_iff] at hx_prod
  have hgx : ∀ j : Fin s, eval x (gm j) = 0 := fun j ↦ by
    simpa [aeval_eq_eval] using hxP (gm j)
      (hP_min.1.2 (Ideal.subset_span ⟨j.castSucc, Fin.snoc_castSucc _ _ _⟩))
  have hfx : eval x (fm - ψDeh * qm) = 0 := by
    simpa [aeval_eq_eval] using
      hxP _ (hP_min.1.2 (Ideal.subset_span ⟨Fin.last s, Fin.snoc_last _ _⟩))
  obtain ⟨col', hdet_ne⟩ := hTS x hx_prod.1 hx_prod.2 hgx hfx
  exact isRegularLocalRing_of_jacobianMinor_notMem fs Pbar col' fun hmem ↦
    hdet_ne (by simpa [aeval_eq_eval] using hxP _ hmem)

private lemma exists_chart_bertini_poly
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n s : ℕ}
    (g : Fin s → MvPolynomial (Fin (n + 1)) K) (d : Fin s → ℕ)
    (f q : MvPolynomial (Fin (n + 1)) K) (b e : ℕ) (he : 1 ≤ e) (heb : e ≤ b)
    (hg : ∀ j, (g j).IsHomogeneous (d j)) (hf : f.IsHomogeneous b) (hq : q.IsHomogeneous e)
    (hd_pos : ∀ j, 1 ≤ d j)
    (hreg_a : ∀ a : Fin (n + 1) → K,
      IsRegular (MvPolynomial (Fin (n + 1)) K)
        (List.ofFn g ++ [f - (∑ l : Fin (n + 1), C (a l) * X l ^ (b - e)) * q, q]))
    (hIg_ht : (Ideal.ofList (List.ofFn g)).height = s)
    (hrad : (Ideal.ofList (List.ofFn g)).IsRadical) (m : Fin (n + 1)) :
    ∃ Hm : MvPolynomial (Fin (n + 1)) K, Hm ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a Hm ≠ 0 →
        ((Ideal.ofList (List.ofFn g ++
          [f - (∑ l : Fin (n + 1), C (a l) * X l ^ (b - e)) * q])).map
            (TauCeti.dehomogenize m).toRingHom).IsRadical := by
  classical
  let T := MvPolynomial (Fin (n + 1)) K; let Tm := MvPolynomial (Fin n) K
  let ψOf (a : Fin (n + 1) → K) : T := ∑ l : Fin (n + 1), C (a l) * X l ^ (b - e)
  have hfq_hom : ∀ a, (f - ψOf a * q).IsHomogeneous b := fun a ↦ by
    have hψ_hom : (ψOf a).IsHomogeneous (b - e) :=
      IsHomogeneous.sum _ _ _ fun l _ ↦ (isHomogeneous_X_pow l (b - e)).C_mul (a l)
    have hmul := hψ_hom.mul hq; rw [Nat.sub_add_cancel heb] at hmul; exact hf.sub hmul
  let Ig_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn g), isHomogeneous_ofList fun r hr ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hg j⟩⟩
  let gm : Fin s → Tm := fun j ↦ TauCeti.dehomogenize m (g j)
  let fm : Tm := TauCeti.dehomogenize m f; let qm : Tm := TauCeti.dehomogenize m q
  let Igm : Ideal Tm := Ideal.ofList (List.ofFn gm)
  have hIgm_eq : Ig_hom.toIdeal.map (TauCeti.dehomogenize m).toRingHom = Igm := by
    rw [show Ig_hom.toIdeal = Ideal.ofList (List.ofFn g) from rfl, map_ofList_eq, List.map_ofFn]
    rfl
  by_cases hIgm_top : Igm = ⊤
  · refine ⟨1, one_ne_zero, fun a _ ↦ ?_⟩
    have htop : (Ideal.ofList (List.ofFn g ++ [f - ψOf a * q])).map
        (TauCeti.dehomogenize m).toRingHom = ⊤ :=
      top_unique (hIgm_top ▸ hIgm_eq ▸ Ideal.map_mono (Ideal.span_mono (by simp)))
    rw [htop]; intro _ _; exact Submodule.mem_top
  have hIgm_rad : Igm.IsRadical := hIgm_eq ▸ isRadical_map_dehomogenize m hrad
  have hIgm_ht_le : (s : ℕ∞) ≤ Igm.height :=
    hIgm_eq ▸ hIg_ht ▸ height_le_height_map_dehomogenize m Ig_hom
  have hIgm_unm : Igm.IsHeightUnmixed s := by
    simpa [List.length_ofFn] using TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_le_height
      hIgm_top (by simpa [List.length_ofFn] using hIgm_ht_le)
  have hfin_P0 : Igm.minimalPrimes.Finite := Igm.finite_minimalPrimes_of_isNoetherianRing
  choose colP0 hcolP0 using fun P0 (hP0S : P0 ∈ hfin_P0.toFinset) ↦
    exists_jacobianMinor_notMem_of_isRadical_charZero gm hIgm_rad (hfin_P0.mem_toFinset.mp hP0S)
      (hIgm_unm.height_eq_of_mem_minimalPrimes (hfin_P0.mem_toFinset.mp hP0S))
  choose HP0 hHP0_ne hHP0_ok using fun P0 (h : P0 ∈ hfin_P0.toFinset) ↦
    exists_bertini_prime_avoid_poly m gm fm qm (b - e) (P0 := P0) (colP0 P0 h)
  let Hm : MvPolynomial (Fin (n + 1)) K := ∏ P0 ∈ hfin_P0.toFinset.attach, HP0 P0.val P0.property
  refine ⟨Hm, Finset.prod_ne_zero_iff.mpr fun P0 _ ↦ hHP0_ne P0.val P0.property, fun a ha ↦ ?_⟩
  let ψDeh : Tm := C (a m) + ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ (b - e)
  have hψ_deh : TauCeti.dehomogenize m (ψOf a) = ψDeh := by
    simp only [ψOf, ψDeh, Fin.sum_univ_succAbove _ m, map_add, map_sum, map_mul, map_pow,
      TauCeti.dehomogenize_X, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      one_pow, mul_one, algHom_C, MvPolynomial.algebraMap_eq]
  have hIam_eq : (Ideal.ofList (List.ofFn g ++ [f - ψOf a * q])).map
      (TauCeti.dehomogenize m).toRingHom =
      Ideal.span (Set.range (Fin.snoc gm (fm - ψDeh * qm))) := by
    rw [map_ofList_eq, List.map_append, List.map_ofFn, List.map_cons, List.map_nil, map_sub,
      map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ_deh]
    exact ofList_append_singleton_eq_span_snoc gm _
  rw [hIam_eq]
  let Ia_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn g ++ [f - ψOf a * q]), isHomogeneous_ofList fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hg j⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨b, hfq_hom a⟩⟩
  have hreg_Ia : IsRegular T (List.ofFn g ++ [f - ψOf a * q]) :=
    (hreg_a a).sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
      (List.sublist_append_left (List.ofFn g ++ [f - ψOf a * q]) [q] |>.trans
        (by simp [ψOf, List.append_assoc])) fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hd_pos j, hg j⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨b, le_trans he heb, hfq_hom a⟩
          · rcases List.mem_singleton.mp hr with rfl; exact ⟨e, he, hq⟩
  have hht_Ia : ((s + 1 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (Fin.snoc gm (fm - ψDeh * qm)))).height := by
    rw [← hIam_eq, ← show Ia_hom.toIdeal.height = ((s + 1 : ℕ) : ℕ∞) by
      simpa [Ia_hom] using height_ofList_of_isRegular hreg_Ia]
    exact height_le_height_map_dehomogenize m Ia_hom
  let Iaq_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn g ++ [f - ψOf a * q, q]), isHomogeneous_ofList fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hg j⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨b, hfq_hom a⟩
        · rcases List.mem_singleton.mp hr with rfl; exact ⟨e, hq⟩⟩
  have hht_Iaq : ((s + 2 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (Fin.snoc gm (fm - ψDeh * qm))) ⊔ Ideal.span {qm}).height := by
    have hmap_eq : Iaq_hom.toIdeal.map (TauCeti.dehomogenize m).toRingHom =
        Ideal.span (Set.range (Fin.snoc gm (fm - ψDeh * qm))) ⊔ Ideal.span {qm} := by
      have hlist : List.ofFn g ++ [f - ψOf a * q, q] = (List.ofFn g ++ [f - ψOf a * q]) ++ [q] := by
        simp [List.append_assoc]
      rw [show Iaq_hom.toIdeal = Ideal.ofList (List.ofFn g ++ [f - ψOf a * q, q]) from rfl,
        hlist, Ideal.ofList_append, Ideal.map_sup, hIam_eq, Ideal.ofList_singleton,
        Ideal.map_span, Set.image_singleton]; rfl
    rw [← hmap_eq, ← show Iaq_hom.toIdeal.height = ((s + 2 : ℕ) : ℕ∞) by
      simpa [Iaq_hom] using height_ofList_of_isRegular (hreg_a a)]
    exact height_le_height_map_dehomogenize m Iaq_hom
  exact isRadical_dehomog_of_bertini_good gm fm qm ψDeh hIgm_unm hfin_P0 colP0 hcolP0
    (fun P0 hP0S ↦ hHP0_ok P0 hP0S a fun h0 ↦ ha (by
      simp only [Hm, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨P0, hP0S⟩) h0)) hht_Ia hht_Iaq

/-- **One-step Bertini / Thom–Sard pencil slicing**: over an algebraically closed field `K` of
characteristic zero, if `(g_0, ..., g_{s-1}, f, q)` (`1 ≤ e ≤ b`) is a homogeneous regular
sequence in `K[X_0, ..., X_n]` with `(g_0, ..., g_{s-1})` radical, then there exists a homogeneous
form `ψ` of degree `b - e` such that `(g_0, ..., g_{s-1}, f - ψ * q, q)` remains regular and
`(g_0, ..., g_{s-1}, f - ψ * q)` is radical. -/
theorem exists_bertini_pencil_isRadical
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n s : ℕ}
    (g : Fin s → MvPolynomial (Fin (n + 1)) K) (d : Fin s → ℕ)
    (f q : MvPolynomial (Fin (n + 1)) K) (b e : ℕ) (he : 1 ≤ e) (heb : e ≤ b)
    (hg : ∀ j, (g j).IsHomogeneous (d j)) (hf : f.IsHomogeneous b) (hq : q.IsHomogeneous e)
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn g ++ [f, q]))
    (hrad : (Ideal.ofList (List.ofFn g)).IsRadical) :
    ∃ ψ : MvPolynomial (Fin (n + 1)) K,
      ψ.IsHomogeneous (b - e) ∧
      IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn g ++ [f - ψ * q, q]) ∧
      (Ideal.ofList (List.ofFn g ++ [f - ψ * q])).IsRadical := by
  classical
  let T := MvPolynomial (Fin (n + 1)) K
  have hd_pos : ∀ j : Fin s, 1 ≤ d j := fun j ↦
    one_le_deg_of_isRegular hreg (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)) (hg j)
  have hb_pos : 1 ≤ b := le_trans he heb
  have hrs_pos : ∀ r ∈ List.ofFn g ++ [f, q],
      ∃ k ≥ 1, r ∈ homogeneousSubmodule (Fin (n + 1)) K k := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hd_pos j, hg j⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨b, hb_pos, hf⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨e, he, hq⟩
  let ψOf (a : Fin (n + 1) → K) : T := ∑ l : Fin (n + 1), C (a l) * X l ^ (b - e)
  have hψ_hom : ∀ a, (ψOf a).IsHomogeneous (b - e) := fun a ↦
    IsHomogeneous.sum _ _ _ fun l _ ↦ (isHomogeneous_X_pow l (b - e)).C_mul (a l)
  have hfq_hom : ∀ a, (f - ψOf a * q).IsHomogeneous b := fun a ↦ by
    have hmul := (hψ_hom a).mul hq; rw [Nat.sub_add_cancel heb] at hmul; exact hf.sub hmul
  have hreg_a : ∀ a, IsRegular T (List.ofFn g ++ [f - ψOf a * q, q]) := fun a ↦ by
    have h1 : IsRegular T (List.ofFn g ++ [q, f]) :=
      hreg.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
        ((List.Perm.swap q f []).append_left (List.ofFn g)) hrs_pos
    have hz : -(ψOf a * q) ∈ Ideal.ofList (List.ofFn g ++ [q]) :=
      Submodule.neg_mem _ (Ideal.mul_mem_left _ _
        (Ideal.subset_span (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
    have h2 : IsRegular T (List.ofFn g ++ [q, f - ψOf a * q]) := by
      have h1' : IsRegular T ((List.ofFn g ++ [q]) ++ [f]) := by simpa [List.append_assoc] using h1
      simpa [List.append_assoc, sub_eq_add_neg] using
        (isRegular_append_add_cons_iff T (List.ofFn g ++ [q]) [] f hz).mpr h1'
    refine h2.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
      ((List.Perm.swap (f - ψOf a * q) q []).append_left (List.ofFn g)) fun r hr ↦ ?_
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hd_pos j, hg j⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨e, he, hq⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨b, hb_pos, hfq_hom a⟩
  have hIg_ht : (Ideal.ofList (List.ofFn g)).height = s := by
    simpa [List.length_ofFn] using height_ofList_of_isRegular
      (hreg.sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
        (List.sublist_append_left _ _) hrs_pos)
  choose Hm hHm_ne hHm_ok using
    exists_chart_bertini_poly g d f q b e he heb hg hf hq hd_pos hreg_a hIg_ht hrad
  let H : MvPolynomial (Fin (n + 1)) K := ∏ m : Fin (n + 1), Hm m
  have hex_a : ∃ a : Fin (n + 1) → K, eval a H ≠ 0 := by
    by_contra hall; push Not at hall
    exact (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hHm_ne m) (MvPolynomial.funext fun a ↦ hall a)
  obtain ⟨a, ha⟩ := hex_a
  refine ⟨ψOf a, hψ_hom a, hreg_a a, ?_⟩
  let Ia_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn g ++ [f - ψOf a * q]), isHomogeneous_ofList fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hg j⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨b, hfq_hom a⟩⟩
  exact isRadical_of_isSaturated_of_forall_dehomogenize
    (isSaturated_of_isRegular_snoc (I := Ia_hom) rfl hq he
      (by simpa [List.append_assoc] using hreg_a a))
    fun m ↦ hHm_ok m a fun h0 ↦ ha (by
      simp only [H, map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ m) h0)

private lemma exists_perturbation_prefix
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (a : Fin (n + 1) → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (a i)) (ha_pos : ∀ i, 1 ≤ a i)
    (k : Fin (n + 1)) (hdeg_ge : ∀ j : Fin n, ¬ j.val < k.val → a k ≤ a (k.succAbove j))
    (hreg_base : IsRegular (MvPolynomial (Fin (n + 1)) K)
      (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [f k]))
    (hrad : (Ideal.ofList
        (List.ofFn fun i : Fin k.val ↦ f ⟨i.val, lt_trans i.isLt k.isLt⟩)).IsRadical)
    (m : ℕ) (hkm : k.val ≤ m) (hmn : m ≤ n) :
    ∃ ψm : Fin m → MvPolynomial (Fin (n + 1)) K,
      (∀ j : Fin m, j.val < k.val → ψm j = 0) ∧
      (∀ j : Fin m, (ψm j).IsHomogeneous (a (k.succAbove ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩) -
          a k)) ∧
      let gm : Fin m → MvPolynomial (Fin (n + 1)) K :=
        fun j ↦ f (k.succAbove ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩) - ψm j * f k
      let tail : Fin (n - m) → MvPolynomial (Fin (n + 1)) K :=
        fun j ↦ f (k.succAbove ⟨m + j.val, by omega⟩)
      IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn gm ++ List.ofFn tail ++ [f k]) ∧
      (Ideal.ofList (List.ofFn gm)).IsRadical := by
  let T := MvPolynomial (Fin (n + 1)) K
  obtain ⟨t, rfl⟩ : ∃ t, m = k.val + t := ⟨m - k.val, by omega⟩
  induction t with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ isHomogeneous_zero _ _ _, ?_, ?_⟩
    · have hcat : List.ofFn (fun j : Fin (k.val + 0) ↦
          f (k.succAbove ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩) - 0 * f k) ++
          List.ofFn (fun j : Fin (n - (k.val + 0)) ↦ f (k.succAbove ⟨k.val + 0 +
              j.val, by omega⟩)) =
          List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) := by
        apply List.ext_getElem (by simp; omega); intro i hi₁ hi₂
        by_cases hik : i < k.val
        · rw [List.getElem_append_left (by rw [List.length_ofFn]; omega)]; simp
        · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn, add_zero]; congr 2; ext; dsimp; omega
      change IsRegular T (_ ++ [f k]); rw [hcat]; exact hreg_base
    · convert hrad using 2
      apply List.ext_getElem (by simp); intro i hi₁ _
      simp only [List.getElem_ofFn, zero_mul, sub_zero]; congr 1
      exact Fin.succAbove_of_castSucc_lt k ⟨i, lt_of_lt_of_le (by simpa using hi₁) hmn⟩
        (by simpa [Fin.lt_def] using hi₁)
  | succ t ih =>
    have hmn' : k.val + t ≤ n := by omega
    obtain ⟨ψm, hψ_lt, hψ_hom, hreg_m, hrad_m⟩ := ih (by omega) hmn'
    let s := k.val + t; have hs_lt : s < n := by omega
    let gm : Fin s → T := fun j ↦ f (k.succAbove ⟨j.val, lt_of_lt_of_le j.isLt hmn'⟩) - ψm j * f k
    let f_next : T := f (k.succAbove ⟨s, hs_lt⟩)
    let rest : Fin (n - (s + 1)) → T := fun j ↦ f (k.succAbove ⟨s + 1 + j.val, by omega⟩)
    have hgm_hom : ∀ j : Fin s,
        (gm j).IsHomogeneous (a (k.succAbove ⟨j.val, lt_of_lt_of_le j.isLt hmn'⟩)) := fun j ↦ by
      by_cases hjk : j.val < k.val
      · simp only [gm, hψ_lt j hjk, zero_mul, sub_zero]; exact hf _
      · have hmul := (hψ_hom j).mul (hf k)
        rw [Nat.sub_add_cancel (hdeg_ge ⟨j.val, lt_of_lt_of_le j.isLt hmn'⟩ hjk)] at hmul
        exact (hf _).sub hmul
    have htail_split : List.ofFn (fun j : Fin (n - s) ↦ f (k.succAbove ⟨s + j.val, by omega⟩)) =
        f_next :: List.ofFn rest := by
      apply List.ext_getElem (by simp; omega); intro i _ _
      cases i with
      | zero => simp [f_next]
      | succ i =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ, rest]; congr 2; ext; dsimp; omega
    have hreg_split : IsRegular T (List.ofFn gm ++ f_next :: List.ofFn rest ++ [f k]) := by
      change IsRegular T (List.ofFn gm ++
        List.ofFn (fun j : Fin (n - s) ↦ f (k.succAbove ⟨s + j.val, by omega⟩)) ++ [f k]) at hreg_m
      rwa [htail_split] at hreg_m
    have hall_pos : ∀ r ∈ List.ofFn gm ++ f_next :: List.ofFn rest ++ [f k],
        ∃ d ≥ 1, r ∈ homogeneousSubmodule (Fin (n + 1)) K d := fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hgm_hom j⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨_, ha_pos _, hf _⟩
          · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hf _⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨_, ha_pos _, hf k⟩
    have hsub : List.Sublist (List.ofFn gm ++ [f_next, f k])
        (List.ofFn gm ++ f_next :: List.ofFn rest ++ [f k]) := by
      rw [List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl _)
        (List.Sublist.cons_cons f_next (List.sublist_append_right _ _))
    have hreg_step : IsRegular T (List.ofFn gm ++ [f_next, f k]) :=
      hreg_split.sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K) hsub hall_pos
    have hak_le : a k ≤ a (k.succAbove ⟨s, hs_lt⟩) := hdeg_ge ⟨s, hs_lt⟩ (by dsimp [s]; omega)
    obtain ⟨ψ_next, hψ_next_hom, _, hrad_next⟩ := exists_bertini_pencil_isRadical gm
      (fun j ↦ a (k.succAbove ⟨j.val, lt_of_lt_of_le j.isLt hmn'⟩))
      f_next (f k) (a (k.succAbove ⟨s, hs_lt⟩)) (a k) (ha_pos k) hak_le
      hgm_hom (hf _) (hf k) hreg_step hrad_m
    let ψm' : Fin (s + 1) → T := Fin.snoc (α := fun _ ↦ T) ψm ψ_next
    have hgm'_eq : List.ofFn (fun j : Fin (s + 1) ↦
        f (k.succAbove ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩) - ψm' j * f k) =
        List.ofFn gm ++ [f_next - ψ_next * f k] := by
      apply List.ext_getElem (by simp)
      intro i hi₁ _; rw [List.getElem_ofFn]
      by_cases his : i < s
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact his), List.getElem_ofFn,
          show ψm' ⟨i, by omega⟩ = ψm ⟨i, his⟩ from
            Fin.snoc_castSucc (α := fun _ ↦ T) ψ_next ψm ⟨i, his⟩]
      · have hi_eq : i = s := by rw [List.length_ofFn] at hi₁; omega
        subst hi_eq; rw [List.getElem_append_right (by rw [List.length_ofFn])]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
        exact congrArg (fun x ↦ f_next - x * f k) (Fin.snoc_last (α := fun _ ↦ T) ψ_next ψm)
    refine ⟨ψm', fun j hj ↦ Fin.lastCases (fun hj ↦ by dsimp [Fin.last, s] at hj; omega)
        (fun j' hj ↦ (Fin.snoc_castSucc (α := fun _ ↦ T) ψ_next ψm j').trans (hψ_lt j' hj)) j hj,
      fun j ↦ Fin.lastCases (by
        simpa [ψm', Fin.snoc_last (α := fun _ ↦ T) ψ_next ψm] using hψ_next_hom)
        (fun j' ↦ by
          simpa [ψm', Fin.snoc_castSucc (α := fun _ ↦ T) ψ_next ψm j'] using hψ_hom j') j,
      ?_, hgm'_eq.symm ▸ hrad_next⟩
    have hreg_p1 : IsRegular T ((List.ofFn gm ++ [f k]) ++ f_next :: List.ofFn rest) :=
      hreg_split.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
        (by rw [List.append_assoc, List.append_assoc]
            exact (List.perm_append_comm.trans (by simp)).append_left (List.ofFn gm)) hall_pos
    have hz : -(ψ_next * f k) ∈ Ideal.ofList (List.ofFn gm ++ [f k]) :=
      Submodule.neg_mem _ (Ideal.mul_mem_left _ _
        (Ideal.subset_span (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
    have hreg_p2 :
        IsRegular T ((List.ofFn gm ++ [f k]) ++ (f_next - ψ_next * f k) :: List.ofFn rest) := by
      simpa [sub_eq_add_neg] using
        (isRegular_append_add_cons_iff T (List.ofFn gm ++ [f k]) (List.ofFn rest) f_next hz).mpr
          hreg_p1
    have hfn_hom : (f_next - ψ_next * f k).IsHomogeneous (a (k.succAbove ⟨s, hs_lt⟩)) := by
      have hmul := hψ_next_hom.mul (hf k); rw [Nat.sub_add_cancel hak_le] at hmul
      exact (hf _).sub hmul
    exact hgm'_eq.symm ▸ hreg_p2.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact List.Perm.append_left (List.ofFn gm) (List.perm_append_comm (l₁ := [f k])
            (l₂ := (f_next - ψ_next * f k) :: List.ofFn rest))) fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hgm_hom j⟩
          · rcases List.mem_singleton.mp hr with rfl; exact ⟨_, ha_pos _, hf k⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨_, ha_pos _, hfn_hom⟩
          · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hf _⟩

/-- **Iterated Bertini perturbation for homogeneous complete intersections**: over an algebraically
closed field `K` of characteristic zero, given a homogeneous regular sequence
`f : Fin (n + 1) → K[X_0, ..., X_n]` of nondecreasing degrees `a` and an index `k : Fin (n + 1)`
such that the prefix `(f_0, ..., f_{k-1})` generates a radical ideal, there exist homogeneous forms
`ψ_i` of degree `a i - a k` (with `ψ_i = 0` for `i < k`) such that the perturbed codimension-`n`
sequence `g_j = f_{k.succAbove j} - ψ_{k.succAbove j} * f_k` satisfies:
1. `List.ofFn g ++ [f k]` and `List.ofFn g` are regular sequences;
2. `Ideal.ofList (List.ofFn g) ⊔ Ideal.span {f k} = Ideal.ofList (List.ofFn f)`;
3. `Ideal.ofList (List.ofFn g)` is radical and saturated (as a homogeneous ideal). -/
theorem exists_reduced_completeIntersection_perturbation
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (a : Fin (n + 1) → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (a i)) (ha : Monotone a)
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (k : Fin (n + 1))
    (hrad : (Ideal.ofList
        (List.ofFn fun i : Fin k.val ↦ f ⟨i.val, lt_trans i.isLt k.isLt⟩)).IsRadical) :
    ∃ ψ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K,
      (∀ i, i ≠ k → (ψ i).IsHomogeneous (a i - a k)) ∧
      (∀ i, i < k → ψ i = 0) ∧
      let g : Fin n → MvPolynomial (Fin (n + 1)) K :=
        fun j ↦ f (k.succAbove j) - ψ (k.succAbove j) * f k
      IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn g ++ [f k]) ∧
      IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn g) ∧
      Ideal.ofList (List.ofFn g) ⊔ Ideal.span {f k} = Ideal.ofList (List.ofFn f) ∧
      (Ideal.ofList (List.ofFn g)).IsRadical ∧
      ∃ I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K),
        I.toIdeal = Ideal.ofList (List.ofFn g) ∧ I.IsSaturated := by
  classical
  let T := MvPolynomial (Fin (n + 1)) K
  have ha_pos : ∀ i : Fin (n + 1), 1 ≤ a i := fun i ↦
    one_le_deg_of_isRegular hreg (List.mem_ofFn.mpr ⟨i, rfl⟩) (hf i)
  have hperm_f : (List.ofFn f).Perm (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [f k]) := by
    have hfin : (List.finRange (n + 1)).Perm ((List.finRange n).map k.succAbove ++ [k]) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_finRange (n + 1)) ?_).mpr fun i ↦ ?_
      · rw [List.nodup_append]
        refine ⟨(List.nodup_finRange n).map k.succAbove_right_injective, List.nodup_singleton k,
          fun x hx y hy ↦ ?_⟩
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_singleton.mp hy]; exact Fin.succAbove_ne k j
      · simp only [List.mem_finRange, List.mem_append, List.mem_map, List.mem_singleton, true_iff]
        exact Fin.succAboveCases k (Or.inr rfl) (fun j ↦ Or.inl ⟨j, trivial, rfl⟩) i
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    simpa [List.map_map, Function.comp_def] using hfin.map f
  have hreg_base : IsRegular T (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [f k]) :=
    hreg.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K) hperm_f fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a i, ha_pos i, hf i⟩
  have hdeg_ge : ∀ j : Fin n, ¬ j.val < k.val → a k ≤ a (k.succAbove j) := fun j hj ↦ by
    apply ha; rw [Fin.succAbove_of_le_castSucc k j (by simp [Fin.le_def]; omega)]
    exact Fin.le_def.mpr (by simp; omega)
  obtain ⟨ψn, hψn_lt, hψn_hom, hreg_n, hrad_n⟩ :=
    exists_perturbation_prefix f a hf ha_pos k hdeg_ge hreg_base hrad n
      (Nat.le_of_lt_succ k.isLt) le_rfl
  let ψ : Fin (n + 1) → T := k.insertNth (α := fun _ ↦ T) 0 ψn
  have hψ_sa : ∀ j : Fin n, ψ (k.succAbove j) = ψn j :=
    Fin.insertNth_apply_succAbove (α := fun _ ↦ T) k 0 ψn
  have hreg_gn : IsRegular T
      (List.ofFn (fun j : Fin n ↦ f (k.succAbove j) - ψ (k.succAbove j) * f k) ++ [f k]) := by
    have hnil : List.ofFn (fun j : Fin (n - n) ↦ f (k.succAbove ⟨n + j.val, by omega⟩)) = [] := by
      simp
    simpa [hnil, hψ_sa] using hreg_n
  have hg_hom : ∀ j : Fin n,
      (f (k.succAbove j) - ψ (k.succAbove j) * f k).IsHomogeneous (a (k.succAbove j)) := fun j ↦ by
    by_cases hjk : j.val < k.val
    · rw [hψ_sa, hψn_lt j hjk, zero_mul, sub_zero]; exact hf _
    · have hmul := (hψn_hom j).mul (hf k); rw [Nat.sub_add_cancel (hdeg_ge j hjk)] at hmul
      rw [hψ_sa]; exact (hf _).sub hmul
  let Ig_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn fun j : Fin n ↦ f (k.succAbove j) - ψ (k.succAbove j) * f k),
      isHomogeneous_ofList fun r hr ↦ by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a (k.succAbove j), hg_hom j⟩⟩
  refine ⟨ψ,
    fun i hi ↦ by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; rw [hψ_sa]; exact hψn_hom j,
    fun i hi ↦ by
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_lt hi)
      rw [← hj, hψ_sa]; apply hψn_lt j; by_contra hge; push Not at hge
      rw [Fin.succAbove_of_le_castSucc k j (by simpa [Fin.le_def] using hge)] at hj
      have hval : j.val + 1 = i.val := by simpa using congrArg Fin.val hj
      exact absurd (lt_trans (Nat.lt_of_le_of_lt hge (by omega)) hi) (lt_irrefl _),
    hreg_gn, hreg_gn.sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
      (List.sublist_append_left _ _) fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hg_hom j⟩
        · rcases List.mem_singleton.mp hr with rfl; exact ⟨a k, ha_pos k, hf k⟩,
    ?_, by simpa [hψ_sa] using hrad_n,
    ⟨Ig_hom, rfl, isSaturated_of_isRegular_snoc rfl (hf k) (ha_pos k) hreg_gn⟩⟩
  rw [Ideal.ofList_eq_of_perm hperm_f, Ideal.ofList_append, Ideal.ofList_singleton]
  refine le_antisymm (sup_le (Ideal.span_le.mpr fun r hr ↦ ?_) le_sup_right)
    (sup_le (Ideal.span_le.mpr fun r hr ↦ ?_) le_sup_right)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (f k))))
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    rw [show f (k.succAbove j) = (f (k.succAbove j) - ψ (k.succAbove j) * f k) +
      ψ (k.succAbove j) * f k by ring]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (f k))))

/-! ### 4. Concrete `[Nontrivial]` witness over `ℚ` -/

/-- Over `ℚ`, the coordinate sequence `[X 0, X 1]` in `ℚ[X_0, X_1]` is a regular sequence of
length `2`, and the homogeneous ideal `Ideal.ofList [X 0]` cut out by its prefix is nontrivial,
prime, radical, and saturated via `isSaturated_of_isRegular_snoc`. -/
theorem isSaturated_and_isRadical_projLine_rat :
    IsRegular (MvPolynomial (Fin 2) ℚ) [X (R := ℚ) (0 : Fin 2), X (R := ℚ) (1 : Fin 2)] ∧
    Nontrivial (MvPolynomial (Fin 2) ℚ ⧸ Ideal.ofList [X (R := ℚ) (0 : Fin 2)]) ∧
    (Ideal.ofList [X (R := ℚ) (0 : Fin 2)]).IsRadical ∧
    ∃ I : HomogeneousIdeal (homogeneousSubmodule (Fin 2) ℚ),
      I.toIdeal = Ideal.ofList [X (R := ℚ) (0 : Fin 2)] ∧ I.IsSaturated := by
  let T := MvPolynomial (Fin 2) ℚ
  let I : HomogeneousIdeal (homogeneousSubmodule (Fin 2) ℚ) :=
    ⟨Ideal.ofList [X (R := ℚ) (0 : Fin 2)], isHomogeneous_ofList fun r hr ↦ by
      rcases List.mem_singleton.mp hr with rfl; exact ⟨1, isHomogeneous_X ℚ 0⟩⟩
  have hreg : IsRegular T [X (R := ℚ) (0 : Fin 2), X (R := ℚ) (1 : Fin 2)] := by
    simpa using isRegular_map_X (R := ℚ) [(0 : Fin 2), (1 : Fin 2)] (by decide)
  let φ : T →ₐ[ℚ] Polynomial ℚ := aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℚ)
  have hcomp : (Polynomial.aeval (Ideal.Quotient.mk I.toIdeal (X 1))).comp φ =
      Ideal.Quotient.mkₐ ℚ I.toIdeal := by
    apply algHom_ext; intro i; fin_cases i
    · simp only [Fin.zero_eta, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, φ, aeval_X,
        Matrix.cons_val_zero, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (by
        rw [show I.toIdeal = Ideal.ofList [X (R := ℚ) (0 : Fin 2)] from rfl,
          Ideal.ofList_singleton]; exact Ideal.mem_span_singleton_self _)).symm
    · simp [φ]
  have hker : RingHom.ker φ.toRingHom = I.toIdeal := le_antisymm
    (fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mp <|
      (AlgHom.congr_fun hcomp p).symm.trans (by
        rw [AlgHom.comp_apply, show φ p = 0 from hp, map_zero]))
    (by rw [show I.toIdeal = Ideal.ofList [X (R := ℚ) (0 : Fin 2)] from rfl,
          Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        change aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℚ) (X 0) = 0; simp)
  have hprime : I.toIdeal.IsPrime := hker ▸ RingHom.ker_isPrime φ.toRingHom
  exact ⟨hreg, Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top, hprime.isRadical,
    ⟨I, rfl, isSaturated_of_isRegular_snoc rfl (isHomogeneous_X ℚ 1) le_rfl hreg⟩⟩

end BertiniMain

end MvPolynomial
