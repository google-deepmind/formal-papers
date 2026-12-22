/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.MonomialCurveType
public import PaperLib.NumberTheory.NumericalSemigroup.AlmostSymmetric
public import PaperLib.RingTheory.Gorenstein.AlmostGorenstein

import PaperLib.AlgebraicGeometry.Singularity.MonomialCurveConductor
import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
import PaperLib.RingTheory.Gorenstein.LocalTypeLength
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Almost Gorenstein Characterization of Monomial Curves

This module proves the Barucci–Fröberg characterization of almost Gorensteinness for affine
monomial and toric curves over an arbitrary field `k` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), inside `namespace PaperLib.AddSubmonoid`:

1. **Monomial curve characterization**: for any numerical semigroup `S`, the local ring of
   `AddSubmonoid.monomialCurveScheme k S` at `AddSubmonoid.monomialCurveOrigin k S` is almost
   Gorenstein if and only if `S.IsAlmostSymmetricNumerical`.
2. **Toric curve transfer**: the same characterization holds at `AddSubmonoid.toricCurveOrigin k g`
   on `Spec (.of (MvPolynomial (Fin e) k ⧸ TauCeti.toricIdeal k g))`.
3. **Non-Gorenstein separating witnesses**: `⟨3, 5, 7⟩` (almost Gorenstein of type `2`,
   non-Gorenstein) and `⟨3, 7, 8⟩` (type `2`, not almost Gorenstein).

## Main definitions

No new public definitions; this module operates on `AddSubmonoid.monomialCurveScheme`,
`AddSubmonoid.monomialCurveOrigin`, `AddSubmonoid.toricCurveOrigin`,
`AddSubmonoid.IsAlmostSymmetricNumerical`, and `IsLocalRing.IsAlmostGorenstein`.

## Main results

* `PaperLib.AddSubmonoid.isAlmostGorenstein_monomialCurveOrigin_iff`: Barucci–Fröberg
  characterization of almost Gorensteinness at the origin of an affine monomial curve.
* `PaperLib.AddSubmonoid.isAlmostGorenstein_toricCurveOrigin_iff`: transfer of the
  characterization to the origin of an affine toric curve.
* `PaperLib.AddSubmonoid.isAlmostGorenstein_stalk_closure_three_five_seven`: `⟨3, 5, 7⟩` gives
  an almost Gorenstein monomial curve of Cohen–Macaulay type `2` that is not Gorenstein.
* `PaperLib.AddSubmonoid.not_isAlmostGorenstein_stalk_closure_three_seven_eight`: `⟨3, 7, 8⟩`
  gives a monomial curve of Cohen–Macaulay type `2` that is not almost Gorenstein.

## References

* Valentina Barucci and Ralf Fröberg, *One-Dimensional Almost Gorenstein Rings*,
  *J. Algebra* **188** (1997), no. 2, 418–442, DOI: `10.1006/jabr.1996.6837`.
* Valentina Barucci, Marco D'Anna, and Ralf Fröberg, *Analytically unramified
  one-dimensional semilocal rings and their value semigroups*,
  *J. Pure Appl. Algebra* **147** (2000), no. 3, 215–254, DOI: `10.1016/S0022-4049(98)00160-1`.
* José Carlos Rosales and Pedro A. García-Sánchez, *Numerical Semigroups*,
  Developments in Mathematics, vol. 20, Springer, 2009, DOI: `10.1007/978-1-4419-0160-6`.
* Winfried Bruns and Jürgen Herzog, *Cohen–Macaulay Rings*,
  Cambridge University Press, 1998, DOI: `10.1017/CBO9780511608681`.
* David A. Cox, John B. Little, and Henry K. Schenck, *Toric Varieties*,
  Graduate Studies in Mathematics, vol. 124, Amer. Math. Soc., 2011,
  DOI: `10.1090/gsm/124`.
* Alessio Moscariello, *On the boundedness of the type of an almost Gorenstein monomial curve in
  $\mathbb{A}^5$*, arXiv:2208.14100 (2022) (source licensed under CC BY 4.0).

## Tags

almost Gorenstein ring, monomial curve, toric curve, numerical semigroup, almost symmetric,
canonical ideal
-/

public section

universe u

open AlgebraicGeometry AddSubmonoid IsLocalRing Polynomial
open scoped nonZeroDivisors

namespace PaperLib.AddSubmonoid

section Characterization

private lemma poly_factor_X_pow (k : Type u) [Field k] :
    ∀ n : ℕ, ∀ (p q : k[X]), q ≠ 0 → q.natDegree ≤ n →
      ∃ (m : ℕ) (p₀ q₀ : k[X]), q₀.coeff 0 ≠ 0 ∧ (m = 0 ∨ p₀.coeff 0 ≠ 0) ∧
        p * (X ^ m * q₀) = q * p₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hq hdeg
    by_cases hq0 : q.coeff 0 ≠ 0
    · exact ⟨0, p, q, hq0, Or.inl rfl, by ring⟩
    · have hq0' : q.coeff 0 = 0 := not_not.mp hq0
      obtain ⟨q', hq_eq⟩ := Polynomial.X_dvd_iff.mpr hq0'
      have hq'_ne : q' ≠ 0 := right_ne_zero_of_mul (hq_eq ▸ hq)
      have hdeg_q : q'.natDegree < q.natDegree := by
        rw [hq_eq, Polynomial.natDegree_X_mul hq'_ne]
        exact Nat.lt_succ_self _
      by_cases hp0 : p.coeff 0 = 0
      · obtain ⟨p', hp_eq⟩ := Polynomial.X_dvd_iff.mpr hp0
        obtain ⟨m, p₀, q₀, hq₀, hmp, heq⟩ :=
          ih q'.natDegree (lt_of_lt_of_le hdeg_q hdeg) p' q' hq'_ne le_rfl
        refine ⟨m, p₀, q₀, hq₀, hmp, ?_⟩
        rw [hp_eq, hq_eq]
        calc (X * p') * (X ^ m * q₀) = X * (p' * (X ^ m * q₀)) := by ring
          _ = X * (q' * p₀) := by rw [heq]
          _ = (X * q') * p₀ := by ring
      · obtain ⟨m, p₀, q₀, hq₀, hmp, heq⟩ :=
          ih q'.natDegree (lt_of_lt_of_le hdeg_q hdeg) p q' hq'_ne le_rfl
        have hp₀_ne : p₀.coeff 0 ≠ 0 := by
          rcases hmp with rfl | h
          · intro h0
            have hL : (p * (X ^ 0 * q₀)).coeff 0 ≠ 0 := by
              simp only [pow_zero, one_mul, Polynomial.mul_coeff_zero]
              exact mul_ne_zero hp0 hq₀
            have hR : (q' * p₀).coeff 0 = 0 := by simp [h0]
            exact hL (by rw [heq, hR])
          · exact h
        refine ⟨m + 1, p₀, q₀, hq₀, Or.inr hp₀_ne, ?_⟩
        rw [hq_eq, pow_succ']
        calc p * (X * X ^ m * q₀) = X * (p * (X ^ m * q₀)) := by ring
          _ = X * (q' * p₀) := by rw [heq]
          _ = (X * q') * p₀ := by ring

private lemma coeIdeal_mul_le_one_of_forall_mem {R : Type u} {Q : Type u} [CommRing R] [CommRing Q]
    [Algebra R Q] (m : Ideal R) (ω₀ : FractionalIdeal R⁰ Q)
    (h : ∀ r ∈ m, ∀ z ∈ ω₀, algebraMap R Q r * z ∈ (1 : FractionalIdeal R⁰ Q)) :
    (m : FractionalIdeal R⁰ Q) * ω₀ ≤ 1 := by
  intro x hx
  have hx' : x ∈ ((m : FractionalIdeal R⁰ Q) : Submodule R Q) * (ω₀ : Submodule R Q) := by
    rwa [← FractionalIdeal.coeToSubmodule_mul]
  refine Submodule.mul_induction_on hx' (fun y hy z hz ↦ ?_) fun _ _ ha hb ↦
    ((1 : FractionalIdeal R⁰ Q) : Submodule R Q).add_mem ha hb
  obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
  exact h r hr z hz

private lemma algebraMap_semigroupMonomial_mem_maximalIdeal (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} [(monomialCurveOriginPrime k S).IsPrime]
    {d : ℕ} (hd : d ≠ 0) (hdS : d ∈ S) :
    algebraMap (semigroupSubalgebra k S)
      (Localization.AtPrime (monomialCurveOriginPrime k S))
      (semigroupMonomial k d hdS) ∈
      maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  rw [IsLocalRing.mem_maximalIdeal]
  intro hunit
  rw [IsLocalization.AtPrime.isUnit_to_map_iff R (monomialCurveOriginPrime k S)] at hunit
  apply hunit
  change semigroupMonomial k d hdS ∈ monomialCurveOriginPrime k S
  rw [mem_monomialCurveOriginPrime_iff]
  simp [coe_semigroupMonomial, Polynomial.coeff_X_pow, hd.symm]

private lemma monomialCurveOriginTrunc_mul_eq_zero_of_forall (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    {r : Localization.AtPrime (monomialCurveOriginPrime k S)}
    {v : Localization.AtPrime (polynomialOriginPrime k)}
    {i : Fin S.numericalConductor}
    (hi : S.numericalConductor - 1 - i.val ∈ S)
    (hv : ∀ j : Fin S.numericalConductor,
      j.val ≤ i.val → S.numericalConductor - 1 - j.val ∈ S →
        monomialCurveOriginTrunc k S v j = 0) :
    monomialCurveOriginTrunc k S (monomialCurveOriginAlgHom k S r * v) i = 0 := by
  rw [monomialCurveOriginTrunc_mul]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases haS : a.val ∈ S
  · have hsubS : S.numericalConductor - 1 - (i.val - a.val) ∈ S := by
      rw [show S.numericalConductor - 1 - (i.val - a.val) =
        (S.numericalConductor - 1 - i.val) + a.val by omega]
      exact add_mem hi haS
    rw [hv ⟨i.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ (Nat.sub_le _ _) hsubS,
      mul_zero]
  · have h0 := (mem_range_monomialCurveOriginAlgHom_iff k hS hne _).mp
      ⟨r, rfl⟩ ⟨a.val, lt_of_lt_of_le a.isLt i.isLt⟩ haS
    rw [h0, zero_mul]

private noncomputable def originFracEquiv (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)) ≃+*
      FractionRing (Localization.AtPrime (polynomialOriginPrime k)) :=
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  let _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  let _ : IsFractionRing R (FractionRing V) := isFractionRing_monomialCurveOrigin k hS hne
  (IsLocalization.algEquiv R⁰ (FractionRing R) (FractionRing V)).toRingEquiv

private lemma originFracEquiv_algebraMap (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (x : Localization.AtPrime (monomialCurveOriginPrime k S)) :
    originFracEquiv k hS hne
        (algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))) x) =
      algebraMap (Localization.AtPrime (polynomialOriginPrime k))
        (FractionRing (Localization.AtPrime (polynomialOriginPrime k)))
        (monomialCurveOriginAlgHom k S x) := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  let _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  let _ : IsFractionRing R (FractionRing V) := isFractionRing_monomialCurveOrigin k hS hne
  exact (IsLocalization.algEquiv R⁰ (FractionRing R) (FractionRing V)).commutes x

private noncomputable def originFracMap (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    Localization.AtPrime (polynomialOriginPrime k) →+*
      FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)) :=
  (originFracEquiv k hS hne).symm.toRingHom.comp
    (algebraMap (Localization.AtPrime (polynomialOriginPrime k))
      (FractionRing (Localization.AtPrime (polynomialOriginPrime k))))

private lemma originFracMap_injective (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    Function.Injective (originFracMap k hS hne) :=
  (originFracEquiv k hS hne).symm.injective.comp
    (IsFractionRing.injective (Localization.AtPrime (polynomialOriginPrime k))
      (FractionRing (Localization.AtPrime (polynomialOriginPrime k))))

private lemma originFracEquiv_originFracMap (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (v : Localization.AtPrime (polynomialOriginPrime k)) :
    originFracEquiv k hS hne (originFracMap k hS hne v) =
      algebraMap (Localization.AtPrime (polynomialOriginPrime k))
        (FractionRing (Localization.AtPrime (polynomialOriginPrime k))) v :=
  (originFracEquiv k hS hne).apply_symm_apply _

private lemma originFracMap_smul (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (r : Localization.AtPrime (monomialCurveOriginPrime k S))
    (v : Localization.AtPrime (polynomialOriginPrime k)) :
    algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
        (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))) r *
        originFracMap k hS hne v =
      originFracMap k hS hne (monomialCurveOriginAlgHom k S r * v) := by
  apply (originFracEquiv k hS hne).injective
  rw [map_mul, originFracEquiv_algebraMap, originFracEquiv_originFracMap,
    originFracEquiv_originFracMap, map_mul]

private lemma originFracMap_algHom (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (r : Localization.AtPrime (monomialCurveOriginPrime k S)) :
    originFracMap k hS hne (monomialCurveOriginAlgHom k S r) =
      algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
        (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))) r := by
  apply (originFracEquiv k hS hne).injective
  rw [originFracEquiv_originFracMap, originFracEquiv_algebraMap]

private lemma originFracMap_mem_integralClosure (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (v : Localization.AtPrime (polynomialOriginPrime k)) :
    originFracMap k hS hne v ∈
      integralClosure (Localization.AtPrime (monomialCurveOriginPrime k S))
        (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))) := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  let _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  let _ : IsFractionRing R (FractionRing V) := isFractionRing_monomialCurveOrigin k hS hne
  refine (integralClosure_monomialCurveOrigin_eq k hS hne (originFracMap k hS hne v)).mpr ⟨v, ?_⟩
  change algebraMap V (FractionRing V) v =
    (IsLocalization.algEquiv R⁰ (FractionRing R) (FractionRing V)) (originFracMap k hS hne v)
  have heq : (IsLocalization.algEquiv R⁰ (FractionRing R) (FractionRing V))
      (originFracMap k hS hne v) =
      originFracEquiv k hS hne (originFracMap k hS hne v) := rfl
  rw [heq, originFracEquiv_originFracMap]

private noncomputable def originCanonicalSubmodule (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    Submodule (Localization.AtPrime (monomialCurveOriginPrime k S))
      (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))) where
  carrier := {x | ∃ v : Localization.AtPrime (polynomialOriginPrime k),
    (∀ i : Fin S.numericalConductor,
      S.numericalConductor - 1 - i.val ∈ S → monomialCurveOriginTrunc k S v i = 0) ∧
      originFracMap k hS hne v = x}
  add_mem' := by
    rintro x₁ x₂ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
    refine ⟨v₁ + v₂, fun i hi ↦ ?_, (originFracMap k hS hne).map_add v₁ v₂⟩
    rw [map_add, Pi.add_apply, hv₁ i hi, hv₂ i hi, add_zero]
  zero_mem' := ⟨0, fun _ _ ↦ by simp, (originFracMap k hS hne).map_zero⟩
  smul_mem' := by
    rintro r x ⟨v, hv, rfl⟩
    refine ⟨monomialCurveOriginAlgHom k S r * v, fun i hi ↦
      monomialCurveOriginTrunc_mul_eq_zero_of_forall k hS hne hi fun j _ hj ↦ hv j hj, ?_⟩
    rw [Algebra.smul_def, originFracMap_smul]

private lemma originCanonicalSubmodule_isFractional (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    IsFractional (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
      (originCanonicalSubmodule k hS hne) := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  let zcA : A := semigroupMonomial k c (mem_of_numericalConductor_le hS le_rfl)
  let zc : R := algebraMap A R zcA
  have hzc_ne : zc ≠ 0 := fun h0 ↦ by
    have hV0 := congrArg (monomialCurveOriginAlgHom k S) h0
    rw [monomialCurveOriginAlgHom_apply_algebraMap, map_zero] at hV0
    change algebraMap k[X] V (X ^ c) = 0 at hV0
    exact pow_ne_zero c Polynomial.X_ne_zero
      (IsLocalization.injective V (polynomialOriginPrime k).primeCompl_le_nonZeroDivisors
        (hV0.trans (map_zero _).symm))
  have _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  refine ⟨zc, mem_nonZeroDivisors_of_ne_zero hzc_ne, ?_⟩
  rintro x ⟨v, _, rfl⟩
  obtain ⟨r', hr'⟩ := X_pow_conductor_mul_mem_range_originAlgHom k hS hne v
  refine ⟨r', ?_⟩
  rw [Algebra.smul_def, originFracMap_smul, monomialCurveOriginAlgHom_apply_algebraMap]
  change algebraMap R (FractionRing R) r' = originFracMap k hS hne (algebraMap k[X] V (X ^ c) * v)
  rw [← hr', originFracMap_algHom]

private noncomputable def originCanonicalFrac (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
      (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))) :=
  ⟨originCanonicalSubmodule k hS hne, originCanonicalSubmodule_isFractional k hS hne⟩

private lemma one_le_originCanonicalFrac (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    1 ≤ originCanonicalFrac k hS hne := by
  intro x hx
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff
    (Localization.AtPrime (monomialCurveOriginPrime k S))⁰).mp hx
  refine ⟨monomialCurveOriginAlgHom k S r, fun i hi ↦ ?_, originFracMap_algHom k hS hne r⟩
  refine (mem_range_monomialCurveOriginAlgHom_iff k hS hne _).mp ⟨r, rfl⟩ i fun hiS ↦ ?_
  have hc1 : S.numericalConductor - 1 ∈ S := by
    rw [show S.numericalConductor - 1 = i.val + (S.numericalConductor - 1 - i.val) by omega]
    exact add_mem hiS hi
  exact numericalConductor_sub_one_notMem (numericalConductor_pos hS hne).ne' hc1

private lemma originCanonicalFrac_isRegular (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    PaperLib.FractionalIdeal.IsRegular (originCanonicalFrac k hS hne) := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let Q := FractionRing R
  have _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  exact ⟨1, one_le_originCanonicalFrac k hS hne (FractionalIdeal.one_mem_one R⁰), one_mem Q⁰⟩

private lemma originCanonicalFrac_le_integralClosure (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (monomialCurveOriginPrime k S))]
    [Ring.KrullDimLE 1 (Localization.AtPrime (monomialCurveOriginPrime k S))]
    (hred : IsAnalyticallyReduced (Localization.AtPrime (monomialCurveOriginPrime k S))) :
    originCanonicalFrac k hS hne ≤ hred.integralClosureFractionalIdeal := by
  rintro x ⟨v, _, rfl⟩
  exact originFracMap_mem_integralClosure k hS hne v

private lemma maximalIdeal_mul_originCanonicalFrac_le_one (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    (hAS : S.IsAlmostSymmetricNumerical)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))) *
        originCanonicalFrac k hS hne ≤ 1 := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let c := S.numericalConductor
  have hc_pos : 0 < c := numericalConductor_pos hS hne
  refine coeIdeal_mul_le_one_of_forall_mem (maximalIdeal R) (originCanonicalFrac k hS hne)
    fun r hr z hz ↦ ?_
  obtain ⟨v, hv, rfl⟩ := hz
  have hr_in_range :
      monomialCurveOriginAlgHom k S r * v ∈ Set.range (monomialCurveOriginAlgHom k S) := by
    rw [mem_range_monomialCurveOriginAlgHom_iff k hS hne]
    intro i hi
    rw [monomialCurveOriginTrunc_mul]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
    · have ha_eq : (⟨a.val, lt_of_lt_of_le a.isLt i.isLt⟩ : Fin c) = ⟨0, hc_pos⟩ := Fin.ext ha0
      rw [ha_eq, monomialCurveOriginTrunc_zero_of_mem_maximalIdeal k hS hne hr, zero_mul]
    · by_cases haS : a.val ∈ S
      · have hv0 : monomialCurveOriginTrunc k S v
            ⟨i.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ = 0 := by
          by_contra hv_ne
          have hsub_nS : c - 1 - (i.val - a.val) ∉ S := fun hmem ↦
            hv_ne (hv ⟨i.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ hmem)
          have hia_nS : i.val - a.val ∉ S := fun hmem ↦ by
            have hiS : i.val ∈ S := by
              rw [show i.val = (i.val - a.val) + a.val by omega]
              exact add_mem hmem haS
            exact hi hiS
          rcases (isAlmostSymmetricNumerical_iff_nat hS).mp hAS (i.val - a.val)
              (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt) hia_nS with hcS | ⟨hpf, _⟩
          · exact hsub_nS hcS
          · obtain ⟨t, htS, ht_eq⟩ := (mem_pseudoFrobeniusSet_iff.mp hpf).2 a.val haS ha_pos.ne'
            have hi_eq : t = i.val := by omega
            exact hi (hi_eq ▸ htS)
        rw [hv0, mul_zero]
      · have h0 := (mem_range_monomialCurveOriginAlgHom_iff k hS hne _).mp ⟨r, rfl⟩
          ⟨a.val, lt_of_lt_of_le a.isLt i.isLt⟩ haS
        rw [h0, zero_mul]
  obtain ⟨r', hr'⟩ := hr_in_range
  refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨r', ?_⟩
  rw [originFracMap_smul, ← hr', originFracMap_algHom]

private lemma exists_poly_ratio_fractionRing (k : Type u) [Field k]
    [(polynomialOriginPrime k).IsPrime]
    (z : FractionRing (Localization.AtPrime (polynomialOriginPrime k))) :
    ∃ p q : k[X], q ≠ 0 ∧
      z * algebraMap k[X] (FractionRing (Localization.AtPrime (polynomialOriginPrime k))) q =
        algebraMap k[X] (FractionRing (Localization.AtPrime (polynomialOriginPrime k))) p := by
  let V := Localization.AtPrime (polynomialOriginPrime k)
  obtain ⟨v₁, v₂, hv₂, hv_eq⟩ := IsFractionRing.div_surjective (A := V) z
  obtain ⟨⟨p₁, q₁⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (polynomialOriginPrime k).primeCompl v₁
  obtain ⟨⟨p₂, q₂⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (polynomialOriginPrime k).primeCompl v₂
  have hp₂_ne : p₂ ≠ 0 := fun hp20 ↦ by
    apply nonZeroDivisors.ne_zero hv₂
    simp [hp20]
  have hq₁0 : (q₁ : k[X]).coeff 0 ≠ 0 :=
    fun h ↦ q₁.property ((mem_polynomialOriginPrime_iff k).mpr h)
  refine ⟨p₁ * q₂.val, q₁.val * p₂, mul_ne_zero (fun h0 ↦ hq₁0 (by simp [h0])) hp₂_ne, ?_⟩
  have hmk1 : algebraMap V (FractionRing V) (IsLocalization.mk' V p₁ q₁) *
      algebraMap k[X] (FractionRing V) q₁.val = algebraMap k[X] (FractionRing V) p₁ := by
    change algebraMap V (FractionRing V) (IsLocalization.mk' V p₁ q₁) *
        algebraMap V (FractionRing V) (algebraMap k[X] V q₁.val) =
      algebraMap V (FractionRing V) (algebraMap k[X] V p₁)
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec']
  have hmk2 : algebraMap V (FractionRing V) (IsLocalization.mk' V p₂ q₂) *
      algebraMap k[X] (FractionRing V) q₂.val = algebraMap k[X] (FractionRing V) p₂ := by
    change algebraMap V (FractionRing V) (IsLocalization.mk' V p₂ q₂) *
        algebraMap V (FractionRing V) (algebraMap k[X] V q₂.val) =
      algebraMap V (FractionRing V) (algebraMap k[X] V p₂)
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec']
  have hv₂Q_ne : algebraMap V (FractionRing V) (IsLocalization.mk' V p₂ q₂) ≠ 0 :=
    fun h0 ↦ nonZeroDivisors.ne_zero hv₂
      ((IsFractionRing.injective V (FractionRing V)) (h0.trans (map_zero _).symm))
  have hmul_div : z * algebraMap V (FractionRing V) (IsLocalization.mk' V p₂ q₂) =
      algebraMap V (FractionRing V) (IsLocalization.mk' V p₁ q₁) := by
    rw [← hv_eq, div_mul_cancel₀ _ hv₂Q_ne]
  rw [map_mul, map_mul]
  calc z * (algebraMap k[X] (FractionRing V) q₁.val * algebraMap k[X] (FractionRing V) p₂)
      = z * (algebraMap k[X] (FractionRing V) q₁.val *
          (algebraMap V (FractionRing V) (IsLocalization.mk' V p₂ q₂) *
            algebraMap k[X] (FractionRing V) q₂.val)) := by rw [hmk2]
    _ = (z * algebraMap V (FractionRing V) (IsLocalization.mk' V p₂ q₂)) *
          (algebraMap k[X] (FractionRing V) q₁.val * algebraMap k[X] (FractionRing V) q₂.val) := by
          ring
    _ = algebraMap V (FractionRing V) (IsLocalization.mk' V p₁ q₁) *
          (algebraMap k[X] (FractionRing V) q₁.val * algebraMap k[X] (FractionRing V) q₂.val) := by
          rw [hmul_div]
    _ = (algebraMap V (FractionRing V) (IsLocalization.mk' V p₁ q₁) *
          algebraMap k[X] (FractionRing V) q₁.val) * algebraMap k[X] (FractionRing V) q₂.val := by
          ring
    _ = algebraMap k[X] (FractionRing V) p₁ * algebraMap k[X] (FractionRing V) q₂.val := by
          rw [hmk1]

private lemma mem_originFracMap_of_mem_colon_originCanonicalFrac (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))))
    (x : FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))
    (hx : x ∈ PaperLib.FractionalIdeal.colon (originCanonicalFrac k hS hne)
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))) hM_reg) :
    ∃ v : Localization.AtPrime (polynomialOriginPrime k), x = originFracMap k hS hne v := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let Q := FractionRing R
  let c := S.numericalConductor
  have hc_pos : 0 < c := numericalConductor_pos hS hne
  have _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  obtain ⟨p, q, hq_ne, hpq_eq⟩ := exists_poly_ratio_fractionRing k (originFracEquiv k hS hne x)
  obtain ⟨m, p₀, q₀, hq₀, hmp, hpq₀⟩ := poly_factor_X_pow k q.natDegree p q hq_ne le_rfl
  let q₀P : (polynomialOriginPrime k).primeCompl :=
    ⟨q₀, fun h ↦ hq₀ ((mem_polynomialOriginPrime_iff k).mp h)⟩
  have hq_neQ : algebraMap k[X] (FractionRing V) q ≠ 0 := fun h0 ↦ hq_ne <| by
    have hV0 : algebraMap k[X] V q = algebraMap k[X] V 0 :=
      IsFractionRing.injective V (FractionRing V) <| by
        simpa only [map_zero, IsScalarTower.algebraMap_apply k[X] V (FractionRing V)] using h0
    exact IsLocalization.injective V (polynomialOriginPrime k).primeCompl_le_nonZeroDivisors hV0
  have hq₀_neQ : algebraMap k[X] (FractionRing V) q₀ ≠ 0 := fun h0 ↦ by
    have hV0 : algebraMap k[X] V q₀ = algebraMap k[X] V 0 :=
      IsFractionRing.injective V (FractionRing V) <| by
        simpa only [map_zero, IsScalarTower.algebraMap_apply k[X] V (FractionRing V)] using h0
    have hX0 := IsLocalization.injective V
      (polynomialOriginPrime k).primeCompl_le_nonZeroDivisors hV0
    exact hq₀ (by simp [hX0])
  have hmkq₀ : ∀ rPoly : k[X],
      algebraMap V (FractionRing V) (IsLocalization.mk' V rPoly q₀P) *
        algebraMap k[X] (FractionRing V) q₀ = algebraMap k[X] (FractionRing V) rPoly := by
    intro rPoly
    change algebraMap V (FractionRing V) (IsLocalization.mk' V rPoly q₀P) *
        algebraMap V (FractionRing V) (algebraMap k[X] V q₀P.val) =
      algebraMap V (FractionRing V) (algebraMap k[X] V rPoly)
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec']
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨IsLocalization.mk' V p₀ q₀P, (originFracEquiv k hS hne).injective ?_⟩
    rw [originFracEquiv_originFracMap]
    apply mul_right_cancel₀ hq_neQ
    apply mul_right_cancel₀ hq₀_neQ
    calc originFracEquiv k hS hne x * algebraMap k[X] (FractionRing V) q *
          algebraMap k[X] (FractionRing V) q₀
        = algebraMap k[X] (FractionRing V) p * algebraMap k[X] (FractionRing V) q₀ := by
            rw [hpq_eq]
      _ = algebraMap k[X] (FractionRing V) (p * q₀) := (map_mul _ _ _).symm
      _ = algebraMap k[X] (FractionRing V) (p₀ * q) := by
            congr 1; simp only [pow_zero, one_mul] at hpq₀; rw [mul_comm p₀ q, ← hpq₀]
      _ = (algebraMap V (FractionRing V) (IsLocalization.mk' V p₀ q₀P) *
            algebraMap k[X] (FractionRing V) q₀) * algebraMap k[X] (FractionRing V) q := by
            rw [hmkq₀, map_mul]
      _ = algebraMap V (FractionRing V) (IsLocalization.mk' V p₀ q₀P) *
            algebraMap k[X] (FractionRing V) q * algebraMap k[X] (FractionRing V) q₀ := by ring
  · exfalso
    have hp₀_ne : p₀.coeff 0 ≠ 0 := hmp.resolve_left hm_pos.ne'
    let s := c + m - 1
    have hsS : s ∈ S := mem_of_numericalConductor_le hS (by omega)
    let rs : R := algebraMap A R (semigroupMonomial k s hsS)
    have hrs_max : rs ∈ maximalIdeal R :=
      algebraMap_semigroupMonomial_mem_maximalIdeal k (by omega) hsS
    have hrs_x : algebraMap R Q rs * x ∈ originCanonicalFrac k hS hne := by
      rw [mul_comm]
      exact (PaperLib.FractionalIdeal.mem_colon_iff.mp hx) (algebraMap R Q rs)
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hrs_max)
    obtain ⟨v, hvω, hv_eq⟩ := hrs_x
    let wV := IsLocalization.mk' V (X ^ (c - 1) * p₀) q₀P
    -- Step: identify `v` with `(X ^ (c - 1) * p₀) / q₀` in `V` via `FractionRing V`.
    have hv_w : v = wV := by
      apply IsFractionRing.injective V (FractionRing V)
      apply mul_right_cancel₀ hq_neQ
      apply mul_right_cancel₀ hq₀_neQ
      have heQ_rs : originFracEquiv k hS hne (algebraMap R Q rs * x) =
          algebraMap k[X] (FractionRing V) (X ^ s) * originFracEquiv k hS hne x := by
        rw [map_mul, originFracEquiv_algebraMap, monomialCurveOriginAlgHom_apply_algebraMap]
        rfl
      have heQ_v : originFracEquiv k hS hne (algebraMap R Q rs * x) =
          algebraMap V (FractionRing V) v := by
        rw [← hv_eq, originFracEquiv_originFracMap]
      have hs_split : (X : k[X]) ^ s = X ^ (c - 1) * X ^ m := by
        rw [← pow_add, show c - 1 + m = s by omega]
      calc algebraMap V (FractionRing V) v * algebraMap k[X] (FractionRing V) q *
            algebraMap k[X] (FractionRing V) q₀
          = (algebraMap k[X] (FractionRing V) (X ^ s) *
              (originFracEquiv k hS hne x * algebraMap k[X] (FractionRing V) q)) *
              algebraMap k[X] (FractionRing V) q₀ := by rw [← heQ_v, heQ_rs]; ring
        _ = algebraMap k[X] (FractionRing V) (X ^ s * p * q₀) := by
              rw [hpq_eq, ← map_mul, ← map_mul]
        _ = algebraMap k[X] (FractionRing V) ((X ^ (c - 1) * p₀) * q) := by
              congr 1
              rw [hs_split]
              calc (X ^ (c - 1) * X ^ m) * p * q₀
                  = X ^ (c - 1) * (p * (X ^ m * q₀)) := by ring
                _ = X ^ (c - 1) * (q * p₀) := by rw [hpq₀]
                _ = (X ^ (c - 1) * p₀) * q := by ring
        _ = (algebraMap V (FractionRing V) wV * algebraMap k[X] (FractionRing V) q₀) *
              algebraMap k[X] (FractionRing V) q := by rw [hmkq₀, map_mul]
        _ = algebraMap V (FractionRing V) wV * algebraMap k[X] (FractionRing V) q *
              algebraMap k[X] (FractionRing V) q₀ := by ring
    -- Step: evaluate the `(c - 1)`-st truncated coefficient of `wV` to contradict `p₀.coeff 0 ≠ 0`.
    have hv_c1 : monomialCurveOriginTrunc k S v ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos⟩ = 0 :=
      hvω ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos⟩
        (by dsimp only [c]; rw [Nat.sub_self]; exact S.zero_mem)
    have hw_split : wV =
        algebraMap k[X] V (X ^ (c - 1) * p₀) * IsLocalization.mk' V 1 q₀P := by
      apply (IsLocalization.map_units V q₀P).mul_left_cancel
      calc algebraMap k[X] V q₀P.val * wV
          = algebraMap k[X] V (X ^ (c - 1) * p₀) := IsLocalization.mk'_spec' V _ q₀P
        _ = algebraMap k[X] V (X ^ (c - 1) * p₀) *
              (algebraMap k[X] V q₀P.val * IsLocalization.mk' V 1 q₀P) := by
              rw [IsLocalization.mk'_spec', map_one, mul_one]
        _ = algebraMap k[X] V q₀P.val *
              (algebraMap k[X] V (X ^ (c - 1) * p₀) * IsLocalization.mk' V 1 q₀P) := by ring
    rw [hv_w, hw_split, monomialCurveOriginTrunc_mul] at hv_c1
    have hsum_c1 : (∑ a : Fin (c - 1 + 1),
        monomialCurveOriginTrunc k S (algebraMap k[X] V (X ^ (c - 1) * p₀))
          ⟨a.val, lt_of_lt_of_le a.isLt (Nat.sub_lt hc_pos Nat.one_pos)⟩ *
        monomialCurveOriginTrunc k S (IsLocalization.mk' V 1 q₀P)
          ⟨c - 1 - a.val, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hc_pos Nat.one_pos)⟩) =
        p₀.coeff 0 *
          monomialCurveOriginTrunc k S (IsLocalization.mk' V 1 q₀P) ⟨0, hc_pos⟩ := by
      rw [Finset.sum_eq_single ⟨c - 1, Nat.lt_succ_self _⟩]
      · rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow_mul']
        simp
      · intro a _ ha
        rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow_mul']
        have ha_lt : a.val < c - 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt)
          (fun h ↦ ha (Fin.ext h))
        simp [Nat.not_le_of_lt ha_lt]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum_c1] at hv_c1
    have hq₀_inv : q₀.coeff 0 *
        monomialCurveOriginTrunc k S (IsLocalization.mk' V 1 q₀P) ⟨0, hc_pos⟩ = 1 := by
      have h1 : algebraMap k[X] V q₀P.val * IsLocalization.mk' V 1 q₀P = 1 := by
        rw [IsLocalization.mk'_spec', map_one]
      have ht := congrArg (fun z ↦ monomialCurveOriginTrunc k S z ⟨0, hc_pos⟩) h1
      rw [monomialCurveOriginTrunc_mul, Fin.sum_univ_one] at ht
      simp only [Fin.val_zero, tsub_zero] at ht
      rw [← map_one (algebraMap k[X] V), monomialCurveOriginTrunc_algebraMap,
        monomialCurveOriginTrunc_algebraMap] at ht
      simpa using ht
    have hinv_ne :
        monomialCurveOriginTrunc k S (IsLocalization.mk' V 1 q₀P) ⟨0, hc_pos⟩ ≠ 0 :=
      fun h0 ↦ by simp [h0] at hq₀_inv
    exact mul_ne_zero hp₀_ne hinv_ne hv_c1

private def originColonCond (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime]
    (v : Localization.AtPrime (polynomialOriginPrime k)) : Prop :=
  ∀ i : Fin S.numericalConductor,
    i.val < S.numericalConductor - 1 → S.numericalConductor - 1 - i.val ∈ S →
      monomialCurveOriginTrunc k S v i = 0

private lemma originFracMap_mem_colon_originCanonicalFrac_iff (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))))
    (v : Localization.AtPrime (polynomialOriginPrime k)) :
    originFracMap k hS hne v ∈
      PaperLib.FractionalIdeal.colon (originCanonicalFrac k hS hne)
        (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
          FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
            (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))) hM_reg ↔
      originColonCond k S v := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let Q := FractionRing R
  let c := S.numericalConductor
  have hc_pos : 0 < c := numericalConductor_pos hS hne
  have _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  refine ⟨fun hv i hi_lt hiS ↦ ?_, fun hv ↦ ?_⟩
  · -- Step: test membership in the colon against `X^{c - 1 - i} ∈ maximalIdeal R`.
    let d := c - 1 - i.val
    let rd : R := algebraMap A R (semigroupMonomial k d hiS)
    have hrd_max : rd ∈ maximalIdeal R :=
      algebraMap_semigroupMonomial_mem_maximalIdeal k (by omega) hiS
    have hrd_v : algebraMap R Q rd * originFracMap k hS hne v ∈ originCanonicalFrac k hS hne := by
      rw [mul_comm]
      exact (PaperLib.FractionalIdeal.mem_colon_iff.mp hv) (algebraMap R Q rd)
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hrd_max)
    obtain ⟨w, hwω, hweq⟩ := hrd_v
    have hEq : monomialCurveOriginAlgHom k S rd * v = w :=
      originFracMap_injective k hS hne (by rw [← originFracMap_smul, hweq])
    have hc1_zero := hwω ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos⟩
      (by dsimp only [c]; rw [Nat.sub_self]; exact S.zero_mem)
    rw [← hEq, monomialCurveOriginTrunc_mul, monomialCurveOriginAlgHom_apply_algebraMap,
      coe_semigroupMonomial] at hc1_zero
    have hd_lt : d < c - 1 + 1 := by omega
    rw [Finset.sum_eq_single ⟨d, hd_lt⟩] at hc1_zero
    · rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow] at hc1_zero
      have hsub_i : (⟨c - 1 - d, lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt hc_pos Nat.one_pos)⟩ : Fin c) = i := Fin.ext (by dsimp only [c, d]; omega)
      simpa [hsub_i] using hc1_zero
    · intro a _ ha
      rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow]
      have hne_d : d ≠ a.val := fun h ↦ ha (Fin.ext h.symm)
      simp [hne_d.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · -- Step: multiply any `r ∈ maximalIdeal R` by `v` and check the canonical truncation condition.
    rw [PaperLib.FractionalIdeal.mem_colon_iff]
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    refine ⟨monomialCurveOriginAlgHom k S r * v, fun j hjS ↦ ?_, ?_⟩
    · rw [monomialCurveOriginTrunc_mul]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
      · have ha_eq : (⟨a.val, lt_of_lt_of_le a.isLt j.isLt⟩ : Fin c) = ⟨0, hc_pos⟩ := Fin.ext ha0
        rw [ha_eq, monomialCurveOriginTrunc_zero_of_mem_maximalIdeal k hS hne hr, zero_mul]
      · by_cases haS : a.val ∈ S
        · have hsub_lt : j.val - a.val < c - 1 := by omega
          have hsub_S : c - 1 - (j.val - a.val) ∈ S := by
            rw [show c - 1 - (j.val - a.val) = (c - 1 - j.val) + a.val by omega]
            exact add_mem hjS haS
          rw [hv ⟨j.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ hsub_lt hsub_S, mul_zero]
        · have h0 := (mem_range_monomialCurveOriginAlgHom_iff k hS hne _).mp ⟨r, rfl⟩
            ⟨a.val, lt_of_lt_of_le a.isLt j.isLt⟩ haS
          rw [h0, zero_mul]
    · rw [mul_comm (originFracMap k hS hne v), originFracMap_smul]

private lemma length_eq_one_of_quot_equiv_k {k R V : Type u} [Field k] [CommRing R]
    [IsLocalRing R] [Algebra k R]
    (hsurj : Function.Surjective ((residue R).comp (algebraMap k R)))
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
    (W : Submodule R V) (N : Submodule R ↥W)
    (L : V →ₗ[k] k) (hker : ∀ v : ↥W, L v.val = 0 ↔ v ∈ N)
    (hsurjL : ∃ v : ↥W, L v.val = 1) :
    Module.length R (↥W ⧸ N) = 1 := by
  let instSMulW : SMul k ↥W :=
    ⟨fun a v ↦ ⟨a • v.val, (W.restrictScalars k).smul_mem a v.property⟩⟩
  let _ : SMul k ↥W := instSMulW
  let instModW : Module k ↥W :=
    Function.Injective.module k W.subtype.toAddMonoidHom Subtype.val_injective fun _ _ ↦ rfl
  let _ : Module k ↥W := instModW
  let instTowerW : IsScalarTower k R ↥W := ⟨fun c r v ↦ Subtype.ext (smul_assoc c r v.val)⟩
  let _ : IsScalarTower k R ↥W := instTowerW
  let Nk : Submodule k ↥W :=
    @Submodule.restrictScalars k R ↥W _ _ _ instModW _ _ instTowerW N
  let instModQ : Module k (↥W ⧸ N) := @Submodule.Quotient.module k ↥W _ _ instModW Nk
  let _ : Module k (↥W ⧸ N) := instModQ
  let instTowerQ : IsScalarTower k R (↥W ⧸ N) :=
    ⟨fun c r z ↦ Quotient.inductionOn z fun v ↦ congrArg Submodule.Quotient.mk (smul_assoc c r v)⟩
  let _ : IsScalarTower k R (↥W ⧸ N) := instTowerQ
  let LW : ↥W →ₗ[k] k :=
    { toFun := fun v ↦ L v.val
      map_add' := fun v₁ v₂ ↦ L.map_add v₁.val v₂.val
      map_smul' := fun a v ↦ L.map_smul a v.val }
  have hkerLW : LinearMap.ker LW = Nk := by
    ext v
    exact hker v
  have hsurjLW : Function.Surjective LW := fun a ↦ by
    obtain ⟨v, hv⟩ := hsurjL
    refine ⟨a • v, ?_⟩
    change L (a • v.val) = a
    rw [L.map_smul, hv, smul_eq_mul, mul_one]
  have hquotL : (↥W ⧸ N) ≃ₗ[k] k :=
    (@Submodule.quotEquivOfEq k ↥W _ _ instModW (LinearMap.ker LW) Nk hkerLW).symm.trans
      (LW.quotKerEquivOfSurjective hsurjLW)
  let instFinQ : Module.Finite k (↥W ⧸ N) :=
    @Module.Finite.equiv k k (↥W ⧸ N) _ _ _ _ instModQ _ hquotL.symm
  have hfin1 : @Module.finrank k (↥W ⧸ N) _ _ instModQ = 1 := by
    rw [hquotL.finrank_eq, Module.finrank_self]
  exact @IsLocalRing.length_eq_finrank_of_residue_surjective k _ R _ _ _ hsurj 1 (↥W ⧸ N)
    _ _ instModQ instTowerQ instFinQ hfin1

private noncomputable def originSubV (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r) :
    Submodule (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) where
  carrier := {v | ∀ i : Fin S.numericalConductor,
    S.numericalConductor - 1 - i.val ∈ S → monomialCurveOriginTrunc k S v i = 0}
  add_mem' hv₁ hv₂ i hi := by
    rw [map_add, Pi.add_apply, hv₁ i hi, hv₂ i hi, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' r v hv i hi := by
    rw [Algebra.smul_def, hAlg r]
    exact monomialCurveOriginTrunc_mul_eq_zero_of_forall k hS hne hi fun j _ hj ↦ hv j hj

private noncomputable def originColonV (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r) :
    Submodule (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) where
  carrier := {v | originColonCond k S v}
  add_mem' hv₁ hv₂ i hi_lt hiS := by
    rw [map_add, Pi.add_apply, hv₁ i hi_lt hiS, hv₂ i hi_lt hiS, add_zero]
  zero_mem' _ _ _ := by simp
  smul_mem' r v hv i hi_lt hiS := by
    rw [Algebra.smul_def, hAlg r]
    exact monomialCurveOriginTrunc_mul_eq_zero_of_forall k hS hne hiS
      fun j hj_le hjS ↦ hv j (lt_of_le_of_lt hj_le hi_lt) hjS

private noncomputable def originColonToFrac (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r)
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))) :
    ↥(originColonV k hS hne hAlg) →ₗ[Localization.AtPrime (monomialCurveOriginPrime k S)]
      ↥(PaperLib.FractionalIdeal.colon (originCanonicalFrac k hS hne)
        (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
          FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
            (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))
        hM_reg :
        Submodule (Localization.AtPrime (monomialCurveOriginPrime k S))
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))) where
  toFun v := ⟨originFracMap k hS hne v.val, FractionalIdeal.mem_coeToSubmodule.mpr
    ((originFracMap_mem_colon_originCanonicalFrac_iff k hS hne hM_reg v.val).mpr v.property)⟩
  map_add' v₁ v₂ := Subtype.ext ((originFracMap k hS hne).map_add v₁.val v₂.val)
  map_smul' r v := Subtype.ext <| by
    change originFracMap k hS hne (r • v.val) = r • originFracMap k hS hne v.val
    rw [Algebra.smul_def, hAlg r, Algebra.smul_def, originFracMap_smul]

private lemma originColonToFrac_bijective (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r)
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))) :
    Function.Bijective (originColonToFrac k hS hne hAlg hM_reg) := by
  refine ⟨fun v₁ v₂ h ↦
    Subtype.ext (originFracMap_injective k hS hne (congrArg Subtype.val h)), fun x ↦ ?_⟩
  obtain ⟨v, hv⟩ := mem_originFracMap_of_mem_colon_originCanonicalFrac k hS hne hM_reg x.val
    (FractionalIdeal.mem_coeToSubmodule.mp x.property)
  have hx' : originFracMap k hS hne v ∈
      PaperLib.FractionalIdeal.colon (originCanonicalFrac k hS hne)
        (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
          FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
            (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))) hM_reg := by
    rw [← hv]
    exact FractionalIdeal.mem_coeToSubmodule.mp x.property
  exact ⟨⟨v, (originFracMap_mem_colon_originCanonicalFrac_iff k hS hne hM_reg v).mp hx'⟩,
    Subtype.ext hv.symm⟩

private noncomputable def originColonEquiv (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r)
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))) :
    ↥(originColonV k hS hne hAlg) ≃ₗ[Localization.AtPrime (monomialCurveOriginPrime k S)]
      ↥(PaperLib.FractionalIdeal.colon (originCanonicalFrac k hS hne)
        (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
          FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
            (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))
        hM_reg :
        Submodule (Localization.AtPrime (monomialCurveOriginPrime k S))
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))) :=
  LinearEquiv.ofBijective (originColonToFrac k hS hne hAlg hM_reg)
    (originColonToFrac_bijective k hS hne hAlg hM_reg)

private lemma originColonEquiv_coe (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r)
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))))
    (v : ↥(originColonV k hS hne hAlg)) :
    ((originColonEquiv k hS hne hAlg hM_reg).toLinearMap v :
      FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))) =
    originFracMap k hS hne v.val := rfl

private lemma originColonEquiv_map_sub (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r)
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))) :
    let R := Localization.AtPrime (monomialCurveOriginPrime k S)
    let Q := FractionRing R
    let mF : FractionalIdeal R⁰ Q := (maximalIdeal R : FractionalIdeal R⁰ Q)
    let ω₀ := originCanonicalFrac k hS hne
    let ωSubV := originSubV k hS hne hAlg
    let ωColonV := originColonV k hS hne hAlg
    (ωSubV.comap ωColonV.subtype).map (originColonEquiv k hS hne hAlg hM_reg).toLinearMap =
      (ω₀ : Submodule R Q).comap
        (PaperLib.FractionalIdeal.colon ω₀ mF hM_reg : Submodule R Q).subtype := by
  intro _ Q mF ω₀ ωSubV ωColonV
  refine le_antisymm ?_ ?_
  · rintro x ⟨v, hvN, hvx⟩
    have hv1 : (x : Q) = originFracMap k hS hne v.val := by
      rw [← hvx, originColonEquiv_coe]
    have hv' : ∀ i : Fin S.numericalConductor,
        S.numericalConductor - 1 - i.val ∈ S → monomialCurveOriginTrunc k S v.val i = 0 := hvN
    change (x : Q) ∈ ω₀
    rw [hv1]
    exact ⟨v.val, hv', rfl⟩
  · intro x hx
    have hx' : x.val ∈ ω₀ := FractionalIdeal.mem_coeToSubmodule.mp hx
    obtain ⟨w, hw_mem, hwx⟩ := hx'
    have hw_col : w ∈ ωColonV := fun i _ hiS ↦ hw_mem i hiS
    have hwN : (⟨w, hw_col⟩ : ↥ωColonV) ∈ ωSubV.comap ωColonV.subtype := hw_mem
    refine ⟨⟨w, hw_col⟩, hwN, Subtype.ext ?_⟩
    rw [originColonEquiv_coe]
    exact hwx

private lemma linearEquiv_quotient_length_eq {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (P₁ : Submodule R M₁) (P₂ : Submodule R M₂) (e : M₁ ≃ₗ[R] M₂)
    (he : P₁.map e.toLinearMap = P₂) :
    Module.length R (M₂ ⧸ P₂) = Module.length R (M₁ ⧸ P₁) :=
  (Submodule.Quotient.equiv P₁ P₂ e he).length_eq.symm

private lemma length_originCanonicalFrac_colon_eq_V (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r)
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))) :
    let R := Localization.AtPrime (monomialCurveOriginPrime k S)
    let Q := FractionRing R
    let mF : FractionalIdeal R⁰ Q := (maximalIdeal R : FractionalIdeal R⁰ Q)
    let ω₀ := originCanonicalFrac k hS hne
    let ωSubV := originSubV k hS hne hAlg
    let ωColonV := originColonV k hS hne hAlg
    Module.length R (↥(PaperLib.FractionalIdeal.colon ω₀ mF hM_reg : Submodule R Q) ⧸
      (ω₀ : Submodule R Q).comap
        (PaperLib.FractionalIdeal.colon ω₀ mF hM_reg : Submodule R Q).subtype) =
    Module.length R (↥ωColonV ⧸ ωSubV.comap ωColonV.subtype) := by
  intro R Q mF ω₀ ωSubV ωColonV
  exact linearEquiv_quotient_length_eq (ωSubV.comap ωColonV.subtype)
    ((ω₀ : Submodule R Q).comap
      (PaperLib.FractionalIdeal.colon ω₀ mF hM_reg : Submodule R Q).subtype)
    (originColonEquiv k hS hne hAlg hM_reg)
    (originColonEquiv_map_sub k hS hne hAlg hM_reg)

private lemma length_originColonV_quot_eq_one (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    [Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    [IsScalarTower k (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k))]
    (hAlg : ∀ r, algebraMap (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) r = monomialCurveOriginAlgHom k S r) :
    let R := Localization.AtPrime (monomialCurveOriginPrime k S)
    let ωSubV := originSubV k hS hne hAlg
    let ωColonV := originColonV k hS hne hAlg
    Module.length R (↥ωColonV ⧸ ωSubV.comap ωColonV.subtype) = 1 := by
  intro R ωSubV ωColonV
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  have hc_pos : 0 < c := numericalConductor_pos hS hne
  let N : Submodule R ↥ωColonV := ωSubV.comap ωColonV.subtype
  let L : V →ₗ[k] k :=
    { toFun := fun v ↦ monomialCurveOriginTrunc k S v ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos⟩
      map_add' := fun v₁ v₂ ↦ by simp
      map_smul' := fun a v ↦ by simp }
  have hkerL : ∀ v : ↥ωColonV, L v.val = 0 ↔ v ∈ N := fun v ↦ by
    refine ⟨fun hL i hiS ↦ ?_, fun hvN ↦ hvN ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos⟩
      (by dsimp only [c]; rw [Nat.sub_self]; exact S.zero_mem)⟩
    rcases lt_or_ge i.val (c - 1) with hi_lt | hi_ge
    · exact v.property i hi_lt hiS
    · have hi_eq : i = ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos⟩ :=
        Fin.ext (by have := i.isLt; dsimp; omega)
      exact hi_eq ▸ hL
  have hsurjL : ∃ v : ↥ωColonV, L v.val = 1 := by
    let v : V := algebraMap k[X] V (X ^ (c - 1))
    have hv_col : v ∈ ωColonV := fun i hi_lt _ ↦ by
      change monomialCurveOriginTrunc k S (algebraMap k[X] V (X ^ (c - 1))) i = 0
      rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)
    refine ⟨⟨v, hv_col⟩, ?_⟩
    change monomialCurveOriginTrunc k S (algebraMap k[X] V (X ^ (c - 1)))
      ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos⟩ = 1
    rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow]
    simp
  exact length_eq_one_of_quot_equiv_k (surjective_residue_monomialCurveOrigin k S)
    ωColonV N L hkerL hsurjL

private lemma length_originCanonicalFrac_colon_eq_one (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (hM_reg : PaperLib.FractionalIdeal.IsRegular
      (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S)) :
        FractionalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))⁰
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))) :
    let R := Localization.AtPrime (monomialCurveOriginPrime k S)
    let Q := FractionRing R
    let mF : FractionalIdeal R⁰ Q := (maximalIdeal R : FractionalIdeal R⁰ Q)
    let ω₀ := originCanonicalFrac k hS hne
    Module.length R (↥(PaperLib.FractionalIdeal.colon ω₀ mF hM_reg : Submodule R Q) ⧸
      (ω₀ : Submodule R Q).comap
        (PaperLib.FractionalIdeal.colon ω₀ mF hM_reg : Submodule R Q).subtype) = 1 := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  let _ : IsScalarTower k R V := IsScalarTower.of_algebraMap_eq fun a ↦
    ((monomialCurveOriginAlgHom k S).commutes a).symm
  have hAlg : ∀ r : R, algebraMap R V r = monomialCurveOriginAlgHom k S r := fun _ ↦ rfl
  exact (length_originCanonicalFrac_colon_eq_V k hS hne hAlg hM_reg).trans
    (length_originColonV_quot_eq_one k hS hne hAlg)

private lemma isAlmostGorenstein_origin_iff (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    IsAlmostGorenstein (Localization.AtPrime (monomialCurveOriginPrime k S)) ↔
      S.IsAlmostSymmetricNumerical := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let Q := FractionRing R
  have _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  have hdimR : ringKrullDim R = 1 := ringKrullDim_monomialCurveOrigin_eq_one k hS hne
  have _ : IsNoetherianRing R := isNoetherianRing_monomialCurveOrigin k S
  have hred : IsAnalyticallyReduced R := isAnalyticallyReduced_monomialCurveOrigin k hS hne
  have _ : IsReduced R := hred.isReduced
  have _ : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one hdimR
  refine ⟨fun hAG ↦ ?_, fun hAS ↦ ?_⟩
  · -- Step: combine Barucci–Fröberg colength identity with `n(S)`, `g(S)`, and `t(S)`.
    have hbf := hAG.length_conductor_add_moduleType_eq hred
    rw [length_quotient_conductor_monomialCurveOrigin k hS hne,
      length_integralClosure_quot_one_monomialCurveOrigin k hS hne] at hbf
    obtain ⟨eStalk⟩ := exists_ringEquiv_monomialCurveOrigin_stalk k S
    have hCM_stalk := isCohenMacaulay_monomialCurveOrigin k hS
    have hdim_stalk := ringKrullDim_monomialCurveOrigin_eq_one_of_isNumericalSemigroup k hS
    have htype_R : moduleType (ModuleCat.of R R) = S.numericalType := by
      rw [← IsLocalRing.moduleType_eq_of_ringEquiv_of_ringKrullDim_eq_one eStalk hdim_stalk]
      exact moduleType_monomialCurveOrigin_eq k hS
    rw [htype_R] at hbf
    have hnat : S.sporadicCount + S.numericalType = S.numericalGenus + 1 := by
      exact_mod_cast hbf
    have hsum := S.numericalGenus_add_sporadicCount hS
    exact (isAlmostSymmetricNumerical_iff_eq hS).mpr (by omega)
  · -- Step: verify `originCanonicalFrac` is normalized canonical with `m_R * ω₀ ≤ 1`.
    have _ : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdimR.le
    let ω₀ := originCanonicalFrac k hS hne
    let mF : FractionalIdeal R⁰ Q := (maximalIdeal R : FractionalIdeal R⁰ Q)
    have hω₀_reg : PaperLib.FractionalIdeal.IsRegular ω₀ := originCanonicalFrac_isRegular k hS hne
    have hM_reg : PaperLib.FractionalIdeal.IsRegular mF :=
      PaperLib.FractionalIdeal.isRegular_maximalIdeal_of_isCohenMacaulay (R := R) (Q := Q) hdimR
    have hω₀_can : PaperLib.FractionalIdeal.IsCanonical ω₀ :=
      (PaperLib.FractionalIdeal.isCanonical_iff_length_colon_maximalIdeal_eq_one
        hdimR hω₀_reg hM_reg).mpr
          (length_originCanonicalFrac_colon_eq_one k hS hne hM_reg)
    exact isAlmostGorenstein_of_normalized_canonical hred hdimR hω₀_can
      (one_le_originCanonicalFrac k hS hne)
      (originCanonicalFrac_le_integralClosure k hS hne hred)
      (maximalIdeal_mul_originCanonicalFrac_le_one k hS hne hAS)

/-- **Barucci–Fröberg characterization of almost Gorenstein monomial curves**: for any field `k`
and numerical semigroup `S`, the local ring of `C_S = Spec (k[S])` at its origin is almost
Gorenstein if and only if `S` is almost symmetric. -/
theorem isAlmostGorenstein_monomialCurveOrigin_iff (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    IsAlmostGorenstein ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S)) ↔
      S.IsAlmostSymmetricNumerical := by
  by_cases htop : S = ⊤
  · subst htop
    have _ : TauCeti.Ring.IsCohenMacaulay
        ((monomialCurveScheme k ⊤).presheaf.stalk (monomialCurveOrigin k ⊤)) :=
      isCohenMacaulay_monomialCurveOrigin k isNumericalSemigroup_top
    have hCM : Module.IsCohenMacaulay
        ((monomialCurveScheme k ⊤).presheaf.stalk (monomialCurveOrigin k ⊤))
        ((monomialCurveScheme k ⊤).presheaf.stalk (monomialCurveOrigin k ⊤)) :=
      TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
    have hdim := ringKrullDim_monomialCurveOrigin_eq_one_of_isNumericalSemigroup k
      isNumericalSemigroup_top
    have htype : moduleType
        (ModuleCat.of ((monomialCurveScheme k ⊤).presheaf.stalk (monomialCurveOrigin k ⊤))
          ((monomialCurveScheme k ⊤).presheaf.stalk (monomialCurveOrigin k ⊤))) = 1 :=
      (moduleType_monomialCurveOrigin_eq k isNumericalSemigroup_top).trans numericalType_top
    have _ : TauCeti.IsIwanagaGorenstein
        ((monomialCurveScheme k ⊤).presheaf.stalk (monomialCurveOrigin k ⊤)) :=
      isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one.mpr ⟨hCM, htype⟩
    exact iff_of_true (isAlmostGorenstein_of_isIwanagaGorenstein hdim)
      isAlmostSymmetricNumerical_top
  · have _ : (polynomialOriginPrime k).IsPrime := polynomialOriginPrime_isPrime k
    have _ : (monomialCurveOriginPrime k S).IsPrime := monomialCurveOriginPrime_isPrime k S
    obtain ⟨eStalk⟩ := exists_ringEquiv_monomialCurveOrigin_stalk k S
    exact (isAlmostGorenstein_congr eStalk).trans (isAlmostGorenstein_origin_iff k hS htop)

/-- **Almost Gorenstein characterization at the toric curve origin**: for any field `k` and tuple
`g : Fin e → ℕ` generating a numerical semigroup `S = closure (Set.range g)`, the origin stalk of
`Spec (k[X₁, …, X_e] ⧸ I_g)` is almost Gorenstein if and only if `S` is almost symmetric. -/
theorem isAlmostGorenstein_toricCurveOrigin_iff (k : Type u) [Field k] {e : ℕ}
    {g : Fin e → ℕ} (hS : (AddSubmonoid.closure (Set.range g)).IsNumericalSemigroup) :
    IsAlmostGorenstein
        ((Spec (.of (MvPolynomial (Fin e) k ⧸ TauCeti.toricIdeal k g))).presheaf.stalk
          (toricCurveOrigin k g)) ↔
      (AddSubmonoid.closure (Set.range g)).IsAlmostSymmetricNumerical := by
  obtain ⟨eStalk⟩ := exists_ringEquiv_toricCurveOrigin_stalk k g
  exact (isAlmostGorenstein_congr eStalk).trans (isAlmostGorenstein_monomialCurveOrigin_iff k hS)

end Characterization

section Witnesses

/-- Over any field `k`, the monomial curve `C_{⟨3, 5, 7⟩}` at the origin is almost Gorenstein of
Cohen–Macaulay type `2` (and hence not Gorenstein). -/
theorem isAlmostGorenstein_stalk_closure_three_five_seven (k : Type u) [Field k] :
    let S : AddSubmonoid ℕ := AddSubmonoid.closure ({3, 5, 7} : Set ℕ)
    IsAlmostGorenstein ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S)) ∧
      moduleType
          (ModuleCat.of ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S))
            ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S))) = 2 ∧
      ¬ TauCeti.IsIwanagaGorenstein
          ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S)) := by
  intro S
  have hS := isNumericalSemigroup_closure_three_five_seven
  have htype : moduleType
      (ModuleCat.of ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S))
        ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S))) = 2 :=
    (moduleType_monomialCurveOrigin_eq k hS).trans numericalType_closure_three_five_seven
  refine ⟨(isAlmostGorenstein_monomialCurveOrigin_iff k hS).mpr
      isAlmostSymmetricNumerical_closure_three_five_seven, htype, fun hGor ↦ ?_⟩
  have h1 := (isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one.mp hGor).2
  omega

/-- Over any field `k`, the monomial curve `C_{⟨3, 7, 8⟩}` at the origin has Cohen–Macaulay type
`2` yet is not almost Gorenstein. -/
theorem not_isAlmostGorenstein_stalk_closure_three_seven_eight (k : Type u) [Field k] :
    let S : AddSubmonoid ℕ := AddSubmonoid.closure ({3, 7, 8} : Set ℕ)
    ¬ IsAlmostGorenstein ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S)) ∧
      moduleType
          (ModuleCat.of ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S))
            ((monomialCurveScheme k S).presheaf.stalk (monomialCurveOrigin k S))) = 2 := by
  intro S
  have hS := isNumericalSemigroup_closure_three_seven_eight
  exact ⟨fun hAG ↦ not_isAlmostSymmetricNumerical_closure_three_seven_eight
      ((isAlmostGorenstein_monomialCurveOrigin_iff k hS).mp hAG),
    (moduleType_monomialCurveOrigin_eq k hS).trans numericalType_closure_three_seven_eight⟩

end Witnesses

end PaperLib.AddSubmonoid
