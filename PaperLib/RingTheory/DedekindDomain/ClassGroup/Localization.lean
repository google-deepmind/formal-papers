module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import TauCeti.RingTheory.ClassGroup.Basic

import Mathlib.RingTheory.DedekindDomain.PID
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.Prime.Decomposition
import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum

/-!
# Nagata's Localization Theorem, Prime Capitulation, and Prime-Element Invariance

For a Dedekind domain `R` and a multiplicative submonoid `W ≤ R⁰`, any localization `B` of `R` at
`W` is again a Dedekind domain receiving `R` injectively, and extension of fractional ideals induces
`ClassGroup.extendedHom R B : ClassGroup R →* ClassGroup B`. This module establishes:

1. **Prime Capitulation Locus (`PaperLib.IsDedekindDomain.localizationPrimes`)**: height-one primes
   of `R` meeting `W`, monotonicity, vanishing on `⊥` and `IsUnit.submonoid R`, simplification on
   `Submonoid.powers a` to `{v | a ∈ v.asIdeal}`, and finiteness for `a ≠ 0`.
2. **Nagata's Localization Theorem (`PaperLib.IsLocalization.idealComap0`,
   `PaperLib.ClassGroup.localizationClassGroupEquiv`)**: multiplicative contraction on nonzero
   ideals splitting extension, surjectivity of `ClassGroup.extendedHom R B`, finiteness and
   Lagrange divisibility transfer, kernel generation by `localizationPrimes W`, and the quotient
   isomorphism.
3. **PID / UFD Criteria and Prime-Element Invariance**: four-way `List.TFAE` equivalence for
   `Subsingleton (ClassGroup B)`, `IsPrincipalIdealRing B`, `UniqueFactorizationMonoid B`, and
   top-closure of `localizationPrimes W`, `PaperLib.IsLocalization.Away` specializations, and
   Nagata's isomorphism and PID / UFD invariance under unit-and-prime submonoids.
4. **Quadratic-Order Witnesses over `ℤ[√-5]`**: `R = QuadraticAlgebra ℤ (-5) 0` is a non-PID
   Dedekind domain whose localization `Localization.Away (2 : R)` becomes a PID with trivial class
   group, whereas `Localization.Away (11 : R)` at the inert prime `11` retains class number `2`.

## Main declarations

- `PaperLib.IsDedekindDomain.localizationPrimes`,
  `PaperLib.IsDedekindDomain.mem_localizationPrimes_iff`,
  `PaperLib.IsDedekindDomain.notMem_localizationPrimes_iff_disjoint`,
  `PaperLib.IsDedekindDomain.localizationPrimes_mono`,
  `PaperLib.IsDedekindDomain.localizationPrimes_bot`,
  `PaperLib.IsDedekindDomain.localizationPrimes_isUnitSubmonoid`,
  `PaperLib.IsDedekindDomain.localizationPrimes_powers`,
  `PaperLib.IsDedekindDomain.finite_localizationPrimes_powers`.
- `PaperLib.Localization.Away.instIsDomain`, `PaperLib.Localization.Away.instIsDedekindDomain`,
  `PaperLib.RingEquiv.isDedekindDomain`, `PaperLib.IsLocalization.under_ne_bot_of_ne_bot`,
  `PaperLib.IsLocalization.idealComap0`, `PaperLib.IsLocalization.coe_idealComap0`,
  `PaperLib.IsLocalization.map_idealComap0`, `PaperLib.IsLocalization.not_idealComap0_le_asIdeal`.
- `PaperLib.ClassGroup.localization_extendedHom_mk0_comap`,
  `PaperLib.ClassGroup.localization_extendedHom_surjective`,
  `PaperLib.ClassGroup.finite_of_isLocalization`,
  `PaperLib.ClassGroup.natCard_dvd_of_isLocalization`,
  `PaperLib.ClassGroup.ker_localization_extendedHom`,
  `PaperLib.ClassGroup.localizationClassGroupEquiv`,
  `PaperLib.ClassGroup.subsingleton_localization_iff`, `PaperLib.ClassGroup.awayClassGroupEquiv`.
- `PaperLib.IsLocalization.isPrincipalIdealRing_iff_closure_localizationPrimes_eq_top`,
  `PaperLib.IsLocalization.uniqueFactorizationMonoid_iff_closure_localizationPrimes_eq_top`,
  `PaperLib.IsLocalization.subsingleton_classGroup_tfae`,
  `PaperLib.IsLocalization.Away.isPrincipalIdealRing_iff`,
  `PaperLib.IsLocalization.Away.uniqueFactorizationMonoid_iff`.
- `PaperLib.ClassGroup.ker_localization_extendedHom_eq_bot_of_forall_isPrincipal`,
  `PaperLib.ClassGroup.localization_extendedHom_bijective_of_forall_isPrincipal`,
  `PaperLib.ClassGroup.localizationMulEquivOfForallIsPrincipal`,
  `PaperLib.IsDedekindDomain.isPrincipal_of_mem_localizationPrimes_of_le_closure`,
  `PaperLib.IsDedekindDomain.isPrincipal_of_mem_localizationPrimes_of_le_closure_prime`,
  `PaperLib.ClassGroup.localizationMulEquivOfPrimeSubmonoid`,
  `PaperLib.ClassGroup.localizationMulEquivOfLeClosurePrime`,
  `PaperLib.IsLocalization.isPrincipalIdealRing_iff_of_le_closure`,
  `PaperLib.IsLocalization.isPrincipalIdealRing_iff_of_le_closure_prime`,
  `PaperLib.IsLocalization.uniqueFactorizationMonoid_iff_of_le_closure`,
  `PaperLib.IsLocalization.uniqueFactorizationMonoid_iff_of_le_closure_prime`.
- `PaperLib.QuadraticAlgebra.instIsDedekindDomainSqrtNegFive`,
  `PaperLib.QuadraticAlgebra.not_isPrincipalIdealRing_sqrtNegFive`,
  `PaperLib.QuadraticAlgebra.isPrincipalIdealRing_away_two_sqrtNegFive`,
  `PaperLib.QuadraticAlgebra.subsingleton_classGroup_away_two_sqrtNegFive`,
  `PaperLib.QuadraticAlgebra.not_isPrincipalIdealRing_away_eleven_sqrtNegFive`.

## References

* Konstantin Mischaikow, Charles Weibel, *Computing the Conley Index: a Cautionary Tale*,
  arXiv:2303.06492 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open _root_.IsDedekindDomain _root_.IsDedekindDomain.HeightOneSpectrum FractionalIdeal
open scoped nonZeroDivisors

/-! ### 1. Prime capitulation locus of a multiplicative submonoid -/

namespace IsDedekindDomain
section CommRing
variable {R : Type*} [CommRing R]

/-- The prime capitulation locus of a multiplicative submonoid `W` of `R`: the set of height-one
prime ideals of `R` that meet `W`. -/
def localizationPrimes (W : Submonoid R) : Set (HeightOneSpectrum R) :=
  {v | ∃ w ∈ W, w ∈ v.asIdeal}

/-- Explicit set-builder characterization of `IsDedekindDomain.localizationPrimes`. -/
theorem localizationPrimes_def (W : Submonoid R) :
    localizationPrimes W = {v | ∃ w ∈ W, w ∈ v.asIdeal} := by rfl

/-- A height-one prime ideal belongs to `localizationPrimes W` if and only if it contains some
element of `W`. -/
@[grind =] theorem mem_localizationPrimes_iff {W : Submonoid R} {v : HeightOneSpectrum R} :
    v ∈ localizationPrimes W ↔ ∃ w ∈ W, w ∈ v.asIdeal := by rfl

/-- A height-one prime ideal lies outside `localizationPrimes W` if and only if its underlying ideal
is disjoint from `W`. -/
theorem notMem_localizationPrimes_iff_disjoint {W : Submonoid R} {v : HeightOneSpectrum R} :
    v ∉ localizationPrimes W ↔ Disjoint (W : Set R) (v.asIdeal : Set R) := by
  simp [mem_localizationPrimes_iff, Set.disjoint_left]

/-- Enlarging a multiplicative submonoid enlarges its prime capitulation locus. -/
theorem localizationPrimes_mono : Monotone (localizationPrimes (R := R)) :=
  fun _ _ hW _ ⟨w, hw, hv⟩ ↦ ⟨w, hW hw, hv⟩

/-- No height-one prime ideal meets the multiplicative submonoid of units of `R`. -/
@[simp]
theorem localizationPrimes_isUnitSubmonoid : localizationPrimes (IsUnit.submonoid R) = ∅ := by
  ext v
  simp only [mem_localizationPrimes_iff, IsUnit.mem_submonoid_iff, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and]
  exact fun u hu huv ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ huv hu)

/-- No height-one prime ideal meets the trivial submonoid `{1}`. -/
@[simp] theorem localizationPrimes_bot : localizationPrimes (⊥ : Submonoid R) = ∅ :=
  Set.eq_empty_of_subset_empty <|
    localizationPrimes_isUnitSubmonoid (R := R) ▸ localizationPrimes_mono bot_le

/-- Every height-one prime ideal meets the full submonoid `⊤` (at `0`). -/
@[simp] theorem localizationPrimes_top : localizationPrimes (⊤ : Submonoid R) = Set.univ := by
  ext v
  exact iff_of_true ⟨0, Submonoid.mem_top 0, v.asIdeal.zero_mem⟩ trivial

/-- A height-one prime ideal meets `Submonoid.powers a` if and only if it contains `a`. -/
@[grind =] theorem mem_localizationPrimes_powers_iff (a : R) (v : HeightOneSpectrum R) :
    v ∈ localizationPrimes (Submonoid.powers a) ↔ a ∈ v.asIdeal := by
  simp only [mem_localizationPrimes_iff, Submonoid.mem_powers_iff]
  refine ⟨fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ?_, fun ha ↦ ⟨a, ⟨1, pow_one a⟩, ha⟩⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact (v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (pow_zero a ▸ hn))).elim
  · exact v.isPrime.mem_of_pow_mem n hn

/-- The prime capitulation locus of the monoid of powers of `a` consists of the height-one primes
containing `a`. -/
@[simp] theorem localizationPrimes_powers (a : R) :
    localizationPrimes (Submonoid.powers a) = {v | a ∈ v.asIdeal} := by
  ext v
  exact mem_localizationPrimes_powers_iff a v
end CommRing
section DedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- In a Dedekind domain, only finitely many height-one prime ideals meet the monoid of powers of a
nonzero element `a`. -/
theorem finite_localizationPrimes_powers {a : R} (ha : a ≠ 0) :
    (localizationPrimes (Submonoid.powers a)).Finite := by
  have ha0 : (Ideal.span {a} : Ideal R) ≠ 0 := by
    rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  simpa only [localizationPrimes_powers, Ideal.dvd_span_singleton] using Ideal.finite_factors ha0
end DedekindDomain
end IsDedekindDomain

open PaperLib.IsDedekindDomain

/-! ### 2. Dedekind permanence and multiplicative ideal contraction -/

namespace Localization.Away

/-- The localization of an integral domain away from a nonzero element is an integral domain. -/
instance instIsDomain {R : Type*} [CommSemiring R] [IsDomain R] (a : R) [NeZero a] :
    IsDomain (Localization.Away a) :=
  Localization.Away.isDomain (NeZero.ne a)

/-- The localization of a Dedekind domain away from a nonzero element is a Dedekind domain. -/
instance instIsDedekindDomain {R : Type*} [CommRing R] [IsDedekindDomain R] (a : R) [NeZero a] :
    IsDedekindDomain (Localization.Away a) :=
  IsLocalization.isDedekindDomain R
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (NeZero.ne a)))
    (Localization.Away a)

end Localization.Away

/-- Transport of `IsDedekindDomain` across a ring isomorphism. -/
theorem RingEquiv.isDedekindDomain {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A]
    (e : A ≃+* B) : IsDedekindDomain B := by
  have : IsDomain B := e.symm.toMulEquiv.isDomain
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  have : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_ringEquiv e.symm
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv e
  exact {}

namespace IsLocalization
section IdealComap
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (W : Submonoid R)
  (B : Type*) [CommRing B] [Algebra R B] [IsLocalization W B]

private lemma le_nonZeroDivisors_of_nontrivial [Nontrivial B] : W ≤ R⁰ := by
  intro w hw
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rintro rfl
  have hu : IsUnit (algebraMap R B 0) := IsLocalization.map_units B ⟨0, hw⟩
  rw [map_zero] at hu
  exact not_isUnit_zero hu

include W in
private lemma isTorsionFree_of_nontrivial [Nontrivial B] : Module.IsTorsionFree R B := by
  have hW := le_nonZeroDivisors_of_nontrivial W B
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hW
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr (IsLocalization.injective B hW)

omit [IsDedekindDomain R] in
include W in
/-- The contraction to `R` of any nonzero ideal of a localization `B` of `R` is nonzero. -/
theorem under_ne_bot_of_ne_bot {J : Ideal B} (hJ : J ≠ ⊥) : J.under R ≠ ⊥ :=
  fun h0 ↦ hJ (by rw [← IsLocalization.map_under W B J, h0, Ideal.map_bot])

private lemma under_map_asIdeal_pow {v : HeightOneSpectrum R} (hv : v ∉ localizationPrimes W)
    (k : ℕ) : ((v.asIdeal ^ k).map (algebraMap R B)).under R = v.asIdeal ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Ideal.under, Ideal.map_top]
  have hprim : (v.asIdeal ^ k).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by
      rw [Ideal.radical_pow _ hk, v.isPrime.radical]
      exact v.isMaximal)
  have hdisj : Disjoint (W : Set R) ((v.asIdeal ^ k : Ideal R) : Set R) :=
    (notMem_localizationPrimes_iff_disjoint.mp hv).mono_right (Ideal.pow_le_self hk)
  exact IsLocalization.under_map_of_isPrimary_disjoint W B hprim hdisj

private lemma count_eq_of_map_eq {I₁ I₂ : Ideal R} (hI₁ : I₁ ≠ ⊥) (hI₂ : I₂ ≠ ⊥)
    (hmap : I₁.map (algebraMap R B) = I₂.map (algebraMap R B)) {v : HeightOneSpectrum R}
    (hv : v ∉ localizationPrimes W) :
    count (FractionRing R) v (I₁ : FractionalIdeal R⁰ (FractionRing R)) =
      count (FractionRing R) v (I₂ : FractionalIdeal R⁰ (FractionRing R)) := by
  rw [count_coeIdeal (FractionRing R) v hI₁, count_coeIdeal (FractionRing R) v hI₂, Nat.cast_inj]
  refine eq_of_forall_le_iff fun k ↦ ?_
  have hpow : ∀ I : Ideal R, I ≤ v.asIdeal ^ k ↔
      I.map (algebraMap R B) ≤ (v.asIdeal ^ k).map (algebraMap R B) := fun I ↦
    ⟨Ideal.map_mono,
      fun h ↦ Ideal.le_comap_map.trans ((Ideal.comap_mono h).trans
        (under_map_asIdeal_pow W B hv k).le)⟩
  rw [v.le_count_associates_iff_le_pow hI₁ k, v.le_count_associates_iff_le_pow hI₂ k,
    hpow I₁, hpow I₂, hmap]

private lemma not_under_le_asIdeal_of_mem {J : Ideal B} (hJ : J ≠ ⊥)
    {v : HeightOneSpectrum R} (hv : v ∈ localizationPrimes W) : ¬ J.under R ≤ v.asIdeal := by
  intro hle
  have hIne : J.under R ≠ ⊥ := under_ne_bot_of_ne_bot W B hJ
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hle
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hIne)
  have hvtop : v.asIdeal.map (algebraMap R B) = ⊤ := by
    obtain ⟨w, hwW, hwv⟩ := hv
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hwv)
      (IsLocalization.map_units B ⟨w, hwW⟩)
  have hQmap : Q.map (algebraMap R B) = J := by
    have h := congrArg (Ideal.map (algebraMap R B)) hQ
    rwa [IsLocalization.map_under W B J, Ideal.map_mul, hvtop, Ideal.top_mul, eq_comm] at h
  have hQle : Q ≤ J.under R := hQmap ▸ Ideal.le_comap_map
  have heq : 1 * Q = v.asIdeal * Q := by
    rw [one_mul]
    exact le_antisymm (hQ ▸ hQle) Ideal.mul_le_right
  have hv1 : v.asIdeal = 1 := (mul_right_cancel₀ hQ0 heq).symm
  rw [Ideal.one_eq_top] at hv1
  exact v.isPrime.ne_top hv1

include W in
private lemma under_mul_of_ne_bot [Nontrivial B] {J₁ J₂ : Ideal B} (hJ₁ : J₁ ≠ ⊥)
    (hJ₂ : J₂ ≠ ⊥) : (J₁ * J₂).under R = J₁.under R * J₂.under R := by
  have hW := le_nonZeroDivisors_of_nontrivial W B
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hW
  have : IsDedekindDomain B := IsLocalization.isDedekindDomain R hW B
  have hJ₁₂ : J₁ * J₂ ≠ ⊥ := mul_ne_zero hJ₁ hJ₂
  have hle : J₁.under R * J₂.under R ≤ (J₁ * J₂).under R := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_mul, IsLocalization.map_under W B,
      IsLocalization.map_under W B]
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
  suffices hCtop : C = ⊤ by rw [hC, hCtop, Ideal.mul_top]
  by_contra hCne
  obtain ⟨M, hM, hCM⟩ := Ideal.exists_le_maximal C hCne
  have hA2ne : J₁.under R * J₂.under R ≠ ⊥ := by
    intro h0
    apply hJ₁₂
    have h := congrArg (Ideal.map (algebraMap R B)) h0
    rwa [Ideal.map_mul, IsLocalization.map_under W B, IsLocalization.map_under W B,
      Ideal.map_bot] at h
  have hC0 : C ≠ ⊥ := right_ne_zero_of_mul (hC ▸ hA2ne)
  have hM0 : M ≠ ⊥ := fun h0 ↦ hC0 (le_bot_iff.mp (h0 ▸ hCM))
  let v : HeightOneSpectrum R := ⟨M, hM.isPrime, hM0⟩
  have hCmap : C.map (algebraMap R B) = ⊤ := by
    have h := congrArg (Ideal.map (algebraMap R B)) hC
    rw [Ideal.map_mul, Ideal.map_mul, IsLocalization.map_under W B,
      IsLocalization.map_under W B, IsLocalization.map_under W B] at h
    have h1 : (J₁ * J₂) * 1 = (J₁ * J₂) * C.map (algebraMap R B) := by
      rw [mul_one]; exact h
    have hC1 : C.map (algebraMap R B) = 1 := (mul_left_cancel₀ hJ₁₂ h1).symm
    rwa [Ideal.one_eq_top] at hC1
  have hvW : v ∈ localizationPrimes W := by
    by_contra hvnot
    have hdisj := notMem_localizationPrimes_iff_disjoint.mp hvnot
    have hMtop : M.map (algebraMap R B) = ⊤ :=
      top_le_iff.mp (hCmap.ge.trans (Ideal.map_mono hCM))
    exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint W B M).mpr hdisj hMtop
  have hmul_le : J₁.under R * J₂.under R ≤ v.asIdeal :=
    hC.le.trans (Ideal.mul_le_right.trans hCM)
  rcases v.isPrime.mul_le.mp hmul_le with h1 | h2
  · exact not_under_le_asIdeal_of_mem W B hJ₁ hvW h1
  · exact not_under_le_asIdeal_of_mem W B hJ₂ hvW h2

include W in
/-- Contraction of nonzero ideals from a nontrivial localization `B` of a Dedekind domain `R` to
nonzero ideals of `R`, bundled as a multiplicative homomorphism `(Ideal B)⁰ →* (Ideal R)⁰`. -/
noncomputable def idealComap0 [Nontrivial B] : (Ideal B)⁰ →* (Ideal R)⁰ where
  toFun J := ⟨(J : Ideal B).under R, mem_nonZeroDivisors_of_ne_zero
    (under_ne_bot_of_ne_bot W B (nonZeroDivisors.ne_zero J.property))⟩
  map_one' := Subtype.ext (by simp [Ideal.under])
  map_mul' J₁ J₂ := Subtype.ext (under_mul_of_ne_bot W B
    (nonZeroDivisors.ne_zero J₁.property) (nonZeroDivisors.ne_zero J₂.property))

/-- Explicit subtype formula for `IsLocalization.idealComap0`. -/
theorem idealComap0_def [Nontrivial B] (J : (Ideal B)⁰) :
    idealComap0 W B J = ⟨(J : Ideal B).under R, mem_nonZeroDivisors_of_ne_zero
      (under_ne_bot_of_ne_bot W B (nonZeroDivisors.ne_zero J.property))⟩ := by
  simp only [idealComap0, MonoidHom.coe_mk, OneHom.coe_mk]

/-- The underlying ideal of `idealComap0 W B J` is the contraction `(J : Ideal B).under R`. -/
@[simp, grind =] theorem coe_idealComap0 [Nontrivial B] (J : (Ideal B)⁰) :
    (idealComap0 W B J : Ideal R) = (J : Ideal B).under R := by
  rw [idealComap0_def]

/-- Extending the contracted nonzero ideal `idealComap0 W B J` back to `B` recovers `J`. -/
theorem map_idealComap0 [Nontrivial B] (J : (Ideal B)⁰) :
    (idealComap0 W B J : Ideal R).map (algebraMap R B) = (J : Ideal B) := by
  rw [coe_idealComap0]
  exact IsLocalization.map_under W B J

/-- No height-one prime in `localizationPrimes W` contains the contraction `idealComap0 W B J` of a
nonzero ideal of `B`. -/
theorem not_idealComap0_le_asIdeal [Nontrivial B] (J : (Ideal B)⁰) {v : HeightOneSpectrum R}
    (hv : v ∈ localizationPrimes W) : ¬ (idealComap0 W B J : Ideal R) ≤ v.asIdeal := by
  rw [coe_idealComap0]
  exact not_under_le_asIdeal_of_mem W B (nonZeroDivisors.ne_zero J.property) hv
end IdealComap
end IsLocalization

/-! ### 3. Nagata's localization theorem for ideal class groups -/

namespace ClassGroup
section Localization
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (W : Submonoid R)
  (B : Type*) [CommRing B] [Algebra R B] [IsLocalization W B]

/-- Extending the class of the contracted nonzero ideal `idealComap0 W B J` along `R → B` recovers
the class of `J` in `ClassGroup B`. -/
theorem localization_extendedHom_mk0_comap [IsDedekindDomain B] [Module.IsTorsionFree R B]
    (J : (Ideal B)⁰) :
    ClassGroup.extendedHom R B (ClassGroup.mk0 (IsLocalization.idealComap0 W B J)) =
      ClassGroup.mk0 J := by
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext (IsLocalization.map_idealComap0 W B J))

include W in
/-- For any domain localization `B` of a Dedekind domain `R`, ideal extension
`ClassGroup.extendedHom R B : ClassGroup R →* ClassGroup B` is surjective. -/
theorem localization_extendedHom_surjective [IsDomain B] [Module.IsTorsionFree R B] :
    Function.Surjective (ClassGroup.extendedHom R B) := by
  have hW := IsLocalization.le_nonZeroDivisors_of_nontrivial W B
  have : IsDedekindDomain B := IsLocalization.isDedekindDomain R hW B
  intro c
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  exact ⟨ClassGroup.mk0 (IsLocalization.idealComap0 W B J),
    localization_extendedHom_mk0_comap W B J⟩

include W in
/-- Finiteness of ideal class groups descends along any domain localization of a Dedekind domain. -/
theorem finite_of_isLocalization [IsDomain B] [Finite (ClassGroup R)] :
    Finite (ClassGroup B) := by
  have : Module.IsTorsionFree R B := IsLocalization.isTorsionFree_of_nontrivial W B
  exact Finite.of_surjective _ (localization_extendedHom_surjective W B)

include W in
/-- For any domain localization `B` of a Dedekind domain `R`, the cardinality of `ClassGroup B`
divides the cardinality of `ClassGroup R`. -/
theorem natCard_dvd_of_isLocalization [IsDomain B] :
    Nat.card (ClassGroup B) ∣ Nat.card (ClassGroup R) := by
  have : Module.IsTorsionFree R B := IsLocalization.isTorsionFree_of_nontrivial W B
  have heq := Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective (ClassGroup.extendedHom R B)
      (localization_extendedHom_surjective W B)).toEquiv
  rw [← heq, ← Subgroup.index_eq_card]
  exact Subgroup.index_dvd_card _

include W in
/-- If `ClassGroup R` is finite, then for any domain localization `B` of `R`, the order of
`ClassGroup B` is at most the order of `ClassGroup R`. -/
theorem natCard_le_of_isLocalization [IsDomain B] [Finite (ClassGroup R)] :
    Nat.card (ClassGroup B) ≤ Nat.card (ClassGroup R) :=
  Nat.le_of_dvd Nat.card_pos (natCard_dvd_of_isLocalization W B)

private lemma closure_localizationPrimes_le_ker [IsDomain B] [Module.IsTorsionFree R B] :
    Subgroup.closure (HeightOneSpectrum.classGroupMk '' localizationPrimes W) ≤
      (ClassGroup.extendedHom R B).ker := by
  have hW := IsLocalization.le_nonZeroDivisors_of_nontrivial W B
  have : IsDedekindDomain B := IsLocalization.isDedekindDomain R hW B
  rw [Subgroup.closure_le]
  rintro _ ⟨v, ⟨w, hwW, hwv⟩, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, HeightOneSpectrum.classGroupMk_eq_mk0,
    ClassGroup.extendedHom_mk0, ClassGroup.mk0_eq_one_iff]
  have htop : v.asIdeal.map (algebraMap R B) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hwv) (IsLocalization.map_units B ⟨w, hwW⟩)
  simpa only [htop] using top_isPrincipal

private lemma ker_localization_extendedHom_le [IsDomain B] [Module.IsTorsionFree R B] :
    (ClassGroup.extendedHom R B).ker ≤
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' localizationPrimes W) := by
  have hW := IsLocalization.le_nonZeroDivisors_of_nontrivial W B
  have : IsDedekindDomain B := IsLocalization.isDedekindDomain R hW B
  intro c hc
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [MonoidHom.mem_ker, ClassGroup.extendedHom_mk0, ClassGroup.mk0_eq_one_iff] at hc
  obtain ⟨b, hb⟩ := hc.principal
  rw [Ideal.submodule_span_eq] at hb
  have hIne : (I : Ideal R) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have hmap_ne : (I : Ideal R).map (algebraMap R B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R B)).not.mpr hIne
  obtain ⟨⟨r, w⟩, hrw⟩ := IsLocalization.surj W b
  have hmap_eq : (I : Ideal R).map (algebraMap R B) = (Ideal.span {r}).map (algebraMap R B) := by
    rw [hb, Ideal.map_span, Set.image_singleton, ← hrw,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units B w)]
  have hr_ne : r ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero, Ideal.map_bot] at hmap_eq
    exact hmap_ne hmap_eq
  have hrK : algebraMap R (FractionRing R) r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hr_ne
  refine ClassGroup.mk0_mem_closure_of_count_eq (FractionRing R) (Units.mk0 _ hrK) fun v hv ↦ ?_
  rw [Units.val_mk0, ← coeIdeal_span_singleton]
  exact IsLocalization.count_eq_of_map_eq W B hIne (mt Ideal.span_singleton_eq_bot.mp hr_ne)
    hmap_eq hv

/-- **Nagata's localization kernel theorem**: the kernel of `ClassGroup.extendedHom R B` is the
subgroup of `ClassGroup R` generated by the ideal classes of height-one primes meeting `W`. -/
theorem ker_localization_extendedHom [IsDomain B] [Module.IsTorsionFree R B] :
    (ClassGroup.extendedHom R B).ker =
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' localizationPrimes W) :=
  le_antisymm (ker_localization_extendedHom_le W B) (closure_localizationPrimes_le_ker W B)

/-- **Nagata's localization theorem for ideal class groups**: for any domain localization `B` of a
Dedekind domain `R` at `W`, `ClassGroup B` is canonically isomorphic to the quotient of
`ClassGroup R` by the subgroup generated by the classes of height-one primes in
`localizationPrimes W`. -/
noncomputable def localizationClassGroupEquiv [IsDomain B] :
    ClassGroup B ≃*
      ClassGroup R ⧸ Subgroup.closure (HeightOneSpectrum.classGroupMk '' localizationPrimes W) :=
  have : Module.IsTorsionFree R B := IsLocalization.isTorsionFree_of_nontrivial W B
  (QuotientGroup.quotientKerEquivOfSurjective (ClassGroup.extendedHom R B)
    (localization_extendedHom_surjective W B)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (ker_localization_extendedHom W B))

/-- Explicit first-isomorphism-theorem definition of `ClassGroup.localizationClassGroupEquiv`. -/
theorem localizationClassGroupEquiv_def [IsDomain B] [Module.IsTorsionFree R B] :
    localizationClassGroupEquiv W B =
      (QuotientGroup.quotientKerEquivOfSurjective (ClassGroup.extendedHom R B)
        (localization_extendedHom_surjective W B)).symm.trans
        (QuotientGroup.quotientMulEquivOfEq (ker_localization_extendedHom W B)) := by
  simp only [localizationClassGroupEquiv]

/-- `localizationClassGroupEquiv W B` sends the extended class `ClassGroup.extendedHom R B c` to
the coset `QuotientGroup.mk c`. -/
@[simp] theorem localizationClassGroupEquiv_extendedHom [IsDomain B] [Module.IsTorsionFree R B]
    (c : ClassGroup R) :
    localizationClassGroupEquiv W B (ClassGroup.extendedHom R B c) = QuotientGroup.mk c := by
  rw [localizationClassGroupEquiv_def, MulEquiv.trans_apply,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_symm_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]

/-- The inverse of `localizationClassGroupEquiv W B` sends `QuotientGroup.mk c` to
`ClassGroup.extendedHom R B c`. -/
@[simp] theorem localizationClassGroupEquiv_symm_mk [IsDomain B] [Module.IsTorsionFree R B]
    (c : ClassGroup R) :
    (localizationClassGroupEquiv W B).symm (QuotientGroup.mk c) =
      ClassGroup.extendedHom R B c :=
  (MulEquiv.symm_apply_eq _).mpr (localizationClassGroupEquiv_extendedHom W B c).symm

/-- `localizationClassGroupEquiv W B` sends `ClassGroup.mk0 J` to the coset of the contracted ideal
class `ClassGroup.mk0 (IsLocalization.idealComap0 W B J)`. -/
@[simp] theorem localizationClassGroupEquiv_mk0 [IsDedekindDomain B] (J : (Ideal B)⁰) :
    localizationClassGroupEquiv W B (ClassGroup.mk0 J) =
      QuotientGroup.mk (ClassGroup.mk0 (IsLocalization.idealComap0 W B J)) := by
  have : Module.IsTorsionFree R B := IsLocalization.isTorsionFree_of_nontrivial W B
  rw [← localization_extendedHom_mk0_comap W B J, localizationClassGroupEquiv_extendedHom]

/-! ### 4. Principal ideal and unique factorization criteria for localizations -/

/-- A domain localization `B` of a Dedekind domain `R` at `W` has trivial ideal class group if and
only if the classes of height-one primes meeting `W` generate `ClassGroup R`. -/
theorem subsingleton_localization_iff [IsDomain B] :
    Subsingleton (ClassGroup B) ↔
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' localizationPrimes W) = ⊤ := by
  rw [(localizationClassGroupEquiv W B).toEquiv.subsingleton_congr, QuotientGroup.subsingleton_iff]
end Localization
end ClassGroup

namespace Localization.Away

/-- The class group of a localization away from a nonzero element of a Dedekind domain with finite
class group is finite. -/
instance instFiniteClassGroup {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Finite (ClassGroup R)] (a : R) [NeZero a] :
    Finite (ClassGroup (Localization.Away a)) :=
  ClassGroup.finite_of_isLocalization (Submonoid.powers a) (Localization.Away a)

end Localization.Away

namespace IsLocalization
section Criteria
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (W : Submonoid R)
  (B : Type*) [CommRing B] [Algebra R B] [IsLocalization W B]

/-- A localization `B` of a Dedekind domain `R` at `W` is a principal ideal ring if and only if the
classes of height-one primes in `localizationPrimes W` generate `ClassGroup R`. -/
theorem isPrincipalIdealRing_iff_closure_localizationPrimes_eq_top :
    IsPrincipalIdealRing B ↔
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' localizationPrimes W) = ⊤ := by
  rcases subsingleton_or_nontrivial B with hsub | hnontriv
  · have hzero : (0 : R) ∈ W := by
      have heq : algebraMap R B 1 = algebraMap R B 0 := Subsingleton.elim _ _
      obtain ⟨⟨w, hw⟩, hmul⟩ := IsLocalization.exists_of_eq (M := W) heq
      have hw0 : w = 0 := by simpa only [mul_one, mul_zero] using hmul
      exact hw0 ▸ hw
    have huniv : localizationPrimes W = Set.univ := by
      ext v
      exact iff_of_true ⟨0, hzero, v.asIdeal.zero_mem⟩ trivial
    have htop : Subgroup.closure (HeightOneSpectrum.classGroupMk '' Set.univ) =
        (⊤ : Subgroup (ClassGroup R)) := by
      refine eq_top_iff.mpr fun c _ ↦ ?_
      obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
      exact ClassGroup.mk0_mem_closure_of_count_eq (FractionRing R) 1 fun v hv ↦
        (hv (Set.mem_univ v)).elim
    have hpid : IsPrincipalIdealRing B :=
      ⟨fun I ↦ ⟨⟨0, Submodule.ext fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩⟩
    rw [huniv]
    exact iff_of_true hpid htop
  · have hW := le_nonZeroDivisors_of_nontrivial W B
    have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hW
    have : IsDedekindDomain B := IsLocalization.isDedekindDomain R hW B
    rw [TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup,
      ClassGroup.subsingleton_localization_iff W B]

/-- A domain localization `B` of a Dedekind domain `R` at `W` is a unique factorization domain if
and only if the classes of height-one primes in `localizationPrimes W` generate `ClassGroup R`. -/
theorem uniqueFactorizationMonoid_iff_closure_localizationPrimes_eq_top [IsDomain B] :
    UniqueFactorizationMonoid B ↔
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' localizationPrimes W) = ⊤ := by
  have hW := le_nonZeroDivisors_of_nontrivial W B
  have : IsDedekindDomain B := IsLocalization.isDedekindDomain R hW B
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · have : IsPrincipalIdealRing B :=
      IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid B
    exact (isPrincipalIdealRing_iff_closure_localizationPrimes_eq_top W B).mp inferInstance
  · have : IsPrincipalIdealRing B :=
      (isPrincipalIdealRing_iff_closure_localizationPrimes_eq_top W B).mpr h
    infer_instance

/-- Four-way equivalence for a domain localization `B` of a Dedekind domain `R` at `W`: triviality
of `ClassGroup B`, `IsPrincipalIdealRing B`, `UniqueFactorizationMonoid B`, and generation of
`ClassGroup R` by `localizationPrimes W`. -/
theorem subsingleton_classGroup_tfae [IsDomain B] :
    [Subsingleton (ClassGroup B),
      IsPrincipalIdealRing B,
      UniqueFactorizationMonoid B,
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' localizationPrimes W) = ⊤].TFAE := by
  tfae_have 1 ↔ 4 := ClassGroup.subsingleton_localization_iff W B
  tfae_have 2 ↔ 4 := isPrincipalIdealRing_iff_closure_localizationPrimes_eq_top W B
  tfae_have 3 ↔ 4 := uniqueFactorizationMonoid_iff_closure_localizationPrimes_eq_top W B
  tfae_finish
end Criteria
end IsLocalization

section AwaySpecialization
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (a : R)
  (B : Type*) [CommRing B] [Algebra R B] [IsLocalization.Away a B]

namespace ClassGroup

/-- Canonical multiplicative isomorphism identifying the class group of a domain localization `B`
away from `a : R` with the quotient of `ClassGroup R` by the classes of height-one primes
containing `a`. -/
noncomputable def awayClassGroupEquiv [IsDomain B] :
    ClassGroup B ≃*
      ClassGroup R ⧸ Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' {v : HeightOneSpectrum R | a ∈ v.asIdeal}) :=
  (localizationClassGroupEquiv (Submonoid.powers a) B).trans
    (QuotientGroup.quotientMulEquivOfEq (by rw [localizationPrimes_powers]))

/-- Explicit transport definition of `ClassGroup.awayClassGroupEquiv`. -/
theorem awayClassGroupEquiv_def [IsDomain B] :
    awayClassGroupEquiv a B =
      (localizationClassGroupEquiv (Submonoid.powers a) B).trans
        (QuotientGroup.quotientMulEquivOfEq (by rw [localizationPrimes_powers])) := by rfl

/-- `awayClassGroupEquiv a B` sends the extended class `ClassGroup.extendedHom R B c` to the coset
`QuotientGroup.mk c`. -/
@[simp] theorem awayClassGroupEquiv_extendedHom [IsDomain B] [Module.IsTorsionFree R B]
    (c : ClassGroup R) :
    awayClassGroupEquiv a B (ClassGroup.extendedHom R B c) = QuotientGroup.mk c := by
  rw [awayClassGroupEquiv_def, MulEquiv.trans_apply,
    localizationClassGroupEquiv_extendedHom, QuotientGroup.quotientMulEquivOfEq_mk]

/-- The inverse of `awayClassGroupEquiv a B` sends `QuotientGroup.mk c` to
`ClassGroup.extendedHom R B c`. -/
@[simp] theorem awayClassGroupEquiv_symm_mk [IsDomain B] [Module.IsTorsionFree R B]
    (c : ClassGroup R) :
    (awayClassGroupEquiv a B).symm (QuotientGroup.mk c) =
      ClassGroup.extendedHom R B c :=
  (MulEquiv.symm_apply_eq _).mpr (awayClassGroupEquiv_extendedHom a B c).symm

/-- `awayClassGroupEquiv a B` sends `ClassGroup.mk0 J` to the coset of the contracted ideal class
`ClassGroup.mk0 (IsLocalization.idealComap0 (Submonoid.powers a) B J)`. -/
@[simp] theorem awayClassGroupEquiv_mk0 [IsDedekindDomain B] (J : (Ideal B)⁰) :
    awayClassGroupEquiv a B (ClassGroup.mk0 J) =
      QuotientGroup.mk (ClassGroup.mk0 (IsLocalization.idealComap0 (Submonoid.powers a) B J)) := by
  rw [awayClassGroupEquiv_def, MulEquiv.trans_apply,
    localizationClassGroupEquiv_mk0, QuotientGroup.quotientMulEquivOfEq_mk]

end ClassGroup

namespace IsLocalization.Away

/-- A localization `B` of a Dedekind domain `R` away from `a` is a principal ideal ring if and only
if the classes of height-one primes containing `a` generate `ClassGroup R`. -/
theorem isPrincipalIdealRing_iff :
    IsPrincipalIdealRing B ↔
      Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' {v : HeightOneSpectrum R | a ∈ v.asIdeal}) = ⊤ := by
  rw [isPrincipalIdealRing_iff_closure_localizationPrimes_eq_top
    (Submonoid.powers a) B, localizationPrimes_powers]

/-- A domain localization `B` of a Dedekind domain `R` away from `a` is a unique factorization
domain if and only if the classes of height-one primes containing `a` generate `ClassGroup R`. -/
theorem uniqueFactorizationMonoid_iff [IsDomain B] :
    UniqueFactorizationMonoid B ↔
      Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' {v : HeightOneSpectrum R | a ∈ v.asIdeal}) = ⊤ := by
  rw [uniqueFactorizationMonoid_iff_closure_localizationPrimes_eq_top
    (Submonoid.powers a) B, localizationPrimes_powers]

end IsLocalization.Away
end AwaySpecialization

/-! ### 5. Nagata's prime-element invariance criterion -/

namespace IsDedekindDomain
section PrimeElements
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- If `W` is contained in the multiplicative submonoid of a Dedekind domain `R` generated by units
and prime elements, then every height-one prime ideal in `localizationPrimes W` is principal. -/
theorem isPrincipal_of_mem_localizationPrimes_of_le_closure {W : Submonoid R}
    (hW : W ≤ Submonoid.closure ({u : R | IsUnit u} ∪ {p : R | Prime p}))
    {v : HeightOneSpectrum R} (hv : v ∈ localizationPrimes W) :
    v.asIdeal.IsPrincipal := by
  obtain ⟨w, hwW, hwv⟩ := hv
  have hmem := hW hwW
  clear hwW
  induction hmem using Submonoid.closure_induction with
  | mem z hz =>
    rcases hz with hu | hp
    · exact (v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hwv hu)).elim
    · have hprime : (Ideal.span {z}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
      have hne : Ideal.span {z} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hp.ne_zero
      have heq : Ideal.span {z} = v.asIdeal :=
        (hprime.isMaximal hne).eq_of_le v.isPrime.ne_top
          ((v.asIdeal.span_singleton_le_iff_mem).mpr hwv)
      exact heq ▸ ⟨⟨z, rfl⟩⟩
  | one => exact (v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hwv)).elim
  | mul x y _ _ ihx ihy => exact (v.isPrime.mem_or_mem hwv).elim ihx ihy

/-- If `W` is contained in the multiplicative submonoid generated by prime elements of a Dedekind
domain `R`, then every height-one prime ideal in `localizationPrimes W` is principal. -/
theorem isPrincipal_of_mem_localizationPrimes_of_le_closure_prime {W : Submonoid R}
    (hW : W ≤ Submonoid.closure {p : R | Prime p}) {v : HeightOneSpectrum R}
    (hv : v ∈ localizationPrimes W) :
    v.asIdeal.IsPrincipal :=
  isPrincipal_of_mem_localizationPrimes_of_le_closure
    (hW.trans (Submonoid.closure_mono Set.subset_union_right)) hv

private lemma closure_isUnit_union_prime_le_nonZeroDivisors :
    Submonoid.closure ({u : R | IsUnit u} ∪ {p : R | Prime p}) ≤ R⁰ := by
  rw [Submonoid.closure_le]
  rintro x (hx | hx)
  · exact mem_nonZeroDivisors_of_ne_zero hx.ne_zero
  · exact mem_nonZeroDivisors_of_ne_zero hx.ne_zero
end PrimeElements
end IsDedekindDomain

namespace ClassGroup
section PrimeInvariance
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (W : Submonoid R)
  (B : Type*) [CommRing B] [IsDomain B] [Algebra R B] [IsLocalization W B]

/-- If every height-one prime ideal in `localizationPrimes W` is principal, then the capitulation
kernel `(ClassGroup.extendedHom R B).ker` is trivial. -/
theorem ker_localization_extendedHom_eq_bot_of_forall_isPrincipal [Module.IsTorsionFree R B]
    (h : ∀ v ∈ localizationPrimes W, v.asIdeal.IsPrincipal) :
    (ClassGroup.extendedHom R B).ker = ⊥ := by
  rw [ker_localization_extendedHom W B, Subgroup.eq_bot_iff_forall]
  intro c hc
  refine Subgroup.closure_induction ?_ rfl (fun _ _ _ _ hx hy ↦ by rw [hx, hy, mul_one])
    (fun _ _ hx ↦ by rw [hx, inv_one]) hc
  rintro _ ⟨v, hv, rfl⟩
  rw [HeightOneSpectrum.classGroupMk_eq_mk0, ClassGroup.mk0_eq_one_iff]
  exact h v hv

/-- If every height-one prime ideal in `localizationPrimes W` is principal, then ideal extension
`ClassGroup.extendedHom R B : ClassGroup R →* ClassGroup B` is bijective. -/
theorem localization_extendedHom_bijective_of_forall_isPrincipal [Module.IsTorsionFree R B]
    (h : ∀ v ∈ localizationPrimes W, v.asIdeal.IsPrincipal) :
    Function.Bijective (ClassGroup.extendedHom R B) :=
  ⟨(MonoidHom.ker_eq_bot_iff _).mp
    (ker_localization_extendedHom_eq_bot_of_forall_isPrincipal W B h),
    localization_extendedHom_surjective W B⟩

/-- **Nagata's principal-prime invariance isomorphism**: if every height-one prime ideal of `R`
meeting `W` is principal, then ideal extension induces a multiplicative isomorphism
`ClassGroup R ≃* ClassGroup B`. -/
noncomputable def localizationMulEquivOfForallIsPrincipal
    (h : ∀ v ∈ localizationPrimes W, v.asIdeal.IsPrincipal) :
    ClassGroup R ≃* ClassGroup B :=
  have : Module.IsTorsionFree R B := IsLocalization.isTorsionFree_of_nontrivial W B
  MulEquiv.ofBijective (ClassGroup.extendedHom R B)
    (localization_extendedHom_bijective_of_forall_isPrincipal W B h)

/-- The underlying monoid homomorphism of `localizationMulEquivOfForallIsPrincipal` is
`ClassGroup.extendedHom R B`. -/
theorem localizationMulEquivOfForallIsPrincipal_def [Module.IsTorsionFree R B]
    (h : ∀ v ∈ localizationPrimes W, v.asIdeal.IsPrincipal) :
    (localizationMulEquivOfForallIsPrincipal W B h).toMonoidHom = ClassGroup.extendedHom R B := by
  ext c
  simp only [localizationMulEquivOfForallIsPrincipal, MulEquiv.coe_toMonoidHom,
    MulEquiv.ofBijective_apply]

/-- `localizationMulEquivOfForallIsPrincipal W B h` acts on `ClassGroup R` as
`ClassGroup.extendedHom R B`. -/
@[simp] theorem localizationMulEquivOfForallIsPrincipal_apply [Module.IsTorsionFree R B]
    (h : ∀ v ∈ localizationPrimes W, v.asIdeal.IsPrincipal) (c : ClassGroup R) :
    localizationMulEquivOfForallIsPrincipal W B h c = ClassGroup.extendedHom R B c := by
  simp only [localizationMulEquivOfForallIsPrincipal, MulEquiv.ofBijective_apply]

/-- **Nagata's prime-element invariance isomorphism**: if `W` is contained in the multiplicative
submonoid of `R` generated by units and prime elements, then ideal extension induces a canonical
isomorphism `ClassGroup R ≃* ClassGroup B`. -/
noncomputable def localizationMulEquivOfPrimeSubmonoid
    (hW : W ≤ Submonoid.closure ({u : R | IsUnit u} ∪ {p : R | Prime p})) :
    ClassGroup R ≃* ClassGroup B :=
  localizationMulEquivOfForallIsPrincipal W B fun _ hv ↦
    isPrincipal_of_mem_localizationPrimes_of_le_closure hW hv

/-- Explicit definition of `ClassGroup.localizationMulEquivOfPrimeSubmonoid` in terms of
`ClassGroup.localizationMulEquivOfForallIsPrincipal`. -/
theorem localizationMulEquivOfPrimeSubmonoid_def
    (hW : W ≤ Submonoid.closure ({u : R | IsUnit u} ∪ {p : R | Prime p})) :
    localizationMulEquivOfPrimeSubmonoid W B hW =
      localizationMulEquivOfForallIsPrincipal W B
        (fun _ hv ↦ isPrincipal_of_mem_localizationPrimes_of_le_closure hW hv) := by rfl

/-- `localizationMulEquivOfPrimeSubmonoid W B hW` acts on `ClassGroup R` as
`ClassGroup.extendedHom R B`. -/
@[simp] theorem localizationMulEquivOfPrimeSubmonoid_apply [Module.IsTorsionFree R B]
    (hW : W ≤ Submonoid.closure ({u : R | IsUnit u} ∪ {p : R | Prime p})) (c : ClassGroup R) :
    localizationMulEquivOfPrimeSubmonoid W B hW c = ClassGroup.extendedHom R B c := by
  rw [localizationMulEquivOfPrimeSubmonoid_def, localizationMulEquivOfForallIsPrincipal_apply]

/-- Specialization of `ClassGroup.localizationMulEquivOfPrimeSubmonoid` when `W` is contained in the
submonoid generated by prime elements of `R`. -/
noncomputable def localizationMulEquivOfLeClosurePrime
    (hW : W ≤ Submonoid.closure {p : R | Prime p}) :
    ClassGroup R ≃* ClassGroup B :=
  localizationMulEquivOfPrimeSubmonoid W B
    (hW.trans (Submonoid.closure_mono Set.subset_union_right))

/-- Explicit definition of `ClassGroup.localizationMulEquivOfLeClosurePrime`. -/
theorem localizationMulEquivOfLeClosurePrime_def
    (hW : W ≤ Submonoid.closure {p : R | Prime p}) :
    localizationMulEquivOfLeClosurePrime W B hW =
      localizationMulEquivOfPrimeSubmonoid W B
        (hW.trans (Submonoid.closure_mono Set.subset_union_right)) := by rfl

/-- `localizationMulEquivOfLeClosurePrime W B hW` acts on `ClassGroup R` as
`ClassGroup.extendedHom R B`. -/
@[simp] theorem localizationMulEquivOfLeClosurePrime_apply [Module.IsTorsionFree R B]
    (hW : W ≤ Submonoid.closure {p : R | Prime p}) (c : ClassGroup R) :
    localizationMulEquivOfLeClosurePrime W B hW c = ClassGroup.extendedHom R B c := by
  rw [localizationMulEquivOfLeClosurePrime_def, localizationMulEquivOfPrimeSubmonoid_apply]
end PrimeInvariance
end ClassGroup

namespace IsLocalization
section PrimeInvarianceCriteria
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (W : Submonoid R)
  (B : Type*) [CommRing B] [Algebra R B] [IsLocalization W B]

/-- **Nagata's PID invariance criterion**: if `W` lies in the submonoid generated by units and prime
elements of a Dedekind domain `R`, then `R` is a principal ideal domain if and only if its
localization `B` at `W` is a principal ideal domain. -/
theorem isPrincipalIdealRing_iff_of_le_closure
    (hW : W ≤ Submonoid.closure ({u : R | IsUnit u} ∪ {p : R | Prime p})) :
    IsPrincipalIdealRing R ↔ IsPrincipalIdealRing B := by
  have hW0 : W ≤ R⁰ := hW.trans IsDedekindDomain.closure_isUnit_union_prime_le_nonZeroDivisors
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hW0
  have : IsDedekindDomain B := IsLocalization.isDedekindDomain R hW0 B
  rw [TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup,
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup]
  exact (ClassGroup.localizationMulEquivOfPrimeSubmonoid W B hW).toEquiv.subsingleton_congr

/-- Specialization of `IsLocalization.isPrincipalIdealRing_iff_of_le_closure` when `W` lies in the
submonoid generated by prime elements of `R`. -/
theorem isPrincipalIdealRing_iff_of_le_closure_prime
    (hW : W ≤ Submonoid.closure {p : R | Prime p}) :
    IsPrincipalIdealRing R ↔ IsPrincipalIdealRing B :=
  isPrincipalIdealRing_iff_of_le_closure W B
    (hW.trans (Submonoid.closure_mono Set.subset_union_right))

/-- **Nagata's UFD invariance criterion**: if `W` lies in the submonoid generated by units and prime
elements of a Dedekind domain `R`, then `R` is a unique factorization domain if and only if its
localization `B` at `W` is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_iff_of_le_closure [IsDomain B]
    (hW : W ≤ Submonoid.closure ({u : R | IsUnit u} ∪ {p : R | Prime p})) :
    UniqueFactorizationMonoid R ↔ UniqueFactorizationMonoid B := by
  have hW0 : W ≤ R⁰ := hW.trans IsDedekindDomain.closure_isUnit_union_prime_le_nonZeroDivisors
  have : IsDedekindDomain B := IsLocalization.isDedekindDomain R hW0 B
  have hR : UniqueFactorizationMonoid R ↔ IsPrincipalIdealRing R :=
    ⟨fun _ ↦ IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid R,
      fun _ ↦ inferInstance⟩
  have hB : UniqueFactorizationMonoid B ↔ IsPrincipalIdealRing B :=
    ⟨fun _ ↦ IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid B,
      fun _ ↦ inferInstance⟩
  rw [hR, hB]
  exact isPrincipalIdealRing_iff_of_le_closure W B hW

/-- Specialization of `IsLocalization.uniqueFactorizationMonoid_iff_of_le_closure` when `W` lies in
the submonoid generated by prime elements of `R`. -/
theorem uniqueFactorizationMonoid_iff_of_le_closure_prime [IsDomain B]
    (hW : W ≤ Submonoid.closure {p : R | Prime p}) :
    UniqueFactorizationMonoid R ↔ UniqueFactorizationMonoid B :=
  uniqueFactorizationMonoid_iff_of_le_closure W B
    (hW.trans (Submonoid.closure_mono Set.subset_union_right))
end PrimeInvarianceCriteria
namespace Away

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {p : R}
  (B : Type*) [CommRing B] [Algebra R B] [IsLocalization.Away p B]

/-- Localizing a Dedekind domain `R` away from a prime element `p` preserves the principal ideal
ring property in both directions. -/
theorem isPrincipalIdealRing_iff_of_prime (hp : Prime p) :
    IsPrincipalIdealRing R ↔ IsPrincipalIdealRing B :=
  IsLocalization.isPrincipalIdealRing_iff_of_le_closure_prime (Submonoid.powers p) B
    (Submonoid.powers_le.mpr (Submonoid.subset_closure hp))

/-- Localizing a Dedekind domain `R` away from a prime element `p` preserves unique factorization in
both directions. -/
theorem uniqueFactorizationMonoid_iff_of_prime [IsDomain B] (hp : Prime p) :
    UniqueFactorizationMonoid R ↔ UniqueFactorizationMonoid B :=
  IsLocalization.uniqueFactorizationMonoid_iff_of_le_closure_prime (Submonoid.powers p) B
    (Submonoid.powers_le.mpr (Submonoid.subset_closure hp))
end Away
end IsLocalization

/-! ### 6. Quadratic-order capitulation and prime-invariance witnesses over `ℤ[√-5]` -/

namespace QuadraticAlgebra

open _root_.QuadraticAlgebra NumberField TauCeti.NumberField.SqrtNegFive

private lemma squarefree_neg_five : Squarefree (-5 : ℤ) :=
  (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree

/-- The integral quadratic ring `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0` is a Dedekind domain, as it is
isomorphic to the ring of integers of `ℚ(√-5)`. -/
scoped instance instIsDedekindDomainSqrtNegFive : IsDedekindDomain (QuadraticAlgebra ℤ (-5) 0) :=
  PaperLib.RingEquiv.isDedekindDomain
    (ringOfIntegersEquiv squarefree_neg_five (by decide)).toRingEquiv

open scoped _root_.QuadraticAlgebra

/-- The Dedekind domain `ℤ[√-5]` is not a principal ideal domain. -/
theorem not_isPrincipalIdealRing_sqrtNegFive :
    ¬ IsPrincipalIdealRing (QuadraticAlgebra ℤ (-5) 0) :=
  fun h ↦ not_isPrincipal_span_two_omega_sub_one (h.principal _)

private noncomputable def primeAboveTwoSqrtNegFive :
    HeightOneSpectrum (QuadraticAlgebra ℤ (-5) 0) where
  asIdeal := Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0), ω - 1}
  isPrime := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (isMaximal_span_natCast_omega_sub (p := 2) (a := -5) (b := 0) (r := 1)
      (by norm_num)).isPrime
  ne_bot := by
    intro h
    have h2 : (2 : QuadraticAlgebra ℤ (-5) 0) ∈
        Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0), ω - 1} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at h2
    exact two_ne_zero h2

/-- Positive non-vacuity witness for `localizationPrimes`: the ramified prime `(2, ω - 1)` of
`ℤ[√-5]` belongs to `localizationPrimes (Submonoid.powers 2)`. -/
theorem exists_mem_localizationPrimes_powers_two_sqrtNegFive :
    ∃ v : HeightOneSpectrum (QuadraticAlgebra ℤ (-5) 0),
      v ∈ IsDedekindDomain.localizationPrimes (Submonoid.powers 2) :=
  ⟨primeAboveTwoSqrtNegFive,
    (IsDedekindDomain.mem_localizationPrimes_powers_iff 2 _).mpr (Ideal.subset_span (by simp))⟩

/-- The rational prime `11` remains inert and hence prime in `ℤ[√-5]`. -/
theorem prime_eleven_sqrtNegFive : Prime (11 : QuadraticAlgebra ℤ (-5) 0) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hmaxO : (Ideal.span {((11 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))}).IsMaximal := by
    rw [isMaximal_span_natCast_iff_of_mod_four_ne_one squarefree_neg_five (by decide)]
    intro r ⟨k, hk⟩
    have hdiv : (r * r - (-5)) % 11 = 0 := Int.emod_eq_zero_of_dvd ⟨k, by rwa [← sq]⟩
    rw [Int.sub_emod, Int.mul_emod] at hdiv
    set m := r % 11
    have h0 : 0 ≤ m := Int.emod_nonneg r (by omega)
    have h11 : m < 11 := Int.emod_lt_of_pos r (by omega)
    interval_cases m <;> omega
  let e := ringOfIntegersEquiv squarefree_neg_five (by decide)
  have hmax : (Ideal.span {(11 : QuadraticAlgebra ℤ (-5) 0)}).IsMaximal := by
    have heq : (Ideal.span {((11 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))}).map e =
        Ideal.span {(11 : QuadraticAlgebra ℤ (-5) 0)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      rfl
    rw [← heq, Ideal.isMaximal_map_iff_of_bijective _ e.bijective]
    exact hmaxO
  exact (Ideal.span_singleton_prime (by decide)).mp hmax.isPrime

/-- Negative non-vacuity witness for `localizationPrimes`: the inert prime `(11)` of `ℤ[√-5]` does
not belong to `localizationPrimes (Submonoid.powers 2)`. -/
theorem exists_notMem_localizationPrimes_powers_two_sqrtNegFive :
    ∃ v : HeightOneSpectrum (QuadraticAlgebra ℤ (-5) 0),
      v ∉ IsDedekindDomain.localizationPrimes (Submonoid.powers 2) := by
  have hp := prime_eleven_sqrtNegFive
  let v11 : HeightOneSpectrum (QuadraticAlgebra ℤ (-5) 0) :=
    ⟨Ideal.span {11}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp,
      mt Ideal.span_singleton_eq_bot.mp hp.ne_zero⟩
  refine ⟨v11, fun hmem ↦ ?_⟩
  rw [IsDedekindDomain.mem_localizationPrimes_powers_iff, Ideal.mem_span_singleton] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hre := congrArg _root_.QuadraticAlgebra.re hz
  simp only [re_mul, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero] at hre
  omega

/-- Inverting `2` in `ℤ[√-5]` capitulates the non-principal prime `(2, ω - 1)` of order `2` and
produces a principal ideal domain. -/
theorem isPrincipalIdealRing_away_two_sqrtNegFive :
    IsPrincipalIdealRing (Localization.Away (2 : QuadraticAlgebra ℤ (-5) 0)) := by
  rw [IsLocalization.Away.isPrincipalIdealRing_iff (a := (2 : QuadraticAlgebra ℤ (-5) 0))]
  have hv_ne_one : primeAboveTwoSqrtNegFive.classGroupMk ≠ 1 := by
    rw [ne_eq, HeightOneSpectrum.classGroupMk_eq_mk0, ClassGroup.mk0_eq_one_iff]
    exact not_isPrincipal_span_two_omega_sub_one
  obtain ⟨_, -, huniq⟩ :=
    (Nat.card_eq_two_iff' (1 : ClassGroup (QuadraticAlgebra ℤ (-5) 0))).mp natCard_classGroup_eq_two
  refine eq_top_iff.mpr fun c _ ↦ ?_
  by_cases hc : c = 1
  · exact hc ▸ Subgroup.one_mem _
  · have hceq : c = primeAboveTwoSqrtNegFive.classGroupMk :=
      (huniq c hc).trans (huniq _ hv_ne_one).symm
    rw [hceq]
    exact Subgroup.subset_closure ⟨primeAboveTwoSqrtNegFive, Ideal.subset_span (by simp), rfl⟩

/-- The localization `ℤ[√-5][1/2]` away from `2` has trivial ideal class group. -/
theorem subsingleton_classGroup_away_two_sqrtNegFive :
    Subsingleton (ClassGroup (Localization.Away (2 : QuadraticAlgebra ℤ (-5) 0))) :=
  TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp
    isPrincipalIdealRing_away_two_sqrtNegFive

/-- The localization `ℤ[√-5][1/2]` away from `2` is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_away_two_sqrtNegFive :
    UniqueFactorizationMonoid (Localization.Away (2 : QuadraticAlgebra ℤ (-5) 0)) := by
  have := isPrincipalIdealRing_away_two_sqrtNegFive
  infer_instance

/-- Active witness for Nagata's prime-element invariance: inverting the prime element `11` in
`ℤ[√-5]` preserves the class number `2`. -/
theorem natCard_classGroup_away_eleven_sqrtNegFive :
    Nat.card (ClassGroup (Localization.Away ((11 : ℕ) : QuadraticAlgebra ℤ (-5) 0))) = 2 := by
  have hp11 : Prime ((11 : ℕ) : QuadraticAlgebra ℤ (-5) 0) := by
    simpa using prime_eleven_sqrtNegFive
  have hequiv := ClassGroup.localizationMulEquivOfLeClosurePrime
    (Submonoid.powers ((11 : ℕ) : QuadraticAlgebra ℤ (-5) 0))
    (Localization.Away ((11 : ℕ) : QuadraticAlgebra ℤ (-5) 0))
    (Submonoid.powers_le.mpr (Submonoid.subset_closure hp11))
  exact (Nat.card_congr hequiv.symm.toEquiv).trans natCard_classGroup_eq_two

/-- Unlike `ℤ[√-5][1/2]`, localizing `ℤ[√-5]` away from the prime element `11` does not produce a
principal ideal domain. -/
theorem not_isPrincipalIdealRing_away_eleven_sqrtNegFive :
    ¬ IsPrincipalIdealRing (Localization.Away (11 : QuadraticAlgebra ℤ (-5) 0)) := by
  rw [← IsLocalization.Away.isPrincipalIdealRing_iff_of_prime _ prime_eleven_sqrtNegFive]
  exact not_isPrincipalIdealRing_sqrtNegFive
end QuadraticAlgebra

end PaperLib

end
