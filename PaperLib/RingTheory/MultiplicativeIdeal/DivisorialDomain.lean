module

public import PaperLib.RingTheory.MultiplicativeIdeal.StarOperation
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.RingTheory.Ideal.FractionalIdeal.Divisorial
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Divisorial Domains, Uppers to Zero, and UMt-Domains

This module introduces divisorial domains (`Ring.IsDivisorialDomain`), uppers to zero in
polynomial rings (`Polynomial.IsUpperToZero`), and UMt-domains (`Ring.IsUMtDomain`), together
with the polynomial-extension permanence of divisorial ideals and concrete Dedekind/polynomial
witnesses:

1. **Divisorial domains (`Ring.IsDivisorialDomain`)**: an integral domain $R$ is a *divisorial
   domain* if every nonzero fractional ideal $I$ in `FractionRing R` is divisorial (`I⁻¹⁻¹ = I`).
   We establish fraction-field independence (`Ring.isDivisorialDomain_iff`,
   `Ring.IsDivisorialDomain.isDivisorial`), the integral-ideal reduction
   (`Ring.isDivisorialDomain_iff_forall_ideal`), and invariance under ring equivalences
   (`RingEquiv.isDivisorialDomain_iff`).
2. **Uppers to zero and UMt-domains (`Polynomial.IsUpperToZero`, `Ring.IsUMtDomain`)**: a prime
   ideal $Q \subset D[X]$ is an *upper to zero* if $Q \ne \bot$ and $Q \cap D = \bot$; an integral
   domain $R$ is a *UMt-domain* if every upper to zero $Q \subset R[X]$ is a maximal $t$-ideal of
   $R[X]$ (every proper $t$-closed ideal $P \supseteq Q$ equals $Q$). We prove the
   fraction-field-independent characterization `Ring.isUMtDomain_iff`.
3. **Polynomial extension of divisorial ideals and witnesses**: if $I \subseteq R$ is a divisorial
   ideal, then its polynomial extension $I[X] = I.\mathrm{map}\; C \subseteq R[X]$ is divisorial
   (`FractionalIdeal.isDivisorial_map_polynomial`), and remains proper whenever $I \ne \top$
   (`Ideal.map_C_ne_top`). Every Dedekind domain is a divisorial domain
   (`IsDedekindDomain.toIsDivisorialDomain`), whereas $\mathbb{Z}[X]$ is not a divisorial domain
   (`Polynomial.not_isDivisorialDomain_int`).

## Main declarations

- `Ring.IsDivisorialDomain`, `Ring.isDivisorialDomain_def`,
  `Ring.isDivisorialDomain_iff_fractionRing`, `Ring.isDivisorialDomain_iff`,
  `Ring.IsDivisorialDomain.isDivisorial`, `Ring.isDivisorialDomain_iff_forall_ideal`,
  `RingEquiv.isDivisorialDomain_iff`: definition, fraction-field independence, integral-ideal
  criterion, and ring-equivalence invariance of divisorial domains.
- `Polynomial.IsUpperToZero`, `Polynomial.isUpperToZero_def`, `Polynomial.isUpperToZero_iff`,
  `Ring.IsUMtDomain`, `Ring.isUMtDomain_def`, `Ring.isUMtDomain_iff_fractionRing`,
  `Ring.isUMtDomain_iff`: uppers to zero in polynomial domains and UMt-domains.
- `Ideal.map_C_ne_top`, `FractionalIdeal.isDivisorial_map_polynomial`: preservation of properness
  and divisoriality under polynomial extension `Ideal.map Polynomial.C`.
- `IsDedekindDomain.toIsDivisorialDomain`, `Polynomial.not_isDivisorialDomain_int`: concrete
  Dedekind-domain and $\mathbb{Z}[X]$ witnesses.

## References

* Viet-Hoang Tran, Thieu N. Vo, Tan M. Nguyen, *A one-dimensional coherent domain with
  non-Prüfer integral closure*, arXiv:2609.21013 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial nonZeroDivisors

/-! ### Divisorial domains and equivalent characterizations -/

section DivisorialDomain

namespace Ring

/-- An integral domain $R$ is a *divisorial domain* if every nonzero fractional ideal of $R$ in
`FractionRing R` is divisorial (`(I⁻¹)⁻¹ = I`). By `Ring.isDivisorialDomain_iff`, this condition is
independent of the choice of fraction field of $R$. -/
class IsDivisorialDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- Every nonzero fractional ideal in `FractionRing R` is divisorial. -/
  isDivisorial_fractionRing :
    ∀ ⦃I : FractionalIdeal R⁰ (FractionRing R)⦄, I ≠ 0 → FractionalIdeal.IsDivisorial I

/-- Definitional characterization of `Ring.IsDivisorialDomain R` in `FractionRing R`. -/
theorem isDivisorialDomain_def (R : Type*) [CommRing R] [IsDomain R] :
    IsDivisorialDomain R ↔
      ∀ ⦃I : FractionalIdeal R⁰ (FractionRing R)⦄, I ≠ 0 → FractionalIdeal.IsDivisorial I :=
  ⟨fun h ↦ h.isDivisorial_fractionRing, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Ring.IsDivisorialDomain R` in `FractionRing R`. -/
@[grind =] theorem isDivisorialDomain_iff_fractionRing {R : Type*} [CommRing R] [IsDomain R] :
    IsDivisorialDomain R ↔
      ∀ ⦃I : FractionalIdeal R⁰ (FractionRing R)⦄, I ≠ 0 → FractionalIdeal.IsDivisorial I :=
  isDivisorialDomain_def R

section AnyFractionField

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma isDivisorial_canonicalEquiv_iff {K K' : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] [Field K'] [Algebra R K'] [IsFractionRing R K']
    (I : FractionalIdeal R⁰ K) :
    FractionalIdeal.IsDivisorial (FractionalIdeal.canonicalEquiv R⁰ K K' I) ↔
      FractionalIdeal.IsDivisorial I := by
  let e : K ≃ₐ[R] K' := IsLocalization.algEquiv R⁰ K K'
  have hmap : ∀ J : FractionalIdeal R⁰ K,
      FractionalIdeal.canonicalEquiv R⁰ K K' J = J.map (e : K →ₐ[R] K') :=
    fun J ↦ FractionalIdeal.ext fun y ↦ by
      rw [FractionalIdeal.mem_canonicalEquiv_apply, FractionalIdeal.mem_map]; rfl
  simp only [FractionalIdeal.isDivisorial_iff]
  rw [hmap I, ← FractionalIdeal.map_inv K I e, ← FractionalIdeal.map_inv K I⁻¹ e,
    ← hmap (I⁻¹)⁻¹, ← hmap I]
  exact (FractionalIdeal.canonicalEquiv R⁰ K K').injective.eq_iff

/-- Fraction-field-independent characterization of divisorial domains: for any fraction field $K$
of $R$, `Ring.IsDivisorialDomain R` holds if and only if every nonzero fractional ideal in
`FractionalIdeal R⁰ K` is divisorial. -/
theorem isDivisorialDomain_iff (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsDivisorialDomain R ↔
      ∀ ⦃I : FractionalIdeal R⁰ K⦄, I ≠ 0 → FractionalIdeal.IsDivisorial I := by
  rw [isDivisorialDomain_iff_fractionRing]
  let e := FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) K
  refine ⟨fun h I hI ↦ ?_, fun h I hI ↦ ?_⟩
  · have hI' : e.symm I ≠ 0 := mt (fun h0 ↦ by simpa [e] using congrArg e h0) hI
    have hdiv := isDivisorial_canonicalEquiv_iff (K := FractionRing R) (K' := K) (e.symm I)
    simpa [e] using hdiv.mpr (h hI')
  · have hI' : e I ≠ 0 := mt (fun h0 ↦ e.injective (h0.trans e.map_zero.symm)) hI
    exact (isDivisorial_canonicalEquiv_iff (K := FractionRing R) (K' := K) I).mp (h hI')

/-- Over a divisorial domain $R$, every nonzero fractional ideal $I$ in any fraction field $K$ of
$R$ is divisorial. -/
theorem IsDivisorialDomain.isDivisorial [IsDivisorialDomain R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    FractionalIdeal.IsDivisorial I :=
  (isDivisorialDomain_iff K).mp ‹_› hI

/-- An integral domain $R$ with fraction field $K$ is a divisorial domain if and only if every
nonzero integral ideal $I \subseteq R$ is divisorial as a fractional ideal in
`FractionalIdeal R⁰ K`. -/
theorem isDivisorialDomain_iff_forall_ideal (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    IsDivisorialDomain R ↔
      ∀ ⦃I : Ideal R⦄, I ≠ ⊥ → FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ K) := by
  rw [isDivisorialDomain_iff K]
  refine ⟨fun h I hI ↦ h (FractionalIdeal.coeIdeal_ne_zero.mpr hI), fun h I hI ↦ ?_⟩
  obtain ⟨a, J, _, rfl⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I
  have hJ : J ≠ ⊥ := FractionalIdeal.coeIdeal_ne_zero.mp (right_ne_zero_of_mul hI)
  rw [FractionalIdeal.isDivisorial_iff_vClosure_eq, FractionalIdeal.vClosure_spanSingleton_mul,
    FractionalIdeal.isDivisorial_iff_vClosure_eq.mp (h hJ)]

end AnyFractionField

end Ring

section RingEquiv

private lemma isDivisorialDomain_of_ringEquiv {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (e : R ≃+* S) (hR : Ring.IsDivisorialDomain R) :
    Ring.IsDivisorialDomain S := by
  rw [Ring.isDivisorialDomain_iff_forall_ideal (FractionRing S)]
  intro I hI
  have hI0 : (I : FractionalIdeal S⁰ (FractionRing S)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hI
  let J : Ideal R := I.comap e.toRingHom
  have hJ : J ≠ ⊥ := by
    rw [Submodule.ne_bot_iff] at hI ⊢
    obtain ⟨s, hsI, hs0⟩ := hI
    exact ⟨e.symm s, by rw [Ideal.mem_comap]; change e (e.symm s) ∈ I; rwa [e.apply_symm_apply],
      by simpa using hs0⟩
  have hJdiv : FractionalIdeal.IsDivisorial (J : FractionalIdeal R⁰ (FractionRing R)) :=
    (Ring.isDivisorialDomain_iff_forall_ideal (FractionRing R)).mp hR hJ
  have hJ0 : (J : FractionalIdeal R⁰ (FractionRing R)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hJ
  let φ : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv e
  rw [FractionalIdeal.isDivisorial_iff_vClosure_eq]
  refine le_antisymm ?_ ((FractionalIdeal.vClosure S (FractionRing S)).le_closure _)
  intro x hx
  have hx1 : x ∈ (1 : FractionalIdeal S⁰ (FractionRing S)) := by
    have hle : FractionalIdeal.vClosure S (FractionRing S)
          (I : FractionalIdeal S⁰ (FractionRing S)) ≤
        FractionalIdeal.vClosure S (FractionRing S) 1 :=
      (FractionalIdeal.vClosure S (FractionRing S)).mono
        (FractionalIdeal.coeIdeal_le_one (I := I) (S := S⁰) (P := FractionRing S))
    rw [FractionalIdeal.vClosure_one] at hle
    exact hle hx
  obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff S⁰).mp hx1
  suffices hmem : algebraMap R (FractionRing R) (e.symm s) ∈
      FractionalIdeal.vClosure R (FractionRing R) (J : FractionalIdeal R⁰ (FractionRing R)) by
    rw [FractionalIdeal.isDivisorial_iff_vClosure_eq.mp hJdiv] at hmem
    obtain ⟨r, hrJ, hr_eq⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hmem
    have hr' : r = e.symm s := IsFractionRing.injective R (FractionRing R) hr_eq
    have hsI : s ∈ I := by
      have hs' : e (e.symm s) ∈ I := Ideal.mem_comap.mp (hr' ▸ hrJ)
      rwa [e.apply_symm_apply] at hs'
    exact FractionalIdeal.mem_coeIdeal_of_mem S⁰ hsI
  rw [FractionalIdeal.mem_vClosure_iff_forall_le_spanSingleton hJ0]
  intro c hc
  have hI_le : (I : FractionalIdeal S⁰ (FractionRing S)) ≤
      FractionalIdeal.spanSingleton S⁰ (φ c) := by
    intro y hy
    obtain ⟨b, hbI, rfl⟩ := (FractionalIdeal.mem_coeIdeal S⁰).mp hy
    have hbJ : e.symm b ∈ J := by
      rw [Ideal.mem_comap]
      change e (e.symm b) ∈ I
      rwa [e.apply_symm_apply]
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton R⁰).mp
      (hc (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hbJ))
    rw [Algebra.smul_def] at hr
    have hφ := congrArg φ hr
    rw [map_mul, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap, e.apply_symm_apply] at hφ
    exact (FractionalIdeal.mem_spanSingleton S⁰).mpr
      ⟨e r, by rw [Algebra.smul_def, ← hφ, mul_comm]⟩
  obtain ⟨t, ht⟩ := (FractionalIdeal.mem_spanSingleton S⁰).mp
    ((FractionalIdeal.mem_vClosure_iff_forall_le_spanSingleton hI0).mp hx (φ c) hI_le)
  rw [Algebra.smul_def] at ht
  have hφsymm := congrArg φ.symm ht
  have hφsymm_eq : φ.symm = IsFractionRing.ringEquivOfRingEquiv e.symm := rfl
  rw [map_mul, hφsymm_eq, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, ← hφsymm_eq, φ.symm_apply_apply] at hφsymm
  exact (FractionalIdeal.mem_spanSingleton R⁰).mpr
    ⟨e.symm t, by rw [Algebra.smul_def, hφsymm]⟩

/-- Being a divisorial domain is invariant under ring equivalences. -/
theorem RingEquiv.isDivisorialDomain_iff {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (e : R ≃+* S) :
    Ring.IsDivisorialDomain R ↔ Ring.IsDivisorialDomain S :=
  ⟨isDivisorialDomain_of_ringEquiv e, isDivisorialDomain_of_ringEquiv e.symm⟩

end RingEquiv

end DivisorialDomain

/-! ### Uppers to zero and UMt-domains -/

namespace Polynomial

/-- A prime ideal $Q \subset D[X]$ is an *upper to zero* if $Q \ne \bot$ and $Q \cap D = \bot$. -/
def IsUpperToZero {D : Type*} [CommRing D] (Q : Ideal D[X]) : Prop :=
  Q ≠ ⊥ ∧ Q.IsPrime ∧ Q.comap C = ⊥

/-- Definitional characterization of `Polynomial.IsUpperToZero`. -/
theorem isUpperToZero_def {D : Type*} [CommRing D] (Q : Ideal D[X]) :
    IsUpperToZero Q ↔ Q ≠ ⊥ ∧ Q.IsPrime ∧ Q.comap C = ⊥ :=
  Iff.rfl

/-- Simp characterization of `Polynomial.IsUpperToZero`. -/
@[simp, grind =] theorem isUpperToZero_iff {D : Type*} [CommRing D] {Q : Ideal D[X]} :
    IsUpperToZero Q ↔ Q ≠ ⊥ ∧ Q.IsPrime ∧ Q.comap C = ⊥ :=
  Iff.rfl

end Polynomial

section UMtDomain

namespace Ring

/-- An integral domain $R$ is a *UMt-domain* if every upper to zero $Q \subset R[X]$ is a
maximal $t$-ideal of $R[X]$: every proper $t$-closed ideal $P \subset R[X]$ containing $Q$ equals
$Q$. By `Ring.isUMtDomain_iff`, this condition is independent of the choice of fraction field of
$R[X]$. -/
class IsUMtDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- Every upper to zero in $R[X]$ is maximal among proper $t$-closed ideals of $R[X]$. -/
  eq_of_isUpperToZero_le :
    ∀ ⦃Q P : Ideal R[X]⦄, Polynomial.IsUpperToZero Q → P ≠ ⊤ → Q ≤ P →
      FractionalIdeal.IsTClosed (P : FractionalIdeal R[X]⁰ (FractionRing R[X])) → Q = P

/-- Definitional characterization of `Ring.IsUMtDomain R` in `FractionRing R[X]`. -/
theorem isUMtDomain_def (R : Type*) [CommRing R] [IsDomain R] :
    IsUMtDomain R ↔
      ∀ ⦃Q P : Ideal R[X]⦄, Polynomial.IsUpperToZero Q → P ≠ ⊤ → Q ≤ P →
        FractionalIdeal.IsTClosed (P : FractionalIdeal R[X]⁰ (FractionRing R[X])) → Q = P :=
  ⟨fun h ↦ h.eq_of_isUpperToZero_le, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Ring.IsUMtDomain R` in `FractionRing R[X]`. -/
@[grind =] theorem isUMtDomain_iff_fractionRing {R : Type*} [CommRing R] [IsDomain R] :
    IsUMtDomain R ↔
      ∀ ⦃Q P : Ideal R[X]⦄, Polynomial.IsUpperToZero Q → P ≠ ⊤ → Q ≤ P →
        FractionalIdeal.IsTClosed (P : FractionalIdeal R[X]⁰ (FractionRing R[X])) → Q = P :=
  isUMtDomain_def R

private lemma tStarOperation_canonicalEquiv {A : Type*} [CommRing A] [IsDomain A]
    {K K' : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra A K'] [IsFractionRing A K'] (I : FractionalIdeal A⁰ K) :
    FractionalIdeal.tStarOperation A K' (FractionalIdeal.canonicalEquiv A⁰ K K' I) =
      FractionalIdeal.canonicalEquiv A⁰ K K' (FractionalIdeal.tStarOperation A K I) := by
  let e := FractionalIdeal.canonicalEquiv A⁰ K K'
  let φ : K ≃ₐ[A] K' := IsLocalization.algEquiv A⁰ K K'
  have hmap : ∀ J : FractionalIdeal A⁰ K, e J = J.map (φ : K →ₐ[A] K') := fun J ↦
    FractionalIdeal.ext fun y ↦ by
      rw [FractionalIdeal.mem_canonicalEquiv_apply, FractionalIdeal.mem_map]; rfl
  have hsymm : ∀ J : FractionalIdeal A⁰ K', e.symm J = J.map (φ.symm : K' →ₐ[A] K) := by
    intro J
    rw [FractionalIdeal.canonicalEquiv_symm]
    exact FractionalIdeal.ext fun y ↦ by
      rw [FractionalIdeal.mem_canonicalEquiv_apply, FractionalIdeal.mem_map]; rfl
  have hmono : ∀ {J₁ J₂ : FractionalIdeal A⁰ K}, J₁ ≤ J₂ → e J₁ ≤ e J₂ := fun h y hy ↦ by
    rw [FractionalIdeal.mem_canonicalEquiv_apply] at hy ⊢
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, h hz, rfl⟩
  have hsymm_mono : ∀ {J₁ J₂ : FractionalIdeal A⁰ K'}, J₁ ≤ J₂ → e.symm J₁ ≤ e.symm J₂ :=
    fun h y hy ↦ by
      rw [FractionalIdeal.canonicalEquiv_symm, FractionalIdeal.mem_canonicalEquiv_apply] at hy ⊢
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z, h hz, rfl⟩
  have hv : ∀ J : FractionalIdeal A⁰ K,
      FractionalIdeal.vStarOperation A K' (e J) = e (FractionalIdeal.vStarOperation A K J) := by
    intro J
    simp only [FractionalIdeal.vStarOperation_apply]
    rw [hmap J, ← FractionalIdeal.map_inv K J φ, ← FractionalIdeal.map_inv K J⁻¹ φ, ← hmap (J⁻¹)⁻¹]
  have hfg : ∀ J : FractionalIdeal A⁰ K', (J : Submodule A K').FG →
      ((e.symm J : FractionalIdeal A⁰ K) : Submodule A K).FG := by
    intro J hJ
    rw [hsymm J, FractionalIdeal.coe_map]
    exact hJ.map (φ.symm : K' →ₐ[A] K).toLinearMap
  have hfg' : ∀ J : FractionalIdeal A⁰ K, (J : Submodule A K).FG →
      ((e J : FractionalIdeal A⁰ K') : Submodule A K').FG := by
    intro J hJ
    rw [hmap J, FractionalIdeal.coe_map]
    exact hJ.map (φ : K →ₐ[A] K').toLinearMap
  ext x
  simp only [FractionalIdeal.tStarOperation_def]
  rw [FractionalIdeal.StarOperation.mem_finitary_iff]
  constructor
  · rintro ⟨J, hJle, hJfg, hxJ⟩
    have hx' : φ.symm x ∈ FractionalIdeal.vStarOperation A K (e.symm J) := by
      have hx1 : φ.symm x ∈ e.symm (FractionalIdeal.vStarOperation A K' J) := by
        rw [hsymm, FractionalIdeal.mem_map]
        exact ⟨x, hxJ, rfl⟩
      have hev := hv (e.symm J)
      rw [RingEquiv.apply_symm_apply] at hev
      rw [hev] at hx1
      simpa [e] using hx1
    have hmem : φ.symm x ∈ (FractionalIdeal.vStarOperation A K).finitary I := by
      rw [FractionalIdeal.StarOperation.mem_finitary_iff]
      refine ⟨e.symm J, ?_, hfg J hJfg, hx'⟩
      simpa [e] using hsymm_mono hJle
    rw [hmap, FractionalIdeal.mem_map]
    exact ⟨φ.symm x, hmem, φ.apply_symm_apply x⟩
  · intro hx
    rw [hmap, FractionalIdeal.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [FractionalIdeal.StarOperation.mem_finitary_iff] at hy
    obtain ⟨J, hJI, hJfg, hyJ⟩ := hy
    refine ⟨e J, hmono hJI, hfg' J hJfg, ?_⟩
    rw [hv J, hmap, FractionalIdeal.mem_map]
    exact ⟨y, hyJ, rfl⟩

private lemma isTClosed_canonicalEquiv_iff {A : Type*} [CommRing A] [IsDomain A]
    {K K' : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra A K'] [IsFractionRing A K'] (I : FractionalIdeal A⁰ K) :
    FractionalIdeal.IsTClosed (FractionalIdeal.canonicalEquiv A⁰ K K' I) ↔
      FractionalIdeal.IsTClosed I := by
  simp only [FractionalIdeal.isTClosed_iff, tStarOperation_canonicalEquiv]
  exact (FractionalIdeal.canonicalEquiv A⁰ K K').injective.eq_iff

/-- Fraction-field-independent characterization of UMt-domains: for any fraction field $K$ of
$R[X]$, `Ring.IsUMtDomain R` holds if and only if every upper to zero $Q \subset R[X]$ is maximal
among proper ideals $P \subset R[X]$ that are $t$-closed in `FractionalIdeal R[X]⁰ K`. -/
theorem isUMtDomain_iff {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R[X] K] [IsFractionRing R[X] K] :
    IsUMtDomain R ↔
      ∀ ⦃Q P : Ideal R[X]⦄, Polynomial.IsUpperToZero Q → P ≠ ⊤ → Q ≤ P →
        FractionalIdeal.IsTClosed (P : FractionalIdeal R[X]⁰ K) → Q = P := by
  rw [isUMtDomain_iff_fractionRing]
  have hcanon : ∀ P : Ideal R[X],
      FractionalIdeal.canonicalEquiv R[X]⁰ (FractionRing R[X]) K
        (P : FractionalIdeal R[X]⁰ (FractionRing R[X])) = (P : FractionalIdeal R[X]⁰ K) :=
    fun P ↦ FractionalIdeal.canonicalEquiv_coeIdeal R[X]⁰ (FractionRing R[X]) K P
  refine ⟨fun h Q P hQ hP hQP hPT ↦ ?_, fun h Q P hQ hP hQP hPT ↦ ?_⟩
  · exact h hQ hP hQP ((isTClosed_canonicalEquiv_iff _).mp (by rw [hcanon P]; exact hPT))
  · exact h hQ hP hQP (by rw [← hcanon P]; exact (isTClosed_canonicalEquiv_iff _).mpr hPT)

end Ring

end UMtDomain

/-! ### Polynomial extension of divisorial ideals -/

section PolynomialExtension

/-- If $I \subset R$ is a proper ideal, then its polynomial extension $I.\mathrm{map}\; C$ in
$R[X]$ is proper. -/
theorem Ideal.map_C_ne_top {R : Type*} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤) :
    I.map (Polynomial.C : R →+* R[X]) ≠ ⊤ := by
  rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_map_C_iff]
  intro h
  exact hI ((Ideal.eq_top_iff_one I).mpr (by simpa using h 0))

/-- If $I \subseteq R$ is a divisorial ideal (in some fraction field $K$ of $R$), then its
polynomial extension $I[X] = I.\mathrm{map}\; C \subseteq R[X]$ is divisorial (and hence also
$t$-closed) as a fractional ideal of $R[X]$ in `FractionRing R[X]`. -/
theorem FractionalIdeal.isDivisorial_map_polynomial {R : Type*} [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {I : Ideal R}
    (hI : FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ K)) :
    FractionalIdeal.IsDivisorial
      ((I.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) :
        FractionalIdeal R[X]⁰ (FractionRing R[X])) := by
  classical
  by_cases hIbot : I = ⊥
  · simp [hIbot]
  change I ≠ ⊥ at hIbot
  have hI0 : (I : FractionalIdeal R⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hIbot
  have hmap_ne_bot : I.map (Polynomial.C : R →+* R[X]) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff] at hIbot ⊢
    obtain ⟨a, haI, ha0⟩ := hIbot
    exact ⟨Polynomial.C a, Ideal.mem_map_of_mem _ haI, by simpa using ha0⟩
  have hmap0 :
      ((I.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) :
        FractionalIdeal R[X]⁰ (FractionRing R[X])) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hmap_ne_bot
  rw [FractionalIdeal.isDivisorial_iff_vClosure_eq]
  refine le_antisymm ?_ ((FractionalIdeal.vClosure R[X] (FractionRing R[X])).le_closure _)
  intro x hx
  have hx1 : x ∈ (1 : FractionalIdeal R[X]⁰ (FractionRing R[X])) := by
    have hle :
        FractionalIdeal.vClosure R[X] (FractionRing R[X])
          ((I.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) :
            FractionalIdeal R[X]⁰ (FractionRing R[X])) ≤
          FractionalIdeal.vClosure R[X] (FractionRing R[X]) 1 :=
      (FractionalIdeal.vClosure R[X] (FractionRing R[X])).mono
        (FractionalIdeal.coeIdeal_le_one
          (I := I.map (Polynomial.C : R →+* R[X])) (S := R[X]⁰) (P := FractionRing R[X]))
    rw [FractionalIdeal.vClosure_one] at hle
    exact hle hx
  obtain ⟨h, rfl⟩ := (FractionalIdeal.mem_one_iff R[X]⁰).mp hx1
  refine FractionalIdeal.mem_coeIdeal_of_mem R[X]⁰ (Ideal.mem_map_C_iff.mpr fun n ↦ ?_)
  suffices hcoeff : algebraMap R K (h.coeff n) ∈
      FractionalIdeal.vClosure R K (I : FractionalIdeal R⁰ K) by
    rw [FractionalIdeal.isDivisorial_iff_vClosure_eq.mp hI] at hcoeff
    obtain ⟨r, hrI, hr_eq⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hcoeff
    exact (IsFractionRing.injective R K hr_eq) ▸ hrI
  rw [FractionalIdeal.mem_vClosure_iff_forall_le_spanSingleton hI0]
  intro c hc
  obtain ⟨a, b, hb_mem, hcab⟩ := IsFractionRing.div_surjective R c
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hbK : algebraMap R K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_mem
  have hbL : algebraMap R[X] (FractionRing R[X]) (Polynomial.C b) ≠ 0 := by
    intro h0
    exact hb0 (Polynomial.C_eq_zero.mp
      (IsFractionRing.injective R[X] (FractionRing R[X]) (h0.trans (map_zero _).symm)))
  let c' : FractionRing R[X] :=
    algebraMap R[X] (FractionRing R[X]) (Polynomial.C a) /
      algebraMap R[X] (FractionRing R[X]) (Polynomial.C b)
  have hI_div : ∀ y ∈ I, ∃ r : R, a * r = b * y := by
    intro y hy
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton R⁰).mp
      (hc (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hy))
    rw [Algebra.smul_def, ← hcab, mul_comm, div_mul_eq_mul_div, div_eq_iff hbK,
      mul_comm _ (algebraMap R K b), ← map_mul, ← map_mul] at hr
    exact ⟨r, IsFractionRing.injective R K hr⟩
  have hmap_le :
      ((I.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) :
        FractionalIdeal R[X]⁰ (FractionRing R[X])) ≤
        FractionalIdeal.spanSingleton R[X]⁰ c' := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (FractionalIdeal.mem_coeIdeal R[X]⁰).mp hy
    have hp_coeff : ∀ k : ℕ, ∃ r : R, a * r = b * p.coeff k :=
      fun k ↦ hI_div (p.coeff k) (Ideal.mem_map_C_iff.mp hp k)
    choose r hr using hp_coeff
    let q : R[X] := ∑ k ∈ p.support, Polynomial.monomial k (r k)
    have hmul_poly : Polynomial.C a * q = Polynomial.C b * p := by
      ext m
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      dsimp only [q]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq,
        Polynomial.mem_support_iff]
      by_cases hm : p.coeff m = 0
      · simp [hm]
      · simp [hm, hr m]
    have hmul_L := congrArg (algebraMap R[X] (FractionRing R[X])) hmul_poly
    rw [map_mul, map_mul] at hmul_L
    have hy_eq : algebraMap R[X] (FractionRing R[X]) p =
        c' * algebraMap R[X] (FractionRing R[X]) q := by
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hbL, mul_comm _ (algebraMap _ _ (Polynomial.C b)),
        hmul_L]
    exact (FractionalIdeal.mem_spanSingleton R[X]⁰).mpr
      ⟨q, by rw [Algebra.smul_def, mul_comm, ← hy_eq]⟩
  obtain ⟨g, hg⟩ := (FractionalIdeal.mem_spanSingleton R[X]⁰).mp
    ((FractionalIdeal.mem_vClosure_iff_forall_le_spanSingleton hmap0).mp hx c' hmap_le)
  rw [Algebra.smul_def, mul_comm, div_mul_eq_mul_div, div_eq_iff hbL,
    mul_comm _ (algebraMap _ _ (Polynomial.C b)), ← map_mul, ← map_mul] at hg
  have hpoly : Polynomial.C b * h = Polynomial.C a * g :=
    (IsFractionRing.injective R[X] (FractionRing R[X]) hg).symm
  have hcoeff_eq := congrArg (fun p : R[X] ↦ p.coeff n) hpoly
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hcoeff_eq
  have hK_eq := congrArg (algebraMap R K) hcoeff_eq
  rw [map_mul, map_mul] at hK_eq
  have hfin : algebraMap R K (h.coeff n) = c * algebraMap R K (g.coeff n) := by
    rw [← hcab, div_mul_eq_mul_div, eq_div_iff hbK, mul_comm _ (algebraMap R K b), hK_eq]
  exact (FractionalIdeal.mem_spanSingleton R⁰).mpr
    ⟨g.coeff n, by rw [Algebra.smul_def, mul_comm, ← hfin]⟩

end PolynomialExtension

/-! ### Concrete Dedekind-domain and polynomial witnesses -/

section Witnesses

/-- Every Dedekind domain (and in particular every PID, DVR, or field) is a divisorial domain. -/
instance IsDedekindDomain.toIsDivisorialDomain (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Ring.IsDivisorialDomain R where
  isDivisorial_fractionRing I _ := PaperLib.FractionalIdeal.isDivisorial_of_isDedekindDomain I

/-- The polynomial ring $\mathbb{Z}[X]$ is not a divisorial domain, witnessed by the non-divisorial
ideal $(2, X) \subset \mathbb{Z}[X]$. -/
theorem Polynomial.not_isDivisorialDomain_int : ¬ Ring.IsDivisorialDomain ℤ[X] := by
  intro h
  have hne : FractionalIdeal.intPolyTwoX ≠ 0 := mt FractionalIdeal.inv_eq_zero_iff.mpr (by
    rw [FractionalIdeal.intPolyTwoX_inv]
    exact one_ne_zero)
  exact FractionalIdeal.not_isDivisorial_intPolyTwoX (h.isDivisorial hne)

end Witnesses
