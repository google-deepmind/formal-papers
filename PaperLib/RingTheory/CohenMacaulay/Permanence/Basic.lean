module

public import TauCeti.RingTheory.CohenMacaulay.Ring

import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Localization.Module

/-!
# Globally Cohen–Macaulay Modules and Basic Permanence

Defines globally Cohen–Macaulay finitely generated modules (`Module.IsGloballyCohenMacaulay`)
over commutative rings and establishes linear-equivalence invariance, the four-way `List.TFAE`
characterization (prime localizations, maximal localizations, support-maximal localizations, and
Serre's conditions `(S_n)`), local-to-global and self-ring bridges, unmixedness of associated
primes, localization permanence, surjective restriction-of-scalars equivalence, and quotient
permanence along locally regular and weakly regular sequences.

## Main declarations

* `Module.IsGloballyCohenMacaulay`, `Module.isGloballyCohenMacaulay_def`,
  `Module.isGloballyCohenMacaulay_iff`, `Module.IsGloballyCohenMacaulay.isNoetherianRing`,
  `Module.IsGloballyCohenMacaulay.finite`,
  `Module.IsGloballyCohenMacaulay.isCohenMacaulay_localizedModule`,
  `Module.isGloballyCohenMacaulay_of_subsingleton`, `LinearEquiv.isGloballyCohenMacaulay_iff`.
* `Module.isGloballyCohenMacaulay_tfae`, `Module.isGloballyCohenMacaulay_iff_forall_isMaximal`,
  `Module.isGloballyCohenMacaulay_iff_forall_isMaximal_mem_support`,
  `Module.isGloballyCohenMacaulay_iff_forall_satisfiesSerreS`,
  `Module.IsGloballyCohenMacaulay.satisfiesSerreS`,
  `Module.isGloballyCohenMacaulay_iff_isCohenMacaulay`,
  `Module.isGloballyCohenMacaulay_self_iff`,
  `Module.IsGloballyCohenMacaulay.associatedPrimes_eq_minimalPrimes`,
  `Module.IsGloballyCohenMacaulay.of_isLocalizedModule`,
  `Module.IsGloballyCohenMacaulay.localizedModule`.
* `Module.isGloballyCohenMacaulay_restrictScalars_iff_of_surjective`,
  `Module.IsGloballyCohenMacaulay.quotient_ofList_smul_of_locally_isRegular`,
  `Module.IsGloballyCohenMacaulay.quotient_ofList_smul_of_isWeaklyRegular`.
-/

public section
universe u v w w'
open IsLocalRing RingTheory.Sequence Pointwise

private noncomputable def localizedModuleCongr {R : Type u} [CommRing R] (S : Submonoid R)
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : LocalizedModule S M ≃ₗ[Localization S] LocalizedModule S N :=
  LinearEquiv.ofLinearMap (LocalizedModule.map S e.toLinearMap)
    (LocalizedModule.map S e.symm.toLinearMap)
    (by rw [← LocalizedModule.map_comp, e.comp_symm, LocalizedModule.map_id])
    (by rw [← LocalizedModule.map_comp, e.symm_comp, LocalizedModule.map_id])

/-! ### 1. Globally Cohen–Macaulay modules and basic permanence -/

namespace Module
section Defs
variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
/-- An `R`-module `M` is *globally Cohen–Macaulay* if `R` is Noetherian, `M` is finitely generated,
and `M_p` is Cohen–Macaulay over `R_p` for every prime ideal `p` of `R`. -/
@[expose] def IsGloballyCohenMacaulay : Prop :=
  IsNoetherianRing R ∧ Module.Finite R M ∧ ∀ (p : Ideal R) [p.IsPrime],
    IsCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M)

/-- Definitional equality expanding `Module.IsGloballyCohenMacaulay R M`. -/
theorem isGloballyCohenMacaulay_def : IsGloballyCohenMacaulay R M = (IsNoetherianRing R ∧
    Module.Finite R M ∧ ∀ (p : Ideal R) [p.IsPrime],
      IsCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) := rfl

variable {R M}
/-- Characterization of `Module.IsGloballyCohenMacaulay R M` as Noetherian `R`, finitely generated
`M`, and Cohen–Macaulay localizations `M_p` at every prime ideal `p`. -/
@[grind =] theorem isGloballyCohenMacaulay_iff : IsGloballyCohenMacaulay R M ↔
    IsNoetherianRing R ∧ Module.Finite R M ∧ ∀ (p : Ideal R) [p.IsPrime],
      IsCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := Iff.rfl

/-- `R` is Noetherian whenever `M` is globally Cohen–Macaulay over `R`. -/
theorem IsGloballyCohenMacaulay.isNoetherianRing (h : IsGloballyCohenMacaulay R M) :
    IsNoetherianRing R := h.1

/-- `M` is finitely generated whenever `M` is globally Cohen–Macaulay over `R`. -/
theorem IsGloballyCohenMacaulay.finite (h : IsGloballyCohenMacaulay R M) :
    Module.Finite R M := h.2.1

/-- `M_p` is Cohen–Macaulay over `R_p` whenever `M` is globally Cohen–Macaulay over `R`. -/
theorem IsGloballyCohenMacaulay.isCohenMacaulay_localizedModule
    (h : IsGloballyCohenMacaulay R M) (p : Ideal R) [p.IsPrime] :
    IsCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := h.2.2 p

/-- Over any Noetherian ring `R`, a subsingleton `R`-module is globally Cohen–Macaulay. -/
theorem isGloballyCohenMacaulay_of_subsingleton [IsNoetherianRing R] [Subsingleton M] :
    IsGloballyCohenMacaulay R M :=
  ⟨inferInstance, inferInstance, fun _ _ ↦ isCohenMacaulay_of_subsingleton⟩
end Defs
end Module

namespace LinearEquiv
/-- Global Cohen–Macaulayness is invariant under `R`-linear equivalences across universes. -/
theorem isGloballyCohenMacaulay_iff {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] {N : Type w} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.IsGloballyCohenMacaulay R M ↔ Module.IsGloballyCohenMacaulay R N := by
  rw [Module.isGloballyCohenMacaulay_iff, Module.isGloballyCohenMacaulay_iff]
  exact and_congr_right fun _ ↦ and_congr ⟨fun _ ↦ .equiv e, fun _ ↦ .equiv e.symm⟩ <|
    forall_congr' fun p ↦ forall_congr' fun _ ↦
      (localizedModuleCongr p.primeCompl e).isCohenMacaulay_iff
end LinearEquiv

namespace Module
private theorem isLocalizedModule_comp_atPrime {R : Type u} [CommRing R] (U : Submonoid R)
    {R' : Type v} [CommRing R'] [Algebra R R'] [IsLocalization U R'] {M : Type w} [AddCommGroup M]
    [Module R M] {M' : Type w'} [AddCommGroup M'] [Module R M'] [Module R' M']
    [IsScalarTower R R' M'] (f : M →ₗ[R] M') [IsLocalizedModule U f] (Q : Ideal R') [Q.IsPrime] :
    IsLocalizedModule (Q.under R).primeCompl
      ((LocalizedModule.mkLinearMap Q.primeCompl M').restrictScalars R ∘ₗ f) := by
  have : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.under R) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization U _ Q
  rw [isLocalizedModule_iff_isBaseChange (Q.under R).primeCompl (Localization.AtPrime Q)]
  exact IsBaseChange.comp (IsLocalizedModule.isBaseChange U R' f)
    (LocalizedModule.isBaseChange Q.primeCompl M')

section TFAEAndBridges
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
/-- Four-way equivalence characterizing globally Cohen–Macaulay finite modules over a Noetherian
ring by prime localizations, maximal localizations, support-maximal localizations, and `(S_n)`. -/
theorem isGloballyCohenMacaulay_tfae [IsNoetherianRing R] [Module.Finite R M] :
    [IsGloballyCohenMacaulay R M,
      ∀ (m : Ideal R) [m.IsMaximal],
        IsCohenMacaulay (Localization.AtPrime m) (LocalizedModule m.primeCompl M),
      ∀ (m : Ideal R) [m.IsMaximal], ⟨m, inferInstance⟩ ∈ support R M →
        IsCohenMacaulay (Localization.AtPrime m) (LocalizedModule m.primeCompl M),
      ∀ n : ℕ, SatisfiesSerreS n R M].TFAE := by
  tfae_have 1 → 2 := fun h m _ ↦ h.isCohenMacaulay_localizedModule m
  tfae_have 2 → 3 := fun h m _ _ ↦ h m
  tfae_have 3 → 2 := fun h m hm ↦ by
    by_cases hsupp : (⟨m, hm.isPrime⟩ : PrimeSpectrum R) ∈ support R M
    · exact h m hsupp
    · rw [mem_support_iff, not_nontrivial_iff_subsingleton] at hsupp
      exact isCohenMacaulay_of_subsingleton
  tfae_have 2 → 1 := fun h ↦ ⟨inferInstance, inferInstance, fun p hp ↦ by
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
    have : m.IsPrime := hm.isPrime
    have hdisj : Disjoint (m.primeCompl : Set R) p :=
      Set.disjoint_left.mpr fun _ hx hxp ↦ hx (hpm hxp)
    let P : Ideal (Localization.AtPrime m) := p.map (algebraMap R (Localization.AtPrime m))
    have : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ p hp hdisj
    have hunder : P.under R = p :=
      IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m) hp hdisj
    have : IsLocalization.AtPrime (Localization.AtPrime P) p := by
      convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization m.primeCompl
        (Localization.AtPrime P) P; exact hunder.symm
    let g := (LocalizedModule.mkLinearMap P.primeCompl
      (LocalizedModule m.primeCompl M)).restrictScalars R ∘ₗ
        LocalizedModule.mkLinearMap m.primeCompl M
    have : IsLocalizedModule p.primeCompl g := by
      convert isLocalizedModule_comp_atPrime m.primeCompl
        (LocalizedModule.mkLinearMap m.primeCompl M) P; exact hunder.symm
    exact (isCohenMacaulay_iff_of_isLocalizedModule p g).mp ((h m).localizedModule P)⟩
  tfae_have 1 ↔ 4 := by
    rw [isGloballyCohenMacaulay_iff, forall_satisfiesSerreS_iff_forall_isCohenMacaulay]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩
  tfae_finish

/-- A finitely generated module over a Noetherian ring is globally Cohen–Macaulay iff its
localization at every maximal ideal is Cohen–Macaulay. -/
theorem isGloballyCohenMacaulay_iff_forall_isMaximal [IsNoetherianRing R] [Module.Finite R M] :
    IsGloballyCohenMacaulay R M ↔ ∀ (m : Ideal R) [m.IsMaximal],
      IsCohenMacaulay (Localization.AtPrime m) (LocalizedModule m.primeCompl M) :=
  isGloballyCohenMacaulay_tfae.out 1 2

/-- A finitely generated module over a Noetherian ring is globally Cohen–Macaulay iff its
localization at every maximal ideal in its support is Cohen–Macaulay. -/
theorem isGloballyCohenMacaulay_iff_forall_isMaximal_mem_support [IsNoetherianRing R]
    [Module.Finite R M] : IsGloballyCohenMacaulay R M ↔ ∀ (m : Ideal R) [m.IsMaximal],
      ⟨m, inferInstance⟩ ∈ support R M →
        IsCohenMacaulay (Localization.AtPrime m) (LocalizedModule m.primeCompl M) :=
  isGloballyCohenMacaulay_tfae.out 1 3

/-- A finitely generated module over a Noetherian ring is globally Cohen–Macaulay iff it satisfies
Serre's condition `(S_n)` for every `n : ℕ`. -/
theorem isGloballyCohenMacaulay_iff_forall_satisfiesSerreS [IsNoetherianRing R]
    [Module.Finite R M] : IsGloballyCohenMacaulay R M ↔ ∀ n : ℕ, SatisfiesSerreS n R M :=
  isGloballyCohenMacaulay_tfae.out 1 4

/-- Every globally Cohen–Macaulay module satisfies Serre's condition `(S_n)` for all `n : ℕ`. -/
theorem IsGloballyCohenMacaulay.satisfiesSerreS (h : IsGloballyCohenMacaulay R M) (n : ℕ) :
    SatisfiesSerreS n R M := by
  have := h.isNoetherianRing; have := h.finite
  exact isGloballyCohenMacaulay_iff_forall_satisfiesSerreS.mp h n

/-- Over a Noetherian local ring `R`, `M` is globally Cohen–Macaulay iff `M` is Cohen–Macaulay. -/
theorem isGloballyCohenMacaulay_iff_isCohenMacaulay [IsLocalRing R] [IsNoetherianRing R]
    [Small.{v} R] [Module.Finite R M] : IsGloballyCohenMacaulay R M ↔ IsCohenMacaulay R M := by
  rw [isGloballyCohenMacaulay_iff_forall_satisfiesSerreS]
  refine ⟨fun h ↦ ?_, fun h _ ↦ h.satisfiesSerreS⟩
  have hu : ∀ x : (maximalIdeal R).primeCompl, IsUnit (x : R) := fun x ↦ by
    simpa only [Ideal.mem_primeCompl_iff, mem_maximalIdeal, mem_nonunits_iff,
      not_not] using x.property
  have : IsLocalization.AtPrime R (maximalIdeal R) :=
    IsLocalization.of_le_isUnit fun _ hx ↦ hu ⟨_, hx⟩
  have : IsLocalizedModule (maximalIdeal R).primeCompl LinearMap.id :=
    ⟨fun x ↦ (hu x).map (algebraMap R (Module.End R M)),
      fun m ↦ ⟨(m, 1), by simp⟩, fun hxy ↦ ⟨1, by simpa using hxy⟩⟩
  exact (isCohenMacaulay_iff_of_isLocalizedModule (maximalIdeal R) (B := R) LinearMap.id).mpr
    ((forall_satisfiesSerreS_iff_forall_isCohenMacaulay.mp h) (maximalIdeal R))

/-- `R` is globally Cohen–Macaulay as an `R`-module iff `R` is a Cohen–Macaulay ring. -/
theorem isGloballyCohenMacaulay_self_iff :
    IsGloballyCohenMacaulay R R ↔ TauCeti.Ring.IsCohenMacaulay R := by
  rw [isGloballyCohenMacaulay_iff, TauCeti.Ring.isCohenMacaulay_iff]
  exact and_congr_right fun _ ↦ ⟨fun h p _ ↦
    (LocalizedModule.equivLocalization p.primeCompl).isCohenMacaulay_iff.mp (h.2 p),
    fun h ↦ ⟨inferInstance, fun p _ ↦
      (LocalizedModule.equivLocalization p.primeCompl).isCohenMacaulay_iff.mpr (h p)⟩⟩

/-- Unmixedness of support: globally Cohen–Macaulay modules have no embedded associated primes. -/
theorem IsGloballyCohenMacaulay.associatedPrimes_eq_minimalPrimes
    (h : IsGloballyCohenMacaulay R M) : associatedPrimes R M = (annihilator R M).minimalPrimes := by
  have := h.isNoetherianRing; have := h.finite
  exact satisfiesSerreS_one_iff.mp (h.satisfiesSerreS 1)

/-- Localization preserves global Cohen–Macaulayness along any localized module map `f`. -/
theorem IsGloballyCohenMacaulay.of_isLocalizedModule (h : IsGloballyCohenMacaulay R M)
    (U : Submonoid R) {R' : Type w} [CommRing R'] [Algebra R R'] [IsLocalization U R']
    {M' : Type w'} [AddCommGroup M'] [Module R M'] [Module R' M'] [IsScalarTower R R' M']
    (f : M →ₗ[R] M') [IsLocalizedModule U f] : IsGloballyCohenMacaulay R' M' := by
  have := h.isNoetherianRing; have := h.finite
  have : IsNoetherianRing R' := IsLocalization.isNoetherianRing U R' ‹_›
  have : Module.Finite R' M' := .of_isLocalizedModule U f
  refine ⟨inferInstance, inferInstance, fun Q _ ↦ ?_⟩
  have : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.under R) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization U _ Q
  have := isLocalizedModule_comp_atPrime U f Q
  exact (isCohenMacaulay_iff_of_isLocalizedModule (Q.under R)
    ((LocalizedModule.mkLinearMap Q.primeCompl M').restrictScalars R ∘ₗ f)).mpr
      (h.isCohenMacaulay_localizedModule (Q.under R))

/-- `LocalizedModule U M` is globally Cohen–Macaulay over `Localization U`. -/
theorem IsGloballyCohenMacaulay.localizedModule (h : IsGloballyCohenMacaulay R M)
    (U : Submonoid R) : IsGloballyCohenMacaulay (Localization U) (LocalizedModule U M) :=
  h.of_isLocalizedModule U (LocalizedModule.mkLinearMap U M)
end TFAEAndBridges

section SurjectiveAndRegularQuotients
private theorem isLocalizedModule_of_surjective_algebraMap {R : Type u} {T : Type v} [CommRing R]
    [CommRing T] [Algebra R T] {N : Type w} [AddCommGroup N] [Module R N] [Module T N]
    [IsScalarTower R T N] (hsurj : Function.Surjective (algebraMap R T)) (q : Ideal T) [q.IsPrime] :
    IsLocalizedModule (q.comap (algebraMap R T)).primeCompl
      ((LocalizedModule.mkLinearMap q.primeCompl N).restrictScalars R) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun z ↦ ?_, fun {n₁ n₂} hn ↦ ?_⟩
  · have hrq : algebraMap R T r ∈ q.primeCompl := hr
    have hu := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap q.primeCompl N) ⟨algebraMap R T r, hrq⟩)
    exact (Module.End.isUnit_iff _).mpr ⟨fun _ _ hxy ↦ hu.1 (by simpa [algebraMap_smul] using hxy),
      fun y ↦ let ⟨x, hx⟩ := hu.2 y; ⟨x, by simpa [algebraMap_smul] using hx⟩⟩
  · obtain ⟨⟨n, s⟩, hns⟩ := IsLocalizedModule.surj q.primeCompl
      (LocalizedModule.mkLinearMap q.primeCompl N) z
    obtain ⟨r, hr⟩ := hsurj s.val
    exact ⟨(n, ⟨r, by change algebraMap R T r ∉ q; rw [hr]; exact s.property⟩),
      by simpa [Submonoid.smul_def, ← algebraMap_smul T, hr] using hns⟩
  · obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := q.primeCompl)
      (f := LocalizedModule.mkLinearMap q.primeCompl N) hn
    obtain ⟨r, hr⟩ := hsurj s.val
    exact ⟨⟨r, by change algebraMap R T r ∉ q; rw [hr]; exact s.property⟩,
      by simpa [Submonoid.smul_def, ← algebraMap_smul T, hr] using hs⟩

/-- Along a surjective algebra map `R → T` over Noetherian `R`, `N` is globally Cohen–Macaulay over
`R` iff `N` is globally Cohen–Macaulay over `T`. -/
theorem isGloballyCohenMacaulay_restrictScalars_iff_of_surjective {R : Type u} {T : Type v}
    [CommRing R] [IsNoetherianRing R] [CommRing T] [Algebra R T] {N : Type w} [AddCommGroup N]
    [Module R N] [Module T N] [IsScalarTower R T N] (hsurj : Function.Surjective (algebraMap R T)) :
    IsGloballyCohenMacaulay R N ↔ IsGloballyCohenMacaulay T N := by
  have : IsNoetherianRing T := isNoetherianRing_of_surjective R T (algebraMap R T) hsurj
  have : Module.Finite R T := .of_surjective (Algebra.linearMap R T) hsurj
  have hfin : Module.Finite R N ↔ Module.Finite T N :=
    ⟨fun _ ↦ .of_restrictScalars_finite R T N, fun _ ↦ .trans T N⟩
  have hloc (p : Ideal R) [p.IsPrime] (q : Ideal T) [q.IsPrime]
      (hp : p = q.comap (algebraMap R T)) [Module.Finite T N] :
      IsCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl N) ↔
      IsCohenMacaulay (Localization.AtPrime q) (LocalizedModule q.primeCompl N) := by
    have : Module.Finite R N := .trans T N
    let A := Localization.AtPrime p; let B := Localization.AtPrime q
    have hle : p.primeCompl ≤ q.primeCompl.comap (algebraMap R T) := by subst hp; exact fun _ h ↦ h
    let _ : Algebra A B := (IsLocalization.map B (algebraMap R T) hle).toAlgebra
    have hφ_surj : Function.Surjective (algebraMap A B) := fun z ↦ by
      obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj q.primeCompl z
      obtain ⟨r, rfl⟩ := hsurj t; obtain ⟨u, hu⟩ := hsurj s.val
      have hup : u ∈ p.primeCompl := by
        rw [Ideal.mem_primeCompl_iff, hp, Ideal.mem_comap, hu]; exact s.property
      refine ⟨IsLocalization.mk' A r ⟨u, hup⟩, ?_⟩
      change IsLocalization.map B _ hle _ = z
      rw [IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul]
      simpa [hu, mul_comm] using hts.symm
    let Mq := LocalizedModule q.primeCompl N
    let _ : Module A Mq := Module.compHom Mq (algebraMap A B)
    have : IsScalarTower A B Mq := .of_compHom A B Mq
    have : IsScalarTower R A Mq := .of_algebraMap_smul fun r x ↦ by
      rw [MulAction.compHom_smul_def, RingHom.algebraMap_toAlgebra]
      change IsLocalization.map B (algebraMap R T) hle (algebraMap R A r) • x = r • x
      rw [IsLocalization.map_eq, algebraMap_smul, algebraMap_smul]
    have : IsLocalizedModule p.primeCompl
        ((LocalizedModule.mkLinearMap q.primeCompl N).restrictScalars R) := by
      convert isLocalizedModule_of_surjective_algebraMap hsurj q
    let e : LocalizedModule p.primeCompl N ≃ₗ[A] Mq := (IsLocalizedModule.iso p.primeCompl
      ((LocalizedModule.mkLinearMap q.primeCompl N).restrictScalars R)
      ).extendScalarsOfIsLocalization p.primeCompl A
    have : Small.{max u (max v w)} A := small_max.{max v w} A
    have : Small.{max u (max v w)} B := small_max.{max u w} B
    let eB : Mq ≃ₗ[B] ULift.{u} Mq := ULift.moduleEquiv.symm
    let eA : Mq ≃ₗ[A] ULift.{u} Mq := ULift.moduleEquiv.symm
    have : Module.Finite B (ULift.{u} Mq) := .equiv eB
    exact (e.trans eA).isCohenMacaulay_iff.trans
      ((isCohenMacaulay_iff_isCohenMacaulay_of_surjective
        (M := ULift.{u} Mq) hφ_surj).trans eB.symm.isCohenMacaulay_iff)
  rw [isGloballyCohenMacaulay_iff, isGloballyCohenMacaulay_iff]
  refine ⟨fun ⟨_, hRN, hRP⟩ ↦ ?_, fun ⟨_, hTN, hTQ⟩ ↦ ?_⟩
  · have := hfin.mp hRN
    exact ⟨inferInstance, this, fun q _ ↦ (hloc (q.comap (algebraMap R T)) q rfl).mp (hRP _)⟩
  · have := hfin.mpr hTN
    refine ⟨inferInstance, this, fun p _ ↦ ?_⟩
    by_cases hker : RingHom.ker (algebraMap R T) ≤ p
    · let q := p.map (algebraMap R T)
      have : q.IsPrime := Ideal.map_isPrime_of_surjective hsurj hker
      have hqp : p = q.comap (algebraMap R T) := by
        rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
      exact (hloc p q hqp).mpr (hTQ q)
    · obtain ⟨r, hrk, hrp⟩ := Set.not_subset.mp hker
      have : Subsingleton (LocalizedModule p.primeCompl N) := subsingleton_of_forall_eq 0 fun z ↦ by
        obtain ⟨⟨n, s⟩, hns⟩ := IsLocalizedModule.surj p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl N) z
        have hrn : r • n = 0 := by rw [← algebraMap_smul T, RingHom.mem_ker.mp hrk, zero_smul]
        refine ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
          (LocalizedModule.mkLinearMap p.primeCompl N) ⟨r * s,
            p.primeCompl.mul_mem hrp s.property⟩)).1 ?_
        change (r * (s : R)) • z = (r * (s : R)) • 0
        rw [smul_zero, mul_smul]; rw [Submonoid.smul_def] at hns
        rw [hns, ← LinearMap.map_smul, hrn, map_zero]
      exact isCohenMacaulay_of_subsingleton

/-- Quotienting a globally Cohen–Macaulay module by a sequence locally regular on `V(rs) ∩ Supp M`
preserves global Cohen–Macaulayness. -/
theorem IsGloballyCohenMacaulay.quotient_ofList_smul_of_locally_isRegular
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (h : IsGloballyCohenMacaulay R M) (rs : List R)
    (hrs : ∀ (p : Ideal R) [p.IsPrime], Ideal.ofList rs ≤ p → ⟨p, inferInstance⟩ ∈ support R M →
      IsRegular (LocalizedModule p.primeCompl M)
        (rs.map (algebraMap R (Localization.AtPrime p)))) :
    IsGloballyCohenMacaulay R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) := by
  have := h.isNoetherianRing; have := h.finite
  refine ⟨inferInstance, inferInstance, fun p hp ↦ ?_⟩
  let A := Localization.AtPrime p; let Mp := LocalizedModule p.primeCompl M
  let e : LocalizedModule p.primeCompl (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) ≃ₗ[A]
      Mp ⧸ Ideal.ofList (rs.map (algebraMap R A)) • (⊤ : Submodule A Mp) :=
    (localizedQuotientEquiv p.primeCompl (Ideal.ofList rs • (⊤ : Submodule R M))).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by
        rw [Submodule.localized, Submodule.localized'_smul, Ideal.localized'_eq_map,
          Submodule.localized'_top, Ideal.map_ofList])
  refine e.isCohenMacaulay_iff.mpr ?_
  by_cases hI : Ideal.ofList rs ≤ p
  · by_cases hsupp : (⟨p, hp⟩ : PrimeSpectrum R) ∈ support R M
    · exact (isCohenMacaulay_quotient_ofList_smul_iff _ (hrs p hI hsupp)).mpr
        (h.isCohenMacaulay_localizedModule p)
    · rw [mem_support_iff, not_nontrivial_iff_subsingleton] at hsupp
      exact isCohenMacaulay_of_subsingleton
  · obtain ⟨r, hrrs, hrp⟩ := Set.not_subset.mp fun hsub ↦ hI (Ideal.span_le.mpr hsub)
    have htop : Ideal.ofList (rs.map (algebraMap R A)) = ⊤ := Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span (List.mem_map_of_mem hrrs))
      (IsLocalization.map_units A (⟨r, hrp⟩ : p.primeCompl))
    have : Subsingleton (Mp ⧸ Ideal.ofList (rs.map (algebraMap R A)) • (⊤ : Submodule A Mp)) := by
      rw [htop, Submodule.top_smul]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
    exact isCohenMacaulay_of_subsingleton

/-- Quotienting a globally Cohen–Macaulay module by a weakly `M`-regular sequence preserves global
Cohen–Macaulayness. -/
theorem IsGloballyCohenMacaulay.quotient_ofList_smul_of_isWeaklyRegular
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (h : IsGloballyCohenMacaulay R M) {rs : List R} (hrs : IsWeaklyRegular M rs) :
    IsGloballyCohenMacaulay R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) := by
  have := h.finite
  refine h.quotient_ofList_smul_of_locally_isRegular rs fun p _ hIp hsupp ↦ ?_
  have : Nontrivial (LocalizedModule p.primeCompl M) := mem_support_iff.mp hsupp
  exact hrs.isRegular_of_isLocalizedModule_of_mem (Localization.AtPrime p) p
    (LocalizedModule.mkLinearMap p.primeCompl M) fun r hr ↦ hIp (Ideal.subset_span hr)
end SurjectiveAndRegularQuotients
end Module
end
