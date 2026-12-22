/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Iwasawa.MaximalPseudoNull
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant

import PaperLib.RingTheory.FittingIdeal.Basic
import PaperLib.RingTheory.FittingIdeal.Exact
import PaperLib.RingTheory.FittingIdeal.McCoy
import PaperLib.RingTheory.Iwasawa.FreeResolution
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Fitting Ideals Versus Characteristic Ideals of Torsion Modules

This module develops the comparison between the initial Fitting ideal `TauCeti.fittingIdeal A M 0`
and the Iwasawa characteristic ideal `TauCeti.Iwasawa.charIdeal A M` of a finitely generated module
`M`, establishing height-one stalk equality, universal containment and principal-envelope duality
over factorial Noetherian domains, and the Cornut–Vatsal factorization and principality criteria in
regular local dimension at most two and over Iwasawa algebras `O⟦X⟧`.

## Main declarations

- `TauCeti.Iwasawa.fittingIdeal_zero_eq_bot_iff_not_isTorsion`,
  `TauCeti.Iwasawa.charIdeal_torsion_self`: torsion detection by `Fitt₀` over integral domains.
- `TauCeti.Iwasawa.map_charIdeal_localization_atPrime`,
  `TauCeti.Iwasawa.map_fittingIdeal_zero_localization_atPrime`,
  `TauCeti.Iwasawa.map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime`: stalk equality
  `Fitt₀^A(M) A_𝔭 = char_A(M) A_𝔭 = 𝔭^{div_A(M)(𝔭)} A_𝔭` at height-one primes over Noetherian
  integrally closed domains.
- `TauCeti.Iwasawa.charIdeal_ne_bot`, `TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal`,
  `TauCeti.Iwasawa.isPseudoNull_charIdeal_quotient_fittingIdeal`,
  `TauCeti.Iwasawa.isPseudoNull_quotient_colon_fittingIdeal_charIdeal`,
  `TauCeti.Iwasawa.fittingIdeal_zero_le_span_singleton_iff_charIdeal_le`,
  `TauCeti.Iwasawa.isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution`:
  nonvanishing of `char_A(M)`, universal inclusion `Fitt₀^A(M) ≤ char_A(M)`, pseudo-nullity of the
  defect quotients, smallest principal-envelope characterization, and exact equality for square
  finite free resolutions over Noetherian unique factorization domains.
- `TauCeti.Iwasawa.fittingIdeal_zero_eq_mul_charIdeal_of_exact_of_square_presentation`,
  `fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_of_square_presentation`,
  `TauCeti.Iwasawa.exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal_of_factorization`,
  `TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree_of_factorization`,
  `TauCeti.Iwasawa.isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree_of_factorization`:
  general Cornut–Vatsal factorization and principality builders over factorial Noetherian domains.
- `TauCeti.Iwasawa.fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal`,
  `TauCeti.Iwasawa.exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal`,
  `TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree`,
  `TauCeti.Iwasawa.isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree`,
  `TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_and_isPrincipal_tfae`: unconditional
  Cornut–Vatsal factorization, maximal-ideal power sandwich, and four-way principality equivalence
  over regular local rings of Krull dimension at most two.
- `TauCeti.Iwasawa.fittingIdeal_zero_eq_mul_span_charPoly`,
  `TauCeti.Iwasawa.fittingIdeal_zero_eq_span_charPoly_iff_isPseudoNullFree`,
  `TauCeti.Iwasawa.charIdeal_padicPowerSeries_prod_witness`,
  `TauCeti.Iwasawa.fittingIdeal_zero_maxPseudoNull_padicPowerSeries_prod_witness`,
  `TauCeti.Iwasawa.fittingIdeal_zero_padicPowerSeries_prod_witness`,
  `TauCeti.Iwasawa.fittingIdeal_zero_lt_charIdeal_padicPowerSeries_prod_witness`,
  `TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_padicPowerSeries_quotient_X`: unconditional
  Iwasawa `O⟦X⟧` specializations and concrete `[Nontrivial]` strict-inclusion and equality witnesses
  over `Λ = ℤ_[p]⟦X⟧`.

## References

* David Loeffler, Sarah Livia Zerbes, *On the Bloch-Kato conjecture for GSp(4)*,
  arXiv:2003.05960 (2020) (source licensed under CC BY 4.0).
-/

public section

open IsLocalRing PowerSeries
open scoped DirectSum Polynomial PowerSeries

namespace TauCeti.Iwasawa

/-! ### Torsion detection by initial Fitting ideals -/

section TorsionDetection

variable {A : Type*} [CommRing A] [IsDomain A] {M : Type*} [AddCommGroup M] [Module A M]

/-- Over an integral domain $A$, the initial Fitting ideal $\mathrm{Fitt}_0^A(M)$ of a finitely
generated $A$-module $M$ vanishes if and only if $M$ is not torsion over $A$. -/
theorem fittingIdeal_zero_eq_bot_iff_not_isTorsion [Module.Finite A M] :
    TauCeti.fittingIdeal A M 0 = ⊥ ↔ ¬ Module.IsTorsion A M :=
  (not_iff_comm.mp TauCeti.fittingIdeal_zero_ne_bot_iff_isTorsion).symm

variable (A) in
/-- Over an integral domain $A$, the torsion submodule $T_A(A)$ vanishes, so its characteristic
ideal $\mathrm{char}_A(T_A(A))$ is the unit ideal $\top$. -/
@[simp]
theorem charIdeal_torsion_self :
    charIdeal A (Submodule.torsion A A) = ⊤ := by
  have : Subsingleton (Submodule.torsion A A) :=
    Submodule.subsingleton_iff_eq_bot.mpr
      ((Submodule.isTorsionFree_iff_torsion_eq_bot (R := A) (M := A)).mp inferInstance)
  exact charIdeal_of_subsingleton

end TorsionDetection

/-! ### Stalk equality at height-one primes over Noetherian integrally closed domains -/

section HeightOneStalks

/-- Over an arbitrary commutative ring $A$, extending $\mathrm{char}_A(M)$ to the localization
$A_{\mathfrak{p}}$ at a height-one prime $\mathfrak{p} \in \mathrm{Spec}(A)$ extracts the single
prime-power factor $\mathfrak{p}^{\mathrm{div}_A(M)(\mathfrak{p})} A_{\mathfrak{p}}$. -/
theorem map_charIdeal_localization_atPrime {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    (charIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (𝔭.asIdeal ^ charDivisor A M 𝔭).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  classical
  let R := Localization.AtPrime 𝔭.asIdeal
  rw [charIdeal_def, ← Finsupp.mul_prod_erase' (charDivisor A M) 𝔭 _ fun _ ↦ pow_zero _,
    Ideal.map_mul]
  suffices htop :
      (((charDivisor A M).erase 𝔭).prod fun 𝔮 n ↦ 𝔮.asIdeal ^ n).map (algebraMap A R) = ⊤ by
    rw [htop, Ideal.mul_top]
  have hmap := map_finsuppProd (Ideal.mapHom (algebraMap A R)) ((charDivisor A M).erase 𝔭)
    fun 𝔮 n ↦ 𝔮.asIdeal ^ n
  rw [← Ideal.mapHom_apply, hmap, Finsupp.prod, ← Ideal.one_eq_top]
  refine Finset.prod_eq_one fun 𝔮 h𝔮 ↦ ?_
  rw [Finsupp.support_erase, Finset.mem_erase] at h𝔮
  have h𝔮_ht : 𝔮.asIdeal.height = 1 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h𝔮.2 (charDivisor_apply_of_height_ne_one hne)
  have hnotle : ¬ 𝔮.asIdeal ≤ 𝔭.asIdeal := fun hle ↦ by
    have : 𝔮.asIdeal.FiniteHeight := ⟨.inr (by simp [h𝔮_ht])⟩
    exact h𝔮.1
      (PrimeSpectrum.ext (𝔮.asIdeal.eq_of_le_of_height_le hle (h𝔭.trans h𝔮_ht.symm).le))
  obtain ⟨s, hs𝔮, hs𝔭⟩ := Set.not_subset.mp hnotle
  rw [Ideal.mapHom_apply, Ideal.map_pow]
  suffices hqtop : 𝔮.asIdeal.map (algebraMap A R) = ⊤ by
    rw [hqtop, ← Ideal.one_eq_top, one_pow]
  rw [Ideal.eq_top_iff_one]
  have hu : IsUnit (algebraMap A R s) :=
    IsLocalization.map_units R (⟨s, hs𝔭⟩ : 𝔭.asIdeal.primeCompl)
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp
    (by simpa only [mul_one] using Ideal.mem_map_of_mem (algebraMap A R) hs𝔮)

private lemma fittingIdeal_zero_eq_pow_maximalIdeal_of_dvr {R N : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : Module.IsTorsion R N) :
    ∃ d : ℕ, (d : ℕ∞) = Module.length R N ∧
      TauCeti.fittingIdeal R N 0 = maximalIdeal R ^ d := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  have hI (i : ι) : R ∙ q i ^ k i = maximalIdeal R ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlen : Module.length R N = (∑ i : ι, k i : ℕ) := by
    rw [e.length_eq, (DirectSum.linearEquivFunOnFintype R ι _).length_eq,
      Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  refine ⟨∑ i : ι, k i, hlen.symm, ?_⟩
  rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_directSum_zero,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.fittingIdeal_congr (Submodule.quotEquivOfEq _ _ (hI i)) 0,
    TauCeti.fittingIdeal_quotient_zero]

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- Over a Noetherian integrally closed domain $A$, extending $\mathrm{Fitt}_0^A(M)$ of a finitely
generated torsion module $M$ to $A_{\mathfrak{p}}$ at a height-one prime $\mathfrak{p}$ yields
$\mathfrak{p}^{\mathrm{div}_A(M)(\mathfrak{p})} A_{\mathfrak{p}}$. -/
theorem map_fittingIdeal_zero_localization_atPrime (hM : Module.IsTorsion A M)
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    (TauCeti.fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (𝔭.asIdeal ^ charDivisor A M 𝔭).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  let R := Localization.AtPrime 𝔭.asIdeal
  let Mₚ := LocalizedModule 𝔭.asIdeal.primeCompl M
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 R
  have hbc : IsBaseChange R (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl M) :=
    LocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl M
  let : Module.Finite R Mₚ := Module.Finite.equiv hbc.equiv
  have hfit_loc :
      (TauCeti.fittingIdeal A M 0).map (algebraMap A R) = TauCeti.fittingIdeal R Mₚ 0 :=
    (hbc.fittingIdeal_eq_map 0).symm
  obtain ⟨d, hd_len, hd_fit⟩ :=
    fittingIdeal_zero_eq_pow_maximalIdeal_of_dvr (R := R) (N := Mₚ)
      (hM.localizedModule 𝔭.asIdeal.primeCompl)
  have hd_eq : d = charDivisor A M 𝔭 :=
    Nat.cast_inj (R := ℕ∞) |>.mp (hd_len.trans (coe_charDivisor_apply hM h𝔭).symm)
  rw [hfit_loc, hd_fit, hd_eq, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]

/-- **Stalk equality at height-one primes**: over a Noetherian integrally closed domain $A$,
$\mathrm{Fitt}_0^A(M)$ and $\mathrm{char}_A(M)$ have identical extensions in $A_{\mathfrak{p}}$
at every height-one prime $\mathfrak{p}$ for any finitely generated torsion $A$-module $M$. -/
theorem map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime (hM : Module.IsTorsion A M)
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    (TauCeti.fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (charIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) :=
  (map_fittingIdeal_zero_localization_atPrime hM h𝔭).trans
    (map_charIdeal_localization_atPrime h𝔭).symm

end HeightOneStalks

/-! ### Universal inclusion, pseudo-null defect, and principal envelope over factorial domains -/

section FactorialNoetherian

private lemma ideal_mul_ne_bot_of_domain {A : Type*} [CommRing A] [IsDomain A] {I J : Ideal A}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  intro hbot
  have hxy : x * y ∈ (⊥ : Ideal A) := hbot ▸ Ideal.mul_mem_mul hxI hyJ
  exact mul_ne_zero hx0 hy0 (Ideal.mem_bot.mp hxy)

private lemma ideal_pow_ne_bot_of_domain {A : Type*} [CommRing A] [IsDomain A] {I : Ideal A}
    (hI : I ≠ ⊥) : ∀ n : ℕ, I ^ n ≠ ⊥
  | 0 => by rw [pow_zero, Ideal.one_eq_top]; exact top_ne_bot
  | n + 1 => by rw [pow_succ]; exact ideal_mul_ne_bot_of_domain (ideal_pow_ne_bot_of_domain hI n) hI

/-- Over an integral domain $A$, the characteristic ideal $\mathrm{char}_A(M)$ of any $A$-module
$M$ is nonzero. -/
theorem charIdeal_ne_bot {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M] :
    charIdeal A M ≠ ⊥ := by
  classical
  rw [charIdeal_def, Finsupp.prod]
  have hfactors : ∀ 𝔭 ∈ (charDivisor A M).support, 𝔭.asIdeal ^ charDivisor A M 𝔭 ≠ ⊥ := by
    intro 𝔭 h𝔭
    have hht : 𝔭.asIdeal.height = 1 := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp h𝔭 (charDivisor_apply_of_height_ne_one hne)
    exact ideal_pow_ne_bot_of_domain (𝔭.asIdeal.ne_bot_of_height_eq_one hht) _
  revert hfactors
  refine Finset.induction_on (charDivisor A M).support ?_ ?_
  · intro _
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact top_ne_bot
  · intro 𝔭 s h𝔭 ih hs
    rw [Finset.prod_insert h𝔭]
    exact ideal_mul_ne_bot_of_domain (hs 𝔭 (Finset.mem_insert_self 𝔭 s))
      (ih fun 𝔮 h𝔮 ↦ hs 𝔮 (Finset.mem_insert_of_mem h𝔮))

private lemma prime_pow_dvd_of_dvd_mul_left {A : Type*} [CommRing A] [IsDomain A] {p s x : A}
    (hp : Prime p) (hs : ¬ p ∣ s) : ∀ k : ℕ, p ^ k ∣ s * x → p ^ k ∣ x
  | 0, _ => by rw [pow_zero]; exact one_dvd x
  | k + 1, h => by
    obtain ⟨c, hc⟩ := h
    have hp_sx : p ∣ s * x := ⟨p ^ k * c, by rw [pow_succ'] at hc; linear_combination hc⟩
    obtain ⟨y, rfl⟩ := (hp.dvd_or_dvd hp_sx).resolve_left hs
    have hcancel : s * y = p ^ k * c :=
      mul_left_cancel₀ hp.ne_zero (by rw [pow_succ'] at hc; linear_combination hc)
    obtain ⟨z, rfl⟩ := prime_pow_dvd_of_dvd_mul_left hp hs k ⟨c, hcancel⟩
    exact ⟨z, by rw [pow_succ']; ring⟩

private lemma le_span_singleton_of_forall_prime_height_one_map_le {A : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] {I : Ideal A} {g : A}
    (hg : g ≠ 0)
    (hloc : ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height = 1 →
      I.map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) ≤
        (Ideal.span {g}).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))) :
    I ≤ Ideal.span {g} := by
  intro x hx
  rw [Ideal.mem_span_singleton]
  induction g using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hg
  | h1 hu => exact hu.dvd
  | @hpr p k hp =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero]
      exact one_dvd x
    · have hp₀ : p ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hp.ne_zero
      let 𝔭 : PrimeSpectrum A := ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩
      have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
      have h𝔭_ht : 𝔭.asIdeal.height = 1 :=
        Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hp₀ hp.not_isUnit
      have hxloc := hloc 𝔭 h𝔭_ht (Ideal.mem_map_of_mem _ hx)
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.asIdeal.primeCompl] at hxloc
      obtain ⟨s, hs, hsx⟩ := hxloc
      rw [Ideal.mem_span_singleton] at hsx
      have hs_ndvd : ¬ p ∣ s := by simpa [𝔭, Ideal.mem_span_singleton] using hs
      exact prime_pow_dvd_of_dvd_mul_left hp hs_ndvd k hsx
  | @hcp u v huv ihu ihv =>
    have hu0 : u ≠ 0 := left_ne_zero_of_mul hg
    have hv0 : v ≠ 0 := right_ne_zero_of_mul hg
    have hu_dvd : u ∣ x := ihu hu0 fun 𝔭 h𝔭 ↦ (hloc 𝔭 h𝔭).trans <|
      Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right u v))
    have hv_dvd : v ∣ x := ihv hv0 fun 𝔭 h𝔭 ↦ (hloc 𝔭 h𝔭).trans <|
      Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left v u))
    exact huv.mul_dvd hu_dvd hv_dvd

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- **Universal inclusion over factorial Noetherian domains**: for every finitely generated torsion
module $M$ over a Noetherian unique factorization domain $A$,
$\mathrm{Fitt}_0^A(M) \le \mathrm{char}_A(M)$. -/
theorem fittingIdeal_zero_le_charIdeal (hM : Module.IsTorsion A M) :
    TauCeti.fittingIdeal A M 0 ≤ charIdeal A M := by
  obtain ⟨f, hf⟩ := (charIdeal_isPrincipal (A := A) (M := M)).principal
  rw [Ideal.submodule_span_eq] at hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact charIdeal_ne_bot (A := A) (M := M) (by simpa using hf)
  rw [hf]
  refine le_span_singleton_of_forall_prime_height_one_map_le hf0 fun 𝔭 h𝔭 ↦ ?_
  rw [← hf, map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime hM h𝔭]

/-- Over a Noetherian unique factorization domain $A$, for every finitely generated torsion
$A$-module $M$, the defect quotient $\mathrm{char}_A(M) / \mathrm{Fitt}_0^A(M)$ is pseudo-null
over $A$. -/
theorem isPseudoNull_charIdeal_quotient_fittingIdeal (hM : Module.IsTorsion A M) :
    IsPseudoNull A
      (↥(charIdeal A M) ⧸
        Submodule.comap (charIdeal A M).subtype (TauCeti.fittingIdeal A M 0)) := by
  refine ⟨inferInstance, fun 𝔮 h𝔮 ↦ ?_⟩
  refine LocalizedModule.subsingleton_iff.mpr ?_
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  rcases eq_or_ne 𝔮.asIdeal.height 0 with h0 | hne0
  · have hmin : 𝔮.asIdeal ∈ minimalPrimes A := Ideal.height_eq_zero_iff.mp h0
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hmin
    obtain ⟨s, hsF, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fittingIdeal_zero_ne_bot_iff_isTorsion.mpr hM)
    have hs_compl : s ∈ 𝔮.asIdeal.primeCompl := by
      simpa [hmin] using hs0
    refine ⟨s, hs_compl, ?_⟩
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul, smul_eq_mul]
    exact (TauCeti.fittingIdeal A M 0).mul_mem_right x hsF
  · have h1 : 𝔮.asIdeal.height = 1 :=
      le_antisymm h𝔮 (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))
    have hx_loc :
        algebraMap A (Localization.AtPrime 𝔮.asIdeal) x ∈
          (TauCeti.fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔮.asIdeal)) := by
      rw [map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime hM h1]
      exact Ideal.mem_map_of_mem _ hx
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔮.asIdeal.primeCompl] at hx_loc
    obtain ⟨s, hs, hsx⟩ := hx_loc
    refine ⟨s, hs, ?_⟩
    rwa [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul, smul_eq_mul]

/-- Over a Noetherian unique factorization domain $A$, for every finitely generated torsion
$A$-module $M$, the quotient $A / (\mathrm{Fitt}_0^A(M) :_A \mathrm{char}_A(M))$ is pseudo-null
over $A$. -/
theorem isPseudoNull_quotient_colon_fittingIdeal_charIdeal (hM : Module.IsTorsion A M) :
    IsPseudoNull A (A ⧸ (TauCeti.fittingIdeal A M 0).colon (charIdeal A M : Set A)) := by
  obtain ⟨f, hf⟩ := (charIdeal_isPrincipal (A := A) (M := M)).principal
  rw [Ideal.submodule_span_eq] at hf
  let K : Submodule A ↥(charIdeal A M) :=
    Submodule.comap (charIdeal A M).subtype (TauCeti.fittingIdeal A M 0)
  let Q := ↥(charIdeal A M) ⧸ K
  let g : A →ₗ[A] Q :=
    K.mkQ ∘ₗ LinearMap.codRestrict (charIdeal A M) (LinearMap.mulRight A f)
      (fun a ↦ hf ▸ Ideal.mem_span_singleton.mpr ⟨a, mul_comm a f⟩)
  have hle : (TauCeti.fittingIdeal A M 0).colon (charIdeal A M : Set A) ≤ LinearMap.ker g := by
    intro a ha
    rw [LinearMap.mem_ker]
    change K.mkQ ⟨a * f, _⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact Submodule.mem_colon.mp ha f (hf ▸ Ideal.mem_span_singleton_self f)
  let φ : A ⧸ (TauCeti.fittingIdeal A M 0).colon (charIdeal A M : Set A) →ₗ[A] Q :=
    Submodule.liftQ _ g hle
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker] at hz
    have haf : a * f ∈ TauCeti.fittingIdeal A M 0 := by
      change K.mkQ ⟨a * f, _⟩ = 0 at hz
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hz
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_colon]
    intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hf ▸ hy)
    have hmul : a • (f * c) = c * (a * f) := by
      rw [smul_eq_mul]
      ring
    rw [hmul]
    exact (TauCeti.fittingIdeal A M 0).mul_mem_left c haf
  exact (isPseudoNull_charIdeal_quotient_fittingIdeal hM).of_injective φ hφ_inj

/-- **Smallest principal-envelope characterization of $\mathrm{char}_A(M)$**: over a Noetherian
unique factorization domain $A$, for every finitely generated torsion $A$-module $M$ and every
$g \in A$, $\mathrm{Fitt}_0^A(M) \le (g)$ if and only if $\mathrm{char}_A(M) \le (g)$. -/
theorem fittingIdeal_zero_le_span_singleton_iff_charIdeal_le (hM : Module.IsTorsion A M) (g : A) :
    TauCeti.fittingIdeal A M 0 ≤ Ideal.span {g} ↔ charIdeal A M ≤ Ideal.span {g} := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ (fittingIdeal_zero_le_charIdeal hM).trans hle⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero, le_bot_iff] at hle
    exact (fittingIdeal_zero_ne_bot_iff_isTorsion.mpr hM) hle
  refine le_span_singleton_of_forall_prime_height_one_map_le hg0 fun 𝔭 h𝔭 ↦ ?_
  rw [← map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime hM h𝔭]
  exact Ideal.map_mono hle

/-- **Square finite free presentations over factorial Noetherian domains**: if
$0 \to A^t \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$ is exact, then $M$ is torsion over
$A$ and $\mathrm{Fitt}_0^A(M) = \mathrm{char}_A(M) = (\det \Phi)$. -/
theorem isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution {t : ℕ}
    {Φ : (Fin t → A) →ₗ[A] (Fin t → A)} {π : (Fin t → A) →ₗ[A] M}
    (hΦ : Function.Injective Φ) (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    Module.IsTorsion A M ∧
      TauCeti.fittingIdeal A M 0 = charIdeal A M ∧
      charIdeal A M = Ideal.span {LinearMap.det Φ} := by
  have hfit : TauCeti.fittingIdeal A M 0 = Ideal.span {LinearMap.det Φ} :=
    Φ.fittingIdeal_zero_eq_span_det_of_ker_eq_range hπ (LinearMap.exact_iff.mp hΦπ)
  have hdet_nzd : LinearMap.det Φ ∈ nonZeroDivisors A :=
    Φ.injective_iff_det_mem_nonZeroDivisors.mp hΦ
  have hfit_ne : TauCeti.fittingIdeal A M 0 ≠ ⊥ := by
    rw [hfit, ne_eq, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.ne_zero hdet_nzd
  have hM : Module.IsTorsion A M := fittingIdeal_zero_ne_bot_iff_isTorsion.mp hfit_ne
  have hchar_le : charIdeal A M ≤ Ideal.span {LinearMap.det Φ} :=
    (fittingIdeal_zero_le_span_singleton_iff_charIdeal_le hM (LinearMap.det Φ)).mp hfit.le
  have hfit_eq_char : TauCeti.fittingIdeal A M 0 = charIdeal A M :=
    le_antisymm (fittingIdeal_zero_le_charIdeal hM) (hchar_le.trans hfit.symm.le)
  exact ⟨hM, hfit_eq_char, hfit_eq_char.symm.trans hfit⟩

end FactorialNoetherian

/-! ### Cornut–Vatsal factorization and principality criteria -/

section CornutVatsalBuilders

/-- **Maximal-ideal power lower bound in dimension two**: over a two-dimensional Noetherian local
ring $(A, \mathfrak{m})$, whenever
$\mathrm{Fitt}_0^A(M) = \mathrm{Fitt}_0^A(M_{\mathrm{pn}}) \cdot \mathrm{char}_A(M)$, there
exists $k \in \mathbb{N}$ such that
$\mathfrak{m}^k \cdot \mathrm{char}_A(M) \le \mathrm{Fitt}_0^A(M)$. -/
theorem exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal_of_factorization
    {A M : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hdim : ringKrullDim A = 2)
    (hfac : TauCeti.fittingIdeal A M 0 =
      TauCeti.fittingIdeal A (maxPseudoNull A M) 0 * charIdeal A M) :
    ∃ k : ℕ, maximalIdeal A ^ k * charIdeal A M ≤ TauCeti.fittingIdeal A M 0 := by
  have hpn : IsPseudoNull A (maxPseudoNull A M) := isPseudoNull_maxPseudoNull
  have hrad : maximalIdeal A ≤ (Module.annihilator A (maxPseudoNull A M)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J ⟨hJ, hJp⟩ ↦ ?_
    have : J.IsPrime := hJp
    have hgt : 1 < J.height :=
      (isPseudoNull_iff_annihilator.mp hpn) ⟨J, hJp⟩ hJ
    have hdim' : ringKrullDim A = (1 : ℕ) + 1 := by
      simpa only [Nat.cast_one, one_add_one_eq_two] using hdim
    rw [(Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim').mp hgt]
  obtain ⟨r, hr⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  obtain ⟨d, φ, hφ⟩ := Module.Finite.exists_fin' A (maxPseudoNull A M)
  have hann_fit :
      Module.annihilator A (maxPseudoNull A M) ^ d ≤
        TauCeti.fittingIdeal A (maxPseudoNull A M) 0 := by
    simpa only [Module.finrank_fin_fun, Nat.sub_zero] using
      TauCeti.annihilator_pow_le_fittingIdeal_of_surjective hφ 0
  refine ⟨r * d, ?_⟩
  rw [hfac, pow_mul]
  exact Ideal.mul_mono_left ((Ideal.pow_right_mono hr d).trans hann_fit)

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- **Short-exact Fitting–characteristic factorization**: over a Noetherian unique factorization
domain $A$, for any short exact sequence $0 \to P \xrightarrow{\iota} M \xrightarrow{q} Q \to 0$
where $P$ is pseudo-null and $Q$ admits an injective square finite free presentation,
$\mathrm{Fitt}_0^A(M) = \mathrm{Fitt}_0^A(P) \cdot \mathrm{char}_A(M)$. -/
theorem fittingIdeal_zero_eq_mul_charIdeal_of_exact_of_square_presentation
    {P Q : Type*} [AddCommGroup P] [Module A P] [Module.Finite A P]
    [AddCommGroup Q] [Module A Q] [Module.Finite A Q]
    {ι : P →ₗ[A] M} {q : M →ₗ[A] Q}
    (hι : Function.Injective ι) (hιq : Function.Exact ι q) (hq : Function.Surjective q)
    (hP : IsPseudoNull A P)
    (hsq : ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] Q),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π) :
    TauCeti.fittingIdeal A M 0 = TauCeti.fittingIdeal A P 0 * charIdeal A M := by
  obtain ⟨t, Φ, π, hΦ, hΦπ, hπ⟩ := hsq
  obtain ⟨hQ_tors, hQ_fit, -⟩ :=
    isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution hΦ hΦπ hπ
  have hM_tors : Module.IsTorsion A M := fun m ↦ by
    obtain ⟨a, ha⟩ := @hQ_tors (q m)
    have hker : a • m ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, Submonoid.smul_def, map_smul, ← Submonoid.smul_def, ha]
    obtain ⟨p, hp⟩ := (hιq (a • m)).mp hker
    obtain ⟨b, hb⟩ := hP.isTorsion (x := p)
    refine ⟨b * a, ?_⟩
    rw [mul_smul, ← hp, Submonoid.smul_def b, ← map_smul, ← Submonoid.smul_def, hb, map_zero]
  have hchar : charIdeal A Q = charIdeal A M := by
    rw [charIdeal_eq_mul_of_exact hM_tors hιq hι hq, hP.charIdeal_eq_top, Ideal.top_mul]
  rw [TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range hι hιq hq Φ hπ
      (LinearMap.exact_iff.mp hΦπ),
    hQ_fit, hchar]

/-- **Cornut–Vatsal Fitting–characteristic factorization (square-presented quotient form)**: over a
Noetherian unique factorization domain $A$, if the canonical pseudo-null-free quotient
$M / M_{\mathrm{pn}}$ admits an injective square finite free presentation
$0 \to A^t \xrightarrow{\Phi} A^t \xrightarrow{\pi} M / M_{\mathrm{pn}} \to 0$, then
$\mathrm{Fitt}_0^A(M) = \mathrm{Fitt}_0^A(M_{\mathrm{pn}}) \cdot \mathrm{char}_A(M)$. -/
theorem fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_of_square_presentation
    (hsq : ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A))
      (π : (Fin t → A) →ₗ[A] M ⧸ maxPseudoNull A M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π) :
    TauCeti.fittingIdeal A M 0 =
      TauCeti.fittingIdeal A (maxPseudoNull A M) 0 * charIdeal A M :=
  fittingIdeal_zero_eq_mul_charIdeal_of_exact_of_square_presentation
    (maxPseudoNull A M).subtype_injective
    (LinearMap.exact_subtype_mkQ (maxPseudoNull A M))
    (Submodule.mkQ_surjective (maxPseudoNull A M))
    isPseudoNull_maxPseudoNull hsq

/-- Over a Noetherian unique factorization domain $A$, for a finitely generated $A$-module $M$
satisfying the factorization
$\mathrm{Fitt}_0^A(M) = \mathrm{Fitt}_0^A(M_{\mathrm{pn}}) \cdot \mathrm{char}_A(M)$, one has
$\mathrm{Fitt}_0^A(M) = \mathrm{char}_A(M)$ if and only if $M$ is pseudo-null-free over $A$. -/
theorem fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree_of_factorization
    (hfac : TauCeti.fittingIdeal A M 0 =
      TauCeti.fittingIdeal A (maxPseudoNull A M) 0 * charIdeal A M) :
    TauCeti.fittingIdeal A M 0 = charIdeal A M ↔ IsPseudoNullFree A M := by
  refine ⟨fun heq ↦ ?_, fun hfree ↦ ?_⟩
  · obtain ⟨f, hf⟩ := (charIdeal_isPrincipal (A := A) (M := M)).principal
    rw [Ideal.submodule_span_eq] at hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact charIdeal_ne_bot (A := A) (M := M) (by simpa using hf)
    let I := TauCeti.fittingIdeal A (maxPseudoNull A M) 0
    have hle : I * Ideal.span {f} ≤ Submodule.map (LinearMap.mulRight A f) I := by
      refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨a * c, I.mul_mem_right c ha, ?_⟩
      change (a * c) * f = a * (f * c)
      ring
    have hmem : f ∈ Submodule.map (LinearMap.mulRight A f) I := by
      refine hle ?_
      change f ∈ TauCeti.fittingIdeal A (maxPseudoNull A M) 0 * Ideal.span {f}
      rw [← hf, ← hfac, heq, hf]
      exact Ideal.mem_span_singleton_self f
    obtain ⟨a, ha, haf⟩ := Submodule.mem_map.mp hmem
    change a * f = f at haf
    have ha1 : a = 1 := mul_right_cancel₀ hf0 (haf.trans (one_mul f).symm)
    have htop : TauCeti.fittingIdeal A (maxPseudoNull A M) 0 = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (ha1 ▸ ha)
    have hsub : Subsingleton (maxPseudoNull A M) :=
      TauCeti.fittingIdeal_zero_eq_top_iff.mp htop
    exact maxPseudoNull_eq_bot_iff.mp (Submodule.subsingleton_iff_eq_bot.mp hsub)
  · have hsub : Subsingleton (maxPseudoNull A M) :=
      Submodule.subsingleton_iff_eq_bot.mpr (maxPseudoNull_eq_bot (A := A) (M := M))
    have htop : TauCeti.fittingIdeal A (maxPseudoNull A M) 0 = ⊤ :=
      TauCeti.fittingIdeal_zero_eq_top_iff.mpr hsub
    rw [hfac, htop, Ideal.top_mul]

/-- **Principality criterion for $\mathrm{Fitt}_0^A(M)$ (factorization form)**: over a Noetherian
unique factorization domain $A$, for a finitely generated torsion $A$-module $M$ satisfying
$\mathrm{Fitt}_0^A(M) = \mathrm{Fitt}_0^A(M_{\mathrm{pn}}) \cdot \mathrm{char}_A(M)$, the
initial Fitting ideal $\mathrm{Fitt}_0^A(M)$ is principal if and only if
$\mathrm{Fitt}_0^A(M) = \mathrm{char}_A(M)$, and if and only if $M$ is pseudo-null-free over
$A$. -/
theorem isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree_of_factorization
    (hM : Module.IsTorsion A M)
    (hfac : TauCeti.fittingIdeal A M 0 =
      TauCeti.fittingIdeal A (maxPseudoNull A M) 0 * charIdeal A M) :
    ((TauCeti.fittingIdeal A M 0).IsPrincipal ↔ TauCeti.fittingIdeal A M 0 = charIdeal A M) ∧
      ((TauCeti.fittingIdeal A M 0).IsPrincipal ↔ IsPseudoNullFree A M) := by
  have hprin_iff_eq :
      (TauCeti.fittingIdeal A M 0).IsPrincipal ↔ TauCeti.fittingIdeal A M 0 = charIdeal A M := by
    refine ⟨fun hprin ↦ ?_, fun heq ↦ heq ▸ charIdeal_isPrincipal⟩
    obtain ⟨g, hg⟩ := hprin.principal
    rw [Ideal.submodule_span_eq] at hg
    have hchar_le : charIdeal A M ≤ Ideal.span {g} :=
      (fittingIdeal_zero_le_span_singleton_iff_charIdeal_le hM g).mp hg.le
    exact le_antisymm (fittingIdeal_zero_le_charIdeal hM) (hchar_le.trans hg.symm.le)
  exact ⟨hprin_iff_eq,
    hprin_iff_eq.trans (fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree_of_factorization hfac)⟩

end CornutVatsalBuilders

section RegularLocalDimTwo

variable {A : Type*} [CommRing A] [IsRegularLocalRing A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- **Cornut–Vatsal Fitting–characteristic factorization in regular local dimension at most two**:
over a regular local ring $A$ with $\dim(A) \le 2$, for every finitely generated torsion
$A$-module $M$,
$\mathrm{Fitt}_0^A(M) = \mathrm{Fitt}_0^A(M_{\mathrm{pn}}) \cdot \mathrm{char}_A(M)$. -/
theorem fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) :
    TauCeti.fittingIdeal A M 0 =
      TauCeti.fittingIdeal A (maxPseudoNull A M) 0 * charIdeal A M := by
  have hQ_tors : Module.IsTorsion A (M ⧸ maxPseudoNull A M) :=
    hM.of_surjective (Submodule.mkQ_surjective (maxPseudoNull A M))
  exact fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_of_square_presentation
    (exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree hdim hQ_tors)

/-- **Maximal-ideal power sandwich in regular local dimension two**: over a regular local ring
$(A, \mathfrak{m})$ with $\dim(A) = 2$, for every finitely generated torsion $A$-module $M$,
there exists $k \in \mathbb{N}$ such that
$\mathfrak{m}^k \cdot \mathrm{char}_A(M) \le \mathrm{Fitt}_0^A(M) \le \mathrm{char}_A(M)$. -/
theorem exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal
    (hdim : ringKrullDim A = 2) (hM : Module.IsTorsion A M) :
    ∃ k : ℕ, maximalIdeal A ^ k * charIdeal A M ≤ TauCeti.fittingIdeal A M 0 ∧
      TauCeti.fittingIdeal A M 0 ≤ charIdeal A M := by
  obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal_of_factorization hdim
    (fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal hdim.le hM)
  exact ⟨k, hk, fittingIdeal_zero_le_charIdeal hM⟩

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, a finitely generated torsion $A$-module
$M$ satisfies $\mathrm{Fitt}_0^A(M) = \mathrm{char}_A(M)$ if and only if $M$ is pseudo-null-free
over $A$. -/
theorem fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) :
    TauCeti.fittingIdeal A M 0 = charIdeal A M ↔ IsPseudoNullFree A M :=
  fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree_of_factorization
    (fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal hdim hM)

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, the initial Fitting ideal
$\mathrm{Fitt}_0^A(M)$ of a finitely generated torsion $A$-module $M$ is principal if and only if
$M$ is pseudo-null-free over $A$. -/
theorem isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) :
    (TauCeti.fittingIdeal A M 0).IsPrincipal ↔ IsPseudoNullFree A M :=
  (isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree_of_factorization hM
    (fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal hdim hM)).2

/-- **Four-way equality and principality criterion in regular local dimension at most two**: over a
regular local ring $A$ with $\dim(A) \le 2$, for every finitely generated torsion $A$-module $M$,
pseudo-null-freeness of $M$, existence of an injective square finite free presentation
$0 \to A^t \to A^t \to M \to 0$, equality $\mathrm{Fitt}_0^A(M) = \mathrm{char}_A(M)$, and
principality of $\mathrm{Fitt}_0^A(M)$ are pairwise equivalent. -/
theorem fittingIdeal_zero_eq_charIdeal_and_isPrincipal_tfae
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) :
    List.TFAE
      [IsPseudoNullFree A M,
       ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
         Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π,
       TauCeti.fittingIdeal A M 0 = charIdeal A M,
       (TauCeti.fittingIdeal A M 0).IsPrincipal] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun _ ↦ exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree hdim hM,
     fun hsq ↦ ((isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution hdim).mpr hsq).2⟩
  tfae_have 3 ↔ 1 := fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM
  tfae_have 4 ↔ 1 := isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree hdim hM
  tfae_finish

end RegularLocalDimTwo

/-! ### Iwasawa specialization over $O\llbracket X \rrbracket$ and strict-inclusion witness -/

section IwasawaPowerSeries

/-- **Iwasawa Cornut–Vatsal factorization over $O\llbracket X \rrbracket$**: for a complete
discrete valuation ring $O$ with uniformizer $\varpi$ and every finitely generated torsion
$O\llbracket X \rrbracket$-module $M$,
$\mathrm{Fitt}_0^{\Lambda}(M) = \mathrm{Fitt}_0^{\Lambda}(M_{\mathrm{pn}}) \cdot
(\varpi^{\mu_O(M)} F_M(X))$. -/
theorem fittingIdeal_zero_eq_mul_span_charPoly
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 =
      TauCeti.fittingIdeal O⟦X⟧ (maxPseudoNull O⟦X⟧ M) 0 *
        Ideal.span {C (ϖ ^ muInvariant O M) * (charPoly O M : O⟦X⟧)} := by
  rw [fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM,
    charIdeal_eq_span_C_pow_mul_charPoly hϖ hM]

/-- **Iwasawa equality criterion over $O\llbracket X \rrbracket$**: for a complete discrete
valuation ring $O$ with uniformizer $\varpi$ and every finitely generated torsion
$O\llbracket X \rrbracket$-module $M$,
$\mathrm{Fitt}_0^{\Lambda}(M) = (\varpi^{\mu_O(M)} F_M(X))$ if and only if $M$ is
pseudo-null-free over $O\llbracket X \rrbracket$. -/
theorem fittingIdeal_zero_eq_span_charPoly_iff_isPseudoNullFree
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 =
        Ideal.span {C (ϖ ^ muInvariant O M) * (charPoly O M : O⟦X⟧)} ↔
      IsPseudoNullFree O⟦X⟧ M := by
  rw [← charIdeal_eq_span_C_pow_mul_charPoly hϖ hM]
  exact fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the mixed torsion module
$M = \Lambda / (X) \times \Lambda / (p, X)$ has characteristic ideal $\mathrm{char}_{\Lambda}(M) =
(X)$. -/
theorem charIdeal_padicPowerSeries_prod_witness (p : ℕ) [Fact p.Prime] :
    charIdeal ℤ_[p]⟦X⟧
      ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})) =
      Ideal.span {(X : ℤ_[p]⟦X⟧)} := by
  have hX_tors : Module.IsTorsion ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero X_ne_zero)
  have hpn : IsPseudoNull ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}) :=
    (isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
        (h𝔮 (Ideal.subset_span (by simp)))
  rw [charIdeal_eq_mul_of_exact (hX_tors.prod hpn.isTorsion) .inl_snd
      LinearMap.inl_injective LinearMap.snd_surjective,
    charIdeal_quotient_span_singleton X_ne_zero, hpn.charIdeal_eq_top, Ideal.mul_top]

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the maximal pseudo-null submodule of
$M = \Lambda / (X) \times \Lambda / (p, X)$ has initial Fitting ideal $(p, X)$. -/
theorem fittingIdeal_zero_maxPseudoNull_padicPowerSeries_prod_witness (p : ℕ) [Fact p.Prime] :
    TauCeti.fittingIdeal ℤ_[p]⟦X⟧
      (maxPseudoNull ℤ_[p]⟦X⟧
        ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}))) 0 =
      Ideal.span {C (p : ℤ_[p]), X} := by
  let Q₁ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}
  let Q₂ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}
  have : IsPseudoNullFree ℤ_[p]⟦X⟧ Q₁ := isPseudoNullFree_padicPowerSeries_quotient_X p
  have hpn : IsPseudoNull ℤ_[p]⟦X⟧ Q₂ :=
    (isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
        (h𝔮 (Ideal.subset_span (by simp)))
  have hbot : maxPseudoNull ℤ_[p]⟦X⟧ Q₁ = ⊥ := maxPseudoNull_eq_bot
  have htop : maxPseudoNull ℤ_[p]⟦X⟧ Q₂ = ⊤ := isPseudoNull_iff_maxPseudoNull_eq_top.mp hpn
  have heq : maxPseudoNull ℤ_[p]⟦X⟧ (Q₁ × Q₂) =
      (⊥ : Submodule ℤ_[p]⟦X⟧ Q₁).prod (⊤ : Submodule ℤ_[p]⟦X⟧ Q₂) := by
    rw [maxPseudoNull_prod, hbot, htop]
  let e : ↥(maxPseudoNull ℤ_[p]⟦X⟧ (Q₁ × Q₂)) ≃ₗ[ℤ_[p]⟦X⟧] Q₂ :=
    { toFun := fun z ↦ z.val.2
      invFun := fun y ↦ ⟨(0, y), heq.symm ▸ ⟨Submodule.zero_mem _, Submodule.mem_top⟩⟩
      left_inv := fun ⟨⟨x, y⟩, hz⟩ ↦ by
        have hx0 : x = 0 := (Submodule.mem_bot ℤ_[p]⟦X⟧).mp (heq ▸ hz).1
        exact Subtype.ext (Prod.ext hx0.symm rfl)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_quotient_zero]

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the mixed torsion module
$M = \Lambda / (X) \times \Lambda / (p, X)$ has initial Fitting ideal
$\mathrm{Fitt}_0^{\Lambda}(M) = (p X, X^2)$. -/
theorem fittingIdeal_zero_padicPowerSeries_prod_witness (p : ℕ) [Fact p.Prime] :
    TauCeti.fittingIdeal ℤ_[p]⟦X⟧
      ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})) 0 =
      Ideal.span {C (p : ℤ_[p]) * X, X ^ 2} := by
  rw [TauCeti.fittingIdeal_prod_zero, TauCeti.fittingIdeal_quotient_zero,
    TauCeti.fittingIdeal_quotient_zero, Ideal.span_mul_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain rfl : a = X := Set.mem_singleton_iff.mp ha
    rcases hb with rfl | hb
    · change (X : ℤ_[p]⟦X⟧) * C (p : ℤ_[p]) ∈ _
      rw [mul_comm]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · obtain rfl : b = X := Set.mem_singleton_iff.mp hb
      change (X : ℤ_[p]⟦X⟧) * X ∈ _
      rw [← sq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rintro f (rfl | hf)
    · rw [SetLike.mem_coe, mul_comm]
      exact Ideal.subset_span (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_insert _ _))
    · obtain rfl : f = X ^ 2 := Set.mem_singleton_iff.mp hf
      rw [SetLike.mem_coe, sq]
      exact Ideal.subset_span
        (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- **Strict-inclusion witness over $\mathbb{Z}_p\llbracket X \rrbracket$**: on the nontrivial
module $M = \Lambda / (X) \times \Lambda / (p, X)$,
$\mathrm{Fitt}_0^{\Lambda}(M) = (p X, X^2) < (X) = \mathrm{char}_{\Lambda}(M)$. -/
theorem fittingIdeal_zero_lt_charIdeal_padicPowerSeries_prod_witness (p : ℕ) [Fact p.Prime] :
    TauCeti.fittingIdeal ℤ_[p]⟦X⟧
        ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})) 0 <
      charIdeal ℤ_[p]⟦X⟧
        ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})) := by
  rw [fittingIdeal_zero_padicPowerSeries_prod_witness, charIdeal_padicPowerSeries_prod_witness]
  refine lt_of_le_of_ne (Ideal.span_le.mpr ?_) fun heq ↦ ?_
  · rintro f (rfl | hf)
    · exact Ideal.mem_span_singleton.mpr ⟨C (p : ℤ_[p]), mul_comm _ _⟩
    · obtain rfl : f = X ^ 2 := Set.mem_singleton_iff.mp hf
      exact Ideal.mem_span_singleton.mpr ⟨X, sq X⟩
  · have hX_mem : (X : ℤ_[p]⟦X⟧) ∈ Ideal.span {C (p : ℤ_[p]) * X, X ^ 2} :=
      heq.symm ▸ Ideal.mem_span_singleton_self X
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hX_mem
    have hcoeff := congrArg (coeff 1) huv
    have hc1 : coeff (R := ℤ_[p]) 1 (u * (C (p : ℤ_[p]) * X)) = (p : ℤ_[p]) * constantCoeff u := by
      have hmul : u * (C (p : ℤ_[p]) * X) = (C (p : ℤ_[p]) * u) * X := by ring
      rw [hmul, coeff_succ_mul_X, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_C]
    have hc2 : coeff (R := ℤ_[p]) 1 (v * X ^ 2) = 0 := by
      have hmul : v * X ^ 2 = (v * X) * X := by ring
      rw [hmul, coeff_succ_mul_X, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, mul_zero]
    rw [map_add, hc1, hc2, add_zero, coeff_one_X] at hcoeff
    exact PadicInt.irreducible_p.not_isUnit (IsUnit.of_mul_eq_one (constantCoeff u) hcoeff)

/-- **Positive equality and principality witness over $\mathbb{Z}_p\llbracket X \rrbracket$**:
on the nontrivial torsion pseudo-null-free module $\Lambda / (X)$,
$\mathrm{Fitt}_0^{\Lambda}(\Lambda / (X)) = \mathrm{char}_{\Lambda}(\Lambda / (X)) = (X)$,
which is principal. -/
theorem fittingIdeal_zero_eq_charIdeal_padicPowerSeries_quotient_X (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ∧
      TauCeti.fittingIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) 0 =
        charIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ∧
      charIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) =
        Ideal.span {(X : ℤ_[p]⟦X⟧)} ∧
      (TauCeti.fittingIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) 0).IsPrincipal := by
  have hchar : charIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) =
      Ideal.span {(X : ℤ_[p]⟦X⟧)} :=
    charIdeal_quotient_span_singleton X_ne_zero
  have hfit : TauCeti.fittingIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) 0 =
      Ideal.span {(X : ℤ_[p]⟦X⟧)} :=
    TauCeti.fittingIdeal_quotient_zero _
  exact ⟨nontrivial_padicPowerSeries_quotient_X p, hfit.trans hchar.symm, hchar,
    ⟨⟨(X : ℤ_[p]⟦X⟧), hfit⟩⟩⟩

end IwasawaPowerSeries

end TauCeti.Iwasawa

end
