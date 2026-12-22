module

public import PaperLib.RingTheory.DedekindDomain.AlmostDedekind

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Finite-Character Almost Dedekind Domains

Characterizes Dedekind domains among almost Dedekind domains via the finite maximal character
property: every nonzero element lies in only finitely many nonzero maximal ideals.

## Main declarations

- `HasFiniteMaxCharacter`, `hasFiniteMaxCharacter_def`, `hasFiniteMaxCharacter_iff`: the finite
  maximal character property for commutative rings.
- `hasFiniteMaxCharacter_iff_forall_ideal`, `hasFiniteMaxCharacter_iff_maximalSpectrum`,
  `HasFiniteMaxCharacter.of_isField`, `HasFiniteMaxCharacter.of_isDedekindDomain`,
  `RingEquiv.hasFiniteMaxCharacter_iff`: ideal-level and maximal-spectrum equivalences, field and
  Dedekind domain instances, and ring-equivalence invariance.
- `isNoetherianRing_of_isAlmostDedekindDomain_and_hasFiniteMaxCharacter`,
  `isDedekindDomain_of_isAlmostDedekindDomain_and_hasFiniteMaxCharacter`,
  `isDedekindDomain_iff_isAlmostDedekindDomain_and_hasFiniteMaxCharacter`: an integral domain is a
  Dedekind domain if and only if it is an almost Dedekind domain of finite maximal character.
- `Int.hasFiniteMaxCharacter`, `Int.isDedekindDomain_and_hasFiniteMaxCharacter`,
  `Polynomial.not_hasFiniteMaxCharacter_int`, `exists_nontrivial_hasFiniteMaxCharacter`,
  `exists_nontrivial_not_hasFiniteMaxCharacter`: positive and negative nontrivial witnesses.

## References

* Giulio Peruginelli, *Polynomial Dedekind domains with finite residue fields of prime
  characteristic*, arXiv:2207.04280 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section FiniteMaxCharacter

open Ideal

/-- A commutative ring $R$ has *finite maximal character* if every nonzero element $a \in R$
belongs to only finitely many nonzero maximal ideals $M \in \mathrm{Max}(R)$. -/
def HasFiniteMaxCharacter (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, a ≠ 0 → {M ∈ Ideal.maxSpectrum R | a ∈ M}.Finite

/-- Definitional characterization of `HasFiniteMaxCharacter R`. -/
lemma hasFiniteMaxCharacter_def (R : Type*) [CommRing R] :
    HasFiniteMaxCharacter R = ∀ a : R, a ≠ 0 → {M ∈ Ideal.maxSpectrum R | a ∈ M}.Finite :=
  rfl

/-- A commutative ring $R$ has finite maximal character iff every nonzero element $a \in R$ lies in
only finitely many nonzero maximal ideals of $R$. -/
@[simp, grind =] lemma hasFiniteMaxCharacter_iff {R : Type*} [CommRing R] :
    HasFiniteMaxCharacter R ↔ ∀ a : R, a ≠ 0 → {M ∈ Ideal.maxSpectrum R | a ∈ M}.Finite :=
  Iff.rfl

/-- A commutative ring $R$ has finite maximal character iff every nonzero ideal $I$ of $R$ is
contained in only finitely many nonzero maximal ideals of $R$. -/
theorem hasFiniteMaxCharacter_iff_forall_ideal {R : Type*} [CommRing R] :
    HasFiniteMaxCharacter R ↔
      ∀ I : Ideal R, I ≠ ⊥ → {M ∈ Ideal.maxSpectrum R | I ≤ M}.Finite := by
  refine ⟨fun h I hI ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨a, haI, ha0⟩ := I.ne_bot_iff.mp hI
    exact (h a ha0).subset fun M ⟨hM, hIM⟩ ↦ ⟨hM, hIM haI⟩
  · have hfin := h (span {a}) (mt span_singleton_eq_bot.mp ha)
    simpa only [span_singleton_le_iff_mem] using hfin

/-- When a commutative ring $R$ is not a field, `HasFiniteMaxCharacter R` is equivalent to every
nonzero element lying in only finitely many points of `MaximalSpectrum R`. -/
theorem hasFiniteMaxCharacter_iff_maximalSpectrum {R : Type*} [CommRing R] (hR : ¬ IsField R) :
    HasFiniteMaxCharacter R ↔
      ∀ a : R, a ≠ 0 → {M : MaximalSpectrum R | a ∈ M.asIdeal}.Finite := by
  refine forall₂_congr fun a _ ↦ ?_
  have himg : {M ∈ maxSpectrum R | a ∈ M} =
      MaximalSpectrum.asIdeal '' {M : MaximalSpectrum R | a ∈ M.asIdeal} := by
    ext M
    refine ⟨fun ⟨hM, haM⟩ ↦ ⟨⟨M, hM.1⟩, haM, rfl⟩, ?_⟩
    rintro ⟨N, haN, rfl⟩
    have := N.isMaximal
    exact ⟨⟨N.isMaximal, ne_bot_of_isMaximal_of_not_isField hR N.asIdeal⟩, haN⟩
  rw [himg]
  exact Set.finite_image_iff fun _ _ _ _ h ↦ MaximalSpectrum.ext h

/-- Every field (represented as a commutative ring satisfying `IsField`) has finite maximal
character, since its nonzero maximal spectrum is empty. -/
theorem HasFiniteMaxCharacter.of_isField {R : Type*} [CommRing R] (hR : IsField R) :
    HasFiniteMaxCharacter R := fun a _ ↦ by
  simp [maxSpectrum_eq_empty_of_isField hR]

/-- Every Dedekind domain has finite maximal character, since every nonzero principal ideal has
only finitely many height-one prime ideal factors. -/
theorem HasFiniteMaxCharacter.of_isDedekindDomain {R : Type*} [CommRing R] [IsDedekindDomain R] :
    HasFiniteMaxCharacter R := by
  intro a ha
  have hspan : (span {a} : Ideal R) ≠ 0 := mt span_singleton_eq_bot.mp ha
  have hfin := (Ideal.finite_factors (R := R) hspan).image
    IsDedekindDomain.HeightOneSpectrum.asIdeal
  refine hfin.subset fun M ⟨⟨hM_max, hM0⟩, haM⟩ ↦ ?_
  refine ⟨⟨M, hM_max.isPrime, hM0⟩, ?_, rfl⟩
  exact Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem M).mpr haM)

private lemma hasFiniteMaxCharacter_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (hf : HasFiniteMaxCharacter B) : HasFiniteMaxCharacter A := by
  intro a ha
  have hfa : f a ≠ 0 := fun h ↦ ha (f.injective (h.trans (map_zero f).symm))
  have hfin := (hf (f a) hfa).image (map (f.symm : B →+* A))
  refine hfin.subset fun M ⟨⟨hM_max, hM0⟩, haM⟩ ↦ ?_
  refine ⟨map (f : A →+* B) M, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (isMaximal_map_iff_of_bijective (f : A →+* B) f.bijective).mpr hM_max
  · exact (map_eq_bot_iff_of_injective f.injective).not.mpr hM0
  · exact mem_map_of_mem (f : A →+* B) haM
  · exact (map_comap_of_equiv f.symm).trans (comap_map_of_bijective (f : A →+* B) f.bijective)

/-- The finite maximal character property is preserved and reflected by ring equivalences. -/
theorem RingEquiv.hasFiniteMaxCharacter_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : HasFiniteMaxCharacter R ↔ HasFiniteMaxCharacter S :=
  ⟨fun h ↦ hasFiniteMaxCharacter_of_ringEquiv e.symm h,
    fun h ↦ hasFiniteMaxCharacter_of_ringEquiv e h⟩

end FiniteMaxCharacter

section MainTheorem

open Ideal

/-- Every almost Dedekind domain of finite maximal character is Noetherian. -/
theorem isNoetherianRing_of_isAlmostDedekindDomain_and_hasFiniteMaxCharacter
    {R : Type*} [CommRing R] [IsDomain R]
    (hD : IsAlmostDedekindDomain R) (hFC : HasFiniteMaxCharacter R) :
    IsNoetherianRing R := by
  classical
  refine (isNoetherianRing_iff_ideal_fg R).mpr fun I ↦ ?_
  rcases eq_or_ne I ⊥ with rfl | hI0
  · exact Submodule.fg_bot
  obtain ⟨a, haI, ha0⟩ := I.ne_bot_iff.mp hI0
  let S : Set (Ideal R) := {M ∈ maxSpectrum R | a ∈ M}
  have hS : S.Finite := hFC a ha0
  have hex : ∀ M ∈ hS.toFinset, ∀ [M.IsPrime], ∃ b ∈ I,
      (span {b}).map (algebraMap R (Localization.AtPrime M)) =
        I.map (algebraMap R (Localization.AtPrime M)) := by
    intro M hM _
    have hM_mem : M ∈ maxSpectrum R := (hS.mem_toFinset.mp hM).1
    have : M.IsMaximal := hM_mem.1
    have : IsDiscreteValuationRing (Localization.AtPrime M) := hD M hM_mem.2
    obtain ⟨x, hx⟩ := IsPrincipalIdealRing.principal
      (I.map (algebraMap R (Localization.AtPrime M)))
    have hx_mem : x ∈ I.map (algebraMap R (Localization.AtPrime M)) := by
      rw [hx]
      exact mem_span_singleton_self x
    obtain ⟨b, s, hxs⟩ := IsLocalization.exists_mk'_eq M.primeCompl x
    rw [← hxs] at hx_mem
    obtain ⟨t, htM, htb⟩ := (IsLocalization.mk'_mem_map_algebraMap_iff _ _ _ _ _).mp hx_mem
    refine ⟨t * b, htb, le_antisymm ?_ ?_⟩
    · exact map_mono ((span_singleton_le_iff_mem I).mpr htb)
    · rw [hx, span_le, Set.singleton_subset_iff]
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime M)
        ⟨t * s, M.primeCompl.mul_mem htM s.property⟩
      have hmul : algebraMap R (Localization.AtPrime M) (t * s) * x =
          algebraMap R (Localization.AtPrime M) (t * b) := by
        rw [map_mul, map_mul, mul_assoc, ← hxs, IsLocalization.mul_mk'_eq_mk'_of_mul,
          IsLocalization.mk'_mul_cancel_left]
      have hx_eq : x = (↑u⁻¹ : Localization.AtPrime M) *
          algebraMap R (Localization.AtPrime M) (t * b) := by
        rw [← hmul, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [hx_eq, map_span, Set.image_singleton]
      exact Ideal.mul_mem_left _ _ (subset_span rfl)
  let hex' : ∀ M : hS.toFinset, ∃ b ∈ I,
      let _ : M.val.IsPrime := (hS.mem_toFinset.mp M.property).1.1.isPrime
      (span {b}).map (algebraMap R (Localization.AtPrime M.val)) =
        I.map (algebraMap R (Localization.AtPrime M.val)) :=
    fun M ↦ @hex M.val M.property (hS.mem_toFinset.mp M.property).1.1.isPrime
  choose b hbI hbmap using hex'
  let T : Finset R := insert a (hS.toFinset.attach.image fun M ↦ b M)
  let J : Ideal R := span (T : Set R)
  have hJI : J ≤ I := by
    rw [span_le]
    rintro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact haI
    · obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact hbI M
  suffices hJI_eq : J = I from hJI_eq ▸ ⟨T, rfl⟩
  refine eq_of_localization_maximal fun P hP ↦ ?_
  have : P.IsPrime := hP.isPrime
  refine le_antisymm (map_mono hJI) ?_
  by_cases haP : a ∈ P
  · have hP0 : P ≠ ⊥ := fun hbot ↦ ha0 (mem_bot.mp (hbot ▸ haP))
    have hPS : P ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨⟨hP, hP0⟩, haP⟩
    have hbPJ : span {b ⟨P, hPS⟩} ≤ J := by
      refine (span_singleton_le_iff_mem J).mpr (subset_span ?_)
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨P, hPS⟩, Finset.mem_attach _ _, rfl⟩)
    exact (hbmap ⟨P, hPS⟩).symm.le.trans (map_mono hbPJ)
  · have ha_unit : IsUnit (algebraMap R (Localization.AtPrime P) a) :=
      IsLocalization.map_units (Localization.AtPrime P) (⟨a, haP⟩ : P.primeCompl)
    have hJ_top : J.map (algebraMap R (Localization.AtPrime P)) = ⊤ :=
      eq_top_of_isUnit_mem _ (mem_map_of_mem _ (subset_span (Finset.mem_insert_self a _))) ha_unit
    rw [hJ_top]
    exact le_top

/-- An almost Dedekind domain of finite maximal character is a Dedekind domain. -/
theorem isDedekindDomain_of_isAlmostDedekindDomain_and_hasFiniteMaxCharacter
    {R : Type*} [CommRing R] [IsDomain R]
    (hD : IsAlmostDedekindDomain R) (hFC : HasFiniteMaxCharacter R) :
    IsDedekindDomain R := by
  have : IsNoetherian R R :=
    isNoetherianRing_of_isAlmostDedekindDomain_and_hasFiniteMaxCharacter hD hFC
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr ⟨this, fun P hP0 hP ↦ ?_⟩
  have := hD.isMaximal_of_isPrime hP0
  exact hD P hP0

/-- An integral domain $R$ is a Dedekind domain if and only if $R$ is an almost Dedekind domain
with finite maximal character. -/
theorem isDedekindDomain_iff_isAlmostDedekindDomain_and_hasFiniteMaxCharacter
    {R : Type*} [CommRing R] [IsDomain R] :
    IsDedekindDomain R ↔ IsAlmostDedekindDomain R ∧ HasFiniteMaxCharacter R :=
  ⟨fun _ ↦ ⟨IsAlmostDedekindDomain.of_isDedekindDomain R,
      HasFiniteMaxCharacter.of_isDedekindDomain⟩,
    fun ⟨hD, hFC⟩ ↦ isDedekindDomain_of_isAlmostDedekindDomain_and_hasFiniteMaxCharacter hD hFC⟩

end MainTheorem

section Witnesses

open Ideal Polynomial

/-- The ring of integers $\mathbb{Z}$ has finite maximal character. -/
theorem Int.hasFiniteMaxCharacter : HasFiniteMaxCharacter ℤ :=
  HasFiniteMaxCharacter.of_isDedekindDomain

/-- The ring of integers $\mathbb{Z}$ is a Dedekind domain with finite maximal character. -/
theorem Int.isDedekindDomain_and_hasFiniteMaxCharacter :
    IsDedekindDomain ℤ ∧ HasFiniteMaxCharacter ℤ :=
  ⟨inferInstance, Int.hasFiniteMaxCharacter⟩

private lemma Polynomial.isMaximal_span_natCast_X {p : ℕ} (hp : p.Prime) :
    (span {(p : ℤ[X]), X}).IsMaximal := by
  refine isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J q hMJ hqM hqJ ↦ ?_⟩
  · have hle : span {(p : ℤ[X]), X} ≤ comap constantCoeff (span {(p : ℤ)}) := by
      rw [span_le]
      rintro _ (rfl | rfl) <;> simp
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (by simpa using hle h1 : (1 : ℤ) ∈ span {(p : ℤ)})
    have hpdvd : (p : ℤ) ∣ 1 := ⟨c, hc⟩
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hpdvd)
  · have hsub : q - C (q.coeff 0) ∈ span {(p : ℤ[X]), X} :=
      let ⟨r, hr⟩ := X_dvd_sub_C (p := q)
      hr ▸ Ideal.mul_mem_right r _ (subset_span (by simp))
    have hcJ : C (q.coeff 0) ∈ J := by simpa using sub_mem hqJ (hMJ hsub)
    have hndvd : ¬ ((p : ℤ) ∣ q.coeff 0) := by
      rintro ⟨k, hk⟩
      have hcM : C (q.coeff 0) ∈ span {(p : ℤ[X]), X} := by
        rw [hk, map_mul, map_natCast]
        exact Ideal.mul_mem_right (C k) _ (subset_span (by simp))
      exact hqM (by simpa using add_mem hsub hcM)
    have hcop : IsCoprime (p : ℤ) (q.coeff 0) :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (1 : ℤ[X]) = C u * (p : ℤ[X]) + C v * C (q.coeff 0) := by
      rw [← map_natCast C p, ← map_mul, ← map_mul, ← map_add, huv, C_1]
    exact h1 ▸ add_mem (J.mul_mem_left (C u) (hMJ (subset_span (by simp))))
      (J.mul_mem_left (C v) hcJ)

/-- The polynomial ring $\mathbb{Z}[X]$ does not have finite maximal character, witnessed by $X$,
which belongs to infinitely many maximal ideals $(p, X)$ as $p$ ranges over all primes. -/
theorem Polynomial.not_hasFiniteMaxCharacter_int : ¬ HasFiniteMaxCharacter ℤ[X] := by
  intro hFC
  have hfin := hFC (X : ℤ[X]) X_ne_zero
  let f : ℕ → Ideal ℤ[X] := fun p ↦ span {(p : ℤ[X]), X}
  have hinj : Set.InjOn f {p : ℕ | p.Prime} := by
    intro p hp q hq hpq
    have hle : f p ≤ comap constantCoeff (span {(q : ℤ)}) := by
      rw [hpq, span_le]
      rintro _ (rfl | rfl) <;> simp
    have hp_mem : (p : ℤ[X]) ∈ f p := subset_span (by simp)
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (by simpa using hle hp_mem : (p : ℤ) ∈ span {(q : ℤ)})
    have hqdvd : q ∣ p := Int.ofNat_dvd.mp ⟨c, hc⟩
    exact ((hp.eq_one_or_self_of_dvd q hqdvd).resolve_left hq.ne_one).symm
  have hinf : (f '' {p : ℕ | p.Prime}).Infinite :=
    Nat.infinite_setOfPred_prime.image hinj
  refine hinf (hfin.subset ?_)
  rintro _ ⟨p, hp, rfl⟩
  have hX : (X : ℤ[X]) ∈ f p := subset_span (by simp)
  refine ⟨⟨Polynomial.isMaximal_span_natCast_X hp, fun hbot ↦ ?_⟩, hX⟩
  exact X_ne_zero (mem_bot.mp (hbot ▸ hX))

/-- Positive witness: there exists an integral domain with finite maximal character. -/
theorem exists_nontrivial_hasFiniteMaxCharacter :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), HasFiniteMaxCharacter R :=
  ⟨ℤ, inferInstance, inferInstance, Int.hasFiniteMaxCharacter⟩

/-- Negative witness: there exists an integral domain failing finite maximal character. -/
theorem exists_nontrivial_not_hasFiniteMaxCharacter :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), ¬ HasFiniteMaxCharacter R :=
  ⟨ℤ[X], inferInstance, inferInstance, Polynomial.not_hasFiniteMaxCharacter_int⟩

end Witnesses
