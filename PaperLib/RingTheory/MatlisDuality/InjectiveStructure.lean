module

public import PaperLib.RingTheory.MatlisDuality.Uniform
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Injective.Noetherian
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing

/-!
# Prime Quotient Envelopes, Associated Primes, and Matlis's Structure Theorem

Building on `PaperLib.RingTheory.MatlisDuality.Uniform`, this module develops prime quotient
injective envelopes, essential-extension invariance and non-Noetherian sharpness of associated
primes, Matlis's classification and coproduct decomposition of injective modules over commutative
Noetherian rings, and rational/Prüfer witnesses over `ℤ`:

1. **Prime quotient uniformity and envelopes**: over any commutative ring `R` and prime `p`, `R ⧸ p`
   is uniform, any injective envelope `E` of `R ⧸ p` is uniform and indecomposable with local
   endomorphism ring and bijective `s`-multiplication iff `s ∉ p`, and `E(R ⧸ p) ≃ₗ[R] E(R ⧸ q)` iff
   `p = q`.
2. **Associated primes and sharpness**: strict point-annihilator primes agree across essential
   monomorphisms over any commutative semiring, while radical associated primes (`associatedPrimes`)
   agree over commutative Noetherian semirings and fail invariance over `MvPolynomial (Option ℕ) ℚ`.
3. **Matlis structure theorem and `ℤ`-witnesses**: over a commutative Noetherian ring `R`, an
   injective module is indecomposable iff uniform iff its endomorphism ring is local iff it is an
   injective envelope of `R ⧸ p`, every injective `R`-module decomposes into a direct sum of such
   envelopes, and `ℚ` and the Prüfer `2`-group give non-Artinian and Artinian witnesses over `ℤ`.

## Main declarations

* Prime envelopes & associated primes: `Module.IsUniform.quotient_of_isPrime`,
  `TauCeti.IsEssential.injective_toLinearMap_smul_iff`,
  `TauCeti.IsInjectiveEnvelope.bijective_toLinearMap_smul_iff`,
  `TauCeti.IsInjectiveEnvelope.nonempty_linearEquiv_quotient_prime_iff`,
  `TauCeti.IsEssential.setOf_isPrime_and_exists_eq_colon_singleton_eq`,
  `TauCeti.IsEssential.exists_eq_radical_colon_singleton_iff_of_isPrime`,
  `TauCeti.IsEssential.associatedPrimes_eq`, `TauCeti.IsInjectiveEnvelope.associatedPrimes_eq`,
  `TauCeti.IsInjectiveEnvelope.associatedPrimes_quotient_prime`,
  `TauCeti.IsEssential.sharpness_associatedPrimes_mvPolynomial_option`,
  `TauCeti.IsEssential.exists_associatedPrimes_ssubset`.
* Matlis structure & witnesses: `Module.Injective.indecomposable_tfae`,
  `Module.Injective.isIndecomposableModule_iff_exists_isInjectiveEnvelope`,
  `Module.Injective.exists_isInternal_isIndecomposableModule`,
  `Module.Injective.exists_directSum_linearEquiv`,
  `Module.Injective.exists_family_isInjectiveEnvelope_directSum_linearEquiv`,
  `Module.isInjectiveEnvelope_algebraLinearMap_int_rat`, `Module.not_isArtinian_int_rat`,
  `Module.exists_isInjectiveEnvelope_pruferTwo`, `Module.isArtinian_pruferTwo`.
-/

@[expose] public section

open scoped DirectSum

universe u v v'

/-! ### Section 1: Prime Quotient Uniformity and Injective Envelopes -/

section PrimeQuotientsGeneral

variable {R : Type u} [CommRing R]

namespace Module.IsUniform

/-- Over any commutative ring `R`, the quotient `R ⧸ p` by a prime ideal `p` is uniform. -/
instance quotient_of_isPrime (p : Ideal R) [p.IsPrime] :
    Module.IsUniform R (R ⧸ p) := by
  rw [Module.isUniform_iff_inf_ne_bot]
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top', fun N P hN hP ↦ ?_⟩
  obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hN
  obtain ⟨y, hyP, hy0⟩ := (Submodule.ne_bot_iff P).mp hP
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hab_eq : a • Ideal.Quotient.mk p b = b • Ideal.Quotient.mk p a := by
    change Ideal.Quotient.mk p (a * b) = Ideal.Quotient.mk p (b * a); rw [mul_comm]
  exact (Submodule.ne_bot_iff (N ⊓ P)).mpr
    ⟨a • Ideal.Quotient.mk p b, ⟨hab_eq ▸ N.smul_mem b hxN, P.smul_mem a hyP⟩, mul_ne_zero hx0 hy0⟩

end Module.IsUniform

section PrimeEnvelope

variable {p : Ideal R} [p.IsPrime] {E : Type v} [AddCommGroup E] [Module R E] {f : (R ⧸ p) →ₗ[R] E}

/-- Along any essential monomorphism `f : (R ⧸ p) →ₗ[R] E` over a commutative ring `R`, scalar
multiplication by `s : R` on `E` is injective if and only if `s ∉ p`. -/
theorem TauCeti.IsEssential.injective_toLinearMap_smul_iff
    (hrange : TauCeti.IsEssential (LinearMap.range f)) (hf : Function.Injective f) (s : R) :
    Function.Injective (DistribSMul.toLinearMap R E s) ↔ s ∉ p := by
  refine ⟨fun hinj hsp ↦ ?_, fun hs ↦ hrange.injective_of_injective_comp ?_⟩
  · refine one_ne_zero (α := R ⧸ p) (hf ((hinj ?_).trans f.map_zero.symm))
    change s • f (Ideal.Quotient.mk p 1) = s • (0 : E)
    have hs0 : s • (Ideal.Quotient.mk p 1 : R ⧸ p) = 0 := by
      change Ideal.Quotient.mk p (s * 1) = 0
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hsp
    rw [smul_zero, ← map_smul, hs0, map_zero]
  · rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hsr : s • Ideal.Quotient.mk p r = 0 := hf (by simpa [LinearMap.comp_apply] using hx)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((Ideal.IsPrime.mem_or_mem ‹_› (Ideal.Quotient.eq_zero_iff_mem.mp hsr)).resolve_left hs)

/-- Target `E` of an injective envelope `f : (R ⧸ p) →ₗ[R] E` of a prime quotient is uniform. -/
theorem TauCeti.IsInjectiveEnvelope.isUniform_quotient_prime
    (hf : TauCeti.IsInjectiveEnvelope f) : Module.IsUniform R E :=
  hf.isUniform_iff.mp inferInstance

/-- Target `E` of an injective envelope `f : (R ⧸ p) →ₗ[R] E` of a prime quotient is
indecomposable. -/
theorem TauCeti.IsInjectiveEnvelope.isIndecomposableModule_quotient_prime
    (hf : TauCeti.IsInjectiveEnvelope f) : TauCeti.IsIndecomposableModule R E :=
  have : Module.IsUniform R E := hf.isUniform_quotient_prime
  Module.IsUniform.isIndecomposableModule

/-- Endomorphism ring `Module.End R E` of an injective envelope `f : (R ⧸ p) →ₗ[R] E` is local. -/
theorem TauCeti.IsInjectiveEnvelope.isLocalRing_end_quotient_prime
    (hf : TauCeti.IsInjectiveEnvelope f) : IsLocalRing (Module.End R E) :=
  have : Module.Injective R E := hf.moduleInjective
  have : Module.IsUniform R E := hf.isUniform_quotient_prime
  Module.IsUniform.isLocalRing_end

/-- For an injective envelope `f : (R ⧸ p) →ₗ[R] E` of a prime quotient and `s ∉ p`, scalar
multiplication `DistribSMul.toLinearMap R E s` is bijective on `E`. -/
theorem TauCeti.IsInjectiveEnvelope.bijective_toLinearMap_smul_of_notMem
    (hf : TauCeti.IsInjectiveEnvelope f) {s : R} (hs : s ∉ p) :
    Function.Bijective (DistribSMul.toLinearMap R E s) := by
  have hinj : Function.Injective (DistribSMul.toLinearMap R E s) :=
    (hf.isEssential_range.injective_toLinearMap_smul_iff hf.injective s).mpr hs
  have : Module.Injective R E := hf.moduleInjective
  have : Module.IsUniform R E := hf.isUniform_quotient_prime
  exact (Module.End.isUnit_iff _).mp
    ((Module.IsUniform.isUnit_end_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hinj))

/-- For an injective envelope `f : (R ⧸ p) →ₗ[R] E` of a prime quotient, scalar multiplication by
`s : R` on `E` is bijective if and only if `s ∉ p`. -/
theorem TauCeti.IsInjectiveEnvelope.bijective_toLinearMap_smul_iff
    (hf : TauCeti.IsInjectiveEnvelope f) (s : R) :
    Function.Bijective (DistribSMul.toLinearMap R E s) ↔ s ∉ p :=
  ⟨fun h ↦ (hf.isEssential_range.injective_toLinearMap_smul_iff hf.injective s).mp h.1,
    hf.bijective_toLinearMap_smul_of_notMem⟩

end PrimeEnvelope

section PrimeUniqueness

variable {p q : Ideal R} [p.IsPrime] [q.IsPrime]
  {E : Type v} [AddCommGroup E] [Module R E] {f : (R ⧸ p) →ₗ[R] E}
  {E' : Type v'} [AddCommGroup E'] [Module R E'] {g : (R ⧸ q) →ₗ[R] E'}

/-- Over any commutative ring `R`, linearly equivalent injective envelopes of prime quotients
`R ⧸ p` and `R ⧸ q` have `p = q`. -/
theorem TauCeti.IsInjectiveEnvelope.eq_of_linearEquiv_quotient_prime
    (hf : TauCeti.IsInjectiveEnvelope f) (hg : TauCeti.IsInjectiveEnvelope g)
    (e : E ≃ₗ[R] E') : p = q := by
  ext s
  rw [← not_iff_not, ← hf.isEssential_range.injective_toLinearMap_smul_iff hf.injective s,
    ← hg.isEssential_range.injective_toLinearMap_smul_iff hg.injective s]
  exact ⟨fun hinj _ _ hxy ↦ e.symm.injective
      (hinj (by simpa [DistribSMul.toLinearMap_apply] using congrArg e.symm hxy)),
    fun hinj _ _ hxy ↦ e.injective
      (hinj (by simpa [DistribSMul.toLinearMap_apply] using congrArg e hxy))⟩

/-- **Uniqueness of the prime ideal of an indecomposable injective hull.** Injective envelopes `E`
of `R ⧸ p` and `E'` of `R ⧸ q` (`p, q` prime) are `R`-linearly equivalent if and only if `p = q`. -/
theorem TauCeti.IsInjectiveEnvelope.nonempty_linearEquiv_quotient_prime_iff
    [Small.{v} R] [Small.{v'} R]
    (hf : TauCeti.IsInjectiveEnvelope f) (hg : TauCeti.IsInjectiveEnvelope g) :
    Nonempty (E ≃ₗ[R] E') ↔ p = q :=
by
  refine ⟨fun ⟨e⟩ ↦ hf.eq_of_linearEquiv_quotient_prime hg e, ?_⟩
  rintro rfl; exact ⟨(hf.exists_linearEquiv hg).choose⟩

end PrimeUniqueness

end PrimeQuotientsGeneral

/-! ### Section 2: Associated Primes Across Essential Extensions and Non-Noetherian Sharpness -/

section AssociatedPrimesEssential

/-- **Strict point-annihilator primes across essential monomorphisms.** Over any commutative
semiring `R`, if `f : M →ₗ[R] N` is injective with essential range and `I : Ideal R` is prime, then
`I` is `Submodule.colon ⊥ {x}` in `M` if and only if it is `Submodule.colon ⊥ {y}` in `N`. -/
theorem TauCeti.IsEssential.exists_eq_colon_singleton_iff_of_isPrime
    {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {N : Type*} [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}
    (hrange : TauCeti.IsEssential (LinearMap.range f)) (hf : Function.Injective f)
    {I : Ideal R} [hI : I.IsPrime] :
    (∃ x : M, I = Submodule.colon ⊥ {x}) ↔ ∃ y : N, I = Submodule.colon ⊥ {y} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩; refine ⟨f x, Ideal.ext fun r ↦ ?_⟩
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul,
      LinearMap.map_eq_zero_iff f hf]
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hI.ne_top (by rwa [h0, Submodule.colon_singleton_zero] at hy)
    obtain ⟨r, ⟨x, hfx⟩, hry0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hrange y hy0
    have hrI : r ∉ I := by rwa [hy, Submodule.mem_colon_singleton, Submodule.mem_bot]
    refine ⟨x, Ideal.ext fun s ↦ ?_⟩
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← LinearMap.map_eq_zero_iff f hf,
      map_smul, hfx, smul_smul, ← Submodule.mem_bot R, ← Submodule.mem_colon_singleton, ← hy]
    exact ⟨fun hs ↦ I.mul_mem_right r hs, fun hsr ↦ (hI.mem_or_mem hsr).resolve_right hrI⟩

/-- **Strict associated primes of essential extensions without Noetherianity.** Over any
commutative semiring `R`, `{I | I.IsPrime ∧ ∃ x, I = Submodule.colon ⊥ {x}}` is preserved along
injective linear maps with essential range. -/
theorem TauCeti.IsEssential.setOf_isPrime_and_exists_eq_colon_singleton_eq
    {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {N : Type*} [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}
    (hrange : TauCeti.IsEssential (LinearMap.range f)) (hf : Function.Injective f) :
    {I : Ideal R | I.IsPrime ∧ ∃ x : M, I = Submodule.colon ⊥ {x}} =
      {I : Ideal R | I.IsPrime ∧ ∃ y : N, I = Submodule.colon ⊥ {y}} :=
  Set.ext fun I ↦ and_congr_right fun hI ↦
    TauCeti.IsEssential.exists_eq_colon_singleton_iff_of_isPrime (I := I) (hI := hI) hrange hf

/-- Over a commutative Noetherian semiring, associated primes (`IsAssociatedPrime`) are invariant
along injective linear maps with essential range. -/
theorem TauCeti.IsEssential.isAssociatedPrime_iff
    {R : Type*} [CommSemiring R] [IsNoetherianRing R] {M : Type*} [AddCommMonoid M] [Module R M]
    {N : Type*} [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}
    (hrange : TauCeti.IsEssential (LinearMap.range f)) (hf : Function.Injective f)
    {I : Ideal R} : IsAssociatedPrime I M ↔ IsAssociatedPrime I N := by
  rw [_root_.isAssociatedPrime_iff (R := R) (I := I) (M := M),
    _root_.isAssociatedPrime_iff (R := R) (I := I) (M := N)]
  exact and_congr_right fun hI ↦
    TauCeti.IsEssential.exists_eq_colon_singleton_iff_of_isPrime (I := I) (hI := hI) hrange hf

/-- **Radical point-annihilator primes across essential monomorphisms.** Over a commutative
Noetherian semiring `R`, a prime ideal `I` is the radical of a point-annihilator in `M` iff it is
the radical of a point-annihilator in `N` along any injective linear map with essential range. -/
theorem TauCeti.IsEssential.exists_eq_radical_colon_singleton_iff_of_isPrime
    {R : Type*} [CommSemiring R] [IsNoetherianRing R] {M : Type*} [AddCommMonoid M] [Module R M]
    {N : Type*} [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}
    (hrange : TauCeti.IsEssential (LinearMap.range f)) (hf : Function.Injective f)
    {I : Ideal R} [hI : I.IsPrime] :
    (∃ x : M, I = ((⊥ : Submodule R M).colon {x}).radical) ↔
      ∃ y : N, I = ((⊥ : Submodule R N).colon {y}).radical := by
  have hM := ((⊥ : Submodule R M).isAssociatedPrime_def (I := I)).trans (and_iff_right hI)
  have hN := ((⊥ : Submodule R N).isAssociatedPrime_def (I := I)).trans (and_iff_right hI)
  exact hM.symm.trans ((hrange.isAssociatedPrime_iff hf).trans hN)

/-- **Associated primes of essential extensions.** Over a commutative Noetherian semiring, if
`f : M →ₗ[R] N` is injective with essential range, then `associatedPrimes R M =
associatedPrimes R N`. -/
theorem TauCeti.IsEssential.associatedPrimes_eq
    {R : Type*} [CommSemiring R] [IsNoetherianRing R] {M : Type*} [AddCommMonoid M] [Module R M]
    {N : Type*} [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}
    (hrange : TauCeti.IsEssential (LinearMap.range f)) (hf : Function.Injective f) :
    associatedPrimes R M = associatedPrimes R N :=
  Set.ext fun _ ↦ hrange.isAssociatedPrime_iff hf

/-- Over a commutative Noetherian ring, an injective envelope preserves `associatedPrimes`. -/
theorem TauCeti.IsInjectiveEnvelope.associatedPrimes_eq
    {R : Type*} [CommRing R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {E : Type*} [AddCommGroup E] [Module R E] {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    associatedPrimes R M = associatedPrimes R E :=
  hf.isEssential_range.associatedPrimes_eq hf.injective

/-- Over a commutative Noetherian ring, any injective envelope `E` of `R ⧸ p` (`p` prime) satisfies
`associatedPrimes R E = {p}`. -/
theorem TauCeti.IsInjectiveEnvelope.associatedPrimes_quotient_prime
    {R : Type*} [CommRing R] [IsNoetherianRing R] {p : Ideal R} [hp : p.IsPrime]
    {E : Type*} [AddCommGroup E] [Module R E] {f : (R ⧸ p) →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    associatedPrimes R E = {p} := by
  rw [← hf.associatedPrimes_eq, associatedPrimes.eq_singleton_of_isPrimary hp.isPrimary, hp.radical]

end AssociatedPrimesEssential

section AssociatedPrimesSharpness

private abbrev PolyOpt : Type := MvPolynomial (Option ℕ) ℚ

private def sharpMonomialSet : Set (Option ℕ →₀ ℕ) :=
  {d | (∃ n : ℕ, d = Finsupp.single none (n + 1) + Finsupp.single (some n) 1) ∨
    ∃ n : ℕ, d = Finsupp.single (some n) 2}

private noncomputable def sharpIdeal : Ideal PolyOpt :=
  Ideal.span
    ({(MvPolynomial.X (none : Option ℕ) : PolyOpt) ^ (n + 1) * MvPolynomial.X (some n) | n : ℕ} ∪
      {(MvPolynomial.X (some n : Option ℕ) : PolyOpt) ^ 2 | n : ℕ})

private noncomputable abbrev sharpSubmodule : Submodule PolyOpt (PolyOpt ⧸ sharpIdeal) :=
  (Ideal.span {(MvPolynomial.X (none : Option ℕ) : PolyOpt)}).primaryComponent
    (PolyOpt ⧸ sharpIdeal)

private lemma mem_sharpSubmodule_of_pow_mul_mem {k : ℕ} {g : PolyOpt}
    (hg : (MvPolynomial.X (none : Option ℕ) : PolyOpt) ^ k * g ∈ sharpIdeal) :
    Ideal.Quotient.mk sharpIdeal g ∈ sharpSubmodule := by
  have hmem : Ideal.Quotient.mk sharpIdeal g ∈
      (Ideal.span (({(MvPolynomial.X (none : Option ℕ) : PolyOpt)} : Finset PolyOpt) :
        Set PolyOpt)).primaryComponent (PolyOpt ⧸ sharpIdeal) := by
    rw [Ideal.mem_primaryComponent_span_iff]
    rintro p hp; rw [Finset.mem_singleton] at hp; subst hp
    exact ⟨k, Ideal.Quotient.eq_zero_iff_mem.mpr hg⟩
  simpa using hmem

private lemma mem_sharpIdeal_iff {f : PolyOpt} :
    f ∈ sharpIdeal ↔ ∀ μ ∈ f.support, ∃ d ∈ sharpMonomialSet, d ≤ μ := by
  have hspan : sharpIdeal =
      Ideal.span ((fun d ↦ MvPolynomial.monomial d (1 : ℚ)) '' sharpMonomialSet) := by
    rw [sharpIdeal]; congr 1; ext g
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, sharpMonomialSet]
    refine ⟨?_, ?_⟩
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · refine ⟨Finsupp.single none (n + 1) + Finsupp.single (some n) 1, Or.inl ⟨n, rfl⟩, ?_⟩
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          mul_one]
      · exact ⟨Finsupp.single (some n) 2, Or.inr ⟨n, rfl⟩, MvPolynomial.X_pow_eq_monomial.symm⟩
    · rintro ⟨d, (⟨n, rfl⟩ | ⟨n, rfl⟩), rfl⟩
      · refine Or.inl ⟨n, ?_⟩
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          mul_one]
      · exact Or.inr ⟨n, MvPolynomial.X_pow_eq_monomial⟩
  rw [hspan, MvPolynomial.mem_ideal_span_monomial_image]

private noncomputable def sharpPrime : Ideal PolyOpt :=
  Ideal.span {(MvPolynomial.X (some n : Option ℕ) : PolyOpt) | n : ℕ}

private lemma sharpPrime_eq_span_image :
    sharpPrime = Ideal.span (MvPolynomial.X '' Set.range (Option.some : ℕ → Option ℕ)) := by
  rw [sharpPrime]; congr 1; ext f; simp

private lemma isPrime_sharpPrime : sharpPrime.IsPrime := by
  rw [sharpPrime_eq_span_image]; exact MvPolynomial.span_X_image_isPrime (Set.range Option.some)

private lemma X_none_notMem_sharpPrime :
    (MvPolynomial.X (none : Option ℕ) : PolyOpt) ∉ sharpPrime := by
  rw [sharpPrime_eq_span_image, MvPolynomial.mem_ideal_span_X_image]; intro h
  have hmem : Finsupp.single (none : Option ℕ) 1 ∈
      (MvPolynomial.X (none : Option ℕ) : PolyOpt).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial]; simp
  obtain ⟨_, ⟨_, rfl⟩, hne⟩ := h _ hmem; simp at hne

private lemma isMaximal_idealOfVars :
    (MvPolynomial.idealOfVars (Option ℕ) ℚ).IsMaximal := by
  have heq : MvPolynomial.idealOfVars (Option ℕ) ℚ =
      RingHom.ker (MvPolynomial.constantCoeff : PolyOpt →+* ℚ) := by
    ext f
    rw [MvPolynomial.idealOfVars, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image,
      RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
    refine ⟨fun hf ↦ by_contra fun h0 ↦ ?_, fun h0 μ hμ ↦ ?_⟩
    · obtain ⟨_, -, hi⟩ := hf 0 (MvPolynomial.mem_support_iff.mpr h0); exact hi rfl
    · by_contra! hall
      have hμ0 : μ = 0 := Finsupp.ext fun i ↦ hall i (Set.mem_univ i)
      exact MvPolynomial.mem_support_iff.mp hμ (hμ0 ▸ h0)
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ fun q ↦
    ⟨MvPolynomial.C q, MvPolynomial.constantCoeff_C (Option ℕ) q⟩

private lemma le_of_le_single_add {m : ℕ} {d μ : Option ℕ →₀ ℕ} (hd0 : d (some m) = 0)
    (hle : d ≤ Finsupp.single (some m) 1 + μ) : d ≤ μ := fun v ↦ by
  by_cases hv : v = some m
  · subst hv; rw [hd0]; exact Nat.zero_le _
  · have hv_le : d v ≤ (Finsupp.single (some m) 1) v + μ v := hle v
    simpa [Finsupp.single_apply, Ne.symm hv] using hv_le

private lemma isEssential_sharpSubmodule : TauCeti.IsEssential sharpSubmodule := by
  refine TauCeti.isEssential_iff_forall_exists_smul.mpr fun y hy0 ↦ ?_
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hhI : h ∉ sharpIdeal := fun hh ↦ hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr hh)
  rw [mem_sharpIdeal_iff] at hhI; push Not at hhI
  obtain ⟨μ, hμ_supp, hμ_not⟩ := hhI
  let bound : Option ℕ → ℕ := fun v ↦ Option.casesOn v 0 Nat.succ
  let m : ℕ := max (μ none) (μ.support.sup bound)
  have hm_none : μ none ≤ m := le_max_left _ _
  have hm_supp : μ (some m) = 0 := by
    by_contra hne
    have hle : m + 1 ≤ μ.support.sup bound :=
      Finset.le_sup (f := bound) (Finsupp.mem_support_iff.mpr hne)
    have hle' : μ.support.sup bound ≤ m := le_max_right _ _
    omega
  refine ⟨MvPolynomial.X (some m),
    mem_sharpSubmodule_of_pow_mul_mem (k := m + 1) (g := MvPolynomial.X (some m) * h) ?_, ?_⟩
  · rw [← mul_assoc]
    exact Ideal.mul_mem_right h sharpIdeal (Ideal.subset_span (Or.inl ⟨m, rfl⟩))
  · change Ideal.Quotient.mk sharpIdeal ((MvPolynomial.X (some m) : PolyOpt) * h) ≠ 0
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, mem_sharpIdeal_iff]; intro hall
    have hμ'_supp : Finsupp.single (some m) 1 + μ ∈
        ((MvPolynomial.X (some m) : PolyOpt) * h).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul]
      exact MvPolynomial.mem_support_iff.mp hμ_supp
    obtain ⟨d, hdS, hd_le⟩ := hall _ hμ'_supp
    refine hμ_not d hdS (le_of_le_single_add ?_ hd_le)
    rcases hdS with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have h1 : n + 1 ≤ μ none := by simpa [Finsupp.single_apply] using hd_le none
      have hnm : n ≠ m := by omega
      simp [hnm]
    · by_cases hnm : n = m
      · subst hnm
        have h2 : 2 ≤ 1 + μ (some m) := by simpa using hd_le (some m)
        omega
      · simp [hnm]

private lemma sharpPrime_eq_radical_colon_one :
    sharpPrime =
      ((⊥ : Submodule PolyOpt (PolyOpt ⧸ sharpIdeal)).colon
        {(1 : PolyOpt ⧸ sharpIdeal)}).radical := by
  have hcolon :
      (⊥ : Submodule PolyOpt (PolyOpt ⧸ sharpIdeal)).colon {(1 : PolyOpt ⧸ sharpIdeal)} =
        sharpIdeal := by
    ext f; rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk sharpIdeal (f * 1) = 0 ↔ f ∈ sharpIdeal
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
  rw [hcolon]
  refine le_antisymm ?_ ?_
  · rw [sharpPrime, Ideal.span_le]
    rintro f ⟨n, rfl⟩; exact ⟨2, Ideal.subset_span (Or.inr ⟨n, rfl⟩)⟩
  · rw [← isPrime_sharpPrime.radical]
    refine Ideal.radical_mono (Ideal.span_le.mpr ?_)
    rintro f (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact sharpPrime.mul_mem_left _ (Ideal.subset_span ⟨n, rfl⟩)
    · rw [sq]; exact sharpPrime.mul_mem_left _ (Ideal.subset_span ⟨n, rfl⟩)

private lemma idealOfVars_le_radical_colon_sharpSubmodule (x : sharpSubmodule) :
    MvPolynomial.idealOfVars (Option ℕ) ℚ ≤
      ((⊥ : Submodule PolyOpt sharpSubmodule).colon {x}).radical := by
  rw [MvPolynomial.idealOfVars, Ideal.span_le]; rintro f ⟨v, rfl⟩
  cases v with
  | none =>
    have hx' : x.val ∈
        (Ideal.span (({(MvPolynomial.X (none : Option ℕ) : PolyOpt)} : Finset PolyOpt) :
          Set PolyOpt)).primaryComponent (PolyOpt ⧸ sharpIdeal) := by simp
    obtain ⟨k, hk⟩ := (Ideal.mem_primaryComponent_span_iff _).mp hx'
      (MvPolynomial.X (none : Option ℕ)) (Finset.mem_singleton_self _)
    exact ⟨k, by rw [Submodule.mem_colon_singleton, Submodule.mem_bot]; exact Subtype.ext hk⟩
  | some n =>
    refine ⟨2, ?_⟩
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]; apply Subtype.ext
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective x.val
    change (MvPolynomial.X (some n) : PolyOpt) ^ 2 • x.val = 0; rw [← hg]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (sharpIdeal.mul_mem_right g (Ideal.subset_span (Or.inr ⟨n, rfl⟩)))

private lemma associatedPrimes_sharpSubmodule :
    associatedPrimes PolyOpt sharpSubmodule = {MvPolynomial.idealOfVars (Option ℕ) ℚ} := by
  have hmax : (MvPolynomial.idealOfVars (Option ℕ) ℚ).IsMaximal := isMaximal_idealOfVars
  ext q; rw [AssociatedPrimes.mem_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hq, x, rfl⟩
    exact (hmax.eq_of_le hq.ne_top (idealOfVars_le_radical_colon_sharpSubmodule x)).symm
  · rintro rfl
    let x0 : sharpSubmodule :=
      ⟨Ideal.Quotient.mk sharpIdeal (MvPolynomial.X (some 0)),
        mem_sharpSubmodule_of_pow_mul_mem (k := 1) (Ideal.subset_span (Or.inl ⟨0, rfl⟩))⟩
    have hx0_ne : x0 ≠ 0 := fun h0 ↦ by
      have hmemI := mem_sharpIdeal_iff.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0))
      have hsupp : Finsupp.single (some 0 : Option ℕ) 1 ∈
          (MvPolynomial.X (some 0) : PolyOpt).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial]; simp
      obtain ⟨d, (⟨n, rfl⟩ | ⟨n, rfl⟩), hd⟩ := hmemI _ hsupp
      · have h1 := hd none; simp at h1
      · have h2 := hd (some n)
        by_cases hn0 : n = 0
        · subst hn0; simp at h2
        · simp [hn0] at h2
    have hrad_ne_top : ((⊥ : Submodule PolyOpt sharpSubmodule).colon {x0}).radical ≠ ⊤ := by
      rw [Ne, Ideal.radical_eq_top, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton,
        Submodule.mem_bot, one_smul]
      exact hx0_ne
    exact ⟨hmax.isPrime, x0,
      hmax.eq_of_le hrad_ne_top (idealOfVars_le_radical_colon_sharpSubmodule x0)⟩

/-- **Sharpness of Noetherianity for radical associated primes across essential extensions.**
Over `R = MvPolynomial (Option ℕ) ℚ`, let `I = (X none ^ (n + 1) * X (some n), X (some n) ^ 2)`,
`N = R ⧸ I`, and `M` be the `(X none)`-primary component of `N`. Then `M` is essential in `N`,
`p = (X (some n))` is prime with `p = ((⊥ : Submodule R N).colon {1}).radical`, yet no `x : M` has
`p = ((⊥ : Submodule R M).colon {x}).radical`, and `associatedPrimes R M = {m} ⊂
associatedPrimes R N` where `m = Ideal.span (Set.range MvPolynomial.X)`. -/
theorem TauCeti.IsEssential.sharpness_associatedPrimes_mvPolynomial_option :
    let I : Ideal (MvPolynomial (Option ℕ) ℚ) := Ideal.span
      ({(MvPolynomial.X (none : Option ℕ) : MvPolynomial (Option ℕ) ℚ) ^ (n + 1) *
          MvPolynomial.X (some n) | n : ℕ} ∪
        {(MvPolynomial.X (some n : Option ℕ) : MvPolynomial (Option ℕ) ℚ) ^ 2 | n : ℕ})
    let p : Ideal (MvPolynomial (Option ℕ) ℚ) :=
      Ideal.span {(MvPolynomial.X (some n : Option ℕ) : MvPolynomial (Option ℕ) ℚ) | n : ℕ}
    let m : Ideal (MvPolynomial (Option ℕ) ℚ) :=
      Ideal.span (Set.range (MvPolynomial.X : Option ℕ → MvPolynomial (Option ℕ) ℚ))
    let N := MvPolynomial (Option ℕ) ℚ ⧸ I
    let M := (Ideal.span
      {(MvPolynomial.X (none : Option ℕ) : MvPolynomial (Option ℕ) ℚ)}).primaryComponent N
    TauCeti.IsEssential M ∧ p.IsPrime ∧
      p = ((⊥ : Submodule (MvPolynomial (Option ℕ) ℚ) N).colon {(1 : N)}).radical ∧
      (¬ ∃ x : M, p = ((⊥ : Submodule (MvPolynomial (Option ℕ) ℚ) M).colon {x}).radical) ∧
      associatedPrimes (MvPolynomial (Option ℕ) ℚ) M = {m} ∧
      associatedPrimes (MvPolynomial (Option ℕ) ℚ) M ⊂
        associatedPrimes (MvPolynomial (Option ℕ) ℚ) N := by
  dsimp only
  change TauCeti.IsEssential sharpSubmodule ∧ sharpPrime.IsPrime ∧ sharpPrime = _ ∧
    (¬ ∃ x, sharpPrime = _) ∧ associatedPrimes PolyOpt sharpSubmodule =
      {MvPolynomial.idealOfVars (Option ℕ) ℚ} ∧
    associatedPrimes PolyOpt sharpSubmodule ⊂ associatedPrimes PolyOpt _
  have hp_not_mem : sharpPrime ∉ associatedPrimes PolyOpt sharpSubmodule := by
    rw [associatedPrimes_sharpSubmodule, Set.mem_singleton_iff]
    exact fun heq ↦ X_none_notMem_sharpPrime (heq ▸ Ideal.subset_span ⟨none, rfl⟩)
  refine ⟨isEssential_sharpSubmodule, isPrime_sharpPrime, sharpPrime_eq_radical_colon_one,
    fun ⟨x, hx⟩ ↦ hp_not_mem ⟨isPrime_sharpPrime, x, hx⟩, associatedPrimes_sharpSubmodule, ?_⟩
  exact (Set.ssubset_iff_of_subset
    (associatedPrimes.subset_of_injective sharpSubmodule.injective_subtype)).mpr
    ⟨sharpPrime, ⟨isPrime_sharpPrime, 1, sharpPrime_eq_radical_colon_one⟩, hp_not_mem⟩

/-- **Non-invariance of `associatedPrimes` without `[IsNoetherianRing R]`.** There exist a
commutative ring `R`, `R`-modules `M` and `N`, and an injective `R`-linear map `f : M →ₗ[R] N`
with essential range such that `associatedPrimes R M ⊂ associatedPrimes R N`. -/
theorem TauCeti.IsEssential.exists_associatedPrimes_ssubset :
    ∃ (R : Type) (_ : CommRing R) (M N : Type) (_ : AddCommGroup M) (_ : Module R M)
      (_ : AddCommGroup N) (_ : Module R N) (f : M →ₗ[R] N),
        Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f) ∧
          associatedPrimes R M ⊂ associatedPrimes R N := by
  have h := TauCeti.IsEssential.sharpness_associatedPrimes_mvPolynomial_option
  dsimp only at h
  refine ⟨PolyOpt, inferInstance, sharpSubmodule, PolyOpt ⧸ sharpIdeal, inferInstance,
    inferInstance, inferInstance, inferInstance, sharpSubmodule.subtype,
    sharpSubmodule.injective_subtype, ?_, h.2.2.2.2.2⟩
  rw [Submodule.range_subtype]; exact h.1

end AssociatedPrimesSharpness

/-! ### Section 3: Matlis's Classification and Coproduct Decomposition -/

section MatlisStructure

namespace Module

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

section IndecomposableClassification

variable {E : Type v} [AddCommGroup E] [Module R E] [Injective R E]

/-- Every uniform injective module `E` over a commutative Noetherian ring `R` is an injective
envelope of `R ⧸ p` for some prime ideal `p` of `R`. -/
theorem Injective.exists_isInjectiveEnvelope_quotient_prime_of_isUniform [IsUniform R E] :
    ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] E, TauCeti.IsInjectiveEnvelope f := by
  have : Nontrivial E := IsUniform.nontrivial (R := R) (M := E)
  obtain ⟨p, hpAssoc⟩ := associatedPrimes.nonempty R E
  obtain ⟨hp, f, hf_inj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p E).mp hpAssoc
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
  obtain ⟨x, hx0⟩ := exists_ne (0 : R ⧸ p)
  have hrange_ne : LinearMap.range f ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨f x, ⟨x, rfl⟩, fun hfx ↦ hx0 (hf_inj (hfx.trans f.map_zero.symm))⟩
  exact ⟨p, hp, f, ‹_›, hf_inj, IsUniform.isEssential_of_ne_bot hrange_ne⟩

variable (R E) in
/-- **Matlis's classification of indecomposable injective modules (`List.TFAE`).** For an injective
module `E` over a commutative Noetherian ring `R`, `E` is indecomposable iff `E` is uniform iff
`Module.End R E` is local iff `E` is an injective envelope of `R ⧸ p` for some prime ideal `p`. -/
theorem Injective.indecomposable_tfae :
    List.TFAE
      [TauCeti.IsIndecomposableModule R E, IsUniform R E, IsLocalRing (Module.End R E),
       ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] E, TauCeti.IsInjectiveEnvelope f] := by
  tfae_have 1 ↔ 2 := Injective.isIndecomposableModule_iff_isUniform
  tfae_have 2 ↔ 3 := Injective.isUniform_iff_isLocalRing_end
  tfae_have 2 → 4 := fun _ ↦ Injective.exists_isInjectiveEnvelope_quotient_prime_of_isUniform
  tfae_have 4 → 2 := fun ⟨_, hp, _, hf⟩ ↦ @TauCeti.IsInjectiveEnvelope.isUniform_quotient_prime
    R _ _ hp E _ _ _ hf
  tfae_finish

/-- An injective module over a commutative Noetherian ring is indecomposable iff it is an injective
envelope of `R ⧸ p` for some prime ideal `p`. -/
theorem Injective.isIndecomposableModule_iff_exists_isInjectiveEnvelope :
    TauCeti.IsIndecomposableModule R E ↔
      ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] E, TauCeti.IsInjectiveEnvelope f :=
  (Injective.indecomposable_tfae R E).out 1 4

/-- An injective module over a commutative Noetherian ring is uniform iff it is an injective
envelope of `R ⧸ p` for some prime ideal `p`. -/
theorem Injective.isUniform_iff_exists_isInjectiveEnvelope :
    IsUniform R E ↔
      ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] E, TauCeti.IsInjectiveEnvelope f :=
  (Injective.indecomposable_tfae R E).out 2 4

end IndecomposableClassification

section DirectSumDecomposition

variable {I : Type v} [AddCommGroup I] [Module R I] [Small.{v} R] [Injective R I]

private theorem sSupIndep_insert_of_disjoint {L : Type*} [CompleteLattice L] [IsModularLattice L]
    {S : Set L} {P : L} (hS : sSupIndep S) (hPS : P ∉ S) (hdisj : Disjoint P (sSup S)) :
    sSupIndep (insert P S) := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hxS
  · rwa [Set.insert_sdiff_self_of_notMem hPS]
  · have hne : x ≠ P := fun h ↦ hPS (h ▸ hxS)
    rw [Set.insert_sdiff_of_notMem _ hne.symm, sSup_insert, sup_comm]
    exact (hS hxS).disjoint_sup_right_of_disjoint_sup_left
      (hdisj.symm.mono_left (sup_le (le_sSup hxS) (sSup_le_sSup Set.sdiff_subset)))

/-- **Matlis direct-sum decomposition of arbitrary injective modules.** Over a commutative
Noetherian ring `R`, every injective `R`-module `I` is the internal direct sum of a set `S` of
indecomposable injective submodules of the form `E(R ⧸ p)`. -/
theorem Injective.exists_isInternal_isIndecomposableModule :
    ∃ S : Set (Submodule R I),
      DirectSum.IsInternal (Subtype.val : S → Submodule R I) ∧
        ∀ P : S, Injective R P ∧ TauCeti.IsIndecomposableModule R P ∧
          ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] P, TauCeti.IsInjectiveEnvelope f := by
  classical
  let fam : Set (Set (Submodule R I)) :=
    {S | sSupIndep S ∧ ∀ P ∈ S, Injective R P ∧ IsUniform R P}
  obtain ⟨S, hmax⟩ := zorn_subset fam fun c hcF hc ↦
    ⟨⋃₀ c, ⟨iSupIndep_sUnion_of_directed hc.directedOn (fun s hs ↦ (hcF hs).1),
      fun P ⟨s, hs, hPs⟩ ↦ (hcF hs).2 P hPs⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  have hS_indep : iSupIndep (Subtype.val : S → Submodule R I) :=
    (sSupIndep_iff S).mp hmax.prop.1
  let M : Submodule R I := ⨆ P : S, (P : Submodule R I)
  have hM_eq_sSup : M = sSup S := iSup_subtype.trans sSup_eq_iSup.symm
  have : ∀ P : S, Injective R P := fun P ↦ (hmax.prop.2 P.val P.property).1
  have hInjM : Injective R M := hS_indep.moduleInjective_iSup
  obtain ⟨r, hr⟩ := hInjM.out M.subtype M.injective_subtype LinearMap.id
  simp only [LinearMap.id_apply] at hr
  let K : Submodule R I := LinearMap.ker r
  have hMK : IsCompl M K := LinearMap.isCompl_of_proj hr
  have hM_top : M = ⊤ := by
    by_contra hMne
    have hKne : K ≠ ⊥ := fun hK0 ↦ hMne (by simpa [hK0] using hMK.sup_eq_top)
    have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hKne
    let retK : I →ₗ[R] K := (LinearMap.id - M.subtype ∘ₗ r).codRestrict K fun x ↦ by
      rw [LinearMap.mem_ker]; change r (x - M.subtype (r x)) = 0; rw [map_sub, hr, sub_self]
    have : Injective R K := Injective.of_leftInverse inferInstance K.subtype retK fun k ↦ by
      ext; have hk0 : r k.val = 0 := k.property; simp [retK, hk0]
    obtain ⟨p, hpAssoc⟩ := associatedPrimes.nonempty R K
    obtain ⟨hp, j, hj_inj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p K).mp hpAssoc
    obtain ⟨P₀, _, hP₀_env⟩ := j.exists_isInjectiveEnvelope_submodule hj_inj
    let P : Submodule R I := P₀.map K.subtype
    let eP : P₀ ≃ₗ[R] P := Submodule.equivMapOfInjective K.subtype K.injective_subtype P₀
    have hInj_new : Injective R P :=
      (Baer.of_equiv eP (Baer.of_injective hP₀_env.moduleInjective)).injective
    have : Ideal.IsPrime p := hp
    have hUni_new : IsUniform R P := hP₀_env.isUniform_quotient_prime.of_linearEquiv eP
    have hPM_disj : Disjoint P M := hMK.symm.disjoint.mono_left (Submodule.map_subtype_le K P₀)
    have hPne : P ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hUni_new.nontrivial
    have hPS : P ∉ S := fun hmem ↦
      hPne (hPM_disj.eq_bot_of_le (le_iSup (Subtype.val : S → Submodule R I) ⟨P, hmem⟩))
    have hins_fam : insert P S ∈ fam :=
      ⟨sSupIndep_insert_of_disjoint hmax.prop.1 hPS (hM_eq_sSup ▸ hPM_disj), fun Q hQ ↦
        (Set.mem_insert_iff.mp hQ).elim (fun hQP ↦ hQP ▸ ⟨hInj_new, hUni_new⟩) (hmax.prop.2 Q)⟩
    exact hPS (hmax.eq_of_subset hins_fam (Set.subset_insert P S) ▸ Set.mem_insert P S)
  refine ⟨S, (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨hS_indep, hM_top⟩, fun P ↦ ?_⟩
  obtain ⟨hInj_P, hUni_P⟩ := hmax.prop.2 P.val P.property
  exact ⟨hInj_P, @IsUniform.isIndecomposableModule R P _ _ _ hUni_P,
    @Injective.exists_isInjectiveEnvelope_quotient_prime_of_isUniform R _ _ P _ _ hInj_P hUni_P⟩

/-- **External direct-sum form of Matlis's decomposition.** Every injective module `I` over a
commutative Noetherian ring `R` is linearly equivalent to `⨁ P : S, P` for indecomposable injective
submodules of the form `E(R ⧸ p)`. -/
theorem Injective.exists_directSum_linearEquiv :
    ∃ S : Set (Submodule R I),
      (∀ P : S, Injective R P ∧ TauCeti.IsIndecomposableModule R P ∧
        ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] P, TauCeti.IsInjectiveEnvelope f) ∧
        Nonempty ((⨁ P : S, (P : Submodule R I)) ≃ₗ[R] I) := by
  classical
  obtain ⟨S, hInt, hS⟩ := Injective.exists_isInternal_isIndecomposableModule (R := R) (I := I)
  exact ⟨S, hS, ⟨LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt⟩⟩

/-- **Indexed-envelope form of Matlis's decomposition.** Every injective module `I : Type v` over a
`v`-small commutative Noetherian ring `R` is linearly equivalent to `⨁ i, E i` (`ι : Type v`), where
each `E i` is an injective envelope of `R ⧸ p i` for a prime ideal `p i`. -/
theorem Injective.exists_family_isInjectiveEnvelope_directSum_linearEquiv :
    ∃ (ι : Type v) (p : ι → Ideal R) (_ : ∀ i, (p i).IsPrime) (E : ι → Type v)
      (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module R (E i))
      (f : ∀ i, (R ⧸ p i) →ₗ[R] E i),
        (∀ i, TauCeti.IsInjectiveEnvelope (f i)) ∧ Nonempty ((⨁ i, E i) ≃ₗ[R] I) := by
  obtain ⟨S, hS, ⟨e⟩⟩ := Injective.exists_directSum_linearEquiv (R := R) (I := I)
  choose p hp f hf using fun P : S ↦ (hS P).2.2
  exact ⟨S, p, hp, fun P ↦ (P : Submodule R I), inferInstance, inferInstance, f, hf, ⟨e⟩⟩

end DirectSumDecomposition

end Module

end MatlisStructure

/-! ### Section 4: Rational and Prüfer `2`-Group Witnesses over `ℤ` -/

namespace Module

section IntRatWitnesses

/-- Over `ℤ`, `Algebra.linearMap ℤ ℚ : ℤ →ₗ[ℤ] ℚ` is an injective envelope. -/
theorem isInjectiveEnvelope_algebraLinearMap_int_rat :
    TauCeti.IsInjectiveEnvelope (Algebra.linearMap ℤ ℚ) := by
  have hinj_mod : Injective ℤ ℚ := by
    refine (Baer.of_surjective_smul fun n hn q ↦ ?_).injective
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    exact ⟨q / (n : ℚ), by dsimp only; rw [zsmul_eq_mul, mul_div_cancel₀ _ hn']⟩
  refine ⟨hinj_mod, FaithfulSMul.algebraMap_injective ℤ ℚ,
    TauCeti.isEssential_iff_forall_exists_smul.mpr fun q hq0 ↦ ?_⟩
  have hden0 : (q.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  refine ⟨(q.den : ℤ), ⟨q.num, ?_⟩, ?_⟩
  · change (q.num : ℚ) = (q.den : ℤ) • q
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]; exact (Rat.mul_den_eq_num q).symm
  · rw [zsmul_eq_mul]; exact mul_ne_zero (Int.cast_ne_zero.mpr hden0) hq0

/-- `ℚ` is a uniform `ℤ`-module. -/
theorem isUniform_int_rat : IsUniform ℤ ℚ :=
  isInjectiveEnvelope_algebraLinearMap_int_rat.isUniform_iff.mp inferInstance

/-- `ℚ` is an indecomposable `ℤ`-module. -/
theorem isIndecomposableModule_int_rat : TauCeti.IsIndecomposableModule ℤ ℚ :=
  have : IsUniform ℤ ℚ := isUniform_int_rat
  IsUniform.isIndecomposableModule

/-- The unique associated prime of `ℚ` over `ℤ` is `(0)`. -/
theorem associatedPrimes_int_rat : associatedPrimes ℤ ℚ = {⊥} := by
  rw [← isInjectiveEnvelope_algebraLinearMap_int_rat.associatedPrimes_eq]
  have e : ℤ ≃ₗ[ℤ] (ℤ ⧸ (⊥ : Ideal ℤ)) := (Submodule.quotEquivOfEqBot (⊥ : Ideal ℤ) rfl).symm
  rw [LinearEquiv.AssociatedPrimes.eq e,
    associatedPrimes.eq_singleton_of_isPrimary (inferInstance : (⊥ : Ideal ℤ).IsPrime).isPrimary,
    (inferInstance : (⊥ : Ideal ℤ).IsPrime).radical]

/-- `ℚ` is not Artinian as a `ℤ`-module, witnessed by `n ↦ Submodule.span ℤ {(2 ^ n : ℚ)}`. -/
theorem not_isArtinian_int_rat : ¬ IsArtinian ℤ ℚ := by
  intro hArt
  let chain : ℕ → Submodule ℤ ℚ := fun n ↦ Submodule.span ℤ {((2 : ℚ) ^ n)}
  have hstrict : ∀ n : ℕ, chain (n + 1) < chain n := fun n ↦ by
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨2, by simp [zsmul_eq_mul, pow_succ']⟩
    · have hmem : ((2 : ℚ) ^ n) ∈ chain (n + 1) := heq ▸ Submodule.mem_span_singleton_self _
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
      have hpow : ((2 : ℚ) ^ n) ≠ 0 := by positivity
      have hk1 : (k : ℚ) * 2 = 1 := mul_right_cancel₀ hpow <| by
        calc (k : ℚ) * 2 * (2 : ℚ) ^ n
          _ = (k : ℚ) * (2 : ℚ) ^ (n + 1) := by rw [pow_succ']; ring
          _ = 1 * (2 : ℚ) ^ n := by rw [one_mul]; simpa [zsmul_eq_mul] using hk
      have hk_int : k * 2 = 1 := by exact_mod_cast hk1
      omega
  exact (RelEmbedding.natGT chain hstrict).not_wellFounded hArt

end IntRatWitnesses

section PruferTwoWitnesses

private abbrev QModZ : Type := ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)

private abbrev PruferTwo : Type := Ideal.primaryComponent QModZ (Ideal.span {(2 : ℤ)})

private lemma two_pow_smul_mk_div_pow (n : ℕ) :
    ((2 : ℤ) ^ n) • (Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n) : QModZ) = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨1, by simp [zsmul_eq_mul]⟩

private noncomputable def pruferGen (n : ℕ) : PruferTwo :=
  ⟨Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n), by
    have hmem : Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n) ∈
        Ideal.primaryComponent QModZ (Ideal.span (({2} : Finset ℤ) : Set ℤ)) :=
      (Ideal.mem_primaryComponent_span_iff _).mpr fun g hg ↦ by
        rw [Finset.mem_singleton] at hg; subst hg; exact ⟨n, two_pow_smul_mk_div_pow n⟩
    simpa using hmem⟩

private lemma two_pow_smul_pruferGen (n : ℕ) : ((2 : ℤ) ^ n) • pruferGen n = 0 :=
  Subtype.ext (two_pow_smul_mk_div_pow n)

private lemma two_smul_pruferGen_succ (n : ℕ) : (2 : ℤ) • pruferGen (n + 1) = pruferGen n := by
  ext
  change (2 : ℤ) • (Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) : QModZ) =
    Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n)
  rw [← Submodule.Quotient.mk_smul]; congr 1; rw [zsmul_eq_mul, pow_succ']; push_cast; ring

private lemma pow_smul_pruferGen_add (n k : ℕ) :
    ((2 : ℤ) ^ k) • pruferGen (n + k) = pruferGen n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ← add_assoc, two_smul_pruferGen_succ, ih]

private lemma pruferGen_one_ne_zero : pruferGen 1 ≠ 0 := fun h ↦ by
  have h0 : (Submodule.Quotient.mk ((1 : ℚ) / 2) : QModZ) = 0 := by
    simpa [pruferGen] using congrArg Subtype.val h
  obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
  have hk' : (2 : ℚ) * (k : ℚ) = 1 := by
    have : (k : ℚ) = 1 / 2 := by simpa using hk
    linarith
  have hk_int : 2 * k = 1 := by exact_mod_cast hk'
  omega

private lemma eq_zsmul_pruferGen_of_two_pow_smul_eq_zero {n : ℕ} {x : PruferTwo}
    (hx : ((2 : ℤ) ^ n) • x = 0) : ∃ m : ℤ, x = m • pruferGen n := by
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ x.val
  have hqn : ((2 : ℤ) ^ n) • (Submodule.Quotient.mk q : QModZ) = 0 :=
    hq ▸ congrArg Subtype.val hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hqn
  obtain ⟨m, hm⟩ := hqn
  have hq_eq : q = (m : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ n) := by
    have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
    have hm' : (m : ℚ) = ((2 : ℚ) ^ n) * q := by simpa [zsmul_eq_mul] using hm
    field_simp [h2] at hm' ⊢; linarith
  refine ⟨m, Subtype.ext ?_⟩
  change x.val = m • Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n)
  rw [← hq, ← Submodule.Quotient.mk_smul, hq_eq, zsmul_eq_mul]

private lemma exists_zsmul_pruferGen (x : PruferTwo) :
    ∃ (n : ℕ) (k : ℤ), x = k • pruferGen n := by
  have hx' : x.val ∈ Ideal.primaryComponent QModZ (Ideal.span (({2} : Finset ℤ) : Set ℤ)) := by simp
  obtain ⟨n, hn⟩ := (Ideal.mem_primaryComponent_span_iff {(2 : ℤ)}).mp hx' 2 (by simp)
  exact ⟨n, eq_zsmul_pruferGen_of_two_pow_smul_eq_zero (Subtype.ext hn)⟩

private lemma pruferGen_mem_span_of_not_two_pow_smul_eq_zero {n : ℕ} {x : PruferTwo}
    (hx_succ : ∃ k : ℤ, x = k • pruferGen (n + 1)) (hx_not : ((2 : ℤ) ^ n) • x ≠ 0) :
    pruferGen (n + 1) ∈ Submodule.span ℤ {x} := by
  obtain ⟨k, rfl⟩ := hx_succ
  have hk_odd : ¬ (2 : ℤ) ∣ k := by
    rintro ⟨l, rfl⟩; refine hx_not ?_
    calc ((2 : ℤ) ^ n) • ((2 * l) • pruferGen (n + 1))
      _ = l • (((2 : ℤ) ^ (n + 1)) • pruferGen (n + 1)) := by
          rw [smul_smul, smul_smul, pow_succ]; congr 1; ring
      _ = 0 := by rw [two_pow_smul_pruferGen, smul_zero]
  have hcop2 : IsCoprime k (2 : ℤ) := ⟨1, -(k / 2), by omega⟩
  obtain ⟨u, v, huv⟩ := hcop2.pow_right (n := n + 1)
  refine Submodule.mem_span_singleton.mpr ⟨u, ?_⟩
  calc u • (k • pruferGen (n + 1))
    _ = (u * k) • pruferGen (n + 1) + v • (((2 : ℤ) ^ (n + 1)) • pruferGen (n + 1)) := by
        rw [two_pow_smul_pruferGen, smul_zero, add_zero, mul_smul]
    _ = (u * k + v * (2 : ℤ) ^ (n + 1)) • pruferGen (n + 1) := by rw [← mul_smul, ← add_smul]
    _ = pruferGen (n + 1) := by rw [huv, one_smul]

private lemma exists_min_torsion_pruferTwo (x : PruferTwo) (hx0 : x ≠ 0) :
    ∃ m : ℕ, (∃ k : ℤ, x = k • pruferGen (m + 1)) ∧ ((2 : ℤ) ^ m) • x ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ((2 : ℤ) ^ n) • x = 0 := by
    obtain ⟨n, k, rfl⟩ := exists_zsmul_pruferGen x
    exact ⟨n, by rw [smul_comm, two_pow_smul_pruferGen, smul_zero]⟩
  have hn_spec := Nat.find_spec hex
  rcases hfind : Nat.find hex with _ | m
  · rw [hfind, pow_zero, one_smul] at hn_spec; exact False.elim (hx0 hn_spec)
  · rw [hfind] at hn_spec
    exact ⟨m, eq_zsmul_pruferGen_of_two_pow_smul_eq_zero hn_spec,
      Nat.find_min hex (hfind ▸ Nat.lt_succ_self m)⟩

/-- The `(2)`-primary component of `ℚ ⧸ ℤ` (the Prüfer `2`-group) is an injective envelope of
`ℤ ⧸ Ideal.span {(2 : ℤ)}`. -/
theorem exists_isInjectiveEnvelope_pruferTwo :
    ∃ f : (ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ]
        (Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)),
      TauCeti.IsInjectiveEnvelope f := by
  let g : ℤ →ₗ[ℤ] PruferTwo := LinearMap.toSpanSingleton ℤ _ (pruferGen 1)
  have hker : LinearMap.ker g = Ideal.span {(2 : ℤ)} := by
    ext k
    simp only [LinearMap.mem_ker, g, LinearMap.toSpanSingleton_apply, Ideal.mem_span_singleton]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · have hk0 : (Submodule.Quotient.mk ((k : ℚ) * ((1 : ℚ) / 2)) : QModZ) = 0 := by
        simpa [pruferGen, ← Submodule.Quotient.mk_smul, zsmul_eq_mul] using congrArg Subtype.val hk
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp hk0
      have hm' : (k : ℚ) = 2 * (m : ℚ) := by
        have : (m : ℚ) = (k : ℚ) * (1 / 2) := by simpa using hm
        linarith
      exact ⟨m, by exact_mod_cast hm'⟩
    · rintro ⟨m, rfl⟩
      rw [mul_comm, mul_smul, two_smul_pruferGen_succ 0,
        show pruferGen 0 = 0 from by simpa using two_pow_smul_pruferGen 0, smul_zero]
  let f := (Ideal.span {(2 : ℤ)}).liftQ g hker.ge
  have hf_inj := LinearMap.ker_eq_bot.mp ((Ideal.span {(2 : ℤ)}).ker_liftQ_eq_bot' g hker.symm)
  refine ⟨f, inferInstance, hf_inj, TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx0 ↦ ?_⟩
  obtain ⟨m, hx_succ, hm_not⟩ := exists_min_torsion_pruferTwo x hx0
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
    (pruferGen_mem_span_of_not_two_pow_smul_eq_zero hx_succ hm_not)
  have hsmul1 : ((2 : ℤ) ^ m * u) • x = pruferGen 1 := by
    rw [mul_smul, hu, show m + 1 = 1 + m by omega, pow_smul_pruferGen_add 1 m]
  refine ⟨(2 : ℤ) ^ m * u, ⟨Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1, ?_⟩,
    hsmul1 ▸ pruferGen_one_ne_zero⟩
  rw [hsmul1]
  change (Ideal.span {(2 : ℤ)}).liftQ g hker.ge (Submodule.Quotient.mk 1) = pruferGen 1
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- The Prüfer `2`-group `(2)`-primary component of `ℚ ⧸ ℤ` is a uniform `ℤ`-module. -/
theorem isUniform_pruferTwo :
    IsUniform ℤ
      ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two
  exact exists_isInjectiveEnvelope_pruferTwo.choose_spec.isUniform_quotient_prime

/-- The Prüfer `2`-group `(2)`-primary component of `ℚ ⧸ ℤ` is an indecomposable injective
`ℤ`-module. -/
theorem isIndecomposableModule_pruferTwo :
    TauCeti.IsIndecomposableModule ℤ
      ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) ∧
    Injective ℤ
      ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) :=
  have : IsUniform ℤ PruferTwo := isUniform_pruferTwo
  ⟨IsUniform.isIndecomposableModule, inferInstance⟩

/-- The unique associated prime of the `(2)`-primary component of `ℚ ⧸ ℤ` is `Ideal.span {2}`. -/
theorem associatedPrimes_pruferTwo :
    associatedPrimes ℤ
      ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) =
      {Ideal.span {(2 : ℤ)}} := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two
  exact exists_isInjectiveEnvelope_pruferTwo.choose_spec.associatedPrimes_quotient_prime

/-- The Prüfer `2`-group `(2)`-primary component of `ℚ ⧸ ℤ` is an Artinian `ℤ`-module: every
proper submodule equals the cyclic submodule `Submodule.span ℤ {pruferGen K}` for some `K : ℕ`. -/
theorem isArtinian_pruferTwo :
    IsArtinian ℤ
      ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) := by
  classical
  let C : ℕ → Submodule ℤ PruferTwo := fun k ↦ Submodule.span ℤ {pruferGen k}
  have hC_mono : Monotone C := fun j k hjk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨(2 : ℤ) ^ d, pow_smul_pruferGen_add j d⟩
  have heq_C : ∀ N : Submodule ℤ PruferTwo, N ≠ ⊤ → ∃ K : ℕ, N = C K := fun N hNtop ↦ by
    have hexK : ∃ K : ℕ, pruferGen (K + 1) ∉ N := by
      by_contra! hall
      refine hNtop (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
      obtain ⟨n, k, rfl⟩ := exists_zsmul_pruferGen x
      rcases n with _ | n
      · simp [show pruferGen 0 = 0 from by simpa using two_pow_smul_pruferGen 0]
      · exact N.smul_mem k (hall n)
    have hK : pruferGen (Nat.find hexK + 1) ∉ N := Nat.find_spec hexK
    refine ⟨Nat.find hexK, le_antisymm (fun x hxN ↦ ?_) ?_⟩
    · have hkill : ((2 : ℤ) ^ Nat.find hexK) • x = 0 := by
        by_contra hx0
        obtain ⟨m, hx_succ, hm_not⟩ :=
          exists_min_torsion_pruferTwo x fun h ↦ hx0 (by rw [h, smul_zero])
        have hKm : Nat.find hexK ≤ m := by
          by_contra hlt
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ Nat.find hexK by omega)
          obtain ⟨k, rfl⟩ := hx_succ
          exact hx0 (by rw [hd, pow_add, mul_comm, mul_smul, smul_comm ((2 : ℤ) ^ (m + 1)),
            two_pow_smul_pruferGen, smul_zero, smul_zero])
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hKm
        have hgen_m : pruferGen (m + 1) ∈ N := Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr hxN)
          (pruferGen_mem_span_of_not_two_pow_smul_eq_zero hx_succ hm_not)
        exact hK ((show pruferGen (Nat.find hexK + 1) = ((2 : ℤ) ^ d) • pruferGen (m + 1) by
          rw [show m + 1 = (Nat.find hexK + 1) + d by omega, pow_smul_pruferGen_add]) ▸
          N.smul_mem _ hgen_m)
      obtain ⟨m, rfl⟩ := eq_zsmul_pruferGen_of_two_pow_smul_eq_zero hkill
      exact Submodule.mem_span_singleton.mpr ⟨m, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      rcases hK0 : Nat.find hexK with _ | k
      · simp [show pruferGen 0 = 0 from by simpa using two_pow_smul_pruferGen 0]
      · exact of_not_not (Nat.find_min hexK (hK0 ▸ Nat.lt_succ_self k))
  refine WellFounded.wellFounded_iff_has_min.mpr fun T ⟨N₀, hN₀⟩ ↦ ?_
  by_cases hall_top : ∀ N ∈ T, N = ⊤
  · exact ⟨N₀, hN₀, fun M hMT hlt ↦ hlt.ne' (by rw [hall_top N₀ hN₀, hall_top M hMT])⟩
  push Not at hall_top
  obtain ⟨N₁, hN₁T, hN₁ne⟩ := hall_top
  let S : Set ℕ := {k | ∃ N ∈ T, N ≠ ⊤ ∧ N = C k}
  obtain ⟨k₁, hk₁⟩ := heq_C N₁ hN₁ne
  obtain ⟨k₀, ⟨M₀, hM₀T, _, hM₀eq⟩, hk₀_min⟩ :=
    wellFounded_lt.has_min S ⟨k₁, N₁, hN₁T, hN₁ne, hk₁⟩
  refine ⟨M₀, hM₀T, fun M hMT hMM₀ ↦ ?_⟩
  obtain ⟨k, hk⟩ := heq_C M (ne_top_of_lt hMM₀)
  exact hk₀_min k ⟨M, hMT, ne_top_of_lt hMM₀, hk⟩
    (lt_of_not_ge fun hle ↦ not_le_of_gt hMM₀ (hM₀eq ▸ hk ▸ hC_mono hle))

end PruferTwoWitnesses

end Module
