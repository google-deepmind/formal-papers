module

public import Mathlib.RingTheory.Spectrum.Maximal.Topology

import PaperLib.RingTheory.AdicCompletion.Semilocal
import PaperLib.RingTheory.SimpleRing.Primitive
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Ideal.Quotient.Semilocal

/-!
# Semilocal Commutative Rings, Prime Avoidance, and Chinese Remainder Splitting

This module develops the structural, spectral, and radical theory of semilocal commutative rings
(modeled canonically via `Finite (MaximalSpectrum R)` and `{M: Ideal R | M.IsMaximal}.Finite`):

1. **Finite-infimum prime avoidance and strict superprime containment
**: over any commutative semiring `R`, a prime ideal
   `P` contains the infimum `sInf S` of a finite family `S` of ideals if and only if `Q ≤ P` for
   some `Q ∈ S` (`Ideal.sInf_le_isPrime_iff_of_finite`, holding unconditionally even when `S = ∅`);
   consequently `P < sInf S` whenever `P < Q` for all `Q ∈ S` (`Ideal.IsPrime.lt_sInf_of_finite`).
   When `Ring.KrullDimLE 1 R` and `Finite (MaximalSpectrum R)`, every prime ideal `P` is strictly
   contained in the intersection of all primes strictly above `P`
   (`Ideal.IsPrime.lt_sInf_strictSuperprimes_of_finite_maximalSpectrum`).
2. **Permanence of finite maximal spectra and function-ring products
**: stability of `Finite (MaximalSpectrum R)` under
   surjective ring homomorphisms, quotients, ring equivalences, binary products (via the Zariski
   coproduct homeomorphism `MaximalSpectrum.homeomorphSumProd`), and finite indexed products
   (`MaximalSpectrum.instFinitePi`); zero-dimensionality of arbitrary field-valued function rings
   `ι → K` (`Ring.krullDimLE_zero_pi_field`), coordinate evaluation maximal ideals
   (`MaximalSpectrum.evalKerMaximal`), and the sharp characterization
   `Finite (MaximalSpectrum (ι → K)) ↔ Finite ι` (`MaximalSpectrum.finite_pi_field_iff`).
3. **Chinese Remainder splitting and the Bass–Lam theorem**:
   for any semilocal commutative ring `R`, `R ⧸ Ring.jacobson R` splits via the Chinese Remainder
   isomorphism `MaximalSpectrum.quotientJacobsonEquivPi` into the finite product of residue fields
   `∀ m: MaximalSpectrum R, R ⧸ m.asIdeal`, making `R ⧸ Ring.jacobson R` reduced, Artinian, and
   semisimple; conversely, via `TauCeti`'s `Ideal.finite_setOfPred_isMaximal_and_le`,
   `Finite (MaximalSpectrum R) ↔ IsArtinianRing (R ⧸ Ring.jacobson R)`
   (`MaximalSpectrum.finite_iff_isArtinianRing_quotient_jacobson` and
   `MaximalSpectrum.semilocal_tfae`).
4. **One-dimensional integral domains**: over any integral domain
   `R` that is not a field, `Finite (MaximalSpectrum R)` forces `Ring.jacobson R ≠ ⊥`
   (`Ring.jacobson_ne_bot_of_finite_maximalSpectrum`); when `Ring.KrullDimLE 1 R` and
   `Ring.jacobson R ≠ ⊥`, every maximal ideal is a minimal prime of `Ring.jacobson R`
   (`Ideal.IsMaximal.mem_minimalPrimes_jacobson_of_ne_bot`), yielding over a Noetherian domain
   the converse `MaximalSpectrum.finite_of_jacobson_ne_bot`, the sharp equivalence
   `MaximalSpectrum.finite_iff_jacobson_ne_bot`, and the four-way equivalence
   `MaximalSpectrum.semilocal_krullDimLE_one_tfae`.
5. **Domain-authentic `[Nontrivial]` witnesses**: the non-local
   semilocal ring `ℚ × ℚ` (`Nat.card (MaximalSpectrum (ℚ × ℚ)) = 2`, `¬ IsLocalRing (ℚ × ℚ)`),
   infinite maximal spectra on `ℤ` (`Int.instInfiniteMaximalSpectrum`) and `ℕ → ℚ`, and
   existential `[Nontrivial]` witnesses.

## Main declarations

* `Ideal.sInf_le_isPrime_iff_of_finite`, `Ideal.IsPrime.lt_sInf_of_finite`,
  `Ideal.IsPrime.ne_sInf_of_finite`, `Ideal.iInf_le_isPrime_iff_of_finite`,
  `Ideal.IsPrime.lt_iInf_of_finite`, `Ideal.IsPrime.isMaximal_of_lt_of_krullDimLE_one`,
  `Ideal.IsPrime.lt_sInf_strictSuperprimes_of_finite_maximalSpectrum`.
* `MaximalSpectrum.setOf_isMaximal_finite_iff`, `MaximalSpectrum.setOf_isMaximal_infinite_iff`,
  `Ideal.isMaximal_prod_top_iff`, `Ideal.isMaximal_top_prod_iff`,
  `MaximalSpectrum.finite_of_surjective`, `MaximalSpectrum.instFiniteQuotient`,
  `MaximalSpectrum.finite_iff_of_ringEquiv`, `MaximalSpectrum.equivSumProd`,
  `MaximalSpectrum.homeomorphSumProd`, `MaximalSpectrum.instFiniteProd`,
  `MaximalSpectrum.finite_prod_iff`, `MaximalSpectrum.natCard_prod`,
  `MaximalSpectrum.instFinitePi`.
* `Ring.krullDimLE_zero_pi_field`, `MaximalSpectrum.evalKerMaximal`,
  `MaximalSpectrum.evalKerMaximal_injective`, `MaximalSpectrum.finite_pi_field_iff`,
  `MaximalSpectrum.instInfinitePiField`.
* `Ideal.jacobson_bot_eq_iInf_maximalSpectrum`,
  `MaximalSpectrum.quotientJacobsonEquivPi`, `Ring.instIsReducedQuotientJacobson`,
  `Ring.instIsArtinianRingQuotientJacobson`,
  `Ring.isSemisimpleRing_quotient_jacobson_of_finite_maximalSpectrum`,
  `MaximalSpectrum.finite_iff_isArtinianRing_quotient_jacobson`, `MaximalSpectrum.semilocal_tfae`.
* `Ring.bot_lt_jacobson_of_finite_maximalSpectrum`,
  `Ring.jacobson_ne_bot_of_finite_maximalSpectrum`,
  `Ideal.jacobson_bot_ne_bot_of_finite_maximalSpectrum`,
  `Ideal.IsMaximal.mem_minimalPrimes_jacobson_of_ne_bot`,
  `MaximalSpectrum.finite_of_jacobson_ne_bot`, `MaximalSpectrum.finite_iff_jacobson_ne_bot`,
  `MaximalSpectrum.infinite_iff_jacobson_eq_bot`, `MaximalSpectrum.semilocal_krullDimLE_one_tfae`.
* `MaximalSpectrum.natCard_rat_prod_rat`,
  `MaximalSpectrum.finite_and_not_isLocalRing_rat_prod_rat`, `Int.instInfiniteMaximalSpectrum`,
  `MaximalSpectrum.infinite_nat_arrow_rat`,
  `exists_nontrivial_finite_maximalSpectrum_not_isLocalRing`,
  `exists_nontrivial_infinite_maximalSpectrum`.
-/

@[expose] public section

open Function

/-! ### 1. Finite-Infimum Prime Avoidance and Strict Superprime Containment -/

namespace Ideal

section PrimeAvoidance

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring `R`, a prime ideal `P` contains the infimum `sInf S` of a finite
set `S` of ideals if and only if `P` contains at least one member `Q ∈ S` (including `S = ∅`,
where `sInf ∅ = ⊤ ≤ P` is false by `P.IsPrime.ne_top`). -/
theorem sInf_le_isPrime_iff_of_finite {P : Ideal R} (hP : P.IsPrime) {S : Set (Ideal R)}
    (hS : S.Finite) : sInf S ≤ P ↔ ∃ Q ∈ S, Q ≤ P := by
  rw [← hS.coe_toFinset, ← Finset.inf_id_eq_sInf, hP.inf_le']
  simp only [Finset.mem_coe, Set.Finite.mem_toFinset, id_eq]

/-- If `P` is a prime ideal of a commutative semiring `R` and `S` is a finite set of ideals of `R`
every member of which strictly contains `P`, then `P < sInf S` (unconditionally, including
`S = ∅`). -/
theorem IsPrime.lt_sInf_of_finite {P : Ideal R} (hP : P.IsPrime) {S : Set (Ideal R)}
    (hS : S.Finite) (hlt : ∀ Q ∈ S, P < Q) : P < sInf S :=
  lt_of_le_not_ge (le_sInf fun Q hQ ↦ (hlt Q hQ).le) fun hle ↦
    let ⟨Q, hQS, hQP⟩ := (sInf_le_isPrime_iff_of_finite hP hS).mp hle
    (hlt Q hQS).not_ge hQP

/-- If `P` is a prime ideal of a commutative semiring `R` and `S` is a finite set of ideals of `R`
every member of which strictly contains `P`, then `P ≠ sInf S`. -/
theorem IsPrime.ne_sInf_of_finite {P : Ideal R} (hP : P.IsPrime) {S : Set (Ideal R)}
    (hS : S.Finite) (hlt : ∀ Q ∈ S, P < Q) : P ≠ sInf S :=
  (hP.lt_sInf_of_finite hS hlt).ne

/-- Over a commutative semiring `R`, a prime ideal `P` contains a finite indexed infimum
`⨅ i, I i` of ideals if and only if `I i ≤ P` for some index `i`. -/
theorem iInf_le_isPrime_iff_of_finite {ι : Type*} [Finite ι] {P : Ideal R} (hP : P.IsPrime)
    (I : ι → Ideal R) : (⨅ i, I i) ≤ P ↔ ∃ i, I i ≤ P := by
  rw [← sInf_range, sInf_le_isPrime_iff_of_finite hP (Set.finite_range I), Set.exists_range_iff]

/-- Over a commutative semiring `R`, if `P` is prime and `P < I i` for every index `i` in a finite
type `ι`, then `P < ⨅ i, I i`. -/
theorem IsPrime.lt_iInf_of_finite {ι : Type*} [Finite ι] {P : Ideal R} (hP : P.IsPrime)
    {I : ι → Ideal R} (hlt : ∀ i, P < I i) : P < ⨅ i, I i := by
  rw [← sInf_range]
  exact hP.lt_sInf_of_finite (Set.finite_range I) <| by
    rintro _ ⟨i, rfl⟩
    exact hlt i

/-- In a commutative semiring `R` of Krull dimension at most `1`, any prime ideal `Q` strictly
containing a prime ideal `P` is maximal. -/
theorem IsPrime.isMaximal_of_lt_of_krullDimLE_one [Ring.KrullDimLE 1 R] {P Q : Ideal R}
    (hP : P.IsPrime) (hQ : Q.IsPrime) (hPQ : P < Q) : Q.IsMaximal := by
  rcases Ring.krullDimLE_one_iff.mp ‹_› Q hQ with hmin | hmax
  · rw [minimalPrimes_eq_minimals] at hmin
    exact False.elim (hPQ.not_ge (hmin.2 hP hPQ.le))
  · exact hmax

/-- In a semilocal commutative semiring `R` (`[Finite (MaximalSpectrum R)]`) of Krull dimension at
most `1`, every prime ideal `P` is strictly contained in the infimum of all prime ideals strictly
containing `P`. -/
theorem IsPrime.lt_sInf_strictSuperprimes_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)]
    [Ring.KrullDimLE 1 R] {P : Ideal R} (hP : P.IsPrime) :
    P < sInf {Q : Ideal R | Q.IsPrime ∧ P < Q} := by
  have hMaxFin : {M : Ideal R | M.IsMaximal}.Finite := by
    rw [← MaximalSpectrum.range_asIdeal]
    exact Set.finite_range MaximalSpectrum.asIdeal
  have hSub : {Q : Ideal R | Q.IsPrime ∧ P < Q} ⊆ {M : Ideal R | M.IsMaximal} :=
    fun _ ⟨hQ, hPQ⟩ ↦ hP.isMaximal_of_lt_of_krullDimLE_one hQ hPQ
  exact hP.lt_sInf_of_finite (hMaxFin.subset hSub) fun _ hQ ↦ hQ.2

end PrimeAvoidance

/-! ### 2. Permanence of Finite Maximal Spectra and Function-Ring Products -/

section ProdMaximal

variable {R S : Type*} [Semiring R] [Semiring S]

/-- In a binary product of semirings `R × S`, the ideal `P × S` is maximal if and only if `P` is a
maximal ideal of `R`. -/
@[simp, grind =]
theorem isMaximal_prod_top_iff {P : Ideal R} :
    (Ideal.prod P (⊤ : Ideal S)).IsMaximal ↔ P.IsMaximal := by
  refine ⟨fun h ↦ ⟨⟨fun hP ↦ h.ne_top (by rw [hP, prod_top_top]), fun I hPI ↦ ?_⟩⟩,
    fun h ↦ ⟨⟨fun htop ↦ h.ne_top (prod_eq_top_iff.mp htop).1, fun K hK ↦ ?_⟩⟩⟩
  · have hlt : Ideal.prod P (⊤ : Ideal S) < Ideal.prod I (⊤ : Ideal S) :=
      lt_of_le_of_ne (prod_mono_left hPI.le) fun heq ↦ hPI.ne (prod_inj.mp heq).1
    exact (prod_eq_top_iff.mp (h.out.2 _ hlt)).1
  · rw [ideal_prod_eq K] at hK ⊢
    have hJ : map (RingHom.snd R S) K = ⊤ :=
      top_unique fun s _ ↦ (hK.le (⟨P.zero_mem, Submodule.mem_top⟩ : (0, s) ∈ prod P ⊤)).2
    have hleI : P ≤ map (RingHom.fst R S) K :=
      fun p hp ↦ (hK.le (⟨hp, Submodule.mem_top⟩ : (p, (0 : S)) ∈ prod P ⊤)).1
    rw [hJ] at hK ⊢
    have hPI : P < map (RingHom.fst R S) K :=
      lt_of_le_of_ne hleI fun heq ↦ hK.ne (heq ▸ rfl)
    rw [h.out.2 _ hPI, prod_top_top]

/-- In a binary product of semirings `R × S`, the ideal `R × Q` is maximal if and only if `Q` is a
maximal ideal of `S`. -/
@[simp, grind =]
theorem isMaximal_top_prod_iff {Q : Ideal S} :
    (Ideal.prod (⊤ : Ideal R) Q).IsMaximal ↔ Q.IsMaximal := by
  refine ⟨fun h ↦ ⟨⟨fun hQ ↦ h.ne_top (by rw [hQ, prod_top_top]), fun J hQJ ↦ ?_⟩⟩,
    fun h ↦ ⟨⟨fun htop ↦ h.ne_top (prod_eq_top_iff.mp htop).2, fun K hK ↦ ?_⟩⟩⟩
  · have hlt : Ideal.prod (⊤ : Ideal R) Q < Ideal.prod (⊤ : Ideal R) J :=
      lt_of_le_of_ne (prod_mono_right hQJ.le) fun heq ↦ hQJ.ne (prod_inj.mp heq).2
    exact (prod_eq_top_iff.mp (h.out.2 _ hlt)).2
  · rw [ideal_prod_eq K] at hK ⊢
    have hI : map (RingHom.fst R S) K = ⊤ :=
      top_unique fun r _ ↦ (hK.le (⟨Submodule.mem_top, Q.zero_mem⟩ : (r, 0) ∈ prod ⊤ Q)).1
    have hleJ : Q ≤ map (RingHom.snd R S) K :=
      fun q hq ↦ (hK.le (⟨Submodule.mem_top, hq⟩ : ((0 : R), q) ∈ prod ⊤ Q)).2
    rw [hI] at hK ⊢
    have hQJ : Q < map (RingHom.snd R S) K :=
      lt_of_le_of_ne hleJ fun heq ↦ hK.ne (heq ▸ rfl)
    rw [h.out.2 _ hQJ, prod_top_top]

end ProdMaximal

end Ideal

namespace MaximalSpectrum

section CommSemiringPermanence

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Over a commutative semiring `R`, the set `{M : Ideal R | M.IsMaximal}` is finite if and only if
`MaximalSpectrum R` is finite. -/
@[simp, grind =]
theorem setOf_isMaximal_finite_iff :
    {M : Ideal R | M.IsMaximal}.Finite ↔ Finite (MaximalSpectrum R) :=
  Set.finite_coe_iff.symm.trans (equivSubtype R).symm.finite_iff

/-- Over a commutative semiring `R`, the set `{M : Ideal R | M.IsMaximal}` is infinite if and only
if `MaximalSpectrum R` is infinite. -/
theorem setOf_isMaximal_infinite_iff :
    {M : Ideal R | M.IsMaximal}.Infinite ↔ Infinite (MaximalSpectrum R) := by
  rw [Set.Infinite, setOf_isMaximal_finite_iff, not_finite_iff_infinite]

/-- A ring isomorphism `e : R ≃+* S` of commutative semirings preserves and reflects finiteness of
the maximal spectrum. -/
theorem finite_iff_of_ringEquiv (e : R ≃+* S) :
    Finite (MaximalSpectrum R) ↔ Finite (MaximalSpectrum S) :=
  Equiv.finite_iff
    { toFun := fun m ↦ ⟨m.asIdeal.comap e.symm.toRingHom, Ideal.comap_isMaximal_of_equiv e.symm⟩
      invFun := fun m ↦ ⟨m.asIdeal.comap e.toRingHom, Ideal.comap_isMaximal_of_equiv e⟩
      left_inv := fun m ↦ MaximalSpectrum.ext <| by
        simp only [Ideal.comap_comap, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.comap_id]
      right_inv := fun m ↦ MaximalSpectrum.ext <| by
        simp only [Ideal.comap_comap, RingEquiv.toRingHom_comp_symm_toRingHom, Ideal.comap_id] }

variable (R S) in
/-- Canonical bijection `MaximalSpectrum (R × S) ≃ MaximalSpectrum R ⊕ MaximalSpectrum S` over
commutative semirings `R` and `S`, sending `𝔪 × S` to `Sum.inl 𝔪` and `R × 𝔫` to `Sum.inr 𝔫`. -/
noncomputable def equivSumProd :
    MaximalSpectrum (R × S) ≃ MaximalSpectrum R ⊕ MaximalSpectrum S :=
  (Equiv.ofBijective
    (Sum.elim
      (fun x : MaximalSpectrum R ↦
        ⟨Ideal.prod x.asIdeal ⊤, Ideal.isMaximal_prod_top_iff.mpr x.isMaximal⟩)
      (fun y : MaximalSpectrum S ↦
        ⟨Ideal.prod ⊤ y.asIdeal, Ideal.isMaximal_top_prod_iff.mpr y.isMaximal⟩))
    ⟨by
      rintro (x | y) (x' | y') h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, MaximalSpectrum.mk.injEq, Ideal.prod_inj] at h
      · exact congrArg Sum.inl (MaximalSpectrum.ext h.1)
      · exact False.elim (x.isMaximal.ne_top h.1)
      · exact False.elim (y.isMaximal.ne_top h.2)
      · exact congrArg Sum.inr (MaximalSpectrum.ext h.2),
     fun z ↦ by
      rcases (Ideal.ideal_prod_prime z.asIdeal).mp z.isMaximal.isPrime with
        ⟨p, _, hp⟩ | ⟨q, _, hq⟩
      · exact ⟨Sum.inl ⟨p, Ideal.isMaximal_prod_top_iff.mp (hp ▸ z.isMaximal)⟩,
          MaximalSpectrum.ext hp.symm⟩
      · exact ⟨Sum.inr ⟨q, Ideal.isMaximal_top_prod_iff.mp (hq ▸ z.isMaximal)⟩,
          MaximalSpectrum.ext hq.symm⟩⟩).symm

/-- Underlying ideal of `(equivSumProd R S).symm (Sum.inl x)` is `x.asIdeal × S`. -/
@[simp, grind =] theorem equivSumProd_symm_inl_asIdeal (x : MaximalSpectrum R) :
    ((equivSumProd R S).symm (Sum.inl x)).asIdeal = Ideal.prod x.asIdeal ⊤ := rfl

/-- Underlying ideal of `(equivSumProd R S).symm (Sum.inr y)` is `R × y.asIdeal`. -/
@[simp, grind =] theorem equivSumProd_symm_inr_asIdeal (y : MaximalSpectrum S) :
    ((equivSumProd R S).symm (Sum.inr y)).asIdeal = Ideal.prod ⊤ y.asIdeal := rfl

/-- Binary product of semilocal commutative semirings has finite maximal spectrum. -/
instance instFiniteProd [Finite (MaximalSpectrum R)] [Finite (MaximalSpectrum S)] :
    Finite (MaximalSpectrum (R × S)) :=
  Finite.of_equiv _ (equivSumProd R S).symm

/-- `MaximalSpectrum (R × S)` is finite if and only if both `MaximalSpectrum R` and
`MaximalSpectrum S` are finite. -/
@[simp, grind =]
theorem finite_prod_iff :
    Finite (MaximalSpectrum (R × S)) ↔
      Finite (MaximalSpectrum R) ∧ Finite (MaximalSpectrum S) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have : Finite (MaximalSpectrum R ⊕ MaximalSpectrum S) :=
    (equivSumProd R S).finite_iff.mp inferInstance
  exact ⟨Finite.of_injective (Sum.inl (β := MaximalSpectrum S)) Sum.inl_injective,
    Finite.of_injective (Sum.inr (α := MaximalSpectrum R)) Sum.inr_injective⟩

variable (R S) in
/-- Over semilocal commutative semirings `R` and `S`, the cardinality of
`MaximalSpectrum (R × S)` is the sum of the cardinalities of `MaximalSpectrum R` and
`MaximalSpectrum S`. -/
theorem natCard_prod [Finite (MaximalSpectrum R)] [Finite (MaximalSpectrum S)] :
    Nat.card (MaximalSpectrum (R × S)) =
      Nat.card (MaximalSpectrum R) + Nat.card (MaximalSpectrum S) := by
  rw [Nat.card_congr (equivSumProd R S), Nat.card_sum]

/-- A finite indexed product `∀ i, R i` of semilocal commutative semirings has finite maximal
spectrum. -/
instance instFinitePi {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, CommSemiring (R i)]
    [∀ i, Finite (MaximalSpectrum (R i))] : Finite (MaximalSpectrum (∀ i, R i)) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have : ∀ a, Finite (MaximalSpectrum (R (e a))) := fun _ ↦ inferInstance
    exact (finite_iff_of_ringEquiv (RingEquiv.piCongrLeft' R e.symm)).mpr ih
  | h_empty =>
    have : IsEmpty (MaximalSpectrum (∀ i : PEmpty, R i)) :=
      ⟨fun m ↦ m.isMaximal.ne_top (Subsingleton.elim m.asIdeal ⊤)⟩
    infer_instance
  | h_option ih =>
    have : Finite (MaximalSpectrum (∀ i, R (some i))) := ih
    exact (finite_iff_of_ringEquiv RingEquiv.piOptionEquivProd).mpr inferInstance

end CommSemiringPermanence

section CommRingPermanence

variable {R S : Type*} [CommRing R] [CommRing S]

/-- If `R` has finite maximal spectrum and `f : R →+* S` is a surjective homomorphism of
commutative rings, then `S` has finite maximal spectrum. -/
theorem finite_of_surjective [Finite (MaximalSpectrum R)] (f : R →+* S)
    (hf : Function.Surjective f) : Finite (MaximalSpectrum S) :=
  Finite.of_injective
    (fun m : MaximalSpectrum S ↦ ⟨m.asIdeal.comap f, Ideal.comap_isMaximal_of_surjective f hf⟩)
    fun m₁ m₂ h ↦ MaximalSpectrum.ext <|
      Ideal.comap_injective_of_surjective f hf
        (show m₁.asIdeal.comap f = m₂.asIdeal.comap f from congrArg asIdeal h)

/-- Every quotient `R ⧸ I` of a semilocal commutative ring `R` has finite maximal spectrum. -/
instance instFiniteQuotient [Finite (MaximalSpectrum R)] (I : Ideal R) :
    Finite (MaximalSpectrum (R ⧸ I)) :=
  finite_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

variable (R S) in
/-- Canonical Zariski homeomorphism
`MaximalSpectrum (R × S) ≃ₜ MaximalSpectrum R ⊕ MaximalSpectrum S` for commutative rings `R` and
`S`, sending `𝔪 × S` to `Sum.inl 𝔪` and `R × 𝔫` to `Sum.inr 𝔫`. -/
noncomputable def homeomorphSumProd :
    MaximalSpectrum (R × S) ≃ₜ MaximalSpectrum R ⊕ MaximalSpectrum S := by
  refine ((equivSumProd R S).symm.toHomeomorphOfIsInducing ?_).symm
  have hind_toPrime : Topology.IsInducing (toPrimeSpectrum (R := R × S)) := ⟨rfl⟩
  refine hind_toPrime.of_comp_iff.mp ?_
  have hcomp : toPrimeSpectrum ∘ (equivSumProd R S).symm =
      (PrimeSpectrum.primeSpectrumProdHomeo (R := R) (S := S)).symm ∘
        Sum.map (toPrimeSpectrum (R := R)) (toPrimeSpectrum (R := S)) := by
    ext z : 1
    rcases z with x | y
    · exact PrimeSpectrum.ext
        (PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal x.toPrimeSpectrum).symm
    · exact PrimeSpectrum.ext
        (PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal y.toPrimeSpectrum).symm
  rw [hcomp]
  refine (PrimeSpectrum.primeSpectrumProdHomeo (R := R) (S := S)).symm.isInducing.comp ⟨?_⟩
  refine TopologicalSpace.ext_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, fun ⟨w, hw, hsw⟩ ↦ ?_⟩
  · rw [isOpen_sum_iff] at hs
    obtain ⟨u, hu, hfu⟩ := (⟨rfl⟩ : Topology.IsInducing (toPrimeSpectrum (R := R))).isOpen_iff.mp
      hs.1
    obtain ⟨v, hv, hgv⟩ := (⟨rfl⟩ : Topology.IsInducing (toPrimeSpectrum (R := S))).isOpen_iff.mp
      hs.2
    refine ⟨Sum.inl '' u ∪ Sum.inr '' v,
      (isOpenMap_inl u hu).union (isOpenMap_inr v hv), ?_⟩
    ext z
    rcases z with x | y
    · simp only [Set.mem_preimage, Sum.map_inl, Set.mem_union, Set.mem_image, Sum.inl.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      exact Set.ext_iff.mp hfu x
    · simp only [Set.mem_preimage, Sum.map_inr, Set.mem_union, Set.mem_image, reduceCtorEq,
        and_false, exists_false, Sum.inr.injEq, exists_eq_right, false_or]
      exact Set.ext_iff.mp hgv y
  · rw [← hsw]
    exact hw.preimage (toPrimeSpectrum_continuous.sumMap toPrimeSpectrum_continuous)

variable (R S) in
/-- The underlying equivalence of `homeomorphSumProd R S` is `equivSumProd R S`. -/
@[simp, grind =] theorem homeomorphSumProd_toEquiv :
    (homeomorphSumProd R S).toEquiv = equivSumProd R S := rfl

/-- Underlying ideal of `(homeomorphSumProd R S).symm (Sum.inl x)` is `x.asIdeal × S`. -/
@[simp, grind =] theorem homeomorphSumProd_symm_inl_asIdeal (x : MaximalSpectrum R) :
    ((homeomorphSumProd R S).symm (Sum.inl x)).asIdeal = Ideal.prod x.asIdeal ⊤ := rfl

/-- Underlying ideal of `(homeomorphSumProd R S).symm (Sum.inr y)` is `R × y.asIdeal`. -/
@[simp, grind =] theorem homeomorphSumProd_symm_inr_asIdeal (y : MaximalSpectrum S) :
    ((homeomorphSumProd R S).symm (Sum.inr y)).asIdeal = Ideal.prod ⊤ y.asIdeal := rfl

/-- Characterization of points mapped to `Sum.inl x` under `homeomorphSumProd R S`. -/
theorem homeomorphSumProd_apply_eq_inl_iff {z : MaximalSpectrum (R × S)} {x : MaximalSpectrum R} :
    homeomorphSumProd R S z = Sum.inl x ↔ z.asIdeal = Ideal.prod x.asIdeal ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz : z = (homeomorphSumProd R S).symm (Sum.inl x) := by
      rw [← h, Homeomorph.symm_apply_apply]
    exact congrArg asIdeal hz
  · have hz : z = (homeomorphSumProd R S).symm (Sum.inl x) := MaximalSpectrum.ext h
    rw [hz, Homeomorph.apply_symm_apply]

/-- Characterization of points mapped to `Sum.inr y` under `homeomorphSumProd R S`. -/
theorem homeomorphSumProd_apply_eq_inr_iff {z : MaximalSpectrum (R × S)} {y : MaximalSpectrum S} :
    homeomorphSumProd R S z = Sum.inr y ↔ z.asIdeal = Ideal.prod ⊤ y.asIdeal := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz : z = (homeomorphSumProd R S).symm (Sum.inr y) := by
      rw [← h, Homeomorph.symm_apply_apply]
    exact congrArg asIdeal hz
  · have hz : z = (homeomorphSumProd R S).symm (Sum.inr y) := MaximalSpectrum.ext h
    rw [hz, Homeomorph.apply_symm_apply]

end CommRingPermanence

end MaximalSpectrum

section PiField

/-- For any index type `ι` and field `K`, the function ring `ι → K` has Krull dimension at most
zero (`Ring.KrullDimLE 0 (ι → K)`): every prime ideal of `ι → K` is maximal. -/
theorem Ring.krullDimLE_zero_pi_field (ι : Type*) (K : Type*) [Field K] :
    Ring.KrullDimLE 0 (ι → K) := by
  refine Ring.KrullDimLE.mk₀ fun P hP ↦
    Ideal.isMaximal_iff.mpr ⟨hP.one_notMem, fun J f hPJ hfP hfJ ↦ ?_⟩
  let g : ι → K := fun i ↦ (f i)⁻¹
  let e : ι → K := f * g
  have hef : e * f = f := by
    ext i
    change f i * (f i)⁻¹ * f i = f i
    by_cases hfi : f i = 0 <;> simp [hfi]
  have he_idem : e * (1 - e) = 0 := by
    ext i
    change (f i * (f i)⁻¹) * (1 - f i * (f i)⁻¹) = 0
    by_cases hfi : f i = 0 <;> simp [hfi]
  have hmem : e ∈ P ∨ 1 - e ∈ P :=
    hP.mem_or_mem (he_idem ▸ P.zero_mem)
  rcases hmem with heP | h1eP
  · exact False.elim (hfP (hef ▸ P.mul_mem_right f heP))
  · have heJ : e ∈ J := by
      change f * g ∈ J
      exact J.mul_mem_right g hfJ
    simpa only [sub_add_cancel] using J.add_mem (hPJ h1eP) heJ

namespace MaximalSpectrum

variable {ι : Type*}

/-- The maximal ideal `{f : ι → K | f i = 0}` of a field-valued function ring `ι → K` given by the
kernel of evaluation at coordinate `i : ι`. -/
def evalKerMaximal (K : Type*) [Field K] (i : ι) : MaximalSpectrum (ι → K) where
  asIdeal := RingHom.ker (Pi.evalRingHom (fun _ : ι ↦ K) i)
  isMaximal := by
    rw [RingHom.ker_eq_comap_bot]
    exact Ideal.comap_isMaximal_of_surjective (Pi.evalRingHom (fun _ : ι ↦ K) i)
      (Function.surjective_eval i)

/-- Definitional unfolding of `MaximalSpectrum.evalKerMaximal`. -/
theorem evalKerMaximal_def (K : Type*) [Field K] (i : ι) :
    evalKerMaximal K i =
      ⟨RingHom.ker (Pi.evalRingHom (fun _ : ι ↦ K) i),
        (evalKerMaximal K i).isMaximal⟩ := rfl

/-- Underlying ideal of `evalKerMaximal K i` is `RingHom.ker (Pi.evalRingHom _ i)`. -/
@[simp, grind =] theorem evalKerMaximal_asIdeal (K : Type*) [Field K] (i : ι) :
    (evalKerMaximal K i).asIdeal = RingHom.ker (Pi.evalRingHom (fun _ : ι ↦ K) i) := rfl

/-- Membership in `(evalKerMaximal K i).asIdeal` holds if and only if evaluation at `i` vanishes. -/
theorem mem_evalKerMaximal_iff {K : Type*} [Field K] {i : ι} {f : ι → K} :
    f ∈ (evalKerMaximal K i).asIdeal ↔ f i = 0 := RingHom.mem_ker

/-- Coordinate evaluation kernels `i ↦ evalKerMaximal K i` embed `ι` injectively into
`MaximalSpectrum (ι → K)` over any field `K`. -/
theorem evalKerMaximal_injective (K : Type*) [Field K] :
    Function.Injective (evalKerMaximal K (ι := ι)) := by
  classical
  intro i j hij
  by_contra hne
  have hmem : Pi.single i (1 : K) ∈ (evalKerMaximal K j).asIdeal := by
    rw [mem_evalKerMaximal_iff, Pi.single_eq_of_ne' hne]
  rw [← hij, mem_evalKerMaximal_iff, Pi.single_eq_same] at hmem
  exact one_ne_zero hmem

/-- For any index type `ι` and field `K`, the maximal spectrum of `ι → K` is finite if and only if
`ι` is finite. -/
@[simp]
theorem finite_pi_field_iff (ι : Type*) (K : Type*) [Field K] :
    Finite (MaximalSpectrum (ι → K)) ↔ Finite ι :=
  ⟨fun _ ↦ Finite.of_injective _ (evalKerMaximal_injective K), fun _ ↦ inferInstance⟩

/-- Over any infinite index type `ι` and field `K`, the function ring `ι → K` has infinitely many
maximal ideals. -/
instance instInfinitePiField (ι : Type*) [Infinite ι] (K : Type*) [Field K] :
    Infinite (MaximalSpectrum (ι → K)) :=
  Infinite.of_injective _ (evalKerMaximal_injective K)

end MaximalSpectrum

end PiField

/-! ### 3. Chinese Remainder Splitting and the Bass–Lam Characterization -/

section BassLam

/-- Over any commutative ring `R`, `Ideal.jacobson (⊥ : Ideal R)` equals the indexed infimum
`⨅ m : MaximalSpectrum R, m.asIdeal`. -/
theorem Ideal.jacobson_bot_eq_iInf_maximalSpectrum (R : Type*) [CommRing R] :
    Ideal.jacobson (⊥ : Ideal R) = ⨅ m : MaximalSpectrum R, m.asIdeal := by
  rw [Ideal.jacobson_bot, Ring.jacobson_eq_iInf_maximalSpectrum]

namespace MaximalSpectrum

section QuotientJacobson

variable (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)]

/-- **Chinese Remainder isomorphism for semilocal commutative rings**: when `MaximalSpectrum R` is
finite, `R ⧸ Ring.jacobson R` splits canonically into the finite product of residue fields
`∀ m : MaximalSpectrum R, R ⧸ m.asIdeal`. -/
noncomputable def quotientJacobsonEquivPi :
    (R ⧸ Ring.jacobson R) ≃+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal :=
  (Ideal.quotEquivOfEq (Ideal.jacobson_bot.symm.trans
      (Ideal.jacobson_bot_eq_iInf_maximalSpectrum R))).trans
    (Ideal.quotientInfRingEquivPiQuotient asIdeal fun _ _ hne ↦ isCoprime_of_ne hne)

/-- Definitional unfolding of `MaximalSpectrum.quotientJacobsonEquivPi`. -/
theorem quotientJacobsonEquivPi_def :
    quotientJacobsonEquivPi R =
      (Ideal.quotEquivOfEq (Ideal.jacobson_bot.symm.trans
          (Ideal.jacobson_bot_eq_iInf_maximalSpectrum R))).trans
        (Ideal.quotientInfRingEquivPiQuotient asIdeal fun _ _ hne ↦ isCoprime_of_ne hne) :=
  rfl

variable {R}

/-- Evaluation of `quotientJacobsonEquivPi R` on a residue class modulo `Ring.jacobson R`. -/
@[simp, grind =] theorem quotientJacobsonEquivPi_mk (x : R) (m : MaximalSpectrum R) :
    quotientJacobsonEquivPi R (Ideal.Quotient.mk (Ring.jacobson R) x) m =
      Ideal.Quotient.mk m.asIdeal x := rfl

/-- Inverse of `quotientJacobsonEquivPi R` on a diagonal residue tuple. -/
@[simp] theorem quotientJacobsonEquivPi_symm_mk (x : R) :
    (quotientJacobsonEquivPi R).symm (fun m ↦ Ideal.Quotient.mk m.asIdeal x) =
      Ideal.Quotient.mk (Ring.jacobson R) x :=
  (quotientJacobsonEquivPi R).symm_apply_eq.mpr rfl

/-- Over a semilocal commutative ring `R`, the diagonal evaluation map
`R → ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal` is surjective. -/
theorem surjective_pi_quotient_mk :
    Function.Surjective (fun (x : R) (m : MaximalSpectrum R) ↦ Ideal.Quotient.mk m.asIdeal x) :=
  (quotientJacobsonEquivPi R).surjective.comp Ideal.Quotient.mk_surjective

end QuotientJacobson

end MaximalSpectrum

namespace Ring

/-- For every commutative ring `R`, the quotient `R ⧸ Ring.jacobson R` is a reduced ring, since
`Ring.jacobson R` is an intersection of maximal (hence prime) ideals and is therefore radical. -/
instance instIsReducedQuotientJacobson {R : Type*} [CommRing R] :
    IsReduced (R ⧸ Ring.jacobson R) :=
  (Ideal.isRadical_iff_quotient_reduced (Ring.jacobson R)).mp
    (Ideal.jacobson_bot (R := R) ▸ Ideal.isRadical_jacobson (⊥ : Ideal R))

/-- For every semilocal commutative ring `R` (`[Finite (MaximalSpectrum R)]`), the quotient
`R ⧸ Ring.jacobson R` is an Artinian ring. -/
instance instIsArtinianRingQuotientJacobson {R : Type*} [CommRing R]
    [Finite (MaximalSpectrum R)] : IsArtinianRing (R ⧸ Ring.jacobson R) :=
  let _ : ∀ m : MaximalSpectrum R, Field (R ⧸ m.asIdeal) := fun m ↦ Ideal.Quotient.field m.asIdeal
  (MaximalSpectrum.quotientJacobsonEquivPi R).symm.isArtinianRing

end Ring

/-- For every semilocal commutative ring `R`, the quotient `R ⧸ Ring.jacobson R` is a semisimple
ring. -/
theorem Ring.isSemisimpleRing_quotient_jacobson_of_finite_maximalSpectrum {R : Type*} [CommRing R]
    [Finite (MaximalSpectrum R)] : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
  IsArtinianRing.isSemisimpleRing_of_isReduced (R ⧸ Ring.jacobson R)

namespace MaximalSpectrum

/-- **Bass–Lam characterization of semilocal commutative rings**: a commutative ring `R` has
finitely many maximal ideals if and only if `R ⧸ Ring.jacobson R` is an Artinian ring. -/
theorem finite_iff_isArtinianRing_quotient_jacobson {R : Type*} [CommRing R] :
    Finite (MaximalSpectrum R) ↔ IsArtinianRing (R ⧸ Ring.jacobson R) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  rw [← setOf_isMaximal_finite_iff]
  refine (Ideal.finite_setOfPred_isMaximal_and_le (Ring.jacobson R)).subset fun M hM ↦ ?_
  have : M.IsMaximal := hM
  exact ⟨hM, Ring.jacobson_le_of_isMaximal M⟩

/-- **Four-way characterization of semilocal commutative rings**: for any commutative ring `R`,
finiteness of `MaximalSpectrum R`, finiteness of `{M : Ideal R | M.IsMaximal}`, Artinianness of
`R ⧸ Ring.jacobson R`, and Artinianness of `R ⧸ Ideal.jacobson (⊥ : Ideal R)` are equivalent. -/
theorem semilocal_tfae (R : Type*) [CommRing R] :
    List.TFAE [Finite (MaximalSpectrum R),
      {M : Ideal R | M.IsMaximal}.Finite,
      IsArtinianRing (R ⧸ Ring.jacobson R),
      IsArtinianRing (R ⧸ Ideal.jacobson (⊥ : Ideal R))] := by
  tfae_have 1 ↔ 2 := setOf_isMaximal_finite_iff.symm
  tfae_have 1 ↔ 3 := finite_iff_isArtinianRing_quotient_jacobson
  tfae_have 3 ↔ 4 :=
    ⟨fun _ ↦ (Ideal.quotEquivOfEq (Ideal.jacobson_bot (R := R)).symm).isArtinianRing,
     fun _ ↦ (Ideal.quotEquivOfEq (Ideal.jacobson_bot (R := R))).isArtinianRing⟩
  tfae_finish

end MaximalSpectrum

end BassLam

/-! ### 4. Semilocality and Nonzero Jacobson Radical in One-Dimensional Domains -/

section DomainJacobson

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In a semilocal integral domain `R` that is not a field, `⊥ < Ring.jacobson R`. -/
theorem Ring.bot_lt_jacobson_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)]
    (hF : ¬ IsField R) : ⊥ < Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  exact Ideal.isPrime_bot.lt_sInf_of_finite
    (MaximalSpectrum.setOf_isMaximal_finite_iff.mpr inferInstance)
    fun M hM ↦ @Ideal.bot_lt_of_maximal R _ _ M hM hF

/-- In a semilocal integral domain `R` that is not a field, the Jacobson radical `Ring.jacobson R`
is nonzero (`Ring.jacobson R ≠ ⊥`). -/
theorem Ring.jacobson_ne_bot_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)]
    (hF : ¬ IsField R) : Ring.jacobson R ≠ ⊥ :=
  (Ring.bot_lt_jacobson_of_finite_maximalSpectrum hF).ne'

/-- In a semilocal integral domain `R` that is not a field, `Ideal.jacobson (⊥ : Ideal R) ≠ ⊥`. -/
theorem Ideal.jacobson_bot_ne_bot_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)]
    (hF : ¬ IsField R) : Ideal.jacobson (⊥ : Ideal R) ≠ ⊥ := by
  rw [Ideal.jacobson_bot]
  exact Ring.jacobson_ne_bot_of_finite_maximalSpectrum hF

/-- In an integral domain `R` of Krull dimension at most `1`, if `Ring.jacobson R ≠ ⊥`, then every
maximal ideal of `R` is a minimal prime ideal of `Ring.jacobson R`. -/
theorem Ideal.IsMaximal.mem_minimalPrimes_jacobson_of_ne_bot [Ring.KrullDimLE 1 R] {M : Ideal R}
    (hM : M.IsMaximal) (hJ : Ring.jacobson R ≠ ⊥) :
    M ∈ (Ring.jacobson R).minimalPrimes := by
  have : M.IsMaximal := hM
  refine ⟨⟨hM.isPrime, Ring.jacobson_le_of_isMaximal M⟩, fun Q ⟨hQprime, hJQ⟩ hQM ↦ ?_⟩
  have hQne : Q ≠ ⊥ := fun hbot ↦ hJ (le_bot_iff.mp (hbot ▸ hJQ))
  exact (hQprime.isMaximal_of_ne_bot hQne).eq_of_le hM.ne_top hQM |>.ge

end DomainJacobson

namespace MaximalSpectrum

section KrullDimLEOneDomain

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

/-- In a Noetherian integral domain `R` of Krull dimension at most `1`, if `Ring.jacobson R ≠ ⊥`,
then `R` has only finitely many maximal ideals (`Finite (MaximalSpectrum R)`). -/
theorem finite_of_jacobson_ne_bot (hJ : Ring.jacobson R ≠ ⊥) :
    Finite (MaximalSpectrum R) := by
  rw [← setOf_isMaximal_finite_iff]
  exact (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ring.jacobson R)).subset fun _ hM ↦
    hM.mem_minimalPrimes_jacobson_of_ne_bot hJ

/-- In a Noetherian integral domain `R` of Krull dimension at most `1` that is not a field, `R` is
semilocal (`Finite (MaximalSpectrum R)`) if and only if `Ring.jacobson R ≠ ⊥`. -/
theorem finite_iff_jacobson_ne_bot (hF : ¬ IsField R) :
    Finite (MaximalSpectrum R) ↔ Ring.jacobson R ≠ ⊥ :=
  ⟨fun _ ↦ Ring.jacobson_ne_bot_of_finite_maximalSpectrum hF, finite_of_jacobson_ne_bot⟩

/-- In a Noetherian integral domain `R` of Krull dimension at most `1` that is not a field,
`MaximalSpectrum R` is infinite if and only if `Ring.jacobson R = ⊥`. -/
theorem infinite_iff_jacobson_eq_bot (hF : ¬ IsField R) :
    Infinite (MaximalSpectrum R) ↔ Ring.jacobson R = ⊥ := by
  rw [← not_finite_iff_infinite, finite_iff_jacobson_ne_bot hF, not_not]

/-- **Four-way characterization of semilocal one-dimensional Noetherian domains**: for a Noetherian
integral domain `R` of Krull dimension at most `1` that is not a field, finiteness of
`MaximalSpectrum R`, `{M : Ideal R | M.IsMaximal}.Finite`, `Ring.jacobson R ≠ ⊥`, and
`IsArtinianRing (R ⧸ Ring.jacobson R)` are equivalent. -/
theorem semilocal_krullDimLE_one_tfae (hF : ¬ IsField R) :
    List.TFAE [Finite (MaximalSpectrum R),
      {M : Ideal R | M.IsMaximal}.Finite,
      Ring.jacobson R ≠ ⊥,
      IsArtinianRing (R ⧸ Ring.jacobson R)] := by
  tfae_have 1 ↔ 2 := setOf_isMaximal_finite_iff.symm
  tfae_have 1 ↔ 3 := finite_iff_jacobson_ne_bot hF
  tfae_have 1 ↔ 4 := finite_iff_isArtinianRing_quotient_jacobson
  tfae_finish

end KrullDimLEOneDomain

end MaximalSpectrum

/-! ### 5. Domain-Authentic `[Nontrivial]` Semilocal and Non-Semilocal Witnesses -/

section Witnesses

/-- The maximal spectrum of `ℚ × ℚ` has cardinality `2`, corresponding to `⊥ × ℚ` and `ℚ × ⊥`. -/
theorem MaximalSpectrum.natCard_rat_prod_rat :
    Nat.card (MaximalSpectrum (ℚ × ℚ)) = 2 := by
  rw [MaximalSpectrum.natCard_prod ℚ ℚ, Nat.card_unique]

/-- `ℚ × ℚ` is a nontrivial semilocal commutative ring (`Finite (MaximalSpectrum (ℚ × ℚ))`) that is
not a local ring (`¬ IsLocalRing (ℚ × ℚ)`). -/
theorem MaximalSpectrum.finite_and_not_isLocalRing_rat_prod_rat :
    Finite (MaximalSpectrum (ℚ × ℚ)) ∧ ¬ IsLocalRing (ℚ × ℚ) := by
  refine ⟨inferInstance, fun hloc ↦ ?_⟩
  have : IsLocalRing (ℚ × ℚ) := hloc
  have h1 : Nat.card (MaximalSpectrum (ℚ × ℚ)) = 1 := Nat.card_unique
  rw [MaximalSpectrum.natCard_rat_prod_rat] at h1
  omega

namespace Int

/-- `ℤ` has infinitely many maximal ideals (`Infinite (MaximalSpectrum ℤ)`), deduced from the
one-dimensional Noetherian domain criterion `MaximalSpectrum.infinite_iff_jacobson_eq_bot`. -/
instance instInfiniteMaximalSpectrum : Infinite (MaximalSpectrum ℤ) :=
  (MaximalSpectrum.infinite_iff_jacobson_eq_bot Int.not_isField).mpr Int.jacobson_eq_bot

end Int

/-- The function ring `ℕ → ℚ` has infinitely many maximal ideals (and Krull dimension `0`). -/
theorem MaximalSpectrum.infinite_nat_arrow_rat : Infinite (MaximalSpectrum (ℕ → ℚ)) :=
  inferInstance

/-- Active `[Nontrivial]` witness of a semilocal commutative ring that is not a local ring
(`ℚ × ℚ`). -/
theorem exists_nontrivial_finite_maximalSpectrum_not_isLocalRing :
    ∃ (R : Type) (_ : CommRing R),
      Nontrivial R ∧ Finite (MaximalSpectrum R) ∧
        Nat.card (MaximalSpectrum R) = 2 ∧ ¬ IsLocalRing R :=
  ⟨ℚ × ℚ, inferInstance, inferInstance, inferInstance,
    MaximalSpectrum.natCard_rat_prod_rat,
    MaximalSpectrum.finite_and_not_isLocalRing_rat_prod_rat.2⟩

/-- Active `[Nontrivial]` witness of a one-dimensional Noetherian integral domain with infinitely
many maximal ideals (`ℤ`). -/
theorem exists_nontrivial_infinite_maximalSpectrum :
    ∃ (R : Type) (_ : CommRing R),
      Nontrivial R ∧ IsDomain R ∧ IsNoetherianRing R ∧
        Ring.KrullDimLE 1 R ∧ Infinite (MaximalSpectrum R) :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Witnesses
