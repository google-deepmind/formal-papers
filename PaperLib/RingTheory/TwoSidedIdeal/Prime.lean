module

public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Order.Irreducible
public import Mathlib.RingTheory.Ideal.Prime
public import TauCeti.RingTheory.Ideal.Primitive

import Mathlib.Algebra.BigOperators.Fin

/-!
# Noncommutative Prime, Completely Prime, and Semiprime Two-Sided Ideals

This module develops the theory of prime, completely prime, and semiprime two-sided ideals and
prime and semiprime rings in noncommutative ring theory, building on
`PaperLib.RingTheory.TwoSidedIdeal.Mul` and `PaperLib.RingTheory.TwoSidedIdeal.Isomorphism`:

- `TwoSidedIdeal.IsCompletelyPrime` over `[NonUnitalNonAssocRing R]`, `TwoSidedIdeal.IsPrime` and
  `TwoSidedIdeal.IsSemiprime` over `[NonUnitalRing R]`, and the ring-level classes `IsPrimeRing R`
  and `IsSemiprimeRing R`.
- Five-way equivalence `TwoSidedIdeal.isPrime_tfae` over `[Ring R]` connecting two-sided ideal
  products, left-ideal products, McCoy's elementwise sandwich condition `∀ r, a * r * b ∈ P`,
  principal two-sided spans, and `IsPrimeRing (R ⧸ P)`.
- Five-way equivalence `TwoSidedIdeal.isSemiprime_tfae` over `[Ring R]` connecting `J * J ≤ I`,
  `J ^ n ≤ I` (`n ≥ 1`), left-ideal squares `L ^ 2 ≤ I.asIdeal`, elementwise `∀ r, a * r * a ∈ I`,
  and `IsSemiprimeRing (R ⧸ I)`.
- Bridges to completely prime ideals and domain quotients, maximal ideals (`IsMaximal.isPrime`),
  simple rings (`IsSimpleRing.toIsPrimeRing`), primitive ideals (`isPrime_of_isPrimitive`),
  Jacobson-semisimple rings (`isSemiprimeRing_of_jacobson_eq_bot`), surjective pullbacks, center
  contraction (`comap_center_isPrime`), commutative rings, Morita matrix invariance
  (`matrix_isPrime_iff`, `matrix_isSemiprime_iff`), and sharp `2 × 2` matrix separating witnesses.

## Main declarations

* `TwoSidedIdeal.IsCompletelyPrime`, `TwoSidedIdeal.IsPrime`, `TwoSidedIdeal.IsSemiprime`,
  `IsPrimeRing`, `IsSemiprimeRing`.
* `TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem`, `TwoSidedIdeal.isPrime_tfae`,
  `isPrimeRing_iff_forall_mul_mul_eq_zero`, `TwoSidedIdeal.IsPrime.infPrime`.
* `TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem`, `TwoSidedIdeal.isSemiprime_tfae`,
  `isSemiprimeRing_iff_forall_mul_mul_eq_zero`, `TwoSidedIdeal.isSemiprime_sInf`.
* `TwoSidedIdeal.IsCompletelyPrime.isPrime`,
  `TwoSidedIdeal.isCompletelyPrime_iff_nontrivial_and_noZeroDivisors_quotient`,
  `TwoSidedIdeal.isCompletelyPrime_iff_isDomain_quotient`,
  `TwoSidedIdeal.isCompletelyPrime_iff_asIdeal_isPrime`.
* `TwoSidedIdeal.IsMaximal.isPrime`, `IsSimpleRing.toIsPrimeRing`,
  `TwoSidedIdeal.isPrime_of_isPrimitive`, `isSemiprimeRing_of_jacobson_eq_bot`.
* `TwoSidedIdeal.comap_isPrime_iff_of_surjective`,
  `TwoSidedIdeal.comap_isSemiprime_iff_of_surjective`,
  `TwoSidedIdeal.comap_isCompletelyPrime_iff_of_surjective`,
  `TwoSidedIdeal.comap_center_isPrime`.
* `TwoSidedIdeal.isPrime_iff_isCompletelyPrime`, `TwoSidedIdeal.isPrime_iff_asIdeal_isPrime`,
  `TwoSidedIdeal.isSemiprime_iff_asIdeal_isRadical`, `TwoSidedIdeal.matrix_isPrime_iff`,
  `TwoSidedIdeal.matrix_isSemiprime_iff`.
* `TwoSidedIdeal.isPrime_bot_matrix_rat`, `TwoSidedIdeal.not_isCompletelyPrime_bot_matrix_rat`,
  `TwoSidedIdeal.isSemiprime_matrix_span_six_int`,
  `TwoSidedIdeal.not_isPrime_matrix_span_six_int`,
  `TwoSidedIdeal.not_isSemiprime_matrix_span_four_int`.
-/

public section

namespace TwoSidedIdeal

/-! ### 1. Completely prime, prime, and semiprime two-sided ideals -/

section NonUnitalNonAssocRing

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A two-sided ideal `P` of a (possibly non-unital, possibly non-associative) ring `R` is
*completely prime* if `P ≠ ⊤` and `a * b ∈ P → a ∈ P ∨ b ∈ P` for all `a, b : R`. -/
class IsCompletelyPrime (P : TwoSidedIdeal R) : Prop where
  /-- A completely prime ideal is proper. -/
  ne_top' : P ≠ ⊤
  /-- Elementwise primality: `a * b ∈ P` implies `a ∈ P` or `b ∈ P`. -/
  mem_or_mem' : ∀ {a b : R}, a * b ∈ P → a ∈ P ∨ b ∈ P

/-- Equivalence characterization of `TwoSidedIdeal.IsCompletelyPrime`. -/
@[grind =]
theorem isCompletelyPrime_iff {P : TwoSidedIdeal R} :
    P.IsCompletelyPrime ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a ∈ P ∨ b ∈ P :=
  ⟨fun h ↦ ⟨h.ne_top', @h.mem_or_mem'⟩, fun h ↦ ⟨h.1, @h.2⟩⟩

/-- Every completely prime two-sided ideal is proper (`P ≠ ⊤`). -/
theorem IsCompletelyPrime.ne_top {P : TwoSidedIdeal R} (hP : P.IsCompletelyPrime) : P ≠ ⊤ :=
  hP.ne_top'

/-- If `P` is completely prime and `a * b ∈ P`, then `a ∈ P` or `b ∈ P`. -/
theorem IsCompletelyPrime.mem_or_mem {P : TwoSidedIdeal R} (hP : P.IsCompletelyPrime) {a b : R}
    (hab : a * b ∈ P) : a ∈ P ∨ b ∈ P :=
  hP.mem_or_mem' hab

/-- The improper two-sided ideal `⊤` is not completely prime. -/
@[simp]
theorem not_isCompletelyPrime_top : ¬ (⊤ : TwoSidedIdeal R).IsCompletelyPrime :=
  fun h ↦ h.ne_top rfl

end NonUnitalNonAssocRing

section NonUnitalRingDefs

variable {R : Type*} [NonUnitalRing R]

/-- A two-sided ideal `P` of an associative (possibly non-unital) ring `R` is *prime* if `P ≠ ⊤`
and `I * J ≤ P → I ≤ P ∨ J ≤ P` for all two-sided ideals `I, J : TwoSidedIdeal R`. -/
class IsPrime (P : TwoSidedIdeal R) : Prop where
  /-- A prime two-sided ideal is proper. -/
  ne_top' : P ≠ ⊤
  /-- Ideal-product primality: `I * J ≤ P` implies `I ≤ P` or `J ≤ P`. -/
  le_or_le' : ∀ {I J : TwoSidedIdeal R}, I * J ≤ P → I ≤ P ∨ J ≤ P

/-- Equivalence characterization of `TwoSidedIdeal.IsPrime`. -/
@[grind =]
theorem isPrime_iff {P : TwoSidedIdeal R} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃I J : TwoSidedIdeal R⦄, I * J ≤ P → I ≤ P ∨ J ≤ P :=
  ⟨fun h ↦ ⟨h.ne_top', @h.le_or_le'⟩, fun h ↦ ⟨h.1, @h.2⟩⟩

/-- Every prime two-sided ideal is proper (`P ≠ ⊤`). -/
theorem IsPrime.ne_top {P : TwoSidedIdeal R} (hP : P.IsPrime) : P ≠ ⊤ :=
  hP.ne_top'

/-- If `P` is prime and `I * J ≤ P`, then `I ≤ P` or `J ≤ P`. -/
theorem IsPrime.le_or_le {P I J : TwoSidedIdeal R} (hP : P.IsPrime) (h : I * J ≤ P) :
    I ≤ P ∨ J ≤ P :=
  hP.le_or_le' h

/-- The improper two-sided ideal `⊤` is not prime. -/
@[simp]
theorem not_isPrime_top : ¬ (⊤ : TwoSidedIdeal R).IsPrime :=
  fun h ↦ h.ne_top rfl

/-- Every prime two-sided ideal satisfies `I ⊓ J ≤ P → I ≤ P ∨ J ≤ P`. -/
theorem IsPrime.le_or_le_of_inf_le {P I J : TwoSidedIdeal R} (hP : P.IsPrime)
    (h : I ⊓ J ≤ P) : I ≤ P ∨ J ≤ P :=
  hP.le_or_le (mul_le_inf.trans h)

/-- Every prime two-sided ideal is `InfPrime` in the complete lattice `TwoSidedIdeal R`. -/
theorem IsPrime.infPrime {P : TwoSidedIdeal R} (hP : P.IsPrime) : InfPrime P :=
  ⟨fun hmax ↦ hP.ne_top (isMax_iff_eq_top.mp hmax), fun _ _ h ↦ hP.le_or_le_of_inf_le h⟩

/-- Every completely prime two-sided ideal of an associative ring is prime. -/
theorem IsCompletelyPrime.isPrime {P : TwoSidedIdeal R} (hP : P.IsCompletelyPrime) : P.IsPrime where
  ne_top' := hP.ne_top
  le_or_le' {I J} hIJ := by
    by_cases hI : I ≤ P
    · exact Or.inl hI
    · right
      obtain ⟨x, hxI, hxP⟩ : ∃ x ∈ I, x ∉ P := by
        by_contra! hle; exact hI hle
      exact fun y hyJ ↦ (hP.mem_or_mem (hIJ (mul_mem_mul hxI hyJ))).resolve_left hxP

/-- Typeclass instance upgrading a completely prime two-sided ideal to a prime two-sided ideal. -/
instance (priority := 100) IsCompletelyPrime.instIsPrime {P : TwoSidedIdeal R}
    [hP : P.IsCompletelyPrime] : P.IsPrime :=
  hP.isPrime

/-- Over an associative (possibly non-unital) ring `R`, a two-sided ideal `P` is completely prime
if and only if `R ⧸ P` is nontrivial and has no nonzero zero divisors. -/
theorem isCompletelyPrime_iff_nontrivial_and_noZeroDivisors_quotient {P : TwoSidedIdeal R} :
    P.IsCompletelyPrime ↔ Nontrivial (R ⧸ P) ∧ NoZeroDivisors (R ⧸ P) := by
  rw [isCompletelyPrime_iff, Quotient.nontrivial_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun {x y} hxy ↦ ?_⟩, fun _ a b hab ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective P x
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective P y
    rw [← map_mul, Quotient.eq_zero_iff_mem] at hxy
    exact (h hxy).imp Quotient.eq_zero_iff_mem.mpr Quotient.eq_zero_iff_mem.mpr
  · have h0 : Quotient.mk P a * Quotient.mk P b = 0 := by
      rw [← map_mul, Quotient.eq_zero_iff_mem]; exact hab
    exact (mul_eq_zero.mp h0).imp Quotient.eq_zero_iff_mem.mp Quotient.eq_zero_iff_mem.mp

/-- A two-sided ideal `I` of an associative (possibly non-unital) ring `R` is *semiprime* if
`J * J ≤ I → J ≤ I` for every two-sided ideal `J : TwoSidedIdeal R`. -/
class IsSemiprime (I : TwoSidedIdeal R) : Prop where
  /-- Ideal-square semiprimality: `J * J ≤ I` implies `J ≤ I`. -/
  le_of_mul_self_le' : ∀ {J : TwoSidedIdeal R}, J * J ≤ I → J ≤ I

/-- Equivalence characterization of `TwoSidedIdeal.IsSemiprime`. -/
@[grind =]
theorem isSemiprime_iff {I : TwoSidedIdeal R} :
    I.IsSemiprime ↔ ∀ ⦃J : TwoSidedIdeal R⦄, J * J ≤ I → J ≤ I :=
  ⟨fun h ↦ @h.le_of_mul_self_le', fun h ↦ ⟨@h⟩⟩

/-- If `I` is semiprime and `J * J ≤ I`, then `J ≤ I`. -/
theorem IsSemiprime.le_of_mul_self_le {I J : TwoSidedIdeal R} (hI : I.IsSemiprime)
    (h : J * J ≤ I) : J ≤ I :=
  hI.le_of_mul_self_le' h

/-- Every prime two-sided ideal is semiprime. -/
theorem IsPrime.isSemiprime {P : TwoSidedIdeal R} (hP : P.IsPrime) : P.IsSemiprime where
  le_of_mul_self_le' h := (hP.le_or_le h).elim id id

/-- Typeclass instance upgrading a prime two-sided ideal to a semiprime two-sided ideal. -/
instance (priority := 100) IsPrime.instIsSemiprime {P : TwoSidedIdeal R} [hP : P.IsPrime] :
    P.IsSemiprime :=
  hP.isSemiprime

/-- The improper ideal `⊤` is semiprime. -/
instance instIsSemiprimeTop : (⊤ : TwoSidedIdeal R).IsSemiprime where
  le_of_mul_self_le' _ := le_top

/-- The infimum `sInf S` of any family of semiprime two-sided ideals is semiprime. -/
theorem isSemiprime_sInf {S : Set (TwoSidedIdeal R)} (hS : ∀ J ∈ S, J.IsSemiprime) :
    (sInf S).IsSemiprime where
  le_of_mul_self_le' h := le_sInf fun K hK ↦ (hS K hK).le_of_mul_self_le (h.trans (sInf_le hK))

/-- The intersection `I ⊓ J` of two semiprime two-sided ideals is semiprime. -/
instance instIsSemiprimeInf (I J : TwoSidedIdeal R) [hI : I.IsSemiprime] [hJ : J.IsSemiprime] :
    (I ⊓ J).IsSemiprime where
  le_of_mul_self_le' h :=
    le_inf (hI.le_of_mul_self_le (h.trans inf_le_left))
      (hJ.le_of_mul_self_le (h.trans inf_le_right))

end NonUnitalRingDefs

end TwoSidedIdeal

/-! ### 2. Prime and semiprime rings -/

section RingClasses

variable (R : Type*) [NonUnitalRing R]

/-- An associative (possibly non-unital) ring `R` is a *prime ring* if `(⊥ : TwoSidedIdeal R)` is a
prime two-sided ideal (`R` is nontrivial and `I * J = ⊥ → I = ⊥ ∨ J = ⊥` for two-sided ideals). -/
class IsPrimeRing : Prop where
  /-- The zero two-sided ideal of a prime ring is prime. -/
  isPrime_bot : (⊥ : TwoSidedIdeal R).IsPrime

/-- An associative (possibly non-unital) ring `R` is a *semiprime ring* if
`(⊥ : TwoSidedIdeal R)` is a semiprime two-sided ideal (`J * J = ⊥ → J = ⊥`). -/
class IsSemiprimeRing : Prop where
  /-- The zero two-sided ideal of a semiprime ring is semiprime. -/
  isSemiprime_bot : (⊥ : TwoSidedIdeal R).IsSemiprime

variable {R}

/-- Equivalence between `IsPrimeRing R` and primality of `(⊥ : TwoSidedIdeal R)`. -/
@[grind =]
theorem isPrimeRing_iff_isPrime_bot : IsPrimeRing R ↔ (⊥ : TwoSidedIdeal R).IsPrime :=
  ⟨fun h ↦ h.isPrime_bot, fun h ↦ ⟨h⟩⟩

/-- Equivalence between `IsSemiprimeRing R` and semiprimality of `(⊥ : TwoSidedIdeal R)`. -/
@[grind =]
theorem isSemiprimeRing_iff_isSemiprime_bot :
    IsSemiprimeRing R ↔ (⊥ : TwoSidedIdeal R).IsSemiprime :=
  ⟨fun h ↦ h.isSemiprime_bot, fun h ↦ ⟨h⟩⟩

namespace IsPrimeRing

/-- In a prime ring `R`, the zero two-sided ideal `⊥` is prime. -/
instance instIsPrimeBot [h : IsPrimeRing R] : (⊥ : TwoSidedIdeal R).IsPrime :=
  h.isPrime_bot

/-- Every prime ring is nontrivial. -/
instance (priority := 200) instNontrivial [h : IsPrimeRing R] : Nontrivial R := by
  by_contra htriv
  rw [not_nontrivial_iff_subsingleton] at htriv
  exact h.isPrime_bot.ne_top (eq_top_iff.mpr fun x _ ↦ (TwoSidedIdeal.mem_bot R).mpr
    (Subsingleton.elim x 0))

/-- Every prime ring is a semiprime ring. -/
instance (priority := 100) toIsSemiprimeRing [h : IsPrimeRing R] : IsSemiprimeRing R :=
  ⟨h.isPrime_bot.isSemiprime⟩

end IsPrimeRing

namespace IsSemiprimeRing

/-- In a semiprime ring `R`, the zero two-sided ideal `⊥` is semiprime. -/
instance instIsSemiprimeBot [h : IsSemiprimeRing R] :
    (⊥ : TwoSidedIdeal R).IsSemiprime :=
  h.isSemiprime_bot

end IsSemiprimeRing

end RingClasses

namespace TwoSidedIdeal

/-! ### 3. Surjective pullbacks and quotient criteria over associative non-unital rings -/

section SurjectivePullback

variable {A B F : Type*} [NonUnitalRing A] [NonUnitalRing B]
  [FunLike F A B] [NonUnitalRingHomClass F A B] (f : F)

/-- Pulling back a two-sided ideal `Q` along a surjective non-unital ring homomorphism `f`
preserves and reflects complete primality. -/
theorem comap_isCompletelyPrime_iff_of_surjective (hf : Function.Surjective f)
    {Q : TwoSidedIdeal B} :
    (Q.comap f).IsCompletelyPrime ↔ Q.IsCompletelyPrime := by
  rw [isCompletelyPrime_iff, isCompletelyPrime_iff]
  have htop : Q.comap f = ⊤ ↔ Q = ⊤ :=
    ⟨fun h ↦ by rw [← map_comap_of_surjective f hf Q, h, map_top_of_surjective f hf],
      fun h ↦ by rw [h, comap_top]⟩
  refine and_congr htop.not ⟨fun h x y hxy ↦ ?_, fun h a b hab ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    simpa only [mem_comap] using h (by simpa only [mem_comap, map_mul] using hxy)
  · simpa only [mem_comap] using h (by simpa only [mem_comap, map_mul] using hab)

/-- Pulling back a two-sided ideal `Q` along a surjective non-unital ring homomorphism `f`
preserves and reflects primality. -/
theorem comap_isPrime_iff_of_surjective (hf : Function.Surjective f) {Q : TwoSidedIdeal B} :
    (Q.comap f).IsPrime ↔ Q.IsPrime := by
  rw [isPrime_iff, isPrime_iff]
  have htop : Q.comap f = ⊤ ↔ Q = ⊤ :=
    ⟨fun h ↦ by rw [← map_comap_of_surjective f hf Q, h, map_top_of_surjective f hf],
      fun h ↦ by rw [h, comap_top]⟩
  refine and_congr htop.not ⟨fun h L₁ L₂ hL ↦ ?_, fun h I J hIJ ↦ ?_⟩
  · have hsub : L₁.comap f * L₂.comap f ≤ Q.comap f := by
      have hmap : (L₁.comap f * L₂.comap f).map f ≤ Q := by
        rwa [map_mul_of_surjective f hf, map_comap_of_surjective f hf,
          map_comap_of_surjective f hf]
      exact fun x hx ↦ (mem_comap f).mpr (hmap (subset_span ⟨x, hx, rfl⟩))
    rcases h hsub with h1 | h2
    · left; rw [← map_comap_of_surjective f hf L₁, ← map_comap_of_surjective f hf Q]
      exact map_mono f h1
    · right; rw [← map_comap_of_surjective f hf L₂, ← map_comap_of_surjective f hf Q]
      exact map_mono f h2
  · have hmap : I.map f * J.map f ≤ Q := by
      rw [← map_mul_of_surjective f hf]
      rw [map, span_le]
      rintro _ ⟨z, hz, rfl⟩
      exact (mem_comap f).mp (hIJ hz)
    rcases h hmap with h1 | h2
    · left; exact fun x hx ↦ (mem_comap f).mpr (h1 (subset_span ⟨x, hx, rfl⟩))
    · right; exact fun x hx ↦ (mem_comap f).mpr (h2 (subset_span ⟨x, hx, rfl⟩))

/-- Pulling back a two-sided ideal `Q` along a surjective non-unital ring homomorphism `f`
preserves and reflects semiprimality. -/
theorem comap_isSemiprime_iff_of_surjective (hf : Function.Surjective f) {Q : TwoSidedIdeal B} :
    (Q.comap f).IsSemiprime ↔ Q.IsSemiprime := by
  rw [isSemiprime_iff, isSemiprime_iff]
  refine ⟨fun h L hL ↦ ?_, fun h J hJ ↦ ?_⟩
  · have hsub : L.comap f * L.comap f ≤ Q.comap f := by
      have hmap : (L.comap f * L.comap f).map f ≤ Q := by
        rwa [map_mul_of_surjective f hf, map_comap_of_surjective f hf]
      exact fun x hx ↦ (mem_comap f).mpr (hmap (subset_span ⟨x, hx, rfl⟩))
    rw [← map_comap_of_surjective f hf L, ← map_comap_of_surjective f hf Q]
    exact map_mono f (h hsub)
  · have hmap : J.map f * J.map f ≤ Q := by
      rw [← map_mul_of_surjective f hf, map, span_le]
      rintro _ ⟨z, hz, rfl⟩
      exact (mem_comap f).mp (hJ hz)
    exact fun x hx ↦ (mem_comap f).mpr ((h hmap) (subset_span ⟨x, hx, rfl⟩))

end SurjectivePullback

section QuotientCriteria

variable {R : Type*} [NonUnitalRing R]

/-- A two-sided ideal `P` of an associative (possibly non-unital) ring `R` is prime if and only if
the quotient ring `R ⧸ P` is a prime ring. -/
theorem isPrime_iff_isPrimeRing_quotient {P : TwoSidedIdeal R} :
    P.IsPrime ↔ IsPrimeRing (R ⧸ P) := by
  rw [isPrimeRing_iff_isPrime_bot,
    ← comap_isPrime_iff_of_surjective (Quotient.mk P) (Quotient.mk_surjective P),
    comap_bot_eq_ker, Quotient.ker_mk]

/-- A two-sided ideal `I` of an associative (possibly non-unital) ring `R` is semiprime if and only
if the quotient ring `R ⧸ I` is a semiprime ring. -/
theorem isSemiprime_iff_isSemiprimeRing_quotient {I : TwoSidedIdeal R} :
    I.IsSemiprime ↔ IsSemiprimeRing (R ⧸ I) := by
  rw [isSemiprimeRing_iff_isSemiprime_bot,
    ← comap_isSemiprime_iff_of_surjective (Quotient.mk I) (Quotient.mk_surjective I),
    comap_bot_eq_ker, Quotient.ker_mk]

namespace Quotient

/-- The quotient of an associative ring `R` by a prime two-sided ideal `P` is a prime ring. -/
instance instIsPrimeRing (P : TwoSidedIdeal R) [hP : P.IsPrime] : IsPrimeRing (R ⧸ P) :=
  isPrime_iff_isPrimeRing_quotient.mp hP

/-- The quotient of an associative ring `R` by a semiprime two-sided ideal `I` is semiprime. -/
instance instIsSemiprimeRing (I : TwoSidedIdeal R) [hI : I.IsSemiprime] :
    IsSemiprimeRing (R ⧸ I) :=
  isSemiprime_iff_isSemiprimeRing_quotient.mp hI

end Quotient

end QuotientCriteria

/-! ### 4. Multi-way characterizations, bridges, and witnesses over unital rings -/

section UnitalRing

variable {R : Type*} [Ring R]

/-- Principal span characterization of noncommutative prime ideals: `P` is prime iff `P ≠ ⊤` and
`span {a} * span {b} ≤ P → a ∈ P ∨ b ∈ P`. -/
theorem isPrime_iff_forall_span_singleton_mul_le {P : TwoSidedIdeal R} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, span {a} * span {b} ≤ P → a ∈ P ∨ b ∈ P := by
  refine ⟨fun hP ↦ ⟨hP.ne_top, fun a b hab ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun {I J} hIJ ↦ ?_⟩⟩
  · exact (hP.le_or_le hab).imp
      (fun h ↦ h (subset_span rfl)) (fun h ↦ h (subset_span rfl))
  · by_cases hI : I ≤ P
    · exact Or.inl hI
    · right
      obtain ⟨a, haI, haP⟩ : ∃ a ∈ I, a ∉ P := by by_contra! hle; exact hI hle
      intro b hbJ
      have hab : span {a} * span {b} ≤ P :=
        (mul_le_mul (span_le.mpr (Set.singleton_subset_iff.mpr haI))
          (span_le.mpr (Set.singleton_subset_iff.mpr hbJ))).trans hIJ
      exact (h a b hab).resolve_left haP

/-- **McCoy's elementwise sandwich characterization** of noncommutative prime ideals: in a unital
ring `R`, `P` is prime iff `P ≠ ⊤` and `(∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P`. -/
theorem isPrime_iff_forall_mul_mul_mem {P : TwoSidedIdeal R} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P := by
  rw [isPrime_iff_forall_span_singleton_mul_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun a b ↦ ?_
  rw [span_singleton_mul_span_singleton, span_le, Set.range_subset_iff]
  rfl

/-- Elementwise sandwich elimination for a prime two-sided ideal `P`. -/
theorem IsPrime.mem_or_mem_of_forall_mul_mul_mem {P : TwoSidedIdeal R} (hP : P.IsPrime) {a b : R}
    (h : ∀ r : R, a * r * b ∈ P) : a ∈ P ∨ b ∈ P :=
  (isPrime_iff_forall_mul_mul_mem.mp hP).2 a b h

/-- Left-ideal product characterization of noncommutative prime two-sided ideals. -/
theorem isPrime_iff_forall_ideal_mul_le {P : TwoSidedIdeal R} :
    P.IsPrime ↔
      P ≠ ⊤ ∧ ∀ L₁ L₂ : Ideal R, L₁ * L₂ ≤ P.asIdeal → L₁ ≤ P.asIdeal ∨ L₂ ≤ P.asIdeal := by
  rw [isPrime_iff_forall_mul_mul_mem]
  refine and_congr_right fun _ ↦ ⟨fun h L₁ L₂ hL ↦ ?_, fun h a b hab ↦ ?_⟩
  · by_cases h1 : L₁ ≤ P.asIdeal
    · exact Or.inl h1
    · right
      obtain ⟨a, ha1, haP⟩ : ∃ a ∈ L₁, a ∉ P := by
        by_contra! hle; exact h1 fun x hx ↦ mem_asIdeal.mpr (hle x hx)
      intro b hb2
      rw [mem_asIdeal]
      refine (h a b fun r ↦ ?_).resolve_left haP
      rw [← mem_asIdeal, _root_.mul_assoc]
      exact hL (Ideal.mul_mem_mul ha1 (L₂.mul_mem_left r hb2))
  · have hspan : span {a} * span {b} ≤ P := by
      rw [span_singleton_mul_span_singleton, span_le, Set.range_subset_iff]
      exact hab
    have hL : (span {a}).asIdeal * (span {b}).asIdeal ≤ P.asIdeal := by
      rw [← asIdeal_mul]; exact asIdeal.monotone hspan
    exact (h _ _ hL).imp
      (fun ha ↦ mem_asIdeal.mp (ha (mem_asIdeal.mpr (subset_span rfl))))
      (fun hb ↦ mem_asIdeal.mp (hb (mem_asIdeal.mpr (subset_span rfl))))

/-- Five-way equivalence characterizing noncommutative prime two-sided ideals over a unital ring. -/
theorem isPrime_tfae (P : TwoSidedIdeal R) :
    List.TFAE [
      P.IsPrime,
      P ≠ ⊤ ∧ ∀ L₁ L₂ : Ideal R, L₁ * L₂ ≤ P.asIdeal → L₁ ≤ P.asIdeal ∨ L₂ ≤ P.asIdeal,
      P ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P,
      P ≠ ⊤ ∧ ∀ a b : R, span {a} * span {b} ≤ P → a ∈ P ∨ b ∈ P,
      IsPrimeRing (R ⧸ P)] := by
  tfae_have 1 ↔ 2 := isPrime_iff_forall_ideal_mul_le
  tfae_have 1 ↔ 3 := isPrime_iff_forall_mul_mul_mem
  tfae_have 1 ↔ 4 := isPrime_iff_forall_span_singleton_mul_le
  tfae_have 1 ↔ 5 := isPrime_iff_isPrimeRing_quotient
  tfae_finish

/-- Elementwise characterization of unital prime rings: `R` is prime iff `R` is nontrivial and
`(∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0`. -/
theorem _root_.isPrimeRing_iff_forall_mul_mul_eq_zero :
    IsPrimeRing R ↔ Nontrivial R ∧ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := by
  rw [isPrimeRing_iff_isPrime_bot, isPrime_iff_forall_mul_mul_mem]
  have hnt : (⊥ : TwoSidedIdeal R) ≠ ⊤ ↔ Nontrivial R := by
    rw [← not_subsingleton_iff_nontrivial]
    exact not_congr ⟨fun h ↦ ⟨fun x y ↦ by
      have hx : x = 0 := (mem_bot R).mp (h.symm ▸ mem_top R)
      have hy : y = 0 := (mem_bot R).mp (h.symm ▸ mem_top R)
      rw [hx, hy]⟩, fun h ↦ eq_top_iff.mpr fun x _ ↦ (mem_bot R).mpr (h.elim x 0)⟩
  simp only [hnt, mem_bot R]

private lemma le_of_two_pow_le_of_isSemiprime {I J : TwoSidedIdeal R} (hI : I.IsSemiprime) :
    ∀ k : ℕ, J ^ (2 ^ k) ≤ I → J ≤ I
  | 0, h => by simpa using h
  | k + 1, h => by
    have hsq : J ^ (2 ^ k) * J ^ (2 ^ k) ≤ I := by
      rwa [← pow_add, ← two_mul, mul_comm 2 (2 ^ k), ← pow_succ]
    exact le_of_two_pow_le_of_isSemiprime hI k (hI.le_of_mul_self_le hsq)

/-- If `I` is semiprime and `J ^ n ≤ I` for any `n : ℕ`, then `J ≤ I`. -/
theorem IsSemiprime.le_of_pow_le {I J : TwoSidedIdeal R} (hI : I.IsSemiprime) {n : ℕ}
    (h : J ^ n ≤ I) : J ≤ I :=
  le_of_two_pow_le_of_isSemiprime hI n ((pow_anti Nat.lt_two_pow_self.le).trans h)

/-- Power characterization of semiprime two-sided ideals. -/
theorem isSemiprime_iff_forall_pow_le {I : TwoSidedIdeal R} :
    I.IsSemiprime ↔ ∀ (J : TwoSidedIdeal R) (n : ℕ), n ≠ 0 → J ^ n ≤ I → J ≤ I :=
  ⟨fun hI _ _ _ h ↦ hI.le_of_pow_le h,
    fun h ↦ ⟨fun {J} hJ ↦ h J 2 (by decide) (by simpa [sq] using hJ)⟩⟩

/-- Elementwise sandwich characterization of semiprime two-sided ideals: `I` is semiprime iff
`(∀ r : R, a * r * a ∈ I) → a ∈ I` for all `a : R`. -/
theorem isSemiprime_iff_forall_mul_mul_mem {I : TwoSidedIdeal R} :
    I.IsSemiprime ↔ ∀ a : R, (∀ r : R, a * r * a ∈ I) → a ∈ I := by
  refine ⟨fun hI a ha ↦ ?_, fun h ↦ ⟨fun {J} hJ a haJ ↦ h a fun r ↦ ?_⟩⟩
  · have hspan : span {a} * span {a} ≤ I := by
      rw [span_singleton_mul_span_singleton, span_le, Set.range_subset_iff]
      exact ha
    exact hI.le_of_mul_self_le hspan (subset_span rfl)
  · exact hJ (mul_mem_mul (J.mul_mem_right a r haJ) haJ)

/-- Left-ideal square characterization of semiprime two-sided ideals. -/
theorem isSemiprime_iff_forall_ideal_sq_le {I : TwoSidedIdeal R} :
    I.IsSemiprime ↔ ∀ L : Ideal R, L ^ 2 ≤ I.asIdeal → L ≤ I.asIdeal := by
  rw [isSemiprime_iff_forall_mul_mul_mem]
  refine ⟨fun h L hL a haL ↦ ?_, fun h a ha ↦ ?_⟩
  · rw [mem_asIdeal]
    refine h a fun r ↦ ?_
    rw [← mem_asIdeal, _root_.mul_assoc]
    have hmul : a * (r * a) ∈ L * L := Ideal.mul_mem_mul haL (L.mul_mem_left r haL)
    rw [Submodule.pow_succ, Submodule.pow_one] at hL
    exact hL hmul
  · have hspan : span {a} * span {a} ≤ I := by
      rw [span_singleton_mul_span_singleton, span_le, Set.range_subset_iff]
      exact ha
    have hsq : (span {a}).asIdeal ^ 2 ≤ I.asIdeal := by
      rw [Submodule.pow_succ, Submodule.pow_one, ← asIdeal_mul]
      exact asIdeal.monotone hspan
    exact mem_asIdeal.mp (h _ hsq (mem_asIdeal.mpr (subset_span rfl)))

/-- Five-way equivalence characterizing semiprime two-sided ideals over a unital ring. -/
theorem isSemiprime_tfae (I : TwoSidedIdeal R) :
    List.TFAE [
      I.IsSemiprime,
      ∀ (J : TwoSidedIdeal R) (n : ℕ), n ≠ 0 → J ^ n ≤ I → J ≤ I,
      ∀ L : Ideal R, L ^ 2 ≤ I.asIdeal → L ≤ I.asIdeal,
      ∀ a : R, (∀ r : R, a * r * a ∈ I) → a ∈ I,
      IsSemiprimeRing (R ⧸ I)] := by
  tfae_have 1 ↔ 2 := isSemiprime_iff_forall_pow_le
  tfae_have 1 ↔ 3 := isSemiprime_iff_forall_ideal_sq_le
  tfae_have 1 ↔ 4 := isSemiprime_iff_forall_mul_mul_mem
  tfae_have 1 ↔ 5 := isSemiprime_iff_isSemiprimeRing_quotient
  tfae_finish

/-- Elementwise characterization of unital semiprime rings: `R` is semiprime iff
`(∀ r : R, a * r * a = 0) → a = 0` for every `a : R`. -/
theorem _root_.isSemiprimeRing_iff_forall_mul_mul_eq_zero :
    IsSemiprimeRing R ↔ ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := by
  simp only [isSemiprimeRing_iff_isSemiprime_bot, isSemiprime_iff_forall_mul_mul_mem, mem_bot R]

/-- Over a unital ring `R`, `P` is completely prime if and only if `R ⧸ P` is a domain
(`IsDomain (R ⧸ P)`). -/
theorem isCompletelyPrime_iff_isDomain_quotient {P : TwoSidedIdeal R} :
    P.IsCompletelyPrime ↔ IsDomain (R ⧸ P) := by
  rw [isCompletelyPrime_iff_nontrivial_and_noZeroDivisors_quotient]
  refine ⟨fun ⟨hnt, hnzd⟩ ↦ ?_, fun h ↦ ⟨h.toNontrivial, inferInstance⟩⟩
  exact
    { __ := hnt
      mul_left_cancel_of_ne_zero := fun {_} ha {_ _} hxy ↦ sub_eq_zero.mp <|
        (hnzd.eq_zero_or_eq_zero_of_mul_eq_zero
          (by dsimp only at hxy; rw [mul_sub, hxy, sub_self])).resolve_left ha
      mul_right_cancel_of_ne_zero := fun {_} ha {_ _} hxy ↦ sub_eq_zero.mp <|
        (hnzd.eq_zero_or_eq_zero_of_mul_eq_zero
          (by dsimp only at hxy; rw [sub_mul, hxy, sub_self])).resolve_right ha }

/-- Over a unital ring `R`, `P` is completely prime if and only if `P.asIdeal` satisfies
`Ideal.IsPrime`. -/
theorem isCompletelyPrime_iff_asIdeal_isPrime {P : TwoSidedIdeal R} :
    P.IsCompletelyPrime ↔ P.asIdeal.IsPrime := by
  rw [isCompletelyPrime_iff, Ideal.isPrime_iff, ← top_asIdeal, asIdeal_injective.ne_iff]
  simp only [mem_asIdeal]

/-- Over a unital ring `R`, every maximal two-sided ideal is prime. -/
theorem IsMaximal.isPrime {M : TwoSidedIdeal R} (hM : M.IsMaximal) : M.IsPrime where
  ne_top' := hM.ne_top
  le_or_le' {I J} hIJ := by
    by_contra! hnot
    have hMI : M ⊔ I = ⊤ := hM.out.2 (M ⊔ I) (lt_of_le_of_ne le_sup_left fun hEq ↦
      hnot.1 (le_sup_right.trans hEq.symm.le))
    have hMJ : M ⊔ J = ⊤ := hM.out.2 (M ⊔ J) (lt_of_le_of_ne le_sup_left fun hEq ↦
      hnot.2 (le_sup_right.trans hEq.symm.le))
    have htop : M ⊔ I * J = ⊤ := sup_mul_eq_top hMI hMJ
    exact hM.ne_top (sup_eq_left.mpr hIJ ▸ htop)

/-- Typeclass instance upgrading a maximal two-sided ideal of a unital ring to a prime ideal. -/
instance (priority := 100) IsMaximal.instIsPrime {M : TwoSidedIdeal R} [hM : M.IsMaximal] :
    M.IsPrime :=
  hM.isPrime

/-- Every primitive two-sided ideal (`P.asIdeal.IsPrimitive`, i.e., annihilator of a simple left
`R`-module) is prime. -/
theorem isPrime_of_isPrimitive {P : TwoSidedIdeal R} (hP : P.asIdeal.IsPrimitive) : P.IsPrime := by
  rw [isPrime_iff_forall_mul_mul_mem]
  refine ⟨fun htop ↦ hP.ne_top (by rw [htop, top_asIdeal]), fun a b hab ↦ ?_⟩
  simpa only [mem_asIdeal] using
    hP.mem_or_mem_of_forall_mul_mul_mem fun r ↦ mem_asIdeal.mpr (hab r)

/-- Every unital ring with zero Jacobson radical (`Ring.jacobson R = ⊥`) is a semiprime ring. -/
theorem _root_.isSemiprimeRing_of_jacobson_eq_bot (hJ : Ring.jacobson R = ⊥) :
    IsSemiprimeRing R := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨I, hI, haI⟩ :=
    (TauCeti.Ring.jacobson_eq_bot_iff_forall_ne_zero_exists_isPrimitive_notMem R).mp hJ a ha0
  let := hI.isTwoSided
  have hP : I.toTwoSided.IsPrime := isPrime_of_isPrimitive (by simpa using hI)
  have ha_mem : a ∈ I.toTwoSided :=
    (hP.mem_or_mem_of_forall_mul_mul_mem fun r ↦ by
      rw [ha r]; exact I.toTwoSided.zero_mem).elim id id
  exact haI (Ideal.mem_toTwoSided.mp ha_mem)

end UnitalRing

end TwoSidedIdeal

namespace IsSimpleRing

/-- Every simple unital ring is a prime ring. -/
instance (priority := 100) toIsPrimeRing {R : Type*} [Ring R] [IsSimpleRing R] : IsPrimeRing R :=
  ⟨(TwoSidedIdeal.isMaximal_bot_iff_isSimpleRing.mpr inferInstance).isPrime⟩

end IsSimpleRing

namespace IsSemisimpleRing

/-- Every semisimple ring is a semiprime ring. -/
instance (priority := 100) toIsSemiprimeRing {R : Type*} [Ring R] [IsSemisimpleRing R] :
    IsSemiprimeRing R :=
  isSemiprimeRing_of_jacobson_eq_bot (IsSemisimpleRing.jacobson_eq_bot (R := R))

end IsSemisimpleRing

namespace TwoSidedIdeal

section CenterAndCommRing

/-- Contraction of a prime two-sided ideal `P` of an associative unital `k`-algebra `A` to its
center `Subalgebra.center k A` is a prime ideal of `Subalgebra.center k A`. -/
theorem comap_center_isPrime {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (P : TwoSidedIdeal A) [hP : P.IsPrime] :
    (P.asIdeal.comap ((Subalgebra.center k A).val : Subalgebra.center k A →+* A)).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ hP.ne_top ?_, fun {z₁ z₂} hz ↦ ?_⟩
  · rw [← P.one_mem_iff]
    have h1 : (1 : Subalgebra.center k A) ∈ P.asIdeal.comap (Subalgebra.center k A).val :=
      htop ▸ Submodule.mem_top
    simpa [Ideal.mem_comap] using h1
  · simp only [Ideal.mem_comap, RingHom.coe_coe, Subalgebra.coe_val, MulMemClass.coe_mul,
      mem_asIdeal] at hz ⊢
    refine hP.mem_or_mem_of_forall_mul_mul_mem fun a ↦ ?_
    have hcomm : a * (z₂ : A) = (z₂ : A) * a := Subalgebra.mem_center_iff.mp z₂.property a
    rw [_root_.mul_assoc, hcomm, ← _root_.mul_assoc]
    exact P.mul_mem_right (z₁ * z₂) a hz

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, prime and completely prime two-sided ideals coincide. -/
theorem isPrime_iff_isCompletelyPrime {P : TwoSidedIdeal R} :
    P.IsPrime ↔ P.IsCompletelyPrime := by
  refine ⟨fun hP ↦ ⟨hP.ne_top, fun {a b} hab ↦ ?_⟩, IsCompletelyPrime.isPrime⟩
  refine hP.mem_or_mem_of_forall_mul_mul_mem fun r ↦ ?_
  have heq : a * r * b = r * (a * b) := by ring
  rw [heq]
  exact P.mul_mem_left r (a * b) hab

/-- Over a commutative ring `R`, `P : TwoSidedIdeal R` is prime iff `P.asIdeal` is prime. -/
theorem isPrime_iff_asIdeal_isPrime {P : TwoSidedIdeal R} :
    P.IsPrime ↔ P.asIdeal.IsPrime :=
  isPrime_iff_isCompletelyPrime.trans isCompletelyPrime_iff_asIdeal_isPrime

/-- Over a commutative ring `R`, `I : TwoSidedIdeal R` is semiprime iff `I.asIdeal` is radical. -/
theorem isSemiprime_iff_asIdeal_isRadical {I : TwoSidedIdeal R} :
    I.IsSemiprime ↔ I.asIdeal.IsRadical := by
  rw [isSemiprime_iff_forall_mul_mul_mem, Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  refine ⟨fun h a ha ↦ mem_asIdeal.mpr (h a fun r ↦ ?_), fun h a ha ↦ ?_⟩
  · have heq : a * r * a = r * a ^ 2 := by ring
    rw [heq]
    exact I.mul_mem_left r (a ^ 2) (mem_asIdeal.mp ha)
  · have ha2 : a ^ 2 ∈ I.asIdeal := by
      simpa [sq] using mem_asIdeal.mpr (ha 1)
    exact mem_asIdeal.mp (h a ha2)

end CommRing

end CenterAndCommRing

/-! ### 5. Morita matrix invariance and sharp separating witnesses -/

section MatrixInvariance

variable {R : Type*} [Ring R] {n : Type*} [Fintype n] [Nonempty n]

/-- **Morita invariance of prime ideals**: for a nonempty finite index type `n`, `I.matrix n` is
prime in `Matrix n n R` if and only if `I` is prime in `R`. -/
theorem matrix_isPrime_iff {I : TwoSidedIdeal R} :
    (I.matrix n).IsPrime ↔ I.IsPrime := by
  classical
  let e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R) := orderIsoMatrix
  have he : ∀ J : TwoSidedIdeal R, e J = J.matrix n := fun _ ↦ rfl
  rw [isPrime_iff, isPrime_iff]
  have htop : I.matrix n = ⊤ ↔ I = ⊤ := by
    rw [← matrix_top n (R := R), ← he, ← he]
    exact e.injective.eq_iff
  refine and_congr htop.not ⟨fun h J₁ J₂ hJ ↦ ?_, fun h K₁ K₂ hK ↦ ?_⟩
  · have hmat : J₁.matrix n * J₂.matrix n ≤ I.matrix n := by
      rw [← matrix_mul n J₁ J₂]
      exact matrix_monotone n hJ
    exact (h hmat).imp (fun h1 ↦ e.map_rel_iff.mp h1) (fun h2 ↦ e.map_rel_iff.mp h2)
  · have hpre : e.symm K₁ * e.symm K₂ ≤ I := by
      apply e.map_rel_iff.mp
      change (e.symm K₁ * e.symm K₂).matrix n ≤ I.matrix n
      rw [matrix_mul n]
      change e (e.symm K₁) * e (e.symm K₂) ≤ I.matrix n
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    rcases h hpre with h1 | h2
    · left; rw [← e.apply_symm_apply K₁]; exact e.monotone h1
    · right; rw [← e.apply_symm_apply K₂]; exact e.monotone h2

/-- **Morita invariance of semiprime ideals**: for a nonempty finite index type `n`, `I.matrix n`
is semiprime in `Matrix n n R` if and only if `I` is semiprime in `R`. -/
theorem matrix_isSemiprime_iff {I : TwoSidedIdeal R} :
    (I.matrix n).IsSemiprime ↔ I.IsSemiprime := by
  classical
  let e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R) := orderIsoMatrix
  rw [isSemiprime_iff, isSemiprime_iff]
  refine ⟨fun h J hJ ↦ ?_, fun h K hK ↦ ?_⟩
  · have hmat : J.matrix n * J.matrix n ≤ I.matrix n := by
      rw [← matrix_mul n J J]; exact matrix_monotone n hJ
    exact e.map_rel_iff.mp (h hmat)
  · have hpre : e.symm K * e.symm K ≤ I := by
      apply e.map_rel_iff.mp
      change (e.symm K * e.symm K).matrix n ≤ I.matrix n
      rw [matrix_mul n]
      change e (e.symm K) * e (e.symm K) ≤ I.matrix n
      rwa [e.apply_symm_apply]
    rw [← e.apply_symm_apply K]
    exact e.monotone (h hpre)

/-- For a nonempty finite index type `n`, `Matrix n n R` is a prime ring iff `R` is. -/
theorem _root_.matrix_isPrimeRing_iff :
    IsPrimeRing (Matrix n n R) ↔ IsPrimeRing R := by
  rw [isPrimeRing_iff_isPrime_bot, isPrimeRing_iff_isPrime_bot,
    ← matrix_bot n (R := R), matrix_isPrime_iff]

/-- For a nonempty finite index type `n`, `Matrix n n R` is a semiprime ring iff `R` is. -/
theorem _root_.matrix_isSemiprimeRing_iff :
    IsSemiprimeRing (Matrix n n R) ↔ IsSemiprimeRing R := by
  rw [isSemiprimeRing_iff_isSemiprime_bot, isSemiprimeRing_iff_isSemiprime_bot,
    ← matrix_bot n (R := R), matrix_isSemiprime_iff]

end MatrixInvariance

section Witnesses

/-- In `Matrix (Fin 2) (Fin 2) ℚ`, the zero two-sided ideal `⊥` is prime (and maximal). -/
theorem isPrime_bot_matrix_rat :
    (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)).IsPrime :=
  isMaximal_bot_matrix_rat.isPrime

/-- Sharp separating witness: `(⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ))` is prime, yet
**not** completely prime because `E_{01} * E_{01} = 0` with `E_{01} ≠ 0`. -/
theorem not_isCompletelyPrime_bot_matrix_rat :
    ¬ (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)).IsCompletelyPrime := by
  intro hcp
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have hsq : e₀₁ * e₀₁ ∈ (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [mem_bot]
    ext i j; fin_cases i <;> fin_cases j <;> simp [e₀₁, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : e₀₁ = 0 := (mem_bot _).mp ((hcp.mem_or_mem hsq).elim id id)
  have h1 : (e₀₁ 0 1 : ℚ) = 0 := congr($h0 0 1)
  simp [e₀₁] at h1

/-- Positive witness for `IsCompletelyPrime` on a nontrivial ring: `(⊥ : TwoSidedIdeal ℤ)` is
completely prime. -/
theorem isCompletelyPrime_bot_int : (⊥ : TwoSidedIdeal ℤ).IsCompletelyPrime := by
  rw [isCompletelyPrime_iff_isDomain_quotient]
  have heq : ℤ ⧸ (⊥ : TwoSidedIdeal ℤ) ≃+* ℤ :=
    quotientKerEquivOfSurjective (NonUnitalRingHom.id ℤ) Function.surjective_id |>.symm.trans
      (quotEquivOfEq (by ext x; simp [mem_ker])) |>.symm
  exact heq.isDomain ℤ

/-- Sharp separating witness in `Matrix (Fin 2) (Fin 2) ℤ`: `M₂(6ℤ)` is semiprime. -/
theorem isSemiprime_matrix_span_six_int :
    ((Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2)).IsSemiprime := by
  rw [matrix_isSemiprime_iff, isSemiprime_iff_asIdeal_isRadical, Ideal.asIdeal_toTwoSided,
    Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  intro x hx
  rw [Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  set q : ℤ := x / 6
  set r : ℤ := x % 6
  have hxr : x = 6 * q + r := by omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr
  · exact ⟨q, by omega⟩
  · set s : ℤ := 6 * (q * q) + 2 * q
    have hlin : 6 * s + 1 = 6 * k := by dsimp only [s]; rw [hxr, hr] at hk; linarith
    omega
  · set s : ℤ := 6 * (q * q) + 4 * q
    have hlin : 6 * s + 4 = 6 * k := by dsimp only [s]; rw [hxr, hr] at hk; linarith
    omega
  · set s : ℤ := 6 * (q * q) + 6 * q + 1
    have hlin : 6 * s + 3 = 6 * k := by dsimp only [s]; rw [hxr, hr] at hk; linarith
    omega
  · set s : ℤ := 6 * (q * q) + 8 * q + 2
    have hlin : 6 * s + 4 = 6 * k := by dsimp only [s]; rw [hxr, hr] at hk; linarith
    omega
  · set s : ℤ := 6 * (q * q) + 10 * q + 4
    have hlin : 6 * s + 1 = 6 * k := by dsimp only [s]; rw [hxr, hr] at hk; linarith
    omega

/-- Sharp separating witness in `Matrix (Fin 2) (Fin 2) ℤ`: `M₂(6ℤ)` is **not** prime (so
semiprime does not imply prime). -/
theorem not_isPrime_matrix_span_six_int :
    ¬ ((Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2)).IsPrime := by
  rw [matrix_isPrime_iff, isPrime_iff_asIdeal_isPrime, Ideal.asIdeal_toTwoSided]
  intro hP
  have h23 : (2 : ℤ) * 3 ∈ Ideal.span {(6 : ℤ)} := Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
  rcases hP.mem_or_mem h23 with h2 | h3
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2; omega
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h3; omega

/-- Negative `[Nontrivial]` witness in `Matrix (Fin 2) (Fin 2) ℤ`: `M₂(4ℤ)` is **not**
semiprime. -/
theorem not_isSemiprime_matrix_span_four_int :
    ¬ ((Ideal.span {(4 : ℤ)}).toTwoSided.matrix (Fin 2)).IsSemiprime := by
  rw [matrix_isSemiprime_iff, isSemiprime_iff_forall_mul_mul_mem]
  intro h
  have h2 : (2 : ℤ) ∈ (Ideal.span {(4 : ℤ)}).toTwoSided :=
    h 2 fun r ↦ Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨r, by ring⟩)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp h2)
  omega

end Witnesses

end TwoSidedIdeal
