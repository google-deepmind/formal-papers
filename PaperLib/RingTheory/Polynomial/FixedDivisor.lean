module

public import PaperLib.RingTheory.DedekindDomain.HalfFactorial
public import PaperLib.RingTheory.Polynomial.IntValued
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import PaperLib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.IntegralDomain

/-!
# Fixed Divisors, Membership Criterion, and Bounded Factorization in Integer-Valued Polynomials

Given a commutative ring `D` with fraction ring `K`, this module develops the fixed-divisor theory
for polynomials in `D[X]` and integer-valued polynomials in `Polynomial.intValued D K`:

1. **Fixed divisor ideals**: the polynomial fixed divisor
   `Polynomial.fixedDivisorPoly D f:= Ideal.span (Set.range fun a: D ↦ f.eval a)` over any
   commutative semiring `D`, the integer-valued fixed divisor `Polynomial.fixedDivisor F` over
   `(D, K)` with `IsFractionRing D K`, and image-primitivity `Polynomial.IsImagePrimitive F`
   (`fixedDivisor F = ⊤`), together with prime-ideal, height-one-spectrum, and PID prime-element
   characterizations and concrete witnesses (`1` and `2: intValued ℤ ℚ`).
2. **Membership and divisibility criterion**: exact
   equivalence between `C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K`,
   `fixedDivisorPoly D f ≤ Ideal.span {b}`, and pointwise divisibility `∀ a: D, b ∣ f.eval a`,
   together with divisibility by scalar multiples `algebraMap D (intValued D K) d ∣ F` and clean
   evaluation identities for scalar quotients.
3. **Primes dividing the fixed divisor**: if a prime
   ideal `P` of `D` contains `fixedDivisorPoly D f`, then either `f ∈ P.map C` or the quotient
   `D ⧸ P` is finite of cardinality at most `f.natDegree`, with the prime-element corollary
   `Polynomial.prime_dvd_eval_imp`.
4. **Units and bounded factorization monoid structure**:
   characterization of units of `intValued D K` as units of `D`, and proof that `intValued D K` is
   a bounded factorization monoid (`IsBoundedFactorizationMonoid`) whenever `D` is a Dedekind
   domain with fraction field `K` (yielding `IsAtomicMonoid` and `WfDvdMonoid` automatically).

## Main declarations

* `Polynomial.fixedDivisorPoly`, `Polynomial.fixedDivisorPoly_def`,
  `Polynomial.fixedDivisorPoly_le_iff`, `Polynomial.eval_mem_fixedDivisorPoly`,
  `Polynomial.mem_range_eval_mem_fixedDivisorPoly`: fixed divisor ideal of `f: D[X]`.
* `Polynomial.fixedDivisor`, `Polynomial.fixedDivisor_def`, `Polynomial.fixedDivisor_le_iff`,
  `Polynomial.eval_mem_fixedDivisor`, `Polynomial.fixedDivisor_toIntValuedAlgHom`,
  `Polynomial.fixedDivisor_one`, `Polynomial.fixedDivisor_zero`,
  `Polynomial.fixedDivisor_algebraMap`, `Polynomial.fixedDivisor_C_algebraMap`: fixed divisor
  ideal of `F: intValued D K`.
* `Polynomial.IsImagePrimitive`, `Polynomial.isImagePrimitive_def`,
  `Polynomial.isImagePrimitive_iff`, `Polynomial.isImagePrimitive_iff_forall_isPrime`,
  `Polynomial.IsImagePrimitive.not_le_prime`,
  `Polynomial.isImagePrimitive_iff_forall_heightOneSpectrum`,
  `Polynomial.isImagePrimitive_iff_forall_prime`, `Polynomial.isImagePrimitive_one`,
  `Polynomial.not_isImagePrimitive_two_intValued`: image-primitive integer-valued polynomials.
* `Polynomial.C_inv_mul_map_mem_intValued_iff`,
  `Polynomial.C_inv_mul_map_mem_intValued_iff_forall_dvd`,
  `Polynomial.C_inv_mul_map_mem_intValued_iff_dvd_generator`,
  `Polynomial.algebraMap_dvd_intValued_iff`,
  `Polynomial.mul_intValuedEvalAlgHom_C_inv_mul_map`,
  `Polynomial.mul_intValuedEvalAlgHom_C_inv_mul`: fixed-divisor membership and divisibility
  criteria.
* `Polynomial.fixedDivisorPoly_le_prime_imp`, `Polynomial.prime_dvd_eval_imp`: dichotomy for prime
  ideals and prime elements dividing all polynomial values.
* `Polynomial.isUnit_algebraMap_intValued_iff`, `Polynomial.isUnit_intValued_iff`,
  `Polynomial.isUnit_intValued_iff_natDegree_eq_zero_and`,
  `Polynomial.instIsBoundedFactorizationMonoidIntValued`: unit group identification and bounded
  factorization monoid instance on `intValued D K`.

## References

* Sarah Nakato, Roswitha Rissner, *Irreducible integer-valued polynomials with prescribed
  minimal power that factors non-uniquely*, arXiv:2405.16131 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Polynomial

/-! ### Fixed divisor ideals and image-primitivity -/

section FixedDivisorPoly

variable (D : Type*) [CommSemiring D]

/-- The fixed divisor ideal `d(f)` of a polynomial `f : D[X]`, generated in `D` by all point
evaluations `{f.eval a | a : D}`. -/
@[expose] def fixedDivisorPoly (f : D[X]) : Ideal D :=
  Ideal.span (Set.range fun a : D ↦ f.eval a)

/-- Definitional unfolding of `Polynomial.fixedDivisorPoly`. -/
theorem fixedDivisorPoly_def (f : D[X]) :
    fixedDivisorPoly D f = Ideal.span (Set.range fun a : D ↦ f.eval a) := rfl

variable {D}

/-- An ideal `I : Ideal D` contains `fixedDivisorPoly D f` if and only if `f.eval a ∈ I` for every
`a : D`. -/
@[simp, grind =]
theorem fixedDivisorPoly_le_iff {f : D[X]} {I : Ideal D} :
    fixedDivisorPoly D f ≤ I ↔ ∀ a : D, f.eval a ∈ I := by
  rw [fixedDivisorPoly_def, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- Every point evaluation `f.eval a` lies in `fixedDivisorPoly D f`. -/
theorem eval_mem_fixedDivisorPoly (f : D[X]) (a : D) : f.eval a ∈ fixedDivisorPoly D f :=
  Ideal.subset_span ⟨a, rfl⟩

/-- Any element in the evaluation range `Set.range fun a : D ↦ f.eval a` belongs to
`fixedDivisorPoly D f`. -/
theorem mem_range_eval_mem_fixedDivisorPoly {f : D[X]} {r : D}
    (hr : r ∈ Set.range fun a : D ↦ f.eval a) : r ∈ fixedDivisorPoly D f :=
  Ideal.subset_span hr

/-- `fixedDivisorPoly D f` is contained in the principal ideal `Ideal.span {b}` if and only if `b`
divides `f.eval a` for every `a : D`. -/
theorem fixedDivisorPoly_le_span_singleton_iff {f : D[X]} {b : D} :
    fixedDivisorPoly D f ≤ Ideal.span {b} ↔ ∀ a : D, b ∣ f.eval a := by
  simp only [fixedDivisorPoly_le_iff, Ideal.mem_span_singleton]

/-- The fixed divisor ideal of `0 : D[X]` is `⊥`. -/
@[simp]
theorem fixedDivisorPoly_zero : fixedDivisorPoly D (0 : D[X]) = ⊥ :=
  le_bot_iff.mp (fixedDivisorPoly_le_iff.mpr fun _ ↦ by simp)

/-- The fixed divisor ideal of `1 : D[X]` is `⊤`. -/
@[simp]
theorem fixedDivisorPoly_one : fixedDivisorPoly D (1 : D[X]) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr
    (by simpa only [eval_one] using eval_mem_fixedDivisorPoly (1 : D[X]) 0)

/-- The fixed divisor ideal of a constant polynomial `C d` is `Ideal.span {d}`. -/
@[simp]
theorem fixedDivisorPoly_C (d : D) : fixedDivisorPoly D (C d) = Ideal.span {d} := by
  apply le_antisymm
  · exact fixedDivisorPoly_le_iff.mpr fun a ↦ by rw [eval_C]; exact Ideal.subset_span rfl
  · rw [Ideal.span_singleton_le_iff_mem]
    simpa only [eval_C] using eval_mem_fixedDivisorPoly (C d) 0

end FixedDivisorPoly

section FixedDivisor

variable {D K : Type*} [CommRing D] [CommRing K] [Algebra D K] [IsFractionRing D K]

/-- The fixed divisor ideal `d(F)` of an integer-valued polynomial `F : intValued D K`, generated
in `D` by all point values `{intValuedEvalAlgHom (IsFractionRing.injective D K) a F | a : D}`. -/
@[expose] noncomputable def fixedDivisor (F : intValued D K) : Ideal D :=
  Ideal.span (Set.range fun a : D ↦ intValuedEvalAlgHom (IsFractionRing.injective D K) a F)

/-- Definitional unfolding of `Polynomial.fixedDivisor`. -/
theorem fixedDivisor_def (F : intValued D K) :
    fixedDivisor F =
      Ideal.span (Set.range fun a : D ↦ intValuedEvalAlgHom (IsFractionRing.injective D K) a F) :=
  rfl

/-- An ideal `I : Ideal D` contains `fixedDivisor F` if and only if
`intValuedEvalAlgHom (IsFractionRing.injective D K) a F ∈ I` for every `a : D`. -/
@[simp, grind =]
theorem fixedDivisor_le_iff {F : intValued D K} {I : Ideal D} :
    fixedDivisor F ≤ I ↔
      ∀ a : D, intValuedEvalAlgHom (IsFractionRing.injective D K) a F ∈ I := by
  rw [fixedDivisor_def, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- Every point value `intValuedEvalAlgHom (IsFractionRing.injective D K) a F` belongs to
`fixedDivisor F`. -/
theorem eval_mem_fixedDivisor (F : intValued D K) (a : D) :
    intValuedEvalAlgHom (IsFractionRing.injective D K) a F ∈ fixedDivisor F :=
  Ideal.subset_span ⟨a, rfl⟩

/-- Pushing a polynomial `f : D[X]` into `intValued D K` preserves the fixed divisor ideal. -/
@[simp]
theorem fixedDivisor_toIntValuedAlgHom (f : D[X]) :
    fixedDivisor (toIntValuedAlgHom D K f) = fixedDivisorPoly D f := by
  simp [fixedDivisor_def, fixedDivisorPoly_def]

/-- The fixed divisor ideal of `1 : intValued D K` is `⊤`. -/
@[simp]
theorem fixedDivisor_one : fixedDivisor (1 : intValued D K) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr <| by
    simpa only [map_one] using eval_mem_fixedDivisor (1 : intValued D K) 0

/-- The fixed divisor ideal of `0 : intValued D K` is `⊥`. -/
@[simp]
theorem fixedDivisor_zero : fixedDivisor (0 : intValued D K) = ⊥ :=
  le_bot_iff.mp (fixedDivisor_le_iff.mpr fun _ ↦ by simp)

/-- The fixed divisor ideal of a scalar constant `algebraMap D (intValued D K) d` is
`Ideal.span {d}`. -/
@[simp]
theorem fixedDivisor_algebraMap (d : D) :
    fixedDivisor (algebraMap D (intValued D K) d) = Ideal.span {d} := by
  apply le_antisymm
  · refine fixedDivisor_le_iff.mpr fun a ↦ ?_
    rw [(intValuedEvalAlgHom (IsFractionRing.injective D K) a).commutes d]
    exact Ideal.subset_span rfl
  · rw [Ideal.span_singleton_le_iff_mem]
    have h0 := eval_mem_fixedDivisor (algebraMap D (intValued D K) d) 0
    rwa [(intValuedEvalAlgHom (IsFractionRing.injective D K) 0).commutes d] at h0

/-- The fixed divisor ideal of `⟨C (algebraMap D K d), C_algebraMap_mem_intValued d⟩` is
`Ideal.span {d}`. -/
theorem fixedDivisor_C_algebraMap (d : D) :
    fixedDivisor (⟨C (algebraMap D K d), C_algebraMap_mem_intValued d⟩ : intValued D K) =
      Ideal.span {d} :=
  fixedDivisor_algebraMap d

/-- An integer-valued polynomial `F : intValued D K` is *image-primitive* if its fixed divisor
ideal `fixedDivisor F` is the unit ideal `⊤`. -/
@[expose] def IsImagePrimitive (F : intValued D K) : Prop :=
  fixedDivisor F = ⊤

/-- Definitional unfolding of `Polynomial.IsImagePrimitive`. -/
theorem isImagePrimitive_def (F : intValued D K) :
    IsImagePrimitive F = (fixedDivisor F = ⊤) := rfl

/-- Logical characterization of `Polynomial.IsImagePrimitive`. -/
@[grind =]
theorem isImagePrimitive_iff {F : intValued D K} :
    IsImagePrimitive F ↔ fixedDivisor F = ⊤ := Iff.rfl

/-- An integer-valued polynomial `F` is image-primitive if and only if no prime ideal of `D`
contains `fixedDivisor F`. -/
theorem isImagePrimitive_iff_forall_isPrime {F : intValued D K} :
    IsImagePrimitive F ↔ ∀ P : Ideal D, P.IsPrime → ¬ fixedDivisor F ≤ P := by
  rw [isImagePrimitive_iff]
  refine ⟨fun h P hP hle ↦ hP.ne_top (top_unique (h ▸ hle)), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨M, hM, hFM⟩ := Ideal.exists_le_maximal (fixedDivisor F) hne
  exact h M hM.isPrime hFM

/-- If `F` is image-primitive, no prime ideal of `D` contains `fixedDivisor F`. -/
theorem IsImagePrimitive.not_le_prime {F : intValued D K} (hF : IsImagePrimitive F)
    {P : Ideal D} [P.IsPrime] : ¬ fixedDivisor F ≤ P :=
  isImagePrimitive_iff_forall_isPrime.mp hF P ‹_›

/-- The multiplicative identity `1 : intValued D K` is image-primitive. -/
@[simp]
theorem isImagePrimitive_one : IsImagePrimitive (1 : intValued D K) := by
  rw [isImagePrimitive_iff, fixedDivisor_one]

/-- The constant element `2 : intValued ℤ ℚ` is not image-primitive. -/
theorem not_isImagePrimitive_two_intValued : ¬ IsImagePrimitive (2 : intValued ℤ ℚ) := by
  rw [isImagePrimitive_iff]
  have h2 : (2 : intValued ℤ ℚ) = algebraMap ℤ (intValued ℤ ℚ) 2 := by simp
  rw [h2, fixedDivisor_algebraMap, Ideal.span_singleton_eq_top]
  intro hu
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

end FixedDivisor

section InfiniteEval

private lemma exists_eval_ne_zero_of_infinite {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [Infinite D] {x : intValued D K} (hx : x ≠ 0) :
    ∃ a : D, intValuedEvalAlgHom (IsFractionRing.injective D K) a x ≠ 0 := by
  have hxK : (x : K[X]) ≠ 0 := Subtype.coe_injective.ne hx
  have hfin : {a : D | (x : K[X]).IsRoot (algebraMap D K a)}.Finite :=
    (finite_setOfPred_isRoot hxK).preimage (IsFractionRing.injective D K).injOn
  obtain ⟨a, _, ha⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ hfin.toFinset
  refine ⟨a, fun h0 ↦ ha ?_⟩
  rw [Set.Finite.mem_toFinset]
  change (x : K[X]).eval (algebraMap D K a) = 0
  rw [← algebraMap_intValuedEvalAlgHom (IsFractionRing.injective D K) a x, h0, map_zero]

private lemma fixedDivisor_ne_bot_of_infinite {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [Infinite D] {F : intValued D K} (hF : F ≠ 0) :
    fixedDivisor F ≠ ⊥ := by
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_infinite hF
  intro hbot
  have hmem : intValuedEvalAlgHom (IsFractionRing.injective D K) a F ∈ fixedDivisor F :=
    eval_mem_fixedDivisor F a
  rw [hbot, Ideal.mem_bot] at hmem
  exact ha hmem

end InfiniteEval

section ImagePrimitiveCriteria

/-- Over a Dedekind domain `D` that is not a field, a nonzero `F : intValued D K` is
image-primitive if and only if no height-one prime of `D` contains `fixedDivisor F`. -/
theorem isImagePrimitive_iff_forall_heightOneSpectrum {D K : Type*} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (hNF : ¬ IsField D) {F : intValued D K} (hF : F ≠ 0) :
    IsImagePrimitive F ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum D, ¬ fixedDivisor F ≤ v.asIdeal := by
  have hinf : Infinite D :=
    not_finite_iff_infinite.mp fun _ ↦ hNF (Finite.isField_of_domain D)
  rw [isImagePrimitive_iff_forall_isPrime]
  refine ⟨fun h v ↦ h v.asIdeal v.isPrime, fun h P hP hFP ↦ ?_⟩
  have hP0 : P ≠ ⊥ := fun hbot ↦ fixedDivisor_ne_bot_of_infinite hF (le_bot_iff.mp (hbot ▸ hFP))
  exact h ⟨P, hP, hP0⟩ hFP

/-- Over a principal ideal domain `D` that is not a field, a nonzero `F : intValued D K` is
image-primitive if and only if no prime element `p : D` divides every evaluation
`intValuedEvalAlgHom (IsFractionRing.injective D K) a F`. -/
theorem isImagePrimitive_iff_forall_prime {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    (hNF : ¬ IsField D) {F : intValued D K} (hF : F ≠ 0) :
    IsImagePrimitive F ↔
      ∀ p : D, Prime p → ¬ ∀ a : D, p ∣ intValuedEvalAlgHom (IsFractionRing.injective D K) a F := by
  have hinf : Infinite D :=
    not_finite_iff_infinite.mp fun _ ↦ hNF (Finite.isField_of_domain D)
  rw [isImagePrimitive_iff_forall_isPrime]
  refine ⟨fun h p hp hdvd ↦ ?_, fun h P hP hFP ↦ ?_⟩
  · have hP : (Ideal.span {p}).IsPrime := Ideal.isPrime_span_singleton_of_prime hp
    exact h (Ideal.span {p}) hP
      (fixedDivisor_le_iff.mpr fun a ↦ Ideal.mem_span_singleton.mpr (hdvd a))
  · have hP0 : P ≠ ⊥ := fun hbot ↦ fixedDivisor_ne_bot_of_infinite hF (le_bot_iff.mp (hbot ▸ hFP))
    obtain ⟨p, rfl⟩ := Submodule.IsPrincipal.principal P
    have hp0 : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hP0
    have hp : Prime p := (Ideal.span_singleton_prime hp0).mp hP
    exact h p hp fun a ↦ Ideal.mem_span_singleton.mp (hFP (eval_mem_fixedDivisor F a))

end ImagePrimitiveCriteria

/-! ### Fixed-divisor membership and divisibility criterion -/

section MembershipCriterion

variable {D K : Type*} [CommRing D] [Field K] [Algebra D K] [IsFractionRing D K]

private lemma algebraMap_ne_zero_of_ne_zero {b : D} (hb : b ≠ 0) :
    algebraMap D K b ≠ 0 :=
  (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hb

/-- For `f : D[X]` and `b ≠ 0` in `D`, `C (algebraMap D K b)⁻¹ * f.map (algebraMap D K)` is
`D`-valued if and only if `b` divides `f.eval a` for every `a : D`. -/
theorem C_inv_mul_map_mem_intValued_iff_forall_dvd {f : D[X]} {b : D} (hb : b ≠ 0) :
    C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K ↔
      ∀ a : D, b ∣ f.eval a := by
  have hbK : algebraMap D K b ≠ 0 := algebraMap_ne_zero_of_ne_zero hb
  rw [mem_intValued_iff]
  refine forall_congr' fun a ↦ ?_
  rw [eval_mul, eval_C, eval_map, eval₂_at_apply]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, IsFractionRing.injective D K ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  · rw [map_mul, hy, ← mul_assoc, mul_inv_cancel₀ hbK, one_mul]
  · rw [hy, map_mul, ← mul_assoc, inv_mul_cancel₀ hbK, one_mul]

/-- For `f : D[X]` and `b ≠ 0` in `D`, `C (algebraMap D K b)⁻¹ * f.map (algebraMap D K)` lies in
`intValued D K` if and only if `fixedDivisorPoly D f ≤ Ideal.span {b}`. -/
theorem C_inv_mul_map_mem_intValued_iff {f : D[X]} {b : D} (hb : b ≠ 0) :
    C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K ↔
      fixedDivisorPoly D f ≤ Ideal.span {b} :=
  (C_inv_mul_map_mem_intValued_iff_forall_dvd hb).trans fixedDivisorPoly_le_span_singleton_iff.symm

/-- When `fixedDivisorPoly D f = Ideal.span {d}` and `b ≠ 0`,
`C (algebraMap D K b)⁻¹ * f.map (algebraMap D K)` lies in `intValued D K` iff `b ∣ d`. -/
theorem C_inv_mul_map_mem_intValued_iff_dvd_generator {f : D[X]} {b d : D} (hb : b ≠ 0)
    (hfd : fixedDivisorPoly D f = Ideal.span {d}) :
    C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K ↔ b ∣ d := by
  rw [C_inv_mul_map_mem_intValued_iff hb, hfd, Ideal.span_singleton_le_span_singleton]

/-- For `b ≠ 0` and `d` in `D`, `C (algebraMap D K b)⁻¹ * C (algebraMap D K d)` lies in
`intValued D K` if and only if `b ∣ d`. -/
theorem C_inv_mul_C_algebraMap_mem_intValued_iff {b d : D} (hb : b ≠ 0) :
    C (algebraMap D K b)⁻¹ * C (algebraMap D K d) ∈ intValued D K ↔ b ∣ d := by
  simpa only [map_C] using
    C_inv_mul_map_mem_intValued_iff_dvd_generator hb (fixedDivisorPoly_C d)

/-- Pointwise evaluation identity for `⟨C (algebraMap D K b)⁻¹ * f.map (algebraMap D K), hmem⟩`:
multiplying its `D`-evaluation at `a` by `b` recovers `f.eval a`. -/
theorem mul_intValuedEvalAlgHom_C_inv_mul_map {f : D[X]} {b : D} (hb : b ≠ 0)
    (hmem : C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K) (a : D) :
    b * intValuedEvalAlgHom (IsFractionRing.injective D K) a
      ⟨C (algebraMap D K b)⁻¹ * f.map (algebraMap D K), hmem⟩ = f.eval a := by
  have hbK : algebraMap D K b ≠ 0 := algebraMap_ne_zero_of_ne_zero hb
  apply IsFractionRing.injective D K
  rw [map_mul, algebraMap_intValuedEvalAlgHom]
  change algebraMap D K b *
      (C (algebraMap D K b)⁻¹ * f.map (algebraMap D K)).eval (algebraMap D K a) =
    algebraMap D K (f.eval a)
  rw [eval_mul, eval_C, eval_map, eval₂_at_apply, ← mul_assoc, mul_inv_cancel₀ hbK, one_mul]

/-- For `F : intValued D K` and `d ≠ 0` in `D`, `C (algebraMap D K d)⁻¹ * (F : K[X])` belongs
to `intValued D K` if and only if `fixedDivisor F ≤ Ideal.span {d}`. -/
theorem C_inv_mul_mem_intValued_iff {F : intValued D K} {d : D} (hd : d ≠ 0) :
    C (algebraMap D K d)⁻¹ * (F : K[X]) ∈ intValued D K ↔ fixedDivisor F ≤ Ideal.span {d} := by
  have hdK : algebraMap D K d ≠ 0 := algebraMap_ne_zero_of_ne_zero hd
  rw [mem_intValued_iff, fixedDivisor_le_iff]
  refine forall_congr' fun a ↦ ?_
  rw [eval_mul, eval_C, ← algebraMap_intValuedEvalAlgHom (IsFractionRing.injective D K) a F,
    Ideal.mem_span_singleton]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, IsFractionRing.injective D K ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  · rw [map_mul, hy, ← mul_assoc, mul_inv_cancel₀ hdK, one_mul]
  · rw [hy, map_mul, ← mul_assoc, inv_mul_cancel₀ hdK, one_mul]

/-- Pointwise evaluation identity for `⟨C (algebraMap D K d)⁻¹ * (F : K[X]), hmem⟩`:
multiplying its `D`-evaluation at `a` by `d` recovers the `D`-evaluation of `F` at `a`. -/
theorem mul_intValuedEvalAlgHom_C_inv_mul {F : intValued D K} {d : D} (hd : d ≠ 0)
    (hmem : C (algebraMap D K d)⁻¹ * (F : K[X]) ∈ intValued D K) (a : D) :
    d * intValuedEvalAlgHom (IsFractionRing.injective D K) a
      ⟨C (algebraMap D K d)⁻¹ * (F : K[X]), hmem⟩ =
      intValuedEvalAlgHom (IsFractionRing.injective D K) a F := by
  have hdK : algebraMap D K d ≠ 0 := algebraMap_ne_zero_of_ne_zero hd
  apply IsFractionRing.injective D K
  rw [map_mul, algebraMap_intValuedEvalAlgHom, algebraMap_intValuedEvalAlgHom]
  change algebraMap D K d *
      (C (algebraMap D K d)⁻¹ * (F : K[X])).eval (algebraMap D K a) =
    (F : K[X]).eval (algebraMap D K a)
  rw [eval_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ hdK, one_mul]

/-- For `d ≠ 0` in `D` and `F : intValued D K`, the scalar `algebraMap D (intValued D K) d`
divides `F` in `intValued D K` if and only if `fixedDivisor F ≤ Ideal.span {d}`. -/
theorem algebraMap_dvd_intValued_iff {d : D} (hd : d ≠ 0) {F : intValued D K} :
    algebraMap D (intValued D K) d ∣ F ↔ fixedDivisor F ≤ Ideal.span {d} := by
  constructor
  · rintro ⟨G, rfl⟩
    refine fixedDivisor_le_iff.mpr fun a ↦ ?_
    rw [map_mul, (intValuedEvalAlgHom (IsFractionRing.injective D K) a).commutes d]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · intro hle
    have hmem := (C_inv_mul_mem_intValued_iff hd).mpr hle
    refine ⟨⟨C (algebraMap D K d)⁻¹ * (F : K[X]), hmem⟩, Subtype.ext ?_⟩
    have hdK : algebraMap D K d ≠ 0 := algebraMap_ne_zero_of_ne_zero hd
    change (F : K[X]) = C (algebraMap D K d) * (C (algebraMap D K d)⁻¹ * (F : K[X]))
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hdK, map_one, one_mul]

/-- Divisibility between scalar constants `algebraMap D (intValued D K) b` and
`algebraMap D (intValued D K) d` in `intValued D K` reduces to divisibility `b ∣ d` in `D`. -/
theorem algebraMap_dvd_algebraMap_intValued_iff (b d : D) :
    algebraMap D (intValued D K) b ∣ algebraMap D (intValued D K) d ↔ b ∣ d := by
  refine ⟨fun ⟨G, hG⟩ ↦ ?_, fun h ↦ _root_.map_dvd (algebraMap D (intValued D K)) h⟩
  have h0 := congrArg (intValuedEvalAlgHom (IsFractionRing.injective D K) 0) hG
  rw [map_mul, (intValuedEvalAlgHom (IsFractionRing.injective D K) 0).commutes d,
    (intValuedEvalAlgHom (IsFractionRing.injective D K) 0).commutes b] at h0
  exact ⟨_, h0⟩

end MembershipCriterion

/-! ### Prime ideals containing the fixed divisor -/

section PrimesWithLargeIndex

/-- If a prime ideal `P` of a commutative ring `D` contains `fixedDivisorPoly D f`, then either
every coefficient of `f` lies in `P` (`f ∈ P.map C`) or the residue domain `D ⧸ P` is finite of
cardinality at most `f.natDegree`. -/
theorem fixedDivisorPoly_le_prime_imp {D : Type*} [CommRing D] {P : Ideal D} [P.IsPrime]
    {f : D[X]} (hf : fixedDivisorPoly D f ≤ P) :
    f ∈ P.map (C : D →+* D[X]) ∨ (Finite (D ⧸ P) ∧ Nat.card (D ⧸ P) ≤ f.natDegree) := by
  classical
  by_cases hmem : f ∈ P.map (C : D →+* D[X])
  · exact Or.inl hmem
  · right
    let fbar : (D ⧸ P)[X] := f.map (Ideal.Quotient.mk P)
    have hfbar0 : fbar ≠ 0 := by
      intro h0
      apply hmem
      rw [Ideal.mem_map_polynomial_C_iff]
      intro n
      have hc := congrArg (fun p : (D ⧸ P)[X] ↦ p.coeff n) h0
      simpa only [fbar, coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] using hc
    have hroots : ∀ x : D ⧸ P, x ∈ fbar.roots := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [mem_roots hfbar0, IsRoot]
      change (f.map (Ideal.Quotient.mk P)).eval (Ideal.Quotient.mk P a) = 0
      rw [eval_map, eval₂_at_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hf (eval_mem_fixedDivisorPoly f a)
    let incl : (D ⧸ P) → fbar.roots.toFinset := fun x ↦
      ⟨x, Multiset.mem_toFinset.mpr (hroots x)⟩
    have hinj : Function.Injective incl := fun x y hxy ↦ congrArg Subtype.val hxy
    have hfin : Finite (D ⧸ P) := Finite.of_injective incl hinj
    refine ⟨hfin, ?_⟩
    have hcard_le : Nat.card (D ⧸ P) ≤ Nat.card fbar.roots.toFinset :=
      Nat.card_le_card_of_injective incl hinj
    have hcard_rhs : Nat.card fbar.roots.toFinset = fbar.roots.toFinset.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (hcard_le.trans_eq hcard_rhs).trans ((Multiset.toFinset_card_le fbar.roots).trans
      ((card_roots' fbar).trans natDegree_map_le))

/-- Prime-element corollary: if a prime element `p : D` divides `f.eval a` for every `a : D`,
then either `p` divides every coefficient of `f` or `D ⧸ Ideal.span {p}` is finite of cardinality
at most `f.natDegree`. -/
theorem prime_dvd_eval_imp {D : Type*} [CommRing D] {p : D} (hp : Prime p) {f : D[X]}
    (hdvd : ∀ a : D, p ∣ f.eval a) :
    (∀ n : ℕ, p ∣ f.coeff n) ∨
      (Finite (D ⧸ Ideal.span {p}) ∧ Nat.card (D ⧸ Ideal.span {p}) ≤ f.natDegree) := by
  have hP : (Ideal.span {p}).IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  have hle : fixedDivisorPoly D f ≤ Ideal.span {p} :=
    fixedDivisorPoly_le_iff.mpr fun a ↦ Ideal.mem_span_singleton.mpr (hdvd a)
  rcases fixedDivisorPoly_le_prime_imp hle with hmem | hfin
  · left
    rw [Ideal.mem_map_polynomial_C_iff] at hmem
    exact fun n ↦ Ideal.mem_span_singleton.mp (hmem n)
  · exact Or.inr hfin

end PrimesWithLargeIndex

/-! ### Units and bounded factorization monoid structure -/

section UnitsAndBFM

section Units

variable {D K : Type*} [CommRing D] [CommRing K] [Algebra D K] [IsFractionRing D K]

/-- A scalar constant `algebraMap D (intValued D K) d` is a unit in `intValued D K` if and only
if `d` is a unit in `D`. -/
@[simp]
theorem isUnit_algebraMap_intValued_iff {d : D} :
    IsUnit (algebraMap D (intValued D K) d) ↔ IsUnit d := by
  refine ⟨fun h ↦ ?_, (algebraMap D (intValued D K)).isUnit_map⟩
  have hev := h.map (intValuedEvalAlgHom (IsFractionRing.injective D K) 0)
  rwa [(intValuedEvalAlgHom (IsFractionRing.injective D K) 0).commutes d] at hev

end Units

section UnitsField

variable {D K : Type*} [CommRing D] [Field K] [Algebra D K] [IsFractionRing D K]

/-- An integer-valued polynomial `F : intValued D K` is a unit in `intValued D K` if and only if
it is the scalar image of a unit `u : Dˣ`. -/
theorem isUnit_intValued_iff {F : intValued D K} :
    IsUnit F ↔ ∃ u : Dˣ, F = algebraMap D (intValued D K) u := by
  constructor
  · intro hF
    obtain ⟨G, hFG⟩ := isUnit_iff_exists_inv.mp hF
    have hK : (F : K[X]) * (G : K[X]) = 1 := congrArg Subtype.val hFG
    have hF0 : (F : K[X]) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hK; exact one_ne_zero hK.symm
    have hG0 : (G : K[X]) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hK; exact one_ne_zero hK.symm
    have hdeg_sum : (F : K[X]).natDegree + (G : K[X]).natDegree = 0 := by
      rw [← natDegree_mul hF0 hG0, hK, natDegree_one]
    have hdegF : (F : K[X]).natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg_sum
    let d : D := intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F
    let e : D := intValuedEvalAlgHom (IsFractionRing.injective D K) 0 G
    have hde : d * e = 1 := by
      simpa only [d, e, map_mul, map_one] using
        congrArg (intValuedEvalAlgHom (IsFractionRing.injective D K) 0) hFG
    refine ⟨⟨d, e, hde, mul_comm d e ▸ hde⟩, Subtype.ext ?_⟩
    have hFC : (F : K[X]) = C ((F : K[X]).coeff 0) := eq_C_of_natDegree_eq_zero hdegF
    have heval : (F : K[X]).coeff 0 = algebraMap D K d := by
      rw [coeff_zero_eq_eval_zero, ← map_zero (algebraMap D K),
        algebraMap_intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F]
    rw [hFC, heval]
    rfl
  · rintro ⟨u, rfl⟩
    exact isUnit_algebraMap_intValued_iff.mpr u.isUnit

/-- An integer-valued polynomial `F : intValued D K` is a unit if and only if it has degree `0`
and its value at `0 : D` is a unit in `D`. -/
theorem isUnit_intValued_iff_natDegree_eq_zero_and {F : intValued D K} :
    IsUnit F ↔
      (F : K[X]).natDegree = 0 ∧
        IsUnit (intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F) := by
  constructor
  · intro hF
    obtain ⟨u, rfl⟩ := isUnit_intValued_iff.mp hF
    refine ⟨natDegree_C _, ?_⟩
    rw [(intValuedEvalAlgHom (IsFractionRing.injective D K) 0).commutes (u : D)]
    exact u.isUnit
  · rintro ⟨hdeg, hu⟩
    let d : D := intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F
    have hFC : (F : K[X]) = C (algebraMap D K d) := by
      rw [eq_C_of_natDegree_eq_zero hdeg, coeff_zero_eq_eval_zero, ← map_zero (algebraMap D K),
        algebraMap_intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F]
    have hFd : F = algebraMap D (intValued D K) d := Subtype.ext hFC
    rw [hFd, isUnit_algebraMap_intValued_iff]
    exact hu

/-- An integer-valued polynomial `F : intValued D K` is a unit if and only if it has degree `0`
and is image-primitive. -/
theorem isUnit_intValued_iff_natDegree_eq_zero_and_isImagePrimitive {F : intValued D K} :
    IsUnit F ↔ (F : K[X]).natDegree = 0 ∧ IsImagePrimitive F := by
  constructor
  · intro hF
    obtain ⟨u, rfl⟩ := isUnit_intValued_iff.mp hF
    refine ⟨natDegree_C _, ?_⟩
    rw [isImagePrimitive_iff, fixedDivisor_algebraMap, Ideal.span_singleton_eq_top]
    exact u.isUnit
  · rintro ⟨hdeg, himg⟩
    let d : D := intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F
    have hFC : (F : K[X]) = C (algebraMap D K d) := by
      rw [eq_C_of_natDegree_eq_zero hdeg, coeff_zero_eq_eval_zero, ← map_zero (algebraMap D K),
        algebraMap_intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F]
    have hFd : F = algebraMap D (intValued D K) d := Subtype.ext hFC
    rw [isImagePrimitive_iff, hFd, fixedDivisor_algebraMap, Ideal.span_singleton_eq_top] at himg
    rw [hFd, isUnit_algebraMap_intValued_iff]
    exact himg

end UnitsField

section BoundedFactorization

private noncomputable def evalMetric {D K : Type*} [CommRing D] [IsDedekindDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (a : D) (g : intValued D K) : ℕ :=
  (g : K[X]).natDegree +
    (UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {intValuedEvalAlgHom (IsFractionRing.injective D K) a g})).card

private lemma evalMetric_mul {D K : Type*} [CommRing D] [IsDedekindDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (a : D) {g h : intValued D K}
    (ha : intValuedEvalAlgHom (IsFractionRing.injective D K) a (g * h) ≠ 0) :
    evalMetric a (g * h) = evalMetric a g + evalMetric a h := by
  have hmul : intValuedEvalAlgHom (IsFractionRing.injective D K) a g *
      intValuedEvalAlgHom (IsFractionRing.injective D K) a h ≠ 0 := by
    simpa only [map_mul] using ha
  have hag : intValuedEvalAlgHom (IsFractionRing.injective D K) a g ≠ 0 := left_ne_zero_of_mul hmul
  have hah : intValuedEvalAlgHom (IsFractionRing.injective D K) a h ≠ 0 := right_ne_zero_of_mul hmul
  have hg0 : (g : K[X]) ≠ 0 := fun h0 ↦ hag <| by
    apply IsFractionRing.injective D K
    rw [algebraMap_intValuedEvalAlgHom, h0, eval_zero, map_zero]
  have hh0 : (h : K[X]) ≠ 0 := fun h0 ↦ hah <| by
    apply IsFractionRing.injective D K
    rw [algebraMap_intValuedEvalAlgHom, h0, eval_zero, map_zero]
  have hIg : Ideal.span {intValuedEvalAlgHom (IsFractionRing.injective D K) a g} ≠ 0 := by
    rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hag
  have hIh : Ideal.span {intValuedEvalAlgHom (IsFractionRing.injective D K) a h} ≠ 0 := by
    rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hah
  simp only [evalMetric, Subalgebra.coe_mul, natDegree_mul hg0 hh0, map_mul,
    ← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul hIg hIh, Multiset.card_add]
  omega

private lemma evalMetric_pos_of_not_isUnit {D K : Type*} [CommRing D] [IsDedekindDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (a : D) {h : intValued D K}
    (ha : intValuedEvalAlgHom (IsFractionRing.injective D K) a h ≠ 0) (hu : ¬ IsUnit h) :
    0 < evalMetric a h := by
  by_contra h0
  have heq : evalMetric a h = 0 := Nat.eq_zero_of_not_pos h0
  have hdeg : (h : K[X]).natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right heq
  have hcard : (UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {intValuedEvalAlgHom (IsFractionRing.injective D K) a h})).card = 0 :=
    Nat.eq_zero_of_add_eq_zero_left heq
  have hnf0 : UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {intValuedEvalAlgHom (IsFractionRing.injective D K) a h}) = 0 :=
    Multiset.card_eq_zero.mp hcard
  have hI0 : Ideal.span {intValuedEvalAlgHom (IsFractionRing.injective D K) a h} ≠ 0 := by
    rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact ha
  have hIunit : IsUnit (Ideal.span {intValuedEvalAlgHom (IsFractionRing.injective D K) a h}) := by
    by_contra hnu
    obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hI0 hnu
    rw [hnf0] at hP
    exact Multiset.notMem_zero P hP
  have haunit : IsUnit (intValuedEvalAlgHom (IsFractionRing.injective D K) a h) :=
    Ideal.span_singleton_eq_top.mp (Ideal.isUnit_iff.mp hIunit)
  have hC : (h : K[X]) =
      C (algebraMap D K (intValuedEvalAlgHom (IsFractionRing.injective D K) a h)) := by
    have hconst := eq_C_of_natDegree_eq_zero hdeg
    have hev : (h : K[X]).coeff 0 =
        algebraMap D K (intValuedEvalAlgHom (IsFractionRing.injective D K) a h) := by
      rw [algebraMap_intValuedEvalAlgHom]
      conv_rhs => rw [hconst, eval_C]
    rw [hconst, hev]
  have hh : h =
      algebraMap D (intValued D K) (intValuedEvalAlgHom (IsFractionRing.injective D K) a h) :=
    Subtype.ext hC
  exact hu (hh ▸ isUnit_algebraMap_intValued_iff.mpr haunit)

private lemma evalMetric_isUnit {D K : Type*} [CommRing D] [IsDedekindDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (a : D) {u : intValued D K} (hu : IsUnit u) :
    evalMetric a u = 0 := by
  obtain ⟨u₀, rfl⟩ := isUnit_intValued_iff.mp hu
  have hI1 : Ideal.span ({(u₀ : D)} : Set D) = 1 := by
    rw [Ideal.one_eq_top, Ideal.span_singleton_eq_top]
    exact u₀.isUnit
  have hdeg : ((algebraMap D (intValued D K) (u₀ : D) : intValued D K) : K[X]).natDegree = 0 :=
    natDegree_C _
  rw [evalMetric, hdeg,
    (intValuedEvalAlgHom (IsFractionRing.injective D K) a).commutes (u₀ : D),
    Algebra.algebraMap_self, RingHom.id_apply, hI1,
    UniqueFactorizationMonoid.normalizedFactors_one, Multiset.card_zero]

private lemma isAtomicElement_of_evalMetric_le {D K : Type*} [CommRing D] [IsDedekindDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] :
    ∀ (n : ℕ) (a : D) (x : intValued D K),
      intValuedEvalAlgHom (IsFractionRing.injective D K) a x ≠ 0 → evalMetric a x ≤ n →
        IsAtomicElement x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a x hxa hm
    by_cases hux : IsUnit x
    · exact ⟨0, isIrreducibleFactorization_zero_iff.mpr hux⟩
    · by_cases hix : Irreducible x
      · exact ⟨{x}, hix.isIrreducibleFactorization_singleton⟩
      · have hnot : ¬ (¬ IsUnit x ∧ ∀ g h : intValued D K, x = g * h → IsUnit g ∨ IsUnit h) := by
          simpa only [← irreducible_iff] using hix
        push Not at hnot
        obtain ⟨g, h, rfl, hng, hnh⟩ := hnot hux
        have hmul : intValuedEvalAlgHom (IsFractionRing.injective D K) a g *
            intValuedEvalAlgHom (IsFractionRing.injective D K) a h ≠ 0 := by
          simpa only [map_mul] using hxa
        have hag : intValuedEvalAlgHom (IsFractionRing.injective D K) a g ≠ 0 :=
          left_ne_zero_of_mul hmul
        have hah : intValuedEvalAlgHom (IsFractionRing.injective D K) a h ≠ 0 :=
          right_ne_zero_of_mul hmul
        have hadd := evalMetric_mul a hxa
        have hposg := evalMetric_pos_of_not_isUnit a hag hng
        have hposh := evalMetric_pos_of_not_isUnit a hah hnh
        obtain ⟨L₁, hL₁⟩ := ih (evalMetric a g) (by omega) a g hag le_rfl
        obtain ⟨L₂, hL₂⟩ := ih (evalMetric a h) (by omega) a h hah le_rfl
        refine ⟨L₁ + L₂, fun q hq ↦ (Multiset.mem_add.mp hq).elim (hL₁.1 q) (hL₂.1 q), ?_⟩
        rw [Multiset.prod_add]
        exact hL₁.2.mul_mul hL₂.2

private lemma card_le_evalMetric_prod {D K : Type*} [CommRing D] [IsDedekindDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (a : D) (L : Multiset (intValued D K))
    (hL : ∀ q ∈ L, Irreducible q)
    (hprod : intValuedEvalAlgHom (IsFractionRing.injective D K) a L.prod ≠ 0) :
    L.card ≤ evalMetric a L.prod := by
  induction L using Multiset.induction_on with
  | empty => exact Nat.zero_le _
  | cons q s ih =>
    have hq : Irreducible q := hL q (Multiset.mem_cons_self q s)
    have hs : ∀ r ∈ s, Irreducible r := fun r hr ↦ hL r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.prod_cons] at hprod ⊢
    have hmul : intValuedEvalAlgHom (IsFractionRing.injective D K) a q *
        intValuedEvalAlgHom (IsFractionRing.injective D K) a s.prod ≠ 0 := by
      simpa only [map_mul] using hprod
    have haq : intValuedEvalAlgHom (IsFractionRing.injective D K) a q ≠ 0 :=
      left_ne_zero_of_mul hmul
    have has : intValuedEvalAlgHom (IsFractionRing.injective D K) a s.prod ≠ 0 :=
      right_ne_zero_of_mul hmul
    have hadd := evalMetric_mul a hprod
    have hposq := evalMetric_pos_of_not_isUnit a haq hq.not_isUnit
    have hih := ih hs has
    rw [Multiset.card_cons, hadd]
    omega

/-- The subalgebra `intValued D K` of integer-valued polynomials over a Dedekind domain `D` with
fraction field `K` is a bounded factorization monoid (and hence also atomic and ACCP). -/
instance instIsBoundedFactorizationMonoidIntValued {D K : Type*} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K] :
    IsBoundedFactorizationMonoid (intValued D K) := by
  by_cases hfin : Finite D
  · have hfield : IsField D := Finite.isField_of_domain D
    have hsurj : Function.Surjective (algebraMap D K) :=
      IsFractionRing.surjective_iff_isField.mpr hfield
    let e : intValued D K ≃+* K[X] :=
      RingEquiv.ofBijective (intValued D K).val.toRingHom
        ⟨Subtype.val_injective, fun f ↦ ⟨⟨f, fun a ↦ hsurj _⟩, rfl⟩⟩
    exact (e.toMulEquiv.isBoundedFactorizationMonoid_iff).mpr inferInstance
  · have hinf : Infinite D := not_finite_iff_infinite.mp hfin
    refine
      { exists_factors := fun x hx _ ↦ by
          obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_infinite hx
          exact isAtomicElement_of_evalMetric_le (evalMetric a x) a x ha le_rfl
        bddAbove_factorizationLengths := fun x hx _ ↦ by
          obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_infinite hx
          refine ⟨evalMetric a x, ?_⟩
          rintro _ ⟨L, ⟨hL₁, hL₂⟩, rfl⟩
          obtain ⟨u, hu⟩ := hL₂
          have hua : intValuedEvalAlgHom (IsFractionRing.injective D K) a (L.prod * u) ≠ 0 := by
            simpa only [hu] using ha
          have hprod : intValuedEvalAlgHom (IsFractionRing.injective D K) a L.prod ≠ 0 := by
            have hmul : intValuedEvalAlgHom (IsFractionRing.injective D K) a L.prod *
                intValuedEvalAlgHom (IsFractionRing.injective D K) a u ≠ 0 := by
              simpa only [map_mul] using hua
            exact left_ne_zero_of_mul hmul
          have hmet : evalMetric a x = evalMetric a L.prod := by
            rw [← hu, evalMetric_mul a hua, evalMetric_isUnit a u.isUnit, add_zero]
          rw [hmet]
          exact card_le_evalMetric_prod a L hL₁ hprod }

end BoundedFactorization

end UnitsAndBFM

end Polynomial
