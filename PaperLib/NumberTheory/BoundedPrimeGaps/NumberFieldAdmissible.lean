module

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.Algebra.Ring.Semireal
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Trace.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Ideal-Admissible Sets and Norm Diameters in Number Fields

This module develops the reusable arithmetic and combinatorial foundations of ideal-admissible
finite subsets and norm diameters in the ring of integers `𝓞 K` of a number field `K` under
standard Lean axioms:
* **Ideal-admissible finite sets (`NumberField.RingOfIntegers.IsIdealAdmissible`)**: finite subsets
  `H ⊆ 𝓞 K` whose reduction modulo every prime ideal `P : Ideal (𝓞 K)` omits at least one residue
  class in `𝓞 K ⧸ P`, together with reductions to nonzero prime ideals (`P ≠ ⊥`), absolute-norm
  bounds `(H.image (Ideal.Quotient.mk P)).card < Ideal.absNorm P`, and bounded-norm checks
  `Ideal.absNorm P ≤ H.card`;
* **Closure, affine transformations, and ring-isomorphism transport**: downward subset heredity,
  empty and singleton witnesses, additive translation invariance on both sides, left scaling by any
  nonzero `γ : 𝓞 K`, and transport along any ring isomorphism `e : 𝓞 K ≃+* S` including the
  finite-quotient missing-residue criterion `∃ s : S, ∀ h ∈ H, e h - s ∉ Q`;
* **Rational-integer lifting and degree-one prime characterization**: lifting prime-admissible
  finite sets `H : Finset ℕ` to `𝓞 K` via `Nat.cast`, and characterizing ideal-admissibility of
  `H.image Int.cast` for `H : Finset ℤ` solely via rational primes `p ≤ H.card` admitting a prime
  ideal of `𝓞 K` of absolute norm `p`;
* **Norm diameter (`NumberField.RingOfIntegers.normDiam`)**: the maximum absolute norm
  `|(Algebra.norm ℤ (x - y))|` over distinct pairs `x ≠ y` in `H`, upper-bound equivalence,
  attainment for `2 ≤ H.card`, subset monotonicity, translation invariance, and multiplicative
  homogeneity under nonzero left scaling;
* **Prime norms, the first Hardy–Littlewood conjecture, unconditional base cases, and sharpness**:
  primality of algebraic integers whose integer norm has prime absolute value, the number-field
  first Hardy–Littlewood prime `k`-tuples conjecture predicate
  `NumberField.RingOfIntegers.FirstHardyLittlewoodConjecture`, unconditional cluster base cases at
  `m = 0` (general `K`) and `m = 1` (`K = ℚ`), general non-admissibility and cardinality
  obstructions, and a concrete `m = 2` sharpness counterexample `{0, 1}` in `𝓞 (ℚ(i))` modeled via
  `QuadraticAlgebra ℚ (-1 : ℚ) 0`.

## Main declarations

* `NumberField.RingOfIntegers.IsIdealAdmissible`,
  `NumberField.RingOfIntegers.isIdealAdmissible_def`,
  `NumberField.RingOfIntegers.isIdealAdmissible_iff`,
  `NumberField.RingOfIntegers.isIdealAdmissible_iff_ne_bot`,
  `NumberField.RingOfIntegers.isIdealAdmissible_iff_card_lt_absNorm`,
  `NumberField.RingOfIntegers.isIdealAdmissible_iff_absNorm_le_card`: ideal-admissibility of finite
  subsets of `𝓞 K` and finite-quotient / bounded-norm characterizations.
* `NumberField.RingOfIntegers.IsIdealAdmissible.subset`,
  `NumberField.RingOfIntegers.isIdealAdmissible_empty`,
  `NumberField.RingOfIntegers.isIdealAdmissible_singleton`,
  `NumberField.RingOfIntegers.isIdealAdmissible_image_add_left`,
  `NumberField.RingOfIntegers.isIdealAdmissible_image_add_right`,
  `NumberField.RingOfIntegers.IsIdealAdmissible.image_mul_left`,
  `NumberField.RingOfIntegers.isIdealAdmissible_iff_of_ringEquiv`,
  `NumberField.RingOfIntegers.isIdealAdmissible_of_ringEquiv_forall_finite_quotient`: closure
  properties, affine invariances, and ring-equivalence criteria.
* `NumberField.RingOfIntegers.isIdealAdmissible_natCast_of_isPrimeAdmissible`,
  `NumberField.RingOfIntegers.isIdealAdmissible_intCast_iff_forall_prime_absNorm_eq`: lifting from
  `ℕ` and exact degree-one rational-prime characterization on `ℤ`.
* `NumberField.RingOfIntegers.normDiam`, `NumberField.RingOfIntegers.normDiam_def`,
  `NumberField.RingOfIntegers.normDiam_empty`, `NumberField.RingOfIntegers.normDiam_singleton`,
  `NumberField.RingOfIntegers.natAbs_norm_sub_le_normDiam`,
  `NumberField.RingOfIntegers.normDiam_le_iff`,
  `NumberField.RingOfIntegers.exists_natAbs_norm_sub_eq_normDiam`,
  `NumberField.RingOfIntegers.normDiam_subset`,
  `NumberField.RingOfIntegers.normDiam_image_add_left`,
  `NumberField.RingOfIntegers.normDiam_image_add_right`,
  `NumberField.RingOfIntegers.normDiam_image_mul_left`: norm diameter and its algebraic properties.
* `NumberField.RingOfIntegers.prime_of_natPrime_natAbs_norm`,
  `NumberField.RingOfIntegers.FirstHardyLittlewoodConjecture`,
  `NumberField.RingOfIntegers.firstHardyLittlewoodConjecture_def`,
  `NumberField.RingOfIntegers.firstHardyLittlewoodConjecture_iff`,
  `NumberField.RingOfIntegers.idealAdmissible_prime_norm_clusters_zero`,
  `NumberField.RingOfIntegers.idealAdmissible_prime_norm_clusters_one_rat`,
  `NumberField.RingOfIntegers.exists_mem_prime_ideal_of_not_isIdealAdmissible`,
  `NumberField.RingOfIntegers.not_prime_norm_clusters_of_card_lt`,
  `NumberField.RingOfIntegers.not_isIdealAdmissible_zero_one_gaussian`,
  `NumberField.RingOfIntegers.not_exists_prime_norm_pair_zero_one_gaussian`: prime-norm bridge,
  Hardy–Littlewood predicate, unconditional base cases, and sharpness counterexamples.

## References

* Daniel Shiu, *Admissible sets of integers in imaginary quadratic fields of class number 1*,
  arXiv:2610.34556 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NumberField

namespace NumberField.RingOfIntegers

/-- Scoped low-priority classical `DecidableEq` fallback inside
`namespace NumberField.RingOfIntegers` so that `Finset.image` and `Finset.offDiag` on rings of
integers `𝓞 K` and their quotients `𝓞 K ⧸ P` are available in signatures without polluting global
decidability synthesis, while remaining equal by `Subsingleton.elim` to any computable
`DecidableEq` instance when present. -/
noncomputable scoped instance (priority := 10) instDecidableEqFallback {α : Type*} :
    DecidableEq α :=
  Classical.decEq α

/-! ### 1. Ideal-Admissible Finite Subsets of `𝓞 K` -/

/-- A finite subset `H ⊆ 𝓞 K` is *ideal-admissible* if for every prime ideal `P` of `𝓞 K`, the
image of `H` in the quotient ring `𝓞 K ⧸ P` omits at least one residue class. -/
def IsIdealAdmissible {K : Type*} [Field K] (H : Finset (𝓞 K)) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime →
    (↑(H.image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) ≠ Set.univ

/-- Definitional equality for `NumberField.RingOfIntegers.IsIdealAdmissible`. -/
theorem isIdealAdmissible_def {K : Type*} [Field K] (H : Finset (𝓞 K)) :
    IsIdealAdmissible H =
      (∀ P : Ideal (𝓞 K), P.IsPrime →
        (↑(H.image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) ≠ Set.univ) :=
  rfl

/-- Unfolding characterization of `NumberField.RingOfIntegers.IsIdealAdmissible`. -/
@[grind =]
theorem isIdealAdmissible_iff {K : Type*} [Field K] {H : Finset (𝓞 K)} :
    IsIdealAdmissible H ↔
      ∀ P : Ideal (𝓞 K), P.IsPrime →
        (↑(H.image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) ≠ Set.univ :=
  Iff.rfl

section IdealAdmissibleChar

variable {K : Type*} [Field K] [NumberField K]

private theorem two_le_absNorm_of_isPrime {P : Ideal (𝓞 K)} (hP : P ≠ ⊥) (hPrime : P.IsPrime) :
    2 ≤ Ideal.absNorm P := by
  have _ : P.IsMaximal := hPrime.isMaximal hP
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [hnorm]
  calc
    2 ≤ p ^ 1 := by simpa using hp.two_le
    _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn

private theorem coe_image_ne_univ_iff_card_lt_of_finite {α β : Type*} [Finite β]
    (s : Finset α) (f : α → β) :
    (↑(s.image f) : Set β) ≠ Set.univ ↔ (s.image f).card < Nat.card β := by
  cases nonempty_fintype β
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro hne
    refine lt_of_le_of_ne (Finset.card_le_univ _) fun heq ↦ hne ?_
    have huniv : s.image f = Finset.univ := Finset.eq_univ_of_card _ heq
    rw [huniv, Finset.coe_univ]
  · intro hlt heq
    have huniv : s.image f = Finset.univ := Finset.coe_injective (by simpa using heq)
    exact hlt.ne (by rw [huniv, Finset.card_univ])

/-- Reduction of `IsIdealAdmissible` to nonzero prime ideals: at `P = ⊥`, the quotient
`𝓞 K ⧸ (⊥ : Ideal (𝓞 K))` is ring-isomorphic to `𝓞 K` and therefore infinite, so no finite image
can equal `Set.univ`. -/
theorem isIdealAdmissible_iff_ne_bot {H : Finset (𝓞 K)} :
    IsIdealAdmissible H ↔
      ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime →
        (↑(H.image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) ≠ Set.univ := by
  rw [isIdealAdmissible_iff]
  refine ⟨fun h P _ hPrime ↦ h P hPrime, fun h P hPrime ↦ ?_⟩
  rcases eq_or_ne P ⊥ with rfl | hP
  · intro huniv
    have _ : Infinite (𝓞 K ⧸ (⊥ : Ideal (𝓞 K))) :=
      Infinite.of_surjective (RingEquiv.quotientBot (𝓞 K)).toEquiv
        (RingEquiv.quotientBot (𝓞 K)).surjective
    exact Set.infinite_univ (huniv ▸ (H.image (Ideal.Quotient.mk ⊥)).finite_toSet)
  · exact h P hP hPrime

/-- Characterization of `IsIdealAdmissible` in terms of `Ideal.absNorm`: `H` is ideal-admissible if
and only if for every nonzero prime ideal `P` of `𝓞 K`, the number of residue classes of `H` modulo
`P` is strictly less than `Ideal.absNorm P`. -/
theorem isIdealAdmissible_iff_card_lt_absNorm {H : Finset (𝓞 K)} :
    IsIdealAdmissible H ↔
      ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime →
        (H.image (Ideal.Quotient.mk P)).card < Ideal.absNorm P := by
  rw [isIdealAdmissible_iff_ne_bot]
  refine forall₂_congr fun P hP ↦ imp_congr_right fun _ ↦ ?_
  have _ : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
  rw [coe_image_ne_univ_iff_card_lt_of_finite, Ideal.absNorm_eq_natCard]

/-- Bounded-norm characterization of `IsIdealAdmissible`: it suffices to check nonzero prime ideals
`P` satisfying `Ideal.absNorm P ≤ H.card`. -/
theorem isIdealAdmissible_iff_absNorm_le_card {H : Finset (𝓞 K)} :
    IsIdealAdmissible H ↔
      ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → Ideal.absNorm P ≤ H.card →
        (H.image (Ideal.Quotient.mk P)).card < Ideal.absNorm P := by
  rw [isIdealAdmissible_iff_card_lt_absNorm]
  refine ⟨fun h P hP hPrime _ ↦ h P hP hPrime, fun h P hP hPrime ↦ ?_⟩
  rcases le_or_gt (Ideal.absNorm P) H.card with hle | hgt
  · exact h P hP hPrime hle
  · exact Finset.card_image_le.trans_lt hgt

/-! ### 2. Closure, Affine Transformations, and Ring-Isomorphism Transport -/

/-- Downward hereditary closure of `IsIdealAdmissible` under subset inclusion. -/
theorem IsIdealAdmissible.subset {H₁ H₂ : Finset (𝓞 K)} (hsub : H₁ ⊆ H₂)
    (h₂ : IsIdealAdmissible H₂) : IsIdealAdmissible H₁ := by
  rw [isIdealAdmissible_iff_card_lt_absNorm] at h₂ ⊢
  exact fun P hP hPrime ↦
    (Finset.card_le_card (Finset.image_subset_image hsub)).trans_lt (h₂ P hP hPrime)

/-- The empty `Finset (𝓞 K)` is ideal-admissible. -/
@[simp]
theorem isIdealAdmissible_empty : IsIdealAdmissible (∅ : Finset (𝓞 K)) := by
  rw [isIdealAdmissible_iff_card_lt_absNorm]
  intro P hP hPrime
  simpa using lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_of_isPrime hP hPrime)

/-- Every singleton `{a}` in `𝓞 K` is ideal-admissible. -/
@[simp]
theorem isIdealAdmissible_singleton (a : 𝓞 K) : IsIdealAdmissible ({a} : Finset (𝓞 K)) := by
  rw [isIdealAdmissible_iff_card_lt_absNorm]
  intro P hP hPrime
  simpa using lt_of_lt_of_le (by decide : 1 < 2) (two_le_absNorm_of_isPrime hP hPrime)

private theorem isIdealAdmissible_image_add_left_imp {H : Finset (𝓞 K)} (c : 𝓞 K)
    (hH : IsIdealAdmissible H) : IsIdealAdmissible (H.image (c + ·)) := by
  rw [isIdealAdmissible_iff_card_lt_absNorm] at hH ⊢
  intro P hP hPrime
  have himg :
      (H.image (c + ·)).image (Ideal.Quotient.mk P) =
        (H.image (Ideal.Quotient.mk P)).image (Ideal.Quotient.mk P c + ·) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ ↦ map_add (Ideal.Quotient.mk P) c x
  rw [himg, Finset.card_image_of_injective _ (add_right_injective (Ideal.Quotient.mk P c))]
  exact hH P hP hPrime

/-- Leftward additive translation `h ↦ c + h` preserves and reflects `IsIdealAdmissible`. -/
theorem isIdealAdmissible_image_add_left (H : Finset (𝓞 K)) (c : 𝓞 K) :
    IsIdealAdmissible (H.image (c + ·)) ↔ IsIdealAdmissible H := by
  refine ⟨fun h ↦ ?_, isIdealAdmissible_image_add_left_imp c⟩
  have hback := isIdealAdmissible_image_add_left_imp (-c) h
  have heq : (H.image (c + ·)).image (-c + ·) = H := by
    rw [Finset.image_image]
    convert Finset.image_id using 1
    exact Finset.image_congr fun x _ ↦ neg_add_cancel_left c x
  rwa [heq] at hback

/-- Rightward additive translation `h ↦ h + c` preserves and reflects `IsIdealAdmissible`. -/
theorem isIdealAdmissible_image_add_right (H : Finset (𝓞 K)) (c : 𝓞 K) :
    IsIdealAdmissible (H.image (· + c)) ↔ IsIdealAdmissible H := by
  have heq : H.image (· + c) = H.image (c + ·) :=
    Finset.image_congr fun x _ ↦ add_comm x c
  rw [heq, isIdealAdmissible_image_add_left]

/-- Nonzero left multiplication preserves `IsIdealAdmissible`: for `γ ≠ 0` in `𝓞 K`, if `H` is
ideal-admissible then `H.image (γ * ·)` is ideal-admissible. -/
theorem IsIdealAdmissible.image_mul_left {H : Finset (𝓞 K)} {γ : 𝓞 K} (hγ : γ ≠ 0)
    (hH : IsIdealAdmissible H) : IsIdealAdmissible (H.image (γ * ·)) := by
  rw [isIdealAdmissible_iff] at hH ⊢
  intro P hPrime
  by_cases hγP : γ ∈ P
  · have hP : P ≠ ⊥ := fun hbot ↦ hγ (Ideal.mem_bot.mp (hbot ▸ hγP))
    have _ : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
    rw [coe_image_ne_univ_iff_card_lt_of_finite, ← Ideal.absNorm_eq_natCard]
    have hsub : (H.image (γ * ·)).image (Ideal.Quotient.mk P) ⊆ {0} := by
      intro u hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_singleton, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hγP, zero_mul]
    calc
      ((H.image (γ * ·)).image (Ideal.Quotient.mk P)).card ≤ ({0} : Finset (𝓞 K ⧸ P)).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 0
      _ < 2 := by decide
      _ ≤ Ideal.absNorm P := two_le_absNorm_of_isPrime hP hPrime
  · rcases eq_or_ne P ⊥ with rfl | hPne
    · intro huniv
      have _ : Infinite (𝓞 K ⧸ (⊥ : Ideal (𝓞 K))) :=
        Infinite.of_surjective (RingEquiv.quotientBot (𝓞 K)).toEquiv
          (RingEquiv.quotientBot (𝓞 K)).surjective
      exact Set.infinite_univ
        (huniv ▸ ((H.image (γ * ·)).image (Ideal.Quotient.mk ⊥)).finite_toSet)
    · have _ : P.IsMaximal := hPrime.isMaximal hPne
      let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
      have hmk_ne : Ideal.Quotient.mk P γ ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hγP
      intro huniv
      refine hH P hPrime (Set.eq_univ_iff_forall.mpr fun q ↦ ?_)
      have hmem : Ideal.Quotient.mk P γ * q ∈
          (↑((H.image (γ * ·)).image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) := by
        rw [huniv]; trivial
      rw [Finset.coe_image, Finset.coe_image, Set.mem_image] at hmem
      obtain ⟨y, ⟨x, hxH, rfl⟩, hyq⟩ := hmem
      rw [map_mul] at hyq
      rw [Finset.coe_image]
      exact ⟨x, hxH, mul_left_cancel₀ hmk_ne hyq⟩

omit [NumberField K] in
private theorem isPrime_map_of_ringEquiv {S : Type*} [CommRing S] (e : 𝓞 K ≃+* S)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) : (P.map (e : 𝓞 K →+* S)).IsPrime := by
  have hmap_symm : P.map (e : 𝓞 K →+* S) = P.comap (e.symm : S →+* 𝓞 K) := by
    ext s
    rw [Ideal.mem_comap]
    constructor
    · intro hsQ
      have himg := Ideal.mem_map_of_mem (e.symm : S →+* 𝓞 K) hsQ
      have hcomp : (e.symm : S →+* 𝓞 K).comp (e : 𝓞 K →+* S) = RingHom.id _ := by ext; simp
      rwa [Ideal.map_map, hcomp, Ideal.map_id] at himg
    · intro hsP
      simpa using Ideal.mem_map_of_mem (e : 𝓞 K →+* S) hsP
  rw [hmap_symm]
  exact hP.comap (e.symm : S →+* 𝓞 K)

omit [NumberField K] in
/-- Transport of `IsIdealAdmissible` along a ring isomorphism `e : 𝓞 K ≃+* S`. -/
theorem isIdealAdmissible_iff_of_ringEquiv {S : Type*} [CommRing S] (e : 𝓞 K ≃+* S)
    (H : Finset (𝓞 K)) :
    IsIdealAdmissible H ↔
      ∀ Q : Ideal S, Q.IsPrime →
        (↑((H.image e).image (Ideal.Quotient.mk Q)) : Set (S ⧸ Q)) ≠ Set.univ := by
  rw [isIdealAdmissible_iff]
  constructor
  · intro hH Q hQ huniv
    let P : Ideal (𝓞 K) := Q.comap (e : 𝓞 K →+* S)
    have hPprime : P.IsPrime := hQ.comap (e : 𝓞 K →+* S)
    have hmap : Q = P.map (e : 𝓞 K →+* S) :=
      (Ideal.map_comap_of_surjective (e : 𝓞 K →+* S) e.surjective Q).symm
    let φ : 𝓞 K ⧸ P ≃+* S ⧸ Q := Ideal.quotientEquiv P Q e hmap
    refine hH P hPprime (Set.eq_univ_iff_forall.mpr fun z ↦ ?_)
    have hmem : φ z ∈ (↑((H.image e).image (Ideal.Quotient.mk Q)) : Set (S ⧸ Q)) := by
      rw [huniv]; trivial
    rw [Finset.coe_image, Finset.coe_image, Set.mem_image] at hmem
    obtain ⟨y, ⟨x, hxH, rfl⟩, hy⟩ := hmem
    have hφx : φ (Ideal.Quotient.mk P x) = Ideal.Quotient.mk Q (e x) :=
      Ideal.quotientEquiv_mk P Q e hmap x
    rw [Finset.coe_image]
    exact ⟨x, hxH, φ.injective (hφx.trans hy)⟩
  · intro hS P hP huniv
    let Q : Ideal S := P.map (e : 𝓞 K →+* S)
    have hQprime : Q.IsPrime := isPrime_map_of_ringEquiv e hP
    let φ : 𝓞 K ⧸ P ≃+* S ⧸ Q := Ideal.quotientEquiv P Q e rfl
    refine hS Q hQprime (Set.eq_univ_iff_forall.mpr fun w ↦ ?_)
    have hmem : φ.symm w ∈ (↑(H.image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) := by
      rw [huniv]; trivial
    rw [Finset.coe_image, Set.mem_image] at hmem
    obtain ⟨x, hxH, hxw⟩ := hmem
    have hφx : Ideal.Quotient.mk Q (e x) = w := by
      calc
        Ideal.Quotient.mk Q (e x) = φ (Ideal.Quotient.mk P x) :=
          (Ideal.quotientEquiv_mk P Q e rfl x).symm
        _ = φ (φ.symm w) := congrArg φ hxw
        _ = w := φ.apply_symm_apply w
    rw [Finset.coe_image, Finset.coe_image]
    exact ⟨e x, ⟨x, hxH, rfl⟩, hφx⟩

/-- Bounded-cardinality finite-quotient criterion for `IsIdealAdmissible` along a ring isomorphism
`e : 𝓞 K ≃+* S`: to prove `IsIdealAdmissible H`, it suffices that for every prime ideal
`Q : Ideal S` whose quotient `S ⧸ Q` is finite with `Nat.card (S ⧸ Q) ≤ H.card`, there exists an
element `s : S` omitted modulo `Q` by `e '' H` (i.e., `∀ h ∈ H, e h - s ∉ Q`). -/
theorem isIdealAdmissible_of_ringEquiv_forall_finite_quotient {S : Type*} [CommRing S]
    (e : 𝓞 K ≃+* S) {H : Finset (𝓞 K)}
    (h : ∀ Q : Ideal S, Q.IsPrime → Finite (S ⧸ Q) → Nat.card (S ⧸ Q) ≤ H.card →
      ∃ s : S, ∀ x ∈ H, e x - s ∉ Q) :
    IsIdealAdmissible H := by
  rw [isIdealAdmissible_iff_absNorm_le_card]
  intro P hP hPrime hle
  have _ : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
  let Q : Ideal S := P.map (e : 𝓞 K →+* S)
  have hQprime : Q.IsPrime := isPrime_map_of_ringEquiv e hPrime
  let φ : 𝓞 K ⧸ P ≃+* S ⧸ Q := Ideal.quotientEquiv P Q e rfl
  have hQfin : Finite (S ⧸ Q) := Finite.of_equiv (𝓞 K ⧸ P) φ.toEquiv
  have hQcard : Nat.card (S ⧸ Q) ≤ H.card := by
    rw [← Nat.card_congr φ.toEquiv, ← Ideal.absNorm_eq_natCard]
    exact hle
  obtain ⟨s, hs⟩ := h Q hQprime hQfin hQcard
  rw [Ideal.absNorm_eq_natCard, ← coe_image_ne_univ_iff_card_lt_of_finite]
  intro huniv
  have hmem : Ideal.Quotient.mk P (e.symm s) ∈
      (↑(H.image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) := by
    rw [huniv]; trivial
  rw [Finset.coe_image, Set.mem_image] at hmem
  obtain ⟨x, hxH, hxs⟩ := hmem
  have hdiff_P : x - e.symm s ∈ P := Ideal.Quotient.eq.mp hxs
  have hdiff_Q : e x - s ∈ Q := by
    have himg : e (x - e.symm s) ∈ Q := Ideal.mem_map_of_mem (e : 𝓞 K →+* S) hdiff_P
    rwa [map_sub, e.apply_symm_apply] at himg
  exact hs x hxH hdiff_Q

/-! ### 3. Rational-Integer Lifting and Degree-One Prime Characterization -/

private theorem card_image_intMod_eq_card_image_zmodCast (H : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    (H.image (· % (p : ℤ))).card = (H.image (Int.cast : ℤ → ZMod p)).card := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have himg : H.image (· % (p : ℤ)) =
      (H.image (Int.cast : ℤ → ZMod p)).image (fun z : ZMod p ↦ (z.val : ℤ)) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    change x % (p : ℤ) = ((x : ZMod p).val : ℤ)
    rw [ZMod.val_intCast]
  rw [himg]
  exact Finset.card_image_of_injective _ fun a b hab ↦
    ZMod.val_injective p (Int.ofNat.inj hab)

omit [NumberField K] in
private theorem image_intCast_quotient_mk_eq_image_zmod {P : Ideal (𝓞 K)} {p : ℕ}
    (hcomap : Ideal.span {(p : ℤ)} = P.comap (algebraMap ℤ (𝓞 K))) (H : Finset ℤ) :
    ((H.image Int.cast : Finset (𝓞 K)).image (Ideal.Quotient.mk P)).card =
      (H.image (Int.cast : ℤ → ZMod p)).card := by
  let f : ℤ ⧸ Ideal.span {(p : ℤ)} →+* 𝓞 K ⧸ P :=
    Ideal.quotientMap P (algebraMap ℤ (𝓞 K)) hcomap.le
  have hf_inj : Function.Injective f := Ideal.quotientMap_injective' hcomap.ge
  let g : ZMod p →+* 𝓞 K ⧸ P := f.comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have hg_inj : Function.Injective g :=
    hf_inj.comp (Int.quotientSpanNatEquivZMod p).symm.injective
  have himg :
      ((H.image Int.cast : Finset (𝓞 K)).image (Ideal.Quotient.mk P)) =
        (H.image (Int.cast : ℤ → ZMod p)).image g := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    have hmk : (Int.quotientSpanNatEquivZMod p).symm (x : ZMod p) =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) x := by
      have hcomp := RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_castRingHom p) x
      exact hcomp
    change Ideal.Quotient.mk P (x : 𝓞 K) = f ((Int.quotientSpanNatEquivZMod p).symm (x : ZMod p))
    rw [hmk]
    dsimp only [f]
    rw [Ideal.quotientMap_mk, algebraMap_int_eq, Int.coe_castRingHom]
  rw [himg, Finset.card_image_of_injective _ hg_inj]

/-- **Degree-one prime characterization of integer shift sets**: for `H : Finset ℤ`, the embedded
set `H.image Int.cast : Finset (𝓞 K)` is ideal-admissible in `𝓞 K` if and only if for every
rational prime `p ≤ H.card` that equals `Ideal.absNorm P` for some nonzero prime ideal `P` of
`𝓞 K`, the reductions of `H` modulo `p` occupy strictly fewer than `p` residue classes. -/
theorem isIdealAdmissible_intCast_iff_forall_prime_absNorm_eq (H : Finset ℤ) :
    IsIdealAdmissible (H.image Int.cast : Finset (𝓞 K)) ↔
      ∀ p : ℕ, p.Prime → p ≤ H.card →
        (∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P = p) →
        (H.image (· % (p : ℤ))).card < p := by
  rw [isIdealAdmissible_iff_card_lt_absNorm]
  constructor
  · rintro hH p hp _ ⟨P, hP, hPrime, hnorm⟩
    rw [card_image_intMod_eq_card_image_zmodCast H hp]
    have hlt := hH P hP hPrime
    rw [hnorm] at hlt
    have _ : P.IsMaximal := hPrime.isMaximal hP
    have hcomap : Ideal.span {(p : ℤ)} = P.comap (algebraMap ℤ (𝓞 K)) := by
      simpa [hnorm] using Ideal.span_singleton_absNorm (I := P) (hnorm ▸ hp)
    rwa [image_intCast_quotient_mk_eq_image_zmod hcomap H] at hlt
  · intro hdeg P hP hPrime
    have _ : P.IsMaximal := hPrime.isMaximal hP
    obtain ⟨p, n, hn, hpP, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hcomap_le : Ideal.span {(p : ℤ)} ≤ P.comap (algebraMap ℤ (𝓞 K)) := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      simpa using hpP
    have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)).isMaximal
          (Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.ne_zero))
    have hcomap : Ideal.span {(p : ℤ)} = P.comap (algebraMap ℤ (𝓞 K)) :=
      hp_max.eq_of_le (hPrime.comap (algebraMap ℤ (𝓞 K))).ne_top hcomap_le
    rw [image_intCast_quotient_mk_eq_image_zmod hcomap H,
      ← card_image_intMod_eq_card_image_zmodCast H hp]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · have hn1 : n = 1 := h1.symm
      subst hn1
      rw [pow_one] at hnorm
      rw [hnorm]
      rcases le_or_gt p H.card with hple | hpgt
      · exact hdeg p hp hple ⟨P, hP, hPrime, hnorm⟩
      · exact Finset.card_image_le.trans_lt hpgt
    · have _ : NeZero p := ⟨hp.ne_zero⟩
      have hcard_le_p : (H.image (· % (p : ℤ))).card ≤ p := by
        rw [card_image_intMod_eq_card_image_zmodCast H hp]
        exact (Finset.card_le_univ _).trans (by rw [ZMod.card p])
      have hp_lt_pow : p < p ^ n := by
        calc
          p = p ^ 1 := (pow_one p).symm
          _ < p ^ n := Nat.pow_lt_pow_right hp.one_lt hn2
      rw [hnorm]
      exact hcard_le_p.trans_lt hp_lt_pow

/-- Every prime-admissible finite set `H : Finset ℕ` lifts via `Nat.cast` to an ideal-admissible
finite set in `𝓞 K` for every number field `K`. -/
theorem isIdealAdmissible_natCast_of_isPrimeAdmissible {H : Finset ℕ}
    (hH : H.IsPrimeAdmissible) :
    IsIdealAdmissible (H.image Nat.cast : Finset (𝓞 K)) := by
  have heq : (H.image Nat.cast : Finset (𝓞 K)) =
      (H.image (Nat.cast : ℕ → ℤ)).image (Int.cast : ℤ → 𝓞 K) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ ↦ (Int.cast_natCast x).symm
  rw [heq, isIdealAdmissible_intCast_iff_forall_prime_absNorm_eq]
  intro p hp _ _
  have himg :
      (H.image (Nat.cast : ℕ → ℤ)).image (· % (p : ℤ)) =
        (H.image (· % p)).image (Nat.cast : ℕ → ℤ) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ ↦ Int.natCast_emod x p
  rw [himg, Finset.card_image_of_injective _ Nat.cast_injective]
  exact hH p hp

end IdealAdmissibleChar

/-! ### 4. Norm Diameter `normDiam` -/

/-- The *norm diameter* of a finite set `H ⊆ 𝓞 K` is the maximum absolute integer norm
`|(Algebra.norm ℤ (x - y))|` over ordered pairs `(x, y)` of distinct elements of `H` (equal to `0`
when `H.card ≤ 1`). -/
noncomputable def normDiam {K : Type*} [Field K] (H : Finset (𝓞 K)) : ℕ :=
  H.offDiag.sup (fun x ↦ (Algebra.norm ℤ (x.1 - x.2)).natAbs)

/-- Definitional equality for `NumberField.RingOfIntegers.normDiam`. -/
theorem normDiam_def {K : Type*} [Field K] (H : Finset (𝓞 K)) :
    normDiam H = H.offDiag.sup (fun x ↦ (Algebra.norm ℤ (x.1 - x.2)).natAbs) :=
  rfl

section NormDiam

variable {K : Type*} [Field K]

/-- The norm diameter of the empty `Finset (𝓞 K)` is `0`. -/
@[simp]
theorem normDiam_empty : normDiam (∅ : Finset (𝓞 K)) = 0 := by
  simp [normDiam_def]

/-- The norm diameter of any singleton `{a}` in `𝓞 K` is `0`. -/
@[simp]
theorem normDiam_singleton (a : 𝓞 K) : normDiam ({a} : Finset (𝓞 K)) = 0 := by
  simp [normDiam_def]

/-- Pairwise norm difference bound: for distinct `x, y ∈ H`, `|N_{K/ℚ}(x - y)| ≤ normDiam H`. -/
theorem natAbs_norm_sub_le_normDiam {H : Finset (𝓞 K)} {x y : 𝓞 K} (hx : x ∈ H) (hy : y ∈ H)
    (hxy : x ≠ y) : (Algebra.norm ℤ (x - y)).natAbs ≤ normDiam H := by
  rw [normDiam_def]
  have hmem : (x, y) ∈ H.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
  exact Finset.le_sup (f := fun p : 𝓞 K × 𝓞 K ↦ (Algebra.norm ℤ (p.1 - p.2)).natAbs) hmem

/-- Upper-bound characterization of `normDiam H`. -/
theorem normDiam_le_iff {H : Finset (𝓞 K)} {D : ℕ} :
    normDiam H ≤ D ↔ ∀ x ∈ H, ∀ y ∈ H, x ≠ y → (Algebra.norm ℤ (x - y)).natAbs ≤ D := by
  rw [normDiam_def, Finset.sup_le_iff]
  constructor
  · intro h x hx y hy hxy
    exact h (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)
  · rintro h ⟨x, y⟩ hmem
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hmem
    exact h x hx y hy hxy

/-- When `2 ≤ H.card`, `normDiam H` is attained by some distinct pair `x, y ∈ H`. -/
theorem exists_natAbs_norm_sub_eq_normDiam {H : Finset (𝓞 K)} (hcard : 2 ≤ H.card) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ (Algebra.norm ℤ (x - y)).natAbs = normDiam H := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hne₀⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hcard)
  have hne_off : H.offDiag.Nonempty := ⟨(x₀, y₀), Finset.mem_offDiag.mpr ⟨hx₀, hy₀, hne₀⟩⟩
  obtain ⟨⟨x, y⟩, hmem, hsup⟩ :=
    Finset.exists_mem_eq_sup H.offDiag hne_off (fun p ↦ (Algebra.norm ℤ (p.1 - p.2)).natAbs)
  obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hmem
  exact ⟨x, hx, y, hy, hxy, hsup.symm.trans (normDiam_def H).symm⟩

/-- Subset monotonicity of `normDiam`. -/
theorem normDiam_subset {H₁ H₂ : Finset (𝓞 K)} (hsub : H₁ ⊆ H₂) :
    normDiam H₁ ≤ normDiam H₂ :=
  normDiam_le_iff.mpr fun _ hx _ hy hxy ↦ natAbs_norm_sub_le_normDiam (hsub hx) (hsub hy) hxy

/-- Leftward additive translation leaves `normDiam` invariant. -/
theorem normDiam_image_add_left (H : Finset (𝓞 K)) (c : 𝓞 K) :
    normDiam (H.image (c + ·)) = normDiam H := by
  apply le_antisymm
  · rw [normDiam_le_iff]
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hxy : x ≠ y := fun h ↦ huv (congrArg (c + ·) h)
    have hsub : (c + x) - (c + y) = x - y := add_sub_add_left_eq_sub x y c
    rw [hsub]
    exact natAbs_norm_sub_le_normDiam hx hy hxy
  · rw [normDiam_le_iff]
    intro x hx y hy hxy
    have hu : c + x ∈ H.image (c + ·) := Finset.mem_image_of_mem _ hx
    have hv : c + y ∈ H.image (c + ·) := Finset.mem_image_of_mem _ hy
    have huv : c + x ≠ c + y := fun h ↦ hxy (add_left_cancel h)
    have hsub : (c + x) - (c + y) = x - y := add_sub_add_left_eq_sub x y c
    simpa only [hsub] using natAbs_norm_sub_le_normDiam hu hv huv

/-- Rightward additive translation leaves `normDiam` invariant. -/
theorem normDiam_image_add_right (H : Finset (𝓞 K)) (c : 𝓞 K) :
    normDiam (H.image (· + c)) = normDiam H := by
  have heq : H.image (· + c) = H.image (c + ·) :=
    Finset.image_congr fun x _ ↦ add_comm x c
  rw [heq, normDiam_image_add_left]

private theorem normDiam_eq_zero_of_card_lt_two {H : Finset (𝓞 K)} (hlt : H.card < 2) :
    normDiam H = 0 := by
  refine Nat.eq_zero_of_le_zero (normDiam_le_iff.mpr fun x hx y hy hxy ↦ ?_)
  exfalso
  have hsub : ({x, y} : Finset (𝓞 K)) ⊆ H := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · exact hx
    · exact (Finset.mem_singleton.mp hzy) ▸ hy
  have h2 : 2 ≤ H.card := by
    simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
  omega

/-- Nonzero left scaling multiplies `normDiam` by `(Algebra.norm ℤ γ).natAbs`. -/
theorem normDiam_image_mul_left {H : Finset (𝓞 K)} {γ : 𝓞 K} (hγ : γ ≠ 0) :
    normDiam (H.image (γ * ·)) = (Algebra.norm ℤ γ).natAbs * normDiam H := by
  rcases lt_or_ge H.card 2 with hlt | hge
  · rw [normDiam_eq_zero_of_card_lt_two hlt,
      normDiam_eq_zero_of_card_lt_two (Finset.card_image_le.trans_lt hlt), mul_zero]
  · apply le_antisymm
    · rw [normDiam_le_iff]
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have hxy : x ≠ y := fun h ↦ huv (congrArg (γ * ·) h)
      rw [← mul_sub, map_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (natAbs_norm_sub_le_normDiam hx hy hxy)
    · obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_natAbs_norm_sub_eq_normDiam hge
      have hu : γ * x ∈ H.image (γ * ·) := Finset.mem_image_of_mem _ hx
      have hv : γ * y ∈ H.image (γ * ·) := Finset.mem_image_of_mem _ hy
      have huv : γ * x ≠ γ * y := (mul_right_injective₀ hγ).ne hxy
      have hle := natAbs_norm_sub_le_normDiam hu hv huv
      rwa [← mul_sub, map_mul, Int.natAbs_mul, heq] at hle

end NormDiam

/-! ### 5. Prime Norm Bridge, Hardy–Littlewood Conjecture, Base Cases, and Sharpness -/

/-- If the integer norm of `x : 𝓞 K` has prime absolute value, then `x` is a prime element of
`𝓞 K`. -/
theorem prime_of_natPrime_natAbs_norm {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (hp : Nat.Prime (Algebra.norm ℤ x).natAbs) :
    Prime x := by
  have hirr : Irreducible (Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K)))) := by
    rw [Ideal.absNorm_span_singleton]
    exact (Nat.irreducible_iff_nat_prime _).mpr hp
  exact Ideal.prime_of_irreducible_absNorm_span hirr

/-- **First Hardy–Littlewood Prime `k`-Tuples Conjecture for a Number Field `K`**
(Hardy–Littlewood 1923, *Acta Math.* 44, 1–70; Hensley–Richards 1973, *Acta Arith.* 25, 375–391):
for every ideal-admissible finite subset `H ⊆ 𝓞 K`, there exist infinitely many algebraic integers
`α : 𝓞 K` such that `α + h` is a prime element of `𝓞 K` for every `h ∈ H`. -/
def FirstHardyLittlewoodConjecture (K : Type*) [Field K] : Prop :=
  ∀ H : Finset (𝓞 K), IsIdealAdmissible H → {α : 𝓞 K | ∀ h ∈ H, Prime (α + h)}.Infinite

/-- Definitional equality for `NumberField.RingOfIntegers.FirstHardyLittlewoodConjecture`. -/
theorem firstHardyLittlewoodConjecture_def (K : Type*) [Field K] :
    FirstHardyLittlewoodConjecture K =
      (∀ H : Finset (𝓞 K), IsIdealAdmissible H →
        {α : 𝓞 K | ∀ h ∈ H, Prime (α + h)}.Infinite) :=
  rfl

/-- Unfolding characterization of `NumberField.RingOfIntegers.FirstHardyLittlewoodConjecture`. -/
@[grind =]
theorem firstHardyLittlewoodConjecture_iff {K : Type*} [Field K] :
    FirstHardyLittlewoodConjecture K ↔
      ∀ H : Finset (𝓞 K), IsIdealAdmissible H →
        {α : 𝓞 K | ∀ h ∈ H, Prime (α + h)}.Infinite :=
  Iff.rfl

section BaseAndSharpness

/-- Unconditional `m = 0` prime-norm cluster base case over an arbitrary number field `K`: for
`H.card = 0` and any `N : ℕ`, taking `α = (N : 𝓞 K)` achieves `(N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α`
and `N ≤ (Algebra.norm ℤ α).natAbs`. -/
theorem idealAdmissible_prime_norm_clusters_zero {K : Type*} [Field K] [NumberField K]
    {H : Finset (𝓞 K)} (hcard : H.card = 0) (N : ℕ) :
    ∃ α : 𝓞 K, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
      0 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card := by
  rw [Finset.card_eq_zero.mp hcard]
  refine ⟨(N : 𝓞 K), ?_, ?_, by simp⟩
  · have htr : Algebra.trace ℤ (𝓞 K) (algebraMap ℤ (𝓞 K) (N : ℤ)) =
        (Module.finrank ℤ (𝓞 K) : ℤ) * (N : ℤ) := by
      rw [Algebra.trace_algebraMap, nsmul_eq_mul]
    have hpos : (1 : ℤ) ≤ (Module.finrank ℤ (𝓞 K) : ℤ) :=
      Nat.one_le_cast.mpr Module.finrank_pos
    have hcast : (algebraMap ℤ (𝓞 K) (N : ℤ)) = (N : 𝓞 K) := by simp
    rw [← hcast, htr]
    exact le_mul_of_one_le_left (Nat.cast_nonneg N) hpos
  · have hnorm : Algebra.norm ℤ (N : 𝓞 K) = (N : ℤ) ^ Module.finrank ℤ (𝓞 K) :=
      Algebra.norm_natCast ℤ N
    rw [hnorm, Int.natAbs_pow, Int.natAbs_natCast]
    rcases eq_or_ne N 0 with rfl | hN
    · exact Nat.zero_le _
    · calc
        N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ Module.finrank ℤ (𝓞 K) :=
          Nat.pow_le_pow_right (Nat.pos_of_ne_zero hN) Module.finrank_pos

/-- Unconditional `m = 1` prime-norm cluster base case over `ℚ`: for any `H : Finset (𝓞 ℚ)` with
`H.card = 1`, `IsIdealAdmissible H`, and any `N : ℕ`, there exists `α : 𝓞 ℚ` with trace and norm
at least `N` such that `α + h` has prime norm for at least one `h ∈ H`. -/
theorem idealAdmissible_prime_norm_clusters_one_rat {H : Finset (𝓞 ℚ)} (hcard : H.card = 1) :
    IsIdealAdmissible H → ∀ N : ℕ,
      ∃ α : 𝓞 ℚ, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 ℚ) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
        1 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card := by
  intro _ N
  obtain ⟨h₀, hh₀⟩ := Finset.card_eq_one.mp hcard
  let e : 𝓞 ℚ ≃ₐ[ℤ] ℤ :=
    AlgEquiv.ofCommutes Rat.ringOfIntegersEquiv fun z ↦ by
      simp
  let m₀ : ℤ := e h₀
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + m₀.natAbs)
  let z : ℤ := (p : ℤ) - m₀
  let α : 𝓞 ℚ := e.symm z
  have hz_ge : (N : ℤ) ≤ z := by
    have habs : m₀ ≤ (m₀.natAbs : ℤ) := Int.le_natAbs
    have hp_ge' : (N : ℤ) + (m₀.natAbs : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge
    dsimp only [z]
    omega
  have htr : Algebra.trace ℤ (𝓞 ℚ) α = z := by
    rw [← Algebra.trace_eq_of_algEquiv e α, Algebra.trace_self, LinearMap.id_apply,
      e.apply_symm_apply]
  have hnorm_α : Algebra.norm ℤ α = z := by
    rw [← Algebra.norm_eq_of_algEquiv e α, Algebra.norm_self, MonoidHom.id_apply,
      e.apply_symm_apply]
  have hnorm_sum : Algebra.norm ℤ (α + h₀) = (p : ℤ) := by
    rw [← Algebra.norm_eq_of_algEquiv e (α + h₀), Algebra.norm_self, MonoidHom.id_apply, map_add,
      e.apply_symm_apply]
    dsimp only [z, m₀]
    ring
  refine ⟨α, htr ▸ hz_ge, ?_, ?_⟩
  · rw [hnorm_α]
    have hz_nonneg : 0 ≤ z := le_trans (Nat.cast_nonneg N) hz_ge
    have hcast : (N : ℤ) ≤ (z.natAbs : ℤ) := by
      rwa [Int.natAbs_of_nonneg hz_nonneg]
    exact_mod_cast hcast
  · refine Finset.card_pos.mpr ⟨h₀, Finset.mem_filter.mpr ⟨hh₀ ▸ Finset.mem_singleton_self h₀, ?_⟩⟩
    rwa [hnorm_sum, Int.natAbs_natCast]

/-- **Local congruence obstruction for non-ideal-admissible sets**: if `¬ IsIdealAdmissible H`,
there exists a nonzero prime ideal `P` of `𝓞 K` such that every translate `α + H` (`α : 𝓞 K`)
intersects `P` (and hence `Ideal.absNorm P` divides `(Algebra.norm ℤ (α + h)).natAbs` for some
`h ∈ H`). -/
theorem exists_mem_prime_ideal_of_not_isIdealAdmissible {K : Type*} [Field K] [NumberField K]
    {H : Finset (𝓞 K)} (hnot : ¬ IsIdealAdmissible H) :
    ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧
      ∀ α : 𝓞 K, ∃ h ∈ H, α + h ∈ P ∧ Ideal.absNorm P ∣ (Algebra.norm ℤ (α + h)).natAbs := by
  rw [isIdealAdmissible_iff_ne_bot] at hnot
  push Not at hnot
  obtain ⟨P, hP, hPrime, huniv⟩ := hnot
  refine ⟨P, hP, hPrime, fun α ↦ ?_⟩
  have hmem : Ideal.Quotient.mk P (-α) ∈ (↑(H.image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) := by
    rw [huniv]; trivial
  rw [Finset.coe_image, Set.mem_image] at hmem
  obtain ⟨h, hhH, hmk⟩ := hmem
  have hdiff : h - (-α) ∈ P := Ideal.Quotient.eq.mp hmk
  have hsum : α + h ∈ P := by
    convert hdiff using 1
    ring
  have hdvd : Ideal.absNorm P ∣ (Algebra.norm ℤ (α + h)).natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    exact Ideal.absNorm_dvd_norm_of_mem hsum
  exact ⟨h, hhH, hsum, hdvd⟩

/-- Sharpness of `m ≤ H.card`: if `H.card < m`, no translate `α + H` can contain `m` elements of
prime norm. -/
theorem not_prime_norm_clusters_of_card_lt {K : Type*} [Field K] {H : Finset (𝓞 K)} {m : ℕ}
    (hcard : H.card < m) :
    ¬ (∀ _ : ℕ, ∃ α : 𝓞 K,
      m ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card) := by
  intro hall
  obtain ⟨α, hm⟩ := hall 0
  exact not_le_of_gt ((Finset.card_filter_le H _).trans_lt hcard) hm

/-! ### 6. Concrete `m = 2` Non-Admissibility Sharpness Witness in `ℚ(i)` -/

private noncomputable def gaussianTheta : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
  NumberField.integralSqrt
    (show (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) ^ 2 =
      algebraMap ℤ (QuadraticAlgebra ℚ (-1 : ℚ) 0) (-1 : ℤ) by ext <;> simp [sq])

private theorem minpoly_gaussianTheta :
    minpoly ℤ gaussianTheta = Polynomial.X ^ 2 - Polynomial.C (-1 : ℤ) :=
  NumberField.minpoly_integralSqrt _ Fact.out

private theorem adjoin_gaussianTheta :
    Algebra.adjoin ℚ {(gaussianTheta : QuadraticAlgebra ℚ (-1 : ℚ) 0)} = ⊤ := by
  rw [gaussianTheta, NumberField.RingOfIntegers.coe_eq_algebraMap,
    NumberField.algebraMap_integralSqrt]
  exact QuadraticAlgebra.adjoin_omega_eq_top

private theorem exists_coords_gaussian (α : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    ∃ a b : ℤ, Algebra.norm ℤ α = a ^ 2 + b ^ 2 ∧ Algebra.norm ℤ (α + 1) = (a + 1) ^ 2 + b ^ 2 := by
  have hadj : Algebra.adjoin ℤ ({gaussianTheta} : Set (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))) = ⊤ :=
    NumberField.adjoin_gen_eq_top_of_mod_four_ne_one minpoly_gaussianTheta adjoin_gaussianTheta
      isUnit_one.neg.squarefree (by decide)
  have hmem : α ∈ Algebra.adjoin ℤ ({gaussianTheta} : Set (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))) :=
    hadj ▸ trivial
  obtain ⟨P, hP⟩ := Algebra.adjoin_singleton_eq_range_aeval ℤ gaussianTheta ▸ hmem
  have hθ2 : gaussianTheta ^ 2 = -1 := by simpa using NumberField.gen_sq minpoly_gaussianTheta
  have hex : ∀ Q : Polynomial ℤ,
      ∃ a b : ℤ, Polynomial.aeval gaussianTheta Q = (a : _) + (b : _) * gaussianTheta := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨a₁, b₁, h₁⟩ := ihp; obtain ⟨a₂, b₂, h₂⟩ := ihq
      exact ⟨a₁ + a₂, b₁ + b₂, by rw [map_add, h₁, h₂]; push_cast; ring⟩
    | monomial n c =>
      induction n with
      | zero => exact ⟨c, 0, by simp⟩
      | succ k ih =>
        obtain ⟨a, b, hk⟩ := ih
        refine ⟨-b, a, ?_⟩
        rw [← Polynomial.monomial_mul_X, map_mul, Polynomial.aeval_X, hk]
        push_cast; linear_combination (b : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) * hθ2
  obtain ⟨a, b, hab⟩ := hex P
  have hα : α = (a : _) + (b : _) * gaussianTheta := hP.symm.trans hab
  have hα1 : α + 1 = ((a + 1 : ℤ) : _) + (b : _) * gaussianTheta := by rw [hα]; push_cast; ring
  refine ⟨a, b, ?_, ?_⟩
  · rw [hα, TauCeti.NumberField.norm_int_add_mul_gen minpoly_gaussianTheta adjoin_gaussianTheta]
    ring
  · rw [hα1, TauCeti.NumberField.norm_int_add_mul_gen minpoly_gaussianTheta adjoin_gaussianTheta]
    ring

/-- In the Gaussian ring of integers `𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)`, the two-element set
`{0, 1}` is **not** ideal-admissible: it covers both residue classes modulo the prime ideal of
absolute norm `2` generated by `1 + i`. -/
theorem not_isIdealAdmissible_zero_one_gaussian :
    ¬ IsIdealAdmissible ({0, 1} : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))) := by
  have heq : ({0, 1} : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))) =
      ({0, 1} : Finset ℤ).image (Int.cast : ℤ → 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) := by
    rw [Finset.image_insert, Finset.image_singleton, Int.cast_zero, Int.cast_one]
  rw [heq, isIdealAdmissible_intCast_iff_forall_prime_absNorm_eq]
  push Not
  let π : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0) := (1 : ℤ) + (1 : ℤ) * gaussianTheta
  have hnorm_π : Algebra.norm ℤ π = 2 := by
    have hn :=
      TauCeti.NumberField.norm_int_add_mul_gen minpoly_gaussianTheta adjoin_gaussianTheta 1 1
    dsimp only [π]
    norm_num at hn ⊢
    exact hn
  have habs_π :
      Ideal.absNorm (Ideal.span ({π} : Set (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)))) = 2 := by
    rw [Ideal.absNorm_span_singleton, hnorm_π]; rfl
  have hprime_span :
      (Ideal.span ({π} : Set (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)))).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm
      (habs_π ▸ (Nat.irreducible_iff_nat_prime 2).mpr Nat.prime_two)
  have hne_bot : Ideal.span ({π} : Set (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.absNorm_bot] at habs_π; exact absurd habs_π (by decide)
  exact ⟨2, Nat.prime_two, by decide, ⟨Ideal.span {π}, hne_bot, hprime_span, habs_π⟩, by decide⟩

/-- Concrete `m = 2` sharpness obstruction on `ℚ(i)` (`QuadraticAlgebra ℚ (-1 : ℚ) 0`): for the
non-ideal-admissible pair `{0, 1}`, there is **no** algebraic integer `α` with
`10 ≤ (Algebra.norm ℤ α).natAbs` for which both `α` and `α + 1` have prime norm. -/
theorem not_exists_prime_norm_pair_zero_one_gaussian :
    ¬ ∃ α : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0),
      10 ≤ (Algebra.norm ℤ α).natAbs ∧
        Nat.Prime (Algebra.norm ℤ α).natAbs ∧
        Nat.Prime (Algebra.norm ℤ (α + 1)).natAbs := by
  rintro ⟨α, hge10, hp₀, hp₁⟩
  obtain ⟨a, b, hn0, hn1⟩ := exists_coords_gaussian α
  have hn0_nonneg : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hn1_nonneg : 0 ≤ (a + 1) ^ 2 + b ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hge10' : (10 : ℤ) ≤ a ^ 2 + b ^ 2 := by
    have h1 : (10 : ℤ) ≤ ((Algebra.norm ℤ α).natAbs : ℤ) := by exact_mod_cast hge10
    rwa [hn0, Int.natAbs_of_nonneg hn0_nonneg] at h1
  have hgt2_1 : (2 : ℤ) < (a + 1) ^ 2 + b ^ 2 := by
    by_cases ha : a ≤ -3
    · nlinarith [sq_nonneg b, show 4 ≤ (a + 1) ^ 2 by nlinarith]
    · rcases eq_or_lt_of_le (by omega : -2 ≤ a) with ha2 | ha1
      · rw [← ha2] at hge10' ⊢; nlinarith
      · rcases eq_or_lt_of_le (by omega : -1 ≤ a) with ha_neg1 | ha0
        · rw [← ha_neg1] at hge10' ⊢; nlinarith
        · nlinarith [show 0 ≤ a by omega]
  have hparity : 2 ∣ (a ^ 2 + b ^ 2) ∨ 2 ∣ ((a + 1) ^ 2 + b ^ 2) := by
    have hdiff : ((a + 1) ^ 2 + b ^ 2) - (a ^ 2 + b ^ 2) = 2 * a + 1 := by ring
    omega
  rcases hparity with hdvd0 | hdvd1
  · have hdvd0' : 2 ∣ (Algebra.norm ℤ α).natAbs := by
      rw [← Int.natCast_dvd_natCast, hn0, Int.natAbs_of_nonneg hn0_nonneg]; exact hdvd0
    have heq2 : (Algebra.norm ℤ α).natAbs = 2 := (hp₀.dvd_iff_eq (by decide)).mp hdvd0'
    omega
  · have hdvd1' : 2 ∣ (Algebra.norm ℤ (α + 1)).natAbs := by
      rw [← Int.natCast_dvd_natCast, hn1, Int.natAbs_of_nonneg hn1_nonneg]; exact hdvd1
    have heq2 : (Algebra.norm ℤ (α + 1)).natAbs = 2 := (hp₁.dvd_iff_eq (by decide)).mp hdvd1'
    have heq2' : (a + 1) ^ 2 + b ^ 2 = 2 := by
      have hcast : ((Algebra.norm ℤ (α + 1)).natAbs : ℤ) = 2 := by exact_mod_cast heq2
      rwa [hn1, Int.natAbs_of_nonneg hn1_nonneg] at hcast
    omega

end BaseAndSharpness

end NumberField.RingOfIntegers
