/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Tropical.Basic
public import PaperLib.Algebra.Semiring.BourneQuotient
public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import PaperLib.RingTheory.Nilpotent.PrimeRadical
public import PaperLib.Topology.Separation.PSpace

import Mathlib.RingTheory.HopkinsLevitzki
import PaperLib.RingTheory.Spectrum.Semilocal

/-!
# $\pi$-Regular Semirings, Reduced Quotients, Semiring Radicals, and Noetherian--Artinian Theory

This module develops semiring-level von Neumann regularity, $\pi$-regularity, additive and
multiplicative idempotence, and left subtractivity; bridges commutative $\pi$-regularity to
zero-dimensionality and von Neumann regularity of the reduced quotient $R / \mathrm{Nil}(R)$;
defines the semiring Jacobson radical alongside the Baer--McCoy prime radical; proves the six-way
Noetherian--Artinian characterization; and provides nontrivial separating examples.

## Main definitions

- `Semiring.IsVonNeumannRegular` (compatibility abbreviation for the generalized canonical
  `Ring.IsVonNeumannRegular` from `PaperLib.Topology.Separation.PSpace`), `Semiring.IsPiRegular`:
  semiring von Neumann regularity (`a * b * a = a`) and $\pi$-regularity
  (`∃ n ≥ 1, a ^ n * b * a ^ n = a ^ n`).
- `Semiring.IsAddIdempotent`, `Semiring.IsMulIdempotent`, `Semiring.IsIdempotent`: additive,
  multiplicative, and simultaneous (both additive and multiplicative) idempotence for semirings.
- `Semiring.IsLeftSubtractive`: semirings in which every left ideal is subtractive.
- `PrimeSpectrum.homeomorphQuotientNilradical`: canonical Zariski homeomorphism
  `PrimeSpectrum (R ⧸ nilradical R) ≃ₜ PrimeSpectrum R`.
- `Ideal.semiringJacobson`: intersection of all maximal left ideals of a semiring.

## Main results

- `Ring.isVonNeumannRegularSemiring_iff_isVonNeumannRegular`,
  `Semiring.isPiRegular_iff_isStronglyPiRegular`, `Ring.instIsLeftSubtractive`, and `RingEquiv`
  invariance lemmas: comparisons with ring-level regularity, strong $\pi$-regularity, and
  isomorphism invariance.
- `CommRing.krullDimLE_zero_tfae`, `CommRing.krullDimLE_zero_iff_isPiRegular`,
  `CommRing.isPiRegular_iff_isVonNeumannRegular_quotient_nilradical`: three-way equivalence
  between `Ring.KrullDimLE 0 R`, `Ring.IsVonNeumannRegular (R ⧸ nilradical R)`, and
  `Semiring.IsPiRegular R` for any commutative ring `R`.
- `Ideal.semiringJacobson_eq_ringJacobson`, `Ring.primeRadical_eq_sInf_isPrime`,
  `Ring.primeRadical_eq_bot_iff`: radical comparisons for commutative semirings and rings.
- `CommRing.isArtinianRing_of_isNoetherianRing_tfae`,
  `CommRing.isArtinianRing_iff_isPiRegular_of_isNoetherianRing`: six-way characterization of
  Artinian rings among commutative Noetherian rings.
- Separating nontrivial examples for `ZMod 4`, `ℤ`, `ℚ`, `ZMod 2`, `ℕ`,
  `MinTropical (WithTop PUnit)`, and `MinTropical (WithTop ℤ)`.

## References

- Jonathan S. Golan, *Semirings and their Applications*, Springer, 1999,
  doi:10.1007/978-94-015-9333-5.
- Irving Kaplansky, *Topological Representation of Algebras. II*, Trans. Amer. Math. Soc. 68
  (1950), 62--75, doi:10.1090/s0002-9947-1950-0032612-4.
- Nathan Jacobson, *Basic Algebra. II*, 2nd ed., W. H. Freeman, New York, 1989,
  ISBN 0-7167-1933-9, MR1009787.
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  MR0242802, Zbl 0175.03601.
* J. Abuhlail, A. Alfaraj, *Lower Separation Axioms for X-top Lattices*, arXiv:2510.22355 (2025)
  (source licensed under CC BY 4.0).

## Tags

pi-regular semiring, von Neumann regular, idempotent semiring, subtractive semiring,
nilradical, Krull dimension zero, Artinian ring, semiring Jacobson radical
-/

public section

/-! ### 1. Semiring Von Neumann Regularity, $\pi$-Regularity, Idempotence, and Subtractivity -/

namespace Semiring

/-- Compatibility abbreviation for the canonical semiring-generalized `Ring.IsVonNeumannRegular`
(`PaperLib.Topology.Separation.PSpace`): every element `a : S` admits `b : S` such that
`a * b * a = a`. -/
abbrev IsVonNeumannRegular (S : Type*) [Semiring S] : Prop :=
  Ring.IsVonNeumannRegular S

/-- Every `a : S` in a von Neumann regular semiring admits an inner inverse `b : S` with
`a * b * a = a`. -/
theorem IsVonNeumannRegular.exists_mul_self {S : Type*} {inst : Semiring S}
    [self : Semiring.IsVonNeumannRegular S] (a : S) : ∃ b : S, a * b * a = a :=
  Ring.IsVonNeumannRegular.exists_mul_self a

/-- Characterization of `Semiring.IsVonNeumannRegular`. -/
theorem isVonNeumannRegular_iff {S : Type*} [Semiring S] :
    Semiring.IsVonNeumannRegular S ↔ ∀ a : S, ∃ b : S, a * b * a = a :=
  Ring.isVonNeumannRegular_iff

/-- A semiring `S` is **$\pi$-regular** (`Semiring.IsPiRegular S`) if for every `a : S` there exist
`b : S` and `n : ℕ` with `1 ≤ n` such that `a ^ n * b * a ^ n = a ^ n`. -/
class IsPiRegular (S : Type*) [Semiring S] : Prop where
  /-- Every `a : S` has a positive power admitting an inner inverse. -/
  exists_pow_mul_pow : ∀ a : S, ∃ b : S, ∃ n : ℕ, 1 ≤ n ∧ a ^ n * b * a ^ n = a ^ n

/-- Characterization of `Semiring.IsPiRegular`. -/
theorem isPiRegular_iff {S : Type*} [Semiring S] :
    Semiring.IsPiRegular S ↔
      ∀ a : S, ∃ b : S, ∃ n : ℕ, 1 ≤ n ∧ a ^ n * b * a ^ n = a ^ n :=
  ⟨fun h ↦ h.exists_pow_mul_pow, fun h ↦ ⟨h⟩⟩

namespace IsVonNeumannRegular

/-- Every von Neumann regular semiring is $\pi$-regular (at exponent `1`). -/
instance (priority := 100) toIsPiRegular {S : Type*} [Semiring S]
    [Semiring.IsVonNeumannRegular S] : Semiring.IsPiRegular S where
  exists_pow_mul_pow a := by
    obtain ⟨b, hb⟩ := Ring.IsVonNeumannRegular.exists_mul_self a
    exact ⟨b, 1, le_rfl, by simpa only [pow_one] using hb⟩

end IsVonNeumannRegular

/-- A semiring `S` is **additively idempotent** (`Semiring.IsAddIdempotent S`) if `a + a = a`
for all `a : S`. -/
class IsAddIdempotent (S : Type*) [Semiring S] : Prop where
  /-- Additive idempotence: `a + a = a`. -/
  add_idem : ∀ a : S, a + a = a

/-- Characterization of `Semiring.IsAddIdempotent`. -/
theorem isAddIdempotent_iff {S : Type*} [Semiring S] :
    Semiring.IsAddIdempotent S ↔ ∀ a : S, a + a = a :=
  ⟨fun h ↦ h.add_idem, fun h ↦ ⟨h⟩⟩

/-- Rewriting `a + a` to `a` in any additively idempotent semiring. -/
theorem IsAddIdempotent.add_self {S : Type*} [Semiring S] [Semiring.IsAddIdempotent S] (a : S) :
    a + a = a :=
  Semiring.IsAddIdempotent.add_idem a

/-- A semiring `S` is **multiplicatively idempotent** (`Semiring.IsMulIdempotent S`) if
`a * a = a` for all `a : S`. -/
class IsMulIdempotent (S : Type*) [Semiring S] : Prop where
  /-- Multiplicative idempotence: `a * a = a`. -/
  mul_idem : ∀ a : S, a * a = a

/-- Characterization of `Semiring.IsMulIdempotent`. -/
theorem isMulIdempotent_iff {S : Type*} [Semiring S] :
    Semiring.IsMulIdempotent S ↔ ∀ a : S, a * a = a :=
  ⟨fun h ↦ h.mul_idem, fun h ↦ ⟨h⟩⟩

/-- Rewriting `a * a` to `a` in any multiplicatively idempotent semiring. -/
theorem IsMulIdempotent.mul_self {S : Type*} [Semiring S] [Semiring.IsMulIdempotent S] (a : S) :
    a * a = a :=
  Semiring.IsMulIdempotent.mul_idem a

namespace IsMulIdempotent

/-- Every multiplicatively idempotent semiring is von Neumann regular (taking `b = 1`). -/
instance (priority := 100) toIsVonNeumannRegular {S : Type*} [Semiring S]
    [Semiring.IsMulIdempotent S] : Semiring.IsVonNeumannRegular S where
  exists_mul_self a := ⟨1, by rw [mul_one, mul_self]⟩

/-- Every multiplicatively idempotent semiring is $\pi$-regular. -/
theorem toIsPiRegular {S : Type*} [Semiring S] [Semiring.IsMulIdempotent S] :
    Semiring.IsPiRegular S :=
  inferInstance

end IsMulIdempotent

/-- A semiring `S` is **idempotent** (`Semiring.IsIdempotent S`) if it is both additively
idempotent (`a + a = a`) and multiplicatively idempotent (`a * a = a`).

Note: in Golan's monograph and tropical algebra, "idempotent semiring" often refers only to
additive idempotence (`Semiring.IsAddIdempotent`). -/
class IsIdempotent (S : Type*) [Semiring S] : Prop extends
    Semiring.IsAddIdempotent S, Semiring.IsMulIdempotent S

/-- Characterization of `Semiring.IsIdempotent` via additive and multiplicative idempotence. -/
theorem isIdempotent_iff {S : Type*} [Semiring S] :
    Semiring.IsIdempotent S ↔ (∀ a : S, a + a = a) ∧ (∀ a : S, a * a = a) :=
  ⟨fun h ↦ ⟨h.add_idem, h.mul_idem⟩, fun ⟨ha, hm⟩ ↦ { add_idem := ha, mul_idem := hm }⟩

/-- A semiring `S` is **left subtractive** (`Semiring.IsLeftSubtractive S`) if every left ideal
`I : Ideal S` is subtractive (`Ideal.IsSubtractive I`). -/
class IsLeftSubtractive (S : Type*) [Semiring S] : Prop where
  /-- Every left ideal of `S` is subtractive. -/
  isSubtractive : ∀ I : Ideal S, I.IsSubtractive

/-- Characterization of `Semiring.IsLeftSubtractive`. -/
theorem isLeftSubtractive_iff {S : Type*} [Semiring S] :
    Semiring.IsLeftSubtractive S ↔ ∀ I : Ideal S, I.IsSubtractive :=
  ⟨fun h ↦ h.isSubtractive, fun h ↦ ⟨h⟩⟩

end Semiring

/-- Over any ring `R`, `Semiring.IsVonNeumannRegular R` coincides with `Ring.IsVonNeumannRegular R`.
-/
theorem Ring.isVonNeumannRegularSemiring_iff_isVonNeumannRegular {R : Type*} [Ring R] :
    Semiring.IsVonNeumannRegular R ↔ Ring.IsVonNeumannRegular R :=
  Iff.rfl

namespace IsStronglyPiRegular

/-- Every strongly $\pi$-regular semiring is $\pi$-regular: from `a ^ n = c * a ^ (n + 1)` and
`Commute a c`, iterating gives `a ^ n = a ^ n * c ^ n * a ^ n`. -/
instance (priority := 100) toIsPiRegularSemiring {S : Type*} [Semiring S] [IsStronglyPiRegular S] :
    Semiring.IsPiRegular S where
  exists_pow_mul_pow a := by
    obtain ⟨n, hn, c, hac, ha⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ a
    refine ⟨c ^ n, n, hn, ?_⟩
    have hiter : a ^ n = c ^ n * a ^ (n + n) := pow_eq_pow_mul_pow_add ha n
    have hcomm : c ^ n * a ^ n = a ^ n * c ^ n := ((hac.pow_left n).pow_right n).eq.symm
    calc
      a ^ n * c ^ n * a ^ n = c ^ n * a ^ n * a ^ n := by rw [← hcomm]
      _ = c ^ n * (a ^ n * a ^ n) := mul_assoc _ _ _
      _ = c ^ n * a ^ (n + n) := by rw [pow_add]
      _ = a ^ n := hiter.symm

end IsStronglyPiRegular

/-- Over a commutative semiring `S`, $\pi$-regularity coincides with strong $\pi$-regularity. -/
theorem Semiring.isPiRegular_iff_isStronglyPiRegular {S : Type*} [CommSemiring S] :
    Semiring.IsPiRegular S ↔ IsStronglyPiRegular S := by
  refine ⟨fun h ↦ ⟨fun a ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨b, n, hn, hb⟩ := h.exists_pow_mul_pow a
  refine ⟨n, hn, b * a ^ (n - 1), Commute.all a _, ?_⟩
  calc
    a ^ n = a ^ n * b * a ^ n := hb.symm
    _ = b * (a ^ n * a ^ n) := by ring
    _ = b * a ^ (n + n) := by rw [pow_add]
    _ = (b * a ^ (n - 1)) * a ^ (n + 1) := by
      rw [mul_assoc, ← pow_add, show n - 1 + (n + 1) = n + n by omega]

/-- Reordered quantifier characterization of `Ideal.IsSubtractive`. -/
theorem Ideal.isSubtractive_iff_forall_mem {S : Type*} [Semiring S] {I : Ideal S} :
    I.IsSubtractive ↔ ∀ r a : S, a ∈ I → r + a ∈ I → r ∈ I := by
  rw [Ideal.isSubtractive_iff]
  exact ⟨fun h r a ha hra ↦ h hra ha, fun h r a hra ha ↦ h r a ha hra⟩

namespace Ring

/-- Every ring is left subtractive. -/
instance (priority := 100) instIsLeftSubtractive {R : Type*} [Ring R] :
    Semiring.IsLeftSubtractive R where
  isSubtractive I := Ideal.instIsSubtractiveOfRing I

end Ring

section RingEquivTransfer

variable {S T : Type*} [Semiring S] [Semiring T]

/-- Semiring isomorphism preserves and reflects `Semiring.IsVonNeumannRegular`. -/
theorem RingEquiv.isVonNeumannRegularSemiring_iff (e : S ≃+* T) :
    Semiring.IsVonNeumannRegular S ↔ Semiring.IsVonNeumannRegular T :=
  RingEquiv.isVonNeumannRegular_iff e

/-- Semiring isomorphism preserves and reflects `Semiring.IsPiRegular`. -/
theorem RingEquiv.isPiRegularSemiring_iff (e : S ≃+* T) :
    Semiring.IsPiRegular S ↔ Semiring.IsPiRegular T := by
  rw [Semiring.isPiRegular_iff, Semiring.isPiRegular_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨b, n, hn, hb⟩ := h (e.symm y)
    refine ⟨e b, n, hn, ?_⟩
    simpa only [map_mul, map_pow, RingEquiv.apply_symm_apply] using congrArg e hb
  · obtain ⟨b, n, hn, hb⟩ := h (e x)
    refine ⟨e.symm b, n, hn, ?_⟩
    simpa only [map_mul, map_pow, RingEquiv.symm_apply_apply] using congrArg e.symm hb

/-- Semiring isomorphism preserves and reflects `Semiring.IsAddIdempotent`. -/
theorem RingEquiv.isAddIdempotent_iff (e : S ≃+* T) :
    Semiring.IsAddIdempotent S ↔ Semiring.IsAddIdempotent T := by
  rw [Semiring.isAddIdempotent_iff, Semiring.isAddIdempotent_iff]
  exact ⟨fun h y ↦ by rw [← e.apply_symm_apply y, ← map_add, h],
    fun h x ↦ by rw [← e.symm_apply_apply x, ← map_add, h]⟩

/-- Semiring isomorphism preserves and reflects `Semiring.IsMulIdempotent`. -/
theorem RingEquiv.isMulIdempotent_iff (e : S ≃+* T) :
    Semiring.IsMulIdempotent S ↔ Semiring.IsMulIdempotent T := by
  rw [Semiring.isMulIdempotent_iff, Semiring.isMulIdempotent_iff]
  exact ⟨fun h y ↦ by rw [← e.apply_symm_apply y, ← map_mul, h],
    fun h x ↦ by rw [← e.symm_apply_apply x, ← map_mul, h]⟩

/-- Semiring isomorphism preserves and reflects `Semiring.IsIdempotent`. -/
theorem RingEquiv.isIdempotent_iff (e : S ≃+* T) :
    Semiring.IsIdempotent S ↔ Semiring.IsIdempotent T := by
  rw [Semiring.isIdempotent_iff, Semiring.isIdempotent_iff]
  have ha := e.isAddIdempotent_iff
  have hm := e.isMulIdempotent_iff
  rw [Semiring.isAddIdempotent_iff, Semiring.isAddIdempotent_iff] at ha
  rw [Semiring.isMulIdempotent_iff, Semiring.isMulIdempotent_iff] at hm
  exact and_congr ha hm

/-- Semiring isomorphism preserves and reflects `Ideal.IsSubtractive` along `Ideal.comap`. -/
theorem RingEquiv.isSubtractive_comap_iff (e : S ≃+* T) (I : Ideal T) :
    (I.comap (e : S →+* T)).IsSubtractive ↔ I.IsSubtractive := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Ideal.instIsSubtractiveComap (e : S →+* T) I⟩
  rw [Ideal.isSubtractive_iff] at h ⊢
  intro x y hxy hy
  have hcomap : e.symm x + e.symm y ∈ I.comap (e : S →+* T) := by
    simpa only [Ideal.mem_comap, RingHom.coe_coe, map_add, RingEquiv.apply_symm_apply] using hxy
  have hy' : e.symm y ∈ I.comap (e : S →+* T) := by
    simpa only [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply] using hy
  have hx' := h hcomap hy'
  simpa only [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply] using hx'

/-- Semiring isomorphism preserves and reflects `Semiring.IsLeftSubtractive`. -/
theorem RingEquiv.isLeftSubtractive_iff (e : S ≃+* T) :
    Semiring.IsLeftSubtractive S ↔ Semiring.IsLeftSubtractive T := by
  rw [Semiring.isLeftSubtractive_iff, Semiring.isLeftSubtractive_iff]
  refine ⟨fun h J ↦ (e.isSubtractive_comap_iff J).mp (h (J.comap (e : S →+* T))),
    fun h I ↦ ?_⟩
  have hJ : (I.comap (e.symm : T →+* S)).IsSubtractive := h _
  have hI : ((I.comap (e.symm : T →+* S)).comap (e : S →+* T)).IsSubtractive :=
    Ideal.instIsSubtractiveComap (e : S →+* T) _
  have heq : (I.comap (e.symm : T →+* S)).comap (e : S →+* T) = I := by
    ext x; simp only [Ideal.mem_comap, RingHom.coe_coe, e.symm_apply_apply]
  exact heq ▸ hI

end RingEquivTransfer

/-! ### 2. Commutative Zero-Dimensionality, Reduced Quotients, and $\pi$-Regularity -/

namespace PrimeSpectrum

variable (R : Type*) [CommRing R]

/-- Canonical Zariski homeomorphism `PrimeSpectrum (R ⧸ nilradical R) ≃ₜ PrimeSpectrum R`
induced by the quotient projection `R →+* R ⧸ nilradical R`. -/
@[expose] noncomputable def homeomorphQuotientNilradical :
    PrimeSpectrum (R ⧸ nilradical R) ≃ₜ PrimeSpectrum R :=
  (isClosedEmbedding_comap_of_surjective (R ⧸ nilradical R)
    (Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective).isEmbedding
    |>.toHomeomorphOfSurjective (comap_quotientMk_bijective_of_le_nilradical le_rfl).2

variable {R}

/-- Forward evaluation of `PrimeSpectrum.homeomorphQuotientNilradical R` is contraction along
`Ideal.Quotient.mk (nilradical R)`. -/
@[simp, grind =]
theorem homeomorphQuotientNilradical_apply (p : PrimeSpectrum (R ⧸ nilradical R)) :
    homeomorphQuotientNilradical R p = comap (Ideal.Quotient.mk (nilradical R)) p := rfl

/-- The underlying ideal of `(PrimeSpectrum.homeomorphQuotientNilradical R).symm q` is the image
of `q.asIdeal` under `Ideal.Quotient.mk (nilradical R)`. -/
@[simp, grind =]
theorem homeomorphQuotientNilradical_symm_asIdeal (q : PrimeSpectrum R) :
    ((homeomorphQuotientNilradical R).symm q).asIdeal =
      q.asIdeal.map (Ideal.Quotient.mk (nilradical R)) := by
  have hq : comap (Ideal.Quotient.mk (nilradical R))
      ((homeomorphQuotientNilradical R).symm q) = q :=
    (homeomorphQuotientNilradical R).apply_symm_apply q
  calc
    ((homeomorphQuotientNilradical R).symm q).asIdeal
        = (((homeomorphQuotientNilradical R).symm q).asIdeal.comap
            (Ideal.Quotient.mk (nilradical R))).map (Ideal.Quotient.mk (nilradical R)) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
    _ = q.asIdeal.map (Ideal.Quotient.mk (nilradical R)) := by
      rw [← comap_asIdeal, hq]

/-- `PrimeSpectrum.homeomorphQuotientNilradical R` preserves and reflects inclusion of prime
ideals. -/
theorem homeomorphQuotientNilradical_le_iff {p₁ p₂ : PrimeSpectrum (R ⧸ nilradical R)} :
    homeomorphQuotientNilradical R p₁ ≤ homeomorphQuotientNilradical R p₂ ↔ p₁ ≤ p₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [homeomorphQuotientNilradical_apply, homeomorphQuotientNilradical_apply] at h
    have hmap := Ideal.map_mono (f := Ideal.Quotient.mk (nilradical R)) h
    rw [comap_asIdeal, comap_asIdeal,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
    exact hmap
  · exact Ideal.comap_mono h

end PrimeSpectrum

namespace CommRing

/-- A commutative ring `R` has Krull dimension at most `0` if and only if its reduced quotient
`R ⧸ nilradical R` has Krull dimension at most `0`. -/
theorem krullDimLE_zero_iff_quotient_nilradical (R : Type*) [CommRing R] :
    Ring.KrullDimLE 0 R ↔ Ring.KrullDimLE 0 (R ⧸ nilradical R) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ Ring.KrullDimLE.mk₀ fun P hP ↦ ?_⟩
  · rw [Ring.krullDimLE_iff]
    exact (ringKrullDim_quotient_le (nilradical R)).trans Order.KrullDimLE.krullDim_le
  · let Q : PrimeSpectrum (R ⧸ nilradical R) :=
      (PrimeSpectrum.homeomorphQuotientNilradical R).symm ⟨P, hP⟩
    have hQmax : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal'
    have hcomap : Q.asIdeal.comap (Ideal.Quotient.mk (nilradical R)) = P :=
      congrArg PrimeSpectrum.asIdeal
        ((PrimeSpectrum.homeomorphQuotientNilradical R).apply_symm_apply ⟨P, hP⟩)
    rw [← hcomap]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

/-- A commutative ring `R` has Krull dimension at most `0` if and only if `R ⧸ nilradical R` is
von Neumann regular. -/
theorem krullDimLE_zero_iff_isVonNeumannRegular_quotient_nilradical (R : Type*) [CommRing R] :
    Ring.KrullDimLE 0 R ↔ Ring.IsVonNeumannRegular (R ⧸ nilradical R) := by
  have hred : IsReduced (R ⧸ nilradical R) :=
    (Ideal.isRadical_iff_quotient_reduced (nilradical R)).mp (Ideal.radical_isRadical ⊥)
  have hvnr := (Ring.isVonNeumannRegular_comm_tfae (R ⧸ nilradical R)).out 1 3
  rw [krullDimLE_zero_iff_quotient_nilradical]
  exact ⟨fun h ↦ hvnr.mpr ⟨hred, h⟩, fun h ↦ (hvnr.mp h).2⟩

private theorem isPiRegular_of_isVonNeumannRegular_quotient_nilradical (R : Type*) [CommRing R]
    (hvnr : Ring.IsVonNeumannRegular (R ⧸ nilradical R)) : Semiring.IsPiRegular R := by
  rw [Semiring.isPiRegular_iff_isStronglyPiRegular, isStronglyPiRegular_iff]
  intro a
  obtain ⟨xbar, hxbar⟩ := hvnr.exists_mul_self (Ideal.Quotient.mk (nilradical R) a)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  have hsub : a * x * a - a ∈ nilradical R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, hxbar, sub_self]
  obtain ⟨m, hm⟩ := mem_nilradical.mp hsub
  let n : ℕ := max m 1
  have hn1 : 1 ≤ n := le_max_right m 1
  have hnil : (a * (1 - x * a)) ^ n = 0 := by
    have heq : a * (1 - x * a) = -(a * x * a - a) := by ring
    have hmn : m ≤ n := le_max_left m 1
    have hsubn : (a * x * a - a) ^ n = 0 := by
      rw [show n = m + (n - m) by omega, pow_add, hm, zero_mul]
    rw [heq, neg_pow, hsubn, mul_zero]
  have hgeom : (∑ i ∈ Finset.range n, (1 - x * a) ^ i) * (x * a) = 1 - (1 - x * a) ^ n := by
    simpa only [sub_sub_cancel] using geom_sum_mul_neg (1 - x * a) n
  refine ⟨n, hn1, (∑ i ∈ Finset.range n, (1 - x * a) ^ i) * x, Commute.all a _, ?_⟩
  calc
    a ^ n = a ^ n * (1 - (1 - x * a) ^ n) := by
      rw [mul_sub, mul_one, ← mul_pow, hnil, sub_zero]
    _ = a ^ n * ((∑ i ∈ Finset.range n, (1 - x * a) ^ i) * (x * a)) := by rw [← hgeom]
    _ = ((∑ i ∈ Finset.range n, (1 - x * a) ^ i) * x) * a ^ (n + 1) := by
      rw [pow_succ]; ring

private theorem isVonNeumannRegular_quotient_nilradical_of_isPiRegular (R : Type*) [CommRing R]
    (hpi : Semiring.IsPiRegular R) : Ring.IsVonNeumannRegular (R ⧸ nilradical R) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro abar
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
  obtain ⟨b, n, hn, hb⟩ := hpi.exists_pow_mul_pow a
  let c : R := b * a ^ (n - 1)
  have hpow1 : a ^ n = a ^ (n + 1) * c := by
    calc
      a ^ n = a ^ n * b * a ^ n := hb.symm
      _ = b * a ^ (n + n) := by rw [pow_add]; ring
      _ = a ^ (n + 1) * (b * a ^ (n - 1)) := by
        rw [mul_left_comm, ← pow_add, show n + 1 + (n - 1) = n + n by omega]
  have hzero : a ^ n * (1 - a * c) = 0 := by
    calc
      a ^ n * (1 - a * c) = a ^ n - a ^ (n + 1) * c := by rw [mul_sub, mul_one, pow_succ]; ring
      _ = 0 := sub_eq_zero.mpr hpow1
  have hnil : (a - a * c * a) ^ n = 0 := by
    have heq : a - a * c * a = a * (1 - a * c) := by ring
    have h1n : (1 - a * c) ^ n = (1 - a * c) * (1 - a * c) ^ (n - 1) := by
      nth_rw 1 [show n = 1 + (n - 1) by omega]; rw [pow_add, pow_one]
    rw [heq, mul_pow, h1n, ← mul_assoc, hzero, zero_mul]
  have hmk : Ideal.Quotient.mk (nilradical R) (a - a * c * a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨n, hnil⟩)
  refine ⟨Ideal.Quotient.mk (nilradical R) c, ?_⟩
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  calc
    Ideal.Quotient.mk (nilradical R) (a * c * a - a)
        = -Ideal.Quotient.mk (nilradical R) (a - a * c * a) := by rw [← map_neg, neg_sub]
    _ = 0 := by rw [hmk, neg_zero]

/-- **Three-way characterization of commutative zero-dimensionality and $\pi$-regularity**:
for any commutative ring `R`, the following are equivalent:
1. `Ring.KrullDimLE 0 R`;
2. `Ring.IsVonNeumannRegular (R ⧸ nilradical R)`;
3. `Semiring.IsPiRegular R`. -/
theorem krullDimLE_zero_tfae (R : Type*) [CommRing R] :
    List.TFAE [Ring.KrullDimLE 0 R,
      Ring.IsVonNeumannRegular (R ⧸ nilradical R),
      Semiring.IsPiRegular R] := by
  tfae_have 1 ↔ 2 := krullDimLE_zero_iff_isVonNeumannRegular_quotient_nilradical R
  tfae_have 2 → 3 := isPiRegular_of_isVonNeumannRegular_quotient_nilradical R
  tfae_have 3 → 2 := isVonNeumannRegular_quotient_nilradical_of_isPiRegular R
  tfae_finish

/-- A commutative ring `R` has Krull dimension at most `0` if and only if it is $\pi$-regular. -/
theorem krullDimLE_zero_iff_isPiRegular (R : Type*) [CommRing R] :
    Ring.KrullDimLE 0 R ↔ Semiring.IsPiRegular R :=
  (krullDimLE_zero_tfae R).out 1 3

/-- A commutative ring `R` is $\pi$-regular if and only if `R ⧸ nilradical R` is von Neumann
regular. -/
theorem isPiRegular_iff_isVonNeumannRegular_quotient_nilradical (R : Type*) [CommRing R] :
    Semiring.IsPiRegular R ↔ Ring.IsVonNeumannRegular (R ⧸ nilradical R) :=
  (krullDimLE_zero_tfae R).out 3 2

end CommRing

/-! ### 3. Semiring Jacobson and Prime Radicals, and Noetherian--Artinian Equivalences -/

namespace Ideal

/-- The **semiring Jacobson radical** of a semiring `R`, defined as the intersection
`sInf {M : Ideal R | M.IsMaximal}` of all maximal left ideals of `R`. -/
@[expose] def semiringJacobson (R : Type*) [Semiring R] : Ideal R :=
  sInf {M : Ideal R | M.IsMaximal}

/-- Definitional unfolding of `Ideal.semiringJacobson`. -/
theorem semiringJacobson_def (R : Type*) [Semiring R] :
    semiringJacobson R = sInf {M : Ideal R | M.IsMaximal} := rfl

/-- Membership in `Ideal.semiringJacobson R`: `x` lies in `Ideal.semiringJacobson R` if and only
if `x` belongs to every maximal left ideal of `R`. -/
theorem mem_semiringJacobson_iff {R : Type*} [Semiring R] {x : R} :
    x ∈ semiringJacobson R ↔ ∀ M : Ideal R, M.IsMaximal → x ∈ M := by
  simp only [semiringJacobson_def, mem_sInf, Set.mem_ofPred_eq]

/-- Every maximal left ideal of `R` contains `Ideal.semiringJacobson R`. -/
theorem semiringJacobson_le_of_isMaximal {R : Type*} [Semiring R] (M : Ideal R)
    [M.IsMaximal] : semiringJacobson R ≤ M :=
  sInf_le ‹_›

/-- Over any commutative ring `R`, `Ideal.semiringJacobson R` equals `Ring.jacobson R`. -/
theorem semiringJacobson_eq_ringJacobson (R : Type*) [CommRing R] :
    semiringJacobson R = Ring.jacobson R :=
  (Ring.jacobson_eq_sInf_isMaximal R).symm

end Ideal

namespace Ring

/-- Over any commutative semiring `R`, `Ring.primeRadical R` (reused from
`PaperLib.RingTheory.Nilpotent.PrimeRadical`) equals the intersection
`sInf {P : Ideal R | P.IsPrime}` of all prime ideals of `R`. -/
theorem primeRadical_eq_sInf_isPrime (R : Type*) [CommSemiring R] :
    Ring.primeRadical R = sInf {P : Ideal R | P.IsPrime} := by
  rw [Ring.primeRadical_eq_nilradical, nilradical_eq_sInf]

/-- Over any commutative semiring `R`, `Ring.primeRadical R = ⊥` if and only if `R` is
reduced. -/
theorem primeRadical_eq_bot_iff (R : Type*) [CommSemiring R] :
    Ring.primeRadical R = ⊥ ↔ IsReduced R := by
  rw [Ring.primeRadical_eq_nilradical, nilradical_eq_bot_iff]

end Ring

namespace CommRing

/-- **Six-way characterization of Artinian rings among commutative Noetherian rings**:
for any `[CommRing R] [IsNoetherianRing R]`, the following are equivalent:
1. `IsArtinianRing R`;
2. `IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IsNilpotent (Ring.jacobson R)`;
3. `Finite (MaximalSpectrum R) ∧ IsNilpotent (Ring.jacobson R)`;
4. `Finite (MaximalSpectrum R) ∧ Ring.jacobson R ≤ nilradical R`;
5. `Ring.KrullDimLE 0 R`;
6. `Semiring.IsPiRegular R`. -/
theorem isArtinianRing_of_isNoetherianRing_tfae (R : Type*) [CommRing R] [IsNoetherianRing R] :
    List.TFAE [IsArtinianRing R,
      IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IsNilpotent (Ring.jacobson R),
      Finite (MaximalSpectrum R) ∧ IsNilpotent (Ring.jacobson R),
      Finite (MaximalSpectrum R) ∧ Ring.jacobson R ≤ nilradical R,
      Ring.KrullDimLE 0 R,
      Semiring.IsPiRegular R] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨inferInstance, IsArtinianRing.isNilpotent_jacobson R⟩
  tfae_have 2 → 3 := fun ⟨hss, hnil⟩ ↦
    ⟨MaximalSpectrum.finite_iff_isArtinianRing_quotient_jacobson.mpr inferInstance, hnil⟩
  tfae_have 3 → 4 := fun ⟨hfin, ⟨n, hn⟩⟩ ↦ by
    refine ⟨hfin, fun x hx ↦ mem_nilradical.mpr ⟨n, ?_⟩⟩
    have hpow : x ^ n ∈ Ring.jacobson R ^ n := Ideal.pow_mem_pow hx n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
    exact hpow
  tfae_have 4 → 5 := fun ⟨hfin, hle⟩ ↦ by
    have hmaxFin : Finite {I : Ideal R | I.IsMaximal} :=
      (MaximalSpectrum.setOf_isMaximal_finite_iff.mpr hfin).to_subtype
    have hinf : sInf {I : Ideal R | I.IsMaximal} ≤ nilradical R := by
      rwa [← Ring.jacobson_eq_sInf_isMaximal]
    have hdisc : DiscreteTopology (PrimeSpectrum R) :=
      PrimeSpectrum.discreteTopology_iff_finite_isMaximal_and_sInf_le_nilradical.mpr
        ⟨hmaxFin, hinf⟩
    exact (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp hdisc).2
  tfae_have 5 → 1 := isArtinianRing_iff_krullDimLE_zero.mpr
  tfae_have 5 ↔ 6 := krullDimLE_zero_iff_isPiRegular R
  tfae_finish

/-- A commutative Noetherian ring `R` is Artinian if and only if it is $\pi$-regular. -/
theorem isArtinianRing_iff_isPiRegular_of_isNoetherianRing (R : Type*) [CommRing R]
    [IsNoetherianRing R] : IsArtinianRing R ↔ Semiring.IsPiRegular R :=
  (isArtinianRing_of_isNoetherianRing_tfae R).out 1 6

end CommRing

/-! ### 4. Separating `[Nontrivial]` Witnesses -/

section Witnesses

namespace Semiring

/-- The finite ring `ZMod 4` is $\pi$-regular. -/
theorem isPiRegular_zmod_four : Semiring.IsPiRegular (ZMod 4) := inferInstance

/-- The ring `ZMod 4` is not von Neumann regular as a semiring, witnessed at `2 : ZMod 4`. -/
theorem not_isVonNeumannRegular_zmod_four : ¬ Semiring.IsVonNeumannRegular (ZMod 4) := by
  rw [Semiring.isVonNeumannRegular_iff]
  intro h
  obtain ⟨x, hx⟩ := h 2
  have hdec : ∀ y : ZMod 4, (2 : ZMod 4) * y * 2 ≠ 2 := by decide
  exact hdec x hx

/-- The ring of integers `ℤ` is not $\pi$-regular, separating it from `ZMod 4` and Artinian rings.
-/
theorem not_isPiRegular_int : ¬ Semiring.IsPiRegular ℤ := by
  rw [Semiring.isPiRegular_iff_isStronglyPiRegular]
  exact not_isStronglyPiRegular_int

/-- The two-element idempotent semiring `MinTropical (WithTop PUnit)` is nontrivial. -/
theorem nontrivial_minTropical_withTop_unit : Nontrivial (MinTropical (WithTop PUnit)) :=
  ⟨⟨0, 1, by decide⟩⟩

/-- `MinTropical (WithTop PUnit)` is a nontrivial idempotent semiring (both additively and
multiplicatively idempotent, hence also von Neumann regular and $\pi$-regular). -/
theorem isIdempotent_minTropical_withTop_unit :
    Semiring.IsIdempotent (MinTropical (WithTop PUnit)) := by
  rw [Semiring.isIdempotent_iff]
  refine ⟨fun a ↦ min_self a, fun a ↦ ?_⟩
  apply MinTropical.untrop_injective
  change MinTropical.untrop a + MinTropical.untrop a = MinTropical.untrop a
  cases MinTropical.untrop a with
  | top => rfl
  | coe _ => rfl

/-- `MinTropical (WithTop ℤ)` is additively idempotent (`a + a = a`) but not multiplicatively
idempotent (witnessed at `trop 1`). -/
theorem isAddIdempotent_and_not_isMulIdempotent_minTropical_withTop_int :
    Semiring.IsAddIdempotent (MinTropical (WithTop ℤ)) ∧
      ¬ Semiring.IsMulIdempotent (MinTropical (WithTop ℤ)) := by
  refine ⟨⟨fun a ↦ min_self a⟩, fun h ↦ ?_⟩
  have hm := h.mul_idem (MinTropical.trop ((1 : ℤ) : WithTop ℤ))
  have h1 : (MinTropical.trop ((1 : ℤ) : WithTop ℤ)) *
      (MinTropical.trop ((1 : ℤ) : WithTop ℤ)) = MinTropical.trop ((2 : ℤ) : WithTop ℤ) := by
    change MinTropical.trop ((1 : WithTop ℤ) + (1 : WithTop ℤ)) =
      MinTropical.trop ((2 : ℤ) : WithTop ℤ)
    norm_num
  rw [h1] at hm
  have heq : ((2 : ℤ) : WithTop ℤ) = (1 : ℤ) := congrArg MinTropical.untrop hm
  exact absurd (WithTop.coe_inj.mp heq) (by omega)

/-- `ZMod 2` is multiplicatively idempotent (`a * a = a`, hence von Neumann regular and
$\pi$-regular) but not additively idempotent (`1 + 1 = 0 ≠ 1`). -/
theorem isMulIdempotent_and_not_isAddIdempotent_zmod_two :
    Semiring.IsMulIdempotent (ZMod 2) ∧ ¬ Semiring.IsAddIdempotent (ZMod 2) :=
  ⟨⟨by decide⟩, fun h ↦ absurd (h.add_idem 1) (by decide)⟩

/-- The semiring of natural numbers `ℕ` is not left subtractive, witnessed by `Ideal.span {2, 3}`
from `PaperLib.Algebra.Semiring.BourneQuotient`. -/
theorem not_isLeftSubtractive_nat : ¬ Semiring.IsLeftSubtractive ℕ :=
  fun h ↦ Ideal.not_isSubtractive_span_two_three (h.isSubtractive (Ideal.span {(2 : ℕ), 3}))

/-- The ring of integers `ℤ` is not von Neumann regular as a semiring. -/
theorem not_isVonNeumannRegular_int : ¬ Semiring.IsVonNeumannRegular ℤ :=
  Int.not_isVonNeumannRegular

/-- The field `ℚ` is von Neumann regular as a semiring. -/
theorem isVonNeumannRegular_rat : Semiring.IsVonNeumannRegular ℚ :=
  inferInstance

end Semiring

end Witnesses
