module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Ideal.OneAddLocalisation

import Mathlib.Algebra.Polynomial.Monomial
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Patching of `1 + I` and Principal Localizations and Power Partitions of Unity

For an ideal `I` of a semiring `B`, `TauCeti.RingTheory.Ideal.OneAddLocalisation` defines the
multiplicative submonoid `Ideal.oneAdd I` (`1 + I = {1 + a | a ∈ I}`). Over a commutative ring `R`,
localizing at `Ideal.oneAdd I` places the extended ideal `I R_B` inside the Jacobson radical
`Ring.jacobson R_B` while preserving congruences modulo powers `I ^ l`. Paired with the principal
localization `Localization.Away s` away from an element `s : R`, every prime (in particular
maximal) ideal `p` of `R` satisfies the Bak–Quillen denominator dichotomy
`Submonoid.powers s ≤ p.primeCompl ∨ Ideal.oneAdd (Ideal.span {s}) ≤ p.primeCompl`, so `R_p`
receives a canonical `R`-algebra homomorphism from either `R_s` or `R_{1 + sR}`. Together with
comaximal power partitions of unity over the maximal spectrum of any commutative semiring, these
constructions provide a general local-global patching toolkit.

## Main declarations
- `Ring.isUnit_one_add_of_mem_jacobson`, `Ring.isUnit_of_sub_one_mem_jacobson`,
  `Ideal.zero_notMem_oneAdd_of_ne_top`: Jacobson radical shift units over arbitrary rings and
  properness of `Ideal.oneAdd I`.
- `IsLocalization.map_oneAdd_le_ringJacobson`,
  `IsLocalization.algebraMap_mem_ringJacobson_oneAdd`,
  `IsLocalization.algebraMap_mem_ringJacobson_oneAdd_span_singleton`,
  `IsLocalization.span_algebraMap_le_ringJacobson_oneAdd_span_singleton`: Jacobson radical
  containment in `1 + I` localizations.
- `Ideal.sub_mem_map_pow_of_sub_mem_pow`, `Ideal.map_span_singleton_pow`,
  `IsLocalization.algebraMap_sub_mem_map_pow`, `IsLocalization.map_span_singleton_pow`,
  `IsLocalization.algebraMap_sub_mem_span_singleton_pow`,
  `IsLocalization.isUnit_algebraMap_of_sub_one_mem_pow_oneAdd`: power-ideal congruence persistence
  and congruence units in `1 + I` localizations.
- `Ideal.powers_le_primeCompl_of_notMem`, `Ideal.oneAdd_le_primeCompl_of_le`,
  `Ideal.oneAdd_span_singleton_le_primeCompl_of_mem`,
  `Ideal.powers_le_primeCompl_or_oneAdd_le_primeCompl`,
  `Ideal.powers_le_primeCompl_or_oneAdd_le_primeCompl_of_isMaximal`: Bak–Quillen prime and maximal
  ideal denominator dichotomy.
- `IsLocalization.submonoidLeAlgHom`, `Localization.awayToAtPrimeRingHom`,
  `Localization.awayToAtPrimePolyRingHom`, `Localization.oneAddSpanToAtPrimeRingHom`,
  `Localization.oneAddSpanToAtPrimePolyRingHom`, `IsLocalization.atPrime_of_away_and_oneAddSpan`,
  `IsLocalization.atPrime_algHom_of_away_and_oneAddSpan`,
  `IsLocalization.atPrime_poly_of_away_and_oneAddSpan`,
  `Localization.atPrime_of_away_and_oneAddSpan`,
  `Localization.atPrime_algHom_of_away_and_oneAddSpan`,
  `Localization.atPrime_poly_of_away_and_oneAddSpan`: canonical submonoid-inclusion homomorphisms
  and abstract Bak–Quillen patching.
- `Ideal.span_eq_top_of_forall_isMaximal`,
  `Ideal.exists_fin_sum_mul_pow_eq_one_of_forall_isMaximal`,
  `Ideal.exists_fin_sum_mul_indexed_pow_eq_one_of_forall_isMaximal`: maximal-spectrum comaximal
  power partitions of unity.
- `Localization.nontrivial_oneAddSpan_two_int`,
  `Localization.algebraMap_two_mem_ringJacobson_oneAddSpan_int`, `Int.two_notMem_ringJacobson`:
  concrete nontriviality and Jacobson witnesses over `ℤ`.
-/

@[expose] public section

/-! ### Jacobson radical units and basic properties of `Ideal.oneAdd` -/

namespace Ring

variable {R : Type*} [Ring R]

/-- In any ring `R`, if `x` belongs to the Jacobson radical `Ring.jacobson R`, then `1 + x` is a
two-sided unit in `R`. -/
theorem isUnit_one_add_of_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) : IsUnit (1 + x) := by
  simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) 1

/-- In any ring `R`, if `u - 1` belongs to the Jacobson radical `Ring.jacobson R`, then `u` is a
two-sided unit in `R`. -/
theorem isUnit_of_sub_one_mem_jacobson {u : R} (hu : u - 1 ∈ Ring.jacobson R) : IsUnit u := by
  simpa [add_sub_cancel] using isUnit_one_add_of_mem_jacobson hu

end Ring

namespace Ideal

/-- Under any ring homomorphism `f : R →+* S` between semirings, the extended ideal of `(s ^ l)`
equals `(f s ^ l)`. -/
@[simp, grind =]
theorem map_span_singleton_pow {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (s : R)
    (l : ℕ) :
    Ideal.map f (Ideal.span ({s ^ l} : Set R)) = Ideal.span ({f s ^ l} : Set S) := by
  rw [Ideal.map_span, Set.image_singleton, map_pow]

/-- Over a ring `R`, an element `x : R` belongs to `Ideal.oneAdd I` if and only if `x - 1 ∈ I`. -/
theorem mem_oneAdd_iff_sub_one_mem {R : Type*} [Ring R] {I : Ideal R} {x : R} :
    x ∈ Ideal.oneAdd I ↔ x - 1 ∈ I := by
  rw [Ideal.mem_oneAdd]
  refine ⟨?_, fun hx ↦ ⟨x - 1, hx, (add_sub_cancel 1 x).symm⟩⟩
  rintro ⟨a, ha, rfl⟩
  simpa [add_sub_cancel_left] using ha

/-- In a ring `R`, `0` belongs to `Ideal.oneAdd I` if and only if `I = ⊤`. -/
@[grind =]
theorem zero_mem_oneAdd_iff {R : Type*} [Ring R] {I : Ideal R} :
    (0 : R) ∈ Ideal.oneAdd I ↔ I = ⊤ := by
  rw [mem_oneAdd_iff_sub_one_mem, zero_sub, neg_mem_iff, Ideal.eq_top_iff_one]

/-- In a ring `R`, if `I` is a proper ideal (`I ≠ ⊤`), then `0 ∉ Ideal.oneAdd I`. -/
theorem zero_notMem_oneAdd_of_ne_top {R : Type*} [Ring R] {I : Ideal R} (hI : I ≠ ⊤) :
    (0 : R) ∉ Ideal.oneAdd I := by
  rwa [zero_mem_oneAdd_iff]

/-- Under any ring homomorphism `f : R →+* S` between commutative rings, congruence modulo `I ^ l`
(`x - y ∈ I ^ l`) maps to congruence modulo `(Ideal.map f I) ^ l`. -/
theorem sub_mem_map_pow_of_sub_mem_pow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {I : Ideal R} {l : ℕ} {x y : R} (hxy : x - y ∈ I ^ l) :
    f x - f y ∈ (Ideal.map f I) ^ l := by
  rw [← Ideal.map_pow, ← map_sub]
  exact Ideal.mem_map_of_mem f hxy

end Ideal

/-! ### Jacobson radical containment and power congruences in `1 + I` localizations -/

namespace IsLocalization

/-- In any commutative `R`-algebra `R_S` (in particular any localization of `R`), the extension of
`(s ^ l)` along `algebraMap R R_S` equals `(algebraMap R R_S s ^ l)`. -/
theorem map_span_singleton_pow {R : Type*} [CommSemiring R] (R_S : Type*) [CommSemiring R_S]
    [Algebra R R_S] (s : R) (l : ℕ) :
    Ideal.map (algebraMap R R_S) (Ideal.span ({s ^ l} : Set R)) =
      Ideal.span ({algebraMap R R_S s ^ l} : Set R_S) :=
  Ideal.map_span_singleton_pow (algebraMap R R_S) s l

section CommRing

variable {R : Type*} [CommRing R]

/-- Let `R` be a commutative ring, `I` an ideal of `R`, and `R_B` a localization of `R` at
`Ideal.oneAdd I`. Then the extended ideal `Ideal.map (algebraMap R R_B) I` is contained in the
Jacobson radical `Ring.jacobson R_B`. -/
theorem map_oneAdd_le_ringJacobson (I : Ideal R) (R_B : Type*) [CommRing R_B] [Algebra R R_B]
    [IsLocalization (Ideal.oneAdd I) R_B] :
    Ideal.map (algebraMap R R_B) I ≤ Ring.jacobson R_B := by
  intro y hy
  rw [Ring.mem_jacobson_iff]
  intro z
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Ideal.oneAdd I) (y * z)
  have ha_mem : a ∈ I := by
    have hmem : algebraMap R R_B a ∈ Ideal.map (algebraMap R R_B) I := by
      rw [← has]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right z _ hy)
    obtain ⟨⟨⟨x, hx⟩, u⟩, hxu⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Ideal.oneAdd I) R_B).mp hmem
    rw [← map_mul] at hxu
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Ideal.oneAdd I) R_B).mp hxu
    have hcu : (c : R) * (u : R) ∈ Ideal.oneAdd I := (Ideal.oneAdd I).mul_mem c.prop u.prop
    rcases (Ideal.mem_oneAdd I).mp hcu with ⟨w, hw, hw_eq⟩
    have h1 : (1 + w) * a = (c : R) * x := by
      calc (1 + w) * a = (c : R) * (u : R) * a := by rw [hw_eq]
        _ = (c : R) * (a * (u : R)) := by ring
        _ = (c : R) * x := hc
    have h2 : a = (c : R) * x - w * a := by
      calc a = (1 + w) * a - w * a := by ring
        _ = (c : R) * x - w * a := by rw [h1]
    rw [h2]
    exact I.sub_mem (I.mul_mem_left (c : R) hx) (I.mul_mem_right a hw)
  rcases (Ideal.mem_oneAdd I).mp s.prop with ⟨t, ht, hst⟩
  have hsa : (s : R) + a ∈ Ideal.oneAdd I := by
    refine (Ideal.mem_oneAdd I).mpr ⟨t + a, I.add_mem ht ha_mem, ?_⟩
    calc (s : R) + a = (1 + t) + a := by rw [hst]
      _ = 1 + (t + a) := by ring
  have hunit_sa : IsUnit (algebraMap R R_B ((s : R) + a)) :=
    IsLocalization.map_units R_B ⟨(s : R) + a, hsa⟩
  have heq : (y * z + 1) * algebraMap R R_B s = algebraMap R R_B ((s : R) + a) := by
    rw [map_add, add_mul, one_mul, add_comm (y * z * _), has]
  exact isUnit_of_mul_isUnit_left (heq.symm ▸ hunit_sa)

/-- In any localization `R_B` of a commutative ring `R` at `Ideal.oneAdd I`, the image of every
element `x ∈ I` under `algebraMap R R_B` belongs to `Ring.jacobson R_B`. -/
theorem algebraMap_mem_ringJacobson_oneAdd (I : Ideal R) (R_B : Type*) [CommRing R_B]
    [Algebra R R_B] [IsLocalization (Ideal.oneAdd I) R_B] {x : R} (hx : x ∈ I) :
    algebraMap R R_B x ∈ Ring.jacobson R_B :=
  map_oneAdd_le_ringJacobson I R_B (Ideal.mem_map_of_mem _ hx)

/-- In any localization `R_B` of a commutative ring `R` at `Ideal.oneAdd (Ideal.span {s})`, the
image of `s` under `algebraMap R R_B` belongs to `Ring.jacobson R_B`. -/
theorem algebraMap_mem_ringJacobson_oneAdd_span_singleton (s : R) (R_B : Type*) [CommRing R_B]
    [Algebra R R_B] [IsLocalization (Ideal.oneAdd (Ideal.span ({s} : Set R))) R_B] :
    algebraMap R R_B s ∈ Ring.jacobson R_B :=
  algebraMap_mem_ringJacobson_oneAdd (Ideal.span ({s} : Set R)) R_B
    (Ideal.subset_span (Set.mem_singleton s))

/-- In any localization `R_B` of a commutative ring `R` at `Ideal.oneAdd (Ideal.span {s})`, the
principal ideal generated by `algebraMap R R_B s` is contained in `Ring.jacobson R_B`. -/
theorem span_algebraMap_le_ringJacobson_oneAdd_span_singleton (s : R) (R_B : Type*) [CommRing R_B]
    [Algebra R R_B] [IsLocalization (Ideal.oneAdd (Ideal.span ({s} : Set R))) R_B] :
    Ideal.span ({algebraMap R R_B s} : Set R_B) ≤ Ring.jacobson R_B :=
  (Ideal.span_singleton_le_iff_mem _).mpr
    (algebraMap_mem_ringJacobson_oneAdd_span_singleton s R_B)

/-- Power-ideal congruence persistence in any commutative `R`-algebra `R_S` (in particular any
localization of `R`): if `x - y ∈ I ^ l` in `R`, then
`algebraMap R R_S x - algebraMap R R_S y ∈ (Ideal.map (algebraMap R R_S) I) ^ l`. -/
theorem algebraMap_sub_mem_map_pow (R_S : Type*) [CommRing R_S] [Algebra R R_S] {I : Ideal R}
    {l : ℕ} {x y : R} (hxy : x - y ∈ I ^ l) :
    algebraMap R R_S x - algebraMap R R_S y ∈ (Ideal.map (algebraMap R R_S) I) ^ l :=
  Ideal.sub_mem_map_pow_of_sub_mem_pow (algebraMap R R_S) hxy

/-- In any commutative `R`-algebra `R_S` (in particular any localization of `R`), if
`x - y ∈ Ideal.span {s ^ l}`, then
`algebraMap R R_S x - algebraMap R R_S y ∈ Ideal.span {algebraMap R R_S s ^ l}`. -/
theorem algebraMap_sub_mem_span_singleton_pow (R_S : Type*) [CommRing R_S] [Algebra R R_S]
    {s : R} {l : ℕ} {x y : R} (hxy : x - y ∈ Ideal.span ({s ^ l} : Set R)) :
    algebraMap R R_S x - algebraMap R R_S y ∈
      Ideal.span ({algebraMap R R_S s ^ l} : Set R_S) := by
  rw [← map_span_singleton_pow R_S s l, ← map_sub]
  exact Ideal.mem_map_of_mem (algebraMap R R_S) hxy

/-- In a localization `R_B` of `R` at `Ideal.oneAdd I`, any `d : R` satisfying `d - 1 ∈ I ^ l` for
a nonzero exponent `l ≠ 0` maps to a unit in `R_B`. -/
theorem isUnit_algebraMap_of_sub_one_mem_pow_oneAdd (I : Ideal R) (R_B : Type*) [CommRing R_B]
    [Algebra R R_B] [IsLocalization (Ideal.oneAdd I) R_B] {l : ℕ} (hl : l ≠ 0) {d : R}
    (hd : d - 1 ∈ I ^ l) :
    IsUnit (algebraMap R R_B d) := by
  have hdI : d - 1 ∈ I := Ideal.pow_le_self hl hd
  have hsub : algebraMap R R_B d - 1 ∈ Ring.jacobson R_B := by
    rw [← map_one (algebraMap R R_B), ← map_sub]
    exact algebraMap_mem_ringJacobson_oneAdd I R_B hdI
  exact Ring.isUnit_of_sub_one_mem_jacobson hsub

end CommRing

end IsLocalization

/-! ### Bak–Quillen prime and maximal ideal denominator dichotomy -/

namespace Ideal

/-- If `p` is a prime ideal of a commutative semiring `R` and `s ∉ p`, then `Submonoid.powers s`
is contained in `p.primeCompl`. -/
theorem powers_le_primeCompl_of_notMem {R : Type*} [CommSemiring R] {s : R} {p : Ideal R}
    [p.IsPrime] (hs : s ∉ p) :
    Submonoid.powers s ≤ p.primeCompl :=
  Submonoid.powers_le.mpr hs

section CommRing

variable {R : Type*} [CommRing R]

/-- If `p` is a prime ideal of a commutative ring `R` and `I ≤ p`, then `Ideal.oneAdd I` is
contained in `p.primeCompl`. -/
theorem oneAdd_le_primeCompl_of_le {I p : Ideal R} [hp : p.IsPrime] (hIp : I ≤ p) :
    Ideal.oneAdd I ≤ p.primeCompl := by
  intro u hu hup
  rcases (Ideal.mem_oneAdd I).mp hu with ⟨x, hx, rfl⟩
  have h1 : (1 : R) ∈ p := by
    simpa [add_sub_cancel_right] using p.sub_mem hup (hIp hx)
  exact hp.ne_top ((Ideal.eq_top_iff_one p).mpr h1)

/-- If `p` is a prime ideal of a commutative ring `R` and `s ∈ p`, then
`Ideal.oneAdd (Ideal.span {s})` is contained in `p.primeCompl`. -/
theorem oneAdd_span_singleton_le_primeCompl_of_mem {s : R} {p : Ideal R} [p.IsPrime]
    (hs : s ∈ p) :
    Ideal.oneAdd (Ideal.span ({s} : Set R)) ≤ p.primeCompl :=
  oneAdd_le_primeCompl_of_le ((Ideal.span_singleton_le_iff_mem p).mpr hs)

/-- Bak–Quillen prime-ideal denominator dichotomy: for any element `s` and prime ideal `p` of a
commutative ring `R`, either `Submonoid.powers s` or `Ideal.oneAdd (Ideal.span {s})` is contained
in `p.primeCompl`. -/
theorem powers_le_primeCompl_or_oneAdd_le_primeCompl (s : R) (p : Ideal R) [p.IsPrime] :
    Submonoid.powers s ≤ p.primeCompl ∨
      Ideal.oneAdd (Ideal.span ({s} : Set R)) ≤ p.primeCompl := by
  by_cases hs : s ∈ p
  · exact Or.inr (oneAdd_span_singleton_le_primeCompl_of_mem hs)
  · exact Or.inl (powers_le_primeCompl_of_notMem hs)

/-- Bak–Quillen maximal-ideal denominator dichotomy: for any element `s` and maximal ideal `m` of
a commutative ring `R`, either `Submonoid.powers s` or `Ideal.oneAdd (Ideal.span {s})` is contained
in `m.primeCompl`. -/
theorem powers_le_primeCompl_or_oneAdd_le_primeCompl_of_isMaximal (s : R) (m : Ideal R)
    [m.IsMaximal] :
    Submonoid.powers s ≤ m.primeCompl ∨
      Ideal.oneAdd (Ideal.span ({s} : Set R)) ≤ m.primeCompl :=
  powers_le_primeCompl_or_oneAdd_le_primeCompl s m

end CommRing

end Ideal

/-! ### Submonoid-inclusion localization homomorphisms and Bak–Quillen patching -/

namespace IsLocalization

section SubmonoidLe

variable {R : Type*} [CommSemiring R]

/-- Canonical `R`-algebra homomorphism `A →ₐ[R] B` between localizations of a commutative semiring
`R` induced by an inclusion of multiplicative submonoids `S₁ ≤ S₂`. -/
noncomputable def submonoidLeAlgHom {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂) (A B : Type*)
    [CommSemiring A] [Algebra R A] [IsLocalization S₁ A]
    [CommSemiring B] [Algebra R B] [IsLocalization S₂ B] :
    A →ₐ[R] B where
  toRingHom := IsLocalization.lift fun y : S₁ ↦ IsLocalization.map_units B ⟨(y : R), hS y.property⟩
  commutes' r := IsLocalization.lift_eq _ r

/-- Explicit `IsLocalization.lift` presentation of `IsLocalization.submonoidLeAlgHom`. -/
theorem submonoidLeAlgHom_def {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂) (A B : Type*)
    [CommSemiring A] [Algebra R A] [IsLocalization S₁ A]
    [CommSemiring B] [Algebra R B] [IsLocalization S₂ B] :
    (submonoidLeAlgHom hS A B).toRingHom =
      IsLocalization.lift fun y : S₁ ↦ IsLocalization.map_units B ⟨(y : R), hS y.property⟩ :=
  rfl

/-- Applying `IsLocalization.submonoidLeAlgHom` to `algebraMap R A r` recovers `algebraMap R B r`.
-/
@[grind =]
theorem submonoidLeAlgHom_algebraMap {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂) (A B : Type*)
    [CommSemiring A] [Algebra R A] [IsLocalization S₁ A]
    [CommSemiring B] [Algebra R B] [IsLocalization S₂ B] (r : R) :
    submonoidLeAlgHom hS A B (algebraMap R A r) = algebraMap R B r :=
  (submonoidLeAlgHom hS A B).commutes r

/-- Composing the underlying ring homomorphism of `IsLocalization.submonoidLeAlgHom` with
`algebraMap R A` equals `algebraMap R B`. -/
@[grind =]
theorem submonoidLeAlgHom_toRingHom_comp_algebraMap {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂)
    (A B : Type*) [CommSemiring A] [Algebra R A] [IsLocalization S₁ A]
    [CommSemiring B] [Algebra R B] [IsLocalization S₂ B] :
    (submonoidLeAlgHom hS A B).toRingHom.comp (algebraMap R A) = algebraMap R B :=
  RingHom.ext (submonoidLeAlgHom_algebraMap hS A B)

/-- `IsLocalization.submonoidLeAlgHom` maps `IsLocalization.mk' A r s` to
`IsLocalization.mk' B r ⟨s, hS s.2⟩`. -/
@[simp, grind =]
theorem submonoidLeAlgHom_mk' {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂) (A B : Type*)
    [CommSemiring A] [Algebra R A] [IsLocalization S₁ A]
    [CommSemiring B] [Algebra R B] [IsLocalization S₂ B] (r : R) (s : S₁) :
    submonoidLeAlgHom hS A B (IsLocalization.mk' A r s) =
      IsLocalization.mk' B r ⟨(s : R), hS s.property⟩ := by
  refine (IsLocalization.map_units B ⟨(s : R), hS s.property⟩).mul_right_inj.mp ?_
  calc algebraMap R B (s : R) * submonoidLeAlgHom hS A B (IsLocalization.mk' A r s)
      = submonoidLeAlgHom hS A B (algebraMap R A (s : R) * IsLocalization.mk' A r s) := by
          rw [map_mul, submonoidLeAlgHom_algebraMap]
    _ = algebraMap R B r := by
          rw [IsLocalization.mk'_spec', submonoidLeAlgHom_algebraMap]
    _ = algebraMap R B (s : R) * IsLocalization.mk' B r ⟨(s : R), hS s.property⟩ :=
          (IsLocalization.mk'_spec' B r ⟨(s : R), hS s.property⟩).symm

/-- Uniqueness of `IsLocalization.submonoidLeAlgHom`: it is the unique `R`-algebra homomorphism
`A →ₐ[R] B`. -/
theorem submonoidLeAlgHom_unique {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂) (A B : Type*)
    [CommSemiring A] [Algebra R A] [IsLocalization S₁ A]
    [CommSemiring B] [Algebra R B] [IsLocalization S₂ B] (φ : A →ₐ[R] B) :
    φ = submonoidLeAlgHom hS A B :=
  IsLocalization.algHom_ext S₁ <| AlgHom.ext fun r ↦
    (φ.commutes r).trans (submonoidLeAlgHom_algebraMap hS A B r).symm

/-- For the reflexive inclusion `S ≤ S`, `IsLocalization.submonoidLeAlgHom` is the identity
`R`-algebra homomorphism `AlgHom.id R A`. -/
@[simp, grind =]
theorem submonoidLeAlgHom_refl (S : Submonoid R) (A : Type*) [CommSemiring A] [Algebra R A]
    [IsLocalization S A] :
    submonoidLeAlgHom (le_refl S) A A = AlgHom.id R A :=
  (submonoidLeAlgHom_unique (le_refl S) A A (AlgHom.id R A)).symm

/-- Functoriality of `IsLocalization.submonoidLeAlgHom` with respect to composition of inclusions
`S₁ ≤ S₂ ≤ S₃`. -/
@[simp, grind =]
theorem submonoidLeAlgHom_comp {S₁ S₂ S₃ : Submonoid R} (h₁₂ : S₁ ≤ S₂) (h₂₃ : S₂ ≤ S₃)
    (A B C : Type*) [CommSemiring A] [Algebra R A] [IsLocalization S₁ A]
    [CommSemiring B] [Algebra R B] [IsLocalization S₂ B]
    [CommSemiring C] [Algebra R C] [IsLocalization S₃ C] :
    (submonoidLeAlgHom h₂₃ B C).comp (submonoidLeAlgHom h₁₂ A B) =
      submonoidLeAlgHom (h₁₂.trans h₂₃) A C :=
  submonoidLeAlgHom_unique (h₁₂.trans h₂₃) A C _

end SubmonoidLe

/- Explicit universe variable `v` is used in `atPrime_of_away_and_oneAddSpan` so that `Q` is
quantified over a single carrier universe inhabited simultaneously by `R_s`, `R_B`, and `R_m`. -/
/-- Abstract Bak–Quillen patching across arbitrary localization models: if a property `Q` of ring
homomorphisms out of a commutative ring `R₀` is functorial under postcomposition and holds for both
a localization `R_s` away from `s` and a localization `R_B` at `Ideal.oneAdd (Ideal.span {s})`,
then `Q` holds for any localization `R_m` at any prime (in particular maximal) ideal `m` of `R₀`.
-/
theorem atPrime_of_away_and_oneAddSpan.{u, v} {R₀ : Type u} [CommRing R₀] {s : R₀}
    {R_s R_B : Type v} [CommRing R_s] [Algebra R₀ R_s] [IsLocalization.Away s R_s]
    [CommRing R_B] [Algebra R₀ R_B]
    [IsLocalization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))) R_B]
    {Q : ∀ (T : Type v) [CommRing T], (R₀ →+* T) → Prop}
    (hmap : ∀ {T₁ T₂ : Type v} [CommRing T₁] [CommRing T₂] (φ : R₀ →+* T₁) (ψ : T₁ →+* T₂),
      Q T₁ φ → Q T₂ (ψ.comp φ))
    (hs : Q R_s (algebraMap R₀ R_s))
    (hB : Q R_B (algebraMap R₀ R_B))
    (m : Ideal R₀) [m.IsPrime] (R_m : Type v) [CommRing R_m] [Algebra R₀ R_m]
    [IsLocalization.AtPrime R_m m] :
    Q R_m (algebraMap R₀ R_m) := by
  by_cases hsm : s ∈ m
  · have hleB : Ideal.oneAdd (Ideal.span ({s} : Set R₀)) ≤ m.primeCompl :=
      Ideal.oneAdd_span_singleton_le_primeCompl_of_mem hsm
    let ψ : R_B →+* R_m := (submonoidLeAlgHom hleB R_B R_m).toRingHom
    have hcomp : ψ.comp (algebraMap R₀ R_B) = algebraMap R₀ R_m :=
      submonoidLeAlgHom_toRingHom_comp_algebraMap hleB R_B R_m
    exact hcomp ▸ hmap (algebraMap R₀ R_B) ψ hB
  · have hles : Submonoid.powers s ≤ m.primeCompl := Ideal.powers_le_primeCompl_of_notMem hsm
    let ψ : R_s →+* R_m := (submonoidLeAlgHom hles R_s R_m).toRingHom
    have hcomp : ψ.comp (algebraMap R₀ R_s) = algebraMap R₀ R_m :=
      submonoidLeAlgHom_toRingHom_comp_algebraMap hles R_s R_m
    exact hcomp ▸ hmap (algebraMap R₀ R_s) ψ hs

/-- `R₀`-algebra predicate form of Bak–Quillen patching across arbitrary localization models: if a
predicate `P` on commutative `R₀`-algebras transfers along `R₀`-algebra homomorphisms (`AlgHom`) and
holds for both a localization `R_s` away from `s` and a localization `R_B` at
`Ideal.oneAdd (Ideal.span {s})`, then `P` holds for any localization `R_m` at any prime (in
particular maximal) ideal `m` of `R₀`. -/
theorem atPrime_algHom_of_away_and_oneAddSpan.{u, v} {R₀ : Type u} [CommRing R₀] {s : R₀}
    {R_s R_B : Type v} [CommRing R_s] [Algebra R₀ R_s] [IsLocalization.Away s R_s]
    [CommRing R_B] [Algebra R₀ R_B]
    [IsLocalization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))) R_B]
    {P : ∀ (T : Type v) [CommRing T] [Algebra R₀ T], Prop}
    (hmap : ∀ {T₁ T₂ : Type v} [CommRing T₁] [Algebra R₀ T₁] [CommRing T₂] [Algebra R₀ T₂],
      (T₁ →ₐ[R₀] T₂) → P T₁ → P T₂)
    (hs : P R_s)
    (hB : P R_B)
    (m : Ideal R₀) [m.IsPrime] (R_m : Type v) [CommRing R_m] [Algebra R₀ R_m]
    [IsLocalization.AtPrime R_m m] :
    P R_m := by
  by_cases hsm : s ∈ m
  · exact hmap (submonoidLeAlgHom
      (Ideal.oneAdd_span_singleton_le_primeCompl_of_mem hsm) R_B R_m) hB
  · exact hmap (submonoidLeAlgHom
      (Ideal.powers_le_primeCompl_of_notMem hsm) R_s R_m) hs

/-- Polynomial `R₀[X]`-algebra form of Bak–Quillen patching across arbitrary localization models: if
a property `Q` of ring homomorphisms out of `Polynomial R₀` into `Polynomial T` transfers along
`Polynomial.mapRingHom` and holds for both a localization `R_s` away from `s` and a localization
`R_B` at `Ideal.oneAdd (Ideal.span {s})`, then `Q` holds for any localization `R_m` at any prime (in
particular maximal) ideal `m` of `R₀`. -/
theorem atPrime_poly_of_away_and_oneAddSpan.{u, v} {R₀ : Type u} [CommRing R₀] {s : R₀}
    {R_s R_B : Type v} [CommRing R_s] [Algebra R₀ R_s] [IsLocalization.Away s R_s]
    [CommRing R_B] [Algebra R₀ R_B]
    [IsLocalization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))) R_B]
    {Q : ∀ (T : Type v) [CommRing T], (Polynomial R₀ →+* Polynomial T) → Prop}
    (hmap : ∀ {T₁ T₂ : Type v} [CommRing T₁] [CommRing T₂]
      (φ : Polynomial R₀ →+* Polynomial T₁) (ψ : T₁ →+* T₂),
      Q T₁ φ → Q T₂ ((Polynomial.mapRingHom ψ).comp φ))
    (hs : Q R_s (Polynomial.mapRingHom (algebraMap R₀ R_s)))
    (hB : Q R_B (Polynomial.mapRingHom (algebraMap R₀ R_B)))
    (m : Ideal R₀) [m.IsPrime] (R_m : Type v) [CommRing R_m] [Algebra R₀ R_m]
    [IsLocalization.AtPrime R_m m] :
    Q R_m (Polynomial.mapRingHom (algebraMap R₀ R_m)) := by
  by_cases hsm : s ∈ m
  · have hleB : Ideal.oneAdd (Ideal.span ({s} : Set R₀)) ≤ m.primeCompl :=
      Ideal.oneAdd_span_singleton_le_primeCompl_of_mem hsm
    let ψ : R_B →+* R_m := (submonoidLeAlgHom hleB R_B R_m).toRingHom
    have hcomp : (Polynomial.mapRingHom ψ).comp (Polynomial.mapRingHom (algebraMap R₀ R_B)) =
        Polynomial.mapRingHom (algebraMap R₀ R_m) := by
      ext <;> simp [ψ]
    exact hcomp ▸ hmap (Polynomial.mapRingHom (algebraMap R₀ R_B)) ψ hB
  · have hles : Submonoid.powers s ≤ m.primeCompl := Ideal.powers_le_primeCompl_of_notMem hsm
    let ψ : R_s →+* R_m := (submonoidLeAlgHom hles R_s R_m).toRingHom
    have hcomp : (Polynomial.mapRingHom ψ).comp (Polynomial.mapRingHom (algebraMap R₀ R_s)) =
        Polynomial.mapRingHom (algebraMap R₀ R_m) := by
      ext <;> simp [ψ]
    exact hcomp ▸ hmap (Polynomial.mapRingHom (algebraMap R₀ R_s)) ψ hs

end IsLocalization

namespace Localization

section CommRing

variable {R : Type*} [CommRing R]

/-- Canonical ring homomorphism `Localization.Away s →+* Localization.AtPrime m` when `s ∉ m` for
a prime (in particular maximal) ideal `m` of `R`. -/
noncomputable def awayToAtPrimeRingHom {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∉ m) :
    Localization.Away s →+* Localization.AtPrime m :=
  (IsLocalization.submonoidLeAlgHom (Ideal.powers_le_primeCompl_of_notMem hs)
    (Localization.Away s) (Localization.AtPrime m)).toRingHom

/-- Explicit presentation of `Localization.awayToAtPrimeRingHom` via
`IsLocalization.submonoidLeAlgHom`. -/
theorem awayToAtPrimeRingHom_def {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∉ m) :
    awayToAtPrimeRingHom hs =
      (IsLocalization.submonoidLeAlgHom (Ideal.powers_le_primeCompl_of_notMem hs)
        (Localization.Away s) (Localization.AtPrime m)).toRingHom :=
  rfl

/-- Applying `Localization.awayToAtPrimeRingHom` to `algebraMap R (Localization.Away s) r` recovers
`algebraMap R (Localization.AtPrime m) r`. -/
@[simp, grind =]
theorem awayToAtPrimeRingHom_algebraMap {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∉ m) (r : R) :
    awayToAtPrimeRingHom hs (algebraMap R (Localization.Away s) r) =
      algebraMap R (Localization.AtPrime m) r :=
  IsLocalization.submonoidLeAlgHom_algebraMap _ _ _ r

/-- Composing `Localization.awayToAtPrimeRingHom` with `algebraMap R (Localization.Away s)` equals
`algebraMap R (Localization.AtPrime m)`. -/
@[simp, grind =]
theorem awayToAtPrimeRingHom_comp_algebraMap {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∉ m) :
    (awayToAtPrimeRingHom hs).comp (algebraMap R (Localization.Away s)) =
      algebraMap R (Localization.AtPrime m) :=
  RingHom.ext (awayToAtPrimeRingHom_algebraMap hs)

/-- Canonical polynomial ring homomorphism
`Polynomial (Localization.Away s) →+* Polynomial (Localization.AtPrime m)` when `s ∉ m`. -/
noncomputable def awayToAtPrimePolyRingHom {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∉ m) :
    Polynomial (Localization.Away s) →+* Polynomial (Localization.AtPrime m) :=
  Polynomial.mapRingHom (awayToAtPrimeRingHom hs)

/-- Explicit `Polynomial.mapRingHom` presentation of `Localization.awayToAtPrimePolyRingHom`. -/
theorem awayToAtPrimePolyRingHom_def {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∉ m) :
    awayToAtPrimePolyRingHom hs = Polynomial.mapRingHom (awayToAtPrimeRingHom hs) :=
  rfl

/-- `Localization.awayToAtPrimePolyRingHom` fixes the indeterminate `Polynomial.X`. -/
@[simp, grind =]
theorem awayToAtPrimePolyRingHom_X {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∉ m) :
    awayToAtPrimePolyRingHom hs Polynomial.X = Polynomial.X :=
  Polynomial.map_X (awayToAtPrimeRingHom hs)

/-- `Localization.awayToAtPrimePolyRingHom` acts on constant polynomials `Polynomial.C a` by
`Localization.awayToAtPrimeRingHom`. -/
@[simp, grind =]
theorem awayToAtPrimePolyRingHom_C {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∉ m)
    (a : Localization.Away s) :
    awayToAtPrimePolyRingHom hs (Polynomial.C a) = Polynomial.C (awayToAtPrimeRingHom hs a) :=
  Polynomial.map_C (awayToAtPrimeRingHom hs)

/-- Composing `Localization.awayToAtPrimePolyRingHom` with
`Polynomial.mapRingHom (algebraMap R (Localization.Away s))` equals
`Polynomial.mapRingHom (algebraMap R (Localization.AtPrime m))`. -/
@[simp, grind =]
theorem awayToAtPrimePolyRingHom_comp_mapRingHom_algebraMap {s : R} {m : Ideal R} [m.IsPrime]
    (hs : s ∉ m) :
    (awayToAtPrimePolyRingHom hs).comp
        (Polynomial.mapRingHom (algebraMap R (Localization.Away s))) =
      Polynomial.mapRingHom (algebraMap R (Localization.AtPrime m)) := by
  ext <;> simp

/-- Canonical ring homomorphism
`Localization (Ideal.oneAdd (Ideal.span {s})) →+* Localization.AtPrime m` when `s ∈ m` for a prime
(in particular maximal) ideal `m` of `R`. -/
noncomputable def oneAddSpanToAtPrimeRingHom {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∈ m) :
    Localization (Ideal.oneAdd (Ideal.span ({s} : Set R))) →+* Localization.AtPrime m :=
  (IsLocalization.submonoidLeAlgHom
    (Ideal.oneAdd_span_singleton_le_primeCompl_of_mem hs)
    (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R))))
    (Localization.AtPrime m)).toRingHom

/-- Explicit presentation of `Localization.oneAddSpanToAtPrimeRingHom` via
`IsLocalization.submonoidLeAlgHom`. -/
theorem oneAddSpanToAtPrimeRingHom_def {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∈ m) :
    oneAddSpanToAtPrimeRingHom hs =
      (IsLocalization.submonoidLeAlgHom
        (Ideal.oneAdd_span_singleton_le_primeCompl_of_mem hs)
        (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R))))
        (Localization.AtPrime m)).toRingHom :=
  rfl

/-- Applying `Localization.oneAddSpanToAtPrimeRingHom` to `algebraMap R _ r` recovers
`algebraMap R (Localization.AtPrime m) r`. -/
@[simp, grind =]
theorem oneAddSpanToAtPrimeRingHom_algebraMap {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∈ m)
    (r : R) :
    oneAddSpanToAtPrimeRingHom hs
        (algebraMap R (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R)))) r) =
      algebraMap R (Localization.AtPrime m) r :=
  IsLocalization.submonoidLeAlgHom_algebraMap _ _ _ r

/-- Composing `Localization.oneAddSpanToAtPrimeRingHom` with `algebraMap R _` equals
`algebraMap R (Localization.AtPrime m)`. -/
@[simp, grind =]
theorem oneAddSpanToAtPrimeRingHom_comp_algebraMap {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∈ m) :
    (oneAddSpanToAtPrimeRingHom hs).comp
        (algebraMap R (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R))))) =
      algebraMap R (Localization.AtPrime m) :=
  RingHom.ext (oneAddSpanToAtPrimeRingHom_algebraMap hs)

/-- Canonical polynomial ring homomorphism
`Polynomial (Localization (Ideal.oneAdd (Ideal.span {s}))) →+* Polynomial (Localization.AtPrime m)`
when `s ∈ m`. -/
noncomputable def oneAddSpanToAtPrimePolyRingHom {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∈ m) :
    Polynomial (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R)))) →+*
      Polynomial (Localization.AtPrime m) :=
  Polynomial.mapRingHom (oneAddSpanToAtPrimeRingHom hs)

/-- Explicit `Polynomial.mapRingHom` presentation of `Localization.oneAddSpanToAtPrimePolyRingHom`.
-/
theorem oneAddSpanToAtPrimePolyRingHom_def {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∈ m) :
    oneAddSpanToAtPrimePolyRingHom hs = Polynomial.mapRingHom (oneAddSpanToAtPrimeRingHom hs) :=
  rfl

/-- `Localization.oneAddSpanToAtPrimePolyRingHom` fixes the indeterminate `Polynomial.X`. -/
@[simp, grind =]
theorem oneAddSpanToAtPrimePolyRingHom_X {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∈ m) :
    oneAddSpanToAtPrimePolyRingHom hs Polynomial.X = Polynomial.X :=
  Polynomial.map_X (oneAddSpanToAtPrimeRingHom hs)

/-- `Localization.oneAddSpanToAtPrimePolyRingHom` acts on constant polynomials `Polynomial.C a` by
`Localization.oneAddSpanToAtPrimeRingHom`. -/
@[simp, grind =]
theorem oneAddSpanToAtPrimePolyRingHom_C {s : R} {m : Ideal R} [m.IsPrime] (hs : s ∈ m)
    (a : Localization (Ideal.oneAdd (Ideal.span ({s} : Set R)))) :
    oneAddSpanToAtPrimePolyRingHom hs (Polynomial.C a) =
      Polynomial.C (oneAddSpanToAtPrimeRingHom hs a) :=
  Polynomial.map_C (oneAddSpanToAtPrimeRingHom hs)

/-- Composing `Localization.oneAddSpanToAtPrimePolyRingHom` with
`Polynomial.mapRingHom (algebraMap R _)` equals
`Polynomial.mapRingHom (algebraMap R (Localization.AtPrime m))`. -/
@[simp, grind =]
theorem oneAddSpanToAtPrimePolyRingHom_comp_mapRingHom_algebraMap {s : R} {m : Ideal R}
    [m.IsPrime] (hs : s ∈ m) :
    (oneAddSpanToAtPrimePolyRingHom hs).comp
        (Polynomial.mapRingHom
          (algebraMap R (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R)))))) =
      Polynomial.mapRingHom (algebraMap R (Localization.AtPrime m)) := by
  ext <;> simp

end CommRing

/- Explicit universe variable `u` is used in the following three patching theorems so that `Q` and
`P` quantify over algebras in `Type u`, matching `Localization.Away s`,
`Localization (Ideal.oneAdd (Ideal.span {s}))`, and `Localization.AtPrime m` over `R₀ : Type u`. -/
/-- Concrete Bak–Quillen patching on `Localization.AtPrime`: if a property `Q` of ring
homomorphisms out of `R₀` transfers along postcomposition and holds for both `Localization.Away s`
and `Localization (Ideal.oneAdd (Ideal.span {s}))`, then `Q` holds for `Localization.AtPrime m` at
every prime (in particular maximal) ideal `m` of `R₀`. -/
theorem atPrime_of_away_and_oneAddSpan.{u} {R₀ : Type u} [CommRing R₀] (s : R₀)
    {Q : ∀ (T : Type u) [CommRing T], (R₀ →+* T) → Prop}
    (hmap : ∀ {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂] (φ : R₀ →+* T₁) (ψ : T₁ →+* T₂),
      Q T₁ φ → Q T₂ (ψ.comp φ))
    (hs : Q (Localization.Away s) (algebraMap R₀ (Localization.Away s)))
    (hB : Q (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))))
      (algebraMap R₀ (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))))))
    (m : Ideal R₀) [m.IsPrime] :
    Q (Localization.AtPrime m) (algebraMap R₀ (Localization.AtPrime m)) :=
  IsLocalization.atPrime_of_away_and_oneAddSpan (s := s)
    (R_s := Localization.Away s)
    (R_B := Localization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))))
    hmap hs hB m (Localization.AtPrime m)

/-- `R₀`-algebra predicate form of Bak–Quillen patching: if a predicate `P` on commutative
`R₀`-algebras transfers along `R₀`-algebra homomorphisms (`AlgHom`) and holds for both
`Localization.Away s` and `Localization (Ideal.oneAdd (Ideal.span {s}))`, then `P` holds for
`Localization.AtPrime m` for every prime (in particular maximal) ideal `m` of `R₀`. -/
theorem atPrime_algHom_of_away_and_oneAddSpan.{u} {R₀ : Type u} [CommRing R₀] (s : R₀)
    {P : ∀ (T : Type u) [CommRing T] [Algebra R₀ T], Prop}
    (hmap : ∀ {T₁ T₂ : Type u} [CommRing T₁] [Algebra R₀ T₁] [CommRing T₂] [Algebra R₀ T₂],
      (T₁ →ₐ[R₀] T₂) → P T₁ → P T₂)
    (hs : P (Localization.Away s))
    (hB : P (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R₀)))))
    (m : Ideal R₀) [m.IsPrime] :
    P (Localization.AtPrime m) :=
  IsLocalization.atPrime_algHom_of_away_and_oneAddSpan (s := s)
    (R_s := Localization.Away s)
    (R_B := Localization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))))
    hmap hs hB m (Localization.AtPrime m)

/-- Polynomial `R₀[X]`-algebra form of Bak–Quillen patching: if a property `Q` of ring
homomorphisms out of `Polynomial R₀` into `Polynomial T` transfers along `Polynomial.mapRingHom`
and holds for both `Localization.Away s` and `Localization (Ideal.oneAdd (Ideal.span {s}))`, then
`Q` holds for `Localization.AtPrime m` for every prime (in particular maximal) ideal `m` of `R₀`.
-/
theorem atPrime_poly_of_away_and_oneAddSpan.{u} {R₀ : Type u} [CommRing R₀] (s : R₀)
    {Q : ∀ (T : Type u) [CommRing T], (Polynomial R₀ →+* Polynomial T) → Prop}
    (hmap : ∀ {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂]
      (φ : Polynomial R₀ →+* Polynomial T₁) (ψ : T₁ →+* T₂),
      Q T₁ φ → Q T₂ ((Polynomial.mapRingHom ψ).comp φ))
    (hs : Q (Localization.Away s) (Polynomial.mapRingHom (algebraMap R₀ (Localization.Away s))))
    (hB : Q (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))))
      (Polynomial.mapRingHom
        (algebraMap R₀ (Localization (Ideal.oneAdd (Ideal.span ({s} : Set R₀)))))))
    (m : Ideal R₀) [m.IsPrime] :
    Q (Localization.AtPrime m)
      (Polynomial.mapRingHom (algebraMap R₀ (Localization.AtPrime m))) :=
  IsLocalization.atPrime_poly_of_away_and_oneAddSpan (s := s)
    (R_s := Localization.Away s)
    (R_B := Localization (Ideal.oneAdd (Ideal.span ({s} : Set R₀))))
    hmap hs hB m (Localization.AtPrime m)

end Localization

/-! ### Maximal-spectrum comaximal power partitions of unity -/

namespace Ideal

variable {C : Type*} [CommSemiring C]

/-- In any commutative semiring `C` (including the zero semiring), if for every maximal ideal `m`
of `C` there exists `s ∉ m` satisfying `P s`, then `{s : C | P s}` spans the unit ideal `⊤`. -/
theorem span_eq_top_of_forall_isMaximal {P : C → Prop}
    (hmax : ∀ (m : Ideal C) [m.IsMaximal], ∃ s ∉ m, P s) :
    Ideal.span {s : C | P s} = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {s : C | P s}) hne
  obtain ⟨s, hsm, hPs⟩ := @hmax m hm
  exact hsm (hle (Ideal.subset_span hPs))

/-- Maximal-spectrum comaximal power partition of unity: in any commutative semiring `C`, if for
every maximal ideal `m` of `C` there exists `s ∉ m` satisfying `P s`, then for every `k : ℕ` there
exist `n : ℕ` and families `s b : Fin n → C` such that `P (s i)` holds for all `i` and
`∑ i, b i * (s i) ^ k = 1`. -/
theorem exists_fin_sum_mul_pow_eq_one_of_forall_isMaximal {P : C → Prop}
    (hmax : ∀ (m : Ideal C) [m.IsMaximal], ∃ s ∉ m, P s) (k : ℕ) :
    ∃ (n : ℕ) (s b : Fin n → C), (∀ i, P (s i)) ∧ ∑ i, b i * (s i) ^ k = 1 := by
  have htop : Ideal.span {t : C | ∃ s, P s ∧ t = s ^ k} = ⊤ := by
    refine span_eq_top_of_forall_isMaximal fun m hm ↦ ?_
    have : m.IsPrime := hm.isPrime
    obtain ⟨s, hsm, hPs⟩ := @hmax m hm
    exact ⟨s ^ k, m.primeCompl.pow_mem hsm k, s, hPs, rfl⟩
  have h1 : (1 : C) ∈ Ideal.span {t : C | ∃ s, P s ∧ t = s ^ k} := htop ▸ Submodule.mem_top
  obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp h1
  classical
  let e : Fin c.support.card ≃ ↥c.support := c.support.equivFin.symm
  have hex : ∀ i : Fin c.support.card, ∃ s, P s ∧ ((e i : ↥c.support) : C) = s ^ k :=
    fun i ↦ hc_supp (e i).property
  choose s hsP hse using hex
  refine ⟨c.support.card, s, fun i ↦ c (e i), hsP, ?_⟩
  calc ∑ i : Fin c.support.card, c (e i) * (s i) ^ k
      = ∑ i : Fin c.support.card, c (e i) • ((e i : ↥c.support) : C) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_eq_mul, hse i]
    _ = ∑ x : ↥c.support, c x • (x : C) :=
          Equiv.sum_comp e fun x : ↥c.support ↦ c x • (x : C)
    _ = ∑ x ∈ c.support, c x • x := Finset.sum_coe_sort c.support fun x ↦ c x • x
    _ = 1 := hc_sum

/-- Indexed-exponent maximal-spectrum comaximal power partition of unity: in any commutative
semiring `C`, if for every maximal ideal `m` of `C` there exist `s ∉ m` and `l : ℕ` satisfying
`P s l`, then there exist `n : ℕ`, `s b : Fin n → C`, and `l : Fin n → ℕ` such that
`P (s i) (l i)` holds for all `i` and `∑ i, b i * (s i) ^ (l i) = 1`. -/
theorem exists_fin_sum_mul_indexed_pow_eq_one_of_forall_isMaximal {P : C → ℕ → Prop}
    (hmax : ∀ (m : Ideal C) [m.IsMaximal], ∃ s ∉ m, ∃ l : ℕ, P s l) :
    ∃ (n : ℕ) (s b : Fin n → C) (l : Fin n → ℕ),
      (∀ i, P (s i) (l i)) ∧ ∑ i, b i * (s i) ^ (l i) = 1 := by
  have hmax' : ∀ (m : Ideal C) [m.IsMaximal], ∃ t ∉ m, ∃ s l, t = s ^ l ∧ P s l := by
    intro m hm
    have : m.IsPrime := hm.isPrime
    obtain ⟨s, hsm, l, hP⟩ := @hmax m hm
    exact ⟨s ^ l, m.primeCompl.pow_mem hsm l, s, l, rfl, hP⟩
  obtain ⟨n, t, b, ht, hsum⟩ := exists_fin_sum_mul_pow_eq_one_of_forall_isMaximal hmax' 1
  choose s l hts hP using ht
  refine ⟨n, s, b, l, hP, ?_⟩
  simpa [pow_one, ← hts] using hsum

end Ideal

/-! ### Concrete nontriviality and Jacobson witnesses on `ℤ` -/

/-- Concrete `Nontrivial` witness: the localization of `ℤ` at `Ideal.oneAdd (Ideal.span {2})` is
nontrivial. -/
theorem Localization.nontrivial_oneAddSpan_two_int :
    Nontrivial (Localization (Ideal.oneAdd (Ideal.span ({(2 : ℤ)} : Set ℤ)))) := by
  have hproper : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    decide
  refine ⟨⟨0, 1, fun h01 ↦ Ideal.zero_notMem_oneAdd_of_ne_top hproper ?_⟩⟩
  rw [← map_zero (algebraMap ℤ _), ← map_one (algebraMap ℤ _),
    IsLocalization.eq_iff_exists (Ideal.oneAdd (Ideal.span ({(2 : ℤ)} : Set ℤ)))] at h01
  rcases h01 with ⟨c, hc⟩
  rw [mul_zero, mul_one] at hc
  exact hc ▸ c.property

/-- Concrete Jacobson witness: in the localization of `ℤ` at `Ideal.oneAdd (Ideal.span {2})`, the
image of `2 : ℤ` belongs to `Ring.jacobson`. -/
theorem Localization.algebraMap_two_mem_ringJacobson_oneAddSpan_int :
    algebraMap ℤ (Localization (Ideal.oneAdd (Ideal.span ({(2 : ℤ)} : Set ℤ)))) 2 ∈
      Ring.jacobson (Localization (Ideal.oneAdd (Ideal.span ({(2 : ℤ)} : Set ℤ)))) :=
  IsLocalization.algebraMap_mem_ringJacobson_oneAdd_span_singleton (2 : ℤ) _

/-- Non-tautology witness on `ℤ`: before localizing at `1 + 2ℤ`, the element `2 : ℤ` does not
belong to `Ring.jacobson ℤ`. -/
theorem Int.two_notMem_ringJacobson : (2 : ℤ) ∉ Ring.jacobson ℤ := by
  intro h2
  have hu : IsUnit ((1 : ℤ) + 2) := Ring.isUnit_one_add_of_mem_jacobson h2
  rw [Int.isUnit_iff] at hu
  omega
