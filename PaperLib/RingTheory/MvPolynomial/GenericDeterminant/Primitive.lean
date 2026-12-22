module

public import PaperLib.Algebra.MvPolynomial.Content
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.Localization.Ideal

/-!
# Multivariate Gauss's Lemma and Disjoint-Variable Coprimality

This module establishes multivariate Gauss lemmas for primitive polynomials and relative primality
criteria for polynomials in disjoint variables on canonical `Mathlib`, `TauCeti`, and `PaperLib`
types (`MvPolynomial`, `IsRelPrime`, `Localization`):

1. **Multivariate Gauss's lemma**:
   - Along any injective homomorphism `φ : R →+* S` into a commutative semiring without zero
     divisors, a primitive polynomial `f : MvPolynomial σ R` is a unit iff `map φ f` is a unit
     (`MvPolynomial.IsPrimitive.isUnit_iff_isUnit_map_of_injective`), and irreducibility descends
     from `map φ f` to `f` (`MvPolynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective`).
   - Passing to a fraction field `K` (`[IsFractionRing R K]`) over a GCD domain `R`, a primitive
     polynomial divides another iff their images divide over `K`
     (`MvPolynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map`,
     `MvPolynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map`), and is irreducible over `R`
     iff it is irreducible over `K`
     (`MvPolynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`), with specialization
     to `ℤ` and `ℚ` (`MvPolynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`,
     `MvPolynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`).
2. **Disjoint-variable relative primality**:
   - Over a commutative semiring without zero divisors, active variable sets are monotonic under
     divisibility of nonzero polynomials (`MvPolynomial.vars_subset_of_dvd`).
   - Primitive polynomials with disjoint active variable sets (or no shared positive partial
     degree) are relatively prime (`MvPolynomial.IsPrimitive.isRelPrime_of_disjoint_vars`,
     `MvPolynomial.IsPrimitive.isRelPrime_of_disjoint_degreeOf`), and inside a decomposition monoid
     their product divides any common multiple (`MvPolynomial.IsPrimitive.mul_dvd_of_disjoint_vars`,
     `MvPolynomial.IsPrimitive.mul_dvd_of_disjoint_degreeOf`).
3. **Positive and sharpness witnesses**:
   - Concrete witnesses over `ℤ` and `Localization.Away (2 : ℤ)` demonstrating disjoint-variable
     relative primality (`MvPolynomial.isRelPrime_X_zero_X_one_int`), sharpness of primitivity
     (`MvPolynomial.exists_not_isRelPrime_not_isPrimitive_int`,
     `MvPolynomial.exists_not_dvd_of_fraction_map_dvd_not_isPrimitive_int`,
     `MvPolynomial.exists_irreducible_map_not_irreducible_not_isPrimitive_int`), sharpness of
     variable disjointness (`MvPolynomial.exists_not_isRelPrime_shared_var_int`), and strict
     enlargement of divisibility upon localization
     (`Localization.exists_dvd_localization_not_dvd_int`, proved via upstream
     `IsLocalization.Away.algebraMap_dvd_algebraMap_iff`).

## Main declarations

- `PaperLib.MvPolynomial.IsPrimitive.isUnit_iff_isUnit_map_of_injective`,
  `PaperLib.MvPolynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective`,
  `PaperLib.MvPolynomial.IsPrimitive.isUnit_iff_isUnit_map`,
  `PaperLib.MvPolynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map`,
  `PaperLib.MvPolynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map`,
  `PaperLib.MvPolynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`,
  `PaperLib.MvPolynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`,
  `PaperLib.MvPolynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`.
- `PaperLib.MvPolynomial.vars_subset_of_dvd`,
  `PaperLib.MvPolynomial.IsPrimitive.isRelPrime_of_disjoint_vars`,
  `PaperLib.MvPolynomial.IsPrimitive.isRelPrime_of_disjoint_degreeOf`,
  `PaperLib.MvPolynomial.IsPrimitive.mul_dvd_of_disjoint_vars`,
  `PaperLib.MvPolynomial.IsPrimitive.mul_dvd_of_disjoint_degreeOf`.
- `PaperLib.MvPolynomial.isRelPrime_X_zero_X_one_int`,
  `PaperLib.MvPolynomial.exists_not_isRelPrime_not_isPrimitive_int`,
  `PaperLib.MvPolynomial.exists_not_isRelPrime_shared_var_int`,
  `PaperLib.MvPolynomial.exists_not_dvd_of_fraction_map_dvd_not_isPrimitive_int`,
  `PaperLib.MvPolynomial.exists_irreducible_map_not_irreducible_not_isPrimitive_int`,
  `PaperLib.Localization.exists_dvd_localization_not_dvd_int`.

## References

* Darij Grinberg, *A double Sylvester determinant*, arXiv:1901.11109 (2019) (source licensed
  under CC0 1.0).
-/

public section

open scoped nonZeroDivisors

namespace PaperLib

namespace MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Multivariate Gauss's lemma -/

section InjectiveMap

variable {R S σ : Type*} [CommSemiring R] [CommSemiring S] [NoZeroDivisors S]

/-- Over commutative semirings with `NoZeroDivisors S`, an injective homomorphism `φ : R →+* S`
makes a primitive polynomial `f : MvPolynomial σ R` a unit if and only if `map φ f` is a unit. -/
theorem IsPrimitive.isUnit_iff_isUnit_map_of_injective {φ : R →+* S}
    (hinj : Function.Injective φ) {f : MvPolynomial σ R} (hf : f.IsPrimitive) :
    IsUnit f ↔ IsUnit (map φ f) := by
  refine ⟨fun hu ↦ hu.map (map φ), fun hmap ↦ ?_⟩
  rcases subsingleton_or_nontrivial S with hS | hS
  · have hR : Subsingleton R := ⟨fun a b ↦ hinj (Subsingleton.elim (φ a) (φ b))⟩
    have hf1 : f = 1 := Subsingleton.elim f 1
    exact hf1 ▸ isUnit_one
  · obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hmap
    have h1ne : (1 : MvPolynomial σ S) ≠ 0 := one_ne_zero
    have hne : map φ f ≠ 0 := left_ne_zero_of_mul (hg ▸ h1ne)
    have hgne : g ≠ 0 := right_ne_zero_of_mul (hg ▸ h1ne)
    have hdeg : (map φ f).totalDegree + g.totalDegree = 0 := by
      rw [← totalDegree_mul_of_isDomain hne hgne, hg, totalDegree_one]
    have hdeg0 : (map φ f).totalDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
    have hmapC : map φ f = C ((map φ f).coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hvars : f.vars = ∅ := by
      rw [← vars_map_of_injective f hinj, hmapC, vars_C]
    have hfC : f = C (f.coeff 0) := vars_eq_empty_iff_eq_C.mp hvars
    have hunit0 : IsUnit (f.coeff 0) :=
      isPrimitive_iff.mp hf (f.coeff 0) (by rw [← hfC])
    exact hfC ▸ hunit0.map C

/-- Along an injective homomorphism `φ : R →+* S` into a commutative semiring without zero
divisors, irreducibility of `map φ f` descends to any primitive polynomial
`f : MvPolynomial σ R`. -/
theorem IsPrimitive.irreducible_of_irreducible_map_of_injective {φ : R →+* S}
    (hinj : Function.Injective φ) {f : MvPolynomial σ R} (hf : f.IsPrimitive)
    (h_irr : Irreducible (map φ f)) : Irreducible f := by
  refine ⟨fun hu ↦ h_irr.not_isUnit (hu.map (map φ)), fun a b hab ↦ ?_⟩
  have hmul : map φ f = map φ a * map φ b := by rw [hab, map_mul]
  rcases h_irr.isUnit_or_isUnit hmul with ha | hb
  · left
    exact (IsPrimitive.isUnit_iff_isUnit_map_of_injective hinj
      (isPrimitive_of_dvd hf (Dvd.intro b hab.symm))).mpr ha
  · right
    exact (IsPrimitive.isUnit_iff_isUnit_map_of_injective hinj
      (isPrimitive_of_dvd hf (Dvd.intro_left a hab.symm))).mpr hb

end InjectiveMap

section FractionMap

variable {R σ : Type*} [CommRing R]

/-- A primitive polynomial `p : MvPolynomial σ R` over a commutative ring `R` is a unit if and
only if its image in `MvPolynomial σ K` over a fraction field `K` of `R` is a unit. -/
theorem IsPrimitive.isUnit_iff_isUnit_map {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {p : MvPolynomial σ R} (hp : p.IsPrimitive) :
    IsUnit p ↔ IsUnit (p.map (algebraMap R K)) :=
  IsPrimitive.isUnit_iff_isUnit_map_of_injective (IsFractionRing.injective R K) hp

private lemma isUnit_of_C_mul_eq_map_C_mul {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {c d : R} {a : MvPolynomial σ K} {a₀ : MvPolynomial σ R}
    (hd : d ≠ 0)
    (ha : a₀.map (algebraMap R K) * C (algebraMap R K d) = C (algebraMap R K c) * a)
    (hu : IsUnit a₀) : IsUnit a := by
  have hdK : algebraMap R K d ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hd
  have hunit : IsUnit (C (algebraMap R K c) * a) := by
    rw [← ha]
    exact (hu.map (map (algebraMap R K))).mul (hdK.isUnit.map C)
  exact isUnit_of_mul_isUnit_right hunit

section GCDMonoid

variable [IsDomain R]

private lemma exists_ne_zero_C_mul_eq_map {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (r : MvPolynomial σ K) :
    ∃ (c : R) (r' : MvPolynomial σ R),
      c ≠ 0 ∧ r'.map (algebraMap R K) = C (algebraMap R K c) * r := by
  classical
  have hdiv : ∀ m : σ →₀ ℕ,
      ∃ xy : R × R, xy.2 ∈ R⁰ ∧ algebraMap R K xy.1 / algebraMap R K xy.2 = r.coeff m := by
    intro m
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective R (r.coeff m)
    exact ⟨⟨x, y⟩, hy, hxy⟩
  let num : (σ →₀ ℕ) → R := fun m ↦ (hdiv m).choose.1
  let den : (σ →₀ ℕ) → R := fun m ↦ (hdiv m).choose.2
  have hden_mem : ∀ m, den m ∈ R⁰ := fun m ↦ (hdiv m).choose_spec.1
  have hspec : ∀ m, algebraMap R K (num m) / algebraMap R K (den m) = r.coeff m :=
    fun m ↦ (hdiv m).choose_spec.2
  let c : R := ∏ m ∈ r.support, den m
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ nonZeroDivisors.ne_zero (hden_mem m)
  let r' : MvPolynomial σ R :=
    ∑ m ∈ r.support, monomial m (num m * ∏ k ∈ r.support.erase m, den k)
  refine ⟨c, r', hc0, ?_⟩
  ext m
  rw [coeff_map, coeff_C_mul]
  simp only [r', coeff_sum, coeff_monomial, Finset.sum_ite_eq]
  by_cases hm : m ∈ r.support
  · simp only [hm, ↓reduceIte]
    have hmul : c = den m * ∏ k ∈ r.support.erase m, den k :=
      (Finset.mul_prod_erase r.support den hm).symm
    have hdenK : algebraMap R K (den m) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden_mem m)
    have hspec' : r.coeff m * algebraMap R K (den m) = algebraMap R K (num m) := by
      rw [← hspec m, div_mul_cancel₀ _ hdenK]
    calc (algebraMap R K) (num m * ∏ k ∈ r.support.erase m, den k)
      _ = (r.coeff m * algebraMap R K (den m)) *
          algebraMap R K (∏ k ∈ r.support.erase m, den k) := by rw [map_mul, hspec']
      _ = algebraMap R K (den m * ∏ k ∈ r.support.erase m, den k) * r.coeff m := by
          rw [map_mul]; ring
      _ = algebraMap R K c * r.coeff m := by rw [← hmul]
  · simp only [hm, ↓reduceIte, map_zero, notMem_support_iff.mp hm, mul_zero]

variable [IsGCDMonoid R]

/-- **Multivariate Gauss's Lemma (Divisibility)**: over a GCD domain `R` with fraction field `K`,
if `p : MvPolynomial σ R` is primitive and `p.map (algebraMap R K) ∣ q.map (algebraMap R K)`, then
`p ∣ q`. -/
theorem IsPrimitive.dvd_of_fraction_map_dvd_fraction_map (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {p q : MvPolynomial σ R} (hp : p.IsPrimitive)
    (h : p.map (algebraMap R K) ∣ q.map (algebraMap R K)) : p ∣ q := by
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  obtain ⟨r, hr⟩ := h
  obtain ⟨c, r', hc0, hr'⟩ := exists_ne_zero_C_mul_eq_map (R := R) (K := K) r
  have hmap_eq : (C c * q).map (algebraMap R K) = (p * r').map (algebraMap R K) := by
    rw [map_mul, map_mul, map_C, hr, hr']
    ring
  have hEq : C c * q = p * r' := map_injective _ (IsFractionRing.injective R K) hmap_eq
  have hassoc1 : Associated (c * q.content) (C c * q).content :=
    (normalize_associated c).symm.mul_right q.content |>.trans
      (by simpa [content_C] using (associated_content_mul (C c) q).symm)
  have hassoc2 : Associated (p * r').content r'.content := by
    simpa [hp.content_eq_one] using associated_content_mul p r'
  have hassoc : Associated (c * q.content) r'.content :=
    hassoc1.trans (hEq ▸ hassoc2)
  have hcdvd_content : c ∣ r'.content := (dvd_mul_right c q.content).trans hassoc.dvd
  obtain ⟨s, hs⟩ := dvd_content_iff_C_dvd.mp hcdvd_content
  have hCc0 : (C c : MvPolynomial σ R) ≠ 0 := mt C_eq_zero.mp hc0
  refine ⟨s, mul_left_cancel₀ hCc0 ?_⟩
  rw [hEq, hs]
  ring

/-- Over a GCD domain `R` with fraction field `K`, for a primitive polynomial
`p : MvPolynomial σ R` and any `q : MvPolynomial σ R`, `p ∣ q` if and only if
`p.map (algebraMap R K) ∣ q.map (algebraMap R K)`. -/
theorem IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {p q : MvPolynomial σ R} (hp : p.IsPrimitive) :
    p ∣ q ↔ p.map (algebraMap R K) ∣ q.map (algebraMap R K) :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a.map (algebraMap R K), by rw [ha, map_mul]⟩,
   fun h ↦ IsPrimitive.dvd_of_fraction_map_dvd_fraction_map K hp h⟩

/-- **Multivariate Gauss's Lemma (Irreducibility)**: over a GCD domain `R` with fraction field `K`,
a primitive polynomial `p : MvPolynomial σ R` is irreducible if and only if `p.map (algebraMap R K)`
is irreducible. -/
theorem IsPrimitive.irreducible_iff_irreducible_map_fraction_map {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] {p : MvPolynomial σ R} (hp : p.IsPrimitive) :
    Irreducible p ↔ Irreducible (p.map (algebraMap R K)) := by
  refine ⟨fun hp_irr ↦ ⟨fun hu ↦ hp_irr.not_isUnit ((IsPrimitive.isUnit_iff_isUnit_map hp).mpr hu),
    fun a b hab ↦ ?_⟩,
    IsPrimitive.irreducible_of_irreducible_map_of_injective (IsFractionRing.injective R K) hp⟩
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  obtain ⟨ca, a', hca0, ha'⟩ := exists_ne_zero_C_mul_eq_map (R := R) (K := K) a
  obtain ⟨cb, b', hcb0, hb'⟩ := exists_ne_zero_C_mul_eq_map (R := R) (K := K) b
  have hmap_eq :
      (C (ca * cb) * p).map (algebraMap R K) = (a' * b').map (algebraMap R K) := by
    rw [map_mul, map_C, map_mul, map_mul, hab, map_mul, ha', hb']
    ring
  have hEq : C (ca * cb) * p = a' * b' :=
    map_injective _ (IsFractionRing.injective R K) hmap_eq
  have hcab0 : ca * cb ≠ 0 := mul_ne_zero hca0 hcb0
  have hCcab0 : (C (ca * cb) : MvPolynomial σ R) ≠ 0 := mt C_eq_zero.mp hcab0
  have hprod_ne : a' * b' ≠ 0 := hEq ▸ mul_ne_zero hCcab0 hp.ne_zero
  have ha'0 : a' ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hb'0 : b' ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hassoc1 : Associated (ca * cb) (C (ca * cb) * p).content := by
    have hmul := (associated_content_mul (C (ca * cb)) p).symm
    rw [content_C, hp.content_eq_one, mul_one] at hmul
    exact (normalize_associated (ca * cb)).symm.trans hmul
  have hassoc : Associated (ca * cb) (a'.content * b'.content) :=
    hassoc1.trans (hEq ▸ associated_content_mul a' b')
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨a₀, ha₀⟩ := C_content_dvd a'
  obtain ⟨b₀, hb₀⟩ := C_content_dvd b'
  have hp_eq : p = (C (u : R) * a₀) * b₀ := by
    refine mul_left_cancel₀ hCcab0 ?_
    calc C (ca * cb) * p
      _ = a' * b' := hEq
      _ = (C a'.content * a₀) * (C b'.content * b₀) := by rw [← ha₀, ← hb₀]
      _ = C (a'.content * b'.content) * (a₀ * b₀) := by rw [map_mul]; ring
      _ = C (ca * cb * (u : R)) * (a₀ * b₀) := by rw [hu]
      _ = C (ca * cb) * ((C (u : R) * a₀) * b₀) := by rw [map_mul]; ring
  rcases hp_irr.isUnit_or_isUnit hp_eq with hua | hub
  · left
    have hua₀ : IsUnit a₀ := isUnit_of_mul_isUnit_right hua
    have hprodK : a₀.map (algebraMap R K) * C (algebraMap R K a'.content) =
        C (algebraMap R K ca) * a := by
      calc a₀.map (algebraMap R K) * C (algebraMap R K a'.content)
        _ = (C a'.content * a₀).map (algebraMap R K) := by rw [map_mul, map_C, mul_comm]
        _ = a'.map (algebraMap R K) := by rw [← ha₀]
        _ = C (algebraMap R K ca) * a := ha'
    exact isUnit_of_C_mul_eq_map_C_mul (mt content_eq_zero_iff.mp ha'0) hprodK hua₀
  · right
    have hprodK : b₀.map (algebraMap R K) * C (algebraMap R K b'.content) =
        C (algebraMap R K cb) * b := by
      calc b₀.map (algebraMap R K) * C (algebraMap R K b'.content)
        _ = (C b'.content * b₀).map (algebraMap R K) := by rw [map_mul, map_C, mul_comm]
        _ = b'.map (algebraMap R K) := by rw [← hb₀]
        _ = C (algebraMap R K cb) * b := hb'
    exact isUnit_of_C_mul_eq_map_C_mul (mt content_eq_zero_iff.mp hb'0) hprodK hub

end GCDMonoid

end FractionMap

section Int

/-- **Multivariate Gauss's Lemma over `ℤ`**: a primitive integer polynomial `p : MvPolynomial σ ℤ`
is irreducible if and only if its cast to `MvPolynomial σ ℚ` is irreducible. -/
theorem IsPrimitive.Int.irreducible_iff_irreducible_map_cast {σ : Type*}
    {p : MvPolynomial σ ℤ} (hp : p.IsPrimitive) :
    Irreducible p ↔ Irreducible (p.map (Int.castRingHom ℚ)) :=
  IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp

/-- Over `ℤ`, a primitive polynomial `p` divides `q` if and only if `p` divides `q` over `ℚ`. -/
theorem IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast {σ : Type*}
    {p q : MvPolynomial σ ℤ} (hp : p.IsPrimitive) :
    p ∣ q ↔ p.map (Int.castRingHom ℚ) ∣ q.map (Int.castRingHom ℚ) :=
  IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hp

end Int

/-! ### 2. Disjoint-variable relative primality -/

section DisjointVars

variable {R σ : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- Over a commutative semiring without zero divisors, any divisor `d` of a nonzero polynomial
`p : MvPolynomial σ R` uses only variables occurring in `p`. -/
theorem vars_subset_of_dvd {d p : MvPolynomial σ R} (hd : d ∣ p) (hp : p ≠ 0) :
    d.vars ⊆ p.vars := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hp
  have he0 : e ≠ 0 := right_ne_zero_of_mul hp
  intro i hi
  rw [mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hd0 he0]
  omega

/-- Over a commutative semiring without zero divisors, two primitive polynomials with disjoint
active variable sets are relatively prime. -/
theorem IsPrimitive.isRelPrime_of_disjoint_vars {p q : MvPolynomial σ R}
    (hp : p.IsPrimitive) (hq : q.IsPrimitive) (hdisj : Disjoint p.vars q.vars) :
    IsRelPrime p q := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro d _ _
    have hd1 : d = 1 := Subsingleton.elim d 1
    exact hd1 ▸ isUnit_one
  · intro d hdp hdq
    have hsub_p : d.vars ⊆ p.vars := vars_subset_of_dvd hdp hp.ne_zero
    have hsub_q : d.vars ⊆ q.vars := vars_subset_of_dvd hdq hq.ne_zero
    have hd_vars : d.vars = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦
      Finset.disjoint_left.mp hdisj (hsub_p hi) (hsub_q hi)
    have hdC : d = C (d.coeff 0) := vars_eq_empty_iff_eq_C.mp hd_vars
    have hu : IsUnit (d.coeff 0) := isPrimitive_iff.mp hp (d.coeff 0) (hdC ▸ hdp)
    exact hdC ▸ hu.map C

/-- Over a commutative semiring without zero divisors, two primitive polynomials sharing no
variable of positive partial degree are relatively prime. -/
theorem IsPrimitive.isRelPrime_of_disjoint_degreeOf {p q : MvPolynomial σ R}
    (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    (hdisj : ∀ i : σ, ¬ (0 < p.degreeOf i ∧ 0 < q.degreeOf i)) :
    IsRelPrime p q := by
  refine IsPrimitive.isRelPrime_of_disjoint_vars hp hq
    (Finset.disjoint_left.mpr fun i hip hiq ↦ ?_)
  have hp_pos : 0 < p.degreeOf i := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hip)
  have hq_pos : 0 < q.degreeOf i := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hiq)
  exact hdisj i ⟨hp_pos, hq_pos⟩

/-- In a decomposition monoid `MvPolynomial σ R` over a commutative semiring without zero
divisors, if primitive polynomials `p` and `q` with disjoint active variable sets both divide `r`,
then `p * q` divides `r`. -/
theorem IsPrimitive.mul_dvd_of_disjoint_vars [DecompositionMonoid (MvPolynomial σ R)]
    {p q : MvPolynomial σ R} (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    (hdisj : Disjoint p.vars q.vars) {r : MvPolynomial σ R} (hpr : p ∣ r) (hqr : q ∣ r) :
    p * q ∣ r :=
  (IsPrimitive.isRelPrime_of_disjoint_vars hp hq hdisj).mul_dvd hpr hqr

/-- Degree-wise formulation of `PaperLib.MvPolynomial.IsPrimitive.mul_dvd_of_disjoint_vars`: if
primitive polynomials `p` and `q` share no variable of positive partial degree and both divide `r`,
then `p * q` divides `r`. -/
theorem IsPrimitive.mul_dvd_of_disjoint_degreeOf [DecompositionMonoid (MvPolynomial σ R)]
    {p q : MvPolynomial σ R} (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    (hdisj : ∀ i : σ, ¬ (0 < p.degreeOf i ∧ 0 < q.degreeOf i)) {r : MvPolynomial σ R}
    (hpr : p ∣ r) (hqr : q ∣ r) :
    p * q ∣ r :=
  (IsPrimitive.isRelPrime_of_disjoint_degreeOf hp hq hdisj).mul_dvd hpr hqr

end DisjointVars

end MvPolynomial

/-! ### 3. Positive and sharpness witnesses -/

namespace MvPolynomial

open _root_.MvPolynomial

section Witnesses

/-- Over `ℤ`, the coordinate variables `X 0` and `X 1` in `MvPolynomial (Fin 2) ℤ` are
relatively prime. -/
theorem isRelPrime_X_zero_X_one_int :
    IsRelPrime (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) := by
  refine IsPrimitive.isRelPrime_of_disjoint_vars (isPrimitive_X 0) (isPrimitive_X 1) ?_
  rw [vars_X, vars_X]
  decide

/-- Sharpness of primitivity in disjoint-variable relative primality: `2 * X 0` and `2 * X 1` in
`MvPolynomial (Fin 2) ℤ` have disjoint active variable sets yet are not relatively prime. -/
theorem exists_not_isRelPrime_not_isPrimitive_int :
    ∃ p q : MvPolynomial (Fin 2) ℤ, Disjoint p.vars q.vars ∧ ¬ IsRelPrime p q := by
  refine ⟨2 * X 0, 2 * X 1, ?_, ?_⟩
  · have h2 : (2 : ℤ) ≠ 0 := by omega
    rw [← map_ofNat C 2, vars_C_mul (2 : ℤ) h2, vars_C_mul (2 : ℤ) h2, vars_X, vars_X]
    decide
  · intro hrel
    have hc0 : (C (2 : ℤ) : MvPolynomial (Fin 2) ℤ) ∣ 2 * X 0 :=
      ⟨X 0, by rw [map_ofNat]⟩
    have hc1 : (C (2 : ℤ) : MvPolynomial (Fin 2) ℤ) ∣ 2 * X 1 :=
      ⟨X 1, by rw [map_ofNat]⟩
    have hu : IsUnit (C (2 : ℤ) : MvPolynomial (Fin 2) ℤ) := hrel hc0 hc1
    have hu2 : IsUnit (2 : ℤ) := by
      simpa [map_ofNat] using hu.map (constantCoeff : MvPolynomial (Fin 2) ℤ →+* ℤ)
    rcases Int.isUnit_iff.mp hu2 with h | h <;> omega

/-- Sharpness of variable disjointness in disjoint-variable relative primality: `X 0` and
`X 0 * X 1` in `MvPolynomial (Fin 2) ℤ` are both primitive yet are not relatively prime. -/
theorem exists_not_isRelPrime_shared_var_int :
    ∃ p q : MvPolynomial (Fin 2) ℤ, p.IsPrimitive ∧ q.IsPrimitive ∧ ¬ IsRelPrime p q := by
  refine ⟨X 0, X 0 * X 1, isPrimitive_X 0, (isPrimitive_X 0).mul (isPrimitive_X 1), ?_⟩
  intro hrel
  have hu : IsUnit (X 0 : MvPolynomial (Fin 2) ℤ) := hrel dvd_rfl (dvd_mul_right _ _)
  have hu0 : IsUnit (0 : ℤ) := by
    simpa using hu.map (constantCoeff : MvPolynomial (Fin 2) ℤ →+* ℤ)
  exact not_isUnit_zero hu0

/-- Sharpness of primitivity in Gauss's divisibility lemma: `2 * X 0` divides `X 0` in
`MvPolynomial (Fin 2) ℚ`, yet fails to divide `X 0` in `MvPolynomial (Fin 2) ℤ`. -/
theorem exists_not_dvd_of_fraction_map_dvd_not_isPrimitive_int :
    ∃ p q : MvPolynomial (Fin 2) ℤ,
      p.map (Int.castRingHom ℚ) ∣ q.map (Int.castRingHom ℚ) ∧ ¬ (p ∣ q) := by
  refine ⟨2 * X 0, X 0, ⟨C (1 / 2 : ℚ), ?_⟩, ?_⟩
  · simp only [map_mul, map_ofNat, map_X]
    rw [mul_assoc, mul_comm (X 0 : MvPolynomial (Fin 2) ℚ), ← mul_assoc, ← map_ofNat C 2,
      ← map_mul C]
    norm_num
  · rintro ⟨r, hr⟩
    have hcoeff := congr_arg (fun f : MvPolynomial (Fin 2) ℤ ↦ f.coeff (Finsupp.single 0 1)) hr
    have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single 0 1) = 1 := by
      simp [X, coeff_monomial]
    have h2 : ((2 * X 0 * r : MvPolynomial (Fin 2) ℤ)).coeff (Finsupp.single 0 1) =
        2 * (X 0 * r : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single 0 1) := by
      rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul]
    rw [hX0, h2] at hcoeff
    omega

/-- Sharpness of primitivity in Gauss's irreducibility lemma: `2 * X 0` in
`MvPolynomial (Fin 2) ℤ` becomes irreducible over `ℚ`, yet is reducible over `ℤ`. -/
theorem exists_irreducible_map_not_irreducible_not_isPrimitive_int :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      Irreducible (p.map (Int.castRingHom ℚ)) ∧ ¬ Irreducible p := by
  refine ⟨2 * X 0, ?_, ?_⟩
  · have hmap : (2 * X 0 : MvPolynomial (Fin 2) ℤ).map (Int.castRingHom ℚ) =
        C (2 : ℚ) * X 0 := by simp [map_ofNat]
    rw [hmap]
    have hX0_irr : Irreducible (X 0 : MvPolynomial (Fin 2) ℚ) := by
      refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
      · have hu0 : IsUnit (0 : ℚ) := by
          simpa using hu.map (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ)
        exact not_isUnit_zero hu0
      · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ X_ne_zero (0 : Fin 2))
        have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ X_ne_zero (0 : Fin 2))
        have hdeg : a.totalDegree + b.totalDegree = 1 := by
          rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, totalDegree_X]
        have hcases : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
        rcases hcases with hda | hdb
        · left
          have haC := totalDegree_eq_zero_iff_eq_C.mp hda
          have hac0 : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by rw [haC, h, C_0])
          exact haC ▸ hac0.isUnit.map C
        · right
          have hbC := totalDegree_eq_zero_iff_eq_C.mp hdb
          have hbc0 : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by rw [hbC, h, C_0])
          exact hbC ▸ hbc0.isUnit.map C
    have hu2 : IsUnit (C (2 : ℚ) : MvPolynomial (Fin 2) ℚ) :=
      (by norm_num : (2 : ℚ) ≠ 0).isUnit.map C
    exact (associated_unit_mul_left (X 0) (C (2 : ℚ)) hu2).irreducible_iff.mpr hX0_irr
  · intro hirr
    rcases hirr.isUnit_or_isUnit rfl with hu2 | huX
    · have hu : IsUnit (2 : ℤ) := by
        simpa [map_ofNat] using hu2.map (constantCoeff : MvPolynomial (Fin 2) ℤ →+* ℤ)
      rcases Int.isUnit_iff.mp hu with h | h <;> omega
    · have hu : IsUnit (0 : ℤ) := by
        simpa using huX.map (constantCoeff : MvPolynomial (Fin 2) ℤ →+* ℤ)
      exact not_isUnit_zero hu

end Witnesses

end MvPolynomial

namespace Localization

/-- In `Localization.Away (2 : ℤ)`, the image of `2` divides `1`, whereas `¬ ((2 : ℤ) ∣ 1)` in
`ℤ`. -/
theorem exists_dvd_localization_not_dvd_int :
    algebraMap ℤ (Localization.Away (2 : ℤ)) 2 ∣
      algebraMap ℤ (Localization.Away (2 : ℤ)) 1 ∧ ¬ ((2 : ℤ) ∣ 1) := by
  refine ⟨?_, by omega⟩
  rw [IsLocalization.Away.algebraMap_dvd_algebraMap_iff (2 : ℤ)]
  exact ⟨1, by simp⟩

end Localization

end PaperLib
