module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.FieldTheory.Quadratic

/-!
# Cubic Equations, Polar Decomposition, and Cube Criteria in Characteristic-2 Finite Fields

This module develops the theory of cubes, characteristic-$2$ quadratic polar decompositions,
unit-circle cube criteria, and Williams's classification of roots of depressed cubic trinomials
over finite fields of characteristic $2$:

1. **Cubes in monoids and characteristic-$2$ finite fields (`FiniteField.IsCube`)**:
   `IsCube x` means `∃ y, y ^ 3 = x`, packaged with `isCube_def`, `isCube_iff`,
   closure properties (`IsCube.zero`, `IsCube.one`, `IsCube.mul`, `IsCube.inv`, `IsCube.div`,
   `IsCube.pow`, `IsCube.map`), invariance under squaring and $2^k$-th powers
   (`isCube_sq_iff`, `isCube_pow_two_pow_iff`), and universal cubeness in odd-degree
   characteristic-$2$ finite fields (`isCube_of_natCard_eq_two_pow_odd`,
   `isCube_algebraMap_of_odd_finrank`).
2. **Characteristic-$2$ quadratic extension polar decomposition**:
   for a finite field `K` of characteristic $2$ (`q = Nat.card K`) and quadratic extension `E / K`,
   `Nat.Coprime (q - 1) (q + 1)` (`FiniteField.coprime_natCard_sub_one_add_one`), every nonzero
   `c : E` factors uniquely as `algebraMap K E v * k` with `v : K`, `v ≠ 0`, and
   `k ^ (q + 1) = 1` (`FiniteField.exists_mul_relNorm_one_of_ne_zero`,
   `FiniteField.eq_of_mul_relNorm_one_eq`), and when `q = 2 ^ m` with `Odd m`, `IsCube c` holds iff
   `k` is a cube in the norm-one subgroup (`FiniteField.isCube_iff_of_mul_relNorm_one`), with an
   accompanying involution bridge via `FiniteField.IsQuadraticInvolution`.
3. **Kim–Mesnager (2020) Theorem 7 (`FiniteField.kimMesnager_isCube_of_inv_add_self`)**:
   if `k : E` satisfies `k ^ (q + 1) = 1`, `k ≠ 1`, and `k + k⁻¹ = algebraMap K E (v + v ^ 3)`
   for some `v : K`, then `k` is a cube in the norm-one subgroup (`∃ u : E, u ^ (q + 1) = 1 ∧
   u ^ 3 = k`) and hence `IsCube k`.
4. **Budaghyan–Helleseth–Kaleyski (2020) Lemma 1 (`FiniteField.bhk_isCube_add_sq_of_div_mem`)**:
   when `Nat.card K = 2 ^ m` with `Odd m` (`q = Nat.card K`) and `x : E` satisfies `x ≠ 0`,
   `x ≠ 1`, and `(x ^ q + x ^ 4) / (x + x ^ 2) ∈ Set.range (algebraMap K E)`, we have
   `IsCube (x + x ^ 2)`.
5. **Williams (1975) Cubic Root Classification (`FiniteField.Williams`)**:
   over any finite field `F` of characteristic $2$ with even degree over `ZMod 2`, for `a ≠ 0`
   and `f = X ^ 3 + X + C a`, the root structure of `f` in `F` is completely classified by
   `Algebra.trace (ZMod 2) F (a⁻¹ ^ 2)` and cubeness of a root `t₁` of `t ^ 2 + a * t + 1 = 0`
   (`roots_X_pow_three_add_X_add_C_eq_zero_iff`,
   `roots_X_pow_three_add_X_add_C_card_eq_three_iff`,
   `roots_X_pow_three_add_X_add_C_card_eq_one_iff`, together with `Nat.card F = 2 ^ (2 * m)`
   variants and concrete witnesses on `GaloisField 2 2` and `GaloisField 2 4`).

## Main declarations

* `FiniteField.IsCube`, `FiniteField.isCube_def`, `FiniteField.isCube_iff`,
  `FiniteField.IsCube.zero`, `FiniteField.IsCube.one`, `FiniteField.IsCube.mul`,
  `FiniteField.IsCube.inv`, `FiniteField.IsCube.div`, `FiniteField.IsCube.pow`,
  `FiniteField.isCube_pow_two_pow_iff`: cube predicate and algebraic API.
* `FiniteField.isCube_of_natCard_eq_two_pow_odd`,
  `FiniteField.isCube_algebraMap_of_odd_finrank`: every element of an odd-degree binary finite
  field is a cube.
* `FiniteField.coprime_natCard_sub_one_add_one`,
  `FiniteField.exists_mul_relNorm_one_of_ne_zero`, `FiniteField.eq_of_mul_relNorm_one_eq`,
  `FiniteField.isCube_iff_of_mul_relNorm_one`, `FiniteField.isCube_iff_of_relNorm_one`:
  characteristic-$2$ polar decomposition and cube equivalence.
* `FiniteField.kimMesnager_exists_relNorm_one_cube_of_inv_add_self`,
  `FiniteField.kimMesnager_isCube_of_inv_add_self`: Kim–Mesnager unit-circle cube criterion.
* `FiniteField.bhk_isCube_add_sq_of_div_mem`: Budaghyan–Helleseth–Kaleyski Lemma 1.
* `FiniteField.Williams.roots_X_pow_three_add_X_add_C_eq_zero_iff`,
  `FiniteField.Williams.roots_X_pow_three_add_X_add_C_card_eq_three_iff`,
  `FiniteField.Williams.roots_X_pow_three_add_X_add_C_card_eq_one_iff`: Williams's cubic root
  classification over even-degree binary finite fields, plus `Nat.card` variants and witnesses on
  `GaloisField 2 2` and `GaloisField 2 4`.

## References

* Lijing Zheng, Haibin Kan, Yanjun Li, Jie Peng, Deng Tang, *Constructing new APN functions
  through relative trace functions*, arXiv:2101.11535 (2021) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace FiniteField

/-! ### 1. Cubes in Monoids and Characteristic-2 Finite Fields -/

section Cubes

/-- An element `x` of a monoid `F` is a cube (`IsCube x`) if `y ^ 3 = x` for some `y : F`. -/
@[expose]
def IsCube {F : Type*} [Monoid F] (x : F) : Prop :=
  ∃ y : F, y ^ 3 = x

/-- Definitional characterization of `FiniteField.IsCube`. -/
theorem isCube_def {F : Type*} [Monoid F] (x : F) :
    IsCube x ↔ ∃ y : F, y ^ 3 = x :=
  Iff.rfl

/-- Characterization of `FiniteField.IsCube` as existence of a cube root. -/
theorem isCube_iff {F : Type*} [Monoid F] {x : F} :
    IsCube x ↔ ∃ y : F, y ^ 3 = x :=
  Iff.rfl

/-- Extract a cube root witness from `IsCube x`. -/
alias ⟨IsCube.exists_pow_three, _⟩ := isCube_iff

/-- Zero is a cube in any monoid with zero. -/
theorem IsCube.zero {F : Type*} [MonoidWithZero F] : IsCube (0 : F) :=
  ⟨0, zero_pow (by decide : 3 ≠ 0)⟩

/-- One is a cube in any monoid. -/
theorem IsCube.one {F : Type*} [Monoid F] : IsCube (1 : F) :=
  ⟨1, one_pow 3⟩

/-- Products of cubes are cubes in a commutative monoid. -/
theorem IsCube.mul {F : Type*} [CommMonoid F] {x y : F}
    (hx : IsCube x) (hy : IsCube y) : IsCube (x * y) := by
  obtain ⟨a, ha⟩ := isCube_iff.mp hx
  obtain ⟨b, hb⟩ := isCube_iff.mp hy
  exact ⟨a * b, by rw [mul_pow, ha, hb]⟩

/-- The inverse of a cube is a cube in a division monoid. -/
theorem IsCube.inv {F : Type*} [DivisionMonoid F] {x : F} (hx : IsCube x) :
    IsCube x⁻¹ := by
  obtain ⟨y, hy⟩ := isCube_iff.mp hx
  exact ⟨y⁻¹, by rw [inv_pow, hy]⟩

/-- An element `x⁻¹` is a cube iff `x` is a cube in a division monoid. -/
theorem isCube_inv {F : Type*} [DivisionMonoid F] {x : F} :
    IsCube x⁻¹ ↔ IsCube x :=
  ⟨fun h ↦ by simpa only [inv_inv] using h.inv, IsCube.inv⟩

/-- Quotients of cubes are cubes in a commutative division monoid. -/
theorem IsCube.div {F : Type*} [DivisionCommMonoid F] {x y : F}
    (hx : IsCube x) (hy : IsCube y) : IsCube (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- Any natural power of a cube is a cube. -/
theorem IsCube.pow {F : Type*} [Monoid F] {x : F} (hx : IsCube x) (n : ℕ) :
    IsCube (x ^ n) := by
  obtain ⟨y, hy⟩ := isCube_iff.mp hx
  exact ⟨y ^ n, by rw [pow_right_comm, hy]⟩

/-- Monoid homomorphisms preserve `IsCube`. -/
theorem IsCube.map {F G M : Type*} [Monoid F] [Monoid G]
    [FunLike M F G] [MonoidHomClass M F G] (f : M) {x : F} (hx : IsCube x) :
    IsCube (f x) := by
  obtain ⟨y, hy⟩ := isCube_iff.mp hx
  exact ⟨f y, by rw [← map_pow, hy]⟩

/-- In a commutative group with zero, `x ^ 2` is a cube if and only if `x` is a cube. -/
theorem isCube_sq_iff {F : Type*} [CommGroupWithZero F] (x : F) :
    IsCube (x ^ 2) ↔ IsCube x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow 2⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact IsCube.zero
  · obtain ⟨y, hy⟩ := isCube_iff.mp h
    refine ⟨y ^ 2 / x, ?_⟩
    have h4 : (y ^ 2) ^ 3 = x ^ 4 := by rw [pow_right_comm, hy, ← pow_mul]
    rw [div_pow, h4, div_eq_iff (pow_ne_zero 3 hx), ← pow_succ']

/-- In a commutative group with zero, `x ^ (2 ^ k)` is a cube if and only if `x` is a cube. -/
theorem isCube_pow_two_pow_iff {F : Type*} [CommGroupWithZero F] (x : F) (k : ℕ) :
    IsCube (x ^ 2 ^ k) ↔ IsCube x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, isCube_sq_iff, ih]

private lemma two_pow_odd_mod_three {k : ℕ} : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [mul_add, mul_one, add_right_comm, pow_add, pow_two]
    omega

private lemma coprime_three_two_pow_sub_one_of_odd {m : ℕ} (hm : Odd m) :
    Nat.Coprime 3 (2 ^ m - 1) := by
  rcases hm with ⟨k, rfl⟩
  set n := 2 ^ (2 * k + 1)
  have hmod : n % 3 = 2 := two_pow_odd_mod_three
  have hge : 2 ≤ n := Nat.le_self_pow (by omega) 2
  refine Nat.prime_three.coprime_iff_not_dvd.mpr ?_
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

/-- Over a finite field `K` of cardinality `2 ^ m` with `m` odd, every element is a cube. -/
theorem isCube_of_natCard_eq_two_pow_odd {K : Type*} [Field K]
    {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m) (x : K) : IsCube x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact IsCube.zero
  · have hcop : Nat.Coprime 3 (Nat.card Kˣ) := by
      rw [Nat.card_units, hK]
      exact coprime_three_two_pow_sub_one_of_odd hm
    let u : Kˣ := Units.mk0 x hx
    have hcard : u ^ Nat.card Kˣ = 1 := pow_card_eq_one'
    set a : ℤ := Nat.gcdA 3 (Nat.card Kˣ)
    set b : ℤ := Nat.gcdB 3 (Nat.card Kˣ)
    have hbez : (1 : ℤ) = (3 : ℤ) * a + (Nat.card Kˣ : ℤ) * b := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab 3 (Nat.card Kˣ)
    have hu : (u ^ a) ^ 3 = u := by
      have hb : u ^ ((Nat.card Kˣ : ℤ) * b) = 1 := by
        rw [zpow_mul, zpow_natCast, hcard, one_zpow]
      rw [← zpow_natCast (u ^ a) 3, ← zpow_mul, show a * ((3 : ℕ) : ℤ) = 3 * a from mul_comm _ _,
        ← mul_one (u ^ ((3 : ℤ) * a)), ← hb, ← zpow_add, ← hbez, zpow_one]
    refine ⟨((u ^ a : Kˣ) : K), ?_⟩
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_mk0]

/-- If `K` is a finite field of cardinality `2 ^ m` with `m` odd and `E / K` is any field
extension, then `algebraMap K E x` is a cube in `E` for every `x : K`. -/
theorem isCube_algebraMap_of_odd_finrank {K E : Type*} [Field K]
    [Field E] [Algebra K E] {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m) (x : K) :
    IsCube (algebraMap K E x) :=
  (isCube_of_natCard_eq_two_pow_odd hK hm x).map (algebraMap K E)

/-- Sharpness witness: in `GaloisField 2 2` (degree `2`, even), any root of `X ^ 2 + X + 1` is a
non-cube. -/
theorem not_isCube_of_sq_add_self_add_one_eq_zero_galoisField_two_two {ω : GaloisField 2 2}
    (hω : ω ^ 2 + ω + 1 = 0) : ¬ IsCube ω := by
  intro h
  obtain ⟨y, hy⟩ := isCube_iff.mp h
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 3 ≠ 0)] at hy
    rw [← hy] at hω
    simp at hω
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hfc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    decide
  have hy3 : y ^ 3 = 1 := by simpa [hfc] using FiniteField.pow_card_sub_one_eq_one y hy0
  have hne : ω ≠ 1 :=
    ((TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four
      (GaloisField.card 2 2 two_ne_zero)).mp hω).2
  exact hne (hy.symm.trans hy3)

/-- Positive witness: every element of `GaloisField 2 3` (degree `3`, odd) is a cube. -/
theorem isCube_galoisField_two_three (x : GaloisField 2 3) : IsCube x :=
  isCube_of_natCard_eq_two_pow_odd (GaloisField.card 2 3 (by decide)) ⟨1, rfl⟩ x

end Cubes

/-! ### 2. Characteristic-2 Quadratic Extension Polar Decomposition -/

section PolarDecomposition

private lemma pow_natCard_eq_self {K : Type*} [Field K] [Finite K] (x : K) :
    x ^ Nat.card K = x := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

private lemma pow_natCard_sub_one_eq_one {K : Type*} [Field K] [Finite K] {x : K}
    (hx : x ≠ 0) : x ^ (Nat.card K - 1) = 1 := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one x hx

private lemma add_pow_natCard {K E : Type*} [Field K] [Finite K] [CommRing E] [Algebra K E]
    (x y : E) : (x + y) ^ Nat.card K = x ^ Nat.card K + y ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (_root_.FiniteField.frobeniusAlgHom K E) x y

private lemma algebraMap_pow_natCard {K E : Type*} [Field K] [Finite K] [CommRing E]
    [Algebra K E] (x : K) : (algebraMap K E x) ^ Nat.card K = algebraMap K E x := by
  rw [← map_pow, pow_natCard_eq_self]

private lemma charP_two_of_natCard_eq_two_pow {K : Type*} [Field K] [Finite K]
    {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : 0 < m) : CharP K 2 := by
  let _ := Fintype.ofFinite K
  have hfc : Fintype.card K = 2 ^ m := Nat.card_eq_fintype_card.symm.trans hK
  have hring : ringChar K = 2 := by
    by_contra hne
    have hodd := FiniteField.odd_card_of_char_ne_two hne
    have heven : 2 ∣ Fintype.card K := hfc ▸ dvd_pow_self 2 hm.ne'
    obtain ⟨k, hk⟩ := heven
    omega
  exact hring ▸ ringChar.charP K

private lemma algebraMap_norm_eq_pow_natCard_add_one {K E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E] (x : E) :
    algebraMap K E (Algebra.norm K x) = x ^ (Nat.card K + 1) := by
  have _ : Finite E := Module.finite_of_finite K
  rw [FiniteField.algebraMap_norm_eq_pow_sum, Algebra.IsQuadraticExtension.finrank_eq_two K E,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

/-- In a finite field `K` of characteristic `2`, `Nat.card K - 1` and `Nat.card K + 1` are
coprime. -/
theorem coprime_natCard_sub_one_add_one {K : Type*} [Field K] [Finite K] [CharP K 2] :
    Nat.Coprime (Nat.card K - 1) (Nat.card K + 1) := by
  let _ := Fintype.ofFinite K
  have heven : Fintype.card K % 2 = 0 :=
    FiniteField.even_card_of_char_two (ringChar.eq_iff.mpr inferInstance)
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  rw [← Nat.card_eq_fintype_card] at heven
  refine Nat.coprime_of_dvd fun p hp hd1 hd2 ↦ ?_
  have hd_sub : p ∣ Nat.card K + 1 - (Nat.card K - 1) := Nat.dvd_sub hd2 hd1
  have hdiff : Nat.card K + 1 - (Nat.card K - 1) = 2 := by omega
  rw [hdiff] at hd_sub
  have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd_sub |>.resolve_left hp.ne_one
  subst hp2
  omega

private lemma eq_one_of_pow_natCard_add_one_eq_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    {c : K} (hc0 : c ≠ 0) (hc : c ^ (Nat.card K + 1) = 1) : c = 1 := by
  let cu : Kˣ := Units.mk0 c hc0
  have hu_sub : cu ^ (Nat.card K - 1) = 1 :=
    Units.ext (by simpa [cu] using pow_natCard_sub_one_eq_one hc0)
  have hu_add : cu ^ (Nat.card K + 1) = 1 := Units.ext (by simpa [cu] using hc)
  have hord : orderOf cu = 1 := by
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_sub) (orderOf_dvd_of_pow_eq_one hu_add)
    rw [(coprime_natCard_sub_one_add_one (K := K)).gcd_eq_one] at hd
    exact Nat.dvd_one.mp hd
  simpa [cu] using congrArg Units.val (orderOf_eq_one_iff.mp hord)

/-- **Polar decomposition in characteristic-2 quadratic extensions**: for any nonzero `c : E` in a
quadratic extension `E / K` of characteristic-`2` finite fields (`q = Nat.card K`), there exist
`v : K` (`v ≠ 0`) and `k : E` with `k ^ (q + 1) = 1` such that `c = algebraMap K E v * k`. -/
theorem exists_mul_relNorm_one_of_ne_zero (K : Type*) {E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E] [CharP E 2]
    {c : E} (hc : c ≠ 0) :
    ∃ (v : K) (k : E), v ≠ 0 ∧ k ^ (Nat.card K + 1) = 1 ∧ c = algebraMap K E v * k := by
  have : CharP K 2 := RingHom.charP (algebraMap K E) (algebraMap K E).injective 2
  let _ := Fintype.ofFinite K
  have hq_even : Nat.card K % 2 = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.even_card_of_char_two (ringChar.eq_iff.mpr this)
  have hq_half : 2 * (Nat.card K / 2) = Nat.card K := by omega
  have _ : Module.Finite K E :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two K E)
  let n : K := Algebra.norm K c
  let v : K := n ^ (Nat.card K / 2)
  have hv0 : v ≠ 0 := pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hc)
  have hv_sq : v ^ 2 = n := by
    dsimp only [v]
    rw [← pow_mul, mul_comm, hq_half, pow_natCard_eq_self]
  have hv_pow : v ^ (Nat.card K + 1) = n := by
    rw [pow_succ, pow_natCard_eq_self, ← pow_two, hv_sq]
  have hmap_v0 : algebraMap K E v ≠ 0 :=
    (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hv0
  refine ⟨v, c / algebraMap K E v, hv0, ?_, (mul_div_cancel₀ c hmap_v0).symm⟩
  rw [div_pow, ← map_pow, hv_pow, algebraMap_norm_eq_pow_natCard_add_one c]
  exact div_self (pow_ne_zero _ hc)

/-- **Uniqueness of polar decomposition**: if `algebraMap K E v₁ * k₁ = algebraMap K E v₂ * k₂`
with `v₁ ≠ 0` and `k₁ ^ (q + 1) = k₂ ^ (q + 1) = 1`, then `v₁ = v₂` and `k₁ = k₂`. -/
theorem eq_of_mul_relNorm_one_eq {K E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] [CharP E 2] {v₁ v₂ : K} {k₁ k₂ : E} (hv₁ : v₁ ≠ 0)
    (hk₁ : k₁ ^ (Nat.card K + 1) = 1) (hk₂ : k₂ ^ (Nat.card K + 1) = 1)
    (heq : algebraMap K E v₁ * k₁ = algebraMap K E v₂ * k₂) :
    v₁ = v₂ ∧ k₁ = k₂ := by
  have : CharP K 2 := RingHom.charP (algebraMap K E) (algebraMap K E).injective 2
  have hk₁0 : k₁ ≠ 0 := fun h ↦ by
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hk₁; exact zero_ne_one hk₁
  have hk₂0 : k₂ ≠ 0 := fun h ↦ by
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hk₂; exact zero_ne_one hk₂
  have hv₂ : v₂ ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at heq
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hv₁) hk₁0 heq
  let w : K := v₁ / v₂
  have hw0 : w ≠ 0 := div_ne_zero hv₁ hv₂
  have hw_eq : algebraMap K E w = k₂ / k₁ := by
    rw [map_div₀]
    exact (div_eq_div_iff
      ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hv₂) hk₁0).mpr
      (by linear_combination heq)
  have hw_add : w ^ (Nat.card K + 1) = 1 := by
    apply (algebraMap K E).injective
    rw [map_pow, map_one, hw_eq, div_pow, hk₂, hk₁, div_one]
  have hw1 : w = 1 := eq_one_of_pow_natCard_add_one_eq_one hw0 hw_add
  have hu1 : k₂ / k₁ = 1 := by rw [← hw_eq, hw1, map_one]
  exact ⟨(div_eq_one_iff_eq hv₂).mp hw1, ((div_eq_one_iff_eq hk₁0).mp hu1).symm⟩

/-- **Polar cube criterion**: in a quadratic extension `E / K` where `Nat.card K = 2 ^ m` with
`Odd m`, if `c = algebraMap K E v * k` with `v ≠ 0` and `k ^ (Nat.card K + 1) = 1`, then
`IsCube c` holds if and only if `k` has a cube root in the norm-one subgroup `{u : E |
u ^ (Nat.card K + 1) = 1}`. -/
theorem isCube_iff_of_mul_relNorm_one (K : Type*) {E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m)
    {c : E} {v : K} {k : E} (hv : v ≠ 0) (hk : k ^ (Nat.card K + 1) = 1)
    (hc : c = algebraMap K E v * k) :
    IsCube c ↔ ∃ u : E, u ^ (Nat.card K + 1) = 1 ∧ u ^ 3 = k := by
  have : CharP K 2 := charP_two_of_natCard_eq_two_pow hK hm.pos
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  refine ⟨fun hcube ↦ ?_, fun ⟨u, _, hu3⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := isCube_iff.mp hcube
    have hk0 : k ≠ 0 := fun h ↦ by
      rw [h, zero_pow (Nat.succ_ne_zero _)] at hk; exact zero_ne_one hk
    have hc0 : c ≠ 0 := hc ▸ mul_ne_zero
      ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hv) hk0
    have hy0 : y ≠ 0 := fun h ↦ hc0 (by rw [← hy, h, zero_pow (by decide : 3 ≠ 0)])
    obtain ⟨w, u, _, hu_pow, hy_eq⟩ := exists_mul_relNorm_one_of_ne_zero K hy0
    have hcube_eq : algebraMap K E v * k = algebraMap K E (w ^ 3) * u ^ 3 := by
      rw [← hc, ← hy, hy_eq, mul_pow, map_pow]
    have hu3_pow : (u ^ 3) ^ (Nat.card K + 1) = 1 := by
      rw [pow_right_comm, hu_pow, one_pow]
    exact ⟨u, hu_pow, (eq_of_mul_relNorm_one_eq hv hk hu3_pow hcube_eq).2.symm⟩
  · rw [hc]
    exact (isCube_algebraMap_of_odd_finrank hK hm v).mul ⟨u, hu3⟩

/-- Specialization of `FiniteField.isCube_iff_of_mul_relNorm_one` to an element `k` of norm `1`. -/
theorem isCube_iff_of_relNorm_one (K : Type*) {E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m)
    {k : E} (hk : k ^ (Nat.card K + 1) = 1) :
    IsCube k ↔ ∃ u : E, u ^ (Nat.card K + 1) = 1 ∧ u ^ 3 = k :=
  isCube_iff_of_mul_relNorm_one K hK hm one_ne_zero hk (by rw [map_one, one_mul])

/-- Involution form of polar decomposition: for a quadratic involution `σ` on a characteristic-`2`
finite field `E`, every nonzero `c : E` factors as `(v : E) * k` with `v` in the fixed subfield
`σ.eqLocusField (RingHom.id E)` (`v ≠ 0`) and `σ.relNorm hσ.involutive k = 1`. -/
theorem IsQuadraticInvolution.exists_mul_relNorm_one_of_ne_zero {E : Type*} [Field E] [Finite E]
    [CharP E 2] {σ : E →+* E} [hσ : IsQuadraticInvolution σ] {c : E} (hc : c ≠ 0) :
    ∃ (v : σ.eqLocusField (RingHom.id E)) (k : E),
      v ≠ 0 ∧ σ.relNorm hσ.involutive k = 1 ∧ c = (v : E) * k := by
  let _ : Algebra.IsQuadraticExtension (σ.eqLocusField (RingHom.id E)) E :=
    hσ.isQuadraticExtension_eqLocusField
  obtain ⟨v, k, hv0, hk_pow, hck⟩ :=
    FiniteField.exists_mul_relNorm_one_of_ne_zero (σ.eqLocusField (RingHom.id E)) hc
  refine ⟨v, k, hv0, ?_, hck⟩
  rw [RingHom.relNorm_eq_algebraNorm hσ.involutive hσ.ne_id]
  apply (algebraMap (σ.eqLocusField (RingHom.id E)) E).injective
  rw [map_one, algebraMap_norm_eq_pow_natCard_add_one, hk_pow]

end PolarDecomposition

/-! ### 3. Kim–Mesnager (2020) Theorem 7 -/

section KimMesnager

private lemma add_inv_pow_three_add_self {E : Type*} [Field E] [CharP E 2]
    {u : E} (hu : u ≠ 0) :
    (u + u⁻¹) ^ 3 + (u + u⁻¹) = u ^ 3 + (u⁻¹) ^ 3 := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  linear_combination 3 * (u + u⁻¹) * huu + 2 * (u + u⁻¹) * h2

/-- Norm-one cube-root criterion of Kim and Mesnager: in a quadratic extension `E / K` of
characteristic-`2` finite fields (`q = Nat.card K`), if `k : E` satisfies `k ^ (q + 1) = 1`,
`k ≠ 1`, and `k + k⁻¹ = algebraMap K E (v + v ^ 3)` for some `v : K`, then `k` has a cube root
`u : E` satisfying `u ^ (q + 1) = 1`. -/
theorem kimMesnager_exists_relNorm_one_cube_of_inv_add_self (K : Type*) {E : Type*}
    [Field K] [Finite K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E] [CharP E 2]
    {k : E} (hk : k ^ (Nat.card K + 1) = 1) (hk_ne : k ≠ 1)
    (hv : ∃ v : K, k + k⁻¹ = algebraMap K E (v + v ^ 3)) :
    ∃ u : E, u ^ (Nat.card K + 1) = 1 ∧ u ^ 3 = k := by
  have : CharP K 2 := RingHom.charP (algebraMap K E) (algebraMap K E).injective 2
  obtain ⟨v, hv_eq⟩ := hv
  obtain ⟨u, hu_quad⟩ := TauCeti.exists_mul_self_eq_of_finite (F := K) E v 1
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul, mul_zero, map_one, zero_sub] at hu_quad
    exact one_ne_zero (neg_eq_zero.mp hu_quad.symm)
  have hu_inv : u + u⁻¹ = algebraMap K E v := by
    apply mul_left_cancel₀ hu0
    have h2 : (-1 : E) = 1 := CharTwo.neg_one_eq_one
    rw [map_one, sub_eq_add_neg, h2] at hu_quad
    calc u * (u + u⁻¹) = u * u + u * u⁻¹ := mul_add u u u⁻¹
      _ = (algebraMap K E v * u + 1) + 1 := by rw [hu_quad, mul_inv_cancel₀ hu0]
      _ = algebraMap K E v * u + (2 : E) := by ring
      _ = u * algebraMap K E v := by rw [CharTwo.two_eq_zero, add_zero, mul_comm]
  have hsum : u ^ 3 + (u⁻¹) ^ 3 = k + k⁻¹ := by
    rw [← add_inv_pow_three_add_self hu0, hu_inv, ← map_pow, add_comm, ← map_add, hv_eq]
  have hk0 : k ≠ 0 := fun h ↦ by
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hk; exact zero_ne_one hk
  have hfac : (k + u ^ 3) * (k + (u⁻¹) ^ 3) = 0 := by
    have hmul : u ^ 3 * (u⁻¹) ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
    calc (k + u ^ 3) * (k + (u⁻¹) ^ 3)
        = k * (u ^ 3 + (u⁻¹) ^ 3) + u ^ 3 * (u⁻¹) ^ 3 + k ^ 2 := by ring
      _ = k * (k + k⁻¹) + 1 + k ^ 2 := by rw [hsum, hmul]
      _ = (k ^ 2 + 1) * (2 : E) := by rw [mul_add, mul_inv_cancel₀ hk0]; ring
      _ = 0 := by rw [CharTwo.two_eq_zero (R := E), mul_zero]
  have hu_not_mem : u ∉ Set.range (algebraMap K E) := by
    rintro ⟨w, rfl⟩
    have hk_mem : k ∈ Set.range (algebraMap K E) := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact ⟨w ^ 3, by rw [map_pow, ← CharTwo.add_eq_zero.mp h]⟩
      · exact ⟨(w⁻¹) ^ 3, by rw [map_pow, map_inv₀, ← CharTwo.add_eq_zero.mp h]⟩
    obtain ⟨c, rfl⟩ := hk_mem
    have hc0 : c ≠ 0 := fun h ↦ hk0 (by rw [h, map_zero])
    have hc_add : c ^ (Nat.card K + 1) = 1 := by
      apply (algebraMap K E).injective
      rw [map_pow, map_one, hk]
    exact hk_ne (by rw [eq_one_of_pow_natCard_add_one_eq_one hc0 hc_add, map_one])
  have hnorm : Algebra.norm K u = 1 :=
    TauCeti.Algebra.norm_eq_of_mul_self_eq hu_not_mem hu_quad
  have hu_pow : u ^ (Nat.card K + 1) = 1 := by
    rw [← algebraMap_norm_eq_pow_natCard_add_one u, hnorm, map_one]
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨u, hu_pow, (CharTwo.add_eq_zero.mp h).symm⟩
  · exact ⟨u⁻¹, by rw [inv_pow, hu_pow, inv_one], (CharTwo.add_eq_zero.mp h).symm⟩

/-- Cube criterion of Kim and Mesnager: in a quadratic extension `E / K` of characteristic-`2`
finite fields (`q = Nat.card K`), if `k : E` satisfies `k ^ (q + 1) = 1`, `k ≠ 1`, and
`k + k⁻¹ = algebraMap K E (v + v ^ 3)` for some `v : K`, then `IsCube k`. -/
theorem kimMesnager_isCube_of_inv_add_self (K : Type*) {E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E] [CharP E 2]
    {k : E} (hk : k ^ (Nat.card K + 1) = 1) (hk_ne : k ≠ 1)
    (hv : ∃ v : K, k + k⁻¹ = algebraMap K E (v + v ^ 3)) :
    IsCube k := by
  obtain ⟨u, _, hu3⟩ := kimMesnager_exists_relNorm_one_cube_of_inv_add_self K hk hk_ne hv
  exact ⟨u, hu3⟩

end KimMesnager

/-! ### 4. Budaghyan–Helleseth–Kaleyski (2020) Cube Criterion -/

section BHK

/-- Cube criterion of Budaghyan, Helleseth, and Kaleyski: in a quadratic extension `E / K` where
`Nat.card K = 2 ^ m` with `Odd m` (`q = Nat.card K`), if `x : E` satisfies `x ≠ 0`, `x ≠ 1`, and
`(x ^ q + x ^ 4) / (x + x ^ 2) ∈ Set.range (algebraMap K E)`, then `IsCube (x + x ^ 2)`. -/
theorem bhk_isCube_add_sq_of_div_mem (K : Type*) {E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m)
    {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hmem : (x ^ Nat.card K + x ^ 4) / (x + x ^ 2) ∈ Set.range (algebraMap K E)) :
    IsCube (x + x ^ 2) := by
  have : CharP K 2 := charP_two_of_natCard_eq_two_pow hK hm.pos
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  have _ : Finite E := Module.finite_of_finite K
  let q := Nat.card K
  let c : E := x + x ^ 2
  have hc0 : c ≠ 0 := by
    intro h
    have hfac : x * (x + 1) = 0 := by dsimp only [c] at h; linear_combination h
    rcases mul_eq_zero.mp hfac with rfl | h1
    · exact hx0 rfl
    · exact hx1 (CharTwo.add_eq_zero.mp h1)
  by_cases hc_mem : c ∈ Set.range (algebraMap K E)
  · obtain ⟨v, hv⟩ := hc_mem
    change IsCube c
    rw [← hv]
    exact isCube_algebraMap_of_odd_finrank hK hm v
  · let h : E := x + x ^ q
    have h_pow_q : h ^ q = h := by
      dsimp only [h]
      rw [add_pow_natCard,
        TauCeti.FiniteField.pow_natCard_pow_natCard
          (Algebra.IsQuadraticExtension.finrank_eq_two K E).le x, add_comm]
    have hh_sq : h + h ^ 2 = c + c ^ q := by
      dsimp only [h, c]
      rw [CharTwo.add_sq, add_pow_natCard, ← pow_mul, ← pow_mul, mul_comm 2 q]
      ring
    have hnum : x ^ q + x ^ 4 = h + c + c ^ 2 := by
      dsimp only [h, c]
      rw [CharTwo.add_sq, ← pow_mul]
      linear_combination -(x + x ^ 2) * CharTwo.two_eq_zero (R := E)
    let w : E := (x ^ q + x ^ 4) / c
    have hw_q : w ^ q = w :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap w).mpr hmem
    have hwcq : w ^ q = (h + c ^ q + (c ^ q) ^ 2) / c ^ q := by
      dsimp only [w]
      rw [hnum, div_pow, add_pow_natCard, add_pow_natCard, h_pow_q, ← pow_mul, ← pow_mul,
        mul_comm 2 q]
    have hcross : (h + c + c ^ 2) * c ^ q = (h + c ^ q + (c ^ q) ^ 2) * c := by
      have heq : (h + c + c ^ 2) / c = (h + c ^ q + (c ^ q) ^ 2) / c ^ q := by
        calc (h + c + c ^ 2) / c = w := by dsimp only [w]; rw [hnum]
          _ = w ^ q := hw_q.symm
          _ = (h + c ^ q + (c ^ q) ^ 2) / c ^ q := hwcq
      exact (div_eq_div_iff hc0 (pow_ne_zero _ hc0)).mp heq
    have hfac : (h + c * c ^ q) * (c + c ^ q) = 0 := by
      linear_combination hcross + (h * c + c * (c ^ q) ^ 2) * CharTwo.two_eq_zero (R := E)
    have hne : c + c ^ q ≠ 0 := fun h0 ↦ hc_mem
      ((TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap c).mp
        (CharTwo.add_eq_zero.mp h0).symm)
    have hceq : c + c ^ q = c * c ^ q + (c * c ^ q) ^ 2 := by
      rw [← CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne), hh_sq]
    obtain ⟨v, k, hv0, hk_pow, hck⟩ := exists_mul_relNorm_one_of_ne_zero K hc0
    have hk0 : k ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (Nat.succ_ne_zero _)] at hk_pow; exact zero_ne_one hk_pow
    have hkq : k ^ q = k⁻¹ := by
      apply mul_right_cancel₀ hk0
      rw [← pow_succ, hk_pow, inv_mul_cancel₀ hk0]
    have hcq : c ^ q = algebraMap K E v * k⁻¹ := by
      rw [hck, mul_pow, algebraMap_pow_natCard, hkq]
    have hccq : c * c ^ q = algebraMap K E (v ^ 2) := by
      calc c * c ^ q = (algebraMap K E v * k) * (algebraMap K E v * k⁻¹) := by rw [hcq, hck]
        _ = algebraMap K E (v ^ 2) * (k * k⁻¹) := by rw [map_pow]; ring
        _ = algebraMap K E (v ^ 2) := by rw [mul_inv_cancel₀ hk0, mul_one]
    have hk_sum : k + k⁻¹ = algebraMap K E (v + v ^ 3) := by
      apply mul_left_cancel₀ ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hv0)
      calc algebraMap K E v * (k + k⁻¹) = c + c ^ q := by rw [hcq, hck]; ring
        _ = algebraMap K E (v ^ 2) + (algebraMap K E (v ^ 2)) ^ 2 := by rw [hceq, hccq]
        _ = algebraMap K E v * algebraMap K E (v + v ^ 3) := by
          simp only [map_add, map_pow]; ring
    have hk_ne : k ≠ 1 := by
      rintro rfl
      rw [mul_one] at hck
      exact hc_mem ⟨v, hck.symm⟩
    obtain ⟨u, hu_pow, hu3⟩ :=
      kimMesnager_exists_relNorm_one_cube_of_inv_add_self K hk_pow hk_ne ⟨v, hk_sum⟩
    exact (isCube_iff_of_mul_relNorm_one K hK hm hv0 hk_pow hck).mpr ⟨u, hu_pow, hu3⟩

end BHK

/-! ### 5. Williams (1975) Cubic Root Classification -/

namespace Williams

private lemma separable_X_pow_three_add_X_add_C {F : Type*} [Field F] [CharP F 2]
    {a : F} (ha : a ≠ 0) : Separable (X ^ 3 + X + C a : F[X]) := by
  refine ⟨C a⁻¹, C a⁻¹ * X, ?_⟩
  have hderiv : derivative (X ^ 3 + X + C a : F[X]) = X ^ 2 + 1 := by
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_X, derivative_C, add_zero]
    have h3 : ((3 : ℕ) : F) = 1 := by
      rw [Nat.cast_ofNat]
      linear_combination CharTwo.two_eq_zero (R := F)
    rw [h3, map_one, one_mul]
  have h2 : (2 : F[X]) = 0 := by
    rw [← map_ofNat C 2, CharTwo.two_eq_zero (R := F), map_zero]
  rw [hderiv]
  calc C a⁻¹ * (X ^ 3 + X + C a) + C a⁻¹ * X * (X ^ 2 + 1)
      = C (a⁻¹ * a) + C a⁻¹ * (2 * X ^ 3 + 2 * X) := by rw [map_mul]; ring
    _ = 1 := by rw [h2, zero_mul, zero_mul, add_zero, mul_zero, add_zero, inv_mul_cancel₀ ha,
        map_one]

private lemma trace_inv_sq_eq_zero_iff_exists_sq_add_mul_add_one_eq_zero
    {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    {a : F} (ha : a ≠ 0) :
    Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0 ↔ ∃ t₁ : F, t₁ ^ 2 + a * t₁ + 1 = 0 := by
  rw [FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub, Nat.card_zmod]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨a * y, ?_⟩
    rw [CharTwo.sub_eq_add] at hy
    calc (a * y) ^ 2 + a * (a * y) + 1 = a ^ 2 * (y ^ 2 + y) + 1 := by ring
      _ = (a * a⁻¹) ^ 2 + 1 := by rw [hy]; ring
      _ = 0 := by rw [mul_inv_cancel₀ ha, one_pow]; exact CharTwo.add_self_eq_zero 1
  · rintro ⟨t, ht⟩
    refine ⟨t / a, ?_⟩
    rw [CharTwo.sub_eq_add, div_pow]
    field_simp [ha]
    linear_combination ht - CharTwo.two_eq_zero (R := F)

private lemma sq_add_mul_add_one_eq_zero_iff_eq_or_eq_inv {F : Type*} [Field F] [CharP F 2]
    {a t₁ t₂ : F} (ht₁ : t₁ ^ 2 + a * t₁ + 1 = 0) :
    t₂ ^ 2 + a * t₂ + 1 = 0 ↔ t₂ = t₁ ∨ t₂ = t₁⁻¹ := by
  have ht₁0 : t₁ ≠ 0 := by rintro rfl; simp at ht₁
  have hsum : t₁ + t₁⁻¹ = a := by
    apply mul_left_cancel₀ ht₁0
    rw [mul_add, mul_inv_cancel₀ ht₁0]
    exact CharTwo.add_eq_zero.mp (by linear_combination ht₁)
  have hfac : t₂ ^ 2 + a * t₂ + 1 = (t₂ + t₁) * (t₂ + t₁⁻¹) := by
    linear_combination -t₂ * hsum - mul_inv_cancel₀ ht₁0
  rw [hfac, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero]

private lemma exists_sq_add_self_add_one_eq_zero_of_even_finrank {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) :
    ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
  have hdvd : 2 ∣ Module.finrank (ZMod 2) F := even_iff_two_dvd.mp heven
  have hcard4 : Nat.card (IntermediateField.frobeniusPow (ZMod 2) F 2) = 4 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]
    decide
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard4
  exact ⟨(ω : F), by exact_mod_cast hω⟩

private lemma card_roots_eq_three_and_mem_of_charTwo {L : Type*} [Field L] [CharP L 2]
    {ω u : L} (hω : ω ^ 2 + ω + 1 = 0) (hu0 : u ≠ 0) (hu6 : (u ^ 3) ^ 2 ≠ 1) :
    let r₀ := u + u⁻¹
    let r₁ := ω * u + (ω * u)⁻¹
    let r₂ := ω ^ 2 * u + (ω ^ 2 * u)⁻¹
    let f : L[X] := X ^ 3 + X + C (u ^ 3 + (u ^ 3)⁻¹)
    r₁ ≠ r₂ ∧ f.IsRoot r₀ ∧ f.roots.card = 3 ∧ f.roots.Nodup ∧
      ∀ x : L, f.IsRoot x → x = r₀ ∨ x = r₁ ∨ x = r₂ := by
  intro r₀ r₁ r₂ f
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hω1 : ω ≠ 1 := by
    rintro rfl
    exact one_ne_zero (by linear_combination hω - CharTwo.two_eq_zero (R := L))
  have is_root : ∀ c : L, c ^ 3 = 1 → f.IsRoot (c * u + (c * u)⁻¹) := by
    intro c hc
    have hc0 : c ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide : 3 ≠ 0)] at hc; exact zero_ne_one hc
    rw [IsRoot.def]
    simp only [f, eval_add, eval_pow, eval_X, eval_C]
    calc (c * u + (c * u)⁻¹) ^ 3 + (c * u + (c * u)⁻¹) + (u ^ 3 + (u ^ 3)⁻¹)
        = (c * u) ^ 3 + ((c * u)⁻¹) ^ 3 + (u ^ 3 + (u ^ 3)⁻¹) := by
            rw [add_inv_pow_three_add_self (mul_ne_zero hc0 hu0)]
      _ = (u ^ 3 + (u ^ 3)⁻¹) + (u ^ 3 + (u ^ 3)⁻¹) := by
            rw [mul_pow, hc, one_mul, mul_inv, mul_pow, inv_pow, hc, inv_one, one_mul, inv_pow]
      _ = 0 := CharTwo.add_self_eq_zero _
  have hr₀ : f.IsRoot r₀ := by simpa [r₀] using is_root 1 (one_pow 3)
  have hr₁ : f.IsRoot r₁ := is_root ω hω3
  have hr₂ : f.IsRoot r₂ := is_root (ω ^ 2) (by rw [pow_right_comm, hω3, one_pow])
  have h_distinct : ∀ {c₁ c₂ : L}, c₁ ^ 3 = 1 → c₂ ^ 3 = 1 → c₁ ≠ c₂ →
      c₁ * u + (c₁ * u)⁻¹ ≠ c₂ * u + (c₂ * u)⁻¹ := by
    intro c₁ c₂ hc₁ hc₂ hne heq
    have hc₁0 : c₁ ≠ 0 :=
      fun h ↦ by rw [h, zero_pow (by decide : 3 ≠ 0)] at hc₁; exact zero_ne_one hc₁
    have hc₂0 : c₂ ≠ 0 :=
      fun h ↦ by rw [h, zero_pow (by decide : 3 ≠ 0)] at hc₂; exact zero_ne_one hc₂
    have hy0 : c₁ * u ≠ 0 := mul_ne_zero hc₁0 hu0
    have hz0 : c₂ * u ≠ 0 := mul_ne_zero hc₂0 hu0
    have hprod : (c₁ * u + c₂ * u) * (c₁ * u * (c₂ * u) + 1) = 0 := by
      have hmul := congrArg (fun t ↦ c₁ * u * (c₂ * u) * t) (CharTwo.add_eq_zero.mpr heq)
      simp only [mul_zero] at hmul
      calc (c₁ * u + c₂ * u) * (c₁ * u * (c₂ * u) + 1)
          = c₁ * u * (c₂ * u) * ((c₁ * u + (c₁ * u)⁻¹) + (c₂ * u + (c₂ * u)⁻¹)) := by
              field_simp [hy0, hz0]; ring
        _ = 0 := hmul
    rcases mul_eq_zero.mp hprod with h | h
    · exact hne (mul_right_cancel₀ hu0 (CharTwo.add_eq_zero.mp h))
    · have hu_sq : c₁ * c₂ * u ^ 2 = 1 := CharTwo.add_eq_zero.mp (by linear_combination h)
      have hcube : (c₁ * c₂ * u ^ 2) ^ 3 = 1 := by rw [hu_sq, one_pow]
      rw [mul_pow, mul_pow, hc₁, hc₂, one_mul, one_mul, pow_right_comm] at hcube
      exact hu6 hcube
  have hω_ne : ω ≠ ω ^ 2 := fun h ↦
    hω1 (mul_left_cancel₀ hω0 (by rw [← pow_two, ← h, mul_one]))
  have h1ω2 : (1 : L) ≠ ω ^ 2 := fun h ↦
    hω0 (by linear_combination hω + h - CharTwo.two_eq_zero (R := L))
  have h01 : r₀ ≠ r₁ := by simpa [r₀, r₁] using h_distinct (one_pow 3) hω3 hω1.symm
  have h02 : r₀ ≠ r₂ := by
    simpa [r₀, r₂] using h_distinct (one_pow 3) (by rw [pow_right_comm, hω3, one_pow]) h1ω2
  have h12 : r₁ ≠ r₂ := h_distinct hω3 (by rw [pow_right_comm, hω3, one_pow]) hω_ne
  have ha0 : u ^ 3 + (u ^ 3)⁻¹ ≠ 0 := by
    intro h
    have h1 := CharTwo.add_eq_zero.mp h
    exact hu6 (by rw [pow_two]; nth_rw 2 [h1]; exact mul_inv_cancel₀ (pow_ne_zero 3 hu0))
  have hsep : f.Separable := separable_X_pow_three_add_X_add_C ha0
  have hnodup : f.roots.Nodup := nodup_roots hsep
  have hf0 : f ≠ 0 := hsep.ne_zero
  have hdeg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  classical
  let s : Finset L := {r₀, r₁, r₂}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  have hs_sub : s ⊆ f.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hf0]
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hs_eq : f.roots.toFinset = s := by
    refine (Finset.eq_of_subset_of_card_le hs_sub ?_).symm
    rw [hs_card]
    exact (Multiset.toFinset_card_le _).trans (hdeg ▸ Polynomial.card_roots' f)
  have hcard : f.roots.card = 3 := by
    rw [← Multiset.toFinset_card_of_nodup hnodup, hs_eq, hs_card]
  have hmem : ∀ x : L, f.IsRoot x → x = r₀ ∨ x = r₁ ∨ x = r₂ := fun x hx ↦ by
    have hx_mem : x ∈ f.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hf0).mpr hx)
    rw [hs_eq] at hx_mem
    simpa [s] using hx_mem
  exact ⟨h12, hr₀, hcard, hnodup, hmem⟩

private lemma card_roots_eq_three_of_isCube {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    {a t₁ : F} (ha : a ≠ 0) (ht₁ : t₁ ^ 2 + a * t₁ + 1 = 0) (hcube : IsCube t₁) :
    (X ^ 3 + X + C a : F[X]).roots.card = 3 ∧
      (X ^ 3 + X + C a : F[X]).roots.Nodup := by
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_even_finrank heven
  obtain ⟨u, hu3⟩ := isCube_iff.mp hcube
  have ht₁0 : t₁ ≠ 0 := by rintro rfl; simp at ht₁
  have hu0 : u ≠ 0 := fun h ↦ ht₁0 (by rw [← hu3, h, zero_pow (by decide : 3 ≠ 0)])
  have hsum : u ^ 3 + (u ^ 3)⁻¹ = a := by
    rw [hu3]
    apply mul_left_cancel₀ ht₁0
    rw [mul_add, mul_inv_cancel₀ ht₁0]
    exact CharTwo.add_eq_zero.mp (by linear_combination ht₁)
  have hu6 : (u ^ 3) ^ 2 ≠ 1 := by
    rw [hu3]
    intro h1
    have ht₁1 : t₁ = 1 := CharTwo.sq_inj.mp (by simpa using h1)
    rw [ht₁1, one_pow, mul_one] at ht₁
    exact ha (by linear_combination ht₁ - CharTwo.two_eq_zero (R := F))
  have hres := card_roots_eq_three_and_mem_of_charTwo hω hu0 hu6
  rw [hsum] at hres
  exact ⟨hres.2.2.1, hres.2.2.2.1⟩

private lemma isCube_of_isRoot_of_sq_add_mul_add_one_eq_zero {F : Type*} [Field F]
    [Finite F] [CharP F 2] {a t₁ x : F} (ha : a ≠ 0)
    (ht₁ : t₁ ^ 2 + a * t₁ + 1 = 0)
    (hx : (X ^ 3 + X + C a : F[X]).IsRoot x) :
    IsCube t₁ := by
  classical
  let g : F[X] := X ^ 2 + C x * X + 1
  let E := g.SplittingField
  have hdeg : (g.map (algebraMap F E)).natDegree = 2 := by
    dsimp only [g]
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    compute_degree!
  have hsplits := (splits_iff_card_roots.mp (SplittingField.splits g)).trans hdeg
  have hne_empty : (g.map (algebraMap F E)).roots ≠ 0 := fun h ↦ by
    rw [h, Multiset.card_zero] at hsplits; omega
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne_empty
  have hg_ne : g.map (algebraMap F E) ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hdeg; omega
  rw [mem_roots hg_ne, IsRoot.def] at hz
  simp only [g, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one, eval_add, eval_pow, eval_mul, eval_X, eval_C,
    eval_one] at hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hz_sum : z + z⁻¹ = algebraMap F E x := by
    apply mul_left_cancel₀ hz0
    rw [mul_add, mul_inv_cancel₀ hz0]
    exact CharTwo.add_eq_zero.mp (by linear_combination hz)
  have hx_eq : x ^ 3 + x + a = 0 := by simpa [IsRoot.def] using hx
  have hz3_eq : (z ^ 3) ^ 2 + algebraMap F E a * z ^ 3 + 1 = 0 := by
    have hz3_sum : z ^ 3 + (z⁻¹) ^ 3 = algebraMap F E a := by
      rw [← add_inv_pow_three_add_self hz0, hz_sum, ← map_pow, ← map_add]
      exact congrArg (algebraMap F E) (CharTwo.add_eq_zero.mp (by linear_combination hx_eq))
    have hz30 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
    calc (z ^ 3) ^ 2 + algebraMap F E a * z ^ 3 + 1
        = z ^ 3 * (z ^ 3 + (z⁻¹) ^ 3 + algebraMap F E a) := by
          rw [mul_add, mul_add, ← pow_two, inv_pow, mul_inv_cancel₀ hz30]; ring
      _ = 0 := by rw [hz3_sum, CharTwo.add_self_eq_zero, mul_zero]
  have ht₁_map : (algebraMap F E t₁) ^ 2 + algebraMap F E a * algebraMap F E t₁ + 1 = 0 := by
    simpa only [map_add, map_mul, map_pow, map_one, map_zero] using congrArg (algebraMap F E) ht₁
  have hz3_cases := (sq_add_mul_add_one_eq_zero_iff_eq_or_eq_inv ht₁_map).mp hz3_eq
  let z₀ : E := if z ^ 3 = algebraMap F E t₁ then z else z⁻¹
  have hz₀0 : z₀ ≠ 0 := by dsimp only [z₀]; split_ifs <;> simp [hz0]
  have hz₀_eq : z₀ ^ 2 + algebraMap F E x * z₀ + 1 = 0 := by
    dsimp only [z₀]
    split_ifs
    · exact hz
    · rw [inv_pow]
      calc (z ^ 2)⁻¹ + algebraMap F E x * z⁻¹ + 1
          = (z ^ 2)⁻¹ * (z ^ 2 + algebraMap F E x * z + 1) := by field_simp [hz0]; ring
        _ = 0 := by rw [hz, mul_zero]
  have hz₀3 : z₀ ^ 3 = algebraMap F E t₁ := by
    dsimp only [z₀]
    split_ifs with h
    · exact h
    · rw [inv_pow, hz3_cases.resolve_left h, inv_inv]
  let q := Nat.card F
  have hz₀_q : (z₀ ^ q) ^ 2 + algebraMap F E x * (z₀ ^ q) + 1 = 0 := by
    have hpow := congrArg (fun t : E ↦ t ^ q) hz₀_eq
    rw [add_pow_natCard, add_pow_natCard, one_pow, mul_pow, algebraMap_pow_natCard,
      ← pow_mul, mul_comm 2 q, pow_mul, zero_pow Nat.card_pos.ne'] at hpow
    exact hpow
  have hz₀_q_eq : z₀ ^ q = z₀ := by
    refine ((sq_add_mul_add_one_eq_zero_iff_eq_or_eq_inv hz₀_eq).mp hz₀_q).resolve_right
      fun hinv ↦ ?_
    have hcube1 : (z₀ ^ 3) ^ q = z₀ ^ 3 := by
      rw [hz₀3, algebraMap_pow_natCard]
    have hcube2 : (z₀ ^ 3) ^ q = (z₀ ^ 3)⁻¹ := by
      rw [← pow_mul, mul_comm 3 q, pow_mul, hinv, inv_pow]
    have hsq : (z₀ ^ 3) ^ 2 = 1 := by
      rw [pow_two]; nth_rw 2 [hcube1.symm.trans hcube2]; exact mul_inv_cancel₀ (pow_ne_zero 3 hz₀0)
    rw [hz₀3, ← map_pow, ← (algebraMap F E).map_one] at hsq
    have ht₁1 : t₁ = 1 := CharTwo.sq_inj.mp (by simpa using (algebraMap F E).injective hsq)
    rw [ht₁1, one_pow, mul_one] at ht₁
    exact ha (by linear_combination ht₁ - CharTwo.two_eq_zero (R := F))
  obtain ⟨u, hu⟩ :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap z₀).mp hz₀_q_eq
  exact ⟨u, (algebraMap F E).injective (by rw [map_pow, hu, hz₀3])⟩

private lemma three_dvd_two_pow_two_mul_add_two (m : ℕ) : 3 ∣ 2 ^ (2 * m) + 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [mul_add, mul_one, pow_add, show 2 ^ (2 * m) * 2 ^ 2 + 2 =
      3 * 2 ^ (2 * m) + (2 ^ (2 * m) + 2) from by ring]
    exact Nat.dvd_add (dvd_mul_right 3 _) ih

private lemma card_roots_eq_one_of_trace_ne_zero {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    {a : F} (ha : a ≠ 0) (htr : Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) ≠ 0) :
    (X ^ 3 + X + C a : F[X]).roots.card = 1 ∧
      (X ^ 3 + X + C a : F[X]).roots.Nodup := by
  have hno : ¬ ∃ t₁ : F, t₁ ^ 2 + a * t₁ + 1 = 0 := by
    rwa [← trace_inv_sq_eq_zero_iff_exists_sq_add_mul_add_one_eq_zero ha]
  let g : F[X] := X ^ 2 + C a * X + 1
  have hg_deg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hg_monic : g.Monic := by dsimp only [g]; monicity!
  have hirr : Irreducible g := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by simp [hg_deg]) fun s hs ↦ hno ⟨s, by rw [IsRoot.def] at hs; simpa [g] using hs⟩
  have hfact : Fact (Irreducible g) := ⟨hirr⟩
  let E := AdjoinRoot g
  have _ : Algebra.IsQuadraticExtension F E :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := by
        rw [PowerBasis.finrank (AdjoinRoot.powerBasis hg_monic.ne_zero),
          AdjoinRoot.powerBasis_dim, hg_deg] }
  have _ : Finite E := Module.finite_of_finite F
  have _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  let t : E := AdjoinRoot.root g
  have ht_eq : t ^ 2 + algebraMap F E a * t + 1 = 0 := by
    dsimp only [E, t]
    rw [AdjoinRoot.algebraMap_eq]
    simpa [g] using AdjoinRoot.eval₂_root g
  have ht_not : t ∉ Set.range (algebraMap F E) := by
    rintro ⟨s, hs⟩
    exact hno ⟨s, (algebraMap F E).injective (by simpa [hs] using ht_eq)⟩
  have hnorm : Algebra.norm F t = 1 :=
    Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero ht_not ht_eq
  have ht_pow : t ^ (Nat.card F + 1) = 1 := by
    rw [← algebraMap_norm_eq_pow_natCard_add_one t, hnorm, map_one]
  have ht0 : t ≠ 0 := fun h ↦ by rw [h] at ht_eq; simp at ht_eq
  have ht2 : t ^ 2 ≠ 1 := fun h1 ↦ by
    have ht1 : t = 1 := CharTwo.sq_inj.mp (by simpa using h1)
    rw [ht1, one_pow, mul_one] at ht_eq
    exact ha ((algebraMap F E).injective
      (by rw [map_zero]; linear_combination ht_eq - CharTwo.two_eq_zero (R := E)))
  rcases heven with ⟨m, hm⟩
  have hcardF : Nat.card F = 2 ^ (2 * m) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod, hm, two_mul]
  have hr : 3 * ((Nat.card F + 2) / 3) = Nat.card F + 2 :=
    Nat.mul_div_cancel' (hcardF ▸ three_dvd_two_pow_two_mul_add_two m)
  let u : E := t ^ ((Nat.card F + 2) / 3)
  have hu3 : u ^ 3 = t := by
    dsimp only [u]
    rw [← pow_mul, mul_comm _ 3, hr, show Nat.card F + 2 = (Nat.card F + 1) + 1 by ring,
      pow_succ, ht_pow, one_mul]
  have hu0 : u ≠ 0 := fun h ↦ ht0 (by rw [← hu3, h, zero_pow (by decide : 3 ≠ 0)])
  have hu_pow : u ^ (Nat.card F + 1) = 1 := by dsimp only [u]; rw [pow_right_comm, ht_pow, one_pow]
  have hu_q : u ^ Nat.card F = u⁻¹ := by
    apply mul_right_cancel₀ hu0; rw [← pow_succ, hu_pow, inv_mul_cancel₀ hu0]
  have hinv_q : (u⁻¹) ^ Nat.card F = u := by rw [inv_pow, hu_q, inv_inv]
  have hsum_a : u ^ 3 + (u ^ 3)⁻¹ = algebraMap F E a := by
    rw [hu3]; apply mul_left_cancel₀ ht0; rw [mul_add, mul_inv_cancel₀ ht0]
    exact CharTwo.add_eq_zero.mp (by linear_combination ht_eq)
  have hr₀_q : (u + u⁻¹) ^ Nat.card F = u + u⁻¹ := by
    rw [add_pow_natCard, hu_q, hinv_q, add_comm]
  obtain ⟨x₀, hx₀⟩ :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (u + u⁻¹)).mp hr₀_q
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_even_finrank
    (⟨m, hm⟩ : Even (Module.finrank (ZMod 2) F))
  have hωE : (algebraMap F E ω) ^ 2 + algebraMap F E ω + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg (algebraMap F E) hω
  have hE_res := card_roots_eq_three_and_mem_of_charTwo hωE hu0 (hu3.symm ▸ ht2)
  rw [hsum_a] at hE_res
  have hx₀_root : (X ^ 3 + X + C a : F[X]).IsRoot x₀ := by
    rw [IsRoot.def]
    apply (algebraMap F E).injective
    have hr₀_root := hE_res.2.1
    rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_C] at hr₀_root
    simpa only [eval_add, eval_pow, eval_X, eval_C, map_add, map_pow, map_zero, hx₀] using hr₀_root
  have hωE_inv : (algebraMap F E ω)⁻¹ = (algebraMap F E ω) ^ 2 := by
    have hω0 : algebraMap F E ω ≠ 0 := by
      rintro h; rw [h, zero_pow two_ne_zero, zero_add, zero_add] at hωE; exact one_ne_zero hωE
    apply mul_left_cancel₀ hω0
    rw [mul_inv_cancel₀ hω0, ← pow_succ', ← map_pow,
      TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω, map_one]
  have hr₁_q : (algebraMap F E ω * u + (algebraMap F E ω * u)⁻¹) ^ Nat.card F =
      algebraMap F E ω ^ 2 * u + (algebraMap F E ω ^ 2 * u)⁻¹ := by
    calc (algebraMap F E ω * u + (algebraMap F E ω * u)⁻¹) ^ Nat.card F
        = (algebraMap F E ω) ^ Nat.card F * u ^ Nat.card F +
          (algebraMap F E (ω⁻¹)) ^ Nat.card F * (u⁻¹) ^ Nat.card F := by
          rw [add_pow_natCard, mul_pow, mul_inv, mul_pow, ← map_inv₀]
      _ = algebraMap F E ω * u⁻¹ + (algebraMap F E ω)⁻¹ * u := by
          rw [algebraMap_pow_natCard, algebraMap_pow_natCard, map_inv₀, hu_q, hinv_q]
      _ = algebraMap F E ω ^ 2 * u + (algebraMap F E ω ^ 2 * u)⁻¹ := by
          rw [hωE_inv, mul_inv, show ((algebraMap F E ω) ^ 2)⁻¹ = algebraMap F E ω from by
            rw [← hωE_inv, inv_inv]]
          ring
  have hr₂_q : (algebraMap F E ω ^ 2 * u + (algebraMap F E ω ^ 2 * u)⁻¹) ^ Nat.card F =
      algebraMap F E ω * u + (algebraMap F E ω * u)⁻¹ := by
    rw [← hr₁_q,
      TauCeti.FiniteField.pow_natCard_pow_natCard
        (Algebra.IsQuadraticExtension.finrank_eq_two F E).le]
  have huniq : ∀ x : F, (X ^ 3 + X + C a : F[X]).IsRoot x → x = x₀ := by
    intro x hx
    have hmap_root : (X ^ 3 + X + C (algebraMap F E a) : E[X]).IsRoot (algebraMap F E x) := by
      rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_C] at hx
      rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_C, ← map_pow, ← map_add,
        ← map_add, hx, map_zero]
    have hxq : (algebraMap F E x) ^ Nat.card F = algebraMap F E x := algebraMap_pow_natCard x
    rcases hE_res.2.2.2.2 (algebraMap F E x) hmap_root with h | h | h
    · exact (algebraMap F E).injective (h.trans hx₀.symm)
    · exfalso; rw [h, hr₁_q] at hxq; exact hE_res.1 hxq.symm
    · exfalso; rw [h, hr₂_q] at hxq; exact hE_res.1 hxq
  have hsep : (X ^ 3 + X + C a : F[X]).Separable := separable_X_pow_three_add_X_add_C ha
  have hnodup : (X ^ 3 + X + C a : F[X]).roots.Nodup := nodup_roots hsep
  have hroots : (X ^ 3 + X + C a : F[X]).roots = {x₀} := by
    classical
    have hto : (X ^ 3 + X + C a : F[X]).roots.toFinset = {x₀} := by
      ext y
      rw [Multiset.mem_toFinset, mem_roots hsep.ne_zero, Finset.mem_singleton]
      exact ⟨huniq y, fun hy ↦ hy ▸ hx₀_root⟩
    rw [← hnodup.dedup, ← Multiset.toFinset_val, hto]
    rfl
  exact ⟨by rw [hroots, Multiset.card_singleton], hnodup⟩

/-- **Williams (1975) Cubic Root Classification (zero roots)**: over a finite field `F` of
characteristic `2` with even degree over `ZMod 2`, for any nonzero `a : F`,
`X ^ 3 + X + C a` has no roots in `F` if and only if `Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0`
and some (equivalently every) root `t₁ : F` of `t₁ ^ 2 + a * t₁ + 1 = 0` is not a cube. -/
theorem roots_X_pow_three_add_X_add_C_eq_zero_iff
    {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    (heven : Even (Module.finrank (ZMod 2) F)) {a : F} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : F[X]).roots = 0 ↔
      Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0 ∧
        ∃ t₁ : F, t₁ ^ 2 + a * t₁ + 1 = 0 ∧ ¬ IsCube t₁ := by
  have hsep : (X ^ 3 + X + C a : F[X]).Separable := separable_X_pow_three_add_X_add_C ha
  constructor
  · intro h0
    have htr0 : Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0 := by
      by_contra htr
      have hcard := (card_roots_eq_one_of_trace_ne_zero heven ha htr).1
      rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨t₁, ht₁⟩ :=
      (trace_inv_sq_eq_zero_iff_exists_sq_add_mul_add_one_eq_zero ha).mp htr0
    refine ⟨htr0, t₁, ht₁, fun hcube ↦ ?_⟩
    have hcard := (card_roots_eq_three_of_isCube heven ha ht₁ hcube).1
    rw [h0, Multiset.card_zero] at hcard; omega
  · rintro ⟨_, t₁, ht₁, hnc⟩
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [mem_roots hsep.ne_zero] at hx
    exact hnc (isCube_of_isRoot_of_sq_add_mul_add_one_eq_zero ha ht₁ hx)

/-- **Williams (1975) Cubic Root Classification (three distinct roots)**: over a finite field `F`
of characteristic `2` with even degree over `ZMod 2`, for any nonzero `a : F`,
`X ^ 3 + X + C a` has `3` distinct roots in `F` if and only if
`Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0` and some (equivalently every) root `t₁ : F` of
`t₁ ^ 2 + a * t₁ + 1 = 0` is a cube. -/
theorem roots_X_pow_three_add_X_add_C_card_eq_three_iff
    {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    (heven : Even (Module.finrank (ZMod 2) F)) {a : F} (ha : a ≠ 0) :
    ((X ^ 3 + X + C a : F[X]).roots.card = 3 ∧
      (X ^ 3 + X + C a : F[X]).roots.Nodup) ↔
      Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0 ∧
        ∃ t₁ : F, t₁ ^ 2 + a * t₁ + 1 = 0 ∧ IsCube t₁ := by
  have hsep : (X ^ 3 + X + C a : F[X]).Separable := separable_X_pow_three_add_X_add_C ha
  constructor
  · rintro ⟨hcard, _⟩
    have htr0 : Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0 := by
      by_contra htr
      have hcard1 := (card_roots_eq_one_of_trace_ne_zero heven ha htr).1
      omega
    obtain ⟨t₁, ht₁⟩ :=
      (trace_inv_sq_eq_zero_iff_exists_sq_add_mul_add_one_eq_zero ha).mp htr0
    have hne0 : (X ^ 3 + X + C a : F[X]).roots ≠ 0 := fun h0 ↦ by
      rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne0
    rw [mem_roots hsep.ne_zero] at hx
    exact ⟨htr0, t₁, ht₁, isCube_of_isRoot_of_sq_add_mul_add_one_eq_zero ha ht₁ hx⟩
  · rintro ⟨_, t₁, ht₁, hcube⟩
    exact card_roots_eq_three_of_isCube heven ha ht₁ hcube

/-- **Williams (1975) Cubic Root Classification (unique root)**: over a finite field `F` of
characteristic `2` with even degree over `ZMod 2`, for any nonzero `a : F`,
`X ^ 3 + X + C a` has a unique root in `F` if and only if
`Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) ≠ 0`. -/
theorem roots_X_pow_three_add_X_add_C_card_eq_one_iff
    {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    (heven : Even (Module.finrank (ZMod 2) F)) {a : F} (ha : a ≠ 0) :
    ((X ^ 3 + X + C a : F[X]).roots.card = 1 ∧
      (X ^ 3 + X + C a : F[X]).roots.Nodup) ↔
      Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) ≠ 0 := by
  constructor
  · rintro ⟨hcard, _⟩ htr0
    obtain ⟨t₁, ht₁⟩ :=
      (trace_inv_sq_eq_zero_iff_exists_sq_add_mul_add_one_eq_zero ha).mp htr0
    by_cases hcube : IsCube t₁
    · have h3 := (card_roots_eq_three_of_isCube heven ha ht₁ hcube).1; omega
    · have h0 := (roots_X_pow_three_add_X_add_C_eq_zero_iff heven ha).mpr
        ⟨htr0, t₁, ht₁, hcube⟩
      rw [h0, Multiset.card_zero] at hcard; omega
  · intro htr
    exact card_roots_eq_one_of_trace_ne_zero heven ha htr

private lemma even_finrank_of_natCard_eq_two_pow_two_mul {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {m : ℕ} (hF : Nat.card F = 2 ^ (2 * m)) (hm : 0 < m) :
    Finite F ∧ CharP F 2 ∧ Even (Module.finrank (ZMod 2) F) := by
  have hfin : Finite F :=
    Nat.finite_of_card_ne_zero (by rw [hF]; exact pow_ne_zero _ two_ne_zero)
  have hchar : CharP F 2 := charP_two_of_natCard_eq_two_pow hF (by omega)
  have hcard : 2 ^ Module.finrank (ZMod 2) F = 2 ^ (2 * m) := by
    conv_lhs => arg 1; rw [← Nat.card_zmod 2]
    rw [← Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), hF]
  have hdeg : Module.finrank (ZMod 2) F = 2 * m := Nat.pow_right_injective le_rfl hcard
  exact ⟨hfin, hchar, hdeg ▸ even_two_mul m⟩

/-- Cardinality-indexed variant of `roots_X_pow_three_add_X_add_C_eq_zero_iff` for
`Nat.card F = 2 ^ (2 * m)` with `0 < m`. -/
theorem roots_X_pow_three_add_X_add_C_eq_zero_iff_of_natCard
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (hF : Nat.card F = 2 ^ (2 * m)) (hm : 0 < m) {a : F} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : F[X]).roots = 0 ↔
      Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0 ∧
        ∃ t₁ : F, t₁ ^ 2 + a * t₁ + 1 = 0 ∧ ¬ IsCube t₁ := by
  obtain ⟨_, _, heven⟩ := even_finrank_of_natCard_eq_two_pow_two_mul hF hm
  exact roots_X_pow_three_add_X_add_C_eq_zero_iff heven ha

/-- Cardinality-indexed variant of `roots_X_pow_three_add_X_add_C_card_eq_three_iff` for
`Nat.card F = 2 ^ (2 * m)` with `0 < m`. -/
theorem roots_X_pow_three_add_X_add_C_card_eq_three_iff_of_natCard
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (hF : Nat.card F = 2 ^ (2 * m)) (hm : 0 < m) {a : F} (ha : a ≠ 0) :
    ((X ^ 3 + X + C a : F[X]).roots.card = 3 ∧
      (X ^ 3 + X + C a : F[X]).roots.Nodup) ↔
      Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) = 0 ∧
        ∃ t₁ : F, t₁ ^ 2 + a * t₁ + 1 = 0 ∧ IsCube t₁ := by
  obtain ⟨_, _, heven⟩ := even_finrank_of_natCard_eq_two_pow_two_mul hF hm
  exact roots_X_pow_three_add_X_add_C_card_eq_three_iff heven ha

/-- Cardinality-indexed variant of `roots_X_pow_three_add_X_add_C_card_eq_one_iff` for
`Nat.card F = 2 ^ (2 * m)` with `0 < m`. -/
theorem roots_X_pow_three_add_X_add_C_card_eq_one_iff_of_natCard
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (hF : Nat.card F = 2 ^ (2 * m)) (hm : 0 < m) {a : F} (ha : a ≠ 0) :
    ((X ^ 3 + X + C a : F[X]).roots.card = 1 ∧
      (X ^ 3 + X + C a : F[X]).roots.Nodup) ↔
      Algebra.trace (ZMod 2) F (a⁻¹ ^ 2) ≠ 0 := by
  obtain ⟨_, _, heven⟩ := even_finrank_of_natCard_eq_two_pow_two_mul hF hm
  exact roots_X_pow_three_add_X_add_C_card_eq_one_iff heven ha

/-! ### 6. Concrete Witnesses on `GaloisField 2 2` and `GaloisField 2 4` -/

/-- Zero-root witness on `GaloisField 2 2`: `X ^ 3 + X + 1` has no roots in `𝔽₄`. -/
theorem roots_X_pow_three_add_X_add_one_galoisField_two_two :
    (X ^ 3 + X + 1 : (GaloisField 2 2)[X]).roots = 0 := by
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ (2 * 1) := GaloisField.card 2 2 two_ne_zero
  rw [← map_one (C : GaloisField 2 2 →+* _),
    roots_X_pow_three_add_X_add_C_eq_zero_iff_of_natCard hcard Nat.zero_lt_one one_ne_zero]
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four
    (GaloisField.card 2 2 two_ne_zero)
  have htr : Algebra.trace (ZMod 2) (GaloisField 2 2) ((1 : GaloisField 2 2)⁻¹ ^ 2) = 0 :=
    (trace_inv_sq_eq_zero_iff_exists_sq_add_mul_add_one_eq_zero
      (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)).mpr ⟨ω, by simpa only [one_mul] using hω⟩
  exact ⟨htr, ω, by simpa only [one_mul] using hω,
    not_isCube_of_sq_add_self_add_one_eq_zero_galoisField_two_two hω⟩

/-- One-root witness on `GaloisField 2 2`: any element `a` with `a ^ 2 + a + 1 = 0` yields a
unique root of `X ^ 3 + X + C a` in `𝔽₄`. -/
theorem exists_roots_card_eq_one_galoisField_two_two :
    ∃ a : GaloisField 2 2, a ≠ 0 ∧
      (X ^ 3 + X + C a : (GaloisField 2 2)[X]).roots.card = 1 ∧
      (X ^ 3 + X + C a : (GaloisField 2 2)[X]).roots.Nodup := by
  have hcard4 : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have hcard2 : Nat.card (GaloisField 2 2) = 2 ^ (2 * 1) := by rw [hcard4]; decide
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard4
  obtain ⟨hω0, hω1⟩ := (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hcard4).mp hω
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω_inv : ω⁻¹ ^ 2 = ω := by
    calc ω⁻¹ ^ 2 = ω⁻¹ ^ 2 * (ω ^ 3) := by rw [hω3, mul_one]
      _ = (ω⁻¹ * ω) ^ 2 * ω := by ring
      _ = ω := by rw [inv_mul_cancel₀ hω0, one_pow, one_mul]
  refine ⟨ω, hω0, (roots_X_pow_three_add_X_add_C_card_eq_one_iff_of_natCard
    hcard2 Nat.zero_lt_one hω0).mpr ?_⟩
  intro htr
  have hmap := congrArg (algebraMap (ZMod 2) (GaloisField 2 2)) htr
  rw [map_zero, TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hcard4, hω_inv] at hmap
  have hsq : ω ^ 2 = ω := (CharTwo.add_eq_zero.mp hmap).symm
  exact hω1 (mul_left_cancel₀ hω0 (by rw [← pow_two, hsq, mul_one]))

/-- Negative witness on `GaloisField 2 2`: no nonzero `a : 𝔽₄` gives `3` roots for
`X ^ 3 + X + C a`. -/
theorem not_exists_roots_card_eq_three_galoisField_two_two :
    ¬ ∃ a : GaloisField 2 2, a ≠ 0 ∧
      (X ^ 3 + X + C a : (GaloisField 2 2)[X]).roots.card = 3 ∧
      (X ^ 3 + X + C a : (GaloisField 2 2)[X]).roots.Nodup := by
  have hcard4 : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have hcard2 : Nat.card (GaloisField 2 2) = 2 ^ (2 * 1) := by rw [hcard4]; decide
  rintro ⟨a, ha, h3, _⟩
  obtain ⟨_, t₁, ht₁, hcube⟩ :=
    (roots_X_pow_three_add_X_add_C_card_eq_three_iff_of_natCard
      hcard2 Nat.zero_lt_one ha).mp ⟨h3, nodup_roots (separable_X_pow_three_add_X_add_C ha)⟩
  obtain ⟨u, hu⟩ := isCube_iff.mp hcube
  have ht₁0 : t₁ ≠ 0 := by rintro rfl; simp at ht₁
  have hu0 : u ≠ 0 := fun h ↦ ht₁0 (by rw [← hu, h, zero_pow (by decide : 3 ≠ 0)])
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hfc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, hcard4]
  have hu3 : u ^ 3 = 1 := by simpa [hfc] using FiniteField.pow_card_sub_one_eq_one u hu0
  rw [← hu, hu3, one_pow, mul_one] at ht₁
  exact ha (by linear_combination ht₁ - CharTwo.two_eq_zero (R := GaloisField 2 2))

/-- Zero-root witness on `GaloisField 2 4`: `X ^ 3 + X + 1` has no roots in `𝔽₁₆`. -/
theorem roots_X_pow_three_add_X_add_one_galoisField_two_four :
    (X ^ 3 + X + 1 : (GaloisField 2 4)[X]).roots = 0 := by
  have hcard16 : Nat.card (GaloisField 2 4) = 2 ^ (2 * 2) := GaloisField.card 2 4 (by decide)
  rw [← map_one (C : GaloisField 2 4 →+* _),
    roots_X_pow_three_add_X_add_C_eq_zero_iff_of_natCard hcard16 (by decide) one_ne_zero]
  have heven : Even (Module.finrank (ZMod 2) (GaloisField 2 4)) := by
    rw [GaloisField.finrank 2 (by decide)]; exact ⟨2, rfl⟩
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_even_finrank heven
  have hω1 : ω ≠ 1 := by
    rintro rfl
    exact one_ne_zero (by linear_combination hω - CharTwo.two_eq_zero (R := GaloisField 2 4))
  have htr : Algebra.trace (ZMod 2) (GaloisField 2 4) ((1 : GaloisField 2 4)⁻¹ ^ 2) = 0 :=
    (trace_inv_sq_eq_zero_iff_exists_sq_add_mul_add_one_eq_zero
      (one_ne_zero : (1 : GaloisField 2 4) ≠ 0)).mpr ⟨ω, by simpa only [one_mul] using hω⟩
  refine ⟨htr, ω, by simpa only [one_mul] using hω, fun hcube ↦ ?_⟩
  obtain ⟨u, hu⟩ := isCube_iff.mp hcube
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hu0 : u ≠ 0 := fun h ↦ hω0 (by rw [← hu, h, zero_pow (by decide : 3 ≠ 0)])
  let _ := Fintype.ofFinite (GaloisField 2 4)
  have hfc : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    decide
  have hu15 : u ^ 15 = 1 := by simpa [hfc] using FiniteField.pow_card_sub_one_eq_one u hu0
  have hu9 : u ^ 9 = 1 := by
    calc u ^ 9 = (u ^ 3) ^ 3 := by ring
      _ = ω ^ 3 := by rw [hu]
      _ = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hu3 : u ^ 3 = 1 := by
    calc u ^ 3 = (u ^ 15) * u ^ 3 := by rw [hu15, one_mul]
      _ = (u ^ 9) ^ 2 := by ring
      _ = 1 := by rw [hu9, one_pow]
  exact hω1 (hu.symm.trans hu3)

/-- One-root witness on `GaloisField 2 4`: there exists nonzero `a : 𝔽₁₆` such that
`X ^ 3 + X + C a` has a unique root in `𝔽₁₆`. -/
theorem exists_roots_card_eq_one_galoisField_two_four :
    ∃ a : GaloisField 2 4, a ≠ 0 ∧
      (X ^ 3 + X + C a : (GaloisField 2 4)[X]).roots.card = 1 ∧
      (X ^ 3 + X + C a : (GaloisField 2 4)[X]).roots.Nodup := by
  obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := GaloisField 2 4) 1
  have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact zero_ne_one hy
  let b : GaloisField 2 4 := y ^ 8
  have hb2 : b ^ 2 = y := by
    dsimp only [b]; rw [← pow_mul]
    let _ := Fintype.ofFinite (GaloisField 2 4)
    have hfc : Fintype.card (GaloisField 2 4) = 16 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
      decide
    simpa [hfc] using FiniteField.pow_card y
  have hb0 : b ≠ 0 := fun h ↦ hy0 (by rw [← hb2, h, zero_pow two_ne_zero])
  have htr : Algebra.trace (ZMod 2) (GaloisField 2 4) ((b⁻¹)⁻¹ ^ 2) ≠ 0 := by
    rw [inv_inv, hb2, hy]; exact one_ne_zero
  have hcard16 : Nat.card (GaloisField 2 4) = 2 ^ (2 * 2) := GaloisField.card 2 4 (by decide)
  exact ⟨b⁻¹, inv_ne_zero hb0, (roots_X_pow_three_add_X_add_C_card_eq_one_iff_of_natCard
    hcard16 (by decide) (inv_ne_zero hb0)).mpr htr⟩

/-- Three-root witness on `GaloisField 2 4`: there exists nonzero `a : 𝔽₁₆` such that
`X ^ 3 + X + C a` has `3` distinct roots in `𝔽₁₆`. -/
theorem exists_roots_card_eq_three_galoisField_two_four :
    ∃ a : GaloisField 2 4, a ≠ 0 ∧
      (X ^ 3 + X + C a : (GaloisField 2 4)[X]).roots.card = 3 ∧
      (X ^ 3 + X + C a : (GaloisField 2 4)[X]).roots.Nodup := by
  have hcard16 : Nat.card (GaloisField 2 4) = 2 ^ (2 * 2) := GaloisField.card 2 4 (by decide)
  obtain ⟨u, hu0, hu3⟩ := TauCeti.FiniteField.exists_ne_zero_pow_ne_one (F := GaloisField 2 4)
    (k := 3) (by decide) (by rw [hcard16]; decide)
  let t₁ : GaloisField 2 4 := u ^ 3
  have ht₁0 : t₁ ≠ 0 := pow_ne_zero 3 hu0
  let a : GaloisField 2 4 := t₁ + t₁⁻¹
  have ha0 : a ≠ 0 := fun h ↦ hu3 (CharTwo.sq_inj.mp (by
    have ht1_sq : t₁ ^ 2 = 1 := by
      rw [pow_two]
      nth_rw 2 [CharTwo.add_eq_zero.mp h]
      exact mul_inv_cancel₀ ht₁0
    simpa [t₁, one_pow] using ht1_sq))
  have ht₁_eq : t₁ ^ 2 + a * t₁ + 1 = 0 := by
    dsimp only [a]; rw [add_mul, inv_mul_cancel₀ ht₁0]
    linear_combination (t₁ ^ 2 + 1) * CharTwo.two_eq_zero (R := GaloisField 2 4)
  have htr0 : Algebra.trace (ZMod 2) (GaloisField 2 4) (a⁻¹ ^ 2) = 0 :=
    (trace_inv_sq_eq_zero_iff_exists_sq_add_mul_add_one_eq_zero ha0).mpr ⟨t₁, ht₁_eq⟩
  exact ⟨a, ha0, (roots_X_pow_three_add_X_add_C_card_eq_three_iff_of_natCard
    hcard16 (by decide) ha0).mpr ⟨htr0, t₁, ht₁_eq, ⟨u, rfl⟩⟩⟩

end Williams

end FiniteField

end
