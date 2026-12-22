/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Algebra.GroupWithZero.Units.Equiv
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic Character Base Change, Quadratic Polynomial Sums, and Hyperelliptic Point Counts

This module develops a `[Fintype]`- and `[DecidableEq]`-free interface for the quadratic character
on finite fields, proves its restriction law across finite field extensions in odd characteristic,
evaluates complete univariate quadratic polynomial character sums, and establishes the quadratic
character formula for affine solution counts of hyperelliptic equations $y^2 = f(x)$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Typeclass-minimal quadratic character (`FiniteField.quadChar`)**:
   Mathlib's `quadraticChar` requires `[Field F] [Fintype F] [DecidableEq F]`, whereas canonical
   constructions such as `GaloisField p n` synthesize only `[Field F] [Finite F]`. The wrapper
   `FiniteField.quadChar F : MulChar F ℤ` requires only `[Field F] [Finite F]`, agrees with
   `quadraticChar F` whenever `[Fintype F] [DecidableEq F]` are present
   (`quadChar_eq_quadraticChar`, `quadChar_def`), and provides a full algebraic, Euler-criterion,
   and fiber-counting API.
2. **Restriction law across finite field extensions (`FiniteField.quadChar_algebraMap`)**:
   for any extension `E / K` of finite fields in odd characteristic (`ringChar K ≠ 2`), every
   `x : K` satisfies `quadChar E (algebraMap K E x) = quadChar K x ^ Module.finrank K E`. In
   particular, `quadChar E (algebraMap K E x) = 1` for nonzero `x` in even-degree extensions and
   `quadChar E (algebraMap K E x) = quadChar K x` in odd-degree extensions, with specializations to
   `GaloisField p n`.
3. **Complete univariate quadratic polynomial character sums
   (`FiniteField.finsum_quadChar_quadratic`)**:
   in odd characteristic (`ringChar F ≠ 2`), for `a₂ ≠ 0` and discriminant
   `d = a₁ ^ 2 - 4 * a₀ * a₂`, completing the square and grouping by squares via
   `TauCeti.sum_comp_mul_sq` and `TauCeti.sum_quadraticChar_mul_sub` yields
   `∑ᶠ x : F, quadChar F (a₂ * x ^ 2 + a₁ * x + a₀) = -quadChar F a₂` when `d ≠ 0` and
   `((Nat.card F : ℤ) - 1) * quadChar F a₂` when `d = 0`, alongside the nondegenerate linear
   character sum `finsum_quadChar_linear`.
4. **Hyperelliptic affine point count (`FiniteField.natCard_sq_eq_apply_eq_add_finsum_quadChar`)**:
   for any function `f : F → F` over a finite field `F` of odd characteristic, partitioning
   `{p : F × F // p.2 ^ 2 = f p.1}` by its first coordinate expresses its cardinality in `ℤ` as
   `(Nat.card F : ℤ) + ∑ᶠ x : F, quadChar F (f x)`.
5. **Concrete witnesses over `ZMod 5` and `GaloisField 5 2`**:
   verifies `quadChar (ZMod 5) 2 = -1`, `quadChar (GaloisField 5 2) 2 = 1`, both discriminant
   branches of `finsum_quadChar_quadratic` on `ZMod 5` (`x ^ 2 - 4` summing to `-1` and
   `(x - 1) ^ 2` summing to `4`), and the affine point count `|{p ∈ 𝔽₅² : y² = x² - 4}| = 4`.

## Main definitions

* `FiniteField.quadChar`: quadratic multiplicative character `MulChar F ℤ` requiring only
  `[Field F] [Finite F]`.

## Main results

* `FiniteField.quadChar_eq_quadraticChar`, `FiniteField.quadChar_def`,
  `FiniteField.quadChar_zero`, `FiniteField.quadChar_one`, `FiniteField.quadChar_eq_zero_iff`,
  `FiniteField.quadChar_one_iff_isSquare`, `FiniteField.quadChar_neg_one_iff_not_isSquare`,
  `FiniteField.quadChar_sq_one'`, `FiniteField.quadChar_sq_one`, `FiniteField.quadChar_dichotomy`,
  `FiniteField.quadChar_trichotomy`, `FiniteField.quadChar_isQuadratic`,
  `FiniteField.quadChar_ne_one`, `FiniteField.quadChar_inv`, `FiniteField.quadChar_div`,
  `FiniteField.quadChar_ringEquiv`, `FiniteField.quadChar_eq_pow_of_char_ne_two'`,
  `FiniteField.natCard_sq_eq_eq_quadChar_add_one`, `FiniteField.finsum_quadChar_eq_zero`,
  `FiniteField.quadChar_neg_one`: `[Finite F]` quadratic character comparison, evaluative, Euler,
  and fiber-counting API.
* `FiniteField.quadChar_algebraMap`, `FiniteField.quadChar_algebraMap_of_odd`,
  `FiniteField.quadChar_algebraMap_of_even`, `FiniteField.quadChar_algebraMap_galoisField`,
  `FiniteField.quadChar_intCast_galoisField`, `FiniteField.quadChar_natCast_galoisField`:
  base-change restriction law across finite field extensions and `GaloisField p n`.
* `FiniteField.sum_quadraticChar_linear`, `FiniteField.finsum_quadChar_linear`,
  `FiniteField.sum_quadraticChar_quadratic_eq_ite`, `FiniteField.finsum_quadChar_quadratic`,
  `FiniteField.finsum_quadChar_quadratic_of_discrim_ne_zero`,
  `FiniteField.finsum_quadChar_quadratic_of_discrim_eq_zero`: linear and complete univariate
  quadratic polynomial character sums in odd characteristic.
* `FiniteField.natCard_sq_eq_apply_eq_add_finsum_quadChar`: affine point-count formula for
  $y^2 = f(x)$ in terms of quadratic character sums (`[Finite F]` formulation).
* `FiniteField.quadChar_two_zmod_five`, `FiniteField.quadChar_two_galoisField_five_two`,
  `FiniteField.finsum_quadChar_sq_sub_four_zmod_five`,
  `FiniteField.finsum_quadChar_sub_one_sq_zmod_five`,
  `FiniteField.natCard_sq_eq_sq_sub_four_zmod_five`: concrete witnesses on `ZMod 5` and
  `GaloisField 5 2`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, Ch. 5, Theorem 5.48,
  doi:10.1017/CBO9780511525926.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer-Verlag, New York, 1990, Ch. 5, §§1–3; Ch. 8, §3; Ch. 10, §1,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, 2002, Ch. V–VI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Haode Yan, Yongbo Xia, Chunlei Li, Tor Helleseth, Maosheng Xiong, et al., *The Differential
  Spectrum of the Power Mapping x^{p^n-3}*, arXiv:2108.03088 (2022) (source licensed under CC0
  1.0).

## Tags

quadratic character, finite field, base change, polynomial character sum, hyperelliptic curve
-/

public section

namespace FiniteField

/-! ### 1. `[Finite F]` Quadratic Character and Evaluative API -/

/-- The quadratic character `χ_F : MulChar F ℤ` on a finite field `F`, taking `0` at `0`, `1` on
nonzero squares in `F`, and `-1` on nonsquares in `F`, defined without requiring `[Fintype F]` or
`[DecidableEq F]`. -/
noncomputable def quadChar (F : Type*) [Field F] [Finite F] : MulChar F ℤ := by
  classical
  let _ := Fintype.ofFinite F
  exact quadraticChar F

section FintypeComparison

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- When `[Fintype F]` and `[DecidableEq F]` are available, `FiniteField.quadChar F` coincides as a
multiplicative character with Mathlib's `quadraticChar F`. -/
theorem quadChar_eq_quadraticChar :
    quadChar F = quadraticChar F := by
  ext a
  unfold quadChar
  simp only [quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

/-- Pointwise agreement of `FiniteField.quadChar F` with `quadraticChar F` under `[Fintype F]` and
`[DecidableEq F]`. -/
theorem quadChar_def (a : F) : quadChar F a = quadraticChar F a := by
  rw [quadChar_eq_quadraticChar]

end FintypeComparison

section BasicAPI

variable {F : Type*} [Field F] [Finite F]

/-- `FiniteField.quadChar F` maps `0` to `0`. -/
@[simp, grind =]
theorem quadChar_zero : quadChar F 0 = 0 :=
  MulChar.map_zero (quadChar F)

/-- `FiniteField.quadChar F` maps `1` to `1`. -/
@[simp, grind =]
theorem quadChar_one : quadChar F 1 = 1 :=
  map_one (quadChar F)

/-- `FiniteField.quadChar F a` vanishes if and only if `a = 0`. -/
@[simp, grind =]
theorem quadChar_eq_zero_iff {a : F} : quadChar F a = 0 ↔ a = 0 := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_def]
  exact quadraticChar_eq_zero_iff

/-- For nonzero `a : F`, `quadChar F a = 1` if and only if `a` is a square in `F`. -/
theorem quadChar_one_iff_isSquare {a : F} (ha : a ≠ 0) :
    quadChar F a = 1 ↔ IsSquare a := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_def]
  exact quadraticChar_one_iff_isSquare ha

/-- For every `a : F`, `quadChar F a = -1` if and only if `a` is not a square in `F`. -/
theorem quadChar_neg_one_iff_not_isSquare {a : F} :
    quadChar F a = -1 ↔ ¬ IsSquare a := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_def]
  exact quadraticChar_neg_one_iff_not_isSquare

/-- On every nonzero square `a ^ 2` (`a ≠ 0`), `quadChar F` evaluates to `1`. -/
theorem quadChar_sq_one' {a : F} (ha : a ≠ 0) : quadChar F (a ^ 2) = 1 := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_def]
  exact quadraticChar_sq_one' ha

/-- For every nonzero `a : F`, `(quadChar F a) ^ 2 = 1`. -/
theorem quadChar_sq_one {a : F} (ha : a ≠ 0) : quadChar F a ^ 2 = 1 := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_def]
  exact quadraticChar_sq_one ha

/-- On nonzero arguments `a ≠ 0`, `quadChar F a` equals either `1` or `-1`. -/
theorem quadChar_dichotomy {a : F} (ha : a ≠ 0) :
    quadChar F a = 1 ∨ quadChar F a = -1 :=
  sq_eq_one_iff.mp (quadChar_sq_one ha)

/-- Every value `quadChar F a` (`a : F`) is `0`, `1`, or `-1`. -/
theorem quadChar_trichotomy (a : F) :
    quadChar F a = 0 ∨ quadChar F a = 1 ∨ quadChar F a = -1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl quadChar_zero
  · exact Or.inr (quadChar_dichotomy ha)

variable (F) in
/-- `FiniteField.quadChar F` is a quadratic multiplicative character. -/
theorem quadChar_isQuadratic :
    (quadChar F).IsQuadratic := by
  intro a
  exact quadChar_trichotomy a

/-- In odd characteristic (`ringChar F ≠ 2`), `FiniteField.quadChar F` is nontrivial. -/
theorem quadChar_ne_one (hF : ringChar F ≠ 2) : quadChar F ≠ 1 := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_eq_quadraticChar]
  exact quadraticChar_ne_one hF

/-- `FiniteField.quadChar F` is invariant under totalized field inversion (`a = 0` included). -/
theorem quadChar_inv (a : F) : quadChar F a⁻¹ = quadChar F a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [inv_zero]
  · calc
      quadChar F a⁻¹ = quadChar F a⁻¹ * 1 := (mul_one _).symm
      _ = quadChar F a⁻¹ * quadChar F (a ^ 2) := by rw [quadChar_sq_one' ha]
      _ = quadChar F (a⁻¹ * a ^ 2) := (map_mul _ _ _).symm
      _ = quadChar F a := by
        congr 1
        rw [sq, inv_mul_cancel_left₀ ha]

/-- `FiniteField.quadChar F` converts division `a / b` into multiplication `quadChar F a *
quadChar F b` for all `a, b : F` (including `b = 0`). -/
theorem quadChar_div (a b : F) : quadChar F (a / b) = quadChar F a * quadChar F b := by
  rw [div_eq_mul_inv, map_mul, quadChar_inv]

/-- Any ring isomorphism `e : F ≃+* E` between finite fields preserves `quadChar`. -/
theorem quadChar_ringEquiv {E : Type*} [Field E] [Finite E] (e : F ≃+* E) (a : F) :
    quadChar E (e a) = quadChar F a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, quadChar_zero, quadChar_zero]
  · have hea : e a ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
    have hsq : IsSquare (e a) ↔ IsSquare a :=
      ⟨fun h ↦ by simpa only [RingEquiv.symm_apply_apply] using h.map e.symm, fun h ↦ h.map e⟩
    by_cases h : IsSquare a
    · rw [(quadChar_one_iff_isSquare hea).mpr (hsq.mpr h), (quadChar_one_iff_isSquare ha).mpr h]
    · rw [quadChar_neg_one_iff_not_isSquare.mpr (mt hsq.mp h),
        quadChar_neg_one_iff_not_isSquare.mpr h]

/-- **Euler's criterion** in odd characteristic (`ringChar F ≠ 2`): casting `quadChar F a` into `F`
equals `a ^ (Nat.card F / 2)` for every `a : F`. -/
theorem quadChar_eq_pow_of_char_ne_two' (hF : ringChar F ≠ 2) (a : F) :
    (quadChar F a : F) = a ^ (Nat.card F / 2) := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_def, Nat.card_eq_fintype_card]
  exact quadraticChar_eq_pow_of_char_ne_two' hF a

/-- In a finite field `F` of odd characteristic, the number of solutions `x : F` to `x ^ 2 = a`
equals `quadChar F a + 1` in `ℤ`. -/
theorem natCard_sq_eq_eq_quadChar_add_one (hF : ringChar F ≠ 2) (a : F) :
    (Nat.card {x : F // x ^ 2 = a} : ℤ) = quadChar F a + 1 := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_def, Nat.card_eq_fintype_card, ← quadraticChar_card_sqrts hF a, Set.toFinset_card]
  rfl

/-- In odd characteristic (`ringChar F ≠ 2`), the sum of `quadChar F` over all of `F` vanishes. -/
theorem finsum_quadChar_eq_zero (hF : ringChar F ≠ 2) :
    (∑ᶠ a : F, quadChar F a) = 0 := by
  classical
  let _ := Fintype.ofFinite F
  rw [finsum_eq_sum_of_fintype]
  simp_rw [quadChar_def]
  exact quadraticChar_sum_zero hF

/-- In odd characteristic (`ringChar F ≠ 2`), `quadChar F (-1) = ZMod.χ₄ (Nat.card F)`. -/
theorem quadChar_neg_one (hF : ringChar F ≠ 2) :
    quadChar F (-1) = ZMod.χ₄ (Nat.card F) := by
  classical
  let _ := Fintype.ofFinite F
  rw [quadChar_def, Nat.card_eq_fintype_card]
  exact quadraticChar_neg_one hF

end BasicAPI

/-! ### 2. Restriction Law Across Finite Extensions -/

section BaseChange

private lemma pow_div_two_eq_mul_geom_sum {q : ℕ} (hq : Odd q) (n : ℕ) :
    q ^ n / 2 = (q / 2) * ∑ j ∈ Finset.range n, q ^ j := by
  have hq1 : 2 * (q / 2) = q - 1 := by
    rcases hq with ⟨k, rfl⟩
    omega
  have hqn1 : 2 * (q ^ n / 2) = q ^ n - 1 := by
    rcases (hq.pow : Odd (q ^ n)) with ⟨k, hk⟩
    omega
  have hq_pos : 1 ≤ q := by
    rcases hq with ⟨k, rfl⟩
    omega
  have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow n q hq_pos
  have hgeom := geom_sum_mul (q : ℤ) n
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  zify [hq_pos, hqn_pos] at hq1 hqn1 ⊢
  calc
    2 * ((q : ℤ) ^ n / 2) = (q : ℤ) ^ n - 1 := hqn1
    _ = (∑ j ∈ Finset.range n, (q : ℤ) ^ j) * ((q : ℤ) - 1) := hgeom.symm
    _ = (∑ j ∈ Finset.range n, (q : ℤ) ^ j) * (2 * ((q : ℤ) / 2)) := by rw [← hq1]
    _ = 2 * (((q : ℤ) / 2) * ∑ j ∈ Finset.range n, (q : ℤ) ^ j) := by ring

private lemma geom_sum_mod_two_of_odd {q : ℕ} (hq : Odd q) (n : ℕ) :
    (∑ j ∈ Finset.range n, q ^ j) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hqm : q ^ m % 2 = 1 := Nat.odd_iff.mp hq.pow
    rw [hqm]
    omega

private lemma zpow_eq_of_mod_two_eq {u : ℤ} (hu : u ^ 2 = 1) {a b : ℕ} (hab : a % 2 = b % 2) :
    u ^ a = u ^ b := by
  have hmod (k : ℕ) : u ^ k = u ^ (k % 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, hu, one_pow, one_mul]
  rw [hmod a, hmod b, hab]

private lemma eq_of_cast_eq_of_sq_eq_one {E : Type*} [Field E] (hE : ringChar E ≠ 2)
    {u v : ℤ} (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (hcast : (u : E) = (v : E)) :
    u = v := by
  have hne : (-1 : E) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hE
  rcases sq_eq_one_iff.mp hu with rfl | rfl <;> rcases sq_eq_one_iff.mp hv with rfl | rfl
  · rfl
  · exact absurd (by simpa using hcast.symm) hne
  · exact absurd (by simpa using hcast) hne
  · rfl

section AlgebraExtension

variable {K E : Type*} [Field K] [Finite K] [Field E] [Finite E] [Algebra K E]

/-- **Quadratic character restriction law across finite extensions**: if `E / K` is an extension of
finite fields in odd characteristic (`ringChar K ≠ 2`), then for every `x : K`,
`quadChar E (algebraMap K E x) = quadChar K x ^ Module.finrank K E`. -/
theorem quadChar_algebraMap (hK : ringChar K ≠ 2) (x : K) :
    quadChar E (algebraMap K E x) = quadChar K x ^ Module.finrank K E := by
  -- Step 1: relate cardinalities and characteristics across the finite extension `E / K`.
  have hcardE : Nat.card E = Nat.card K ^ Module.finrank K E :=
    Module.natCard_eq_pow_finrank (K := K) (V := E)
  have hn : Module.finrank K E ≠ 0 := Module.finrank_pos.ne'
  have hchar_eq : ringChar E = ringChar K := by
    have : CharP K (ringChar K) := ringChar.charP K
    have : CharP E (ringChar K) := charP_of_injective_algebraMap' K (ringChar K)
    exact CharP.eq E (ringChar.charP E) this
  have hE : ringChar E ≠ 2 := hchar_eq ▸ hK
  -- Step 2: handle `x = 0` separately using `n ≠ 0`.
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, quadChar_zero, quadChar_zero, zero_pow hn]
  · -- Step 3: apply Euler's criterion in `K` and `E` via `(q^n - 1) / 2 = (q / 2) * ∑ q^j`.
    classical
    let _ := Fintype.ofFinite K
    have hodd_q : Odd (Nat.card K) := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hK)
    set n := Module.finrank K E
    set q := Nat.card K
    set S := ∑ j ∈ Finset.range n, q ^ j
    have hexp : Nat.card E / 2 = (q / 2) * S := by
      rw [hcardE]
      exact pow_div_two_eq_mul_geom_sum hodd_q n
    have hcast : (quadChar E (algebraMap K E x) : E) = ((quadChar K x ^ n : ℤ) : E) := by
      rw [quadChar_eq_pow_of_char_ne_two' hE, hexp, pow_mul, ← map_pow,
        ← quadChar_eq_pow_of_char_ne_two' hK x, map_intCast, ← Int.cast_pow]
      congr 1
      exact zpow_eq_of_mod_two_eq (quadChar_sq_one hx) (geom_sum_mod_two_of_odd hodd_q n)
    -- Step 4: lift equality from `E` to `{±1} ⊂ ℤ` using `char E ≠ 2`.
    have hxE : algebraMap K E x ≠ 0 :=
      (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hx
    have hu : quadChar E (algebraMap K E x) ^ 2 = 1 := quadChar_sq_one hxE
    have hv : (quadChar K x ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, quadChar_sq_one hx, one_pow]
    exact eq_of_cast_eq_of_sq_eq_one hE hu hv hcast

/-- In an odd-degree extension `E / K` of finite fields of odd characteristic, restricting
`quadChar E` along `algebraMap K E` recovers `quadChar K` on all of `K`. -/
theorem quadChar_algebraMap_of_odd (hK : ringChar K ≠ 2) (hn : Odd (Module.finrank K E))
    (x : K) :
    quadChar E (algebraMap K E x) = quadChar K x := by
  rw [quadChar_algebraMap hK x]
  rcases hn with ⟨m, hm⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [quadChar_zero, hm, pow_succ, mul_zero]
  · rw [hm, pow_add, pow_one, pow_mul, quadChar_sq_one hx, one_pow, one_mul]

end AlgebraExtension

/-- In an even-degree extension `E / K` of finite fields of odd characteristic, every nonzero
element of `K` maps to a square in `E`, so `quadChar E (algebraMap K E x) = 1`. -/
theorem quadChar_algebraMap_of_even {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    (hK : ringChar K ≠ 2) (hn : Even (Module.finrank K E)) {x : K} (hx : x ≠ 0) :
    quadChar E (algebraMap K E x) = 1 := by
  have : Finite K := Finite.of_injective _ (algebraMap K E).injective
  rw [quadChar_algebraMap hK x]
  rcases hn with ⟨m, hm⟩
  rw [hm, ← two_mul, pow_mul, quadChar_sq_one hx, one_pow]

/-- On `GaloisField p n` (`p ≠ 2` prime, `n ≠ 0`), evaluating `quadChar` on
`algebraMap (ZMod p) (GaloisField p n) x` raises `quadChar (ZMod p) x` to the `n`-th power. -/
theorem quadChar_algebraMap_galoisField (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : n ≠ 0)
    (x : ZMod p) :
    quadChar (GaloisField p n) (algebraMap (ZMod p) (GaloisField p n) x) =
      quadChar (ZMod p) x ^ n := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [quadChar_algebraMap hchar x, GaloisField.finrank p hn]

/-- On `GaloisField p n` (`p ≠ 2` prime, `n ≠ 0`), `quadChar` on an integer cast
`(k : GaloisField p n)` equals `quadChar (ZMod p) (k : ZMod p) ^ n`. -/
theorem quadChar_intCast_galoisField (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : n ≠ 0) (k : ℤ) :
    quadChar (GaloisField p n) (k : GaloisField p n) = quadChar (ZMod p) (k : ZMod p) ^ n := by
  simpa only [map_intCast] using quadChar_algebraMap_galoisField p n hp hn (k : ZMod p)

/-- On `GaloisField p n` (`p ≠ 2` prime, `n ≠ 0`), `quadChar` on a natural cast
`(k : GaloisField p n)` equals `quadChar (ZMod p) (k : ZMod p) ^ n`. -/
theorem quadChar_natCast_galoisField (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : n ≠ 0) (k : ℕ) :
    quadChar (GaloisField p n) (k : GaloisField p n) = quadChar (ZMod p) (k : ZMod p) ^ n := by
  simpa only [map_natCast] using quadChar_algebraMap_galoisField p n hp hn (k : ZMod p)

end BaseChange

/-! ### 3. Linear and Quadratic Polynomial Character Sums -/

section PolynomialCharacterSums

section FintypeSums

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field `F` of odd characteristic (`ringChar F ≠ 2`), the quadratic character sum
of any nonconstant affine-linear polynomial `a₁ * x + a₀` (`a₁ ≠ 0`) vanishes. -/
theorem sum_quadraticChar_linear (hF : ringChar F ≠ 2) {a₁ : F} (ha₁ : a₁ ≠ 0) (a₀ : F) :
    ∑ x : F, quadraticChar F (a₁ * x + a₀) = 0 :=
  (Equiv.sum_comp ((Equiv.mulLeft₀ a₁ ha₁).trans (Equiv.addRight a₀)) (quadraticChar F)).trans
    (quadraticChar_sum_zero hF)

/-- **Complete univariate quadratic polynomial character sum** (`Finset.univ` formulation): over a
finite field `F` of odd characteristic (`ringChar F ≠ 2`), for `a₂ ≠ 0` and discriminant
`d = a₁ ^ 2 - 4 * a₀ * a₂`, the character sum `∑ x : F, quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀)`
equals `(|F| - 1) * quadraticChar F a₂` when `d = 0` and `-quadraticChar F a₂` when `d ≠ 0`. -/
theorem sum_quadraticChar_quadratic_eq_ite (hF : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0)
    (a₁ a₀ : F) :
    ∑ x : F, quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) =
      if a₁ ^ 2 - 4 * a₀ * a₂ = 0 then ((Fintype.card F : ℤ) - 1) * quadraticChar F a₂
      else -quadraticChar F a₂ := by
  -- Step 1: complete the square and factor out `quadraticChar F a₂`.
  set d : F := a₁ ^ 2 - 4 * a₀ * a₂
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2a₂ : 2 * a₂ ≠ 0 := mul_ne_zero h2 ha₂
  have hcomplete (x : F) :
      quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) =
        quadraticChar F a₂ * quadraticChar F ((2 * a₂ * x + a₁) ^ 2 - d) := by
    calc
      quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀)
        = 1 * quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) := (one_mul _).symm
      _ = quadraticChar F ((2 * a₂) ^ 2) * quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) := by
          rw [quadraticChar_sq_one' h2a₂]
      _ = quadraticChar F ((2 * a₂) ^ 2 * (a₂ * x ^ 2 + a₁ * x + a₀)) := (map_mul _ _ _).symm
      _ = quadraticChar F (a₂ * ((2 * a₂ * x + a₁) ^ 2 - d)) := by
          congr 1
          dsimp only [d]
          ring
      _ = quadraticChar F a₂ * quadraticChar F ((2 * a₂ * x + a₁) ^ 2 - d) := map_mul _ _ _
  simp_rw [hcomplete, ← Finset.mul_sum]
  -- Step 2: reindex along the affine bijection `x ↦ 2 * a₂ * x + a₁`.
  let e : F ≃ F := (Equiv.mulLeft₀ (2 * a₂) h2a₂).trans (Equiv.addRight a₁)
  have hreindex :
      (∑ x : F, quadraticChar F ((2 * a₂ * x + a₁) ^ 2 - d)) =
        ∑ y : F, quadraticChar F (y ^ 2 - d) :=
    Equiv.sum_comp e fun y ↦ quadraticChar F (y ^ 2 - d)
  rw [hreindex]
  -- Step 3: group by squares `u = y ^ 2` via `TauCeti.sum_comp_mul_sq`.
  have hgroup :
      (∑ y : F, quadraticChar F (y ^ 2 - d)) =
        (∑ u : F, quadraticChar F (u - d)) + ∑ u : F, quadraticChar F (u * (u - d)) := by
    have hcomp := TauCeti.sum_comp_mul_sq hF (one_ne_zero' F) (fun u ↦ quadraticChar F (u - d))
    have hrhs (u : F) :
        (1 + quadraticChar F (1 * u)) • quadraticChar F (u - d) =
          quadraticChar F (u - d) + quadraticChar F (u * (u - d)) := by
      rw [one_mul, smul_eq_mul, add_mul, one_mul, ← map_mul]
    simp_rw [hrhs, one_mul] at hcomp
    rw [hcomp, Finset.sum_add_distrib]
  -- Step 4: vanish the shifted sum and evaluate the Jacobi sum via `TauCeti`.
  have hshift : (∑ u : F, quadraticChar F (u - d)) = 0 :=
    (Equiv.sum_comp (Equiv.subRight d) (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have hjacobi :
      (∑ u : F, quadraticChar F (u * (u - d))) =
        if d = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
    have hneg (u : F) :
        quadraticChar F (u * (u - d)) = quadraticChar F (-1) * quadraticChar F (u * (d - u)) := by
      rw [← map_mul]
      congr 1
      ring
    simp_rw [hneg, ← Finset.mul_sum]
    rw [TauCeti.sum_quadraticChar_mul_sub hF d, ← mul_assoc, ← sq,
      quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_mul]
  rw [hgroup, hshift, zero_add, hjacobi]
  split_ifs <;> ring

end FintypeSums

section FiniteSums

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F` of odd characteristic (`ringChar F ≠ 2`), the `finsum` of `quadChar F`
along any nonconstant affine-linear polynomial `a₁ * x + a₀` (`a₁ ≠ 0`) vanishes. -/
theorem finsum_quadChar_linear (hF : ringChar F ≠ 2) {a₁ : F} (ha₁ : a₁ ≠ 0) (a₀ : F) :
    (∑ᶠ x : F, quadChar F (a₁ * x + a₀)) = 0 := by
  classical
  let _ := Fintype.ofFinite F
  rw [finsum_eq_sum_of_fintype]
  simp_rw [quadChar_def]
  exact sum_quadraticChar_linear hF ha₁ a₀

/-- **Complete univariate quadratic polynomial character sum** (`finsum` formulation): over a
finite field `F` of odd characteristic (`ringChar F ≠ 2`), for `a₂ ≠ 0` and discriminant
`d = a₁ ^ 2 - 4 * a₀ * a₂`, `∑ᶠ x : F, quadChar F (a₂ * x ^ 2 + a₁ * x + a₀)` equals
`(Nat.card F - 1) * quadChar F a₂` when `d = 0` and `-quadChar F a₂` when `d ≠ 0`. -/
theorem finsum_quadChar_quadratic (hF : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F)
    [Decidable (a₁ ^ 2 - 4 * a₀ * a₂ = 0)] :
    (∑ᶠ x : F, quadChar F (a₂ * x ^ 2 + a₁ * x + a₀)) =
      if a₁ ^ 2 - 4 * a₀ * a₂ = 0 then ((Nat.card F : ℤ) - 1) * quadChar F a₂
      else -quadChar F a₂ := by
  classical
  let _ := Fintype.ofFinite F
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, quadChar_def]
  simp_rw [quadChar_def]
  convert sum_quadraticChar_quadratic_eq_ite hF ha₂ a₁ a₀

/-- When the discriminant `a₁ ^ 2 - 4 * a₀ * a₂` is nonzero in a finite field `F` of odd
characteristic (`a₂ ≠ 0`), `∑ᶠ x : F, quadChar F (a₂ * x ^ 2 + a₁ * x + a₀) = -quadChar F a₂`. -/
theorem finsum_quadChar_quadratic_of_discrim_ne_zero (hF : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0)
    {a₁ a₀ : F} (hd : a₁ ^ 2 - 4 * a₀ * a₂ ≠ 0) :
    (∑ᶠ x : F, quadChar F (a₂ * x ^ 2 + a₁ * x + a₀)) = -quadChar F a₂ := by
  classical
  rw [finsum_quadChar_quadratic hF ha₂ a₁ a₀, ite_eq_right hd]

/-- When the discriminant `a₁ ^ 2 - 4 * a₀ * a₂` vanishes in a finite field `F` of odd
characteristic (`a₂ ≠ 0`), `∑ᶠ x : F, quadChar F (a₂ * x ^ 2 + a₁ * x + a₀)` equals
`((Nat.card F : ℤ) - 1) * quadChar F a₂`. -/
theorem finsum_quadChar_quadratic_of_discrim_eq_zero (hF : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0)
    {a₁ a₀ : F} (hd : a₁ ^ 2 - 4 * a₀ * a₂ = 0) :
    (∑ᶠ x : F, quadChar F (a₂ * x ^ 2 + a₁ * x + a₀)) =
      ((Nat.card F : ℤ) - 1) * quadChar F a₂ := by
  classical
  rw [finsum_quadChar_quadratic hF ha₂ a₁ a₀, ite_eq_left hd]

end FiniteSums

end PolynomialCharacterSums

/-! ### 4. Hyperelliptic Affine Point Count via the Quadratic Character -/

section HyperellipticPointCount

/-- **Hyperelliptic affine point count** (`Finite` formulation): over a finite field `F` of odd
characteristic (`ringChar F ≠ 2`), for any function `f : F → F`, the cardinality of
`{p : F × F // p.2 ^ 2 = f p.1}` equals `(Nat.card F : ℤ) + ∑ᶠ x : F, quadChar F (f x)` in `ℤ`. -/
theorem natCard_sq_eq_apply_eq_add_finsum_quadChar {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) (f : F → F) :
    (Nat.card {p : F × F // p.2 ^ 2 = f p.1} : ℤ) =
      (Nat.card F : ℤ) + ∑ᶠ x : F, quadChar F (f x) := by
  classical
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  simp_rw [quadChar_def]
  rw [add_comm, ← quadraticChar_card_sqrts_comp hF f]
  congr 1
  exact Fintype.card_subtype _

end HyperellipticPointCount

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses on `ZMod 5` and `GaloisField 5 2` -/

section ConcreteWitnesses

/-- Primality witness `Fact (Nat.Prime 5)` scoped to the concrete `𝔽₅` and `𝔽₂₅` examples. -/
local instance instFactPrimeFiveQuad : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma ringChar_zmod_five_ne_two : ringChar (ZMod 5) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  decide

/-- Concrete nonsquare witness: `quadChar (ZMod 5) 2 = -1`. -/
theorem quadChar_two_zmod_five : quadChar (ZMod 5) 2 = -1 := by
  rw [quadChar_neg_one_iff_not_isSquare]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

/-- Concrete base-change witness: `2` becomes a square in the quadratic extension
`GaloisField 5 2`, so `quadChar (GaloisField 5 2) 2 = 1`. -/
theorem quadChar_two_galoisField_five_two : quadChar (GaloisField 5 2) 2 = 1 := by
  have h := quadChar_natCast_galoisField 5 2 (by decide) (by decide) 2
  simpa only [Nat.cast_ofNat, quadChar_two_zmod_five, even_two.neg_one_pow] using h

/-- Concrete nonzero-discriminant quadratic sum witness on `ZMod 5`:
`∑ᶠ x : ZMod 5, quadChar (ZMod 5) (x ^ 2 - 4) = -1`. -/
theorem finsum_quadChar_sq_sub_four_zmod_five :
    (∑ᶠ x : ZMod 5, quadChar (ZMod 5) (x ^ 2 - 4)) = -1 := by
  have hrew : ∀ x : ZMod 5, x ^ 2 - 4 = 1 * x ^ 2 + 0 * x + (-4) := fun x ↦ by ring
  simp_rw [hrew]
  rw [finsum_quadChar_quadratic_of_discrim_ne_zero ringChar_zmod_five_ne_two
    (one_ne_zero' (ZMod 5)) (by decide), quadChar_one]

/-- Concrete zero-discriminant quadratic sum witness on `ZMod 5`:
`∑ᶠ x : ZMod 5, quadChar (ZMod 5) ((x - 1) ^ 2) = 4`. -/
theorem finsum_quadChar_sub_one_sq_zmod_five :
    (∑ᶠ x : ZMod 5, quadChar (ZMod 5) ((x - 1) ^ 2)) = 4 := by
  have hrew : ∀ x : ZMod 5, (x - 1) ^ 2 = 1 * x ^ 2 + (-2) * x + 1 := fun x ↦ by ring
  simp_rw [hrew]
  rw [finsum_quadChar_quadratic_of_discrim_eq_zero ringChar_zmod_five_ne_two
    (one_ne_zero' (ZMod 5)) (by decide), Nat.card_zmod, quadChar_one]
  norm_num

/-- Concrete hyperelliptic point-count witness on `ZMod 5`: the affine conic `y ^ 2 = x ^ 2 - 4`
over `𝔽₅` has `5 + (-1) = 4` affine points. -/
theorem natCard_sq_eq_sq_sub_four_zmod_five :
    Nat.card {p : ZMod 5 × ZMod 5 // p.2 ^ 2 = p.1 ^ 2 - 4} = 4 := by
  have h := natCard_sq_eq_apply_eq_add_finsum_quadChar ringChar_zmod_five_ne_two
    (fun x : ZMod 5 ↦ x ^ 2 - 4)
  rw [Nat.card_zmod, finsum_quadChar_sq_sub_four_zmod_five] at h
  omega

end ConcreteWitnesses

end FiniteField
