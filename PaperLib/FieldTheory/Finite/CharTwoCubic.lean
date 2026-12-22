module

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Characteristic-Two Quadratic and Depressed Cubic Equations and Quasi-Multiplicative Equivalence

This module develops trace identities, additive character orthogonality, solvability criteria for
quadratic and depressed cubic equations over finite fields of characteristic $2$, cube monomial
permutations, and quasi-multiplicative (QM) equivalence of univariate polynomials over finite
fields under standard Lean axioms:

1. **Trace identities and additive character orthogonality**: Frobenius invariance of the relative
   trace (`FiniteField.trace_pow_natCard`, `FiniteField.trace_sq_eq`), the parity value of
   $\mathrm{Tr}_{F/\mathbb{F}_2}(1)$ according to whether $[F: \mathbb{F}_2]$ is odd or even
   (`FiniteField.trace_one_eq_one_of_odd_finrank`,
   `FiniteField.trace_one_eq_zero_of_even_finrank`), and the additive character orthogonality sum
   $\sum_{\omega \in F} (-1)^{\mathrm{Tr}(\alpha \omega)}$
   (`FiniteField.sum_neg_one_pow_trace_mul`).
2. **Quadratic solvability in characteristic $2$**: for $a \neq 0$, the equation
   $x^2 + a x + b = 0$ has a root in a finite field $F$ of characteristic $2$ if and only if
   $\mathrm{Tr}_{F/\mathbb{F}_2}(a^{-2} b) = 0$ (`FiniteField.exists_quad_root_iff_trace_eq_zero`,
   `FiniteField.not_exists_quad_root_iff_trace_ne_zero`), and $x^2 + x + 1 = 0$ has no root when
   $[F: \mathbb{F}_2]$ is odd (`FiniteField.not_exists_root_X_sq_add_X_add_one_of_odd_finrank`).
3. **Berlekamp–Rumsey–Solomon depressed cubic criterion**: for $b \neq 0$, the depressed cubic
   equation $x^3 + a x + b = 0$ over a finite field $F$ of characteristic $2$ admits a unique root
   in $F$ if and only if $\mathrm{Tr}_{F/\mathbb{F}_2}(a^3 / b^2 + 1) \neq 0$
   (`FiniteField.existsUnique_cubic_root_iff_trace_ne_zero`).
4. **Cube monomial permutations in characteristic $2$**: arithmetic of $\gcd(3, 2^m - 1)$ for even
   and odd $m$ (`FiniteField.gcd_three_two_pow_sub_one_of_even`,
   `FiniteField.coprime_three_two_pow_sub_one_of_odd`) and permutability of $X^3$ when
   $[F: \mathbb{F}_2]$ is odd (`FiniteField.isPermutation_X_cube_of_odd_finrank`).
5. **Quasi-multiplicative equivalence of polynomials**: unreduced and modulo-$(X^{|K|} - X)$
   quasi-multiplicative equivalence (`Polynomial.IsQMEquivalent`, `Polynomial.IsQMEquivalentMod`),
   reflexivity, preservation of `Polynomial.IsPermutation`, and invariance of the number of nonzero
   monomials (`Polynomial.IsQMEquivalent.card_support_eq`,
   `Polynomial.IsQMEquivalentMod.card_support_eq`).

## Main declarations

- `FiniteField.trace_pow_natCard`, `FiniteField.trace_sq_eq`,
  `FiniteField.trace_one_eq_one_of_odd_finrank`, `FiniteField.trace_one_eq_zero_of_even_finrank`,
  `FiniteField.sum_neg_one_pow_trace_mul`
- `FiniteField.exists_quad_root_iff_trace_eq_zero`,
  `FiniteField.not_exists_quad_root_iff_trace_ne_zero`,
  `FiniteField.not_exists_root_X_sq_add_X_add_one_of_odd_finrank`
- `FiniteField.existsUnique_cubic_root_iff_trace_ne_zero`
- `FiniteField.gcd_three_two_pow_sub_one_of_even`,
  `FiniteField.coprime_three_two_pow_sub_one_of_odd`,
  `FiniteField.isPermutation_X_cube_of_odd_finrank`
- `Polynomial.IsQMEquivalent`, `Polynomial.IsQMEquivalent.refl`,
  `Polynomial.IsQMEquivalent.isQMEquivalentMod`, `Polynomial.IsQMEquivalent.isPermutation_iff`,
  `Polynomial.IsQMEquivalent.card_support_eq`, `Polynomial.not_isQMEquivalent_of_card_support_ne`
- `Polynomial.IsQMEquivalentMod`, `Polynomial.IsQMEquivalentMod.refl`,
  `Polynomial.IsQMEquivalentMod.eval_eq`, `Polynomial.IsQMEquivalentMod.isPermutation_iff`,
  `Polynomial.IsQMEquivalentMod.card_support_eq`,
  `Polynomial.not_isQMEquivalentMod_of_card_support_ne`
- `FiniteField.exists_quad_root_zmod_two`, `FiniteField.not_exists_quad_root_zmod_two`,
  `FiniteField.existsUnique_cubic_root_zmod_two`,
  `FiniteField.not_existsUnique_cubic_root_galoisField_two_two`,
  `Polynomial.isQMEquivalent_X_cube_add_one_galoisField_two_three`,
  `Polynomial.not_isQMEquivalent_trinomial_binomial_zmod_two`

*:
  - module overview (following R. Lidl and
    H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997; E. R. Berlekamp,
    H. Rumsey, and G. Solomon, *Inform. and Control* 10 (1967), 553–564; K. S. Williams,
    *J. Number Theory* 7 (1975), 361–365; B. Wu, P. Yuan, C. Ding, and G. Ma,
    *Finite Fields Appl.* 46 (2017), 38–56).
  - `FiniteField.trace_pow_natCard`,
    `FiniteField.trace_sq_eq`, `FiniteField.trace_one_eq_one_of_odd_finrank`,
    `FiniteField.trace_one_eq_zero_of_even_finrank`, `FiniteField.sum_neg_one_pow_trace_mul`
  -
    `FiniteField.exists_quad_root_iff_trace_eq_zero`,
    `FiniteField.not_exists_quad_root_iff_trace_ne_zero`,
    `FiniteField.not_exists_root_X_sq_add_X_add_one_of_odd_finrank`
  -
    `FiniteField.existsUnique_cubic_root_iff_trace_ne_zero`
  -
    `FiniteField.gcd_three_two_pow_sub_one_of_even`,
    `FiniteField.coprime_three_two_pow_sub_one_of_odd`,
    `FiniteField.isPermutation_X_cube_of_odd_finrank`
  - `Polynomial.IsQMEquivalent`,
    `Polynomial.isQMEquivalent_def`, `Polynomial.isQMEquivalent_iff`,
    `Polynomial.IsQMEquivalentMod`, `Polynomial.isQMEquivalentMod_def`,
    `Polynomial.isQMEquivalentMod_iff`
  - `Polynomial.IsQMEquivalent.refl`,
    `Polynomial.IsQMEquivalent.isQMEquivalentMod`,
    `Polynomial.IsQMEquivalent.isPermutation_iff`,
    `Polynomial.IsQMEquivalent.card_support_eq`,
    `Polynomial.not_isQMEquivalent_of_card_support_ne`,
    `Polynomial.IsQMEquivalentMod.refl`, `Polynomial.IsQMEquivalentMod.eval_eq`,
    `Polynomial.IsQMEquivalentMod.isPermutation_iff`,
    `Polynomial.IsQMEquivalentMod.card_support_eq`,
    `Polynomial.not_isQMEquivalentMod_of_card_support_ne`
  -
    `FiniteField.exists_quad_root_zmod_two`, `FiniteField.not_exists_quad_root_zmod_two`,
    `FiniteField.existsUnique_cubic_root_zmod_two`,
    `FiniteField.not_existsUnique_cubic_root_galoisField_two_two`,
    `Polynomial.isQMEquivalent_X_cube_add_one_galoisField_two_three`,
    `Polynomial.not_isQMEquivalent_trinomial_binomial_zmod_two`

## References

* Yunwen Chi, Kangquan Li, Longjiang Qu, *Constructing rotatable permutations of
  $\mathbb{F}_{2^m}^3$ with $3$-homogeneous functions*, arXiv:2401.17094 (2024) (source licensed
  under CC0 1.0).
-/

public section

open Polynomial

namespace FiniteField

/-! ### 1. Trace Identities and Additive Character Orthogonality -/

section TraceAndCharacterSum

private lemma charP_two_of_algebra {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- Frobenius invariance of the relative trace over finite extensions of finite fields:
$\mathrm{Tr}_{F/K}(\alpha^{|K|}) = \mathrm{Tr}_{F/K}(\alpha)$. -/
theorem trace_pow_natCard {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F] (α : F) :
    Algebra.trace K F (α ^ Nat.card K) = Algebra.trace K F α := by
  have hsub : Algebra.trace K F (α ^ Nat.card K - α) = 0 :=
    (FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub (α ^ Nat.card K - α)).mpr ⟨α, rfl⟩
  rwa [map_sub, sub_eq_zero] at hsub

/-- Over a finite field $F$ equipped with an $\mathbb{F}_2$-algebra structure, squaring preserves
the absolute binary trace: $\mathrm{Tr}_{F/\mathbb{F}_2}(x^2) = \mathrm{Tr}_{F/\mathbb{F}_2}(x)$. -/
theorem trace_sq_eq {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  simpa [Nat.card_zmod] using trace_pow_natCard (K := ZMod 2) x

/-- Over a finite field $F$ of characteristic $2$ with odd degree $[F : \mathbb{F}_2]$,
$\mathrm{Tr}_{F/\mathbb{F}_2}(1) = 1$. -/
theorem trace_one_eq_one_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Algebra.trace (ZMod 2) F 1 = 1 := by
  have _ : CharP F 2 := charP_two_of_algebra
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, map_one]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases hm with ⟨k, hk⟩
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2F, zero_mul, zero_add, Nat.cast_one]

/-- Over a finite field $F$ of characteristic $2$ with even degree $[F : \mathbb{F}_2]$,
$\mathrm{Tr}_{F/\mathbb{F}_2}(1) = 0$. -/
theorem trace_one_eq_zero_of_even_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Even (Module.finrank (ZMod 2) F)) :
    Algebra.trace (ZMod 2) F 1 = 0 := by
  have _ : CharP F 2 := charP_two_of_algebra
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, map_zero]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases hm with ⟨k, hk⟩
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, h2F, zero_mul]

private lemma neg_one_pow_zmod_two_add_one (z : ZMod 2) :
    (-1 : ℤ) ^ (z + 1).val = -((-1 : ℤ) ^ z.val) := by
  fin_cases z <;> rfl

/-- Orthogonality of the canonical additive character over any finite field $F$ of characteristic
$2$: $\sum_{\omega \in F} (-1)^{\mathrm{Tr}_{F/\mathbb{F}_2}(\alpha \omega)} = |F|$ if $\alpha = 0$,
and $0$ otherwise. -/
theorem sum_neg_one_pow_trace_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (α : F) :
    ∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * ω)).val =
      if α = 0 then (Fintype.card F : ℤ) else 0 := by
  split_ifs with hα
  · subst hα
    simp
  · obtain ⟨ω₀, hω₀⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := F) 1
    have hsum :
        (∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * ω)).val) =
          ∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * (ω + α⁻¹ * ω₀))).val :=
      (Equiv.sum_comp (Equiv.addRight (α⁻¹ * ω₀))
        (fun ω ↦ (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * ω)).val)).symm
    have hneg :
        (∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * ω)).val) =
          -(∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * ω)).val) := by
      conv_lhs => rw [hsum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have harg : Algebra.trace (ZMod 2) F (α * (ω + α⁻¹ * ω₀)) =
          Algebra.trace (ZMod 2) F (α * ω) + 1 := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hα, one_mul, map_add, hω₀]
      rw [harg, neg_one_pow_zmod_two_add_one]
    omega

end TraceAndCharacterSum

/-! ### 2. Quadratic and Depressed Cubic Root Criteria in Characteristic $2$ -/

section QuadraticAndCubicRoots

/-- Over a finite field $F$ of characteristic $2$, for $a \neq 0$, the quadratic equation
$x^2 + a x + b = 0$ has a solution in $F$ if and only if
$\mathrm{Tr}_{F/\mathbb{F}_2}(a^{-2} b) = 0$. -/
theorem exists_quad_root_iff_trace_eq_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {a b : F} (ha : a ≠ 0) :
    (∃ x : F, x ^ 2 + a * x + b = 0) ↔ Algebra.trace (ZMod 2) F (a⁻¹ ^ 2 * b) = 0 := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have heq : (∃ x : F, x ^ 2 + a * x + b = 0) ↔
      ∃ y : F, y ^ Nat.card (ZMod 2) - y = a⁻¹ ^ 2 * b := by
    rw [Nat.card_zmod]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨a⁻¹ * x, ?_⟩
      have hsub : (a⁻¹ * x) ^ 2 - a⁻¹ * x = (a⁻¹ * x) ^ 2 + a⁻¹ * x := by
        calc (a⁻¹ * x) ^ 2 - a⁻¹ * x = (a⁻¹ * x) ^ 2 + a⁻¹ * x - 2 * (a⁻¹ * x) := by ring
          _ = (a⁻¹ * x) ^ 2 + a⁻¹ * x := by rw [hchar, zero_mul, sub_zero]
      have hmul : a ^ 2 * ((a⁻¹ * x) ^ 2 + a⁻¹ * x) = x ^ 2 + a * x := by
        calc a ^ 2 * ((a⁻¹ * x) ^ 2 + a⁻¹ * x)
            = (a * a⁻¹) ^ 2 * x ^ 2 + (a * a⁻¹) * (a * x) := by ring
          _ = x ^ 2 + a * x := by rw [mul_inv_cancel₀ ha, one_pow, one_mul, one_mul]
      have hx' : x ^ 2 + a * x = b := by
        calc x ^ 2 + a * x = -b := eq_neg_of_add_eq_zero_left hx
          _ = b - 2 * b := by ring
          _ = b := by rw [hchar, zero_mul, sub_zero]
      rw [hsub]
      calc (a⁻¹ * x) ^ 2 + a⁻¹ * x
          = a⁻¹ ^ 2 * (a ^ 2 * ((a⁻¹ * x) ^ 2 + a⁻¹ * x)) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
        _ = a⁻¹ ^ 2 * b := by rw [hmul, hx']
    · rintro ⟨y, hy⟩
      refine ⟨a * y, ?_⟩
      calc (a * y) ^ 2 + a * (a * y) + b
          = a ^ 2 * (y ^ 2 - y) + b + 2 * (a ^ 2 * y) := by ring
        _ = a ^ 2 * (a⁻¹ ^ 2 * b) + b := by rw [hchar, zero_mul, add_zero, hy]
        _ = 2 * b := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, one_mul]; ring
        _ = 0 := by rw [hchar, zero_mul]
  rw [heq, ← FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub]

/-- Over a finite field $F$ of characteristic $2$, for $a \neq 0$, the quadratic equation
$x^2 + a x + b = 0$ has no solution in $F$ if and only if
$\mathrm{Tr}_{F/\mathbb{F}_2}(a^{-2} b) \neq 0$. -/
theorem not_exists_quad_root_iff_trace_ne_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {a b : F} (ha : a ≠ 0) :
    (¬ ∃ x : F, x ^ 2 + a * x + b = 0) ↔ Algebra.trace (ZMod 2) F (a⁻¹ ^ 2 * b) ≠ 0 :=
  not_congr (exists_quad_root_iff_trace_eq_zero ha)

/-- Over a finite field $F$ of characteristic $2$ with odd degree $[F : \mathbb{F}_2]$, the
Artin–Schreier polynomial $x^2 + x + 1$ has no root in $F$. -/
theorem not_exists_root_X_sq_add_X_add_one_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    ¬ ∃ x : F, x ^ 2 + x + 1 = 0 := by
  rintro ⟨x, hx⟩
  have hno := (not_exists_quad_root_iff_trace_ne_zero (a := (1 : F)) (b := (1 : F))
    one_ne_zero).mpr (by simp [trace_one_eq_one_of_odd_finrank hm])
  exact hno ⟨x, by simpa only [one_mul] using hx⟩

private lemma char_two_add_eq_sub {R : Type*} [Ring R] (h2 : (2 : R) = 0) (x y : R) :
    x + y = x - y := by
  have h2y : y + y = 0 := by rw [← two_mul, h2, zero_mul]
  calc x + y = x - y + (y + y) := by abel
    _ = x - y := by rw [h2y, add_zero]

private lemma char_two_neg_eq_self {R : Type*} [Ring R] (h2 : (2 : R) = 0) (x : R) :
    -x = x := by
  have h2x : x + x = 0 := by rw [← two_mul, h2, zero_mul]
  calc -x = x - (x + x) := by abel
    _ = x := by rw [h2x, sub_zero]

private lemma cubic_depressed_separable {F : Type*} [Field F] [CharP F 2] (a : F) {b : F}
    (hb : b ≠ 0) :
    (X ^ 3 + C a * X + C b : F[X]).Separable := by
  have h3 : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 1 + 2 by decide, Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero F 2,
      add_zero]
  refine ⟨C (-b⁻¹), C b⁻¹ * X, ?_⟩
  have hderiv : derivative (X ^ 3 + C a * X + C b) = X ^ 2 + C a := by
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C, h3,
      map_one, one_mul, add_zero]
  rw [hderiv]
  calc C (-b⁻¹) * (X ^ 3 + C a * X + C b) + C b⁻¹ * X * (X ^ 2 + C a)
      = C b⁻¹ * (X * (X ^ 2 + C a) - (X ^ 3 + C a * X + C b)) := by rw [map_neg]; ring
    _ = C b⁻¹ * C (-b) := by rw [map_neg]; congr 1; ring
    _ = C (b⁻¹ * b) := by rw [char_two_neg_eq_self (CharP.cast_eq_zero F 2) b, ← C_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hb, map_one]

private lemma pow_natCard_eq_pow_two_pow (F : Type*) {L : Type*} [Field F] [Finite F] [CharP F 2]
    [Field L] [CharP L 2] (x y : L) :
    (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨k, _, hk⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card, hk, add_pow_char_pow]

private lemma pow_natCard_algebraMap {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L]
    (c : F) : (algebraMap F L c) ^ Nat.card F = algebraMap F L c := by
  have _ : Fintype F := Fintype.ofFinite F
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma prod_three_linear_eq {L : Type*} [CommRing L] (r₁ r₂ r₃ : L) :
    (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X -
        C (r₁ * r₂ * r₃) := by
  simp only [map_add, map_mul]
  ring

private lemma perm_three_unique_iff {L : Type*} [CommRing L] {r₁ r₂ r₃ : L} (hr12 : r₁ ≠ r₂)
    (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) {f : L → L} (hf : Function.Injective f)
    (h1 : f r₁ = r₁ ∨ f r₁ = r₂ ∨ f r₁ = r₃)
    (h2 : f r₂ = r₁ ∨ f r₂ = r₂ ∨ f r₂ = r₃)
    (h3 : f r₃ = r₁ ∨ f r₃ = r₂ ∨ f r₃ = r₃)
    (hS12 : r₁ ^ 2 * r₂ + r₂ ^ 2 * r₃ + r₃ ^ 2 * r₁ ≠
      r₁ * r₂ ^ 2 + r₂ * r₃ ^ 2 + r₃ * r₁ ^ 2) :
    (∃! r : L, (r = r₁ ∨ r = r₂ ∨ r = r₃) ∧ f r = r) ↔
      (f r₁) ^ 2 * f r₂ + (f r₂) ^ 2 * f r₃ + (f r₃) ^ 2 * f r₁ ≠
        r₁ ^ 2 * r₂ + r₂ ^ 2 * r₃ + r₃ ^ 2 * r₁ := by
  rcases h1 with f1 | f1 | f1 <;> rcases h2 with f2 | f2 | f2 <;> rcases h3 with f3 | f3 | f3
  all_goals
    try exact absurd (hf (f1.trans f2.symm)) hr12
    try exact absurd (hf (f1.trans f3.symm)) hr13
    try exact absurd (hf (f2.trans f3.symm)) hr23
  · have hnot : ¬ ∃! r : L, (r = r₁ ∨ r = r₂ ∨ r = r₃) ∧ f r = r := by
      rintro ⟨r, _, hu⟩
      exact hr12 ((hu r₁ ⟨Or.inl rfl, f1⟩).trans (hu r₂ ⟨Or.inr (Or.inl rfl), f2⟩).symm)
    rw [f1, f2, f3]; exact iff_of_false hnot (not_not.mpr rfl)
  · have hyes : ∃! r : L, (r = r₁ ∨ r = r₂ ∨ r = r₃) ∧ f r = r :=
      ⟨r₁, ⟨Or.inl rfl, f1⟩, fun r ⟨hr, hrf⟩ ↦ by
        rcases hr with rfl | rfl | rfl
        · rfl
        · exact absurd (f2.symm.trans hrf) hr23.symm
        · exact absurd (f3.symm.trans hrf) hr23⟩
    rw [f1, f2, f3]; refine iff_of_true hyes ?_; convert hS12.symm using 1; ring
  · have hyes : ∃! r : L, (r = r₁ ∨ r = r₂ ∨ r = r₃) ∧ f r = r :=
      ⟨r₃, ⟨Or.inr (Or.inr rfl), f3⟩, fun r ⟨hr, hrf⟩ ↦ by
        rcases hr with rfl | rfl | rfl
        · exact absurd (hrf.symm.trans f1) hr12
        · exact absurd (hrf.symm.trans f2) hr12.symm
        · rfl⟩
    rw [f1, f2, f3]; refine iff_of_true hyes ?_; convert hS12.symm using 1; ring
  · have hnot : ¬ ∃! r : L, (r = r₁ ∨ r = r₂ ∨ r = r₃) ∧ f r = r := by
      rintro ⟨r, ⟨hr, hrf⟩, _⟩
      rcases hr with rfl | rfl | rfl
      · exact hr12 (f1.symm.trans hrf).symm
      · exact hr23 (f2.symm.trans hrf).symm
      · exact hr13 (f3.symm.trans hrf)
    rw [f1, f2, f3]; exact iff_of_false hnot (not_not.mpr (by ring))
  · have hnot : ¬ ∃! r : L, (r = r₁ ∨ r = r₂ ∨ r = r₃) ∧ f r = r := by
      rintro ⟨r, ⟨hr, hrf⟩, _⟩
      rcases hr with rfl | rfl | rfl
      · exact hr13 (f1.symm.trans hrf).symm
      · exact hr12 (f2.symm.trans hrf)
      · exact hr23 (f3.symm.trans hrf)
    rw [f1, f2, f3]; exact iff_of_false hnot (not_not.mpr (by ring))
  · have hyes : ∃! r : L, (r = r₁ ∨ r = r₂ ∨ r = r₃) ∧ f r = r :=
      ⟨r₂, ⟨Or.inr (Or.inl rfl), f2⟩, fun r ⟨hr, hrf⟩ ↦ by
        rcases hr with rfl | rfl | rfl
        · exact absurd (hrf.symm.trans f1) hr13
        · rfl
        · exact absurd (hrf.symm.trans f3) hr13.symm⟩
    rw [f1, f2, f3]; refine iff_of_true hyes ?_; convert hS12.symm using 1; ring

/-- **Berlekamp–Rumsey–Solomon Criterion**: over a finite field $F$ of characteristic $2$, for
$b \neq 0$, the depressed cubic equation $x^3 + a x + b = 0$ has a unique solution in $F$ if and
only if $\mathrm{Tr}_{F/\mathbb{F}_2}(a^3 / b^2 + 1) \neq 0$. -/
theorem existsUnique_cubic_root_iff_trace_ne_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (a : F) {b : F} (hb : b ≠ 0) :
    (∃! x : F, x ^ 3 + a * x + b = 0) ↔ Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2 + 1) ≠ 0 := by
  classical
  have _ : CharP F 2 := charP_two_of_algebra
  let P : F[X] := X ^ 3 + C a * X + C b
  have hlt : (C a * X + C b).degree < (X ^ 3 : F[X]).degree :=
    lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (degree_C_mul_X_le a) (by simp))
        (lt_of_le_of_lt degree_C_le (by simp)))
  have hP_deg : P.natDegree = 3 := by
    have heq : P = X ^ 3 + (C a * X + C b) := by dsimp [P]; ring
    rw [heq, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hP_monic : P.Monic := by
    have heq : P = X ^ 3 + (C a * X + C b) := by dsimp [P]; ring
    rw [heq]
    exact Monic.add_of_left (monic_X_pow 3) hlt
  let L := P.SplittingField
  have _ : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.symm.toEquiv
  have _ : CharP L 2 :=
    (RingHom.charP_iff (algebraMap F L) (algebraMap F L).injective 2).mp inferInstance
  have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
  let PL : L[X] := P.map (algebraMap F L)
  have hPL_splits : PL.Splits := SplittingField.splits P
  have hPL_sep : PL.Separable := (cubic_depressed_separable a hb).map
  have hPL_monic : PL.Monic := hP_monic.map (algebraMap F L)
  have hcard_roots : Multiset.card PL.roots = 3 := by
    rw [← hPL_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, hP_deg]
  obtain ⟨r₁, r₂, r₃, hroots_eq⟩ := Multiset.card_eq_three.mp hcard_roots
  have hnodup : PL.roots.Nodup := Polynomial.nodup_roots hPL_sep
  rw [hroots_eq] at hnodup
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons, not_or,
    Multiset.mem_singleton, Multiset.nodup_singleton, and_true] at hnodup
  rcases hnodup with ⟨⟨hr12, hr13⟩, hr23⟩
  have hPL_prod : PL =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X -
        C (r₁ * r₂ * r₃) := by
    have hfac := hPL_splits.eq_prod_roots_of_monic hPL_monic
    simp only [hroots_eq, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton] at hfac
    rw [hfac, ← mul_assoc, prod_three_linear_eq]
  have hPL_def : PL = X ^ 3 + C (algebraMap F L a) * X + C (algebraMap F L b) := by
    simp [PL, P]
  have hvieta1 : r₁ + r₂ + r₃ = 0 := by
    have h := congrArg (fun q : L[X] ↦ q.coeff 2) (hPL_def.symm.trans hPL_prod)
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, add_zero, sub_zero, zero_sub] at h
    exact neg_eq_zero.mp h.symm
  have hvieta2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = algebraMap F L a := by
    have h := congrArg (fun q : L[X] ↦ q.coeff 1) (hPL_def.symm.trans hPL_prod)
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      one_ne_zero, ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add, sub_zero] at h
    exact h.symm
  have hvieta3 : r₁ * r₂ * r₃ = algebraMap F L b := by
    have h := congrArg (fun q : L[X] ↦ q.coeff 0) (hPL_def.symm.trans hPL_prod)
    simp [char_two_neg_eq_self h2L] at h
    exact h.symm
  let S₁ : L := r₁ ^ 2 * r₂ + r₂ ^ 2 * r₃ + r₃ ^ 2 * r₁
  let S₂ : L := r₁ * r₂ ^ 2 + r₂ * r₃ ^ 2 + r₃ * r₁ ^ 2
  have hr3_eq : r₃ = r₁ + r₂ := by
    calc r₃ = r₁ + r₂ + r₃ - (r₁ + r₂) := by ring
      _ = -(r₁ + r₂) := by rw [hvieta1, zero_sub]
      _ = r₁ + r₂ := char_two_neg_eq_self h2L _
  have hsq : (r₁ + r₂) ^ 2 = r₁ ^ 2 + r₂ ^ 2 := by
    calc (r₁ + r₂) ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * (r₁ * r₂) := by ring
      _ = r₁ ^ 2 + r₂ ^ 2 := by rw [h2L, zero_mul, add_zero]
  have hS1_eq : S₁ = r₁ ^ 3 + r₁ ^ 2 * r₂ + r₂ ^ 3 := by
    calc S₁ = r₁ ^ 2 * r₂ + r₂ ^ 2 * (r₁ + r₂) + (r₁ + r₂) ^ 2 * r₁ := by
          dsimp [S₁]; rw [hr3_eq]
      _ = r₁ ^ 3 + r₁ ^ 2 * r₂ + r₂ ^ 3 + 2 * (r₁ * r₂ ^ 2) := by rw [hsq]; ring
      _ = r₁ ^ 3 + r₁ ^ 2 * r₂ + r₂ ^ 3 := by rw [h2L, zero_mul, add_zero]
  have hS2_eq : S₂ = r₁ ^ 3 + r₁ * r₂ ^ 2 + r₂ ^ 3 := by
    calc S₂ = r₁ * r₂ ^ 2 + r₂ * (r₁ + r₂) ^ 2 + (r₁ + r₂) * r₁ ^ 2 := by
          dsimp [S₂]; rw [hr3_eq]
      _ = r₁ ^ 3 + r₁ * r₂ ^ 2 + r₂ ^ 3 + 2 * (r₁ ^ 2 * r₂) := by rw [hsq]; ring
      _ = r₁ ^ 3 + r₁ * r₂ ^ 2 + r₂ ^ 3 := by rw [h2L, zero_mul, add_zero]
  have hS_sum : S₁ + S₂ = algebraMap F L b := by
    rw [hS1_eq, hS2_eq, ← hvieta3, hr3_eq]
    calc (r₁ ^ 3 + r₁ ^ 2 * r₂ + r₂ ^ 3) + (r₁ ^ 3 + r₁ * r₂ ^ 2 + r₂ ^ 3)
        = r₁ * r₂ * (r₁ + r₂) + 2 * (r₁ ^ 3 + r₂ ^ 3) := by ring
      _ = r₁ * r₂ * (r₁ + r₂) := by rw [h2L, zero_mul, add_zero]
  have hS_prod : S₁ * S₂ = (algebraMap F L a) ^ 3 + (algebraMap F L b) ^ 2 := by
    have ha_eq : algebraMap F L a = r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by
      rw [← hvieta2, hr3_eq]
      calc r₁ * r₂ + r₂ * (r₁ + r₂) + (r₁ + r₂) * r₁
          = r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + 2 * (r₁ * r₂) := by ring
        _ = r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by rw [h2L, zero_mul, add_zero]
    rw [hS1_eq, hS2_eq, ha_eq, ← hvieta3, hr3_eq]
    calc (r₁ ^ 3 + r₁ ^ 2 * r₂ + r₂ ^ 3) * (r₁ ^ 3 + r₁ * r₂ ^ 2 + r₂ ^ 3)
        = (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) ^ 3 + (r₁ * r₂ * (r₁ + r₂)) ^ 2 -
            2 * (r₁ ^ 5 * r₂ + 3 * r₁ ^ 4 * r₂ ^ 2 + 3 * r₁ ^ 3 * r₂ ^ 3 +
              3 * r₁ ^ 2 * r₂ ^ 4 + r₁ * r₂ ^ 5) := by ring
      _ = (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) ^ 3 + (r₁ * r₂ * (r₁ + r₂)) ^ 2 := by
          rw [h2L, zero_mul, sub_zero]
  let bL : L := algebraMap F L b
  have hbL : bL ≠ 0 := (map_ne_zero (algebraMap F L)).mpr hb
  let U : L := S₁ / bL
  have hU_eq : U ^ 2 + U = algebraMap F L (a ^ 3 / b ^ 2 + 1) := by
    have h1 : S₁ ^ 2 + bL * S₁ = S₁ * S₂ := by
      calc S₁ ^ 2 + bL * S₁ = S₁ ^ 2 + (S₁ + S₂) * S₁ := by
            change S₁ ^ 2 + algebraMap F L b * S₁ = _; rw [hS_sum]
        _ = S₁ * S₂ + 2 * S₁ ^ 2 := by ring
        _ = S₁ * S₂ := by rw [h2L, zero_mul, add_zero]
    calc U ^ 2 + U = (S₁ ^ 2 + bL * S₁) / bL ^ 2 := by dsimp [U]; field_simp [hbL]
      _ = ((algebraMap F L a) ^ 3 + bL ^ 2) / bL ^ 2 := by rw [h1, hS_prod]
      _ = algebraMap F L (a ^ 3 / b ^ 2 + 1) := by
          simp only [bL, map_add, map_div₀, map_pow, map_one]
          dsimp [bL] at hbL
          field_simp [hbL]
  have hroot_mem : ∀ z : L, z ^ 3 + algebraMap F L a * z + bL = 0 ↔
      z = r₁ ∨ z = r₂ ∨ z = r₃ := by
    intro z
    have hev : PL.eval z = 0 ↔ z ∈ PL.roots := by rw [mem_roots hPL_monic.ne_zero, IsRoot]
    have hpol : PL.eval z = z ^ 3 + algebraMap F L a * z + bL := by simp [hPL_def, bL]
    rw [← hpol, hev, hroots_eq]
    simp
  have hmem_F_iff : ∀ z : L, z ∈ Set.range (algebraMap F L) ↔ z ^ Nat.card F = z :=
    fun z ↦ (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap z).symm
  have hσ_root : ∀ {r : L}, (r = r₁ ∨ r = r₂ ∨ r = r₃) →
      (r ^ Nat.card F = r₁ ∨ r ^ Nat.card F = r₂ ∨ r ^ Nat.card F = r₃) := by
    intro r hr
    rw [← hroot_mem] at hr ⊢
    calc (r ^ Nat.card F) ^ 3 + algebraMap F L a * r ^ Nat.card F + bL
        = (r ^ 3) ^ Nat.card F + (algebraMap F L a) ^ Nat.card F * r ^ Nat.card F +
            bL ^ Nat.card F := by
          rw [← pow_mul, mul_comm (Nat.card F) 3, pow_mul, pow_natCard_algebraMap,
            pow_natCard_algebraMap]
      _ = (r ^ 3 + algebraMap F L a * r + bL) ^ Nat.card F := by
          rw [← mul_pow, ← pow_natCard_eq_pow_two_pow F, ← pow_natCard_eq_pow_two_pow F]
      _ = 0 := by rw [hr, zero_pow Nat.card_pos.ne']
  have hσ_inj : Function.Injective (fun z : L ↦ z ^ Nat.card F) := by
    intro z w hzw
    dsimp only at hzw
    have hsub : (z - w) ^ Nat.card F = 0 := by
      rw [← char_two_add_eq_sub h2L z w, pow_natCard_eq_pow_two_pow F, hzw,
        ← pow_natCard_eq_pow_two_pow F, char_two_add_eq_sub h2L, sub_self,
        zero_pow Nat.card_pos.ne']
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hS_pow : S₁ ^ Nat.card F =
      (r₁ ^ Nat.card F) ^ 2 * (r₂ ^ Nat.card F) +
        (r₂ ^ Nat.card F) ^ 2 * (r₃ ^ Nat.card F) +
        (r₃ ^ Nat.card F) ^ 2 * (r₁ ^ Nat.card F) := by
    dsimp [S₁]
    simp only [pow_natCard_eq_pow_two_pow F, mul_pow, ← pow_mul, mul_comm 2 (Nat.card F)]
  have hroot_F_iff : ∀ x : F, x ^ 3 + a * x + b = 0 ↔
      algebraMap F L x = r₁ ∨ algebraMap F L x = r₂ ∨ algebraMap F L x = r₃ := by
    intro x
    rw [← hroot_mem (algebraMap F L x)]
    have hmap : (algebraMap F L x) ^ 3 + algebraMap F L a * algebraMap F L x + bL =
        algebraMap F L (x ^ 3 + a * x + b) := by simp [bL]
    rw [hmap, map_eq_zero_iff (algebraMap F L) (algebraMap F L).injective]
  have huniq_L_iff : (∃! x : F, x ^ 3 + a * x + b = 0) ↔
      ∃! r : L, (r = r₁ ∨ r = r₂ ∨ r = r₃) ∧ r ^ Nat.card F = r := by
    constructor
    · rintro ⟨x, hx, hux⟩
      refine ⟨algebraMap F L x, ⟨(hroot_F_iff x).mp hx, pow_natCard_algebraMap x⟩, ?_⟩
      rintro r ⟨hr, hrf⟩
      obtain ⟨y, rfl⟩ := (hmem_F_iff r).mpr hrf
      rw [hux y ((hroot_F_iff y).mpr hr)]
    · rintro ⟨r, ⟨hr, hrf⟩, hur⟩
      obtain ⟨x, rfl⟩ := (hmem_F_iff r).mpr hrf
      refine ⟨x, (hroot_F_iff x).mpr hr, fun y hy ↦ ?_⟩
      exact (algebraMap F L).injective (hur _ ⟨(hroot_F_iff y).mp hy, pow_natCard_algebraMap y⟩)
  have hS12 : S₁ ≠ S₂ := by
    intro heq
    apply hbL
    calc bL = S₁ + S₂ := hS_sum.symm
      _ = 2 * S₁ := by rw [heq]; ring
      _ = 0 := by rw [h2L, zero_mul]
  have hS1_iff : (∃! x : F, x ^ 3 + a * x + b = 0) ↔ S₁ ^ Nat.card F ≠ S₁ := by
    rw [huniq_L_iff, hS_pow]
    exact perm_three_unique_iff hr12 hr13 hr23 hσ_inj
      (hσ_root (Or.inl rfl)) (hσ_root (Or.inr (Or.inl rfl))) (hσ_root (Or.inr (Or.inr rfl))) hS12
  rw [hS1_iff]
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hU_fix_iff : U ^ Nat.card F = U ↔ Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2 + 1) = 0 := by
    constructor
    · intro hU_fix
      obtain ⟨u, hu⟩ := (hmem_F_iff U).mpr hU_fix
      have hu_eq : u ^ 2 + u = a ^ 3 / b ^ 2 + 1 := by
        apply (algebraMap F L).injective
        rw [map_add, map_pow, hu, hU_eq]
      have htr1 := (exists_quad_root_iff_trace_eq_zero (a := (1 : F))
        (b := a ^ 3 / b ^ 2 + 1) one_ne_zero).mp ⟨u, by
          calc u ^ 2 + 1 * u + (a ^ 3 / b ^ 2 + 1)
              = (u ^ 2 + u) + (a ^ 3 / b ^ 2 + 1) := by ring
            _ = 2 * (a ^ 3 / b ^ 2 + 1) := by rw [hu_eq]; ring
            _ = 0 := by rw [h2F, zero_mul]⟩
      simpa only [inv_one, one_pow, one_mul] using htr1
    · intro htr
      have htr1 : Algebra.trace (ZMod 2) F ((1 : F)⁻¹ ^ 2 * (a ^ 3 / b ^ 2 + 1)) = 0 := by
        simpa only [inv_one, one_pow, one_mul] using htr
      obtain ⟨u, hu⟩ := (exists_quad_root_iff_trace_eq_zero (a := (1 : F)) (b := a ^ 3 / b ^ 2 + 1)
        one_ne_zero).mpr htr1
      have hu' : u ^ 2 + u = a ^ 3 / b ^ 2 + 1 := by
        calc u ^ 2 + u = u ^ 2 + 1 * u + (a ^ 3 / b ^ 2 + 1) - (a ^ 3 / b ^ 2 + 1) := by ring
          _ = -(a ^ 3 / b ^ 2 + 1) := by rw [hu, zero_sub]
          _ = a ^ 3 / b ^ 2 + 1 := char_two_neg_eq_self h2F _
      have hdiff : (U + algebraMap F L u) ^ 2 + (U + algebraMap F L u) = 0 := by
        calc (U + algebraMap F L u) ^ 2 + (U + algebraMap F L u)
            = (U ^ 2 + U) + ((algebraMap F L u) ^ 2 + algebraMap F L u) +
                2 * (U * algebraMap F L u) := by ring
          _ = algebraMap F L (a ^ 3 / b ^ 2 + 1) + algebraMap F L (u ^ 2 + u) := by
              rw [h2L, zero_mul, add_zero, hU_eq, ← map_pow (algebraMap F L) u 2,
                ← map_add (algebraMap F L)]
          _ = 2 * algebraMap F L (a ^ 3 / b ^ 2 + 1) := by rw [hu']; ring
          _ = 0 := by rw [h2L, zero_mul]
      have hfac : (U + algebraMap F L u) * (U + algebraMap F L u + 1) = 0 := by
        calc (U + algebraMap F L u) * (U + algebraMap F L u + 1)
            = (U + algebraMap F L u) ^ 2 + (U + algebraMap F L u) := by ring
          _ = 0 := hdiff
      have hU_mem : U ∈ Set.range (algebraMap F L) := by
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact ⟨u, by calc algebraMap F L u = (U + algebraMap F L u) - U := by ring
            _ = U := by rw [h0, zero_sub, char_two_neg_eq_self h2L U]⟩
        · exact ⟨u + 1, by
            rw [map_add, map_one]
            calc algebraMap F L u + 1 = (U + algebraMap F L u + 1) - U := by ring
              _ = 0 - U := by rw [h1]
              _ = U := by rw [zero_sub, char_two_neg_eq_self h2L U]⟩
      exact (hmem_F_iff U).mp hU_mem
  have hSU : S₁ ^ Nat.card F = S₁ ↔ U ^ Nat.card F = U := by
    have hpow : U ^ Nat.card F = S₁ ^ Nat.card F / bL := by
      rw [div_pow, pow_natCard_algebraMap]
    rw [hpow]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (div_left_inj₀ hbL).mp h⟩
  exact not_congr (hSU.trans hU_fix_iff)

end QuadraticAndCubicRoots

/-! ### 3. Cube Monomial Permutations in Characteristic $2$ -/

section CubePermutation

/-- For every even natural number $m$, $\gcd(3, 2^m - 1) = 3$. -/
theorem gcd_three_two_pow_sub_one_of_even {m : ℕ} (hm : Even m) :
    Nat.gcd 3 (2 ^ m - 1) = 3 := by
  rcases hm with ⟨k, rfl⟩
  have h3dvd : 3 ∣ 2 ^ (k + k) - 1 := by
    have h4 : (2 : ZMod 3) ^ 2 = 1 := rfl
    have hpow : (2 : ZMod 3) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, h4, one_pow]
    have h1 : (1 : ℕ) ≤ 2 ^ (k + k) := Nat.one_le_pow _ _ (by norm_num)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      hpow, sub_self]
  exact Nat.gcd_eq_left h3dvd

/-- For every odd natural number $m$, $\gcd(3, 2^m - 1) = 1$. -/
theorem coprime_three_two_pow_sub_one_of_odd {m : ℕ} (hm : Odd m) :
    Nat.Coprime 3 (2 ^ m - 1) := by
  refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
  intro hdvd
  have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_eq_zero] at hdvd
  rcases hm with ⟨k, rfl⟩
  have hsq : (2 : ZMod 3) ^ 2 = 1 := rfl
  have hpow : (2 : ZMod 3) ^ (2 * k + 1) = 2 := by
    rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
  rw [hpow] at hdvd
  revert hdvd
  decide

/-- Over any finite field $F$ of characteristic $2$ with odd degree $[F : \mathbb{F}_2]$,
$\gcd(3, |F| - 1) = 1$, so the cube monomial $X^3$ is a permutation polynomial of $F$. -/
theorem isPermutation_X_cube_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    (X ^ 3 : F[X]).IsPermutation := by
  have hcard : Nat.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod]
  refine (FiniteField.isPermutation_X_pow_iff (K := F) (n := 3) (by norm_num)).mpr ?_
  rw [hcard]
  exact coprime_three_two_pow_sub_one_of_odd hm

end CubePermutation

end FiniteField

namespace Polynomial

/-! ### 4. Quasi-Multiplicative Equivalence of Polynomials over Finite Fields -/

section QMEquivalence

/-- Two polynomials $F, G \in K[X]$ over a field $K$ of cardinality $q = |K|$ are
*quasi-multiplicatively (QM) equivalent* if there exist an integer $1 \le d \le q - 1$ with
$\gcd(d, q - 1) = 1$ and units $a, c \in K^\times$ such that $F(X) = a G(c X^d)$. -/
def IsQMEquivalent {K : Type*} [Field K] (F G : K[X]) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 1 ∧ Nat.Coprime d (Nat.card K - 1) ∧
    ∃ a c : Kˣ, F = C (a : K) * G.comp (C (c : K) * X ^ d)

/-- Definitional unfolding of `Polynomial.IsQMEquivalent`. -/
theorem isQMEquivalent_def {K : Type*} [Field K] (F G : K[X]) :
    IsQMEquivalent F G =
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 1 ∧ Nat.Coprime d (Nat.card K - 1) ∧
        ∃ a c : Kˣ, F = C (a : K) * G.comp (C (c : K) * X ^ d)) := by
  rfl

/-- Equivalence characterization of `Polynomial.IsQMEquivalent`. -/
@[simp, grind =]
theorem isQMEquivalent_iff {K : Type*} [Field K] {F G : K[X]} :
    IsQMEquivalent F G ↔
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 1 ∧ Nat.Coprime d (Nat.card K - 1) ∧
        ∃ a c : Kˣ, F = C (a : K) * G.comp (C (c : K) * X ^ d) := by
  rfl

/-- Reduced-polynomial *quasi-multiplicative (QM) equivalence* modulo $X^q - X$ ($q = |K|$):
$F(X) \equiv a G(c X^d) \pmod{X^q - X}$ for some $1 \le d \le q - 1$ with $\gcd(d, q - 1) = 1$
and $a, c \in K^\times$. -/
def IsQMEquivalentMod {K : Type*} [Field K] (F G : K[X]) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 1 ∧ Nat.Coprime d (Nat.card K - 1) ∧
    ∃ a c : Kˣ,
      F %ₘ (X ^ Nat.card K - X) =
        (C (a : K) * G.comp (C (c : K) * X ^ d)) %ₘ (X ^ Nat.card K - X)

/-- Definitional unfolding of `Polynomial.IsQMEquivalentMod`. -/
theorem isQMEquivalentMod_def {K : Type*} [Field K] (F G : K[X]) :
    IsQMEquivalentMod F G =
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 1 ∧ Nat.Coprime d (Nat.card K - 1) ∧
        ∃ a c : Kˣ,
          F %ₘ (X ^ Nat.card K - X) =
            (C (a : K) * G.comp (C (c : K) * X ^ d)) %ₘ (X ^ Nat.card K - X)) := by
  rfl

/-- Equivalence characterization of `Polynomial.IsQMEquivalentMod`. -/
@[simp, grind =]
theorem isQMEquivalentMod_iff {K : Type*} [Field K] {F G : K[X]} :
    IsQMEquivalentMod F G ↔
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 1 ∧ Nat.Coprime d (Nat.card K - 1) ∧
        ∃ a c : Kˣ,
          F %ₘ (X ^ Nat.card K - X) =
            (C (a : K) * G.comp (C (c : K) * X ^ d)) %ₘ (X ^ Nat.card K - X) := by
  rfl

/-- Over any finite field $K$, quasi-multiplicative equivalence is reflexive. -/
theorem IsQMEquivalent.refl {K : Type*} [Field K] [Finite K] (F : K[X]) :
    IsQMEquivalent F F := by
  have hcard : 1 < Nat.card K := Finite.one_lt_card
  refine ⟨1, le_rfl, by omega, Nat.coprime_one_left _, 1, 1, ?_⟩
  simp

/-- Unreduced quasi-multiplicative equivalence implies modulo-$(X^{|K|} - X)$ quasi-multiplicative
equivalence. -/
theorem IsQMEquivalent.isQMEquivalentMod {K : Type*} [Field K] {F G : K[X]}
    (h : IsQMEquivalent F G) :
    IsQMEquivalentMod F G := by
  rcases h with ⟨d, hd1, hd2, hcop, a, c, rfl⟩
  exact ⟨d, hd1, hd2, hcop, a, c, rfl⟩

/-- Over any finite field $K$, reduced quasi-multiplicative equivalence is reflexive. -/
theorem IsQMEquivalentMod.refl {K : Type*} [Field K] [Finite K] (F : K[X]) :
    IsQMEquivalentMod F F :=
  (IsQMEquivalent.refl F).isQMEquivalentMod

/-- Pointwise evaluation characterization of `IsQMEquivalentMod` over a finite field $K$:
if $F$ and $G$ are QM-equivalent modulo $X^{|K|} - X$, then there exist $1 \le d \le |K| - 1$ with
$\gcd(d, |K| - 1) = 1$ and $a, c \in K^\times$ such that $F(x) = a G(c x^d)$ for all $x \in K$. -/
theorem IsQMEquivalentMod.eval_eq {K : Type*} [Field K] [Finite K] {F G : K[X]}
    (h : IsQMEquivalentMod F G) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ Nat.card K - 1 ∧ Nat.Coprime d (Nat.card K - 1) ∧
      ∃ a c : Kˣ, ∀ x : K, F.eval x = (a : K) * G.eval ((c : K) * x ^ d) := by
  let _ : Fintype K := Fintype.ofFinite K
  rcases h with ⟨d, hd1, hd2, hcop, a, c, hmod⟩
  rw [Nat.card_eq_fintype_card] at hmod
  have hev := FiniteField.eval_eq_iff_modByMonic_eq.mpr hmod
  refine ⟨d, hd1, hd2, hcop, a, c, fun x ↦ ?_⟩
  simpa [eval_mul, eval_comp] using hev x

private lemma isPermutation_C_mul_X_pow_of_coprime {K : Type*} [Field K] [Finite K] (c : Kˣ)
    {d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime d (Nat.card K - 1)) :
    (C (c : K) * X ^ d : K[X]).IsPermutation := by
  have hpow : (X ^ d : K[X]).IsPermutation :=
    (FiniteField.isPermutation_X_pow_iff (K := K) (Nat.pos_of_ne_zero (by omega))).mpr hcop
  have hlin : (C (c : K) * X : K[X]).IsPermutation := c.isUnit.isPermutation_C_mul_X
  simpa [mul_comp, C_comp, X_comp] using hlin.comp hpow

/-- Quasi-multiplicative equivalence modulo $X^{|K|} - X$ over a finite field $K$ preserves
permutation polynomials. -/
theorem IsQMEquivalentMod.isPermutation_iff {K : Type*} [Field K] [Finite K] {F G : K[X]}
    (h : IsQMEquivalentMod F G) :
    F.IsPermutation ↔ G.IsPermutation := by
  obtain ⟨d, hd1, _, hcop, a, c, hev⟩ := h.eval_eq
  have hinner : Function.Bijective (fun x : K ↦ (c : K) * x ^ d) := by
    have hp := isPermutation_C_mul_X_pow_of_coprime c hd1 hcop
    rw [Polynomial.isPermutation_iff] at hp
    simpa [eval_mul, eval_C, eval_X_pow] using hp
  have houter : Function.Bijective (fun y : K ↦ (a : K) * y) := by
    have hp := a.isUnit.isPermutation_C_mul_X
    rw [Polynomial.isPermutation_iff] at hp
    simpa [eval_mul, eval_C, eval_X] using hp
  rw [Polynomial.isPermutation_iff, Polynomial.isPermutation_iff]
  have hfun : (fun x : K ↦ F.eval x) =
      (fun y : K ↦ (a : K) * y) ∘ (fun z : K ↦ G.eval z) ∘ (fun x : K ↦ (c : K) * x ^ d) := by
    ext x
    exact hev x
  rw [hfun]
  constructor
  · intro hcomp
    have hbg : Function.Bijective ((fun z : K ↦ G.eval z) ∘ (fun x : K ↦ (c : K) * x ^ d)) :=
      ⟨fun x y hxy ↦ hcomp.1 (congrArg (fun y ↦ (a : K) * y) hxy),
       fun y ↦ by obtain ⟨x, hx⟩ := hcomp.2 ((a : K) * y); exact ⟨x, houter.1 hx⟩⟩
    have heq : (fun z : K ↦ G.eval z) =
        ((fun z : K ↦ G.eval z) ∘ (fun x : K ↦ (c : K) * x ^ d)) ∘
          (Equiv.ofBijective _ hinner).symm := by
      ext z
      exact (congrArg G.eval ((Equiv.ofBijective _ hinner).apply_symm_apply z)).symm
    rw [heq]
    exact hbg.comp (Equiv.ofBijective _ hinner).symm.bijective
  · intro hG
    exact houter.comp (hG.comp hinner)

/-- Unreduced quasi-multiplicative equivalence over a finite field $K$ preserves permutation
polynomials. -/
theorem IsQMEquivalent.isPermutation_iff {K : Type*} [Field K] [Finite K] {F G : K[X]}
    (h : IsQMEquivalent F G) :
    F.IsPermutation ↔ G.IsPermutation :=
  h.isQMEquivalentMod.isPermutation_iff

private lemma monic_X_pow_card_sub_X {K : Type*} [Field K] [Finite K] :
    (X ^ Nat.card K - X : K[X]).Monic := by
  apply Monic.sub_of_left (monic_X_pow (Nat.card K))
  rw [degree_X, degree_X_pow]
  exact_mod_cast Finite.one_lt_card (α := K)

private lemma natDegree_X_pow_card_sub_X {K : Type*} [Field K] [Finite K] :
    (X ^ Nat.card K - X : K[X]).natDegree = Nat.card K :=
  natDegree_X_pow_sub_X (Finite.one_lt_card (α := K))

private lemma degree_lt_X_pow_card_sub_X_of_natDegree_lt {K : Type*} [Field K] [Finite K]
    {P : K[X]} (hP : P.natDegree < Nat.card K) :
    P.degree < (X ^ Nat.card K - X : K[X]).degree := by
  refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
  rw [Polynomial.degree_eq_natDegree (monic_X_pow_card_sub_X (K := K)).ne_zero,
    natDegree_X_pow_card_sub_X]
  exact_mod_cast hP

private lemma sum_modByMonic_eq {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (g : R[X]) :
    (∑ i ∈ s, f i) %ₘ g = ∑ i ∈ s, f i %ₘ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_modByMonic, ih]

private lemma X_pow_modByMonic_X_pow_card_sub_X {K : Type*} [Field K] [Finite K] {m : ℕ}
    (hm : 1 ≤ m) :
    (X ^ m : K[X]) %ₘ (X ^ Nat.card K - X) = X ^ ((m - 1) % (Nat.card K - 1) + 1) := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hmon : (X ^ Nat.card K - X : K[X]).Monic := monic_X_pow_card_sub_X
  induction m using Nat.strong_induction_on with | ind m ih =>
  by_cases hm_lt : m < Nat.card K
  · rw [Nat.mod_eq_of_lt (by omega : m - 1 < Nat.card K - 1), Nat.sub_add_cancel hm]
    exact (modByMonic_eq_self_iff hmon).mpr
      (degree_lt_X_pow_card_sub_X_of_natDegree_lt (by simpa [natDegree_X_pow] using hm_lt))
  · have hm_ge : Nat.card K ≤ m := not_lt.mp hm_lt
    let m' := m - (Nat.card K - 1)
    have hm'_pos : 1 ≤ m' := by omega
    have hm'_lt : m' < m := by omega
    have hdiff : (X ^ m : K[X]) - X ^ m' = X ^ (m' - 1) * (X ^ Nat.card K - X) := by
      have hexp1 : m = (m' - 1) + Nat.card K := by omega
      have hexp2 : m' = (m' - 1) + 1 := by omega
      calc (X ^ m : K[X]) - X ^ m' = X ^ ((m' - 1) + Nat.card K) - X ^ ((m' - 1) + 1) := by
            rw [← hexp1, ← hexp2]
        _ = X ^ (m' - 1) * X ^ Nat.card K - X ^ (m' - 1) * X := by rw [pow_add, pow_add, pow_one]
        _ = X ^ (m' - 1) * (X ^ Nat.card K - X) := by rw [← mul_sub]
    have hzero : ((X ^ m : K[X]) - X ^ m') %ₘ (X ^ Nat.card K - X) = 0 := by
      rw [hdiff, mul_self_modByMonic hmon]
    rw [sub_modByMonic, sub_eq_zero] at hzero
    rw [hzero, ih m' hm'_lt hm'_pos]
    congr 2
    rw [show m - 1 = (m' - 1) + (Nat.card K - 1) by omega, Nat.add_mod_right]

private lemma card_support_sum_C_mul_X_pow {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (c : ι → K) (e : ι → ℕ) (hc : ∀ i ∈ s, c i ≠ 0) (he : Set.InjOn e s) :
    (∑ i ∈ s, C (c i) * X ^ e i).support.card = s.card := by
  classical
  have hsupp : (∑ i ∈ s, C (c i) * X ^ e i).support = s.image e := by
    ext k
    rw [Polynomial.mem_support_iff, Finset.mem_image]
    change (Polynomial.lcoeff K k) (∑ i ∈ s, C (c i) * X ^ e i) ≠ 0 ↔ _
    rw [map_sum]
    simp only [lcoeff_apply, coeff_C_mul_X_pow]
    constructor
    · intro hk
      by_contra hnot
      apply hk
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      split_ifs with hik
      · exact (hnot ⟨i, hi, hik.symm⟩).elim
      · rfl
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.sum_eq_single i]
      · simpa using hc i hi
      · intro j hj hji
        split_ifs with hji_e
        · exact (hji (he hj hi hji_e.symm)).elim
        · rfl
      · intro hi_not
        exact (hi_not hi).elim
  rw [hsupp, Finset.card_image_of_injOn he]

private lemma C_mul_comp_C_mul_X_pow {K : Type*} [CommRing K] (a c : K) (d : ℕ) (G : K[X]) :
    C a * G.comp (C c * X ^ d) =
      ∑ k ∈ G.support, C (a * G.coeff k * c ^ k) * X ^ (d * k) := by
  conv_lhs => rw [G.as_sum_support_C_mul_X_pow, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow, ← C_pow, ← pow_mul]
  simp only [C_mul, mul_assoc]

/-- Quasi-multiplicatively equivalent polynomials have the exact same number of nonzero monomial
terms. -/
theorem IsQMEquivalent.card_support_eq {K : Type*} [Field K] {F G : K[X]}
    (h : IsQMEquivalent F G) :
    F.support.card = G.support.card := by
  rcases h with ⟨d, hd1, _, _, a, c, rfl⟩
  rw [C_mul_comp_C_mul_X_pow]
  refine card_support_sum_C_mul_X_pow G.support _ _ ?_ ?_
  · intro k hk
    exact mul_ne_zero (mul_ne_zero a.ne_zero (G.mem_support_iff.mp hk)) (pow_ne_zero k c.ne_zero)
  · intro k₁ _ k₂ _ hk
    exact Nat.mul_left_cancel hd1 hk

/-- Reduced quasi-multiplicatively equivalent polynomials of degree strictly less than $|K|$ have
the exact same number of nonzero monomial terms. -/
theorem IsQMEquivalentMod.card_support_eq {K : Type*} [Field K] [Finite K] {F G : K[X]}
    (hF : F.natDegree < Nat.card K) (hG : G.natDegree < Nat.card K)
    (h : IsQMEquivalentMod F G) :
    F.support.card = G.support.card := by
  rcases h with ⟨d, hd1, _, hcop, a, c, hmod⟩
  have hmon : (X ^ Nat.card K - X : K[X]).Monic := monic_X_pow_card_sub_X
  have hF_eq : F %ₘ (X ^ Nat.card K - X) = F :=
    (modByMonic_eq_self_iff hmon).mpr (degree_lt_X_pow_card_sub_X_of_natDegree_lt hF)
  let σ : ℕ → ℕ := fun k ↦ if k = 0 then 0 else (d * k - 1) % (Nat.card K - 1) + 1
  have hcomp_mod :
      (C (a : K) * G.comp (C (c : K) * X ^ d)) %ₘ (X ^ Nat.card K - X) =
        ∑ k ∈ G.support, C ((a : K) * G.coeff k * (c : K) ^ k) * X ^ σ k := by
    rw [C_mul_comp_C_mul_X_pow, sum_modByMonic_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [mul_zero, pow_zero, σ, ↓reduceIte]
      have h1_mod : (1 : K[X]) %ₘ (X ^ Nat.card K - X) = 1 :=
        (modByMonic_eq_self_iff hmon).mpr
          (degree_lt_X_pow_card_sub_X_of_natDegree_lt (by simp))
      rw [h1_mod, mul_one]
    · rw [X_pow_modByMonic_X_pow_card_sub_X (Nat.mul_pos hd1 (Nat.pos_of_ne_zero hk0))]
      simp [σ, hk0]
  rw [hF_eq, hcomp_mod] at hmod
  rw [hmod]
  refine card_support_sum_C_mul_X_pow G.support _ σ ?_ ?_
  · intro k hk
    exact mul_ne_zero (mul_ne_zero a.ne_zero (G.mem_support_iff.mp hk)) (pow_ne_zero k c.ne_zero)
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_lt : k₁ < Nat.card K :=
      lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k₁ hk₁) hG
    have hk₂_lt : k₂ < Nat.card K :=
      lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k₂ hk₂) hG
    by_cases h1 : k₁ = 0
    · by_cases h2 : k₂ = 0
      · exact h1.trans h2.symm
      · simp only [σ, h1, h2, ↓reduceIte] at heq
        omega
    · by_cases h2 : k₂ = 0
      · simp only [σ, h1, h2, ↓reduceIte] at heq
        omega
      · simp only [σ, h1, h2, ↓reduceIte] at heq
        have hmod_k (k : ℕ) (hk : k ≠ 0) :
            d * k ≡ (d * k - 1) % (Nat.card K - 1) + 1 [MOD (Nat.card K - 1)] := by
          have hm := (Nat.mod_modEq (d * k - 1) (Nat.card K - 1)).symm.add_right 1
          rwa [Nat.sub_add_cancel (Nat.mul_pos hd1 (Nat.pos_of_ne_zero hk))] at hm
        have hcong : d * k₁ ≡ d * k₂ [MOD (Nat.card K - 1)] :=
          (hmod_k k₁ h1).trans (by rw [Nat.add_right_cancel heq]; exact (hmod_k k₂ h2).symm)
        have hk_cong : k₁ ≡ k₂ [MOD (Nat.card K - 1)] :=
          Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
        rcases le_total k₁ k₂ with hle | hle
        · have h0 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).mp hk_cong) (by omega)
          omega
        · have h0 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).mp hk_cong.symm) (by omega)
          omega

/-- Two polynomials in $K[X]$ with different numbers of nonzero terms are not
quasi-multiplicatively equivalent. -/
theorem not_isQMEquivalent_of_card_support_ne {K : Type*} [Field K] {F G : K[X]}
    (h : F.support.card ≠ G.support.card) : ¬ IsQMEquivalent F G :=
  fun hqm ↦ h hqm.card_support_eq

/-- Two reduced polynomials $F, G \in K[X]$ of degree $< |K|$ with different numbers of nonzero
terms are not quasi-multiplicatively equivalent modulo $X^{|K|} - X$. -/
theorem not_isQMEquivalentMod_of_card_support_ne {K : Type*} [Field K] [Finite K] {F G : K[X]}
    (hF : F.natDegree < Nat.card K) (hG : G.natDegree < Nat.card K)
    (h : F.support.card ≠ G.support.card) : ¬ IsQMEquivalentMod F G :=
  fun hqm ↦ h (hqm.card_support_eq hF hG)

end QMEquivalence

end Polynomial

/-! ### 5. Concrete Finite-Field Witnesses -/

namespace FiniteField

/-- Over $\mathbb{F}_2$, the quadratic equation $x^2 + x = 0$ admits a root. -/
theorem exists_quad_root_zmod_two : ∃ x : ZMod 2, x ^ 2 + 1 * x + 0 = 0 :=
  ⟨0, by decide⟩

/-- Over $\mathbb{F}_2$, the Artin–Schreier equation $x^2 + x + 1 = 0$ admits no root. -/
theorem not_exists_quad_root_zmod_two : ¬ ∃ x : ZMod 2, x ^ 2 + 1 * x + 1 = 0 := by
  decide

/-- Over $\mathbb{F}_2$, the depressed cubic equation $x^3 + 1 = 0$ has a unique solution. -/
theorem existsUnique_cubic_root_zmod_two : ∃! x : ZMod 2, x ^ 3 + 0 * x + 1 = 0 := by
  refine ⟨1, by decide, fun y hy ↦ ?_⟩
  fin_cases y
  · exact absurd hy (by decide)
  · rfl

/-- Over $\mathbb{F}_{2^2}$, $\mathrm{Tr}_{\mathbb{F}_{2^2}/\mathbb{F}_2}(1) = 0$ because
$[\mathbb{F}_{2^2} : \mathbb{F}_2] = 2$ is even, so the depressed cubic equation $x^3 + 1 = 0$
does not admit a unique solution in $\mathbb{F}_{2^2}$. -/
theorem not_existsUnique_cubic_root_galoisField_two_two :
    ¬ ∃! x : GaloisField 2 2, x ^ 3 + 0 * x + 1 = 0 := by
  rw [existsUnique_cubic_root_iff_trace_ne_zero (0 : GaloisField 2 2) one_ne_zero]
  have htr : Algebra.trace (ZMod 2) (GaloisField 2 2) 1 = 0 := by
    apply trace_one_eq_zero_of_even_finrank
    rw [GaloisField.finrank 2 (by decide)]
    exact ⟨1, rfl⟩
  simp [htr]

end FiniteField

namespace Polynomial

/-- Over $\mathbb{F}_{2^3}$, $X^3 + 1$ and $X + 1$ are quasi-multiplicatively equivalent via
$d = 3$ ($\gcd(3, 2^3 - 1) = \gcd(3, 7) = 1$) and $a = c = 1$. -/
theorem isQMEquivalent_X_cube_add_one_galoisField_two_three :
    IsQMEquivalent (X ^ 3 + 1 : (GaloisField 2 3)[X]) (X + 1) := by
  refine ⟨3, by decide, ?_, ?_, 1, 1, ?_⟩
  · rw [GaloisField.card 2 3 (by decide)]
    decide
  · rw [GaloisField.card 2 3 (by decide)]
    decide
  · simp

/-- Over $\mathbb{F}_2$, the trinomial $X^3 + X + 1$ and the binomial $X + 1$ have distinct
monomial support cardinalities ($3 \neq 2$), hence are not quasi-multiplicatively equivalent. -/
theorem not_isQMEquivalent_trinomial_binomial_zmod_two :
    ¬ IsQMEquivalent (X ^ 3 + X + 1 : (ZMod 2)[X]) (X + 1) := by
  apply not_isQMEquivalent_of_card_support_ne
  intro hcard
  have h1 : (X ^ 3 + X + 1 : (ZMod 2)[X]).support = {3, 1, 0} := by
    ext n
    simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    rcases n with _ | _ | _ | _ | n
    · decide
    · decide
    · decide
    · decide
    · simp [show n + 4 ≠ 3 by omega]
  have h2 : (X + 1 : (ZMod 2)[X]).support = {1, 0} := by
    ext n
    simp only [mem_support_iff, coeff_add, coeff_X, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    rcases n with _ | _ | n
    · decide
    · decide
    · simp
  rw [h1, h2] at hcard
  revert hcard
  decide

end Polynomial
