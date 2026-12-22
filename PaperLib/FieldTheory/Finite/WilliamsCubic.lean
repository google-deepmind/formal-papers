/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.QuadraticWalsh
public import PaperLib.FieldTheory.Finite.WilliamsPolynomial

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Characteristic-2 Cubic Root-Counting over Finite Fields (Williams's Criterion)

This module establishes Williams's cubic root-counting trichotomy over finite fields of
characteristic $2$ and cardinality $2^n$ ($n \ge 1$) for depressed cubics $X^3 + X + a$
($a \neq 0$), building directly on `PaperLib.FieldTheory.Finite.WilliamsPolynomial` and
`PaperLib.FieldTheory.Finite.QuadraticWalsh`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Frobenius equivariance of `Polynomial.williamsPoly`**:
   over any commutative semiring $R$ of characteristic $2$, evaluating `williamsPoly k` commutes
   with squaring (`FiniteField.eval_williamsPoly_pow_two`) and with $2^r$-th powers
   (`FiniteField.eval_williamsPoly_pow_two_pow`).
2. **Williams's characteristic-$2$ cubic root-counting trichotomy**:
   over any finite field $K$ of characteristic $2$ and cardinality $2^n$ ($n \ge 1$), for every
   $a \neq 0$ in $K$, the multiset `(X ^ 3 + X + C a : K[X]).roots` satisfies:
   - `(X ^ 3 + X + C a : K[X]).roots.card = 1` iff `relTrace 2 1 n (a⁻¹ + 1) = 1`
     (and, given `[Algebra (ZMod 2) K]`, iff `Algebra.trace (ZMod 2) K (a⁻¹ + 1) = 1`);
   - `(X ^ 3 + X + C a : K[X]).roots.card = 3` iff `(williamsPoly n).eval a = 0`;
   - `(X ^ 3 + X + C a : K[X]).roots.card = 0` iff
     `relTrace 2 1 n (a⁻¹ + 1) ≠ 1 ∧ (williamsPoly n).eval a ≠ 0`
     (and, given `[Algebra (ZMod 2) K]`, iff
     `Algebra.trace (ZMod 2) K (a⁻¹ + 1) ≠ 1 ∧ (williamsPoly n).eval a ≠ 0`).
3. **Irreducibility criterion at $a = 1$**:
   when $|K| = 2^m$ and $3 \nmid m$, the equation $z^3 + z + 1 = 0$ has no solution in $K$
   (`FiniteField.no_roots_X_cube_add_X_add_one_of_not_dvd`).

## Main results

* `FiniteField.eval_williamsPoly_pow_two`, `FiniteField.eval_williamsPoly_pow_two_pow`:
  Frobenius equivariance of `Polynomial.williamsPoly` in characteristic $2$.
* `FiniteField.card_roots_X_cube_add_X_add_C_eq_one_iff`,
  `FiniteField.card_roots_X_cube_add_X_add_C_eq_one_iff_trace`:
  unique-root criterion for $X^3 + X + a$ over $\mathbb{F}_{2^n}$.
* `FiniteField.card_roots_X_cube_add_X_add_C_eq_three_iff`:
  three-distinct-roots criterion $p_n(a) = 0$.
* `FiniteField.card_roots_X_cube_add_X_add_C_eq_zero_iff`,
  `FiniteField.card_roots_X_cube_add_X_add_C_eq_zero_iff_trace`:
  no-root criterion over $\mathbb{F}_{2^n}$.
* `FiniteField.no_roots_X_cube_add_X_add_one_of_not_dvd`:
  nonexistence of roots of $z^3 + z + 1$ in $\mathbb{F}_{2^m}$ when $3 \nmid m$.

## References

* K. S. Williams, *Note on cubics over $\mathrm{GF}(2^n)$ and $\mathrm{GF}(3^n)$*,
  J. Number Theory **7** (1975), no. 4, 361–365.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer, Ch. V–VI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Kirpa Garg, Sartaj Ul Hasan, Pantelimon Stanica, *The differential properties of certain
  permutation polynomials over finite fields*, arXiv:2310.20205 (2023) (source licensed under CC
  BY 4.0).

## Tags

finite field, characteristic two, depressed cubic, Williams polynomial, root counting
-/

public section

open Finset Polynomial

namespace FiniteField

section FrobeniusEquivariance

/-- Over any commutative semiring $R$ of characteristic $2$, evaluating Williams's polynomial
$p_k(X)$ commutes with squaring: $p_k(a^2) = p_k(a)^2$. -/
theorem eval_williamsPoly_pow_two {R : Type*} [CommSemiring R] [CharP R 2] (k : ℕ) (a : R) :
    (williamsPoly k).eval (a ^ 2) = ((williamsPoly k).eval a) ^ 2 := by
  have _ : ExpChar R 2 := ExpChar.prime Nat.prime_two
  change (williamsPoly k).eval (frobenius R 2 a) = frobenius R 2 ((williamsPoly k).eval a)
  rw [← eval_map_apply (frobenius R 2) a, map_williamsPoly]

/-- Over any commutative semiring $R$ of characteristic $2$, evaluating Williams's polynomial
$p_k(X)$ commutes with $2^r$-th powers: $p_k(a^{2^r}) = p_k(a)^{2^r}$. -/
theorem eval_williamsPoly_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2]
    (k r : ℕ) (a : R) :
    (williamsPoly k).eval (a ^ (2 ^ r)) = ((williamsPoly k).eval a) ^ (2 ^ r) := by
  have _ : ExpChar R 2 := ExpChar.prime Nat.prime_two
  change (williamsPoly k).eval (iterateFrobenius R 2 r a) =
    iterateFrobenius R 2 r ((williamsPoly k).eval a)
  rw [← eval_map_apply (iterateFrobenius R 2 r) a, map_williamsPoly]

end FrobeniusEquivariance

section WilliamsCubicHelpers

private lemma finrank_zmod_two_eq {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {n : ℕ} (hcard : Nat.card K = 2 ^ n) :
    Module.finrank (ZMod 2) K = n := by
  have _ : NeZero (2 : ℕ) := ⟨two_ne_zero⟩
  have hnat : Nat.card K = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) K :=
    Module.natCard_eq_pow_finrank
  rw [hcard, Nat.card_zmod] at hnat
  exact Nat.pow_right_injective le_rfl hnat.symm

private lemma relTrace_two_one_eq_zero_or_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    {n : ℕ} (hcard : Nat.card K = 2 ^ n) (x : K) :
    relTrace 2 1 n x = 0 ∨ relTrace 2 1 n x = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  rw [relTrace_one_eq_algebraMap_trace 2 (finrank_zmod_two_eq hcard) x]
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · left; rfl
    · right; rfl
  rcases hz2 (Algebra.trace (ZMod 2) K x) with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

private lemma mem_range_algebraMap_algClosure_iff {K : Type*} [Field K] [Finite K]
    {n : ℕ} (hcard : Nat.card K = 2 ^ n) (z : AlgebraicClosure K) :
    z ∈ Set.range (algebraMap K (AlgebraicClosure K)) ↔ z ^ (2 ^ n) = z := by
  rw [← hcard]
  exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
    (K := K) (L := AlgebraicClosure K) z).symm

private lemma charTwo_pow_two_pow_add_self {L : Type*} [CommRing L] [CharP L 2]
    (k : ℕ) (z : L) :
    z ^ (2 ^ k) + z = ∑ i ∈ Finset.range k, (z ^ 2 + z) ^ (2 ^ i) := by
  let _ : ExpChar L 2 := ExpChar.prime Nat.prime_two
  induction k with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ, pow_mul, ← ih]
    have hz2 : (z ^ 2 + z) ^ (2 ^ k) = (z ^ (2 ^ k)) ^ 2 + z ^ (2 ^ k) := by
      rw [add_pow_expChar_pow, ← pow_mul, mul_comm 2, pow_mul]
    have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
    rw [hz2]
    linear_combination -z ^ (2 ^ k) * h2

private lemma algClosure_frob_on_root_eq_inv_of_trace_one {K : Type*} [Field K] [Finite K]
    [CharP K 2] {n : ℕ} (hcard : Nat.card K = 2 ^ n)
    {a : K} (ha : a ≠ 0) (t : AlgebraicClosure K) (ht0 : t ≠ 0)
    (hta : t + t⁻¹ = algebraMap K (AlgebraicClosure K) a) :
    (t ^ (2 ^ n) = t ↔ relTrace 2 1 n a⁻¹ = 0) ∧
    (t ^ (2 ^ n) = t⁻¹ ↔ relTrace 2 1 n a⁻¹ = 1) := by
  let L := AlgebraicClosure K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  let _ : ExpChar L 2 := ExpChar.prime Nat.prime_two
  let aL : L := algebraMap K L a
  have haL : aL ≠ 0 := show (algebraMap K L) a ≠ 0 from
    by simpa using (FaithfulSMul.algebraMap_injective K L).ne ha
  have ht1 : t ≠ 1 := by
    intro h1
    rw [h1, inv_one, CharTwo.add_self_eq_zero] at hta
    exact haL hta.symm
  -- Step 1: Express `Tr(a⁻¹)` via the Artin-Schreier element `(t + 1)⁻¹`.
  have hw_def : (t + 1)⁻¹ ^ 2 + (t + 1)⁻¹ = aL⁻¹ := by
    have ht1_ne : t + 1 ≠ 0 := fun h0 ↦ ht1 (CharTwo.add_eq_zero.mp h0)
    have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
    have hcalc : (t + 1) ^ 2 = t ^ 2 + 1 := by simpa using add_pow_expChar t (1 : L) 2
    have hsum : ((t + 1)⁻¹) ^ 2 + (t + 1)⁻¹ = t * ((t + 1) ^ 2)⁻¹ := by
      field_simp [ht1_ne]
      linear_combination h2
    have hmul : (t + t⁻¹) * t = t ^ 2 + 1 := by field_simp [ht0]
    rw [hsum, hcalc, ← hmul, hta, mul_inv]
    change t * (aL⁻¹ * t⁻¹) = aL⁻¹
    rw [mul_left_comm, mul_inv_cancel₀ ht0, mul_one]
  have htr_eq : algebraMap K L (relTrace 2 1 n a⁻¹) =
      ∑ i ∈ Finset.range n, (aL⁻¹) ^ (2 ^ i) := by
    rw [relTrace_def, Nat.div_one, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [one_mul, map_pow, map_inv₀]
  have hsum_w : ((t + 1)⁻¹) ^ (2 ^ n) + (t + 1)⁻¹ = algebraMap K L (relTrace 2 1 n a⁻¹) := by
    rw [charTwo_pow_two_pow_add_self n (t + 1)⁻¹, htr_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_def]
  -- Step 2: Show `t ^ (2 ^ n) ∈ {t, t⁻¹}` by applying `2 ^ n`-Frobenius to `t² + aL*t + 1 = 0`.
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  have hfrob_t : t ^ (2 ^ n) = t ∨ t ^ (2 ^ n) = t⁻¹ := by
    have hquad_t : t ^ 2 + aL * t + 1 = 0 := by
      have h := congrArg (· * t) hta
      field_simp [ht0] at h
      linear_combination h + (t * aL) * h2L
    have haL_fix : aL ^ (2 ^ n) = aL := by
      let _ := Fintype.ofFinite K
      rw [← map_pow, ← hcard, Nat.card_eq_fintype_card, pow_card]
    have hpow : (t ^ (2 ^ n)) ^ 2 + aL * (t ^ (2 ^ n)) + 1 = 0 := by
      have hpow_quad := congrArg (· ^ (2 ^ n)) hquad_t
      simp only [add_pow_expChar_pow, mul_pow, one_pow, zero_pow (pow_ne_zero n two_ne_zero),
        haL_fix, ← pow_mul, mul_comm 2 (2 ^ n)] at hpow_quad
      rwa [pow_mul] at hpow_quad
    have hfactor : (t ^ (2 ^ n) - t) * (t ^ (2 ^ n) - t⁻¹) = 0 := by
      have hprod : (t ^ (2 ^ n) - t) * (t ^ (2 ^ n) - t⁻¹) =
          (t ^ (2 ^ n)) ^ 2 - (t + t⁻¹) * t ^ (2 ^ n) + 1 := by
        field_simp [ht0]; ring
      rwa [hprod, hta, CharTwo.sub_eq_add]
    exact (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp
  -- Step 3: Couple `t ^ (2 ^ n) = t` vs `t⁻¹` to `relTrace 2 1 n a⁻¹ ∈ {0, 1}`.
  have htr_01 : relTrace 2 1 n a⁻¹ = 0 ∨ relTrace 2 1 n a⁻¹ = 1 :=
    relTrace_two_one_eq_zero_or_one hcard a⁻¹
  have ht_eq_0 : t ^ (2 ^ n) = t ↔ relTrace 2 1 n a⁻¹ = 0 := by
    constructor
    · intro ht_fix
      have hw_fix : ((t + 1)⁻¹) ^ (2 ^ n) = (t + 1)⁻¹ := by
        rw [inv_pow, add_pow_expChar_pow, one_pow, ht_fix]
      rw [hw_fix, CharTwo.add_self_eq_zero] at hsum_w
      exact FaithfulSMul.algebraMap_injective K L (by simpa using hsum_w.symm)
    · intro htr0
      rw [htr0, map_zero, CharTwo.add_eq_zero] at hsum_w
      have hw_fix : ((t + 1)⁻¹) ^ (2 ^ n) = (t + 1)⁻¹ := hsum_w
      rw [inv_pow, add_pow_expChar_pow, one_pow, inv_inj] at hw_fix
      exact add_right_cancel hw_fix
  have ht_eq_inv : t ^ (2 ^ n) = t⁻¹ ↔ relTrace 2 1 n a⁻¹ = 1 := by
    have hne : t ≠ t⁻¹ := fun heq ↦ charTwo_sq_ne_one ht1 (by
      rw [sq]; nth_rw 2 [heq]; exact mul_inv_cancel₀ ht0)
    constructor
    · intro ht_inv
      rcases htr_01 with h0 | h1
      · exact absurd ((ht_eq_0.mpr h0).symm.trans ht_inv) hne
      · exact h1
    · intro htr1
      rcases hfrob_t with ht_fix | ht_inv
      · exact absurd (htr1 ▸ ht_eq_0.mp ht_fix) one_ne_zero
      · exact ht_inv
  exact ⟨ht_eq_0, ht_eq_inv⟩

private lemma relTrace_one_one_eq_ite {K : Type*} [Field K] [CharP K 2] (n : ℕ) :
    relTrace 2 1 n (1 : K) = if Even n then 0 else 1 := by
  rw [relTrace_def, Nat.div_one]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, one_pow]
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬ Even (k + 1) := by simp [hk, parity_simps]
      simp [hk, hk1]
    · have hk1 : Even (k + 1) := by simp [Nat.not_even_iff_odd.mpr hk, parity_simps]
      simp [Nat.not_even_iff_odd.mpr hk, hk1, CharTwo.add_self_eq_zero]

private lemma cube_roots_in_1ωω2 {L : Type*} [Field L] {ω : L}
    (hω2 : ω ^ 2 + ω + 1 = 0) (hω3 : ω ^ 3 = 1) {z : L} (hz3 : z ^ 3 = 1) :
    z = 1 ∨ z = ω ∨ z = ω ^ 2 := by
  have hfac_z : (z - 1) * (z - ω) * (z - ω ^ 2) = 0 := by
    have h1ω : 1 + ω + ω ^ 2 = 0 := by linear_combination hω2
    have heq : (z - 1) * (z - ω) * (z - ω ^ 2) =
        z ^ 3 - (1 + ω + ω ^ 2) * z ^ 2 + (ω + ω ^ 2 + ω ^ 3) * z - ω ^ 3 := by ring
    have h23 : ω + ω ^ 2 + ω ^ 3 = 0 := by rw [hω3]; linear_combination h1ω
    rw [heq, h1ω, h23, hω3, hz3]
    ring
  rcases mul_eq_zero.mp hfac_z with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma card_finset3_all_iff {L : Type*} {r0 r1 r2 : L} {P : L → Prop} [DecidablePred P]
    {Q : Prop} (h0 : P r0 ↔ Q) (h1 : P r1 ↔ Q) (h2 : P r2 ↔ Q) :
    ((if P r0 then 1 else 0) + (if P r1 then 1 else 0) + (if P r2 then 1 else 0) = 1 ↔ False) ∧
    ((if P r0 then 1 else 0) + (if P r1 then 1 else 0) + (if P r2 then 1 else 0) = 3 ↔ Q) ∧
    ((if P r0 then 1 else 0) + (if P r1 then 1 else 0) + (if P r2 then 1 else 0) = 0 ↔ ¬ Q) := by
  by_cases hQ : Q
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h0.mpr hQ) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (h1.mpr hQ) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (h2.mpr hQ) h)]
    simp [hQ]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h0.mp h) hQ),
      ite_eq_right_iff.mpr (fun h ↦ absurd (h1.mp h) hQ),
      ite_eq_right_iff.mpr (fun h ↦ absurd (h2.mp h) hQ)]
    simp [hQ]

private lemma card_finset3_of_cube_root {L : Type*} [Field L] [CharP L 2]
    {ω z : L} (hω2 : ω ^ 2 + ω + 1 = 0) (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1) (hz3 : z ^ 3 = 1)
    {P : Fin 3 → Prop} [DecidablePred P]
    (h0 : P 0 ↔ z = 1) (h1 : P 1 ↔ ω * z = 1) (h2 : P 2 ↔ ω ^ 2 * z = 1) :
    (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) = 1 := by
  have hω_sq_ne1 : ω ^ 2 ≠ 1 := charTwo_sq_ne_one hω1
  rcases cube_roots_in_1ωω2 hω2 hω3 hz3 with rfl | rfl | rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h0.mpr rfl) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd ((mul_one ω).symm.trans (h1.mp h)) hω1),
      ite_eq_right_iff.mpr (fun h ↦ absurd ((mul_one (ω ^ 2)).symm.trans (h2.mp h)) hω_sq_ne1)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h0.mp h) hω1),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [← sq] using h1.mp h) hω_sq_ne1),
      ite_eq_left_iff.mpr (fun h ↦ absurd (h2.mpr (by rw [← pow_succ, hω3])) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h0.mp h) hω_sq_ne1),
      ite_eq_left_iff.mpr (fun h ↦ absurd (h1.mpr (by rw [← pow_succ', hω3])) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by
        have hh := h2.mp h
        rwa [← pow_add, show 2 + 2 = 3 + 1 by decide, pow_add, pow_one, hω3, one_mul] at hh)
        hω1)]

private lemma separable_X_cube_add_X_add_C {K : Type*} [Field K] [CharP K 2]
    {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]) ≠ 0 ∧ (X ^ 3 + X + C a : K[X]).Separable := by
  have hne0 : (X ^ 3 + X + C a : K[X]) ≠ 0 := by
    intro h0
    have he := congrArg (fun p : K[X] ↦ p.coeff 3) h0
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_C, ite_true, coeff_zero] at he
    norm_num at he
  have hsep : (X ^ 3 + X + C a : K[X]).Separable := by
    have hder : (X ^ 3 + X + C a : K[X]).derivative = X ^ 2 + 1 := by
      simp only [derivative_add, derivative_pow, derivative_X, mul_one, derivative_C, add_zero]
      have h3 : C ((3 : ℕ) : K) = 1 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add,
          show ((2 : ℕ) : K) = 0 from CharTwo.two_eq_zero, zero_add, Nat.cast_one, map_one]
      rw [h3, one_mul, show (3 : ℕ) - 1 = 2 from rfl]
    rw [Polynomial.Separable, hder]
    have hid : (X ^ 3 + X + C a : K[X]) - X * (X ^ 2 + 1) = C a := by ring
    refine ⟨C a⁻¹, -X * C a⁻¹, ?_⟩
    calc
      C a⁻¹ * (X ^ 3 + X + C a) + (-X * C a⁻¹) * (X ^ 2 + 1)
        = C a⁻¹ * ((X ^ 3 + X + C a) - X * (X ^ 2 + 1)) := by ring
      _ = C a⁻¹ * C a := by rw [hid]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  exact ⟨hne0, hsep⟩

private lemma algClosure_cubeRoot_frob {L : Type*} [Field L] {ω : L} (hω3 : ω ^ 3 = 1) (n : ℕ) :
    (Even n → ω ^ (2 ^ n) = ω) ∧ (Odd n → ω ^ (2 ^ n) = ω⁻¹) := by
  have hω_inv : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hω3])
  have hω_even_pow : ∀ k : ℕ, ω ^ (4 ^ k) = ω := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one, hω3, one_mul]
  constructor
  · rintro ⟨k, hk⟩
    rw [hk, ← two_mul, pow_mul, show 2 ^ 2 = 4 by decide, hω_even_pow]
  · rintro ⟨k, hk⟩
    rw [hk, pow_add, pow_one, pow_mul, pow_mul 2 2 k, show 2 ^ 2 = 4 by decide,
      hω_even_pow, hω_inv]

private lemma eval_williamsPoly_eq_zero_iff_pow_williamsExp {K : Type*} [Field K] [CharP K 2]
    {n : ℕ} (hn : 1 ≤ n) {a : K} {t : AlgebraicClosure K} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hta : t + t⁻¹ = algebraMap K (AlgebraicClosure K) a) :
    (williamsPoly n).eval a = 0 ↔ t ^ williamsExp n = 1 := by
  let L := AlgebraicClosure K
  have h0 := williamsPoly_eval_add_inv ht0 n hn
  have hta' : algebraMap K L ((williamsPoly n).eval a) = (williamsPoly n).eval (t + t⁻¹) := by
    rw [hta, ← eval_map_apply (algebraMap K L) a, map_williamsPoly]
  have ht_add1_ne : t + 1 ≠ 0 := fun h0 ↦ ht1 (CharTwo.add_eq_zero.mp h0)
  have ht_pow_ne : t ^ ((williamsExp n + 1) / 2) ≠ 0 := pow_ne_zero _ ht0
  rw [← (FaithfulSMul.algebraMap_injective K L).eq_iff, map_zero, hta']
  constructor
  · intro hev
    rw [hev, mul_zero] at h0
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left ht_add1_ne)
  · intro htp
    rw [htp, CharTwo.add_self_eq_zero, mul_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left ht_pow_ne

private lemma card_roots_eq_fin3_sum {K : Type*} [Field K] [Finite K] [CharP K 2]
    {a : K} (ha : a ≠ 0) {r0 r1 r2 : AlgebraicClosure K}
    [DecidablePred (· ∈ Set.range (algebraMap K (AlgebraicClosure K)))]
    (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr12 : r1 ≠ r2)
    (hroots : ∀ x : K, (X ^ 3 + X + C a : K[X]).eval x = 0 ↔
      algebraMap K (AlgebraicClosure K) x = r0 ∨
      algebraMap K (AlgebraicClosure K) x = r1 ∨
      algebraMap K (AlgebraicClosure K) x = r2) :
    let L := AlgebraicClosure K
    let rFun : Fin 3 → L := fun i ↦ match i with | 0 => r0 | 1 => r1 | 2 => r2
    (X ^ 3 + X + C a : K[X]).roots.card =
      (if rFun 0 ∈ Set.range (algebraMap K L) then 1 else 0) +
      (if rFun 1 ∈ Set.range (algebraMap K L) then 1 else 0) +
      (if rFun 2 ∈ Set.range (algebraMap K L) then 1 else 0) := by
  classical
  let L := AlgebraicClosure K
  let _ := Fintype.ofFinite K
  obtain ⟨hP_ne0, hP_sep⟩ := separable_X_cube_add_X_add_C ha
  have hP_nodup : (X ^ 3 + X + C a : K[X]).roots.Nodup := nodup_roots hP_sep
  have hinj := FaithfulSMul.algebraMap_injective K L
  let S : Finset L := {r0, r1, r2} ∩ (Finset.univ : Finset K).image (algebraMap K L)
  have hcard_roots : (X ^ 3 + X + C a : K[X]).roots.card = S.card := by
    rw [← Multiset.toFinset_card_of_nodup hP_nodup]
    refine Finset.card_bij (fun x _ ↦ algebraMap K L x) ?_ (fun _ _ _ _ h ↦ hinj h) ?_
    · intro x hx
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot] at hx
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image]
      exact ⟨(hroots x).mp hx, ⟨x, Finset.mem_univ x, rfl⟩⟩
    · intro z hz
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hz
      rcases hz with ⟨hz_r, ⟨x, _, rfl⟩⟩
      refine ⟨x, ?_, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      exact (hroots x).mpr hz_r
  have himg : ∀ u : L, u ∈ (Finset.univ : Finset K).image (algebraMap K L) ↔
      u ∈ Set.range (algebraMap K L) := fun _ ↦ by simp
  let rFun : Fin 3 → L := fun i ↦ match i with | 0 => r0 | 1 => r1 | 2 => r2
  let T : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦
    rFun i ∈ Set.range (algebraMap K L)
  have hST : S.card = T.card := by
    refine (Finset.card_bij (fun i _ ↦ rFun i) ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_filter] at hi
      fin_cases i <;> simp [S, rFun, Finset.mem_inter, himg, hi.2]
    · intro i₁ _ i₂ _ heq
      fin_cases i₁ <;> fin_cases i₂ <;> first
        | rfl
        | exact absurd heq hr01
        | exact absurd heq hr02
        | exact absurd heq hr12
        | exact absurd heq.symm hr01
        | exact absurd heq.symm hr02
        | exact absurd heq.symm hr12
    · intro z hz
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, himg]
        at hz
      rcases hz with ⟨(rfl | rfl | rfl), hz_ran⟩
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hz_ran⟩, rfl⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hz_ran⟩, rfl⟩
      · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hz_ran⟩, rfl⟩
  rw [hcard_roots, hST, show T.card = ∑ i : Fin 3,
    if rFun i ∈ Set.range (algebraMap K L) then 1 else 0 from Finset.card_filter _ _,
    Fin.sum_univ_three]

private lemma trichotomy_of_all_roots_iff {K : Type*} [Field K] {n : ℕ}
    {a : K} {t : AlgebraicClosure K}
    [DecidablePred (· ∈ Set.range (algebraMap K (AlgebraicClosure K)))]
    (htr_ne1 : relTrace 2 1 n (a⁻¹ + 1) ≠ 1)
    {r0 r1 r2 : AlgebraicClosure K}
    (hcard_eq : (X ^ 3 + X + C a : K[X]).roots.card =
      (if r0 ∈ Set.range (algebraMap K (AlgebraicClosure K)) then 1 else 0) +
      (if r1 ∈ Set.range (algebraMap K (AlgebraicClosure K)) then 1 else 0) +
      (if r2 ∈ Set.range (algebraMap K (AlgebraicClosure K)) then 1 else 0))
    (h0 : r0 ∈ Set.range (algebraMap K (AlgebraicClosure K)) ↔ t ^ williamsExp n = 1)
    (h1 : r1 ∈ Set.range (algebraMap K (AlgebraicClosure K)) ↔ t ^ williamsExp n = 1)
    (h2 : r2 ∈ Set.range (algebraMap K (AlgebraicClosure K)) ↔ t ^ williamsExp n = 1) :
    ((X ^ 3 + X + C a : K[X]).roots.card = 1 ↔ relTrace 2 1 n (a⁻¹ + 1) = 1) ∧
    ((X ^ 3 + X + C a : K[X]).roots.card = 3 ↔ t ^ williamsExp n = 1) ∧
    ((X ^ 3 + X + C a : K[X]).roots.card = 0 ↔
      relTrace 2 1 n (a⁻¹ + 1) ≠ 1 ∧ t ^ williamsExp n ≠ 1) := by
  classical
  have hall := card_finset3_all_iff h0 h1 h2
  rw [hcard_eq]
  exact ⟨⟨fun h ↦ False.elim (hall.1.mp h), fun h ↦ absurd h htr_ne1⟩, hall.2.1,
    ⟨fun h ↦ ⟨htr_ne1, hall.2.2.mp h⟩, fun ⟨_, h⟩ ↦ hall.2.2.mpr h⟩⟩

private lemma card_roots_X_cube_add_X_add_C_trichotomy {K : Type*} [Field K] [Finite K]
    [CharP K 2] {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n)
    {a : K} (ha : a ≠ 0) :
    let roots := (X ^ 3 + X + C a : K[X]).roots
    (roots.card = 1 ↔ relTrace 2 1 n (a⁻¹ + 1) = 1) ∧
    (roots.card = 3 ↔ (williamsPoly n).eval a = 0) ∧
    (roots.card = 0 ↔ relTrace 2 1 n (a⁻¹ + 1) ≠ 1 ∧ (williamsPoly n).eval a ≠ 0) := by
  classical
  let L := AlgebraicClosure K
  let _ : ExpChar L 2 := ExpChar.prime Nat.prime_two
  -- Step 1: Split `X ^ 3 + X + a` in `AlgebraicClosure K` via `t, y, ω`.
  obtain ⟨t, y, ω, ht0, ht1, hta, hy3, hω2, hω1, hω3, hr01, hr02, hr12, _, hroots⟩ :=
    exists_cubic_split_algClosure ha
  let rFun : Fin 3 → L := fun i ↦ match i with
    | 0 => y + y⁻¹
    | 1 => ω * y + (ω * y)⁻¹
    | 2 => ω ^ 2 * y + (ω ^ 2 * y)⁻¹
  have hy0 : y ≠ 0 := fun h0 ↦ ht0 (by rw [← hy3, h0]; norm_num)
  have hω0 : ω ≠ 0 := fun h0 ↦ one_ne_zero (α := L) (by simp [h0] at hω2)
  have hcard_roots := card_roots_eq_fin3_sum ha hr01 hr02 hr12 hroots
  change (X ^ 3 + X + C a : K[X]).roots.card =
    (if rFun 0 ∈ Set.range (algebraMap K L) then 1 else 0) +
    (if rFun 1 ∈ Set.range (algebraMap K L) then 1 else 0) +
    (if rFun 2 ∈ Set.range (algebraMap K L) then 1 else 0) at hcard_roots
  -- Step 2: Characterize `r_j ∈ K` and `p_n(a) = 0` in terms of `2 ^ n`-Frobenius on `y` and `t`.
  have hmem_range_iff : ∀ u : L, u ≠ 0 →
      (u + u⁻¹ ∈ Set.range (algebraMap K L) ↔ u ^ (2 ^ n) = u ∨ u ^ (2 ^ n) = u⁻¹) := by
    intro u hu0
    rw [mem_range_algebraMap_algClosure_iff hcard, add_pow_expChar_pow, inv_pow,
      add_inv_eq_add_inv_iff (pow_ne_zero (2 ^ n) hu0) hu0]
  have h_ω_frob := algClosure_cubeRoot_frob hω3 n
  have hfrob_on_t := algClosure_frob_on_root_eq_inv_of_trace_one hcard ha t ht0 hta
  have htr_add_one : relTrace 2 1 n (a⁻¹ + 1) = relTrace 2 1 n a⁻¹ + relTrace 2 1 n (1 : K) :=
    relTrace_add 2 1 n a⁻¹ 1
  have hwill_zero : (williamsPoly n).eval a = 0 ↔ t ^ williamsExp n = 1 :=
    eval_williamsPoly_eq_zero_iff_pow_williamsExp hn ht0 ht1 hta
  -- Step 3: Lift Frobenius action on `u = ω ^ j * y` (`u ^ 3 = t`) to `t`.
  have hu_frob_to_t : ∀ u : L, u ^ 3 = t →
      (u ^ (2 ^ n) = u → t ^ (2 ^ n) = t) ∧ (u ^ (2 ^ n) = u⁻¹ → t ^ (2 ^ n) = t⁻¹) := by
    intro u hu3
    refine ⟨fun huf ↦ ?_, fun hui ↦ ?_⟩
    · rw [← hu3, ← pow_mul, mul_comm, pow_mul, huf]
    · rw [← hu3, ← pow_mul, mul_comm, pow_mul, hui, inv_pow]
  have ht_ne_inv : t ^ (2 ^ n) = t → ∀ u : L, u ^ 3 = t → u ^ (2 ^ n) ≠ u⁻¹ := by
    intro ht_fix u hu3 hui
    have ht_inv := (hu_frob_to_t u hu3).2 hui
    exact charTwo_sq_ne_one ht1 (by calc t ^ 2 = t * t := sq t
      _ = t ^ (2 ^ n) * t := by rw [ht_fix]
      _ = t⁻¹ * t := by rw [ht_inv]
      _ = 1 := inv_mul_cancel₀ ht0)
  have ht_ne_fix : t ^ (2 ^ n) = t⁻¹ → ∀ u : L, u ^ 3 = t → u ^ (2 ^ n) ≠ u := by
    intro ht_inv u hu3 huf
    have ht_fix := (hu_frob_to_t u hu3).1 huf
    exact charTwo_sq_ne_one ht1 (by calc t ^ 2 = t * t := sq t
      _ = t ^ (2 ^ n) * t := by rw [ht_fix]
      _ = t⁻¹ * t := by rw [ht_inv]
      _ = 1 := inv_mul_cancel₀ ht0)
  have hj_pow_cube : ∀ j : Fin 3, (ω ^ (j : ℕ) * y) ^ 3 = t := fun j ↦ by
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) 3, pow_mul, hω3, one_pow, one_mul, hy3]
  have hj_ne0 : ∀ j : Fin 3, ω ^ (j : ℕ) * y ≠ 0 := fun j ↦
    mul_ne_zero (pow_ne_zero j hω0) hy0
  have hj_eq_r : ∀ j : Fin 3,
      (ω ^ (j : ℕ) * y) + (ω ^ (j : ℕ) * y)⁻¹ = rFun j := fun j ↦ by
    fin_cases j <;> simp [rFun]
  have h1pow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  -- Step 4: Analyze the four `(parity of n) × (Tr(a⁻¹) ∈ {0, 1})` branches.
  have hcase :
      ((X ^ 3 + X + C a : K[X]).roots.card = 1 ↔ relTrace 2 1 n (a⁻¹ + 1) = 1) ∧
      ((X ^ 3 + X + C a : K[X]).roots.card = 3 ↔ t ^ williamsExp n = 1) ∧
      ((X ^ 3 + X + C a : K[X]).roots.card = 0 ↔
        relTrace 2 1 n (a⁻¹ + 1) ≠ 1 ∧ t ^ williamsExp n ≠ 1) := by
    have htr_1 := relTrace_one_one_eq_ite (K := K) n
    have htr_01 : relTrace 2 1 n a⁻¹ = 0 ∨ relTrace 2 1 n a⁻¹ = 1 :=
      relTrace_two_one_eq_zero_or_one hcard a⁻¹
    have hω_inv : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hω3])
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · have hnt : relTrace 2 1 n (1 : K) = 0 := by simp [htr_1, hn_even]
      have htr_add : relTrace 2 1 n (a⁻¹ + 1) = relTrace 2 1 n a⁻¹ := by
        rw [htr_add_one, hnt, add_zero]
      have hωf := h_ω_frob.1 hn_even
      have hm_eq := (three_mul_williamsExp_eq n).1 hn_even
      rcases htr_01 with htr0 | htr1
      · -- Case 1: `n` even and `Tr(a⁻¹) = 0` (`0` or `3` roots).
        have ht_fix : t ^ (2 ^ n) = t := hfrob_on_t.1.mpr htr0
        have h_no_inv := ht_ne_inv ht_fix
        have hy_fix_iff : y ^ (2 ^ n) = y ↔ t ^ williamsExp n = 1 := by
          have hy_sub : y ^ (2 ^ n - 1) = t ^ williamsExp n := by
            rw [show 2 ^ n - 1 = 3 * williamsExp n by omega, pow_mul, hy3]
          constructor
          · intro hyf
            rw [← hy_sub]
            exact mul_right_cancel₀ hy0
              (by rw [← pow_succ, Nat.sub_add_cancel h1pow, hyf, one_mul])
          · intro htm
            rw [← hy_sub] at htm
            calc y ^ (2 ^ n) = y ^ (2 ^ n - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel h1pow]
              _ = y := by rw [htm, one_mul]
        have hr_iff : ∀ j : Fin 3,
            rFun j ∈ Set.range (algebraMap K L) ↔ t ^ williamsExp n = 1 := by
          intro j
          rw [← hj_eq_r j, hmem_range_iff _ (hj_ne0 j)]
          have hωjf : (ω ^ (j : ℕ)) ^ (2 ^ n) = ω ^ (j : ℕ) := by
            rw [← pow_mul, mul_comm (j : ℕ), pow_mul, hωf]
          constructor
          · rintro (hf | hi)
            · rw [mul_pow, hωjf] at hf
              exact hy_fix_iff.mp (mul_left_cancel₀ (pow_ne_zero _ hω0) hf)
            · exact absurd hi (h_no_inv _ (hj_pow_cube j))
          · intro h
            left
            rw [mul_pow, hωjf, hy_fix_iff.mpr h]
        have htr_ne1 : relTrace 2 1 n (a⁻¹ + 1) ≠ 1 := by
          rw [htr_add, htr0]; exact zero_ne_one
        exact trichotomy_of_all_roots_iff htr_ne1 hcard_roots (hr_iff 0) (hr_iff 1) (hr_iff 2)
      · -- Case 2: `n` even and `Tr(a⁻¹) = 1` (unique root).
        have ht_inv : t ^ (2 ^ n) = t⁻¹ := hfrob_on_t.2.mpr htr1
        have htm_ne1 : t ^ williamsExp n ≠ 1 := by
          intro htm
          have hpow_next : t ^ (3 * williamsExp n + 1) = t := by
            rw [pow_succ, pow_mul', htm, one_pow, one_mul]
          rw [hm_eq, ht_inv] at hpow_next
          exact charTwo_sq_ne_one ht1 (by
            rw [sq]; nth_rw 2 [← hpow_next]; exact mul_inv_cancel₀ ht0)
        have hcube_val : (y ^ (2 ^ n + 1)) ^ 3 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hy3, pow_succ, ht_inv, inv_mul_cancel₀ ht0]
        have h_no_fix := ht_ne_fix ht_inv
        have hr_iff : ∀ j : Fin 3, rFun j ∈ Set.range (algebraMap K L) ↔
            ω ^ (2 * (j : ℕ)) * y ^ (2 ^ n + 1) = 1 := by
          intro j
          have hωjf : (ω ^ (j : ℕ)) ^ (2 ^ n) = ω ^ (j : ℕ) := by
            rw [← pow_mul, mul_comm (j : ℕ), pow_mul, hωf]
          rw [← hj_eq_r j, hmem_range_iff _ (hj_ne0 j)]
          have hstep : (ω ^ (j : ℕ) * y) ^ (2 ^ n) = (ω ^ (j : ℕ) * y)⁻¹ ↔
              ω ^ (2 * (j : ℕ)) * y ^ (2 ^ n + 1) = 1 := by
            calc
              (ω ^ (j : ℕ) * y) ^ (2 ^ n) = (ω ^ (j : ℕ) * y)⁻¹
                ↔ (ω ^ (j : ℕ) * y) ^ (2 ^ n) * (ω ^ (j : ℕ) * y) = 1 :=
                  ⟨fun h ↦ by rw [h, inv_mul_cancel₀ (hj_ne0 j)],
                    fun h ↦ eq_inv_of_mul_eq_one_left h⟩
              _ ↔ ω ^ (2 * (j : ℕ)) * y ^ (2 ^ n + 1) = 1 := by
                  rw [mul_pow, hωjf, two_mul, pow_add, pow_succ]
                  constructor <;> intro h <;> linear_combination h
          exact ⟨fun h ↦ h.elim (fun hf ↦ absurd hf (h_no_fix _ (hj_pow_cube j))) hstep.mp,
            fun h ↦ Or.inr (hstep.mpr h)⟩
        have htr_eq1 : relTrace 2 1 n (a⁻¹ + 1) = 1 := by rw [htr_add, htr1]
        have hS1 : (X ^ 3 + X + C a : K[X]).roots.card = 1 := by
          rw [hcard_roots]
          have h0 : rFun 0 ∈ Set.range (algebraMap K L) ↔ y ^ (2 ^ n + 1) = 1 := by
            have hh := hr_iff 0
            rwa [Fin.val_zero, mul_zero, pow_zero, one_mul] at hh
          have h1 : rFun 2 ∈ Set.range (algebraMap K L) ↔ ω * y ^ (2 ^ n + 1) = 1 := by
            have hh := hr_iff 2
            rwa [Fin.val_two, show 2 * 2 = 3 + 1 by decide, pow_add, pow_one, hω3, one_mul] at hh
          have h2 : rFun 1 ∈ Set.range (algebraMap K L) ↔ ω ^ 2 * y ^ (2 ^ n + 1) = 1 := by
            have hh := hr_iff 1
            rwa [Fin.val_one, mul_one] at hh
          have hperm : (if rFun 0 ∈ Set.range (algebraMap K L) then 1 else 0) +
              (if rFun 1 ∈ Set.range (algebraMap K L) then 1 else 0) +
              (if rFun 2 ∈ Set.range (algebraMap K L) then 1 else 0) =
              (if rFun 0 ∈ Set.range (algebraMap K L) then 1 else 0) +
              (if rFun 2 ∈ Set.range (algebraMap K L) then 1 else 0) +
              (if rFun 1 ∈ Set.range (algebraMap K L) then 1 else 0) := by omega
          rw [hperm]
          exact card_finset3_of_cube_root (z := y ^ (2 ^ n + 1))
            (P := fun i : Fin 3 ↦ rFun (match i with | 0 => 0 | 1 => 2 | 2 => 1) ∈
              Set.range (algebraMap K L))
            hω2 hω1 hω3 hcube_val h0 h1 h2
        simp [hS1, htr_eq1, htm_ne1]
    · have hnt : relTrace 2 1 n (1 : K) = 1 := by simp [htr_1, Nat.not_even_iff_odd.mpr hn_odd]
      have htr_add : relTrace 2 1 n (a⁻¹ + 1) = relTrace 2 1 n a⁻¹ + 1 := by
        rw [htr_add_one, hnt]
      have hωf := h_ω_frob.2 hn_odd
      have hm_eq := (three_mul_williamsExp_eq n).2 hn_odd
      rcases htr_01 with htr0 | htr1
      · -- Case 3: `n` odd and `Tr(a⁻¹) = 0` (unique root).
        have ht_fix : t ^ (2 ^ n) = t := hfrob_on_t.1.mpr htr0
        have ht_sub1 : t ^ (2 ^ n - 1) = 1 := mul_right_cancel₀ ht0
          (by rw [← pow_succ, Nat.sub_add_cancel h1pow, ht_fix, one_mul])
        have htm_ne1 : t ^ williamsExp n ≠ 1 := by
          intro htm
          have h3m : t ^ (3 * williamsExp n) = 1 := by rw [pow_mul', htm, one_pow]
          rw [hm_eq, pow_succ, ht_fix] at h3m
          exact charTwo_sq_ne_one ht1 (by rw [sq]; exact h3m)
        have h_no_inv := ht_ne_inv ht_fix
        have hcube_sub : (y ^ (2 ^ n - 1)) ^ 3 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hy3, ht_sub1]
        have hω_sub1 : ω ^ (2 ^ n - 1) = ω := mul_right_cancel₀ hω0
          (by rw [← pow_succ, Nat.sub_add_cancel h1pow, hωf, hω_inv, sq])
        have hr_iff : ∀ j : Fin 3, rFun j ∈ Set.range (algebraMap K L) ↔
            ω ^ (j : ℕ) * y ^ (2 ^ n - 1) = 1 := by
          intro j
          have hωj_sub1 : (ω ^ (j : ℕ)) ^ (2 ^ n - 1) = ω ^ (j : ℕ) := by
            rw [← pow_mul, mul_comm (j : ℕ), pow_mul, hω_sub1]
          rw [← hj_eq_r j, hmem_range_iff _ (hj_ne0 j)]
          have hstep : (ω ^ (j : ℕ) * y) ^ (2 ^ n) = ω ^ (j : ℕ) * y ↔
              ω ^ (j : ℕ) * y ^ (2 ^ n - 1) = 1 := by
            constructor
            · intro hf
              have hsub : (ω ^ (j : ℕ) * y) ^ (2 ^ n - 1) = 1 :=
                mul_right_cancel₀ (hj_ne0 j)
                  (by rw [← pow_succ, Nat.sub_add_cancel h1pow, hf, one_mul])
              rwa [mul_pow, hωj_sub1] at hsub
            · intro h
              rw [← Nat.sub_add_cancel h1pow, pow_succ, mul_pow, hωj_sub1, h, one_mul]
          exact ⟨fun h ↦ h.elim hstep.mp (fun hi ↦ absurd hi (h_no_inv _ (hj_pow_cube j))),
            fun h ↦ Or.inl (hstep.mpr h)⟩
        have hS1 : (X ^ 3 + X + C a : K[X]).roots.card = 1 := by
          rw [hcard_roots]
          have h0 : rFun 0 ∈ Set.range (algebraMap K L) ↔ y ^ (2 ^ n - 1) = 1 := by
            have hh := hr_iff 0
            rwa [Fin.val_zero, pow_zero, one_mul] at hh
          have h1 : rFun 1 ∈ Set.range (algebraMap K L) ↔ ω * y ^ (2 ^ n - 1) = 1 := by
            have hh := hr_iff 1
            rwa [Fin.val_one, pow_one] at hh
          have h2 : rFun 2 ∈ Set.range (algebraMap K L) ↔ ω ^ 2 * y ^ (2 ^ n - 1) = 1 := by
            have hh := hr_iff 2
            rwa [Fin.val_two] at hh
          exact card_finset3_of_cube_root (z := y ^ (2 ^ n - 1))
            (P := fun i : Fin 3 ↦ rFun i ∈ Set.range (algebraMap K L))
            hω2 hω1 hω3 hcube_sub h0 h1 h2
        have htr_eq1 : relTrace 2 1 n (a⁻¹ + 1) = 1 := by rw [htr_add, htr0, zero_add]
        simp [hS1, htr_eq1, htm_ne1]
      · -- Case 4: `n` odd and `Tr(a⁻¹) = 1` (`0` or `3` roots).
        have ht_inv : t ^ (2 ^ n) = t⁻¹ := hfrob_on_t.2.mpr htr1
        have h_no_fix := ht_ne_fix ht_inv
        have hy_add1_eq : y ^ (2 ^ n + 1) = t ^ williamsExp n := by
          rw [← hy3, ← pow_mul, mul_comm 3, ← hm_eq, mul_comm (williamsExp n) 3]
        have hr_iff : ∀ j : Fin 3,
            rFun j ∈ Set.range (algebraMap K L) ↔ t ^ williamsExp n = 1 := by
          intro j
          have hωj_inv : (ω ^ (j : ℕ)) ^ (2 ^ n) * ω ^ (j : ℕ) = 1 := by
            rw [← pow_mul, mul_comm (j : ℕ), pow_mul, hωf, inv_pow,
              inv_mul_cancel₀ (pow_ne_zero _ hω0)]
          rw [← hj_eq_r j, hmem_range_iff _ (hj_ne0 j)]
          have hstep : (ω ^ (j : ℕ) * y) ^ (2 ^ n) = (ω ^ (j : ℕ) * y)⁻¹ ↔
              t ^ williamsExp n = 1 := by
            calc
              (ω ^ (j : ℕ) * y) ^ (2 ^ n) = (ω ^ (j : ℕ) * y)⁻¹
                ↔ (ω ^ (j : ℕ) * y) ^ (2 ^ n) * (ω ^ (j : ℕ) * y) = 1 :=
                  ⟨fun h ↦ by rw [h, inv_mul_cancel₀ (hj_ne0 j)],
                    fun h ↦ eq_inv_of_mul_eq_one_left h⟩
              _ ↔ ((ω ^ (j : ℕ)) ^ (2 ^ n) * ω ^ (j : ℕ)) * y ^ (2 ^ n + 1) = 1 := by
                  rw [mul_pow, pow_succ]
                  constructor <;> intro h <;> linear_combination h
              _ ↔ t ^ williamsExp n = 1 := by rw [hωj_inv, one_mul, hy_add1_eq]
          exact ⟨fun h ↦ h.elim (fun hf ↦ absurd hf (h_no_fix _ (hj_pow_cube j))) hstep.mp,
            fun h ↦ Or.inr (hstep.mpr h)⟩
        have htr_ne1 : relTrace 2 1 n (a⁻¹ + 1) ≠ 1 := by
          rw [htr_add, htr1, CharTwo.add_self_eq_zero]
          exact zero_ne_one
        exact trichotomy_of_all_roots_iff htr_ne1 hcard_roots (hr_iff 0) (hr_iff 1) (hr_iff 2)
  change ((X ^ 3 + X + C a : K[X]).roots.card = 1 ↔ relTrace 2 1 n (a⁻¹ + 1) = 1) ∧
    ((X ^ 3 + X + C a : K[X]).roots.card = 3 ↔ (williamsPoly n).eval a = 0) ∧
    ((X ^ 3 + X + C a : K[X]).roots.card = 0 ↔
      relTrace 2 1 n (a⁻¹ + 1) ≠ 1 ∧ (williamsPoly n).eval a ≠ 0)
  rw [hwill_zero, hwill_zero.ne]
  exact hcase

end WilliamsCubicHelpers

section WilliamsCubic

/-- **Williams's cubic root-counting criterion (unique root case)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^n$ ($n \ge 1$), for $a \neq 0$, $X^3 + X + a = 0$ has a unique
solution in $K$ if and only if $\mathrm{Tr}_1^n(a^{-1} + 1) = 1$. -/
theorem card_roots_X_cube_add_X_add_C_eq_one_iff {K : Type*} [Field K] [Finite K] [CharP K 2]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n) {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]).roots.card = 1 ↔ relTrace 2 1 n (a⁻¹ + 1) = 1 :=
  (card_roots_X_cube_add_X_add_C_trichotomy hn hcard ha).1

/-- **Williams's cubic root-counting criterion (unique root case via `Algebra.trace`)**: over a
finite field $K$ of characteristic $2$ and cardinality $2^n$ ($n \ge 1$) with
`[Algebra (ZMod 2) K]`, for $a \neq 0$, $X^3 + X + a = 0$ has a unique solution in $K$ if and only
if $\mathrm{Tr}_{K/\mathbb{F}_2}(a^{-1} + 1) = 1$. -/
theorem card_roots_X_cube_add_X_add_C_eq_one_iff_trace {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n)
    {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]).roots.card = 1 ↔ Algebra.trace (ZMod 2) K (a⁻¹ + 1) = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_roots_X_cube_add_X_add_C_eq_one_iff hn hcard ha,
    relTrace_one_eq_algebraMap_trace 2 (finrank_zmod_two_eq hcard) (a⁻¹ + 1),
    ← map_one (algebraMap (ZMod 2) K),
    (FaithfulSMul.algebraMap_injective (ZMod 2) K).eq_iff]

/-- **Williams's cubic root-counting criterion (three-root case)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^n$ ($n \ge 1$), for $a \neq 0$, $X^3 + X + a = 0$ has three
distinct solutions in $K$ if and only if $p_n(a) = 0$. -/
theorem card_roots_X_cube_add_X_add_C_eq_three_iff {K : Type*} [Field K] [Finite K] [CharP K 2]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n) {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]).roots.card = 3 ↔ (williamsPoly n).eval a = 0 :=
  (card_roots_X_cube_add_X_add_C_trichotomy hn hcard ha).2.1

/-- **Williams's cubic root-counting criterion (no-root case)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^n$ ($n \ge 1$), for $a \neq 0$, $X^3 + X + a = 0$ has no
solution in $K$ if and only if $\mathrm{Tr}_1^n(a^{-1} + 1) \neq 1$ and $p_n(a) \neq 0$. -/
theorem card_roots_X_cube_add_X_add_C_eq_zero_iff {K : Type*} [Field K] [Finite K] [CharP K 2]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n) {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]).roots.card = 0 ↔
      relTrace 2 1 n (a⁻¹ + 1) ≠ 1 ∧ (williamsPoly n).eval a ≠ 0 :=
  (card_roots_X_cube_add_X_add_C_trichotomy hn hcard ha).2.2

/-- **Williams's cubic root-counting criterion (no-root case via `Algebra.trace`)**: over a finite
field $K$ of characteristic $2$ and cardinality $2^n$ ($n \ge 1$) with `[Algebra (ZMod 2) K]`, for
$a \neq 0$, $X^3 + X + a = 0$ has no solution in $K$ if and only if
$\mathrm{Tr}_{K/\mathbb{F}_2}(a^{-1} + 1) \neq 1$ and $p_n(a) \neq 0$. -/
theorem card_roots_X_cube_add_X_add_C_eq_zero_iff_trace {K : Type*} [Field K] [Finite K]
    [CharP K 2] [Algebra (ZMod 2) K] {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n)
    {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]).roots.card = 0 ↔
      Algebra.trace (ZMod 2) K (a⁻¹ + 1) ≠ 1 ∧ (williamsPoly n).eval a ≠ 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_roots_X_cube_add_X_add_C_eq_zero_iff hn hcard ha,
    relTrace_one_eq_algebraMap_trace 2 (finrank_zmod_two_eq hcard) (a⁻¹ + 1),
    ← map_one (algebraMap (ZMod 2) K),
    (FaithfulSMul.algebraMap_injective (ZMod 2) K).ne_iff]

/-- Over a finite field $K$ of characteristic $2$ and cardinality $2^m$ with $3 \nmid m$, the
equation $z^3 + z + 1 = 0$ has no solution in $K$. -/
theorem no_roots_X_cube_add_X_add_one_of_not_dvd {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : ¬ 3 ∣ m) (hcard : Nat.card K = 2 ^ m) (z : K) :
    z ^ 3 + z + 1 ≠ 0 := by
  intro hz
  have hz_ne : z ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by simp [h0] at hz)
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hz3 : z ^ 3 = z + 1 := CharTwo.add_eq_zero.mp (by linear_combination hz)
  have hz4 : z ^ 4 = z ^ 2 + z := by linear_combination z * hz3
  have hz8 : z ^ 8 = z := by
    have hsq : z ^ 8 = (z ^ 4) ^ 2 := by ring
    rw [hsq, hz4]
    linear_combination hz4 + z ^ 3 * h2 + z ^ 2 * h2
  have hz7 : z ^ 7 = 1 := mul_right_cancel₀ hz_ne (by rw [← pow_succ, hz8, one_mul])
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by
    rw [h1] at hz
    exact one_ne_zero (by linear_combination hz - h2)
  let zu : Kˣ := Units.mk0 z hz_ne
  have hord7 : orderOf zu = 7 := by
    have hzu7 : zu ^ 7 = 1 := Units.ext (by simpa [zu] using hz7)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one hzu7) with
      h1 | h7
    · exact absurd (congrArg Units.val (orderOf_eq_one_iff.mp h1)) hz_ne1
    · exact h7
  let _ := Fintype.ofFinite K
  have h1pow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hz_card : zu ^ (2 ^ m - 1) = 1 := by
    apply Units.ext
    have hpow : z ^ (2 ^ m) = z := by
      have hk : Fintype.card K = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
      simpa [hk] using pow_card z
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change z ^ (2 ^ m - 1) = 1
    exact mul_right_cancel₀ hz_ne (by rw [← pow_succ, Nat.sub_add_cancel h1pow, hpow, one_mul])
  have hmod7 : 2 ^ m ≡ 1 [MOD 7] := by
    have hdvd : 7 ∣ 2 ^ m - 1 := hord7 ▸ orderOf_dvd_of_pow_eq_one hz_card
    exact ((Nat.modEq_iff_dvd' h1pow).mpr hdvd).symm
  have hmod3 : m % 3 = 0 := by
    have hq : 2 ^ (3 * (m / 3)) ≡ 1 [MOD 7] := by
      rw [pow_mul, show 2 ^ 3 = 8 by decide]
      simpa using (by decide : 8 ≡ 1 [MOD 7]).pow (m / 3)
    have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    rw [hdiv, pow_add] at hmod7
    have hrem : 2 ^ (m % 3) % 7 = 1 := by
      have hprod := (Nat.ModEq.mul_right (2 ^ (m % 3)) hq).trans (by rw [one_mul])
      exact hprod.symm.trans hmod7
    have hm_lt : m % 3 < 3 := Nat.mod_lt m (by decide)
    interval_cases hr : m % 3 <;> first | rfl | (revert hrem; decide)
  exact hm (Nat.dvd_of_mod_eq_zero hmod3)

end WilliamsCubic

section NonVacuity

example : ∀ z : ZMod 2, z ^ 3 + z + 1 ≠ 0 :=
  no_roots_X_cube_add_X_add_one_of_not_dvd (m := 1) (by decide) (by rw [Nat.card_zmod, pow_one])

example (a : ZMod 2) : (williamsPoly 3).eval (a ^ 2) = ((williamsPoly 3).eval a) ^ 2 :=
  eval_williamsPoly_pow_two 3 a

end NonVacuity

end FiniteField
