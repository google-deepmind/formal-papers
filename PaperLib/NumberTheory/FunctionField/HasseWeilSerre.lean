/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus

/-!
# Serre's Improvement to the Hasse--Weil Bound and Maximal Curve Splitting

This module proves Serre's 1983 improvement to the Hasse--Weil bound for algebraic function fields
`F / k` of one variable over an exact finite constant field `k` (`q = |k|`, genus `g = genus k F`):

`|(N_1(F / k) : ℝ) - (q + 1)| ≤ g * ⌊2 √q⌋ = g * Nat.sqrt (4 * q)`,

together with Serre's characterization of the Frobenius characteristic polynomial of Serre-maximal
and Serre-minimal function fields:

* If `N_1(F / k) = q + 1 + g * ⌊2 √q⌋`, then
  `(L_{F/k}).reverse = (X^2 + ⌊2 √q⌋ X + q)^g` and `L_{F/k} = (1 + ⌊2 √q⌋ T + q T^2)^g`.
* If `N_1(F / k) + g * ⌊2 √q⌋ = q + 1`, then
  `(L_{F/k}).reverse = (X^2 - ⌊2 √q⌋ X + q)^g` and `L_{F/k} = (1 - ⌊2 √q⌋ T + q T^2)^g`.

The proof uses only standard Lean axioms, combining palindromic polynomial reduction over `ℤ`,
the Riemann
Hypothesis for function fields (`CurveRiemannHypothesis`), and Serre's integrality + AM--GM
inequality proved via `Real.log x ≤ x - 1`.

## Main declarations

* `TauCeti.finiteFieldDisc`, `TauCeti.finiteFieldDisc_def`, `TauCeti.finiteFieldDisc_nonpos`,
  `TauCeti.finiteFieldDisc_eq_zero_iff`, `TauCeti.natSqrt_four_mul_sq_le`,
  `TauCeti.lt_succ_natSqrt_four_mul_sq`, `TauCeti.natSqrt_four_mul_eq_floor_two_sqrt`.
* `TauCeti.exists_monic_trace_poly_of_palindromic`, `TauCeti.serre_amgm_bound_of_monic_intPoly`,
  `TauCeti.serre_palindromic_coeff_bound`,
  `TauCeti.serre_palindromic_eq_pow_add_of_coeff_eq`,
  `TauCeti.serre_palindromic_eq_pow_sub_of_coeff_eq`.
* `TauCeti.reverse_zetaPolynomial_palindromic_and_roots`,
  `TauCeti.abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul_int`,
  `TauCeti.abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul`,
  `TauCeti.natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul`,
  `TauCeti.card_add_one_le_natCard_rationalPlaces_add_genus_mul_natSqrt_four_mul`.
* `TauCeti.IsSerreMaximal`, `TauCeti.isSerreMaximal_def`, `TauCeti.isSerreMaximal_iff`,
  `TauCeti.IsSerreMinimal`, `TauCeti.isSerreMinimal_def`, `TauCeti.isSerreMinimal_iff`,
  `TauCeti.reverse_zetaPolynomial_eq_pow_of_isSerreMaximal`,
  `TauCeti.zetaPolynomial_eq_pow_of_isSerreMaximal`,
  `TauCeti.reverse_zetaPolynomial_eq_pow_of_isSerreMinimal`,
  `TauCeti.zetaPolynomial_eq_pow_of_isSerreMinimal`,
  `TauCeti.root_quadratic_of_isSerreMaximal`, `TauCeti.root_quadratic_of_isSerreMinimal`.
* Non-vacuity and sharpness witnesses:
  `TauCeti.isSerreMaximal_ratFunc`, `TauCeti.isSerreMinimal_ratFunc`,
  `TauCeti.isSerreMaximal_ratFunc_zmod_five`,
  `TauCeti.isSerreMaximal_weierstrass_zmod_three`,
  `TauCeti.isSerreMinimal_weierstrass_zmod_three`,
  `TauCeti.not_isSerreMaximal_curveX3SubX_zmod_three`,
  `TauCeti.not_isSerreMinimal_curveX3SubX_zmod_three`,
  `TauCeti.finiteFieldDisc_five_eq_neg_four`, `TauCeti.finiteFieldDisc_four_eq_zero`,
  `TauCeti.serre_maximal_poly_witness_zmod_five`.

## References

* M. Chara, F. Galluccio, E. Martínez-Moro, *Locally recoverable codes from towers of function
  fields*, arXiv:2209.07136 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace TauCeti

/-! ### 1. Finite-field discriminant and `⌊2 √q⌋` arithmetic helpers -/

section DiscriminantHelpers

/-- The discriminant `⌊2 √q⌋^2 - 4 q` of the quadratic factor `X^2 ± ⌊2 √q⌋ X + q` arising in
Serre's bound over a finite field of cardinality `q`. -/
def finiteFieldDisc (q : ℕ) : ℤ :=
  (Nat.sqrt (4 * q) : ℤ) ^ 2 - 4 * (q : ℤ)

/-- Definitional unfolding of `finiteFieldDisc`. -/
lemma finiteFieldDisc_def (q : ℕ) :
    finiteFieldDisc q = (Nat.sqrt (4 * q) : ℤ) ^ 2 - 4 * (q : ℤ) :=
  rfl

/-- Lower square bound `Nat.sqrt (4 * q) ^ 2 ≤ 4 * q`. -/
theorem natSqrt_four_mul_sq_le (q : ℕ) : Nat.sqrt (4 * q) ^ 2 ≤ 4 * q := by
  simpa [sq] using Nat.sqrt_le (4 * q)

/-- Strict upper square bound `4 * q < (Nat.sqrt (4 * q) + 1) ^ 2`. -/
theorem lt_succ_natSqrt_four_mul_sq (q : ℕ) : 4 * q < (Nat.sqrt (4 * q) + 1) ^ 2 := by
  simpa [sq] using Nat.lt_succ_sqrt (4 * q)

/-- The finite-field discriminant `⌊2 √q⌋^2 - 4 q` is always nonpositive. -/
theorem finiteFieldDisc_nonpos (q : ℕ) : finiteFieldDisc q ≤ 0 := by
  rw [finiteFieldDisc_def]
  have h : ((Nat.sqrt (4 * q) ^ 2 : ℕ) : ℤ) ≤ ((4 * q : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (natSqrt_four_mul_sq_le q)
  push_cast at h; linarith

/-- The finite-field discriminant `⌊2 √q⌋^2 - 4 q` vanishes if and only if `q` is a square. -/
theorem finiteFieldDisc_eq_zero_iff (q : ℕ) : finiteFieldDisc q = 0 ↔ IsSquare q := by
  rw [finiteFieldDisc_def, sub_eq_zero]
  constructor
  · intro h
    have hnat : Nat.sqrt (4 * q) ^ 2 = 4 * q := by exact_mod_cast h
    have heven : Even (Nat.sqrt (4 * q)) :=
      (Nat.even_pow.mp (⟨2 * q, by omega⟩ : Even (Nat.sqrt (4 * q) ^ 2))).1
    obtain ⟨r, hr⟩ := heven
    exact ⟨r, by nlinarith⟩
  · rintro ⟨r, rfl⟩
    rw [show 4 * (r * r) = (2 * r) * (2 * r) by ring, Nat.sqrt_eq]
    push_cast; ring

/-- Identification `Nat.sqrt (4 * q) = ⌊2 * Real.sqrt q⌋₊` for every natural number `q`. -/
theorem natSqrt_four_mul_eq_floor_two_sqrt (q : ℕ) :
    Nat.sqrt (4 * q) = ⌊2 * Real.sqrt (q : ℝ)⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have hsq : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; ring
  constructor
  · have hle : ((Nat.sqrt (4 * q) : ℝ)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
      rw [hsq]; exact_mod_cast natSqrt_four_mul_sq_le q
    nlinarith [Real.sqrt_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) (Nat.sqrt (4 * q))]
  · have hlt : (2 * Real.sqrt (q : ℝ)) ^ 2 < ((Nat.sqrt (4 * q) : ℝ) + 1) ^ 2 := by
      rw [hsq]; exact_mod_cast lt_succ_natSqrt_four_mul_sq q
    nlinarith [Real.sqrt_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) (Nat.sqrt (4 * q))]

end DiscriminantHelpers

/-! ### 2. Palindromic quadratic lift and Serre's 1983 AM--GM lemma -/

section SerreReciprocalLemma

private noncomputable def quadLift {R : Type*} [CommRing R] (q : R) (g : ℕ) (f : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (g + 1), C (f.coeff k) * (X ^ 2 + C q) ^ k * X ^ (g - k)

private lemma quadLift_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : R)
    (g : ℕ) (f : R[X]) :
    (quadLift q g f).map φ = quadLift (φ q) g (f.map φ) := by
  simp only [quadLift, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.coeff_map]

private lemma quadLift_sub {R : Type*} [CommRing R] (q : R) (g : ℕ) (f₁ f₂ : R[X]) :
    quadLift q g (f₁ - f₂) = quadLift q g f₁ - quadLift q g f₂ := by
  simp only [quadLift, Polynomial.coeff_sub, map_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quadLift_C_mul {R : Type*} [CommRing R] (q : R) (n : ℕ) (a : R) {f : R[X]}
    (hf : f.natDegree ≤ n) :
    quadLift q (n + 1) (C a * f) = C a * X * quadLift q n f := by
  dsimp only [quadLift]
  rw [Finset.sum_range_succ, Polynomial.coeff_C_mul,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 1),
    mul_zero, map_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.coeff_C_mul, map_mul, show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  ring

private lemma quadLift_X_mul {R : Type*} [CommRing R] (q : R) (n : ℕ) (f : R[X]) :
    quadLift q (n + 1) (X * f) = (X ^ 2 + C q) * quadLift q n f := by
  dsimp only [quadLift]
  rw [Finset.sum_range_succ', Polynomial.coeff_X_mul_zero, map_zero, zero_mul, zero_mul,
    add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_X_mul, show n + 1 - (k + 1) = n - k by omega, pow_succ]
  ring

private lemma quadLift_X_sub_C_mul {R : Type*} [CommRing R] (q : R) (n : ℕ) (a : R) {f : R[X]}
    (hf : f.natDegree ≤ n) :
    quadLift q (n + 1) ((X - C a) * f) = (X ^ 2 - C a * X + C q) * quadLift q n f := by
  rw [sub_mul, quadLift_sub, quadLift_X_mul, quadLift_C_mul q n a hf]; ring

private lemma natDegree_list_prod_X_sub_C_le {R : Type*} [CommRing R] (l : List R) :
    (l.map fun s ↦ X - C s).prod.natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc ((X - C a) * (t.map fun s ↦ X - C s).prod).natDegree
        ≤ (X - C a).natDegree + (t.map fun s ↦ X - C s).prod.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + t.length := Nat.add_le_add (Polynomial.natDegree_X_sub_C_le a) ih
      _ = t.length + 1 := Nat.add_comm 1 t.length

private lemma quadLift_list_prod {R : Type*} [CommRing R] (q : R) (l : List R) :
    quadLift q l.length (l.map fun s ↦ X - C s).prod =
      (l.map fun s ↦ X ^ 2 - C s * X + C q).prod := by
  induction l with
  | nil => simp [quadLift]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [quadLift_X_sub_C_mul q t.length a (natDegree_list_prod_X_sub_C_le t), ih]

private lemma natDegree_X_sq_add_C_pow_le {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ((X ^ 2 + C q) ^ n).natDegree ≤ 2 * n := by
  have h1 : (X ^ 2 + C q).natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_add_le (X ^ 2) (C q))
      (max_le (Polynomial.natDegree_X_pow_le 2) (by rw [Polynomial.natDegree_C]; omega))
  calc ((X ^ 2 + C q) ^ n).natDegree ≤ n * (X ^ 2 + C q).natDegree := Polynomial.natDegree_pow_le
    _ ≤ n * 2 := Nat.mul_le_mul_left n h1
    _ = 2 * n := mul_comm n 2

private lemma coeff_X_sq_add_C_pow_eq {R : Type*} [CommRing R] (q : R) (n j : ℕ) :
    ((X ^ 2 + C q) ^ n).coeff j =
      if Even j then (n.choose (j / 2) : R) * q ^ (n - j / 2) else 0 := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ((X ^ 2) ^ m * (C q) ^ (n - m) * (n.choose m : R[X])).coeff j =
        if j = 2 * m then (n.choose m : R) * q ^ (n - m) else 0 := fun m _ ↦ by
    rw [← pow_mul, ← map_pow, mul_comm (X ^ (2 * m)), mul_assoc, ← Polynomial.C_eq_natCast,
      mul_comm (X ^ (2 * m)), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hj
  · obtain ⟨r, rfl⟩ := hj
    rw [show (r + r) / 2 = r by omega]
    by_cases hr : r ≤ n
    · rw [Finset.sum_eq_single r]
      · simp [two_mul]
      · intro m _ hm; simp only [ite_eq_right_iff]; intro heq; omega
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [ite_eq_right_iff]; intro heq; omega
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [ite_eq_right_iff]; intro heq; exact absurd ⟨m, by omega⟩ hj

private lemma coeff_X_sq_add_C_pow_palindromic {R : Type*} [CommRing R] (q : R) (n : ℕ)
    {j : ℕ} (hj : j ≤ n) :
    ((X ^ 2 + C q) ^ n).coeff j = q ^ (n - j) * ((X ^ 2 + C q) ^ n).coeff (2 * n - j) := by
  rw [coeff_X_sq_add_C_pow_eq, coeff_X_sq_add_C_pow_eq]
  by_cases hj1 : Even j
  · obtain ⟨r, rfl⟩ := hj1
    have hj1' : Even (r + r) := ⟨r, rfl⟩
    have hj2 : Even (2 * n - (r + r)) := ⟨n - r, by omega⟩
    simp only [hj1', hj2, ↓reduceIte]
    rw [show (r + r) / 2 = r by omega, show (2 * n - (r + r)) / 2 = n - r by omega,
      Nat.choose_symm (by omega), show n - (n - r) = r by omega, mul_left_comm, ← pow_add,
      show n - (r + r) + r = n - r by omega]
  · have hj2 : ¬ Even (2 * n - j) := by rintro ⟨r, hr⟩; exact hj1 ⟨n - r, by omega⟩
    simp only [hj1, hj2, ↓reduceIte, mul_zero]

private lemma exists_quadLift_of_palindromic {R : Type*} [CommRing R] (q : R) :
    ∀ (g : ℕ) (P : R[X]),
      P.natDegree ≤ 2 * g →
      (∀ j ≤ g, P.coeff j = q ^ (g - j) * P.coeff (2 * g - j)) →
      ∃ h : R[X], h.natDegree ≤ g ∧ h.coeff g = P.coeff (2 * g) ∧ P = quadLift q g h
  | 0, P, hdeg, _ => by
    refine ⟨C (P.coeff 0), by simp, by simp, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
    simp [quadLift]
  | g + 1, P, hdeg, hpal => by
    set a : R := P.coeff (2 * (g + 1))
    set T : R[X] := (X ^ 2 + C q) ^ (g + 1)
    set Q : R[X] := P - C a * T
    have hT_deg : T.natDegree ≤ 2 * (g + 1) := natDegree_X_sq_add_C_pow_le q (g + 1)
    have hT_top : T.coeff (2 * (g + 1)) = 1 := by
      have hev : Even (2 * (g + 1)) := ⟨g + 1, by ring⟩
      rw [coeff_X_sq_add_C_pow_eq]; simp [hev]
    have hQ_coeff_top : Q.coeff (2 * (g + 1)) = 0 := by simp [Q, a, hT_top]
    have hQ_coeff_gt : ∀ m, 2 * (g + 1) < m → Q.coeff m = 0 := fun m hm ↦ by
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hm),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hT_deg hm), mul_zero, sub_zero]
    have hQ_pal : ∀ j ≤ g + 1, Q.coeff j = q ^ (g + 1 - j) * Q.coeff (2 * (g + 1) - j) := by
      intro j hj
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [hpal j hj, coeff_X_sq_add_C_pow_palindromic q (g + 1) hj]; ring
    have hQ0 : Q.coeff 0 = 0 := by
      have h := hQ_pal 0 (Nat.zero_le _); simpa [hQ_coeff_top] using h
    set Q₁ : R[X] := Q.divX
    have hQ_eq : Q = X * Q₁ := by
      have h := Polynomial.X_mul_divX_add Q; rw [hQ0, map_zero, add_zero] at h; exact h.symm
    have hQ₁_deg : Q₁.natDegree ≤ 2 * g := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_divX]
      rcases eq_or_lt_of_le (show 2 * g + 1 ≤ m by omega) with rfl | hgt
      · exact hQ_coeff_top
      · exact hQ_coeff_gt (m + 1) (by omega)
    have hQ₁_pal : ∀ j ≤ g, Q₁.coeff j = q ^ (g - j) * Q₁.coeff (2 * g - j) := by
      intro j hj
      rw [Polynomial.coeff_divX, Polynomial.coeff_divX]
      have h := hQ_pal (j + 1) (by omega)
      rwa [show g + 1 - (j + 1) = g - j by omega,
        show 2 * (g + 1) - (j + 1) = 2 * g - j + 1 by omega] at h
    obtain ⟨h₁, hh₁_deg, -, hQ₁_lift⟩ := exists_quadLift_of_palindromic q g Q₁ hQ₁_deg hQ₁_pal
    have htop : (h₁ + Polynomial.monomial (g + 1) a).coeff (g + 1) = a := by
      rw [Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h₁.natDegree < g + 1),
        Polynomial.coeff_monomial_same, zero_add]
    refine ⟨h₁ + Polynomial.monomial (g + 1) a,
      le_trans (Polynomial.natDegree_add_le h₁ (Polynomial.monomial (g + 1) a))
        (max_le (by omega) (Polynomial.natDegree_monomial_le a)),
      htop, ?_⟩
    have hP_eq : P = X * Q₁ + C a * T := by rw [← hQ_eq]; dsimp only [Q]; ring
    rw [hP_eq, hQ₁_lift]
    dsimp only [quadLift]
    conv_rhs => rw [Finset.sum_range_succ, htop, Nat.sub_self, pow_zero, mul_one]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkg : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
    simp only [show k ≠ g + 1 by omega, ↓reduceIte, add_zero]
    rw [show g + 1 - k = (g - k) + 1 by omega, pow_succ]
    ring

private lemma coeff_quadLift_two_mul_sub_one {R : Type*} [CommRing R] (q : R) {g : ℕ}
    (hg : 1 ≤ g) (h : R[X]) :
    (quadLift q g h).coeff (2 * g - 1) = h.coeff (g - 1) := by
  simp only [quadLift, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (g - 1)]
  · have hev : Even (2 * (g - 1)) := ⟨g - 1, by ring⟩
    rw [show g - (g - 1) = 1 by omega, pow_one, mul_comm _ X,
      show 2 * g - 1 = 2 * (g - 1) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_X_sq_add_C_pow_eq]
    simp [hev]
  · intro k hk hne
    have hkg : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_lt_of_le hkg with rfl | hlt
    · have hodd : ¬ Even (2 * k - 1) := by rintro ⟨r, hr⟩; omega
      rw [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_mul, coeff_X_sq_add_C_pow_eq]
      simp [hodd]
    · have hterm_deg : (C (h.coeff k) * (X ^ 2 + C q) ^ k * X ^ (g - k)).natDegree < 2 * g - 1 := by
        have h1 := natDegree_X_sq_add_C_pow_le q k
        calc (C (h.coeff k) * (X ^ 2 + C q) ^ k * X ^ (g - k)).natDegree
            ≤ (C (h.coeff k) * (X ^ 2 + C q) ^ k).natDegree + (X ^ (g - k) : R[X]).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (C (h.coeff k)).natDegree + ((X ^ 2 + C q) ^ k).natDegree + (g - k) :=
              Nat.add_le_add Polynomial.natDegree_mul_le (Polynomial.natDegree_X_pow_le (g - k))
          _ ≤ 0 + 2 * k + (g - k) := by rw [Polynomial.natDegree_C]; omega
          _ < 2 * g - 1 := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hterm_deg
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma coeff_list_prod_X_sub_C_top {R : Type*} [CommRing R] (l : List R) :
    (l.map fun s ↦ X - C s).prod.coeff l.length = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [ih, Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_list_prod_X_sub_C_le t) (Nat.lt_succ_self _)), mul_zero, sub_zero]

private lemma coeff_list_prod_X_sub_C_sub_one {R : Type*} [CommRing R] :
    ∀ (l : List R), 1 ≤ l.length →
      (l.map fun s ↦ X - C s).prod.coeff (l.length - 1) = - l.sum
  | [], h => by simp at h
  | [a], _ => by simp
  | a :: b :: t, _ => by
    have ih := coeff_list_prod_X_sub_C_sub_one (b :: t) (by simp)
    have htop := coeff_list_prod_X_sub_C_top (b :: t)
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons,
      Nat.add_sub_cancel] at ih htop ⊢
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ih, htop]
    ring

private lemma coeff_fin_prod_X_sub_C_sub_one {R : Type*} [CommRing R] {g : ℕ} (hg : 1 ≤ g)
    (s : Fin g → R) :
    (∏ i : Fin g, (X - C (s i))).coeff (g - 1) = - ∑ i : Fin g, s i := by
  let l : List R := List.ofFn s
  have hprod : ∏ i : Fin g, (X - C (s i)) = (l.map fun a ↦ X - C a).prod := by
    rw [← List.prod_ofFn, List.map_ofFn]; rfl
  have h1 := coeff_list_prod_X_sub_C_sub_one l (by simpa [l] using hg)
  simpa [l, hprod, List.length_ofFn, List.sum_ofFn] using h1

private lemma card_le_sum_of_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf_pos : ∀ i ∈ s, 0 < f i) (hprod : 1 ≤ ∏ i ∈ s, f i) :
    (s.card : ℝ) ≤ ∑ i ∈ s, f i := by
  have hlog : 0 ≤ Real.log (∏ i ∈ s, f i) := Real.log_nonneg hprod
  rw [Real.log_prod fun i hi ↦ (hf_pos i hi).ne'] at hlog
  have hle : ∑ i ∈ s, Real.log (f i) ≤ ∑ i ∈ s, (f i - 1) :=
    Finset.sum_le_sum fun i hi ↦ Real.log_le_sub_one_of_pos (hf_pos i hi)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hle
  linarith

private lemma eq_one_of_sum_eq_card_of_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf_pos : ∀ i ∈ s, 0 < f i) (hprod : 1 ≤ ∏ i ∈ s, f i)
    (heq : ∑ i ∈ s, f i = (s.card : ℝ)) :
    ∀ i ∈ s, f i = 1 := by
  have hlog : 0 ≤ Real.log (∏ i ∈ s, f i) := Real.log_nonneg hprod
  rw [Real.log_prod fun i hi ↦ (hf_pos i hi).ne'] at hlog
  have hnn : ∀ i ∈ s, 0 ≤ (f i - 1) - Real.log (f i) := fun i hi ↦
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hf_pos i hi))
  have hzero : ∑ i ∈ s, ((f i - 1) - Real.log (f i)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  intro i hi
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i hi
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos (hf_pos i hi) hne]

/-- **Palindromic trace-polynomial reduction**: for any monic `q`-palindromic integer polynomial
`P ∈ ℤ[X]` of degree `2 g` (`q > 0`) whose complex roots all lie on the circle `‖α‖ = √q`, there
exists a monic integer polynomial `h ∈ ℤ[X]` of degree `g` whose `g` roots `r_i` are real, lie in
`[-2 √q, 2 √q]`, satisfy `P(X) = ∏_{i=1}^g (X^2 - r_i X + q)` over `ℂ`, and have sum equal to
`∑ α_j` (and to `-P_{2g - 1}` when `g ≥ 1`). -/
theorem exists_monic_trace_poly_of_palindromic {g q : ℕ} (hq : 0 < q) {P : ℤ[X]}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = 2 * g)
    (hP_pal : ∀ j ≤ g, P.coeff j = (q : ℤ) ^ (g - j) * P.coeff (2 * g - j))
    (hP_roots : ∀ α : ℂ, Polynomial.aeval α P = 0 → ‖α‖ = Real.sqrt (q : ℝ)) :
    ∃ (h : ℤ[X]) (r : Fin g → ℝ),
      h.Monic ∧ h.natDegree = g ∧
      h.map (Int.castRingHom ℂ) = ∏ i : Fin g, (X - C (r i : ℂ)) ∧
      P.map (Int.castRingHom ℂ) = ∏ i : Fin g, (X ^ 2 - C (r i : ℂ) * X + C (q : ℂ)) ∧
      (∀ i : Fin g, |r i| ≤ 2 * Real.sqrt (q : ℝ)) ∧
      (∀ α : Fin (2 * g) → ℂ,
        P.map (Int.castRingHom ℂ) = ∏ j : Fin (2 * g), (X - C (α j)) →
        ∑ j : Fin (2 * g), α j = ((∑ i : Fin g, r i : ℝ) : ℂ)) ∧
      (1 ≤ g → (P.coeff (2 * g - 1) : ℝ) = - ∑ i : Fin g, r i) := by
  classical
  obtain ⟨h, hh_deg_le, hh_top, hP_lift⟩ :=
    exists_quadLift_of_palindromic (q : ℤ) g P hP_deg.le hP_pal
  have hh_coeff_g : h.coeff g = 1 := by rw [hh_top, ← hP_deg]; exact hP_monic.leadingCoeff
  have hh_deg : h.natDegree = g :=
    le_antisymm hh_deg_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hh_coeff_g]; exact one_ne_zero))
  have hh_monic : h.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hh_deg, hh_coeff_g]
  set hc : ℂ[X] := h.map (Int.castRingHom ℂ)
  have hhc_monic : hc.Monic := hh_monic.map (Int.castRingHom ℂ)
  have hhc_deg : hc.natDegree = g := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hh_deg]
  have hhc_splits : hc.Splits := IsAlgClosed.splits hc
  have hhc_card : hc.roots.card = g := by
    rw [← hhc_deg]; exact (Polynomial.Splits.natDegree_eq_card_roots hhc_splits).symm
  let slist : List ℂ := hc.roots.toList
  have hslist_len : slist.length = g := by rw [Multiset.length_toList, hhc_card]
  let s : Fin g → ℂ := fun i ↦ slist.get (i.cast hslist_len.symm)
  have hhc_list : hc = (slist.map fun a ↦ X - C a).prod := by
    rw [hhc_splits.eq_prod_roots_of_monic hhc_monic]
    have hcoe : (slist : Multiset ℂ) = hc.roots := Multiset.coe_toList hc.roots
    rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
  have hhc_prod : hc = ∏ i : Fin g, (X - C (s i)) := by
    rw [hhc_list, ← List.prod_ofFn]
    congr 1; exact List.ext_get (by simp [hslist_len]) fun _ _ _ ↦ by simp [s]
  have hPc_prod : P.map (Int.castRingHom ℂ) = ∏ i : Fin g, (X ^ 2 - C (s i) * X + C (q : ℂ)) := by
    have hmap : P.map (Int.castRingHom ℂ) = quadLift (q : ℂ) g hc := by
      simpa [hP_lift, hc] using quadLift_map (Int.castRingHom ℂ) (q : ℤ) g h
    have hql : quadLift (q : ℂ) g (slist.map fun a ↦ X - C a).prod =
        (slist.map fun a ↦ X ^ 2 - C a * X + C (q : ℂ)).prod := by
      simpa [hslist_len] using quadLift_list_prod (q : ℂ) slist
    rw [hmap, hhc_list, hql, ← List.prod_ofFn]
    congr 1; exact List.ext_get (by simp [hslist_len]) fun _ _ _ ↦ by simp [s]
  have hs_real_and_bound : ∀ i : Fin g,
      s i = ((s i).re : ℂ) ∧ |(s i).re| ≤ 2 * Real.sqrt (q : ℝ) := by
    intro i
    set Q : ℂ[X] := X ^ 2 - C (s i) * X + C (q : ℂ)
    have hQ_deg : Q.degree ≠ 0 := by
      have hdeg2 : Q.natDegree = 2 := by
        have h1 : (X ^ 2 - C (s i) * X : ℂ[X]).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow 2
          · calc (C (s i) * X).natDegree ≤ (C (s i)).natDegree + X.natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
              _ < 2 := by omega
              _ = (X ^ 2 : ℂ[X]).natDegree := (Polynomial.natDegree_X_pow 2).symm
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact h1
        · rw [Polynomial.natDegree_C, h1]; omega
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
    obtain ⟨α, hαQ⟩ := IsAlgClosed.exists_root Q hQ_deg
    have hα_quad : α ^ 2 - s i * α + (q : ℂ) = 0 := by simpa [Q] using hαQ
    have hα_root_P : Polynomial.aeval α P = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      change (P.map (Int.castRingHom ℂ)).eval α = 0
      rw [hPc_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [Q] using hαQ)
    have hα_norm : ‖α‖ = Real.sqrt (q : ℝ) := hP_roots α hα_root_P
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hα_norm
      linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)]
    have hmul_conj : α * starRingEnd ℂ α = (q : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm,
        Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
    have hs_eq : s i = α + starRingEnd ℂ α :=
      mul_right_cancel₀ hα_ne (by linear_combination -hα_quad - hmul_conj)
    have hs_re : s i = ((2 * α.re : ℝ) : ℂ) := by
      rw [hs_eq, Complex.add_conj]
    refine ⟨by rw [hs_re, Complex.ofReal_re], ?_⟩
    rw [hs_re, Complex.ofReal_re, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Complex.abs_re_le_norm α]
  let r : Fin g → ℝ := fun i ↦ (s i).re
  have hr_eq : ∀ i : Fin g, (r i : ℂ) = s i := fun i ↦ (hs_real_and_bound i).1.symm
  have hhc_r : hc = ∏ i : Fin g, (X - C (r i : ℂ)) :=
    hhc_prod.trans (Finset.prod_congr rfl fun i _ ↦ by rw [hr_eq i])
  have hPc_r : P.map (Int.castRingHom ℂ) =
      ∏ i : Fin g, (X ^ 2 - C (r i : ℂ) * X + C (q : ℂ)) :=
    hPc_prod.trans (Finset.prod_congr rfl fun i _ ↦ by rw [hr_eq i])
  have hcoeff_P : 1 ≤ g → (P.coeff (2 * g - 1) : ℝ) = - ∑ i : Fin g, r i := fun hg ↦ by
    have h1 : P.coeff (2 * g - 1) = h.coeff (g - 1) := by
      rw [hP_lift, coeff_quadLift_two_mul_sub_one (q : ℤ) hg h]
    have h2 : ((h.coeff (g - 1) : ℤ) : ℂ) = hc.coeff (g - 1) := by simp [hc]
    rw [hhc_r, coeff_fin_prod_X_sub_C_sub_one hg] at h2
    exact Complex.ofReal_inj.mp (by rw [h1]; push_cast at h2 ⊢; exact h2)
  refine ⟨h, r, hh_monic, hh_deg, hhc_r, hPc_r, fun i ↦ (hs_real_and_bound i).2, ?_, hcoeff_P⟩
  intro α hα_prod
  rcases Nat.eq_zero_or_pos g with rfl | hgpos
  · simp
  · have h1 : (P.map (Int.castRingHom ℂ)).coeff (2 * g - 1) = - ∑ j : Fin (2 * g), α j := by
      rw [hα_prod]; exact coeff_fin_prod_X_sub_C_sub_one (by omega) α
    have h2 : (P.map (Int.castRingHom ℂ)).coeff (2 * g - 1) = ((P.coeff (2 * g - 1) : ℝ) : ℂ) := by
      simp
    rw [h2, hcoeff_P hgpos] at h1
    push_cast at h1 ⊢
    linear_combination h1

/-- **Serre's 1983 AM--GM lemma for monic integer polynomials**: if `h ∈ ℤ[X]` splits over `ℂ` as
`∏_{i : Fin g} (X - r_i)` with real roots `r_i ∈ [-2 √q, 2 √q]`, then
`|∑ i, r i| ≤ g * Nat.sqrt (4 * q)`. Moreover, equality `∑ i, r i = -g * m` forces `r_i = -m`
for every `i` (and `h = (X + m)^g`), while `∑ i, r i = g * m` forces `r_i = m` for every `i`
(and `h = (X - m)^g`), where `m = Nat.sqrt (4 * q)`. -/
theorem serre_amgm_bound_of_monic_intPoly {g q : ℕ} {h : ℤ[X]} {r : Fin g → ℝ}
    (hh_prod : h.map (Int.castRingHom ℂ) = ∏ i : Fin g, (X - C (r i : ℂ)))
    (hr_bound : ∀ i : Fin g, |r i| ≤ 2 * Real.sqrt (q : ℝ)) :
    |∑ i : Fin g, r i| ≤ (g : ℝ) * (Nat.sqrt (4 * q) : ℝ) ∧
    (∑ i : Fin g, r i = -((g : ℝ) * (Nat.sqrt (4 * q) : ℝ)) →
      (∀ i : Fin g, r i = -(Nat.sqrt (4 * q) : ℝ)) ∧
        h = (X + C (Nat.sqrt (4 * q) : ℤ)) ^ g) ∧
    (∑ i : Fin g, r i = (g : ℝ) * (Nat.sqrt (4 * q) : ℝ) →
      (∀ i : Fin g, r i = (Nat.sqrt (4 * q) : ℝ)) ∧
        h = (X - C (Nat.sqrt (4 * q) : ℤ)) ^ g) := by
  set m : ℕ := Nat.sqrt (4 * q)
  have hm_gt : 2 * Real.sqrt (q : ℝ) < (m : ℝ) + 1 := by
    dsimp only [m]; rw [natSqrt_four_mul_eq_floor_two_sqrt q]
    exact Nat.lt_floor_add_one (2 * Real.sqrt (q : ℝ))
  have hx_pos : ∀ i ∈ (Finset.univ : Finset (Fin g)), 0 < (m : ℝ) + 1 + r i := fun i _ ↦ by
    linarith [(abs_le.mp (hr_bound i)).1]
  have hy_pos : ∀ i ∈ (Finset.univ : Finset (Fin g)), 0 < (m : ℝ) + 1 - r i := fun i _ ↦ by
    linarith [(abs_le.mp (hr_bound i)).2]
  have hev_int (a : ℤ) : (h.map (Int.castRingHom ℂ)).eval ((a : ℝ) : ℂ) =
      (((h.eval a : ℤ) : ℝ) : ℂ) := by
    have h1 : (h.map (Int.castRingHom ℂ)).eval ((a : ℝ) : ℂ) =
        Polynomial.aeval ((a : ℝ) : ℂ) h := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]; rfl
    have hcast : ((a : ℝ) : ℂ) = algebraMap ℤ ℂ a := by push_cast; rfl
    rw [h1, hcast, Polynomial.aeval_algebraMap_apply]; push_cast; rfl
  have hy_prod_eq : ∏ i : Fin g, ((m : ℝ) + 1 - r i) = ((h.eval ((m : ℤ) + 1) : ℤ) : ℝ) := by
    have hev := congrArg (Polynomial.eval ((((m : ℤ) + 1 : ℤ) : ℝ) : ℂ)) hh_prod
    rw [hev_int ((m : ℤ) + 1), Polynomial.eval_prod] at hev
    have hrhs : (∏ i : Fin g, (X - C (r i : ℂ)).eval ((((m : ℤ) + 1 : ℤ) : ℝ) : ℂ)) =
        ((∏ i : Fin g, ((m : ℝ) + 1 - r i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hrhs] at hev; exact (Complex.ofReal_inj.mp hev).symm
  have hx_prod_eq :
      ∏ i : Fin g, ((m : ℝ) + 1 + r i) =
        ((((-1 : ℤ) ^ g * h.eval (-((m : ℤ) + 1)) : ℤ) : ℝ)) := by
    have hev := congrArg (Polynomial.eval (((-((m : ℤ) + 1) : ℤ) : ℝ) : ℂ)) hh_prod
    rw [hev_int (-((m : ℤ) + 1)), Polynomial.eval_prod] at hev
    have hfac : ∀ i : Fin g,
        (X - C (r i : ℂ)).eval (((-((m : ℤ) + 1) : ℤ) : ℝ) : ℂ) =
          (-1 : ℂ) * (((m : ℝ) + 1 + r i : ℝ) : ℂ) := fun i ↦ by simp; ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_prod] at hev
    have hmul := congrArg ((-1 : ℂ) ^ g * ·) hev
    have hneg1 : (-1 : ℂ) ^ g * (-1 : ℂ) ^ g = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc, hneg1, one_mul] at hmul
    have hlhs2 : (-1 : ℂ) ^ g * (((h.eval (-((m : ℤ) + 1)) : ℤ) : ℝ) : ℂ) =
        (((((-1 : ℤ) ^ g * h.eval (-((m : ℤ) + 1)) : ℤ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hlhs2] at hmul; exact (Complex.ofReal_inj.mp hmul).symm
  have hx_one_le : 1 ≤ ∏ i : Fin g, ((m : ℝ) + 1 + r i) := by
    have hpos : (0 : ℝ) < ((((-1 : ℤ) ^ g * h.eval (-((m : ℤ) + 1)) : ℤ) : ℝ)) := by
      rw [← hx_prod_eq]; exact Finset.prod_pos hx_pos
    have hint : (1 : ℤ) ≤ (-1 : ℤ) ^ g * h.eval (-((m : ℤ) + 1)) := by
      have : (0 : ℤ) < (-1 : ℤ) ^ g * h.eval (-((m : ℤ) + 1)) := by exact_mod_cast hpos
      omega
    rw [hx_prod_eq]; exact_mod_cast hint
  have hy_one_le : 1 ≤ ∏ i : Fin g, ((m : ℝ) + 1 - r i) := by
    have hpos : (0 : ℝ) < ((h.eval ((m : ℤ) + 1) : ℤ) : ℝ) := by
      rw [← hy_prod_eq]; exact Finset.prod_pos hy_pos
    have hint : (1 : ℤ) ≤ h.eval ((m : ℤ) + 1) := by
      have : (0 : ℤ) < h.eval ((m : ℤ) + 1) := by exact_mod_cast hpos
      omega
    rw [hy_prod_eq]; exact_mod_cast hint
  have hsum_x_ge : (g : ℝ) ≤ ∑ i : Fin g, ((m : ℝ) + 1 + r i) := by
    simpa using card_le_sum_of_one_le_prod Finset.univ hx_pos hx_one_le
  have hsum_y_ge : (g : ℝ) ≤ ∑ i : Fin g, ((m : ℝ) + 1 - r i) := by
    simpa using card_le_sum_of_one_le_prod Finset.univ hy_pos hy_one_le
  have hsum_x_simp :
      ∑ i : Fin g, ((m : ℝ) + 1 + r i) = (g : ℝ) * ((m : ℝ) + 1) + ∑ i : Fin g, r i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_y_simp :
      ∑ i : Fin g, ((m : ℝ) + 1 - r i) = (g : ℝ) * ((m : ℝ) + 1) - ∑ i : Fin g, r i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro heq
    have hsum_eq :
        ∑ i : Fin g, ((m : ℝ) + 1 + r i) = ((Finset.univ : Finset (Fin g)).card : ℝ) := by
      rw [hsum_x_simp, heq, Finset.card_univ, Fintype.card_fin]; ring
    have hri : ∀ i : Fin g, r i = -(m : ℝ) := fun i ↦ by
      linarith [eq_one_of_sum_eq_card_of_one_le_prod Finset.univ hx_pos hx_one_le hsum_eq i
        (Finset.mem_univ i)]
    refine ⟨hri, Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_⟩
    rw [hh_prod, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_natCast]
    have hfac : ∀ i : Fin g, X - C (r i : ℂ) = X + C (m : ℂ) := fun i ↦ by
      rw [hri i, Complex.ofReal_neg, Complex.ofReal_natCast, map_neg, sub_neg_eq_add]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro heq
    have hsum_eq :
        ∑ i : Fin g, ((m : ℝ) + 1 - r i) = ((Finset.univ : Finset (Fin g)).card : ℝ) := by
      rw [hsum_y_simp, heq, Finset.card_univ, Fintype.card_fin]; ring
    have hri : ∀ i : Fin g, r i = (m : ℝ) := fun i ↦ by
      linarith [eq_one_of_sum_eq_card_of_one_le_prod Finset.univ hy_pos hy_one_le hsum_eq i
        (Finset.mem_univ i)]
    refine ⟨hri, Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_⟩
    rw [hh_prod, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_natCast]
    have hfac : ∀ i : Fin g, X - C (r i : ℂ) = X - C (m : ℂ) := fun i ↦ by
      rw [hri i, Complex.ofReal_natCast]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Serre's coefficient bound for `q`-palindromic Weil polynomials**: if `P ∈ ℤ[X]` is monic of
degree `2 g` (`g ≥ 1`), `q`-palindromic (`q > 0`), and all its complex roots lie on `‖α‖ = √q`,
then `|P.coeff (2 * g - 1)| ≤ g * Nat.sqrt (4 * q)`. -/
theorem serre_palindromic_coeff_bound {g q : ℕ} (hg : 1 ≤ g) (hq : 0 < q) {P : ℤ[X]}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = 2 * g)
    (hP_pal : ∀ j ≤ g, P.coeff j = (q : ℤ) ^ (g - j) * P.coeff (2 * g - j))
    (hP_roots : ∀ α : ℂ, Polynomial.aeval α P = 0 → ‖α‖ = Real.sqrt (q : ℝ)) :
    |P.coeff (2 * g - 1)| ≤ (g : ℤ) * (Nat.sqrt (4 * q) : ℤ) := by
  obtain ⟨_, r, -, -, hh_prod, -, hr_bound, -, hcoeff⟩ :=
    exists_monic_trace_poly_of_palindromic hq hP_monic hP_deg hP_pal hP_roots
  have habs : |(P.coeff (2 * g - 1) : ℝ)| ≤ (g : ℝ) * (Nat.sqrt (4 * q) : ℝ) := by
    rw [hcoeff hg, abs_neg]; exact (serre_amgm_bound_of_monic_intPoly hh_prod hr_bound).1
  exact_mod_cast habs

/-- **Serre's positive-extremal splitting**: if `P ∈ ℤ[X]` is monic of degree `2 g` (`q > 0`),
`q`-palindromic with all complex roots on `‖α‖ = √q`, and `P.coeff (2 * g - 1) = g * m` whenever
`1 ≤ g` (where `m = Nat.sqrt (4 * q)`), then `P = (X^2 + m X + q)^g`. -/
theorem serre_palindromic_eq_pow_add_of_coeff_eq {g q : ℕ} (hq : 0 < q) {P : ℤ[X]}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = 2 * g)
    (hP_pal : ∀ j ≤ g, P.coeff j = (q : ℤ) ^ (g - j) * P.coeff (2 * g - j))
    (hP_roots : ∀ α : ℂ, Polynomial.aeval α P = 0 → ‖α‖ = Real.sqrt (q : ℝ))
    (hcoeff_eq : 1 ≤ g → P.coeff (2 * g - 1) = (g : ℤ) * (Nat.sqrt (4 * q) : ℤ)) :
    P = (X ^ 2 + C (Nat.sqrt (4 * q) : ℤ) * X + C (q : ℤ)) ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [pow_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hP_monic (by simpa using hP_deg)
  · obtain ⟨_, r, -, -, hh_prod, hP_prod, hr_bound, -, hcoeff⟩ :=
      exists_monic_trace_poly_of_palindromic hq hP_monic hP_deg hP_pal hP_roots
    have hsum : ∑ i : Fin g, r i = -((g : ℝ) * (Nat.sqrt (4 * q) : ℝ)) := by
      have h1 := hcoeff hg; rw [hcoeff_eq hg] at h1; push_cast at h1; linarith
    have hri := ((serre_amgm_bound_of_monic_intPoly hh_prod hr_bound).2.1 hsum).1
    refine Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
    rw [hP_prod, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_natCast]
    have hfac : ∀ i : Fin g, X ^ 2 - C (r i : ℂ) * X + C (q : ℂ) =
        X ^ 2 + C (Nat.sqrt (4 * q) : ℂ) * X + C (q : ℂ) := fun i ↦ by
      rw [hri i, Complex.ofReal_neg, Complex.ofReal_natCast, map_neg, neg_mul, sub_neg_eq_add]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Serre's negative-extremal splitting**: if `P ∈ ℤ[X]` is monic of degree `2 g` (`q > 0`),
`q`-palindromic with all complex roots on `‖α‖ = √q`, and `P.coeff (2 * g - 1) = -(g * m)`
whenever `1 ≤ g` (where `m = Nat.sqrt (4 * q)`), then `P = (X^2 - m X + q)^g`. -/
theorem serre_palindromic_eq_pow_sub_of_coeff_eq {g q : ℕ} (hq : 0 < q) {P : ℤ[X]}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = 2 * g)
    (hP_pal : ∀ j ≤ g, P.coeff j = (q : ℤ) ^ (g - j) * P.coeff (2 * g - j))
    (hP_roots : ∀ α : ℂ, Polynomial.aeval α P = 0 → ‖α‖ = Real.sqrt (q : ℝ))
    (hcoeff_eq : 1 ≤ g → P.coeff (2 * g - 1) = -((g : ℤ) * (Nat.sqrt (4 * q) : ℤ))) :
    P = (X ^ 2 - C (Nat.sqrt (4 * q) : ℤ) * X + C (q : ℤ)) ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [pow_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hP_monic (by simpa using hP_deg)
  · obtain ⟨_, r, -, -, hh_prod, hP_prod, hr_bound, -, hcoeff⟩ :=
      exists_monic_trace_poly_of_palindromic hq hP_monic hP_deg hP_pal hP_roots
    have hsum : ∑ i : Fin g, r i = (g : ℝ) * (Nat.sqrt (4 * q) : ℝ) := by
      have h1 := hcoeff hg; rw [hcoeff_eq hg] at h1; push_cast at h1; linarith
    have hri := ((serre_amgm_bound_of_monic_intPoly hh_prod hr_bound).2.2 hsum).1
    refine Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
    rw [hP_prod, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_natCast]
    have hfac : ∀ i : Fin g, X ^ 2 - C (r i : ℂ) * X + C (q : ℂ) =
        X ^ 2 - C (Nat.sqrt (4 * q) : ℂ) * X + C (q : ℂ) := fun i ↦ by
      rw [hri i, Complex.ofReal_natCast]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SerreReciprocalLemma

/-! ### 3. Serre's improvement to the Hasse--Weil bound for function fields -/

section HasseWeilSerreBound

private lemma natCard_subtype_degree_eq_one_eq_rationalPlaceCount
    {k F : Type*} [Field k] [Field F] [Algebra k F] :
    Nat.card {P : Place k F // P.degree = 1} = rationalPlaceCount k F := by
  rw [rationalPlaceCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

private lemma eval_reverse_eq_pow_mul_eval_inv {P : ℂ[X]} {d : ℕ} (hd : P.natDegree = d)
    {α : ℂ} (hα : α ≠ 0) :
    P.reverse.eval α = α ^ d * P.eval α⁻¹ := by
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le (by
      rw [← hd]; exact Polynomial.reverse_natDegree_le P)),
    Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le hd.le)]
  have hrefl := Finset.sum_range_reflect (fun j ↦ P.coeff j * (α⁻¹) ^ j) (d + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [← hrefl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_reverse, hd, Polynomial.revAt_le hjd]
  have hpow : α ^ d * (α⁻¹) ^ (d - j) = α ^ j := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hα), ← pow_add, Nat.add_sub_of_le hjd]
  linear_combination -P.coeff (d - j) * hpow

/-- Properties of the Frobenius characteristic polynomial `P = (zetaPolynomial k F).reverse` for an
algebraic function field `F / k` over an exact finite constant field `k`: `P` is monic of degree
`2 g`, `q`-palindromic, all its complex roots lie on `‖α‖ = √q`, and when `g ≥ 1` its next-to-top
coefficient equals `N_1(F / k) - (q + 1)`. -/
theorem reverse_zetaPolynomial_palindromic_and_roots
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    let P := (TauCeti.zetaPolynomial k F).reverse
    P.Monic ∧
    P.natDegree = 2 * genus k F ∧
    (∀ j ≤ genus k F,
      P.coeff j = (Nat.card k : ℤ) ^ (genus k F - j) * P.coeff (2 * genus k F - j)) ∧
    (∀ α : ℂ, Polynomial.aeval α P = 0 → ‖α‖ = Real.sqrt (Nat.card k : ℝ)) ∧
    (1 ≤ genus k F →
      P.coeff (2 * genus k F - 1) =
        (Nat.card {P : Place k F // P.degree = 1} : ℤ) - ((Nat.card k : ℤ) + 1)) := by
  have hD₁ := exists_divisor_degree_eq_one hF hex
  set L : ℤ[X] := TauCeti.zetaPolynomial k F
  set P : ℤ[X] := L.reverse
  set g : ℕ := genus k F
  set q : ℕ := Nat.card k
  have hq_pos : 0 < q := Finite.card_pos
  have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hL0 : L.coeff 0 = 1 := TauCeti.coeff_zero_zetaPolynomial hF
  have hL_deg : L.natDegree = 2 * g := TauCeti.natDegree_zetaPolynomial hF hD₁
  have hL_trail : L.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hL0]; exact one_ne_zero))
  have hP_deg : P.natDegree = 2 * g := by
    rw [Polynomial.reverse_natDegree, hL_trail, Nat.sub_zero, hL_deg]
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hL_trail, hL0]
  have hP_pal : ∀ j ≤ g, P.coeff j = (q : ℤ) ^ (g - j) * P.coeff (2 * g - j) := by
    intro j hj
    rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hL_deg,
      Polynomial.revAt_le (by omega : j ≤ 2 * g),
      Polynomial.revAt_le (by omega : 2 * g - j ≤ 2 * g),
      Nat.sub_sub_self (by omega : j ≤ 2 * g)]
    have hpal := TauCeti.pow_mul_coeff_zetaPolynomial_sub hF hD₁ (i := 2 * g - j) (by omega)
    rw [Nat.sub_sub_self (by omega : j ≤ 2 * g),
      show (q : ℤ) ^ (2 * g - j) = (q : ℤ) ^ g * (q : ℤ) ^ (g - j) by
        rw [← pow_add, show g + (g - j) = 2 * g - j by omega], mul_assoc] at hpal
    exact (mul_left_cancel₀ (pow_ne_zero g hq_ne) hpal).symm
  have hP_roots : ∀ α : ℂ, Polynomial.aeval α P = 0 → ‖α‖ = Real.sqrt (q : ℝ) := by
    intro α hα
    have hα_ne : α ≠ 0 := by
      rintro rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_reverse] at hα
      have hlead : L.leadingCoeff = (q : ℤ) ^ g := by
        rw [Polynomial.leadingCoeff, hL_deg]
        exact TauCeti.coeff_two_mul_genus_zetaPolynomial hF hD₁
      rw [hlead, map_pow, eq_intCast, Int.cast_natCast] at hα
      exact pow_ne_zero g (Nat.cast_ne_zero.mpr hq_pos.ne') hα
    have hLc_deg : (L.map (Int.castRingHom ℂ)).natDegree = 2 * g := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hL_deg]
    have hP_map : P.map (Int.castRingHom ℂ) = (L.map (Int.castRingHom ℂ)).reverse := by
      ext n
      rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hL_deg,
        hLc_deg, Polynomial.coeff_map]
    have hrev_ev : ((L.map (Int.castRingHom ℂ)).reverse).eval α = 0 := by
      rw [← hP_map, Polynomial.eval_map]; exact hα
    rw [eval_reverse_eq_pow_mul_eval_inv hLc_deg hα_ne] at hrev_ev
    have hL_ev : Polynomial.aeval α⁻¹ L = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (mul_eq_zero.mp hrev_ev).resolve_left (pow_ne_zero _ hα_ne)
    have hnorm := TauCeti.norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hF hex hL_ev
    rw [norm_inv, inv_inj] at hnorm
    exact hnorm
  have hP_coeff : 1 ≤ g → P.coeff (2 * g - 1) =
      (Nat.card {P : Place k F // P.degree = 1} : ℤ) - ((q : ℤ) + 1) := fun hg ↦ by
    rw [Polynomial.coeff_reverse, hL_deg, Polynomial.revAt_le (by omega : 2 * g - 1 ≤ 2 * g),
      show 2 * g - (2 * g - 1) = 1 by omega, TauCeti.coeff_one_zetaPolynomial hF hD₁,
      effectiveDivisorCount_one_eq_rationalPlaceCount hF,
      ← natCard_subtype_degree_eq_one_eq_rationalPlaceCount]
  exact ⟨hP_monic, hP_deg, hP_pal, hP_roots, hP_coeff⟩

/-- **Serre's improvement to the Hasse--Weil bound (integer form)**: for any algebraic function
field `F / k` of one variable over an exact finite constant field `k` (`q = |k|`, `g = genus k F`),
`|(N_1(F / k) : ℤ) - (q + 1)| ≤ g * Nat.sqrt (4 * q)`. -/
theorem abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul_int
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(Nat.card {P : Place k F // P.degree = 1} : ℤ) - ((Nat.card k : ℤ) + 1)| ≤
      (genus k F : ℤ) * (Nat.sqrt (4 * Nat.card k) : ℤ) := by
  have hD₁ := exists_divisor_degree_eq_one hF hex
  rcases Nat.eq_zero_or_pos (genus k F) with hg0 | hgpos
  · have hc1 := TauCeti.coeff_one_zetaPolynomial hF hD₁
    rw [TauCeti.coeff_zetaPolynomial_of_gt k F (by omega),
      effectiveDivisorCount_one_eq_rationalPlaceCount hF,
      ← natCard_subtype_degree_eq_one_eq_rationalPlaceCount] at hc1
    rw [← hc1, abs_zero, hg0, Nat.cast_zero, zero_mul]
  · obtain ⟨hP_monic, hP_deg, hP_pal, hP_roots, hP_coeff⟩ :=
      reverse_zetaPolynomial_palindromic_and_roots hF hex
    rw [← hP_coeff hgpos]
    exact serre_palindromic_coeff_bound hgpos Finite.card_pos hP_monic hP_deg hP_pal hP_roots

/-- **Serre's improvement to the Hasse--Weil bound (real form)**: for any algebraic function field
`F / k` of one variable over an exact finite constant field `k` (`q = |k|`, `g = genus k F`),
`|(N_1(F / k) : ℝ) - (q + 1)| ≤ g * Nat.sqrt (4 * q)` (where `Nat.sqrt (4 * q) = ⌊2 √q⌋`). -/
theorem abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(Nat.card {P : Place k F // P.degree = 1} : ℝ) - (Nat.card k + 1)| ≤
      (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) := by
  exact_mod_cast abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul_int hF hex

/-- **Serre's upper Hasse--Weil bound (natural-number form)**:
`N_1(F / k) ≤ |k| + 1 + genus k F * Nat.sqrt (4 * |k|)`. -/
theorem natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Nat.card {P : Place k F // P.degree = 1} ≤
      Nat.card k + 1 + genus k F * Nat.sqrt (4 * Nat.card k) := by
  have h := (abs_le.mp (abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul_int hF hex)).2
  omega

/-- **Serre's lower Hasse--Weil bound (natural-number form)**:
`|k| + 1 ≤ N_1(F / k) + genus k F * Nat.sqrt (4 * |k|)`. -/
theorem card_add_one_le_natCard_rationalPlaces_add_genus_mul_natSqrt_four_mul
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Nat.card k + 1 ≤
      Nat.card {P : Place k F // P.degree = 1} + genus k F * Nat.sqrt (4 * Nat.card k) := by
  have h := (abs_le.mp (abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul_int hF hex)).1
  omega

end HasseWeilSerreBound

/-! ### 4. Serre-maximal and Serre-minimal function fields and Frobenius splitting -/

section SerreMaximalMinimal

/-- A function field `F / k` over a finite constant field `k` is **Serre-maximal** if it attains
Serre's upper Hasse--Weil bound `N_1(F / k) = |k| + 1 + g * ⌊2 √|k|⌋`. -/
def IsSerreMaximal (k F : Type*) [Field k] [Field F] [Algebra k F] : Prop :=
  Nat.card {P : Place k F // P.degree = 1} =
    Nat.card k + 1 + genus k F * Nat.sqrt (4 * Nat.card k)

/-- Definitional unfolding of `IsSerreMaximal`. -/
lemma isSerreMaximal_def (k F : Type*) [Field k] [Field F] [Algebra k F] :
    IsSerreMaximal k F =
      (Nat.card {P : Place k F // P.degree = 1} =
        Nat.card k + 1 + genus k F * Nat.sqrt (4 * Nat.card k)) :=
  rfl

/-- Characterization of `IsSerreMaximal`. -/
@[simp, grind =]
lemma isSerreMaximal_iff (k F : Type*) [Field k] [Field F] [Algebra k F] :
    IsSerreMaximal k F ↔
      Nat.card {P : Place k F // P.degree = 1} =
        Nat.card k + 1 + genus k F * Nat.sqrt (4 * Nat.card k) :=
  Iff.rfl

/-- A function field `F / k` over a finite constant field `k` is **Serre-minimal** if it attains
Serre's lower Hasse--Weil bound `N_1(F / k) + g * ⌊2 √|k|⌋ = |k| + 1`. -/
def IsSerreMinimal (k F : Type*) [Field k] [Field F] [Algebra k F] : Prop :=
  Nat.card {P : Place k F // P.degree = 1} + genus k F * Nat.sqrt (4 * Nat.card k) =
    Nat.card k + 1

/-- Definitional unfolding of `IsSerreMinimal`. -/
lemma isSerreMinimal_def (k F : Type*) [Field k] [Field F] [Algebra k F] :
    IsSerreMinimal k F =
      (Nat.card {P : Place k F // P.degree = 1} + genus k F * Nat.sqrt (4 * Nat.card k) =
        Nat.card k + 1) :=
  rfl

/-- Characterization of `IsSerreMinimal`. -/
@[simp, grind =]
lemma isSerreMinimal_iff (k F : Type*) [Field k] [Field F] [Algebra k F] :
    IsSerreMinimal k F ↔
      Nat.card {P : Place k F // P.degree = 1} + genus k F * Nat.sqrt (4 * Nat.card k) =
        Nat.card k + 1 :=
  Iff.rfl

private lemma reverse_pow_of_domain {R : Type*} [CommRing R] [IsDomain R] (f : R[X]) (n : ℕ) :
    (f ^ n).reverse = f.reverse ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, Polynomial.reverse_C]
  | succ n ih => rw [pow_succ, pow_succ, Polynomial.reverse_mul_of_domain, ih]

private lemma reverse_quadratic (b c : ℤ) :
    (X ^ 2 + C b * X + C c).reverse = 1 + C b * X + C c * X ^ 2 := by
  have hdeg : (X ^ 2 + C b * X + C c).natDegree = 2 := by
    have h1 : (X ^ 2 + C b * X : ℤ[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · calc (C b * X).natDegree ≤ (C b).natDegree + X.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
          _ < 2 := by omega
          _ = (X ^ 2 : ℤ[X]).natDegree := (Polynomial.natDegree_X_pow 2).symm
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [Polynomial.natDegree_C, h1]; omega
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rw [Polynomial.coeff_reverse, hdeg]
  rcases n with _ | _ | _ | n
  · rw [Polynomial.revAt_le (by omega : 0 ≤ 2)]
    simp only [Nat.sub_zero, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
    norm_num
  · rw [Polynomial.revAt_le (by omega : 1 ≤ 2)]
    simp only [Nat.reduceSub, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
    norm_num
  · rw [Polynomial.revAt_le (by omega : 2 ≤ 2)]
    simp only [Nat.sub_self, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
    norm_num
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : 2 < n + 3)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one,
      show n + 3 ≠ 2 by omega, show n + 3 ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]

private lemma reverse_reverse_zetaPolynomial
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    (TauCeti.zetaPolynomial k F).reverse.reverse = TauCeti.zetaPolynomial k F := by
  have hD₁ := exists_divisor_degree_eq_one hF hex
  have hL0 : (TauCeti.zetaPolynomial k F).coeff 0 = 1 := TauCeti.coeff_zero_zetaPolynomial hF
  have htrail : (TauCeti.zetaPolynomial k F).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hL0]; exact one_ne_zero))
  have hL_deg : (TauCeti.zetaPolynomial k F).natDegree = 2 * genus k F :=
    TauCeti.natDegree_zetaPolynomial hF hD₁
  have hR_deg : (TauCeti.zetaPolynomial k F).reverse.natDegree = 2 * genus k F := by
    rw [Polynomial.reverse_natDegree, htrail, Nat.sub_zero, hL_deg]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hR_deg, hL_deg, Polynomial.revAt_invol]

/-- **Serre's Frobenius characteristic polynomial splitting for Serre-maximal function fields**:
if `F / k` is a Serre-maximal algebraic function field over an exact finite constant field `k`,
then `(L_{F/k}).reverse = (X^2 + Nat.sqrt (4 * |k|) * X + |k|) ^ (genus k F)`. -/
theorem reverse_zetaPolynomial_eq_pow_of_isSerreMaximal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hmax : IsSerreMaximal k F) :
    (TauCeti.zetaPolynomial k F).reverse =
      (X ^ 2 + C (Nat.sqrt (4 * Nat.card k) : ℤ) * X + C (Nat.card k : ℤ)) ^ genus k F := by
  obtain ⟨hP_monic, hP_deg, hP_pal, hP_roots, hP_coeff⟩ :=
    reverse_zetaPolynomial_palindromic_and_roots hF hex
  refine serre_palindromic_eq_pow_add_of_coeff_eq Finite.card_pos hP_monic hP_deg hP_pal hP_roots ?_
  intro hg
  rw [hP_coeff hg, (isSerreMaximal_iff k F).mp hmax]
  push_cast; ring

/-- **`L`-polynomial splitting for Serre-maximal function fields**:
`L_{F/k}(T) = (1 + Nat.sqrt (4 * |k|) * T + |k| * T^2) ^ (genus k F)`. -/
theorem zetaPolynomial_eq_pow_of_isSerreMaximal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hmax : IsSerreMaximal k F) :
    TauCeti.zetaPolynomial k F =
      (1 + C (Nat.sqrt (4 * Nat.card k) : ℤ) * X + C (Nat.card k : ℤ) * X ^ 2) ^ genus k F := by
  rw [← reverse_reverse_zetaPolynomial hF hex,
    reverse_zetaPolynomial_eq_pow_of_isSerreMaximal hF hex hmax,
    reverse_pow_of_domain, reverse_quadratic]

/-- **Serre's Frobenius characteristic polynomial splitting for Serre-minimal function fields**:
if `F / k` is a Serre-minimal algebraic function field over an exact finite constant field `k`,
then `(L_{F/k}).reverse = (X^2 - Nat.sqrt (4 * |k|) * X + |k|) ^ (genus k F)`. -/
theorem reverse_zetaPolynomial_eq_pow_of_isSerreMinimal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hmin : IsSerreMinimal k F) :
    (TauCeti.zetaPolynomial k F).reverse =
      (X ^ 2 - C (Nat.sqrt (4 * Nat.card k) : ℤ) * X + C (Nat.card k : ℤ)) ^ genus k F := by
  obtain ⟨hP_monic, hP_deg, hP_pal, hP_roots, hP_coeff⟩ :=
    reverse_zetaPolynomial_palindromic_and_roots hF hex
  refine serre_palindromic_eq_pow_sub_of_coeff_eq Finite.card_pos hP_monic hP_deg hP_pal hP_roots ?_
  intro hg
  rw [hP_coeff hg]
  have hminZ : (Nat.card {P : Place k F // P.degree = 1} : ℤ) +
      (genus k F : ℤ) * (Nat.sqrt (4 * Nat.card k) : ℤ) = (Nat.card k : ℤ) + 1 := by
    exact_mod_cast (isSerreMinimal_iff k F).mp hmin
  linarith

/-- **`L`-polynomial splitting for Serre-minimal function fields**:
`L_{F/k}(T) = (1 - Nat.sqrt (4 * |k|) * T + |k| * T^2) ^ (genus k F)`. -/
theorem zetaPolynomial_eq_pow_of_isSerreMinimal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hmin : IsSerreMinimal k F) :
    TauCeti.zetaPolynomial k F =
      (1 - C (Nat.sqrt (4 * Nat.card k) : ℤ) * X + C (Nat.card k : ℤ) * X ^ 2) ^ genus k F := by
  have hquad :
      (X ^ 2 - C (Nat.sqrt (4 * Nat.card k) : ℤ) * X + C (Nat.card k : ℤ)).reverse =
        1 - C (Nat.sqrt (4 * Nat.card k) : ℤ) * X + C (Nat.card k : ℤ) * X ^ 2 := by
    have h := reverse_quadratic (-(Nat.sqrt (4 * Nat.card k) : ℤ)) (Nat.card k : ℤ)
    simpa [map_neg, neg_mul, sub_eq_add_neg] using h
  rw [← reverse_reverse_zetaPolynomial hF hex,
    reverse_zetaPolynomial_eq_pow_of_isSerreMinimal hF hex hmin, reverse_pow_of_domain, hquad]

/-- **Root-level quadratic relation for Serre-maximal function fields**: every complex root `α` of
`(zetaPolynomial k F).reverse` satisfies `α^2 + Nat.sqrt (4 * |k|) * α + |k| = 0`. -/
theorem root_quadratic_of_isSerreMaximal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hmax : IsSerreMaximal k F)
    {α : ℂ} (hα : Polynomial.aeval α (TauCeti.zetaPolynomial k F).reverse = 0) :
    α ^ 2 + (Nat.sqrt (4 * Nat.card k) : ℂ) * α + (Nat.card k : ℂ) = 0 := by
  rw [reverse_zetaPolynomial_eq_pow_of_isSerreMaximal hF hex hmax, map_pow] at hα
  simpa using eq_zero_of_pow_eq_zero hα

/-- **Root-level quadratic relation for Serre-minimal function fields**: every complex root `α` of
`(zetaPolynomial k F).reverse` satisfies `α^2 - Nat.sqrt (4 * |k|) * α + |k| = 0`. -/
theorem root_quadratic_of_isSerreMinimal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hmin : IsSerreMinimal k F)
    {α : ℂ} (hα : Polynomial.aeval α (TauCeti.zetaPolynomial k F).reverse = 0) :
    α ^ 2 - (Nat.sqrt (4 * Nat.card k) : ℂ) * α + (Nat.card k : ℂ) = 0 := by
  rw [reverse_zetaPolynomial_eq_pow_of_isSerreMinimal hF hex hmin, map_pow] at hα
  simpa using eq_zero_of_pow_eq_zero hα

end SerreMaximalMinimal

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma natSqrt_eq_of_sq_le_lt {n k : ℕ} (h1 : k ^ 2 ≤ n) (h2 : n < (k + 1) ^ 2) :
    Nat.sqrt n = k :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [sq] using h2)))
    (Nat.le_sqrt.mpr (by simpa [sq] using h1))

/-- Every rational function field `RatFunc k` over a finite field `k` has genus `0` and is
Serre-maximal. -/
theorem isSerreMaximal_ratFunc (k : Type*) [Field k] [Finite k] :
    IsSerreMaximal k (RatFunc k) := by
  rw [isSerreMaximal_iff, genus_ratFunc, zero_mul, add_zero,
    ← Nat.card_congr (Place.ratFuncDegreeOneEquiv k)]
  simp

/-- Every rational function field `RatFunc k` over a finite field `k` has genus `0` and is
Serre-minimal. -/
theorem isSerreMinimal_ratFunc (k : Type*) [Field k] [Finite k] :
    IsSerreMinimal k (RatFunc k) := by
  rw [isSerreMinimal_iff, genus_ratFunc, zero_mul, add_zero,
    ← Nat.card_congr (Place.ratFuncDegreeOneEquiv k)]
  simp

/-- Concrete genus-`0` witness: `RatFunc (ZMod 5)` is Serre-maximal. -/
theorem isSerreMaximal_ratFunc_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsSerreMaximal (ZMod 5) (RatFunc (ZMod 5)) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  isSerreMaximal_ratFunc (ZMod 5)

private lemma natCard_rationalPlaces_weierstrass {k : Type*} [Field k] [Fintype k]
    (W : WeierstrassCurve k) [W.IsElliptic] (P : k × k → Prop) [DecidablePred P]
    (hP : ∀ p : k × k, W.toAffine.Equation p.1 p.2 ↔ P p) :
    Nat.card {Q : Place k W.toAffine.FunctionField // Q.degree = 1} =
      1 + Fintype.card {p : k × k // P p} := by
  have _ : W.toAffine.IsElliptic := inferInstanceAs W.IsElliptic
  let e1 : W.toAffine.Point ≃ {Q : Place k W.toAffine.FunctionField // Q.degree = 1} :=
    W.toAffine.pointEquivDegreeOnePlace
  let e2 : W.toAffine.Point ≃ Option {p : k × k // P p} :=
    { toFun := fun Q ↦ match Q with
        | .zero => none
        | .some x y h => some ⟨(x, y), (hP (x, y)).mp h.1⟩
      invFun := fun o ↦ match o with
        | none => .zero
        | some p => .mk ((hP p.val).mpr p.property)
      left_inv := fun Q ↦ by cases Q <;> rfl
      right_inv := fun o ↦ by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl }
  rw [← Nat.card_congr e1, Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_option,
    add_comm]

/-- Positive genus-`1` Serre-maximal witness: the elliptic curve `y^2 = x^3 - x + 1` over `ZMod 3`
has genus `1` and `7 = 3 + 1 + 1 * Nat.sqrt (4 * 3)` rational places. -/
theorem isSerreMaximal_weierstrass_zmod_three :
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 1⟩
    genus (ZMod 3) W.toAffine.FunctionField = 1 ∧
      IsSerreMaximal (ZMod 3) W.toAffine.FunctionField := by
  let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 1⟩
  have hEll : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : W.Δ = 1 := by
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; decide
    rw [hΔ]; exact isUnit_one
  have _ : W.toAffine.IsElliptic := hEll
  refine ⟨W.toAffine.genus_functionField, ?_⟩
  rw [isSerreMaximal_iff, W.toAffine.genus_functionField,
    natCard_rationalPlaces_weierstrass W (fun p ↦ p.2 ^ 2 = p.1 ^ 3 - p.1 + 1) (fun p ↦ by
      rw [WeierstrassCurve.Affine.equation_iff]
      change p.2 ^ 2 + 0 * p.1 * p.2 + 0 * p.2 = p.1 ^ 3 + 0 * p.1 ^ 2 + (-1) * p.1 + 1 ↔ _
      constructor <;> intro h <;> linear_combination h),
    Nat.card_zmod, natSqrt_eq_of_sq_le_lt (k := 3) (by norm_num) (by norm_num)]
  decide

/-- Positive genus-`1` Serre-minimal witness: the elliptic curve `y^2 = x^3 - x - 1` over `ZMod 3`
has genus `1` and `1` rational place (`1 + 1 * Nat.sqrt (4 * 3) = 3 + 1`). -/
theorem isSerreMinimal_weierstrass_zmod_three :
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, -1⟩
    genus (ZMod 3) W.toAffine.FunctionField = 1 ∧
      IsSerreMinimal (ZMod 3) W.toAffine.FunctionField := by
  let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, -1⟩
  have hEll : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : W.Δ = 1 := by
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; decide
    rw [hΔ]; exact isUnit_one
  have _ : W.toAffine.IsElliptic := hEll
  refine ⟨W.toAffine.genus_functionField, ?_⟩
  rw [isSerreMinimal_iff, W.toAffine.genus_functionField,
    natCard_rationalPlaces_weierstrass W (fun p ↦ p.2 ^ 2 = p.1 ^ 3 - p.1 - 1) (fun p ↦ by
      rw [WeierstrassCurve.Affine.equation_iff]
      change p.2 ^ 2 + 0 * p.1 * p.2 + 0 * p.2 = p.1 ^ 3 + 0 * p.1 ^ 2 + (-1) * p.1 + (-1) ↔ _
      constructor <;> intro h <;> linear_combination h),
    Nat.card_zmod, natSqrt_eq_of_sq_le_lt (k := 3) (by norm_num) (by norm_num)]
  decide

/-- Negative witness for `IsSerreMaximal`: `y^2 = x^3 - x` over `ZMod 3` has genus `1` and `4`
rational places, strictly below `3 + 1 + 1 * Nat.sqrt 12 = 7`. -/
theorem not_isSerreMaximal_curveX3SubX_zmod_three :
    ¬ IsSerreMaximal (ZMod 3) (CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField := by
  have _ : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have _ : (CurveX3SubX.curve (ZMod 3)).toAffine.IsElliptic :=
    inferInstanceAs (CurveX3SubX.curve (ZMod 3)).IsElliptic
  rw [isSerreMaximal_iff, (CurveX3SubX.curve (ZMod 3)).toAffine.genus_functionField,
    natCard_rationalPlaces_weierstrass (CurveX3SubX.curve (ZMod 3))
      (fun p : ZMod 3 × ZMod 3 ↦ p.2 ^ 2 = p.1 ^ 3 - p.1)
      (fun p ↦ CurveX3SubX.equation_iff p.1 p.2),
    Nat.card_zmod, natSqrt_eq_of_sq_le_lt (k := 3) (by norm_num) (by norm_num)]
  decide

/-- Negative witness for `IsSerreMinimal`: `y^2 = x^3 - x` over `ZMod 3` has genus `1` and `4`
rational places, strictly above `3 + 1 - 1 * Nat.sqrt 12 = 1`. -/
theorem not_isSerreMinimal_curveX3SubX_zmod_three :
    ¬ IsSerreMinimal (ZMod 3) (CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField := by
  have _ : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have _ : (CurveX3SubX.curve (ZMod 3)).toAffine.IsElliptic :=
    inferInstanceAs (CurveX3SubX.curve (ZMod 3)).IsElliptic
  rw [isSerreMinimal_iff, (CurveX3SubX.curve (ZMod 3)).toAffine.genus_functionField,
    natCard_rationalPlaces_weierstrass (CurveX3SubX.curve (ZMod 3))
      (fun p : ZMod 3 × ZMod 3 ↦ p.2 ^ 2 = p.1 ^ 3 - p.1)
      (fun p ↦ CurveX3SubX.equation_iff p.1 p.2),
    Nat.card_zmod, natSqrt_eq_of_sq_le_lt (k := 3) (by norm_num) (by norm_num)]
  decide

/-- Non-square discriminant witness: `finiteFieldDisc 5 = -4 ≠ 0`. -/
theorem finiteFieldDisc_five_eq_neg_four : finiteFieldDisc 5 = -4 ∧ finiteFieldDisc 5 ≠ 0 := by
  rw [finiteFieldDisc_def, natSqrt_eq_of_sq_le_lt (k := 4) (by norm_num) (by norm_num)]
  norm_num

/-- Square discriminant witness: `finiteFieldDisc 4 = 0`. -/
theorem finiteFieldDisc_four_eq_zero : finiteFieldDisc 4 = 0 := by
  rw [finiteFieldDisc_def, natSqrt_eq_of_sq_le_lt (k := 4) (by norm_num) (by norm_num)]
  norm_num

/-- Positive-genus polynomial witness for Serre's palindromic splitting at `g = 1`, `q = 5`:
`P(X) = X^2 + 4 X + 5` is monic of degree `2`, `5`-palindromic, has all complex roots on
`‖α‖ = √5`, and satisfies `P.coeff 1 = 1 * Nat.sqrt (4 * 5)`. -/
theorem serre_maximal_poly_witness_zmod_five :
    let P : ℤ[X] := X ^ 2 + C 4 * X + C 5
    P.Monic ∧ P.natDegree = 2 * 1 ∧
      (∀ j ≤ 1, P.coeff j = (5 : ℤ) ^ (1 - j) * P.coeff (2 * 1 - j)) ∧
      (∀ α : ℂ, Polynomial.aeval α P = 0 → ‖α‖ = Real.sqrt (5 : ℝ)) ∧
      P.coeff (2 * 1 - 1) = (1 : ℤ) * (Nat.sqrt (4 * 5) : ℤ) := by
  set P : ℤ[X] := X ^ 2 + C 4 * X + C 5
  have hdeg : P.natDegree = 2 := by
    have h1 : (X ^ 2 + C 4 * X : ℤ[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · calc (C 4 * X : ℤ[X]).natDegree ≤ (C 4 : ℤ[X]).natDegree + X.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
          _ < 2 := by omega
          _ = (X ^ 2 : ℤ[X]).natDegree := (Polynomial.natDegree_X_pow 2).symm
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [Polynomial.natDegree_C, h1]; omega
  refine ⟨?_, hdeg, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;>
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · intro α hα
    have h1 : α ^ 2 + 4 * α + 5 = 0 := by
      simpa only [P, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.C_ofNat,
        map_ofNat] using hα
    have hquad : (α + 2) ^ 2 = -1 := by linear_combination h1
    have hcases : α + 2 = Complex.I ∨ α + 2 = -Complex.I := by
      have hprod : (α + 2 - Complex.I) * (α + 2 + Complex.I) = 0 := by
        calc (α + 2 - Complex.I) * (α + 2 + Complex.I)
            = (α + 2) ^ 2 - Complex.I ^ 2 := by ring
          _ = -1 - (-1) := by rw [hquad, Complex.I_sq]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hnorm_sq : ‖α‖ ^ 2 = 5 := by
      rw [← Complex.normSq_eq_norm_sq]
      rcases hcases with h | h
      · rw [show α = -2 + Complex.I by linear_combination h, Complex.normSq_apply]; norm_num
      · rw [show α = -2 - Complex.I by linear_combination h, Complex.normSq_apply]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg α), hnorm_sq]
  · rw [natSqrt_eq_of_sq_le_lt (k := 4) (by norm_num) (by norm_num)]
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X]

end Witnesses

end TauCeti
