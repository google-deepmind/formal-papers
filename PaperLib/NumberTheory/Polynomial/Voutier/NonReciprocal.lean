/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Content
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField

/-!
# Reductions for Voutier's Corollary 2: Non-Units, Non-Reciprocal Polynomials, and Prime Powers

This module proves the structural reductions for Voutier's Corollary 2 Mahler-measure lower bound
`2 / (log (3 * d)) ^ 3 < log M(α)` under standard Lean axioms:

1. **Non-unit algebraic numbers**: for any algebraic `α ≠ 0` whose `primitiveMinpoly α` is not
   monic or has constant term `|f(0)| ≠ 1`, we have `M(α) ≥ 2`, giving
   `log M(α) ≥ log 2 > 2 / (log (3 * d)) ^ 3` whenever `d ≥ 2`.
2. **Non-reciprocal algebraic units (Blaschke-product argument)**: if `α ≠ 0` is algebraic, not a
   root of unity, and `f = primitiveMinpoly α` is monic with `|f(0)| = 1` and
   `f ≠ C (f(0)) * f.reverse`, then `f` has no roots on the unit circle and the maximum modulus
   principle applied to a normalized Blaschke-product difference yields
   `2 * M(α) ^ 2 - M(α) - 2 ≥ 0`, hence `M(α) ≥ (1 + √17) / 4 > 32 / 25`, and
   `log M(α) > 2 / (log (3 * d)) ^ 3` when `d ≥ 3`.
3. **Reciprocal parity**: every irreducible reciprocal polynomial `f = C (f(0)) * f.reverse` of
   degree `d ≥ 2` with `|f(0)| = 1` has even degree and `f(0) = 1`.
4. **Prime-power degree reduction**: if `deg(α ^ p) < deg(α)` for a prime `p`, then either
   `log M(α) ≥ log 2 > 2 / (log (3 * d)) ^ 3` or there exists a nontorsion algebraic element `β`
   of strictly smaller degree `2 ≤ deg(β) < deg(α)` with `M(β) ≤ M(α)`.

## Main results

All results below live in `namespace PaperLib.NumberTheory.Polynomial.Voutier` and are proved
under standard Lean axioms:

* `PaperLib.NumberTheory.Polynomial.Voutier.two_div_log_three_mul_cube_lt_log_two`:
  `2 / (log (3 * d)) ^ 3 < log 2` for `d ≥ 2`.
* `PaperLib.NumberTheory.Polynomial.Voutier.abs_coeff_zero_le_mahlerMeasure`:
  `|(primitiveMinpoly α).coeff 0| ≤ M(α)` for algebraic `α`.
* `PaperLib.NumberTheory.Polynomial.Voutier.two_le_mahlerMeasure_of_nonUnit`:
  `2 ≤ M(α)` for non-unit algebraic `α ≠ 0`.
* `PaperLib.NumberTheory.Polynomial.Voutier.two_div_log_three_mul_cube_lt_log_of_nonUnit`:
  `2 / (log (3 * d)) ^ 3 < log M(α)` for non-unit algebraic `α` of degree `d ≥ 2`.
* `PaperLib.NumberTheory.Polynomial.Voutier.`
  `two_mul_mahlerMeasure_sq_sub_sub_two_nonneg_of_ne_reverse`:
  Blaschke-product quadratic bound `0 ≤ 2 * M(α) ^ 2 - M(α) - 2` for non-reciprocal algebraic
  units `α ≠ 0` that are not roots of unity.
* `PaperLib.NumberTheory.Polynomial.Voutier.`
  `one_add_sqrt_seventeen_div_four_le_mahlerMeasure_of_ne_reverse`:
  exact radical lower bound `(1 + √17) / 4 ≤ M(α)` for non-reciprocal algebraic units `α ≠ 0`.
* `PaperLib.NumberTheory.Polynomial.Voutier.mahlerMeasure_gt_nonReciprocal_of_ne_reverse`:
  rational lower bound `32 / 25 < M(α)` for non-reciprocal algebraic units `α ≠ 0`.
* `PaperLib.NumberTheory.Polynomial.Voutier.two_div_log_three_mul_cube_lt_log_of_nonReciprocal`:
  `2 / (log (3 * d)) ^ 3 < log M(α)` for non-reciprocal algebraic units of degree `d ≥ 3`.
* `PaperLib.NumberTheory.Polynomial.Voutier.even_and_coeff_zero_eq_one_of_reciprocal`:
  `Even d` and `(primitiveMinpoly α).coeff 0 = 1` for reciprocal algebraic units of degree
  `d ≥ 2`.
* `PaperLib.NumberTheory.Polynomial.Voutier.exists_smaller_degree_of_natDegree_pow_prime_lt`:
  prime-power degree reduction when `deg(α ^ p) < deg(α)`.

## References

* P. Voutier, *An effective lower bound for the height of algebraic numbers*, *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, `doi:10.4064/aa-74-1-81-95`.
* C. J. Smyth, *On the product of the conjugates outside the unit circle of an algebraic integer*,
  *Bull. London Math. Soc.* **3** (1971), 169–175, `doi:10.1112/blms/3.2.169`.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Metric

namespace PaperLib.NumberTheory.Polynomial.Voutier

private lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_map_norm_le (s : Multiset ℂ) :
    (s.map norm).prod ≤ (s.map fun z => max 1 ‖z‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine mul_le_mul (le_max_right 1 ‖a‖) ih ?_ (le_trans zero_le_one (le_max_left 1 ‖a‖))
    exact Multiset.prod_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact norm_nonneg z

private lemma diffContOnCl_mul {f g : ℂ → ℂ} {s : Set ℂ}
    (hf : DiffContOnCl ℂ f s) (hg : DiffContOnCl ℂ g s) :
    DiffContOnCl ℂ (fun z => f z * g z) s :=
  ⟨hf.differentiableOn.mul hg.differentiableOn, hf.continuousOn.mul hg.continuousOn⟩

private lemma diffContOnCl_sub {f g : ℂ → ℂ} {s : Set ℂ}
    (hf : DiffContOnCl ℂ f s) (hg : DiffContOnCl ℂ g s) :
    DiffContOnCl ℂ (fun z => f z - g z) s :=
  ⟨hf.differentiableOn.sub hg.differentiableOn, hf.continuousOn.sub hg.continuousOn⟩

private lemma diffContOnCl_div {f g : ℂ → ℂ} {s : Set ℂ}
    (hf : DiffContOnCl ℂ f s) (hg : DiffContOnCl ℂ g s)
    (h0 : ∀ z ∈ closure s, g z ≠ 0) :
    DiffContOnCl ℂ (fun z => f z / g z) s :=
  ⟨hf.differentiableOn.div hg.differentiableOn (fun z hz => h0 z (subset_closure hz)),
    hf.continuousOn.div hg.continuousOn h0⟩

/-- Numerical threshold: for all `d ≥ 2`, `2 / (log (3 * d)) ^ 3 < log 2`. -/
theorem two_div_log_three_mul_cube_lt_log_two {d : ℕ} (hd : 2 ≤ d) :
    2 / (Real.log (3 * (d : ℝ))) ^ 3 < Real.log 2 := by
  have hlog6 : (7 / 4 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h7 : Real.exp (7 : ℝ) < (6 : ℝ) ^ 4 := by
      rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      calc (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 := by gcongr
        _ < (6 : ℝ) ^ 4 := by norm_num
    have hpow : (Real.exp (7 / 4 : ℝ)) ^ 4 < (6 : ℝ) ^ 4 := by
      rw [← Real.exp_natCast_mul, show (4 : ℕ) * (7 / 4 : ℝ) = 7 by norm_num]
      exact h7
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
  have hlog3d : (7 / 4 : ℝ) < Real.log (3 * (d : ℝ)) :=
    hlog6.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 6 ≤ 3 * d)))
  have hdiv : 2 / (Real.log (3 * (d : ℝ))) ^ 3 < 2 / (7 / 4 : ℝ) ^ 3 :=
    div_lt_div_of_pos_left two_pos (by norm_num) (by gcongr)
  linarith [Real.log_two_gt_d9, show (2 : ℝ) / (7 / 4 : ℝ) ^ 3 < 0.693147 by norm_num]

/-- The absolute value of the constant term of `primitiveMinpoly α` is at most `mahlerMeasure α`. -/
theorem abs_coeff_zero_le_mahlerMeasure {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) :
    (|(TauCeti.primitiveMinpoly α).coeff 0| : ℝ) ≤ TauCeti.mahlerMeasure α := by
  have hmon : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).Monic :=
    (minpoly.monic hα.isIntegral).map _
  have hsplits : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).Splits :=
    IsAlgClosed.splits _
  have hprod :
      ((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0 =
        (-1) ^ ((minpoly ℚ α).map (algebraMap ℚ ℂ)).natDegree *
          ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots.prod := by
    have h := hsplits.eq_prod_roots_of_monic hmon
    have h0 := congrArg (fun p => p.coeff 0) h
    simpa [coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.prod_map_neg,
      hsplits.natDegree_eq_card_roots] using h0
  have hnorm_c0 :
      ‖((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0‖ =
        (((minpoly ℚ α).aroots ℂ).map norm).prod := by
    rw [hprod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_multiset_prod, aroots_def]
  have hmap : (TauCeti.primitiveMinpoly α).map (Int.castRingHom ℂ) =
      C ((TauCeti.primitiveMinpoly α).leadingCoeff : ℂ) *
        (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
    have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, TauCeti.map_primitiveMinpoly hα]
    simp
  have hc0 : ((TauCeti.primitiveMinpoly α).coeff 0 : ℂ) =
      ((TauCeti.primitiveMinpoly α).leadingCoeff : ℂ) *
        ((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0 := by
    have := congrArg (fun p => p.coeff 0) hmap
    simpa using this
  have hlc_pos : (0 : ℝ) < ((TauCeti.primitiveMinpoly α).leadingCoeff : ℝ) := by
    exact_mod_cast TauCeti.leadingCoeff_primitiveMinpoly_pos α
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod]
  have hnorm_eq : (|(TauCeti.primitiveMinpoly α).coeff 0| : ℝ) =
      ((TauCeti.primitiveMinpoly α).leadingCoeff : ℝ) *
        (((minpoly ℚ α).aroots ℂ).map norm).prod := by
    have h1 : ‖((TauCeti.primitiveMinpoly α).coeff 0 : ℂ)‖ =
        (|(TauCeti.primitiveMinpoly α).coeff 0| : ℝ) := by
      rw [Complex.norm_intCast]
    rw [← h1, hc0, norm_mul, Complex.norm_intCast, abs_of_pos hlc_pos, hnorm_c0]
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_left (multiset_prod_map_norm_le _) hlc_pos.le

/-- If `α ≠ 0` is algebraic over `ℚ` and `TauCeti.primitiveMinpoly α` is not monic with
constant term `±1`, then `2 ≤ TauCeti.mahlerMeasure α`. -/
theorem two_le_mahlerMeasure_of_nonUnit {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hnu : (TauCeti.primitiveMinpoly α).leadingCoeff ≠ 1 ∨
      |(TauCeti.primitiveMinpoly α).coeff 0| ≠ 1) :
    (2 : ℝ) ≤ TauCeti.mahlerMeasure α := by
  rcases hnu with hlc | hc0
  · have hpos := TauCeti.leadingCoeff_primitiveMinpoly_pos α
    have h2 : (2 : ℤ) ≤ (TauCeti.primitiveMinpoly α).leadingCoeff := by omega
    exact (by exact_mod_cast h2 : (2 : ℝ) ≤ _).trans (TauCeti.leadingCoeff_le_mahlerMeasure α)
  · have hne0 : (TauCeti.primitiveMinpoly α).coeff 0 ≠ 0 :=
      TauCeti.coeff_zero_primitiveMinpoly_ne_zero hα0
    have h1le : (1 : ℤ) ≤ |(TauCeti.primitiveMinpoly α).coeff 0| := Int.one_le_abs hne0
    have h2 : (2 : ℤ) ≤ |(TauCeti.primitiveMinpoly α).coeff 0| := by omega
    exact (by exact_mod_cast h2 : (2 : ℝ) ≤ _).trans (abs_coeff_zero_le_mahlerMeasure hα)

/-- If `primitiveMinpoly α` is not a monic polynomial with constant term `±1`, then `M(α) ≥ 2` and
Voutier's Corollary 2 bound holds for all `d ≥ 2`. -/
theorem two_div_log_three_mul_cube_lt_log_of_nonUnit {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (hnu : (TauCeti.primitiveMinpoly α).leadingCoeff ≠ 1 ∨
      |(TauCeti.primitiveMinpoly α).coeff 0| ≠ 1) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hd
  exact (two_div_log_three_mul_cube_lt_log_two hd).trans_le
    (Real.log_le_log zero_lt_two (two_le_mahlerMeasure_of_nonUnit hα hα0 hnu))

/-- A monic irreducible non-reciprocal integer polynomial with constant term `±1` has no complex
roots on the unit circle. -/
private lemma norm_ne_one_of_root_of_ne_reverse {F : Type*} [Field F] [CharZero F] {α : F}
    (hα0 : α ≠ 0)
    (hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hnonrec : TauCeti.primitiveMinpoly α ≠
      C ((TauCeti.primitiveMinpoly α).coeff 0) * (TauCeti.primitiveMinpoly α).reverse)
    {z : ℂ} (hz : z ∈ ((TauCeti.primitiveMinpoly α).map (Int.castRingHom ℂ)).roots) :
    ‖z‖ ≠ 1 := by
  intro hnorm
  set f := TauCeti.primitiveMinpoly α
  set ε := f.coeff 0
  have hε2 : ε * ε = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc0 with h | h <;> simp [ε, h]
  have hfne : f ≠ 0 := TauCeti.primitiveMinpoly_ne_zero α
  have hfc_ne : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hfne
  have hfz : Polynomial.aeval z f = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots hfc_ne).mp hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hnorm
  have hzbar : (starRingEnd ℂ) z = z⁻¹ := by
    have hmul : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hfbar : Polynomial.aeval z⁻¹ f = 0 := by
    rw [← hzbar]
    have h1 := congrArg (starRingEnd ℂ) hfz
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow] using h1
  have hrev_z : Polynomial.aeval z f.reverse = 0 := by
    have h := (f.eval₂_inv_reverse_eq_zero_iff (algebraMap ℤ ℂ) (inv_ne_zero hz0)).mpr
    rw [inv_inv] at h
    exact h (by simpa [Polynomial.aeval_def] using hfbar)
  have hz_alg : IsAlgebraic ℚ z := by
    refine ⟨f.map (algebraMap ℤ ℚ),
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).mpr hfne, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact hfz
  have hmin : minpoly ℚ z = minpoly ℚ α :=
    (TauCeti.minpoly_eq_of_aeval_primitiveMinpoly_eq_zero hfz).symm
  have hprim_eq : TauCeti.primitiveMinpoly z = f :=
    TauCeti.primitiveMinpoly_eq_of_minpoly_eq hmin
  have hdvd : f ∣ f.reverse := by
    have h := (TauCeti.primitiveMinpoly_dvd_iff hz_alg).mpr hrev_z
    rwa [hprim_eq] at h
  obtain ⟨q, hq⟩ := hdvd
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree]
    have htr : f.natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr
        (Or.inr (TauCeti.coeff_zero_primitiveMinpoly_ne_zero hα0))
    omega
  have hqne : q ≠ 0 := by
    intro h; rw [h, mul_zero] at hq
    exact hfne (Polynomial.reverse_eq_zero.mp hq)
  have hqdeg : q.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hfne hqne
    rw [← hq, hrev_deg] at hdeg
    omega
  have hqeq : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  have hrev_lc : f.reverse.leadingCoeff = ε := by
    rw [Polynomial.reverse_leadingCoeff]
    have htr : f.natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr
        (Or.inr (TauCeti.coeff_zero_primitiveMinpoly_ne_zero hα0))
    simp [Polynomial.trailingCoeff, htr, ε]
  have hq0 : q.coeff 0 = ε := by
    have hlc_prod := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hlc, one_mul, hrev_lc, hqeq, Polynomial.leadingCoeff_C]
      at hlc_prod
    exact hlc_prod.symm
  apply hnonrec
  rw [hq, hqeq, hq0, mul_left_comm, ← C_mul, hε2, map_one, mul_one]

/-- Elementary unit-circle Blaschke identity: for `‖z‖ = 1`, `‖1 - conj r * z‖ = ‖z - r‖`. -/
private lemma norm_one_sub_conj_mul_eq_norm_sub {r z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - (starRingEnd ℂ) r * z‖ = ‖z - r‖ := by
  have h1 : ‖(starRingEnd ℂ) (1 - (starRingEnd ℂ) r * z)‖ = ‖1 - (starRingEnd ℂ) r * z‖ :=
    Complex.norm_conj _
  rw [← h1, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hmul : (starRingEnd ℂ) z * (z - r) = 1 - r * (starRingEnd ℂ) z := by
    have hz1 : (starRingEnd ℂ) z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    linear_combination hz1
  rw [← hmul, norm_mul, Complex.norm_conj, hz, one_mul]

/-- Elementary Möbius automorphism norm identity: if `‖u‖ = 1` and `‖a‖ < 1`, then
`‖(u - a) / (1 - conj a * u)‖ = 1`. -/
private lemma norm_mobius_eq_one {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) :
    ‖(u - a) / (1 - (starRingEnd ℂ) a * u)‖ = 1 := by
  have hden : 1 - (starRingEnd ℂ) a * u ≠ 0 := by
    intro h
    have h1 : ‖(starRingEnd ℂ) a * u‖ = 1 := by
      have : (starRingEnd ℂ) a * u = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_conj, hu, mul_one] at h1
    linarith
  rw [norm_div, norm_one_sub_conj_mul_eq_norm_sub hu, div_self]
  intro h0
  rw [norm_eq_zero, sub_eq_zero] at h0
  subst h0
  linarith

/-- **Blaschke-product quadratic bound for non-reciprocal algebraic units**: if `α ≠ 0` is
algebraic over `ℚ`, not a root of unity, and `TauCeti.primitiveMinpoly α` is monic with
constant term `±1` and non-reciprocal (`f ≠ C (f.coeff 0) * f.reverse`), then
`0 ≤ 2 * TauCeti.mahlerMeasure α ^ 2 - TauCeti.mahlerMeasure α - 2`. -/
theorem two_mul_mahlerMeasure_sq_sub_sub_two_nonneg_of_ne_reverse
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hord : ¬IsOfFinOrder α)
    (hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hnonrec : TauCeti.primitiveMinpoly α ≠
      C ((TauCeti.primitiveMinpoly α).coeff 0) * (TauCeti.primitiveMinpoly α).reverse) :
    0 ≤ 2 * TauCeti.mahlerMeasure α ^ 2 - TauCeti.mahlerMeasure α - 2 := by
  set f := TauCeti.primitiveMinpoly α
  set ε := f.coeff 0
  set d := f.natDegree
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hc0
  have hf_monic : f.Monic := hlc
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  set fRevC : ℂ[X] := (C ε * f.reverse).map (Int.castRingHom ℂ)
  have hfC_monic : fC.Monic := hf_monic.map _
  have hfC_splits : fC.Splits := IsAlgClosed.splits _
  set R : Multiset ℂ := fC.roots
  have hfC_prod : fC = (R.map fun r => X - C r).prod := hfC_splits.eq_prod_roots_of_monic hfC_monic
  have hno_unit : ∀ r ∈ R, ‖r‖ ≠ 1 := fun r hr =>
    norm_ne_one_of_root_of_ne_reverse hα0 hlc hc0 hnonrec hr
  set Rlt : Multiset ℂ := R.filter fun r => ‖r‖ < 1
  set Rgt : Multiset ℂ := R.filter fun r => 1 < ‖r‖
  have hR_split : R = Rlt + Rgt := by
    have h1 := (Multiset.filter_add_not (fun r : ℂ => ‖r‖ < 1) R).symm
    have h2 : R.filter (fun r => ¬‖r‖ < 1) = Rgt := by
      apply Multiset.filter_congr
      intro r hr
      have hne := hno_unit r hr
      exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) hne.symm, fun h => not_lt.mpr h.le⟩
    rw [h2] at h1
    exact h1
  set P : ℂ[X] :=
    (Rlt.map fun r => 1 - C ((starRingEnd ℂ) r) * X).prod *
      (Rgt.map fun r => X - C r).prod
  have hP_ne_zero : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0 := by
    intro z hz
    simp only [P, eval_mul, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      eval_sub, eval_one, eval_C, eval_X]
    refine mul_ne_zero ?_ ?_
    · refine Multiset.prod_ne_zero fun h0 => ?_
      rcases Multiset.mem_map.mp h0 with ⟨r, hr, hr0⟩
      have hrlt : ‖r‖ < 1 := (Multiset.mem_filter.mp hr).2
      have hmul : ‖(starRingEnd ℂ) r * z‖ = 1 := by
        have : (starRingEnd ℂ) r * z = 1 := (sub_eq_zero.mp hr0).symm
        rw [this, norm_one]
      rw [norm_mul, Complex.norm_conj] at hmul
      nlinarith [norm_nonneg r, norm_nonneg z]
    · refine Multiset.prod_ne_zero fun h0 => ?_
      rcases Multiset.mem_map.mp h0 with ⟨r, hr, hr0⟩
      have hrgt : 1 < ‖r‖ := (Multiset.mem_filter.mp hr).2
      have hzr : z = r := sub_eq_zero.mp hr0
      rw [hzr] at hz
      linarith
  have hP0_norm : ‖P.eval 0‖ = TauCeti.mahlerMeasure α := by
    have hP0 : P.eval 0 = (Rgt.map fun r => -r).prod := by
      simp [P, eval_multiset_prod, Multiset.map_map]
    rw [hP0, norm_multiset_prod, Multiset.map_map]
    have hRgt_eq : (Rgt.map (norm ∘ fun r : ℂ => -r)).prod =
        (R.map fun r : ℂ => max 1 ‖r‖).prod := by
      rw [hR_split, Multiset.map_add, Multiset.prod_add]
      have hlt_one : (Rlt.map fun r : ℂ => max 1 ‖r‖).prod = 1 := by
        apply Multiset.prod_eq_one
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
        exact max_eq_left (Multiset.mem_filter.mp hr).2.le
      have hgt_eq : Rgt.map (norm ∘ fun r : ℂ => -r) = Rgt.map (fun r : ℂ => max 1 ‖r‖) := by
        apply Multiset.map_congr rfl
        intro r hr
        have hrgt : 1 < ‖r‖ := (Multiset.mem_filter.mp hr).2
        simp [max_eq_right hrgt.le]
      rw [hlt_one, one_mul, hgt_eq]
    rw [hRgt_eq, TauCeti.mahlerMeasure_def, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      hfC_monic.leadingCoeff, norm_one, one_mul]
  have hM_gt_one : 1 < TauCeti.mahlerMeasure α := by
    refine lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure α) ?_
    intro h1
    rcases (TauCeti.mahlerMeasure_eq_one_iff hα).mp h1.symm with rfl | ⟨n, hn, hpow⟩
    · exact hα0 rfl
    · exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
  have hnorm_fC_eq_P : ∀ z : ℂ, ‖z‖ = 1 → ‖fC.eval z‖ = ‖P.eval z‖ := by
    intro z hz
    rw [hfC_prod, hR_split, Multiset.map_add, Multiset.prod_add]
    simp only [P, eval_mul, eval_multiset_prod, norm_mul, norm_multiset_prod, Multiset.map_map,
      Function.comp_def, eval_sub, eval_one, eval_C, eval_X]
    congr 1
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    exact (norm_one_sub_conj_mul_eq_norm_sub hz).symm
  have hnorm_fRevC_eq_P : ∀ z : ℂ, ‖z‖ = 1 → ‖fRevC.eval z‖ = ‖P.eval z‖ := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hzbar : (starRingEnd ℂ) z = z⁻¹ := by
      have hmul : z * (starRingEnd ℂ) z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have hrev_eval : fRevC.eval z = (ε : ℂ) * z ^ d * fC.eval z⁻¹ := by
      simp only [fRevC, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C]
      have h1 : (f.reverse.map (Int.castRingHom ℂ)).eval z =
          z ^ d * (f.map (Int.castRingHom ℂ)).eval z⁻¹ := by
        rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
        have h2 := @Polynomial.eval₂_reverse_mul_pow _ _ _ _ (Int.castRingHom ℂ) z⁻¹
          (invertibleOfNonzero (inv_ne_zero hz0)) f
        rw [invOf_eq_inv, inv_inv] at h2
        calc eval₂ (Int.castRingHom ℂ) z f.reverse
            = eval₂ (Int.castRingHom ℂ) z f.reverse * (z⁻¹ ^ d * z ^ d) := by
                rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one]
          _ = (eval₂ (Int.castRingHom ℂ) z f.reverse * z⁻¹ ^ d) * z ^ d := by ring
          _ = eval₂ (Int.castRingHom ℂ) z⁻¹ f * z ^ d := by rw [h2]
          _ = z ^ d * eval₂ (Int.castRingHom ℂ) z⁻¹ f := by ring
      rw [h1, mul_assoc]
      rfl
    have hfC_conj : fC.eval z⁻¹ = (starRingEnd ℂ) (fC.eval z) := by
      rw [← hzbar]
      simp only [fC, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hrev_eval, hfC_conj, norm_mul, norm_mul, norm_pow, Complex.norm_conj, hε_norm, hz,
      one_pow, one_mul, one_mul]
    exact hnorm_fC_eq_P z hz
  -- Define `u = fC / P` and `v = fRevC / P` on the closed unit disk.
  set u : ℂ → ℂ := fun z => fC.eval z / P.eval z
  set v : ℂ → ℂ := fun z => fRevC.eval z / P.eval z
  have hP_diff : DiffContOnCl ℂ (fun z => P.eval z) (ball 0 1) :=
    P.differentiable.diffContOnCl
  have hP_cl_ne : ∀ z ∈ closure (ball (0 : ℂ) 1), P.eval z ≠ 0 := fun z hz =>
    hP_ne_zero z (by simpa [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall] using hz)
  have hu_diff : DiffContOnCl ℂ u (ball 0 1) :=
    diffContOnCl_div fC.differentiable.diffContOnCl hP_diff hP_cl_ne
  have hv_diff : DiffContOnCl ℂ v (ball 0 1) :=
    diffContOnCl_div fRevC.differentiable.diffContOnCl hP_diff hP_cl_ne
  have hfront : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
  have hu_sphere : ∀ z ∈ sphere (0 : ℂ) 1, ‖u z‖ = 1 := by
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hPz : ‖P.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr (hP_ne_zero z hzn.le)
    simp only [u, norm_div, hnorm_fC_eq_P z hzn, div_self hPz]
  have hv_sphere : ∀ z ∈ sphere (0 : ℂ) 1, ‖v z‖ = 1 := by
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hPz : ‖P.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr (hP_ne_zero z hzn.le)
    simp only [v, norm_div, hnorm_fRevC_eq_P z hzn, div_self hPz]
  have hu_le_one : ∀ z ∈ closure (ball (0 : ℂ) 1), ‖u z‖ ≤ 1 := fun z hz =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hu_diff
      (fun w hw => (hu_sphere w (hfront ▸ hw)).le) hz
  have hv_le_one : ∀ z ∈ closure (ball (0 : ℂ) 1), ‖v z‖ ≤ 1 := fun z hz =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hv_diff
      (fun w hw => (hv_sphere w (hfront ▸ hw)).le) hz
  set a0 : ℂ := (ε : ℂ) / P.eval 0
  have hu0 : u 0 = a0 := by
    simp [u, a0, fC, coeff_zero_eq_eval_zero, ε]
  have hv0 : v 0 = a0 := by
    simp [v, a0, fRevC, hlc]
  have ha0_norm : ‖a0‖ = (TauCeti.mahlerMeasure α)⁻¹ := by
    rw [norm_div, hε_norm, hP0_norm, one_div]
  have ha0_lt_one : ‖a0‖ < 1 := by
    rw [ha0_norm]
    exact inv_lt_one_of_one_lt₀ hM_gt_one
  have hden_u : ∀ z ∈ closure (ball (0 : ℂ) 1), 1 - (starRingEnd ℂ) a0 * u z ≠ 0 := by
    intro z hz h0
    have h1 : ‖(starRingEnd ℂ) a0 * u z‖ = 1 := by
      have : (starRingEnd ℂ) a0 * u z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    have hle : ‖a0‖ * ‖u z‖ ≤ ‖a0‖ * 1 :=
      mul_le_mul_of_nonneg_left (hu_le_one z hz) (norm_nonneg a0)
    linarith
  have hden_v : ∀ z ∈ closure (ball (0 : ℂ) 1), 1 - (starRingEnd ℂ) a0 * v z ≠ 0 := by
    intro z hz h0
    have h1 : ‖(starRingEnd ℂ) a0 * v z‖ = 1 := by
      have : (starRingEnd ℂ) a0 * v z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    have hle : ‖a0‖ * ‖v z‖ ≤ ‖a0‖ * 1 :=
      mul_le_mul_of_nonneg_left (hv_le_one z hz) (norm_nonneg a0)
    linarith
  -- Factor `f - C ε * f.reverse = X ^ k * Q` with `Q.coeff 0 ≠ 0`.
  set D : ℤ[X] := f - C ε * f.reverse
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hnonrec
  set k : ℕ := D.natTrailingDegree
  have hD_dvd : X ^ k ∣ D := Polynomial.X_pow_dvd_iff.mpr fun m hm =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm
  obtain ⟨Q, hQ⟩ := hD_dvd
  have hQ0_ne : Q.coeff 0 ≠ 0 := by
    have hcoeff := congrArg (fun p => p.coeff k) hQ
    rw [Polynomial.coeff_X_pow_mul'] at hcoeff
    simp only [le_refl, ↓reduceIte, tsub_self] at hcoeff
    rw [← hcoeff]
    exact Polynomial.trailingCoeff_ne_zero.mpr hD_ne
  set QC : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hdiff_eq : ∀ z : ℂ, fC.eval z - fRevC.eval z = z ^ k * QC.eval z := by
    intro z
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℂ)) hQ
    simp only [D, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X] at hmap
    have hev := congrArg (Polynomial.eval z) hmap
    simpa [fC, fRevC, QC] using hev
  -- Define `g(z) = ((1 - ‖a0‖^2) * QC(z)) / (P(z) * (1 - conj a0 * u z) * (1 - conj a0 * v z))`.
  set c0 : ℂ := ((1 - ‖a0‖ ^ 2 : ℝ) : ℂ)
  set g : ℂ → ℂ := fun z =>
    (c0 * QC.eval z) /
      (P.eval z * (1 - (starRingEnd ℂ) a0 * u z) * (1 - (starRingEnd ℂ) a0 * v z))
  have hg_diff : DiffContOnCl ℂ g (ball 0 1) := by
    refine diffContOnCl_div (diffContOnCl_mul diffContOnCl_const QC.differentiable.diffContOnCl)
      (diffContOnCl_mul
        (diffContOnCl_mul hP_diff
          (diffContOnCl_sub diffContOnCl_const (diffContOnCl_mul diffContOnCl_const hu_diff)))
        (diffContOnCl_sub diffContOnCl_const (diffContOnCl_mul diffContOnCl_const hv_diff))) ?_
    intro z hz
    exact mul_ne_zero (mul_ne_zero (hP_cl_ne z hz) (hden_u z hz)) (hden_v z hz)
  have hg_frontier : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖g z‖ ≤ 2 := by
    intro z hz
    have hzs : z ∈ sphere (0 : ℂ) 1 := hfront ▸ hz
    have hzn : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hzs
    have hzcl : z ∈ closure (ball (0 : ℂ) 1) := frontier_subset_closure hz
    have hPz : P.eval z ≠ 0 := hP_ne_zero z hzn.le
    have hdu : 1 - (starRingEnd ℂ) a0 * u z ≠ 0 := hden_u z hzcl
    have hdv : 1 - (starRingEnd ℂ) a0 * v z ≠ 0 := hden_v z hzcl
    have hzk_g : z ^ k * g z =
        (u z - a0) / (1 - (starRingEnd ℂ) a0 * u z) -
          (v z - a0) / (1 - (starRingEnd ℂ) a0 * v z) := by
      have ha0_mul : (starRingEnd ℂ) a0 * a0 = (‖a0‖ ^ 2 : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp
      have huv : u z - v z = z ^ k * QC.eval z / P.eval z := by
        simp only [u, v, ← sub_div, hdiff_eq z]
      have hnum : (u z - a0) * (1 - (starRingEnd ℂ) a0 * v z) -
          (1 - (starRingEnd ℂ) a0 * u z) * (v z - a0) = c0 * (u z - v z) := by
        simp only [c0, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
        linear_combination -(u z - v z) * ha0_mul
      rw [div_sub_div _ _ hdu hdv, hnum, huv]
      simp only [g]
      field_simp [hPz, hdu, hdv]
    have hnorm_zk : ‖z ^ k * g z‖ = ‖g z‖ := by
      rw [norm_mul, norm_pow, hzn, one_pow, one_mul]
    rw [← hnorm_zk, hzk_g]
    calc ‖(u z - a0) / (1 - (starRingEnd ℂ) a0 * u z) -
            (v z - a0) / (1 - (starRingEnd ℂ) a0 * v z)‖
        ≤ ‖(u z - a0) / (1 - (starRingEnd ℂ) a0 * u z)‖ +
            ‖(v z - a0) / (1 - (starRingEnd ℂ) a0 * v z)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
            rw [norm_mobius_eq_one (hu_sphere z hzs) ha0_lt_one,
              norm_mobius_eq_one (hv_sphere z hzs) ha0_lt_one]
      _ = 2 := by norm_num
  have h0cl : (0 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; simp
  have hg0_le : ‖g 0‖ ≤ 2 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_diff hg_frontier h0cl
  -- Evaluate `‖g 0‖` explicitly.
  have h1sub_pos : 0 < 1 - ‖a0‖ ^ 2 := by nlinarith [norm_nonneg a0]
  have h1sub_eq : 1 - (starRingEnd ℂ) a0 * a0 = c0 := by
    have ha0_mul : (starRingEnd ℂ) a0 * a0 = (‖a0‖ ^ 2 : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
    simp only [c0, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    linear_combination -ha0_mul
  have hc0_ne : c0 ≠ 0 := by
    change ((1 - ‖a0‖ ^ 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast h1sub_pos.ne'
  have hg0_val : ‖g 0‖ = ‖(Q.coeff 0 : ℂ)‖ / (TauCeti.mahlerMeasure α * (1 - ‖a0‖ ^ 2)) := by
    have hge : g 0 = (Q.coeff 0 : ℂ) / (P.eval 0 * c0) := by
      have hQC0 : QC.eval 0 = (Q.coeff 0 : ℂ) := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [QC]
      simp only [g, hu0, hv0, h1sub_eq, hQC0]
      have hP0 : P.eval 0 ≠ 0 := hP_ne_zero 0 (by simp)
      field_simp [hP0, hc0_ne]
    rw [hge, norm_div, norm_mul, hP0_norm, Complex.norm_real, Real.norm_of_nonneg h1sub_pos.le]
  have hQ0_ge : (1 : ℝ) ≤ ‖(Q.coeff 0 : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (1 : ℤ) ≤ |Q.coeff 0| := Int.one_le_abs hQ0_ne
    exact_mod_cast this
  set M := TauCeti.mahlerMeasure α
  have hM_pos : 0 < M := by linarith
  have hden_pos : 0 < M * (1 - ‖a0‖ ^ 2) := mul_pos hM_pos h1sub_pos
  have hkey : 1 ≤ 2 * (M * (1 - ‖a0‖ ^ 2)) := by
    have h1 : 1 / (M * (1 - ‖a0‖ ^ 2)) ≤ 2 := by
      calc 1 / (M * (1 - ‖a0‖ ^ 2))
          ≤ ‖(Q.coeff 0 : ℂ)‖ / (M * (1 - ‖a0‖ ^ 2)) :=
            div_le_div_of_nonneg_right hQ0_ge hden_pos.le
        _ = ‖g 0‖ := hg0_val.symm
        _ ≤ 2 := hg0_le
    exact (div_le_iff₀ hden_pos).mp h1
  have hquad : M ≤ 2 * M ^ 2 - 2 := by
    have hmul : M * (M * (1 - ‖a0‖ ^ 2)) = M ^ 2 - 1 := by
      rw [ha0_norm]
      field_simp [hM_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hkey hM_pos.le]
  linarith

/-- **Radical non-reciprocal Mahler-measure lower bound**: if `α ≠ 0` is algebraic over `ℚ`, not a
root of unity, and `TauCeti.primitiveMinpoly α` is monic with constant term `±1` and
non-reciprocal, then `(1 + Real.sqrt 17) / 4 ≤ TauCeti.mahlerMeasure α`. -/
theorem one_add_sqrt_seventeen_div_four_le_mahlerMeasure_of_ne_reverse
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hord : ¬IsOfFinOrder α)
    (hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hnonrec : TauCeti.primitiveMinpoly α ≠
      C ((TauCeti.primitiveMinpoly α).coeff 0) * (TauCeti.primitiveMinpoly α).reverse) :
    (1 + Real.sqrt 17) / 4 ≤ TauCeti.mahlerMeasure α := by
  have hquad :=
    two_mul_mahlerMeasure_sq_sub_sub_two_nonneg_of_ne_reverse hα hα0 hord hlc hc0 hnonrec
  have hM1 : (1 : ℝ) ≤ TauCeti.mahlerMeasure α := TauCeti.one_le_mahlerMeasure α
  have hsq : (17 : ℝ) ≤ (4 * TauCeti.mahlerMeasure α - 1) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt 17 ≤ 4 * TauCeti.mahlerMeasure α - 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  linarith

/-- **Smyth-type non-reciprocal lower bound via Blaschke products**: for any non-reciprocal
algebraic unit `α ≠ 0` that is not a root of unity, `32 / 25 < TauCeti.mahlerMeasure α`. -/
theorem mahlerMeasure_gt_nonReciprocal_of_ne_reverse {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hord : ¬IsOfFinOrder α)
    (hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hnonrec : TauCeti.primitiveMinpoly α ≠
      C ((TauCeti.primitiveMinpoly α).coeff 0) * (TauCeti.primitiveMinpoly α).reverse) :
    (32 / 25 : ℝ) < TauCeti.mahlerMeasure α := by
  have hrad :=
    one_add_sqrt_seventeen_div_four_le_mahlerMeasure_of_ne_reverse hα hα0 hord hlc hc0 hnonrec
  have hsqrt : (103 / 25 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Voutier's Corollary 2 bound holds for all non-reciprocal algebraic units of degree `d ≥ 3`. -/
theorem two_div_log_three_mul_cube_lt_log_of_nonReciprocal {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsAlgebraic ℚ α) (hd : 3 ≤ (minpoly ℚ α).natDegree) (hord : ¬IsOfFinOrder α)
    (hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hnonrec : TauCeti.primitiveMinpoly α ≠
      C ((TauCeti.primitiveMinpoly α).coeff 0) * (TauCeti.primitiveMinpoly α).reverse) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hd
  have hM := mahlerMeasure_gt_nonReciprocal_of_ne_reverse hα hα0 hord hlc hc0 hnonrec
  have h1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlogM : (1 / 5 : ℝ) < Real.log (TauCeti.mahlerMeasure α) := by
    have hlog32 : (1 / 5 : ℝ) < Real.log (32 / 25 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hpow : (Real.exp (1 / 5 : ℝ)) ^ 5 < (32 / 25 : ℝ) ^ 5 := by
        rw [← Real.exp_natCast_mul, show (5 : ℕ) * (1 / 5 : ℝ) = 1 by norm_num]
        linarith [h1, show (2.72 : ℝ) < (32 / 25 : ℝ) ^ 5 by norm_num]
      exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow
    exact hlog32.trans (Real.log_lt_log (by norm_num) hM)
  have hlog9 : (35 / 16 : ℝ) < Real.log 9 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hpow : (Real.exp (35 / 16 : ℝ)) ^ 16 < (9 : ℝ) ^ 16 := by
      rw [← Real.exp_natCast_mul, show (16 : ℕ) * (35 / 16 : ℝ) = 35 by norm_num]
      rw [show (35 : ℝ) = (35 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      calc (Real.exp 1) ^ 35 < (2.72 : ℝ) ^ 35 := by gcongr
        _ < (9 : ℝ) ^ 16 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 16 (by norm_num) hpow
  have hlog3d : (35 / 16 : ℝ) < Real.log (3 * ((minpoly ℚ α).natDegree : ℝ)) :=
    hlog9.trans_le (Real.log_le_log (by norm_num)
      (by exact_mod_cast (by omega : 9 ≤ 3 * (minpoly ℚ α).natDegree)))
  have hdiv : 2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 < 2 / (35 / 16 : ℝ) ^ 3 :=
    div_lt_div_of_pos_left two_pos (by norm_num) (by gcongr)
  linarith [show (2 : ℝ) / (35 / 16 : ℝ) ^ 3 < 1 / 5 by norm_num]

/-- An irreducible reciprocal polynomial `f = C (f(0)) * f.reverse` of degree `d ≥ 2` with
`|f(0)| = 1` must have even degree and `f(0) = 1`. -/
theorem even_and_coeff_zero_eq_one_of_reciprocal {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hrec : TauCeti.primitiveMinpoly α =
      C ((TauCeti.primitiveMinpoly α).coeff 0) * (TauCeti.primitiveMinpoly α).reverse) :
    Even (minpoly ℚ α).natDegree ∧ (TauCeti.primitiveMinpoly α).coeff 0 = 1 := by
  set f := TauCeti.primitiveMinpoly α
  set ε := f.coeff 0
  have hd_eq : f.natDegree = (minpoly ℚ α).natDegree := TauCeti.natDegree_primitiveMinpoly α
  have hirr : Irreducible f := TauCeti.irreducible_primitiveMinpoly hα
  have hno_root : ∀ r : ℤ, f.eval r ≠ 0 := by
    intro r hr
    have hdvd : X - C r ∣ f := Polynomial.dvd_iff_isRoot.mpr hr
    have hnotu : ¬IsUnit (X - C r : ℤ[X]) := by
      intro hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg
      exact one_ne_zero hdeg
    rcases hirr.dvd_iff.mp hdvd with hu | hassoc
    · exact hnotu hu
    · obtain ⟨u, hu⟩ := hassoc
      have hu_deg : (u : ℤ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hdeg : f.natDegree = 1 := by
        have hmul_deg := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul (TauCeti.primitiveMinpoly_ne_zero α) u.ne_zero,
          hu_deg, add_zero, Polynomial.natDegree_X_sub_C] at hmul_deg
        exact hmul_deg
      omega
  have heval_rev : ∀ r : ℤ, r * r = 1 → f.reverse.eval r = r ^ f.natDegree * f.eval r := by
    intro r hr
    have h2 := @Polynomial.eval₂_reverse_mul_pow _ _ _ _ (RingHom.id ℤ) r ⟨r, hr, hr⟩ f
    change f.reverse.eval r * r ^ f.natDegree = f.eval r at h2
    calc f.reverse.eval r = f.reverse.eval r * (r ^ f.natDegree * r ^ f.natDegree) := by
            rw [← mul_pow, hr, one_pow, mul_one]
      _ = (f.reverse.eval r * r ^ f.natDegree) * r ^ f.natDegree := by ring
      _ = f.eval r * r ^ f.natDegree := by rw [h2]
      _ = r ^ f.natDegree * f.eval r := by ring
  have hε_cases : ε = 1 ∨ ε = -1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc0 with h | h
    · left; exact h
    · right; exact h
  have hcoeff_one : ε = 1 := by
    rcases hε_cases with h | h
    · exact h
    · exfalso
      have hev := congrArg (Polynomial.eval (1 : ℤ)) hrec
      simp only [eval_mul, eval_C, heval_rev 1 (by norm_num), one_pow, one_mul] at hev
      have hf1 : f.eval 1 = 0 := by rw [h] at hev; omega
      exact hno_root 1 hf1
  refine ⟨?_, hcoeff_one⟩
  by_contra hnot_even
  have hodd : Odd f.natDegree := by
    rw [hd_eq]; exact Nat.not_even_iff_odd.mp hnot_even
  have hev := congrArg (Polynomial.eval (-1 : ℤ)) hrec
  simp only [eval_mul, eval_C, hcoeff_one, one_mul, heval_rev (-1) (by norm_num),
    hodd.neg_one_pow] at hev
  have hfneg : f.eval (-1) = 0 := by omega
  exact hno_root (-1) hfneg

/-- **Prime-power degree reduction**: if `deg(α ^ p) < deg(α)` for a prime `p`, then either
Voutier's Corollary 2 bound already holds for `α`, or there is a nontorsion algebraic element `β`
of strictly smaller degree `2 ≤ deg(β) < deg(α)` with `M(β) ≤ M(α)`. -/
theorem exists_smaller_degree_of_natDegree_pow_prime_lt {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree) (hord : ¬IsOfFinOrder α)
    {p : ℕ} (hp : p.Prime) (hlt : (minpoly ℚ (α ^ p)).natDegree < (minpoly ℚ α).natDegree) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 < Real.log (TauCeti.mahlerMeasure α) ∨
      ∃ β : F, IsAlgebraic ℚ β ∧ 2 ≤ (minpoly ℚ β).natDegree ∧
        (minpoly ℚ β).natDegree < (minpoly ℚ α).natDegree ∧ ¬IsOfFinOrder β ∧
        TauCeti.mahlerMeasure β ≤ TauCeti.mahlerMeasure α := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hd
  have hαp_alg : IsAlgebraic ℚ (α ^ p) := (hα.isIntegral.pow p).isAlgebraic
  have hαp_nfin : ¬IsOfFinOrder (α ^ p) := by
    intro h
    rw [isOfFinOrder_iff_pow_eq_one] at h
    rcases h with ⟨n, hn, hpow⟩
    rw [← pow_mul] at hpow
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨p * n, mul_pos hp.pos hn, hpow⟩)
  -- Helper: any nonzero `β` with `deg(β) < deg(α)`, `¬IsOfFinOrder β`, and `M(β) ≤ M(α)`.
  have finish_from : ∀ β : F, IsAlgebraic ℚ β → β ≠ 0 →
      (minpoly ℚ β).natDegree < (minpoly ℚ α).natDegree →
      ¬IsOfFinOrder β → TauCeti.mahlerMeasure β ≤ TauCeti.mahlerMeasure α →
      2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
        Real.log (TauCeti.mahlerMeasure α) ∨
        ∃ γ : F, IsAlgebraic ℚ γ ∧ 2 ≤ (minpoly ℚ γ).natDegree ∧
          (minpoly ℚ γ).natDegree < (minpoly ℚ α).natDegree ∧ ¬IsOfFinOrder γ ∧
          TauCeti.mahlerMeasure γ ≤ TauCeti.mahlerMeasure α := by
    intro β hβ hβ0 hdeg hβfin hMle
    by_cases h2 : 2 ≤ (minpoly ℚ β).natDegree
    · exact Or.inr ⟨β, hβ, h2, hdeg, hβfin, hMle⟩
    · left
      have h1 : (minpoly ℚ β).natDegree = 1 := by
        have := minpoly.natDegree_pos hβ.isIntegral; omega
      -- Degree 1 means `β ∈ ℚ`, and `¬IsOfFinOrder β` with `β ≠ 0` gives `M(β) ≥ 2`.
      have hq : ∃ q : ℚ, (q : F) = β := by
        have hmon := minpoly.monic hβ.isIntegral
        refine ⟨-((minpoly ℚ β).coeff 0), ?_⟩
        have hlin : minpoly ℚ β = X + C ((minpoly ℚ β).coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
            change (minpoly ℚ β).coeff 1 = 1
            rw [← h1, hmon.coeff_natDegree]
          · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_succ,
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (by omega : (minpoly ℚ β).natDegree < n + 2)]
            simp
        have hev := minpoly.aeval ℚ β
        rw [hlin, map_add, aeval_X, aeval_C, eq_ratCast] at hev
        rw [Rat.cast_neg]
        linear_combination -hev
      rcases hq with ⟨q, rfl⟩
      have hq0 : q ≠ 0 := by intro h; subst h; exact hβ0 (by simp)
      have hq1 : q ≠ 1 := by
        intro h; subst h; exact hβfin (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by simp⟩)
      have hqm1 : q ≠ -1 := by
        intro h; subst h; exact hβfin (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by simp⟩)
      have h2le : (2 : ℝ) ≤ TauCeti.mahlerMeasure (q : F) := by
        rw [TauCeti.mahlerMeasure_ratCast]
        by_cases hden : 2 ≤ q.den
        · exact le_max_of_le_right (by exact_mod_cast hden)
        · have hden1 : q.den = 1 := by have := q.den_pos; omega
          have hnum : 2 ≤ q.num.natAbs := by
            by_contra hlt2
            have hcases : q.num = 0 ∨ q.num = 1 ∨ q.num = -1 := by omega
            rcases hcases with h0 | h1' | hm1
            · exact hq0 (Rat.num_eq_zero.mp h0)
            · exact hq1 (Rat.ext (by simp [h1']) (by simp [hden1]))
            · exact hqm1 (Rat.ext (by simp [hm1]) (by simp [hden1]))
          exact le_max_of_le_left (by exact_mod_cast hnum)
      exact (two_div_log_three_mul_cube_lt_log_two hd).trans_le
        (Real.log_le_log zero_lt_two (h2le.trans hMle))
  -- Work with the intermediate fields `K = ℚ(α ^ p)` and `M = K(α)`.
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ {α ^ p}
  let L : IntermediateField ℚ F := IntermediateField.adjoin ℚ {α}
  let M : IntermediateField K F := IntermediateField.adjoin K {α}
  have hdimK : Module.finrank ℚ K = (minpoly ℚ (α ^ p)).natDegree :=
    IntermediateField.adjoin.finrank hαp_alg.isIntegral
  have hdimL : Module.finrank ℚ L = (minpoly ℚ α).natDegree :=
    IntermediateField.adjoin.finrank hα.isIntegral
  have hα_int_K : IsIntegral K α := hα.isIntegral.tower_top
  set g : K[X] := minpoly K α
  set k : ℕ := g.natDegree
  have hfinK : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional hαp_alg.isIntegral
  have hfinM : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hα_int_K
  have hM_eq_L : M.restrictScalars ℚ = L := by
    apply le_antisymm
    · intro x hx
      have hKL : K ≤ L := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact pow_mem (IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)) p
      have hle : M ≤ IntermediateField.extendScalars hKL := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)
      exact hle hx
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact IntermediateField.subset_adjoin K {α} (Set.mem_singleton α)
  have hmul_deg : (minpoly ℚ (α ^ p)).natDegree * k = (minpoly ℚ α).natDegree := by
    have hdimKM : Module.finrank K M = k := IntermediateField.adjoin.finrank hα_int_K
    have hdimQM : Module.finrank ℚ M = Module.finrank ℚ L := by
      have h1 : Module.finrank ℚ (M.restrictScalars ℚ) = Module.finrank ℚ L := by rw [hM_eq_L]
      exact h1
    have htower := Module.finrank_mul_finrank ℚ K M
    rw [hdimK, hdimKM, hdimQM, hdimL] at htower
    exact htower
  -- `g ∣ X ^ p - C ⟨α ^ p, _⟩` in `K[X]`, so `1 < k ≤ p`.
  let αpK : K := ⟨α ^ p, IntermediateField.subset_adjoin ℚ {α ^ p} (Set.mem_singleton _)⟩
  have hgdvd : g ∣ X ^ p - C αpK := by
    apply minpoly.dvd
    simp [αpK]
  have hk_pos : 0 < k := minpoly.natDegree_pos hα_int_K
  have hk_gt_one : 1 < k := by
    have hdp_pos : 0 < (minpoly ℚ (α ^ p)).natDegree := minpoly.natDegree_pos hαp_alg.isIntegral
    nlinarith
  have hk_le_p : k ≤ p := by
    have hdeg_p : (X ^ p - C αpK : K[X]).natDegree = p :=
      Polynomial.natDegree_X_pow_sub_C (n := p) (a := αpK)
    have hne : (X ^ p - C αpK : K[X]) ≠ 0 := by
      intro h; rw [h] at hdeg_p; exact hp.ne_zero hdeg_p.symm
    have hle := Polynomial.natDegree_le_of_dvd hgdvd hne
    rwa [hdeg_p] at hle
  -- Case 1: `k = p`, so `M(α ^ p) = M(α)`.
  by_cases hkp : k = p
  · apply finish_from (α ^ p) hαp_alg (pow_ne_zero p hα0) hlt hαp_nfin
    have hlog_eq : Real.log (TauCeti.mahlerMeasure (α ^ p)) =
        Real.log (TauCeti.mahlerMeasure α) := by
      rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁,
        TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁,
        NumberField.absLogHeight₁_pow, ← hmul_deg, hkp]
      push_cast; ring
    have hM1 : 0 < TauCeti.mahlerMeasure (α ^ p) :=
      lt_of_lt_of_le zero_lt_one (TauCeti.one_le_mahlerMeasure _)
    have hM2 : 0 < TauCeti.mahlerMeasure α :=
      lt_of_lt_of_le zero_lt_one (TauCeti.one_le_mahlerMeasure _)
    exact (Real.log_injOn_pos hM1 hM2 hlog_eq).le
  -- Case 2: `1 < k < p`, so `gcd(k, p) = 1`; extract a `p`-th root of `α ^ p` in `K`.
  have hk_lt_p : k < p := lt_of_le_of_ne hk_le_p hkp
  have hcop : Nat.Coprime k p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk_pos hk_lt_p)).symm
  -- Show `c = (-1)^k * g.coeff 0 ∈ K` satisfies `c ^ p = αpK ^ k`.
  set cK : K := (-1) ^ k * g.coeff 0
  have hcK_pow : cK ^ p = αpK ^ k := by
    let E := AlgebraicClosure K
    let i : K →+* E := algebraMap K E
    have hmon : (g.map i).Monic := (minpoly.monic hα_int_K).map i
    have hsplits : (g.map i).Splits := IsAlgClosed.splits _
    have hcard : (g.map i).roots.card = k := by
      rw [← hsplits.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective i.injective]
    have hprod_eq : i cK = (g.map i).roots.prod := by
      have h := hsplits.eq_prod_roots_of_monic hmon
      have h0 := congrArg (fun q => q.coeff 0) h
      simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub, Multiset.prod_map_neg, hcard] at h0
      have hc0_map : (g.map i).coeff 0 = i (g.coeff 0) := Polynomial.coeff_map i 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, hc0_map] at h0
      have hmul : i cK = (-1 : E) ^ k * i (g.coeff 0) := by
        simp [cK, map_mul, map_pow]
      rw [hmul, h0, ← mul_assoc, ← mul_pow]
      simp
    have hroots_pow : ∀ r ∈ (g.map i).roots, r ^ p = i αpK := by
      intro r hr
      have hg_ne : g.map i ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hα_int_K)
      have hgr : (g.map i).eval r = 0 := (Polynomial.mem_roots hg_ne).mp hr
      have hdvd_i : g.map i ∣ (X ^ p - C αpK).map i := Polynomial.map_dvd i hgdvd
      obtain ⟨q, hq⟩ := hdvd_i
      have h0 : ((X ^ p - C αpK).map i).eval r = 0 := by
        rw [hq, Polynomial.eval_mul, hgr, zero_mul]
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
      exact sub_eq_zero.mp h0
    have hprod_pow : ∀ s : Multiset E, s.prod ^ p = (s.map (· ^ p)).prod := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih => simp [mul_pow, ih]
    apply i.injective
    rw [map_pow, hprod_eq, hprod_pow]
    have hmap_const : (g.map i).roots.map (· ^ p) = Multiset.replicate k (i αpK) :=
      Multiset.eq_replicate.mpr ⟨by simp [hcard], fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
        exact hroots_pow r hr⟩
    rw [hmap_const, Multiset.prod_replicate, map_pow]
  have hαpK_ne : αpK ≠ 0 := by
    intro h
    have : α ^ p = 0 := congrArg Subtype.val h
    exact hα0 (eq_zero_of_pow_eq_zero this)
  have hcK_ne : cK ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hcK_pow
    exact hαpK_ne (eq_zero_of_pow_eq_zero hcK_pow.symm)
  -- Bézout: `u * k + v * p = 1`, define `bK = cK ^ u * αpK ^ v ∈ K`.
  let u : ℤ := Nat.gcdA k p
  let v : ℤ := Nat.gcdB k p
  have hbez : (k : ℤ) * u + (p : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab k p
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h.symm
  let bK : K := cK ^ u * αpK ^ v
  have hbK_pow : bK ^ p = αpK := by
    calc bK ^ p = (cK ^ u * αpK ^ v) ^ (p : ℤ) := by rw [zpow_natCast]
      _ = (cK ^ u) ^ (p : ℤ) * (αpK ^ v) ^ (p : ℤ) := mul_zpow _ _ _
      _ = (cK ^ (p : ℤ)) ^ u * αpK ^ (v * (p : ℤ)) := by
            rw [← zpow_mul cK, mul_comm u (p : ℤ), zpow_mul cK, ← zpow_mul αpK]
      _ = (αpK ^ (k : ℤ)) ^ u * αpK ^ (v * (p : ℤ)) := by
            rw [zpow_natCast, hcK_pow, zpow_natCast]
      _ = αpK ^ ((k : ℤ) * u + (p : ℤ) * v) := by
            rw [← zpow_mul αpK, ← zpow_add₀ hαpK_ne, mul_comm v (p : ℤ)]
      _ = αpK := by rw [hbez, zpow_one]
  set β : F := bK.val
  have hβ_pow : β ^ p = α ^ p := by
    have := congrArg Subtype.val hbK_pow
    simpa [β, αpK] using this
  have hβ_ne : β ≠ 0 := by
    intro h; rw [h, zero_pow hp.ne_zero] at hβ_pow
    exact hα0 (eq_zero_of_pow_eq_zero hβ_pow.symm)
  have hβ_mem : β ∈ K := bK.property
  have hβ_alg : IsAlgebraic ℚ β := by
    have hβ_int : IsIntegral ℚ bK := Algebra.IsIntegral.isIntegral bK
    exact (hβ_int.map K.val).isAlgebraic
  have hβ_deg_le : (minpoly ℚ β).natDegree ≤ (minpoly ℚ (α ^ p)).natDegree := by
    have hsub : IntermediateField.adjoin ℚ ({β} : Set F) ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hβ_mem
    have h1 := IntermediateField.adjoin.finrank hβ_alg.isIntegral
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set F)) ≤ Module.finrank ℚ K :=
      Submodule.finrank_mono (show (IntermediateField.adjoin ℚ ({β} : Set F)).toSubmodule ≤
        K.toSubmodule from hsub)
    omega
  have hβ_nfin : ¬IsOfFinOrder β := by
    intro h
    rw [isOfFinOrder_iff_pow_eq_one] at h
    rcases h with ⟨n, hn, hpow⟩
    have : (α ^ p) ^ n = 1 := by rw [← hβ_pow, ← pow_mul, mul_comm, pow_mul, hpow, one_pow]
    exact hαp_nfin (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, this⟩)
  have hβ_M_le : TauCeti.mahlerMeasure β ≤ TauCeti.mahlerMeasure α := by
    have hh_eq : NumberField.absLogHeight₁ β = NumberField.absLogHeight₁ α := by
      have h1 : (p : ℝ) * NumberField.absLogHeight₁ β =
          (p : ℝ) * NumberField.absLogHeight₁ α := by
        rw [← NumberField.absLogHeight₁_pow, ← NumberField.absLogHeight₁_pow, hβ_pow]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      exact mul_left_cancel₀ hp_pos.ne' h1
    have hlog_le : Real.log (TauCeti.mahlerMeasure β) ≤ Real.log (TauCeti.mahlerMeasure α) := by
      rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁,
        TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁, hh_eq]
      have hdeg_le : ((minpoly ℚ β).natDegree : ℝ) ≤ ((minpoly ℚ α).natDegree : ℝ) := by
        exact_mod_cast (hβ_deg_le.trans hlt.le)
      have hh_nn : 0 ≤ NumberField.absLogHeight₁ α := by
        have := Real.log_nonneg (TauCeti.one_le_mahlerMeasure α)
        rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁] at this
        have hd_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) := by
          exact_mod_cast (by omega : 0 < (minpoly ℚ α).natDegree)
        exact nonneg_of_mul_nonneg_right this hd_pos
      exact mul_le_mul_of_nonneg_right hdeg_le hh_nn
    have hM1 : 0 < TauCeti.mahlerMeasure β :=
      lt_of_lt_of_le zero_lt_one (TauCeti.one_le_mahlerMeasure _)
    have hM2 : 0 < TauCeti.mahlerMeasure α :=
      lt_of_lt_of_le zero_lt_one (TauCeti.one_le_mahlerMeasure _)
    exact (Real.log_le_log_iff hM1 hM2).mp hlog_le
  exact finish_from β hβ_alg hβ_ne (hβ_deg_le.trans_lt hlt) hβ_nfin hβ_M_le

end PaperLib.NumberTheory.Polynomial.Voutier
