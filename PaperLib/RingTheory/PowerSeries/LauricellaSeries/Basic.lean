module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Lauricella Hypergeometric Series of Type D

This module defines the multivariate Lauricella hypergeometric series of type `D` (`F_D`) in
`σ`-indexed formal variables over a field `K`:
$$
F_D(a; b; c; x) = \sum_{n \in \mathbb{N}_0^\sigma}
  \frac{(a)_{|n|} \prod_{k \in \sigma} (b_k)_{n_k}}
       {(c)_{|n|} \prod_{k \in \sigma} (1)_{n_k}} \, x^n,
$$
where `(r)_m = r(r+1)\cdots(r+m-1)` is the ascending Pochhammer symbol `ascPochhammer K m` evaluated
at `r : K`, and `|n| = n.degree` is the total degree of the finitely supported exponent `n`.

## Main declarations

* `PaperLib.MvPowerSeries.lauricellaCoeff`, `PaperLib.MvPowerSeries.lauricellaCoeff_def`,
  `PaperLib.MvPowerSeries.lauricellaCoeff_zero`: the `n`-th coefficient of the Lauricella series
  `F_D` over any field `K` and finite variable type `σ`, with normalization
  `lauricellaCoeff a b c 0 = 1`.
* `PaperLib.MvPowerSeries.lauricellaCoeff_denom_ne_zero`: nonvanishing of the coefficient
  denominator over a characteristic-zero field when `-c ∉ ℕ`.
* `PaperLib.MvPowerSeries.lauricellaCoeff_add_single`,
  `PaperLib.MvPowerSeries.lauricellaCoeff_add_single_of_charZero`: the single-step coordinate
  recurrence `(1 + n l) * (c + n.degree) * A_{n + e_l} = (b l + n l) * (a + n.degree) * A_n`.
* `PaperLib.MvPowerSeries.lauricellaD`, `PaperLib.MvPowerSeries.lauricellaD_def`,
  `PaperLib.MvPowerSeries.coeff_lauricellaD`, `PaperLib.MvPowerSeries.constantCoeff_lauricellaD`:
  the formal power series `lauricellaD a b c : MvPowerSeries σ K` and its coefficient API.
* `PaperLib.MvPowerSeries.lauricellaCoeff_finOne_eq_ordinaryHypergeometricCoefficient`,
  `PaperLib.MvPowerSeries.lauricellaCoeff_finTwo_single_zero_one`: specialization to `Fin 1`
  matching `ordinaryHypergeometricCoefficient` (Gauss `₂F₁`) and the `Fin 2` Appell `F₁` degree-1
  coefficient formula.

## References

* Yuya Yamamoto, *The multiplicity-one theorem for the superspeciality of hyperelliptic curves*,
  arXiv:2512.11385 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries

section Coefficients

/-- The `n`-th coefficient of the Lauricella hypergeometric series of type `D`,
`(a)_{|n|} * (∏ k, (b k)_{n k}) / ((c)_{|n|} * ∏ k, (1)_{n k})`. -/
@[expose] noncomputable def lauricellaCoeff {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (a : K) (b : σ → K) (c : K) (n : σ →₀ ℕ) : K :=
  (ascPochhammer K n.degree).eval a * (∏ k, (ascPochhammer K (n k)).eval (b k)) /
    ((ascPochhammer K n.degree).eval c * ∏ k, (ascPochhammer K (n k)).eval (1 : K))

/-- Defining formula for `PaperLib.MvPowerSeries.lauricellaCoeff`. -/
theorem lauricellaCoeff_def {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (a : K) (b : σ → K) (c : K) (n : σ →₀ ℕ) :
    lauricellaCoeff a b c n =
      (ascPochhammer K n.degree).eval a * (∏ k, (ascPochhammer K (n k)).eval (b k)) /
        ((ascPochhammer K n.degree).eval c * ∏ k, (ascPochhammer K (n k)).eval (1 : K)) :=
  rfl

/-- At the zero multi-index, `PaperLib.MvPowerSeries.lauricellaCoeff` equals `1`. -/
@[simp]
theorem lauricellaCoeff_zero {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (a : K) (b : σ → K) (c : K) :
    lauricellaCoeff a b c 0 = 1 := by
  simp [lauricellaCoeff_def]

private lemma ascPochhammer_eval_ne_zero_of_forall_neg_ne {K : Type*} [Field K]
    {c : K} (hc : ∀ k : ℕ, -c ≠ (k : K)) (d : ℕ) :
    (ascPochhammer K d).eval c ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k hkc.symm

/-- Over a field of characteristic zero, the denominator of
`PaperLib.MvPowerSeries.lauricellaCoeff` is nonzero at every multi-index `n` whenever `-c` is not
a nonnegative integer. -/
theorem lauricellaCoeff_denom_ne_zero {K : Type*} [Field K] [CharZero K]
    {σ : Type*} [Fintype σ] {c : K} (hc : ∀ k : ℕ, -c ≠ (k : K)) (n : σ →₀ ℕ) :
    (ascPochhammer K n.degree).eval c * ∏ k, (ascPochhammer K (n k)).eval (1 : K) ≠ 0 := by
  refine mul_ne_zero (ascPochhammer_eval_ne_zero_of_forall_neg_ne hc n.degree) ?_
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [ascPochhammer_eval_one]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n k))

private lemma prod_ascPochhammer_add_single {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (f : σ → K) (n : σ →₀ ℕ) (l : σ) :
    (∏ k, (ascPochhammer K ((n + Finsupp.single l 1 : σ →₀ ℕ) k)).eval (f k)) =
      (f l + (n l : K)) * ∏ k, (ascPochhammer K (n k)).eval (f k) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ (ascPochhammer K (n k)).eval (f k))
      (Finset.mem_univ l)]
  have hself : (n + Finsupp.single l 1 : σ →₀ ℕ) l = n l + 1 := by simp
  rw [hself, ascPochhammer_succ_eval, mul_comm ((ascPochhammer K (n l)).eval (f l)) _,
    mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkl : k ≠ l := (Finset.mem_erase.mp hk).1
  rw [add_apply, Finsupp.single_eq_of_ne hkl, add_zero]

/-- Single-step coordinate recurrence for `PaperLib.MvPowerSeries.lauricellaCoeff` over an
arbitrary field: `(1 + n l) * (c + n.degree) * A_{n + e_l} = (b l + n l) * (a + n.degree) * A_n`
whenever `n l + 1 ≠ 0`, `c + n.degree ≠ 0`, and `(ascPochhammer K n.degree).eval c ≠ 0` in `K`. -/
theorem lauricellaCoeff_add_single {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (a : K) (b : σ → K) (c : K) (n : σ →₀ ℕ) (l : σ)
    (hl : (n l + 1 : K) ≠ 0) (hc : c + n.degree ≠ 0)
    (hc_eval : (ascPochhammer K n.degree).eval c ≠ 0) :
    (1 + (n l : K)) * (c + (n.degree : K)) *
        lauricellaCoeff a b c (n + Finsupp.single l 1) =
      (b l + (n l : K)) * (a + (n.degree : K)) * lauricellaCoeff a b c n := by
  have hl' : (1 : K) + (n l : K) ≠ 0 := by rwa [add_comm]
  rw [lauricellaCoeff_def, lauricellaCoeff_def, map_add, Finsupp.degree_single,
    ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    prod_ascPochhammer_add_single, prod_ascPochhammer_add_single]
  by_cases hprod : (∏ k, (ascPochhammer K (n k)).eval (1 : K)) = 0
  · rw [hprod]
    simp
  · field_simp [hl', hc, hc_eval, hprod]

/-- Over a field of characteristic zero with `-c ∉ ℕ`, the single-step coordinate recurrence for
`PaperLib.MvPowerSeries.lauricellaCoeff` holds unconditionally for every multi-index `n` and
coordinate `l`. -/
theorem lauricellaCoeff_add_single_of_charZero {K : Type*} [Field K] [CharZero K]
    {σ : Type*} [Fintype σ] (a : K) (b : σ → K) {c : K} (hc : ∀ k : ℕ, -c ≠ (k : K))
    (n : σ →₀ ℕ) (l : σ) :
    (1 + (n l : K)) * (c + (n.degree : K)) *
        lauricellaCoeff a b c (n + Finsupp.single l 1) =
      (b l + (n l : K)) * (a + (n.degree : K)) * lauricellaCoeff a b c n := by
  have hl : (n l + 1 : K) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n l))
  have hc_step : c + (n.degree : K) ≠ 0 :=
    fun h ↦ hc n.degree (eq_neg_of_add_eq_zero_right h).symm
  exact lauricellaCoeff_add_single a b c n l hl hc_step
    (ascPochhammer_eval_ne_zero_of_forall_neg_ne hc n.degree)

end Coefficients

section PowerSeries

/-- The Lauricella hypergeometric formal power series of type `D` in `σ`-indexed variables,
`F_D(a; b; c; x) ∈ MvPowerSeries σ K`. -/
@[expose] noncomputable def lauricellaD {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (a : K) (b : σ → K) (c : K) : _root_.MvPowerSeries σ K :=
  fun n ↦ lauricellaCoeff a b c n

/-- Defining equation for `PaperLib.MvPowerSeries.lauricellaD`. -/
theorem lauricellaD_def {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (a : K) (b : σ → K) (c : K) :
    lauricellaD a b c = fun n ↦ lauricellaCoeff a b c n :=
  rfl

/-- Coefficient extraction for `PaperLib.MvPowerSeries.lauricellaD`. -/
@[simp, grind =]
theorem coeff_lauricellaD {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (a : K) (b : σ → K) (c : K) (n : σ →₀ ℕ) :
    coeff n (lauricellaD a b c) = lauricellaCoeff a b c n :=
  rfl

/-- The constant coefficient of `PaperLib.MvPowerSeries.lauricellaD` is `1`. -/
@[simp]
theorem constantCoeff_lauricellaD {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (a : K) (b : σ → K) (c : K) :
    constantCoeff (lauricellaD a b c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lauricellaD, lauricellaCoeff_zero]

end PowerSeries

section Witnesses

/-- Specialization to one variable (`σ = Fin 1`): `lauricellaCoeff` coincides with Mathlib's
Gauss hypergeometric coefficient `ordinaryHypergeometricCoefficient`. -/
theorem lauricellaCoeff_finOne_eq_ordinaryHypergeometricCoefficient {K : Type*} [Field K]
    (a b₀ c : K) (m : ℕ) :
    lauricellaCoeff a ![b₀] c (Finsupp.single (0 : Fin 1) m) =
      ordinaryHypergeometricCoefficient a b₀ c m := by
  rw [lauricellaCoeff_def, ordinaryHypergeometricCoefficient, Finsupp.degree_single,
    Fin.prod_univ_one, Fin.prod_univ_one, Finsupp.single_eq_same, Matrix.cons_val_zero,
    ascPochhammer_eval_one, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Concrete `ℚ` specialization witness: for `a = 1 / 2`, `b₀ = 1 / 2`, `c = 1`, the degree-`2`
one-variable Lauricella coefficient equals `ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 2`
and evaluates to `9 / 64`. -/
private theorem lauricellaCoeff_finOne_rat_witness :
    lauricellaCoeff (1 / 2 : ℚ) ![1 / 2] 1 (Finsupp.single (0 : Fin 1) 2) =
        ordinaryHypergeometricCoefficient (1 / 2 : ℚ) (1 / 2) 1 2 ∧
      lauricellaCoeff (1 / 2 : ℚ) ![1 / 2] 1 (Finsupp.single (0 : Fin 1) 2) = 9 / 64 := by
  refine ⟨lauricellaCoeff_finOne_eq_ordinaryHypergeometricCoefficient (1 / 2 : ℚ) (1 / 2) 1 2, ?_⟩
  rw [lauricellaCoeff_def, Finsupp.degree_single, Fin.prod_univ_one, Fin.prod_univ_one,
    Finsupp.single_eq_same, Matrix.cons_val_zero, ascPochhammer_eval_one]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
  norm_num

/-- Degree-`1` coefficient formula for Appell's hypergeometric series `F₁` (`σ = Fin 2`) in the
first variable. -/
theorem lauricellaCoeff_finTwo_single_zero_one {K : Type*} [Field K] (a b₀ b₁ c : K) :
    lauricellaCoeff a ![b₀, b₁] c (Finsupp.single (0 : Fin 2) 1) = a * b₀ / c := by
  rw [lauricellaCoeff_def, Finsupp.degree_single, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [ascPochhammer_one, ascPochhammer_zero]

/-- Concrete `ℚ` witness for Appell's `F₁` (`σ = Fin 2`): at `(a, b₀, b₁, c) = (1/2, 1/3, 2/5, 1)`
the degree-`1` coefficient in variable `0` equals `1 / 6` and in variable `1` equals `1 / 5`. -/
private theorem lauricellaCoeff_finTwo_rat_witness :
    lauricellaCoeff (1 / 2 : ℚ) ![1 / 3, 2 / 5] 1 (Finsupp.single (0 : Fin 2) 1) = 1 / 6 ∧
      lauricellaCoeff (1 / 2 : ℚ) ![1 / 3, 2 / 5] 1 (Finsupp.single (1 : Fin 2) 1) = 1 / 5 := by
  constructor
  · rw [lauricellaCoeff_finTwo_single_zero_one]
    norm_num
  · rw [lauricellaCoeff_def, Finsupp.degree_single, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [ascPochhammer_one, ascPochhammer_zero]
    norm_num

end Witnesses

end PaperLib.MvPowerSeries
