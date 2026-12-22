module

public import PaperLib.NumericalAnalysis.Quadrature.NewtonCotesRules
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Closed Newton–Cotes Polynomials, Exact Weights, and Composite Quadrature

Node-exclusion polynomials `Quadrature.newtonCotesPoly`, Vandermonde coefficient uniqueness,
explicit integral-formula weights `Quadrature.newtonCotesWeight`, bridges to
`Quadrature.closedNewtonCotesRule`, closed-form weights for orders `1 ≤ Q ≤ 6`, and the
vector-valued composite closed Newton–Cotes operator `Quadrature.compositeNewtonCotes`.

## Main declarations

* `Quadrature.newtonCotesPoly`, `Quadrature.newtonCotesPoly_def`,
  `Quadrature.newtonCotesPoly_eval`, `Quadrature.monic_newtonCotesPoly`,
  `Quadrature.natDegree_newtonCotesPoly`, `Quadrature.newtonCotesPoly_eval_of_ne`,
  `Quadrature.newtonCotesPoly_eval_self`, `Quadrature.newtonCotesPoly_eval_eq_sum`,
  `Quadrature.vandermonde_mulVec_coeff_eq_eval`, `Quadrature.vandermonde_eq_of_eval_poly`,
  `Quadrature.eq_coeff_newtonCotesPoly_of_forall_eval`,
  `Quadrature.newtonCotesPoly_coeff_unique`: node-exclusion Lagrange numerator polynomials and
  Vandermonde uniqueness of monomial expansion coefficients.
* `Quadrature.newtonCotesWeight`, `Quadrature.newtonCotesWeight_def`,
  `Quadrature.newtonCotesWeight_of_le`, `Quadrature.newtonCotesWeight_of_gt`,
  `Quadrature.newtonCotesWeight_eq_prod_integral`, `Quadrature.newtonCotesWeight_eq_sum_coeff`:
  unnormalized closed Newton–Cotes weights on `[0, Q]`.
* `Quadrature.mul_closedNewtonCotesRule_weights_eq`,
  `Quadrature.closedNewtonCotesRule_weights_eq`, `Quadrature.sum_newtonCotesWeight`,
  `Quadrature.newtonCotesWeight_symm`, `Quadrature.newtonCotesWeight_eval_pow`,
  `Quadrature.newtonCotesWeight_eval_poly`: bridges to `Quadrature.closedNewtonCotesRule`, weight
  sum and reflection symmetry, and polynomial exactness up to degree `Q`.
* `Quadrature.newtonCotesWeight_one_zero` .. `Quadrature.newtonCotesWeight_six_six`: exact
  rational weights for closed Newton–Cotes rules of orders `1` through `6`.
* `Quadrature.compositeNewtonCotes`, `Quadrature.compositeNewtonCotes_def`,
  `Quadrature.compositeNewtonCotes_apply`, `Quadrature.compositeNewtonCotes_zero_panels`,
  `Quadrature.compositeNewtonCotes_zero_order`, `Quadrature.compositeNewtonCotes_self`,
  `Quadrature.compositeNewtonCotes_add`, `Quadrature.compositeNewtonCotes_smul`,
  `Quadrature.compositeNewtonCotes_sub`, `Quadrature.compositeNewtonCotes_neg`,
  `Quadrature.compositeNewtonCotes_eq_sum_closedNewtonCotesRule`,
  `Quadrature.compositeNewtonCotes_one_eq_compositeTrapezoidal`,
  `Quadrature.compositeNewtonCotes_two_eq_compositeSimpson`,
  `Quadrature.compositeNewtonCotes_three_eq_compositeSimpsonThreeEighths`,
  `Quadrature.compositeNewtonCotes_poly_exact`,
  `Quadrature.compositeNewtonCotes_one_sq_unit_ne`: composite closed Newton–Cotes operator,
  algebraic API, bridges to composite trapezoidal and Simpson rules, and degree-`Q` polynomial
  exactness with sharpness witness.

## References

* A. H. Nzokem, *Enhanced Fractional Fourier Transform (FRFT) scheme based on closed
  Newton-Cotes rules*, arXiv:2311.16379 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Quadrature

/-! ### 1. Node-Exclusion Polynomials and Vandermonde Uniqueness -/

/-- The degree-`Q` monic node-exclusion polynomial `∏_{i ≠ j, 0 ≤ i ≤ Q} (X - i)` over `ℝ`. -/
noncomputable def newtonCotesPoly (Q j : ℕ) : ℝ[X] :=
  ∏ i ∈ (Finset.range (Q + 1)).erase j, (Polynomial.X - Polynomial.C (i : ℝ))

/-- Definitional unfolding of `Quadrature.newtonCotesPoly`. -/
theorem newtonCotesPoly_def (Q j : ℕ) :
    newtonCotesPoly Q j =
      ∏ i ∈ (Finset.range (Q + 1)).erase j, (Polynomial.X - Polynomial.C (i : ℝ)) := by
  rfl

/-- Pointwise evaluation formula for `newtonCotesPoly Q j`. -/
@[simp, grind =]
theorem newtonCotesPoly_eval (Q j : ℕ) (y : ℝ) :
    (newtonCotesPoly Q j).eval y = ∏ i ∈ (Finset.range (Q + 1)).erase j, (y - (i : ℝ)) := by
  simp [newtonCotesPoly, Polynomial.eval_prod]

/-- Every node-exclusion polynomial `newtonCotesPoly Q j` is monic. -/
theorem monic_newtonCotesPoly (Q j : ℕ) : (newtonCotesPoly Q j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (i : ℝ)

/-- For `j ≤ Q`, `newtonCotesPoly Q j` has natural degree `Q`. -/
theorem natDegree_newtonCotesPoly {Q j : ℕ} (hj : j ≤ Q) :
    (newtonCotesPoly Q j).natDegree = Q := by
  have hdeg := Polynomial.natDegree_prod_of_monic ((Finset.range (Q + 1)).erase j)
    (fun i : ℕ ↦ Polynomial.X - Polynomial.C (i : ℝ))
    (fun i _ ↦ Polynomial.monic_X_sub_C (i : ℝ))
  have hsum : ∑ i ∈ (Finset.range (Q + 1)).erase j,
      (Polynomial.X - Polynomial.C (i : ℝ)).natDegree =
      ∑ _i ∈ (Finset.range (Q + 1)).erase j, 1 :=
    Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C (i : ℝ)
  rw [newtonCotesPoly_def, hdeg, hsum, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), Finset.card_range,
    Nat.succ_sub_one]

/-- `newtonCotesPoly Q j` vanishes at every integer node `i ≤ Q` with `i ≠ j`. -/
theorem newtonCotesPoly_eval_of_ne {Q j i : ℕ} (hi : i ≤ Q) (hij : i ≠ j) :
    (newtonCotesPoly Q j).eval (i : ℝ) = 0 := by
  rw [newtonCotesPoly_eval]
  exact Finset.prod_eq_zero
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩) (sub_self _)

private lemma prod_range_sub_eq_factorial (j : ℕ) :
    ∏ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) = (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    have hstep : ∀ i : ℕ, (((m + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) = (m : ℝ) - (i : ℝ) :=
      fun i ↦ by push_cast; ring
    simp_rw [hstep]
    rw [ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma prod_Ico_sub_eq_neg_one_pow_mul_factorial {Q j : ℕ} (hj : j ≤ Q) :
    ∏ i ∈ Finset.Ico (j + 1) (Q + 1), ((j : ℝ) - (i : ℝ)) =
      (-1 : ℝ) ^ (Q - j) * ((Q - j).factorial : ℝ) := by
  rw [Finset.prod_Ico_eq_prod_range]
  have hsub : Q + 1 - (j + 1) = Q - j := by omega
  rw [hsub]
  have hterm : ∀ k : ℕ, ((j : ℝ) - ((j + 1 + k : ℕ) : ℝ)) = -((k + 1 : ℕ) : ℝ) := fun k ↦ by
    push_cast; ring
  simp_rw [hterm, Finset.prod_neg, Finset.card_range]
  congr 1
  exact_mod_cast Finset.prod_range_add_one_eq_factorial (Q - j)

private lemma range_erase_eq_union_Ico {Q j : ℕ} (hj : j ≤ Q) :
    (Finset.range (Q + 1)).erase j = Finset.range j ∪ Finset.Ico (j + 1) (Q + 1) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  omega

/-- Evaluation of `newtonCotesPoly Q j` at its own node `j` (for `j ≤ Q`):
`(-1) ^ (Q - j) * j! * (Q - j)!`. -/
theorem newtonCotesPoly_eval_self {Q j : ℕ} (hj : j ≤ Q) :
    (newtonCotesPoly Q j).eval (j : ℝ) =
      (-1 : ℝ) ^ (Q - j) * (j.factorial : ℝ) * ((Q - j).factorial : ℝ) := by
  rw [newtonCotesPoly_eval, range_erase_eq_union_Ico hj, Finset.prod_union
    (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega),
    prod_range_sub_eq_factorial, prod_Ico_sub_eq_neg_one_pow_mul_factorial hj]
  ring

/-- Expansion of `(newtonCotesPoly Q j).eval y` in the monomial basis `1, y, ..., y ^ Q` for
`j ≤ Q`. -/
theorem newtonCotesPoly_eval_eq_sum {Q j : ℕ} (hj : j ≤ Q) (y : ℝ) :
    (newtonCotesPoly Q j).eval y =
      ∑ i ∈ Finset.range (Q + 1), (newtonCotesPoly Q j).coeff i * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_newtonCotesPoly hj).le)]

/-- Matrix–vector action of `Matrix.vandermonde x` on the coefficient vector of a polynomial of
degree at most `Q` recovers its evaluations at `x`. -/
theorem vandermonde_mulVec_coeff_eq_eval {Q : ℕ} (x : Fin (Q + 1) → ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ Q) (k : Fin (Q + 1)) :
    Matrix.mulVec (Matrix.vandermonde x) (fun i : Fin (Q + 1) ↦ p.coeff i) k = p.eval (x k) := by
  have hsum : (∑ i : Fin (Q + 1), Matrix.vandermonde x k i * p.coeff i) =
      ∑ i : Fin (Q + 1), x k ^ (i : ℕ) * p.coeff i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vandermonde_apply]
  rw [Matrix.mulVec, dotProduct, hsum, Fin.sum_univ_eq_sum_range (fun i ↦ x k ^ i * p.coeff i)
    (Q + 1), Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Vandermonde polynomial uniqueness**: two real polynomials of degree at most `Q` agreeing at
`Q + 1` pairwise distinct points are equal. -/
theorem vandermonde_eq_of_eval_poly {Q : ℕ} {x : Fin (Q + 1) → ℝ} (hx : Function.Injective x)
    {p q : ℝ[X]} (hp : p.natDegree ≤ Q) (hq : q.natDegree ≤ Q)
    (heq : ∀ k : Fin (Q + 1), p.eval (x k) = q.eval (x k)) : p = q := by
  have hzero : ∀ k : Fin (Q + 1),
      ∑ i : Fin (Q + 1), (p.coeff i - q.coeff i) * x k ^ (i : ℕ) = 0 := fun k ↦ by
    have hmul : ∀ r : ℝ[X], r.natDegree ≤ Q →
        ∑ i : Fin (Q + 1), r.coeff i * x k ^ (i : ℕ) = r.eval (x k) := fun r hr ↦ by
      have hv := vandermonde_mulVec_coeff_eq_eval x hr k
      simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using hv
    simp_rw [sub_mul, Finset.sum_sub_distrib, hmul p hp, hmul q hq, heq k, sub_self]
  have hdiff := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hx hzero
  ext i
  by_cases hi : i < Q + 1
  · have hfun := congrFun hdiff ⟨i, hi⟩
    exact sub_eq_zero.mp hfun
  · have hpi : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hqi : q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hpi, hqi]

/-- Coefficient uniqueness against `newtonCotesPoly Q j`: any polynomial `p` of degree at most `Q`
agreeing with `newtonCotesPoly Q j` at `Q + 1` pairwise distinct points has the same coefficients
for all `i ≤ Q`. -/
theorem eq_coeff_newtonCotesPoly_of_forall_eval {Q j : ℕ} (hj : j ≤ Q) {x : Fin (Q + 1) → ℝ}
    (hx : Function.Injective x) {p : ℝ[X]} (hp : p.natDegree ≤ Q)
    (heq : ∀ k : Fin (Q + 1), p.eval (x k) = (newtonCotesPoly Q j).eval (x k)) :
    ∀ i ≤ Q, p.coeff i = (newtonCotesPoly Q j).coeff i := by
  have hpoly : p = newtonCotesPoly Q j :=
    vandermonde_eq_of_eval_poly hx hp (natDegree_newtonCotesPoly hj).le heq
  intro i _
  rw [hpoly]

/-- Uniqueness of the monomial coefficients `(C_i^j)_{0 ≤ i ≤ Q}` matching
`∏_{i ≠ j} (y - i) = ∑_{i=0}^Q C_i^j y^i` at `Q + 1` pairwise distinct evaluation points. -/
theorem newtonCotesPoly_coeff_unique {Q j : ℕ} (hj : j ≤ Q) {c : ℕ → ℝ}
    {x : Fin (Q + 1) → ℝ} (hx : Function.Injective x)
    (hc : ∀ k : Fin (Q + 1),
      ∏ i ∈ (Finset.range (Q + 1)).erase j, (x k - (i : ℝ)) =
        ∑ i ∈ Finset.range (Q + 1), c i * (x k) ^ i) :
    ∀ i ≤ Q, c i = (newtonCotesPoly Q j).coeff i := by
  let p : ℝ[X] := ∑ i ∈ Finset.range (Q + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hp_deg : p.natDegree ≤ Q := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
    have hiQ : i ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Polynomial.natDegree_C_mul_X_pow_le (c i) i).trans hiQ
  have hp_coeff : ∀ i ≤ Q, p.coeff i = c i := fun i hi ↦ by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ ite_eq_right_of_eq_false _ _ (eq_false hki.symm))
      (fun hi_nm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi_nm),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have heq : ∀ k : Fin (Q + 1), p.eval (x k) = (newtonCotesPoly Q j).eval (x k) := fun k ↦ by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, newtonCotesPoly_eval, hc k]
  intro i hi
  rw [← hp_coeff i hi]
  exact eq_coeff_newtonCotesPoly_of_forall_eval hj hx hp_deg heq i hi

/-! ### 2. Unnormalized Closed Newton–Cotes Weights and Bridges -/

/-- Unnormalized closed Newton–Cotes weight `w_j^Q = ∫_0^Q ℓ_j(y)\,dy` for `j ≤ Q` (and `0` for
`Q < j`), given explicitly via `newtonCotesPoly Q j`. -/
noncomputable def newtonCotesWeight (Q j : ℕ) : ℝ :=
  if j ≤ Q then
    ((-1 : ℝ) ^ (Q - j) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) *
      ∫ y in (0 : ℝ)..Q, (newtonCotesPoly Q j).eval y
  else 0

/-- Definitional unfolding of `Quadrature.newtonCotesWeight`. -/
theorem newtonCotesWeight_def (Q j : ℕ) :
    newtonCotesWeight Q j =
      if j ≤ Q then
        ((-1 : ℝ) ^ (Q - j) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) *
          ∫ y in (0 : ℝ)..Q, (newtonCotesPoly Q j).eval y
      else 0 := by
  rfl

/-- Evaluation of `newtonCotesWeight Q j` for `j ≤ Q`. -/
theorem newtonCotesWeight_of_le {Q j : ℕ} (hj : j ≤ Q) :
    newtonCotesWeight Q j =
      ((-1 : ℝ) ^ (Q - j) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) *
        ∫ y in (0 : ℝ)..Q, (newtonCotesPoly Q j).eval y := by
  rw [newtonCotesWeight_def, ite_eq_left_of_eq_true _ _ (eq_true hj)]

/-- Out-of-range totalization guard: `newtonCotesWeight Q j = 0` when `Q < j`. -/
theorem newtonCotesWeight_of_gt {Q j : ℕ} (hj : Q < j) :
    newtonCotesWeight Q j = 0 := by
  rw [newtonCotesWeight_def, ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hj))]

/-- Explicit product-integral formula for `newtonCotesWeight Q j` (`j ≤ Q`). -/
theorem newtonCotesWeight_eq_prod_integral {Q j : ℕ} (hj : j ≤ Q) :
    newtonCotesWeight Q j =
      ((-1 : ℝ) ^ (Q - j) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) *
        ∫ y in (0 : ℝ)..Q, ∏ i ∈ (Finset.range (Q + 1)).erase j, (y - (i : ℝ)) := by
  rw [newtonCotesWeight_of_le hj]
  simp_rw [newtonCotesPoly_eval]

/-- Monomial-coefficient sum representation of `newtonCotesWeight Q j` (`j ≤ Q`). -/
theorem newtonCotesWeight_eq_sum_coeff {Q j : ℕ} (hj : j ≤ Q) :
    newtonCotesWeight Q j =
      ((-1 : ℝ) ^ (Q - j) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) *
        ∑ i ∈ Finset.range (Q + 1),
          (newtonCotesPoly Q j).coeff i * ((Q : ℝ) ^ (i + 1) / (i + 1 : ℝ)) := by
  rw [newtonCotesWeight_of_le hj]
  congr 1
  have heq : ∀ y : ℝ, (newtonCotesPoly Q j).eval y =
      ∑ i ∈ Finset.range (Q + 1), (newtonCotesPoly Q j).coeff i * y ^ i :=
    newtonCotesPoly_eval_eq_sum hj
  simp_rw [heq]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (by fun_prop : Continuous fun y : ℝ ↦ (newtonCotesPoly Q j).coeff i * y ^ i).intervalIntegrable
      0 Q]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero i), sub_zero]

private lemma basis_equidistant_eval_div {Q : ℕ} (hQ : 1 ≤ Q) (j : Fin (Q + 1)) (y : ℝ) :
    (Lagrange.basis Finset.univ (equidistantUnitNodes Q) j).eval ((Q : ℝ)⁻¹ * y) =
      ((-1 : ℝ) ^ (Q - j) / (((j : ℕ).factorial : ℝ) * ((Q - j).factorial : ℝ))) *
        (newtonCotesPoly Q j).eval y := by
  have hQ0 : Q ≠ 0 := Nat.one_le_iff_ne_zero.mp hQ
  have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
  have hinv : (Q : ℝ)⁻¹ ≠ 0 := inv_ne_zero hQr
  have hnodes : equidistantUnitNodes Q = fun k : Fin (Q + 1) ↦ 0 + (Q : ℝ)⁻¹ * (k : ℝ) := by
    ext k
    simp [equidistantUnitNodes_apply, hQ0, div_eq_inv_mul]
  have haff := Lagrange.eval_basis_affine (s := Finset.univ)
    (ξ := fun k : Fin (Q + 1) ↦ (k : ℝ)) (t₀ := (0 : ℝ)) hinv j y
  rw [← hnodes, zero_add] at haff
  rw [haff, Lagrange.basis]
  simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Lagrange.basisDivisor]
  have hfin : ∀ f : ℕ → ℝ,
      ∏ i ∈ Finset.univ.erase j, f (i : ℕ) =
        ∏ i ∈ (Finset.range (Q + 1)).erase (j : ℕ), f i := fun f ↦ by
    refine Finset.prod_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_erase.mpr ⟨Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1,
        Finset.mem_range.mpr i.isLt⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne, hir⟩
      exact ⟨⟨i, Finset.mem_range.mp hir⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩
    · intro _ _
      rfl
  rw [Finset.prod_mul_distrib, hfin (fun i ↦ ((j : ℝ) - (i : ℝ))⁻¹),
    hfin (fun i ↦ y - (i : ℝ)), Finset.prod_inv_distrib, ← newtonCotesPoly_eval,
    ← newtonCotesPoly_eval, newtonCotesPoly_eval_self (Nat.lt_succ_iff.mp j.isLt),
    div_eq_inv_mul, mul_inv, mul_inv, inv_neg_one_pow]
  ring
where
  inv_neg_one_pow : ∀ n : ℕ, ((-1 : ℝ) ^ n)⁻¹ = (-1 : ℝ) ^ n := fun n ↦ by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num

/-- Scaled closed Newton–Cotes weights equal `newtonCotesWeight Q j` for every `Q : ℕ` and
`j : Fin (Q + 1)`. -/
theorem mul_closedNewtonCotesRule_weights_eq (Q : ℕ) (j : Fin (Q + 1)) :
    (Q : ℝ) * (closedNewtonCotesRule Q).weights j = newtonCotesWeight Q j := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    rw [Fin.eq_zero j, Fin.val_zero, newtonCotesWeight_of_le (le_refl 0)]
    simp
  · have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
    have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
    have hj_le : (j : ℕ) ≤ Q := Nat.lt_succ_iff.mp j.isLt
    rw [closedNewtonCotesRule_weights, newtonCotesWeight_of_le hj_le]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t ↦ (Lagrange.basis Finset.univ (equidistantUnitNodes Q) j).eval t)
      (a := (0 : ℝ)) (b := (Q : ℝ)) (inv_ne_zero hQr)
    simp only [mul_zero, inv_mul_cancel₀ hQr, smul_eq_mul, inv_inv] at hcomp
    rw [← hcomp]
    have hint : ∫ y in (0 : ℝ)..Q,
        (Lagrange.basis Finset.univ (equidistantUnitNodes Q) j).eval ((Q : ℝ)⁻¹ * y) =
        ((-1 : ℝ) ^ (Q - j) / ((j : ℕ).factorial * ((Q - j).factorial : ℝ))) *
          ∫ y in (0 : ℝ)..Q, (newtonCotesPoly Q j).eval y := by
      simp_rw [basis_equidistant_eval_div hQ j]
      exact intervalIntegral.integral_const_mul _ _
    exact hint

/-- Closed Newton–Cotes unit weights equal `newtonCotesWeight Q j / Q` for `1 ≤ Q`. -/
theorem closedNewtonCotesRule_weights_eq {Q : ℕ} (hQ : 1 ≤ Q) (j : Fin (Q + 1)) :
    (closedNewtonCotesRule Q).weights j = newtonCotesWeight Q j / Q := by
  have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hQ)
  exact eq_div_of_mul_eq hQr (by rw [mul_comm]; exact mul_closedNewtonCotesRule_weights_eq Q j)

/-- The unnormalized closed Newton–Cotes weights sum to `Q` for every `Q : ℕ`. -/
theorem sum_newtonCotesWeight (Q : ℕ) :
    ∑ j ∈ Finset.range (Q + 1), newtonCotesWeight Q j = Q := by
  rw [← Fin.sum_univ_eq_sum_range (newtonCotesWeight Q) (Q + 1)]
  simp_rw [← mul_closedNewtonCotesRule_weights_eq Q]
  rw [← Finset.mul_sum, (isExactOfDegree_closedNewtonCotesRule Q).sum_weights, mul_one]

/-- Weight reflection symmetry: `newtonCotesWeight Q (Q - j) = newtonCotesWeight Q j` for
`j ≤ Q`. -/
theorem newtonCotesWeight_symm {Q j : ℕ} (hj : j ≤ Q) :
    newtonCotesWeight Q (Q - j) = newtonCotesWeight Q j := by
  have hQj : Q - j ≤ Q := Nat.sub_le Q j
  have hQQj : Q - (Q - j) = j := Nat.sub_sub_self hj
  rw [newtonCotesWeight_eq_prod_integral hQj, newtonCotesWeight_eq_prod_integral hj, hQQj]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun y ↦ ∏ i ∈ (Finset.range (Q + 1)).erase (Q - j), (y - (i : ℝ)))
    (a := (0 : ℝ)) (b := (Q : ℝ)) (Q : ℝ)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  have hprod : ∀ y : ℝ,
      ∏ i ∈ (Finset.range (Q + 1)).erase (Q - j), ((Q : ℝ) - y - (i : ℝ)) =
        (-1 : ℝ) ^ Q * ∏ k ∈ (Finset.range (Q + 1)).erase j, (y - (k : ℝ)) := fun y ↦ by
    have hbij : ∏ i ∈ (Finset.range (Q + 1)).erase (Q - j), ((Q : ℝ) - y - (i : ℝ)) =
        ∏ k ∈ (Finset.range (Q + 1)).erase j, (-(y - (k : ℝ))) := by
      refine Finset.prod_bij (fun i _ ↦ Q - i) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hne, hir⟩
        have hiQ : i ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have hi₁Q : i₁ ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi₁).2)
        have hi₂Q : i₂ ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi₂).2)
        omega
      · intro k hk
        rcases Finset.mem_erase.mp hk with ⟨hne, hkr⟩
        have hkQ : k ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
        exact ⟨Q - k, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro i hi
        have hiQ : i ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
        rw [Nat.cast_sub hiQ]
        ring
    rw [hbij, Finset.prod_neg,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), Finset.card_range]
    simp
  simp_rw [hprod, intervalIntegral.integral_const_mul]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ Q = (-1 : ℝ) ^ (Q - j) := by
    rw [← pow_add]
    have heq : j + Q = (Q - j) + 2 * j := by omega
    rw [heq, pow_add, pow_mul]
    norm_num
  calc
    ((-1 : ℝ) ^ j / (((Q - j).factorial : ℝ) * (j.factorial : ℝ))) *
        ((-1 : ℝ) ^ Q * ∫ y in (0 : ℝ)..Q, ∏ k ∈ (Finset.range (Q + 1)).erase j, (y - (k : ℝ)))
        = (((-1 : ℝ) ^ j * (-1 : ℝ) ^ Q) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) *
            ∫ y in (0 : ℝ)..Q, ∏ k ∈ (Finset.range (Q + 1)).erase j, (y - (k : ℝ)) := by ring
    _ = ((-1 : ℝ) ^ (Q - j) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) *
          ∫ y in (0 : ℝ)..Q, ∏ k ∈ (Finset.range (Q + 1)).erase j, (y - (k : ℝ)) := by
        rw [hsign]

/-- Exact monomial integration on `[0, Q]` for `1 ≤ Q` and `k ≤ Q`. -/
theorem newtonCotesWeight_eval_pow {Q k : ℕ} (hQ : 1 ≤ Q) (hk : k ≤ Q) :
    ∑ j ∈ Finset.range (Q + 1), newtonCotesWeight Q j * (j : ℝ) ^ k =
      (Q : ℝ) ^ (k + 1) / (k + 1) := by
  have hQ0 : Q ≠ 0 := Nat.one_le_iff_ne_zero.mp hQ
  have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
  have hev := (isExactOfDegree_closedNewtonCotesRule Q).eval_pow hk
  rw [UnitRule.eval_apply] at hev
  have hmul := congrArg ((Q : ℝ) ^ (k + 1) * ·) hev
  rw [Finset.mul_sum] at hmul
  have hterm : ∀ j : Fin (Q + 1),
      (Q : ℝ) ^ (k + 1) * ((closedNewtonCotesRule Q).weights j •
        (closedNewtonCotesRule Q).nodes j ^ k) =
        newtonCotesWeight Q j * ((j : ℕ) : ℝ) ^ k := fun j ↦ by
    rw [closedNewtonCotesRule_nodes, equidistantUnitNodes_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hQ0), smul_eq_mul, div_pow, pow_succ', mul_assoc,
      mul_left_comm ((Q : ℝ) ^ k), ← mul_assoc, mul_closedNewtonCotesRule_weights_eq,
      mul_div_cancel₀ _ (pow_ne_zero k hQr)]
  simp_rw [hterm] at hmul
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ newtonCotesWeight Q j * (j : ℝ) ^ k) (Q + 1)] at hmul
  simpa [div_eq_mul_inv] using hmul

/-- Exact polynomial integration on `[0, Q]` for `1 ≤ Q` and `p.natDegree ≤ Q`. -/
theorem newtonCotesWeight_eval_poly {Q : ℕ} (hQ : 1 ≤ Q) {p : ℝ[X]} (hp : p.natDegree ≤ Q) :
    ∑ j ∈ Finset.range (Q + 1), newtonCotesWeight Q j * p.eval (j : ℝ) =
      ∫ y in (0 : ℝ)..Q, p.eval y := by
  have hQ0 : Q ≠ 0 := Nat.one_le_iff_ne_zero.mp hQ
  have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
  have hev := (isExactOfDegree_closedNewtonCotesRule Q).evalInterval_poly 0 Q hp
  rw [UnitRule.evalInterval_apply, zero_add, smul_eq_mul, Finset.mul_sum] at hev
  have hterm : ∀ j : Fin (Q + 1),
      (Q : ℝ) * ((closedNewtonCotesRule Q).weights j •
        p.eval (0 + (Q : ℝ) * (closedNewtonCotesRule Q).nodes j)) =
        newtonCotesWeight Q j * p.eval ((j : ℕ) : ℝ) := fun j ↦ by
    rw [closedNewtonCotesRule_nodes, equidistantUnitNodes_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hQ0), zero_add, mul_div_cancel₀ _ hQr, smul_eq_mul,
      ← mul_assoc, mul_closedNewtonCotesRule_weights_eq]
  simp_rw [hterm] at hev
  rwa [← Fin.sum_univ_eq_sum_range (fun j ↦ newtonCotesWeight Q j * p.eval (j : ℝ)) (Q + 1)]

/-! ### 3. Exact Closed-Form Weights for `Q = 1, ..., 6` -/

private lemma integral_poly6 (Q : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ∫ y in (0 : ℝ)..Q,
      (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 + c₅ * y ^ 5 + c₆ * y ^ 6) =
      c₀ * Q + c₁ * (Q : ℝ) ^ 2 / 2 + c₂ * (Q : ℝ) ^ 3 / 3 + c₃ * (Q : ℝ) ^ 4 / 4 +
        c₄ * (Q : ℝ) ^ 5 / 5 + c₅ * (Q : ℝ) ^ 6 / 6 + c₆ * (Q : ℝ) ^ 7 / 7 := by
  have hi : ∀ q : ℝ → ℝ, Continuous q → IntervalIntegrable q MeasureTheory.volume 0 Q :=
    fun _ hq ↦ hq.intervalIntegrable 0 Q
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, integral_pow 2,
    intervalIntegral.integral_const_mul, integral_pow 3,
    intervalIntegral.integral_const_mul, integral_pow 4,
    intervalIntegral.integral_const_mul, integral_pow 5,
    intervalIntegral.integral_const_mul, integral_pow 6]
  norm_num
  ring

private lemma newtonCotesWeight_eq_of_poly6 {Q j : ℕ} (hj : j ≤ Q)
    (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ)
    (hpoly : ∀ y : ℝ, (newtonCotesPoly Q j).eval y =
      c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 + c₅ * y ^ 5 + c₆ * y ^ 6) :
    newtonCotesWeight Q j =
      ((-1 : ℝ) ^ (Q - j) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) *
        (c₀ * Q + c₁ * (Q : ℝ) ^ 2 / 2 + c₂ * (Q : ℝ) ^ 3 / 3 + c₃ * (Q : ℝ) ^ 4 / 4 +
          c₄ * (Q : ℝ) ^ 5 / 5 + c₅ * (Q : ℝ) ^ 6 / 6 + c₆ * (Q : ℝ) ^ 7 / 7) := by
  rw [newtonCotesWeight_of_le hj]
  simp_rw [hpoly]
  rw [integral_poly6]

/-- Closed Newton–Cotes weight for `Q = 1, j = 0` (`1 / 2`, trapezoidal rule). -/
theorem newtonCotesWeight_one_zero : newtonCotesWeight 1 0 = 1 / 2 := by
  have hs : (Finset.range 2).erase 0 = {1} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 1) (j := 0) (by decide) (-1) 1 0 0 0 0 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num

/-- Closed Newton–Cotes weight for `Q = 1, j = 1` (`1 / 2`, trapezoidal rule). -/
theorem newtonCotesWeight_one_one : newtonCotesWeight 1 1 = 1 / 2 :=
  (newtonCotesWeight_symm (Q := 1) (j := 0) (by decide)).trans newtonCotesWeight_one_zero

/-- Closed Newton–Cotes weight for `Q = 2, j = 0` (`1 / 3`, Simpson's 1/3 rule). -/
theorem newtonCotesWeight_two_zero : newtonCotesWeight 2 0 = 1 / 3 := by
  have hs : (Finset.range 3).erase 0 = {1, 2} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 2) (j := 0) (by decide) 2 (-3) 1 0 0 0 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 2, j = 1` (`4 / 3`, Simpson's 1/3 rule). -/
theorem newtonCotesWeight_two_one : newtonCotesWeight 2 1 = 4 / 3 := by
  have hs : (Finset.range 3).erase 1 = {0, 2} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 2) (j := 1) (by decide) 0 (-2) 1 0 0 0 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 2, j = 2` (`1 / 3`, Simpson's 1/3 rule). -/
theorem newtonCotesWeight_two_two : newtonCotesWeight 2 2 = 1 / 3 :=
  (newtonCotesWeight_symm (Q := 2) (j := 0) (by decide)).trans newtonCotesWeight_two_zero

/-- Closed Newton–Cotes weight for `Q = 3, j = 0` (`3 / 8`, Simpson's 3/8 rule). -/
theorem newtonCotesWeight_three_zero : newtonCotesWeight 3 0 = 3 / 8 := by
  have hs : (Finset.range 4).erase 0 = {1, 2, 3} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 3) (j := 0) (by decide) (-6) 11 (-6) 1 0 0 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 3, j = 1` (`9 / 8`, Simpson's 3/8 rule). -/
theorem newtonCotesWeight_three_one : newtonCotesWeight 3 1 = 9 / 8 := by
  have hs : (Finset.range 4).erase 1 = {0, 2, 3} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 3) (j := 1) (by decide) 0 6 (-5) 1 0 0 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 3, j = 2` (`9 / 8`, Simpson's 3/8 rule). -/
theorem newtonCotesWeight_three_two : newtonCotesWeight 3 2 = 9 / 8 :=
  (newtonCotesWeight_symm (Q := 3) (j := 1) (by decide)).trans newtonCotesWeight_three_one

/-- Closed Newton–Cotes weight for `Q = 3, j = 3` (`3 / 8`, Simpson's 3/8 rule). -/
theorem newtonCotesWeight_three_three : newtonCotesWeight 3 3 = 3 / 8 :=
  (newtonCotesWeight_symm (Q := 3) (j := 0) (by decide)).trans newtonCotesWeight_three_zero

/-- Closed Newton–Cotes weight for `Q = 4, j = 0` (`14 / 45`, Boole's rule). -/
theorem newtonCotesWeight_four_zero : newtonCotesWeight 4 0 = 14 / 45 := by
  have hs : (Finset.range 5).erase 0 = {1, 2, 3, 4} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 4) (j := 0) (by decide) 24 (-50) 35 (-10) 1 0 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 4, j = 1` (`64 / 45`, Boole's rule). -/
theorem newtonCotesWeight_four_one : newtonCotesWeight 4 1 = 64 / 45 := by
  have hs : (Finset.range 5).erase 1 = {0, 2, 3, 4} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 4) (j := 1) (by decide) 0 (-24) 26 (-9) 1 0 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 4, j = 2` (`8 / 15`, Boole's rule). -/
theorem newtonCotesWeight_four_two : newtonCotesWeight 4 2 = 8 / 15 := by
  have hs : (Finset.range 5).erase 2 = {0, 1, 3, 4} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 4) (j := 2) (by decide) 0 (-12) 19 (-8) 1 0 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 4, j = 3` (`64 / 45`, Boole's rule). -/
theorem newtonCotesWeight_four_three : newtonCotesWeight 4 3 = 64 / 45 :=
  (newtonCotesWeight_symm (Q := 4) (j := 1) (by decide)).trans newtonCotesWeight_four_one

/-- Closed Newton–Cotes weight for `Q = 4, j = 4` (`14 / 45`, Boole's rule). -/
theorem newtonCotesWeight_four_four : newtonCotesWeight 4 4 = 14 / 45 :=
  (newtonCotesWeight_symm (Q := 4) (j := 0) (by decide)).trans newtonCotesWeight_four_zero

/-- Closed Newton–Cotes weight for `Q = 5, j = 0` (`95 / 288`). -/
theorem newtonCotesWeight_five_zero : newtonCotesWeight 5 0 = 95 / 288 := by
  have hs : (Finset.range 6).erase 0 = {1, 2, 3, 4, 5} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 5) (j := 0) (by decide) (-120) 274 (-225) 85 (-15) 1 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 5, j = 1` (`125 / 96`). -/
theorem newtonCotesWeight_five_one : newtonCotesWeight 5 1 = 125 / 96 := by
  have hs : (Finset.range 6).erase 1 = {0, 2, 3, 4, 5} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 5) (j := 1) (by decide) 0 120 (-154) 71 (-14) 1 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 5, j = 2` (`125 / 144`). -/
theorem newtonCotesWeight_five_two : newtonCotesWeight 5 2 = 125 / 144 := by
  have hs : (Finset.range 6).erase 2 = {0, 1, 3, 4, 5} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 5) (j := 2) (by decide) 0 60 (-107) 59 (-13) 1 0
    (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 5, j = 3` (`125 / 144`). -/
theorem newtonCotesWeight_five_three : newtonCotesWeight 5 3 = 125 / 144 :=
  (newtonCotesWeight_symm (Q := 5) (j := 2) (by decide)).trans newtonCotesWeight_five_two

/-- Closed Newton–Cotes weight for `Q = 5, j = 4` (`125 / 96`). -/
theorem newtonCotesWeight_five_four : newtonCotesWeight 5 4 = 125 / 96 :=
  (newtonCotesWeight_symm (Q := 5) (j := 1) (by decide)).trans newtonCotesWeight_five_one

/-- Closed Newton–Cotes weight for `Q = 5, j = 5` (`95 / 288`). -/
theorem newtonCotesWeight_five_five : newtonCotesWeight 5 5 = 95 / 288 :=
  (newtonCotesWeight_symm (Q := 5) (j := 0) (by decide)).trans newtonCotesWeight_five_zero

/-- Closed Newton–Cotes weight for `Q = 6, j = 0` (`41 / 140`). -/
theorem newtonCotesWeight_six_zero : newtonCotesWeight 6 0 = 41 / 140 := by
  have hs : (Finset.range 7).erase 0 = {1, 2, 3, 4, 5, 6} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 6) (j := 0) (by decide)
    720 (-1764) 1624 (-735) 175 (-21) 1 (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 6, j = 1` (`54 / 35`). -/
theorem newtonCotesWeight_six_one : newtonCotesWeight 6 1 = 54 / 35 := by
  have hs : (Finset.range 7).erase 1 = {0, 2, 3, 4, 5, 6} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 6) (j := 1) (by decide)
    0 (-720) 1044 (-580) 155 (-20) 1 (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 6, j = 2` (`27 / 140`). -/
theorem newtonCotesWeight_six_two : newtonCotesWeight 6 2 = 27 / 140 := by
  have hs : (Finset.range 7).erase 2 = {0, 1, 3, 4, 5, 6} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 6) (j := 2) (by decide)
    0 (-360) 702 (-461) 137 (-19) 1 (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 6, j = 3` (`68 / 35`). -/
theorem newtonCotesWeight_six_three : newtonCotesWeight 6 3 = 68 / 35 := by
  have hs : (Finset.range 7).erase 3 = {0, 1, 2, 4, 5, 6} := by decide
  rw [newtonCotesWeight_eq_of_poly6 (Q := 6) (j := 3) (by decide)
    0 (-240) 508 (-372) 121 (-18) 1 (fun y ↦ by simp [hs]; ring)]
  norm_num [Nat.factorial]

/-- Closed Newton–Cotes weight for `Q = 6, j = 4` (`27 / 140`). -/
theorem newtonCotesWeight_six_four : newtonCotesWeight 6 4 = 27 / 140 :=
  (newtonCotesWeight_symm (Q := 6) (j := 2) (by decide)).trans newtonCotesWeight_six_two

/-- Closed Newton–Cotes weight for `Q = 6, j = 5` (`54 / 35`). -/
theorem newtonCotesWeight_six_five : newtonCotesWeight 6 5 = 54 / 35 :=
  (newtonCotesWeight_symm (Q := 6) (j := 1) (by decide)).trans newtonCotesWeight_six_one

/-- Closed Newton–Cotes weight for `Q = 6, j = 6` (`41 / 140`). -/
theorem newtonCotesWeight_six_six : newtonCotesWeight 6 6 = 41 / 140 :=
  (newtonCotesWeight_symm (Q := 6) (j := 0) (by decide)).trans newtonCotesWeight_six_zero

/-! ### 4. Composite Closed Newton–Cotes Quadrature Operator -/

section CompositeMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Composite closed Newton–Cotes quadrature of order `Q` with `N` panels on `[a, b]` for
vector-valued functions `f : ℝ → E`. -/
noncomputable def compositeNewtonCotes (Q N : ℕ) (f : ℝ → E) (a b : ℝ) : E :=
  ((b - a) / ((Q * N : ℕ) : ℝ)) •
    ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1),
      newtonCotesWeight Q j •
        f (a + ((Q * p + j : ℕ) : ℝ) * ((b - a) / ((Q * N : ℕ) : ℝ)))

/-- Definitional unfolding of `Quadrature.compositeNewtonCotes`. -/
theorem compositeNewtonCotes_def (Q N : ℕ) :
    compositeNewtonCotes (E := E) Q N = fun f a b ↦
      ((b - a) / ((Q * N : ℕ) : ℝ)) •
        ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1),
          newtonCotesWeight Q j •
            f (a + ((Q * p + j : ℕ) : ℝ) * ((b - a) / ((Q * N : ℕ) : ℝ))) := by
  rfl

/-- Pointwise evaluation formula for `Quadrature.compositeNewtonCotes`. -/
@[simp, grind =]
theorem compositeNewtonCotes_apply (Q N : ℕ) (f : ℝ → E) (a b : ℝ) :
    compositeNewtonCotes Q N f a b =
      ((b - a) / ((Q * N : ℕ) : ℝ)) •
        ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1),
          newtonCotesWeight Q j •
            f (a + ((Q * p + j : ℕ) : ℝ) * ((b - a) / ((Q * N : ℕ) : ℝ))) := by
  rfl

/-- Zero panels give zero for `compositeNewtonCotes`. -/
theorem compositeNewtonCotes_zero_panels (Q : ℕ) (f : ℝ → E) (a b : ℝ) :
    compositeNewtonCotes Q 0 f a b = 0 := by
  simp [compositeNewtonCotes_apply]

/-- Order zero gives zero for `compositeNewtonCotes` (totalized step `0`). -/
theorem compositeNewtonCotes_zero_order (N : ℕ) (f : ℝ → E) (a b : ℝ) :
    compositeNewtonCotes 0 N f a b = 0 := by
  simp [compositeNewtonCotes_apply]

/-- Degenerate interval `[a, a]` gives zero for `compositeNewtonCotes`. -/
theorem compositeNewtonCotes_self (Q N : ℕ) (f : ℝ → E) (a : ℝ) :
    compositeNewtonCotes Q N f a a = 0 := by
  simp [compositeNewtonCotes_apply]

/-- Additivity of `compositeNewtonCotes` in the integrand. -/
theorem compositeNewtonCotes_add (Q N : ℕ) (f g : ℝ → E) (a b : ℝ) :
    compositeNewtonCotes Q N (fun x ↦ f x + g x) a b =
      compositeNewtonCotes Q N f a b + compositeNewtonCotes Q N g a b := by
  simp [compositeNewtonCotes_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `compositeNewtonCotes` in the integrand. -/
theorem compositeNewtonCotes_smul (Q N : ℕ) (c : ℝ) (f : ℝ → E) (a b : ℝ) :
    compositeNewtonCotes Q N (fun x ↦ c • f x) a b = c • compositeNewtonCotes Q N f a b := by
  simp only [compositeNewtonCotes_apply, Finset.smul_sum]
  simp_rw [smul_comm (newtonCotesWeight Q _) c, smul_comm ((b - a) / ((Q * N : ℕ) : ℝ)) c]

/-- **Panel-wise unit-rule decomposition**: for `1 ≤ Q` and any `N : ℕ`, `compositeNewtonCotes`
equals the sum of `(closedNewtonCotesRule Q).evalInterval` across the `N` uniform panels. -/
theorem compositeNewtonCotes_eq_sum_closedNewtonCotesRule {Q N : ℕ} (hQ : 1 ≤ Q)
    (f : ℝ → E) (a b : ℝ) :
    compositeNewtonCotes Q N f a b =
      ∑ p ∈ Finset.range N,
        (closedNewtonCotesRule Q).evalInterval
          (a + (Q * p : ℝ) * ((b - a) / ((Q * N : ℕ) : ℝ)))
          ((Q : ℝ) * ((b - a) / ((Q * N : ℕ) : ℝ))) f := by
  have hQ0 : Q ≠ 0 := Nat.one_le_iff_ne_zero.mp hQ
  have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
  set h : ℝ := (b - a) / ((Q * N : ℕ) : ℝ)
  rw [compositeNewtonCotes_apply]
  have hpanel : ∀ p ∈ Finset.range N,
      (closedNewtonCotesRule Q).evalInterval (a + (Q * p : ℝ) * h) ((Q : ℝ) * h) f =
        h • ∑ j ∈ Finset.range (Q + 1),
          newtonCotesWeight Q j • f (a + ((Q * p + j : ℕ) : ℝ) * h) := fun p _ ↦ by
    rw [UnitRule.evalInterval_apply, mul_comm (Q : ℝ) h, mul_smul, Finset.smul_sum]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦
      newtonCotesWeight Q j • f (a + ((Q * p + j : ℕ) : ℝ) * h)) (Q + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_closedNewtonCotesRule_weights_eq, closedNewtonCotesRule_nodes,
      equidistantUnitNodes_apply, ite_eq_right_of_eq_false _ _ (eq_false hQ0)]
    congr 2
    field_simp
    push_cast
    ring
  rw [Finset.sum_congr rfl hpanel, ← Finset.smul_sum]

end CompositeMonoid

section CompositeGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation of the integrand negates `compositeNewtonCotes`. -/
theorem compositeNewtonCotes_neg (Q N : ℕ) (f : ℝ → E) (a b : ℝ) :
    compositeNewtonCotes Q N (fun x ↦ -f x) a b = -compositeNewtonCotes Q N f a b := by
  simp [compositeNewtonCotes_apply, Finset.sum_neg_distrib]

/-- Subtractivity of `compositeNewtonCotes` in the integrand. -/
theorem compositeNewtonCotes_sub (Q N : ℕ) (f g : ℝ → E) (a b : ℝ) :
    compositeNewtonCotes Q N (fun x ↦ f x - g x) a b =
      compositeNewtonCotes Q N f a b - compositeNewtonCotes Q N g a b := by
  simp [compositeNewtonCotes_apply, smul_sub, Finset.sum_sub_distrib]

end CompositeGroup

/-- **Composite trapezoidal bridge**: `compositeNewtonCotes 1 N f a b` equals
`intervalIntegral.compositeTrapezoidal f a b N`. -/
theorem compositeNewtonCotes_one_eq_compositeTrapezoidal (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeNewtonCotes 1 N f a b = intervalIntegral.compositeTrapezoidal f a b N := by
  rw [compositeNewtonCotes_apply, PaperLib.Quadrature.compositeTrapezoidal_eq_pair_sum]
  simp only [one_mul, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    newtonCotesWeight_one_zero, newtonCotesWeight_one_one]
  have hterm : ∀ p ∈ Finset.range N,
      (1 / 2 : ℝ) * f (a + ((p + 0 : ℕ) : ℝ) * ((b - a) / (N : ℝ))) +
        (1 / 2 : ℝ) * f (a + ((p + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ))) =
      (1 / 2 : ℝ) * (f (intervalIntegral.trapezoidalNode a b N p) +
        f (intervalIntegral.trapezoidalNode a b N (p + 1))) := fun p _ ↦ by
    simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- **Composite Simpson 1/3 bridge**: `compositeNewtonCotes 2 N f a b` equals
`PaperLib.Quadrature.compositeSimpson f a b (2 * N)`. -/
theorem compositeNewtonCotes_two_eq_compositeSimpson (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeNewtonCotes 2 N f a b = PaperLib.Quadrature.compositeSimpson f a b (2 * N) := by
  rw [compositeNewtonCotes_apply, PaperLib.Quadrature.compositeSimpson_eq_panel_sum]
  simp only [smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    newtonCotesWeight_two_zero, newtonCotesWeight_two_one, newtonCotesWeight_two_two,
    Nat.mul_div_right _ (by decide : 0 < 2)]
  have hterm : ∀ p ∈ Finset.range N,
      (1 / 3 : ℝ) * f (a + ((2 * p + 0 : ℕ) : ℝ) * ((b - a) / ((2 * N : ℕ) : ℝ))) +
        (4 / 3 : ℝ) * f (a + ((2 * p + 1 : ℕ) : ℝ) * ((b - a) / ((2 * N : ℕ) : ℝ))) +
        (1 / 3 : ℝ) * f (a + ((2 * p + 2 : ℕ) : ℝ) * ((b - a) / ((2 * N : ℕ) : ℝ))) =
      (1 / 3 : ℝ) * (f (intervalIntegral.trapezoidalNode a b (2 * N) (2 * p)) +
        4 * f (intervalIntegral.trapezoidalNode a b (2 * N) (2 * p + 1)) +
        f (intervalIntegral.trapezoidalNode a b (2 * N) (2 * p + 2))) := fun p _ ↦ by
    simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  push_cast
  ring

/-- **Composite Simpson 3/8 bridge**: `compositeNewtonCotes 3 N f a b` equals
`PaperLib.Quadrature.compositeSimpsonThreeEighths f a b (3 * N)`. -/
theorem compositeNewtonCotes_three_eq_compositeSimpsonThreeEighths (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeNewtonCotes 3 N f a b =
      PaperLib.Quadrature.compositeSimpsonThreeEighths f a b (3 * N) := by
  rw [compositeNewtonCotes_apply, PaperLib.Quadrature.compositeSimpsonThreeEighths_eq_panel_sum]
  simp only [smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    newtonCotesWeight_three_zero, newtonCotesWeight_three_one, newtonCotesWeight_three_two,
    newtonCotesWeight_three_three, Nat.mul_div_right _ (by decide : 0 < 3)]
  have hterm : ∀ p ∈ Finset.range N,
      (3 / 8 : ℝ) * f (a + ((3 * p + 0 : ℕ) : ℝ) * ((b - a) / ((3 * N : ℕ) : ℝ))) +
        (9 / 8 : ℝ) * f (a + ((3 * p + 1 : ℕ) : ℝ) * ((b - a) / ((3 * N : ℕ) : ℝ))) +
        (9 / 8 : ℝ) * f (a + ((3 * p + 2 : ℕ) : ℝ) * ((b - a) / ((3 * N : ℕ) : ℝ))) +
        (3 / 8 : ℝ) * f (a + ((3 * p + 3 : ℕ) : ℝ) * ((b - a) / ((3 * N : ℕ) : ℝ))) =
      (3 / 8 : ℝ) * (f (intervalIntegral.trapezoidalNode a b (3 * N) (3 * p)) +
        3 * f (intervalIntegral.trapezoidalNode a b (3 * N) (3 * p + 1)) +
        3 * f (intervalIntegral.trapezoidalNode a b (3 * N) (3 * p + 2)) +
        f (intervalIntegral.trapezoidalNode a b (3 * N) (3 * p + 3))) := fun p _ ↦ by
    simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  push_cast
  ring

/-- **Composite polynomial exactness**: for `1 ≤ Q`, `1 ≤ N`, and any polynomial `p : ℝ[X]` of
degree at most `Q`, `compositeNewtonCotes Q N (fun x ↦ p.eval x) a b = ∫ x in a..b, p.eval x`. -/
theorem compositeNewtonCotes_poly_exact {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {p : ℝ[X]}
    (hp : p.natDegree ≤ Q) (a b : ℝ) :
    compositeNewtonCotes Q N (fun x ↦ p.eval x) a b = ∫ x in a..b, p.eval x := by
  have hQN0 : Q * N ≠ 0 := Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp hQ)
    (Nat.one_le_iff_ne_zero.mp hN)
  have hQNr : ((Q * N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQN0
  set h : ℝ := (b - a) / ((Q * N : ℕ) : ℝ)
  let x : ℕ → ℝ := fun k ↦ a + ((Q * k : ℕ) : ℝ) * h
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by
    simp only [x, h]
    rw [mul_div_cancel₀ _ hQNr, add_sub_cancel]
  have hsucc : ∀ k : ℕ, a + (Q * k : ℝ) * h + (Q : ℝ) * h = x (k + 1) := fun k ↦ by
    simp only [x, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [compositeNewtonCotes_eq_sum_closedNewtonCotesRule hQ]
  have hterm : ∀ k ∈ Finset.range N,
      (closedNewtonCotesRule Q).evalInterval (a + (Q * k : ℝ) * h) ((Q : ℝ) * h)
        (fun t ↦ p.eval t) =
        ∫ t in x k..x (k + 1), p.eval t := fun k _ ↦ by
    rw [(isExactOfDegree_closedNewtonCotesRule Q).evalInterval_poly _ _ hp, hsucc k]
    simp [x, Nat.cast_mul]
  rw [Finset.sum_congr rfl hterm]
  have hcont : Continuous (fun t : ℝ ↦ p.eval t) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have hint : ∀ k < N,
      IntervalIntegrable (fun t ↦ p.eval t) MeasureTheory.volume (x k) (x (k + 1)) :=
    fun _ _ ↦ hcont.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rwa [hx0, hxN] at hsum

/-- Sharpness witness for `compositeNewtonCotes_poly_exact`: order `Q = 1` with `N = 1` does not
integrate the quadratic monomial `x ^ 2` exactly on `[0, 1]`. -/
theorem compositeNewtonCotes_one_sq_unit_ne :
    compositeNewtonCotes 1 1 (fun x : ℝ ↦ x ^ 2) 0 1 ≠ ∫ x in (0 : ℝ)..1, x ^ 2 := by
  rw [compositeNewtonCotes_one_eq_compositeTrapezoidal _ 0 1 1,
    intervalIntegral.compositeTrapezoidal_one, intervalIntegral.trapezoidalRule_def, integral_pow]
  norm_num

end Quadrature

end
