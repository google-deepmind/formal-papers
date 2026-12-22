module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Continuous Dual Hahn Polynomials

This module defines the continuous dual Hahn polynomials `Polynomial.continuousDualHahnPoly a b c n`
in `ℂ[X]` via their pole-free polynomial expansion valid for all complex parameters `a b c : ℂ`:
$$S_n(X; a, b, c) = \sum_{k=0}^n \binom{n}{k} (-1)^k (a + b + k)_{n - k} (a + c + k)_{n - k}
  \prod_{j=0}^{k-1} \bigl(X + (a + j)^2\bigr),$$
and develops their core algebraic and analytic theory:

1. **Definition, low-degree evaluations, and point values**: `continuousDualHahnPoly`,
   `continuousDualHahnPoly_zero`, `continuousDualHahnPoly_one`, `continuousDualHahnPoly_swap_bc`,
   `eval_continuousDualHahnPoly`, `eval_continuousDualHahnPoly_sq`, and
   `eval_continuousDualHahnPoly_neg_sq`.
2. **Exact degree and leading coefficient**: unconditional degree `n` and leading coefficient
   `(-1)^n` for all `a b c : ℂ` and `n : ℕ`.
3. **Hypergeometric `₃F₂(1)` representations**: terminating
   (`Hypergeometric.terminatingGeneralized`) and full (`Hypergeometric.generalized`) representations
   at `X = y^2` whenever `(a + b)_n ≠ 0` and `(a + c)_n ≠ 0`.
4. **Master Sheppard/Cauchy-product finite-sum identity and full `S₃` parameter symmetry**:
   pole-free expansion symmetric in `(a, c)`, yielding full permutation invariance in `(a, b, c)`
   and Sheppard's terminating `₃F₂(1)` transformation.
5. **Three-term recurrence relation**: unconditional polynomial recurrence in `ℂ[X]`.
6. **Second-order difference equation**: Koekoek–Lesky–Swarttouw eigenvalue equation in `y ± i`.
7. **Generating function**: Cauchy-product power series identity on `‖t‖ < 1` expressing the
   weighted generating series as `(1 - t) ^ (-c + i y) * ₂F₁(a + i y, b + i y; a + b; t)`.
8. **Concrete non-vacuity witnesses** at degrees `1` and `2`.

## Main declarations

* `Polynomial.continuousDualHahnPoly`, `Polynomial.continuousDualHahnPoly_def`,
  `Polynomial.continuousDualHahnPoly_zero`, `Polynomial.continuousDualHahnPoly_one`,
  `Polynomial.continuousDualHahnPoly_swap_bc`, `Polynomial.eval_continuousDualHahnPoly`,
  `Polynomial.eval_continuousDualHahnPoly_sq`, `Polynomial.eval_continuousDualHahnPoly_neg_sq`.
* `Polynomial.degree_continuousDualHahnPoly_le`, `Polynomial.natDegree_continuousDualHahnPoly_le`,
  `Polynomial.coeff_continuousDualHahnPoly_self`, `Polynomial.degree_continuousDualHahnPoly`,
  `Polynomial.natDegree_continuousDualHahnPoly`, `Polynomial.leadingCoeff_continuousDualHahnPoly`.
* `Polynomial.eval_continuousDualHahnPoly_sq_eq_terminatingGeneralized`,
  `Polynomial.eval_continuousDualHahnPoly_sq_eq_generalized`.
* `Polynomial.eval_continuousDualHahnPoly_sq_eq_sum_pochhammer`,
  `Polynomial.continuousDualHahnPoly_swap_ac`, `Polynomial.continuousDualHahnPoly_swap_ab`,
  `Polynomial.eval_continuousDualHahnPoly_sq_eq_sheppard`.
* `Polynomial.continuousDualHahnPoly_three_term_zero`,
  `Polynomial.continuousDualHahnPoly_three_term`.
* `Polynomial.continuousDualHahnDiffA`, `Polynomial.continuousDualHahnDiffA_def`,
  `Polynomial.continuousDualHahnDiffB`, `Polynomial.continuousDualHahnDiffB_def`,
  `Polynomial.continuousDualHahnPoly_diff_eq`.
* `Polynomial.hasSum_continuousDualHahnPoly_genFun`.
* `Polynomial.continuousDualHahnPoly_witness_one`,
  `Polynomial.continuousDualHahnPoly_witness_two`.

## References

* Quentin Labriet, Luc Vinet, *Continuous representations of the meta Hahn algebra and special
  functions*, arXiv:2610.21494 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Private Helpers -/

private noncomputable def cdhBasis (a : ℂ) (k : ℕ) : ℂ[X] :=
  ∏ j ∈ range k, (X + C ((a + (j : ℂ)) ^ 2))

private lemma cdhBasis_zero (a : ℂ) : cdhBasis a 0 = 1 := by simp [cdhBasis]

private lemma cdhBasis_succ (a : ℂ) (k : ℕ) :
    cdhBasis a (k + 1) = cdhBasis a k * (X + C ((a + (k : ℂ)) ^ 2)) := by
  simp [cdhBasis, prod_range_succ]

private lemma cdhBasis_monic (a : ℂ) (k : ℕ) : (cdhBasis a k).Monic := by
  induction k with
  | zero => rw [cdhBasis_zero]; exact monic_one
  | succ k ih => rw [cdhBasis_succ]; exact ih.mul (monic_X_add_C _)

private lemma cdhBasis_natDegree (a : ℂ) (k : ℕ) : (cdhBasis a k).natDegree = k := by
  induction k with
  | zero => rw [cdhBasis_zero]; simp
  | succ k ih =>
    rw [cdhBasis_succ, (cdhBasis_monic a k).natDegree_mul (monic_X_add_C _), ih, natDegree_X_add_C]

private lemma cdhBasis_degree (a : ℂ) (k : ℕ) : (cdhBasis a k).degree = k := by
  rw [degree_eq_natDegree (cdhBasis_monic a k).ne_zero, cdhBasis_natDegree]

private lemma cdhBasis_coeff_self (a : ℂ) (k : ℕ) : (cdhBasis a k).coeff k = 1 := by
  have h := (cdhBasis_monic a k).leadingCoeff
  rwa [leadingCoeff, cdhBasis_natDegree] at h

private lemma eval_cdhBasis_sq (a y : ℂ) (k : ℕ) :
    (cdhBasis a k).eval (y ^ 2) =
      (ascPochhammer ℂ k).eval (a + Complex.I * y) *
        (ascPochhammer ℂ k).eval (a - Complex.I * y) := by
  induction k with
  | zero => simp [cdhBasis_zero]
  | succ k ih =>
    rw [cdhBasis_succ, eval_mul, ih, eval_add, eval_X, eval_C, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]
    have hfac : y ^ 2 + (a + (k : ℂ)) ^ 2 =
        (a + Complex.I * y + (k : ℂ)) * (a - Complex.I * y + (k : ℂ)) := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination y ^ 2 * hI
    rw [hfac]; ring

private lemma ascPochhammer_eval_add_split {R : Type*} [CommSemiring R] (w : R) {k n : ℕ}
    (hk : k ≤ n) :
    (ascPochhammer R k).eval w * (ascPochhammer R (n - k)).eval (w + (k : R)) =
      (ascPochhammer R n).eval w := by
  rw [← TauCeti.ascPochhammer_add_eval, Nat.add_sub_of_le hk]

private lemma ascPochhammer_eval_one_sub_sub_nat_mul {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (u : R) :
    (ascPochhammer R k).eval (1 - u - (n : R)) * (ascPochhammer R (n - k)).eval u =
      (-1 : R) ^ k * (ascPochhammer R n).eval u := by
  have h := TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub u (Nat.sub_le n k)
  rw [Nat.sub_sub_self hkn, show 1 - (n : R) - u = 1 - u - (n : R) by ring] at h
  rw [mul_comm]
  exact h

private noncomputable def cdhCoeff (a b c : ℂ) (n k : ℕ) : ℂ :=
  (n.choose k : ℂ) * (-1 : ℂ) ^ k *
    (ascPochhammer ℂ (n - k)).eval (a + b + (k : ℂ)) *
    (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ))

private lemma cdhCoeff_of_gt (a b c : ℂ) {n k : ℕ} (h : n < k) : cdhCoeff a b c n k = 0 := by
  simp [cdhCoeff, Nat.choose_eq_zero_of_lt h]

/-! ### Section 1: Definition, Low Degrees, Symmetry, and Point Evaluations -/

/-- The `n`-th continuous dual Hahn polynomial $S_n(X; a, b, c) \in \mathbb{C}[X]$ defined in
pole-free polynomial form for all complex parameters `a b c : ℂ`. -/
noncomputable def continuousDualHahnPoly (a b c : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ range (n + 1),
    C ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
        (ascPochhammer ℂ (n - k)).eval (a + b + (k : ℂ)) *
        (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ))) *
      ∏ j ∈ range k, (X + C ((a + (j : ℂ)) ^ 2))

/-- Definitional expansion of `Polynomial.continuousDualHahnPoly`. -/
theorem continuousDualHahnPoly_def (a b c : ℂ) (n : ℕ) :
    continuousDualHahnPoly a b c n =
      ∑ k ∈ range (n + 1),
        C ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ (n - k)).eval (a + b + (k : ℂ)) *
            (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ))) *
          ∏ j ∈ range k, (X + C ((a + (j : ℂ)) ^ 2)) :=
  rfl

private lemma continuousDualHahnPoly_eq_sum_cdhBasis (a b c : ℂ) (n : ℕ) :
    continuousDualHahnPoly a b c n =
      ∑ k ∈ range (n + 1), C (cdhCoeff a b c n k) * cdhBasis a k :=
  rfl

/-- The degree-`0` continuous dual Hahn polynomial is `1`. -/
@[simp, grind =]
theorem continuousDualHahnPoly_zero (a b c : ℂ) : continuousDualHahnPoly a b c 0 = 1 := by
  rw [continuousDualHahnPoly_def, range_one, sum_singleton]; simp

/-- The degree-`1` continuous dual Hahn polynomial is `a b + a c + b c - X`. -/
theorem continuousDualHahnPoly_one (a b c : ℂ) :
    continuousDualHahnPoly a b c 1 = C (a * b + a * c + b * c) - X := by
  rw [continuousDualHahnPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    range_zero, prod_empty, range_one, prod_singleton, add_zero, mul_one, one_mul, map_mul,
    map_add, map_neg, map_one, map_zero, map_pow]
  ring

/-- Manifest symmetry of `continuousDualHahnPoly` under swapping `b` and `c`. -/
theorem continuousDualHahnPoly_swap_bc (a b c : ℂ) (n : ℕ) :
    continuousDualHahnPoly a c b n = continuousDualHahnPoly a b c n := by
  rw [continuousDualHahnPoly_def, continuousDualHahnPoly_def]
  refine sum_congr rfl fun k _ ↦ ?_
  congr 1; apply congrArg C; ring

/-- Pointwise evaluation formula for `continuousDualHahnPoly a b c n`. -/
theorem eval_continuousDualHahnPoly (a b c x : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).eval x =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - k)).eval (a + b + (k : ℂ)) *
          (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
          ∏ j ∈ range k, (x + (a + (j : ℂ)) ^ 2) := by
  rw [continuousDualHahnPoly_def, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_prod]
  congr 1; exact prod_congr rfl fun j _ ↦ by simp

/-- Quadratic-variable evaluation formula for `continuousDualHahnPoly a b c n` at `X = y ^ 2`. -/
theorem eval_continuousDualHahnPoly_sq (a b c y : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).eval (y ^ 2) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - k)).eval (a + b + (k : ℂ)) *
          (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
          (ascPochhammer ℂ k).eval (a + Complex.I * y) *
          (ascPochhammer ℂ k).eval (a - Complex.I * y) := by
  rw [continuousDualHahnPoly_eq_sum_cdhBasis, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_cdhBasis_sq, cdhCoeff]; ring

/-- Normalization at `X = -a ^ 2`: `S_n(-a ^ 2; a, b, c) = (a + b)_n * (a + c)_n`. -/
theorem eval_continuousDualHahnPoly_neg_sq (a b c : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).eval (-(a ^ 2)) =
      (ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) := by
  rw [eval_continuousDualHahnPoly, sum_eq_single 0]
  · simp
  · intro k _ hk
    have hprod : ∏ j ∈ range k, (-(a ^ 2) + (a + (j : ℂ)) ^ 2) = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk)) (by simp)
    rw [hprod, mul_zero]
  · simp

/-! ### Section 2: Exact Degree and Leading Coefficient -/

/-- The degree of `continuousDualHahnPoly a b c n` is at most `n`. -/
theorem degree_continuousDualHahnPoly_le (a b c : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).degree ≤ n := by
  rw [continuousDualHahnPoly_eq_sum_cdhBasis]
  refine (degree_sum_le (range (n + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  refine (degree_mul_le _ _).trans ?_
  rw [cdhBasis_degree]
  exact (add_le_add degree_C_le le_rfl).trans (by simpa using WithBot.coe_le_coe.mpr hkn)

/-- The `natDegree` of `continuousDualHahnPoly a b c n` is at most `n`. -/
theorem natDegree_continuousDualHahnPoly_le (a b c : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_continuousDualHahnPoly_le a b c n)

/-- The `X ^ n`-coefficient of `continuousDualHahnPoly a b c n` is `(-1) ^ n`. -/
theorem coeff_continuousDualHahnPoly_self (a b c : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).coeff n = (-1 : ℂ) ^ n := by
  rw [continuousDualHahnPoly_eq_sum_cdhBasis, finsetSum_coeff, sum_eq_single n]
  · rw [coeff_C_mul, cdhBasis_coeff_self, mul_one, cdhCoeff]; simp
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkn
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rwa [cdhBasis_natDegree]), mul_zero]
  · simp

/-- Unconditionally, `continuousDualHahnPoly a b c n` has exact degree `n`. -/
theorem degree_continuousDualHahnPoly (a b c : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).degree = n := by
  refine le_antisymm (degree_continuousDualHahnPoly_le a b c n) (le_degree_of_ne_zero ?_)
  rw [coeff_continuousDualHahnPoly_self]; exact pow_ne_zero n (by norm_num)

/-- Unconditionally, `continuousDualHahnPoly a b c n` has exact `natDegree` equal to `n`. -/
theorem natDegree_continuousDualHahnPoly (a b c : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_continuousDualHahnPoly a b c n)

/-- Unconditionally, the leading coefficient of `continuousDualHahnPoly a b c n` is `(-1) ^ n`. -/
theorem leadingCoeff_continuousDualHahnPoly (a b c : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).leadingCoeff = (-1 : ℂ) ^ n := by
  rw [leadingCoeff, natDegree_continuousDualHahnPoly, coeff_continuousDualHahnPoly_self]

/-! ### Section 3: Hypergeometric `₃F₂(1)` Representations -/

/-- Koekoek–Lesky–Swarttouw terminating `₃F₂(1)` representation of `continuousDualHahnPoly` at
`X = y ^ 2`: whenever `(a + b)_n ≠ 0` and `(a + c)_n ≠ 0`,
`S_n(y^2; a, b, c) = (a + b)_n * (a + c)_n * ₃F₂(-n, a + i y, a - i y; a + b, a + c; 1)`. -/
theorem eval_continuousDualHahnPoly_sq_eq_terminatingGeneralized (a b c y : ℂ) (n : ℕ)
    (hab : (ascPochhammer ℂ n).eval (a + b) ≠ 0)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0) :
    (continuousDualHahnPoly a b c n).eval (y ^ 2) =
      (ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) *
        Hypergeometric.terminatingGeneralized n
          ![-(n : ℂ), a + Complex.I * y, a - Complex.I * y] ![a + b, a + c] 1 := by
  rw [eval_continuousDualHahnPoly_sq, Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit_b := ascPochhammer_eval_add_split (a + b) hkn
  have hsplit_c := ascPochhammer_eval_add_split (a + c) hkn
  have hbk : (ascPochhammer ℂ k).eval (a + b) ≠ 0 := left_ne_zero_of_mul (hsplit_b.symm ▸ hab)
  have hck : (ascPochhammer ℂ k).eval (a + c) ≠ 0 := left_ne_zero_of_mul (hsplit_c.symm ▸ hac)
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [TauCeti.ascPochhammer_eval_neg_natCast, ← hsplit_b, ← hsplit_c]
  field_simp [hbk, hck, hkf]

/-- Full `Hypergeometric.generalized` `₃F₂(1)` representation of `continuousDualHahnPoly` at
`X = y ^ 2` whenever `(a + b)_n ≠ 0` and `(a + c)_n ≠ 0`. -/
theorem eval_continuousDualHahnPoly_sq_eq_generalized (a b c y : ℂ) (n : ℕ)
    (hab : (ascPochhammer ℂ n).eval (a + b) ≠ 0)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0) :
    (continuousDualHahnPoly a b c n).eval (y ^ 2) =
      (ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) *
        Hypergeometric.generalized
          ![-(n : ℂ), a + Complex.I * y, a - Complex.I * y] ![a + b, a + c] 1 := by
  rw [eval_continuousDualHahnPoly_sq_eq_terminatingGeneralized a b c y n hab hac,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

/-! ### Section 4: Master Sheppard Identity and Full `S₃` Parameter Symmetry -/

/-- Master pole-free finite-sum identity for `continuousDualHahnPoly` at `X = y ^ 2`, manifestly
symmetric in `(a, c)` and underlying both full `S₃` parameter symmetry, Sheppard's `₃F₂(1)`
transformation, and the generating function. -/
theorem eval_continuousDualHahnPoly_sq_eq_sum_pochhammer (a b c y : ℂ) (n : ℕ) :
    (continuousDualHahnPoly a b c n).eval (y ^ 2) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
          (ascPochhammer ℂ k).eval (a + Complex.I * y) *
          (ascPochhammer ℂ k).eval (c + Complex.I * y) *
          (ascPochhammer ℂ (n - k)).eval (b - Complex.I * y) := by
  symm
  calc ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
          (ascPochhammer ℂ k).eval (a + Complex.I * y) *
          (ascPochhammer ℂ k).eval (c + Complex.I * y) *
          (ascPochhammer ℂ (n - k)).eval (b - Complex.I * y)
      = ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
          (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) * (-1 : ℂ) ^ j *
            (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
            (ascPochhammer ℂ j).eval (a - Complex.I * y) *
            (ascPochhammer ℂ k).eval (a + Complex.I * y) *
            (ascPochhammer ℂ (n - k)).eval (b - Complex.I * y) := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hcy : (ascPochhammer ℂ k).eval (c + Complex.I * y) =
            ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) *
              (ascPochhammer ℂ j).eval (a - Complex.I * y) *
              (ascPochhammer ℂ (k - j)).eval (a + c + (j : ℂ)) := by
          have h := (TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer k
            (a - Complex.I * y) (a + c)).symm
          rwa [show a + c - (a - Complex.I * y) = c + Complex.I * y by ring] at h
        rw [hcy, mul_sum, sum_mul]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hcomb : (n.choose k : ℂ) * (k.choose j : ℂ) =
            (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) := by
          simpa only [Nat.cast_mul] using
            congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul (n := n) (k := k) (s := j) hjk)
        have hpoch : (ascPochhammer ℂ (k - j)).eval (a + c + (j : ℂ)) *
            (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) =
            (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) := by
          have h := (TauCeti.ascPochhammer_add_eval (a + c + (j : ℂ)) (k - j) (n - k)).symm
          rw [show (k - j) + (n - k) = n - j by omega,
            show a + c + (j : ℂ) + ((k - j : ℕ) : ℂ) = a + c + (k : ℂ) by
              rw [Nat.cast_sub hjk]; ring] at h
          exact h
        calc (n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
              (ascPochhammer ℂ k).eval (a + Complex.I * y) *
              ((-1 : ℂ) ^ j * (k.choose j : ℂ) * (ascPochhammer ℂ j).eval (a - Complex.I * y) *
                (ascPochhammer ℂ (k - j)).eval (a + c + (j : ℂ))) *
              (ascPochhammer ℂ (n - k)).eval (b - Complex.I * y)
            = ((n.choose k : ℂ) * (k.choose j : ℂ)) *
                ((ascPochhammer ℂ (k - j)).eval (a + c + (j : ℂ)) *
                  (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ))) *
                ((-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval (a - Complex.I * y) *
                  (ascPochhammer ℂ k).eval (a + Complex.I * y) *
                  (ascPochhammer ℂ (n - k)).eval (b - Complex.I * y)) := by ring
          _ = _ := by rw [hcomb, hpoch]; ring
    _ = ∑ j ∈ range (n + 1), ∑ k ∈ Ico j (n + 1),
          (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) * (-1 : ℂ) ^ j *
            (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
            (ascPochhammer ℂ j).eval (a - Complex.I * y) *
            (ascPochhammer ℂ k).eval (a + Complex.I * y) *
            (ascPochhammer ℂ (n - k)).eval (b - Complex.I * y) := by
        simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
    _ = (continuousDualHahnPoly a b c n).eval (y ^ 2) := by
        rw [eval_continuousDualHahnPoly_sq]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [sum_Ico_eq_sum_range, show n + 1 - j = (n - j) + 1 by omega]
        have hcv := (ascPochhammer_eval_add_eq_sum
          (a + Complex.I * y + (j : ℂ)) (b - Complex.I * y) (n - j)).symm
        rw [show (a + Complex.I * y + (j : ℂ)) + (b - Complex.I * y) = a + b + (j : ℂ) by ring]
          at hcv
        calc ∑ m ∈ range (n - j + 1),
              (n.choose j : ℂ) * ((n - j).choose (j + m - j) : ℂ) * (-1 : ℂ) ^ j *
                (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
                (ascPochhammer ℂ j).eval (a - Complex.I * y) *
                (ascPochhammer ℂ (j + m)).eval (a + Complex.I * y) *
                (ascPochhammer ℂ (n - (j + m))).eval (b - Complex.I * y)
            = ((n.choose j : ℂ) * (-1 : ℂ) ^ j *
                (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
                (ascPochhammer ℂ j).eval (a + Complex.I * y) *
                (ascPochhammer ℂ j).eval (a - Complex.I * y)) *
                ∑ m ∈ range (n - j + 1), ((n - j).choose m : ℂ) *
                  (ascPochhammer ℂ m).eval (a + Complex.I * y + (j : ℂ)) *
                  (ascPochhammer ℂ (n - j - m)).eval (b - Complex.I * y) := by
              rw [mul_sum]
              refine sum_congr rfl fun m _ ↦ ?_
              rw [Nat.add_sub_cancel_left, show n - (j + m) = n - j - m by omega,
                TauCeti.ascPochhammer_add_eval (a + Complex.I * y) j m]
              ring
          _ = _ := by rw [hcv]; ring

/-- Symmetry of `continuousDualHahnPoly` under swapping `a` and `c`. -/
theorem continuousDualHahnPoly_swap_ac (a b c : ℂ) (n : ℕ) :
    continuousDualHahnPoly c b a n = continuousDualHahnPoly a b c n := by
  refine Polynomial.funext fun x ↦ ?_
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : (0 : ℕ) < 2)
  rw [← hy, eval_continuousDualHahnPoly_sq_eq_sum_pochhammer,
    eval_continuousDualHahnPoly_sq_eq_sum_pochhammer]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show c + a + (k : ℂ) = a + c + (k : ℂ) by ring]; ring

/-- Symmetry of `continuousDualHahnPoly` under swapping `a` and `b`. -/
theorem continuousDualHahnPoly_swap_ab (a b c : ℂ) (n : ℕ) :
    continuousDualHahnPoly b a c n = continuousDualHahnPoly a b c n := by
  calc continuousDualHahnPoly b a c n
      = continuousDualHahnPoly b c a n := (continuousDualHahnPoly_swap_bc b a c n).symm
    _ = continuousDualHahnPoly a c b n := continuousDualHahnPoly_swap_ac a c b n
    _ = continuousDualHahnPoly a b c n := continuousDualHahnPoly_swap_bc a b c n

/-- Sheppard's terminating `₃F₂(1)` transformation for `continuousDualHahnPoly`:
whenever `(a + c)_m ≠ 0` and `(1 - b - m + i y)_m ≠ 0`,
`(b - i y)_m * ₃F₂(-m, a + i y, c + i y; a + c, 1 - b - m + i y; 1) =`
`S_m(y^2; a, b, c) / (a + c)_m`. -/
theorem eval_continuousDualHahnPoly_sq_eq_sheppard (a b c y : ℂ) (m : ℕ)
    (hac : (ascPochhammer ℂ m).eval (a + c) ≠ 0)
    (hb : (ascPochhammer ℂ m).eval (1 - b - (m : ℂ) + Complex.I * y) ≠ 0) :
    (ascPochhammer ℂ m).eval (b - Complex.I * y) *
        Hypergeometric.terminatingGeneralized m
          ![-(m : ℂ), a + Complex.I * y, c + Complex.I * y]
          ![a + c, 1 - b - (m : ℂ) + Complex.I * y] 1 =
      (continuousDualHahnPoly a b c m).eval (y ^ 2) / (ascPochhammer ℂ m).eval (a + c) := by
  rw [eq_div_iff hac, eval_continuousDualHahnPoly_sq_eq_sum_pochhammer,
    Hypergeometric.terminatingGeneralized_def, mul_sum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit_ac := ascPochhammer_eval_add_split (a + c) hkm
  have hack : (ascPochhammer ℂ k).eval (a + c) ≠ 0 := left_ne_zero_of_mul (hsplit_ac.symm ▸ hac)
  have hbk : (ascPochhammer ℂ k).eval (1 - b - (m : ℂ) + Complex.I * y) ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero_of_le hkm hb
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have href := ascPochhammer_eval_one_sub_sub_nat_mul hkm (b - Complex.I * y)
  rw [show 1 - (b - Complex.I * y) - (m : ℂ) = 1 - b - (m : ℂ) + Complex.I * y by ring] at href
  have hbm : (ascPochhammer ℂ m).eval (b - Complex.I * y) =
      (-1 : ℂ) ^ k * ((ascPochhammer ℂ k).eval (1 - b - (m : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ (m - k)).eval (b - Complex.I * y)) := by
    rw [href, ← mul_assoc, ← mul_pow]; simp
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [TauCeti.ascPochhammer_eval_neg_natCast, ← hsplit_ac, hbm]
  have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp [hack, hbk, hkf]
  linear_combination
    ((m.choose k : ℂ) * (ascPochhammer ℂ (m - k)).eval (a + c + (k : ℂ)) *
      (ascPochhammer ℂ k).eval (a + Complex.I * y) *
      (ascPochhammer ℂ k).eval (c + Complex.I * y) *
      (ascPochhammer ℂ (m - k)).eval (b - Complex.I * y)) * hsq

/-! ### Section 5: Three-Term Recurrence Relation -/

/-- Base (`n = 0`) case of the three-term recurrence for `continuousDualHahnPoly`. -/
theorem continuousDualHahnPoly_three_term_zero (a b c : ℂ) :
    (X + C (a ^ 2)) * continuousDualHahnPoly a b c 0 =
      -continuousDualHahnPoly a b c 1 +
        C ((a + b) * (a + c)) * continuousDualHahnPoly a b c 0 := by
  rw [continuousDualHahnPoly_zero, continuousDualHahnPoly_one, mul_one, mul_one]
  simp only [map_mul, map_add, map_pow]; ring

private lemma cdh_three_term_coeff_eq (a b c : ℂ) (n k : ℕ) :
    (if k = 0 then (0 : ℂ) else cdhCoeff a b c (n + 1) (k - 1)) -
        (k : ℂ) * (2 * a + (k : ℂ)) * cdhCoeff a b c (n + 1) k =
      -cdhCoeff a b c (n + 2) k +
        (((n : ℂ) + 1 + a + b) * ((n : ℂ) + 1 + a + c) +
            ((n : ℂ) + 1) * ((n : ℂ) + b + c)) * cdhCoeff a b c (n + 1) k -
        (((n : ℂ) + a + b) * ((n : ℂ) + a + c) * ((n : ℂ) + 1) * ((n : ℂ) + b + c)) *
          cdhCoeff a b c n k := by
  cases k with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, cdhCoeff, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, Nat.sub_zero, add_zero, mul_one, one_mul, ascPochhammer_succ_eval,
      Nat.cast_add]; ring
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hgt : n + 2 < j + 1
    · rw [cdhCoeff_of_gt a b c (show n + 1 < j by omega),
        cdhCoeff_of_gt a b c (show n + 1 < j + 1 by omega), cdhCoeff_of_gt a b c hgt,
        cdhCoeff_of_gt a b c (show n < j + 1 by omega)]; ring
    · by_cases heq2 : j + 1 = n + 2
      · have hj : j = n + 1 := by omega
        subst hj
        rw [cdhCoeff_of_gt a b c (show n + 1 < n + 2 by omega),
          cdhCoeff_of_gt a b c (show n < n + 2 by omega)]
        simp [cdhCoeff, pow_succ]
      · by_cases heq1 : j + 1 = n + 1
        · have hj : j = n := by omega
          rw [hj, cdhCoeff_of_gt a b c (show n < n + 1 by omega)]
          have hc1 : ((n + 1).choose n : ℂ) = (n : ℂ) + 1 := by
            rw [Nat.choose_succ_self_right]; push_cast; ring
          have hc2 : ((n + 2).choose (n + 1) : ℂ) = (n : ℂ) + 2 := by
            rw [Nat.choose_succ_self_right]; push_cast; ring
          simp only [cdhCoeff, hc1, hc2, Nat.choose_self, Nat.cast_one, Nat.sub_self,
            show n + 1 - n = 1 by omega, show n + 2 - (n + 1) = 1 by omega,
            ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, pow_succ, Nat.cast_add,
            mul_one, one_mul]; ring
        · have hle : j + 1 ≤ n := by omega
          set p : ℕ := n - (j + 1) with hp_def
          have hn_eq : n = j + 1 + p := by omega
          have hsub0 : n - (j + 1) = p := rfl
          have hsub1 : n + 1 - (j + 1) = p + 1 := by omega
          have hsub2 : n + 2 - (j + 1) = p + 2 := by omega
          have hsub_prev : n + 1 - j = p + 2 := by omega
          have hbin_prev : ((n + 2 : ℕ) : ℂ) * ((n + 1).choose j : ℂ) =
              ((j + 1 : ℕ) : ℂ) * ((n + 2).choose (j + 1) : ℂ) := by
            have h := Nat.add_one_mul_choose_eq (n + 1) j
            exact_mod_cast
              (by linarith : (n + 2) * (n + 1).choose j = (j + 1) * (n + 2).choose (j + 1))
          have hbin1 : ((n + 2 : ℕ) : ℂ) * ((n + 1).choose (j + 1) : ℂ) =
              ((p + 2 : ℕ) : ℂ) * ((n + 2).choose (j + 1) : ℂ) := by
            have h3 := Nat.choose_symm (show j + 1 ≤ n + 2 by omega)
            have h4 := Nat.choose_symm (show j + 1 ≤ n + 1 by omega)
            have h6 := Nat.add_one_mul_choose_eq (n + 1) (p + 1)
            rw [hsub2] at h3; rw [hsub1] at h4
            exact_mod_cast (by rw [← h3, ← h4]; linarith :
              (n + 2) * (n + 1).choose (j + 1) = (p + 2) * (n + 2).choose (j + 1))
          have hbin0 : ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * (n.choose (j + 1) : ℂ) =
              ((p + 1 : ℕ) : ℂ) * ((p + 2 : ℕ) : ℂ) * ((n + 2).choose (j + 1) : ℂ) := by
            have h3 := Nat.choose_symm (show j + 1 ≤ n + 1 by omega)
            have h4 := Nat.choose_symm hle
            have h6 := Nat.add_one_mul_choose_eq n p
            rw [hsub1] at h3
            have h1c : ((n + 1 : ℕ) : ℂ) * (n.choose (j + 1) : ℂ) =
                ((p + 1 : ℕ) : ℂ) * ((n + 1).choose (j + 1) : ℂ) := by
              exact_mod_cast (by rw [← h3, ← h4, ← hsub0]; linarith :
                (n + 1) * n.choose (j + 1) = (p + 1) * (n + 1).choose (j + 1))
            linear_combination ((n + 2 : ℕ) : ℂ) * h1c + ((p + 1 : ℕ) : ℂ) * hbin1
          have hpoch1 : ∀ u : ℂ, (ascPochhammer ℂ (p + 1)).eval (u + ((j + 1 : ℕ) : ℂ)) =
              ((n : ℂ) + u) * (ascPochhammer ℂ p).eval (u + ((j + 1 : ℕ) : ℂ)) := fun u ↦ by
            rw [ascPochhammer_succ_eval,
              show u + ((j + 1 : ℕ) : ℂ) + (p : ℂ) = (n : ℂ) + u by rw [hn_eq]; push_cast; ring]
            ring
          have hpoch2 : ∀ u : ℂ, (ascPochhammer ℂ (p + 2)).eval (u + ((j + 1 : ℕ) : ℂ)) =
              ((n : ℂ) + 1 + u) * ((n : ℂ) + u) *
                (ascPochhammer ℂ p).eval (u + ((j + 1 : ℕ) : ℂ)) := fun u ↦ by
            rw [ascPochhammer_succ_eval, hpoch1 u,
              show u + ((j + 1 : ℕ) : ℂ) + ((p + 1 : ℕ) : ℂ) = (n : ℂ) + 1 + u by
                rw [hn_eq]; push_cast; ring]; ring
          have hpochp : ∀ u : ℂ, (ascPochhammer ℂ (p + 2)).eval (u + (j : ℂ)) =
              (u + (j : ℂ)) * ((n : ℂ) + u) *
                (ascPochhammer ℂ p).eval (u + ((j + 1 : ℕ) : ℂ)) := fun u ↦ by
            rw [TauCeti.ascPochhammer_succ_eval_left (p + 1),
              show u + (j : ℂ) + 1 = u + ((j + 1 : ℕ) : ℂ) by push_cast; ring, hpoch1 u]; ring
          have hden : ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
              (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1)))
          apply mul_left_cancel₀ hden
          simp only [cdhCoeff, hsub0, hsub1, hsub2, hsub_prev, hpoch1, hpoch2, hpochp]
          have hn_cast : (n : ℂ) = (j : ℂ) + 1 + (p : ℂ) := by rw [hn_eq]; push_cast; ring
          have hpoly :
              ((n + 1 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * (a + b + (j : ℂ)) * (a + c + (j : ℂ)) -
                ((n + 1 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * (2 * a + ((j + 1 : ℕ) : ℂ)) *
                  ((p + 2 : ℕ) : ℂ) * (-1 : ℂ) +
                ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) *
                  (((n : ℂ) + 1 + a + b) * ((n : ℂ) + 1 + a + c)) * (-1 : ℂ) -
                ((n + 1 : ℕ) : ℂ) *
                  (((n : ℂ) + 1 + a + b) * ((n : ℂ) + 1 + a + c) +
                    ((n : ℂ) + 1) * ((n : ℂ) + b + c)) * ((p + 2 : ℕ) : ℂ) * (-1 : ℂ) +
                (((n : ℂ) + 1) * ((n : ℂ) + b + c)) *
                  ((p + 1 : ℕ) : ℂ) * ((p + 2 : ℕ) : ℂ) * (-1 : ℂ) = 0 := by
            push_cast; rw [hn_cast]; ring
          set Pb := (ascPochhammer ℂ p).eval (a + b + ((j + 1 : ℕ) : ℂ))
          set Pc := (ascPochhammer ℂ p).eval (a + c + ((j + 1 : ℕ) : ℂ))
          rw [pow_succ (-1 : ℂ) j]
          linear_combination
            ((n + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ j * (a + b + (j : ℂ)) * (a + c + (j : ℂ)) *
              ((n : ℂ) + a + b) * ((n : ℂ) + a + c) * Pb * Pc * hbin_prev +
            (-((n + 1 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * (2 * a + ((j + 1 : ℕ) : ℂ)) -
              ((n + 1 : ℕ) : ℂ) * (((n : ℂ) + 1 + a + b) * ((n : ℂ) + 1 + a + c) +
                ((n : ℂ) + 1) * ((n : ℂ) + b + c))) *
              (-1 : ℂ) ^ j * (-1 : ℂ) * ((n : ℂ) + a + b) * ((n : ℂ) + a + c) * Pb * Pc * hbin1 +
            (((n : ℂ) + a + b) * ((n : ℂ) + a + c) * ((n : ℂ) + 1) * ((n : ℂ) + b + c) *
              (-1 : ℂ) ^ j * (-1 : ℂ) * Pb * Pc) * hbin0 +
            ((n + 2).choose (j + 1) : ℂ) * (-1 : ℂ) ^ j *
              ((n : ℂ) + a + b) * ((n : ℂ) + a + c) * Pb * Pc * hpoly

/-- **Three-term recurrence relation** for `continuousDualHahnPoly` in `ℂ[X]`, valid unconditionally
for all complex parameters `a b c : ℂ` and all `n : ℕ`. -/
theorem continuousDualHahnPoly_three_term (a b c : ℂ) (n : ℕ) :
    (X + C (a ^ 2)) * continuousDualHahnPoly a b c (n + 1) =
      -continuousDualHahnPoly a b c (n + 2) +
        C (((n : ℂ) + 1 + a + b) * ((n : ℂ) + 1 + a + c) +
            ((n : ℂ) + 1) * ((n : ℂ) + b + c)) *
          continuousDualHahnPoly a b c (n + 1) -
        C (((n : ℂ) + a + b) * ((n : ℂ) + a + c) * ((n : ℂ) + 1) * ((n : ℂ) + b + c)) *
          continuousDualHahnPoly a b c n := by
  have hmul : ∀ k : ℕ, (X + C (a ^ 2)) * cdhBasis a k =
      cdhBasis a (k + 1) - C ((k : ℂ) * (2 * a + (k : ℂ))) * cdhBasis a k := fun k ↦ by
    rw [cdhBasis_succ]
    have hX : X + C (a ^ 2) = (X + C ((a + (k : ℂ)) ^ 2)) - C ((k : ℂ) * (2 * a + (k : ℂ))) := by
      simp only [map_mul, map_add, map_pow, map_ofNat]; ring
    rw [hX]; ring
  have hL : (X + C (a ^ 2)) * continuousDualHahnPoly a b c (n + 1) =
      ∑ k ∈ range (n + 3),
        C ((if k = 0 then (0 : ℂ) else cdhCoeff a b c (n + 1) (k - 1)) -
            (k : ℂ) * (2 * a + (k : ℂ)) * cdhCoeff a b c (n + 1) k) * cdhBasis a k := by
    rw [continuousDualHahnPoly_eq_sum_cdhBasis, mul_sum]
    have hsplit : ∑ k ∈ range (n + 2),
        (X + C (a ^ 2)) * (C (cdhCoeff a b c (n + 1) k) * cdhBasis a k) =
        (∑ k ∈ range (n + 2), C (cdhCoeff a b c (n + 1) k) * cdhBasis a (k + 1)) -
        ∑ k ∈ range (n + 2),
          C ((k : ℂ) * (2 * a + (k : ℂ)) * cdhCoeff a b c (n + 1) k) * cdhBasis a k := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by rw [mul_left_comm, hmul k]; simp only [map_mul]; ring
    have hshift : ∑ k ∈ range (n + 2), C (cdhCoeff a b c (n + 1) k) * cdhBasis a (k + 1) =
        ∑ k ∈ range (n + 3),
          C (if k = 0 then (0 : ℂ) else cdhCoeff a b c (n + 1) (k - 1)) * cdhBasis a k := by
      rw [sum_range_succ' (fun k ↦
        C (if k = 0 then (0 : ℂ) else cdhCoeff a b c (n + 1) (k - 1)) * cdhBasis a k) (n + 2)]
      simp
    have hext : ∑ k ∈ range (n + 2),
          C ((k : ℂ) * (2 * a + (k : ℂ)) * cdhCoeff a b c (n + 1) k) * cdhBasis a k =
        ∑ k ∈ range (n + 3),
          C ((k : ℂ) * (2 * a + (k : ℂ)) * cdhCoeff a b c (n + 1) k) * cdhBasis a k := by
      symm; rw [sum_range_succ, cdhCoeff_of_gt a b c (show n + 1 < n + 2 by omega)]; simp
    rw [hsplit, hshift, hext, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [map_sub]; ring
  have hR : -continuousDualHahnPoly a b c (n + 2) +
        C (((n : ℂ) + 1 + a + b) * ((n : ℂ) + 1 + a + c) +
            ((n : ℂ) + 1) * ((n : ℂ) + b + c)) *
          continuousDualHahnPoly a b c (n + 1) -
        C (((n : ℂ) + a + b) * ((n : ℂ) + a + c) * ((n : ℂ) + 1) * ((n : ℂ) + b + c)) *
          continuousDualHahnPoly a b c n =
      ∑ k ∈ range (n + 3),
        C (-cdhCoeff a b c (n + 2) k +
            (((n : ℂ) + 1 + a + b) * ((n : ℂ) + 1 + a + c) +
                ((n : ℂ) + 1) * ((n : ℂ) + b + c)) * cdhCoeff a b c (n + 1) k -
            (((n : ℂ) + a + b) * ((n : ℂ) + a + c) * ((n : ℂ) + 1) * ((n : ℂ) + b + c)) *
              cdhCoeff a b c n k) * cdhBasis a k := by
    have hs1 : continuousDualHahnPoly a b c (n + 1) =
        ∑ k ∈ range (n + 3), C (cdhCoeff a b c (n + 1) k) * cdhBasis a k := by
      rw [continuousDualHahnPoly_eq_sum_cdhBasis]; symm
      rw [sum_range_succ, cdhCoeff_of_gt a b c (show n + 1 < n + 2 by omega)]; simp
    have hs0 : continuousDualHahnPoly a b c n =
        ∑ k ∈ range (n + 3), C (cdhCoeff a b c n k) * cdhBasis a k := by
      rw [continuousDualHahnPoly_eq_sum_cdhBasis]; symm
      rw [sum_range_succ, sum_range_succ, cdhCoeff_of_gt a b c (show n < n + 1 by omega),
        cdhCoeff_of_gt a b c (show n < n + 2 by omega)]; simp
    rw [continuousDualHahnPoly_eq_sum_cdhBasis (n := n + 2), hs1, hs0, mul_sum, mul_sum,
      ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by simp only [map_sub, map_add, map_neg, map_mul]; ring
  rw [hL, hR]
  exact sum_congr rfl fun k _ ↦ by rw [cdh_three_term_coeff_eq a b c n k]

/-! ### Section 6: Second-Order Difference Equation -/

/-- Forward shift coefficient `A(y) = (a - i y)(b - i y)(c - i y) / (2 i y (2 i y - 1))`
in the second-order difference equation for `continuousDualHahnPoly`. -/
noncomputable def continuousDualHahnDiffA (a b c y : ℂ) : ℂ :=
  (a - Complex.I * y) * (b - Complex.I * y) * (c - Complex.I * y) /
    (2 * Complex.I * y * (2 * Complex.I * y - 1))

/-- Definitional expansion of `Polynomial.continuousDualHahnDiffA`. -/
theorem continuousDualHahnDiffA_def (a b c y : ℂ) :
    continuousDualHahnDiffA a b c y =
      (a - Complex.I * y) * (b - Complex.I * y) * (c - Complex.I * y) /
        (2 * Complex.I * y * (2 * Complex.I * y - 1)) := rfl

/-- Backward shift coefficient `B(y) = (a + i y)(b + i y)(c + i y) / (2 i y (2 i y + 1))`
in the second-order difference equation for `continuousDualHahnPoly`. -/
noncomputable def continuousDualHahnDiffB (a b c y : ℂ) : ℂ :=
  (a + Complex.I * y) * (b + Complex.I * y) * (c + Complex.I * y) /
    (2 * Complex.I * y * (2 * Complex.I * y + 1))

/-- Definitional expansion of `Polynomial.continuousDualHahnDiffB`. -/
theorem continuousDualHahnDiffB_def (a b c y : ℂ) :
    continuousDualHahnDiffB a b c y =
      (a + Complex.I * y) * (b + Complex.I * y) * (c + Complex.I * y) /
        (2 * Complex.I * y * (2 * Complex.I * y + 1)) := rfl

private lemma cdh_diff_op_basis (a b c y : ℂ) (k : ℕ)
    (h0 : 2 * Complex.I * y ≠ 0) (hm : 2 * Complex.I * y - 1 ≠ 0)
    (hp : 2 * Complex.I * y + 1 ≠ 0) :
    continuousDualHahnDiffA a b c y *
        ((cdhBasis a (k + 1)).eval ((y + Complex.I) ^ 2) - (cdhBasis a (k + 1)).eval (y ^ 2)) +
      continuousDualHahnDiffB a b c y *
        ((cdhBasis a (k + 1)).eval ((y - Complex.I) ^ 2) - (cdhBasis a (k + 1)).eval (y ^ 2)) =
      ((k + 1 : ℕ) : ℂ) * (cdhBasis a (k + 1)).eval (y ^ 2) -
        ((k + 1 : ℕ) : ℂ) * (a + b + (k : ℂ)) * (a + c + (k : ℂ)) *
          (cdhBasis a k).eval (y ^ 2) := by
  set z : ℂ := Complex.I * y with hz_def
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hzp : Complex.I * (y + Complex.I) = z - 1 := by rw [mul_add, hI2, hz_def]; ring
  have hzm : Complex.I * (y - Complex.I) = z + 1 := by rw [mul_sub, hI2, hz_def]; ring
  have hφ_shift_p : (a - z) * ((cdhBasis a (k + 1)).eval ((y + Complex.I) ^ 2) -
      (cdhBasis a (k + 1)).eval (y ^ 2)) =
      ((k + 1 : ℕ) : ℂ) * (2 * z - 1) * (a - z + (k : ℂ)) * (cdhBasis a k).eval (y ^ 2) := by
    rw [eval_cdhBasis_sq, eval_cdhBasis_sq, eval_cdhBasis_sq, hzp, ← hz_def,
      show a + (z - 1) = a + z - 1 by ring, show a - (z - 1) = a - z + 1 by ring,
      TauCeti.ascPochhammer_succ_eval_left k (a + z - 1),
      show a + z - 1 + 1 = a + z by ring]
    have h1 : (a - z) * (ascPochhammer ℂ (k + 1)).eval (a - z + 1) =
        (ascPochhammer ℂ k).eval (a - z) * (a - z + (k : ℂ)) * (a - z + ((k : ℂ) + 1)) := by
      rw [← TauCeti.ascPochhammer_succ_eval_left (k + 1) (a - z),
        ascPochhammer_succ_eval (k + 1), ascPochhammer_succ_eval k]; push_cast; ring
    rw [ascPochhammer_succ_eval k (a + z), ascPochhammer_succ_eval k (a - z)]; push_cast
    linear_combination ((a + z - 1) * (ascPochhammer ℂ k).eval (a + z)) * h1
  have hφ_shift_m : (a + z) * ((cdhBasis a (k + 1)).eval ((y - Complex.I) ^ 2) -
      (cdhBasis a (k + 1)).eval (y ^ 2)) =
      -((k + 1 : ℕ) : ℂ) * (2 * z + 1) * (a + z + (k : ℂ)) * (cdhBasis a k).eval (y ^ 2) := by
    rw [eval_cdhBasis_sq, eval_cdhBasis_sq, eval_cdhBasis_sq, hzm, ← hz_def,
      show a + (z + 1) = a + z + 1 by ring, show a - (z + 1) = a - z - 1 by ring,
      TauCeti.ascPochhammer_succ_eval_left k (a - z - 1),
      show a - z - 1 + 1 = a - z by ring]
    have h1 : (a + z) * (ascPochhammer ℂ (k + 1)).eval (a + z + 1) =
        (ascPochhammer ℂ k).eval (a + z) * (a + z + (k : ℂ)) * (a + z + ((k : ℂ) + 1)) := by
      rw [← TauCeti.ascPochhammer_succ_eval_left (k + 1) (a + z),
        ascPochhammer_succ_eval (k + 1), ascPochhammer_succ_eval k]; push_cast; ring
    rw [ascPochhammer_succ_eval k (a + z), ascPochhammer_succ_eval k (a - z)]; push_cast
    linear_combination ((a - z - 1) * (ascPochhammer ℂ k).eval (a - z)) * h1
  have hφ_ratio : (cdhBasis a (k + 1)).eval (y ^ 2) =
      (a + z + (k : ℂ)) * (a - z + (k : ℂ)) * (cdhBasis a k).eval (y ^ 2) := by
    rw [eval_cdhBasis_sq, eval_cdhBasis_sq, ← hz_def, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]; ring
  have h2z0 : 2 * z ≠ 0 := by simpa [hz_def, mul_assoc] using h0
  have h2zm : 2 * z - 1 ≠ 0 := by simpa [hz_def, mul_assoc] using hm
  have h2zp : 2 * z + 1 ≠ 0 := by simpa [hz_def, mul_assoc] using hp
  rw [continuousDualHahnDiffA_def, continuousDualHahnDiffB_def]
  simp only [show 2 * Complex.I * y = 2 * z by rw [hz_def]; ring, ← hz_def]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hA : (a - z) * (b - z) * (c - z) *
      ((cdhBasis a (k + 1)).eval ((y + Complex.I) ^ 2) - (cdhBasis a (k + 1)).eval (y ^ 2)) =
      ((b - z) * (c - z) * ((k + 1 : ℕ) : ℂ) * (a - z + (k : ℂ)) *
        (cdhBasis a k).eval (y ^ 2)) * (2 * z - 1) := by
    linear_combination (b - z) * (c - z) * hφ_shift_p
  have hB : (a + z) * (b + z) * (c + z) *
      ((cdhBasis a (k + 1)).eval ((y - Complex.I) ^ 2) - (cdhBasis a (k + 1)).eval (y ^ 2)) =
      (-(b + z) * (c + z) * ((k + 1 : ℕ) : ℂ) * (a + z + (k : ℂ)) *
        (cdhBasis a k).eval (y ^ 2)) * (2 * z + 1) := by
    linear_combination (b + z) * (c + z) * hφ_shift_m
  rw [hA, hB, mul_div_mul_right _ _ h2zm, mul_div_mul_right _ _ h2zp, ← add_div,
    div_eq_iff h2z0, hφ_ratio]; push_cast; ring

private lemma cdh_diff_bidiag_coeff (a b c : ℂ) {n k : ℕ} (hk : k < n) :
    cdhCoeff a b c n k * (k : ℂ) +
        cdhCoeff a b c n (k + 1) * (-((k + 1 : ℕ) : ℂ) * (a + b + (k : ℂ)) * (a + c + (k : ℂ))) =
      cdhCoeff a b c n k * (n : ℂ) := by
  have hch : ((k + 1 : ℕ) : ℂ) * (n.choose (k + 1) : ℂ) =
      ((n - k : ℕ) : ℂ) * (n.choose k : ℂ) := by
    have h1 := Nat.choose_succ_right_eq n k
    exact_mod_cast (by linarith : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hp : ∀ u : ℂ, (ascPochhammer ℂ (n - k)).eval (u + (k : ℂ)) =
      (u + (k : ℂ)) * (ascPochhammer ℂ (n - (k + 1))).eval (u + ((k + 1 : ℕ) : ℂ)) := fun u ↦ by
    rw [hsub, TauCeti.ascPochhammer_succ_eval_left]; congr 2; push_cast; ring
  simp only [cdhCoeff, hp (a + b), hp (a + c), pow_succ]
  have hnk : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := Nat.cast_sub (le_of_lt hk)
  linear_combination
    ((-1 : ℂ) ^ k * (a + b + (k : ℂ)) * (a + c + (k : ℂ)) *
      (ascPochhammer ℂ (n - (k + 1))).eval (a + b + ((k + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ (n - (k + 1))).eval (a + c + ((k + 1 : ℕ) : ℂ))) * hch +
    ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (a + b + (k : ℂ)) * (a + c + (k : ℂ)) *
      (ascPochhammer ℂ (n - (k + 1))).eval (a + b + ((k + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ (n - (k + 1))).eval (a + c + ((k + 1 : ℕ) : ℂ))) * hnk

/-- **Second-order difference equation** for `continuousDualHahnPoly` (Koekoek–Lesky–Swarttouw
(9.3.5)): whenever `2 i y`, `2 i y - 1`, and `2 i y + 1` are nonzero,
`A(y) * (S_n((y + i)^2) - S_n(y^2)) + B(y) * (S_n((y - i)^2) - S_n(y^2)) = n * S_n(y^2)`. -/
theorem continuousDualHahnPoly_diff_eq (a b c y : ℂ) (n : ℕ)
    (h0 : 2 * Complex.I * y ≠ 0) (hm : 2 * Complex.I * y - 1 ≠ 0)
    (hp : 2 * Complex.I * y + 1 ≠ 0) :
    continuousDualHahnDiffA a b c y *
        ((continuousDualHahnPoly a b c n).eval ((y + Complex.I) ^ 2) -
          (continuousDualHahnPoly a b c n).eval (y ^ 2)) +
      continuousDualHahnDiffB a b c y *
        ((continuousDualHahnPoly a b c n).eval ((y - Complex.I) ^ 2) -
          (continuousDualHahnPoly a b c n).eval (y ^ 2)) =
      (n : ℂ) * (continuousDualHahnPoly a b c n).eval (y ^ 2) := by
  let L : ℂ[X] →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦
        continuousDualHahnDiffA a b c y * (P.eval ((y + Complex.I) ^ 2) - P.eval (y ^ 2)) +
          continuousDualHahnDiffB a b c y * (P.eval ((y - Complex.I) ^ 2) - P.eval (y ^ 2))
      map_add' := fun P Q ↦ by simp only [eval_add]; ring
      map_smul' := fun r P ↦ by simp only [eval_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have hS : continuousDualHahnPoly a b c n =
      ∑ k ∈ range (n + 1), cdhCoeff a b c n k • cdhBasis a k := by
    rw [continuousDualHahnPoly_eq_sum_cdhBasis]; exact sum_congr rfl fun k _ ↦ C_mul' _ _
  change L (continuousDualHahnPoly a b c n) =
    (n : ℂ) * (continuousDualHahnPoly a b c n).eval (y ^ 2)
  rw [hS, map_sum]; simp_rw [map_smul, smul_eq_mul]
  rw [sum_range_succ' (fun k ↦ cdhCoeff a b c n k * L (cdhBasis a k)) n]
  have hL0 : L (cdhBasis a 0) = 0 := by simp [L, cdhBasis_zero]
  rw [hL0, mul_zero, add_zero]
  have htail : ∑ k ∈ range n, cdhCoeff a b c n (k + 1) * L (cdhBasis a (k + 1)) =
      (∑ k ∈ range n,
        cdhCoeff a b c n (k + 1) * ((k + 1 : ℕ) : ℂ) * (cdhBasis a (k + 1)).eval (y ^ 2)) +
      ∑ k ∈ range n,
        cdhCoeff a b c n (k + 1) *
          (-((k + 1 : ℕ) : ℂ) * (a + b + (k : ℂ)) * (a + c + (k : ℂ))) *
          (cdhBasis a k).eval (y ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk : L (cdhBasis a (k + 1)) =
        ((k + 1 : ℕ) : ℂ) * (cdhBasis a (k + 1)).eval (y ^ 2) -
          ((k + 1 : ℕ) : ℂ) * (a + b + (k : ℂ)) * (a + c + (k : ℂ)) *
            (cdhBasis a k).eval (y ^ 2) := cdh_diff_op_basis a b c y k h0 hm hp
    rw [hk]; ring
  have hdiag : ∑ k ∈ range n,
        cdhCoeff a b c n (k + 1) * ((k + 1 : ℕ) : ℂ) * (cdhBasis a (k + 1)).eval (y ^ 2) =
      (∑ k ∈ range n, cdhCoeff a b c n k * (k : ℂ) * (cdhBasis a k).eval (y ^ 2)) +
        cdhCoeff a b c n n * (n : ℂ) * (cdhBasis a n).eval (y ^ 2) := by
    have h1 := sum_range_succ'
      (fun k ↦ cdhCoeff a b c n k * (k : ℂ) * (cdhBasis a k).eval (y ^ 2)) n
    have h2 := sum_range_succ
      (fun k ↦ cdhCoeff a b c n k * (k : ℂ) * (cdhBasis a k).eval (y ^ 2)) n
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h1
    rw [← h1, h2]
  have hcomb : ∑ k ∈ range n,
        (cdhCoeff a b c n k * (k : ℂ) * (cdhBasis a k).eval (y ^ 2) +
          cdhCoeff a b c n (k + 1) *
            (-((k + 1 : ℕ) : ℂ) * (a + b + (k : ℂ)) * (a + c + (k : ℂ))) *
            (cdhBasis a k).eval (y ^ 2)) =
      ∑ k ∈ range n, cdhCoeff a b c n k * (n : ℂ) * (cdhBasis a k).eval (y ^ 2) :=
    sum_congr rfl fun k hk ↦ by rw [← add_mul, cdh_diff_bidiag_coeff a b c (mem_range.mp hk)]
  rw [htail, hdiag, add_right_comm, ← sum_add_distrib, hcomb,
    ← sum_range_succ (fun k ↦ cdhCoeff a b c n k * (n : ℂ) * (cdhBasis a k).eval (y ^ 2)) n,
    ← coe_evalRingHom, map_sum, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [coe_evalRingHom, eval_smul, smul_eq_mul]; ring

/-! ### Section 7: Generating Function -/

private lemma neg_one_pow_mul_ringChoose_neg_complex (w : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-w) n = (ascPochhammer ℂ n).eval w / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℂ) ^ n * Ring.choose (-w) n * (n ! : ℂ) = (ascPochhammer ℂ n).eval w :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-w) (n + 1) =
        Ring.choose (-w) n * (-w - (n : ℂ)) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-w) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (w + (n : ℂ)) * hprev

private lemma ringChoose_add_sub_one_eq_ascPochhammer_div (w : ℂ) (n : ℕ) :
    Ring.choose (w + (n : ℂ) - 1) n = (ascPochhammer ℂ n).eval w / (n ! : ℂ) := by
  rw [← neg_one_pow_mul_ringChoose_neg_complex, Ring.choose_neg, Units.smul_def, zsmul_eq_mul,
    Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow]
  have h : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
  rw [h, one_pow, one_mul]

private lemma hasSum_one_sub_cpow_neg (w : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval w / (n ! : ℂ) * t ^ n) ((1 - t) ^ (-w)) := by
  have ht_ball : t ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr ht
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero w).hasSum ht_ball
  rw [zero_add] at h; rw [Complex.cpow_neg, ← one_div]
  exact h.congr_fun fun n ↦ by
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ringChoose_add_sub_one_eq_ascPochhammer_div]

private lemma summable_norm_ordinaryHypergeometric_complex (a b c : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n * t ^ n‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c
  have hmem : t ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr ht)
  exact ((ordinaryHypergeometricSeries ℂ a b c).summable_norm_apply hmem).congr fun n ↦ by
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma summable_norm_ascPochhammer_div_factorial_complex (w : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval w / (n ! : ℂ) * t ^ n‖) :=
  (summable_norm_ordinaryHypergeometric_complex w 1 1 ht).congr fun n ↦ by
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]; congr 1; field_simp [hn]

private lemma choose_eq_factorial_mul_inv_complex {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℂ) = (n ! : ℂ) * ((k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹) := by
  have hcast : ((n.choose k * k ! * (n - k)! : ℕ) : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hcast
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [← hcast]; field_simp [hk, hnk]

/-- **Generating function** for `continuousDualHahnPoly` (Koekoek–Lesky–Swarttouw (9.3.11)):
for all `a b c y t : ℂ` with `‖t‖ < 1` and `a + b + k ≠ 0` for all `k : ℕ`,
`∑' n, S_n(y^2; a, b, c) / ((a + b)_n * n!) * t^n =`
`(1 - t) ^ (-c + i y) * ₂F₁(a + i y, b + i y; a + b; t)`. -/
theorem hasSum_continuousDualHahnPoly_genFun (a b c y t : ℂ)
    (ht : ‖t‖ < 1) (hab : ∀ k : ℕ, a + b + (k : ℂ) ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (continuousDualHahnPoly a b c n).eval (y ^ 2) /
          ((ascPochhammer ℂ n).eval (a + b) * (n ! : ℂ)) * t ^ n)
      ((1 - t) ^ (-c + Complex.I * y) *
        ordinaryHypergeometric (a + Complex.I * y) (b + Complex.I * y) (a + b) t) := by
  let f : ℕ → ℂ := fun j ↦ (ascPochhammer ℂ j).eval (c - Complex.I * y) / (j ! : ℂ) * t ^ j
  let g : ℕ → ℂ := fun k ↦
    ordinaryHypergeometricCoefficient (a + Complex.I * y) (b + Complex.I * y) (a + b) k * t ^ k
  have hf_sum : HasSum f ((1 - t) ^ (-c + Complex.I * y)) := by
    simpa only [f, show -(c - Complex.I * y) = -c + Complex.I * y by ring] using
      hasSum_one_sub_cpow_neg (c - Complex.I * y) ht
  have hg_sum : HasSum g
      (ordinaryHypergeometric (a + Complex.I * y) (b + Complex.I * y) (a + b) t) :=
    hasSum_ordinaryHypergeometric (a + Complex.I * y) (b + Complex.I * y) (a + b) ht
  have hf_norm : Summable (fun j ↦ ‖f j‖) :=
    summable_norm_ascPochhammer_div_factorial_complex (c - Complex.I * y) ht
  have hg_norm : Summable (fun k ↦ ‖g k‖) :=
    summable_norm_ordinaryHypergeometric_complex (a + Complex.I * y) (b + Complex.I * y) (a + b) ht
  have hprod : HasSum (fun n : ℕ ↦ ∑ k ∈ range (n + 1), g k * f (n - k))
      ((1 - t) ^ (-c + Complex.I * y) *
        ordinaryHypergeometric (a + Complex.I * y) (b + Complex.I * y) (a + b) t) := by
    rw [mul_comm, ← hg_sum.tsum_eq, ← hf_sum.tsum_eq]
    exact hasSum_sum_range_mul_of_summable_norm hg_norm hf_norm
  refine hprod.congr_fun fun n ↦ ?_
  have hab_ne : ∀ m : ℕ, (ascPochhammer ℂ m).eval (a + b) ≠ 0 := fun m ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hkc⟩; exact hab k (by linear_combination hkc)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← continuousDualHahnPoly_swap_bc a b c n, eval_continuousDualHahnPoly_sq_eq_sum_pochhammer,
    sum_div, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit := ascPochhammer_eval_add_split (a + b) hkn
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have habk : (ascPochhammer ℂ k).eval (a + b) ≠ 0 := hab_ne k
  have habnk : (ascPochhammer ℂ (n - k)).eval (a + b + (k : ℂ)) ≠ 0 :=
    right_ne_zero_of_mul (hsplit.symm ▸ hab_ne n)
  have htpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  simp only [f, g, ordinaryHypergeometricCoefficient]
  rw [choose_eq_factorial_mul_inv_complex hkn, ← hsplit, ← htpow]
  field_simp [hnf, hkf, hnkf, habk, habnk]

/-! ### Section 8: Concrete Non-Vacuity Witnesses -/

/-- Concrete degree-`1` non-vacuity witness: `S_1(X; 1, 1, 1) = 3 - X` has `natDegree` `1` and
satisfies the nonvanishing denominator condition `(1 + 1)_1 ≠ 0` for the `₃F₂(1)` bridge. -/
theorem continuousDualHahnPoly_witness_one :
    continuousDualHahnPoly 1 1 1 1 = C 3 - X ∧
      (continuousDualHahnPoly 1 1 1 1).natDegree = 1 ∧
      (ascPochhammer ℂ 1).eval (1 + 1) ≠ 0 := by
  refine ⟨?_, natDegree_continuousDualHahnPoly 1 1 1 1, ?_⟩
  · rw [continuousDualHahnPoly_one]; norm_num
  · simp only [ascPochhammer_one, eval_X]; norm_num

/-- Concrete degree-`2` non-vacuity witness: `S_2(X; 1, 1, 1) = X^2 - 13 X + 22` has `natDegree`
`2`, leading coefficient `1`, and satisfies `(1 + 1)_2 ≠ 0` for the `₃F₂(1)` bridge. -/
theorem continuousDualHahnPoly_witness_two :
    continuousDualHahnPoly 1 1 1 2 = X ^ 2 - C 13 * X + C 22 ∧
      (continuousDualHahnPoly 1 1 1 2).natDegree = 2 ∧
      (ascPochhammer ℂ 2).eval (1 + 1) ≠ 0 := by
  refine ⟨?_, natDegree_continuousDualHahnPoly 1 1 1 2, ?_⟩
  · have hrec := continuousDualHahnPoly_three_term 1 1 1 0
    rw [continuousDualHahnPoly_zero, continuousDualHahnPoly_one] at hrec
    norm_num at hrec; simp only [C_ofNat] at hrec ⊢; linear_combination hrec
  · rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num

end Polynomial
