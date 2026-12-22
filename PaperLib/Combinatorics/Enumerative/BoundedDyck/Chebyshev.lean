module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Reciprocal Rescaled Chebyshev Polynomials of the Second Kind

This module defines and develops the reciprocal rescaled Chebyshev polynomials of the second kind
`PaperLib.Polynomial.Chebyshev.recipS R n` over an arbitrary commutative ring `R`, defined
recursively by $H_0(X) = 1$, $H_1(X) = 1$, and $H_{n+2}(X) = H_{n+1}(X) - X H_n(X)$.

Over `ℝ` for $x > 0$, these polynomials satisfy
$H_n(x) = (\sqrt{x})^n S_n(1/\sqrt{x}) = (\sqrt{x})^n U_n(1/(2\sqrt{x}))$, where
`Polynomial.Chebyshev.S` and `Polynomial.Chebyshev.U` are Mathlib's rescaled and standard Chebyshev
polynomials of the second kind. Under the quadratic parameterization $x = p(1 - p)$, they satisfy
the Binet identity $(1 - 2p) H_n(p(1 - p)) = (1 - p)^{n+1} - p^{n+1}$, which implies strict
positivity on $[0, 1/4]$ as well as the Cassini and Wronskian derivative identities.

## Main definitions

- `PaperLib.Polynomial.Chebyshev.recipS`: the $n$-th reciprocal rescaled Chebyshev polynomial
  $H_n \in R[X]$.

## Main results

- `PaperLib.Polynomial.Chebyshev.recipS_def`, `PaperLib.Polynomial.Chebyshev.recipS_zero`,
  `PaperLib.Polynomial.Chebyshev.recipS_one`, `PaperLib.Polynomial.Chebyshev.recipS_add_two`,
  `PaperLib.Polynomial.Chebyshev.recipS_two`--`PaperLib.Polynomial.Chebyshev.recipS_six`:
  defining recurrence and low-degree formulas.
- `PaperLib.Polynomial.Chebyshev.recipS_eval_zero`,
  `PaperLib.Polynomial.Chebyshev.recipS_coeff_zero`,
  `PaperLib.Polynomial.Chebyshev.natDegree_recipS_le`,
  `PaperLib.Polynomial.Chebyshev.natDegree_recipS_two_mul`,
  `PaperLib.Polynomial.Chebyshev.natDegree_recipS_two_mul_add_one`,
  `PaperLib.Polynomial.Chebyshev.coeff_recipS`,
  `PaperLib.Polynomial.Chebyshev.recipS_eq_sum_choose`: constant term, degree bounds and
  equalities, and binomial sum.
- `PaperLib.Polynomial.Chebyshev.map_recipS`, `PaperLib.Polynomial.Chebyshev.aeval_recipS`,
  `PaperLib.Polynomial.Chebyshev.algebraMap_eval_recipS`: functoriality under ring homomorphisms
  and algebras.
- `PaperLib.Polynomial.Chebyshev.pow_mul_eval_recipS_eq_eval_S`,
  `PaperLib.Polynomial.Chebyshev.two_mul_pow_mul_eval_recipS_eq_eval_U`,
  `PaperLib.Polynomial.Chebyshev.eval_recipS_eq_real_sqrt_mul_U`: exact bridges to `S` and `U`.
- `PaperLib.Polynomial.Chebyshev.two_pow_mul_eval_recipS_of_four_mul_eq`,
  `PaperLib.Polynomial.Chebyshev.two_pow_mul_eval_recipS_quarter`,
  `PaperLib.Polynomial.Chebyshev.eval_recipS_quarter`: evaluation at $x = 1/4$ (and general
  `4 * x = 1`).
- `PaperLib.Polynomial.Chebyshev.one_sub_two_mul_mul_eval_recipS`,
  `PaperLib.Polynomial.Chebyshev.eval_recipS_mul_sub_pos`: Binet parameterization at
  $x = p(1 - p)$.
- `PaperLib.Polynomial.Chebyshev.eval_recipS_pos_of_mem_Icc`,
  `PaperLib.Polynomial.Chebyshev.eval_recipS_two_one`,
  `PaperLib.Polynomial.Chebyshev.exists_eval_recipS_zero_of_gt_quarter`,
  `PaperLib.Polynomial.Chebyshev.exists_eval_recipS_neg_of_gt_quarter`: positivity on $[0, 1/4]$
  and sharpness above $1/4$.
- `PaperLib.Polynomial.Chebyshev.recipS_sq_sub_mul_succ`,
  `PaperLib.Polynomial.Chebyshev.one_sub_four_mul_X_mul_recipS_wronskian`: Cassini identity and
  Wronskian derivative identity in $R[X]$.

## References

- N. G. de Bruijn, D. E. Knuth, S. O. Rice, *The Average Height of Planted Plane Trees*,
  Graph Theory and Computing, Academic Press, 1972.
- P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Math. 32 (1980), 125--161.
- C. Krattenthaler, *Permutations with restricted patterns and Dyck paths*,
  Adv. in Appl. Math. 27 (2001), 510--530.
- G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 1939.
* Ewa J. Infeld, *Counting Restricted Dyck Paths Through Random Walks*, arXiv:1510.05627 (2015)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Polynomial.Chebyshev

open _root_.Polynomial _root_.Polynomial.Chebyshev

section CommRing

variable (R : Type*) [CommRing R]

/-- The `n`-th reciprocal rescaled Chebyshev polynomial of the second kind over a commutative
ring `R`, given by `H₀ = H₁ = 1` and `H_{n+2} = H_{n+1} - X * H_n`. -/
noncomputable def recipS : ℕ → R[X]
  | 0 => 1
  | 1 => 1
  | n + 2 => recipS (n + 1) - X * recipS n

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.recipS`. -/
theorem recipS_def (n : ℕ) :
    recipS R n =
      match n with
      | 0 => 1
      | 1 => 1
      | k + 2 => recipS R (k + 1) - X * recipS R k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- The `0`-th reciprocal rescaled Chebyshev polynomial is `1`. -/
@[simp, grind =]
theorem recipS_zero : recipS R 0 = 1 := by
  rfl

/-- The `1`-st reciprocal rescaled Chebyshev polynomial is `1`. -/
@[simp, grind =]
theorem recipS_one : recipS R 1 = 1 := by
  rfl

/-- Three-term recurrence for `PaperLib.Polynomial.Chebyshev.recipS`. -/
@[simp, grind =]
theorem recipS_add_two (n : ℕ) : recipS R (n + 2) = recipS R (n + 1) - X * recipS R n := by
  rfl

/-- Explicit formula `recipS R 2 = 1 - X`. -/
theorem recipS_two : recipS R 2 = 1 - X := by
  simp

/-- Explicit formula `recipS R 3 = 1 - 2 * X`. -/
theorem recipS_three : recipS R 3 = 1 - 2 * X := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, recipS_add_two, recipS_two, recipS_one]
  ring

/-- Explicit formula `recipS R 4 = 1 - 3 * X + X ^ 2`. -/
theorem recipS_four : recipS R 4 = 1 - 3 * X + X ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, recipS_add_two, recipS_three, recipS_two]
  ring

/-- Explicit formula `recipS R 5 = 1 - 4 * X + 3 * X ^ 2`. -/
theorem recipS_five : recipS R 5 = 1 - 4 * X + 3 * X ^ 2 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, recipS_add_two, recipS_four, recipS_three]
  ring

/-- Explicit formula `recipS R 6 = 1 - 5 * X + 6 * X ^ 2 - X ^ 3`. -/
theorem recipS_six : recipS R 6 = 1 - 5 * X + 6 * X ^ 2 - X ^ 3 := by
  rw [show (6 : ℕ) = 4 + 2 by rfl, recipS_add_two, recipS_five, recipS_four]
  ring

/-- Evaluating `recipS R n` at `0` always yields `1`. -/
@[simp]
theorem recipS_eval_zero (n : ℕ) : (recipS R n).eval 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih2 => simp [ih2]

/-- The constant coefficient of `recipS R n` is `1`. -/
@[simp]
theorem recipS_coeff_zero (n : ℕ) : (recipS R n).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, recipS_eval_zero]

/-- Degree upper bound `(recipS R n).natDegree ≤ n / 2`. -/
theorem natDegree_recipS_le (n : ℕ) : (recipS R n).natDegree ≤ n / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [recipS_add_two]
    refine (natDegree_sub_le _ _).trans (max_le (ih2.trans (by omega)) ?_)
    refine (natDegree_mul_le.trans (add_le_add natDegree_X_le ih1)).trans ?_
    omega

/-- Coefficient formula `(recipS R n).coeff k = (-1)^k * ((n - k).choose k : R)`. -/
theorem coeff_recipS (n k : ℕ) :
    (recipS R n).coeff k = (-1 : R) ^ k * (Nat.choose (n - k) k : R) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [coeff_one, Nat.choose_eq_zero_of_lt (Nat.succ_pos k)]
  | one =>
    cases k with
    | zero => simp
    | succ k => simp [coeff_one]
  | more n ih1 ih2 =>
    cases k with
    | zero => simp
    | succ k =>
      rw [recipS_add_two, coeff_sub, coeff_X_mul, ih2 (k + 1), ih1 k]
      by_cases hkn : k ≤ n
      · have hsub : n + 2 - (k + 1) = (n - k) + 1 := by omega
        have h1 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, Nat.choose_succ_succ (n - k) k, h1]
        push_cast
        rw [pow_succ]
        ring
      · have hlt1 : n + 2 - (k + 1) < k + 1 := by omega
        have hlt2 : n + 1 - (k + 1) < k + 1 := by omega
        have hlt3 : n - k < k := by omega
        rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2,
          Nat.choose_eq_zero_of_lt hlt3]
        simp

/-- Exact degree `(recipS R (2 * m)).natDegree = m` over any nontrivial commutative ring `R`. -/
theorem natDegree_recipS_two_mul [Nontrivial R] (m : ℕ) : (recipS R (2 * m)).natDegree = m := by
  refine le_antisymm ((natDegree_recipS_le R (2 * m)).trans_eq (by omega))
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_recipS, show 2 * m - m = m by omega, Nat.choose_self, Nat.cast_one, mul_one]
  exact isUnit_one.neg.pow m |>.ne_zero

/-- Exact degree `(recipS R (2 * m + 1)).natDegree = m` whenever `((m + 1 : ℕ) : R) ≠ 0`. -/
theorem natDegree_recipS_two_mul_add_one (m : ℕ) (hm : ((m + 1 : ℕ) : R) ≠ 0) :
    (recipS R (2 * m + 1)).natDegree = m := by
  refine le_antisymm ((natDegree_recipS_le R (2 * m + 1)).trans_eq (by omega))
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_recipS, show 2 * m + 1 - m = m + 1 by omega, Nat.choose_succ_self_right]
  intro h0
  have hsq : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have heq : ((m + 1 : ℕ) : R) = 0 := by
    calc
      ((m + 1 : ℕ) : R) = ((-1 : R) ^ m * (-1 : R) ^ m) * ((m + 1 : ℕ) : R) := by
        rw [hsq, one_mul]
      _ = (-1 : R) ^ m * ((-1 : R) ^ m * ((m + 1 : ℕ) : R)) := by rw [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  exact hm heq

/-- Explicit binomial expansion of `recipS R n`. -/
theorem recipS_eq_sum_choose (n : ℕ) :
    recipS R n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : R[X]) ^ j * Polynomial.C ((Nat.choose (n - j) j : ℕ) : R) * X ^ j := by
  ext k
  rw [coeff_recipS, finsetSum_coeff]
  have hterm (j : ℕ) :
      ((-1 : R[X]) ^ j * Polynomial.C ((Nat.choose (n - j) j : ℕ) : R) * X ^ j).coeff k =
        if j = k then (-1 : R) ^ k * (Nat.choose (n - k) k : R) else 0 := by
    have hC : (-1 : R[X]) ^ j * Polynomial.C ((Nat.choose (n - j) j : ℕ) : R) =
        Polynomial.C ((-1 : R) ^ j * (Nat.choose (n - j) j : R)) := by simp
    rw [hC, coeff_C_mul_X_pow]
    by_cases hjk : k = j <;> simp [hjk, Ne.symm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · have hlt : n - k < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

end CommRing

section FunctorialityAndEval

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Ring homomorphisms preserve `PaperLib.Polynomial.Chebyshev.recipS`. -/
@[simp]
theorem map_recipS (f : R →+* R') (n : ℕ) : map f (recipS R n) = recipS R' n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 => simp [recipS_add_two, ih1, ih2]

/-- Evaluating `recipS R n` in an `R`-algebra `R'` via `aeval` agrees with `eval` on `recipS R' n`.
-/
@[simp]
theorem aeval_recipS [Algebra R R'] (x : R') (n : ℕ) :
    aeval x (recipS R n) = (recipS R' n).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_recipS]

/-- Evaluating `recipS R n` commutes with `algebraMap R R'`. -/
@[simp]
theorem algebraMap_eval_recipS [Algebra R R'] (x : R) (n : ℕ) :
    algebraMap R R' ((recipS R n).eval x) = (recipS R' n).eval (algebraMap R R' x) := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_recipS]

/-- Bridge between `recipS` and Mathlib's rescaled Chebyshev polynomial `S` under `x * t ^ 2 = 1`.
-/
theorem pow_mul_eval_recipS_eq_eval_S {x t : R} (hxt : x * t ^ 2 = 1) (n : ℕ) :
    t ^ n * (recipS R n).eval x = (S R (n : ℤ)).eval t := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    have hS := congrArg (eval t) (S_add_two R (n : ℤ))
    simp only [eval_sub, eval_mul, eval_X] at hS
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, hS]
    simp only [Nat.cast_add, Nat.cast_one] at ih2
    rw [recipS_add_two, eval_sub, eval_mul, eval_X]
    calc
      t ^ (n + 2) * ((recipS R (n + 1)).eval x - x * (recipS R n).eval x)
          = t * (t ^ (n + 1) * (recipS R (n + 1)).eval x) -
              (x * t ^ 2) * (t ^ n * (recipS R n).eval x) := by ring
      _ = t * (S R ((n : ℤ) + 1)).eval t - (S R (n : ℤ)).eval t := by
            rw [ih1, ih2, hxt, one_mul]

/-- Bridge between `recipS` and Mathlib's Chebyshev polynomial `U` under `4 * x * u ^ 2 = 1`. -/
theorem two_mul_pow_mul_eval_recipS_eq_eval_U {x u : R} (hxu : 4 * x * u ^ 2 = 1) (n : ℕ) :
    (2 * u) ^ n * (recipS R n).eval x = (U R (n : ℤ)).eval u := by
  have hxt : x * (2 * u) ^ 2 = 1 := by linear_combination hxu
  rw [pow_mul_eval_recipS_eq_eval_S hxt n]
  have hSU := congrArg (eval u) (S_comp_two_mul_X R (n : ℤ))
  simpa only [eval_comp, eval_mul, eval_ofNat, eval_X] using hSU

/-- General commutative-ring quarter identity: when `4 * x = 1`, `2 ^ n * H_n(x) = n + 1`. -/
theorem two_pow_mul_eval_recipS_of_four_mul_eq {x : R} (hx : 4 * x = 1) (n : ℕ) :
    (2 : R) ^ n * (recipS R n).eval x = (n : R) + 1 := by
  have h := two_mul_pow_mul_eval_recipS_eq_eval_U (x := x) (u := (1 : R)) (by simpa using hx) n
  simpa using h

/-- Polynomial-evaluation Binet identity `(1 - 2 * p) * H_n(p * (1 - p)) = (1 - p)^(n+1) - p^(n+1)`
over any commutative ring `R`. -/
theorem one_sub_two_mul_mul_eval_recipS (p : R) (n : ℕ) :
    (1 - 2 * p) * (recipS R n).eval (p * (1 - p)) = (1 - p) ^ (n + 1) - p ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [recipS_zero, eval_one, mul_one, zero_add, pow_one]; ring
  | one => rw [recipS_one, eval_one, mul_one]; ring
  | more n ih1 ih2 =>
    rw [recipS_add_two, eval_sub, eval_mul, eval_X]
    linear_combination ih2 - p * (1 - p) * ih1

end FunctorialityAndEval

section Field

variable {K : Type*} [Field K]

/-- Over a field of characteristic zero, `2 ^ n * (recipS K n).eval (1 / 4) = n + 1`. -/
theorem two_pow_mul_eval_recipS_quarter [CharZero K] (n : ℕ) :
    (2 : K) ^ n * (recipS K n).eval (1 / 4 : K) = (n : K) + 1 :=
  two_pow_mul_eval_recipS_of_four_mul_eq (by norm_num) n

/-- Evaluation of `recipS K n` at `1 / 4` over a characteristic-zero field is `(n + 1) / 2 ^ n`. -/
theorem eval_recipS_quarter [CharZero K] (n : ℕ) :
    (recipS K n).eval (1 / 4 : K) = ((n : K) + 1) / 2 ^ n := by
  refine eq_div_of_mul_eq (pow_ne_zero n (by norm_num)) ?_
  rw [mul_comm]
  exact two_pow_mul_eval_recipS_quarter n

/-- Field Binet formula `H_n(p * (1 - p)) = ((1 - p)^(n+1) - p^(n+1)) / (1 - 2 * p)` when
`2 * p ≠ 1`. -/
theorem eval_recipS_mul_sub_pos {p : K} (hp : 2 * p ≠ 1) (n : ℕ) :
    (recipS K n).eval (p * (1 - p)) = ((1 - p) ^ (n + 1) - p ^ (n + 1)) / (1 - 2 * p) := by
  refine eq_div_of_mul_eq (sub_ne_zero.mpr hp.symm) ?_
  rw [mul_comm]
  exact one_sub_two_mul_mul_eval_recipS p n

end Field

section Real

/-- Real Chebyshev bridge for `0 < x`:
`(recipS ℝ n).eval x = Real.sqrt x ^ n * (U ℝ (n : ℤ)).eval (1 / (2 * Real.sqrt x))`. -/
theorem eval_recipS_eq_real_sqrt_mul_U {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (recipS ℝ n).eval x =
      Real.sqrt x ^ n * (U ℝ (n : ℤ)).eval (1 / (2 * Real.sqrt x)) := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hxu : 4 * x * (1 / (2 * Real.sqrt x)) ^ 2 = 1 := by
    field_simp
    linarith [hsq]
  have hU := two_mul_pow_mul_eval_recipS_eq_eval_U hxu n
  have hmul : 2 * (1 / (2 * Real.sqrt x)) = (Real.sqrt x)⁻¹ := by
    field_simp
  rw [hmul, inv_pow] at hU
  calc
    (recipS ℝ n).eval x = Real.sqrt x ^ n * ((Real.sqrt x ^ n)⁻¹ * (recipS ℝ n).eval x) := by
      field_simp
    _ = Real.sqrt x ^ n * (U ℝ (n : ℤ)).eval (1 / (2 * Real.sqrt x)) := by rw [hU]

/-- Strict positivity of `recipS ℝ n` everywhere on `[0, 1 / 4]`. -/
theorem eval_recipS_pos_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) (n : ℕ) :
    0 < (recipS ℝ n).eval x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · rw [eval_recipS_quarter]
    positivity
  have hdisc_pos : 0 < 1 - 4 * x := by linarith
  set d : ℝ := Real.sqrt (1 - 4 * x)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  have hd_sq : d ^ 2 = 1 - 4 * x := Real.sq_sqrt hdisc_pos.le
  have hd_lt_one : d < 1 := by nlinarith
  set p : ℝ := (1 - d) / 2
  have hp_nonneg : 0 ≤ p := by dsimp [p]; linarith
  have hq_gt_p : p < 1 - p := by dsimp [p]; linarith
  have h2p_ne : 2 * p ≠ 1 := by dsimp [p]; linarith
  have h1sub2p_pos : 0 < 1 - 2 * p := by dsimp [p]; linarith
  have hprod : p * (1 - p) = x := by
    dsimp [p]
    linarith [hd_sq]
  rw [← hprod, eval_recipS_mul_sub_pos h2p_ne n]
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hq_gt_p hp_nonneg (Nat.succ_ne_zero n)))
    h1sub2p_pos

/-- Evaluation witness `(recipS ℝ 2).eval 1 = 0`. -/
theorem eval_recipS_two_one : (recipS ℝ 2).eval 1 = 0 := by
  simp

/-- Sharpness of `eval_recipS_pos_of_mem_Icc`: there exists `x > 1 / 4` at which some
`recipS ℝ n` vanishes. -/
theorem exists_eval_recipS_zero_of_gt_quarter :
    ∃ x : ℝ, 1 / 4 < x ∧ ∃ n : ℕ, (recipS ℝ n).eval x = 0 :=
  ⟨1, by norm_num, 2, eval_recipS_two_one⟩

/-- Sharpness of `eval_recipS_pos_of_mem_Icc`: there exists `x > 1 / 4` at which some
`recipS ℝ n` is strictly negative. -/
theorem exists_eval_recipS_neg_of_gt_quarter :
    ∃ x : ℝ, 1 / 4 < x ∧ ∃ n : ℕ, (recipS ℝ n).eval x < 0 :=
  ⟨1, by norm_num, 3, by simp⟩

end Real

section Identities

variable (R : Type*) [CommRing R]

/-- Cassini identity for `PaperLib.Polynomial.Chebyshev.recipS` in `R[X]`:
`H_{n+1}^2 - H_n * H_{n+2} = X^{n+1}`. -/
theorem recipS_sq_sub_mul_succ (n : ℕ) :
    recipS R (n + 1) ^ 2 - recipS R n * recipS R (n + 2) = X ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := recipS_add_two R n
    have h2 := recipS_add_two R (n + 1)
    rw [pow_succ']
    linear_combination X * ih + recipS R (n + 2) * h1 - recipS R (n + 1) * h2

private lemma comp_X_mul_one_sub_X_injective :
    Function.Injective (fun p : ℤ[X] ↦ p.comp (X * (1 - X))) := by
  intro p q hpq
  dsimp only at hpq
  have hsub : (p - q).comp (X * (1 - X)) = 0 := by rw [sub_comp, hpq, sub_self]
  rcases comp_eq_zero_iff.mp hsub with hpq0 | ⟨_, hconst⟩
  · exact sub_eq_zero.mp hpq0
  · exfalso
    have hc1 := congrArg (fun r : ℤ[X] ↦ r.coeff 1) hconst
    have hl : (X * (1 - X) : ℤ[X]).coeff 1 = 1 := by
      rw [mul_sub, mul_one, ← sq, coeff_sub, coeff_X_one, coeff_X_pow]
      norm_num
    have hr : (Polynomial.C ((X * (1 - X) : ℤ[X]).coeff 0)).coeff 1 = 0 := by simp
    rw [hl, hr] at hc1
    exact one_ne_zero hc1

private lemma one_sub_two_X_mul_recipS_comp_int (m : ℕ) :
    (1 - 2 * X) * (recipS ℤ m).comp (X * (1 - X)) = (1 - X) ^ (m + 1) - X ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [recipS_zero, one_comp, mul_one, zero_add, pow_one]; ring
  | one => rw [recipS_one, one_comp, mul_one]; ring
  | more m ih1 ih2 =>
    rw [recipS_add_two, sub_comp, mul_comp, X_comp]
    linear_combination ih2 - X * (1 - X) * ih1

private lemma one_sub_four_mul_X_mul_recipS_wronskian_int (n : ℕ) :
    (1 - 4 * X) *
        (recipS ℤ n * recipS ℤ (n + 1) +
          2 * X *
            (derivative (recipS ℤ n) * recipS ℤ (n + 1) -
              recipS ℤ n * derivative (recipS ℤ (n + 1)))) =
      (-2 * (n : ℤ[X]) - 3) * X ^ (n + 1) + recipS ℤ (2 * n + 2) := by
  apply comp_X_mul_one_sub_X_injective
  set Q : ℤ[X] := X * (1 - X)
  set D : ℤ[X] := 1 - 2 * X
  have hD_ne : D ≠ 0 := by
    intro h
    have hc := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h
    simp [D] at hc
  have hDsq_ne : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
  refine mul_left_cancel₀ hDsq_ne ?_
  have hderivQ : derivative Q = D := by
    dsimp [Q, D]
    simp only [derivative_mul, derivative_X, one_mul, derivative_sub, derivative_one, zero_sub]
    ring
  have hderivD : derivative D = -2 := by
    dsimp [D]
    simp
  have hderiv_binet (m : ℕ) :
      D ^ 2 * (derivative (recipS ℤ m)).comp Q =
        2 * (recipS ℤ m).comp Q - ((m : ℤ[X]) + 1) * ((1 - X) ^ m + X ^ m) := by
    have hd := congrArg derivative (one_sub_two_X_mul_recipS_comp_int m)
    rw [derivative_mul, hderivD, derivative_comp, hderivQ, derivative_sub, derivative_pow,
      derivative_pow, derivative_sub, derivative_one, derivative_X] at hd
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      at hd
    linear_combination hd
  have hD_mul_comp (m : ℕ) : D * (recipS ℤ m).comp Q = (1 - X) ^ (m + 1) - X ^ (m + 1) :=
    one_sub_two_X_mul_recipS_comp_int m
  have hD3_deriv (m : ℕ) :
      D ^ 3 * (derivative (recipS ℤ m)).comp Q =
        2 * ((1 - X) ^ (m + 1) - X ^ (m + 1)) -
          D * ((m : ℤ[X]) + 1) * ((1 - X) ^ m + X ^ m) := by
    calc
      D ^ 3 * (derivative (recipS ℤ m)).comp Q
          = D * (D ^ 2 * (derivative (recipS ℤ m)).comp Q) := by ring
      _ = 2 * (D * (recipS ℤ m).comp Q) -
            D * ((m : ℤ[X]) + 1) * ((1 - X) ^ m + X ^ m) := by
            rw [hderiv_binet]; ring
      _ = 2 * ((1 - X) ^ (m + 1) - X ^ (m + 1)) -
            D * ((m : ℤ[X]) + 1) * ((1 - X) ^ m + X ^ m) := by rw [hD_mul_comp]
  have h1sub4Q : (1 - 4 * X : ℤ[X]).comp Q = D ^ 2 := by
    dsimp [Q, D]
    simp only [sub_comp, one_comp, mul_comp, ofNat_comp, X_comp]
    ring
  dsimp only
  rw [mul_comp, h1sub4Q]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, neg_comp, ofNat_comp, natCast_comp, X_comp,
    Nat.cast_ofNat]
  have hn := hD_mul_comp n
  have hn1 := hD_mul_comp (n + 1)
  have h2n2 := hD_mul_comp (2 * n + 2)
  have hdn := hD3_deriv n
  have hdn1 := hD3_deriv (n + 1)
  have hL :
      D ^ 2 *
          (D ^ 2 *
            ((recipS ℤ n).comp Q * (recipS ℤ (n + 1)).comp Q +
              2 * Q *
                ((derivative (recipS ℤ n)).comp Q * (recipS ℤ (n + 1)).comp Q -
                  (recipS ℤ n).comp Q * (derivative (recipS ℤ (n + 1))).comp Q))) =
        D ^ 2 * (D * (recipS ℤ n).comp Q) * (D * (recipS ℤ (n + 1)).comp Q) +
          2 * Q *
            ((D ^ 3 * (derivative (recipS ℤ n)).comp Q) * (D * (recipS ℤ (n + 1)).comp Q) -
              (D * (recipS ℤ n).comp Q) * (D ^ 3 * (derivative (recipS ℤ (n + 1))).comp Q)) := by
    ring
  have hR :
      D ^ 2 * ((-2 * (n : ℤ[X]) - 3) * Q ^ (n + 1) + (recipS ℤ (2 * n + 2)).comp Q) =
        D ^ 2 * (-2 * (n : ℤ[X]) - 3) * Q ^ (n + 1) + D * (D * (recipS ℤ (2 * n + 2)).comp Q) := by
    ring
  rw [hL, hR, hn, hn1, h2n2, hdn, hdn1]
  have hpow1 : (1 - X : ℤ[X]) ^ (n + 1) = (1 - X) * (1 - X) ^ n := pow_succ' _ n
  have hpow2 : (1 - X : ℤ[X]) ^ (n + 2) = (1 - X) ^ 2 * (1 - X) ^ n := by
    rw [pow_succ', pow_succ']; ring
  have hpow3 : (1 - X : ℤ[X]) ^ (2 * n + 2 + 1) = (1 - X) ^ 3 * ((1 - X) ^ n) ^ 2 := by
    rw [show 2 * n + 2 + 1 = 3 + n * 2 by omega, pow_add, pow_mul]
  have hX1 : (X : ℤ[X]) ^ (n + 1) = X * X ^ n := pow_succ' _ n
  have hX2 : (X : ℤ[X]) ^ (n + 2) = X ^ 2 * X ^ n := by
    rw [pow_succ', pow_succ']; ring
  have hX3 : (X : ℤ[X]) ^ (2 * n + 2 + 1) = X ^ 3 * (X ^ n) ^ 2 := by
    rw [show 2 * n + 2 + 1 = 3 + n * 2 by omega, pow_add, pow_mul]
  have hQpow : Q ^ (n + 1) = X * (1 - X) * X ^ n * (1 - X) ^ n := by
    dsimp [Q]
    rw [mul_pow, pow_succ', pow_succ']
    ring
  rw [hpow3, hX3, hpow2, hX2, hpow1, hX1, hQpow]
  dsimp [Q, D]
  push_cast
  ring

/-- Wronskian derivative identity for `PaperLib.Polynomial.Chebyshev.recipS` in `R[X]`:
`(1 - 4 * X) * (H_n * H_{n+1} + 2 * X * (H_n' * H_{n+1} - H_n * H_{n+1}'))` equals
`(-2 * n - 3) * X^{n+1} + H_{2n+2}`. -/
theorem one_sub_four_mul_X_mul_recipS_wronskian (n : ℕ) :
    (1 - 4 * X) *
        (recipS R n * recipS R (n + 1) +
          2 * X *
            (derivative (recipS R n) * recipS R (n + 1) -
              recipS R n * derivative (recipS R (n + 1)))) =
      (-2 * (n : R[X]) - 3) * X ^ (n + 1) + recipS R (2 * n + 2) := by
  have h := congrArg (map (Int.castRingHom R)) (one_sub_four_mul_X_mul_recipS_wronskian_int n)
  simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_natCast,
    map_X, ← derivative_map, map_recipS] using h

end Identities

end PaperLib.Polynomial.Chebyshev
