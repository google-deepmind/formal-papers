module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Bivariate Chebyshev Polynomials of the Second Kind

This module develops the algebraic, combinatorial, and real-analytic theory of bivariate Chebyshev
polynomials of the second kind `U_k(x, y)`, defined over any associative unital ring `A` by
`U_0(x, y) = 1`, `U_1(x, y) = x`, and `U_{k + 2}(x, y) = x * U_{k + 1}(x, y) - y * U_k(x, y)`.

Over non-commutative operator rings, `bivariateU` and its shifted companion `bivariateUPrev` yield
the exact Green's operator representation for inhomogeneous three-term linear recurrences in any
module. Over commutative rings and `ℝ`, `U_k(x, y)` bridges at `(2z, 1)` to
`Polynomial.Chebyshev.U`, satisfies weighted homogeneity, expands in nonnegative binomial powers
of `x / √y - 2`, and obeys sharp uniform bounds on parabolic and diamond domains in
`[-2, 2] × [-1, 1]`.

## Main declarations

* Associative-ring recurrence, commutativity, and module recurrence representations:
  `Polynomial.Chebyshev.bivariateU`, `Polynomial.Chebyshev.bivariateUPrev`,
  `Polynomial.Chebyshev.bivariateU_succ`, `Polynomial.Chebyshev.bivariateU_succ_right`,
  `Polynomial.Chebyshev.map_bivariateU`, `Polynomial.Chebyshev.commute_bivariateU_bivariateU`,
  `Polynomial.Chebyshev.bivariateU_one_add`, `Polynomial.Chebyshev.bivariateU_one_add_mul_one_sub`,
  `Polynomial.Chebyshev.bivariateU_three_term_rec_eq`,
  `Polynomial.Chebyshev.bivariateU_three_term_rec_eq_sub_init`,
  `Polynomial.Chebyshev.bivariateU_three_term_rec_sub_eq`.
* Classical Chebyshev bridge, homogeneous scaling, and shifted binomial expansions:
  `Polynomial.Chebyshev.bivariateU_one_right`, `Polynomial.Chebyshev.bivariateU_two_mul_one`,
  `Polynomial.Chebyshev.bivariateU_mul_sq`, `Polynomial.Chebyshev.bivariateU_two_mul_sq`,
  `Polynomial.Chebyshev.bivariateU_two_mul_self_sq`, `Polynomial.Chebyshev.bivariateU_neg_left`,
  `Polynomial.Chebyshev.bivariateU_one_eq_sum_choose`,
  `Polynomial.Chebyshev.bivariateU_one_sub_prev_eq_sum_choose`.
* Real scaling and monotonicity on `[2√y, ∞)` and `[0, ∞)`:
  `Polynomial.Chebyshev.bivariateU_eq_sqrt_pow_mul_div`,
  `Polynomial.Chebyshev.bivariateU_eq_sqrt_pow_mul_U_eval`,
  `Polynomial.Chebyshev.bivariateU_eq_sqrt_pow_mul_sum_choose`,
  `Polynomial.Chebyshev.bivariateU_sub_sqrt_mul_prev_eq_sum_choose`,
  `Polynomial.Chebyshev.bivariateU_mono_of_two_mul_sqrt_le`,
  `Polynomial.Chebyshev.bivariateU_sub_mul_prev_mono_of_two_mul_sqrt_le`,
  `Polynomial.Chebyshev.bivariateU_mono_of_nonpos`.
* Sharp analytic bounds and counterexample:
  `Polynomial.Chebyshev.abs_bivariateU_le_of_sq_le_four_mul`,
  `Polynomial.Chebyshev.abs_bivariateU_le_eval_one_add`,
  `Polynomial.Chebyshev.abs_bivariateU_mul_one_sub_le_one_sub_pow`,
  `Polynomial.Chebyshev.abs_bivariateU_mul_one_sub_le_one`,
  `Polynomial.Chebyshev.abs_bivariateU_mul_one_sub_le_sub_lower`,
  `Polynomial.Chebyshev.abs_bivariateU_zero_mul_one_sub_neg_half_gt_one`,
  `Polynomial.Chebyshev.abs_bivariateU_one_sub_prev_le`,
  `Polynomial.Chebyshev.abs_bivariateU_sub_sqrt_mul_prev_le`,
  `Polynomial.Chebyshev.abs_bivariateU_sub_mul_prev_le_of_sq_le_four_mul`,
  `Polynomial.Chebyshev.sqrt_pow_mul_le_bivariateU_sub_mul_prev`,
  `Polynomial.Chebyshev.abs_bivariateU_sub_mul_prev_le_sqrt_two`,
  `Polynomial.Chebyshev.abs_bivariateU_sub_prev_le_sqrt_two`.

## References

* Jemal Rogava, Mikheil Tsiklauri, Zurab Vashakidze, *On stability and convergence of a
  three-layer semi-discrete scheme for an abstract analogue of the Ball integro-differential
  equation*, arXiv:2201.12345 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Polynomial.Chebyshev

/-! ### Section 1: Associative-Ring Recurrence, Commutativity, and Module Recurrences -/

section Ring

variable {A : Type*} [Ring A]

/-- The `k`-th bivariate Chebyshev polynomial of the second kind evaluated at `(x, y)` in an
associative unital ring `A`, defined by `U_0(x, y) = 1`, `U_1(x, y) = x`, and
`U_{k + 2}(x, y) = x * U_{k + 1}(x, y) - y * U_k(x, y)`. -/
def bivariateU : ℕ → A → A → A
  | 0, _, _ => 1
  | 1, x, _ => x
  | k + 2, x, y => x * bivariateU (k + 1) x y - y * bivariateU k x y

/-- Explicit match specification of `bivariateU`. -/
theorem bivariateU_def (k : ℕ) (x y : A) :
    bivariateU k x y = match k with
      | 0 => 1
      | 1 => x
      | m + 2 => x * bivariateU (m + 1) x y - y * bivariateU m x y := by
  cases k with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp] theorem bivariateU_zero (x y : A) : bivariateU 0 x y = 1 := rfl

@[simp] theorem bivariateU_one (x y : A) : bivariateU 1 x y = x := rfl

@[simp]
theorem bivariateU_add_two (k : ℕ) (x y : A) :
    bivariateU (k + 2) x y = x * bivariateU (k + 1) x y - y * bivariateU k x y := rfl

/-- Explicit degree-two evaluation `U_2(x, y) = x * x - y`. -/
theorem bivariateU_two (x y : A) : bivariateU 2 x y = x * x - y := by simp

/-- Shifted-index companion `U_{k - 1}(x, y)` with convention `U_{-1}(x, y) = 0` at `k = 0`,
allowing `U_{k + 1}(x, y) = x * U_k(x, y) - y * U_{k - 1}(x, y)` to hold uniformly for all `k`. -/
def bivariateUPrev : ℕ → A → A → A
  | 0, _, _ => 0
  | k + 1, x, y => bivariateU k x y

/-- Explicit match specification of `bivariateUPrev`. -/
theorem bivariateUPrev_def (k : ℕ) (x y : A) :
    bivariateUPrev k x y = match k with
      | 0 => 0
      | m + 1 => bivariateU m x y := by
  cases k <;> rfl

@[simp] theorem bivariateUPrev_zero (x y : A) : bivariateUPrev 0 x y = 0 := rfl

@[simp] theorem bivariateUPrev_succ (k : ℕ) (x y : A) :
    bivariateUPrev (k + 1) x y = bivariateU k x y := rfl

/-- Uniform left three-term recurrence `U_{k + 1}(x, y) = x * U_k(x, y) - y * U_{k - 1}(x, y)`. -/
theorem bivariateU_succ (k : ℕ) (x y : A) :
    bivariateU (k + 1) x y = x * bivariateU k x y - y * bivariateUPrev k x y := by
  cases k <;> simp

/-- Uniform right three-term recurrence `U_{k + 1}(x, y) = U_k(x, y) * x - U_{k - 1}(x, y) * y` in
any associative ring (requiring no commutativity between `x` and `y`). -/
theorem bivariateU_succ_right (k : ℕ) (x y : A) :
    bivariateU (k + 1) x y = bivariateU k x y * x - bivariateUPrev k x y * y := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 =>
    calc
      bivariateU (m + 3) x y
        = x * (bivariateU (m + 1) x y * x - bivariateU m x y * y) -
            y * (bivariateU m x y * x - bivariateUPrev m x y * y) := by
          change x * bivariateU (m + 2) x y - y * bivariateU (m + 1) x y = _
          rw [ih2, ih1, bivariateUPrev_succ]
      _ = (x * bivariateU (m + 1) x y - y * bivariateU m x y) * x -
            (x * bivariateU m x y - y * bivariateUPrev m x y) * y := by noncomm_ring
      _ = bivariateU (m + 2) x y * x - bivariateUPrev (m + 2) x y * y := by
          rw [bivariateUPrev_succ, ← bivariateU_succ m x y]; rfl

/-- Two-step right recurrence `U_{k + 2}(x, y) = U_{k + 1}(x, y) * x - U_k(x, y) * y`. -/
theorem bivariateU_add_two_right (k : ℕ) (x y : A) :
    bivariateU (k + 2) x y = bivariateU (k + 1) x y * x - bivariateU k x y * y :=
  bivariateU_succ_right (k + 1) x y

@[simp]
theorem bivariateU_zero_right (k : ℕ) (x : A) : bivariateU k x 0 = x ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih2 => rw [bivariateU_add_two, ih2, zero_mul, sub_zero, ← pow_succ']

/-- Any ring homomorphism preserves `bivariateU`. -/
theorem map_bivariateU {B F : Type*} [Ring B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (k : ℕ) (x y : A) :
    f (bivariateU k x y) = bivariateU k (f x) (f y) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 => simp [bivariateU_add_two, ih1, ih2]

/-- Any ring homomorphism preserves `bivariateUPrev`. -/
theorem map_bivariateUPrev {B F : Type*} [Ring B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (k : ℕ) (x y : A) :
    f (bivariateUPrev k x y) = bivariateUPrev k (f x) (f y) := by
  cases k with
  | zero => simp
  | succ m => exact map_bivariateU f m x y

/-- An element commuting with `x` and `y` commutes on the left with `bivariateU k x y`. -/
theorem commute_bivariateU_right {a x y : A} (hx : Commute a x) (hy : Commute a y) (k : ℕ) :
    Commute a (bivariateU k x y) := by
  induction k using Nat.twoStepInduction with
  | zero => exact Commute.one_right a
  | one => exact hx
  | more m ih1 ih2 => exact (hx.mul_right ih2).sub_right (hy.mul_right ih1)

/-- An element commuting with `x` and `y` commutes on the right with `bivariateU k x y`. -/
theorem commute_bivariateU_left {a x y : A} (hx : Commute x a) (hy : Commute y a) (k : ℕ) :
    Commute (bivariateU k x y) a :=
  (commute_bivariateU_right hx.symm hy.symm k).symm

/-- An element commuting with `x` and `y` commutes on the left with `bivariateUPrev k x y`. -/
theorem commute_bivariateUPrev_right {a x y : A} (hx : Commute a x) (hy : Commute a y) (k : ℕ) :
    Commute a (bivariateUPrev k x y) := by
  cases k with
  | zero => exact Commute.zero_right a
  | succ m => exact commute_bivariateU_right hx hy m

/-- If `Commute x y`, then `x` commutes with `bivariateU k x y`. -/
theorem commute_self_bivariateU_left {x y : A} (hxy : Commute x y) (k : ℕ) :
    Commute x (bivariateU k x y) :=
  commute_bivariateU_right (Commute.refl x) hxy k

/-- If `Commute x y`, then `y` commutes with `bivariateU k x y`. -/
theorem commute_self_bivariateU_right {x y : A} (hxy : Commute x y) (k : ℕ) :
    Commute y (bivariateU k x y) :=
  commute_bivariateU_right hxy.symm (Commute.refl y) k

/-- If `Commute x y`, then `bivariateU k x y` and `bivariateU m x y` commute. -/
theorem commute_bivariateU_bivariateU {x y : A} (hxy : Commute x y) (k m : ℕ) :
    Commute (bivariateU k x y) (bivariateU m x y) :=
  commute_bivariateU_right (commute_self_bivariateU_left hxy k).symm
    (commute_self_bivariateU_right hxy k).symm m

/-- If `Commute x y`, then `x` commutes with `bivariateUPrev k x y`. -/
theorem commute_self_bivariateUPrev_left {x y : A} (hxy : Commute x y) (k : ℕ) :
    Commute x (bivariateUPrev k x y) :=
  commute_bivariateUPrev_right (Commute.refl x) hxy k

/-- If `Commute x y`, then `y` commutes with `bivariateUPrev k x y`. -/
theorem commute_self_bivariateUPrev_right {x y : A} (hxy : Commute x y) (k : ℕ) :
    Commute y (bivariateUPrev k x y) :=
  commute_bivariateUPrev_right hxy.symm (Commute.refl y) k

/-- Geometric-sum evaluation at `x = 1 + y` in any associative ring:
`U_k(1 + y, y) = ∑_{j = 0}^k y ^ j`. -/
theorem bivariateU_one_add (k : ℕ) (y : A) :
    bivariateU k (1 + y) y = ∑ j ∈ Finset.range (k + 1), y ^ j := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Finset.sum_range_succ]
  | more m ih1 ih2 =>
    rw [bivariateU_add_two, ih2, ih1, add_mul, one_mul, Finset.sum_range_succ _ (m + 1),
      mul_add, ← pow_succ' y (m + 1), Finset.sum_range_succ _ (m + 2),
      Finset.sum_range_succ _ (m + 1)]
    abel

/-- Telescoping product `U_k(1 + y, y) * (1 - y) = 1 - y ^ (k + 1)` in any associative ring. -/
theorem bivariateU_one_add_mul_one_sub (k : ℕ) (y : A) :
    bivariateU k (1 + y) y * (1 - y) = 1 - y ^ (k + 1) := by
  rw [bivariateU_one_add, mul_sub, mul_one, Finset.sum_mul,
    Finset.sum_congr rfl fun j _ ↦ (pow_succ y j).symm,
    Finset.sum_range_succ' (fun j ↦ y ^ j) k, pow_zero,
    Finset.sum_range_succ (fun j ↦ y ^ (j + 1)) k]
  abel

/-- Left telescoping product `(1 - y) * U_k(1 + y, y) = 1 - y ^ (k + 1)` in any associative ring. -/
theorem one_sub_mul_bivariateU_one_add (k : ℕ) (y : A) :
    (1 - y) * bivariateU k (1 + y) y = 1 - y ^ (k + 1) := by
  have hc : Commute (1 - y) (bivariateU k (1 + y) y) :=
    commute_bivariateU_right
      ((Commute.one_left _).sub_left ((Commute.one_right y).add_right (Commute.refl y)))
      ((Commute.one_left y).sub_left (Commute.refl y)) k
  rw [hc.eq, bivariateU_one_add_mul_one_sub]

/-- Wronskian-type identity at `x = 1 + y`: `U_k(1 + y, y) - y * U_{k - 1}(1 + y, y) = 1`. -/
theorem bivariateU_one_add_sub_mul_prev (k : ℕ) (y : A) :
    bivariateU k (1 + y) y - y * bivariateUPrev k (1 + y) y = 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [bivariateUPrev_succ, bivariateU_one_add (m + 1), bivariateU_one_add m, Finset.mul_sum,
      Finset.sum_range_succ' (fun j ↦ y ^ j) (m + 1), pow_zero,
      Finset.sum_congr rfl fun j _ ↦ (pow_succ' y j).symm]
    abel

end Ring

section Module

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- Exact representation of any sequence `u : ℕ → M` satisfying the inhomogeneous three-term
linear recurrence `u (i + 2) = L • u (i + 1) - S • u i + g (i + 1)` in a module `M` over an
arbitrary associative ring `A` (requiring no commutativity between `L` and `S`):
`u (k + 1) = U_k(L, S) • u 1 - (U_{k - 1}(L, S) * S) • u 0 + ∑_{i = 1}^k U_{k - i}(L, S) • g i`. -/
theorem bivariateU_three_term_rec_eq {L S : A} {u g : ℕ → M}
    (hrec : ∀ i, u (i + 2) = L • u (i + 1) - S • u i + g (i + 1)) (k : ℕ) :
    u (k + 1) = bivariateU k L S • u 1 - (bivariateUPrev k L S * S) • u 0 +
      ∑ i ∈ Finset.Icc 1 k, bivariateU (k - i) L S • g i := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rw [hrec 0, show Finset.Icc 1 1 = {1} from rfl]; simp
  | more m ih1 ih2 =>
    have hstep : u (m + 3) = L • u (m + 2) - S • u (m + 1) + g (m + 2) := hrec (m + 1)
    rw [hstep, ih2, ih1, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      show m + 2 - (m + 1) = 1 by omega, Nat.sub_self, Nat.sub_self,
      bivariateU_one, bivariateU_zero, one_smul]
    simp only [one_smul, smul_add, smul_sub, mul_smul, Finset.smul_sum]
    have hsum_rec :
        (∑ i ∈ Finset.Icc 1 m, L • (bivariateU (m + 1 - i) L S • g i)) -
            (∑ i ∈ Finset.Icc 1 m, S • (bivariateU (m - i) L S • g i)) =
          ∑ i ∈ Finset.Icc 1 m, bivariateU (m + 2 - i) L S • g i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := (Finset.mem_Icc.mp hi).2
      rw [show m + 2 - i = (m - i) + 2 by omega, show m + 1 - i = (m - i) + 1 by omega,
        bivariateU_add_two, sub_smul, mul_smul, mul_smul]
    have hu1 : L • (bivariateU (m + 1) L S • u 1) - S • (bivariateU m L S • u 1) =
        bivariateU (m + 2) L S • u 1 := by rw [bivariateU_add_two, sub_smul, mul_smul, mul_smul]
    have hu0 : L • (bivariateUPrev (m + 1) L S • (S • u 0)) -
          S • (bivariateUPrev m L S • (S • u 0)) =
        bivariateUPrev (m + 2) L S • (S • u 0) := by
      rw [bivariateUPrev_succ, bivariateUPrev_succ, bivariateU_succ, sub_smul, mul_smul, mul_smul]
    rw [← hu1, ← hu0, ← hsum_rec]; abel

/-- Initial-increment form of `bivariateU_three_term_rec_eq` separating `u 1 - u 0` and `u 0`. -/
theorem bivariateU_three_term_rec_eq_sub_init {L S : A} {u g : ℕ → M}
    (hrec : ∀ i, u (i + 2) = L • u (i + 1) - S • u i + g (i + 1)) (k : ℕ) :
    u (k + 1) = bivariateU k L S • (u 1 - u 0) +
      (bivariateU k L S - bivariateUPrev k L S * S) • u 0 +
      ∑ i ∈ Finset.Icc 1 k, bivariateU (k - i) L S • g i := by
  rw [bivariateU_three_term_rec_eq hrec k, smul_sub, sub_smul]; abel

/-- First-difference representation for `u (k + 1) - u k` under a three-term linear recurrence in
a module over any associative ring `A`. -/
theorem bivariateU_three_term_rec_sub_eq {L S : A} {u g : ℕ → M}
    (hrec : ∀ i, u (i + 2) = L • u (i + 1) - S • u i + g (i + 1)) (k : ℕ) :
    u (k + 1) - u k = (bivariateU k L S - bivariateUPrev k L S) • (u 1 - u 0) +
      (bivariateUPrev k L S * (L - S - 1)) • u 0 +
      ∑ i ∈ Finset.Icc 1 k, (bivariateU (k - i) L S - bivariateUPrev (k - i) L S) • g i := by
  cases k with
  | zero => simp
  | succ m =>
    rw [bivariateU_three_term_rec_eq_sub_init hrec (m + 1),
      bivariateU_three_term_rec_eq_sub_init hrec m,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Nat.sub_self, bivariateU_zero, bivariateUPrev_zero, sub_zero, one_smul]
    have hsum_eq :
        (∑ i ∈ Finset.Icc 1 m, bivariateU (m + 1 - i) L S • g i) -
            (∑ i ∈ Finset.Icc 1 m, bivariateU (m - i) L S • g i) =
          ∑ i ∈ Finset.Icc 1 m,
            (bivariateU (m + 1 - i) L S - bivariateUPrev (m + 1 - i) L S) • g i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := (Finset.mem_Icc.mp hi).2
      rw [show m + 1 - i = (m - i) + 1 by omega, bivariateUPrev_succ, sub_smul]
    have hring : (bivariateU (m + 1) L S - bivariateUPrev (m + 1) L S * S) -
        (bivariateU m L S - bivariateUPrev m L S * S) =
        bivariateUPrev (m + 1) L S * (L - S - 1) := by
      rw [bivariateUPrev_succ, bivariateU_succ_right m L S]; noncomm_ring
    rw [← hsum_eq, ← hring]
    simp only [bivariateUPrev_succ, sub_smul]; abel

/-- Commuting-operator form of `bivariateU_three_term_rec_eq` with `S` on the left of
`bivariateUPrev k L S`. -/
theorem bivariateU_three_term_rec_eq_of_commute {L S : A} (hLS : Commute L S) {u g : ℕ → M}
    (hrec : ∀ i, u (i + 2) = L • u (i + 1) - S • u i + g (i + 1)) (k : ℕ) :
    u (k + 1) = bivariateU k L S • u 1 - (S * bivariateUPrev k L S) • u 0 +
      ∑ i ∈ Finset.Icc 1 k, bivariateU (k - i) L S • g i := by
  rw [bivariateU_three_term_rec_eq hrec k, (commute_self_bivariateUPrev_right hLS k).eq]

/-- Commuting-operator initial-increment form of `bivariateU_three_term_rec_eq_sub_init`. -/
theorem bivariateU_three_term_rec_eq_sub_init_of_commute {L S : A} (hLS : Commute L S)
    {u g : ℕ → M} (hrec : ∀ i, u (i + 2) = L • u (i + 1) - S • u i + g (i + 1)) (k : ℕ) :
    u (k + 1) = bivariateU k L S • (u 1 - u 0) +
      (bivariateU k L S - S * bivariateUPrev k L S) • u 0 +
      ∑ i ∈ Finset.Icc 1 k, bivariateU (k - i) L S • g i := by
  rw [bivariateU_three_term_rec_eq_sub_init hrec k, (commute_self_bivariateUPrev_right hLS k).eq]

/-- Commuting-operator first-difference representation with `(L - S - 1)` on the left of
`bivariateUPrev k L S`. -/
theorem bivariateU_three_term_rec_sub_eq_of_commute {L S : A} (hLS : Commute L S) {u g : ℕ → M}
    (hrec : ∀ i, u (i + 2) = L • u (i + 1) - S • u i + g (i + 1)) (k : ℕ) :
    u (k + 1) - u k = (bivariateU k L S - bivariateUPrev k L S) • (u 1 - u 0) +
      ((L - S - 1) * bivariateUPrev k L S) • u 0 +
      ∑ i ∈ Finset.Icc 1 k, (bivariateU (k - i) L S - bivariateUPrev (k - i) L S) • g i := by
  have hc : Commute (L - S - 1) (bivariateUPrev k L S) :=
    ((commute_self_bivariateUPrev_left hLS k).sub_left
      (commute_self_bivariateUPrev_right hLS k)).sub_left (Commute.one_left _)
  rw [bivariateU_three_term_rec_sub_eq hrec k, hc.eq]

end Module

/-! ### Section 2: Classical Chebyshev Bridge, Homogeneous Scaling, and Binomial Expansions -/

section CommRing

variable {R : Type*} [CommRing R]

/-- At `y = 1`, `bivariateU k x 1` evaluates the `k`-th Vieta–Fibonacci polynomial `S R k`
at `x`. -/
theorem bivariateU_one_right (k : ℕ) (x : R) : bivariateU k x 1 = (S R k).eval x := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 =>
    push_cast; rw [bivariateU_add_two, one_mul, ih2, ih1, S_add_two, eval_sub, eval_mul, eval_X]
    push_cast; rfl

/-- Classical Chebyshev-II bridge: `U_k(2z, 1) = (Polynomial.Chebyshev.U R k).eval z`. -/
theorem bivariateU_two_mul_one (k : ℕ) (z : R) : bivariateU k (2 * z) 1 = (U R k).eval z := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [U_one]
  | more m ih1 ih2 =>
    push_cast
    rw [bivariateU_add_two, one_mul, ih2, ih1, U_add_two, eval_sub, eval_mul, eval_mul,
      eval_ofNat, eval_X]
    push_cast; rfl

/-- Weighted homogeneity `U_k(s * x, s ^ 2 * y) = s ^ k * U_k(x, y)` over any commutative ring. -/
theorem bivariateU_mul_sq (k : ℕ) (s x y : R) :
    bivariateU k (s * x) (s ^ 2 * y) = s ^ k * bivariateU k x y := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 => rw [bivariateU_add_two, ih2, ih1, bivariateU_add_two]; ring

/-- Homogeneous bridge `U_k(2 * s * z, s ^ 2) = s ^ k * (U R k).eval z`. -/
theorem bivariateU_two_mul_sq (k : ℕ) (s z : R) :
    bivariateU k (2 * s * z) (s ^ 2) = s ^ k * (U R k).eval z := by
  have h := bivariateU_mul_sq k s (2 * z) 1
  rwa [mul_one, show s * (2 * z) = 2 * s * z by ring, bivariateU_two_mul_one] at h

/-- Parabolic boundary evaluation `U_k(2s, s ^ 2) = (k + 1) * s ^ k` over any commutative ring. -/
theorem bivariateU_two_mul_self_sq (k : ℕ) (s : R) :
    bivariateU k (2 * s) (s ^ 2) = ((k + 1 : ℕ) : R) * s ^ k := by
  have h := bivariateU_two_mul_sq k s 1
  rw [mul_one, U_eval_one] at h; rw [h]; push_cast; ring

/-- Parity in the first variable: `U_k(-x, y) = (-1) ^ k * U_k(x, y)`. -/
theorem bivariateU_neg_left (k : ℕ) (x y : R) :
    bivariateU k (-x) y = (-1 : R) ^ k * bivariateU k x y := by
  simpa using bivariateU_mul_sq k (-1 : R) x y

private lemma bivariateU_one_and_diff_eq_sum_choose (k : ℕ) (ξ : R) :
    bivariateU k ξ 1 =
        ∑ i ∈ Finset.range (k + 1), (Nat.choose (k + i + 1) (2 * i + 1) : R) * (ξ - 2) ^ i ∧
      bivariateU k ξ 1 - bivariateUPrev k ξ 1 =
        ∑ i ∈ Finset.range (k + 1), (Nat.choose (k + i) (2 * i) : R) * (ξ - 2) ^ i := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ihU, ihD⟩
    have hdiff : bivariateU (m + 1) ξ 1 - bivariateUPrev (m + 1) ξ 1 =
        ∑ i ∈ Finset.range (m + 2), (Nat.choose (m + 1 + i) (2 * i) : R) * (ξ - 2) ^ i := by
      have hrec : bivariateU (m + 1) ξ 1 - bivariateUPrev (m + 1) ξ 1 =
          (ξ - 2) * bivariateU m ξ 1 + (bivariateU m ξ 1 - bivariateUPrev m ξ 1) := by
        rw [bivariateUPrev_succ, bivariateU_succ]; ring
      rw [hrec, ihD, ihU, Finset.mul_sum,
        Finset.sum_congr rfl fun i _ ↦ (by rw [pow_succ]; ring :
          (ξ - 2) * ((Nat.choose (m + i + 1) (2 * i + 1) : R) * (ξ - 2) ^ i) =
            (Nat.choose (m + i + 1) (2 * i + 1) : R) * (ξ - 2) ^ (i + 1)),
        Finset.sum_range_succ _ m, Finset.sum_range_succ' _ m,
        Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ' _ m]
      have htop1 : (Nat.choose (m + m + 1) (2 * m + 1) : R) = 1 := by
        rw [show m + m + 1 = 2 * m + 1 by omega, Nat.choose_self, Nat.cast_one]
      have htop2 : (Nat.choose (m + 1 + (m + 1)) (2 * (m + 1)) : R) = 1 := by
        rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega, Nat.choose_self, Nat.cast_one]
      simp only [Nat.add_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        htop1, htop2, one_mul]
      have hmid :
          (∑ i ∈ Finset.range m, (Nat.choose (m + i + 1) (2 * i + 1) : R) * (ξ - 2) ^ (i + 1)) +
            (∑ k ∈ Finset.range m,
              (Nat.choose (m + (k + 1)) (2 * (k + 1)) : R) * (ξ - 2) ^ (k + 1)) =
          ∑ k ∈ Finset.range m,
            (Nat.choose (m + 1 + (k + 1)) (2 * (k + 1)) : R) * (ξ - 2) ^ (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hch : Nat.choose (m + i + 1) (2 * i + 1) +
            Nat.choose (m + (i + 1)) (2 * (i + 1)) =
            Nat.choose (m + 1 + (i + 1)) (2 * (i + 1)) := by
          rw [show m + (i + 1) = m + i + 1 by omega, show 2 * (i + 1) = (2 * i + 1) + 1 by omega,
            show m + 1 + (i + 1) = (m + i + 1) + 1 by omega]
          exact (Nat.choose_succ_succ (m + i + 1) (2 * i + 1)).symm
        rw [← add_mul, ← Nat.cast_add, hch]
      linear_combination hmid
    refine ⟨?_, hdiff⟩
    rw [show bivariateU (m + 1) ξ 1 =
        bivariateU m ξ 1 + (bivariateU (m + 1) ξ 1 - bivariateUPrev (m + 1) ξ 1) by
          rw [bivariateUPrev_succ]; abel,
      ihU, hdiff, Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1),
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hch : Nat.choose (m + i + 1) (2 * i + 1) + Nat.choose (m + 1 + i) (2 * i) =
          Nat.choose (m + 1 + i + 1) (2 * i + 1) := by
        rw [show m + 1 + i = m + i + 1 by omega,
          add_comm (Nat.choose (m + i + 1) (2 * i + 1)), ← Nat.choose_succ_succ]
      rw [← add_mul, ← Nat.cast_add, hch]
    · rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega, Nat.choose_self, Nat.choose_self]

/-- Shifted binomial expansion `U_k(ξ, 1) = ∑_{i = 0}^k C(k + i + 1, 2i + 1) * (ξ - 2) ^ i`. -/
theorem bivariateU_one_eq_sum_choose (k : ℕ) (ξ : R) :
    bivariateU k ξ 1 =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose (k + i + 1) (2 * i + 1) : R) * (ξ - 2) ^ i :=
  (bivariateU_one_and_diff_eq_sum_choose k ξ).1

/-- Shifted binomial expansion
`U_k(ξ, 1) - U_{k - 1}(ξ, 1) = ∑_{i = 0}^k C(k + i, 2i) * (ξ - 2) ^ i`. -/
theorem bivariateU_one_sub_prev_eq_sum_choose (k : ℕ) (ξ : R) :
    bivariateU k ξ 1 - bivariateUPrev k ξ 1 =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose (k + i) (2 * i) : R) * (ξ - 2) ^ i :=
  (bivariateU_one_and_diff_eq_sum_choose k ξ).2

end CommRing

/-! ### Section 3: Real Scaling, Scaled Binomial Expansions, and Monotonicity -/

section RealScalingAndMono

private lemma sqrt_pow_eq {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    Real.sqrt (y ^ k) = (Real.sqrt y) ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hy m), ih]

private lemma two_mul_sqrt_le_of_four_mul_le_sq {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hxy : 4 * y ≤ x ^ 2) : 2 * Real.sqrt y ≤ x := by
  by_contra hlt; push Not at hlt
  have hsq := pow_lt_pow_left₀ hlt hx (by norm_num : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt hy] at hsq; linarith

private lemma sum_sub_two_pow_mono {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) {ξ₁ ξ₂ : ℝ}
    (h₁ : 2 ≤ ξ₁) (h : ξ₁ ≤ ξ₂) :
    ∑ i ∈ Finset.range (k + 1), f i * (ξ₁ - 2) ^ i ≤
      ∑ i ∈ Finset.range (k + 1), f i * (ξ₂ - 2) ^ i :=
  Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) i) (hf i)

/-- Real homogeneous reduction `U_k(x, y) = √(y ^ k) * U_k(x / √y, 1)` for `0 < y`. -/
theorem bivariateU_eq_sqrt_pow_mul_div (k : ℕ) {x y : ℝ} (hy : 0 < y) :
    bivariateU k x y = Real.sqrt (y ^ k) * bivariateU k (x / Real.sqrt y) 1 := by
  have h := bivariateU_mul_sq k (Real.sqrt y) (x / Real.sqrt y) 1
  rwa [mul_div_cancel₀ x (Real.sqrt_pos.mpr hy).ne', Real.sq_sqrt hy.le, mul_one,
    ← sqrt_pow_eq hy.le k] at h

/-- Real bridge `U_k(x, y) = (√y) ^ k * U_k(x / (2√y))` for `0 < y`. -/
theorem bivariateU_eq_sqrt_pow_mul_U_eval (k : ℕ) {x y : ℝ} (hy : 0 < y) :
    bivariateU k x y = (Real.sqrt y) ^ k * (U ℝ k).eval (x / (2 * Real.sqrt y)) := by
  have h2r : 2 * Real.sqrt y ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hy).ne'
  have h := bivariateU_two_mul_sq k (Real.sqrt y) (x / (2 * Real.sqrt y))
  rwa [mul_div_cancel₀ x h2r, Real.sq_sqrt hy.le] at h

/-- Parabolic boundary evaluation `U_k(2√y, y) = (k + 1) * √(y ^ k)` for `0 ≤ y`. -/
theorem bivariateU_two_mul_sqrt (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    bivariateU k (2 * Real.sqrt y) y = ((k + 1 : ℕ) : ℝ) * Real.sqrt (y ^ k) := by
  have h := bivariateU_two_mul_self_sq k (Real.sqrt y)
  rwa [Real.sq_sqrt hy, ← sqrt_pow_eq hy k] at h

/-- Real homogeneous reduction for `U_k(x, y) - √y * U_{k - 1}(x, y)` when `0 < y`. -/
theorem bivariateU_sub_sqrt_mul_prev_eq (k : ℕ) {x y : ℝ} (hy : 0 < y) :
    bivariateU k x y - Real.sqrt y * bivariateUPrev k x y =
      Real.sqrt (y ^ k) *
        (bivariateU k (x / Real.sqrt y) 1 - bivariateUPrev k (x / Real.sqrt y) 1) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [bivariateUPrev_succ, bivariateUPrev_succ, bivariateU_eq_sqrt_pow_mul_div (m + 1) hy,
      bivariateU_eq_sqrt_pow_mul_div m hy, sqrt_pow_eq hy.le, sqrt_pow_eq hy.le, pow_succ']
    ring

/-- Scaled shifted binomial expansion of `U_k(x, y)` around `x = 2√y` for `0 < y`. -/
theorem bivariateU_eq_sqrt_pow_mul_sum_choose (k : ℕ) {x y : ℝ} (hy : 0 < y) :
    bivariateU k x y = Real.sqrt (y ^ k) * ∑ i ∈ Finset.range (k + 1),
      (Nat.choose (k + i + 1) (2 * i + 1) : ℝ) * (x / Real.sqrt y - 2) ^ i := by
  rw [bivariateU_eq_sqrt_pow_mul_div k hy, bivariateU_one_eq_sum_choose]

/-- Scaled shifted binomial expansion of `U_k(x, y) - √y * U_{k - 1}(x, y)` for `0 < y`. -/
theorem bivariateU_sub_sqrt_mul_prev_eq_sum_choose (k : ℕ) {x y : ℝ} (hy : 0 < y) :
    bivariateU k x y - Real.sqrt y * bivariateUPrev k x y =
      Real.sqrt (y ^ k) * ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k + i) (2 * i) : ℝ) * (x / Real.sqrt y - 2) ^ i := by
  rw [bivariateU_sub_sqrt_mul_prev_eq k hy, bivariateU_one_sub_prev_eq_sum_choose]

/-- Monotonicity of `x ↦ U_k(x, y)` on `[2√y, ∞)` for any fixed `0 ≤ y`. -/
theorem bivariateU_mono_of_two_mul_sqrt_le (k : ℕ) {x₁ x₂ y : ℝ} (hy : 0 ≤ y)
    (hx₁ : 2 * Real.sqrt y ≤ x₁) (hx : x₁ ≤ x₂) :
    bivariateU k x₁ y ≤ bivariateU k x₂ y := by
  rcases hy.eq_or_lt with rfl | hypos
  · rw [Real.sqrt_zero, mul_zero] at hx₁; simpa using pow_le_pow_left₀ hx₁ hx k
  · have hr := Real.sqrt_pos.mpr hypos
    rw [bivariateU_eq_sqrt_pow_mul_sum_choose k hypos,
      bivariateU_eq_sqrt_pow_mul_sum_choose k hypos]
    exact mul_le_mul_of_nonneg_left
      (sum_sub_two_pow_mono (fun _ ↦ Nat.cast_nonneg _) k ((le_div_iff₀ hr).mpr hx₁)
        (div_le_div_of_nonneg_right hx hr.le)) (Real.sqrt_nonneg _)

/-- Nonnegativity of `U_k(x, y)` for `0 ≤ y` and `2√y ≤ x`. -/
theorem bivariateU_nonneg_of_two_mul_sqrt_le (k : ℕ) {x y : ℝ} (hy : 0 ≤ y)
    (hx : 2 * Real.sqrt y ≤ x) : 0 ≤ bivariateU k x y :=
  (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (y ^ k)).trans
    ((bivariateU_two_mul_sqrt k hy).symm.le.trans
      (bivariateU_mono_of_two_mul_sqrt_le k hy (le_refl _) hx))

/-- Monotonicity of `x ↦ U_k(x, y) - √y * U_{k - 1}(x, y)` on `[2√y, ∞)` for `0 ≤ y`. -/
theorem bivariateU_sub_sqrt_mul_prev_mono (k : ℕ) {x₁ x₂ y : ℝ} (hy : 0 ≤ y)
    (hx₁ : 2 * Real.sqrt y ≤ x₁) (hx : x₁ ≤ x₂) :
    bivariateU k x₁ y - Real.sqrt y * bivariateUPrev k x₁ y ≤
      bivariateU k x₂ y - Real.sqrt y * bivariateUPrev k x₂ y := by
  rcases hy.eq_or_lt with rfl | hypos
  · rw [Real.sqrt_zero, mul_zero] at hx₁; simpa using pow_le_pow_left₀ hx₁ hx k
  · have hr := Real.sqrt_pos.mpr hypos
    rw [bivariateU_sub_sqrt_mul_prev_eq_sum_choose k hypos,
      bivariateU_sub_sqrt_mul_prev_eq_sum_choose k hypos]
    exact mul_le_mul_of_nonneg_left
      (sum_sub_two_pow_mono (fun _ ↦ Nat.cast_nonneg _) k ((le_div_iff₀ hr).mpr hx₁)
        (div_le_div_of_nonneg_right hx hr.le)) (Real.sqrt_nonneg _)

/-- Nonnegativity of `U_k(x, y) - √y * U_{k - 1}(x, y)` for `0 ≤ y` and `2√y ≤ x`. -/
theorem bivariateU_sub_sqrt_mul_prev_nonneg (k : ℕ) {x y : ℝ} (hy : 0 ≤ y)
    (hx : 2 * Real.sqrt y ≤ x) :
    0 ≤ bivariateU k x y - Real.sqrt y * bivariateUPrev k x y := by
  have h0 : 0 ≤ bivariateU k (2 * Real.sqrt y) y -
      Real.sqrt y * bivariateUPrev k (2 * Real.sqrt y) y := by
    cases k with
    | zero => simp
    | succ m =>
      rw [bivariateUPrev_succ, bivariateU_two_mul_sqrt (m + 1) hy,
        bivariateU_two_mul_sqrt m hy, sqrt_pow_eq hy, sqrt_pow_eq hy, pow_succ']
      have hsub : ((m + 2 : ℕ) : ℝ) * (Real.sqrt y * Real.sqrt y ^ m) -
          Real.sqrt y * (((m + 1 : ℕ) : ℝ) * Real.sqrt y ^ m) = Real.sqrt y ^ (m + 1) := by
        rw [pow_succ']; push_cast; ring
      rw [hsub]; positivity
  exact h0.trans (bivariateU_sub_sqrt_mul_prev_mono k hy (le_refl _) hx)

/-- Monotonicity of `x ↦ U_k(x, y) - y * U_{k - 1}(x, y)` on `[2√y, ∞)` for `0 ≤ y ≤ 1`. -/
theorem bivariateU_sub_mul_prev_mono_of_two_mul_sqrt_le (k : ℕ) {x₁ x₂ y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx₁ : 2 * Real.sqrt y ≤ x₁) (hx : x₁ ≤ x₂) :
    bivariateU k x₁ y - y * bivariateUPrev k x₁ y ≤
      bivariateU k x₂ y - y * bivariateUPrev k x₂ y := by
  have hdecomp : ∀ z : ℝ, bivariateU k z y - y * bivariateUPrev k z y =
      (bivariateU k z y - Real.sqrt y * bivariateUPrev k z y) +
        ((1 - Real.sqrt y) * Real.sqrt y) * bivariateUPrev k z y := fun z ↦ by
    linear_combination (Real.sq_sqrt hy0) * bivariateUPrev k z y
  rw [hdecomp x₁, hdecomp x₂]
  refine add_le_add (bivariateU_sub_sqrt_mul_prev_mono k hy0 hx₁ hx)
    (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hy1)) (Real.sqrt_nonneg y)))
  cases k with
  | zero => simp
  | succ m => exact bivariateU_mono_of_two_mul_sqrt_le m hy0 hx₁ hx

/-- Nonnegativity of `U_k(x, y)` when `y ≤ 0` and `0 ≤ x`. -/
theorem bivariateU_nonneg_of_nonpos (k : ℕ) {x y : ℝ} (hy : y ≤ 0) (hx : 0 ≤ x) :
    0 ≤ bivariateU k x y := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hx
  | more m ih1 ih2 =>
    rw [bivariateU_add_two]; linarith [mul_nonneg hx ih2, mul_nonneg (neg_nonneg.mpr hy) ih1]

/-- Monotonicity of `x ↦ U_k(x, y)` on `[0, ∞)` when `y ≤ 0`. -/
theorem bivariateU_mono_of_nonpos (k : ℕ) {x₁ x₂ y : ℝ} (hy : y ≤ 0)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) : bivariateU k x₁ y ≤ bivariateU k x₂ y := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hx
  | more m ih1 ih2 =>
    rw [bivariateU_add_two, bivariateU_add_two]
    linarith [mul_le_mul hx ih2 (bivariateU_nonneg_of_nonpos (m + 1) hy hx₁) (hx₁.trans hx),
      mul_le_mul_of_nonneg_left ih1 (neg_nonneg.mpr hy)]

/-- Magnitude invariance under `x ↦ |x|`: `|U_k(|x|, y)| = |U_k(x, y)|`. -/
theorem abs_bivariateU_abs_left (k : ℕ) (x y : ℝ) :
    |bivariateU k |x| y| = |bivariateU k x y| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, bivariateU_neg_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]

/-- When `y ≤ 0`, `|U_k(x, y)| = U_k(|x|, y)`. -/
theorem abs_bivariateU_eq_of_nonpos (k : ℕ) {x y : ℝ} (hy : y ≤ 0) :
    |bivariateU k x y| = bivariateU k |x| y := by
  rw [← abs_bivariateU_abs_left, abs_of_nonneg (bivariateU_nonneg_of_nonpos k hy (abs_nonneg x))]

/-- Inequality form `|U_k(x, y)| ≤ U_k(|x|, y)` when `y ≤ 0`. -/
theorem abs_bivariateU_le_of_nonpos (k : ℕ) {x y : ℝ} (hy : y ≤ 0) :
    |bivariateU k x y| ≤ bivariateU k |x| y :=
  (abs_bivariateU_eq_of_nonpos k hy).le

/-- Nonnegativity of `U_k(x, y) - y * U_{k - 1}(x, y)` when `y ≤ 0` and `0 ≤ x`. -/
theorem bivariateU_sub_mul_prev_nonneg_of_nonpos (k : ℕ) {x y : ℝ} (hy : y ≤ 0) (hx : 0 ≤ x) :
    0 ≤ bivariateU k x y - y * bivariateUPrev k x y := by
  have h2 : 0 ≤ (-y) * bivariateUPrev k x y := by
    refine mul_nonneg (neg_nonneg.mpr hy) ?_
    cases k with
    | zero => simp
    | succ m => exact bivariateU_nonneg_of_nonpos m hy hx
  linarith [bivariateU_nonneg_of_nonpos k hy hx]

/-- Monotonicity of `x ↦ U_k(x, y) - y * U_{k - 1}(x, y)` on `[0, ∞)` when `y ≤ 0`. -/
theorem bivariateU_sub_mul_prev_mono_of_nonpos (k : ℕ) {x₁ x₂ y : ℝ} (hy : y ≤ 0)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    bivariateU k x₁ y - y * bivariateUPrev k x₁ y ≤
      bivariateU k x₂ y - y * bivariateUPrev k x₂ y := by
  have h2 : (-y) * bivariateUPrev k x₁ y ≤ (-y) * bivariateUPrev k x₂ y := by
    refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr hy)
    cases k with
    | zero => simp
    | succ m => exact bivariateU_mono_of_nonpos m hy hx₁ hx
  linarith [bivariateU_mono_of_nonpos k hy hx₁ hx]

end RealScalingAndMono

/-! ### Section 4: Sharp Analytic Bounds and Counterexample -/

section RealBounds

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
    calc
      |Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((m : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((m : ℝ) * θ)| * |Real.sin θ| := by
          simpa only [abs_mul] using abs_add_le
            (Real.sin ((m : ℝ) * θ) * Real.cos θ) (Real.cos ((m : ℝ) * θ) * Real.sin θ)
      _ ≤ |Real.sin ((m : ℝ) * θ)| * 1 + 1 * |Real.sin θ| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ ≤ ((m + 1 : ℕ) : ℝ) * |Real.sin θ| := by push_cast; linarith

private lemma abs_U_eval_le_succ (k : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |(U ℝ k).eval z| ≤ ((k + 1 : ℕ) : ℝ) := by
  rcases abs_le.mp hz with ⟨hz1, hz2⟩
  rcases eq_or_lt_of_le hz1 with rfl | hz1'
  · rw [← bivariateU_two_mul_one, show (2 : ℝ) * (-1) = -(2 * 1) by ring,
      bivariateU_neg_left, bivariateU_two_mul_one, U_eval_one, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
    push_cast; rw [abs_of_nonneg (by positivity)]
  · rcases eq_or_lt_of_le hz2 with rfl | hz2'
    · rw [U_eval_one]; push_cast; rw [abs_of_nonneg (by positivity)]
    · set θ := Real.arccos z
      have hsin_pos : 0 < Real.sin θ := by
        rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith)
      have htrig := U_real_cos θ k
      rw [Real.cos_arccos hz1'.le hz2'.le] at htrig
      have habs : |(U ℝ k).eval z| * Real.sin θ ≤ ((k + 1 : ℕ) : ℝ) * Real.sin θ := by
        calc
          |(U ℝ k).eval z| * Real.sin θ
            = |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := by
              rw [← abs_of_pos hsin_pos, ← abs_mul, htrig]; push_cast; rfl
          _ ≤ ((k + 1 : ℕ) : ℝ) * Real.sin θ := by
              simpa only [abs_of_pos hsin_pos] using abs_sin_nat_mul_le (k + 1) θ
      exact le_of_mul_le_mul_right habs hsin_pos

/-- Parabolic-domain bound: whenever `x ^ 2 ≤ 4 * y`, `|U_k(x, y)| ≤ (k + 1) * √(y ^ k)`. -/
theorem abs_bivariateU_le_of_sq_le_four_mul (k : ℕ) {x y : ℝ} (hxy : x ^ 2 ≤ 4 * y) :
    |bivariateU k x y| ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (y ^ k) := by
  have hy : 0 ≤ y := by nlinarith [sq_nonneg x]
  rcases hy.eq_or_lt with rfl | hypos
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x]
    subst hx0; cases k <;> simp
  · rw [bivariateU_eq_sqrt_pow_mul_U_eval k hypos, abs_mul,
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg y) k), ← sqrt_pow_eq hypos.le k,
      mul_comm _ (Real.sqrt (y ^ k))]
    refine mul_le_mul_of_nonneg_left (abs_U_eval_le_succ k ?_) (Real.sqrt_nonneg _)
    have h2r : 0 < 2 * Real.sqrt y := by positivity
    rw [abs_div, abs_of_pos h2r, div_le_one h2r]
    have hsq : |x| ^ 2 ≤ (2 * Real.sqrt y) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hypos.le]; linarith
    nlinarith [abs_nonneg x]

/-- Parabolic-domain bound in boundary-evaluation form: `|U_k(x, y)| ≤ U_k(2√y, y)` for
`x ^ 2 ≤ 4 * y`. -/
theorem abs_bivariateU_le_two_mul_sqrt (k : ℕ) {x y : ℝ} (hxy : x ^ 2 ≤ 4 * y) :
    |bivariateU k x y| ≤ bivariateU k (2 * Real.sqrt y) y := by
  rw [bivariateU_two_mul_sqrt k (by nlinarith [sq_nonneg x])]
  exact abs_bivariateU_le_of_sq_le_four_mul k hxy

/-- Triangular-cone bound: whenever `|x| ≤ 1 + y` (which implies `-1 ≤ y`),
`|U_k(x, y)| ≤ U_k(1 + y, y) = ∑_{j = 0}^k y ^ j`. -/
theorem abs_bivariateU_le_eval_one_add (k : ℕ) {x y : ℝ} (hx : |x| ≤ 1 + y) :
    |bivariateU k x y| ≤ bivariateU k (1 + y) y := by
  rcases le_or_gt y 0 with hy0 | hypos
  · exact (abs_bivariateU_le_of_nonpos k hy0).trans
      (bivariateU_mono_of_nonpos k hy0 (abs_nonneg x) hx)
  · have h2sqrt : 2 * Real.sqrt y ≤ 1 + y := by
      nlinarith [sq_nonneg (1 - Real.sqrt y), Real.sq_sqrt hypos.le]
    rcases le_or_gt (|x|) (2 * Real.sqrt y) with hlo | hhi
    · have hxsq : x ^ 2 ≤ 4 * y := by
        have h1 := pow_le_pow_left₀ (abs_nonneg x) hlo 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hypos.le] at h1; linarith
      exact (abs_bivariateU_le_two_mul_sqrt k hxsq).trans
        (bivariateU_mono_of_two_mul_sqrt_le k hypos.le (le_refl _) h2sqrt)
    · rw [← abs_bivariateU_abs_left,
        abs_of_nonneg (bivariateU_nonneg_of_two_mul_sqrt_le k hypos.le hhi.le)]
      exact bivariateU_mono_of_two_mul_sqrt_le k hypos.le hhi.le hx

/-- Exact damped bound: for `y ≤ 1` and `|x| ≤ 1 + y` (so `-1 ≤ y ≤ 1`),
`|U_k(x, y) * (1 - y)| ≤ 1 - y ^ (k + 1)`. -/
theorem abs_bivariateU_mul_one_sub_le_one_sub_pow (k : ℕ) {x y : ℝ}
    (hy : y ≤ 1) (hx : |x| ≤ 1 + y) :
    |bivariateU k x y * (1 - y)| ≤ 1 - y ^ (k + 1) := by
  have h1y : 0 ≤ 1 - y := by linarith
  rw [abs_mul, abs_of_nonneg h1y, ← bivariateU_one_add_mul_one_sub k y]
  exact mul_le_mul_of_nonneg_right (abs_bivariateU_le_eval_one_add k hx) h1y

/-- Uniform bound `|U_k(x, y) * (1 - y)| ≤ 2` for `|y| ≤ 1` and `|x| ≤ 1 + y`. -/
theorem abs_bivariateU_mul_one_sub_le_two (k : ℕ) {x y : ℝ}
    (hy : |y| ≤ 1) (hx : |x| ≤ 1 + y) :
    |bivariateU k x y * (1 - y)| ≤ 2 := by
  have hp : |y ^ (k + 1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg y) hy
  linarith [(abs_le.mp hp).1, abs_bivariateU_mul_one_sub_le_one_sub_pow k (abs_le.mp hy).2 hx]

/-- Strict uniform bound `|U_k(x, y) * (1 - y)| < 2` for `|y| < 1` and `|x| ≤ 1 + y`. -/
theorem abs_bivariateU_mul_one_sub_lt_two (k : ℕ) {x y : ℝ}
    (hy : |y| < 1) (hx : |x| ≤ 1 + y) :
    |bivariateU k x y * (1 - y)| < 2 := by
  have hp : |y ^ (k + 1)| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg y) hy (Nat.succ_ne_zero k)
  linarith [(abs_lt.mp hp).1, abs_bivariateU_mul_one_sub_le_one_sub_pow k (abs_lt.mp hy).2.le hx]

/-- Sharp bound `|U_k(x, y) * (1 - y)| ≤ 1` when `0 ≤ y ≤ 1` and `|x| ≤ 1 + y`. -/
theorem abs_bivariateU_mul_one_sub_le_one (k : ℕ) {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : |x| ≤ 1 + y) :
    |bivariateU k x y * (1 - y)| ≤ 1 := by
  linarith [pow_nonneg hy0 (k + 1), abs_bivariateU_mul_one_sub_le_one_sub_pow k hy1 hx]

/-- Sharp lower-truncated bound: if `y_min ≤ 0`, `y_min ≤ y ≤ 1`, and `|x| ≤ 1 + y`, then
`|U_k(x, y) * (1 - y)| ≤ 1 - y_min`. -/
theorem abs_bivariateU_mul_one_sub_le_sub_lower (k : ℕ) {x y y_min : ℝ}
    (hmin0 : y_min ≤ 0) (hy_lo : y_min ≤ y) (hy1 : y ≤ 1) (hx : |x| ≤ 1 + y) :
    |bivariateU k x y * (1 - y)| ≤ 1 - y_min := by
  have hbase := abs_bivariateU_mul_one_sub_le_one_sub_pow k hy1 hx
  rcases le_or_gt 0 y with hy0 | hyneg
  · linarith [pow_nonneg hy0 (k + 1)]
  · have habs_le : |y| ≤ 1 := abs_le.mpr ⟨by linarith [abs_nonneg x], hy1⟩
    have hpow_le : |y ^ (k + 1)| ≤ -y := by
      rw [abs_pow, pow_succ]
      calc
        |y| ^ k * |y| ≤ 1 * |y| :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg y) habs_le) (abs_nonneg y)
        _ = -y := by rw [one_mul, abs_of_neg hyneg]
    linarith [(neg_le_abs _).trans hpow_le]

/-- Explicit evaluation `|U_0(0, -1 / 2) * (1 - (-1 / 2))| = 3 / 2`. -/
theorem bivariateU_zero_mul_one_sub_neg_half :
    |bivariateU 0 (0 : ℝ) (-1 / 2) * (1 - (-1 / 2))| = 3 / 2 := by norm_num

/-- Counterexample showing that `|U_k(x, y) * (1 - y)|` exceeds `1` on the open diamond
`Δ = {(x, y) | |y| < 1 ∧ |x| < y + 1}` when `y < 0`: at `(k, x, y) = (0, 0, -1 / 2)`, all open
diamond hypotheses hold while `|U_0(0, -1 / 2) * (1 - (-1 / 2))| = 3 / 2 > 1`. -/
theorem abs_bivariateU_zero_mul_one_sub_neg_half_gt_one :
    |(-1 / 2 : ℝ)| < 1 ∧ |(0 : ℝ)| < -1 / 2 + 1 ∧
      1 < |bivariateU 0 (0 : ℝ) (-1 / 2) * (1 - (-1 / 2))| := by
  rw [bivariateU_zero_mul_one_sub_neg_half]; norm_num

/-- Sharp difference bound at `y = 1`: for all `k : ℕ` and `-2 < x ≤ 2`,
`|U_k(x, 1) - U_{k - 1}(x, 1)| ≤ 2 / √(2 + x)`. -/
theorem abs_bivariateU_one_sub_prev_le (k : ℕ) {x : ℝ} (hx1 : -2 < x) (hx2 : x ≤ 2) :
    |bivariateU k x 1 - bivariateUPrev k x 1| ≤ 2 / Real.sqrt (2 + x) := by
  have hsqrt_pos : 0 < Real.sqrt (2 + x) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le : Real.sqrt (2 + x) ≤ 2 :=
    (Real.sqrt_le_sqrt (by linarith : 2 + x ≤ 2 ^ 2)).trans (Real.sqrt_sq (by norm_num)).le
  cases k with
  | zero =>
    simp only [bivariateU_zero, bivariateUPrev_zero, sub_zero, abs_one]
    rwa [one_le_div hsqrt_pos]
  | succ m =>
    rcases eq_or_lt_of_le hx2 with rfl | hx2_lt
    · rw [bivariateU_one_sub_prev_eq_sum_choose (m + 1) 2, Finset.sum_range_succ' _ (m + 1),
        Finset.sum_eq_zero fun i _ ↦ by simp]
      simp only [zero_add, Nat.add_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, mul_one, abs_one]
      rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), div_self two_ne_zero]
    · set θ := Real.arccos (x / 2)
      have hcos : Real.cos θ = x / 2 := Real.cos_arccos (by linarith) (by linarith)
      have hc_nonneg : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.arccos_nonneg (x / 2), Real.pi_pos],
         by linarith [Real.arccos_le_pi (x / 2)]⟩
      have hc_sq : (2 * Real.cos (θ / 2)) ^ 2 = 2 + x := by
        have hd : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
          rw [← Real.cos_two_mul]; congr 1; ring
        nlinarith [hcos, hd]
      have hsqrt_eq : Real.sqrt (2 + x) = 2 * Real.cos (θ / 2) := by
        rw [← hc_sq, Real.sqrt_sq (by positivity)]
      have hs_sq : (2 * Real.sin (θ / 2)) ^ 2 = 2 - x := by
        nlinarith [hc_sq, Real.sin_sq_add_cos_sq (θ / 2)]
      have hsin_half_ne : Real.sin (θ / 2) ≠ 0 := fun hs0 ↦ by rw [hs0] at hs_sq; linarith
      have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        conv_lhs => rw [show θ = θ / 2 + θ / 2 by ring, Real.sin_add]
        ring
      have htrig : (bivariateU (m + 1) x 1 - bivariateUPrev (m + 1) x 1) * Real.sin θ =
          2 * Real.cos (((m : ℝ) + 3 / 2) * θ) * Real.sin (θ / 2) := by
        rw [bivariateUPrev_succ, show x = 2 * Real.cos θ by linarith,
          bivariateU_two_mul_one, bivariateU_two_mul_one, sub_mul, U_real_cos, U_real_cos,
          show (((m + 1 : ℕ) : ℤ) + 1 : ℝ) * θ = ((m : ℝ) + 3 / 2) * θ + θ / 2 by push_cast; ring,
          show (((m : ℕ) : ℤ) + 1 : ℝ) * θ = ((m : ℝ) + 3 / 2) * θ - θ / 2 by push_cast; ring,
          Real.sin_add, Real.sin_sub]
        ring
      have hprod : (bivariateU (m + 1) x 1 - bivariateUPrev (m + 1) x 1) * Real.cos (θ / 2) =
          Real.cos (((m : ℝ) + 3 / 2) * θ) := by
        apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hsin_half_ne)
        calc
          (bivariateU (m + 1) x 1 - bivariateUPrev (m + 1) x 1) * Real.cos (θ / 2) *
              (2 * Real.sin (θ / 2))
            = (bivariateU (m + 1) x 1 - bivariateUPrev (m + 1) x 1) * Real.sin θ := by
                rw [hsin_double]; ring
          _ = Real.cos (((m : ℝ) + 3 / 2) * θ) * (2 * Real.sin (θ / 2)) := by rw [htrig]; ring
      refine (le_div_iff₀ hsqrt_pos).mpr ?_
      rw [hsqrt_eq]
      have hle :
          |bivariateU (m + 1) x 1 - bivariateUPrev (m + 1) x 1| * Real.cos (θ / 2) ≤ 1 := by
        rw [← abs_of_nonneg hc_nonneg, ← abs_mul, hprod]; exact Real.abs_cos_le_one _
      linarith

/-- Scaled parabolic difference bound: whenever `0 ≤ x` and `x ^ 2 ≤ 4 * y`,
`|U_k(x, y) - √y * U_{k - 1}(x, y)| ≤ √(2 * y ^ k)`. -/
theorem abs_bivariateU_sub_sqrt_mul_prev_le (k : ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ^ 2 ≤ 4 * y) :
    |bivariateU k x y - Real.sqrt y * bivariateUPrev k x y| ≤ Real.sqrt (2 * y ^ k) := by
  have hy : 0 ≤ y := by nlinarith [sq_nonneg x]
  rcases hy.eq_or_lt with rfl | hypos
  · have hx_eq : x = 0 := by nlinarith [sq_nonneg x]
    subst hx_eq; cases k <;> simp
  · have hr_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
    have hxi_nonneg : 0 ≤ x / Real.sqrt y := div_nonneg hx0 hr_pos.le
    have hxi_le_two : x / Real.sqrt y ≤ 2 := by
      rw [div_le_iff₀ hr_pos]
      have hsq : x ^ 2 ≤ (2 * Real.sqrt y) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hypos.le]; linarith
      nlinarith
    rw [bivariateU_sub_sqrt_mul_prev_eq k hypos, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_comm (2 : ℝ) (y ^ k), Real.sqrt_mul (pow_nonneg hypos.le k)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc
      |bivariateU k (x / Real.sqrt y) 1 - bivariateUPrev k (x / Real.sqrt y) 1|
        ≤ 2 / Real.sqrt (2 + x / Real.sqrt y) :=
          abs_bivariateU_one_sub_prev_le k (by linarith) hxi_le_two
      _ ≤ 2 / Real.sqrt 2 :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
            (Real.sqrt_le_sqrt (by linarith))
      _ = Real.sqrt 2 :=
          div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne' |>.mpr
            (Real.mul_self_sqrt (by norm_num)).symm

private lemma pow_mul_one_add_nat_mul_sub_le_one (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    r ^ m * (1 + (m : ℝ) * (1 - r)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hstep : r * (1 + ((n + 1 : ℕ) : ℝ) * (1 - r)) ≤ 1 + (n : ℝ) * (1 - r) := by
      have hsq : 0 ≤ ((n + 1 : ℕ) : ℝ) * (1 - r) ^ 2 := by positivity
      push_cast at hsq ⊢; nlinarith
    calc
      r ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * (1 - r))
        = r ^ n * (r * (1 + ((n + 1 : ℕ) : ℝ) * (1 - r))) := by rw [pow_succ]; ring
      _ ≤ r ^ n * (1 + (n : ℝ) * (1 - r)) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hr0 n)
      _ ≤ 1 := ih

private lemma pow_mul_sqrt_two_add_nat_mul_sub_le (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ m * (Real.sqrt 2 + (m : ℝ) * (1 - r)) ≤ Real.sqrt 2 := by
  have hs2 := one_le_sqrt_two
  have h1r : 0 ≤ (m : ℝ) * (1 - r) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
  calc
    r ^ m * (Real.sqrt 2 + (m : ℝ) * (1 - r))
      ≤ r ^ m * (Real.sqrt 2 + Real.sqrt 2 * ((m : ℝ) * (1 - r))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hr0 m)
    _ = Real.sqrt 2 * (r ^ m * (1 + (m : ℝ) * (1 - r))) := by ring
    _ ≤ Real.sqrt 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_mul_one_add_nat_mul_sub_le_one m hr0) (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 := mul_one _

/-- Uniform `√2` bound on the parabolic region: whenever `y ≤ 1`, `0 ≤ x`, and `x ^ 2 ≤ 4 * y`,
`|U_k(x, y) - y * U_{k - 1}(x, y)| ≤ √2`. -/
theorem abs_bivariateU_sub_mul_prev_le_of_sq_le_four_mul (k : ℕ) {x y : ℝ}
    (hy1 : y ≤ 1) (hx0 : 0 ≤ x) (hxy : x ^ 2 ≤ 4 * y) :
    |bivariateU k x y - y * bivariateUPrev k x y| ≤ Real.sqrt 2 := by
  have hy0 : 0 ≤ y := by nlinarith [sq_nonneg x]
  cases k with
  | zero => simp
  | succ m =>
    set r := Real.sqrt y
    have hr0 : 0 ≤ r := Real.sqrt_nonneg y
    have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hy1
    have hsplit : bivariateU (m + 1) x y - y * bivariateUPrev (m + 1) x y =
        (bivariateU (m + 1) x y - r * bivariateUPrev (m + 1) x y) +
          (1 - r) * r * bivariateU m x y := by
      rw [bivariateUPrev_succ]; linear_combination (Real.sq_sqrt hy0) * bivariateU m x y
    have hb1 : |bivariateU (m + 1) x y - r * bivariateUPrev (m + 1) x y| ≤
        Real.sqrt 2 * r ^ (m + 1) := by
      simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_pow_eq hy0] using
        abs_bivariateU_sub_sqrt_mul_prev_le (m + 1) hx0 hxy
    have hb2 : |(1 - r) * r * bivariateU m x y| ≤ ((m + 1 : ℕ) : ℝ) * (1 - r) * r ^ (m + 1) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) hr0)]
      calc
        (1 - r) * r * |bivariateU m x y|
          ≤ (1 - r) * r * (((m + 1 : ℕ) : ℝ) * Real.sqrt (y ^ m)) :=
            mul_le_mul_of_nonneg_left (abs_bivariateU_le_of_sq_le_four_mul m hxy)
              (mul_nonneg (by linarith) hr0)
        _ = ((m + 1 : ℕ) : ℝ) * (1 - r) * r ^ (m + 1) := by rw [sqrt_pow_eq hy0, pow_succ']; ring
    calc
      |bivariateU (m + 1) x y - y * bivariateUPrev (m + 1) x y|
        ≤ Real.sqrt 2 * r ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (1 - r) * r ^ (m + 1) := by
          rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
      _ = r ^ (m + 1) * (Real.sqrt 2 + ((m + 1 : ℕ) : ℝ) * (1 - r)) := by ring
      _ ≤ Real.sqrt 2 := pow_mul_sqrt_two_add_nat_mul_sub_le (m + 1) hr0 hr1

/-- Lower monotonicity bound on `[2√y, ∞)` for `0 ≤ y ≤ 1`:
`U_k(2√y, y) - y * U_{k - 1}(2√y, y) ≤ U_k(x, y) - y * U_{k - 1}(x, y)`. -/
theorem bivariateU_two_mul_sqrt_sub_le_sub_mul_prev (k : ℕ) {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : 2 * Real.sqrt y ≤ x) :
    bivariateU k (2 * Real.sqrt y) y - y * bivariateUPrev k (2 * Real.sqrt y) y ≤
      bivariateU k x y - y * bivariateUPrev k x y :=
  bivariateU_sub_mul_prev_mono_of_two_mul_sqrt_le k hy0 hy1 (le_refl _) hx

/-- Upper monotonicity bound on `[2√y, 1 + y]` for `0 ≤ y ≤ 1`:
`U_k(x, y) - y * U_{k - 1}(x, y) ≤ U_k(1 + y, y) - y * U_{k - 1}(1 + y, y)`. -/
theorem bivariateU_sub_mul_prev_le_one_add (k : ℕ) {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx1 : 2 * Real.sqrt y ≤ x) (hx2 : x ≤ 1 + y) :
    bivariateU k x y - y * bivariateUPrev k x y ≤
      bivariateU k (1 + y) y - y * bivariateUPrev k (1 + y) y :=
  bivariateU_sub_mul_prev_mono_of_two_mul_sqrt_le k hy0 hy1 hx1 hx2

/-- Explicit lower bound for `U_k(x, y) - y * U_{k - 1}(x, y)` when `0 ≤ y ≤ 1` and `2√y ≤ x`:
`√(y ^ k) * ((k + 1) * (1 - √y) + √y) ≤ U_k(x, y) - y * U_{k - 1}(x, y)`. -/
theorem sqrt_pow_mul_le_bivariateU_sub_mul_prev (k : ℕ) {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : 2 * Real.sqrt y ≤ x) :
    Real.sqrt (y ^ k) * (((k + 1 : ℕ) : ℝ) * (1 - Real.sqrt y) + Real.sqrt y) ≤
      bivariateU k x y - y * bivariateUPrev k x y := by
  have heval : bivariateU k (2 * Real.sqrt y) y - y * bivariateUPrev k (2 * Real.sqrt y) y =
      Real.sqrt (y ^ k) * (((k + 1 : ℕ) : ℝ) * (1 - Real.sqrt y) + Real.sqrt y) := by
    cases k with
    | zero => simp
    | succ m =>
      rw [bivariateUPrev_succ, bivariateU_two_mul_sqrt (m + 1) hy0,
        bivariateU_two_mul_sqrt m hy0, sqrt_pow_eq hy0, sqrt_pow_eq hy0, pow_succ']
      push_cast; linear_combination (Real.sq_sqrt hy0) * (((m : ℝ) + 1) * Real.sqrt y ^ m)
  rw [← heval]; exact bivariateU_two_mul_sqrt_sub_le_sub_mul_prev k hy0 hy1 hx

/-- Nonnegativity `0 ≤ U_k(x, y) - y * U_{k - 1}(x, y)` when `0 ≤ y ≤ 1` and `2√y ≤ x`. -/
theorem bivariateU_sub_mul_prev_nonneg_of_two_mul_sqrt_le (k : ℕ) {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : 2 * Real.sqrt y ≤ x) :
    0 ≤ bivariateU k x y - y * bivariateUPrev k x y := by
  refine le_trans ?_ (sqrt_pow_mul_le_bivariateU_sub_mul_prev k hy0 hy1 hx)
  have hr1 : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy1
  exact mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Real.sqrt_nonneg y))

/-- Upper bound `U_k(x, y) - y * U_{k - 1}(x, y) ≤ 1` when `0 ≤ y ≤ 1` and `2√y ≤ x ≤ 1 + y`. -/
theorem bivariateU_sub_mul_prev_le_one_of_two_mul_sqrt_le (k : ℕ) {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx1 : 2 * Real.sqrt y ≤ x) (hx2 : x ≤ 1 + y) :
    bivariateU k x y - y * bivariateUPrev k x y ≤ 1 := by
  simpa only [bivariateU_one_add_sub_mul_prev] using
    bivariateU_sub_mul_prev_le_one_add k hy0 hy1 hx1 hx2

/-- Upper bound `U_k(x, y) - y * U_{k - 1}(x, y) ≤ 1` when `y ≤ 0` and `0 ≤ x ≤ 1 + y`. -/
theorem bivariateU_sub_mul_prev_le_one_of_nonpos (k : ℕ) {x y : ℝ}
    (hy0 : y ≤ 0) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 + y) :
    bivariateU k x y - y * bivariateUPrev k x y ≤ 1 := by
  simpa only [bivariateU_one_add_sub_mul_prev] using
    bivariateU_sub_mul_prev_mono_of_nonpos k hy0 hx0 hx1

/-- Global `√2` bound for `U_k(x, y) - y * U_{k - 1}(x, y)` on the closed half-diamond
`y ≤ 1`, `0 ≤ x ≤ 1 + y` (which implies `-1 ≤ y`). -/
theorem abs_bivariateU_sub_mul_prev_le_sqrt_two (k : ℕ) {x y : ℝ}
    (hy2 : y ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 + y) :
    |bivariateU k x y - y * bivariateUPrev k x y| ≤ Real.sqrt 2 := by
  rcases le_or_gt y 0 with hy0 | hypos
  · exact (abs_le.mpr ⟨by linarith [bivariateU_sub_mul_prev_nonneg_of_nonpos k hy0 hx0],
      bivariateU_sub_mul_prev_le_one_of_nonpos k hy0 hx0 hx1⟩).trans one_le_sqrt_two
  · rcases le_or_gt (x ^ 2) (4 * y) with hpara | hhyp
    · exact abs_bivariateU_sub_mul_prev_le_of_sq_le_four_mul k hy2 hx0 hpara
    · have hx_ge := two_mul_sqrt_le_of_four_mul_le_sq hypos.le hx0 hhyp.le
      exact (abs_le.mpr
        ⟨by linarith [bivariateU_sub_mul_prev_nonneg_of_two_mul_sqrt_le k hypos.le hy2 hx_ge],
         bivariateU_sub_mul_prev_le_one_of_two_mul_sqrt_le k hypos.le hy2 hx_ge hx1⟩).trans
        one_le_sqrt_two

private lemma bivariateU_one_add_le_one_of_nonpos (k : ℕ) {y : ℝ} (hy1 : -1 ≤ y) (hy0 : y ≤ 0) :
    bivariateU k (1 + y) y ≤ 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hy0]
  | more m ih1 _ =>
    have hrec : bivariateU (m + 2) (1 + y) y = 1 + y + y ^ 2 * bivariateU m (1 + y) y := by
      rw [bivariateU_one_add (m + 2), bivariateU_one_add m, Finset.sum_range_succ' _ (m + 2),
        Finset.sum_range_succ' _ (m + 1), pow_zero, pow_one, Finset.mul_sum,
        Finset.sum_congr rfl fun i _ ↦ (by ring : y ^ 2 * y ^ i = y ^ (i + 1 + 1))]
      ring
    rw [hrec]; nlinarith [mul_le_mul_of_nonneg_left ih1 (sq_nonneg y)]

/-- Sharp unit bound outside the open parabola: whenever `y ≤ 1`, `0 ≤ x ≤ 1 + y`, and
`4 * y ≤ x ^ 2`, one has `|U_k(x, y) - U_{k - 1}(x, y)| ≤ 1`. -/
theorem abs_bivariateU_sub_prev_le_one_of_four_mul_le_sq (k : ℕ) {x y : ℝ}
    (hy2 : y ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 + y) (hxy : 4 * y ≤ x ^ 2) :
    |bivariateU k x y - bivariateUPrev k x y| ≤ 1 := by
  have hy1 : -1 ≤ y := by linarith
  rcases le_or_gt y 0 with hy0 | hypos
  · have hu0 := bivariateU_nonneg_of_nonpos k hy0 hx0
    have hu1 := (bivariateU_mono_of_nonpos k hy0 hx0 hx1).trans
      (bivariateU_one_add_le_one_of_nonpos k hy1 hy0)
    have hp : 0 ≤ bivariateUPrev k x y ∧ bivariateUPrev k x y ≤ 1 := by
      cases k with
      | zero => simp
      | succ m =>
        exact ⟨bivariateU_nonneg_of_nonpos m hy0 hx0,
          (bivariateU_mono_of_nonpos m hy0 hx0 hx1).trans
            (bivariateU_one_add_le_one_of_nonpos m hy1 hy0)⟩
    exact abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  · have hx_ge := two_mul_sqrt_le_of_four_mul_le_sq hypos.le hx0 hxy
    have ha0 := bivariateU_sub_mul_prev_nonneg_of_two_mul_sqrt_le k hypos.le hy2 hx_ge
    have ha1 := bivariateU_sub_mul_prev_le_one_of_two_mul_sqrt_le k hypos.le hy2 hx_ge hx1
    have hb : 0 ≤ bivariateUPrev k x y * (1 - y) ∧ bivariateUPrev k x y * (1 - y) ≤ 1 := by
      cases k with
      | zero => simp
      | succ m =>
        exact ⟨mul_nonneg (bivariateU_nonneg_of_two_mul_sqrt_le m hypos.le hx_ge) (by linarith),
          (le_abs_self _).trans
            (abs_bivariateU_mul_one_sub_le_one m hypos.le hy2 (abs_le.mpr ⟨by linarith, hx1⟩))⟩
    rw [show bivariateU k x y - bivariateUPrev k x y =
        (bivariateU k x y - y * bivariateUPrev k x y) - bivariateUPrev k x y * (1 - y) by ring]
    exact abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-- Global `√2` bound for the first difference `U_k(x, y) - U_{k - 1}(x, y)` on the closed
half-diamond `y ≤ 1`, `0 ≤ x ≤ 1 + y` (which implies `-1 ≤ y`). -/
theorem abs_bivariateU_sub_prev_le_sqrt_two (k : ℕ) {x y : ℝ}
    (hy2 : y ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 + y) :
    |bivariateU k x y - bivariateUPrev k x y| ≤ Real.sqrt 2 := by
  rcases le_or_gt (4 * y) (x ^ 2) with hhyp | hpara
  · exact (abs_bivariateU_sub_prev_le_one_of_four_mul_le_sq k hy2 hx0 hx1 hhyp).trans
      one_le_sqrt_two
  · cases k with
    | zero => simp
    | succ m =>
      have hy0 : 0 ≤ y := by nlinarith [sq_nonneg x]
      set r := Real.sqrt y
      have hr0 : 0 ≤ r := Real.sqrt_nonneg y
      have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hy2
      have hsplit : bivariateU (m + 1) x y - bivariateUPrev (m + 1) x y =
          (bivariateU (m + 1) x y - r * bivariateUPrev (m + 1) x y) -
            (1 - r) * bivariateU m x y := by rw [bivariateUPrev_succ]; ring
      have hb1 : |bivariateU (m + 1) x y - r * bivariateUPrev (m + 1) x y| ≤
          Real.sqrt 2 * r ^ (m + 1) := by
        simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_pow_eq hy0] using
          abs_bivariateU_sub_sqrt_mul_prev_le (m + 1) hx0 hpara.le
      have hb2 : |(1 - r) * bivariateU m x y| ≤ ((m + 1 : ℕ) : ℝ) * (1 - r) * r ^ m := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        calc
          (1 - r) * |bivariateU m x y|
            ≤ (1 - r) * (((m + 1 : ℕ) : ℝ) * Real.sqrt (y ^ m)) :=
              mul_le_mul_of_nonneg_left (abs_bivariateU_le_of_sq_le_four_mul m hpara.le)
                (by linarith)
          _ = ((m + 1 : ℕ) : ℝ) * (1 - r) * r ^ m := by rw [sqrt_pow_eq hy0]; ring
      have hlin : Real.sqrt 2 * r + ((m + 1 : ℕ) : ℝ) * (1 - r) ≤
          Real.sqrt 2 + (m : ℝ) * (1 - r) := by push_cast; nlinarith [one_le_sqrt_two, hr1]
      calc
        |bivariateU (m + 1) x y - bivariateUPrev (m + 1) x y|
          ≤ Real.sqrt 2 * r ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (1 - r) * r ^ m := by
            rw [hsplit]; exact (abs_sub _ _).trans (add_le_add hb1 hb2)
        _ = r ^ m * (Real.sqrt 2 * r + ((m + 1 : ℕ) : ℝ) * (1 - r)) := by rw [pow_succ]; ring
        _ ≤ r ^ m * (Real.sqrt 2 + (m : ℝ) * (1 - r)) :=
            mul_le_mul_of_nonneg_left hlin (pow_nonneg hr0 m)
        _ ≤ Real.sqrt 2 := pow_mul_sqrt_two_add_nat_mul_sub_le m hr0 hr1

end RealBounds

end Polynomial.Chebyshev
