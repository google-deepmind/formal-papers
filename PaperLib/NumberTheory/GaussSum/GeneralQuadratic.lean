module

public import PaperLib.NumberTheory.GaussSum.Basic
public import PaperLib.NumberTheory.GaussSum.LinearQuadratic

import PaperLib.Algebra.Group.ForwardDifference
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import PaperLib.NumberTheory.GaussSum.JacobiKloosterman
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# General-Modulus Linear-Quadratic Gauss Bounds and Quadratic Weyl Sums

This module extends the linear-quadratic Gauss sum theory from
`PaperLib.NumberTheory.GaussSum.LinearQuadratic` to arbitrary natural moduli via a direct bridge
to `GaussSum.genQuadGaussSum` and the Weyl-squaring norm bound
`GaussSum.norm_sq_genQuadGaussSum_le`, introduces the canonical quadratic Weyl sum
`GaussSum.quadWeylSum` with its complete periodicity, continuity, Lipschitz, and step-dilation API,
establishes the odd-denominator major-arc lower bound `GaussSum.norm_quadWeylSum_ge_of_odd` via
Abel summation and residue-remainder splitting, and proves the classical Weyl-squaring upper bounds
`GaussSum.norm_sq_quadWeylSum_le_of_rat_approx` and
`GaussSum.norm_quadWeylSum_self_le_of_rat_approx` under coprime rational approximation.

## Main declarations

- `GaussSum.linQuadGaussSum_eq_genQuadGaussSum`, `GaussSum.norm_sq_linQuadGaussSum_le`,
  `GaussSum.norm_linQuadGaussSum_le_sqrt_two_mul`,
  `GaussSum.norm_quadPhaseCoeff_le_sqrt_two_div`: general-modulus identification between
  `GaussSum.linQuadGaussSum` and `GaussSum.genQuadGaussSum`, $\sqrt{2 q}$ coprime Gauss-sum bound,
  and $\sqrt{2 / q}$ discrete Fourier coefficient bound.
- `GaussSum.quadWeylSum`, `GaussSum.quadWeylSum_def`, `GaussSum.quadWeylSum_zero`,
  `GaussSum.quadWeylSum_one`, `GaussSum.quadWeylSum_succ`, `GaussSum.quadWeylSum_zero_zero`,
  `GaussSum.quadWeylSum_add_int_left`, `GaussSum.quadWeylSum_add_int_right`,
  `GaussSum.quadWeylSum_periodic_left`, `GaussSum.quadWeylSum_periodic_right`,
  `GaussSum.continuous_quadWeylSum`, `GaussSum.norm_quadWeylSum_le`,
  `GaussSum.norm_quadWeylSum_sub_le`, `GaussSum.quadWeylSum_mul_step`: canonical quadratic Weyl sum
  and its algebraic, topological, Lipschitz, and dilation API.
- `GaussSum.norm_quadWeylSum_ge_of_odd`: explicit major-arc lower bound
  $\frac{2}{5} N / \sqrt{q} \le \|W_N(x, t)\|$ for odd $q \le \sqrt{N}$.
- `GaussSum.norm_sq_quadWeylSum_le_of_rat_approx`,
  `GaussSum.norm_quadWeylSum_self_le_of_rat_approx`: Weyl-squaring upper bounds for
  `GaussSum.quadWeylSum` under coprime rational approximation $|t - a / q| \le 1 / q^2$.
- `GaussSum.linQuadGaussSum_one_zero_two`, `GaussSum.linQuadGaussSum_one_one_two`,
  `GaussSum.norm_quadWeylSum_nine_zero_one_third`,
  `GaussSum.norm_quadWeylSum_two_half_half_le`: concrete sharpness and non-vacuity witnesses at
  moduli $q = 2$ and $q = 3$.

## References

* Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*, arXiv:2011.09885 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussSum

open Complex Finset
open scoped Real

/-! ### General-modulus bridge and norm bounds for `GaussSum.linQuadGaussSum` -/

section GeneralModulusBounds

/-- Identification between `GaussSum.linQuadGaussSum` and `GaussSum.genQuadGaussSum` at every
natural modulus $q \in \mathbb{N}$: $G_{\mathrm{lin}}(p_1, p_i, q) = G(p_1, p_i, q)$. -/
theorem linQuadGaussSum_eq_genQuadGaussSum (p₁ pᵢ : ℤ) (q : ℕ) :
    linQuadGaussSum p₁ pᵢ q = genQuadGaussSum p₁ pᵢ (q : ℤ) := by
  rw [linQuadGaussSum_eq_sum_range, genQuadGaussSum_def, Int.natAbs_natCast, Int.cast_natCast]
  refine sum_congr rfl fun m _ ↦ ?_
  congr 2
  push_cast
  ring

/-- General-modulus Weyl-squaring bound for `GaussSum.linQuadGaussSum`: for all $p_1, p_i \in
\mathbb{Z}$ and $q \in \mathbb{N}$,
$\|G(p_1, p_i, q)\|^2 \le q \gcd(|2 p_1|, q)$. -/
theorem norm_sq_linQuadGaussSum_le (p₁ pᵢ : ℤ) (q : ℕ) :
    ‖linQuadGaussSum p₁ pᵢ q‖ ^ 2 ≤ (q : ℝ) * (Nat.gcd (2 * p₁).natAbs q : ℝ) := by
  rw [linQuadGaussSum_eq_genQuadGaussSum]
  exact norm_sq_genQuadGaussSum_le p₁ pᵢ q

/-- For all $p_1, p_i \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $\gcd(|p_1|, q) = 1$,
$\|G(p_1, p_i, q)\| \le \sqrt{2 q}$. -/
theorem norm_linQuadGaussSum_le_sqrt_two_mul {p₁ : ℤ} (pᵢ : ℤ) {q : ℕ}
    (hp₁ : Nat.Coprime p₁.natAbs q) :
    ‖linQuadGaussSum p₁ pᵢ q‖ ≤ Real.sqrt (2 * (q : ℝ)) := by
  have hgcd_le : Nat.gcd (2 * p₁).natAbs q ≤ 2 := by
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, Nat.gcd_comm,
      hp₁.gcd_mul_right_cancel_right, Nat.gcd_comm]
    exact Nat.gcd_le_left q two_pos
  have hsq : ‖linQuadGaussSum p₁ pᵢ q‖ ^ 2 ≤ 2 * (q : ℝ) := by
    refine (norm_sq_linQuadGaussSum_le p₁ pᵢ q).trans ?_
    calc
      (q : ℝ) * (Nat.gcd (2 * p₁).natAbs q : ℝ) ≤ (q : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hgcd_le) (Nat.cast_nonneg q)
      _ = 2 * (q : ℝ) := mul_comm _ _
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- For $q > 0$, $p_1, p_i, l \in \mathbb{Z}$ with $\gcd(|p_1|, q) = 1$, every discrete Fourier
coefficient `GaussSum.quadPhaseCoeff p₁ pᵢ q l` satisfies
$\|\widehat{g}(l)\| \le \sqrt{2} / \sqrt{q}$. -/
theorem norm_quadPhaseCoeff_le_sqrt_two_div {p₁ : ℤ} (pᵢ : ℤ) {q : ℕ} (hq : 0 < q)
    (hp₁ : Nat.Coprime p₁.natAbs q) (l : ℤ) :
    ‖quadPhaseCoeff p₁ pᵢ q l‖ ≤ Real.sqrt 2 / Real.sqrt (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  rw [quadPhaseCoeff_eq_div_linQuadGaussSum, norm_div, Complex.norm_natCast]
  calc
    ‖linQuadGaussSum p₁ (pᵢ - l) q‖ / (q : ℝ)
        ≤ Real.sqrt (2 * (q : ℝ)) / (q : ℝ) :=
      div_le_div_of_nonneg_right (norm_linQuadGaussSum_le_sqrt_two_mul (pᵢ - l) hp₁) hq_pos.le
    _ = Real.sqrt 2 / Real.sqrt (q : ℝ) := by
      rw [Real.sqrt_mul zero_le_two, div_eq_div_iff hq_pos.ne' hsqrt_pos.ne', mul_assoc,
        Real.mul_self_sqrt hq_pos.le]

end GeneralModulusBounds

/-! ### Canonical quadratic Weyl sum and basic API -/

section QuadWeylSum

/-- The canonical quadratic Weyl sum of length $N \in \mathbb{N}$ at frequencies $(x, t) \in
\mathbb{R}^2$:
$W_N(x, t) := \sum_{n=1}^N \exp\bigl(2\pi i (n x + n^2 t)\bigr)$. -/
noncomputable def quadWeylSum (N : ℕ) (x t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, exp (2 * π * I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)))

/-- Defining finite sum formula for `GaussSum.quadWeylSum`. -/
theorem quadWeylSum_def (N : ℕ) (x t : ℝ) :
    quadWeylSum N x t =
      ∑ n ∈ Icc 1 N, exp (2 * π * I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ))) :=
  rfl

private lemma quadWeylSum_eq_sum_stdExp (N : ℕ) (x t : ℝ) :
    quadWeylSum N x t = ∑ n ∈ Icc 1 N, CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t) := by
  rw [quadWeylSum_def]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [CircleMethod.stdExp_def]
  push_cast
  rfl

/-- At length $N = 0$, the quadratic Weyl sum `GaussSum.quadWeylSum 0 x t` vanishes. -/
@[simp, grind =]
theorem quadWeylSum_zero (x t : ℝ) : quadWeylSum 0 x t = 0 := by
  simp [quadWeylSum_def]

/-- At length $N = 1$, `GaussSum.quadWeylSum 1 x t = exp (2πi (x + t))`. -/
@[simp, grind =]
theorem quadWeylSum_one (x t : ℝ) :
    quadWeylSum 1 x t = exp (2 * π * I * ((x : ℂ) + (t : ℂ))) := by
  simp [quadWeylSum_def]

/-- One-step recurrence for `GaussSum.quadWeylSum`:
$W_{N+1}(x, t) = W_N(x, t) + \exp(2\pi i ((N + 1) x + (N + 1)^2 t))$. -/
theorem quadWeylSum_succ (N : ℕ) (x t : ℝ) :
    quadWeylSum (N + 1) x t =
      quadWeylSum N x t +
        exp (2 * π * I * (((N + 1 : ℕ) : ℂ) * (x : ℂ) + ((N + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ))) := by
  have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [quadWeylSum_def, quadWeylSum_def, hIcc, sum_insert (by simp), add_comm]

/-- At zero frequencies $(0, 0)$, `GaussSum.quadWeylSum N 0 0` equals $N$. -/
@[simp, grind =]
theorem quadWeylSum_zero_zero (N : ℕ) : quadWeylSum N 0 0 = (N : ℂ) := by
  simp [quadWeylSum_def]

/-- Integer-translation invariance of `GaussSum.quadWeylSum` in the linear frequency $x$. -/
@[simp, grind =]
theorem quadWeylSum_add_int_left (N : ℕ) (x : ℝ) (k : ℤ) (t : ℝ) :
    quadWeylSum N (x + (k : ℝ)) t = quadWeylSum N x t := by
  rw [quadWeylSum_eq_sum_stdExp, quadWeylSum_eq_sum_stdExp]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (x + (k : ℝ)) + (n : ℝ) ^ 2 * t =
      ((n : ℝ) * x + (n : ℝ) ^ 2 * t) + (((n : ℤ) * k : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Integer-translation invariance of `GaussSum.quadWeylSum` in the quadratic frequency $t$. -/
@[simp, grind =]
theorem quadWeylSum_add_int_right (N : ℕ) (x t : ℝ) (k : ℤ) :
    quadWeylSum N x (t + (k : ℝ)) = quadWeylSum N x t := by
  rw [quadWeylSum_eq_sum_stdExp, quadWeylSum_eq_sum_stdExp]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * x + (n : ℝ) ^ 2 * (t + (k : ℝ)) =
      ((n : ℝ) * x + (n : ℝ) ^ 2 * t) + (((n : ℤ) ^ 2 * k : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- $1$-periodicity of `GaussSum.quadWeylSum` in the linear frequency $x$. -/
theorem quadWeylSum_periodic_left (N : ℕ) (t : ℝ) :
    Function.Periodic (fun x ↦ quadWeylSum N x t) 1 := fun x ↦ by
  simpa using quadWeylSum_add_int_left N x 1 t

/-- $1$-periodicity of `GaussSum.quadWeylSum` in the quadratic frequency $t$. -/
theorem quadWeylSum_periodic_right (N : ℕ) (x : ℝ) :
    Function.Periodic (fun t ↦ quadWeylSum N x t) 1 := fun t ↦ by
  simpa using quadWeylSum_add_int_right N x t 1

/-- Joint continuity of `(x, t) ↦ GaussSum.quadWeylSum N x t` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem continuous_quadWeylSum (N : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ quadWeylSum N p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ quadWeylSum N p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∑ n ∈ Icc 1 N, CircleMethod.stdExp ((n : ℝ) * p.1 + (n : ℝ) ^ 2 * p.2) from
    funext fun p ↦ quadWeylSum_eq_sum_stdExp N p.1 p.2]
  fun_prop

/-- Trivial upper bound $\|W_N(x, t)\| \le N$ for all $N \in \mathbb{N}$ and $x, t \in \mathbb{R}$.
-/
theorem norm_quadWeylSum_le (N : ℕ) (x t : ℝ) : ‖quadWeylSum N x t‖ ≤ (N : ℝ) := by
  rw [quadWeylSum_eq_sum_stdExp]
  calc
    ‖∑ n ∈ Icc 1 N, CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t)‖
        ≤ ∑ n ∈ Icc 1 N, ‖CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t)‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp

/-- Lipschitz perturbation bound for `GaussSum.quadWeylSum`:
$\|W_N(x, t) - W_N(x_0, t_0)\| \le 2\pi N^2 |x - x_0| + 2\pi N^3 |t - t_0|$. -/
theorem norm_quadWeylSum_sub_le (N : ℕ) (x t x₀ t₀ : ℝ) :
    ‖quadWeylSum N x t - quadWeylSum N x₀ t₀‖ ≤
      2 * π * (N : ℝ) ^ 2 * |x - x₀| + 2 * π * (N : ℝ) ^ 3 * |t - t₀| := by
  rw [quadWeylSum_eq_sum_stdExp, quadWeylSum_eq_sum_stdExp, ← sum_sub_distrib]
  calc
    ‖∑ n ∈ Icc 1 N, (CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t) -
        CircleMethod.stdExp ((n : ℝ) * x₀ + (n : ℝ) ^ 2 * t₀))‖
        ≤ ∑ n ∈ Icc 1 N, ‖CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t) -
            CircleMethod.stdExp ((n : ℝ) * x₀ + (n : ℝ) ^ 2 * t₀)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (2 * π * ((N : ℝ) * |x - x₀| + (N : ℝ) ^ 2 * |t - t₀|)) := by
        refine sum_le_sum fun n hn ↦ ?_
        have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
        have hn_sq_le : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
        refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hdiff : ((n : ℝ) * x + (n : ℝ) ^ 2 * t) - ((n : ℝ) * x₀ + (n : ℝ) ^ 2 * t₀) =
            (n : ℝ) * (x - x₀) + (n : ℝ) ^ 2 * (t - t₀) := by ring
        rw [hdiff]
        calc
          |(n : ℝ) * (x - x₀) + (n : ℝ) ^ 2 * (t - t₀)|
              ≤ |(n : ℝ) * (x - x₀)| + |(n : ℝ) ^ 2 * (t - t₀)| := abs_add_le _ _
          _ = (n : ℝ) * |x - x₀| + (n : ℝ) ^ 2 * |t - t₀| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
                abs_of_nonneg (sq_nonneg (n : ℝ))]
          _ ≤ (N : ℝ) * |x - x₀| + (N : ℝ) ^ 2 * |t - t₀| :=
              add_le_add (mul_le_mul_of_nonneg_right hn_le (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hn_sq_le (abs_nonneg _))
    _ = 2 * π * (N : ℝ) ^ 2 * |x - x₀| + 2 * π * (N : ℝ) ^ 3 * |t - t₀| := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-- Step-dilation identity for `GaussSum.quadWeylSum`: summing over multiples $l q$ ($1 \le l \le
k$) dilates the frequencies to $(q x, q^2 t)$. -/
theorem quadWeylSum_mul_step (k q : ℕ) (x t : ℝ) :
    ∑ l ∈ Icc 1 k,
      exp (2 * π * I * (((l * q : ℕ) : ℂ) * (x : ℂ) + ((l * q : ℕ) : ℂ) ^ 2 * (t : ℂ))) =
      quadWeylSum k ((q : ℝ) * x) ((q : ℝ) ^ 2 * t) := by
  rw [quadWeylSum_def]
  refine sum_congr rfl fun l _ ↦ ?_
  congr 1
  push_cast
  ring

end QuadWeylSum

/-! ### Odd-denominator quadratic Weyl major-arc lower bound -/

section MajorArcLowerBound

private lemma sum_Icc_mul_eq_abel {N : ℕ} (hN : 1 ≤ N) (a b : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, a n * b n =
      (∑ k ∈ Icc 1 N, a k) * b N +
        ∑ n ∈ Icc 1 (N - 1), (∑ k ∈ Icc 1 n, a k) * (b n - b (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hIcc1 : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hIcc2 : Icc 1 N = insert N (Icc 1 (N - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hstep : ∑ n ∈ Icc 1 N, (∑ k ∈ Icc 1 n, a k) * (b n - b (n + 1)) =
        (∑ k ∈ Icc 1 N, a k) * (b N - b (N + 1)) +
          ∑ n ∈ Icc 1 (N - 1), (∑ k ∈ Icc 1 n, a k) * (b n - b (n + 1)) := by
      conv_lhs => rw [hIcc2, sum_insert (by simp; omega)]
    rw [hIcc1, sum_insert (by simp), ih, sum_insert (by simp), show N + 1 - 1 = N by omega, hstep]
    ring

private lemma norm_quadPhase (a b : ℤ) (q : ℕ) (m : ℤ) : ‖quadPhase a b q m‖ = 1 := by
  rw [quadPhase_def,
    show 2 * π * I * ((b * m + a * m ^ 2 : ℤ) : ℂ) / (q : ℂ) =
      ((2 * π * ((b * m + a * m ^ 2 : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

private lemma sum_Icc_quadPhase_mul_add (a b : ℤ) {q : ℕ} (hq : 0 < q) (k r : ℕ) :
    ∑ n ∈ Icc 1 (q * k + r), quadPhase a b q (n : ℤ) =
      (k : ℂ) * linQuadGaussSum a b q + ∑ n ∈ Icc 1 r, quadPhase a b q (n : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdisj : Disjoint (Icc 1 q) (Icc (q + 1) (q * (k + 1) + r)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [mem_Icc] at hn1 hn2
      omega
    have hmul : q * (k + 1) = q * k + q := by ring
    have hunion : Icc 1 (q * (k + 1) + r) = Icc 1 q ∪ Icc (q + 1) (q * (k + 1) + r) := by
      ext n
      simp only [mem_Icc, mem_union]
      omega
    have hshift : ∑ n ∈ Icc (q + 1) (q * (k + 1) + r), quadPhase a b q (n : ℤ) =
        ∑ j ∈ Icc 1 (q * k + r), quadPhase a b q (j : ℤ) := by
      refine sum_bij' (fun n _ ↦ n - q) (fun j _ ↦ j + q) ?_ ?_ ?_ ?_ ?_
      · intro n hn; rw [mem_Icc] at hn ⊢; omega
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro n hn; rw [mem_Icc] at hn; omega
      · intro j _; omega
      · intro n hn
        rw [mem_Icc] at hn
        have hn_eq : (n : ℤ) = ((n - q : ℕ) : ℤ) + (q : ℤ) := by omega
        rw [hn_eq, quadPhase_periodic a b q]
    have hfirst : ∑ n ∈ Icc 1 q, quadPhase a b q (n : ℤ) = linQuadGaussSum a b q := by
      rw [linQuadGaussSum_def]
      exact sum_congr rfl fun n _ ↦ quadPhase_def a b q (n : ℤ)
    rw [hunion, sum_union hdisj, hfirst, hshift, ih]
    push_cast
    ring

private lemma norm_quadPhase_remainder_le_of_odd {a : ℤ} (b : ℤ) {q : ℕ} (hq : Odd q)
    (hq3 : 3 ≤ q) (ha : Nat.Coprime a.natAbs q) (m : ℕ) :
    ‖(∑ n ∈ Icc 1 m, quadPhase a b q (n : ℤ)) -
        ((m : ℂ) / (q : ℂ)) * linQuadGaussSum a b q‖ ≤
      (1 / 3 : ℝ) * ((q : ℝ) * Real.sqrt (q : ℝ)) := by
  have hq_pos : 0 < q := hq.pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  set u : ℝ := Real.sqrt (q : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hqR_pos
  have hu_sq : u ^ 2 = (q : ℝ) := Real.sq_sqrt hqR_pos.le
  have hG : ‖linQuadGaussSum a b q‖ = u := norm_linQuadGaussSum_of_odd b hq ha
  set k : ℕ := m / q
  set r : ℕ := m % q
  have hm_eq : m = q * k + r := (Nat.div_add_mod m q).symm
  have hr_lt : r < q := Nat.mod_lt m hq_pos
  have hrem_eq : (∑ n ∈ Icc 1 m, quadPhase a b q (n : ℤ)) -
      ((m : ℂ) / (q : ℂ)) * linQuadGaussSum a b q =
      (∑ n ∈ Icc 1 r, quadPhase a b q (n : ℤ)) - ((r : ℂ) / (q : ℂ)) * linQuadGaussSum a b q := by
    conv_lhs => rw [hm_eq]
    rw [sum_Icc_quadPhase_mul_add a b hq_pos k r]
    push_cast
    field_simp
    ring
  have hstep1 : ‖(∑ n ∈ Icc 1 m, quadPhase a b q (n : ℤ)) -
      ((m : ℂ) / (q : ℂ)) * linQuadGaussSum a b q‖ ≤
      (((q : ℝ) - 1) / 2) * (1 + 1 / u) := by
    rw [hrem_eq]
    have hq_odd_cases : 2 * r ≤ q - 1 ∨ 2 * (q - r) ≤ q - 1 := by
      rcases hq with ⟨j, rfl⟩
      omega
    rcases hq_odd_cases with hr_small | hr_large
    · have hr_le : (r : ℝ) ≤ ((q : ℝ) - 1) / 2 := by
        have : 2 * (r : ℝ) ≤ (q : ℝ) - 1 := by
          have h1 : (2 * r : ℕ) ≤ q - 1 := hr_small
          have h2 : ((2 * r : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at h2
          exact h2
        linarith
      calc
        ‖(∑ n ∈ Icc 1 r, quadPhase a b q (n : ℤ)) - ((r : ℂ) / (q : ℂ)) * linQuadGaussSum a b q‖
            ≤ ‖∑ n ∈ Icc 1 r, quadPhase a b q (n : ℤ)‖ +
              ‖((r : ℂ) / (q : ℂ)) * linQuadGaussSum a b q‖ := norm_sub_le _ _
        _ ≤ (r : ℝ) + ((r : ℝ) / (q : ℝ)) * u := by
            refine add_le_add ?_ ?_
            · calc
                ‖∑ n ∈ Icc 1 r, quadPhase a b q (n : ℤ)‖
                    ≤ ∑ n ∈ Icc 1 r, ‖quadPhase a b q (n : ℤ)‖ := norm_sum_le _ _
                _ = (r : ℝ) := by simp [norm_quadPhase]
            · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, hG]
        _ = (r : ℝ) * (1 + 1 / u) := by
            rw [← hu_sq]; field_simp
        _ ≤ (((q : ℝ) - 1) / 2) * (1 + 1 / u) :=
            mul_le_mul_of_nonneg_right hr_le (by positivity)
    · have hcompl : (∑ n ∈ Icc 1 r, quadPhase a b q (n : ℤ)) -
          ((r : ℂ) / (q : ℂ)) * linQuadGaussSum a b q =
          -(∑ n ∈ Icc (r + 1) q, quadPhase a b q (n : ℤ)) +
            (((q - r : ℕ) : ℂ) / (q : ℂ)) * linQuadGaussSum a b q := by
        have hdisj : Disjoint (Icc 1 r) (Icc (r + 1) q) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          rw [mem_Icc] at hn1 hn2
          omega
        have hunion : Icc 1 q = Icc 1 r ∪ Icc (r + 1) q := by
          ext n; simp only [mem_Icc, mem_union]; omega
        have hfull : (∑ n ∈ Icc 1 r, quadPhase a b q (n : ℤ)) +
            (∑ n ∈ Icc (r + 1) q, quadPhase a b q (n : ℤ)) = linQuadGaussSum a b q := by
          rw [← sum_union hdisj, ← hunion, linQuadGaussSum_def]
          exact sum_congr rfl fun n _ ↦ quadPhase_def a b q (n : ℤ)
        have hsub : ((q - r : ℕ) : ℂ) = (q : ℂ) - (r : ℂ) := by
          rw [Nat.cast_sub hr_lt.le]
        rw [hsub, ← hfull]
        field_simp
        ring
      have hqr_le : ((q - r : ℕ) : ℝ) ≤ ((q : ℝ) - 1) / 2 := by
        have h1 : ((2 * (q - r) : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hr_large
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1
        linarith
      rw [hcompl]
      calc
        ‖-(∑ n ∈ Icc (r + 1) q, quadPhase a b q (n : ℤ)) +
            (((q - r : ℕ) : ℂ) / (q : ℂ)) * linQuadGaussSum a b q‖
            ≤ ‖-(∑ n ∈ Icc (r + 1) q, quadPhase a b q (n : ℤ))‖ +
              ‖(((q - r : ℕ) : ℂ) / (q : ℂ)) * linQuadGaussSum a b q‖ := norm_add_le _ _
        _ ≤ ((q - r : ℕ) : ℝ) + (((q - r : ℕ) : ℝ) / (q : ℝ)) * u := by
            refine add_le_add ?_ ?_
            · rw [norm_neg]
              calc
                ‖∑ n ∈ Icc (r + 1) q, quadPhase a b q (n : ℤ)‖
                    ≤ ∑ n ∈ Icc (r + 1) q, ‖quadPhase a b q (n : ℤ)‖ := norm_sum_le _ _
                _ = ((q - r : ℕ) : ℝ) := by
                    simp [norm_quadPhase, Nat.card_Icc, show q + 1 - (r + 1) = q - r by omega]
            · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, hG]
        _ = ((q - r : ℕ) : ℝ) * (1 + 1 / u) := by
            rw [← hu_sq]; field_simp
        _ ≤ (((q : ℝ) - 1) / 2) * (1 + 1 / u) :=
            mul_le_mul_of_nonneg_right hqr_le (by positivity)
  refine hstep1.trans ?_
  have hu_ge : (5 / 3 : ℝ) ≤ u := by
    refine Real.le_sqrt_of_sq_le ?_
    have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  set v : ℝ := u - 5 / 3
  have hv : 0 ≤ v := sub_nonneg.mpr hu_ge
  have hpoly : 3 * (u ^ 3 + u ^ 2 - u - 1) ≤ 2 * u ^ 4 := by
    have hid : 2 * u ^ 4 - 3 * (u ^ 3 + u ^ 2 - u - 1) =
        98 / 81 + (136 / 27) * v + (46 / 3) * v ^ 2 + (31 / 3) * v ^ 3 + 2 * v ^ 4 := by
      dsimp [v]; ring
    have hnn : 0 ≤ 98 / 81 + (136 / 27) * v + (46 / 3) * v ^ 2 + (31 / 3) * v ^ 3 + 2 * v ^ 4 := by
      positivity
    linarith
  rw [← hu_sq]
  rw [show (u ^ 2 - 1) / 2 * (1 + 1 / u) = (u ^ 3 + u ^ 2 - u - 1) / (2 * u) by field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma norm_sum_stdExp_quad_ge_of_small {N : ℕ} (hN : 1 ≤ N) {β γ : ℝ}
    (hβ : |β| ≤ 1 / (100 * (N : ℝ))) (hγ : |γ| ≤ 1 / (100 * (N : ℝ) ^ 2)) :
    (1 - π / 25) * (N : ℝ) ≤
      ‖∑ n ∈ Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ)‖ := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_diff :
      ‖(∑ n ∈ Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ)) - (N : ℂ)‖ ≤
        (π / 25) * (N : ℝ) := by
    have hrew :
        (∑ n ∈ Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ)) - (N : ℂ) =
          ∑ n ∈ Icc 1 N, (CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ) - 1) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [hrew]
    calc
      ‖∑ n ∈ Icc 1 N, (CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ) - 1)‖
          ≤ ∑ n ∈ Icc 1 N, ‖CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ) - 1‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Icc 1 N, (π / 25 : ℝ) := by
          refine sum_le_sum fun n hn ↦ ?_
          have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
          have hn_sq_le : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
          have h1 : ‖CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ) - 1‖ ≤
              2 * π * |(n : ℝ) * β + (n : ℝ) ^ 2 * γ| := by
            simpa using
              CircleMethod.norm_stdExp_sub_stdExp_le ((n : ℝ) * β + (n : ℝ) ^ 2 * γ) 0
          have h2 : |(n : ℝ) * β + (n : ℝ) ^ 2 * γ| ≤ 1 / 50 := by
            calc
              |(n : ℝ) * β + (n : ℝ) ^ 2 * γ|
                  ≤ |(n : ℝ) * β| + |(n : ℝ) ^ 2 * γ| := abs_add_le _ _
              _ = (n : ℝ) * |β| + (n : ℝ) ^ 2 * |γ| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
                    abs_of_nonneg (sq_nonneg (n : ℝ))]
              _ ≤ (N : ℝ) * (1 / (100 * (N : ℝ))) + (N : ℝ) ^ 2 * (1 / (100 * (N : ℝ) ^ 2)) :=
                  add_le_add (mul_le_mul hn_le hβ (abs_nonneg _) hNR_pos.le)
                    (mul_le_mul hn_sq_le hγ (abs_nonneg _) (sq_nonneg _))
              _ = 1 / 50 := by field_simp; ring
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
      _ = (π / 25) * (N : ℝ) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have htri := norm_sub_norm_le (N : ℂ)
    (∑ n ∈ Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ))
  rw [Complex.norm_natCast, norm_sub_rev] at htri
  linarith

/-- **Odd-denominator quadratic Weyl major-arc lower bound.** For all $N \ge 1$, odd $q \le
\sqrt{N}$, $a, b \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$, and $x, t \in \mathbb{R}$ satisfying
$|x - b / q| \le 1 / (100 N)$ and $|t - a / q| \le 1 / (100 N^2)$,
$\frac{2}{5} \frac{N}{\sqrt{q}} \le \|W_N(x, t)\|$. -/
theorem norm_quadWeylSum_ge_of_odd {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : Odd q)
    (hqN : (q : ℝ) ≤ Real.sqrt (N : ℝ)) {a : ℤ} (b : ℤ) (ha : Nat.Coprime a.natAbs q)
    {x t : ℝ} (hx : |x - (b : ℝ) / (q : ℝ)| ≤ 1 / (100 * (N : ℝ)))
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (100 * (N : ℝ) ^ 2)) :
    (2 / 5 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) ≤ ‖quadWeylSum N x t‖ := by
  have hq_pos : 0 < q := hq.pos
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqR_pos
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  set β : ℝ := x - (b : ℝ) / (q : ℝ)
  set γ : ℝ := t - (a : ℝ) / (q : ℝ)
  let φ : ℕ → ℂ := fun n ↦ CircleMethod.stdExp ((n : ℝ) * β + (n : ℝ) ^ 2 * γ)
  let G : ℂ := linQuadGaussSum a b q
  let R : ℕ → ℂ := fun m ↦ (∑ k ∈ Icc 1 m, quadPhase a b q (k : ℤ)) - ((m : ℂ) / (q : ℂ)) * G
  have hG : ‖G‖ = Real.sqrt (q : ℝ) := norm_linQuadGaussSum_of_odd b hq ha
  have hfactor : ∀ n : ℕ,
      CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t) = quadPhase a b q (n : ℤ) * φ n := by
    intro n
    dsimp [φ]
    rw [CircleMethod.stdExp_def, CircleMethod.stdExp_def, quadPhase_def, ← exp_add]
    congr 1
    dsimp [β, γ]
    push_cast
    field_simp
    ring
  have hsplit : quadWeylSum N x t =
      (G / (q : ℂ)) * (∑ n ∈ Icc 1 N, φ n) +
        (R N * φ N + ∑ n ∈ Icc 1 (N - 1), R n * (φ n - φ (n + 1))) := by
    have hdiff : quadWeylSum N x t - (G / (q : ℂ)) * (∑ n ∈ Icc 1 N, φ n) =
        ∑ n ∈ Icc 1 N, (quadPhase a b q (n : ℤ) - G / (q : ℂ)) * φ n := by
      rw [quadWeylSum_eq_sum_stdExp, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [hfactor n]
      ring
    have hpartial : ∀ m : ℕ,
        ∑ k ∈ Icc 1 m, (quadPhase a b q (k : ℤ) - G / (q : ℂ)) = R m := fun m ↦ by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      dsimp [R]
      ring
    have habel := sum_Icc_mul_eq_abel hN (fun n ↦ quadPhase a b q (n : ℤ) - G / (q : ℂ)) φ
    simp_rw [hpartial] at habel
    linear_combination hdiff + habel
  have hmain : (1 - π / 25) * ((N : ℝ) / Real.sqrt (q : ℝ)) ≤
      ‖(G / (q : ℂ)) * (∑ n ∈ Icc 1 N, φ n)‖ := by
    rw [norm_mul, norm_div, hG, Complex.norm_natCast]
    have hratio : Real.sqrt (q : ℝ) / (q : ℝ) = 1 / Real.sqrt (q : ℝ) := by
      rw [div_eq_div_iff hqR_pos.ne' hsqrt_pos.ne', Real.mul_self_sqrt hqR_pos.le, one_mul]
    rw [hratio]
    calc
      (1 - π / 25) * ((N : ℝ) / Real.sqrt (q : ℝ))
          = (1 / Real.sqrt (q : ℝ)) * ((1 - π / 25) * (N : ℝ)) := by ring
      _ ≤ (1 / Real.sqrt (q : ℝ)) * ‖∑ n ∈ Icc 1 N, φ n‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_stdExp_quad_ge_of_small hN hx ht) (by positivity)
  have hpi4 : π < 4 := Real.pi_lt_four
  have hN_div_nn : 0 ≤ (N : ℝ) / Real.sqrt (q : ℝ) := by positivity
  rcases eq_or_ne q 1 with rfl | hq_ne1
  · have hR0 : ∀ m : ℕ, R m = 0 := fun m ↦ by
      dsimp [R, G]
      have h1 : ∑ k ∈ Icc 1 m, quadPhase a b 1 (k : ℤ) = (m : ℂ) := by
        have hterm : ∀ k : ℕ, quadPhase a b 1 (k : ℤ) = 1 := fun k ↦ by
          rw [quadPhase_def, Nat.cast_one, div_one,
            show 2 * π * I * ((b * (k : ℤ) + a * (k : ℤ) ^ 2 : ℤ) : ℂ) =
              ((b * (k : ℤ) + a * (k : ℤ) ^ 2 : ℤ) : ℂ) * (2 * π * I) by ring,
            exp_int_mul_two_pi_mul_I]
        simp [hterm]
      rw [h1, linQuadGaussSum_one_right]
      simp
    have herr0 : R N * φ N + ∑ n ∈ Icc 1 (N - 1), R n * (φ n - φ (n + 1)) = 0 := by
      simp [hR0]
    rw [hsplit, herr0, add_zero]
    exact (mul_le_mul_of_nonneg_right (by linarith) hN_div_nn).trans hmain
  · have hq3 : 3 ≤ q := by rcases hq with ⟨j, rfl⟩; omega
    have hq_sq_le : (q : ℝ) ^ 2 ≤ (N : ℝ) := by
      have := pow_le_pow_left₀ hqR_pos.le hqN 2
      rwa [Real.sq_sqrt hNR_pos.le] at this
    have hq_mul_sqrt_le : (q : ℝ) * Real.sqrt (q : ℝ) ≤ (N : ℝ) / Real.sqrt (q : ℝ) := by
      rw [le_div_iff₀ hsqrt_pos, mul_assoc, Real.mul_self_sqrt hqR_pos.le, ← sq]
      exact hq_sq_le
    have hR_bound : ∀ m : ℕ, ‖R m‖ ≤ (1 / 3 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) := fun m ↦
      (norm_quadPhase_remainder_le_of_odd b hq hq3 ha m).trans
        (mul_le_mul_of_nonneg_left hq_mul_sqrt_le (by norm_num))
    have hφ_diff : ∀ n ∈ Icc 1 (N - 1), ‖φ n - φ (n + 1)‖ ≤ 6 * π / (100 * (N : ℝ)) := by
      intro n hn
      have hn_le : (2 * (n : ℝ) + 1) ≤ 2 * (N : ℝ) := by
        have h1 : 2 * n + 1 ≤ 2 * N := by rw [mem_Icc] at hn; omega
        exact_mod_cast h1
      refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
      have harg : ((n : ℝ) * β + (n : ℝ) ^ 2 * γ) -
          (((n + 1 : ℕ) : ℝ) * β + ((n + 1 : ℕ) : ℝ) ^ 2 * γ) =
          -(β + (2 * (n : ℝ) + 1) * γ) := by
        push_cast; ring
      rw [harg, abs_neg]
      have hinner : |β + (2 * (n : ℝ) + 1) * γ| ≤ 3 / (100 * (N : ℝ)) := by
        calc
          |β + (2 * (n : ℝ) + 1) * γ| ≤ |β| + |(2 * (n : ℝ) + 1) * γ| := abs_add_le _ _
          _ = |β| + (2 * (n : ℝ) + 1) * |γ| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)]
          _ ≤ 1 / (100 * (N : ℝ)) + (2 * (N : ℝ)) * (1 / (100 * (N : ℝ) ^ 2)) :=
              add_le_add hx (mul_le_mul hn_le ht (abs_nonneg _) (by positivity))
          _ = 3 / (100 * (N : ℝ)) := by field_simp; ring
      exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
    have herr : ‖R N * φ N + ∑ n ∈ Icc 1 (N - 1), R n * (φ n - φ (n + 1))‖ ≤
        (1 / 3 : ℝ) * (1 + 6 * π / 100) * ((N : ℝ) / Real.sqrt (q : ℝ)) := by
      have hterm1 : ‖R N * φ N‖ ≤ (1 / 3 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) := by
        rw [norm_mul, show ‖φ N‖ = 1 from CircleMethod.norm_stdExp _, mul_one]
        exact hR_bound N
      have hterm2 : ‖∑ n ∈ Icc 1 (N - 1), R n * (φ n - φ (n + 1))‖ ≤
          (1 / 3 : ℝ) * (6 * π / 100) * ((N : ℝ) / Real.sqrt (q : ℝ)) := by
        calc
          ‖∑ n ∈ Icc 1 (N - 1), R n * (φ n - φ (n + 1))‖
              ≤ ∑ n ∈ Icc 1 (N - 1), ‖R n * (φ n - φ (n + 1))‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Icc 1 (N - 1),
                ((1 / 3 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) * (6 * π / (100 * (N : ℝ)))) := by
              refine sum_le_sum fun n hn ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (hR_bound n) (hφ_diff n hn) (norm_nonneg _) (by positivity)
          _ = ((N - 1 : ℕ) : ℝ) *
                ((1 / 3 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) * (6 * π / (100 * (N : ℝ)))) := by
              rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ (N : ℝ) *
                ((1 / 3 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) * (6 * π / (100 * (N : ℝ)))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
          _ = (1 / 3 : ℝ) * (6 * π / 100) * ((N : ℝ) / Real.sqrt (q : ℝ)) := by
              field_simp
      exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    have hrev : ‖(G / (q : ℂ)) * (∑ n ∈ Icc 1 N, φ n)‖ -
        ‖R N * φ N + ∑ n ∈ Icc 1 (N - 1), R n * (φ n - φ (n + 1))‖ ≤
        ‖quadWeylSum N x t‖ := by
      have h := norm_sub_norm_le ((G / (q : ℂ)) * (∑ n ∈ Icc 1 N, φ n))
        (-(R N * φ N + ∑ n ∈ Icc 1 (N - 1), R n * (φ n - φ (n + 1))))
      rw [norm_neg, sub_neg_eq_add, ← hsplit] at h
      exact h
    have hcoeff : (2 / 5 : ℝ) ≤ (1 - π / 25) - (1 / 3 : ℝ) * (1 + 6 * π / 100) := by linarith
    calc
      (2 / 5 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ))
          ≤ ((1 - π / 25) - (1 / 3 : ℝ) * (1 + 6 * π / 100)) * ((N : ℝ) / Real.sqrt (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff hN_div_nn
      _ = (1 - π / 25) * ((N : ℝ) / Real.sqrt (q : ℝ)) -
            (1 / 3 : ℝ) * (1 + 6 * π / 100) * ((N : ℝ) / Real.sqrt (q : ℝ)) := by ring
      _ ≤ ‖(G / (q : ℂ)) * (∑ n ∈ Icc 1 N, φ n)‖ -
            ‖R N * φ N + ∑ n ∈ Icc 1 (N - 1), R n * (φ n - φ (n + 1))‖ := sub_le_sub hmain herr
      _ ≤ ‖quadWeylSum N x t‖ := hrev

end MajorArcLowerBound

/-! ### Classical Weyl-squaring upper bounds under rational approximation -/

section WeylSquaringUpperBound

/-- General Weyl-squaring bound for `GaussSum.quadWeylSum`: for every $N \in \mathbb{N}$,
$q \ge 1$, $a \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$, and $x, t \in \mathbb{R}$ with
$|t - a / q| \le 1 / q^2$,
$\|W_N(x, t)\|^2 \le N + 2 (2 N / q + 1)(3 N + q (1 + \log q))$. -/
theorem norm_sq_quadWeylSum_le_of_rat_approx (N : ℕ) {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (ha : Nat.Coprime a.natAbs q) (x : ℝ) {t : ℝ}
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖quadWeylSum N x t‖ ^ 2 ≤
      (N : ℝ) + 2 * ((2 * (N : ℝ) / (q : ℝ) + 1) *
        (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  let f : ℤ → ℝ := fun n ↦ (n : ℝ) * x + (n : ℝ) ^ 2 * t
  have hrew : quadWeylSum N x t = ∑ j ∈ Ico (1 : ℤ) ((N : ℤ) + 1), CircleMethod.stdExp (f j) := by
    rw [quadWeylSum_eq_sum_stdExp]
    refine sum_bij' (fun n _ ↦ (n : ℤ)) (fun j _ ↦ j.toNat) ?_ ?_ ?_ ?_ ?_
    · intro n hn; rw [mem_Icc] at hn; rw [mem_Ico]; omega
    · intro j hj; rw [mem_Ico] at hj; rw [mem_Icc]; omega
    · intro n _; simp
    · intro j hj; rw [mem_Ico] at hj; omega
    · intro n _; dsimp [f]; push_cast; rfl
  rw [hrew]
  have hsq := CircleMethod.norm_sum_stdExp_sq_le_add_two_mul
    (a := (1 : ℤ)) (b := (N : ℤ) + 1) (N := N) (by omega) f
  refine hsq.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (N : ℝ))
  have hlin : ∀ h ∈ Ico 1 N,
      ‖∑ j ∈ Ico (max (1 : ℤ) (1 - (h : ℤ))) (min ((N : ℤ) + 1) ((N : ℤ) + 1 - (h : ℤ))),
          CircleMethod.stdExp (fwdDiff (h : ℤ) f j)‖ ≤
        Real.linearExpBound N (((2 * h : ℕ) : ℝ) * t) := fun h _ ↦ by
    have hfd : ∀ j : ℤ, fwdDiff (h : ℤ) f j =
        (((2 * h : ℕ) : ℝ) * t) * (j : ℝ) + ((h : ℝ) * x + (h : ℝ) ^ 2 * t) := fun j ↦ by
      rw [fwdDiff_apply]
      dsimp [f]
      push_cast
      ring
    simp_rw [hfd]
    exact CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound (by omega) _ _
  let emb : ℕ ↪ ℕ := ⟨fun h ↦ 2 * h, mul_right_injective₀ two_ne_zero⟩
  have hsub : (Ico 1 N).map emb ⊆ Icc 1 (2 * N) := fun m hm ↦ by
    rcases mem_map.mp hm with ⟨h, hh, rfl⟩
    rw [mem_Ico] at hh
    rw [mem_Icc]
    dsimp [emb]
    omega
  have hsum_map : ∑ h ∈ Ico 1 N, Real.linearExpBound N (((2 * h : ℕ) : ℝ) * t) ≤
      ∑ m ∈ Icc 1 (2 * N), Real.linearExpBound N ((m : ℝ) * t) :=
    (sum_map (Ico 1 N) emb (fun m ↦ Real.linearExpBound N ((m : ℝ) * t))).symm.trans_le
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.linearExpBound_nonneg N _)
  have hIcc := PaperLib.Real.sum_Icc_linearExpBound_le (M := 2 * N) (N := N) hq ha ht
  rw [Nat.cast_mul, Nat.cast_ofNat] at hIcc
  exact (sum_le_sum hlin).trans (hsum_map.trans hIcc)

/-- **Classical Weyl-squaring upper bound at scale $q$.** For every $q \ge 1$, $a \in \mathbb{Z}$
with $\gcd(|a|, q) = 1$, and $x, t \in \mathbb{R}$ with $|t - a / q| \le 1 / q^2$,
$\|W_q(x, t)\| \le 5 \sqrt{q (1 + \log q)}$. -/
theorem norm_quadWeylSum_self_le_of_rat_approx {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (ha : Nat.Coprime a.natAbs q) (x : ℝ) {t : ℝ}
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖quadWeylSum q x t‖ ≤ 5 * Real.sqrt ((q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hsq : ‖quadWeylSum q x t‖ ^ 2 ≤ 25 * ((q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have h := norm_sq_quadWeylSum_le_of_rat_approx q hq ha x ht
    have hdiv : 2 * (q : ℝ) / (q : ℝ) + 1 = 3 := by field_simp; ring
    rw [hdiv] at h
    nlinarith
  rw [← Real.sqrt_sq (norm_nonneg _)]
  calc
    Real.sqrt (‖quadWeylSum q x t‖ ^ 2)
        ≤ Real.sqrt (25 * ((q : ℝ) * (1 + Real.log (q : ℝ)))) := Real.sqrt_le_sqrt hsq
    _ = 5 * Real.sqrt ((q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 25 = 5 by
            rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

end WeylSquaringUpperBound

/-! ### Concrete sharpness and non-vacuity witnesses -/

section Witnesses

/-- At even modulus $q = 2$ with $(p_1, p_i) = (1, 0)$, the linear-quadratic Gauss sum vanishes:
$G(1, 0, 2) = 0$ (witnessing the failure of the odd-modulus $\sqrt{q}$ lower bound at even $q$).
-/
theorem linQuadGaussSum_one_zero_two : linQuadGaussSum 1 0 2 = 0 := by
  rw [linQuadGaussSum_eq_genQuadGaussSum]
  exact genQuadGaussSum_zero_linear_of_mod_four_eq_two (a := 1) (c := 2) rfl
    (Nat.coprime_one_left 2)

/-- Sharpness witness for `GaussSum.norm_linQuadGaussSum_le_sqrt_two_mul`: at even modulus $q = 2$
with $(p_1, p_i) = (1, 1)$, $G(1, 1, 2) = 2$, attaining equality
$\|G(1, 1, 2)\| = \sqrt{2 \cdot 2}$. -/
theorem linQuadGaussSum_one_one_two : linQuadGaussSum 1 1 2 = 2 := by
  rw [linQuadGaussSum_def, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide)]
  have h1 : 2 * π * I * ((1 * ((1 : ℕ) : ℤ) + 1 * ((1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      (1 : ℤ) * (2 * π * I) := by push_cast; ring
  have h2 : 2 * π * I * ((1 * ((2 : ℕ) : ℤ) + 1 * ((2 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      (3 : ℤ) * (2 * π * I) := by push_cast; ring
  rw [h1, h2, exp_int_mul_two_pi_mul_I, exp_int_mul_two_pi_mul_I]
  norm_num

/-- Active non-vacuity witness for `GaussSum.norm_quadWeylSum_ge_of_odd` at $N = 9$, odd modulus
$q = 3$, $a = 1$, $b = 0$, $x = 0$, $t = 1 / 3$:
$\frac{2}{5} \cdot \frac{9}{\sqrt{3}} \le \|W_9(0, 1 / 3)\|$. -/
theorem norm_quadWeylSum_nine_zero_one_third :
    (2 / 5 : ℝ) * ((9 : ℝ) / Real.sqrt (3 : ℝ)) ≤ ‖quadWeylSum 9 0 (1 / 3)‖ := by
  refine norm_quadWeylSum_ge_of_odd (N := 9) (q := 3) (a := 1) (b := 0) (by decide) ⟨1, rfl⟩ ?_
    (Nat.coprime_one_left 3) ?_ ?_
  · rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · norm_num
  · norm_num

/-- Active non-vacuity witness for `GaussSum.norm_quadWeylSum_self_le_of_rat_approx` at $q = 2$,
$a = 1$, $x = 1 / 2$, $t = 1 / 2$. -/
theorem norm_quadWeylSum_two_half_half_le :
    ‖quadWeylSum 2 (1 / 2) (1 / 2)‖ ≤ 5 * Real.sqrt ((2 : ℝ) * (1 + Real.log (2 : ℝ))) :=
  norm_quadWeylSum_self_le_of_rat_approx (a := 1) (q := 2) (by decide) (Nat.coprime_one_left 2)
    (1 / 2) (by norm_num)

end Witnesses

end GaussSum
