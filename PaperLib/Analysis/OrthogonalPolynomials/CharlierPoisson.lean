module

public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Charlier Recurrences, Second-Kind Polynomials, Poisson Orthogonality, and Stieltjes Transforms

This module develops the algebraic recurrence theory, exponential generating functions, discrete
Poisson orthogonality, and Stieltjes–Kummer transforms of the Charlier polynomials
`Polynomial.charlierPoly K a n` (`Charlier.lean`):

1. **Translation identity and three-term recurrence**: Chu–Vandermonde discrete translation
   `C_n(x + y; a) = ∑_{k=0}^n \binom{n}{k} a^{-k} (-x)_k C_{n-k}(y; a)` over any field `K`, the
   initial relation `a C_1(X; a) + (X - a) C_0(X; a) = 0`, and the three-term recurrence
   `a C_{n+2}(X; a) + (X - (n + 1 + a)) C_{n+1}(X; a) + (n + 1) C_n(X; a) = 0` for `a ≠ 0`.
2. **Charlier polynomials of the second kind (`Polynomial.charlierStarPoly`)**: associated
   numerator polynomials satisfying the Charlier three-term recurrence with `C_0^*(X; a) = 0` and
   `C_1^*(X; a) = -a⁻¹`, degree bound `deg C_n^* ≤ n - 1` (`1 ≤ n`), functoriality, and the
   Casorati determinant `C_n(X; a) C_{n+1}^*(X; a) - C_{n+1}(X; a) C_n^*(X; a) = -n! / a^{n+1}`.
3. **Exponential generating functions**: entire generating series at natural arguments
   `∑_{n=0}^∞ C_n(m; a) z^n / n! = exp z * (1 - z / a)^m` (`a ≠ 0`), and general-argument series
   `∑_{n=0}^∞ C_n(x; a) z^n / n! = exp z * (1 - z / a)^x` on `‖z‖ < ‖a‖` (`|z| < |a|` over `ℝ`).
4. **Poisson orthogonality**: complex and real discrete orthogonality series
   `∑_{k=0}^∞ C_n(k; a) C_m(k; a) (a^k / k! * exp (-a)) = δ_{n,m} n! / a^n` (`a ≠ 0`), together
   with integrability and the `ProbabilityTheory.poissonMeasure r` Bochner integral (`0 < r`).
5. **Stieltjes–Kummer transform**: `m = 0` evaluation `z⁻¹ * M(1, z + 1, -a)` (`∀ k : ℕ, z + k ≠ 0`)
   via `Complex.kummerM_kummer_transform`, and the general-`m` Henrici–Charlier identity
   `∑_{k=0}^∞ (C_m(k; a) / (z + k)) (a^k / k! * exp (-a)) = C_m(-z; a) z⁻¹ M(1, z + 1, -a) +
   C_m^*(-z; a)` (`a ≠ 0`) in complex, real (`Real.kummerM`), and `poissonMeasure` forms, with
   concrete witnesses and `r = 0` / `z = 0` sharpness counterexamples.

## Main declarations

* `Polynomial.eval_add_charlierPoly`, `Polynomial.charlierPoly_one_add_X_sub_mul_zero`,
  `Polynomial.charlierPoly_three_term`, `Polynomial.charlierPoly_three_term_of_one_le`.
* `Polynomial.charlierStarPoly`, `Polynomial.charlierStarPoly_def`,
  `Polynomial.charlierStarPoly_zero`, `Polynomial.charlierStarPoly_one`,
  `Polynomial.charlierStarPoly_add_two`, `Polynomial.charlierStarPoly_two`,
  `Polynomial.charlierStarPoly_three_term`, `Polynomial.charlierStarPoly_three_term_of_one_le`,
  `Polynomial.degree_charlierStarPoly_le`, `Polynomial.natDegree_charlierStarPoly_le`,
  `Polynomial.map_charlierStarPoly`, `Polynomial.charlierPoly_mul_charlierStarPoly_succ_sub`.
* `Polynomial.hasSum_charlierPoly_eval_natCast_complex`,
  `Polynomial.hasSum_charlierPoly_eval_natCast_real`,
  `Polynomial.hasSum_charlierPoly_eval_complex`, `Polynomial.hasSum_charlierPoly_eval_real`.
* `Polynomial.hasSum_charlierPoly_mul_poisson_complex`,
  `Polynomial.hasSum_charlierPoly_mul_poisson_real`,
  `Polynomial.integrable_charlierPoly_mul_poissonMeasure`,
  `Polynomial.integral_charlierPoly_mul_poissonMeasure`.
* `Polynomial.hasSum_inv_add_poisson_kummerM_complex`,
  `Polynomial.hasSum_inv_add_poisson_kummerM_real`,
  `Polynomial.hasSum_charlierPoly_div_add_poisson_complex`,
  `Polynomial.hasSum_charlierPoly_div_add_poisson_real`,
  `Polynomial.integral_charlierPoly_div_add_poissonMeasure_complex`,
  `Polynomial.integral_charlierPoly_div_add_poissonMeasure_real`.
* `Polynomial.charlierStarPoly_witness_one_two`,
  `Polynomial.integral_charlierPoly_mul_poissonMeasure_witness`,
  `Polynomial.integral_charlierPoly_mul_poissonMeasure_zero_ne_zero`,
  `Polynomial.kummerM_one_two_neg_one_and_stieltjes_witness`,
  `Polynomial.integral_inv_add_poissonMeasure_zero_pole_ne`.

## References

* Fabrice Guillemin, *On the number of departures from the $M/M/\infty$ queue in a finite time
  interval*, arXiv:2208.05166 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace Polynomial

/-! ### Private Helpers -/

private lemma ascPochhammer_succ_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    (ascPochhammer K (k + 1)).comp (-X) =
      C (k : K) * (ascPochhammer K k).comp (-X) - X * (ascPochhammer K k).comp (-X) := by
  rw [ascPochhammer_succ_right, ← C_eq_natCast, mul_comp, add_comp, X_comp, C_comp]; ring

private lemma charlierPoly_succ_sub {K : Type*} [Field K] (a : K) (n : ℕ) :
    charlierPoly K a (n + 1) - charlierPoly K a n =
      C a⁻¹ * ∑ k ∈ range (n + 1),
        C ((n.choose k : K) * a⁻¹ ^ k) * (ascPochhammer K (k + 1)).comp (-X) := by
  rw [charlierPoly_def K a (n + 1), sum_range_succ']
  have h0 : C (((n + 1).choose 0 : K) * a⁻¹ ^ 0) * (ascPochhammer K 0).comp (-X) = 1 := by simp
  have hpas : ∑ k ∈ range (n + 1),
        C (((n + 1).choose (k + 1) : K) * a⁻¹ ^ (k + 1)) * (ascPochhammer K (k + 1)).comp (-X) =
      (C a⁻¹ * ∑ k ∈ range (n + 1),
        C ((n.choose k : K) * a⁻¹ ^ k) * (ascPochhammer K (k + 1)).comp (-X)) +
      ∑ k ∈ range (n + 1),
        C ((n.choose (k + 1) : K) * a⁻¹ ^ (k + 1)) * (ascPochhammer K (k + 1)).comp (-X) := by
    rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ']; simp only [map_add, map_mul]; ring
  have hsecond : (∑ k ∈ range (n + 1),
        C ((n.choose (k + 1) : K) * a⁻¹ ^ (k + 1)) * (ascPochhammer K (k + 1)).comp (-X)) + 1 =
      charlierPoly K a n := by
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, map_zero, zero_mul,
      add_zero, charlierPoly_def K a n, sum_range_succ']; simp
  rw [h0, hpas, add_assoc, hsecond, add_sub_cancel_right]

private lemma ascPochhammer_eval_neg_natCast_eq' {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ring_choose_eq_ascPochhammer_neg' {K : Type*} [Field K] [CharZero K] (x : K) (k : ℕ) :
    Ring.choose x k = (-1 : K) ^ k * (ascPochhammer K k).eval (-x) / (k ! : K) := by
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdesc : (descPochhammer ℤ k).smeval x = (descPochhammer K k).eval x := by
    rw [← eval₂_smulOneHom_eq_smeval, ← eval_map, descPochhammer_map]
  have hch := Ring.descPochhammer_eq_factorial_smul_choose x k
  rw [hdesc, nsmul_eq_mul] at hch
  have hasc := ascPochhammer_eval_neg_eq_descPochhammer K x k
  have hneg : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [eq_div_iff hkf, mul_comm, ← hch, hasc, ← mul_assoc, hneg, one_mul]

private lemma ofReal_eval_charlierPoly (a x : ℝ) (n : ℕ) :
    (((charlierPoly ℝ a n).eval x : ℝ) : ℂ) = (charlierPoly ℂ (a : ℂ) n).eval (x : ℂ) := by
  change Complex.ofRealHom ((charlierPoly ℝ a n).eval x) =
    (charlierPoly ℂ (Complex.ofRealHom a) n).eval (Complex.ofRealHom x)
  rw [← map_charlierPoly, eval_map, eval₂_at_apply]

private lemma hasSum_real_of_complex {f : ℕ → ℝ} {g : ℕ → ℂ} {S : ℝ} {T : ℂ}
    (hC : HasSum g T) (hf : ∀ n, g n = (f n : ℂ)) (hS : T = (S : ℂ)) : HasSum f S := by
  have hre := Complex.hasSum_re hC
  rw [hS, Complex.ofReal_re] at hre
  exact hre.congr_fun fun n ↦ by rw [hf n, Complex.ofReal_re]

/-! ### Section 1: Translation Identity and Three-Term Recurrence -/

section Field

variable (K : Type*) [Field K]

/-- Discrete Chu–Vandermonde translation formula for Charlier polynomials over any field `K`:
`C_n(x + y; a) = ∑ k ∈ range (n + 1), n.choose k * a⁻¹ ^ k * (-x)_k * C_{n - k}(y; a)`. -/
theorem eval_add_charlierPoly (a x y : K) (n : ℕ) :
    (charlierPoly K a n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * a⁻¹ ^ k * (ascPochhammer K k).eval (-x) *
        (charlierPoly K a (n - k)).eval y := by
  rw [eval_charlierPoly]
  have hlhs : ∑ r ∈ range (n + 1),
        (n.choose r : K) * a⁻¹ ^ r * (ascPochhammer K r).eval (-(x + y)) =
      ∑ r ∈ range (n + 1), ∑ k ∈ range (r + 1), (n.choose r : K) * (r.choose k : K) * a⁻¹ ^ r *
        (ascPochhammer K k).eval (-x) * (ascPochhammer K (r - k)).eval (-y) := by
    refine sum_congr rfl fun r _ ↦ ?_
    rw [show -(x + y) = -x + -y by ring, ascPochhammer_eval_add_eq_sum, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  have hrhs : ∑ k ∈ range (n + 1), (n.choose k : K) * a⁻¹ ^ k * (ascPochhammer K k).eval (-x) *
        (charlierPoly K a (n - k)).eval y =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), (n.choose k : K) * ((n - k).choose j : K) *
        a⁻¹ ^ (k + j) * (ascPochhammer K k).eval (-x) * (ascPochhammer K j).eval (-y) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [eval_charlierPoly, mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [hlhs, hrhs, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨r, k⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
  · intro ⟨k, j⟩ hq; simp only [mem_sigma, mem_range] at hq ⊢; omega
  · intro ⟨r, k⟩ hp; simp only [mem_sigma, mem_range] at hp
    exact Sigma.ext (by dsimp; omega) HEq.rfl
  · intro ⟨k, j⟩ hq; simp only [mem_sigma, mem_range] at hq
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · intro ⟨r, k⟩ hp; simp only [mem_sigma, mem_range] at hp
    have hkr : k ≤ r := by omega
    have hch : (n.choose r : K) * (r.choose k : K) =
        (n.choose k : K) * ((n - k).choose (r - k) : K) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := K)) (Nat.choose_mul (n := n) hkr)
    dsimp only; rw [show k + (r - k) = r by omega, hch]

/-- Initial Charlier recurrence at `n = 0`: for `a ≠ 0`,
`C a * charlierPoly K a 1 + (X - C a) * charlierPoly K a 0 = 0`. -/
theorem charlierPoly_one_add_X_sub_mul_zero {a : K} (ha : a ≠ 0) :
    C a * charlierPoly K a 1 + (X - C a) * charlierPoly K a 0 = 0 := by
  rw [charlierPoly_one, charlierPoly_zero, mul_sub, mul_one, mul_one, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ ha, map_one, one_mul]; ring

/-- Three-term recurrence for `Polynomial.charlierPoly` over any field `K`: for `a ≠ 0`,
`C a * C_{n+2}(X; a) + (X - C (n + 1 + a)) * C_{n+1}(X; a) + C (n + 1) * C_n(X; a) = 0`. -/
theorem charlierPoly_three_term {a : K} (ha : a ≠ 0) (n : ℕ) :
    C a * charlierPoly K a (n + 2) + (X - C ((n + 1 : K) + a)) * charlierPoly K a (n + 1) +
      C (n + 1 : K) * charlierPoly K a n = 0 := by
  let Δ : ℕ → K[X] := fun m ↦
    ∑ k ∈ range (m + 1), C ((m.choose k : K) * a⁻¹ ^ k) * (ascPochhammer K (k + 1)).comp (-X)
  have hstep1 : C a * (charlierPoly K a (n + 2) - charlierPoly K a (n + 1)) = Δ (n + 1) := by
    rw [charlierPoly_succ_sub a (n + 1), ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hΔ : Δ (n + 1) = (∑ k ∈ range (n + 2),
      C ((k : K) * ((n + 1).choose k : K) * a⁻¹ ^ k) * (ascPochhammer K k).comp (-X)) -
      X * charlierPoly K a (n + 1) := by
    dsimp only [Δ]; rw [charlierPoly_def K a (n + 1), mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [ascPochhammer_succ_comp_neg_X]; simp only [map_mul]; ring
  have hsum : ∑ k ∈ range (n + 2),
      C ((k : K) * ((n + 1).choose k : K) * a⁻¹ ^ k) * (ascPochhammer K k).comp (-X) =
      C (n + 1 : K) * (C a⁻¹ * Δ n) := by
    rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, map_zero, add_zero]
    dsimp only [Δ]; rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    have hmul : ((j + 1 : ℕ) : K) * ((n + 1).choose (j + 1) : K) =
        ((n + 1 : ℕ) : K) * (n.choose j : K) := by
      have hnat := (Nat.add_one_mul_choose_eq n j).symm; rw [mul_comm] at hnat
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hnat
    rw [hmul, pow_succ', Nat.cast_add, Nat.cast_one]; simp only [map_mul, map_add, map_one]; ring
  rw [hsum, ← charlierPoly_succ_sub a n, ← hstep1] at hΔ
  simp only [map_add] at hΔ ⊢; linear_combination hΔ

/-- Shifted three-term recurrence for `Polynomial.charlierPoly` when `1 ≤ n` and `a ≠ 0`:
`C a * C_{n+1}(X; a) + (X - C (n + a)) * C_n(X; a) + C n * C_{n-1}(X; a) = 0`. -/
theorem charlierPoly_three_term_of_one_le {a : K} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    C a * charlierPoly K a (n + 1) + (X - C ((n : K) + a)) * charlierPoly K a n +
      C (n : K) * charlierPoly K a (n - 1) = 0 := by
  rcases n with _ | m
  · omega
  · simpa [Nat.cast_add, Nat.cast_one] using charlierPoly_three_term K ha m

/-! ### Section 2: Charlier Polynomials of the Second Kind and Casorati Identity -/

/-- The `n`-th Charlier polynomial of the second kind $C_n^*(X; a) \in K[X]$ over a field `K`
with parameter `a : K`, defined recursively by the Charlier three-term recurrence with initial
values `charlierStarPoly K a 0 = 0` and `charlierStarPoly K a 1 = -C a⁻¹`. -/
def charlierStarPoly (a : K) : ℕ → K[X]
  | 0 => 0
  | 1 => -C a⁻¹
  | n + 2 =>
    -C a⁻¹ * ((X - C ((n + 1 : K) + a)) * charlierStarPoly a (n + 1) +
      C (n + 1 : K) * charlierStarPoly a n)

/-- Definitional case characterization of `Polynomial.charlierStarPoly`. -/
theorem charlierStarPoly_def (a : K) (n : ℕ) :
    charlierStarPoly K a n =
      match n with
      | 0 => 0
      | 1 => -C a⁻¹
      | m + 2 => -C a⁻¹ * ((X - C ((m + 1 : K) + a)) * charlierStarPoly K a (m + 1) +
          C (m + 1 : K) * charlierStarPoly K a m) := by
  rcases n with _ | _ | m <;> rfl

/-- Initial value `charlierStarPoly K a 0 = 0`. -/
@[simp, grind =]
theorem charlierStarPoly_zero (a : K) : charlierStarPoly K a 0 = 0 := rfl

/-- Initial value `charlierStarPoly K a 1 = -C a⁻¹`. -/
@[simp, grind =]
theorem charlierStarPoly_one (a : K) : charlierStarPoly K a 1 = -C a⁻¹ := rfl

/-- Two-step recursive unfolding of `charlierStarPoly K a (n + 2)`. -/
theorem charlierStarPoly_add_two (a : K) (n : ℕ) :
    charlierStarPoly K a (n + 2) =
      -C a⁻¹ * ((X - C ((n + 1 : K) + a)) * charlierStarPoly K a (n + 1) +
        C (n + 1 : K) * charlierStarPoly K a n) := rfl

/-- Explicit degree-`2` second-kind Charlier polynomial:
`charlierStarPoly K a 2 = C (a⁻¹ ^ 2) * (X - C (a + 1))`. -/
theorem charlierStarPoly_two (a : K) :
    charlierStarPoly K a 2 = C (a⁻¹ ^ 2) * (X - C (a + 1)) := by
  rw [charlierStarPoly_add_two, charlierStarPoly_one, charlierStarPoly_zero]
  simp only [Nat.cast_zero, zero_add, mul_zero, add_zero, sq, map_mul, map_add, map_one]; ring

/-- Three-term recurrence for `Polynomial.charlierStarPoly` when `a ≠ 0`:
`C a * C_{n+2}^*(X; a) + (X - C (n + 1 + a)) * C_{n+1}^*(X; a) + C (n + 1) * C_n^*(X; a) = 0`. -/
theorem charlierStarPoly_three_term {a : K} (ha : a ≠ 0) (n : ℕ) :
    C a * charlierStarPoly K a (n + 2) + (X - C ((n + 1 : K) + a)) * charlierStarPoly K a (n + 1) +
      C (n + 1 : K) * charlierStarPoly K a n = 0 := by
  rw [charlierStarPoly_add_two, neg_mul, mul_neg, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha,
    map_one, one_mul]; ring

/-- Shifted three-term recurrence for `Polynomial.charlierStarPoly` when `1 ≤ n` and `a ≠ 0`. -/
theorem charlierStarPoly_three_term_of_one_le {a : K} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    C a * charlierStarPoly K a (n + 1) + (X - C ((n : K) + a)) * charlierStarPoly K a n +
      C (n : K) * charlierStarPoly K a (n - 1) = 0 := by
  rcases n with _ | m
  · omega
  · simpa [Nat.cast_add, Nat.cast_one] using charlierStarPoly_three_term K ha m

/-- For `1 ≤ n`, the degree of `charlierStarPoly K a n` is at most `n - 1`. -/
theorem degree_charlierStarPoly_le (a : K) {n : ℕ} (hn : 1 ≤ n) :
    (charlierStarPoly K a n).degree ≤ (n - 1 : ℕ) := by
  have hX_sub : ∀ c : K, (X - C c : K[X]).degree ≤ 1 := fun c ↦
    (degree_sub_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by decide)))
  have hpair : ∀ m : ℕ, (charlierStarPoly K a (m + 1)).degree ≤ m ∧
      (charlierStarPoly K a (m + 2)).degree ≤ (m + 1 : ℕ) := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨by rw [charlierStarPoly_one, degree_neg]; exact degree_C_le, ?_⟩
      rw [charlierStarPoly_two]
      exact (degree_mul_le _ _).trans ((add_le_add degree_C_le (hX_sub _)).trans (by simp))
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [charlierStarPoly_add_two, neg_mul, degree_neg]
      have h1 : ((X - C (((k + 1 : ℕ) : K) + 1 + a)) *
          charlierStarPoly K a (k + 2)).degree ≤ ((k + 2 : ℕ) : WithBot ℕ) :=
        (degree_mul_le _ _).trans ((add_le_add (hX_sub _) ih.2).trans (by norm_cast; omega))
      have h2 : (C (((k + 1 : ℕ) : K) + 1) *
          charlierStarPoly K a (k + 1)).degree ≤ ((k + 2 : ℕ) : WithBot ℕ) :=
        (degree_mul_le _ _).trans ((add_le_add degree_C_le ih.1).trans (by norm_cast; omega))
      have hsum := (degree_add_le _ _).trans (max_le h1 h2)
      exact (degree_mul_le _ _).trans ((add_le_add degree_C_le hsum).trans (by rw [zero_add]))
  rcases n with _ | m
  · omega
  · exact (hpair m).1

/-- For `1 ≤ n`, the `natDegree` of `charlierStarPoly K a n` is at most `n - 1`. -/
theorem natDegree_charlierStarPoly_le (a : K) {n : ℕ} (hn : 1 ≤ n) :
    (charlierStarPoly K a n).natDegree ≤ n - 1 :=
  natDegree_le_iff_degree_le.mpr (degree_charlierStarPoly_le K a hn)

/-- **Casorati (discrete Wronskian) identity** for Charlier polynomials of the first and second
kinds: for `a ≠ 0` and all `n : ℕ`,
`C_n(X; a) * C_{n+1}^*(X; a) - C_{n+1}(X; a) * C_n^*(X; a) = -C (n ! / a ^ (n + 1))`. -/
theorem charlierPoly_mul_charlierStarPoly_succ_sub {a : K} (ha : a ≠ 0) (n : ℕ) :
    charlierPoly K a n * charlierStarPoly K a (n + 1) -
      charlierPoly K a (n + 1) * charlierStarPoly K a n = -C ((n ! : K) / a ^ (n + 1)) := by
  induction n with
  | zero =>
    rw [charlierPoly_zero, charlierStarPoly_one, charlierStarPoly_zero, mul_zero, sub_zero,
      one_mul, Nat.factorial_zero, Nat.cast_one, pow_one, one_div]
  | succ m ih =>
    have hCa_step : C a * (charlierPoly K a (m + 1) * charlierStarPoly K a (m + 2) -
          charlierPoly K a (m + 2) * charlierStarPoly K a (m + 1)) =
        C (m + 1 : K) * (charlierPoly K a m * charlierStarPoly K a (m + 1) -
          charlierPoly K a (m + 1) * charlierStarPoly K a m) := by
      linear_combination charlierPoly K a (m + 1) * charlierStarPoly_three_term K ha m -
        charlierStarPoly K a (m + 1) * charlierPoly_three_term K ha m
    have hmul_inv := congrArg (C a⁻¹ * ·) hCa_step
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul, ih, mul_neg, mul_neg,
      ← mul_assoc, ← C_mul, ← C_mul] at hmul_inv
    rw [hmul_inv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; congr 2
    have hpow : a ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ha
    rw [pow_succ _ (m + 1)]; field_simp [ha, hpow]

end Field

/-- Functoriality of `Polynomial.charlierStarPoly` under field homomorphisms. -/
@[simp]
theorem map_charlierStarPoly {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : K) (n : ℕ) :
    (charlierStarPoly K a n).map f = charlierStarPoly L (f a) n := by
  have hpair : ∀ m : ℕ, (charlierStarPoly K a m).map f = charlierStarPoly L (f a) m ∧
      (charlierStarPoly K a (m + 1)).map f = charlierStarPoly L (f a) (m + 1) := fun m ↦ by
    induction m with
    | zero => simp [charlierStarPoly_zero, charlierStarPoly_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩; rw [charlierStarPoly_add_two, charlierStarPoly_add_two]
      simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_C, Polynomial.map_natCast, Polynomial.map_one, map_X, map_inv₀, map_add,
        map_natCast, map_one, ih.1, ih.2]
  exact (hpair n).1

private lemma ofReal_eval_charlierStarPoly (a x : ℝ) (n : ℕ) :
    (((charlierStarPoly ℝ a n).eval x : ℝ) : ℂ) = (charlierStarPoly ℂ (a : ℂ) n).eval (x : ℂ) := by
  change Complex.ofRealHom ((charlierStarPoly ℝ a n).eval x) =
    (charlierStarPoly ℂ (Complex.ofRealHom a) n).eval (Complex.ofRealHom x)
  rw [← map_charlierStarPoly, eval_map, eval₂_at_apply]

/-! ### Section 3: Exponential Generating Functions -/

section GeneratingFunction

private lemma hasSum_charlierPoly_of_hasSum_pochhammer (a x z B : ℂ)
    (hg : HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval (-x) * (a⁻¹ * z) ^ k / (k ! : ℂ)) B)
    (hg_norm : Summable
      (fun k : ℕ ↦ ‖(ascPochhammer ℂ k).eval (-x) * (a⁻¹ * z) ^ k / (k ! : ℂ)‖)) :
    HasSum (fun n : ℕ ↦ (charlierPoly ℂ a n).eval x * z ^ n / (n ! : ℂ)) (Complex.exp z * B) := by
  let f : ℕ → ℂ := fun j ↦ z ^ j / (j ! : ℂ)
  let g : ℕ → ℂ := fun k ↦ (ascPochhammer ℂ k).eval (-x) * (a⁻¹ * z) ^ k / (k ! : ℂ)
  have hf : HasSum f (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa only [f, div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp z
  have hf_norm : Summable (fun j : ℕ ↦ ‖f j‖) :=
    (Real.summable_pow_div_factorial ‖z‖).congr fun j ↦ by simp [f]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf.tsum_eq, hg.tsum_eq] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  change (charlierPoly ℂ a n).eval x * z ^ n / (n ! : ℂ) = ∑ j ∈ range (n + 1), f j * g (n - j)
  rw [← sum_range_reflect (fun j ↦ f j * g (n - j)) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  rw [eval_charlierPoly, sum_mul, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.sub_sub_self hkn]
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hchoose : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k) ! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hzpow : z ^ (n - k) * z ^ k = z ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  dsimp only [f, g]; rw [mul_pow]; field_simp [hkf, hnkf, hnf]
  rw [← hzpow, ← hchoose]; ring

/-- **Complex exponential generating function at natural arguments**: for `a ≠ 0`, `m : ℕ`, and
every `z : ℂ`, `∑' n, C_n(m; a) * z ^ n / n! = Complex.exp z * (1 - z / a) ^ m`. -/
theorem hasSum_charlierPoly_eval_natCast_complex {a : ℂ} (ha : a ≠ 0) (m : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (charlierPoly ℂ a n).eval (m : ℂ) * z ^ n / (n ! : ℂ))
      (Complex.exp z * (1 - z / a) ^ m) := by
  let g : ℕ → ℂ := fun k ↦ (ascPochhammer ℂ k).eval (-(m : ℂ)) * (a⁻¹ * z) ^ k / (k ! : ℂ)
  have hsupp : ∀ k ∉ range (m + 1), g k = 0 := fun k hk ↦ by
    have hlt : m < k := by rw [mem_range] at hk; omega
    dsimp only [g]; rw [ascPochhammer_eval_neg_natCast_of_lt hlt, zero_mul, zero_div]
  have hsupp_norm : ∀ k ∉ range (m + 1), ‖g k‖ = 0 := fun k hk ↦ by rw [hsupp k hk, norm_zero]
  have hg_sum : ∑ k ∈ range (m + 1), g k = (1 - z / a) ^ m := by
    rw [show (1 - z / a : ℂ) = (-z / a) + 1 by ring, add_pow]
    refine sum_congr rfl fun k _ ↦ ?_
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hpow : (-z / a) ^ k = (-1 : ℂ) ^ k * (a⁻¹ * z) ^ k := by
      rw [show -z / a = (-1 : ℂ) * (a⁻¹ * z) by field_simp [ha], mul_pow]
    dsimp only [g]; rw [ascPochhammer_eval_neg_natCast_eq', one_pow, mul_one, hpow]
    field_simp [hkf]
  exact hasSum_charlierPoly_of_hasSum_pochhammer a (m : ℂ) z ((1 - z / a) ^ m)
    (hg_sum ▸ hasSum_sum_of_ne_finset_zero hsupp) (summable_of_ne_finset_zero hsupp_norm)

/-- **Real exponential generating function at natural arguments**: for `a ≠ 0`, `m : ℕ`, and
every `z : ℝ`, `∑' n, C_n(m; a) * z ^ n / n! = Real.exp z * (1 - z / a) ^ m`. -/
theorem hasSum_charlierPoly_eval_natCast_real {a : ℝ} (ha : a ≠ 0) (m : ℕ) (z : ℝ) :
    HasSum (fun n : ℕ ↦ (charlierPoly ℝ a n).eval (m : ℝ) * z ^ n / (n ! : ℝ))
      (Real.exp z * (1 - z / a) ^ m) := by
  refine hasSum_real_of_complex
    (hasSum_charlierPoly_eval_natCast_complex (Complex.ofReal_ne_zero.mpr ha) m (z : ℂ))
    (fun n ↦ ?_) ?_
  · rw [← Complex.ofReal_natCast m, ← ofReal_eval_charlierPoly]; push_cast; rfl
  · rw [← Complex.ofReal_exp]; push_cast; rfl

/-- **Complex exponential generating function for general arguments**: for `a x z : ℂ` with
`‖z‖ < ‖a‖`, `∑' n, C_n(x; a) * z ^ n / n! = Complex.exp z * (1 - z / a) ^ x`. -/
theorem hasSum_charlierPoly_eval_complex {a z : ℂ} (hza : ‖z‖ < ‖a‖) (x : ℂ) :
    HasSum (fun n : ℕ ↦ (charlierPoly ℂ a n).eval x * z ^ n / (n ! : ℂ))
      (Complex.exp z * (1 - z / a) ^ x) := by
  have ha_pos : 0 < ‖a‖ := (norm_nonneg z).trans_lt hza
  have ha : a ≠ 0 := norm_pos_iff.mp ha_pos
  let w : ℂ := -z / a
  have hw_eball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    dsimp only [w]; rwa [norm_div, norm_neg, div_lt_one ha_pos]
  have hterm : ∀ k : ℕ,
      (ascPochhammer ℂ k).eval (-x) * (a⁻¹ * z) ^ k / (k ! : ℂ) = Ring.choose x k * w ^ k := by
    intro k
    have hw_eq : w = (-1 : ℂ) * (a⁻¹ * z) := by dsimp only [w]; field_simp [ha]
    have hneg : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [ring_choose_eq_ascPochhammer_neg', hw_eq, mul_pow]
    linear_combination -((ascPochhammer ℂ k).eval (-x) * (a⁻¹ * z) ^ k / (k ! : ℂ)) * hneg
  have hbin : HasSum (fun k : ℕ ↦ Ring.choose x k * w ^ k) ((1 + w) ^ x) := by
    simpa [_root_.binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using
      (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := x)).hasSum hw_eball
  have hbin_norm : Summable (fun k : ℕ ↦ ‖Ring.choose x k * w ^ k‖) := by
    simpa [_root_.binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using
      (binomialSeries ℂ x).summable_norm_apply
        (Metric.eball_subset_eball binomialSeries_radius_ge_one hw_eball)
  rw [show 1 - z / a = 1 + w by dsimp only [w]; ring]
  exact hasSum_charlierPoly_of_hasSum_pochhammer a x z ((1 + w) ^ x)
    (hbin.congr_fun hterm) (hbin_norm.congr fun k ↦ by rw [hterm k])

/-- **Real exponential generating function for general arguments**: for `a x z : ℝ` with
`|z| < |a|`, `∑' n, C_n(x; a) * z ^ n / n! = Real.exp z * (1 - z / a) ^ x`. -/
theorem hasSum_charlierPoly_eval_real {a z : ℝ} (hza : |z| < |a|) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (charlierPoly ℝ a n).eval x * z ^ n / (n ! : ℝ))
      (Real.exp z * (1 - z / a) ^ x) := by
  have hdiv : |z / a| < 1 := by rwa [abs_div, div_lt_one ((abs_nonneg z).trans_lt hza)]
  have hbase_pos : 0 < 1 - z / a := by linarith [(abs_lt.mp hdiv).2]
  refine hasSum_real_of_complex
    (hasSum_charlierPoly_eval_complex (by simpa using hza : ‖(z : ℂ)‖ < ‖(a : ℂ)‖) (x : ℂ))
    (fun n ↦ by rw [← ofReal_eval_charlierPoly]; push_cast; rfl) ?_
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow hbase_pos.le]
  push_cast; rfl

end GeneratingFunction

/-! ### Section 4: Poisson Orthogonality -/

section PoissonOrthogonality

private lemma hasSum_charlierPoly_poisson_complex {a : ℂ} (ha : a ≠ 0) (r : ℕ) :
    HasSum (fun k : ℕ ↦ (charlierPoly ℂ a r).eval (k : ℂ) * (a ^ k / (k ! : ℂ) * Complex.exp (-a)))
      (if r = 0 then 1 else 0) := by
  have hegf := (hasSum_charlierPoly_eval_natCast_complex ha r a).mul_right (Complex.exp (-a))
  have hlim : Complex.exp a * (1 - a / a) ^ r * Complex.exp (-a) = if r = 0 then 1 else 0 := by
    rw [div_self ha, sub_self, mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul]
    rcases r with _ | m <;> simp [zero_pow]
  rw [← hlim]; exact hegf.congr_fun fun k ↦ by rw [eval_natCast_charlierPoly_symm]; ring

private lemma hasSum_ascPochhammer_mul_charlierPoly_poisson_complex {a : ℂ} (ha : a ≠ 0)
    (j m : ℕ) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ j).eval (-(k : ℂ)) * (charlierPoly ℂ a m).eval (k : ℂ) *
      (a ^ k / (k ! : ℂ) * Complex.exp (-a)))
      ((-a) ^ j * a⁻¹ ^ m * (ascPochhammer ℂ m).eval (-(j : ℂ))) := by
  rw [← hasSum_nat_add_iff' j]
  have hlow : ∑ k ∈ range j, (ascPochhammer ℂ j).eval (-(k : ℂ)) *
      (charlierPoly ℂ a m).eval (k : ℂ) * (a ^ k / (k ! : ℂ) * Complex.exp (-a)) = 0 :=
    sum_eq_zero fun k hk ↦ by rw [ascPochhammer_eval_neg_natCast_of_lt (mem_range.mp hk)]; ring
  rw [hlow, sub_zero]
  have hsum_s : HasSum (fun l : ℕ ↦ ∑ s ∈ range (m + 1),
      (m.choose s : ℂ) * a⁻¹ ^ s * (ascPochhammer ℂ s).eval (-(j : ℂ)) *
        ((charlierPoly ℂ a (m - s)).eval (l : ℂ) * (a ^ l / (l ! : ℂ) * Complex.exp (-a))))
      (a⁻¹ ^ m * (ascPochhammer ℂ m).eval (-(j : ℂ))) := by
    have hs := hasSum_sum fun s (_ : s ∈ range (m + 1)) ↦
      (hasSum_charlierPoly_poisson_complex ha (m - s)).mul_left
        ((m.choose s : ℂ) * a⁻¹ ^ s * (ascPochhammer ℂ s).eval (-(j : ℂ)))
    have hsum_eq : (∑ s ∈ range (m + 1), (m.choose s : ℂ) * a⁻¹ ^ s *
        (ascPochhammer ℂ s).eval (-(j : ℂ)) * (if m - s = 0 then 1 else 0)) =
        a⁻¹ ^ m * (ascPochhammer ℂ m).eval (-(j : ℂ)) := by
      rw [sum_eq_single m]
      · simp
      · intro s hs_mem hsm; have hlt := mem_range.mp hs_mem; simp [show m - s ≠ 0 by omega]
      · simp
    rwa [hsum_eq] at hs
  rw [show (-a) ^ j * a⁻¹ ^ m * (ascPochhammer ℂ m).eval (-(j : ℂ)) =
    (-a) ^ j * (a⁻¹ ^ m * (ascPochhammer ℂ m).eval (-(j : ℂ))) by ring]
  refine (hsum_s.mul_left ((-a) ^ j)).congr_fun fun l ↦ ?_
  have hadd : (charlierPoly ℂ a m).eval (((l + j : ℕ) : ℂ)) = ∑ s ∈ range (m + 1),
      (m.choose s : ℂ) * a⁻¹ ^ s * (ascPochhammer ℂ s).eval (-(j : ℂ)) *
        (charlierPoly ℂ a (m - s)).eval (l : ℂ) := by
    rw [Nat.cast_add, add_comm (l : ℂ), eval_add_charlierPoly]
  have hpoch : (ascPochhammer ℂ j).eval (-(((l + j : ℕ) : ℂ))) *
      (a ^ (l + j) / (((l + j) ! : ℂ)) * Complex.exp (-a)) =
      (-a) ^ j * (a ^ l / (l ! : ℂ) * Complex.exp (-a)) := by
    have hfac : ((l + j).choose j : ℂ) * (j ! : ℂ) * (l ! : ℂ) = (((l + j) ! : ℂ)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j l)
      rw [Nat.add_sub_cancel] at h1; exact_mod_cast h1
    have hlf : (l ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have hljf : (((l + j) ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (l + j).factorial_ne_zero
    rw [ascPochhammer_eval_neg_natCast_eq', pow_add, neg_eq_neg_one_mul a, mul_pow]
    field_simp [hlf, hljf]; rw [← hfac]; ring
  symm
  calc (-a) ^ j * ∑ s ∈ range (m + 1), (m.choose s : ℂ) * a⁻¹ ^ s *
          (ascPochhammer ℂ s).eval (-(j : ℂ)) *
          ((charlierPoly ℂ a (m - s)).eval (l : ℂ) * (a ^ l / (l ! : ℂ) * Complex.exp (-a)))
      = (∑ s ∈ range (m + 1), (m.choose s : ℂ) * a⁻¹ ^ s * (ascPochhammer ℂ s).eval (-(j : ℂ)) *
          (charlierPoly ℂ a (m - s)).eval (l : ℂ)) *
          ((-a) ^ j * (a ^ l / (l ! : ℂ) * Complex.exp (-a))) := by
        rw [sum_mul, mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
    _ = (charlierPoly ℂ a m).eval (((l + j : ℕ) : ℂ)) *
          ((ascPochhammer ℂ j).eval (-(((l + j : ℕ) : ℂ))) *
            (a ^ (l + j) / (((l + j) ! : ℂ)) * Complex.exp (-a))) := by rw [← hadd, hpoch]
    _ = _ := by ring

private lemma hasSum_charlierPoly_mul_poisson_complex_of_le {a : ℂ} (ha : a ≠ 0) {n m : ℕ}
    (hnm : n ≤ m) :
    HasSum (fun k : ℕ ↦ (charlierPoly ℂ a n).eval (k : ℂ) * (charlierPoly ℂ a m).eval (k : ℂ) *
      (a ^ k / (k ! : ℂ) * Complex.exp (-a))) (if n = m then (n ! : ℂ) / a ^ n else 0) := by
  have hs := hasSum_sum fun j (_ : j ∈ range (n + 1)) ↦
    (hasSum_ascPochhammer_mul_charlierPoly_poisson_complex ha j m).mul_left
      ((n.choose j : ℂ) * a⁻¹ ^ j)
  have hlim : (∑ j ∈ range (n + 1), (n.choose j : ℂ) * a⁻¹ ^ j *
      ((-a) ^ j * a⁻¹ ^ m * (ascPochhammer ℂ m).eval (-(j : ℂ)))) =
      if n = m then (n ! : ℂ) / a ^ n else 0 := by
    rcases lt_or_eq_of_le hnm with hlt | rfl
    · simp only [hlt.ne, ↓reduceIte]; refine sum_eq_zero fun j hj ↦ ?_
      rw [ascPochhammer_eval_neg_natCast_of_lt
        ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans_lt hlt)]
      ring
    · simp only [↓reduceIte]; rw [sum_eq_single n]
      · rw [Nat.choose_self, Nat.cast_one, one_mul, ascPochhammer_eval_neg_natCast_eq',
          Nat.choose_self, Nat.cast_one, mul_one, neg_eq_neg_one_mul a, mul_pow]
        have ha_inv : a⁻¹ ^ n * a ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
        have hneg : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
        calc a⁻¹ ^ n * ((-1 : ℂ) ^ n * a ^ n * a⁻¹ ^ n * ((-1 : ℂ) ^ n * (n ! : ℂ)))
            = (a⁻¹ ^ n * a ^ n) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
                ((n ! : ℂ) * a⁻¹ ^ n) := by ring
          _ = (n ! : ℂ) / a ^ n := by rw [ha_inv, hneg, one_mul, one_mul, inv_pow, div_eq_mul_inv]
      · intro j hj hjn
        rw [ascPochhammer_eval_neg_natCast_of_lt
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjn)]; ring
      · simp
  rw [← hlim]; refine hs.congr_fun fun k ↦ ?_
  rw [eval_charlierPoly ℂ a (k : ℂ) n, sum_mul, sum_mul]; exact sum_congr rfl fun j _ ↦ by ring

/-- **Complex Poisson orthogonality for Charlier polynomials**: for `a : ℂ` with `a ≠ 0` and all
`n m : ℕ`,
`∑' k, C_n(k; a) * C_m(k; a) * (a ^ k / k! * exp (-a)) = if n = m then n! / a ^ n else 0`. -/
theorem hasSum_charlierPoly_mul_poisson_complex {a : ℂ} (ha : a ≠ 0) (n m : ℕ) :
    HasSum (fun k : ℕ ↦ (charlierPoly ℂ a n).eval (k : ℂ) * (charlierPoly ℂ a m).eval (k : ℂ) *
      (a ^ k / (k ! : ℂ) * Complex.exp (-a))) (if n = m then (n ! : ℂ) / a ^ n else 0) := by
  rcases le_total n m with hnm | hmn
  · exact hasSum_charlierPoly_mul_poisson_complex_of_le ha hnm
  · have hlim : (if m = n then (m ! : ℂ) / a ^ m else 0) =
        if n = m then (n ! : ℂ) / a ^ n else 0 := by
      by_cases h : m = n
      · subst h; rfl
      · simp [h, Ne.symm h]
    rw [← hlim]
    exact (hasSum_charlierPoly_mul_poisson_complex_of_le ha hmn).congr_fun fun k ↦ by ring

/-- **Real Poisson orthogonality for Charlier polynomials**: for `a : ℝ` with `a ≠ 0` and all
`n m : ℕ`,
`∑' k, C_n(k; a) * C_m(k; a) * (a ^ k / k! * Real.exp (-a)) = if n = m then n! / a ^ n else 0`. -/
theorem hasSum_charlierPoly_mul_poisson_real {a : ℝ} (ha : a ≠ 0) (n m : ℕ) :
    HasSum (fun k : ℕ ↦ (charlierPoly ℝ a n).eval (k : ℝ) * (charlierPoly ℝ a m).eval (k : ℝ) *
      (a ^ k / (k ! : ℝ) * Real.exp (-a))) (if n = m then (n ! : ℝ) / a ^ n else 0) := by
  refine hasSum_real_of_complex
    (hasSum_charlierPoly_mul_poisson_complex (Complex.ofReal_ne_zero.mpr ha) n m) (fun k ↦ ?_) ?_
  · rw [← Complex.ofReal_natCast k, ← ofReal_eval_charlierPoly, ← ofReal_eval_charlierPoly,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; rfl
  · split_ifs <;> push_cast <;> rfl

private lemma integrable_eval_poly_poissonMeasure (r : ℝ≥0) (P : ℝ[X]) :
    Integrable (fun k : ℕ ↦ P.eval (k : ℝ)) (poissonMeasure r) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr (Eventually.of_forall fun _ ↦ eval_add.symm)
  | monomial i c =>
    simp_rw [eval_monomial]
    refine ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r
      (i : ℝ)).const_mul c).congr (Eventually.of_forall fun k ↦ ?_)
    dsimp only; rw [Real.rpow_natCast]

/-- Products of Charlier polynomials are integrable against `ProbabilityTheory.poissonMeasure r`
for every rate `r : ℝ≥0`. -/
theorem integrable_charlierPoly_mul_poissonMeasure (r : ℝ≥0) (n m : ℕ) :
    Integrable (fun k : ℕ ↦ (charlierPoly ℝ (r : ℝ) n).eval (k : ℝ) *
      (charlierPoly ℝ (r : ℝ) m).eval (k : ℝ)) (poissonMeasure r) := by
  simpa only [eval_mul] using
    integrable_eval_poly_poissonMeasure r (charlierPoly ℝ (r : ℝ) n * charlierPoly ℝ (r : ℝ) m)

/-- **`ProbabilityTheory.poissonMeasure` Bochner integral orthogonality** for Charlier polynomials:
for `r : ℝ≥0` with `0 < r` and all `n m : ℕ`,
`∫ k, C_n(k; r) * C_m(k; r) ∂poissonMeasure r = if n = m then n! / r ^ n else 0`. -/
theorem integral_charlierPoly_mul_poissonMeasure {r : ℝ≥0} (hr : 0 < r) (n m : ℕ) :
    (∫ k : ℕ, (charlierPoly ℝ (r : ℝ) n).eval (k : ℝ) * (charlierPoly ℝ (r : ℝ) m).eval (k : ℝ)
      ∂poissonMeasure r) = if n = m then (n ! : ℝ) / (r : ℝ) ^ n else 0 := by
  rw [integral_poissonMeasure]
  refine (tsum_congr fun k ↦ ?_).trans
    (hasSum_charlierPoly_mul_poisson_real (NNReal.coe_ne_zero.mpr hr.ne') n m).tsum_eq
  simp only [smul_eq_mul]; ring

end PoissonOrthogonality

/-! ### Section 5: Stieltjes–Kummer Transform for Charlier Polynomials -/

section StieltjesKummer

private lemma ascPochhammer_eval_mul_succ (z : ℂ) (k : ℕ) :
    z * (ascPochhammer ℂ k).eval (z + 1) = (ascPochhammer ℂ k).eval z * (z + k) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  have hleft : (ascPochhammer ℂ (k + 1)).eval z = z * (ascPochhammer ℂ k).eval (z + 1) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
  rw [← hleft, ascPochhammer_succ_eval]

private lemma ascPochhammer_eval_succ_ne_zero {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (k : ℕ) :
    (ascPochhammer ℂ k).eval (z + 1) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hjz⟩
  exact hz (j + 1) (by push_cast; linear_combination hjz)

/-- **`m = 0` complex Stieltjes–Kummer transform** against Poisson weights: for all `a : ℂ` and
`z : ℂ` with `∀ k : ℕ, z + k ≠ 0`,
`∑' k, (z + k)⁻¹ * (a ^ k / k! * Complex.exp (-a)) = z⁻¹ * Complex.kummerM 1 (z + 1) (-a)`. -/
theorem hasSum_inv_add_poisson_kummerM_complex (a : ℂ) {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    HasSum (fun k : ℕ ↦ (z + k)⁻¹ * (a ^ k / (k ! : ℂ) * Complex.exp (-a)))
      (z⁻¹ * Complex.kummerM 1 (z + 1) (-a)) := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hb1 : ∀ n : ℕ, z + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hz (n + 1)
  have hkummer := (Complex.hasSum_kummerM z hb1 a).mul_left (z⁻¹ * Complex.exp (-a))
  have htrans := Complex.kummerM_kummer_transform 1 hb1 (-a)
  rw [add_sub_cancel_right, neg_neg] at htrans
  rw [htrans, ← mul_assoc]; refine hkummer.congr_fun fun k ↦ ?_
  have hpoch_ne : (ascPochhammer ℂ k).eval (z + 1) ≠ 0 := ascPochhammer_eval_succ_ne_zero hz k
  have hzk : z + k ≠ 0 := hz k
  have hquot : (ascPochhammer ℂ k).eval z / (ascPochhammer ℂ k).eval (z + 1) = z / (z + k) := by
    rw [div_eq_div_iff hpoch_ne hzk]; linear_combination -(ascPochhammer_eval_mul_succ z k)
  calc (z + (k : ℂ))⁻¹ * (a ^ k / (k ! : ℂ) * Complex.exp (-a))
      = z⁻¹ * (z / (z + k)) * (a ^ k / (k ! : ℂ) * Complex.exp (-a)) := by field_simp [hz0, hzk]
    _ = z⁻¹ * Complex.exp (-a) * (((ascPochhammer ℂ k).eval z / (ascPochhammer ℂ k).eval (z + 1)) /
          (k ! : ℂ) * a ^ k) := by rw [hquot]; ring
    _ = z⁻¹ * Complex.exp (-a) * ((ascPochhammer ℂ k).eval z /
          ((ascPochhammer ℂ k).eval (z + 1) * (k ! : ℂ)) * a ^ k) := by rw [div_div]

/-- **`m = 0` real Stieltjes–Kummer transform** against Poisson weights: for all `a : ℝ` and
`z : ℝ` with `∀ k : ℕ, z + k ≠ 0`,
`∑' k, (z + k)⁻¹ * (a ^ k / k! * Real.exp (-a)) = z⁻¹ * Real.kummerM 1 (z + 1) (-a)`. -/
theorem hasSum_inv_add_poisson_kummerM_real (a : ℝ) {z : ℝ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    HasSum (fun k : ℕ ↦ (z + k)⁻¹ * (a ^ k / (k ! : ℝ) * Real.exp (-a)))
      (z⁻¹ * Real.kummerM 1 (z + 1) (-a)) := by
  have hzC : ∀ k : ℕ, (z : ℂ) + k ≠ 0 := fun k ↦ by exact_mod_cast hz k
  refine hasSum_real_of_complex (hasSum_inv_add_poisson_kummerM_complex (a : ℂ) hzC)
    (fun k ↦ by rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; rfl) ?_
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
    Real.complex_kummerM_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul]

/-- **Complex Stieltjes–Kummer transform for Charlier polynomials** (Guillemin–Henrici–Charlier
identity): for `a : ℂ` with `a ≠ 0`, `z : ℂ` with `∀ k : ℕ, z + k ≠ 0`, and all `m : ℕ`,
`∑' k, (C_m(k; a) / (z + k)) * (a ^ k / k! * exp (-a)) =
  C_m(-z; a) * (z⁻¹ * Complex.kummerM 1 (z + 1) (-a)) + C_m^*(-z; a)`. -/
theorem hasSum_charlierPoly_div_add_poisson_complex {a : ℂ} (ha : a ≠ 0) {z : ℂ}
    (hz : ∀ k : ℕ, z + k ≠ 0) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (charlierPoly ℂ a m).eval (k : ℂ) / (z + k) *
      (a ^ k / (k ! : ℂ) * Complex.exp (-a)))
      ((charlierPoly ℂ a m).eval (-z) * (z⁻¹ * Complex.kummerM 1 (z + 1) (-a)) +
        (charlierStarPoly ℂ a m).eval (-z)) := by
  let I₀ : ℂ := z⁻¹ * Complex.kummerM 1 (z + 1) (-a)
  let w : ℕ → ℂ := fun k ↦ a ^ k / (k ! : ℂ) * Complex.exp (-a)
  let P : ℕ → Prop := fun n ↦
    HasSum (fun k : ℕ ↦ (charlierPoly ℂ a n).eval (k : ℂ) / (z + k) * w k)
      ((charlierPoly ℂ a n).eval (-z) * I₀ + (charlierStarPoly ℂ a n).eval (-z))
  have hP0 : P 0 := by
    dsimp only [P, I₀, w]
    rw [charlierPoly_zero, eval_one, one_mul, charlierStarPoly_zero, eval_zero, add_zero]
    exact (hasSum_inv_add_poisson_kummerM_complex a hz).congr_fun fun k ↦ by rw [eval_one, one_div]
  have hP1 : P 1 := by
    dsimp only [P, I₀, w]
    have hw1 : HasSum w 1 := by
      simpa only [w, charlierPoly_zero, eval_one, one_mul, ↓reduceIte, Nat.factorial_zero,
        Nat.cast_one, pow_zero, div_one] using hasSum_charlierPoly_mul_poisson_complex ha 0 0
    have hcomb := ((hasSum_inv_add_poisson_kummerM_complex a hz).mul_left
      (1 + a⁻¹ * z)).sub (hw1.mul_left a⁻¹)
    have hlim : (1 + a⁻¹ * z) * I₀ - a⁻¹ * 1 =
        (charlierPoly ℂ a 1).eval (-z) * I₀ + (charlierStarPoly ℂ a 1).eval (-z) := by
      rw [charlierPoly_one, charlierStarPoly_one]
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_neg, eval_X]; ring
    rw [← hlim]; refine hcomb.congr_fun fun k ↦ ?_
    have hzk : z + k ≠ 0 := hz k; dsimp only [w]; rw [charlierPoly_one]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]; field_simp [hzk]; ring
  have hpair : ∀ n : ℕ, P n ∧ P (n + 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨hP0, hP1⟩
    | succ l ih =>
      refine ⟨ih.2, ?_⟩; dsimp only [P] at ih ⊢
      have horth : HasSum (fun k : ℕ ↦ (charlierPoly ℂ a (l + 1)).eval (k : ℂ) * w k) 0 := by
        simpa only [w, charlierPoly_zero, eval_one, mul_one, Nat.succ_ne_zero, ↓reduceIte] using
          hasSum_charlierPoly_mul_poisson_complex ha (l + 1) 0
      let c₁ : ℂ := -a⁻¹ * (-z - ((l + 1 : ℂ) + a))
      let c₀ : ℂ := -a⁻¹ * (l + 1 : ℂ)
      have hcomb := ((ih.2.mul_left c₁).add (ih.1.mul_left c₀)).sub (horth.mul_left a⁻¹)
      have hlim : c₁ * ((charlierPoly ℂ a (l + 1)).eval (-z) * I₀ +
            (charlierStarPoly ℂ a (l + 1)).eval (-z)) +
          c₀ * ((charlierPoly ℂ a l).eval (-z) * I₀ + (charlierStarPoly ℂ a l).eval (-z)) -
          a⁻¹ * 0 = (charlierPoly ℂ a (l + 2)).eval (-z) * I₀ +
            (charlierStarPoly ℂ a (l + 2)).eval (-z) := by
        have hrec_z := congrArg (eval (-z)) (charlierPoly_three_term ℂ ha l)
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hrec_z
        have hstar_z := congrArg (eval (-z)) (charlierStarPoly_add_two ℂ a l)
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_neg, eval_X] at hstar_z
        dsimp only [c₁, c₀]; rw [hstar_z]; field_simp [ha]; linear_combination -I₀ * hrec_z
      rw [← hlim]; refine hcomb.congr_fun fun k ↦ ?_
      have hzk : z + k ≠ 0 := hz k
      have hrec_k := congrArg (eval (k : ℂ)) (charlierPoly_three_term ℂ ha l)
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hrec_k
      dsimp only [c₁, c₀]; field_simp [ha, hzk]; linear_combination w k * hrec_k
  exact (hpair m).1

/-- **Real Stieltjes–Kummer transform for Charlier polynomials**: for `a : ℝ` with `a ≠ 0`,
`z : ℝ` with `∀ k : ℕ, z + k ≠ 0`, and all `m : ℕ`,
`∑' k, (C_m(k; a) / (z + k)) * (a ^ k / k! * Real.exp (-a)) =
  C_m(-z; a) * (z⁻¹ * Real.kummerM 1 (z + 1) (-a)) + C_m^*(-z; a)`. -/
theorem hasSum_charlierPoly_div_add_poisson_real {a : ℝ} (ha : a ≠ 0) {z : ℝ}
    (hz : ∀ k : ℕ, z + k ≠ 0) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (charlierPoly ℝ a m).eval (k : ℝ) / (z + k) *
      (a ^ k / (k ! : ℝ) * Real.exp (-a)))
      ((charlierPoly ℝ a m).eval (-z) * (z⁻¹ * Real.kummerM 1 (z + 1) (-a)) +
        (charlierStarPoly ℝ a m).eval (-z)) := by
  have hzC : ∀ k : ℕ, (z : ℂ) + k ≠ 0 := fun k ↦ by exact_mod_cast hz k
  refine hasSum_real_of_complex
    (hasSum_charlierPoly_div_add_poisson_complex (Complex.ofReal_ne_zero.mpr ha) hzC m)
    (fun k ↦ ?_) ?_
  · rw [← Complex.ofReal_natCast k, ← ofReal_eval_charlierPoly, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]; push_cast; rfl
  · have hkM : Complex.kummerM 1 ((z : ℂ) + 1) (-(a : ℂ)) =
        (Real.kummerM 1 (z + 1) (-a) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
        Real.complex_kummerM_ofReal]
    rw [hkM, ← Complex.ofReal_neg, ← ofReal_eval_charlierPoly, ← ofReal_eval_charlierStarPoly]
    push_cast; rfl

private lemma exists_norm_inv_add_le (z : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖(z + k)⁻¹‖ ≤ M := by
  let N : ℕ := Nat.ceil ‖z‖ + 1
  let M : ℝ := max ((range N).sup' ⟨0, by simp [N]⟩ fun k : ℕ ↦ ‖(z + (k : ℂ))⁻¹‖) 1
  refine ⟨M, le_max_of_le_right zero_le_one, fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact le_max_of_le_left (le_sup' (fun j : ℕ ↦ ‖(z + (j : ℂ))⁻¹‖) (mem_range.mpr hk))
  · have hk_ge : ‖z‖ + 1 ≤ (k : ℝ) := by
      have hN : (Nat.ceil ‖z‖ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hk
      linarith [Nat.le_ceil ‖z‖]
    have hnorm_ge : 1 ≤ ‖z + (k : ℂ)‖ := by
      have htri : (k : ℝ) - ‖z‖ ≤ ‖(k : ℂ) - (-z)‖ := by simpa using norm_sub_norm_le (k : ℂ) (-z)
      rw [sub_neg_eq_add, add_comm (k : ℂ)] at htri; linarith
    rw [norm_inv]; exact (inv_le_one_of_one_le₀ hnorm_ge).trans (le_max_right _ 1)

private lemma integrable_charlierPoly_div_add_poissonMeasure_complex (r : ℝ≥0) (z : ℂ) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (charlierPoly ℂ (r : ℂ) m).eval (k : ℂ) / (z + k))
      (poissonMeasure r) := by
  obtain ⟨M, _, hM⟩ := exists_norm_inv_add_le z
  have hint_poly := integrable_eval_poly_poissonMeasure r (charlierPoly ℝ (r : ℝ) m)
  refine (hint_poly.norm.const_mul M).mono' (.of_discrete) (Eventually.of_forall fun k ↦ ?_)
  have hev : (charlierPoly ℂ (r : ℂ) m).eval (k : ℂ) =
      (((charlierPoly ℝ (r : ℝ) m).eval (k : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast k, ← ofReal_eval_charlierPoly]
  rw [div_eq_mul_inv, norm_mul, hev, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)

private lemma integrable_charlierPoly_div_add_poissonMeasure_real (r : ℝ≥0) (z : ℝ) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (charlierPoly ℝ (r : ℝ) m).eval (k : ℝ) / (z + k))
      (poissonMeasure r) := by
  refine (Complex.reCLM.integrable_comp
    (integrable_charlierPoly_div_add_poissonMeasure_complex r (z : ℂ) m)).congr
    (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_def]
  have hterm : (charlierPoly ℂ (r : ℂ) m).eval (k : ℂ) / ((z : ℂ) + k) =
      ((((charlierPoly ℝ (r : ℝ) m).eval (k : ℝ) / (z + k) : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_natCast k, ← ofReal_eval_charlierPoly]; push_cast; rfl
  rw [Complex.reCLM_apply, hterm, Complex.ofReal_re]

/-- **Complex `ProbabilityTheory.poissonMeasure` Stieltjes–Kummer integral** for `0 < r` and
`∀ k : ℕ, z + k ≠ 0`. -/
theorem integral_charlierPoly_div_add_poissonMeasure_complex {r : ℝ≥0} (hr : 0 < r) {z : ℂ}
    (hz : ∀ k : ℕ, z + k ≠ 0) (m : ℕ) :
    (∫ k : ℕ, (charlierPoly ℂ (r : ℂ) m).eval (k : ℂ) / (z + k) ∂poissonMeasure r) =
      (charlierPoly ℂ (r : ℂ) m).eval (-z) * (z⁻¹ * Complex.kummerM 1 (z + 1) (-(r : ℂ))) +
        (charlierStarPoly ℂ (r : ℂ) m).eval (-z) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hr.ne')
  rw [integral_poissonMeasure]
  refine (tsum_congr fun k ↦ ?_).trans
    (hasSum_charlierPoly_div_add_poisson_complex hrC hz m).tsum_eq
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast]; ring

/-- **Real `ProbabilityTheory.poissonMeasure` Stieltjes–Kummer integral** for `0 < r` and
`∀ k : ℕ, z + k ≠ 0`. -/
theorem integral_charlierPoly_div_add_poissonMeasure_real {r : ℝ≥0} (hr : 0 < r) {z : ℝ}
    (hz : ∀ k : ℕ, z + k ≠ 0) (m : ℕ) :
    (∫ k : ℕ, (charlierPoly ℝ (r : ℝ) m).eval (k : ℝ) / (z + k) ∂poissonMeasure r) =
      (charlierPoly ℝ (r : ℝ) m).eval (-z) * (z⁻¹ * Real.kummerM 1 (z + 1) (-(r : ℝ))) +
        (charlierStarPoly ℝ (r : ℝ) m).eval (-z) := by
  rw [integral_poissonMeasure]
  refine (tsum_congr fun k ↦ ?_).trans
    (hasSum_charlierPoly_div_add_poisson_real (NNReal.coe_ne_zero.mpr hr.ne') hz m).tsum_eq
  simp only [smul_eq_mul]; ring

end StieltjesKummer

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Concrete degree-`1` and degree-`2` second-kind Charlier and Casorati witness over `ℚ` at
`a = 1`: `C_1^*(X; 1) = -1`, `C_2^*(X; 1) = X - 2` has exact degree `1`, and
`C_1(X; 1) C_2^*(X; 1) - C_2(X; 1) C_1^*(X; 1) = -1`. -/
theorem charlierStarPoly_witness_one_two :
    charlierStarPoly ℚ 1 1 = -1 ∧ charlierStarPoly ℚ 1 2 = X - C 2 ∧
      (charlierStarPoly ℚ 1 2).degree = 1 ∧
      charlierPoly ℚ 1 1 * charlierStarPoly ℚ 1 2 -
        charlierPoly ℚ 1 2 * charlierStarPoly ℚ 1 1 = -1 := by
  have h1 : charlierStarPoly ℚ 1 1 = -1 := by rw [charlierStarPoly_one]; simp
  have h2 : charlierStarPoly ℚ 1 2 = X - C 2 := by rw [charlierStarPoly_two]; norm_num
  have hdeg : (charlierStarPoly ℚ 1 2).degree = 1 := by rw [h2]; exact degree_X_sub_C 2
  have hcas : charlierPoly ℚ 1 1 * charlierStarPoly ℚ 1 2 -
      charlierPoly ℚ 1 2 * charlierStarPoly ℚ 1 1 = -1 := by
    rw [charlierPoly_mul_charlierStarPoly_succ_sub ℚ (a := (1 : ℚ)) one_ne_zero 1]; norm_num
  exact ⟨h1, h2, hdeg, hcas⟩

/-- Concrete Poisson orthogonality witness at `r = 1`: `C_1(·; 1)` and `C_2(·; 1)` are orthogonal
in `L²(poissonMeasure 1)` while `‖C_2(·; 1)‖² = 2`. -/
theorem integral_charlierPoly_mul_poissonMeasure_witness :
    (∫ k : ℕ, (charlierPoly ℝ 1 1).eval (k : ℝ) * (charlierPoly ℝ 1 2).eval (k : ℝ)
        ∂poissonMeasure 1) = 0 ∧
      (∫ k : ℕ, (charlierPoly ℝ 1 2).eval (k : ℝ) * (charlierPoly ℝ 1 2).eval (k : ℝ)
        ∂poissonMeasure 1) = 2 := by
  have h12 := integral_charlierPoly_mul_poissonMeasure (r := 1) one_pos 1 2
  have h22 := integral_charlierPoly_mul_poissonMeasure (r := 1) one_pos 2 2
  norm_num at h12 h22; exact ⟨h12, h22⟩

/-- Sharpness of `0 < r` in `integral_charlierPoly_mul_poissonMeasure`: at `r = 0`,
`poissonMeasure 0 = Measure.dirac 0` assigns non-orthogonal inner product `1 ≠ 0` to `C_0` and
`C_1`. -/
theorem integral_charlierPoly_mul_poissonMeasure_zero_ne_zero :
    (∫ k : ℕ, (charlierPoly ℝ (0 : ℝ) 0).eval (k : ℝ) * (charlierPoly ℝ (0 : ℝ) 1).eval (k : ℝ)
        ∂poissonMeasure 0) = 1 := by
  rw [TauCeti.Probability.poissonMeasure_zero, integral_dirac, Nat.cast_zero,
    eval_zero_charlierPoly, eval_zero_charlierPoly, mul_one]

/-- Concrete Stieltjes–Kummer evaluation at `r = 1, z = 1`: `Real.kummerM 1 2 (-1) = 1 - exp (-1)`,
the `m = 0` Poisson Stieltjes integral equals `1 - exp (-1)`, and the `m = 1` integral equals
`1 - 2 * exp (-1)`. -/
theorem kummerM_one_two_neg_one_and_stieltjes_witness :
    Real.kummerM 1 2 (-1) = 1 - Real.exp (-1) ∧
      (∫ k : ℕ, (charlierPoly ℝ 1 0).eval (k : ℝ) / (1 + (k : ℝ)) ∂poissonMeasure 1) =
        1 - Real.exp (-1) ∧
      (∫ k : ℕ, (charlierPoly ℝ 1 1).eval (k : ℝ) / (1 + (k : ℝ)) ∂poissonMeasure 1) =
        1 - 2 * Real.exp (-1) := by
  have hz : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  have hexp1 : HasSum (fun n : ℕ ↦ (1 : ℝ) ^ n / (n ! : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have hshift : HasSum (fun k : ℕ ↦ (1 : ℝ) ^ (k + 1) / (((k + 1) ! : ℝ))) (Real.exp 1 - 1) := by
    simpa using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) ^ n / (n ! : ℝ)) 1).mpr hexp1
  have hdirect :
      HasSum (fun k : ℕ ↦ ((1 : ℝ) + k)⁻¹ * ((1 : ℝ) ^ k / (k ! : ℝ) * Real.exp (-1)))
        (1 - Real.exp (-1)) := by
    have hlim : (Real.exp 1 - 1) * Real.exp (-1) = 1 - Real.exp (-1) := by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← hlim]; refine (hshift.mul_right (Real.exp (-1))).congr_fun fun k ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_pow, one_pow,
      add_comm (k : ℝ) 1]
    field_simp [show (k ! : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr k.factorial_ne_zero, hz k]
  have hkM : Real.kummerM 1 2 (-1) = 1 - Real.exp (-1) := by
    have hu := (hasSum_inv_add_poisson_kummerM_real 1 hz).unique hdirect; norm_num at hu; exact hu
  have hm0 : (∫ k : ℕ, (charlierPoly ℝ 1 0).eval (k : ℝ) / (1 + (k : ℝ)) ∂poissonMeasure 1) =
      1 - Real.exp (-1) := by
    have h0 := integral_charlierPoly_div_add_poissonMeasure_real (r := 1) one_pos hz 0
    simp only [NNReal.coe_one] at h0
    rw [h0, show (1 : ℝ) + 1 = 2 by norm_num, hkM, charlierPoly_zero, charlierStarPoly_zero,
      eval_one, eval_zero]; ring
  have hm1 : (∫ k : ℕ, (charlierPoly ℝ 1 1).eval (k : ℝ) / (1 + (k : ℝ)) ∂poissonMeasure 1) =
      1 - 2 * Real.exp (-1) := by
    have h1 := integral_charlierPoly_div_add_poissonMeasure_real (r := 1) one_pos hz 1
    simp only [NNReal.coe_one] at h1
    rw [h1, show (1 : ℝ) + 1 = 2 by norm_num, hkM, charlierPoly_one, charlierStarPoly_one]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_neg, eval_X]; ring
  exact ⟨hkM, hm0, hm1⟩

/-- Sharpness of `∀ k : ℕ, z + k ≠ 0` in `integral_charlierPoly_div_add_poissonMeasure_real`:
at the pole `z = 0` (`k = 0`), the totalized `m = 0` Poisson integral at `r = 1` is strictly
positive whereas the right-hand formula `(0⁻¹ * Real.kummerM 1 1 (-1)) + 0` collapses to `0`. -/
theorem integral_inv_add_poissonMeasure_zero_pole_ne :
    (∫ k : ℕ, (charlierPoly ℝ 1 0).eval (k : ℝ) / ((0 : ℝ) + k) ∂poissonMeasure 1) ≠
      (charlierPoly ℝ 1 0).eval (-(0 : ℝ)) *
        ((0 : ℝ)⁻¹ * Real.kummerM 1 ((0 : ℝ) + 1) (-1)) +
        (charlierStarPoly ℝ 1 0).eval (-(0 : ℝ)) := by
  have hrhs : (charlierPoly ℝ 1 0).eval (-(0 : ℝ)) *
      ((0 : ℝ)⁻¹ * Real.kummerM 1 ((0 : ℝ) + 1) (-1)) +
      (charlierStarPoly ℝ 1 0).eval (-(0 : ℝ)) = 0 := by simp
  rw [hrhs]
  have hsum := hasSum_integral_poissonMeasure
    (integrable_charlierPoly_div_add_poissonMeasure_real 1 0 0)
  have hnn : ∀ n : ℕ, 0 ≤ (Real.exp (-(1 : ℝ)) * (1 : ℝ) ^ n / (n ! : ℝ)) •
      ((charlierPoly ℝ 1 0).eval (n : ℝ) / ((0 : ℝ) + n)) := fun n ↦ by
    rw [charlierPoly_zero, eval_one, smul_eq_mul]; positivity
  have hpos1 : 0 < (Real.exp (-(1 : ℝ)) * (1 : ℝ) ^ 1 / (1 ! : ℝ)) •
      ((charlierPoly ℝ 1 0).eval ((1 : ℕ) : ℝ) / ((0 : ℝ) + (1 : ℕ))) := by
    rw [charlierPoly_zero, eval_one, smul_eq_mul]; positivity
  exact (hpos1.trans_le (le_hasSum hsum 1 fun k _ ↦ hnn k)).ne'

end Polynomial

end
