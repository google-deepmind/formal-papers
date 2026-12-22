module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Nat.Pairing
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generating Functions and Antidiagonal Binet Identity for Chebyshev Polynomials

Univariate and bivariate ordinary generating functions for Chebyshev polynomials of the first kind
`Polynomial.Chebyshev.T` inside their disk of convergence, together with an algebraic Binet-type
antidiagonal summation identity over arbitrary commutative rings.

## Main declarations

* `Polynomial.Chebyshev.norm_eval_T_complex_le` — modulus bound for `T_n(α)` in terms of the
  characteristic roots `α ± i √(1 - α^2)`.
* `Polynomial.Chebyshev.hasSum_T_complex_mul_pow` & `Polynomial.Chebyshev.tsum_T_complex_mul_pow`
  — univariate ordinary generating function `∑' n, T_n(α) w^n = (1 - α w) / (w^2 - 2 α w + 1)`.
* `Polynomial.Chebyshev.hasSum_T_complex_mul_T_complex_mul_pow` &
  `Polynomial.Chebyshev.tsum_T_complex_mul_T_complex_mul_pow` — bivariate product generating
  function `∑' (n, p), T_n(α) T_p(β) w^(n + p)`.
* `Polynomial.Chebyshev.sum_antidiagonal_T_mul_T` — algebraic Binet identity for antidiagonal
  sums `∑_{n + p = r} T_n(α) T_p(β)` over any commutative ring.

## References

* Robert Reynolds, Allan Stauffer, *A Double Chebyshev Series: Derivation And Evaluation*,
  arXiv:2210.15485 (2022) (source licensed under CC BY 4.0).
-/

noncomputable section

open Complex Finset
open scoped Topology BigOperators

namespace Polynomial.Chebyshev

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, ← Complex.cpow_add _ _ hz]
    norm_num

private lemma two_root_setup (α : ℂ) :
    let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
    let u₁ : ℂ := α + Complex.I * sa
    let u₂ : ℂ := α - Complex.I * sa
    u₁ + u₂ = 2 * α ∧ u₁ * u₂ = 1 := by
  intro sa u₁ u₂
  have hsa2 : sa ^ 2 = 1 - α ^ 2 := cpow_half_sq (1 - α ^ 2)
  refine ⟨by dsimp [u₁, u₂]; ring, ?_⟩
  calc
    u₁ * u₂ = α ^ 2 - Complex.I ^ 2 * sa ^ 2 := by dsimp [u₁, u₂]; ring
    _ = 1 := by rw [Complex.I_sq, hsa2]; ring

public section

/-- Modulus bound on complex Chebyshev polynomials of the first kind in terms of the two roots
`α ± i (1 - α^2)^(1/2)` of `u^2 - 2 α u + 1 = 0`. -/
theorem norm_eval_T_complex_le (α : ℂ) (n : ℕ) :
    ‖(T ℂ n).eval α‖ ≤
      (‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ ^ n +
        ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ ^ n) / 2 := by
  obtain ⟨hsum_u, hu12⟩ := two_root_setup α
  set u₁ : ℂ := α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  set u₂ : ℂ := α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  have hbin := two_mul_eval_T_of_mul_eq_one hsum_u hu12 n
  have hnorm : 2 * ‖(T ℂ n).eval α‖ ≤ ‖u₁‖ ^ n + ‖u₂‖ ^ n := by
    calc
      2 * ‖(T ℂ n).eval α‖
          = ‖(2 : ℂ) * (T ℂ n).eval α‖ := by simp
      _ = ‖u₁ ^ n + u₂ ^ n‖ := by rw [hbin]
      _ ≤ ‖u₁ ^ n‖ + ‖u₂ ^ n‖ := norm_add_le _ _
      _ = ‖u₁‖ ^ n + ‖u₂‖ ^ n := by simp [norm_pow]
  linarith

/-- Univariate ordinary generating function for complex Chebyshev polynomials of the first kind:
`∑_{n=0}^∞ T_n(α) w^n = (1 - α w) / (w^2 - 2 α w + 1)` inside the joint convergence disk
of the reciprocal roots `α ± i (1 - α^2)^(1/2)`. -/
theorem hasSum_T_complex_mul_pow {α w : ℂ}
    (h₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (h₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    HasSum (fun n : ℕ ↦ (T ℂ n).eval α * w ^ n)
      ((1 - α * w) / (w ^ 2 - 2 * α * w + 1)) := by
  obtain ⟨hsum_u, hu12⟩ := two_root_setup α
  set u₁ : ℂ := α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  set u₂ : ℂ := α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  have hterm :
      (fun n : ℕ ↦ (T ℂ n).eval α * w ^ n) =
        fun n : ℕ ↦ ((u₁ * w) ^ n + (u₂ * w) ^ n) * (2 : ℂ)⁻¹ := by
    ext n
    have hbin := two_mul_eval_T_of_mul_eq_one hsum_u hu12 n
    calc
      (T ℂ n).eval α * w ^ n
          = (2 * (T ℂ n).eval α) * w ^ n * (2 : ℂ)⁻¹ := by ring
      _ = (u₁ ^ n + u₂ ^ n) * w ^ n * (2 : ℂ)⁻¹ := by rw [hbin]
      _ = ((u₁ * w) ^ n + (u₂ * w) ^ n) * (2 : ℂ)⁻¹ := by rw [mul_pow, mul_pow]; ring
  rw [hterm]
  have hcomb := ((hasSum_geometric_of_norm_lt_one h₁).add
    (hasSum_geometric_of_norm_lt_one h₂)).mul_right (2 : ℂ)⁻¹
  have hne1 : 1 - u₁ * w ≠ 0 := fun h0 ↦ by
    have heq : u₁ * w = 1 := by linear_combination -h0
    rw [heq, norm_one] at h₁
    exact lt_irrefl 1 h₁
  have hne2 : 1 - u₂ * w ≠ 0 := fun h0 ↦ by
    have heq : u₂ * w = 1 := by linear_combination -h0
    rw [heq, norm_one] at h₂
    exact lt_irrefl 1 h₂
  have hquad : (1 - u₁ * w) * (1 - u₂ * w) = w ^ 2 - 2 * α * w + 1 := by
    calc
      (1 - u₁ * w) * (1 - u₂ * w) = 1 - (u₁ + u₂) * w + (u₁ * u₂) * w ^ 2 := by ring
      _ = w ^ 2 - 2 * α * w + 1 := by rw [hsum_u, hu12]; ring
  have hnum : (1 - u₂ * w) + (1 - u₁ * w) = 2 * (1 - α * w) := by
    calc
      (1 - u₂ * w) + (1 - u₁ * w) = 2 - (u₁ + u₂) * w := by ring
      _ = 2 * (1 - α * w) := by rw [hsum_u]; ring
  have hquad_ne : w ^ 2 - 2 * α * w + 1 ≠ 0 := by
    rw [← hquad]
    exact mul_ne_zero hne1 hne2
  have halg :
      ((1 - u₁ * w)⁻¹ + (1 - u₂ * w)⁻¹) * (2 : ℂ)⁻¹ =
        (1 - α * w) / (w ^ 2 - 2 * α * w + 1) := by
    rw [eq_div_iff hquad_ne]
    calc
      (((1 - u₁ * w)⁻¹ + (1 - u₂ * w)⁻¹) * (2 : ℂ)⁻¹) * (w ^ 2 - 2 * α * w + 1)
          = ((1 - u₁ * w)⁻¹ * ((1 - u₁ * w) * (1 - u₂ * w)) +
              ((1 - u₁ * w) * (1 - u₂ * w)) * (1 - u₂ * w)⁻¹) * (2 : ℂ)⁻¹ := by
            rw [← hquad]; ring
      _ = ((1 - u₂ * w) + (1 - u₁ * w)) * (2 : ℂ)⁻¹ := by
            rw [inv_mul_cancel_left₀ hne1, mul_inv_cancel_right₀ hne2]
      _ = 1 - α * w := by rw [hnum]; ring
  rwa [halg] at hcomb

/-- `tsum` form of `Polynomial.Chebyshev.hasSum_T_complex_mul_pow`. -/
theorem tsum_T_complex_mul_pow {α w : ℂ}
    (h₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (h₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    (∑' n : ℕ, (T ℂ n).eval α * w ^ n) =
      (1 - α * w) / (w ^ 2 - 2 * α * w + 1) :=
  (hasSum_T_complex_mul_pow h₁ h₂).tsum_eq

private lemma summable_norm_T_complex_mul_pow {α w : ℂ}
    (h₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (h₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    Summable fun n : ℕ ↦ ‖(T ℂ n).eval α * w ^ n‖ := by
  set u₁ : ℂ := α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  set u₂ : ℂ := α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  have hs1 : Summable fun n : ℕ ↦ ‖u₁ * w‖ ^ n :=
    (hasSum_geometric_of_norm_lt_one (by simpa [norm_norm] using h₁)).summable
  have hs2 : Summable fun n : ℕ ↦ ‖u₂ * w‖ ^ n :=
    (hasSum_geometric_of_norm_lt_one (by simpa [norm_norm] using h₂)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ((hs1.add hs2).div_const 2)
  rw [norm_mul, norm_pow]
  calc
    ‖(T ℂ n).eval α‖ * ‖w‖ ^ n
        ≤ ((‖u₁‖ ^ n + ‖u₂‖ ^ n) / 2) * ‖w‖ ^ n := by gcongr; exact norm_eval_T_complex_le α n
    _ = (‖u₁ * w‖ ^ n + ‖u₂ * w‖ ^ n) / 2 := by simp only [norm_mul, mul_pow]; ring

/-- Bivariate product ordinary generating function for complex Chebyshev polynomials of the
first kind over `ℕ × ℕ`:
`∑_{(n,p)} T_n(α) T_p(β) w^{n+p} = ((1 - α w)(1 - β w)) / ((w^2 - 2 α w + 1)(w^2 - 2 β w + 1))`. -/
theorem hasSum_T_complex_mul_T_complex_mul_pow {α β w : ℂ}
    (hα₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hα₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hβ₁ : ‖(β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hβ₂ : ‖(β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ (T ℂ p.1).eval α * (T ℂ p.2).eval β * w ^ (p.1 + p.2))
      (((1 - α * w) * (1 - β * w)) /
        ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1))) := by
  have hsα := hasSum_T_complex_mul_pow hα₁ hα₂
  have hsβ := hasSum_T_complex_mul_pow hβ₁ hβ₂
  have hprod := hsα.mul hsβ (summable_mul_of_summable_norm'
    (summable_norm_T_complex_mul_pow hα₁ hα₂) hsα.summable
    (summable_norm_T_complex_mul_pow hβ₁ hβ₂) hsβ.summable)
  have hfun :
      (fun p : ℕ × ℕ ↦
        ((T ℂ p.1).eval α * w ^ p.1) * ((T ℂ p.2).eval β * w ^ p.2)) =
      (fun p : ℕ × ℕ ↦ (T ℂ p.1).eval α * (T ℂ p.2).eval β * w ^ (p.1 + p.2)) := by
    ext p
    rw [pow_add]
    ring
  rwa [hfun, div_mul_div_comm] at hprod

/-- `tsum` form of `Polynomial.Chebyshev.hasSum_T_complex_mul_T_complex_mul_pow`. -/
theorem tsum_T_complex_mul_T_complex_mul_pow {α β w : ℂ}
    (hα₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hα₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hβ₁ : ‖(β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hβ₂ : ‖(β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    (∑' p : ℕ × ℕ, (T ℂ p.1).eval α * (T ℂ p.2).eval β * w ^ (p.1 + p.2)) =
      ((1 - α * w) * (1 - β * w)) /
        ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1)) :=
  (hasSum_T_complex_mul_T_complex_mul_pow hα₁ hα₂ hβ₁ hβ₂).tsum_eq

private lemma eval_T_nat_add_two {R : Type*} [CommRing R] (α : R) (n : ℕ) :
    (T R (n + 2)).eval α = 2 * α * (T R (n + 1)).eval α - (T R n).eval α := by
  have hev := congrArg (Polynomial.eval α) (T_add_two R (n : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at hev
  exact hev

/-- Algebraic Binet-type antidiagonal sum identity for products of Chebyshev polynomials of the
first kind over an arbitrary commutative ring `R`:
`(T_{r+1}(α) - β T_r(α)) - (T_{r+1}(β) - α T_r(β)) = 2 (α - β) ∑_{n+p=r} T_n(α) T_p(β)`. -/
theorem sum_antidiagonal_T_mul_T {R : Type*} [CommRing R] (α β : R) (r : ℕ) :
    ((T R (r + 1)).eval α - β * (T R r).eval α) -
      ((T R (r + 1)).eval β - α * (T R r).eval β) =
      2 * (α - β) * ∑ p ∈ Finset.antidiagonal r, (T R p.1).eval α * (T R p.2).eval β := by
  let S : ℕ → R := fun m ↦ ∑ p ∈ Finset.antidiagonal m, (T R p.1).eval α * (T R p.2).eval β
  have hS_rec : ∀ m : ℕ,
      S (m + 2) =
        2 * α * S (m + 1) - S m + ((T R (m + 2)).eval β - α * (T R (m + 1)).eval β) := by
    intro m
    have hsum : ∀ n : ℕ, S n =
        ∑ j ∈ Finset.range (n + 1),
          (T R (j : ℤ)).eval α * (T R ((n - j : ℕ) : ℤ)).eval β := by
      intro n
      dsimp only [S]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (T R i).eval α * (T R j).eval β)]
    rw [hsum (m + 2), hsum (m + 1), hsum m]
    have hsplit_m2 :
        ∑ j ∈ Finset.range (m + 3),
          (T R (j : ℤ)).eval α * (T R ((m + 2 - j : ℕ) : ℤ)).eval β =
        (T R ((m + 2 : ℕ) : ℤ)).eval β +
          ∑ j ∈ Finset.range (m + 2),
            (T R ((j + 1 : ℕ) : ℤ)).eval α * (T R ((m + 1 - j : ℕ) : ℤ)).eval β := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.cast_zero, T_zero, Polynomial.eval_one,
        one_mul, Nat.succ_sub_succ_eq_sub]
      rw [add_comm]
    have hsplit_m1 :
        2 * α * ∑ j ∈ Finset.range (m + 2),
          (T R (j : ℤ)).eval α * (T R ((m + 1 - j : ℕ) : ℤ)).eval β =
        2 * α * (T R ((m + 1 : ℕ) : ℤ)).eval β +
          ∑ j ∈ Finset.range (m + 1),
            (2 * α * (T R ((j + 1 : ℕ) : ℤ)).eval α) * (T R ((m - j : ℕ) : ℤ)).eval β := by
      rw [Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.cast_zero, T_zero, Polynomial.eval_one,
        one_mul, Nat.succ_sub_succ_eq_sub]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_step :
        ∑ j ∈ Finset.range (m + 1),
          (2 * α * (T R ((j + 1 : ℕ) : ℤ)).eval α) * (T R ((m - j : ℕ) : ℤ)).eval β =
        (∑ j ∈ Finset.range (m + 1),
          (T R ((j + 2 : ℕ) : ℤ)).eval α * (T R ((m - j : ℕ) : ℤ)).eval β) +
        (∑ j ∈ Finset.range (m + 1),
          (T R (j : ℤ)).eval α * (T R ((m - j : ℕ) : ℤ)).eval β) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hT := eval_T_nat_add_two α j
      have hT' :
          (2 * α * (T R ((j + 1 : ℕ) : ℤ)).eval α) =
            (T R ((j + 2 : ℕ) : ℤ)).eval α + (T R (j : ℤ)).eval α := by
        push_cast at hT ⊢
        linear_combination -hT
      rw [hT']
      ring
    have hshift :
        ∑ j ∈ Finset.range (m + 2),
          (T R ((j + 1 : ℕ) : ℤ)).eval α * (T R ((m + 1 - j : ℕ) : ℤ)).eval β =
        α * (T R ((m + 1 : ℕ) : ℤ)).eval β +
          ∑ j ∈ Finset.range (m + 1),
            (T R ((j + 2 : ℕ) : ℤ)).eval α * (T R ((m - j : ℕ) : ℤ)).eval β := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, zero_add, Nat.cast_one, T_one,
        Polynomial.eval_X, Nat.succ_sub_succ_eq_sub]
      rw [add_comm]
    rw [show m + 2 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega,
      hsplit_m2, hshift, hsplit_m1, hsum_step]
    push_cast
    ring
  change _ = 2 * (α - β) * S r
  induction r using Nat.twoStepInduction with
  | zero =>
    have hS0 : S 0 = 1 := by simp [S]
    rw [hS0]
    simp only [Nat.cast_zero, zero_add, T_one, T_zero, Polynomial.eval_X, Polynomial.eval_one]
    ring
  | one =>
    have hS1 : S 1 = α + β := by
      dsimp only [S]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (T R i).eval α * (T R j).eval β), Finset.sum_range_succ,
        Finset.sum_range_one]
      simp
      ring
    have hT2 : ∀ x : R, (T R 2).eval x = 2 * x ^ 2 - 1 := fun x ↦ by
      have hev := congrArg (Polynomial.eval x) (T_two R)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev
      exact hev
    rw [hS1]
    simp only [Nat.cast_one, T_one, Polynomial.eval_X]
    rw [show (1 : ℤ) + 1 = 2 by norm_num, hT2 α, hT2 β]
    ring
  | more m ih0 ih1 =>
    have hstep :
        2 * (α - β) * (2 * α * S (m + 1) - S m) =
          2 * α * (2 * (α - β) * S (m + 1)) - 2 * (α - β) * S m := by ring
    have hm21 : ((m + 2 : ℕ) : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
    rw [hS_rec m, mul_add, hstep, ← ih1, ← ih0, hm21,
      eval_T_nat_add_two α (m + 1), eval_T_nat_add_two β (m + 1)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] at *
    rw [eval_T_nat_add_two α m, eval_T_nat_add_two β m]
    ring

end

end Polynomial.Chebyshev

end
