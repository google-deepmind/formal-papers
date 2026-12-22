module

public import PaperLib.Probability.GaussianConvolution.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Rosenbloom–Widder Heat Polynomials

This module develops the Rosenbloom–Widder heat polynomials
$$h_n(m, P) = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (2k - 1)!!\, m^{n - 2k} P^k$$
on $\mathbb{R} \times \mathbb{R}$, together with their probabilistic representation as Gaussian
convolutions of monomials on $\mathbb{R} \times [0, \infty)$ and their analytic and algebraic
properties.

## Main declarations

- `ProbabilityTheory.heatPoly`, `heatPoly_def`: direct polynomial definition on `ℝ × ℝ` in odd
  double factorials.
- `heatPoly_eq_gaussianConv`, `heatPoly_eq_integral`, `heatPoly_zero_var`: probabilistic
  representation `h_n(m, P) = G(y ↦ y^n)(m, P) = E[(m + √P Z)^n]` for `P ≥ 0` and boundary value
  `h_n(m, 0) = m ^ n`.
- `heatPoly_zero`, `heatPoly_one`, `heatPoly_two`, `heatPoly_three`, `heatPoly_four`:
  closed-form low-degree heat polynomials for `n = 0, 1, 2, 3, 4` on all of `ℝ × ℝ`.
- `hasDerivAt_heatPoly_mean`, `deriv_heatPoly_mean`, `iteratedDeriv_two_heatPoly_mean`:
  spatial differentiation ladder `∂_m h_{n+1} = (n + 1) h_n` and
  `∂_{mm} h_{n+2} = (n + 2)(n + 1) h_n` on all of `ℝ × ℝ`.
- `hasDerivAt_heatPoly_var`, `deriv_heatPoly_var`, `heatPoly_semigroup`,
  `tendstoUniformlyOn_heatPoly`: global probabilists' heat equation on `ℝ × ℝ`, semigroup law on
  `0 ≤ η ≤ P`, and locally uniform boundary trace as `P ↓ 0`.
- `gaussianConv_polynomial_eval`, `gaussianConv_sum_monomial`: linearity of `gaussianConv` on
  univariate polynomials and finite monomial combinations for `P ≥ 0`.
- `linearIndependent_heatPoly_on_upperHalfPlane`, `linearIndependent_heatPoly`,
  `heatPoly_not_mem_span_lt`, `cos_gaussianConv_not_mem_span_heatPoly`,
  `hasDerivAt_exp_cos_heat_var`, `deriv_exp_cos_heat_var`, `exp_cos_not_mem_span_heatPoly`:
  linear independence over `ℝ` on `ℝ × (0, ∞)` and `ℝ × ℝ`, strict degree hierarchy, global
  probabilists' heat equation for the damped cosine mode `exp (-(a ^ 2 * P / 2)) * cos (a * m)`,
  and non-polynomial witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Nat Topology

namespace ProbabilityTheory

/-! ### Private Gaussian moment, combinatorial, and finite-sum helpers -/

private lemma integral_pow_two_mul_gaussianReal_std (k : ℕ) :
    ∫ z : ℝ, z ^ (2 * k) ∂gaussianReal 0 1 = ((2 * k - 1 : ℕ)‼ : ℝ) := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k

private lemma integral_pow_two_mul_add_one_gaussianReal_std (k : ℕ) :
    ∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1 = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 k
  simpa [centralMoment, integral_id_gaussianReal] using h

private lemma sum_range_eq_sum_even {f : ℕ → ℝ} (hodd : ∀ k, f (2 * k + 1) = 0) :
    ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), f j = ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k)
  | 0 => by simp
  | 1 => by simp [Finset.sum_range_succ, hodd 0]
  | n + 2 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_range_eq_sum_even hodd n]
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ]
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : (r + r) / 2 = r := by omega
      rw [h1, show r + r + 1 = 2 * r + 1 by omega, hodd r, add_zero,
        show r + r + 2 = 2 * (r + 1) by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    · have h1 : (2 * r + 1) / 2 = r := by omega
      rw [h1, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
        show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega, hodd (r + 1), add_zero,
        Finset.sum_range_succ, Finset.sum_range_succ]

private lemma choose_succ_mul_sub (n j : ℕ) (hj : j ≤ n) :
    Nat.choose (n + 1) j * (n + 1 - j) = (n + 1) * Nat.choose n j := by
  have h2 := Nat.add_one_mul_choose_eq n (n - j)
  have h3 : n - j + 1 = n + 1 - j := by omega
  rw [← Nat.choose_symm (by omega : j ≤ n + 1), ← Nat.choose_symm hj, ← h3]
  linarith

private lemma doubleFactorial_two_mul_add_one (k : ℕ) :
    (2 * k + 1)‼ = (2 * k + 1) * (2 * k - 1 : ℕ)‼ := by
  cases k with
  | zero => simp [Nat.doubleFactorial]
  | succ j =>
    have h1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    have h2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]

private lemma two_mul_heatPoly_var_coeff (d k : ℕ) :
    2 * ((k + 1) * Nat.choose (d + 2) (2 * k + 2) * (2 * k + 1)‼) =
      (d + 2) * (d + 1) * Nat.choose d (2 * k) * (2 * k - 1 : ℕ)‼ := by
  have h1 := Nat.add_one_mul_choose_eq (d + 1) (2 * k + 1)
  have h2 := Nat.add_one_mul_choose_eq d (2 * k)
  rw [doubleFactorial_two_mul_add_one k]
  calc
    2 * ((k + 1) * Nat.choose (d + 2) (2 * k + 2) * ((2 * k + 1) * (2 * k - 1 : ℕ)‼))
      = (Nat.choose (d + 2) (2 * k + 2) * (2 * k + 2)) * (2 * k + 1) * (2 * k - 1 : ℕ)‼ := by
          ring
    _ = ((d + 2) * Nat.choose (d + 1) (2 * k + 1)) * (2 * k + 1) * (2 * k - 1 : ℕ)‼ := by
          rw [← h1]
    _ = (d + 2) * (Nat.choose (d + 1) (2 * k + 1) * (2 * k + 1)) * (2 * k - 1 : ℕ)‼ := by
          ring
    _ = (d + 2) * ((d + 1) * Nat.choose d (2 * k)) * (2 * k - 1 : ℕ)‼ := by
          rw [← h2]
    _ = (d + 2) * (d + 1) * Nat.choose d (2 * k) * (2 * k - 1 : ℕ)‼ := by
          ring

private lemma gaussianConv_pow_eq_sum_binomial (n : ℕ) (m P : ℝ) :
    gaussianConv (fun y ↦ y ^ n) m P =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * (√P) ^ j * (∫ z : ℝ, z ^ j ∂gaussianReal 0 1) * m ^ (n - j) := by
  rw [gaussianConv_def]
  have hpow : ∀ z : ℝ, (m + √P * z) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * (√P) ^ j * m ^ (n - j) * z ^ j := fun z ↦ by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  simp_rw [hpow]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    ring
  · intro j _
    exact ((hasPolyGrowth_pow j).const_mul
      ((Nat.choose n j : ℝ) * (√P) ^ j * m ^ (n - j))).integrable_comp_affine_gaussianReal
      (continuous_const.mul (continuous_pow j)) 0 1 |>.congr (ae_of_all _ fun z ↦ by simp)

/-! ### Definition and basic API -/

section Basic

/-- The `n`-th **Rosenbloom–Widder heat polynomial** `h_n(m, P)` on `ℝ × ℝ`, defined by
`h_n(m, P) = ∑_{k=0}^{⌊n/2⌋} C(n, 2k) * (2k - 1)‼ * m ^ (n - 2k) * P ^ k`. -/
def heatPoly (n : ℕ) (m P : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (Nat.choose n (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) * m ^ (n - 2 * k) * P ^ k

/-- Definitional unfolding of `heatPoly` as a finite sum in odd double factorials. -/
theorem heatPoly_def (n : ℕ) (m P : ℝ) :
    heatPoly n m P =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (Nat.choose n (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) * m ^ (n - 2 * k) * P ^ k :=
  rfl

end Basic

/-! ### Probabilistic representation and low-degree formulas -/

section Expansion

/-- Probabilistic representation of the `n`-th heat polynomial for `P ≥ 0`: `heatPoly n m P`
coincides with the Gaussian convolution of the monomial `y ↦ y ^ n`. -/
theorem heatPoly_eq_gaussianConv (n : ℕ) (m : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    heatPoly n m P = gaussianConv (fun y ↦ y ^ n) m P := by
  rw [gaussianConv_pow_eq_sum_binomial, sum_range_eq_sum_even]
  · rw [heatPoly_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_pow_two_mul_gaussianReal_std, pow_mul, Real.sq_sqrt hP]
    ring
  · intro k
    rw [integral_pow_two_mul_add_one_gaussianReal_std]
    ring

/-- Integral representation of the `n`-th heat polynomial for `P ≥ 0` against the standard Gaussian
law `gaussianReal 0 1`: `h_n(m, P) = ∫ z, (m + √P * z) ^ n ∂gaussianReal 0 1`. -/
theorem heatPoly_eq_integral (n : ℕ) (m : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    heatPoly n m P = ∫ z, (m + √P * z) ^ n ∂gaussianReal 0 1 := by
  rw [heatPoly_eq_gaussianConv n m hP, gaussianConv_def]

/-- Boundary value of `heatPoly` at zero variance: `h_n(m, 0) = m ^ n` for all `n, m`. -/
@[simp]
theorem heatPoly_zero_var (n : ℕ) (m : ℝ) :
    heatPoly n m 0 = m ^ n := by
  rw [heatPoly_eq_gaussianConv n m le_rfl, gaussianConv_zero_var]

/-- Explicit formula for the degree-`0` heat polynomial on `ℝ × ℝ`: `h_0(m, P) = 1`. -/
@[simp]
theorem heatPoly_zero (m P : ℝ) : heatPoly 0 m P = 1 := by
  rw [heatPoly_def]
  simp [Nat.doubleFactorial]

/-- Explicit formula for the degree-`1` heat polynomial on `ℝ × ℝ`: `h_1(m, P) = m`. -/
@[simp]
theorem heatPoly_one (m P : ℝ) : heatPoly 1 m P = m := by
  rw [heatPoly_def]
  simp [Nat.doubleFactorial]

/-- Explicit formula for the degree-`2` heat polynomial on `ℝ × ℝ`: `h_2(m, P) = m ^ 2 + P`. -/
theorem heatPoly_two (m P : ℝ) :
    heatPoly 2 m P = m ^ 2 + P := by
  rw [heatPoly_def]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  norm_num [Nat.doubleFactorial]

/-- Explicit formula for the degree-`3` heat polynomial on `ℝ × ℝ`:
`h_3(m, P) = m ^ 3 + 3 * m * P`. -/
theorem heatPoly_three (m P : ℝ) :
    heatPoly 3 m P = m ^ 3 + 3 * m * P := by
  rw [heatPoly_def]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  norm_num [Nat.doubleFactorial, Nat.choose]

/-- Explicit formula for the degree-`4` heat polynomial on `ℝ × ℝ`:
`h_4(m, P) = m ^ 4 + 6 * m ^ 2 * P + 3 * P ^ 2`. -/
theorem heatPoly_four (m P : ℝ) :
    heatPoly 4 m P = m ^ 4 + 6 * m ^ 2 * P + 3 * P ^ 2 := by
  rw [heatPoly_def]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  norm_num [Nat.doubleFactorial, Nat.choose]

end Expansion

/-! ### Derivatives, global heat equation, semigroup, and boundary trace -/

section Calculus

/-- Spatial differentiation ladder for heat polynomials on `ℝ × ℝ`:
`∂_m h_{n+1}(m, P) = (n + 1) * h_n(m, P)` for all `m, P ∈ ℝ`. -/
theorem hasDerivAt_heatPoly_mean (n : ℕ) (m P : ℝ) :
    HasDerivAt (fun u ↦ heatPoly (n + 1) u P) ((n + 1 : ℝ) * heatPoly n m P) m := by
  have heq : (fun u ↦ heatPoly (n + 1) u P) =
      fun u ↦ ∑ k ∈ Finset.range ((n + 1) / 2 + 1),
        (Nat.choose (n + 1) (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
          u ^ (n + 1 - 2 * k) * P ^ k := by
    ext u
    exact heatPoly_def (n + 1) u P
  rw [heq]
  have hterm : ∀ k ∈ Finset.range ((n + 1) / 2 + 1),
      HasDerivAt (fun u : ℝ ↦ (Nat.choose (n + 1) (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
          u ^ (n + 1 - 2 * k) * P ^ k)
        ((Nat.choose (n + 1) (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
          (((n + 1 - 2 * k : ℕ) : ℝ) * m ^ (n + 1 - 2 * k - 1)) * P ^ k) m := fun k _ ↦
    ((hasDerivAt_pow (n + 1 - 2 * k) m).const_mul _).mul_const (P ^ k)
  convert HasDerivAt.fun_sum hterm using 1
  have hterm_eq : ∀ k ∈ Finset.range (n / 2 + 1),
      ((n : ℝ) + 1) * ((Nat.choose n (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
          m ^ (n - 2 * k) * P ^ k) =
        (Nat.choose (n + 1) (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
          (((n + 1 - 2 * k : ℕ) : ℝ) * m ^ (n + 1 - 2 * k - 1)) * P ^ k := fun k hk ↦ by
    have hkle : 2 * k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hsub : n + 1 - 2 * k - 1 = n - 2 * k := by omega
    have hchoose : (Nat.choose (n + 1) (2 * k) : ℝ) * ((n + 1 - 2 * k : ℕ) : ℝ) =
        ((n : ℝ) + 1) * (Nat.choose n (2 * k) : ℝ) := by
      exact_mod_cast choose_succ_mul_sub n (2 * k) hkle
    rw [hsub]
    calc
      ((n : ℝ) + 1) * ((Nat.choose n (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
          m ^ (n - 2 * k) * P ^ k)
        = (((n : ℝ) + 1) * (Nat.choose n (2 * k) : ℝ)) *
            (((2 * k - 1 : ℕ)‼ : ℝ) * m ^ (n - 2 * k) * P ^ k) := by ring
      _ = ((Nat.choose (n + 1) (2 * k) : ℝ) * ((n + 1 - 2 * k : ℕ) : ℝ)) *
            (((2 * k - 1 : ℕ)‼ : ℝ) * m ^ (n - 2 * k) * P ^ k) := by rw [← hchoose]
      _ = (Nat.choose (n + 1) (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
            (((n + 1 - 2 * k : ℕ) : ℝ) * m ^ (n - 2 * k)) * P ^ k := by ring
  rw [heatPoly_def, Finset.mul_sum]
  by_cases hdiv : (n + 1) / 2 = n / 2
  · rw [hdiv]
    exact Finset.sum_congr rfl hterm_eq
  · have hdiv' : (n + 1) / 2 = n / 2 + 1 := by omega
    have htop : n + 1 - 2 * (n / 2 + 1) = 0 := by omega
    rw [hdiv', Finset.sum_range_succ (n := n / 2 + 1), htop, Nat.cast_zero, zero_mul, mul_zero,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl hterm_eq

/-- Explicit first spatial derivative of `heatPoly` on `ℝ × ℝ`:
`∂_m h_{n+1}(m, P) = (n + 1) * h_n(m, P)` for all `m, P ∈ ℝ`. -/
theorem deriv_heatPoly_mean (n : ℕ) (m P : ℝ) :
    deriv (fun u ↦ heatPoly (n + 1) u P) m = (n + 1 : ℝ) * heatPoly n m P :=
  (hasDerivAt_heatPoly_mean n m P).deriv

/-- Explicit second spatial derivative of `heatPoly` on `ℝ × ℝ`:
`∂_{mm} h_{n+2}(m, P) = (n + 2) * (n + 1) * h_n(m, P)` for all `m, P ∈ ℝ`. -/
theorem iteratedDeriv_two_heatPoly_mean (n : ℕ) (m P : ℝ) :
    iteratedDeriv 2 (fun u ↦ heatPoly (n + 2) u P) m =
      ((n + 2 : ℝ) * (n + 1 : ℝ)) * heatPoly n m P := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun u ↦ heatPoly (n + 2) u P) =
      fun u ↦ (n + 2 : ℝ) * heatPoly (n + 1) u P := by
    ext u
    have h := deriv_heatPoly_mean (n + 1) u P
    push_cast at h
    convert h using 2
    ring
  rw [heq, deriv_const_mul_field, deriv_heatPoly_mean]
  ring

/-- Global variance derivative and probabilists' heat equation for `heatPoly` on `ℝ × ℝ`:
`∂_P h_n(m, P) = (1 / 2) * ∂_{mm} h_n(m, P)` for all `m, P ∈ ℝ`. -/
theorem hasDerivAt_heatPoly_var : ∀ (n : ℕ) (m P : ℝ),
    HasDerivAt (fun P' ↦ heatPoly n m P')
      ((1 / 2) * iteratedDeriv 2 (fun u ↦ heatPoly n u P) m) P
  | 0, m, P => by
    have h2 : iteratedDeriv 2 (fun u ↦ heatPoly 0 u P) m = 0 := by
      simp [iteratedDeriv_succ]
    rw [h2, mul_zero]
    simpa only [heatPoly_zero] using hasDerivAt_const P (1 : ℝ)
  | 1, m, P => by
    have h2 : iteratedDeriv 2 (fun u ↦ heatPoly 1 u P) m = 0 := by
      simp [iteratedDeriv_succ]
    rw [h2, mul_zero]
    simpa only [heatPoly_one] using hasDerivAt_const P m
  | d + 2, m, P => by
    rw [iteratedDeriv_two_heatPoly_mean d m P]
    have heq : (fun P' ↦ heatPoly (d + 2) m P') =
        fun P' ↦ ∑ k ∈ Finset.range ((d + 2) / 2 + 1),
          (Nat.choose (d + 2) (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
            m ^ (d + 2 - 2 * k) * P' ^ k := by
      ext P'
      exact heatPoly_def (d + 2) m P'
    rw [heq]
    have hterm : ∀ k ∈ Finset.range ((d + 2) / 2 + 1),
        HasDerivAt (fun P' : ℝ ↦ (Nat.choose (d + 2) (2 * k) : ℝ) *
            ((2 * k - 1 : ℕ)‼ : ℝ) * m ^ (d + 2 - 2 * k) * P' ^ k)
          ((Nat.choose (d + 2) (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) *
            m ^ (d + 2 - 2 * k) * ((k : ℝ) * P ^ (k - 1))) P := fun k _ ↦
      (hasDerivAt_pow k P).const_mul _
    convert HasDerivAt.fun_sum hterm using 1
    have hdiv : (d + 2) / 2 + 1 = (d / 2 + 1) + 1 := by omega
    rw [heatPoly_def, ← mul_assoc, Finset.mul_sum, hdiv, Finset.sum_range_succ' (n := d / 2 + 1),
      Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hsub2 : d + 2 - 2 * (k + 1) = d - 2 * k := by omega
    have hcoeff : 2 * (((k : ℝ) + 1) * (Nat.choose (d + 2) (2 * k + 2) : ℝ) *
        ((2 * k + 1 : ℕ)‼ : ℝ)) =
        ((d : ℝ) + 2) * ((d : ℝ) + 1) * (Nat.choose d (2 * k) : ℝ) *
          ((2 * k - 1 : ℕ)‼ : ℝ) := by
      exact_mod_cast two_mul_heatPoly_var_coeff d k
    rw [hsub1, hsub2, show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    calc
      (1 / 2) * ((d + 2 : ℝ) * (d + 1 : ℝ)) *
          ((Nat.choose d (2 * k) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) * m ^ (d - 2 * k) * P ^ k)
        = (1 / 2) * (((d : ℝ) + 2) * ((d : ℝ) + 1) * (Nat.choose d (2 * k) : ℝ) *
            ((2 * k - 1 : ℕ)‼ : ℝ)) * (m ^ (d - 2 * k) * P ^ k) := by ring
      _ = (1 / 2) * (2 * (((k : ℝ) + 1) * (Nat.choose (d + 2) (2 * k + 2) : ℝ) *
            ((2 * k + 1 : ℕ)‼ : ℝ))) * (m ^ (d - 2 * k) * P ^ k) := by rw [← hcoeff]
      _ = (Nat.choose (d + 2) (2 * k + 2) : ℝ) * ((2 * k + 1 : ℕ)‼ : ℝ) *
            m ^ (d - 2 * k) * (((k : ℝ) + 1) * P ^ k) := by ring

/-- Explicit global variance derivative of `heatPoly` on `ℝ × ℝ`:
`∂_P h_n(m, P) = (1 / 2) * ∂_{mm} h_n(m, P)` for all `m, P ∈ ℝ`. -/
theorem deriv_heatPoly_var (n : ℕ) (m P : ℝ) :
    deriv (fun P' ↦ heatPoly n m P') P =
      (1 / 2) * iteratedDeriv 2 (fun u ↦ heatPoly n u P) m :=
  (hasDerivAt_heatPoly_var n m P).deriv

/-- Semigroup property for heat polynomials: for `0 ≤ η ≤ P`, convolving `y ↦ h_n(y, P - η)`
with variance `η` recovers `h_n(m, P)`. -/
theorem heatPoly_semigroup (n : ℕ) (m : ℝ) {η P : ℝ} (hη : 0 ≤ η) (hηP : η ≤ P) :
    gaussianConv (fun y ↦ heatPoly n y (P - η)) m η = heatPoly n m P := by
  have hsub : 0 ≤ P - η := sub_nonneg.mpr hηP
  have hP : 0 ≤ P := le_trans hη hηP
  rw [heatPoly_eq_gaussianConv n m hP]
  have hfun : (fun y ↦ heatPoly n y (P - η)) =
      fun y ↦ gaussianConv (fun x ↦ x ^ n) y (P - η) := by
    ext y
    exact heatPoly_eq_gaussianConv n y hsub
  rw [hfun]
  exact gaussianConv_semigroup (continuous_pow n) (hasPolyGrowth_pow n) m hη hηP

/-- Locally uniform boundary trace for heat polynomials: `h_n(·, P) → (·) ^ n` uniformly on every
compact `K ⊆ ℝ` as `P ↓ 0`. -/
theorem tendstoUniformlyOn_heatPoly (n : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun P m ↦ heatPoly n m P) (fun m ↦ m ^ n) (𝓝[>] 0) K := by
  refine (tendstoUniformlyOn_gaussianConv (continuous_pow n) (hasPolyGrowth_pow n) hK).congr ?_
  filter_upwards [self_mem_nhdsWithin] with P hP m _
  exact (heatPoly_eq_gaussianConv n m (le_of_lt hP)).symm

end Calculus

/-! ### Linearity with polynomial boundary data -/

section PolynomialLinearity

/-- Gaussian convolution of a univariate real polynomial (`P ≥ 0`) expands as the corresponding
linear combination of heat polynomials. -/
theorem gaussianConv_polynomial_eval (p : Polynomial ℝ) (m : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    gaussianConv (fun y ↦ p.eval y) m P =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * heatPoly i m P := by
  rw [gaussianConv_def]
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, heatPoly_eq_integral i m hP]
  · intro i _
    exact ((hasPolyGrowth_pow i).const_mul (p.coeff i)).integrable_comp_affine_gaussianReal
      (continuous_const.mul (continuous_pow i)) m (√P)

/-- Gaussian convolution of a finite linear combination of monomials (`P ≥ 0`) equals the same
linear combination of heat polynomials. -/
theorem gaussianConv_sum_monomial (n : ℕ) (c : Fin (n + 1) → ℝ) (m : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    gaussianConv (fun y ↦ ∑ i : Fin (n + 1), c i * y ^ (i : ℕ)) m P =
      ∑ i : Fin (n + 1), c i * heatPoly i m P := by
  rw [gaussianConv_def, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, heatPoly_eq_integral (i : ℕ) m hP]
  · intro i _
    exact ((hasPolyGrowth_pow (i : ℕ)).const_mul (c i)).integrable_comp_affine_gaussianReal
      (continuous_const.mul (continuous_pow (i : ℕ))) m (√P)

end PolynomialLinearity

/-! ### Linear independence, strict degree hierarchy, and non-polynomial heat solution -/

section Independence

private lemma tendsto_heatPoly_zero (n : ℕ) (m : ℝ) :
    Tendsto (fun P : ℝ ↦ heatPoly n m P) (𝓝[>] (0 : ℝ)) (𝓝 (m ^ n)) := by
  refine (tendsto_gaussianConv_zero (continuous_pow n) (hasPolyGrowth_pow n) m).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with P hP
  exact (heatPoly_eq_gaussianConv n m (le_of_lt hP)).symm

private lemma not_exists_polynomial_eval_eq_cos {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ p : Polynomial ℝ, ∀ m : ℝ, p.eval m = Real.cos (a * m) := by
  rintro ⟨p, hp_eval⟩
  have hp_ne : p ≠ 0 := by
    intro h0
    have h1 : p.eval 0 = 1 := by rw [hp_eval, mul_zero, Real.cos_zero]
    rw [h0, Polynomial.eval_zero] at h1
    norm_num at h1
  let r : ℕ → ℝ := fun k ↦ ((k : ℝ) * π + π / 2) / a
  have hr_inj : Function.Injective r := by
    intro k₁ k₂ hk
    have h1 : (k₁ : ℝ) * π + π / 2 = (k₂ : ℝ) * π + π / 2 := by
      have := congrArg (· * a) hk
      simpa only [r, div_mul_cancel₀ _ ha] using this
    have h2 : (k₁ : ℝ) = (k₂ : ℝ) := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    exact_mod_cast h2
  have hr_root : Set.range r ⊆ {m : ℝ | p.IsRoot m} := by
    rintro _ ⟨k, rfl⟩
    change p.eval (r k) = 0
    rw [hp_eval, show a * r k = (k : ℝ) * π + π / 2 by dsimp only [r]; field_simp [ha],
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  exact hp_ne (Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.infinite_range_of_injective hr_inj).mono hr_root))

/-- The heat polynomials `{h_n}_{n ∈ ℕ}` are linearly independent over `ℝ` as functions on the
open upper half-plane `ℝ × (0, ∞)`. -/
theorem linearIndependent_heatPoly_on_upperHalfPlane :
    LinearIndependent ℝ (fun n : ℕ ↦ fun x : ℝ × Set.Ioi (0 : ℝ) ↦ heatPoly n x.1 x.2.val) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hpoly_zero : ∀ m : ℝ, ∑ j ∈ s, g j * m ^ j = 0 := fun m ↦ by
    have hlim : Tendsto (fun P : ℝ ↦ ∑ j ∈ s, g j * heatPoly j m P)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ s, g j * m ^ j)) := by
      refine tendsto_finsetSum s fun j _ ↦ ?_
      exact (tendsto_heatPoly_zero j m).const_mul (g j)
    have hzero : Tendsto (fun P : ℝ ↦ ∑ j ∈ s, g j * heatPoly j m P)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with P hP
      have hpt := congr_fun hsum (m, ⟨P, hP⟩)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hpt.symm
    exact tendsto_nhds_unique hlim hzero
  let p : Polynomial ℝ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ j
  have hp_eval : ∀ m : ℝ, p.eval m = 0 := fun m ↦ by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact hpoly_zero m
  have hp0 : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot p
      (Set.infinite_univ.mono fun m _ ↦ hp_eval m)
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff i) hp0
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hi] using hcoeff

/-- The heat polynomials `{h_n}_{n ∈ ℕ}` are linearly independent over `ℝ` as functions on all of
`ℝ × ℝ`. -/
theorem linearIndependent_heatPoly :
    LinearIndependent ℝ (fun n : ℕ ↦ fun p : ℝ × ℝ ↦ heatPoly n p.1 p.2) := by
  let restrict : ((ℝ × ℝ) → ℝ) →ₗ[ℝ] ((ℝ × Set.Ioi (0 : ℝ)) → ℝ) :=
    { toFun := fun f x ↦ f (x.1, x.2.val)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact linearIndependent_heatPoly_on_upperHalfPlane.of_comp restrict

/-- Strict degree hierarchy: `h_{n+1}` does not lie in the linear span of `{h_0, ..., h_n}` on
the open upper half-plane `ℝ × (0, ∞)`. -/
theorem heatPoly_not_mem_span_lt (n : ℕ) :
    (fun x : ℝ × Set.Ioi (0 : ℝ) ↦ heatPoly (n + 1) x.1 x.2.val) ∉
      Submodule.span ℝ
        (Set.range (fun i : Fin (n +
          1) ↦ fun x : ℝ × Set.Ioi (0 : ℝ) ↦ heatPoly i x.1 x.2.val)) := by
  let v : ℕ → (ℝ × Set.Ioi (0 : ℝ) → ℝ) := fun k x ↦ heatPoly k x.1 x.2.val
  have hsub : Set.range (fun i : Fin (n + 1) ↦ v i) ⊆ v '' {k : ℕ | k < n + 1} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  intro hmem
  have hmem' : v (n + 1) ∈ Submodule.span ℝ (v '' {k : ℕ | k < n + 1}) :=
    Submodule.span_mono hsub hmem
  exact linearIndependent_heatPoly_on_upperHalfPlane.notMem_span_image (Nat.lt_irrefl (n + 1)) hmem'

/-- Non-polynomial Gaussian convolution witness: for any `a ≠ 0`, `G(y ↦ cos(a * y))` does not lie
in the linear span of all heat polynomials `{h_n}_{n ∈ ℕ}` on `ℝ × (0, ∞)`. -/
theorem cos_gaussianConv_not_mem_span_heatPoly {a : ℝ} (ha : a ≠ 0) :
    (fun x : ℝ × Set.Ioi (0 : ℝ) ↦ gaussianConv (fun y ↦ Real.cos (a * y)) x.1 x.2.val) ∉
      Submodule.span ℝ
        (Set.range (fun n : ℕ ↦ fun x : ℝ × Set.Ioi (0 : ℝ) ↦ heatPoly n x.1 x.2.val)) := by
  intro hmem
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  refine not_exists_polynomial_eval_eq_cos ha
    ⟨∑ n ∈ c.support, Polynomial.C (c n) * Polynomial.X ^ n, fun m ↦ ?_⟩
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hlim1 : Tendsto (fun P : ℝ ↦ ∑ n ∈ c.support, c n * heatPoly n m P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ n ∈ c.support, c n * m ^ n)) := by
    refine tendsto_finsetSum c.support fun n _ ↦ ?_
    exact (tendsto_heatPoly_zero n m).const_mul (c n)
  have hcos_cont : Continuous (fun y : ℝ ↦ Real.cos (a * y)) := by fun_prop
  have hcos_poly_growth : HasPolyGrowth (fun y : ℝ ↦ Real.cos (a * y)) :=
    hasPolyGrowth_of_bdd (M := 1) fun y ↦ Real.abs_cos_le_one (a * y)
  have hlim2 : Tendsto (fun P : ℝ ↦ gaussianConv (fun y ↦ Real.cos (a * y)) m P)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.cos (a * m))) :=
    tendsto_gaussianConv_zero hcos_cont hcos_poly_growth m
  have heq : (fun P : ℝ ↦ ∑ n ∈ c.support, c n * heatPoly n m P) =ᶠ[𝓝[>] (0 : ℝ)]
      fun P : ℝ ↦ gaussianConv (fun y ↦ Real.cos (a * y)) m P := by
    filter_upwards [self_mem_nhdsWithin] with P hP
    have hpt := congr_fun hc (m, ⟨P, hP⟩)
    simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpt
  exact tendsto_nhds_unique hlim1 (hlim2.congr' heq.symm)

/-- Global probabilists' heat equation on `ℝ²` for the damped cosine mode
`(m, P) ↦ exp (-(a ^ 2 * P / 2)) * cos (a * m)`:
`∂_P u(m, P) = (1 / 2) * ∂_{mm} u(m, P)` for all `a, m, P ∈ ℝ`. -/
theorem hasDerivAt_exp_cos_heat_var (a m P : ℝ) :
    HasDerivAt (fun P' ↦ Real.exp (-(a ^ 2 * P' / 2)) * Real.cos (a * m))
      ((1 / 2) * iteratedDeriv 2
        (fun u ↦ Real.exp (-(a ^ 2 * P / 2)) * Real.cos (a * u)) m) P := by
  have hd1 : deriv (fun u ↦ Real.exp (-(a ^ 2 * P / 2)) * Real.cos (a * u)) =
      fun u ↦ Real.exp (-(a ^ 2 * P / 2)) * (-Real.sin (a * u) * a) := by
    ext u
    have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul a
    exact (((Real.hasDerivAt_cos (a * u)).comp u hlin).const_mul _).deriv
  have hd2 : iteratedDeriv 2 (fun u ↦ Real.exp (-(a ^ 2 * P / 2)) * Real.cos (a * u)) m =
      -(a ^ 2) * Real.exp (-(a ^ 2 * P / 2)) * Real.cos (a * m) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a m := by
      simpa only [mul_one] using (hasDerivAt_id' m).const_mul a
    have hsin : HasDerivAt (fun u : ℝ ↦ -Real.sin (a * u) * a) (-(Real.cos (a * m) * a) * a) m :=
      (((Real.hasDerivAt_sin (a * m)).comp m hlin).neg).mul_const a
    rw [(hsin.const_mul (Real.exp (-(a ^ 2 * P / 2)))).deriv]
    ring
  rw [hd2]
  have harg : HasDerivAt (fun P' : ℝ ↦ -(a ^ 2 * P' / 2)) (-(a ^ 2 / 2)) P := by
    have h1 : HasDerivAt (fun P' : ℝ ↦ a ^ 2 * P') (a ^ 2) P := by
      simpa only [mul_one] using (hasDerivAt_id' P).const_mul (a ^ 2)
    exact (h1.div_const 2).neg
  have hexp : HasDerivAt (fun P' : ℝ ↦ Real.exp (-(a ^ 2 * P' / 2)) * Real.cos (a * m))
      (Real.exp (-(a ^ 2 * P / 2)) * (-(a ^ 2 / 2)) * Real.cos (a * m)) P :=
    ((Real.hasDerivAt_exp _).comp P harg).mul_const (Real.cos (a * m))
  convert hexp using 1
  ring

/-- Explicit global variance derivative of the damped cosine mode on `ℝ²`:
`∂_P (exp (-(a ^ 2 * P / 2)) * cos (a * m)) = (1 / 2) * ∂_{mm} (...)` for all `a, m, P ∈ ℝ`. -/
theorem deriv_exp_cos_heat_var (a m P : ℝ) :
    deriv (fun P' ↦ Real.exp (-(a ^ 2 * P' / 2)) * Real.cos (a * m)) P =
      (1 / 2) * iteratedDeriv 2
        (fun u ↦ Real.exp (-(a ^ 2 * P / 2)) * Real.cos (a * u)) m :=
  (hasDerivAt_exp_cos_heat_var a m P).deriv

/-- Non-polynomial classical heat solution on `ℝ²`: for any `a ≠ 0`, the damped cosine mode
`(m, P) ↦ exp (-(a ^ 2 * P / 2)) * cos (a * m)` does not lie in the linear span of all heat
polynomials `{h_n}_{n ∈ ℕ}` on `ℝ × ℝ`. -/
theorem exp_cos_not_mem_span_heatPoly {a : ℝ} (ha : a ≠ 0) :
    (fun p : ℝ × ℝ ↦ Real.exp (-(a ^ 2 * p.2 / 2)) * Real.cos (a * p.1)) ∉
      Submodule.span ℝ
        (Set.range (fun n : ℕ ↦ fun p : ℝ × ℝ ↦ heatPoly n p.1 p.2)) := by
  intro hmem
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  refine not_exists_polynomial_eval_eq_cos ha
    ⟨∑ n ∈ c.support, Polynomial.C (c n) * Polynomial.X ^ n, fun m ↦ ?_⟩
  have hpt := congr_fun hc (m, 0)
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heatPoly_zero_var,
    mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul] at hpt
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact hpt

end Independence

end ProbabilityTheory
