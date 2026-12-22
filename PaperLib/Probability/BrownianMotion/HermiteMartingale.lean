module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.RingTheory.Polynomial.Hermite.Heat
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Space-Time Hermite Polynomials, Backward Heat Equations, and Brownian Martingales

This module develops analytic properties, generating series, backward heat equations, and Brownian
martingale and `L²`-chaos orthogonality theory for the space-time probabilists' Hermite
polynomials `TauCeti.hermiteHeat n t` and the associated Brownian Hermite processes
`hermiteProcess n W`:

1. **Explicit expansions, low-degree forms, and generating series**
   for `TauCeti.hermiteHeat`: monomial coefficient expansion `eval_hermiteHeat_eq_sum`,
   alternating factorial expansion `eval_hermiteHeat_eq_sum_factorial`, low-degree polynomials
   (`hermiteHeat_three`, `hermiteHeat_four`), spatial parity `eval_hermiteHeat_neg`, real
   bridge `hermiteHeat_one_right_eq_hermiteℝ`, positive-time scaling `eval_hermiteHeat_of_pos`,
   unconditional real exponential generating series (`hasSum_eval_hermiteHeat`,
   `summable_norm_eval_hermiteHeat`, `tsum_eval_hermiteHeat`), smoothness
   `contDiff_eval_hermiteHeat`, partial derivatives, and the backward heat equation
   `deriv_eval_hermiteHeat_add_half_deriv_deriv_eq_zero`.
2. **Brownian Hermite martingales, chaos orthogonality, and standard Wiener witnesses**: finite
   `Lᵖ` moments for all `p ≠ ∞`, zero mean for `n ≥ 1`, exact `L²(P)` orthogonality
   `δ_{m,n} n! t^n`, conditional expectation and martingale laws for all degrees `n : ℕ` (with
   closed-form specializations for `n = 1, 2, 3, 4`), failure of the martingale property for the
   uncompensated square `W_t^2`, and nontrivial positive and negative witnesses on
   `ℕ → C(unitInterval, ℝ)` under `stdWienerInfinitePi`.

## Main declarations

* `ProbabilityTheory.eval_hermiteHeat_eq_sum`,
  `ProbabilityTheory.eval_hermiteHeat_eq_sum_factorial`.
* `ProbabilityTheory.hermiteHeat_three`, `ProbabilityTheory.hermiteHeat_four`,
  `ProbabilityTheory.eval_hermiteHeat_neg`,
  `ProbabilityTheory.hermiteHeat_one_right_eq_hermiteℝ`,
  `ProbabilityTheory.eval_hermiteHeat_of_pos`.
* `ProbabilityTheory.hasSum_eval_hermiteHeat`,
  `ProbabilityTheory.summable_norm_eval_hermiteHeat`,
  `ProbabilityTheory.tsum_eval_hermiteHeat`.
* `ProbabilityTheory.contDiff_eval_hermiteHeat`,
  `ProbabilityTheory.continuous_eval_hermiteHeat_right`,
  `ProbabilityTheory.hasDerivAt_eval_hermiteHeat_space`,
  `ProbabilityTheory.deriv_eval_hermiteHeat_space`,
  `ProbabilityTheory.hasDerivAt_eval_hermiteHeat_time`,
  `ProbabilityTheory.deriv_eval_hermiteHeat_time`,
  `ProbabilityTheory.deriv_eval_hermiteHeat_add_half_deriv_deriv_eq_zero`.
* `ProbabilityTheory.hermiteProcess`, `ProbabilityTheory.hermiteProcess_def`,
  `ProbabilityTheory.hermiteProcess_apply`.
* `ProbabilityTheory.IsPreBrownianReal.memLp_hermiteProcess`,
  `ProbabilityTheory.IsPreBrownianReal.integral_hermiteProcess`,
  `ProbabilityTheory.IsPreBrownianReal.integral_hermiteProcess_mul`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.condExp_hermiteProcess`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess_one`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess_two`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess_three`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess_four`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_eval_eq_hermiteProcess_one`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_sq_sub_eq_hermiteProcess_two`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_cube_sub_three_mul`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_pow_four_sub_six_mul_add_three`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.not_martingale_sq`.
* `ProbabilityTheory.gluedWienerNaturalFiltration`,
  `ProbabilityTheory.isFilteredPreBrownianReal_gluedWienerProcess`,
  `ProbabilityTheory.martingale_hermiteProcess_gluedWienerProcess`,
  `ProbabilityTheory.not_martingale_sq_gluedWienerProcess`,
  `ProbabilityTheory.exists_nontrivial_hermiteProcess_martingale_and_not_sq`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### Explicit expansions, low-degree forms, and generating series for `TauCeti.hermiteHeat` -/

section HermiteHeatExtras

private lemma coeff_hermiteHeat_eq {R : Type*} [CommRing R] (n : ℕ) (t : R) (k : ℕ) :
    (TauCeti.hermiteHeat n t).coeff k =
      ((Polynomial.hermite n).coeff k : R) * t ^ ((n - k) / 2) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    cases k <;> simp [coeff_one]
  | one =>
    rcases k with _ | _ | k <;> simp [coeff_X]
  | more n ih0 ih1 =>
    rw [TauCeti.hermiteHeat_add_two]
    have hrec : Polynomial.hermite (n + 2) =
        X * Polynomial.hermite (n + 1) - C ((n : ℤ) + 1) * Polynomial.hermite n := by
      rw [Polynomial.hermite_add_two n]; simp only [map_add, map_natCast, map_one]
    cases k with
    | zero =>
      have h0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hrec
      rw [coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub] at h0
      have h0' : ((Polynomial.hermite (n + 2)).coeff 0 : R) =
          -(((n : R) + 1) * ((Polynomial.hermite n).coeff 0 : R)) := by
        have := congrArg (Int.cast : ℤ → R) h0
        push_cast at this
        exact this
      rw [coeff_sub, coeff_X_mul_zero, coeff_C_mul, ih0 0, zero_sub, h0']
      simp only [Nat.sub_zero]
      rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]
      ring
    | succ k =>
      have hk := congrArg (fun p : ℤ[X] ↦ p.coeff (k + 1)) hrec
      rw [coeff_sub, coeff_X_mul, coeff_C_mul] at hk
      have hk' : ((Polynomial.hermite (n + 2)).coeff (k + 1) : R) =
          ((Polynomial.hermite (n + 1)).coeff k : R) -
            ((n : R) + 1) * ((Polynomial.hermite n).coeff (k + 1) : R) := by
        have := congrArg (Int.cast : ℤ → R) hk
        push_cast at this
        exact this
      rw [coeff_sub, coeff_X_mul, coeff_C_mul, ih1 k, ih0 (k + 1), hk']
      by_cases hk_le : k + 1 ≤ n
      · rw [show n + 2 - (k + 1) = n + 1 - k by omega,
          show (n + 1 - k) / 2 = (n - (k + 1)) / 2 + 1 by omega, pow_succ]
        ring
      · have hlt : n < k + 1 := by omega
        simp only [Polynomial.coeff_hermite_of_lt hlt, Int.cast_zero, zero_mul, mul_zero,
          sub_zero]
        by_cases hk1_le : k ≤ n + 1
        · rw [show n + 2 - (k + 1) = n + 1 - k by omega]
        · have hlt1 : n + 1 < k := by omega
          rw [Polynomial.coeff_hermite_of_lt hlt1]
          simp

/-- Explicit monomial sum expansion of `(TauCeti.hermiteHeat n t).eval x` in terms of the
coefficients of `Polynomial.hermite n`. -/
theorem eval_hermiteHeat_eq_sum {R : Type*} [CommRing R] (n : ℕ) (t x : R) :
    (TauCeti.hermiteHeat n t).eval x =
      ∑ k ∈ Finset.range (n + 1),
        ((Polynomial.hermite n).coeff k : R) * t ^ ((n - k) / 2) * x ^ k := by
  have hdeg : (TauCeti.hermiteHeat n t).natDegree < n + 1 := by
    by_cases hnt : Nontrivial R
    · rw [TauCeti.natDegree_hermiteHeat]; omega
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim (TauCeti.hermiteHeat n t) 0, natDegree_zero]; omega
  rw [eval_eq_sum_range' hdeg]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_hermiteHeat_eq]

/-- Explicit alternating factorial formula for `(TauCeti.hermiteHeat n t).eval x`:
$\mathcal{H}_n(t, x) = \sum_{m=0}^{\lfloor n/2 \rfloor}
\frac{(-1)^m n!}{m!\,(n - 2m)!\,2^m}\,t^m\,x^{n - 2m}$. -/
theorem eval_hermiteHeat_eq_sum_factorial (n : ℕ) (t x : ℝ) :
    (TauCeti.hermiteHeat n t).eval x =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ((-1 : ℝ) ^ m * (n ! : ℝ) / ((m ! : ℝ) * ((n - 2 * m)! : ℝ) * 2 ^ m)) *
          t ^ m * x ^ (n - 2 * m) := by
  rw [eval_hermiteHeat_eq_sum]
  have hodd_zero : ∀ k ∈ Finset.range (n + 1), Odd (n + k) →
      ((Polynomial.hermite n).coeff k : ℝ) * t ^ ((n - k) / 2) * x ^ k = 0 :=
    fun k _ hodd ↦ by simp [Polynomial.coeff_hermite_of_odd_add hodd]
  rw [← Finset.sum_filter_of_ne (p := fun k ↦ Even (n + k))]
  · symm
    refine Finset.sum_bij (fun m _ ↦ n - 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [Nat.even_iff]; omega⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_range] at hm₁ hm₂; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk_lt, heven⟩ := hk
      have hle : k ≤ n := by omega
      have heven_sub : Even (n - k) := by
        rw [Nat.even_add, ← Nat.even_sub hle] at heven; exact heven
      refine ⟨(n - k) / 2, Finset.mem_range.mpr (by omega), ?_⟩
      obtain ⟨m, hm⟩ := heven_sub; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      have hsub : n - (n - 2 * m) = 2 * m := by omega
      have hdiv : (n - (n - 2 * m)) / 2 = m := by omega
      have hn_eq : n = 2 * m + (n - 2 * m) := by omega
      have hcoeff : (Polynomial.hermite n).coeff (n - 2 * m) =
          (-1) ^ m * (2 * m - 1)‼ * Nat.choose n (n - 2 * m) := by
        have hc := Polynomial.coeff_hermite_explicit m (n - 2 * m)
        rwa [← hn_eq] at hc
      rw [hdiv, hcoeff]
      have hdf_nat : (2 * m)! = (2 * m - 1)‼ * (2 ^ m * m !) := by
        cases m with
        | zero => simp
        | succ r =>
          have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
          rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, h2r,
            Nat.factorial_eq_mul_doubleFactorial (2 * r + 1), ← h2r,
            Nat.doubleFactorial_two_mul (r + 1), mul_comm]
      have hdf : ((2 * m)! : ℝ) = ((2 * m - 1)‼ : ℝ) * (2 ^ m * (m ! : ℝ)) :=
        mod_cast hdf_nat
      have hchoose : (n ! : ℝ) =
          (Nat.choose n (n - 2 * m) : ℝ) * ((n - 2 * m)! : ℝ) * ((2 * m)! : ℝ) := by
        have hc := Nat.choose_mul_factorial_mul_factorial (show n - 2 * m ≤ n by omega)
        rw [hsub] at hc; exact_mod_cast hc.symm
      push_cast; rw [hchoose, hdf]
      have hne1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hne2 : ((n - 2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      field_simp [hne1, hne2, hne3]
  · intro k hk hne
    by_contra hnot
    exact hne (hodd_zero k hk (Nat.not_even_iff_odd.mp hnot))

/-- Degree-`3` space-time Hermite polynomial: `hermiteHeat 3 t = X ^ 3 - C (3 * t) * X`. -/
theorem hermiteHeat_three {R : Type*} [CommRing R] (t : R) :
    TauCeti.hermiteHeat 3 t = X ^ 3 - C (3 * t) * X := by
  rw [TauCeti.hermiteHeat_add_two 1, TauCeti.hermiteHeat_two, TauCeti.hermiteHeat_one]
  rw [show (3 : R) = (1 : ℕ) + 2 by norm_num]
  simp only [Nat.cast_one, map_mul, map_add, map_one, map_ofNat]
  ring

/-- Degree-`4` space-time Hermite polynomial:
`hermiteHeat 4 t = X ^ 4 - C (6 * t) * X ^ 2 + C (3 * t ^ 2)`. -/
theorem hermiteHeat_four {R : Type*} [CommRing R] (t : R) :
    TauCeti.hermiteHeat 4 t = X ^ 4 - C (6 * t) * X ^ 2 + C (3 * t ^ 2) := by
  rw [TauCeti.hermiteHeat_add_two 2, hermiteHeat_three, TauCeti.hermiteHeat_two]
  rw [show (6 : R) = 3 * 2 by norm_num]
  simp only [Nat.cast_ofNat, map_mul, map_add, map_one, map_ofNat, map_pow]
  ring

/-- Spatial parity of space-time Hermite polynomials:
`(TauCeti.hermiteHeat n t).eval (-x) = (-1) ^ n * (TauCeti.hermiteHeat n t).eval x`. -/
@[simp]
theorem eval_hermiteHeat_neg {R : Type*} [CommRing R] (n : ℕ) (t x : R) :
    (TauCeti.hermiteHeat n t).eval (-x) = (-1) ^ n * (TauCeti.hermiteHeat n t).eval x := by
  simpa using TauCeti.eval_hermiteHeat_sq_mul_mul n (-1) t x

/-- Unit-variance space-time Hermite polynomial coincides with `TauCeti.hermiteℝ`. -/
theorem hermiteHeat_one_right_eq_hermiteℝ (n : ℕ) :
    TauCeti.hermiteHeat n (1 : ℝ) = TauCeti.hermiteℝ n := by
  refine Polynomial.funext fun x ↦ ?_
  rw [TauCeti.hermiteHeat_one_right, TauCeti.eval_hermiteℝ, ← algebraMap_int_eq,
    eval_map_algebraMap]

/-- Univariate scaling formula for positive variance `0 < t`:
$\mathcal{H}_n(t, x) = t^{n/2}\,H_n(x / \sqrt{t})$. -/
theorem eval_hermiteHeat_of_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (TauCeti.hermiteHeat n t).eval x =
      t ^ ((n : ℝ) / 2) * Polynomial.aeval (x / √t) (Polynomial.hermite n) := by
  have hsqrt_pos : 0 < √t := Real.sqrt_pos.mpr ht
  have h := TauCeti.eval_hermiteHeat_sq_mul n (√t) (x / √t)
  rw [Real.sq_sqrt ht.le, mul_div_cancel₀ _ hsqrt_pos.ne'] at h
  rw [h]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  ring_nf

private lemma hasSum_eval_hermiteHeatℂ (t x θ : ℂ) :
    HasSum (fun n : ℕ ↦ (TauCeti.hermiteHeat n t).eval x * θ ^ n / (n ! : ℂ))
      (cexp (θ * x - θ ^ 2 * t / 2)) := by
  by_cases ht : t = 0
  · subst ht
    rw [Complex.exp_eq_exp_ℂ, show θ * x - θ ^ 2 * 0 / 2 = x * θ by ring]
    refine (NormedSpace.expSeries_div_hasSum_exp (x * θ)).congr_fun fun n ↦ ?_
    simp [mul_pow]
  · let c : ℂ := cexp (Complex.log t / 2)
    have hc2 : c ^ 2 = t := by
      dsimp only [c]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log ht]
    have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
    have hxt (n : ℕ) :
        (TauCeti.hermiteHeat n t).eval x = c ^ n * aeval (x / c) (hermite n) := by
      have h := TauCeti.eval_hermiteHeat_sq_mul n c (x / c)
      rwa [hc2, mul_div_cancel₀ _ hc_ne] at h
    have hgen := Polynomial.hasSum_hermite_generating_function (x / c) (c * θ)
    convert hgen using 1
    · ext n; rw [hxt n, mul_pow]; ring
    · congr 1
      have h1 : x / c * (c * θ) = θ * x := by field_simp [hc_ne]
      have h2 : (c * θ) ^ 2 = θ ^ 2 * t := by rw [mul_pow, hc2]; ring
      rw [h1, h2]

private lemma radius_ofScalars_eq_top_of_forall_hasSum {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hsum : ∀ θ : ℝ, HasSum (fun n ↦ c n * θ ^ n) (g θ)) :
    (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦
    (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_tendsto (l := 0) ?_
  have hs := ((hsum (r : ℝ)).summable.tendsto_atTop_zero).norm
  rw [norm_zero] at hs
  refine hs.congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, norm_mul,
    Real.norm_of_nonneg (pow_nonneg r.coe_nonneg n)]

/-- **Exponential generating series of space-time Hermite polynomials (`HasSum` form)**:
for all `(t, x, θ) ∈ ℝ³`, the series $\sum_{n=0}^\infty \mathcal{H}_n(t, x)\,\theta^n / n!$
converges to $\exp(\theta x - \theta^2 t / 2)$. -/
theorem hasSum_eval_hermiteHeat (t x θ : ℝ) :
    HasSum (fun n : ℕ ↦ (TauCeti.hermiteHeat n t).eval x * θ ^ n / (n ! : ℝ))
      (Real.exp (θ * x - θ ^ 2 * t / 2)) := by
  refine Complex.hasSum_ofReal.mp ?_
  convert hasSum_eval_hermiteHeatℂ t x θ using 1
  · ext n
    have hmap : (((TauCeti.hermiteHeat n t).eval x : ℝ) : ℂ) =
        (TauCeti.hermiteHeat n (t : ℂ)).eval (x : ℂ) := by
      simp [eval_hermiteHeat_eq_sum]
    push_cast; rw [hmap]
  · simp

/-- **Absolute convergence of the space-time Hermite generating series**: for all
`(t, x, θ) ∈ ℝ³`,
$\sum_{n=0}^\infty \lVert \mathcal{H}_n(t, x)\,\theta^n / n! \rVert < \infty$. -/
theorem summable_norm_eval_hermiteHeat (t x θ : ℝ) :
    Summable fun n : ℕ ↦ ‖(TauCeti.hermiteHeat n t).eval x * θ ^ n / (n ! : ℝ)‖ := by
  let c : ℕ → ℝ := fun n ↦ (TauCeti.hermiteHeat n t).eval x / (n ! : ℝ)
  have hrad : (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ :=
    radius_ofScalars_eq_top_of_forall_hasSum (g := fun u ↦ Real.exp (u * x - u ^ 2 * t / 2))
      fun u ↦ by simpa [c, div_mul_eq_mul_div] using hasSum_eval_hermiteHeat t x u
  have hmem : θ ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    simp [hrad]
  refine ((FormalMultilinearSeries.ofScalars ℝ c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  dsimp only [c]; rw [div_mul_eq_mul_div]

/-- **Exponential generating series of space-time Hermite polynomials (`tsum` form)**:
for all `(t, x, θ) ∈ ℝ³`,
$\sum_{n=0}^\infty \mathcal{H}_n(t, x)\,\theta^n / n! = \exp(\theta x - \theta^2 t / 2)$. -/
theorem tsum_eval_hermiteHeat (t x θ : ℝ) :
    ∑' n : ℕ, (TauCeti.hermiteHeat n t).eval x * θ ^ n / (n ! : ℝ) =
      Real.exp (θ * x - θ ^ 2 * t / 2) :=
  (hasSum_eval_hermiteHeat t x θ).tsum_eq

/-- Joint smoothness of `(t, x) ↦ (TauCeti.hermiteHeat n t).eval x` on `ℝ × ℝ`. -/
theorem contDiff_eval_hermiteHeat (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (TauCeti.hermiteHeat n p.1).eval p.2) := by
  simp_rw [eval_hermiteHeat_eq_sum]
  exact ContDiff.sum fun k _ ↦ by fun_prop

/-- Continuity of `x ↦ (TauCeti.hermiteHeat n t).eval x` for fixed `t : ℝ`. -/
@[fun_prop]
theorem continuous_eval_hermiteHeat_right (n : ℕ) (t : ℝ) :
    Continuous (fun x ↦ (TauCeti.hermiteHeat n t).eval x) :=
  (TauCeti.hermiteHeat n t).continuous

/-- First spatial partial derivative of `TauCeti.hermiteHeat (n + 1)`:
$\partial_x \mathcal{H}_{n+1}(t, x) = (n + 1)\,\mathcal{H}_n(t, x)$. -/
theorem hasDerivAt_eval_hermiteHeat_space (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y ↦ (TauCeti.hermiteHeat (n + 1) t).eval y)
      (((n + 1 : ℕ) : ℝ) * (TauCeti.hermiteHeat n t).eval x) x := by
  convert (TauCeti.hermiteHeat (n + 1) t).hasDerivAt x using 1
  simp

/-- `deriv` form of the spatial lowering identity
$\partial_x \mathcal{H}_{n+1}(t, x) = (n + 1)\,\mathcal{H}_n(t, x)$. -/
theorem deriv_eval_hermiteHeat_space (n : ℕ) (t x : ℝ) :
    deriv (fun y ↦ (TauCeti.hermiteHeat (n + 1) t).eval y) x =
      ((n + 1 : ℕ) : ℝ) * (TauCeti.hermiteHeat n t).eval x :=
  (hasDerivAt_eval_hermiteHeat_space n t x).deriv

/-- First temporal partial derivative of `TauCeti.hermiteHeat (n + 2)`:
$\partial_t \mathcal{H}_{n+2}(t, x) = -\frac{(n + 2)(n + 1)}{2}\,\mathcal{H}_n(t, x)$. -/
theorem hasDerivAt_eval_hermiteHeat_time (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ (TauCeti.hermiteHeat (n + 2) s).eval x)
      (-(((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) *
        (TauCeti.hermiteHeat n t).eval x) t := by
  let g (m : ℕ) (s : ℝ) : ℝ :=
    ((-1 : ℝ) ^ m * ((n + 2)! : ℝ) / ((m ! : ℝ) * ((n + 2 - 2 * m)! : ℝ) * 2 ^ m)) *
      x ^ (n + 2 - 2 * m) * s ^ m
  have hg (m : ℕ) : HasDerivAt (g m)
      (((-1 : ℝ) ^ m * ((n + 2)! : ℝ) / ((m ! : ℝ) * ((n + 2 - 2 * m)! : ℝ) * 2 ^ m)) *
        x ^ (n + 2 - 2 * m) * ((m : ℝ) * t ^ (m - 1))) t :=
    (hasDerivAt_pow m t).const_mul _
  have hsum := HasDerivAt.sum (u := Finset.range ((n + 2) / 2 + 1)) (A := g) fun m _ ↦ hg m
  have hfun :
      (∑ m ∈ Finset.range ((n + 2) / 2 + 1), g m) =
        fun s ↦ (TauCeti.hermiteHeat (n + 2) s).eval x := by
    ext s; rw [eval_hermiteHeat_eq_sum_factorial]; simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [g]; ring
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [show (n + 2) / 2 = n / 2 + 1 by omega, Finset.sum_range_succ' _ (n / 2 + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [eval_hermiteHeat_eq_sum_factorial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfac1 : ((n + 2)! : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; push_cast; ring
  have hfac2 : ((r + 1)! : ℝ) = ((r + 1 : ℕ) : ℝ) * (r ! : ℝ) := by
    rw [Nat.factorial_succ r]; push_cast; ring
  have hne1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hne3 : ((n - 2 * r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  rw [show n + 2 - 2 * (r + 1) = n - 2 * r by omega, show r + 1 - 1 = r by omega,
    hfac1, hfac2, pow_succ (-1 : ℝ), pow_succ (2 : ℝ)]
  field_simp [hne1, hne2, hne3, hne4]

/-- `deriv` form of the temporal lowering identity
$\partial_t \mathcal{H}_{n+2}(t, x) = -\frac{(n + 2)(n + 1)}{2}\,\mathcal{H}_n(t, x)$. -/
theorem deriv_eval_hermiteHeat_time (n : ℕ) (t x : ℝ) :
    deriv (fun s ↦ (TauCeti.hermiteHeat (n + 2) s).eval x) t =
      -(((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * (TauCeti.hermiteHeat n t).eval x :=
  (hasDerivAt_eval_hermiteHeat_time n t x).deriv

/-- **Backward heat equation for space-time Hermite polynomials**: for every `n : ℕ` and
`(t, x) ∈ ℝ²`,
$\partial_t \mathcal{H}_n(t, x) + \frac{1}{2}\,\partial_{xx} \mathcal{H}_n(t, x) = 0$. -/
theorem deriv_eval_hermiteHeat_add_half_deriv_deriv_eq_zero (n : ℕ) (t x : ℝ) :
    deriv (fun s ↦ (TauCeti.hermiteHeat n s).eval x) t +
      (1 / 2 : ℝ) * deriv (deriv (fun y ↦ (TauCeti.hermiteHeat n t).eval y)) x = 0 := by
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hd1 : deriv (fun y ↦ (TauCeti.hermiteHeat (m + 2) t).eval y) =
        fun y ↦ ((m + 2 : ℕ) : ℝ) * (TauCeti.hermiteHeat (m + 1) t).eval y :=
      funext fun y ↦ deriv_eval_hermiteHeat_space (m + 1) t y
    rw [deriv_eval_hermiteHeat_time m t x, hd1,
      ((hasDerivAt_eval_hermiteHeat_space m t x).const_mul ((m + 2 : ℕ) : ℝ)).deriv]
    ring

end HermiteHeatExtras

/-! ### Brownian Hermite processes -/

section HermiteProcess

/-- The `n`-th **Brownian Hermite process**
$\mathcal{M}_n(W)_t(\omega) = \mathcal{H}_n(t, W_t(\omega))$ associated with a real-valued
stochastic process `W : ℝ≥0 → Ω → ℝ`. -/
def hermiteProcess {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (TauCeti.hermiteHeat n (t : ℝ)).eval (W t ω)

/-- Unfolding identity for `hermiteProcess`. -/
theorem hermiteProcess_def {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) :
    hermiteProcess n W = fun (t : ℝ≥0) ω ↦ (TauCeti.hermiteHeat n (t : ℝ)).eval (W t ω) := by
  rfl

/-- Pointwise evaluation of `hermiteProcess`:
`hermiteProcess n W t ω = (TauCeti.hermiteHeat n (t : ℝ)).eval (W t ω)`. -/
@[simp, grind =]
theorem hermiteProcess_apply {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    hermiteProcess n W t ω = (TauCeti.hermiteHeat n (t : ℝ)).eval (W t ω) := by
  rfl

end HermiteProcess

end ProbabilityTheory

/-! ### Moments, expectation zero, and degreewise `L²`-orthogonality under pre-Brownian motion -/

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- For every pre-Brownian motion `W`, degree `n : ℕ`, time `t : ℝ≥0`, and finite exponent
`p ≠ ∞`, the Hermite process evaluation `hermiteProcess n W t` belongs to `Lᵖ(P)`. -/
theorem memLp_hermiteProcess (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (hermiteProcess n W t) p P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let term (k : ℕ) (ω : Ω) : ℝ :=
    ((Polynomial.hermite n).coeff k : ℝ) * (t : ℝ) ^ ((n - k) / 2) * W t ω ^ k
  have heq : hermiteProcess n W t = ∑ k ∈ Finset.range (n + 1), term k := by
    ext ω; simp [term, hermiteProcess_apply, eval_hermiteHeat_eq_sum]
  rw [heq]
  refine memLp_finsetSum' (Finset.range (n + 1)) fun k _ ↦ ?_
  have hpow : MemLp (fun ω ↦ W t ω ^ k) p P := by
    cases k with
    | zero => simpa using memLp_const (1 : ℝ)
    | succ k =>
      have hk : (k + 1 : ℝ≥0∞) ≠ 0 := by positivity
      have hk_top : (k + 1 : ℝ≥0∞) ≠ ∞ := by finiteness
      have h := (hW.memLp_eval t (p := p * (k + 1)) (by finiteness)).norm_rpow_div
        (Or.inr hk) hk_top
      rw [ENNReal.mul_div_cancel_right hk hk_top] at h
      have hmeas : AEStronglyMeasurable (fun ω ↦ W t ω ^ (k + 1)) P :=
        (hW.aemeasurable t).aestronglyMeasurable.pow (k + 1)
      refine h.congr_norm hmeas ?_
      filter_upwards with ω
      have hts : ((k : ℝ≥0∞) + 1).toReal = ((k + 1 : ℕ) : ℝ) := by
        rw [← ENNReal.coe_natCast, ← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_toReal]
        push_cast; rfl
      rw [hts, Real.rpow_natCast]
      simp [norm_pow]
  exact hpow.const_mul (((Polynomial.hermite n).coeff k : ℝ) * (t : ℝ) ^ ((n - k) / 2))

/-- **Degreewise `L²(P)`-orthogonality of Brownian Hermite processes**: for any pre-Brownian motion
`W`, all degrees `m, n : ℕ`, and every `t : ℝ≥0`,
$\mathbb{E}[\mathcal{H}_m(t, W_t)\,\mathcal{H}_n(t, W_t)] = \delta_{m,n}\,n!\,t^n$. -/
theorem integral_hermiteProcess_mul (hW : IsPreBrownianReal W P) (m n : ℕ) (t : ℝ≥0) :
    ∫ ω, hermiteProcess m W t ω * hermiteProcess n W t ω ∂P =
      if m = n then (n ! : ℝ) * (t : ℝ) ^ n else 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  by_cases ht : t = 0
  · subst ht
    have hae : ∀ᵐ ω ∂P,
        hermiteProcess m W 0 ω * hermiteProcess n W 0 ω = 0 ^ m * 0 ^ n := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω]
    rw [integral_congr_ae hae, integral_const]
    simp only [probReal_univ, one_smul, NNReal.coe_zero]
    rcases m with _ | m <;> rcases n with _ | n <;> simp
  · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have hZ_law : HasLaw (fun ω ↦ W t ω / √(t : ℝ)) (gaussianReal 0 1) P := by
      have hdiv := gaussianReal_div_const (hW.hasLaw_eval t) √(t : ℝ)
      have hvar : t / NNReal.mk (√(t : ℝ) ^ 2) (sq_nonneg _) = 1 := by
        ext; simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
        rw [Real.sq_sqrt ht_pos.le, div_self ht_pos.ne']
      rwa [zero_div, hvar] at hdiv
    have hfun : (fun ω ↦ hermiteProcess m W t ω * hermiteProcess n W t ω) =
        fun ω ↦ ((t : ℝ) ^ ((m : ℝ) / 2) * (t : ℝ) ^ ((n : ℝ) / 2)) *
          (aeval (W t ω / √(t : ℝ)) (hermite m) *
            aeval (W t ω / √(t : ℝ)) (hermite n)) := by
      ext ω; simp only [hermiteProcess_apply, eval_hermiteHeat_of_pos _ ht_pos]; ring
    rw [hfun, integral_const_mul]
    have hint_eq := hZ_law.integral_comp
      (f := fun z : ℝ ↦ aeval z (hermite m) * aeval z (hermite n))
      ((Polynomial.continuous_aeval (hermite m)).mul
        (Polynomial.continuous_aeval (hermite n))).aestronglyMeasurable
    dsimp only [Function.comp_def] at hint_eq
    rw [hint_eq, TauCeti.integral_hermite_mul_hermite_gaussianReal]
    split_ifs with hmn
    · subst hmn; rw [← Real.rpow_add ht_pos, add_halves, Real.rpow_natCast, mul_comm]
    · simp

/-- **Mean of Brownian Hermite processes**: for any pre-Brownian motion `W`, degree `n : ℕ`, and
`t : ℝ≥0`, $\mathbb{E}[\mathcal{H}_n(t, W_t)] = 1$ if `n = 0` and `0` if `n ≥ 1`. -/
theorem integral_hermiteProcess (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    ∫ ω, hermiteProcess n W t ω ∂P = if n = 0 then 1 else 0 := by
  have h := hW.integral_hermiteProcess_mul 0 n t
  have hfun :
      (fun ω ↦ hermiteProcess 0 W t ω * hermiteProcess n W t ω) = hermiteProcess n W t := by
    ext ω; simp
  rw [hfun] at h
  change ∫ ω, hermiteProcess n W t ω ∂P =
    if 0 = n then (n ! : ℝ) * (t : ℝ) ^ n else 0 at h
  rw [h]
  cases n with
  | zero => simp
  | succ m => simp

end ProbabilityTheory.IsPreBrownianReal

/-! ### Filtered Brownian Hermite martingales and uncompensated non-martingale -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Every Hermite process `hermiteProcess n W` of an `ℱ`-filtered pre-Brownian motion is strongly
adapted to `ℱ`. -/
theorem stronglyAdapted_hermiteProcess (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) :
    StronglyAdapted ℱ (hermiteProcess n W) := fun t ↦
  ((TauCeti.hermiteHeat n (t : ℝ)).continuous.measurable.comp
    (hW.adapted t)).stronglyMeasurable

/-- **Conditional expectation identity for Brownian Hermite processes**: for any `ℱ`-filtered
pre-Brownian motion `W`, degree `n : ℕ`, and `s ≤ t`,
$\mathbb{E}[\mathcal{H}_n(t, W_t) \mid \mathcal{F}_s] = \mathcal{H}_n(s, W_s)$ `P`-almost surely. -/
theorem condExp_hermiteProcess (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[hermiteProcess n W t | ℱ s] =ᵐ[P] hermiteProcess n W s := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let term (k : ℕ) (ω : Ω) : ℝ :=
    ((n.choose k : ℝ) * hermiteProcess (n - k) W s ω) *
      (TauCeti.hermiteHeat k ((t - s : ℝ≥0) : ℝ)).eval (W t ω - W s ω)
  have hsum_eq : hermiteProcess n W t = ∑ k ∈ Finset.range (n + 1), term k := by
    ext ω
    dsimp only [term]
    simp only [Finset.sum_apply, hermiteProcess_apply]
    have ht_eq : (t : ℝ) = (s : ℝ) + ((t - s : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hst]; ring
    have hw_eq : W t ω = W s ω + (W t ω - W s ω) := by ring
    conv_lhs => rw [ht_eq, hw_eq]
    exact TauCeti.eval_hermiteHeat_add_add n (s : ℝ) ((t - s : ℝ≥0) : ℝ) (W s ω) (W t ω - W s ω)
  have hshift := hW.toIsPreBrownianReal.shift s
  have hinc_eq (k : ℕ) :
      (fun ω ↦ (TauCeti.hermiteHeat k ((t - s : ℝ≥0) : ℝ)).eval (W t ω - W s ω)) =
        hermiteProcess k (fun u ω ↦ W (s + u) ω - W s ω) (t - s) := by
    ext ω; simp [add_tsub_cancel_of_le hst]
  have hL2_left (k : ℕ) :
      MemLp (fun ω ↦ (n.choose k : ℝ) * hermiteProcess (n - k) W s ω) 2 P :=
    (hW.memLp_hermiteProcess (n - k) s (by simp)).const_mul _
  have hL2_right (k : ℕ) :
      MemLp (fun ω ↦ (TauCeti.hermiteHeat k ((t - s : ℝ≥0) : ℝ)).eval (W t ω - W s ω)) 2 P := by
    rw [hinc_eq]; exact hshift.memLp_hermiteProcess k (t - s) (by simp)
  have hint_term (k : ℕ) : Integrable (term k) P :=
    (hL2_left k).integrable_mul (hL2_right k)
  have hsm_left (k : ℕ) :
      StronglyMeasurable[ℱ s] (fun ω ↦ (n.choose k : ℝ) * hermiteProcess (n - k) W s ω) :=
    (hW.stronglyAdapted_hermiteProcess (n - k) s).const_mul (n.choose k : ℝ)
  have hcond_term (k : ℕ) :
      P[term k | ℱ s] =ᵐ[P]
        fun ω ↦ (n.choose k : ℝ) * hermiteProcess (n - k) W s ω *
          if k = 0 then 1 else 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hsm_left k)
      (hint_term k) ((hL2_right k).integrable (by norm_num))
    have hind := hW.condExp_comp_sub_eq_integral hst
      (TauCeti.hermiteHeat k ((t - s : ℝ≥0) : ℝ)).continuous.stronglyMeasurable
    have hmean : ∫ ω, (TauCeti.hermiteHeat k ((t - s : ℝ≥0) : ℝ)).eval (W t ω - W s ω) ∂P =
        if k = 0 then 1 else 0 := by
      have h := hshift.integral_hermiteProcess k (t - s)
      rwa [← hinc_eq k] at h
    filter_upwards [hpull, hind] with ω hp hi
    dsimp only [Pi.mul_apply] at hp
    exact hp.trans (by rw [hi, hmean])
  rw [hsum_eq]
  have hcond_sum := condExp_finsetSum (μ := P) (s := Finset.range (n + 1))
    (fun k _ ↦ hint_term k) (ℱ s)
  have hae_all : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (n + 1),
      P[term k | ℱ s] ω =
        (n.choose k : ℝ) * hermiteProcess (n - k) W s ω * if k = 0 then 1 else 0 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hcond_term k
  filter_upwards [hcond_sum, hae_all] with ω hcs hall
  rw [hcs, Finset.sum_apply, Finset.sum_congr rfl fun k hk ↦ hall k hk,
    Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
  · intro k _
    simp

/-- **Brownian Hermite martingale theorem**: for every `ℱ`-filtered pre-Brownian motion `W` and
degree `n : ℕ`, the Hermite process `hermiteProcess n W` is an `ℱ`-martingale under `P`. -/
theorem martingale_hermiteProcess (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) :
    Martingale (hermiteProcess n W) ℱ P :=
  ⟨hW.stronglyAdapted_hermiteProcess n, fun hst ↦ hW.condExp_hermiteProcess n hst⟩

/-- Degree-`1` Hermite martingale specialization (`hermiteProcess 1 W = W`). -/
theorem martingale_hermiteProcess_one (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (hermiteProcess 1 W) ℱ P :=
  hW.martingale_hermiteProcess 1

/-- Degree-`2` Hermite martingale specialization (`hermiteProcess 2 W`). -/
theorem martingale_hermiteProcess_two (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (hermiteProcess 2 W) ℱ P :=
  hW.martingale_hermiteProcess 2

/-- Degree-`3` Hermite martingale specialization (`hermiteProcess 3 W`). -/
theorem martingale_hermiteProcess_three (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (hermiteProcess 3 W) ℱ P :=
  hW.martingale_hermiteProcess 3

/-- Degree-`4` Hermite martingale specialization (`hermiteProcess 4 W`). -/
theorem martingale_hermiteProcess_four (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (hermiteProcess 4 W) ℱ P :=
  hW.martingale_hermiteProcess 4

/-- Explicit linear Brownian martingale $W_t$ coinciding with `hermiteProcess 1 W`. -/
theorem martingale_eval_eq_hermiteProcess_one (hW : IsFilteredPreBrownianReal ℱ W P) :
    hermiteProcess 1 W = W ∧ Martingale W ℱ P := by
  have heq : hermiteProcess 1 W = W := by ext t ω; simp
  exact ⟨heq, heq ▸ hW.martingale_hermiteProcess 1⟩

/-- Explicit quadratic Brownian martingale $W_t^2 - t$ coinciding with `hermiteProcess 2 W`. -/
theorem martingale_sq_sub_eq_hermiteProcess_two (hW : IsFilteredPreBrownianReal ℱ W P) :
    (hermiteProcess 2 W = fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ∧
      Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P := by
  have heq : hermiteProcess 2 W = fun t ω ↦ W t ω ^ 2 - (t : ℝ) := by
    ext t ω; simp [TauCeti.hermiteHeat_two]
  exact ⟨heq, heq ▸ hW.martingale_hermiteProcess 2⟩

/-- Explicit cubic Brownian martingale $W_t^3 - 3 t W_t$ obtained from `hermiteProcess 3 W`. -/
theorem martingale_cube_sub_three_mul (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (fun t ω ↦ W t ω ^ 3 - 3 * (t : ℝ) * W t ω) ℱ P := by
  have heq : hermiteProcess 3 W = fun t ω ↦ W t ω ^ 3 - 3 * (t : ℝ) * W t ω := by
    ext t ω; simp [hermiteHeat_three]
  exact heq ▸ hW.martingale_hermiteProcess 3

/-- Explicit quartic Brownian martingale $W_t^4 - 6 t W_t^2 + 3 t^2$ obtained from
`hermiteProcess 4 W`. -/
theorem martingale_pow_four_sub_six_mul_add_three (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale
      (fun t ω ↦ W t ω ^ 4 - 6 * (t : ℝ) * W t ω ^ 2 + 3 * (t : ℝ) ^ 2) ℱ P := by
  have heq : hermiteProcess 4 W =
      fun t ω ↦ W t ω ^ 4 - 6 * (t : ℝ) * W t ω ^ 2 + 3 * (t : ℝ) ^ 2 := by
    ext t ω; simp [hermiteHeat_four]
  exact heq ▸ hW.martingale_hermiteProcess 4

/-- **Failure of the martingale property for uncompensated Brownian squares**: for every
`ℱ`-filtered pre-Brownian motion `W`, the process `t ↦ W_t^2` is not an `ℱ`-martingale under
`P` because $\mathbb{E}[W_1^2] = 1 \ne 0 = \mathbb{E}[W_0^2]$. -/
theorem not_martingale_sq (hW : IsFilteredPreBrownianReal ℱ W P) :
    ¬ Martingale (fun t ω ↦ W t ω ^ 2) ℱ P := by
  intro hm
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hset := hm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hset
  have h0 : ∫ ω, W 0 ω ^ 2 ∂P = 0 := by
    have hae : ∀ᵐ ω ∂P, W 0 ω ^ 2 = 0 := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω; simp [hω]
    rw [integral_congr_ae hae, integral_zero]
  have h1 : ∫ ω, W 1 ω ^ 2 ∂P = 1 := by
    have hl := (hW.hasLaw_eval 1).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).aestronglyMeasurable
    simpa [TauCeti.Probability.integral_sq_gaussianReal] using hl
  linarith

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Concrete `[Nontrivial]` witnesses on `ℕ → C(unitInterval, ℝ)` -/

namespace ProbabilityTheory

open TauCeti.Probability

section GluedWienerWitness

/-- Natural filtration of `gluedWienerProcess` on the canonical path space
`ℕ → C(unitInterval, ℝ)`. -/
def gluedWienerNaturalFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural gluedWienerProcess
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

/-- Unfolding identity for `gluedWienerNaturalFiltration`. -/
theorem gluedWienerNaturalFiltration_def :
    gluedWienerNaturalFiltration =
      Filtration.natural gluedWienerProcess
        fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable := by
  rfl

/-- `gluedWienerProcess` is a filtered pre-Brownian motion relative to
`gluedWienerNaturalFiltration` under `stdWienerInfinitePi`. -/
theorem isFilteredPreBrownianReal_gluedWienerProcess :
    IsFilteredPreBrownianReal gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

/-- Positive witness: for every `n : ℕ`, `hermiteProcess n gluedWienerProcess` is a martingale
relative to `gluedWienerNaturalFiltration` under `stdWienerInfinitePi`. -/
theorem martingale_hermiteProcess_gluedWienerProcess (n : ℕ) :
    Martingale (hermiteProcess n gluedWienerProcess) gluedWienerNaturalFiltration
      stdWienerInfinitePi :=
  isFilteredPreBrownianReal_gluedWienerProcess.martingale_hermiteProcess n

/-- Negative witness: the uncompensated square `t ↦ (gluedWienerProcess t ω)^2` is not a
martingale relative to `gluedWienerNaturalFiltration` under `stdWienerInfinitePi`. -/
theorem not_martingale_sq_gluedWienerProcess :
    ¬ Martingale (fun t ω ↦ gluedWienerProcess t ω ^ 2) gluedWienerNaturalFiltration
        stdWienerInfinitePi :=
  isFilteredPreBrownianReal_gluedWienerProcess.not_martingale_sq

/-- Combined domain-authentic `[Nontrivial]` witness on `ℕ → C(unitInterval, ℝ)`: exhibits a
standard pathwise-continuous filtered Brownian motion whose compensated Hermite processes of every
degree `n : ℕ` are martingales while its uncompensated square fails to be a martingale. -/
theorem exists_nontrivial_hermiteProcess_martingale_and_not_sq :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      @IsBrownianReal Ω mΩ W P ∧
      @IsFilteredPreBrownianReal Ω mΩ ℱ W P ∧
      (∀ n : ℕ, @Martingale Ω ℝ ℝ≥0 _ mΩ _ _ (hermiteProcess n W) ℱ P) ∧
      ¬ @Martingale Ω ℝ ℝ≥0 _ mΩ _ _ (fun t ω ↦ W t ω ^ 2) ℱ P :=
  ⟨ℕ → C(unitInterval, ℝ), inferInstance, inferInstance, stdWienerInfinitePi, inferInstance,
    gluedWienerNaturalFiltration, gluedWienerProcess, isBrownianReal_gluedWienerProcess,
    isFilteredPreBrownianReal_gluedWienerProcess, martingale_hermiteProcess_gluedWienerProcess,
    not_martingale_sq_gluedWienerProcess⟩

end GluedWienerWitness

end ProbabilityTheory
