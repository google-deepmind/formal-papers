module

public import PaperLib.Analysis.Calculus.SymmetricDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Real Trigonometric Series, Iterated Derivatives, Orthogonality, and Cantor–Lebesgue Theorem

This module provides the foundational real trigonometric series machinery on symmetric intervals
`[-l, l]` (`l > 0`):

1. **Real trigonometric partial sums, series, and Fourier coefficients**:
   `Fourier.trigPartialSum`, `Fourier.trigSeries`, `Fourier.fourierCosCoeff`, and
   `Fourier.fourierSinCoeff`, together with algebraic rules, smoothness (`ContDiff ℝ ∞`),
   `2 * l`-periodicity, closed-form iterated derivatives, full orthogonality integrals on
   `(-l)..l`, and uniform `ℓ¹` convergence and term-by-term Fourier coefficient recovery.
2. **Cantor–Lebesgue theorem via dominated convergence**:
   `Fourier.tendsto_zero_of_tendsto_cos_sin_Ioo` and
   `Fourier.tendsto_zero_of_tendsto_trigPartialSum_Ioo`, proving that pointwise convergence of
   `c k * cos (k * π * x / l) + d k * sin (k * π * x / l) → 0` on any nonempty open interval
   `(u, v)` forces `c k → 0` and `d k → 0`.

## Main declarations

* `Fourier.trigPartialSum`, `Fourier.trigSeries`, `Fourier.fourierCosCoeff`,
  `Fourier.fourierSinCoeff`: partial sums, shifted infinite series, and Fourier cosine/sine
  coefficients on `[-l, l]`.
* `Fourier.iteratedDeriv_cos_mul`, `Fourier.iteratedDeriv_sin_mul`,
  `Fourier.iteratedDeriv_trigPartialSum`: closed-form `n`-th derivatives.
* `Fourier.fourierCosCoeff_trigPartialSum_zero`, `Fourier.fourierCosCoeff_trigPartialSum`,
  `Fourier.fourierSinCoeff_trigPartialSum`,
  `Fourier.tendstoUniformly_trigPartialSum_of_summable`,
  `Fourier.fourierCosCoeff_trigSeries_zero`, `Fourier.fourierCosCoeff_trigSeries_succ`,
  `Fourier.fourierSinCoeff_trigSeries_succ`: orthogonality and uniform `ℓ¹` coefficient recovery.
* `Fourier.tendsto_zero_of_tendsto_cos_sin_Ioo`,
  `Fourier.tendsto_zero_of_tendsto_trigPartialSum_Ioo`: Cantor–Lebesgue theorem on `(u, v)`.

## References

* Gogi Pantsulaia, Khatuna Chargazia, Givi Giorgadze, *On a linear non-homogeneous ordinary
  differential equation of the higher order whose coefficients are real-valued simple step
  functions*, arXiv:1505.06247 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Interval Real

namespace Fourier

/-! ### 1. Real Trigonometric Modes, Partial Sums, Iterated Derivatives, and Orthogonality -/

section TrigPartialSums

/-- The `N`-th partial sum of a real trigonometric series with half-period `l` and coefficients
`(c₀, c, d)` at `x : ℝ`. -/
def trigPartialSum (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  c₀ / 2 +
    ∑ k ∈ Finset.Icc 1 N,
      (c k * Real.cos (k * π * x / l) + d k * Real.sin (k * π * x / l))

/-- Definitional formula for `Fourier.trigPartialSum`. -/
theorem trigPartialSum_def (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPartialSum l c₀ c d N x =
      c₀ / 2 +
        ∑ k ∈ Finset.Icc 1 N,
          (c k * Real.cos (k * π * x / l) + d k * Real.sin (k * π * x / l)) :=
  rfl

/-- At truncation order `N = 0`, `trigPartialSum` reduces to `c₀ / 2`. -/
@[simp, grind =]
theorem trigPartialSum_zero (l c₀ : ℝ) (c d : ℕ → ℝ) (x : ℝ) :
    trigPartialSum l c₀ c d 0 x = c₀ / 2 := by
  simp [trigPartialSum]

/-- Recurrence step for `trigPartialSum` from `N` to `N + 1`. -/
theorem trigPartialSum_succ (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPartialSum l c₀ c d (N + 1) x =
      trigPartialSum l c₀ c d N x +
        (c (N + 1) * Real.cos ((N + 1 : ℕ) * π * x / l) +
          d (N + 1) * Real.sin ((N + 1 : ℕ) * π * x / l)) := by
  rw [trigPartialSum_def, trigPartialSum_def]
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

/-- Shifted range sum expression for `trigPartialSum`. -/
theorem trigPartialSum_eq_sum_range (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPartialSum l c₀ c d N x =
      c₀ / 2 +
        ∑ k ∈ Finset.range N,
          (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
            d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [trigPartialSum_succ, ih, Finset.sum_range_succ]; ring

/-- Pointwise additivity of `trigPartialSum` in `(c₀, c, d)`. -/
theorem trigPartialSum_add (l c₀₁ c₀₂ : ℝ) (c₁ c₂ d₁ d₂ : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPartialSum l (c₀₁ + c₀₂) (fun k ↦ c₁ k + c₂ k) (fun k ↦ d₁ k + d₂ k) N x =
      trigPartialSum l c₀₁ c₁ d₁ N x + trigPartialSum l c₀₂ c₂ d₂ N x := by
  simp only [trigPartialSum_def, add_mul, Finset.sum_add_distrib]; ring

/-- Pointwise negation of `trigPartialSum` in `(c₀, c, d)`. -/
theorem trigPartialSum_neg (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPartialSum l (-c₀) (fun k ↦ -c k) (fun k ↦ -d k) N x =
      -trigPartialSum l c₀ c d N x := by
  simp only [trigPartialSum_def, neg_mul, ← neg_add, Finset.sum_neg_distrib]; ring

/-- Pointwise subtraction of `trigPartialSum` in `(c₀, c, d)`. -/
theorem trigPartialSum_sub (l c₀₁ c₀₂ : ℝ) (c₁ c₂ d₁ d₂ : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPartialSum l (c₀₁ - c₀₂) (fun k ↦ c₁ k - c₂ k) (fun k ↦ d₁ k - d₂ k) N x =
      trigPartialSum l c₀₁ c₁ d₁ N x - trigPartialSum l c₀₂ c₂ d₂ N x := by
  have h := trigPartialSum_add l c₀₁ (-c₀₂) c₁ (fun k ↦ -c₂ k) d₁ (fun k ↦ -d₂ k) N x
  rw [trigPartialSum_neg] at h
  simpa only [sub_eq_add_neg] using h

/-- Pointwise scalar multiplication of `trigPartialSum` in `(c₀, c, d)`. -/
theorem trigPartialSum_smul (l r c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPartialSum l (r * c₀) (fun k ↦ r * c k) (fun k ↦ r * d k) N x =
      r * trigPartialSum l c₀ c d N x := by
  simp only [trigPartialSum_def, mul_assoc, ← mul_add, ← Finset.mul_sum]; ring

/-- Smoothness (`ContDiff ℝ ∞`) of `x ↦ trigPartialSum l c₀ c d N x` on `ℝ`. -/
@[fun_prop]
theorem contDiff_trigPartialSum (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ trigPartialSum l c₀ c d N x) := by
  unfold trigPartialSum
  refine contDiff_const.add (ContDiff.sum fun k _ ↦ ?_)
  exact (contDiff_const.mul (Real.contDiff_cos.comp (by fun_prop))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (by fun_prop)))

/-- Continuity of `x ↦ trigPartialSum l c₀ c d N x` on `ℝ`. -/
@[fun_prop]
theorem continuous_trigPartialSum (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) :
    Continuous (fun x ↦ trigPartialSum l c₀ c d N x) :=
  (contDiff_trigPartialSum l c₀ c d N).continuous

/-- `2 * l`-periodicity of `trigPartialSum l c₀ c d N` whenever `l ≠ 0`. -/
theorem periodic_trigPartialSum {l : ℝ} (hl : l ≠ 0) (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) :
    Function.Periodic (trigPartialSum l c₀ c d N) (2 * l) := by
  intro x
  simp only [trigPartialSum_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (k : ℝ) * π * (x + 2 * l) / l = (k : ℝ) * π * x / l + k * (2 * π) := by
    field_simp [hl]
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma iteratedDeriv_cos_and_sin (n : ℕ) :
    (∀ θ : ℝ, iteratedDeriv n Real.cos θ = Real.cos (θ + n * (π / 2))) ∧
      (∀ θ : ℝ, iteratedDeriv n Real.sin θ = Real.sin (θ + n * (π / 2))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
    · rw [iteratedDeriv_succ', show deriv Real.cos = fun t ↦ -Real.sin t from by
          ext t; exact Real.deriv_cos,
        iteratedDeriv_fun_neg, ih.2]
      have hshift : θ + ((n + 1 : ℕ) : ℝ) * (π / 2) = (θ + n * (π / 2)) + π / 2 := by
        push_cast; ring
      rw [hshift, Real.cos_add_pi_div_two]
    · rw [iteratedDeriv_succ', Real.deriv_sin, ih.1]
      have hshift : θ + ((n + 1 : ℕ) : ℝ) * (π / 2) = (θ + n * (π / 2)) + π / 2 := by
        push_cast; ring
      rw [hshift, Real.sin_add_pi_div_two]

/-- Closed-form `n`-th derivative of `x ↦ Real.cos (a * x)`. -/
theorem iteratedDeriv_cos_mul (a : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.cos (a * t)) x =
      a ^ n * Real.cos (a * x + n * (π / 2)) := by
  have hcomp := congrFun (iteratedDeriv_comp_const_mul (n := n) Real.contDiff_cos a) x
  rw [hcomp, (iteratedDeriv_cos_and_sin n).1 (a * x)]

/-- Closed-form `n`-th derivative of `x ↦ Real.sin (a * x)`. -/
theorem iteratedDeriv_sin_mul (a : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.sin (a * t)) x =
      a ^ n * Real.sin (a * x + n * (π / 2)) := by
  have hcomp := congrFun (iteratedDeriv_comp_const_mul (n := n) Real.contDiff_sin a) x
  rw [hcomp, (iteratedDeriv_cos_and_sin n).2 (a * x)]

/-- Even-order (`2 * m`) derivative of `x ↦ Real.cos (a * x)`. -/
theorem iteratedDeriv_two_mul_cos_mul (a : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv (2 * m) (fun t : ℝ ↦ Real.cos (a * t)) x =
      (-1 : ℝ) ^ m * a ^ (2 * m) * Real.cos (a * x) := by
  rw [iteratedDeriv_cos_mul]
  have harg : a * x + ((2 * m : ℕ) : ℝ) * (π / 2) = a * x + (m : ℤ) * π := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_pi, zpow_natCast]; ring

/-- Odd-order (`2 * m + 1`) derivative of `x ↦ Real.cos (a * x)`. -/
theorem iteratedDeriv_two_mul_add_one_cos_mul (a : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv (2 * m + 1) (fun t : ℝ ↦ Real.cos (a * t)) x =
      (-1 : ℝ) ^ (m + 1) * a ^ (2 * m + 1) * Real.sin (a * x) := by
  rw [iteratedDeriv_cos_mul]
  have harg : a * x + ((2 * m + 1 : ℕ) : ℝ) * (π / 2) = (a * x + π / 2) + (m : ℤ) * π := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, zpow_natCast, pow_succ]; ring

/-- Even-order (`2 * m`) derivative of `x ↦ Real.sin (a * x)`. -/
theorem iteratedDeriv_two_mul_sin_mul (a : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv (2 * m) (fun t : ℝ ↦ Real.sin (a * t)) x =
      (-1 : ℝ) ^ m * a ^ (2 * m) * Real.sin (a * x) := by
  rw [iteratedDeriv_sin_mul]
  have harg : a * x + ((2 * m : ℕ) : ℝ) * (π / 2) = a * x + (m : ℤ) * π := by
    push_cast; ring
  rw [harg, Real.sin_add_int_mul_pi, zpow_natCast]; ring

/-- Odd-order (`2 * m + 1`) derivative of `x ↦ Real.sin (a * x)`. -/
theorem iteratedDeriv_two_mul_add_one_sin_mul (a : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv (2 * m + 1) (fun t : ℝ ↦ Real.sin (a * t)) x =
      (-1 : ℝ) ^ m * a ^ (2 * m + 1) * Real.cos (a * x) := by
  rw [iteratedDeriv_sin_mul]
  have harg : a * x + ((2 * m + 1 : ℕ) : ℝ) * (π / 2) = (a * x + π / 2) + (m : ℤ) * π := by
    push_cast; ring
  rw [harg, Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two, zpow_natCast]; ring

/-- Closed-form `n`-th derivative (`n ≥ 1`) of `x ↦ trigPartialSum l c₀ c d N x`. -/
theorem iteratedDeriv_trigPartialSum (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    iteratedDeriv n (fun t ↦ trigPartialSum l c₀ c d N t) x =
      ∑ k ∈ Finset.Icc 1 N,
        ((k : ℝ) * π / l) ^ n *
          (c k * Real.cos ((k : ℝ) * π * x / l + n * (π / 2)) +
            d k * Real.sin ((k : ℝ) * π * x / l + n * (π / 2))) := by
  have hfun : (fun t ↦ trigPartialSum l c₀ c d N t) =
      fun t ↦ c₀ / 2 +
        ∑ k ∈ Finset.Icc 1 N,
          (c k * Real.cos ((k * π / l) * t) + d k * Real.sin ((k * π / l) * t)) := by
    ext t; simp only [trigPartialSum_def]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring_nf
  have hsum_cd :
      ContDiff ℝ n
        (fun t ↦ ∑ k ∈ Finset.Icc 1 N,
          (c k * Real.cos ((k * π / l) * t) + d k * Real.sin ((k * π / l) * t))) :=
    ContDiff.sum fun k _ ↦ by fun_prop
  rw [hfun, iteratedDeriv_fun_add contDiffAt_const hsum_cd.contDiffAt]
  have hc0 : iteratedDeriv n (fun _ : ℝ ↦ c₀ / 2) x = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [iteratedDeriv_succ']
    have hz : deriv (fun _ : ℝ ↦ c₀ / 2) = fun _ ↦ 0 := by ext s; simp
    rw [hz]
    simp
  rw [hc0, zero_add, iteratedDeriv_fun_sum (fun k _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm :
      iteratedDeriv n (fun t ↦ c k * Real.cos ((k * π / l) * t) + d k * Real.sin ((k * π / l) * t))
        x =
        c k * iteratedDeriv n (fun t ↦ Real.cos ((k * π / l) * t)) x +
          d k * iteratedDeriv n (fun t ↦ Real.sin ((k * π / l) * t)) x := by
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  rw [hterm, iteratedDeriv_cos_mul, iteratedDeriv_sin_mul,
    show (k : ℝ) * π / l * x = (k : ℝ) * π * x / l from by ring]
  ring

/-- The `k`-th real Fourier cosine coefficient of `f` on `[-l, l]`:
`(1 / l) * ∫ x in (-l)..l, f x * Real.cos (k * π * x / l)`. -/
def fourierCosCoeff (l : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / l) * ∫ x in (-l)..l, f x * Real.cos (k * π * x / l)

/-- The `k`-th real Fourier sine coefficient of `f` on `[-l, l]`:
`(1 / l) * ∫ x in (-l)..l, f x * Real.sin (k * π * x / l)`. -/
def fourierSinCoeff (l : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / l) * ∫ x in (-l)..l, f x * Real.sin (k * π * x / l)

/-- Definitional formula for `Fourier.fourierCosCoeff`. -/
theorem fourierCosCoeff_def (l : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    fourierCosCoeff l f k = (1 / l) * ∫ x in (-l)..l, f x * Real.cos (k * π * x / l) :=
  rfl

/-- Definitional formula for `Fourier.fourierSinCoeff`. -/
theorem fourierSinCoeff_def (l : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    fourierSinCoeff l f k = (1 / l) * ∫ x in (-l)..l, f x * Real.sin (k * π * x / l) :=
  rfl

/-- At `k = 0`, `fourierSinCoeff` vanishes identically. -/
@[simp, grind =]
theorem fourierSinCoeff_zero (l : ℝ) (f : ℝ → ℝ) : fourierSinCoeff l f 0 = 0 := by
  simp [fourierSinCoeff]

/-- At `k = 0`, `fourierCosCoeff` reduces to `(1 / l) * ∫ x in (-l)..l, f x`. -/
@[simp, grind =]
theorem fourierCosCoeff_zero (l : ℝ) (f : ℝ → ℝ) :
    fourierCosCoeff l f 0 = (1 / l) * ∫ x in (-l)..l, f x := by
  simp [fourierCosCoeff]

/-- Integral of `Real.cos (m * π * x / l)` over `(-l)..l` for nonzero `m : ℤ`. -/
theorem integral_cos_int_mul_pi_div {l : ℝ} (hl : l ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (-l)..l, Real.cos (m * π * x / l) = 0 := by
  let a : ℝ := (m : ℝ) * π / l
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero) hl
  rw [show (fun x : ℝ ↦ Real.cos (m * π * x / l)) = fun x ↦ Real.cos (a * x) from by
    ext x; dsimp [a]; ring_nf]
  have hsub := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) ha (a := -l) (b := l)
  rw [integral_cos, show a * l = m * π from by dsimp [a]; field_simp [hl],
    show a * (-l) = -(m * π) from by dsimp [a]; field_simp [hl],
    Real.sin_neg, Real.sin_int_mul_pi, neg_zero, sub_zero, smul_zero] at hsub
  exact hsub

/-- Integral of `Real.sin (m * π * x / l)` over `(-l)..l` for `m : ℤ`. -/
theorem integral_sin_int_mul_pi_div {l : ℝ} (hl : l ≠ 0) (m : ℤ) :
    ∫ x in (-l)..l, Real.sin (m * π * x / l) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  let a : ℝ := (m : ℝ) * π / l
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero) hl
  rw [show (fun x : ℝ ↦ Real.sin (m * π * x / l)) = fun x ↦ Real.sin (a * x) from by
    ext x; dsimp [a]; ring_nf]
  have hsub := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u) ha (a := -l) (b := l)
  rw [integral_sin, show a * l = m * π from by dsimp [a]; field_simp [hl],
    show a * (-l) = -(m * π) from by dsimp [a]; field_simp [hl],
    Real.cos_neg, sub_self, smul_zero] at hsub
  exact hsub

/-- Orthogonality of cosine modes on `(-l)..l` for `l ≠ 0`. -/
theorem integral_cos_mul_cos_Icc {l : ℝ} (hl : l ≠ 0) (j k : ℕ) :
    ∫ x in (-l)..l, Real.cos (j * π * x / l) * Real.cos (k * π * x / l) =
      if j = k then (if k = 0 then 2 * l else l) else 0 := by
  have hprod (x : ℝ) :
      Real.cos (j * π * x / l) * Real.cos (k * π * x / l) =
        (Real.cos (((j : ℤ) - k : ℤ) * π * x / l) +
          Real.cos (((j : ℤ) + k : ℤ) * π * x / l)) / 2 := by
    have ha : (((j : ℤ) + k : ℤ) : ℝ) * π * x / l = j * π * x / l + k * π * x / l := by
      push_cast; ring
    have hs : (((j : ℤ) - k : ℤ) : ℝ) * π * x / l = j * π * x / l - k * π * x / l := by
      push_cast; ring
    rw [ha, hs, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hprod, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rcases eq_or_ne j k with rfl | hjk
  · rcases eq_or_ne j 0 with rfl | hj
    · simp; ring
    · have h0 : (j : ℤ) - j = 0 := sub_self _
      have h2 : (j : ℤ) + j ≠ 0 := by omega
      rw [h0, integral_cos_int_mul_pi_div hl h2]
      simp [hj]
  · have hsub : (j : ℤ) - k ≠ 0 := by omega
    have hadd : (j : ℤ) + k ≠ 0 := by omega
    rw [integral_cos_int_mul_pi_div hl hsub, integral_cos_int_mul_pi_div hl hadd]
    simp [hjk]

/-- Orthogonality of sine modes on `(-l)..l` for `l ≠ 0`. -/
theorem integral_sin_mul_sin_Icc {l : ℝ} (hl : l ≠ 0) (j k : ℕ) :
    ∫ x in (-l)..l, Real.sin (j * π * x / l) * Real.sin (k * π * x / l) =
      if j = k then (if k = 0 then 0 else l) else 0 := by
  have hprod (x : ℝ) :
      Real.sin (j * π * x / l) * Real.sin (k * π * x / l) =
        (Real.cos (((j : ℤ) - k : ℤ) * π * x / l) -
          Real.cos (((j : ℤ) + k : ℤ) * π * x / l)) / 2 := by
    have ha : (((j : ℤ) + k : ℤ) : ℝ) * π * x / l = j * π * x / l + k * π * x / l := by
      push_cast; ring
    have hs : (((j : ℤ) - k : ℤ) : ℝ) * π * x / l = j * π * x / l - k * π * x / l := by
      push_cast; ring
    rw [ha, hs, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hprod, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rcases eq_or_ne j k with rfl | hjk
  · rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have h0 : (j : ℤ) - j = 0 := sub_self _
      have h2 : (j : ℤ) + j ≠ 0 := by omega
      rw [h0, integral_cos_int_mul_pi_div hl h2]
      simp [hj]
  · have hsub : (j : ℤ) - k ≠ 0 := by omega
    have hadd : (j : ℤ) + k ≠ 0 := by omega
    rw [integral_cos_int_mul_pi_div hl hsub, integral_cos_int_mul_pi_div hl hadd]
    simp [hjk]

/-- Mutual orthogonality of cosine and sine modes on `(-l)..l` for `l ≠ 0`. -/
theorem integral_cos_mul_sin_Icc {l : ℝ} (hl : l ≠ 0) (j k : ℕ) :
    ∫ x in (-l)..l, Real.cos (j * π * x / l) * Real.sin (k * π * x / l) = 0 := by
  have hprod (x : ℝ) :
      Real.cos (j * π * x / l) * Real.sin (k * π * x / l) =
        (Real.sin (((j : ℤ) + k : ℤ) * π * x / l) -
          Real.sin (((j : ℤ) - k : ℤ) * π * x / l)) / 2 := by
    have ha : (((j : ℤ) + k : ℤ) : ℝ) * π * x / l = j * π * x / l + k * π * x / l := by
      push_cast; ring
    have hs : (((j : ℤ) - k : ℤ) : ℝ) * π * x / l = j * π * x / l - k * π * x / l := by
      push_cast; ring
    rw [ha, hs, Real.sin_add, Real.sin_sub]; ring
  simp_rw [hprod, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_int_mul_pi_div hl, integral_sin_int_mul_pi_div hl]
  simp

private lemma fourierCosCoeff_trigPartialSum_eq {l : ℝ} (hl : 0 < l) (c₀ : ℝ) (c d : ℕ → ℝ)
    (N k : ℕ) :
    fourierCosCoeff l (trigPartialSum l c₀ c d N) k =
      if k = 0 then c₀ else if k ≤ N then c k else 0 := by
  rw [fourierCosCoeff_def]
  have hfn :
      (fun x : ℝ ↦ trigPartialSum l c₀ c d N x * Real.cos (k * π * x / l)) =
        fun x : ℝ ↦ (c₀ / 2) * (Real.cos ((0 : ℕ) * π * x / l) * Real.cos (k * π * x / l)) +
          ∑ j ∈ Finset.Icc 1 N,
            (c j * (Real.cos (j * π * x / l) * Real.cos (k * π * x / l)) +
              d j * (Real.sin (j * π * x / l) * Real.cos (k * π * x / l))) := by
    ext x
    simp only [trigPartialSum_def, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, one_mul,
      add_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hij (j : ℕ) : IntervalIntegrable
      (fun x : ℝ ↦ c j * (Real.cos (j * π * x / l) * Real.cos (k * π * x / l)) +
        d j * (Real.sin (j * π * x / l) * Real.cos (k * π * x / l))) volume (-l) l :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi_sum : IntervalIntegrable
      (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 N,
        (c j * (Real.cos (j * π * x / l) * Real.cos (k * π * x / l)) +
          d j * (Real.sin (j * π * x / l) * Real.cos (k * π * x / l)))) volume (-l) l := by
    rw [show (fun x ↦ ∑ j ∈ Finset.Icc 1 N, _) = ∑ j ∈ Finset.Icc 1 N, fun x ↦
      c j * (Real.cos (j * π * x / l) * Real.cos (k * π * x / l)) +
        d j * (Real.sin (j * π * x / l) * Real.cos (k * π * x / l)) from by ext x; simp]
    exact IntervalIntegrable.sum _ fun j _ ↦ hij j
  rw [hfn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) hi_sum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ ↦ hij j),
    integral_cos_mul_cos_Icc hl.ne' 0 k]
  have hsum :
      (∑ j ∈ Finset.Icc 1 N,
          ∫ x in (-l)..l,
            (c j * (Real.cos (j * π * x / l) * Real.cos (k * π * x / l)) +
              d j * (Real.sin (j * π * x / l) * Real.cos (k * π * x / l)))) =
        ∑ j ∈ Finset.Icc 1 N, (if j = k then c j * l else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hj).1
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_Icc hl.ne' j k,
      show ∫ x in (-l)..l, Real.sin (j * π * x / l) * Real.cos (k * π * x / l) = 0 from by
        simpa only [mul_comm (Real.sin _)] using integral_cos_mul_sin_Icc hl.ne' k j,
      mul_zero, add_zero]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_right hj0, ite_eq_left rfl]
    · rw [ite_eq_right hjk, ite_eq_right hjk]
      ring
  rw [hsum, Finset.sum_ite_eq']
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Finset.mem_Icc, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte,
      add_zero]
    field_simp [hl.ne']
  · rw [ite_eq_right hk.symm, ite_eq_right hk]
    by_cases hkN : k ≤ N
    · have hkmem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk, hkN⟩
      rw [ite_eq_left hkmem, ite_eq_left hkN]
      field_simp [hl.ne']; ring
    · have hkmem : k ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc, hkN]
      rw [ite_eq_right hkmem, ite_eq_right hkN]
      ring

/-- At `k = 0`, the real Fourier cosine coefficient of `trigPartialSum l c₀ c d N` is `c₀`. -/
theorem fourierCosCoeff_trigPartialSum_zero {l : ℝ} (hl : 0 < l) (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) :
    fourierCosCoeff l (trigPartialSum l c₀ c d N) 0 = c₀ := by
  simp [fourierCosCoeff_trigPartialSum_eq hl]

/-- For `1 ≤ k ≤ N`, `fourierCosCoeff l (trigPartialSum l c₀ c d N) k = c k`. -/
theorem fourierCosCoeff_trigPartialSum {l : ℝ} (hl : 0 < l) (c₀ : ℝ) (c d : ℕ → ℝ) {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    fourierCosCoeff l (trigPartialSum l c₀ c d N) k = c k := by
  rw [fourierCosCoeff_trigPartialSum_eq hl, ite_eq_right (Nat.ne_of_gt hk1), ite_eq_left hkN]

/-- For `k > N`, `fourierCosCoeff l (trigPartialSum l c₀ c d N) k = 0`. -/
theorem fourierCosCoeff_trigPartialSum_of_gt {l : ℝ} (hl : 0 < l) (c₀ : ℝ) (c d : ℕ → ℝ) {N k : ℕ}
    (hk : N < k) :
    fourierCosCoeff l (trigPartialSum l c₀ c d N) k = 0 := by
  rw [fourierCosCoeff_trigPartialSum_eq hl, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma fourierSinCoeff_trigPartialSum_eq {l : ℝ} (hl : 0 < l) (c₀ : ℝ) (c d : ℕ → ℝ)
    (N k : ℕ) :
    fourierSinCoeff l (trigPartialSum l c₀ c d N) k = if 1 ≤ k ∧ k ≤ N then d k else 0 := by
  rw [fourierSinCoeff_def]
  have hfn :
      (fun x : ℝ ↦ trigPartialSum l c₀ c d N x * Real.sin (k * π * x / l)) =
        fun x : ℝ ↦ (c₀ / 2) * (Real.cos ((0 : ℕ) * π * x / l) * Real.sin (k * π * x / l)) +
          ∑ j ∈ Finset.Icc 1 N,
            (c j * (Real.cos (j * π * x / l) * Real.sin (k * π * x / l)) +
              d j * (Real.sin (j * π * x / l) * Real.sin (k * π * x / l))) := by
    ext x
    simp only [trigPartialSum_def, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, one_mul,
      add_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hij (j : ℕ) : IntervalIntegrable
      (fun x : ℝ ↦ c j * (Real.cos (j * π * x / l) * Real.sin (k * π * x / l)) +
        d j * (Real.sin (j * π * x / l) * Real.sin (k * π * x / l))) volume (-l) l :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi_sum : IntervalIntegrable
      (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 N,
        (c j * (Real.cos (j * π * x / l) * Real.sin (k * π * x / l)) +
          d j * (Real.sin (j * π * x / l) * Real.sin (k * π * x / l)))) volume (-l) l := by
    rw [show (fun x ↦ ∑ j ∈ Finset.Icc 1 N, _) = ∑ j ∈ Finset.Icc 1 N, fun x ↦
      c j * (Real.cos (j * π * x / l) * Real.sin (k * π * x / l)) +
        d j * (Real.sin (j * π * x / l) * Real.sin (k * π * x / l)) from by ext x; simp]
    exact IntervalIntegrable.sum _ fun j _ ↦ hij j
  rw [hfn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) hi_sum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ ↦ hij j),
    integral_cos_mul_sin_Icc hl.ne' 0 k, mul_zero, zero_add]
  have hsum :
      (∑ j ∈ Finset.Icc 1 N,
          ∫ x in (-l)..l,
            (c j * (Real.cos (j * π * x / l) * Real.sin (k * π * x / l)) +
              d j * (Real.sin (j * π * x / l) * Real.sin (k * π * x / l)))) =
        ∑ j ∈ Finset.Icc 1 N, (if j = k then d j * l else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hj).1
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_sin_Icc hl.ne' j k, mul_zero, zero_add,
      integral_sin_mul_sin_Icc hl.ne' j k]
    by_cases hjk : j = k
    · subst hjk; simp [hj0]
    · rw [ite_eq_right hjk, ite_eq_right hjk]; ring
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_Icc]
  by_cases hk : 1 ≤ k ∧ k ≤ N
  · rw [ite_eq_left hk, ite_eq_left hk]; field_simp [hl.ne']
  · rw [ite_eq_right hk, ite_eq_right hk]; ring

/-- For `1 ≤ k ≤ N`, `fourierSinCoeff l (trigPartialSum l c₀ c d N) k = d k`. -/
theorem fourierSinCoeff_trigPartialSum {l : ℝ} (hl : 0 < l) (c₀ : ℝ) (c d : ℕ → ℝ) {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    fourierSinCoeff l (trigPartialSum l c₀ c d N) k = d k := by
  rw [fourierSinCoeff_trigPartialSum_eq hl, ite_eq_left ⟨hk1, hkN⟩]

/-- For `k > N`, `fourierSinCoeff l (trigPartialSum l c₀ c d N) k = 0`. -/
theorem fourierSinCoeff_trigPartialSum_of_gt {l : ℝ} (hl : 0 < l) (c₀ : ℝ) (c d : ℕ → ℝ) {N k : ℕ}
    (hk : N < k) :
    fourierSinCoeff l (trigPartialSum l c₀ c d N) k = 0 := by
  rw [fourierSinCoeff_trigPartialSum_eq hl, ite_eq_right (by omega)]

/-- The real trigonometric series `c₀ / 2 + ∑' k, (c (k + 1) cos(...) + d (k + 1) sin(...))`. -/
def trigSeries (l c₀ : ℝ) (c d : ℕ → ℝ) (x : ℝ) : ℝ :=
  c₀ / 2 +
    ∑' k : ℕ,
      (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
        d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l))

/-- Definitional formula for `Fourier.trigSeries`. -/
theorem trigSeries_def (l c₀ : ℝ) (c d : ℕ → ℝ) (x : ℝ) :
    trigSeries l c₀ c d x =
      c₀ / 2 +
        ∑' k : ℕ,
          (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
            d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)) :=
  rfl

/-- Pointwise bound on the `(k + 1)`-th trigonometric series summand by `|c (k + 1)| + |d (k + 1)|`.
-/
theorem norm_trigTerm_le (l : ℝ) (c d : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    ‖c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
        d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)‖ ≤ |c (k + 1)| + |d (k + 1)| := by
  rw [Real.norm_eq_abs]
  calc
    |c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
        d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)|
      ≤ |c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l)| +
          |d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)| := abs_add_le _ _
    _ = |c (k + 1)| * |Real.cos ((k + 1 : ℕ) * π * x / l)| +
          |d (k + 1)| * |Real.sin ((k + 1 : ℕ) * π * x / l)| := by rw [abs_mul, abs_mul]
    _ ≤ |c (k + 1)| * 1 + |d (k + 1)| * 1 := by
        gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
    _ = |c (k + 1)| + |d (k + 1)| := by ring

/-- Under `ℓ¹` summability, `trigPartialSum l c₀ c d N` converges uniformly on `ℝ` to
`trigSeries l c₀ c d`. -/
theorem tendstoUniformly_trigPartialSum_of_summable (l c₀ : ℝ) {c d : ℕ → ℝ}
    (hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|) :
    TendstoUniformly (fun N x ↦ trigPartialSum l c₀ c d N x) (trigSeries l c₀ c d) atTop := by
  have ht := tendstoUniformly_tsum_nat hsum (norm_trigTerm_le l c d)
  rw [Metric.tendstoUniformly_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with N hN x
  rw [trigPartialSum_eq_sum_range, trigSeries_def]
  simpa only [Real.dist_eq, add_sub_add_left_eq_sub] using hN x

/-- Under `ℓ¹` summability, `trigSeries l c₀ c d` is continuous on `ℝ`. -/
theorem continuous_trigSeries_of_summable (l c₀ : ℝ) {c d : ℕ → ℝ}
    (hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|) :
    Continuous (trigSeries l c₀ c d) :=
  (tendstoUniformly_trigPartialSum_of_summable l c₀ hsum).continuous
    (Frequently.of_forall fun N ↦ continuous_trigPartialSum l c₀ c d N)

/-- For `l ≠ 0`, `trigSeries l c₀ c d` is `2 * l`-periodic on `ℝ`. -/
theorem periodic_trigSeries {l : ℝ} (hl : l ≠ 0) (c₀ : ℝ) (c d : ℕ → ℝ) :
    Function.Periodic (trigSeries l c₀ c d) (2 * l) := by
  intro x
  simp only [trigSeries_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have harg : ((k + 1 : ℕ) : ℝ) * π * (x + 2 * l) / l =
      ((k + 1 : ℕ) : ℝ) * π * x / l + (k + 1 : ℕ) * (2 * π) := by
    field_simp [hl]
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma tendsto_fourierCoeff_trigPartialSum_aux (l c₀ : ℝ) {c d : ℕ → ℝ}
    (hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|)
    (m : ℝ → ℝ) (hm_cont : Continuous m) (hm_le : ∀ x : ℝ, |m x| ≤ 1) :
    Tendsto (fun N ↦ (1 / l) * ∫ x in (-l)..l, trigPartialSum l c₀ c d N x * m x) atTop
      (𝓝 ((1 / l) * ∫ x in (-l)..l, trigSeries l c₀ c d x * m x)) := by
  have hu := tendstoUniformly_trigPartialSum_of_summable l c₀ hsum
  have hcont : Continuous (trigSeries l c₀ c d) := continuous_trigSeries_of_summable l c₀ hsum
  obtain ⟨M, hM⟩ := isCompact_uIcc.bddAbove_image hcont.norm.continuousOn
  have hbound : ∀ᶠ N in atTop, ∀ᵐ x ∂volume, x ∈ Ι (-l) l →
      ‖trigPartialSum l c₀ c d N x * m x‖ ≤ M + 1 := by
    rw [Metric.tendstoUniformly_iff] at hu
    filter_upwards [hu 1 zero_lt_one] with N hN
    filter_upwards with x hx
    have h1 : |trigSeries l c₀ c d x| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩
    have h2 := Real.dist_eq (trigSeries l c₀ c d x) (trigPartialSum l c₀ c d N x) ▸ hN x
    rw [abs_lt] at h2
    rw [abs_le] at h1
    have h3 : ‖trigPartialSum l c₀ c d N x‖ ≤ M + 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h1.1, h2.1, h2.2], by linarith [h1.2, h2.1, h2.2]⟩
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hm_le x) (norm_nonneg _)).trans
      (by simpa using h3)
  have hint :
      Tendsto (fun N ↦ ∫ x in (-l)..l, trigPartialSum l c₀ c d N x * m x) atTop
        (𝓝 (∫ x in (-l)..l, trigSeries l c₀ c d x * m x)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ M + 1)
      (Eventually.of_forall fun N ↦
        ((continuous_trigPartialSum l c₀ c d N).mul hm_cont).aestronglyMeasurable)
      hbound intervalIntegrable_const
      (Eventually.of_forall fun x _ ↦ (hu.tendsto_at x).mul tendsto_const_nhds)
  exact hint.const_mul (1 / l)

/-- Under `ℓ¹` summability, `fourierCosCoeff l (trigSeries l c₀ c d) 0 = c₀`. -/
theorem fourierCosCoeff_trigSeries_zero {l : ℝ} (hl : 0 < l) (c₀ : ℝ) {c d : ℕ → ℝ}
    (hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|) :
    fourierCosCoeff l (trigSeries l c₀ c d) 0 = c₀ := by
  have ht := tendsto_fourierCoeff_trigPartialSum_aux l c₀ hsum
    (fun x ↦ Real.cos ((0 : ℕ) * π * x / l)) (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _)
  have hev : (fun N ↦ (1 / l) * ∫ x in (-l)..l,
      trigPartialSum l c₀ c d N x * Real.cos ((0 : ℕ) * π * x / l)) = fun _ ↦ c₀ := by
    ext N; exact fourierCosCoeff_trigPartialSum_zero hl c₀ c d N
  rw [hev] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Under `ℓ¹` summability, `fourierCosCoeff l (trigSeries l c₀ c d) (k + 1) = c (k + 1)`. -/
theorem fourierCosCoeff_trigSeries_succ {l : ℝ} (hl : 0 < l) (c₀ : ℝ) {c d : ℕ → ℝ}
    (hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|) (k : ℕ) :
    fourierCosCoeff l (trigSeries l c₀ c d) (k + 1) = c (k + 1) := by
  have ht := tendsto_fourierCoeff_trigPartialSum_aux l c₀ hsum
    (fun x ↦ Real.cos ((k + 1 : ℕ) * π * x / l)) (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _)
  have hev :
      (fun N ↦ (1 / l) * ∫ x in (-l)..l,
          trigPartialSum l c₀ c d N x * Real.cos ((k + 1 : ℕ) * π * x / l)) =ᶠ[atTop]
        fun _ ↦ c (k + 1) := by
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    exact fourierCosCoeff_trigPartialSum hl c₀ c d (by omega) hN
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)

/-- Under `ℓ¹` summability, `fourierSinCoeff l (trigSeries l c₀ c d) (k + 1) = d (k + 1)`. -/
theorem fourierSinCoeff_trigSeries_succ {l : ℝ} (hl : 0 < l) (c₀ : ℝ) {c d : ℕ → ℝ}
    (hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|) (k : ℕ) :
    fourierSinCoeff l (trigSeries l c₀ c d) (k + 1) = d (k + 1) := by
  have ht := tendsto_fourierCoeff_trigPartialSum_aux l c₀ hsum
    (fun x ↦ Real.sin ((k + 1 : ℕ) * π * x / l)) (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _)
  have hev :
      (fun N ↦ (1 / l) * ∫ x in (-l)..l,
          trigPartialSum l c₀ c d N x * Real.sin ((k + 1 : ℕ) * π * x / l)) =ᶠ[atTop]
        fun _ ↦ d (k + 1) := by
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    exact fourierSinCoeff_trigPartialSum hl c₀ c d (by omega) hN
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)

end TrigPartialSums

/-! ### 2. Cantor–Lebesgue Theorem via Dominated Convergence -/

section CantorLebesgue

private lemma abs_integral_cos_mul_le {a u v : ℝ} (ha : 0 < a) :
    |∫ x in u..v, Real.cos (a * x)| ≤ 2 / a := by
  have hsub := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) ha.ne' (a := u) (b := v)
  rw [integral_cos, smul_eq_mul, inv_mul_eq_div] at hsub
  rw [hsub, abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (a * v), Real.abs_sin_le_one (a * u)]))
    ha.le

private lemma abs_integral_sin_mul_le {a u v : ℝ} (ha : 0 < a) :
    |∫ x in u..v, Real.sin (a * x)| ≤ 2 / a := by
  have hsub := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t) ha.ne' (a := u) (b := v)
  rw [integral_sin, smul_eq_mul, inv_mul_eq_div] at hsub
  rw [hsub, abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (a * u), Real.abs_cos_le_one (a * v)]))
    ha.le

/-- **Cantor–Lebesgue Theorem** on an arbitrary nonempty open interval `(u, v)` (`u < v`, `l > 0`):
if `c k * Real.cos (k * π * x / l) + d k * Real.sin (k * π * x / l) → 0` for every
`x ∈ Set.Ioo u v`, then `c k → 0` and `d k → 0`. -/
theorem tendsto_zero_of_tendsto_cos_sin_Ioo {l u v : ℝ} (hl : 0 < l) (huv : u < v)
    {c d : ℕ → ℝ}
    (htend : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun k : ℕ ↦ c k * Real.cos (k * π * x / l) + d k * Real.sin (k * π * x / l))
        atTop (𝓝 0)) :
    Tendsto c atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun k ↦ Real.sqrt (c k ^ 2 + d k ^ 2)
  have hr_ge : ∀ k : ℕ, |c k| ≤ r k ∧ |d k| ≤ r k := fun k ↦ ⟨by
    calc |c k| = Real.sqrt (c k ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ r k := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)), by
    calc |d k| = Real.sqrt (d k ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ r k := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))⟩
  suffices hr0 : Tendsto r atTop (𝓝 0) by
    exact ⟨(tendsto_zero_iff_norm_tendsto_zero).mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hr_ge k).1) hr0),
      (tendsto_zero_iff_norm_tendsto_zero).mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hr_ge k).2) hr0)⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ k > N, ε ≤ r k := fun N ↦ by
    obtain ⟨k, hkN, hkε⟩ := hfreq (N + 1)
    refine ⟨k, by omega, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hkε
    exact hkε
  obtain ⟨φ₀, hφ₀_mono, hφ₀_eps⟩ := Nat.exists_strictMono_subsequence hfreq'
  let φ : ℕ → ℕ := fun j ↦ φ₀ (j + 1)
  have hφ_mono : StrictMono φ := fun a b hab ↦ hφ₀_mono (Nat.add_lt_add_right hab 1)
  have hφ_pos : ∀ j : ℕ, 0 < φ j :=
    fun j ↦ lt_of_le_of_lt (Nat.zero_le _) (hφ₀_mono (Nat.succ_pos j))
  have hφ_eps : ∀ j : ℕ, ε ≤ r (φ j) := fun j ↦ hφ₀_eps (j + 1)
  let w : ℕ → ℝ → ℝ := fun j x ↦
    (c (φ j) * Real.cos (φ j * π * x / l) + d (φ j) * Real.sin (φ j * π * x / l)) / r (φ j)
  have hw_bound : ∀ j : ℕ, ∀ x : ℝ, (w j x) ^ 2 ≤ 1 := fun j x ↦ by
    have hrpos : 0 < r (φ j) := lt_of_lt_of_le hε (hφ_eps j)
    have hsq : r (φ j) ^ 2 = c (φ j) ^ 2 + d (φ j) ^ 2 := Real.sq_sqrt (by positivity)
    have hid :
        (c (φ j) ^ 2 + d (φ j) ^ 2) *
            (Real.cos (φ j * π * x / l) ^ 2 + Real.sin (φ j * π * x / l) ^ 2) -
          (c (φ j) * Real.cos (φ j * π * x / l) + d (φ j) * Real.sin (φ j * π * x / l)) ^ 2 =
        (c (φ j) * Real.sin (φ j * π * x / l) - d (φ j) * Real.cos (φ j * π * x / l)) ^ 2 := by
      ring
    have hnonneg : 0 ≤
        (c (φ j) * Real.sin (φ j * π * x / l) - d (φ j) * Real.cos (φ j * π * x / l)) ^ 2 :=
      sq_nonneg _
    rw [Real.cos_sq_add_sin_sq, mul_one] at hid
    rw [div_pow]
    exact (div_le_one (sq_pos_of_pos hrpos)).mpr (by linarith)
  let u' : ℝ := (2 * u + v) / 3
  let v' : ℝ := (u + 2 * v) / 3
  have hu'v' : u' < v' := by dsimp [u', v']; linarith
  have hsub_Icc : Set.uIcc u' v' ⊆ Set.Ioo u v := by
    rw [Set.uIcc_of_le hu'v'.le]
    intro x hx; dsimp [u', v'] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlim_int : Tendsto (fun j : ℕ ↦ ∫ x in u'..v', (w j x) ^ 2) atTop (𝓝 0) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (1 : ℝ)) (F := fun j x ↦ (w j x) ^ 2) (f := fun _ ↦ (0 : ℝ))
      ?_ ?_ intervalIntegrable_const ?_
      |>.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans (by simp)
    · exact Eventually.of_forall fun j ↦
        (((continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).add
          (continuous_const.mul (Real.continuous_sin.comp (by fun_prop)))).div_const
            _).pow 2 |>.aestronglyMeasurable
    · refine Eventually.of_forall fun j ↦ Eventually.of_forall fun x _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hw_bound j x
    · refine Eventually.of_forall fun x hx ↦ ?_
      have hnum :
          Tendsto (fun j : ℕ ↦
            c (φ j) * Real.cos (φ j * π * x / l) + d (φ j) * Real.sin (φ j * π * x / l))
            atTop (𝓝 0) :=
        (htend x (hsub_Icc (Set.Ioc_subset_Icc_self hx))).comp hφ_mono.tendsto_atTop
      have hw0 : Tendsto (fun j : ℕ ↦ w j x) atTop (𝓝 0) := by
        refine (tendsto_zero_iff_norm_tendsto_zero).mpr ?_
        have hdiv : Tendsto (fun j : ℕ ↦
            ‖c (φ j) * Real.cos (φ j * π * x / l) + d (φ j) * Real.sin (φ j * π * x / l)‖ / ε)
            atTop (𝓝 0) := by
          simpa only [zero_div] using ((tendsto_zero_iff_norm_tendsto_zero).mp hnum).div_const ε
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hdiv
        have hrpos : 0 < r (φ j) := lt_of_lt_of_le hε (hφ_eps j)
        dsimp only [w]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hrpos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hε (hφ_eps j)
      simpa using hw0.pow 2
  have hlim_trig :
      Tendsto (fun j : ℕ ↦ ∫ x in u'..v', (w j x) ^ 2) atTop (𝓝 ((v' - u') / 2)) := by
    have herr (j : ℕ) : |(∫ x in u'..v', (w j x) ^ 2) - (v' - u') / 2| ≤ l / ((φ j : ℝ) * π) := by
      have hexp (x : ℝ) :
          (w j x) ^ 2 = 1 / 2 +
            (((c (φ j) ^ 2 - d (φ j) ^ 2) / (2 * r (φ j) ^ 2)) *
                Real.cos ((2 * (φ j : ℝ) * π / l) * x) +
              ((c (φ j) * d (φ j)) / r (φ j) ^ 2) *
                Real.sin ((2 * (φ j : ℝ) * π / l) * x)) := by
        have hrpos : 0 < r (φ j) := lt_of_lt_of_le hε (hφ_eps j)
        have hsq : r (φ j) ^ 2 = c (φ j) ^ 2 + d (φ j) ^ 2 := Real.sq_sqrt (by positivity)
        set θ : ℝ := (φ j : ℝ) * π * x / l
        have h2θ : (2 * (φ j : ℝ) * π / l) * x = 2 * θ := by dsimp [θ]; ring
        have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
        have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
        have hsc1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        dsimp [w]
        rw [show (φ j : ℝ) * π * x / l = θ from rfl, h2θ, hcos2, hsin2]
        have hne : r (φ j) ≠ 0 := hrpos.ne'
        have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq' hsc1
        field_simp [hne]
        rw [hsq]
        ring_nf
        rw [hsin_sq]
        ring
      have hfn : (fun x ↦ (w j x) ^ 2) = fun x ↦ (1 / 2 : ℝ) +
          (((c (φ j) ^ 2 - d (φ j) ^ 2) / (2 * r (φ j) ^ 2)) *
              Real.cos ((2 * (φ j : ℝ) * π / l) * x) +
            ((c (φ j) * d (φ j)) / r (φ j) ^ 2) *
              Real.sin ((2 * (φ j : ℝ) * π / l) * x)) := funext hexp
      rw [hfn, intervalIntegral.integral_add intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, smul_eq_mul,
        show (v' - u') * (1 / 2 : ℝ) = (v' - u') / 2 from by ring, add_sub_cancel_left,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have ha_pos : 0 < 2 * (φ j : ℝ) * π / l := by
        have hφj : (0 : ℝ) < (φ j : ℝ) := Nat.cast_pos.mpr (hφ_pos j); positivity
      have hsq : r (φ j) ^ 2 = c (φ j) ^ 2 + d (φ j) ^ 2 := Real.sq_sqrt (by positivity)
      have hr2pos : 0 < r (φ j) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hε (hφ_eps j))
      have hα : |(c (φ j) ^ 2 - d (φ j) ^ 2) / (2 * r (φ j) ^ 2)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hr2pos), div_le_iff₀ (mul_pos two_pos hr2pos)]
        have h1 : |c (φ j) ^ 2 - d (φ j) ^ 2| ≤ r (φ j) ^ 2 := by
          rw [abs_le, hsq]; constructor <;> nlinarith [sq_nonneg (c (φ j)), sq_nonneg (d (φ j))]
        linarith
      have hβ : |(c (φ j) * d (φ j)) / r (φ j) ^ 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hr2pos, div_le_iff₀ hr2pos]
        have h1 : |c (φ j) * d (φ j)| ≤ r (φ j) ^ 2 / 2 := by
          rw [abs_le, hsq]
          constructor <;> nlinarith [sq_nonneg (c (φ j) - d (φ j)), sq_nonneg (c (φ j) + d (φ j))]
        linarith
      have hcos_int := abs_integral_cos_mul_le ha_pos (u := u') (v := v')
      have hsin_int := abs_integral_sin_mul_le ha_pos (u := u') (v := v')
      have h2div : 2 / (2 * (φ j : ℝ) * π / l) = l / ((φ j : ℝ) * π) := by
        have hφj : (φ j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hφ_pos j).ne'
        field_simp [hl.ne', hφj, Real.pi_ne_zero]
      calc
        |((c (φ j) ^ 2 - d (φ j) ^ 2) / (2 * r (φ j) ^ 2) *
              ∫ x in u'..v', Real.cos ((2 * (φ j : ℝ) * π / l) * x)) +
            ((c (φ j) * d (φ j)) / r (φ j) ^ 2 *
              ∫ x in u'..v', Real.sin ((2 * (φ j : ℝ) * π / l) * x))|
          ≤ |(c (φ j) ^ 2 - d (φ j) ^ 2) / (2 * r (φ j) ^ 2) *
                ∫ x in u'..v', Real.cos ((2 * (φ j : ℝ) * π / l) * x)| +
              |(c (φ j) * d (φ j)) / r (φ j) ^ 2 *
                ∫ x in u'..v', Real.sin ((2 * (φ j : ℝ) * π / l) * x)| := abs_add_le _ _
        _ = |(c (φ j) ^ 2 - d (φ j) ^ 2) / (2 * r (φ j) ^ 2)| *
                |∫ x in u'..v', Real.cos ((2 * (φ j : ℝ) * π / l) * x)| +
              |(c (φ j) * d (φ j)) / r (φ j) ^ 2| *
                |∫ x in u'..v', Real.sin ((2 * (φ j : ℝ) * π / l) * x)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (1 / 2) * (2 / (2 * (φ j : ℝ) * π / l)) +
              (1 / 2) * (2 / (2 * (φ j : ℝ) * π / l)) := by gcongr
        _ = l / ((φ j : ℝ) * π) := by rw [h2div]; ring
    have hdiv0 : Tendsto (fun j : ℕ ↦ l / ((φ j : ℝ) * π)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_mul_const Real.pi_pos)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hdiv0
    simpa only [Real.norm_eq_abs] using herr j
  have huniq := tendsto_nhds_unique hlim_int hlim_trig
  linarith [hu'v']

/-- **Cantor–Lebesgue Theorem (Partial-Sum Form)**: if `0 < l`, `u < v`, and `trigPartialSum`
converges pointwise on `Set.Ioo u v`, then `c k → 0` and `d k → 0`. -/
theorem tendsto_zero_of_tendsto_trigPartialSum_Ioo {l u v c₀ : ℝ} (hl : 0 < l) (huv : u < v)
    {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (htend : ∀ x ∈ Set.Ioo u v, Tendsto (fun N ↦ trigPartialSum l c₀ c d N x) atTop (𝓝 (f x))) :
    Tendsto c atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) := by
  refine tendsto_zero_of_tendsto_cos_sin_Ioo hl huv fun x hx ↦ ?_
  have hdiff := ((htend x hx).comp (tendsto_add_atTop_nat 1)).sub (htend x hx)
  rw [sub_self] at hdiff
  refine (tendsto_add_atTop_iff_nat 1).mp (hdiff.congr fun N ↦ ?_)
  change trigPartialSum l c₀ c d (N + 1) x - trigPartialSum l c₀ c d N x = _
  rw [trigPartialSum_succ]; ring

end CantorLebesgue

end Fourier
