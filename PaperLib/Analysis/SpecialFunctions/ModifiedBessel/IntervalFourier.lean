module

public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Finite-Interval Fourier Transforms of Modified Bessel Kernels

Closed-form symmetric polynomial moments on `[-a, a]`, finite-interval Fourier transforms of the
modified Bessel kernels `I_0(K √(a^2 - u^2))` and `(K a / √(a^2 - u^2)) I_1(K √(a^2 - u^2))`,
their zero-frequency and `[0, t]`-shifted specializations, unit-scale evaluations, and
strict-positivity bounds.

## Main declarations

* `Real.integral_pow_mul_sq_sub_sq`: closed factorial evaluation of
  `∫ u in (-a)..a, u ^ (2 * k) * (a ^ 2 - u ^ 2) ^ j`.
* `Real.intervalIntegrable_cexp_mul_besselI_zero_sqrt`,
  `Real.hasSum_integral_cos_mul_besselI_zero_sqrt`,
  `Real.hasSum_integral_cexp_mul_besselI_zero_sqrt`,
  `Real.integral_cexp_mul_besselI_zero_sqrt_eq_tsum`,
  `Real.integral_cexp_mul_besselI_zero_sqrt`: finite-interval Fourier transform of
  `I_0(K √(a^2 - u^2))` on `[-a, a]` (`0 < a`) in power-series and closed exponential forms.
* `Real.integral_besselI_zero_sqrt_sq_sub_sq`, `Real.integral_besselI_zero_sqrt_sq_sub_sq_zero`,
  `Real.integral_besselI_zero_sqrt_sq_sub_sq_ite`, `Real.integral_besselI_zero_sqrt_mul_sub`,
  `Real.integral_besselI_zero_sqrt_mul_sub_zero`, `Real.integral_besselI_zero_sqrt_mul_sub_ite`:
  zero-frequency evaluations on `[-a, a]` and shifted evaluations on `[0, t]`.
* `Real.intervalIntegrable_besselI_one_div_sqrt`,
  `Real.intervalIntegrable_cexp_mul_besselI_one_div_sqrt`,
  `Real.hasSum_integral_cos_mul_besselI_one_div_sqrt`,
  `Real.integral_cexp_mul_besselI_one_div_sqrt`,
  `Real.integral_besselI_one_div_sqrt_sq_sub_sq`: integrability and finite-interval Fourier
  transform `2 (cosh(a R) - cos(θ a))` of `(K a / √(a^2 - u^2)) I_1(K √(a^2 - u^2))` for all
  `R ^ 2 = K ^ 2 - θ ^ 2`, plus its `θ = 0` specialization `exp(K a) + exp(-(K a)) - 2`.
* `Real.integral_besselI_zero_sqrt_one_one`, `Real.integral_besselI_one_div_sqrt_one_one`,
  `Real.two_mul_add_le_integral_besselI_zero_sqrt`,
  `Real.integral_besselI_zero_sqrt_eq_two_mul_iff`,
  `Real.two_mul_lt_integral_besselI_zero_sqrt_iff`:
  explicit `a = 1, K = 1` evaluations and `K = 0` vs `K ≠ 0` sharp dichotomy.

## References

* Manfred Marvin Marchione, Enzo Orsingher, *On a planar random motion with asymptotically
  correlated components*, arXiv:2408.01825 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Real

/-! ### 1. Symmetric polynomial moments on `[-a, a]` -/

/-- Closed-form evaluation of the symmetric even-power moment
`∫ u in (-a)..a, u ^ (2 * k) * (a ^ 2 - u ^ 2) ^ j` for every `a : ℝ` and `k j : ℕ`. -/
theorem integral_pow_mul_sq_sub_sq (a : ℝ) (k j : ℕ) :
    ∫ u in (-a)..a, u ^ (2 * k) * (a ^ 2 - u ^ 2) ^ j =
      2 * 4 ^ j * (2 * k).factorial * j.factorial * (k + j).factorial /
        (k.factorial * (2 * k + 2 * j + 1).factorial) * a ^ (2 * k + 2 * j + 1) := by
  induction j generalizing k with
  | zero =>
    have hderiv (u : ℝ) :
        HasDerivAt (fun x : ℝ ↦ x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (u ^ (2 * k)) u := by
      have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      refine ((hasDerivAt_pow (2 * k + 1) u).div_const (2 * (k : ℝ) + 1)).congr_deriv ?_
      push_cast; field_simp [hpos]
    have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * k)) volume (-a) a :=
      (by fun_prop : Continuous fun u : ℝ ↦ u ^ (2 * k)).intervalIntegrable (-a) a
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint
    have hodd : (-a) ^ (2 * k + 1) = -(a ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one]
    rw [hftc, hodd, Nat.factorial_succ (2 * k), Nat.cast_mul]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2k : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hk, h2k, h2k1]; ring
  | succ j ih =>
    let P : ℝ → ℝ := fun u ↦ u ^ (2 * k + 1) * (a ^ 2 - u ^ 2) ^ (j + 1)
    let f₁ : ℝ → ℝ := fun u ↦ u ^ (2 * k) * (a ^ 2 - u ^ 2) ^ (j + 1)
    let f₂ : ℝ → ℝ := fun u ↦ u ^ (2 * (k + 1)) * (a ^ 2 - u ^ 2) ^ j
    have hP_deriv (u : ℝ) :
        HasDerivAt P ((2 * (k : ℝ) + 1) * f₁ u - 2 * ((j : ℝ) + 1) * f₂ u) u := by
      have h2 : HasDerivAt (fun x : ℝ ↦ a ^ 2 - x ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_sub (a ^ 2)
      refine ((hasDerivAt_pow (2 * k + 1) u).mul (h2.pow (j + 1))).congr_deriv ?_
      dsimp only [f₁, f₂]
      simp only [Pi.pow_apply, Nat.add_sub_cancel]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      push_cast; ring
    have hf₁ : IntervalIntegrable (fun y ↦ (2 * (k : ℝ) + 1) * f₁ y) volume (-a) a :=
      (by fun_prop : Continuous fun y ↦ (2 * (k : ℝ) + 1) * f₁ y).intervalIntegrable (-a) a
    have hf₂ : IntervalIntegrable (fun y ↦ 2 * ((j : ℝ) + 1) * f₂ y) volume (-a) a :=
      (by fun_prop : Continuous fun y ↦ 2 * ((j : ℝ) + 1) * f₂ y).intervalIntegrable (-a) a
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_deriv u) (hf₁.sub hf₂)
    have hPa : P a = 0 := by simp [P]
    have hPna : P (-a) = 0 := by simp [P]
    rw [hPa, hPna, sub_self, intervalIntegral.integral_sub hf₁ hf₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hrel : ∫ u in (-a)..a, f₁ u =
        2 * ((j : ℝ) + 1) / (2 * (k : ℝ) + 1) * ∫ u in (-a)..a, f₂ u := by
      rw [div_mul_eq_mul_div, eq_div_iff h2k1]; linarith
    change ∫ u in (-a)..a, f₁ u = _
    rw [hrel, ih (k + 1),
      show (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ],
      Nat.factorial_succ j, Nat.factorial_succ k,
      show k + 1 + j = k + (j + 1) by omega,
      show 2 * (k + 1) + 2 * j + 1 = 2 * k + 2 * (j + 1) + 1 by omega]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hbig : ((2 * k + 2 * (j + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk, hk1, h2k1, hbig]; ring

/-! ### Antidiagonal double-series and even Fourier integral helpers -/

private lemma intervalIntegrable_ofReal {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun u : ℝ ↦ (g u : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩

private lemma hasSum_antidiagonal_of_iterated {F : ℕ × ℕ → ℝ} {row : ℕ → ℝ} {S : ℝ}
    (hF : Summable F) (hrow : ∀ j : ℕ, HasSum (fun k : ℕ ↦ F (j, k)) (row j))
    (hS : HasSum row S) :
    HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), F (j, m - j)) S := by
  have hprod : HasSum (fun j : ℕ ↦ ∑' k : ℕ, F (j, k)) (∑' p : ℕ × ℕ, F p) := by
    have hsig := (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hF.hasSum
    exact hsig.sigma fun j ↦ (hF.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2).hasSum
  have hrow_eq : row = fun j : ℕ ↦ ∑' k : ℕ, F (j, k) := funext fun j ↦ (hrow j).tsum_eq.symm
  rw [hrow_eq] at hS; rw [hS.unique hprod]
  have hant := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hF.hasSum
  refine (hant.sigma fun m ↦ hasSum_fintype _).congr_fun fun m ↦ ?_
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ F (j, k)),
    ← Finset.sum_finset_coe]
  rfl

private lemma integral_cexp_mul_ofReal_of_even {a : ℝ} {g : ℝ → ℝ} (θ : ℝ)
    (hg_int : IntervalIntegrable g volume (-a) a) (hg_even : ∀ u : ℝ, g (-u) = g u) :
    ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) * (g u : ℂ) =
      ((∫ u in (-a)..a, cos (θ * u) * g u : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (θ * u * Complex.I) * (g u : ℂ)
  let f_neg : ℝ → ℂ := fun u ↦ Complex.exp (-(θ * u * Complex.I)) * (g u : ℂ)
  have hgC := intervalIntegrable_ofReal hg_int
  have hf_int : IntervalIntegrable f volume (-a) a := hgC.continuousOn_mul (by fun_prop)
  have hf_neg_int : IntervalIntegrable f_neg volume (-a) a := hgC.continuousOn_mul (by fun_prop)
  have hsym : ∫ u in (-a)..a, f_neg u = ∫ u in (-a)..a, f u := by
    have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
    rw [neg_neg] at h; rw [← h]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f, f_neg]
    rw [hg_even u, Complex.ofReal_neg,
      show (θ : ℂ) * -↑u * Complex.I = -((θ : ℂ) * ↑u * Complex.I) by ring]
  have hadd : 2 * ∫ u in (-a)..a, f u = ∫ u in (-a)..a, (f u + f_neg u) := by
    rw [intervalIntegral.integral_add hf_int hf_neg_int, hsym, two_mul]
  have hcast : ((∫ u in (-a)..a, cos (θ * u) * g u : ℝ) : ℂ) =
      ∫ u in (-a)..a, ((cos (θ * u) * g u : ℝ) : ℂ) := by
    simpa using (intervalIntegral.integral_ofReal (f := fun u : ℝ ↦ cos (θ * u) * g u)).symm
  have hpoint : ∫ u in (-a)..a, (f u + f_neg u) =
      2 * ∫ u in (-a)..a, ((cos (θ * u) * g u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f, f_neg]
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_mul, Complex.cos,
      show -((θ : ℂ) * ↑u) * Complex.I = -((θ : ℂ) * ↑u * Complex.I) by ring]
    ring
  rw [hcast]; linear_combination (hadd.trans hpoint) / 2

private lemma hasSum_cos_mul_pow_sq_sub_sq {a : ℝ} (ha : 0 < a) (θ : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * θ ^ (2 * k) / (2 * k).factorial *
        ∫ u in (-a)..a, u ^ (2 * k) * (a ^ 2 - u ^ 2) ^ j)
      (∫ u in (-a)..a, cos (θ * u) * (a ^ 2 - u ^ 2) ^ j) := by
  let fk : ℕ → ℝ → ℝ := fun k u ↦
    (-1) ^ k * (θ * u) ^ (2 * k) / (2 * k).factorial * (a ^ 2 - u ^ 2) ^ j
  let bdk : ℕ → ℝ := fun k ↦ (|θ| * a) ^ (2 * k) / (2 * k).factorial * (a ^ 2) ^ j
  have hsum_bd : Summable bdk :=
    ((summable_pow_div_factorial (|θ| * a)).comp_injective
      (mul_right_injective₀ two_ne_zero)).mul_right ((a ^ 2) ^ j)
  have hmeas (k : ℕ) : AEStronglyMeasurable (fk k) (volume.restrict (Ioc (-a) a)) :=
    (by fun_prop : Continuous (fk k)).aestronglyMeasurable
  have hle (k : ℕ) : ∀ᵐ u ∂volume.restrict (Ioc (-a) a), ‖fk k u‖ ≤ bdk k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hau : 0 ≤ a ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hu_abs : |u| ≤ a := abs_le.mpr ⟨hu.1.le, hu.2⟩
    have hpow_u : (|θ| * |u|) ^ (2 * k) ≤ (|θ| * a) ^ (2 * k) := by gcongr
    have hpow_a : (a ^ 2 - u ^ 2) ^ j ≤ (a ^ 2) ^ j :=
      pow_le_pow_left₀ hau (by linarith [sq_nonneg u]) j
    simp only [fk, bdk, norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast, abs_of_nonneg hau]
    gcongr
  have hbd_int : Integrable (fun _ : ℝ ↦ ∑' k, bdk k) (volume.restrict (Ioc (-a) a)) :=
    integrableOn_const (by simp)
  have hlim : ∀ᵐ u ∂volume.restrict (Ioc (-a) a),
      HasSum (fun k ↦ fk k u) (cos (θ * u) * (a ^ 2 - u ^ 2) ^ j) :=
    Eventually.of_forall fun u ↦ (hasSum_cos (θ * u)).mul_right ((a ^ 2 - u ^ 2) ^ j)
  have hdom := hasSum_integral_of_dominated_convergence (fun k _ ↦ bdk k) hmeas hle
    (Eventually.of_forall fun _ ↦ hsum_bd) hbd_int hlim
  rw [← intervalIntegral.integral_of_le (by linarith : -a ≤ a)] at hdom
  refine hdom.congr_fun fun k ↦ ?_
  rw [← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [fk]; rw [mul_pow]; ring

private lemma hasSum_integral_cos_mul_pow_series {a : ℝ} (ha : 0 < a) (θ : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun j : ℕ ↦ |c j| * (a ^ 2) ^ j) {g : ℝ → ℝ}
    (hg : ∀ᵐ u ∂volume.restrict (Ioc (-a) a),
      HasSum (fun j : ℕ ↦ c j * (a ^ 2 - u ^ 2) ^ j) (g u)) :
    HasSum (fun j : ℕ ↦ c j * ∫ u in (-a)..a, cos (θ * u) * (a ^ 2 - u ^ 2) ^ j)
      (∫ u in (-a)..a, cos (θ * u) * g u) := by
  let fj : ℕ → ℝ → ℝ := fun j u ↦ c j * (cos (θ * u) * (a ^ 2 - u ^ 2) ^ j)
  have hmeas (j : ℕ) : AEStronglyMeasurable (fj j) (volume.restrict (Ioc (-a) a)) :=
    (by fun_prop : Continuous (fj j)).aestronglyMeasurable
  have hle (j : ℕ) : ∀ᵐ u ∂volume.restrict (Ioc (-a) a), ‖fj j u‖ ≤ |c j| * (a ^ 2) ^ j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hau : 0 ≤ a ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hpow_a : (a ^ 2 - u ^ 2) ^ j ≤ (a ^ 2) ^ j :=
      pow_le_pow_left₀ hau (by linarith [sq_nonneg u]) j
    have hcos_le : |cos (θ * u)| * (a ^ 2 - u ^ 2) ^ j ≤ 1 * (a ^ 2) ^ j :=
      mul_le_mul (abs_cos_le_one _) hpow_a (by positivity) zero_le_one
    simp only [fj, norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hau]
    calc |c j| * (|cos (θ * u)| * (a ^ 2 - u ^ 2) ^ j)
        ≤ |c j| * (1 * (a ^ 2) ^ j) := by gcongr
      _ = |c j| * (a ^ 2) ^ j := by ring
  have hbd_int : Integrable (fun _ : ℝ ↦ ∑' j, |c j| * (a ^ 2) ^ j)
      (volume.restrict (Ioc (-a) a)) := integrableOn_const (by simp)
  have hlim : ∀ᵐ u ∂volume.restrict (Ioc (-a) a), HasSum (fun j ↦ fj j u) (cos (θ * u) * g u) := by
    filter_upwards [hg] with u hu
    exact (hu.mul_left (cos (θ * u))).congr_fun fun j ↦ by dsimp only [fj]; ring
  have hdom := hasSum_integral_of_dominated_convergence (fun j _ ↦ |c j| * (a ^ 2) ^ j) hmeas hle
    (Eventually.of_forall fun _ ↦ hc) hbd_int hlim
  rw [← intervalIntegral.integral_of_le (by linarith : -a ≤ a)] at hdom
  refine hdom.congr_fun fun j ↦ ?_
  rw [← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  exact (intervalIntegral.integral_const_mul _ _).symm

/-! ### 2. Finite-interval Fourier transforms of `I_0` and `I_1` kernels -/

/-- Continuity gives interval integrability of `u ↦ exp(θ u I) * I_0(K √(a^2 - u^2))` on `[-a, a]`
for all `a K θ : ℝ`. -/
theorem intervalIntegrable_cexp_mul_besselI_zero_sqrt (a K θ : ℝ) :
    IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (θ * u * Complex.I) * (besselI 0 (K * √(a ^ 2 - u ^ 2)) : ℂ))
      volume (-a) a := by
  have hb0 : Continuous (besselI 0) := by simpa using continuous_besselI_natCast 0
  exact ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (θ * u * Complex.I)).mul
    (Complex.continuous_ofReal.comp (hb0.comp (by fun_prop)))).intervalIntegrable (-a) a

/-- Real cosine power-series evaluation of `∫ u in (-a)..a, cos(θ u) * I_0(K √(a^2 - u^2))`
for `0 < a` and `K θ : ℝ`. -/
theorem hasSum_integral_cos_mul_besselI_zero_sqrt {a : ℝ} (ha : 0 < a) (K θ : ℝ) :
    HasSum (fun m : ℕ ↦ 2 * ((K ^ 2 - θ ^ 2) ^ m * a ^ (2 * m + 1) / (2 * m + 1).factorial))
      (∫ u in (-a)..a, cos (θ * u) * besselI 0 (K * √(a ^ 2 - u ^ 2))) := by
  let c : ℕ → ℝ := fun j ↦ (K ^ 2 / 4) ^ j / (j.factorial : ℝ) ^ 2
  have hc : Summable fun j : ℕ ↦ |c j| * (a ^ 2) ^ j := by
    refine (summable_pow_div_factorial (K ^ 2 * a ^ 2 / 4)).of_nonneg_of_le
      (fun j ↦ by positivity) fun j ↦ ?_
    have hj1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    have h0 : |c j| = c j := abs_of_nonneg (by dsimp only [c]; positivity)
    rw [h0]
    dsimp only [c]
    rw [div_mul_eq_mul_div, ← mul_pow, show K ^ 2 / 4 * a ^ 2 = K ^ 2 * a ^ 2 / 4 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hg : ∀ᵐ u ∂volume.restrict (Ioc (-a) a),
      HasSum (fun j : ℕ ↦ c j * (a ^ 2 - u ^ 2) ^ j) (besselI 0 (K * √(a ^ 2 - u ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hau : 0 ≤ a ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hb := hasSum_besselI_natCast 0 (K * √(a ^ 2 - u ^ 2))
    rw [Nat.cast_zero] at hb
    refine hb.congr_fun fun j ↦ ?_
    dsimp only [c]; simp only [add_zero]
    rw [pow_mul (K * √(a ^ 2 - u ^ 2) / 2), div_pow (K * √(a ^ 2 - u ^ 2)),
      mul_pow, sq_sqrt hau, div_mul_eq_mul_div, ← mul_pow]
    ring
  have hS := hasSum_integral_cos_mul_pow_series ha θ c hc hg
  let F : ℕ × ℕ → ℝ := fun p ↦
    2 * ((p.1 + p.2).choose p.1 : ℝ) * (K ^ 2) ^ p.1 * (-θ ^ 2) ^ p.2 *
      a ^ (2 * (p.1 + p.2) + 1) / (2 * (p.1 + p.2) + 1).factorial
  have hF_sum : Summable F := by
    let maj1 : ℕ → ℝ := fun j ↦ 2 * a * ((K ^ 2 * a ^ 2) ^ j / j.factorial)
    let maj2 : ℕ → ℝ := fun k ↦ (θ ^ 2 * a ^ 2) ^ k / k.factorial
    have hmaj : Summable fun p : ℕ × ℕ ↦ maj1 p.1 * maj2 p.2 :=
      ((summable_pow_div_factorial (K ^ 2 * a ^ 2)).mul_left (2 * a)).mul_of_nonneg
        (summable_pow_div_factorial (θ ^ 2 * a ^ 2)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hmaj.of_norm_bounded fun ⟨j, k⟩ ↦ ?_
    have hfac_eq := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at hfac_eq
    have hfac_le : ((j + k).choose j : ℝ) / (2 * (j + k) + 1).factorial ≤
        1 / ((j.factorial : ℝ) * k.factorial) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hfac_eq.trans_le (Nat.factorial_le (by omega))
    have hpow_a : a ^ (2 * (j + k) + 1) = a * (a ^ 2) ^ j * (a ^ 2) ^ k := by
      rw [show 2 * (j + k) + 1 = 1 + 2 * j + 2 * k by omega, pow_add, pow_add, pow_one,
        pow_mul, pow_mul]
    simp only [F, maj1, maj2, norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos ha, Nat.abs_cast,
      abs_of_nonneg (sq_nonneg K), abs_of_nonneg (sq_nonneg θ)]
    calc 2 * ((j + k).choose j : ℝ) * (K ^ 2) ^ j * (θ ^ 2) ^ k *
          a ^ (2 * (j + k) + 1) / (2 * (j + k) + 1).factorial
        = (2 * (K ^ 2) ^ j * (θ ^ 2) ^ k * a ^ (2 * (j + k) + 1)) *
            (((j + k).choose j : ℝ) / (2 * (j + k) + 1).factorial) := by ring
      _ ≤ (2 * (K ^ 2) ^ j * (θ ^ 2) ^ k * a ^ (2 * (j + k) + 1)) *
            (1 / ((j.factorial : ℝ) * k.factorial)) :=
          mul_le_mul_of_nonneg_left hfac_le (by positivity)
      _ = 2 * a * ((K ^ 2 * a ^ 2) ^ j / j.factorial) *
            ((θ ^ 2 * a ^ 2) ^ k / k.factorial) := by rw [hpow_a, mul_pow, mul_pow]; ring
  have hrow (j : ℕ) : HasSum (fun k : ℕ ↦ F (j, k))
      (c j * ∫ u in (-a)..a, cos (θ * u) * (a ^ 2 - u ^ 2) ^ j) := by
    refine ((hasSum_cos_mul_pow_sq_sub_sq ha θ j).mul_left (c j)).congr_fun fun k ↦ ?_
    rw [integral_pow_mul_sq_sub_sq a k j]
    have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at hfac
    have hfacR : ((k + j).factorial : ℝ) = ((j + k).choose j : ℝ) * j.factorial * k.factorial := by
      rw [add_comm k j]; exact_mod_cast hfac.symm
    dsimp only [F, c]
    rw [hfacR, show 2 * k + 2 * j + 1 = 2 * (j + k) + 1 by omega, div_pow, pow_mul θ 2 k,
      ← mul_pow (-1 : ℝ) (θ ^ 2) k]
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hbig : ((2 * (j + k) + 1).factorial : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hjf, hkf, h2kf, hbig, h4]
  refine (hasSum_antidiagonal_of_iterated hF_sum hrow hS).congr_fun fun m ↦ ?_
  have hsum_eq : ∑ j ∈ Finset.range (m + 1), F (j, m - j) =
      2 * (∑ j ∈ Finset.range (m + 1),
        (K ^ 2) ^ j * (-θ ^ 2) ^ (m - j) * (m.choose j : ℝ)) *
      a ^ (2 * m + 1) / (2 * m + 1).factorial := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j + (m - j) = m := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    dsimp only [F]; rw [hjm]; ring
  rw [hsum_eq, ← add_pow (K ^ 2) (-θ ^ 2) m, ← sub_eq_add_neg]; ring

/-- Complex Fourier power-series evaluation (`HasSum` form) of
`∫ u in (-a)..a, exp(θ u I) * I_0(K √(a^2 - u^2))` for `0 < a` and `K θ : ℝ`. -/
theorem hasSum_integral_cexp_mul_besselI_zero_sqrt {a : ℝ} (ha : 0 < a) (K θ : ℝ) :
    HasSum (fun m : ℕ ↦ 2 * (((K : ℂ) ^ 2 - (θ : ℂ) ^ 2) ^ m * (a : ℂ) ^ (2 * m + 1) /
        ((2 * m + 1).factorial : ℂ)))
      (∫ u in (-a)..a,
        Complex.exp (θ * u * Complex.I) * (besselI 0 (K * √(a ^ 2 - u ^ 2)) : ℂ)) := by
  have hb0 : Continuous (besselI 0) := by simpa using continuous_besselI_natCast 0
  have hg_int : IntervalIntegrable (fun u : ℝ ↦ besselI 0 (K * √(a ^ 2 - u ^ 2))) volume (-a) a :=
    (hb0.comp (by fun_prop)).intervalIntegrable (-a) a
  rw [integral_cexp_mul_ofReal_of_even θ hg_int (fun u ↦ by simp)]
  refine (Complex.hasSum_ofReal.mpr
    (hasSum_integral_cos_mul_besselI_zero_sqrt ha K θ)).congr_fun fun m ↦ ?_
  push_cast; rfl

/-- Entire series form of the finite-interval Fourier transform of `I_0(K √(a^2 - u^2))` on
`[-a, a]` (`0 < a`), valid for all `K θ : ℝ`. -/
theorem integral_cexp_mul_besselI_zero_sqrt_eq_tsum {a : ℝ} (ha : 0 < a) (K θ : ℝ) :
    ∫ u in (-a)..a,
        Complex.exp (θ * u * Complex.I) * (besselI 0 (K * √(a ^ 2 - u ^ 2)) : ℂ) =
      2 * ∑' m : ℕ, ((K : ℂ) ^ 2 - (θ : ℂ) ^ 2) ^ m * (a : ℂ) ^ (2 * m + 1) /
        ((2 * m + 1).factorial : ℂ) := by
  rw [← (hasSum_integral_cexp_mul_besselI_zero_sqrt ha K θ).tsum_eq, tsum_mul_left]

/-- Closed-form finite-interval Fourier transform of `I_0(K √(a^2 - u^2))` on `[-a, a]` (`0 < a`):
when `R ^ 2 = K ^ 2 - θ ^ 2` with `R ≠ 0`, the integral equals `(exp(a R) - exp(-(a R))) / R`. -/
theorem integral_cexp_mul_besselI_zero_sqrt {a : ℝ} (ha : 0 < a) (K θ : ℝ) {R : ℂ}
    (hR : R ^ 2 = (K : ℂ) ^ 2 - (θ : ℂ) ^ 2) (hR0 : R ≠ 0) :
    ∫ u in (-a)..a,
        Complex.exp (θ * u * Complex.I) * (besselI 0 (K * √(a ^ 2 - u ^ 2)) : ℂ) =
      (Complex.exp (a * R) - Complex.exp (-(a * R))) / R := by
  have hsinh : HasSum (fun m : ℕ ↦ 2 * (((K : ℂ) ^ 2 - (θ : ℂ) ^ 2) ^ m *
        (a : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)))
      ((2 / R) * Complex.sinh (a * R)) := by
    refine ((Complex.hasSum_sinh (a * R)).mul_left (2 / R)).congr_fun fun m ↦ ?_
    rw [← hR, mul_pow, pow_succ R (2 * m), ← pow_mul R 2 m]; field_simp [hR0]
  rw [(hasSum_integral_cexp_mul_besselI_zero_sqrt ha K θ).unique hsinh, Complex.sinh]
  field_simp [hR0]

/-- Zero-frequency evaluation on `[-a, a]` (`0 < a`, `K ≠ 0`):
`∫ u in (-a)..a, I_0(K √(a^2 - u^2)) = (exp(K a) - exp(-(K a))) / K`. -/
theorem integral_besselI_zero_sqrt_sq_sub_sq {a K : ℝ} (ha : 0 < a) (hK : K ≠ 0) :
    ∫ u in (-a)..a, besselI 0 (K * √(a ^ 2 - u ^ 2)) =
      (exp (K * a) - exp (-(K * a))) / K := by
  have hcos := hasSum_integral_cos_mul_besselI_zero_sqrt ha K 0
  simp only [zero_mul, cos_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hcos
  have hsinh : HasSum (fun m : ℕ ↦ 2 * ((K ^ 2) ^ m * a ^ (2 * m + 1) / (2 * m + 1).factorial))
      ((2 / K) * sinh (K * a)) := by
    refine ((hasSum_sinh (K * a)).mul_left (2 / K)).congr_fun fun m ↦ ?_
    rw [mul_pow, pow_succ K (2 * m), ← pow_mul K 2 m]; field_simp [hK]
  rw [hcos.unique hsinh, sinh_eq]; field_simp [hK]

/-- Zero-coupling evaluation on `[-a, a]`: `∫ u in (-a)..a, I_0(0 * √(a^2 - u^2)) = 2 * a`. -/
theorem integral_besselI_zero_sqrt_sq_sub_sq_zero (a : ℝ) :
    ∫ u in (-a)..a, besselI 0 (0 * √(a ^ 2 - u ^ 2)) = 2 * a := by
  simp only [zero_mul, besselI_zero, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]
  ring

/-- Unified evaluation of `∫ u in (-a)..a, I_0(K √(a^2 - u^2))` for `0 < a` and all `K : ℝ`. -/
theorem integral_besselI_zero_sqrt_sq_sub_sq_ite {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∫ u in (-a)..a, besselI 0 (K * √(a ^ 2 - u ^ 2)) =
      if K = 0 then 2 * a else (exp (K * a) - exp (-(K * a))) / K := by
  split_ifs with hK
  · subst hK; exact integral_besselI_zero_sqrt_sq_sub_sq_zero a
  · exact integral_besselI_zero_sqrt_sq_sub_sq ha hK

/-- Shifted `[0, t]` Bessel integral (`0 < t`, `K ≠ 0`):
`∫ s in 0..t, I_0(K √(s * (t - s))) = (exp(K t / 2) - exp(-(K t / 2))) / K`. -/
theorem integral_besselI_zero_sqrt_mul_sub {t K : ℝ} (ht : 0 < t) (hK : K ≠ 0) :
    ∫ s in (0 : ℝ)..t, besselI 0 (K * √(s * (t - s))) =
      (exp (K * t / 2) - exp (-(K * t / 2))) / K := by
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ besselI 0 (K * √((t / 2) ^ 2 - u ^ 2))) (t / 2) (a := 0) (b := t)
  rw [zero_sub, show t - t / 2 = t / 2 by ring,
    integral_besselI_zero_sqrt_sq_sub_sq (half_pos ht) hK,
    show K * (t / 2) = K * t / 2 by ring] at hshift
  rw [← hshift]
  exact intervalIntegral.integral_congr fun s _ ↦ by congr 3; ring

/-- Zero-coupling shifted `[0, t]` Bessel integral:
`∫ s in 0..t, I_0(0 * √(s * (t - s))) = t`. -/
theorem integral_besselI_zero_sqrt_mul_sub_zero (t : ℝ) :
    ∫ s in (0 : ℝ)..t, besselI 0 (0 * √(s * (t - s))) = t := by simp

/-- Unified shifted `[0, t]` Bessel integral for `0 < t` and all `K : ℝ`. -/
theorem integral_besselI_zero_sqrt_mul_sub_ite {t : ℝ} (ht : 0 < t) (K : ℝ) :
    ∫ s in (0 : ℝ)..t, besselI 0 (K * √(s * (t - s))) =
      if K = 0 then t else (exp (K * t / 2) - exp (-(K * t / 2))) / K := by
  split_ifs with hK
  · subst hK; exact integral_besselI_zero_sqrt_mul_sub_zero t
  · exact integral_besselI_zero_sqrt_mul_sub ht hK

/-! ### Order-one kernel `(K a / √(a^2 - u^2)) I_1(K √(a^2 - u^2))` -/

private def besselIOneDivCont (a K u : ℝ) : ℝ :=
  (K ^ 2 * a / 2) *
    (Complex.regularizedHGFun 0 {((2 : ℝ) : ℂ)} (((K / 2) ^ 2 * (a ^ 2 - u ^ 2) : ℝ) : ℂ)).re

private lemma continuous_besselIOneDivCont (a K : ℝ) :
    Continuous (besselIOneDivCont a K) :=
  continuous_const.mul (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
    (f := fun u : ℝ ↦ ((2 : ℝ), (K / 2) ^ 2 * (a ^ 2 - u ^ 2))) (by fun_prop))

private lemma besselIOne_div_sqrt_eq_cont {a K u : ℝ} (hu : u ^ 2 < a ^ 2) :
    (K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) =
      besselIOneDivCont a K u := by
  have hpos : 0 < a ^ 2 - u ^ 2 := sub_pos.mpr hu
  have hs_pos : 0 < √(a ^ 2 - u ^ 2) := sqrt_pos.mpr hpos
  rw [besselI_eq_rpow_mul, rpow_one, show (1 : ℝ) + 1 = 2 by norm_num,
    show (K * √(a ^ 2 - u ^ 2) / 2) ^ 2 = (K / 2) ^ 2 * (a ^ 2 - u ^ 2) by
      rw [div_pow, mul_pow, sq_sqrt hpos.le]; ring]
  dsimp only [besselIOneDivCont]
  field_simp [hs_pos.ne']

/-- Interval integrability of `u ↦ (K a / √(a^2 - u^2)) * I_1(K √(a^2 - u^2))` on `[-a, a]`
for all `a K : ℝ`. -/
theorem intervalIntegrable_besselI_one_div_sqrt (a K : ℝ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)))
      volume (-a) a := by
  suffices hpos : ∀ {b : ℝ}, 0 < b → ∀ K : ℝ,
      IntervalIntegrable
        (fun u : ℝ ↦ (K * b / √(b ^ 2 - u ^ 2)) * besselI 1 (K * √(b ^ 2 - u ^ 2)))
        volume (-b) b by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := (hpos (neg_pos.mpr ha) K).symm
      rw [neg_neg] at h
      exact h.neg.congr fun u _ ↦ by simp only [Pi.neg_apply, neg_sq]; ring
    · simp
    · exact hpos ha K
  intro b hb K
  have hcont_int : IntervalIntegrable (besselIOneDivCont b K) volume (-b) b :=
    (continuous_besselIOneDivCont b K).intervalIntegrable (-b) b
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -b ≤ b)] at hcont_int ⊢
  exact hcont_int.congr_fun
    (fun u hu ↦ (besselIOne_div_sqrt_eq_cont (by nlinarith [hu.1, hu.2])).symm) measurableSet_Ioo

/-- Interval integrability of
`u ↦ exp(θ u I) * ((K a / √(a^2 - u^2)) * I_1(K √(a^2 - u^2)))` on `[-a, a]` for all
`a K θ : ℝ`. -/
theorem intervalIntegrable_cexp_mul_besselI_one_div_sqrt (a K θ : ℝ) :
    IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (θ * u * Complex.I) *
        ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ))
      volume (-a) a := by
  have hcexp : ContinuousOn (fun u : ℝ ↦ Complex.exp (θ * u * Complex.I)) (uIcc (-a) a) :=
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (θ * u * Complex.I)).continuousOn
  refine ((intervalIntegrable_ofReal
    (intervalIntegrable_besselI_one_div_sqrt a K)).continuousOn_mul hcexp).congr fun u _ ↦ ?_
  push_cast; rfl

/-- Real cosine series evaluation of
`∫ u in (-a)..a, cos(θ u) * ((K a / √(a^2 - u^2)) * I_1(K √(a^2 - u^2)))` for `0 < a` and
`K θ : ℝ`. -/
theorem hasSum_integral_cos_mul_besselI_one_div_sqrt {a : ℝ} (ha : 0 < a) (K θ : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * (((K ^ 2 - θ ^ 2) ^ (n + 1) - (-θ ^ 2) ^ (n + 1)) *
        a ^ (2 * (n + 1)) / (2 * (n + 1)).factorial))
      (∫ u in (-a)..a,
        cos (θ * u) * ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)))) := by
  let c : ℕ → ℝ := fun j ↦
    (K ^ 2 * a / 2) * (K ^ 2 / 4) ^ j / ((j.factorial : ℝ) * (j + 1).factorial)
  have hc : Summable fun j : ℕ ↦ |c j| * (a ^ 2) ^ j := by
    refine ((summable_pow_div_factorial (K ^ 2 * a ^ 2 / 4)).mul_left
      (K ^ 2 * a / 2)).of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
    have hj1 : (1 : ℝ) ≤ (j + 1).factorial := by exact_mod_cast Nat.factorial_pos (j + 1)
    have hden : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * (j + 1).factorial :=
      le_mul_of_one_le_right (by positivity) hj1
    have h0 : |c j| = c j := abs_of_nonneg (by dsimp only [c]; positivity)
    rw [h0]; dsimp only [c]
    rw [show K ^ 2 * a / 2 * (K ^ 2 / 4) ^ j / ((j.factorial : ℝ) * (j + 1).factorial) *
        (a ^ 2) ^ j =
      K ^ 2 * a / 2 * ((K ^ 2 * a ^ 2 / 4) ^ j / ((j.factorial : ℝ) * (j + 1).factorial)) by
      rw [← mul_pow]; ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity)
  have hae_ioo : ∀ᵐ u ∂volume.restrict (Ioc (-a) a), u ∈ Ioo (-a) a :=
    ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc (ae_restrict_mem measurableSet_Ioo)
  have hg : ∀ᵐ u ∂volume.restrict (Ioc (-a) a),
      HasSum (fun j : ℕ ↦ c j * (a ^ 2 - u ^ 2) ^ j)
        ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2))) := by
    filter_upwards [hae_ioo] with u hu
    have hau : 0 < a ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hs : √(a ^ 2 - u ^ 2) ≠ 0 := (sqrt_pos.mpr hau).ne'
    have hb := hasSum_besselI_natCast 1 (K * √(a ^ 2 - u ^ 2))
    rw [Nat.cast_one] at hb
    refine (hb.mul_left (K * a / √(a ^ 2 - u ^ 2))).congr_fun fun j ↦ ?_
    dsimp only [c]
    rw [pow_succ (K * √(a ^ 2 - u ^ 2) / 2) (2 * j), pow_mul (K * √(a ^ 2 - u ^ 2) / 2),
      div_pow (K * √(a ^ 2 - u ^ 2)), mul_pow, sq_sqrt hau.le]
    field_simp [hs]
    rw [mul_assoc, ← mul_pow (K ^ 2 / 4) (a ^ 2 - u ^ 2)]; ring
  have hS := hasSum_integral_cos_mul_pow_series ha θ c hc hg
  let G : ℕ × ℕ → ℝ := fun p ↦
    2 * ((p.1 + 1 + p.2).choose (p.1 + 1) : ℝ) * (K ^ 2) ^ (p.1 + 1) * (-θ ^ 2) ^ p.2 *
      a ^ (2 * (p.1 + 1 + p.2)) / (2 * (p.1 + 1 + p.2)).factorial
  have hG_sum : Summable G := by
    let maj1 : ℕ → ℝ := fun j ↦ 2 * K ^ 2 * a ^ 2 * ((K ^ 2 * a ^ 2) ^ j / j.factorial)
    let maj2 : ℕ → ℝ := fun k ↦ (θ ^ 2 * a ^ 2) ^ k / k.factorial
    have hmaj : Summable fun p : ℕ × ℕ ↦ maj1 p.1 * maj2 p.2 :=
      ((summable_pow_div_factorial (K ^ 2 * a ^ 2)).mul_left (2 * K ^ 2 * a ^ 2)).mul_of_nonneg
        (summable_pow_div_factorial (θ ^ 2 * a ^ 2)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hmaj.of_norm_bounded fun ⟨j, k⟩ ↦ ?_
    have hfac_eq := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (j + 1) k)
    rw [Nat.add_sub_cancel_left] at hfac_eq
    have hfac_le : ((j + 1 + k).choose (j + 1) : ℝ) / (2 * (j + 1 + k)).factorial ≤
        1 / ((j.factorial : ℝ) * k.factorial) := by
      have h1 : (j + 1 + k).choose (j + 1) * j.factorial * k.factorial ≤
          (2 * (j + 1 + k)).factorial := by
        have hle1 : j.factorial ≤ (j + 1).factorial := Nat.factorial_le (Nat.le_succ j)
        exact (Nat.mul_le_mul_right k.factorial (Nat.mul_le_mul_left _ hle1)).trans
          (hfac_eq.trans_le (Nat.factorial_le (by omega)))
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast h1
    have hpow_a : a ^ (2 * (j + 1 + k)) = a ^ 2 * (a ^ 2) ^ j * (a ^ 2) ^ k := by
      rw [show 2 * (j + 1 + k) = 2 + 2 * j + 2 * k by omega, pow_add, pow_add, pow_mul, pow_mul]
    simp only [G, maj1, maj2, norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos ha, Nat.abs_cast,
      abs_of_nonneg (sq_nonneg K), abs_of_nonneg (sq_nonneg θ)]
    calc 2 * ((j + 1 + k).choose (j + 1) : ℝ) * (K ^ 2) ^ (j + 1) * (θ ^ 2) ^ k *
          a ^ (2 * (j + 1 + k)) / (2 * (j + 1 + k)).factorial
        = (2 * (K ^ 2) ^ (j + 1) * (θ ^ 2) ^ k * a ^ (2 * (j + 1 + k))) *
            (((j + 1 + k).choose (j + 1) : ℝ) / (2 * (j + 1 + k)).factorial) := by ring
      _ ≤ (2 * (K ^ 2) ^ (j + 1) * (θ ^ 2) ^ k * a ^ (2 * (j + 1 + k))) *
            (1 / ((j.factorial : ℝ) * k.factorial)) :=
          mul_le_mul_of_nonneg_left hfac_le (by positivity)
      _ = 2 * K ^ 2 * a ^ 2 * ((K ^ 2 * a ^ 2) ^ j / j.factorial) *
            ((θ ^ 2 * a ^ 2) ^ k / k.factorial) := by
          rw [hpow_a, pow_succ (K ^ 2) j, mul_pow, mul_pow]; ring
  have hrow (j : ℕ) : HasSum (fun k : ℕ ↦ G (j, k))
      (c j * ∫ u in (-a)..a, cos (θ * u) * (a ^ 2 - u ^ 2) ^ j) := by
    refine ((hasSum_cos_mul_pow_sq_sub_sq ha θ j).mul_left (c j)).congr_fun fun k ↦ ?_
    rw [integral_pow_mul_sq_sub_sq a k j]
    have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (j + 1) k)
    rw [Nat.add_sub_cancel_left] at hfac
    have h_step1 : (j + 1 + k).factorial = (j + 1 + k) * (k + j).factorial := by
      rw [show j + 1 + k = (k + j) + 1 by omega, Nat.factorial_succ]
    have h_step2 : (2 * (j + 1 + k)).factorial =
        (2 * (j + 1 + k)) * (2 * k + 2 * j + 1).factorial := by
      rw [show 2 * (j + 1 + k) = (2 * k + 2 * j + 1) + 1 by omega, Nat.factorial_succ]
    have hjk1 : ((j + 1 + k : ℕ) : ℝ) ≠ 0 := by positivity
    have hfacR : ((k + j).factorial : ℝ) =
        ((j + 1 + k).choose (j + 1) : ℝ) * (j + 1).factorial * k.factorial / (j + 1 + k : ℕ) := by
      rw [eq_div_iff hjk1, mul_comm ((k + j).factorial : ℝ)]
      exact_mod_cast h_step1.symm.trans hfac.symm
    have hbigR : ((2 * (j + 1 + k)).factorial : ℝ) =
        2 * ((j + 1 + k : ℕ) : ℝ) * (2 * k + 2 * j + 1).factorial := by
      rw [h_step2]; push_cast; ring
    have hpow_a : a ^ (2 * (j + 1 + k)) = a * a ^ (2 * k + 2 * j + 1) := by
      rw [show 2 * (j + 1 + k) = (2 * k + 2 * j + 1) + 1 by omega, pow_succ']
    dsimp only [G, c]
    rw [hfacR, hbigR, hpow_a, pow_succ (K ^ 2) j, div_pow, pow_mul θ 2 k,
      ← mul_pow (-1 : ℝ) (θ ^ 2) k]
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hj1f : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hodd : ((2 * k + 2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hjf, hj1f, hkf, h2kf, hjk1, hodd, h4]
  refine (hasSum_antidiagonal_of_iterated hG_sum hrow hS).congr_fun fun n ↦ ?_
  have hsum_eq : ∑ j ∈ Finset.range (n + 1), G (j, n - j) =
      2 * (∑ j ∈ Finset.range (n + 1),
        (K ^ 2) ^ (j + 1) * (-θ ^ 2) ^ (n - j) * ((n + 1).choose (j + 1) : ℝ)) *
      a ^ (2 * (n + 1)) / (2 * (n + 1)).factorial := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j + 1 + (n - j) = n + 1 := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    dsimp only [G]; rw [hjn]; ring
  have hbinom := Finset.sum_range_succ'
    (fun i : ℕ ↦ (K ^ 2) ^ i * (-θ ^ 2) ^ (n + 1 - i) * ((n + 1).choose i : ℝ)) (n + 1)
  rw [← add_pow (K ^ 2) (-θ ^ 2) (n + 1), ← sub_eq_add_neg] at hbinom
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.succ_sub_succ_eq_sub] at hbinom
  rw [hsum_eq, show ∑ j ∈ Finset.range (n + 1),
      (K ^ 2) ^ (j + 1) * (-θ ^ 2) ^ (n - j) * ((n + 1).choose (j + 1) : ℝ) =
      (K ^ 2 - θ ^ 2) ^ (n + 1) - (-θ ^ 2) ^ (n + 1) by linarith]
  ring

/-- **Finite-interval Fourier transform of `(K a / √(a^2 - u^2)) I_1(K √(a^2 - u^2))`**:
for `0 < a`, `K θ : ℝ`, and *every* `R : ℂ` with `R ^ 2 = K ^ 2 - θ ^ 2` (including `R = 0`),
the integral over `[-a, a]` equals `2 * (cosh(a R) - cos(θ a))`. -/
theorem integral_cexp_mul_besselI_one_div_sqrt {a : ℝ} (ha : 0 < a) (K θ : ℝ) {R : ℂ}
    (hR : R ^ 2 = (K : ℂ) ^ 2 - (θ : ℂ) ^ 2) :
    ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
        ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ) =
      2 * (Complex.cosh (a * R) - Complex.cos (θ * a)) := by
  have hcongr : ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
        ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ) =
      ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) *
        (((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun _ _ ↦ by push_cast; rfl
  rw [hcongr, integral_cexp_mul_ofReal_of_even θ
    (intervalIntegrable_besselI_one_div_sqrt a K) (fun u ↦ by simp)]
  have hC := Complex.hasSum_ofReal.mpr (hasSum_integral_cos_mul_besselI_one_div_sqrt ha K θ)
  have hcosh1 : HasSum (fun n : ℕ ↦ (a * R) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℂ))
      (Complex.cosh (a * R) - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_cosh (a * R))
  have hcos1 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * ((θ : ℂ) * a) ^ (2 * (n + 1)) /
        ((2 * (n + 1)).factorial : ℂ))
      (Complex.cos (θ * a) - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_cos (θ * a))
  have hdiff : HasSum (fun n : ℕ ↦
        (((2 * (((K ^ 2 - θ ^ 2) ^ (n + 1) - (-θ ^ 2) ^ (n + 1)) *
          a ^ (2 * (n + 1)) / (2 * (n + 1)).factorial)) : ℝ) : ℂ))
      (2 * ((Complex.cosh (a * R) - 1) - (Complex.cos (θ * a) - 1))) := by
    refine ((hcosh1.sub hcos1).mul_left 2).congr_fun fun n ↦ ?_
    push_cast
    rw [← hR, mul_pow (a : ℂ) R (2 * (n + 1)), mul_pow (θ : ℂ) (a : ℂ) (2 * (n + 1)),
      pow_mul R 2 (n + 1), pow_mul (θ : ℂ) 2 (n + 1),
      show (-(θ : ℂ) ^ 2) ^ (n + 1) = (-1 : ℂ) ^ (n + 1) * ((θ : ℂ) ^ 2) ^ (n + 1) by
        rw [← mul_pow]; ring]
    ring
  rw [hC.unique hdiff]; ring

/-- Zero-frequency evaluation of the order-one kernel on `[-a, a]` (`0 < a`, all `K : ℝ`):
`∫ u in (-a)..a, (K a / √(a^2 - u^2)) * I_1(K √(a^2 - u^2)) = exp(K a) + exp(-(K a)) - 2`. -/
theorem integral_besselI_one_div_sqrt_sq_sub_sq {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∫ u in (-a)..a, (K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) =
      exp (K * a) + exp (-(K * a)) - 2 := by
  have hc := congrArg Complex.re
    (integral_cexp_mul_besselI_one_div_sqrt ha K 0 (R := (K : ℂ)) (by simp))
  have hlhs : (∫ u in (-a)..a, Complex.exp ((0 : ℝ) * u * Complex.I) *
        ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ)).re =
      ∫ u in (-a)..a, (K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) := by
    have h1 : (fun u : ℝ ↦ Complex.exp ((0 : ℝ) * u * Complex.I) *
          ((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℂ)) =
        fun u : ℝ ↦ (((K * a / √(a ^ 2 - u ^ 2)) * besselI 1 (K * √(a ^ 2 - u ^ 2)) : ℝ) : ℂ) := by
      ext u; push_cast; simp
    rw [h1, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hlhs] at hc
  refine hc.trans ?_
  rw [show (a : ℂ) * (K : ℂ) = ((K * a : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cosh, Complex.ofReal_zero, zero_mul, Complex.cos_zero]
  have hre : ((2 : ℂ) * (((cosh (K * a) : ℝ) : ℂ) - 1)).re = 2 * (cosh (K * a) - 1) := by
    norm_cast
  rw [hre, cosh_eq]; ring

/-! ### 3. Unit-scale evaluations and strict-positivity bounds -/

/-- Explicit evaluation at `a = 1, K = 1`:
`∫ u in (-1)..1, I_0(√(1 - u^2)) = exp 1 - exp (-1)`. -/
theorem integral_besselI_zero_sqrt_one_one :
    ∫ u in (-1 : ℝ)..1, besselI 0 √(1 - u ^ 2) = exp 1 - exp (-1) := by
  simpa using integral_besselI_zero_sqrt_sq_sub_sq zero_lt_one one_ne_zero

/-- Explicit evaluation at `a = 1, K = 1`:
`∫ u in (-1)..1, (1 / √(1 - u^2)) * I_1(√(1 - u^2)) = exp 1 + exp (-1) - 2`. -/
theorem integral_besselI_one_div_sqrt_one_one :
    ∫ u in (-1 : ℝ)..1, (1 / √(1 - u ^ 2)) * besselI 1 √(1 - u ^ 2) =
      exp 1 + exp (-1) - 2 := by
  simpa using integral_besselI_one_div_sqrt_sq_sub_sq zero_lt_one 1

/-- Quantitative quadratic lower bound on `[-a, a]` (`0 < a`, all `K : ℝ`):
`2 * a + K ^ 2 * a ^ 3 / 3 ≤ ∫ u in (-a)..a, I_0(K √(a^2 - u^2))`. -/
theorem two_mul_add_le_integral_besselI_zero_sqrt {a : ℝ} (ha : 0 < a) (K : ℝ) :
    2 * a + K ^ 2 * a ^ 3 / 3 ≤
      ∫ u in (-a)..a, besselI 0 (K * √(a ^ 2 - u ^ 2)) := by
  have hcos := hasSum_integral_cos_mul_besselI_zero_sqrt ha K 0
  simp only [zero_mul, cos_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hcos
  have hle := sum_le_hasSum (Finset.range 2) (fun m _ ↦ by positivity) hcos
  have hsum : ∑ m ∈ Finset.range 2,
      2 * ((K ^ 2) ^ m * a ^ (2 * m + 1) / (2 * m + 1).factorial) =
      2 * a + K ^ 2 * a ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  linarith

/-- Sharp `K = 0` vs `K ≠ 0` dichotomy: for `0 < a`,
`∫ u in (-a)..a, I_0(K √(a^2 - u^2)) = 2 * a ↔ K = 0`. -/
theorem integral_besselI_zero_sqrt_eq_two_mul_iff {a K : ℝ} (ha : 0 < a) :
    ∫ u in (-a)..a, besselI 0 (K * √(a ^ 2 - u ^ 2)) = 2 * a ↔ K = 0 := by
  refine ⟨fun heq ↦ ?_, fun hK ↦ by subst hK; exact integral_besselI_zero_sqrt_sq_sub_sq_zero a⟩
  have hlb := two_mul_add_le_integral_besselI_zero_sqrt ha K
  have hsq : K ^ 2 * a ^ 3 / 3 ≤ 0 := by linarith
  have ha3 : 0 < a ^ 3 := by positivity
  exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg K))

/-- Strict positivity above `2 * a` characterizes `K ≠ 0` for `0 < a`:
`2 * a < ∫ u in (-a)..a, I_0(K √(a^2 - u^2)) ↔ K ≠ 0`. -/
theorem two_mul_lt_integral_besselI_zero_sqrt_iff {a K : ℝ} (ha : 0 < a) :
    2 * a < ∫ u in (-a)..a, besselI 0 (K * √(a ^ 2 - u ^ 2)) ↔ K ≠ 0 := by
  refine ⟨fun hlt hK ↦ ?_, fun hK ↦ ?_⟩
  · subst hK; rw [integral_besselI_zero_sqrt_sq_sub_sq_zero] at hlt; exact lt_irrefl _ hlt
  · have hlb := two_mul_add_le_integral_besselI_zero_sqrt ha K
    have hpos : 0 < K ^ 2 * a ^ 3 / 3 := by positivity
    linarith

end Real

end
