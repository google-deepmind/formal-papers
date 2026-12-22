module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Periodic Jacobi Theta Functions and Heat Semigroup on the Unit Circle

Real-variable and harmonic-analytic theory of the periodic Gaussian and periodic Jacobi theta
functions on $\mathbb{R}$ and on `UnitAddCircle` $= \mathbb{R} / \mathbb{Z}$, together with the
periodic heat semigroup `AddCircle.heatSemigroup`:
1. Real-line `Real.periodicGaussian` and `Real.periodicTheta`: summability, complex Fourier and
   cosine series, Poisson duality, strict positivity, and strict maximum principle at integers.
2. Jacobi triple product for `Real.periodicTheta` via `QCalculus.tsum_jacobi_triple_product_pos`.
3. Circle kernel `AddCircle.periodicTheta` and `AddCircle.heatSemigroup`: unit Haar mass, exact
   Fourier coefficients, convolution law, Fourier eigenfunctions, semigroup property, and uniform
   approximate-identity convergence as $\alpha \to 0^+$.
4. Non-vacuity witnesses at $\alpha = 1$.

## Main declarations

- `Real.periodicGaussian`, `Real.periodicGaussian_def`,
  `Real.periodicGaussian_eq_gaussianLatticeSum`, `Real.summable_periodicGaussian`,
  `Real.periodicGaussian_pos`, `Real.periodicGaussian_add_intCast`, `Real.periodicGaussian_neg`,
  `Real.periodicGaussian_periodic`, `Real.continuous_periodicGaussian`.
- `Real.periodicTheta`, `Real.periodicTheta_def`, `Real.summable_periodicTheta`,
  `Real.periodicTheta_eq_tsum_cexp`, `Real.periodicTheta_eq_cosineSeries`,
  `Real.periodicTheta_zero`, `Real.periodicTheta_periodic`, `Real.periodicTheta_add_intCast`,
  `Real.periodicTheta_neg`, `Real.periodicTheta_eq_periodicGaussian_inv`,
  `Real.periodicGaussian_eq_periodicTheta_inv`, `Real.continuous_periodicTheta`,
  `Real.periodicTheta_pos`, `Real.periodicTheta_le_periodicTheta_zero`,
  `Real.periodicTheta_lt_periodicTheta_zero`, `Real.periodicTheta_eq_periodicTheta_zero_iff`,
  `Real.hasProd_periodicTheta`, `Real.periodicTheta_eq_tprod`,
  `Real.periodicTheta_strictAntiOn_Icc_half`, `Real.periodicTheta_lt_of_mem_Ioo`.
- `AddCircle.periodicTheta`, `AddCircle.periodicTheta_coe`, `AddCircle.continuous_periodicTheta`,
  `AddCircle.periodicTheta_pos`, `AddCircle.periodicTheta_nonneg`, `AddCircle.periodicTheta_neg`,
  `AddCircle.periodicTheta_zero`, `AddCircle.periodicTheta_le_zero`,
  `AddCircle.periodicTheta_lt_zero`, `AddCircle.periodicTheta_eq_real_norm`,
  `AddCircle.periodicTheta_lt_of_norm_lt`, `AddCircle.periodicTheta_le_of_norm_le`,
  `AddCircle.periodicTheta_half_le`, `AddCircle.periodicTheta_half_lt`,
  `AddCircle.integral_periodicTheta`, `Real.intervalIntegral_periodicTheta`,
  `AddCircle.fourierCoeff_periodicTheta`, `AddCircle.periodicTheta_convolution`.
- `AddCircle.heatSemigroup`, `AddCircle.heatSemigroup_def`, `AddCircle.heatSemigroup_const`,
  `AddCircle.heatSemigroup_nonneg`, `AddCircle.continuous_heatSemigroup`,
  `AddCircle.heatSemigroup_add`, `AddCircle.heatSemigroup_fourier_re`,
  `AddCircle.tendstoUniformly_heatSemigroup`, `AddCircle.tendsto_heatSemigroup`,
  `AddCircle.periodicTheta_one_half_pos_lt`, `AddCircle.heatSemigroup_one_fourier_one_re`.

## References

* Markus Faulhuber, Stefan Steinerberger, *Maximal Polarization for Periodic Configurations on
  the Real Line*, arXiv:2305.01532 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Real

/-! ### 1. Real-Line Periodic Gaussian and Periodic Theta Function -/

/-- The periodized Gaussian kernel $\sum_{k \in \mathbb{Z}} e^{-\pi \alpha (x - k)^2}$. -/
def periodicGaussian (α x : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * α * (x - k) ^ 2)

/-- Definitional unfolding of `Real.periodicGaussian`. -/
lemma periodicGaussian_def (α x : ℝ) :
    periodicGaussian α x = ∑' k : ℤ, Real.exp (-Real.pi * α * (x - k) ^ 2) := rfl

private lemma periodicGaussian_term_eq {α : ℝ} (hα : 0 < α) (x : ℝ) (k : ℤ) :
    Real.exp (-Real.pi * α * (x - k) ^ 2) =
      Real.exp (-((k : ℝ) - x) ^ 2 / (2 * (1 / Real.sqrt (2 * Real.pi * α)) ^ 2)) := by
  have hsq : Real.sqrt (2 * Real.pi * α) ^ 2 = 2 * Real.pi * α := Real.sq_sqrt (by positivity)
  congr 1; rw [one_div, inv_pow, hsq]; field_simp [Real.pi_ne_zero, hα.ne']; ring

/-- Bridge from `Real.periodicGaussian` to `Real.gaussianLatticeSum` for $\alpha > 0$. -/
theorem periodicGaussian_eq_gaussianLatticeSum {α : ℝ} (hα : 0 < α) (x : ℝ) :
    periodicGaussian α x = gaussianLatticeSum x (1 / Real.sqrt (2 * Real.pi * α)) := by
  rw [periodicGaussian_def, gaussianLatticeSum_def]
  exact tsum_congr (periodicGaussian_term_eq hα x)

/-- Summability of `Real.periodicGaussian` for $\alpha > 0$. -/
theorem summable_periodicGaussian {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-Real.pi * α * (x - k) ^ 2) := by
  refine (summable_pow_mul_exp_neg_sub_sq 0 x (s := 1 / Real.sqrt (2 * Real.pi * α))
    (by positivity)).congr fun k ↦ ?_
  simpa only [pow_zero, one_mul] using (periodicGaussian_term_eq hα x k).symm

/-- Strict positivity of `Real.periodicGaussian` for $\alpha > 0$. -/
theorem periodicGaussian_pos {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 < periodicGaussian α x := by
  rw [periodicGaussian_eq_gaussianLatticeSum hα x]; exact gaussianLatticeSum_pos x (by positivity)

/-- Integer translation invariance of `Real.periodicGaussian`. -/
@[simp]
theorem periodicGaussian_add_intCast (α x : ℝ) (m : ℤ) :
    periodicGaussian α (x + m) = periodicGaussian α x := by
  rw [periodicGaussian_def, periodicGaussian_def, ← (Equiv.addRight m).tsum_eq]
  exact tsum_congr fun k ↦ by simp only [Equiv.coe_addRight, Int.cast_add]; ring_nf

/-- Evenness of `Real.periodicGaussian` in $x$. -/
@[simp]
theorem periodicGaussian_neg (α x : ℝ) : periodicGaussian α (-x) = periodicGaussian α x := by
  rw [periodicGaussian_def, periodicGaussian_def, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun k ↦ by simp only [Equiv.neg_apply, Int.cast_neg]; ring_nf

/-- $1$-periodicity of `Real.periodicGaussian α`. -/
theorem periodicGaussian_periodic (α : ℝ) : Function.Periodic (periodicGaussian α) 1 := fun x ↦ by
  simpa using periodicGaussian_add_intCast α x 1

/-- Continuity of `Real.periodicGaussian α` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem continuous_periodicGaussian {α : ℝ} (hα : 0 < α) : Continuous (periodicGaussian α) := by
  have hfun : periodicGaussian α =
      fun x ↦ gaussianLatticeSum x (1 / Real.sqrt (2 * Real.pi * α)) :=
    funext (periodicGaussian_eq_gaussianLatticeSum hα)
  rw [hfun]
  exact (contDiff_gaussianLatticeSum (1 / Real.sqrt (2 * Real.pi * α)) (n := 0)).continuous

/-- The periodic real Jacobi theta function
$\sum_{k \in \mathbb{Z}} e^{-\pi \alpha k^2} \cos(2\pi k x)$. -/
def periodicTheta (α x : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * (k : ℝ) * x)

/-- Definitional unfolding of `Real.periodicTheta`. -/
lemma periodicTheta_def (α x : ℝ) :
    periodicTheta α x =
      ∑' k : ℤ, Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * (k : ℝ) * x) :=
  rfl

/-- Summability of `Real.periodicTheta` for $\alpha > 0$. -/
theorem summable_periodicTheta {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Summable fun k : ℤ ↦
      Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  refine (summable_exp_neg_pi_mul_sq_int hα).of_norm_bounded fun k ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
    show -Real.pi * α * (k : ℝ) ^ 2 = -Real.pi * (k : ℝ) ^ 2 * α by ring]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma summable_cexp_periodicTheta {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Summable fun k : ℤ ↦
      Complex.exp (-(Real.pi : ℂ) * α * (k : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * x) := by
  refine (summable_exp_neg_pi_mul_sq_int hα).of_norm_bounded fun k ↦ ?_
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre1 : (-(Real.pi : ℂ) * (α : ℂ) * (k : ℂ) ^ 2).re = -Real.pi * (k : ℝ) ^ 2 * α := by
    norm_cast; ring
  have hre2 : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
  rw [hre1, hre2, Real.exp_zero, mul_one]

/-- Complex exponential Fourier series representation of `Real.periodicTheta` for $\alpha > 0$. -/
theorem periodicTheta_eq_tsum_cexp {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (periodicTheta α x : ℂ) =
      ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * α * (k : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * x) := by
  let f : ℤ → ℂ := fun k ↦
    Complex.exp (-(Real.pi : ℂ) * α * (k : ℂ) ^ 2) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * x)
  have hf_sum : Summable f := summable_cexp_periodicTheta hα x
  have hterm (k : ℤ) : f k =
      ((Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) +
      ((Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * Real.sin (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) *
        Complex.I := by
    dsimp only [f]
    rw [show (-(Real.pi : ℂ) * α * (k : ℂ) ^ 2) = ((-Real.pi * α * (k : ℝ) ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp,
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * x =
        ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have him_odd : ∑' k : ℤ, (f k).im = 0 := by
    have him_neg : ∑' k : ℤ, (f k).im = -(∑' k : ℤ, (f k).im) := by
      conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq fun k ↦ (f k).im]
      rw [← tsum_neg]; refine tsum_congr fun k ↦ ?_
      simp only [Equiv.neg_apply, hterm, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, Complex.ofReal_re, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        Int.cast_neg, neg_sq]
      rw [show 2 * Real.pi * -(k : ℝ) * x = -(2 * Real.pi * (k : ℝ) * x) by ring, Real.sin_neg]
      ring
    linarith
  have hre (k : ℤ) : (f k).re =
      Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * (k : ℝ) * x) := by
    rw [hterm k]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.re_tsum hf_sum, periodicTheta_def]
    exact tsum_congr fun k ↦ (hre k).symm
  · rw [Complex.ofReal_im, Complex.im_tsum hf_sum, him_odd]

/-- One-sided cosine series representation of `Real.periodicTheta` for $\alpha > 0$. -/
theorem periodicTheta_eq_cosineSeries {α : ℝ} (hα : 0 < α) (x : ℝ) :
    periodicTheta α x =
      1 + 2 * ∑' k : ℕ,
        Real.exp (-Real.pi * α * (k + 1 : ℝ) ^ 2) * Real.cos (2 * Real.pi * (k + 1 : ℝ) * x) := by
  let f : ℤ → ℝ := fun k ↦
    Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * (k : ℝ) * x)
  have hf_even : f.Even := fun k ↦ by
    simp only [f, Int.cast_neg, neg_sq]
    rw [show 2 * Real.pi * -(k : ℝ) * x = -(2 * Real.pi * (k : ℝ) * x) by ring, Real.cos_neg]
  have hp : (∑' k : ℕ+, f k) = ∑' k : ℕ, f (k + 1) := tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ f k)
  rw [periodicTheta_def, tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even
    (summable_periodicTheta hα x), hp]
  simp [f, nsmul_eq_mul]

/-- Specialization of `Real.periodicTheta` at $x = 0$: `periodicTheta α 0 = jacobiTheta₃ α`. -/
@[simp]
theorem periodicTheta_zero (α : ℝ) : periodicTheta α 0 = jacobiTheta₃ α := by
  rw [periodicTheta_def, jacobiTheta₃_def]
  exact tsum_congr fun k ↦ by simp only [mul_zero, Real.cos_zero, mul_one]; ring_nf

/-- Integer translation invariance of `Real.periodicTheta`. -/
@[simp]
theorem periodicTheta_add_intCast (α x : ℝ) (m : ℤ) :
    periodicTheta α (x + m) = periodicTheta α x := by
  rw [periodicTheta_def, periodicTheta_def]
  refine tsum_congr fun k ↦ ?_
  have harg : 2 * Real.pi * (k : ℝ) * (x + m) =
      2 * Real.pi * (k : ℝ) * x + (k * m : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- $1$-periodicity of `Real.periodicTheta α`. -/
theorem periodicTheta_periodic (α : ℝ) : Function.Periodic (periodicTheta α) 1 := fun x ↦ by
  simpa using periodicTheta_add_intCast α x 1

/-- Evenness of `Real.periodicTheta` in $x$. -/
@[simp]
theorem periodicTheta_neg (α x : ℝ) : periodicTheta α (-x) = periodicTheta α x := by
  rw [periodicTheta_def, periodicTheta_def]
  exact tsum_congr fun k ↦ by rw [mul_neg, Real.cos_neg]

/-- **Poisson duality** (theta to periodic Gaussian) for $\alpha > 0$. -/
theorem periodicTheta_eq_periodicGaussian_inv {α : ℝ} (hα : 0 < α) (x : ℝ) :
    periodicTheta α x = (1 / Real.sqrt α) * periodicGaussian (1 / α) x := by
  let s : ℝ := Real.sqrt (α / (2 * Real.pi))
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = α / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hgauss : periodicGaussian (1 / α) x = gaussianLatticeSum x s := by
    rw [periodicGaussian_def, gaussianLatticeSum_def]
    exact tsum_congr fun k ↦ by congr 1; rw [hsq]; field_simp [Real.pi_ne_zero, hα.ne']; ring
  have hroot : Real.sqrt (2 * Real.pi) * |s| = Real.sqrt α := by
    rw [abs_of_pos hs, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [Real.pi_ne_zero]
  have hsum :
      (∑' n : ℤ, Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (n : ℝ) * x)) = periodicTheta α x := by
    rw [periodicTheta_def]
    exact tsum_congr fun n ↦ by congr 2; rw [hsq]; field_simp [Real.pi_ne_zero]
  rw [hgauss, gaussianLatticeSum_eq_fourier x s, hroot, hsum]
  field_simp [(Real.sqrt_pos.mpr hα).ne']

/-- **Poisson duality** (periodic Gaussian to theta) for $\alpha > 0$. -/
theorem periodicGaussian_eq_periodicTheta_inv {α : ℝ} (hα : 0 < α) (x : ℝ) :
    periodicGaussian α x = (1 / Real.sqrt α) * periodicTheta (1 / α) x := by
  have h := periodicTheta_eq_periodicGaussian_inv (one_div_pos.mpr hα) x
  have hsqrt : Real.sqrt (1 / α) = 1 / Real.sqrt α := by rw [one_div, one_div, Real.sqrt_inv]
  rw [one_div_one_div, hsqrt, one_div_one_div] at h
  rw [h]; field_simp [(Real.sqrt_pos.mpr hα).ne']

/-- Continuity of `Real.periodicTheta α` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem continuous_periodicTheta {α : ℝ} (hα : 0 < α) : Continuous (periodicTheta α) := by
  have hfun : periodicTheta α = fun x ↦ (1 / Real.sqrt α) * periodicGaussian (1 / α) x :=
    funext (periodicTheta_eq_periodicGaussian_inv hα)
  rw [hfun]; exact continuous_const.mul (continuous_periodicGaussian (one_div_pos.mpr hα))

/-- Strict positivity of `Real.periodicTheta α x` for every $\alpha > 0$ and $x \in \mathbb{R}$. -/
theorem periodicTheta_pos {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 < periodicTheta α x := by
  rw [periodicTheta_eq_periodicGaussian_inv hα x]
  exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hα))
    (periodicGaussian_pos (one_div_pos.mpr hα) x)

/-- Upper bound `periodicTheta α x ≤ periodicTheta α 0` for $\alpha > 0$. -/
theorem periodicTheta_le_periodicTheta_zero {α : ℝ} (hα : 0 < α) (x : ℝ) :
    periodicTheta α x ≤ periodicTheta α 0 := by
  rw [periodicTheta_def, periodicTheta_def]
  refine (summable_periodicTheta hα x).tsum_le_tsum (fun k ↦ ?_) (summable_periodicTheta hα 0)
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

/-- Strict maximum principle at integers: for $\alpha > 0$ and $x \notin \mathbb{Z}$,
`periodicTheta α x < periodicTheta α 0`. -/
theorem periodicTheta_lt_periodicTheta_zero {α x : ℝ} (hα : 0 < α) (hx : ∀ m : ℤ, x ≠ m) :
    periodicTheta α x < periodicTheta α 0 := by
  rw [periodicTheta_def, periodicTheta_def]
  refine (summable_periodicTheta hα x).tsum_lt_tsum (i := (1 : ℤ)) (fun k ↦ ?_) ?_
    (summable_periodicTheta hα 0)
  · simp only [mul_zero, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  · simp only [Int.cast_one, one_pow, mul_one, mul_zero, Real.cos_zero]
    have hcos_lt : Real.cos (2 * Real.pi * x) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h ↦ ?_
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (2 * Real.pi * x)).mp h
      exact hx m (mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith))
    simpa only [mul_one] using mul_lt_mul_of_pos_left hcos_lt (Real.exp_pos (-Real.pi * α))

/-- Characterization of the global maxima of `Real.periodicTheta α` for $\alpha > 0$. -/
theorem periodicTheta_eq_periodicTheta_zero_iff {α x : ℝ} (hα : 0 < α) :
    periodicTheta α x = periodicTheta α 0 ↔ ∃ m : ℤ, x = m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno; exact (periodicTheta_lt_periodicTheta_zero hα hno).ne h
  · rw [hm, ← zero_add (m : ℝ), periodicTheta_add_intCast]

/-! ### 2. Jacobi Triple Product for `Real.periodicTheta` -/

/-- Jacobi triple product (`HasProd` form) for `Real.periodicTheta` ($\alpha > 0$). -/
theorem hasProd_periodicTheta {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasProd
      (fun k : ℕ ↦
        (1 - Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α)) *
          (1 + 2 * Real.cos (2 * Real.pi * x) * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) +
            Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α)))
      (periodicTheta α x) := by
  let r : ℝ := Real.exp (-Real.pi * α)
  let w : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
  let q : ℂ := ((r ^ 2 : ℝ) : ℂ)
  let z : ℂ := (r : ℂ) * w
  have hr_pos : 0 < r := Real.exp_pos _
  have hq_norm : ‖q‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
    exact (sq_lt_one_iff₀ hr_pos.le).mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hq_ne : q ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr_pos.ne')
  have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
  have hlhs : (∑' n : ℤ, q ^ (n * (n - 1) / 2) * z ^ n) = (periodicTheta α x : ℂ) := by
    rw [periodicTheta_eq_tsum_cexp hα x]; refine tsum_congr fun n ↦ ?_
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
    have hdiv : n * (n - 1) / 2 = m := by omega
    have hm_c : (n : ℂ) * ((n : ℂ) - 1) = 2 * (m : ℂ) := by
      exact_mod_cast (by linarith : n * (n - 1) = 2 * m)
    have hq_exp : q = Complex.exp (-2 * (Real.pi : ℂ) * α) := by
      dsimp only [q, r]; rw [← exp_natCast_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hz_exp : z = Complex.exp (-(Real.pi : ℂ) * α + 2 * (Real.pi : ℂ) * Complex.I * x) := by
      dsimp only [z, r, w]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hdiv, hq_exp, hz_exp, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul, ←
        Complex.exp_add,
      ← Complex.exp_add]
    congr 1; linear_combination (Real.pi : ℂ) * (α : ℂ) * hm_c
  have hp1 : TauCeti.qPochhammerInf q q = ∏' k : ℕ, (1 - q ^ (k + 1)) := by
    rw [TauCeti.qPochhammerInf_def]
    have hm1 : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1 + 1) :=
      (TauCeti.multipliable_one_sub_pow_mul hq_norm q).congr fun k ↦ by rw [pow_succ q (k + 1)]
    simpa [pow_succ] using (tprod_eq_zero_mul' (f := fun k : ℕ ↦ 1 - q ^ (k + 1)) hm1).symm
  have hp2 : TauCeti.qPochhammerInf (-z) q = ∏' k : ℕ, (1 + q ^ k * z) := by
    rw [TauCeti.qPochhammerInf_def, sub_neg_eq_add]
    have hm2 : Multipliable fun k : ℕ ↦ 1 + q ^ (k + 1) * z := by
      simpa only [sub_neg_eq_add, mul_neg] using TauCeti.multipliable_one_sub_pow_mul hq_norm (-z)
    simpa using (tprod_eq_zero_mul' (f := fun k : ℕ ↦ 1 + q ^ k * z) hm2).symm
  have hp3 : TauCeti.qPochhammerInf (-q / z) q = ∏' k : ℕ, (1 + q ^ (k + 1) / z) := by
    rw [TauCeti.qPochhammerInf_def]
    have hm3 : Multipliable fun k : ℕ ↦ 1 + q ^ (k + 1 + 1) / z :=
      (TauCeti.multipliable_one_sub_pow_mul hq_norm (-q / z)).congr fun k ↦ by
        rw [pow_succ' q (k + 1)]; ring
    have h3 := (tprod_eq_zero_mul' (f := fun k : ℕ ↦ 1 + q ^ (k + 1) / z) hm3).symm
    convert h3 using 2
    · ring
    · congr 1; funext k; ring
  have hm_f1 : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm 1
  have hm_f2 : Multipliable fun k : ℕ ↦ 1 + q ^ k * z :=
    (TauCeti.multipliable_one_sub_pow_mul hq_norm (-(z / q))).congr fun k ↦ by
      rw [mul_neg, sub_neg_eq_add, pow_succ']; field_simp [hq_ne]
  have hm_f3 : Multipliable fun k : ℕ ↦ 1 + q ^ (k + 1) / z :=
    (TauCeti.multipliable_one_sub_pow_mul hq_norm (-z⁻¹)).congr fun k ↦ by
      rw [mul_neg, sub_neg_eq_add, div_eq_mul_inv]
  let u : ℕ → ℝ := fun k ↦
    (1 - Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α)) *
      (1 + 2 * Real.cos (2 * Real.pi * x) * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) +
        Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α))
  have hfac (k : ℕ) :
      (1 - q ^ (k + 1)) * ((1 + q ^ k * z) * (1 + q ^ (k + 1) / z)) = (u k : ℂ) := by
    have hcos_w : w + w⁻¹ = (2 * Real.cos (2 * Real.pi * x) : ℂ) := by
      dsimp only [w]
      rw [← Complex.exp_neg, show -(↑(2 * Real.pi * x) * Complex.I) =
          ↑(-(2 * Real.pi * x)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_cos]; ring
    have hr_odd : ((r ^ (2 * k + 1) : ℝ) : ℂ) =
        (Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) : ℂ) := by
      dsimp only [r]; rw [← exp_natCast_mul]; congr 2; push_cast; ring
    have hr_sq_odd : (((r ^ (2 * k + 1)) ^ 2 : ℝ) : ℂ) =
        (Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α) : ℂ) := by
      have h1 : (r ^ (2 * k + 1)) ^ 2 = Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α) := by
        dsimp only [r]; rw [← pow_mul, ← exp_natCast_mul]; congr 1; push_cast; ring
      rw [h1]
    have hr_even : q ^ (k + 1) = (Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α) : ℂ) := by
      dsimp only [q, r]; rw [← Complex.ofReal_pow, ← pow_mul, ← exp_natCast_mul]
      congr 2; push_cast; ring
    have hq_k : q ^ k * z = ((r ^ (2 * k + 1) : ℝ) : ℂ) * w := by
      dsimp only [q, z]; push_cast; rw [← pow_mul, pow_succ]; ring
    have hq_div : q ^ (k + 1) / z = ((r ^ (2 * k + 1) : ℝ) : ℂ) * w⁻¹ := by
      have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      dsimp only [q, z]; push_cast
      rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
      field_simp [hr_c, Complex.exp_ne_zero _]
    calc (1 - q ^ (k + 1)) * ((1 + q ^ k * z) * (1 + q ^ (k + 1) / z))
        = (1 - q ^ (k + 1)) * (1 + ((r ^ (2 * k + 1) : ℝ) : ℂ) * (w + w⁻¹) +
            (((r ^ (2 * k + 1)) ^ 2 : ℝ) : ℂ) * (w * w⁻¹)) := by
          rw [hq_k, hq_div]; push_cast; ring
      _ = (u k : ℂ) := by
          rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one, hcos_w, hr_even, hr_odd,
            hr_sq_odd]
          dsimp only [u]; push_cast; ring
  have hm_prod : Multipliable fun k : ℕ ↦ (u k : ℂ) := (hm_f1.mul (hm_f2.mul hm_f3)).congr hfac
  have ht_c : (∏' k : ℕ, (u k : ℂ)) = (periodicTheta α x : ℂ) := by
    rw [← tprod_congr hfac, hm_f1.tprod_mul (hm_f2.mul hm_f3), hm_f2.tprod_mul hm_f3,
      ← hp1, ← hp2, ← hp3, ← mul_assoc, ← QCalculus.tsum_jacobi_triple_product_pos hq_norm hz_ne,
      hlhs]
  have hlim := (Complex.continuous_re.tendsto _).comp (ht_c ▸ hm_prod.hasProd)
  refine hlim.congr' (Eventually.of_forall fun s ↦ ?_)
  simp_rw [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]; rfl

/-- **Jacobi triple product identity for `Real.periodicTheta`** ($\alpha > 0$). -/
theorem periodicTheta_eq_tprod {α : ℝ} (hα : 0 < α) (x : ℝ) :
    periodicTheta α x =
      ∏' k : ℕ,
        (1 - Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α)) *
          (1 + 2 * Real.cos (2 * Real.pi * x) * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) +
            Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α)) :=
  (hasProd_periodicTheta hα x).tprod_eq.symm

private def jacobiTripleFactor (α x : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α)) *
    (1 + 2 * Real.cos (2 * Real.pi * x) * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) +
      Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α))

private lemma jacobiTripleFactor_pos {α : ℝ} (hα : 0 < α) (x : ℝ) (k : ℕ) :
    0 < jacobiTripleFactor α x k := by
  have he1_pos : 0 < 2 * ((k : ℝ) + 1) * Real.pi * α := by positivity
  have he2_pos : 0 < (2 * (k : ℝ) + 1) * Real.pi * α := by positivity
  have he1 : -2 * ((k : ℝ) + 1) * Real.pi * α < 0 := by linarith
  have he2 : -(2 * (k : ℝ) + 1) * Real.pi * α < 0 := by linarith
  have h1 : Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α) < 1 := Real.exp_lt_one_iff.mpr he1
  have hr : Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) < 1 := Real.exp_lt_one_iff.mpr he2
  have hr_pos : 0 < Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) := Real.exp_pos _
  have hcos_ge : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
  have hexp2 : Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α) =
      Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hsq : 0 < (1 - Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hr)
  have hmul : -2 * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) ≤
      2 * Real.cos (2 * Real.pi * x) * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) := by
    have h2 : (-2 : ℝ) ≤ 2 * Real.cos (2 * Real.pi * x) := by linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2 hr_pos.le
  have hfac2 : 0 < 1 + 2 * Real.cos (2 * Real.pi * x) *
      Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) +
      Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α) := by
    rw [hexp2]
    linarith [show (1 - Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α)) ^ 2 =
      1 - 2 * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) +
      Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) ^ 2 by ring]
  exact mul_pos (sub_pos.mpr h1) hfac2

/-- **Strict antitonicity of `Real.periodicTheta`** on `[0, 1 / 2]` for $\alpha > 0$, proved via
the Jacobi triple product (`Real.hasProd_periodicTheta`). -/
theorem periodicTheta_strictAntiOn_Icc_half {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (periodicTheta α) (Set.Icc 0 (1 / 2)) := by
  intro x₁ hx₁ x₂ hx₂ hx
  have hp₁ : HasProd (jacobiTripleFactor α x₁) (periodicTheta α x₁) := hasProd_periodicTheta hα x₁
  have hp₂ : HasProd (jacobiTripleFactor α x₂) (periodicTheta α x₂) := hasProd_periodicTheta hα x₂
  have hcos : Real.cos (2 * Real.pi * x₂) < Real.cos (2 * Real.pi * x₁) := by
    refine Real.strictAntiOn_cos
      ⟨mul_nonneg Real.two_pi_pos.le hx₁.1,
        by have := mul_le_mul_of_nonneg_left hx₁.2 Real.two_pi_pos.le; linarith⟩
      ⟨mul_nonneg Real.two_pi_pos.le hx₂.1,
        by have := mul_le_mul_of_nonneg_left hx₂.2 Real.two_pi_pos.le; linarith⟩ ?_
    exact mul_lt_mul_of_pos_left hx Real.two_pi_pos
  have hu_lt (k : ℕ) : jacobiTripleFactor α x₂ k < jacobiTripleFactor α x₁ k := by
    have he1_pos : 0 < 2 * ((k : ℝ) + 1) * Real.pi * α := by positivity
    have he1 : -2 * ((k : ℝ) + 1) * Real.pi * α < 0 := by linarith
    have h1 : 0 < 1 - Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr he1)
    have h2 : 0 < Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) := Real.exp_pos _
    have hmul : 2 * Real.cos (2 * Real.pi * x₂) * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) <
        2 * Real.cos (2 * Real.pi * x₁) * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) :=
      mul_lt_mul_of_pos_right (by linarith) h2
    dsimp only [jacobiTripleFactor]
    exact mul_lt_mul_of_pos_left (by linarith) h1
  have ht₁ :
      Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range (N + 1), jacobiTripleFactor α x₁ k)
        atTop (nhds (periodicTheta α x₁)) :=
    hp₁.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have ht₂ :
      Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range (N + 1), jacobiTripleFactor α x₂ k)
        atTop (nhds (periodicTheta α x₂)) :=
    hp₂.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have h0₁_pos : 0 < jacobiTripleFactor α x₁ 0 := jacobiTripleFactor_pos hα x₁ 0
  have h0₂_pos : 0 < jacobiTripleFactor α x₂ 0 := jacobiTripleFactor_pos hα x₂ 0
  let c : ℝ := jacobiTripleFactor α x₂ 0 / jacobiTripleFactor α x₁ 0
  have hc_lt : c < 1 := (div_lt_one h0₁_pos).mpr (hu_lt 0)
  have hle_partial (N : ℕ) :
      (∏ k ∈ Finset.range (N + 1), jacobiTripleFactor α x₂ k) ≤
        c * ∏ k ∈ Finset.range (N + 1), jacobiTripleFactor α x₁ k := by
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have htail :
        ∀ m : ℕ,
          (∏ k ∈ Finset.range m, jacobiTripleFactor α x₂ (k + 1)) ≤
            ∏ k ∈ Finset.range m, jacobiTripleFactor α x₁ (k + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (hu_lt (m + 1)).le
          (jacobiTripleFactor_pos hα x₂ (m + 1)).le
          (Finset.prod_nonneg fun k _ ↦ (jacobiTripleFactor_pos hα x₁ (k + 1)).le)
    have hmul := mul_le_mul_of_nonneg_left (htail N) h0₂_pos.le
    calc
      (∏ k ∈ Finset.range N, jacobiTripleFactor α x₂ (k + 1)) * jacobiTripleFactor α x₂ 0
          = jacobiTripleFactor α x₂ 0 * ∏ k ∈ Finset.range N, jacobiTripleFactor α x₂ (k + 1) :=
        mul_comm _ _
      _ ≤ jacobiTripleFactor α x₂ 0 * ∏ k ∈ Finset.range N, jacobiTripleFactor α x₁ (k + 1) :=
        hmul
      _ = c * ((∏ k ∈ Finset.range N, jacobiTripleFactor α x₁ (k + 1)) *
            jacobiTripleFactor α x₁ 0) := by
        dsimp only [c]
        rw [mul_comm (∏ k ∈ Finset.range N, jacobiTripleFactor α x₁ (k + 1)) _,
          ← mul_assoc, div_mul_cancel₀ _ h0₁_pos.ne']
  have hle_lim : periodicTheta α x₂ ≤ c * periodicTheta α x₁ :=
    le_of_tendsto_of_tendsto' ht₂ (ht₁.const_mul c) hle_partial
  have hpos₁ : 0 < periodicTheta α x₁ := periodicTheta_pos hα x₁
  exact hle_lim.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc_lt hpos₁)

/-- Symmetric open-interval comparison for `Real.periodicTheta`: for $\alpha > 0$,
$0 \le x_0 < 1/2$, and $y \in (x_0, 1 - x_0)$, `periodicTheta α y < periodicTheta α x₀`. -/
theorem periodicTheta_lt_of_mem_Ioo {α x₀ y : ℝ} (hα : 0 < α) (hx₀0 : 0 ≤ x₀)
    (hx₀1 : x₀ < 1 / 2) (hy1 : x₀ < y) (hy2 : y < 1 - x₀) :
    periodicTheta α y < periodicTheta α x₀ := by
  rcases le_or_gt y (1 / 2) with hy | hy
  · exact periodicTheta_strictAntiOn_Icc_half hα ⟨hx₀0, hx₀1.le⟩ ⟨by linarith, hy⟩ hy1
  · have hsym : periodicTheta α y = periodicTheta α (1 - y) := by
      have h1 : periodicTheta α (1 - y) = periodicTheta α (-y + (1 : ℤ)) := by
        congr 1; push_cast; ring
      rw [h1, periodicTheta_add_intCast, periodicTheta_neg]
    rw [hsym]
    exact periodicTheta_strictAntiOn_Icc_half hα ⟨hx₀0, hx₀1.le⟩ ⟨by linarith, by linarith⟩
      (by linarith)

end Real

/-! ### 3. Periodic Theta and Heat Semigroup on `UnitAddCircle` -/

namespace AddCircle

/-- The periodic Jacobi theta kernel lifted to `UnitAddCircle` $= \mathbb{R} / \mathbb{Z}$. -/
def periodicTheta (α : ℝ) : UnitAddCircle → ℝ :=
  (Real.periodicTheta_periodic α).lift

/-- Pointwise evaluation of `AddCircle.periodicTheta` on real representatives. -/
@[simp]
theorem periodicTheta_coe (α x : ℝ) :
    periodicTheta α (x : UnitAddCircle) = Real.periodicTheta α x := rfl

/-- Continuity of `AddCircle.periodicTheta α` on `UnitAddCircle` for $\alpha > 0$. -/
theorem continuous_periodicTheta {α : ℝ} (hα : 0 < α) : Continuous (periodicTheta α) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (Real.continuous_periodicTheta hα)

/-- Strict positivity of `AddCircle.periodicTheta α x` for $\alpha > 0$. -/
theorem periodicTheta_pos {α : ℝ} (hα : 0 < α) (x : UnitAddCircle) : 0 < periodicTheta α x := by
  induction x using QuotientAddGroup.induction_on with | H t => exact Real.periodicTheta_pos hα t

/-- Nonnegativity of `AddCircle.periodicTheta α x` for $\alpha > 0$. -/
theorem periodicTheta_nonneg {α : ℝ} (hα : 0 < α) (x : UnitAddCircle) : 0 ≤ periodicTheta α x :=
  (periodicTheta_pos hα x).le

/-- Evenness of `AddCircle.periodicTheta` on `UnitAddCircle`. -/
@[simp]
theorem periodicTheta_neg (α : ℝ) (x : UnitAddCircle) :
    periodicTheta α (-x) = periodicTheta α x := by
  induction x using QuotientAddGroup.induction_on with | H t =>
  rw [← AddCircle.coe_neg, periodicTheta_coe, periodicTheta_coe, Real.periodicTheta_neg]

/-- Evaluation of `AddCircle.periodicTheta` at $0$: `periodicTheta α 0 = Real.jacobiTheta₃ α`. -/
@[simp]
theorem periodicTheta_zero (α : ℝ) : periodicTheta α 0 = Real.jacobiTheta₃ α := by
  rw [← AddCircle.coe_zero, periodicTheta_coe, Real.periodicTheta_zero]

/-- Upper bound `AddCircle.periodicTheta α x ≤ AddCircle.periodicTheta α 0` for $\alpha > 0$. -/
theorem periodicTheta_le_zero {α : ℝ} (hα : 0 < α) (x : UnitAddCircle) :
    periodicTheta α x ≤ periodicTheta α 0 := by
  induction x using QuotientAddGroup.induction_on with | H t =>
  rw [periodicTheta_coe, ← AddCircle.coe_zero, periodicTheta_coe]
  exact Real.periodicTheta_le_periodicTheta_zero hα t

/-- Strict maximum principle on `UnitAddCircle` for $\alpha > 0$ and $x \neq 0$. -/
theorem periodicTheta_lt_zero {α : ℝ} (hα : 0 < α) {x : UnitAddCircle} (hx : x ≠ 0) :
    periodicTheta α x < periodicTheta α 0 := by
  induction x using QuotientAddGroup.induction_on with | H t =>
  rw [periodicTheta_coe, ← AddCircle.coe_zero, periodicTheta_coe]
  refine Real.periodicTheta_lt_periodicTheta_zero hα fun m hm ↦ hx ?_
  rw [hm, AddCircle.coe_eq_zero_iff]; exact ⟨m, by simp⟩

/-- Representation of `AddCircle.periodicTheta α x` in terms of the circle quotient norm
`‖x‖ ∈ [0, 1 / 2]`. -/
theorem periodicTheta_eq_real_norm (α : ℝ) (x : UnitAddCircle) :
    periodicTheta α x = Real.periodicTheta α ‖x‖ := by
  let t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) x).val
  have ht_coe : (t : UnitAddCircle) = x :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -1 / 2) (y := x)
  have ht_mem : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2) x).property
  have ht_abs : |t| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]; exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hnorm : ‖x‖ = |t| := by
    rw [← ht_coe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr ht_abs]
  rw [hnorm, ← ht_coe, periodicTheta_coe]
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
  · rw [abs_of_nonpos ht0, Real.periodicTheta_neg]

/-- Strict norm antitonicity of `AddCircle.periodicTheta α`: if `‖x‖ < ‖y‖`, then
`periodicTheta α y < periodicTheta α x` ($\alpha > 0$). -/
theorem periodicTheta_lt_of_norm_lt {α : ℝ} (hα : 0 < α) {x y : UnitAddCircle}
    (hxy : ‖x‖ < ‖y‖) : periodicTheta α y < periodicTheta α x := by
  rw [periodicTheta_eq_real_norm, periodicTheta_eq_real_norm]
  have hx : ‖x‖ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨norm_nonneg x, by simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero⟩
  have hy : ‖y‖ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨norm_nonneg y, by simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero⟩
  exact Real.periodicTheta_strictAntiOn_Icc_half hα hx hy hxy

/-- Norm antitonicity of `AddCircle.periodicTheta α`: if `‖x‖ ≤ ‖y‖`, then
`periodicTheta α y ≤ periodicTheta α x` ($\alpha > 0$). -/
theorem periodicTheta_le_of_norm_le {α : ℝ} (hα : 0 < α) {x y : UnitAddCircle}
    (hxy : ‖x‖ ≤ ‖y‖) : periodicTheta α y ≤ periodicTheta α x := by
  rcases eq_or_lt_of_le hxy with heq | hlt
  · rw [periodicTheta_eq_real_norm, periodicTheta_eq_real_norm, heq]
  · exact (periodicTheta_lt_of_norm_lt hα hlt).le

/-- Global minimum of `AddCircle.periodicTheta α` at `1 / 2` ($\alpha > 0$). -/
theorem periodicTheta_half_le {α : ℝ} (hα : 0 < α) (x : UnitAddCircle) :
    periodicTheta α ((1 / 2 : ℝ) : UnitAddCircle) ≤ periodicTheta α x := by
  refine periodicTheta_le_of_norm_le hα ?_
  have h1 : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have h2 : ‖x‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x) one_ne_zero
  linarith

/-- Strict global minimum of `AddCircle.periodicTheta α` at `1 / 2` for `x ≠ 1 / 2`
($\alpha > 0$). -/
theorem periodicTheta_half_lt {α : ℝ} (hα : 0 < α) {x : UnitAddCircle}
    (hx : x ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    periodicTheta α ((1 / 2 : ℝ) : UnitAddCircle) < periodicTheta α x := by
  refine periodicTheta_lt_of_norm_lt hα ?_
  have h1 : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have h2 : ‖x‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x) one_ne_zero
  rw [h1]
  refine lt_of_le_of_ne h2 fun hnorm ↦ hx ?_
  let t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) x).val
  have ht_coe : (t : UnitAddCircle) = x :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -1 / 2) (y := x)
  have ht_mem : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2) x).property
  have ht_abs : |t| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]; exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hnt : ‖x‖ = |t| := by
    rw [← ht_coe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr ht_abs]
  rw [hnt] at hnorm
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2) |>.mp hnorm with ht_eq | ht_neg
  · rw [ht_eq] at ht_coe
    exact ht_coe.symm
  · linarith [ht_mem.1]

private lemma haarAddCircle_unit_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma ofReal_periodicTheta_eq_tsum_fourier {α : ℝ} (hα : 0 < α) (x : UnitAddCircle) :
    (periodicTheta α x : ℂ) =
      ∑' n : ℤ, (Real.exp (-Real.pi * α * (n : ℝ) ^ 2) : ℂ) * fourier n x := by
  induction x using QuotientAddGroup.induction_on with | H t =>
  rw [periodicTheta_coe, Real.periodicTheta_eq_tsum_cexp hα t]
  refine tsum_congr fun n ↦ ?_
  rw [fourier_coe_apply, Complex.ofReal_exp]
  simp only [Complex.ofReal_one, div_one]; congr 1; push_cast; ring

private lemma fourier_sub_apply (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x - y) = fourier n x * fourier (-n) y := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, smul_neg, ← neg_smul]

/-- Exact Fourier coefficients of `AddCircle.periodicTheta α` on `UnitAddCircle` for
$\alpha > 0$. -/
theorem fourierCoeff_periodicTheta {α : ℝ} (hα : 0 < α) (n : ℤ) :
    fourierCoeff (fun x : UnitAddCircle ↦ (periodicTheta α x : ℂ)) n =
      (Real.exp (-Real.pi * α * (n : ℝ) ^ 2) : ℂ) := by
  let c : ℤ → ℂ := fun k ↦ (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ)
  have hc_norm : Summable fun k : ℤ ↦ ‖c k‖ := by
    refine (Real.summable_exp_neg_pi_mul_sq_int hα).congr fun k ↦ ?_
    dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; congr 1; ring
  have hhas (x : UnitAddCircle) :
      HasSum (fun k : ℤ ↦ fourier k x • c k) (periodicTheta α x : ℂ) := by
    have hsumm : Summable fun k : ℤ ↦ fourier k x • c k := by
      refine hc_norm.of_norm_bounded fun k ↦ ?_
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    have hval : (∑' k : ℤ, fourier k x • c k) = (periodicTheta α x : ℂ) := by
      rw [ofReal_periodicTheta_eq_tsum_fourier hα x]
      exact tsum_congr fun k ↦ by simp only [c, smul_eq_mul, mul_comm]
    exact hval ▸ hsumm.hasSum
  exact congrFun (fourierCoeff_eq_of_hasSum_of_summable_norm hhas hc_norm) n

/-- Unit Haar mass of `AddCircle.periodicTheta α` on `UnitAddCircle` for $\alpha > 0$. -/
theorem integral_periodicTheta {α : ℝ} (hα : 0 < α) :
    ∫ x : UnitAddCircle, periodicTheta α x ∂AddCircle.haarAddCircle = 1 := by
  have hc := fourierCoeff_periodicTheta hα 0
  rw [fourierCoeff] at hc
  simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul, Int.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
    Complex.ofReal_one] at hc
  rw [integral_complex_ofReal] at hc
  exact Complex.ofReal_injective hc

end AddCircle

namespace Real

/-- Unit-interval integral of `Real.periodicTheta α` over $[0, 1]$ for $\alpha > 0$. -/
theorem intervalIntegral_periodicTheta {α : ℝ} (hα : 0 < α) :
    ∫ x in (0 : ℝ)..1, Real.periodicTheta α x = 1 := by
  have h := AddCircle.integral_periodicTheta hα
  rw [AddCircle.haarAddCircle_unit_eq_volume, ← UnitAddCircle.intervalIntegral_preimage 0,
    zero_add] at h
  simpa only [AddCircle.periodicTheta_coe] using h

end Real

namespace AddCircle

/-- **Theta-kernel convolution identity** on `UnitAddCircle` for $\alpha, \beta > 0$. -/
theorem periodicTheta_convolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : UnitAddCircle) :
    ∫ y : UnitAddCircle, periodicTheta α (x - y) * periodicTheta β y ∂AddCircle.haarAddCircle =
      periodicTheta (α + β) x := by
  let g : ℤ → UnitAddCircle → ℂ := fun n y ↦
    ((Real.exp (-Real.pi * α * (n : ℝ) ^ 2) : ℝ) : ℂ) * fourier n x *
      (fourier (-n) y * (periodicTheta β y : ℂ))
  have hg_int (n : ℤ) : Integrable (g n) AddCircle.haarAddCircle :=
    (continuous_const.mul ((fourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp (continuous_periodicTheta hβ)))
    ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_norm : Summable fun n : ℤ ↦ ∫ y : UnitAddCircle, ‖g n y‖ ∂AddCircle.haarAddCircle := by
    have heq (n : ℤ) : (∫ y : UnitAddCircle, ‖g n y‖ ∂AddCircle.haarAddCircle) =
        Real.exp (-Real.pi * α * (n : ℝ) ^ 2) := by
      have hpt (y : UnitAddCircle) : ‖g n y‖ =
          Real.exp (-Real.pi * α * (n : ℝ) ^ 2) * periodicTheta β y := by
        dsimp only [g]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, fourier_apply, Circle.norm_coe, mul_one,
          fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (periodicTheta_nonneg hβ y)]
      simp_rw [hpt, integral_const_mul, integral_periodicTheta hβ, mul_one]
    simp_rw [heq]; exact (Real.summable_exp_neg_pi_mul_sq_int hα).congr fun n ↦ by congr 1; ring
  have htsum_pt (y : UnitAddCircle) :
      ∑' n : ℤ, g n y = (periodicTheta α (x - y) : ℂ) * (periodicTheta β y : ℂ) := by
    have hts : (∑' n : ℤ, g n y) =
        (∑' n : ℤ, (Real.exp (-Real.pi * α * (n : ℝ) ^ 2) : ℂ) * fourier n (x - y)) *
          (periodicTheta β y : ℂ) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun n ↦ by dsimp only [g]; rw [fourier_sub_apply n x y]; ring
    rw [hts, ← ofReal_periodicTheta_eq_tsum_fourier hα (x - y)]
  have hterm (n : ℤ) :
      ∫ y : UnitAddCircle, g n y ∂AddCircle.haarAddCircle =
        (Real.exp (-Real.pi * (α + β) * (n : ℝ) ^ 2) : ℂ) * fourier n x := by
    have hcoeff := fourierCoeff_periodicTheta hβ n
    rw [fourierCoeff] at hcoeff; simp only [smul_eq_mul] at hcoeff
    calc ∫ y : UnitAddCircle, g n y ∂AddCircle.haarAddCircle
        = ((Real.exp (-Real.pi * α * (n : ℝ) ^ 2) : ℝ) : ℂ) * fourier n x *
            ∫ y : UnitAddCircle, fourier (-n) y * (periodicTheta β y : ℂ)
              ∂AddCircle.haarAddCircle := by simp_rw [g, integral_const_mul]
      _ = ((Real.exp (-Real.pi * α * (n : ℝ) ^ 2) : ℝ) : ℂ) * fourier n x *
            (Real.exp (-Real.pi * β * (n : ℝ) ^ 2) : ℂ) := by rw [hcoeff]
      _ = (Real.exp (-Real.pi * (α + β) * (n : ℝ) ^ 2) : ℂ) * fourier n x := by
          rw [mul_right_comm]; congr 1; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hc : ((∫ y : UnitAddCircle, periodicTheta α (x - y) * periodicTheta β y
      ∂AddCircle.haarAddCircle : ℝ) : ℂ) = (periodicTheta (α + β) x : ℂ) := by
    rw [← integral_complex_ofReal]
    calc ∫ y : UnitAddCircle, ((periodicTheta α (x - y) * periodicTheta β y : ℝ) : ℂ)
          ∂AddCircle.haarAddCircle
        = ∫ y : UnitAddCircle, ∑' n : ℤ, g n y ∂AddCircle.haarAddCircle :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only; rw [htsum_pt y, Complex.ofReal_mul])
      _ = ∑' n : ℤ, ∫ y : UnitAddCircle, g n y ∂AddCircle.haarAddCircle :=
          (integral_tsum_of_summable_integral_norm hg_int hg_norm).symm
      _ = ∑' n : ℤ, (Real.exp (-Real.pi * (α + β) * (n : ℝ) ^ 2) : ℂ) * fourier n x :=
          tsum_congr hterm
      _ = (periodicTheta (α + β) x : ℂ) :=
          (ofReal_periodicTheta_eq_tsum_fourier (add_pos hα hβ) x).symm
  exact Complex.ofReal_injective hc

/-- The periodic heat semigroup on `UnitAddCircle`. -/
def heatSemigroup (α : ℝ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  ∫ y : UnitAddCircle, periodicTheta α (x - y) * f y ∂AddCircle.haarAddCircle

/-- Definitional unfolding of `AddCircle.heatSemigroup`. -/
lemma heatSemigroup_def (α : ℝ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    heatSemigroup α f x =
      ∫ y : UnitAddCircle, periodicTheta α (x - y) * f y ∂AddCircle.haarAddCircle := rfl

/-- Constant reproduction of `AddCircle.heatSemigroup` for $\alpha > 0$. -/
@[simp]
theorem heatSemigroup_const {α : ℝ} (hα : 0 < α) (c : ℝ) (x : UnitAddCircle) :
    heatSemigroup α (fun _ ↦ c) x = c := by
  rw [heatSemigroup_def, integral_mul_const, integral_sub_left_eq_self (periodicTheta α),
    integral_periodicTheta hα, one_mul]

/-- Positivity preservation of `AddCircle.heatSemigroup` for $\alpha > 0$. -/
theorem heatSemigroup_nonneg {α : ℝ} (hα : 0 < α) {f : UnitAddCircle → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : UnitAddCircle) : 0 ≤ heatSemigroup α f x := by
  rw [heatSemigroup_def]
  exact integral_nonneg fun y ↦ mul_nonneg (periodicTheta_nonneg hα _) (hf y)

/-- Continuity of `AddCircle.heatSemigroup α f` when $\alpha > 0$ and `f` is continuous. -/
theorem continuous_heatSemigroup {α : ℝ} (hα : 0 < α) {f : UnitAddCircle → ℝ}
    (hf : Continuous f) : Continuous (heatSemigroup α f) := by
  have hfun : heatSemigroup α f = fun x : UnitAddCircle ↦
      ∫ y : UnitAddCircle, periodicTheta α (x - y) * f y ∂AddCircle.haarAddCircle :=
    funext (heatSemigroup_def α f)
  rw [hfun]
  have hbound_int : Integrable (fun y : UnitAddCircle ↦ periodicTheta α 0 * |f y|)
      AddCircle.haarAddCircle :=
    (continuous_const.mul hf.abs).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine continuous_of_dominated (bound := fun y ↦ periodicTheta α 0 * |f y|) ?_ ?_
    hbound_int ?_
  · intro x
    exact ((continuous_periodicTheta hα).comp (continuous_const.sub continuous_id) |>.mul hf
      ).aestronglyMeasurable
  · intro x; refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicTheta_nonneg hα _)]
    exact mul_le_mul_of_nonneg_right (periodicTheta_le_zero hα _) (abs_nonneg _)
  · exact Eventually.of_forall fun y ↦
      ((continuous_periodicTheta hα).comp (continuous_id.sub continuous_const)).mul_const _

/-- **Semigroup property of `AddCircle.heatSemigroup`** for $\alpha, \beta > 0$ and Haar
integrable $f : \mathbb{R}/\mathbb{Z} \to \mathbb{R}$. -/
theorem heatSemigroup_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : UnitAddCircle → ℝ} (hf : Integrable f AddCircle.haarAddCircle) :
    heatSemigroup α (heatSemigroup β f) = heatSemigroup (α + β) f := by
  ext x
  rw [heatSemigroup_def, heatSemigroup_def]; simp_rw [heatSemigroup_def, ← integral_const_mul]
  let F : UnitAddCircle → UnitAddCircle → ℝ := fun y z ↦
    periodicTheta α (x - y) * (periodicTheta β (y - z) * f z)
  have hF_int : Integrable (Function.uncurry F)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    have hsnd : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ f p.2)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
      hf.comp_snd AddCircle.haarAddCircle
    have hker : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
        periodicTheta α (x - p.1) * periodicTheta β (p.1 - p.2) :=
      ((continuous_periodicTheta hα).comp (continuous_const.sub continuous_fst)).mul
        ((continuous_periodicTheta hβ).comp (continuous_fst.sub continuous_snd))
    have hrew : Function.uncurry F = fun p : UnitAddCircle × UnitAddCircle ↦
        (periodicTheta α (x - p.1) * periodicTheta β (p.1 - p.2)) * f p.2 := by
      ext ⟨y, z⟩; dsimp only [Function.uncurry_apply_pair, F]; ring
    rw [hrew]
    refine hsnd.bdd_mul (c := periodicTheta α 0 * periodicTheta β 0)
      hker.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicTheta_nonneg hα _),
      abs_of_nonneg (periodicTheta_nonneg hβ _)]
    exact mul_le_mul (periodicTheta_le_zero hα _) (periodicTheta_le_zero hβ _)
      (periodicTheta_nonneg hβ _) (periodicTheta_nonneg hα 0)
  rw [integral_integral_swap hF_int]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hrew (y : UnitAddCircle) : F y z = (periodicTheta α (x - y) * periodicTheta β (y - z)) *
      f z := by dsimp only [F]; ring
  simp_rw [hrew, integral_mul_const]; congr 1
  calc ∫ y : UnitAddCircle, periodicTheta α (x - y) * periodicTheta β (y - z)
        ∂AddCircle.haarAddCircle
      = ∫ y : UnitAddCircle, periodicTheta α (x - (y + z)) * periodicTheta β (y + z - z)
          ∂AddCircle.haarAddCircle :=
        (integral_add_right_eq_self
          (fun y ↦ periodicTheta α (x - y) * periodicTheta β (y - z)) z).symm
    _ = ∫ y : UnitAddCircle, periodicTheta α ((x - z) - y) * periodicTheta β y
          ∂AddCircle.haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [show x - (y + z) = (x - z) - y by abel, add_sub_cancel_right])
    _ = periodicTheta (α + β) (x - z) := periodicTheta_convolution hα hβ (x - z)

/-- Eigenfunction action of `AddCircle.heatSemigroup` on real Fourier cosine modes. -/
theorem heatSemigroup_fourier_re {α : ℝ} (hα : 0 < α) (n : ℤ) (x : UnitAddCircle) :
    heatSemigroup α (fun y ↦ (fourier n y).re) x =
      Real.exp (-Real.pi * α * (n : ℝ) ^ 2) * (fourier n x).re := by
  have hint_c : Integrable (fun u : UnitAddCircle ↦
      (periodicTheta α u : ℂ) * fourier n (x - u)) AddCircle.haarAddCircle :=
    ((Complex.continuous_ofReal.comp (continuous_periodicTheta hα)).mul
      ((fourier n).continuous.comp (continuous_const.sub continuous_id))
    ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : (∫ u : UnitAddCircle, (periodicTheta α u : ℂ) * fourier n (x - u)
      ∂AddCircle.haarAddCircle).re = heatSemigroup α (fun y ↦ (fourier n y).re) x := by
    change Complex.reCLM (∫ u : UnitAddCircle, (periodicTheta α u : ℂ) * fourier n (x - u)
      ∂AddCircle.haarAddCircle) = heatSemigroup α (fun y ↦ (fourier n y).re) x
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    simp_rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
    rw [heatSemigroup_def, ← integral_sub_left_eq_self
      (fun u ↦ periodicTheta α u * (fourier n (x - u)).re) AddCircle.haarAddCircle x]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; simp [sub_sub_cancel])
  have hval : ∫ u : UnitAddCircle, (periodicTheta α u : ℂ) * fourier n (x - u)
      ∂AddCircle.haarAddCircle =
      (Real.exp (-Real.pi * α * (n : ℝ) ^ 2) : ℂ) * fourier n x := by
    calc ∫ u : UnitAddCircle, (periodicTheta α u : ℂ) * fourier n (x - u)
          ∂AddCircle.haarAddCircle
        = ∫ u : UnitAddCircle, fourier n x * (fourier (-n) u * (periodicTheta α u : ℂ))
            ∂AddCircle.haarAddCircle :=
          integral_congr_ae (Eventually.of_forall fun u ↦ by
            dsimp only; rw [fourier_sub_apply n x u]; ring)
      _ = fourier n x * ∫ u : UnitAddCircle, fourier (-n) u * (periodicTheta α u : ℂ)
            ∂AddCircle.haarAddCircle := integral_const_mul _ _
      _ = fourier n x * fourierCoeff (fun u : UnitAddCircle ↦ (periodicTheta α u : ℂ)) n := rfl
      _ = (Real.exp (-Real.pi * α * (n : ℝ) ^ 2) : ℂ) * fourier n x := by
          rw [fourierCoeff_periodicTheta hα n, mul_comm]
  rw [← hre, hval, Complex.re_ofReal_mul]

private lemma periodicTheta_le_off_ball {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hδ : 0 < δ) {y : UnitAddCircle} (hy : y ∉ Metric.ball (0 : UnitAddCircle) δ) :
    periodicTheta α y ≤
      (1 + ∑' k : ℤ, Real.exp (-Real.pi / 8 * (k : ℝ) ^ 2)) *
        ((Real.sqrt α)⁻¹ * Real.exp (-(min (Real.pi * δ ^ 2) (Real.pi / 8)) / α)) := by
  let t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) y).val
  have ht_coe : (t : UnitAddCircle) = y :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -1 / 2) (y := y)
  have ht_mem : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
      (AddCircle.equivIoc (1 : ℝ) (-1 / 2) y).property
  have ht_abs : |t| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]; exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hy_norm : δ ≤ |t| := by
    have hnorm : ‖y‖ = |t| := by
      rw [← ht_coe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr ht_abs]
    rw [← hnorm]; simpa [Metric.mem_ball, dist_zero_right] using hy
  let c : ℝ := min (Real.pi * δ ^ 2) (Real.pi / 8)
  have hsum_tail : Summable fun k : ℤ ↦ Real.exp (-Real.pi / 8 * (k : ℝ) ^ 2) :=
    (Real.summable_exp_neg_pi_mul_sq_int (by norm_num : (0 : ℝ) < 1 / 8)).congr fun k ↦ by
      congr 1; ring
  have hsum_pg : Summable fun k : ℤ ↦ Real.exp (-Real.pi * (1 / α) * (t - k) ^ 2) :=
    Real.summable_periodicGaussian (one_div_pos.mpr hα) t
  let S : ℝ := ∑' k : ℤ, Real.exp (-Real.pi / 8 * (k : ℝ) ^ 2)
  have hterm0 : Real.exp (-Real.pi * (1 / α) * (t - (0 : ℤ)) ^ 2) ≤ Real.exp (-c / α) := by
    refine Real.exp_le_exp.mpr ?_
    have h2 : δ ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hδ.le hy_norm 2
    have h3 : c ≤ Real.pi * t ^ 2 :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le)
    rw [show -Real.pi * (1 / α) * (t - (0 : ℤ)) ^ 2 = -(Real.pi * t ^ 2 / α) by simp; ring,
      neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right h3 hα.le
  have hterm_nz (k : ℤ) (hk : k ≠ 0) :
      Real.exp (-Real.pi * (1 / α) * (t - k) ^ 2) ≤
        Real.exp (-c / α) * Real.exp (-Real.pi / 8 * (k : ℝ) ^ 2) := by
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hk_sq : (k : ℝ) ^ 2 / 4 ≤ (t - k) ^ 2 := by
      have htri : |(k : ℝ)| - |t| ≤ |t - k| := by
        have := abs_sub_abs_le_abs_sub (k : ℝ) t; rwa [abs_sub_comm (k : ℝ) t] at this
      have ht_half : |t| ≤ 1 / 2 := by simpa using ht_abs
      have hk_half : |(k : ℝ)| / 2 ≤ |t - k| := by linarith
      rw [← sq_abs (t - k), ← sq_abs (k : ℝ)]; nlinarith [abs_nonneg (k : ℝ), abs_nonneg (t - k)]
    have h14 : (1 / 4 : ℝ) ≤ (t - k) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by rw [← sq_abs (k : ℝ)]; nlinarith
      linarith
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hpart1 : c / α ≤ Real.pi / (2 * α) * (t - k) ^ 2 :=
      (div_le_div_of_nonneg_right ((min_le_right _ _).trans
        (by nlinarith [Real.pi_pos] : Real.pi / 8 ≤ Real.pi / 2 * (t - k) ^ 2)) hα.le).trans_eq
        (by ring)
    have hpart2 : Real.pi / 8 * (k : ℝ) ^ 2 ≤ Real.pi / (2 * α) * (t - k) ^ 2 :=
      ((by nlinarith [Real.pi_pos] : Real.pi / 8 * (k : ℝ) ^ 2 ≤ Real.pi / 2 * (t - k) ^ 2).trans
        (le_div_self (by positivity) hα hα1)).trans_eq (by ring)
    have hsplit : -Real.pi * (1 / α) * (t - k) ^ 2 =
        -(Real.pi / (2 * α) * (t - k) ^ 2 + Real.pi / (2 * α) * (t - k) ^ 2) := by
      field_simp [hα.ne']; ring
    rw [hsplit, neg_div, neg_div]; linarith
  have htsum_bound : Real.periodicGaussian (1 / α) t ≤ (1 + S) * Real.exp (-c / α) := by
    rw [Real.periodicGaussian_def, hsum_pg.tsum_eq_add_tsum_ite 0]
    have hrest : (∑' k : ℤ, if k = 0 then 0 else Real.exp (-Real.pi * (1 / α) * (t - k) ^ 2)) ≤
        S * Real.exp (-c / α) := by
      have h1 := ((hasSum_ite_sub_hasSum hsum_pg.hasSum 0).summable).tsum_le_tsum (fun k ↦ ?_)
        (hsum_tail.mul_left (Real.exp (-c / α)))
      · rw [tsum_mul_left] at h1; exact h1.trans_eq (mul_comm _ _)
      · by_cases hk : k = 0
        · simp only [hk, ↓reduceIte]; positivity
        · simp only [hk, ↓reduceIte]; exact hterm_nz k hk
    linarith
  rw [← ht_coe, periodicTheta_coe, Real.periodicTheta_eq_periodicGaussian_inv hα t, one_div]
  calc (Real.sqrt α)⁻¹ * Real.periodicGaussian (1 / α) t
      ≤ (Real.sqrt α)⁻¹ * ((1 + S) * Real.exp (-c / α)) :=
        mul_le_mul_of_nonneg_left htsum_bound (inv_nonneg.mpr (Real.sqrt_nonneg α))
    _ = (1 + S) * ((Real.sqrt α)⁻¹ * Real.exp (-c / α)) := by ring

/-- Off-origin tail concentration for `AddCircle.periodicTheta α` as $\alpha \to 0^+$. -/
theorem tendsto_setIntegral_compl_periodicTheta {U : Set UnitAddCircle} (hU : U ∈ nhds 0) :
    Tendsto (fun α : ℝ ↦ ∫ y in Uᶜ, periodicTheta α y ∂AddCircle.haarAddCircle)
      (𝓝[>] 0) (nhds 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsub : Uᶜ ⊆ (Metric.ball (0 : UnitAddCircle) δ)ᶜ := Set.compl_subset_compl.mpr hball
  let S : ℝ := ∑' k : ℤ, Real.exp (-Real.pi / 8 * (k : ℝ) ^ 2)
  let c : ℝ := min (Real.pi * δ ^ 2) (Real.pi / 8)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hbound_lim :
      Tendsto (fun α : ℝ ↦ (1 + S) * ((Real.sqrt α)⁻¹ * Real.exp (-c / α))) (𝓝[>] 0) (nhds 0) := by
    have hpow := (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) c hc).comp
      tendsto_inv_nhdsGT_zero
    have hcongr :
        (fun α : ℝ ↦ (Real.sqrt α)⁻¹ * Real.exp (-c / α)) =ᶠ[𝓝[>] 0]
          (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.exp (-c * x)) ∘ (·⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with α (_ : 0 < α)
      simp only [Function.comp_apply, ← Real.sqrt_eq_rpow, Real.sqrt_inv, mul_comm]; ring_nf
    simpa only [mul_zero] using (hpow.congr' hcongr.symm).const_mul (1 + S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun y ↦ periodicTheta_nonneg hα y)
  · filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT zero_lt_one] with α (hα : 0 < α) hα_ioc
    have hint_pt : Integrable (periodicTheta α) AddCircle.haarAddCircle :=
      (continuous_periodicTheta hα).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hM : 0 ≤ (1 + S) * ((Real.sqrt α)⁻¹ * Real.exp (-c / α)) := by
      have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ (Real.exp_pos _).le; positivity
    calc ∫ y in Uᶜ, periodicTheta α y ∂AddCircle.haarAddCircle
        ≤ ∫ y in (Metric.ball (0 : UnitAddCircle) δ)ᶜ, periodicTheta α y
            ∂AddCircle.haarAddCircle :=
          setIntegral_mono_set hint_pt.integrableOn
            (Eventually.of_forall fun y ↦ periodicTheta_nonneg hα y) (Eventually.of_forall hsub)
      _ ≤ ∫ _y in (Metric.ball (0 : UnitAddCircle) δ)ᶜ,
            (1 + S) * ((Real.sqrt α)⁻¹ * Real.exp (-c / α)) ∂AddCircle.haarAddCircle :=
          setIntegral_mono_on hint_pt.integrableOn (integrableOn_const (by finiteness))
            Metric.isOpen_ball.measurableSet.compl fun y hy ↦
            periodicTheta_le_off_ball hα hα_ioc.2 hδ hy
      _ ≤ (1 + S) * ((Real.sqrt α)⁻¹ * Real.exp (-c / α)) := by
          rw [setIntegral_const, smul_eq_mul]
          have hm : (AddCircle.haarAddCircle : Measure UnitAddCircle).real
              (Metric.ball (0 : UnitAddCircle) δ)ᶜ ≤ 1 :=
            (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
          exact mul_le_of_le_one_left hM hm

private lemma heatSemigroup_sub_apply_eq_integral {α : ℝ} (hα : 0 < α)
    {f : UnitAddCircle → ℝ} (hf : Continuous f) (x : UnitAddCircle) :
    heatSemigroup α f x - f x =
      ∫ y : UnitAddCircle, periodicTheta α y * (f (x - y) - f x) ∂AddCircle.haarAddCircle := by
  have hchg : heatSemigroup α f x =
      ∫ y : UnitAddCircle, periodicTheta α y * f (x - y) ∂AddCircle.haarAddCircle := by
    rw [heatSemigroup_def, ← integral_sub_left_eq_self
      (fun y ↦ periodicTheta α y * f (x - y)) AddCircle.haarAddCircle x]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])
  have hint_sub : Integrable (fun y : UnitAddCircle ↦ periodicTheta α y * f (x - y))
      AddCircle.haarAddCircle :=
    ((continuous_periodicTheta hα).mul (hf.comp (continuous_const.sub continuous_id))
    ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_const : Integrable (fun y : UnitAddCircle ↦ periodicTheta α y * f x)
      AddCircle.haarAddCircle :=
    ((continuous_periodicTheta hα).mul_const _).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc heatSemigroup α f x - f x
      = (∫ y : UnitAddCircle, periodicTheta α y * f (x - y) ∂AddCircle.haarAddCircle) -
          (∫ y : UnitAddCircle, periodicTheta α y * f x ∂AddCircle.haarAddCircle) := by
        rw [hchg, integral_mul_const, integral_periodicTheta hα, one_mul]
    _ = ∫ y : UnitAddCircle, (periodicTheta α y * f (x - y) - periodicTheta α y * f x)
          ∂AddCircle.haarAddCircle := (integral_sub hint_sub hint_const).symm
    _ = ∫ y : UnitAddCircle, periodicTheta α y * (f (x - y) - f x) ∂AddCircle.haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

/-- **Uniform approximate-identity convergence of `AddCircle.heatSemigroup`** as
$\alpha \to 0^+$. -/
theorem tendstoUniformly_heatSemigroup {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    TendstoUniformly (fun α : ℝ ↦ heatSemigroup α f) f (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  let U : Set UnitAddCircle := Metric.ball 0 δ
  have hU_meas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  let fc : C(UnitAddCircle, ℝ) := ⟨f, hf⟩
  have hden_pos : 0 < 2 * ‖fc‖ + 1 := by positivity
  have hev_tail : ∀ᶠ α : ℝ in 𝓝[>] 0,
      ∫ y in Uᶜ, periodicTheta α y ∂AddCircle.haarAddCircle < ε / (2 * (2 * ‖fc‖ + 1)) :=
    (tendsto_setIntegral_compl_periodicTheta (Metric.ball_mem_nhds 0 hδ)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hev_tail] with α (hα : 0 < α) htail x
  have hint_pt : Integrable (periodicTheta α) AddCircle.haarAddCircle :=
    (continuous_periodicTheta hα).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_diff : Integrable (fun y : UnitAddCircle ↦ periodicTheta α y * |f (x - y) - f x|)
      AddCircle.haarAddCircle :=
    ((continuous_periodicTheta hα).mul
      ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).abs
    ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnear :
      ∫ y in U, periodicTheta α y * |f (x - y) - f x| ∂AddCircle.haarAddCircle ≤ ε / 2 := by
    calc ∫ y in U, periodicTheta α y * |f (x - y) - f x| ∂AddCircle.haarAddCircle
        ≤ ∫ y in U, periodicTheta α y * (ε / 2) ∂AddCircle.haarAddCircle := by
          refine setIntegral_mono_on hint_diff.integrableOn (hint_pt.mul_const _).integrableOn
            hU_meas fun y hy ↦ ?_
          have hdist : dist (x - y) x < δ := by
            have hy0 : dist y 0 < δ := Metric.mem_ball.mp hy
            rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_zero_right]
          exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (hδ_uc hdist).le)
            (periodicTheta_nonneg hα y)
      _ ≤ ∫ y : UnitAddCircle, periodicTheta α y * (ε / 2) ∂AddCircle.haarAddCircle :=
          setIntegral_le_integral (hint_pt.mul_const _)
            (Eventually.of_forall fun y ↦ mul_nonneg (periodicTheta_nonneg hα y) (half_pos hε).le)
      _ = ε / 2 := by rw [integral_mul_const, integral_periodicTheta hα, one_mul]
  have hfar :
      ∫ y in Uᶜ, periodicTheta α y * |f (x - y) - f x| ∂AddCircle.haarAddCircle < ε / 2 := by
    calc ∫ y in Uᶜ, periodicTheta α y * |f (x - y) - f x| ∂AddCircle.haarAddCircle
        ≤ ∫ y in Uᶜ, periodicTheta α y * (2 * ‖fc‖ + 1) ∂AddCircle.haarAddCircle := by
          refine setIntegral_mono_on hint_diff.integrableOn (hint_pt.mul_const _).integrableOn
            hU_meas.compl fun y _ ↦ ?_
          have h1 : |f (x - y)| ≤ ‖fc‖ :=
            (Real.norm_eq_abs _).symm.trans_le (fc.norm_coe_le_norm (x - y))
          have h2 : |f x| ≤ ‖fc‖ :=
            (Real.norm_eq_abs _).symm.trans_le (fc.norm_coe_le_norm x)
          have h3 : |f (x - y) - f x| ≤ |f (x - y)| + |f x| := abs_sub _ _
          exact mul_le_mul_of_nonneg_left (by linarith) (periodicTheta_nonneg hα y)
      _ = (∫ y in Uᶜ, periodicTheta α y ∂AddCircle.haarAddCircle) * (2 * ‖fc‖ + 1) :=
          integral_mul_const _ _
      _ < (ε / (2 * (2 * ‖fc‖ + 1))) * (2 * ‖fc‖ + 1) := mul_lt_mul_of_pos_right htail hden_pos
      _ = ε / 2 := by field_simp [hden_pos.ne']
  rw [dist_comm, Real.dist_eq]
  calc |heatSemigroup α f x - f x|
      = ‖∫ y : UnitAddCircle, periodicTheta α y * (f (x - y) - f x)
          ∂AddCircle.haarAddCircle‖ := by
        rw [heatSemigroup_sub_apply_eq_integral hα hf x, Real.norm_eq_abs]
    _ ≤ ∫ y : UnitAddCircle, ‖periodicTheta α y * (f (x - y) - f x)‖
          ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
    _ = ∫ y : UnitAddCircle, periodicTheta α y * |f (x - y) - f x| ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicTheta_nonneg hα y)]
    _ = (∫ y in U, periodicTheta α y * |f (x - y) - f x| ∂AddCircle.haarAddCircle) +
          ∫ y in Uᶜ, periodicTheta α y * |f (x - y) - f x| ∂AddCircle.haarAddCircle :=
        (integral_add_compl hU_meas hint_diff).symm
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnear hfar
    _ = ε := add_halves ε

/-- **Pointwise approximate-identity convergence of `AddCircle.heatSemigroup`** as
$\alpha \to 0^+$. -/
theorem tendsto_heatSemigroup {f : UnitAddCircle → ℝ} (hf : Continuous f) (x : UnitAddCircle) :
    Tendsto (fun α : ℝ ↦ heatSemigroup α f x) (𝓝[>] 0) (nhds (f x)) :=
  (tendstoUniformly_heatSemigroup hf).tendsto_at x

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for strict positivity and strict maximum principle at
$\alpha = 1, x = 1/2$. -/
theorem periodicTheta_one_half_pos_lt :
    0 < periodicTheta 1 ((1 / 2 : ℝ) : UnitAddCircle) ∧
      periodicTheta 1 ((1 / 2 : ℝ) : UnitAddCircle) < periodicTheta 1 0 ∧
      periodicTheta 1 0 = Real.jacobiTheta₃ 1 := by
  have hne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
    rw [ne_eq, AddCircle.coe_eq_zero_iff]; rintro ⟨n, hn⟩
    have hn' : (n : ℝ) = 1 / 2 := by simpa using hn
    have h2 : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
    omega
  exact ⟨periodicTheta_pos one_pos _, periodicTheta_lt_zero one_pos hne, periodicTheta_zero 1⟩

/-- Concrete nonzero evaluation witness for `AddCircle.heatSemigroup` and its semigroup iterate on
the first Fourier cosine mode at $\alpha = 1, x = 0$. -/
theorem heatSemigroup_one_fourier_one_re :
    heatSemigroup 1 (fun y : UnitAddCircle ↦ (fourier 1 y).re) 0 = Real.exp (-Real.pi) ∧
      heatSemigroup 1 (heatSemigroup 1 (fun y : UnitAddCircle ↦ (fourier 1 y).re)) 0 =
        Real.exp (-2 * Real.pi) ∧
      heatSemigroup 1 (fun y : UnitAddCircle ↦ (fourier 1 y).re) 0 ≠ 0 := by
  let f : UnitAddCircle → ℝ := fun y ↦ (fourier 1 y).re
  have hf_cont : Continuous f := Complex.continuous_re.comp (fourier 1).continuous
  have hf_int : Integrable f AddCircle.haarAddCircle :=
    hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : heatSemigroup 1 f 0 = Real.exp (-Real.pi) := by
    simpa [f] using heatSemigroup_fourier_re one_pos 1 0
  have h2 : heatSemigroup 1 (heatSemigroup 1 f) 0 = Real.exp (-2 * Real.pi) := by
    rw [heatSemigroup_add one_pos one_pos hf_int]
    have hstep := heatSemigroup_fourier_re (by norm_num : (0 : ℝ) < 2) 1 0
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    simpa [f] using hstep.trans (by simp; ring_nf)
  exact ⟨h1, h2, h1 ▸ Real.exp_ne_zero _⟩

end AddCircle

end
