module

public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Complex Bilinear Duality, Gallagher's Mean Value Theorem, and Iterated Logarithmic Smoothing

This module develops three foundational analytic tools in multiplicative number theory and sieve
methods inside the `LargeSieve` namespace:

1. **Complex finite bilinear $\ell^2$ duality**: equivalence between primal and adjoint (or
   unconjugated transpose) finite $\ell^2 \to \ell^2$ norm bounds for complex kernels
   $K : \iota \to \kappa \to \mathbb{C}$, with sharpness of $C \ge 0$ and rank-one evaluation.
2. **Gallagher's continuous $L^2$ mean value theorem** (Gallagher 1970, Theorem 1): Plancherel
   mean-square vertical integral bounds for positive-frequency Dirichlet polynomials
   $\sum_{i \in S} c_i \omega_i^{-i t}$ via logarithmic window integrals, with both the sharp
   Fourier-box constant $\frac{\pi}{2 \sin^2(1/2)} T^2$ and $\pi^2 T^2$, specialized to standard
   Dirichlet polynomials and nonzero integral ideals of number fields.
3. **Gallagher's iterated logarithmic Riesz smoothing and inductive de-smoothing**: smoothed
   arithmetic-progression sums `LargeSieve.rieszLogSum`, progression remainders
   `LargeSieve.rieszLogError`, reduced-class maxima `LargeSieve.maxRieszLogError`, monotonicity,
   exact logarithmic integral recursion, and $1$-step and $k$-step de-smoothing bounds.

## Main declarations

- `LargeSieve.sum_norm_sum_mul_sq_le_of_dual`, `LargeSieve.sum_norm_sum_mul_sq_le_iff_dual`,
  `LargeSieve.sum_norm_sum_mul_sq_le_of_symm`, `LargeSieve.sum_norm_sum_mul_sq_le_iff_symm`.
- `LargeSieve.integrableOn_norm_sum_cpow_window_sq_div`,
  `LargeSieve.integral_norm_sum_cpow_sq_le_sharp`, `LargeSieve.integral_norm_sum_cpow_sq_le`,
  `LargeSieve.integral_dirichletPoly_norm_sq_le`,
  `LargeSieve.integral_norm_sum_ideal_absNorm_cpow_sq_le`,
  `LargeSieve.integral_norm_sum_div_ideal_absNorm_cpow_sq_le`.
- `LargeSieve.rieszLogSum`, `LargeSieve.rieszLogError`, `LargeSieve.maxRieszLogError`,
  `LargeSieve.rieszLogSum_mono`, `LargeSieve.bddAbove_abs_rieszLogError_image_Icc`,
  `LargeSieve.integral_rieszLogSum_div`, `LargeSieve.abs_rieszLogError_le_one_step`,
  `LargeSieve.sSup_abs_rieszLogError_zero_le_pow`,
  `LargeSieve.exists_rieszLogError_zero_le_iterated`,
  `LargeSieve.exists_sum_maxRieszLogError_zero_le`,
  `LargeSieve.exists_sum_sup_rieszLogError_zero_le`.
-/

public section

open Finset MeasureTheory intervalIntegral
open scoped NumberField FourierTransform ENNReal

namespace LargeSieve

/-! ### Complex finite bilinear $\ell^2$ duality -/

section BilinearDuality

variable {ι κ : Type*}

/-- **Complex finite bilinear $\ell^2$ duality (dual-to-primal)**: if the conjugate-transpose
bilinear form of $K : \iota \to \kappa \to \mathbb{C}$ satisfies the $\ell^2$ bound with constant
$C \ge 0$, then the primal bilinear form satisfies the same $\ell^2$ bound. -/
theorem sum_norm_sum_mul_sq_le_of_dual (I : Finset ι) (J : Finset κ) (K : ι → κ → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hdual : ∀ b : ι → ℂ, ∑ j ∈ J, ‖∑ i ∈ I, star (K i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ I, ‖b i‖ ^ 2)
    (a : κ → ℂ) :
    ∑ i ∈ I, ‖∑ j ∈ J, K i j * a j‖ ^ 2 ≤ C * ∑ j ∈ J, ‖a j‖ ^ 2 := by
  set b : ι → ℂ := fun i ↦ ∑ j ∈ J, K i j * a j
  set L : ℝ := ∑ i ∈ I, ‖b i‖ ^ 2
  have hL_nn : 0 ≤ L := sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hL0 : L = 0
  · change L ≤ _; rw [hL0]; exact mul_nonneg hC (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
  have hLc : ((L : ℝ) : ℂ) = ∑ j ∈ J, a j * star (∑ i ∈ I, star (K i j) * b i) := by
    dsimp [L]; push_cast
    rw [sum_congr rfl fun i _ ↦ by rw [← Complex.mul_conj', ← Complex.star_def, mul_comm]]
    calc ∑ i ∈ I, star (b i) * (∑ j ∈ J, K i j * a j)
        = ∑ i ∈ I, ∑ j ∈ J, star (b i) * (K i j * a j) := by simp_rw [mul_sum]
      _ = ∑ j ∈ J, ∑ i ∈ I, a j * (K i j * star (b i)) := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j ∈ J, a j * star (∑ i ∈ I, star (K i j) * b i) := sum_congr rfl fun _ _ ↦ by
          rw [← mul_sum, star_sum]; congr 1
          exact sum_congr rfl fun _ _ ↦ by rw [star_mul, star_star, mul_comm]
  have hL_le : L ≤ ∑ j ∈ J, ‖a j‖ * ‖∑ i ∈ I, star (K i j) * b i‖ := by
    calc L = ‖((L : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL_nn]
      _ ≤ ∑ j ∈ J, ‖a j * star (∑ i ∈ I, star (K i j) * b i)‖ := hLc ▸ norm_sum_le _ _
      _ = ∑ j ∈ J, ‖a j‖ * ‖∑ i ∈ I, star (K i j) * b i‖ := by simp_rw [norm_mul, norm_star]
  have hsq : L ^ 2 ≤ (C * ∑ j ∈ J, ‖a j‖ ^ 2) * L :=
    calc L ^ 2 ≤ (∑ j ∈ J, ‖a j‖ * ‖∑ i ∈ I, star (K i j) * b i‖) ^ 2 :=
          pow_le_pow_left₀ hL_nn hL_le 2
      _ ≤ (∑ j ∈ J, ‖a j‖ ^ 2) * ∑ j ∈ J, ‖∑ i ∈ I, star (K i j) * b i‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq J _ _
      _ ≤ (∑ j ∈ J, ‖a j‖ ^ 2) * (C * L) :=
          mul_le_mul_of_nonneg_left (hdual b) (sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (C * ∑ j ∈ J, ‖a j‖ ^ 2) * L := by ring
  exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hL_pos

/-- **Complex finite bilinear $\ell^2$ duality**: for $I \subseteq \iota$, $J \subseteq \kappa$,
$K : \iota \to \kappa \to \mathbb{C}$, and $C \ge 0$, the primal $\ell^2$ norm bound holds for all
$a : \kappa \to \mathbb{C}$ if and only if the adjoint $\ell^2$ norm bound holds for all
$b : \iota \to \mathbb{C}$. -/
theorem sum_norm_sum_mul_sq_le_iff_dual (I : Finset ι) (J : Finset κ) (K : ι → κ → ℂ)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ i ∈ I, ‖∑ j ∈ J, K i j * a j‖ ^ 2 ≤ C * ∑ j ∈ J, ‖a j‖ ^ 2) ↔
      (∀ b : ι → ℂ, ∑ j ∈ J, ‖∑ i ∈ I, star (K i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ I, ‖b i‖ ^ 2) :=
  ⟨fun hprimal b ↦ sum_norm_sum_mul_sq_le_of_dual J I (fun j i ↦ star (K i j)) hC
    (fun a ↦ by simpa only [star_star] using hprimal a) b,
    fun hdual a ↦ sum_norm_sum_mul_sq_le_of_dual I J K hC hdual a⟩

/-- Unconjugated transpose $\ell^2$ duality implication for complex finite bilinear forms. -/
theorem sum_norm_sum_mul_sq_le_of_symm (I : Finset ι) (J : Finset κ) (K : ι → κ → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hsymm : ∀ b : ι → ℂ, ∑ j ∈ J, ‖∑ i ∈ I, K i j * b i‖ ^ 2 ≤ C * ∑ i ∈ I, ‖b i‖ ^ 2)
    (a : κ → ℂ) :
    ∑ i ∈ I, ‖∑ j ∈ J, K i j * a j‖ ^ 2 ≤ C * ∑ j ∈ J, ‖a j‖ ^ 2 := by
  refine sum_norm_sum_mul_sq_le_of_dual I J K hC (fun b ↦ ?_) a
  have h := hsymm (fun i ↦ star (b i))
  have hnorm_lhs : ∑ j ∈ J, ‖∑ i ∈ I, star (K i j) * b i‖ ^ 2 =
      ∑ j ∈ J, ‖∑ i ∈ I, K i j * star (b i)‖ ^ 2 := sum_congr rfl fun _ _ ↦ by
    congr 1; rw [← norm_star, star_sum]; congr 1
    exact sum_congr rfl fun _ _ ↦ by rw [star_mul, star_star, mul_comm]
  rw [hnorm_lhs]; simpa only [norm_star] using h

/-- **Symmetric complex finite bilinear $\ell^2$ duality**: for $C \ge 0$, the primal $\ell^2$
bound for $K$ is equivalent to the unconjugated transpose $\ell^2$ bound. -/
theorem sum_norm_sum_mul_sq_le_iff_symm (I : Finset ι) (J : Finset κ) (K : ι → κ → ℂ)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ i ∈ I, ‖∑ j ∈ J, K i j * a j‖ ^ 2 ≤ C * ∑ j ∈ J, ‖a j‖ ^ 2) ↔
      (∀ b : ι → ℂ, ∑ j ∈ J, ‖∑ i ∈ I, K i j * b i‖ ^ 2 ≤ C * ∑ i ∈ I, ‖b i‖ ^ 2) :=
  ⟨fun h b ↦ sum_norm_sum_mul_sq_le_of_symm J I (fun j i ↦ K i j) hC h b,
    fun h a ↦ sum_norm_sum_mul_sq_le_of_symm I J K hC h a⟩

end BilinearDuality

/-! ### Gallagher's continuous $L^2$ mean value theorem -/

section GallagherMeanValue

private lemma two_mul_sin_half_le_sinc {x : ℝ} (hx : |x| ≤ 1 / 2) :
    2 * Real.sin (1 / 2) ≤ Real.sinc x := by
  wlog hx0 : 0 ≤ x generalizing x
  · rw [← Real.sinc_neg]; exact this (by rwa [abs_neg]) (by linarith)
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [Real.sinc_zero]; linarith [Real.sin_lt (by norm_num : (0 : ℝ) < 1 / 2)]
  · have hx_le : x ≤ 1 / 2 := (abs_of_nonneg hx0) ▸ hx
    have hconc := @strictConcaveOn_sin_Icc.concaveOn.2
      (0 : ℝ) ⟨le_rfl, Real.pi_pos.le⟩ (1 / 2 : ℝ) ⟨by norm_num, by linarith [Real.two_le_pi]⟩
      (1 - 2 * x) (2 * x) (by linarith) (by positivity) (by ring)
    simp only [Real.sin_zero, smul_eq_mul, mul_zero, zero_add] at hconc
    have hsin : 2 * x * Real.sin (1 / 2) ≤ Real.sin x := by
      rwa [show 2 * x * (1 / 2 : ℝ) = x by ring] at hconc
    rw [Real.sinc_of_ne_zero hx_pos.ne', le_div_iff₀ hx_pos]; linarith

/-- Gallagher's sharp Fourier-box constant $\pi / (2 \sin^2(1/2))$ is bounded above by $\pi^2$. -/
theorem gallagher_mean_value_const_le_pi_sq :
    Real.pi / (2 * Real.sin (1 / 2) ^ 2) ≤ Real.pi ^ 2 := by
  have hsin_lb : (23 / 48 : ℝ) ≤ Real.sin (1 / 2) := by
    linarith [Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsq : (23 / 48 : ℝ) ^ 2 ≤ Real.sin (1 / 2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hsin_lb 2
  have hpi2 : 3 * Real.pi ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three, Real.pi_pos]
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sin (1 / 2) ^ 2)]
  calc Real.pi ≤ 3 * Real.pi * (2 * (23 / 48) ^ 2) := by linarith [Real.pi_pos]
    _ ≤ Real.pi ^ 2 * (2 * Real.sin (1 / 2) ^ 2) :=
        mul_le_mul hpi2 (by linarith) (by positivity) (sq_nonneg _)

private lemma lpNorm_two_sq_eq_integral_norm_sq {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private lemma sum_indicator_log_Ico_eq {ι : Type*} (S : Finset ι) {ω : ι → ℝ}
    (hω : ∀ i ∈ S, 0 < ω i) (c : ι → ℂ) (T u : ℝ) :
    (∑ i ∈ S, Set.indicator (Set.Ico (Real.log (ω i) - 1 / T) (Real.log (ω i)))
        (fun _ ↦ c i) u) =
      ∑ i ∈ S with Real.exp u < ω i ∧ ω i ≤ Real.exp u * Real.exp (1 / T), c i := by
  simp_rw [Set.indicator_apply]
  rw [← sum_filter]
  refine sum_congr (ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, Set.mem_Ico, and_congr_right_iff]; intro hi
  rw [← Real.exp_add, ← Real.lt_log_iff_exp_lt (hω i hi), ← Real.log_le_iff_le_exp (hω i hi)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩

private lemma continuous_norm_sum_cpow_sq {ι : Type*} (S : Finset ι) {ω : ι → ℝ}
    (hω : ∀ i ∈ S, 0 < ω i) (c : ι → ℂ) :
    Continuous fun t : ℝ ↦ ‖∑ i ∈ S, c i * (ω i : ℂ) ^ (-Complex.I * t)‖ ^ 2 := by
  refine (continuous_pow 2).comp (continuous_finsetSum S fun i hi ↦ ?_).norm
  have hωi := hω i hi
  have hfn : (fun t : ℝ ↦ c i * (ω i : ℂ) ^ (-Complex.I * t)) =
      fun t : ℝ ↦ c i * Complex.exp (-Complex.I * Real.log (ω i) * t) := funext fun t ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hωi.ne'),
      ← Complex.ofReal_log hωi.le]; congr 2; ring
  rw [hfn]
  exact continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma fourier_indicator_Ico_eq (a : ℝ) {T : ℝ} (hT : 0 < T) (c : ℂ) (ξ : ℝ) :
    (∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) •
        Set.indicator (Set.Ico (a - 1 / T) a) (fun _ ↦ c) u) =
      c * ((1 / T : ℝ) : ℂ) * (Real.sinc (Real.pi * ξ / T) : ℂ) *
        Complex.exp (Complex.I * ↑(Real.pi * ξ / T)) *
        Complex.exp (-2 * Real.pi * Complex.I * a * ξ) := by
  have hind : (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) •
      Set.indicator (Set.Ico (a - 1 / T) a) (fun _ ↦ c) u) =
      Set.indicator (Set.Ico (a - 1 / T) a)
        (fun u ↦ c * Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I)) := funext fun u ↦ by
    by_cases hu : u ∈ Set.Ico (a - 1 / T) a
    · rw [smul_eq_mul, Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_comm]
    · rw [smul_eq_mul, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_le_self a (by positivity))]
  set m : ℝ := a - 1 / (2 * T)
  set r : ℝ := 1 / (2 * T)
  have hadd : a = r + m := by dsimp [m, r]; ring
  rw [show a - 1 / T = -r + m by dsimp [m, r]; ring, hadd,
    ← intervalIntegral.integral_comp_add_right]
  have hexp_split : ∀ s : ℝ, c * Complex.exp (↑(-2 * Real.pi * (s + m) * ξ) * Complex.I) =
      (c * Complex.exp (Complex.I * ↑(Real.pi * ξ / T)) *
        Complex.exp (-2 * Real.pi * Complex.I * a * ξ)) *
        Complex.exp ((-2 * Real.pi * ξ * Complex.I) * s) := fun s ↦ by
    rw [mul_assoc (c * _), ← Complex.exp_add, mul_assoc c, ← Complex.exp_add]
    congr 2; dsimp [m]; push_cast; field_simp [hT.ne']; ring
  simp_rw [hexp_split, intervalIntegral.integral_const_mul]
  have hsinc : (∫ s in (-r)..r, Complex.exp ((-2 * Real.pi * ξ * Complex.I) * s)) =
      ((1 / T : ℝ) : ℂ) * (Real.sinc (Real.pi * ξ / T) : ℂ) := by
    by_cases hξ : ξ = 0
    · subst hξ; simp [r]; ring
    · set ω₀ : ℝ := -2 * Real.pi * ξ
      have hω₀ : ω₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
      have hc_ne : (ω₀ : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hω₀) Complex.I_ne_zero
      rw [show -2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I = (ω₀ : ℂ) * Complex.I by
        dsimp [ω₀]; push_cast; ring, integral_exp_mul_complex (a := -r) (b := r) hc_ne]
      have hθ : ω₀ * r = -(Real.pi * ξ / T) := by dsimp [ω₀, r]; field_simp [hT.ne']
      have hθ_ne : Real.pi * ξ / T ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hξ) hT.ne'
      have hexp_diff : Complex.exp ((ω₀ : ℂ) * Complex.I * (r : ℂ)) -
          Complex.exp ((ω₀ : ℂ) * Complex.I * ((-r : ℝ) : ℂ)) =
          -2 * Complex.I * Real.sin (Real.pi * ξ / T) := by
        rw [show (ω₀ : ℂ) * Complex.I * (r : ℂ) = ↑(-(Real.pi * ξ / T)) * Complex.I by
          rw [← hθ]; push_cast; ring,
          show (ω₀ : ℂ) * Complex.I * ((-r : ℝ) : ℂ) = ↑(Real.pi * ξ / T) * Complex.I by
          rw [← (show ω₀ * -r = Real.pi * ξ / T by linarith)]; push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
      rw [hexp_diff, Real.sinc_of_ne_zero hθ_ne]
      dsimp [ω₀]; push_cast; field_simp [hT.ne', hξ, Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hsinc, ← hadd]; ring

/-- Integrability on $(0, \infty)$ of the logarithmic window mean-square integrand appearing in
Gallagher's continuous $L^2$ mean value theorem. -/
theorem integrableOn_norm_sum_cpow_window_sq_div {ι : Type*} (S : Finset ι) {ω : ι → ℝ}
    (hω : ∀ i ∈ S, 0 < ω i) (c : ι → ℂ) (T : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ ‖∑ i ∈ S with x < ω i ∧ ω i ≤ x * Real.exp (1 / T), c i‖ ^ 2 / x)
      (Set.Ioi 0) volume := by
  set H : ℝ → ℂ := fun u ↦
    ∑ i ∈ S, Set.indicator (Set.Ico (Real.log (ω i) - 1 / T) (Real.log (ω i))) (fun _ ↦ c i) u
  have hH₂ : MemLp H 2 volume := memLp_finsetSum S fun i _ ↦
    memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (c i)
      (Or.inr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hH_sq : Integrable (fun u : ℝ ↦ ‖H u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hH₂.aestronglyMeasurable).mp hH₂
  set g : ℝ → ℝ := fun x ↦ ‖∑ i ∈ S with x < ω i ∧ ω i ≤ x * Real.exp (1 / T), c i‖ ^ 2 / x
  rw [← integrable_comp_exp g]
  refine hH_sq.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  change ‖H u‖ ^ 2 = Real.exp u • g (Real.exp u); dsimp [g, H]
  rw [mul_div_cancel₀ _ (Real.exp_pos u).ne', sum_indicator_log_Ico_eq S hω c T u]

/-- **Gallagher's continuous $L^2$ mean value theorem (sharp Fourier-box constant)**: for $T > 0$,
finite $S \subseteq \iota$, positive frequencies $\omega : \iota \to \mathbb{R}$ on $S$, and
$c : \iota \to \mathbb{C}$, $\int_{-T}^T \|\sum_{i \in S} c_i \omega_i^{-i t}\|^2 \, dt \le
\frac{\pi T^2}{2 \sin^2(1/2)} \int_0^\infty \|\sum_{x < \omega_i \le x e^{1/T}} c_i\|^2 \, dx/x$. -/
theorem integral_norm_sum_cpow_sq_le_sharp {ι : Type*} (S : Finset ι) {ω : ι → ℝ}
    (hω : ∀ i ∈ S, 0 < ω i) (c : ι → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, ‖∑ i ∈ S, c i * (ω i : ℂ) ^ (-Complex.I * t)‖ ^ 2) ≤
      (Real.pi / (2 * Real.sin (1 / 2) ^ 2)) * T ^ 2 *
        ∫ x in Set.Ioi (0 : ℝ),
          ‖∑ i ∈ S with x < ω i ∧ ω i ≤ x * Real.exp (1 / T), c i‖ ^ 2 / x := by
  set H : ℝ → ℂ := fun u ↦
    ∑ i ∈ S, Set.indicator (Set.Ico (Real.log (ω i) - 1 / T) (Real.log (ω i))) (fun _ ↦ c i) u
  have hH_int_term : ∀ i ∈ S, Integrable
      (Set.indicator (Set.Ico (Real.log (ω i) - 1 / T) (Real.log (ω i))) (fun _ ↦ c i)) volume :=
    fun _ _ ↦ (integrableOn_const
      (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ico
  have hH₁ : Integrable H volume := integrable_finsetSum S hH_int_term
  have hH₂ : MemLp H 2 volume := memLp_finsetSum S fun i _ ↦
    memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (c i)
      (Or.inr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hF₂ : MemLp (𝓕 H) 2 volume := hH₁.memLp_fourier_two hH₂
  have hplanch : ∫ ξ : ℝ, ‖𝓕 H ξ‖ ^ 2 = ∫ u : ℝ, ‖H u‖ ^ 2 := by
    rw [← lpNorm_two_sq_eq_integral_norm_sq hF₂, ← lpNorm_two_sq_eq_integral_norm_sq hH₂,
      ← toReal_eLpNorm, ← toReal_eLpNorm, hH₁.eLpNorm_fourier_two_eq hH₂]
  have hH_rhs : ∫ u : ℝ, ‖H u‖ ^ 2 =
      ∫ x in Set.Ioi (0 : ℝ),
        ‖∑ i ∈ S with x < ω i ∧ ω i ≤ x * Real.exp (1 / T), c i‖ ^ 2 / x := by
    set g : ℝ → ℝ := fun x ↦ ‖∑ i ∈ S with x < ω i ∧ ω i ≤ x * Real.exp (1 / T), c i‖ ^ 2 / x
    rw [← integral_comp_exp g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    change ‖H u‖ ^ 2 = Real.exp u • g (Real.exp u); dsimp [g, H]
    rw [mul_div_cancel₀ _ (Real.exp_pos u).ne', sum_indicator_log_Ico_eq S hω c T u]
  have hFH_eval : ∀ ξ : ℝ, 𝓕 H ξ =
      ((1 / T : ℝ) : ℂ) * (Real.sinc (Real.pi * ξ / T) : ℂ) *
        Complex.exp (Complex.I * ↑(Real.pi * ξ / T)) *
        ∑ i ∈ S, c i * Complex.exp (-2 * Real.pi * Complex.I * Real.log (ω i) * ξ) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, show
      (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • H v) =
        fun v ↦ ∑ i ∈ S, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
          Set.indicator (Set.Ico (Real.log (ω i) - 1 / T) (Real.log (ω i))) (fun _ ↦ c i) v from
      funext fun v ↦ by simp [H, mul_sum], MeasureTheory.integral_finsetSum S fun i hi ↦ ?_]
    · simp_rw [fourier_indicator_Ico_eq _ hT _ ξ]; rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    · have hcont : Continuous fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) := by
        fun_prop
      exact (hH_int_term i hi).bdd_smul 1 hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hFH_norm_sq : ∀ t ∈ Set.Icc (-T) T,
      (4 * Real.sin (1 / 2) ^ 2 / T ^ 2) *
        ‖∑ i ∈ S, c i * (ω i : ℂ) ^ (-Complex.I * t)‖ ^ 2 ≤
      ‖𝓕 H (t / (2 * Real.pi))‖ ^ 2 := fun t ht ↦ by
    rw [hFH_eval (t / (2 * Real.pi)),
      show Real.pi * (t / (2 * Real.pi)) / T = t / (2 * T) by field_simp [Real.pi_ne_zero, hT.ne']]
    have hsum_eq : (∑ i ∈ S, c i * Complex.exp
          (-2 * Real.pi * Complex.I * Real.log (ω i) * ↑(t / (2 * Real.pi)))) =
        ∑ i ∈ S, c i * (ω i : ℂ) ^ (-Complex.I * t) := sum_congr rfl fun i hi ↦ by
      congr 1; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hω i hi).ne'),
        ← Complex.ofReal_log (hω i hi).le]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
    rw [hsum_eq, norm_mul, norm_mul, norm_mul,
      show ‖Complex.exp (Complex.I * ↑(t / (2 * T)))‖ = 1 by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I],
      mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / T)]
    have habs : |t / (2 * T)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * T), div_le_iff₀ (by positivity : 0 < 2 * T)]
      linarith [abs_le.mpr ht]
    have hsinc_lb := two_mul_sin_half_le_sinc habs
    rw [Real.norm_of_nonneg (le_trans (by positivity) hsinc_lb), mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc 4 * Real.sin (1 / 2) ^ 2 / T ^ 2 = (1 / T) ^ 2 * (2 * Real.sin (1 / 2)) ^ 2 := by ring
      _ ≤ (1 / T) ^ 2 * Real.sinc (t / (2 * T)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsinc_lb 2) (by positivity)
  have hF_cont : Continuous (𝓕 H) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hH₁
  have hF_sq_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 H ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF₂.aestronglyMeasurable).mp hF₂
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (((continuous_norm_sum_cpow_sq S hω c).const_mul _).intervalIntegrable (-T) T)
    (((continuous_pow 2).comp (hF_cont.comp (continuous_id.div_const _)).norm).intervalIntegrable
      (-T) T) fun t ht ↦ hFH_norm_sq t ht
  dsimp only [Function.comp_apply, id_eq] at hint_mono
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (f := fun ξ ↦ ‖𝓕 H ξ‖ ^ 2)
      (mul_ne_zero two_ne_zero Real.pi_ne_zero), smul_eq_mul] at hint_mono
  have hset_le : (∫ ξ in (-T / (2 * Real.pi))..(T / (2 * Real.pi)), ‖𝓕 H ξ‖ ^ 2) ≤
      ∫ ξ : ℝ, ‖𝓕 H ξ‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) (by positivity))]
    exact setIntegral_le_integral hF_sq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hcomb : (4 * Real.sin (1 / 2) ^ 2 / T ^ 2) *
      (∫ t in (-T)..T, ‖∑ i ∈ S, c i * (ω i : ℂ) ^ (-Complex.I * t)‖ ^ 2) ≤
      2 * Real.pi * ∫ u : ℝ, ‖H u‖ ^ 2 := by
    rw [← hplanch]; exact hint_mono.trans (mul_le_mul_of_nonneg_left hset_le (by positivity))
  rw [← hH_rhs]
  exact ((le_div_iff₀' (by positivity)).mpr hcomb).trans_eq
    (by field_simp [hT.ne', hsin_pos.ne']; ring)

/-- **Gallagher's continuous $L^2$ mean value theorem**: for $T > 0$, finite $S \subseteq \iota$,
positive frequencies $\omega : \iota \to \mathbb{R}$ on $S$, and $c : \iota \to \mathbb{C}$,
$\int_{-T}^T \|\sum_{i \in S} c_i \omega_i^{-i t}\|^2 \, dt \le \pi^2 T^2 \int_0^\infty
\|\sum_{i \in S,\; x < \omega_i \le x e^{1/T}} c_i\|^2 \, dx/x$. -/
theorem integral_norm_sum_cpow_sq_le {ι : Type*} (S : Finset ι) {ω : ι → ℝ}
    (hω : ∀ i ∈ S, 0 < ω i) (c : ι → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, ‖∑ i ∈ S, c i * (ω i : ℂ) ^ (-Complex.I * t)‖ ^ 2) ≤
      Real.pi ^ 2 * T ^ 2 *
        ∫ x in Set.Ioi (0 : ℝ),
          ‖∑ i ∈ S with x < ω i ∧ ω i ≤ x * Real.exp (1 / T), c i‖ ^ 2 / x :=
  (integral_norm_sum_cpow_sq_le_sharp S hω c hT).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right gallagher_mean_value_const_le_pi_sq (sq_nonneg T))
      (setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ div_nonneg (sq_nonneg _) (le_of_lt hx))

/-- Specialization of Gallagher's continuous $L^2$ mean value theorem to
`LargeSieve.dirichletPoly` over a finite set $S \subseteq \mathbb{N}$ of positive integers. -/
theorem integral_dirichletPoly_norm_sq_le {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, ‖dirichletPoly S a t‖ ^ 2) ≤
      Real.pi ^ 2 * T ^ 2 *
        ∫ x in Set.Ioi (0 : ℝ),
          ‖∑ n ∈ S.filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)),
            a n‖ ^ 2 / x := by
  simp_rw [dirichletPoly_eq_sum_cpow hS]
  simpa only [Complex.ofReal_natCast] using
    integral_norm_sum_cpow_sq_le S (ω := fun m : ℕ ↦ (m : ℝ))
      (fun n hn ↦ Nat.cast_pos.mpr (hS n hn)) a hT

/-- **Gallagher's continuous $L^2$ mean value theorem for number-field ideal Dirichlet
polynomials**: for any number field $F$, finite set $S$ of nonzero integral ideals of
$\mathcal{O}_F$, $c : \mathrm{Ideal}(\mathcal{O}_F) \to \mathbb{C}$, and $T > 0$,
$\int_{-T}^T \|\sum_{\mathfrak{n} \in S} c(\mathfrak{n}) N(\mathfrak{n})^{-i t}\|^2 \, dt \le
\pi^2 T^2 \int_0^\infty \|\sum_{x < N(\mathfrak{n}) \le x e^{1/T}} c(\mathfrak{n})\|^2 \, dx/x$. -/
theorem integral_norm_sum_ideal_absNorm_cpow_sq_le {F : Type*} [Field F] [NumberField F]
    {S : Finset (Ideal (𝓞 F))} (hS : ∀ I ∈ S, I ≠ ⊥) (c : Ideal (𝓞 F) → ℂ)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, ‖∑ I ∈ S, c I * (Ideal.absNorm I : ℂ) ^ (-Complex.I * t)‖ ^ 2) ≤
      Real.pi ^ 2 * T ^ 2 *
        ∫ x in Set.Ioi (0 : ℝ),
          ‖∑ I ∈ S.filter (fun J : Ideal (𝓞 F) ↦
              x < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ x * Real.exp (1 / T)),
            c I‖ ^ 2 / x := by
  have hω : ∀ I ∈ S, 0 < (Ideal.absNorm I : ℝ) := fun I hI ↦
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hS I hI)))
  simpa only [Complex.ofReal_natCast] using
    integral_norm_sum_cpow_sq_le S (ω := fun J : Ideal (𝓞 F) ↦ (Ideal.absNorm J : ℝ)) hω c hT

/-- Division-form variant of `LargeSieve.integral_norm_sum_ideal_absNorm_cpow_sq_le` for ideal
Dirichlet polynomials $\sum_{\mathfrak{n} \in S} c(\mathfrak{n}) / N(\mathfrak{n})^{i t}$. -/
theorem integral_norm_sum_div_ideal_absNorm_cpow_sq_le {F : Type*} [Field F] [NumberField F]
    {S : Finset (Ideal (𝓞 F))} (hS : ∀ I ∈ S, I ≠ ⊥) (c : Ideal (𝓞 F) → ℂ)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, ‖∑ I ∈ S, c I / (Ideal.absNorm I : ℂ) ^ (Complex.I * t)‖ ^ 2) ≤
      Real.pi ^ 2 * T ^ 2 *
        ∫ x in Set.Ioi (0 : ℝ),
          ‖∑ I ∈ S.filter (fun J : Ideal (𝓞 F) ↦
              x < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ x * Real.exp (1 / T)),
            c I‖ ^ 2 / x := by
  have heq : ∀ t : ℝ, (∑ I ∈ S, c I / (Ideal.absNorm I : ℂ) ^ (Complex.I * t)) =
      ∑ I ∈ S, c I * (Ideal.absNorm I : ℂ) ^ (-Complex.I * t) := fun _ ↦
    sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_mul]
  simp_rw [heq]; exact integral_norm_sum_ideal_absNorm_cpow_sq_le hS c hT

end GallagherMeanValue

/-! ### Gallagher's iterated logarithmic Riesz smoothing and inductive de-smoothing -/

section RieszLogSmoothing

/-- The $k$-th logarithmic Riesz-smoothed arithmetic-progression sum
$\psi_k(y; w, q, a) = \frac{1}{k!} \sum_{1 \le m \le \lfloor y \rfloor_+,\, m \equiv a \pmod q}
w(m) (\log(y / m))^k$ for $y \ge 1$ (and $0$ for $y < 1$). -/
noncomputable def rieszLogSum (w : ℕ → ℝ) (k q a : ℕ) (y : ℝ) : ℝ :=
  if y < 1 then 0
  else ((k.factorial : ℝ)⁻¹) *
    ∑ m ∈ (Icc 1 ⌊y⌋₊).filter (fun m ↦ m ≡ a [MOD q]), w m * (Real.log (y / m)) ^ k

/-- Definitional equation for `LargeSieve.rieszLogSum`. -/
theorem rieszLogSum_def (w : ℕ → ℝ) (k q a : ℕ) (y : ℝ) :
    rieszLogSum w k q a y =
      if y < 1 then 0
      else ((k.factorial : ℝ)⁻¹) *
        ∑ m ∈ (Icc 1 ⌊y⌋₊).filter (fun m ↦ m ≡ a [MOD q]), w m * (Real.log (y / m)) ^ k := by rfl

/-- `LargeSieve.rieszLogSum` vanishes for $y < 1$. -/
@[simp, grind =]
theorem rieszLogSum_of_lt_one (w : ℕ → ℝ) (k q a : ℕ) {y : ℝ} (hy : y < 1) :
    rieszLogSum w k q a y = 0 := by
  rw [rieszLogSum_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Evaluation formula for `LargeSieve.rieszLogSum` when $1 \le y$. -/
theorem rieszLogSum_of_one_le (w : ℕ → ℝ) (k q a : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    rieszLogSum w k q a y =
      ((k.factorial : ℝ)⁻¹) *
        ∑ m ∈ (Icc 1 ⌊y⌋₊).filter (fun m ↦ m ≡ a [MOD q]), w m * (Real.log (y / m)) ^ k := by
  rw [rieszLogSum_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)]

/-- `LargeSieve.rieszLogSum` vanishes for the zero weight. -/
@[simp, grind =]
theorem rieszLogSum_zero_left (k q a : ℕ) (y : ℝ) : rieszLogSum 0 k q a y = 0 := by
  simp [rieszLogSum_def]

/-- At smoothing order $k = 0$ and $y \ge 1$, `LargeSieve.rieszLogSum` reduces to the unsmoothed
arithmetic-progression sum $\sum_{1 \le m \le \lfloor y \rfloor_+,\, m \equiv a \pmod q} w(m)$. -/
theorem rieszLogSum_zero (w : ℕ → ℝ) (q a : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    rieszLogSum w 0 q a y = ∑ m ∈ (Icc 1 ⌊y⌋₊).filter (fun m ↦ m ≡ a [MOD q]), w m := by
  rw [rieszLogSum_of_one_le w 0 q a hy]; simp

/-- For positive smoothing order $k + 1$ at $y = 1$, `LargeSieve.rieszLogSum` vanishes. -/
@[simp, grind =]
theorem rieszLogSum_succ_one (w : ℕ → ℝ) (k q a : ℕ) :
    rieszLogSum w (k + 1) q a 1 = 0 := by
  rw [rieszLogSum_of_one_le w (k + 1) q a le_rfl, Nat.floor_one]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun m hm ↦ ?_)
  rcases mem_Icc.mp (mem_filter.mp hm).1 with ⟨hm1, hm2⟩
  obtain rfl : m = 1 := le_antisymm hm2 hm1
  simp [zero_pow (Nat.succ_ne_zero k)]

/-- Residue-class congruence invariance of `LargeSieve.rieszLogSum` modulo $q$. -/
theorem rieszLogSum_congr_modEq (w : ℕ → ℝ) (k q : ℕ) {a b : ℕ} (hab : a ≡ b [MOD q]) (y : ℝ) :
    rieszLogSum w k q a y = rieszLogSum w k q b y := by
  rw [rieszLogSum_def, rieszLogSum_def]; split_ifs
  · rfl
  · congr 2; ext m; simp only [mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hab⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hab.symm⟩⟩

/-- Nonnegativity of `LargeSieve.rieszLogSum` for nonnegative weights $w \ge 0$. -/
theorem rieszLogSum_nonneg {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m) (k q a : ℕ) (y : ℝ) :
    0 ≤ rieszLogSum w k q a y := by
  by_cases hy : y < 1
  · simp [hy]
  · rw [rieszLogSum_of_one_le w k q a (not_lt.mp hy)]
    refine mul_nonneg (by positivity) (sum_nonneg fun m hm ↦ ?_)
    rcases mem_Icc.mp (mem_filter.mp hm).1 with ⟨hm1, hmy⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm_le : (m : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp hmy
    exact mul_nonneg (hw m) (pow_nonneg (Real.log_nonneg ((one_le_div hm_pos).mpr hm_le)) k)

/-- Monotonicity of `y ↦ LargeSieve.rieszLogSum w k q a y` on $\mathbb{R}$ when $w \ge 0$. -/
theorem rieszLogSum_mono {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m) (k q a : ℕ) :
    Monotone (rieszLogSum w k q a) := by
  intro y₁ y₂ hy
  by_cases hy₁ : y₁ < 1
  · rw [rieszLogSum_of_lt_one w k q a hy₁]; exact rieszLogSum_nonneg hw k q a y₂
  · have h1y₁ : 1 ≤ y₁ := not_lt.mp hy₁
    rw [rieszLogSum_of_one_le w k q a h1y₁, rieszLogSum_of_one_le w k q a (h1y₁.trans hy)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : (Icc 1 ⌊y₁⌋₊).filter (fun m ↦ m ≡ a [MOD q]) ⊆
        (Icc 1 ⌊y₂⌋₊).filter (fun m ↦ m ≡ a [MOD q]) :=
      filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hy))
    refine (sum_le_sum fun m hm ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ ?_)
    · rcases mem_Icc.mp (mem_filter.mp hm).1 with ⟨hm1, hmy₁⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm_le : (m : ℝ) ≤ y₁ := (Nat.le_floor_iff (by linarith)).mp hmy₁
      have hlog₁ : 0 ≤ Real.log (y₁ / m) := Real.log_nonneg ((one_le_div hm_pos).mpr hm_le)
      have hlog_le : Real.log (y₁ / m) ≤ Real.log (y₂ / m) :=
        Real.log_le_log (div_pos (by linarith) hm_pos) (div_le_div_of_nonneg_right hy hm_pos.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₁ hlog_le k) (hw m)
    · rcases mem_Icc.mp (mem_filter.mp hm).1 with ⟨hm1, hmy₂⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm_le : (m : ℝ) ≤ y₂ := (Nat.le_floor_iff (by linarith)).mp hmy₂
      exact mul_nonneg (hw m) (pow_nonneg (Real.log_nonneg ((one_le_div hm_pos).mpr hm_le)) k)

/-- The $k$-th Riesz logarithmic progression error
$r_k(y; w, \mu, q, a) = \psi_k(y; w, q, a) - \mu \max(y, 0)$ relative to linear density
$\mu \in \mathbb{R}$. -/
noncomputable def rieszLogError (w : ℕ → ℝ) (μ : ℝ) (k q a : ℕ) (y : ℝ) : ℝ :=
  rieszLogSum w k q a y - μ * max y 0

/-- Definitional equation for `LargeSieve.rieszLogError`. -/
theorem rieszLogError_def (w : ℕ → ℝ) (μ : ℝ) (k q a : ℕ) (y : ℝ) :
    rieszLogError w μ k q a y = rieszLogSum w k q a y - μ * max y 0 := by rfl

/-- Evaluation formula for `LargeSieve.rieszLogError` when $0 \le y$. -/
theorem rieszLogError_of_nonneg (w : ℕ → ℝ) (μ : ℝ) (k q a : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    rieszLogError w μ k q a y = rieszLogSum w k q a y - μ * y := by
  rw [rieszLogError_def, max_eq_left hy]

/-- `LargeSieve.rieszLogError` vanishes at $y = 0$. -/
@[simp, grind =]
theorem rieszLogError_zero_right (w : ℕ → ℝ) (μ : ℝ) (k q a : ℕ) :
    rieszLogError w μ k q a 0 = 0 := by simp [rieszLogError_def]

/-- Residue-class congruence invariance of `LargeSieve.rieszLogError` modulo $q$. -/
theorem rieszLogError_congr_modEq (w : ℕ → ℝ) (μ : ℝ) (k q : ℕ) {a b : ℕ}
    (hab : a ≡ b [MOD q]) (y : ℝ) :
    rieszLogError w μ k q a y = rieszLogError w μ k q b y := by
  rw [rieszLogError_def, rieszLogError_def, rieszLogSum_congr_modEq w k q hab y]

/-- For every weight $w$, density $\mu$, and $x \in \mathbb{R}$, the image of $[0, x]$ under
$y \mapsto |r_k(y; w, \mu, q, a)|$ is bounded above. -/
theorem bddAbove_abs_rieszLogError_image_Icc (w : ℕ → ℝ) (μ : ℝ) (k q a : ℕ) (x : ℝ) :
    BddAbove ((fun y ↦ |rieszLogError w μ k q a y|) '' Set.Icc 0 x) := by
  refine ⟨((k.factorial : ℝ)⁻¹) *
    (∑ m ∈ Icc 1 ⌊x⌋₊, |w m| * (max (Real.log x) 0) ^ k) + |μ| * max x 0, ?_⟩
  rintro _ ⟨y, ⟨hy0, hyx⟩, rfl⟩; dsimp only
  rw [rieszLogError_of_nonneg w μ k q a hy0]
  have hsub_abs : |rieszLogSum w k q a y - μ * y| ≤ |rieszLogSum w k q a y| + |μ| * max x 0 := by
    calc |rieszLogSum w k q a y - μ * y| ≤ |rieszLogSum w k q a y| + |μ * y| := abs_sub _ _
      _ = |rieszLogSum w k q a y| + |μ| * y := by rw [abs_mul, abs_of_nonneg hy0]
      _ ≤ |rieszLogSum w k q a y| + |μ| * max x 0 :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hyx.trans (le_max_left x 0)) (abs_nonneg μ))
            |rieszLogSum w k q a y|
  have hsum_le : |rieszLogSum w k q a y| ≤
      ((k.factorial : ℝ)⁻¹) * ∑ m ∈ Icc 1 ⌊x⌋₊, |w m| * (max (Real.log x) 0) ^ k := by
    by_cases hy1 : y < 1
    · rw [rieszLogSum_of_lt_one w k q a hy1, abs_zero]
      exact mul_nonneg (by positivity)
        (sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (le_max_right _ _) k))
    · rw [rieszLogSum_of_one_le w k q a (not_lt.mp hy1), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      have hsub : (Icc 1 ⌊y⌋₊).filter (fun m ↦ m ≡ a [MOD q]) ⊆ Icc 1 ⌊x⌋₊ :=
        (filter_subset _ _).trans (Icc_subset_Icc_right (Nat.floor_mono hyx))
      refine (sum_le_sum fun m hm ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        mul_nonneg (abs_nonneg _) (pow_nonneg (le_max_right _ _) k))
      rcases mem_Icc.mp (mem_filter.mp hm).1 with ⟨hm1, hmy⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hlog_nn : 0 ≤ Real.log (y / m) :=
        Real.log_nonneg ((one_le_div hm_pos).mpr ((Nat.le_floor_iff hy0).mp hmy))
      have hlog_le : Real.log (y / m) ≤ max (Real.log x) 0 :=
        (Real.log_le_log (div_pos (by linarith) hm_pos)
          ((div_le_self hy0 (Nat.one_le_cast.mpr hm1)).trans hyx)).trans (le_max_left _ _)
      rw [abs_mul, abs_pow, abs_of_nonneg hlog_nn]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le k) (abs_nonneg _)
  linarith

private noncomputable def rieszTerm (m k : ℕ) (t : ℝ) : ℝ :=
  if (m : ℝ) ≤ t then ((k.factorial : ℝ)⁻¹) * (Real.log (t / m)) ^ k else 0

private lemma rieszLogSum_eq_sum_rieszTerm (w : ℕ → ℝ) (k q a N : ℕ) {t : ℝ}
    (ht : 1 ≤ t) (hN : ⌊t⌋₊ ≤ N) :
    rieszLogSum w k q a t =
      ∑ m ∈ (Icc 1 N).filter (fun m ↦ m ≡ a [MOD q]), w m * rieszTerm m k t := by
  rw [rieszLogSum_of_one_le w k q a ht, mul_sum]
  have hfilter : (Icc 1 ⌊t⌋₊).filter (fun m ↦ m ≡ a [MOD q]) =
      ((Icc 1 N).filter (fun m ↦ m ≡ a [MOD q])).filter (fun m : ℕ ↦ (m : ℝ) ≤ t) := by
    ext m; simp only [mem_filter, mem_Icc]
    have hfl : m ≤ ⌊t⌋₊ ↔ (m : ℝ) ≤ t := Nat.le_floor_iff (by linarith)
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨h1, h2.trans hN⟩, h3⟩, hfl.mp h2⟩,
      fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ ↦ ⟨⟨h1, hfl.mpr h4⟩, h3⟩⟩
  rw [hfilter, sum_filter]; exact sum_congr rfl fun _ _ ↦ by dsimp [rieszTerm]; split_ifs <;> ring

private lemma hasDerivAt_rieszSmooth {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (((k + 1).factorial : ℝ)⁻¹) * (Real.log (s / m)) ^ (k + 1))
      ((((k.factorial : ℝ)⁻¹) * (Real.log (t / m)) ^ k) / t) t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_div : HasDerivAt (fun s : ℝ ↦ s / (m : ℝ)) (1 / (m : ℝ)) t := by
    simpa using (hasDerivAt_id t).div_const (m : ℝ)
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (s / m)) (1 / t) t := by
    convert hd_div.log (div_pos ht hm_pos).ne' using 1; field_simp [ht.ne', hm_pos.ne']
  convert (hd_log.pow (k + 1)).const_mul (((k + 1).factorial : ℝ)⁻¹) using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [ht.ne', hfac, hk1]

private lemma continuousOn_rieszSmooth_div {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ ↦ (((k.factorial : ℝ)⁻¹) * (Real.log (t / m)) ^ k) / t)
      (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact ContinuousOn.div (continuousOn_const.mul ((Real.continuousOn_log.comp
    ((continuousOn_id' _).div_const _) fun t ht ↦
      (div_pos (by linarith [ht.1]) (Nat.cast_pos.mpr hm)).ne').pow k))
    (continuousOn_id' _) fun t ht ↦ by linarith [ht.1]

private lemma intervalIntegrable_rieszTerm_div {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    IntervalIntegrable (fun t ↦ rieszTerm m k t / t) volume y₁ y₂ := by
  set c : ℝ := min (max (m : ℝ) y₁) y₂
  have hy₁c : y₁ ≤ c := le_min (le_max_right _ _) hy
  have hcy₂ : c ≤ y₂ := min_le_right _ _
  have hint_left : IntervalIntegrable (fun t ↦ rieszTerm m k t / t) volume y₁ c := by
    by_cases hmy₁ : (m : ℝ) ≤ y₁
    · rw [show c = y₁ by dsimp [c]; rw [max_eq_right hmy₁, min_eq_left hy]]
    · have hc_le_m : c ≤ m := by
        dsimp [c]; rw [max_eq_left (le_of_not_ge hmy₁)]; exact min_le_left _ _
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ c := by rw [ae_iff]; simp
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (Set.uIoc y₁ c), 0 = rieszTerm m k t / t
      exact (ae_restrict_iff' measurableSet_uIoc).mpr (hne.mono fun t ht hmem ↦ by
        rw [Set.uIoc_of_le hy₁c] at hmem; dsimp [rieszTerm]
        have hnot : ¬ (m : ℝ) ≤ t := not_le.mpr ((lt_of_le_of_ne hmem.2 ht).trans_le hc_le_m)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_div])
  have hint_right : IntervalIntegrable (fun t ↦ rieszTerm m k t / t) volume c y₂ := by
    by_cases hmy₂ : y₂ ≤ (m : ℝ)
    · rw [show c = y₂ from min_eq_right (hmy₂.trans (le_max_left _ _))]
    · have hc_ge_m : (m : ℝ) ≤ c := le_min (le_max_left _ _) (le_of_not_ge hmy₂)
      refine (continuousOn_rieszSmooth_div hm k (hy₁.trans hy₁c) hcy₂).intervalIntegrable.congr
        fun t ht ↦ ?_
      rw [Set.uIoc_of_le hcy₂] at ht; dsimp [rieszTerm]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hc_ge_m.trans ht.1.le) h]
  exact hint_left.trans hint_right

private lemma integral_rieszTerm_div {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    (∫ t in y₁..y₂, rieszTerm m k t / t) = rieszTerm m (k + 1) y₂ - rieszTerm m (k + 1) y₁ := by
  set c : ℝ := min (max (m : ℝ) y₁) y₂
  have hy₁c : y₁ ≤ c := le_min (le_max_right _ _) hy
  have hcy₂ : c ≤ y₂ := min_le_right _ _
  have h_left : (∫ t in y₁..c, rieszTerm m k t / t) =
      rieszTerm m (k + 1) c - rieszTerm m (k + 1) y₁ := by
    by_cases hmy₁ : (m : ℝ) ≤ y₁
    · rw [show c = y₁ by dsimp [c]; rw [max_eq_right hmy₁, min_eq_left hy],
        intervalIntegral.integral_same, sub_self]
    · have hc_le_m : c ≤ m := by
        dsimp [c]; rw [max_eq_left (le_of_not_ge hmy₁)]; exact min_le_left _ _
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ c := by rw [ae_iff]; simp
      have hint0 : (∫ t in y₁..c, rieszTerm m k t / t) = ∫ _ in y₁..c, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (hne.mono fun t ht hmem ↦ by
          rw [Set.uIoc_of_le hy₁c] at hmem; dsimp [rieszTerm]
          have hnot : ¬ (m : ℝ) ≤ t := not_le.mpr ((lt_of_le_of_ne hmem.2 ht).trans_le hc_le_m)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_div])
      have hrc : rieszTerm m (k + 1) c = 0 := by
        dsimp [rieszTerm]; split_ifs with hmc
        · rw [le_antisymm hc_le_m hmc, div_self (Nat.cast_ne_zero.mpr (by omega)), Real.log_one,
            zero_pow (Nat.succ_ne_zero k), mul_zero]
        · rfl
      rw [hint0, intervalIntegral.integral_zero, hrc]; dsimp [rieszTerm]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmy₁, sub_zero]
  have h_right : (∫ t in c..y₂, rieszTerm m k t / t) =
      rieszTerm m (k + 1) y₂ - rieszTerm m (k + 1) c := by
    by_cases hmy₂ : y₂ ≤ (m : ℝ)
    · rw [show c = y₂ from min_eq_right (hmy₂.trans (le_max_left _ _)),
        intervalIntegral.integral_same, sub_self]
    · have hm_lt_y₂ : (m : ℝ) < y₂ := not_le.mp hmy₂
      have hc_ge_m : (m : ℝ) ≤ c := le_min (le_max_left _ _) hm_lt_y₂.le
      set f : ℝ → ℝ := fun t ↦ (((k.factorial : ℝ)⁻¹) * (Real.log (t / m)) ^ k) / t
      set F : ℝ → ℝ := fun t ↦ (((k + 1).factorial : ℝ)⁻¹) * (Real.log (t / m)) ^ (k + 1)
      have hcongr : ∫ t in c..y₂, rieszTerm m k t / t = ∫ t in c..y₂, f t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hcy₂] at ht; dsimp [rieszTerm, f]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hc_ge_m.trans ht.1) h]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := f)
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hcy₂] at ht; exact hasDerivAt_rieszSmooth hm k (by linarith [ht.1]))
        (continuousOn_rieszSmooth_div hm k (hy₁.trans hy₁c) hcy₂).intervalIntegrable]
      dsimp [rieszTerm, F]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_lt_y₂.le h,
        ite_eq_left_iff.mpr fun h ↦ absurd hc_ge_m h]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rieszTerm_div hm k hy₁ hy₁c)
    (intervalIntegrable_rieszTerm_div hm k (hy₁.trans hy₁c) hcy₂), h_left, h_right]; ring

/-- Interval integrability of $t \mapsto \psi_k(t; w, q, a) / t$ on $[y_1, y_2]$ for
$1 \le y_1 \le y_2$. -/
theorem intervalIntegrable_rieszLogSum_div (w : ℕ → ℝ) (k q a : ℕ) {y₁ y₂ : ℝ}
    (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    IntervalIntegrable (fun t ↦ rieszLogSum w k q a t / t) volume y₁ y₂ := by
  set S := (Icc 1 ⌊y₂⌋₊).filter (fun m ↦ m ≡ a [MOD q])
  have hsum := IntervalIntegrable.sum S fun m hm ↦
    (intervalIntegrable_rieszTerm_div (mem_Icc.mp (mem_filter.mp hm).1).1 k hy₁ hy).const_mul (w m)
  rw [Finset.sum_fn] at hsum
  refine hsum.congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hy] at ht
  rw [rieszLogSum_eq_sum_rieszTerm w k q a ⌊y₂⌋₊ (hy₁.trans ht.1.le) (Nat.floor_mono ht.2), sum_div]
  exact sum_congr rfl fun m _ ↦ (mul_div_assoc (w m) (rieszTerm m k t) t).symm

/-- **Exact logarithmic integral recursion for Riesz progression sums**: for $1 \le y_1 \le y_2$,
$\int_{y_1}^{y_2} \psi_k(t; w, q, a) \, dt / t = \psi_{k+1}(y_2; w, q, a) -
\psi_{k+1}(y_1; w, q, a)$. -/
theorem integral_rieszLogSum_div (w : ℕ → ℝ) (k q a : ℕ) {y₁ y₂ : ℝ}
    (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    (∫ t in y₁..y₂, rieszLogSum w k q a t / t) =
      rieszLogSum w (k + 1) q a y₂ - rieszLogSum w (k + 1) q a y₁ := by
  set S := (Icc 1 ⌊y₂⌋₊).filter (fun m ↦ m ≡ a [MOD q])
  have hcongr : (∫ t in y₁..y₂, rieszLogSum w k q a t / t) =
      ∫ t in y₁..y₂, ∑ m ∈ S, w m * (rieszTerm m k t / t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hy] at ht
      rw [rieszLogSum_eq_sum_rieszTerm w k q a ⌊y₂⌋₊ (hy₁.trans ht.1) (Nat.floor_mono ht.2),
        sum_div]
      exact sum_congr rfl fun m _ ↦ mul_div_assoc (w m) (rieszTerm m k t) t
  rw [hcongr, intervalIntegral.integral_finsetSum fun m hm ↦
    (intervalIntegrable_rieszTerm_div (mem_Icc.mp (mem_filter.mp hm).1).1 k hy₁ hy).const_mul (w m),
    rieszLogSum_eq_sum_rieszTerm w (k + 1) q a ⌊y₂⌋₊ (hy₁.trans hy) le_rfl,
    rieszLogSum_eq_sum_rieszTerm w (k + 1) q a ⌊y₂⌋₊ hy₁ (Nat.floor_mono hy), ← sum_sub_distrib]
  exact sum_congr rfl fun m hm ↦ by
    rw [intervalIntegral.integral_const_mul,
      integral_rieszTerm_div (mem_Icc.mp (mem_filter.mp hm).1).1 k hy₁ hy, mul_sub]

private noncomputable def mulDiff (h : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ := F (Real.exp h * t) - F t

private lemma iterate_mulDiff_add (h : ℝ) (m : ℕ) (F G : ℝ → ℝ) :
    (mulDiff h)^[m] (fun t ↦ F t + G t) = fun t ↦ (mulDiff h)^[m] F t + (mulDiff h)^[m] G t := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      show mulDiff h (fun t ↦ F t + G t) = fun t ↦ mulDiff h F t + mulDiff h G t from
        funext fun t ↦ by dsimp [mulDiff]; ring, ih]

private lemma iterate_mulDiff_linear_max (h μ : ℝ) (m : ℕ) :
    (mulDiff h)^[m] (fun t ↦ μ * max t 0) = fun t ↦ (Real.exp h - 1) ^ m * (μ * max t 0) := by
  induction m generalizing μ with
  | zero => ext t; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, show mulDiff h (fun t ↦ μ * max t 0) =
      fun t ↦ ((Real.exp h - 1) * μ) * max t 0 from funext fun t ↦ by
        dsimp [mulDiff]
        by_cases ht : 0 ≤ t
        · rw [max_eq_left ht, max_eq_left (mul_nonneg (Real.exp_nonneg h) ht)]; ring
        · have ht' : t ≤ 0 := le_of_not_ge ht
          rw [max_eq_right ht',
            max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg h) ht')]; ring, ih]
    ext t; ring

private lemma abs_iterate_mulDiff_le {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {R : ℝ → ℝ} {X M : ℝ}
    (hX : 0 ≤ X) (hR : ∀ t ∈ Set.Icc 0 (Real.exp ((m : ℝ) * h) * X), |R t| ≤ M)
    {y : ℝ} (hy : y ∈ Set.Icc 0 X) :
    |(mulDiff h)^[m] R y| ≤ (2 : ℝ) ^ m * M := by
  induction m generalizing X y with
  | zero => simpa using hR y ⟨hy.1, by simpa using hy.2⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']; dsimp [mulDiff]
    have h1 := ih (mul_nonneg (Real.exp_nonneg h) hX)
      (fun t ht ↦ hR t ⟨ht.1, ht.2.trans_eq (by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring)⟩)
      ⟨mul_nonneg (Real.exp_nonneg h) hy.1, mul_le_mul_of_nonneg_left hy.2 (Real.exp_nonneg h)⟩
    have h2 := ih hX (fun t ht ↦ hR t ⟨ht.1, ht.2.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by push_cast; linarith)) hX)⟩) hy
    linarith [abs_sub (((mulDiff h)^[m] R) (Real.exp h * y)) (((mulDiff h)^[m] R) y),
      show (2 : ℝ) ^ m * M + (2 : ℝ) ^ m * M = (2 : ℝ) ^ (m + 1) * M by ring]

private lemma iterate_mulDiff_succ_div (h : ℝ) (m : ℕ) (F : ℝ → ℝ) :
    (fun s ↦ (mulDiff h)^[m + 1] F s / s) =
      fun s ↦ Real.exp h * ((mulDiff h)^[m] F (Real.exp h * s) / (Real.exp h * s)) -
        (mulDiff h)^[m] F s / s := funext fun s ↦ by
  rw [Function.iterate_succ_apply']; dsimp [mulDiff]
  rw [sub_div, ← mul_div_assoc, mul_div_mul_left _ _ (Real.exp_pos h).ne']

private lemma intervalIntegrable_iterate_mulDiff_rieszLogSum_div (w : ℕ → ℝ) (q a : ℕ)
    {h : ℝ} (hh : 0 < h) (m j : ℕ) {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    IntervalIntegrable (fun s ↦ (mulDiff h)^[m] (rieszLogSum w j q a) s / s) volume y₁ y₂ := by
  induction m generalizing y₁ y₂ with
  | zero => exact intervalIntegrable_rieszLogSum_div w j q a hy₁ hy
  | succ m ih =>
    have hexp_ge : 1 ≤ Real.exp h := Real.one_le_exp hh.le
    have hcomp := (ih (one_le_mul_of_one_le_of_one_le hexp_ge hy₁)
      (mul_le_mul_of_nonneg_left hy (Real.exp_nonneg h))).comp_mul_left (c := Real.exp h)
    rw [mul_div_cancel_left₀ _ (Real.exp_pos h).ne',
      mul_div_cancel_left₀ _ (Real.exp_pos h).ne'] at hcomp
    rw [iterate_mulDiff_succ_div]
    exact (hcomp.const_mul (Real.exp h)).sub (ih hy₁ hy)

private lemma integral_iterate_mulDiff_rieszLogSum_div (w : ℕ → ℝ) (q a : ℕ)
    {h : ℝ} (hh : 0 < h) (m j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (∫ s in t..(Real.exp h * t), (mulDiff h)^[m] (rieszLogSum w j q a) s / s) =
      (mulDiff h)^[m + 1] (rieszLogSum w (j + 1) q a) t := by
  have hexp_ge : 1 ≤ Real.exp h := Real.one_le_exp hh.le
  induction m generalizing t with
  | zero =>
    rw [Function.iterate_zero, id_eq, Function.iterate_one]
    exact integral_rieszLogSum_div w j q a ht (le_mul_of_one_le_left (by linarith) hexp_ge)
  | succ m ih =>
    have ht_le : t ≤ Real.exp h * t := le_mul_of_one_le_left (by linarith) hexp_ge
    have hint2 := intervalIntegrable_iterate_mulDiff_rieszLogSum_div w q a hh m j ht ht_le
    have hcomp := (intervalIntegrable_iterate_mulDiff_rieszLogSum_div w q a hh m j
      (one_le_mul_of_one_le_of_one_le hexp_ge ht)
      (mul_le_mul_of_nonneg_left ht_le (Real.exp_nonneg h))).comp_mul_left (c := Real.exp h)
    rw [mul_div_cancel_left₀ _ (Real.exp_pos h).ne',
      mul_div_cancel_left₀ _ (Real.exp_pos h).ne'] at hcomp
    rw [iterate_mulDiff_succ_div,
      intervalIntegral.integral_sub (hcomp.const_mul (Real.exp h)) hint2,
      intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left
        (f := fun u ↦ (mulDiff h)^[m] (rieszLogSum w j q a) u / u) (Real.exp h),
      ih (one_le_mul_of_one_le_of_one_le hexp_ge ht), ih ht,
      Function.iterate_succ_apply' (mulDiff h) (m + 1)]
    rfl

private lemma iterate_mulDiff_rieszLogSum_bounds (w : ℕ → ℝ) (j q a : ℕ)
    {h : ℝ} (hh : 0 < h) (m : ℕ) {t c₁ c₂ : ℝ} (ht : 1 ≤ t)
    (hlo : ∀ u ∈ Set.Icc t (Real.exp ((m : ℝ) * h) * t), c₁ ≤ rieszLogSum w j q a u)
    (hhi : ∀ u ∈ Set.Icc t (Real.exp ((m : ℝ) * h) * t), rieszLogSum w j q a u ≤ c₂) :
    c₁ * h ^ m ≤ (mulDiff h)^[m] (rieszLogSum w (j + m) q a) t ∧
      (mulDiff h)^[m] (rieszLogSum w (j + m) q a) t ≤ c₂ * h ^ m := by
  induction m generalizing t with
  | zero => exact ⟨by simpa using hlo t ⟨le_rfl, by simp⟩, by simpa using hhi t ⟨le_rfl, by simp⟩⟩
  | succ m ih =>
    have ht_pos : 0 < t := by linarith
    have ht_le : t ≤ Real.exp h * t := le_mul_of_one_le_left ht_pos.le (Real.one_le_exp hh.le)
    rw [show j + (m + 1) = (j + m) + 1 by omega,
      ← integral_iterate_mulDiff_rieszLogSum_div w q a hh m (j + m) ht]
    have hint_c : ∀ c : ℝ, (∫ s in t..(Real.exp h * t), (c * h ^ m) / s) = c * h ^ (m + 1) :=
      fun c ↦ by
        simp_rw [div_eq_mul_inv]; rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos ht_pos (mul_pos (Real.exp_pos h) ht_pos),
          mul_div_cancel_right₀ _ ht_pos.ne', Real.log_exp]; ring
    have hsub : ∀ s ∈ Set.Icc t (Real.exp h * t),
        Set.Icc s (Real.exp ((m : ℝ) * h) * s) ⊆
          Set.Icc t (Real.exp (((m + 1 : ℕ) : ℝ) * h) * t) := fun s hs u hu ↦
      ⟨hs.1.trans hu.1, hu.2.trans ((mul_le_mul_of_nonneg_left hs.2 (Real.exp_nonneg _)).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring))⟩
    have hint_mid := intervalIntegrable_iterate_mulDiff_rieszLogSum_div w q a hh m (j + m) ht ht_le
    have hint_const : ∀ c : ℝ, IntervalIntegrable (fun s ↦ (c * h ^ m) / s) volume t
        (Real.exp h * t) := fun c ↦ (continuousOn_const.div (continuousOn_id' _) fun s hs ↦ by
      rw [Set.uIcc_of_le ht_le] at hs; linarith [hs.1]).intervalIntegrable
    exact ⟨hint_c c₁ ▸ intervalIntegral.integral_mono_on ht_le (hint_const c₁) hint_mid fun s hs ↦
      div_le_div_of_nonneg_right (ih (ht.trans hs.1) (fun u hu ↦ hlo u (hsub s hs hu))
        (fun u hu ↦ hhi u (hsub s hs hu))).1 (by linarith [hs.1]),
      hint_c c₂ ▸ intervalIntegral.integral_mono_on ht_le hint_mid (hint_const c₂) fun s hs ↦
      div_le_div_of_nonneg_right (ih (ht.trans hs.1) (fun u hu ↦ hlo u (hsub s hs hu))
        (fun u hu ↦ hhi u (hsub s hs hu))).2 (by linarith [hs.1])⟩

private lemma abs_rieszLogError_le_mulDiff_step {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) (q a : ℕ) {x lam y : ℝ}
    (hx : 0 ≤ x) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hy : y ∈ Set.Icc 0 x) :
    |rieszLogError w μ j q a y| ≤
      2 * lam * μ * x +
        (((2 * m : ℕ) : ℝ) ^ m / lam ^ m) *
          sSup ((fun t ↦ |rieszLogError w μ (j + m) q a t|) '' Set.Icc 0 (Real.exp lam * x)) := by
  set M : ℝ := sSup ((fun t ↦ |rieszLogError w μ (j + m) q a t|) '' Set.Icc 0 (Real.exp lam * x))
  have hbdd := bddAbove_abs_rieszLogError_image_Icc w μ (j + m) q a (Real.exp lam * x)
  have hle_M : ∀ t ∈ Set.Icc 0 (Real.exp lam * x), |rieszLogError w μ (j + m) q a t| ≤ M :=
    fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩
  have hexp_ge_one : 1 ≤ Real.exp lam := Real.one_le_exp hlam_pos.le
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hle_M 0 ⟨le_rfl, mul_nonneg (Real.exp_nonneg _) hx⟩)
  have hm_cast_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set h : ℝ := lam / m
  have hh_pos : 0 < h := div_pos hlam_pos hm_cast_pos
  have hh_le_one : h ≤ 1 := (div_le_self hlam_pos.le (Nat.one_le_cast.mpr hm)).trans hlam_le
  have hmh : (m : ℝ) * h = lam := mul_div_cancel₀ lam hm_cast_pos.ne'
  have h2m_ge_two : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ m :=
    (pow_one (2 : ℝ)).symm.le.trans ((pow_le_pow_right₀ one_le_two hm).trans
      (pow_le_pow_left₀ zero_le_two (by exact_mod_cast (show 2 ≤ 2 * m by omega)) m))
  have hcoeff_ge_one : 1 ≤ ((2 * m : ℕ) : ℝ) ^ m / lam ^ m :=
    (one_le_div (pow_pos hlam_pos m)).mpr ((pow_le_one₀ hlam_pos.le hlam_le).trans (by linarith))
  have hrem_eq : (2 : ℝ) ^ m * M / h ^ m = (((2 * m : ℕ) : ℝ) ^ m / lam ^ m) * M := by
    dsimp [h]; push_cast; rw [div_pow, mul_pow]; field_simp [hlam_pos.ne', hm_cast_pos.ne']
  have hdecomp : ∀ t : ℝ, (mulDiff h)^[m] (rieszLogSum w (j + m) q a) t =
      (Real.exp h - 1) ^ m * (μ * max t 0) +
        (mulDiff h)^[m] (rieszLogError w μ (j + m) q a) t := fun t ↦ by
    rw [show rieszLogSum w (j + m) q a = fun s ↦ μ * max s 0 + rieszLogError w μ (j + m) q a s from
      funext fun s ↦ by rw [rieszLogError_def]; ring,
      iterate_mulDiff_add, iterate_mulDiff_linear_max]
  rcases hy with ⟨hy0, hyx⟩
  by_cases hy1 : y < 1
  · have hy_mem : y ∈ Set.Icc 0 (Real.exp lam * x) :=
      ⟨hy0, hyx.trans (le_mul_of_one_le_left hx hexp_ge_one)⟩
    have heq : |rieszLogError w μ j q a y| = |rieszLogError w μ (j + m) q a y| := by
      rw [rieszLogError_def, rieszLogError_def, rieszLogSum_of_lt_one _ _ _ _ hy1,
        rieszLogSum_of_lt_one _ _ _ _ hy1]
    calc |rieszLogError w μ j q a y| = 1 * |rieszLogError w μ (j + m) q a y| := by rw [one_mul, heq]
      _ ≤ (((2 * m : ℕ) : ℝ) ^ m / lam ^ m) * M :=
          mul_le_mul hcoeff_ge_one (hle_M y hy_mem) (abs_nonneg _) (by positivity)
      _ ≤ 2 * lam * μ * x + (((2 * m : ℕ) : ℝ) ^ m / lam ^ m) * M :=
          le_add_of_nonneg_left (by positivity)
  · have h1y : 1 ≤ y := not_lt.mp hy1
    have h1x : 1 ≤ x := h1y.trans hyx
    have hh_pow_pos : 0 < h ^ m := pow_pos hh_pos m
    have hexp_lam := Real.abs_exp_sub_one_le
      (show |lam| ≤ 1 by rw [abs_of_pos hlam_pos]; exact hlam_le)
    rw [abs_of_pos hlam_pos] at hexp_lam
    have hexp_sub : Real.exp lam - 1 ≤ 2 * lam := (abs_le.mp hexp_lam).2
    have h_upper : rieszLogError w μ j q a y ≤
        2 * lam * μ * x + (((2 * m : ℕ) : ℝ) ^ m / lam ^ m) * M := by
      have hlo := (iterate_mulDiff_rieszLogSum_bounds w j q a hh_pos m h1y
        (fun u hu ↦ rieszLogSum_mono hw j q a hu.1)
        (fun u hu ↦ rieszLogSum_mono hw j q a hu.2)).1
      have herr_bd := abs_iterate_mulDiff_le hh_pos.le m hx
        (fun t ht ↦ hle_M t ⟨ht.1, by have h2 := ht.2; rwa [hmh] at h2⟩) ⟨hy0, hyx⟩
      have hdiff_ub : (mulDiff h)^[m] (rieszLogSum w (j + m) q a) y ≤
          (Real.exp h - 1) ^ m * (μ * y) + (2 : ℝ) ^ m * M := by
        rw [hdecomp y, max_eq_left hy0]
        linarith [le_abs_self ((mulDiff h)^[m] (rieszLogError w μ (j + m) q a) y)]
      have hquot_ub : ((Real.exp h - 1) / h) ^ m - 1 ≤ 2 * lam := by
        have hexp_h := Real.abs_exp_sub_one_sub_id_le
          (show |h| ≤ 1 by rw [abs_of_pos hh_pos]; exact hh_le_one)
        have hdiv_le_1h : (Real.exp h - 1) / h ≤ 1 + h :=
          (div_le_iff₀ hh_pos).mpr (by linarith [(abs_le.mp hexp_h).2, sq h])
        have hdiv_le_exp : (Real.exp h - 1) / h ≤ Real.exp h :=
          hdiv_le_1h.trans (by linarith [Real.add_one_le_exp h])
        have hpow_le : ((Real.exp h - 1) / h) ^ m ≤ Real.exp lam :=
          (pow_le_pow_left₀ (div_nonneg (by linarith [Real.one_le_exp hh_pos.le]) hh_pos.le)
            hdiv_le_exp m).trans_eq (by rw [← Real.exp_natCast_mul, hmh])
        linarith
      rw [rieszLogError_of_nonneg w μ j q a hy0]
      have hmul_ub : (rieszLogSum w j q a y - μ * y) * h ^ m ≤
          ((Real.exp h - 1) ^ m - h ^ m) * (μ * y) + (2 : ℝ) ^ m * M := by nlinarith
      have hdiv : rieszLogSum w j q a y - μ * y ≤
          (((Real.exp h - 1) / h) ^ m - 1) * (μ * y) + (2 : ℝ) ^ m * M / h ^ m :=
        ((le_div_iff₀ hh_pow_pos).mpr hmul_ub).trans_eq (by
          rw [div_pow (Real.exp h - 1) h m, add_div, mul_div_right_comm, sub_div,
            div_self hh_pow_pos.ne'])
      have hmain : (((Real.exp h - 1) / h) ^ m - 1) * (μ * y) ≤ 2 * lam * μ * x :=
        (mul_le_mul_of_nonneg_right hquot_ub (by positivity)).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hyx (show 0 ≤ 2 * lam * μ by positivity)])
      linarith
    have h_lower : -rieszLogError w μ j q a y ≤
        2 * lam * μ * x + (((2 * m : ℕ) : ℝ) ^ m / lam ^ m) * M := by
      by_cases hy_exp : Real.exp lam ≤ y
      · set y₀ : ℝ := Real.exp (-lam) * y
        have h1y₀ : 1 ≤ y₀ := by
          dsimp [y₀]; rw [Real.exp_neg, inv_mul_eq_div, one_le_div (Real.exp_pos lam)]; exact hy_exp
        have hy₀_nn : 0 ≤ y₀ := by linarith
        have hy₀_le_x : y₀ ≤ x :=
          (mul_le_of_le_one_left hy0 (Real.exp_le_one_iff.mpr (by linarith))).trans hyx
        have hey₀ : Real.exp ((m : ℝ) * h) * y₀ = y := by
          dsimp [y₀]; rw [hmh, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        have hhi := (iterate_mulDiff_rieszLogSum_bounds w j q a hh_pos m h1y₀
          (fun u hu ↦ rieszLogSum_mono hw j q a hu.1)
          (fun u hu ↦ rieszLogSum_mono hw j q a (hu.2.trans_eq hey₀))).2
        have herr_bd := abs_iterate_mulDiff_le hh_pos.le m hx
          (fun t ht ↦ hle_M t ⟨ht.1, by have h2 := ht.2; rwa [hmh] at h2⟩) ⟨hy₀_nn, hy₀_le_x⟩
        have hdiff_lb : (Real.exp h - 1) ^ m * (μ * y₀) - (2 : ℝ) ^ m * M ≤
            (mulDiff h)^[m] (rieszLogSum w (j + m) q a) y₀ := by
          rw [hdecomp y₀, max_eq_left hy₀_nn]
          linarith [neg_le_abs ((mulDiff h)^[m] (rieszLogError w μ (j + m) q a) y₀)]
        have hquot_ge_one : 1 ≤ ((Real.exp h - 1) / h) ^ m :=
          one_le_pow₀ ((one_le_div hh_pos).mpr (by linarith [Real.add_one_le_exp h]))
        have h1_sub : 1 - Real.exp (-lam) * ((Real.exp h - 1) / h) ^ m ≤ 2 * lam := by
          linarith [Real.add_one_le_exp (-lam),
            le_mul_of_one_le_right (Real.exp_nonneg (-lam)) hquot_ge_one]
        rw [rieszLogError_of_nonneg w μ j q a hy0]
        have hmul_lb : (μ * y - rieszLogSum w j q a y) * h ^ m ≤
            (h ^ m - Real.exp (-lam) * (Real.exp h - 1) ^ m) * (μ * y) + (2 : ℝ) ^ m * M := by
          dsimp [y₀] at hdiff_lb; nlinarith
        have hdiv : μ * y - rieszLogSum w j q a y ≤
            (1 - Real.exp (-lam) * ((Real.exp h - 1) / h) ^ m) * (μ * y) +
              (2 : ℝ) ^ m * M / h ^ m :=
          ((le_div_iff₀ hh_pow_pos).mpr hmul_lb).trans_eq (by
            rw [div_pow (Real.exp h - 1) h m, add_div, mul_div_right_comm, sub_div,
              div_self hh_pow_pos.ne', mul_div_assoc])
        have hmain : (1 - Real.exp (-lam) * ((Real.exp h - 1) / h) ^ m) * (μ * y) ≤
            2 * lam * μ * x :=
          (mul_le_mul_of_nonneg_right h1_sub (by positivity)).trans
            (by nlinarith [mul_le_mul_of_nonneg_left hyx (show 0 ≤ 2 * lam * μ by positivity)])
        linarith
      · have h1_mem : (1 : ℝ) ∈ Set.Icc 0 (Real.exp lam * x) :=
          ⟨zero_le_one, h1x.trans (le_mul_of_one_le_left hx hexp_ge_one)⟩
        have hμ_le_M : μ ≤ M := by
          have h1_eval : |rieszLogError w μ (j + m) q a 1| = μ := by
            rw [rieszLogError_of_nonneg w μ (j + m) q a zero_le_one,
              show j + m = (j + (m - 1)) + 1 by omega, rieszLogSum_succ_one,
              mul_one, zero_sub, abs_neg, abs_of_nonneg hμ]
          exact h1_eval ▸ hle_M 1 h1_mem
        have hy_sub : μ * (y - 1) ≤ 2 * lam * μ * x := by
          calc μ * (y - 1) ≤ μ * (Real.exp lam - 1) :=
                mul_le_mul_of_nonneg_left (by linarith [not_le.mp hy_exp]) hμ
            _ ≤ μ * (2 * lam) := mul_le_mul_of_nonneg_left hexp_sub hμ
            _ = 2 * lam * μ * 1 := by ring
            _ ≤ 2 * lam * μ * x := mul_le_mul_of_nonneg_left h1x (by positivity)
        have hM_mul : M ≤ (((2 * m : ℕ) : ℝ) ^ m / lam ^ m) * M := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff_ge_one hM_nn
        rw [rieszLogError_of_nonneg w μ j q a hy0]
        linarith [rieszLogSum_nonneg hw j q a y]
    exact abs_le.mpr ⟨by linarith, h_upper⟩

/-- **Gallagher's one-step logarithmic de-smoothing bound (pointwise)**: for $w \ge 0$, $\mu \ge 0$,
$x \ge 0$, $0 < \lambda \le 1$, and $y \in [0, x]$, $|r_k(y; w, \mu, q, a)| \le 2 \lambda \mu x +
\frac{2}{\lambda} \sup_{t \in [0, e^\lambda x]} |r_{k+1}(t; w, \mu, q, a)|$. -/
theorem abs_rieszLogError_le_one_step {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m) {μ : ℝ} (hμ : 0 ≤ μ)
    (k q a : ℕ) {x lam y : ℝ} (hx : 0 ≤ x) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hy : y ∈ Set.Icc 0 x) :
    |rieszLogError w μ k q a y| ≤
      2 * lam * μ * x +
        (2 / lam) * sSup ((fun t ↦ |rieszLogError w μ (k + 1) q a t|) ''
          Set.Icc 0 (Real.exp lam * x)) := by
  simpa using abs_rieszLogError_le_mulDiff_step hw hμ k le_rfl q a hx hlam_pos hlam_le hy

/-- **Gallagher's one-step logarithmic de-smoothing bound (supremum form)**: for $w \ge 0$,
$\mu \ge 0$, $x \ge 0$, and $0 < \lambda \le 1$, $\sup_{y \in [0, x]} |r_k(y; w, \mu, q, a)| \le
2 \lambda \mu x + \frac{2}{\lambda} \sup_{t \in [0, e^\lambda x]} |r_{k+1}(t; w, \mu, q, a)|$. -/
theorem sSup_abs_rieszLogError_le_one_step {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m) {μ : ℝ} (hμ : 0 ≤ μ)
    (k q a : ℕ) {x lam : ℝ} (hx : 0 ≤ x) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    sSup ((fun y ↦ |rieszLogError w μ k q a y|) '' Set.Icc 0 x) ≤
      2 * lam * μ * x +
        (2 / lam) * sSup ((fun t ↦ |rieszLogError w μ (k + 1) q a t|) ''
          Set.Icc 0 (Real.exp lam * x)) := by
  refine csSup_le ⟨|rieszLogError w μ k q a 0|, ⟨0, ⟨le_rfl, hx⟩, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact abs_rieszLogError_le_one_step hw hμ k q a hx hlam_pos hlam_le hy

/-- **Gallagher's $k$-step finite-difference Riesz de-smoothing bound ($\lambda^{-k}$ form)**:
for every $k \in \mathbb{N}$, $w \ge 0$, $\mu \ge 0$, $x \ge 0$, and $0 < \lambda \le 1$,
$\sup_{y \in [0, x]} |r_0(y; w, \mu, q, a)| \le (2 \max(k, 1))^k (\lambda \mu x +
\lambda^{-k} \sup_{t \in [0, e^\lambda x]} |r_k(t; w, \mu, q, a)|)$. -/
theorem sSup_abs_rieszLogError_zero_le_pow (k : ℕ) {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    {μ : ℝ} (hμ : 0 ≤ μ) (q a : ℕ) {x lam : ℝ} (hx : 0 ≤ x)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    sSup ((fun y ↦ |rieszLogError w μ 0 q a y|) '' Set.Icc 0 x) ≤
      ((2 * max k 1 : ℕ) : ℝ) ^ k *
        (lam * μ * x +
          (lam ^ k)⁻¹ * sSup ((fun t ↦ |rieszLogError w μ k q a t|) ''
            Set.Icc 0 (Real.exp lam * x))) := by
  refine csSup_le ⟨|rieszLogError w μ 0 q a 0|, ⟨0, ⟨le_rfl, hx⟩, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  rcases eq_or_ne k 0 with rfl | hk_ne
  · simp only [pow_zero, inv_one, one_mul]
    have hbdd := bddAbove_abs_rieszLogError_image_Icc w μ 0 q a (Real.exp lam * x)
    have hy_mem : y ∈ Set.Icc 0 (Real.exp lam * x) :=
      ⟨hy.1, hy.2.trans (le_mul_of_one_le_left hx (Real.one_le_exp hlam_pos.le))⟩
    linarith [le_csSup hbdd ⟨y, hy_mem, rfl⟩, show 0 ≤ lam * μ * x by positivity]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    have hstep := abs_rieszLogError_le_mulDiff_step hw hμ 0 hk q a hx hlam_pos hlam_le hy
    rw [zero_add, div_eq_mul_inv] at hstep; rw [max_eq_left hk]
    have h2k : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ k :=
      (pow_one (2 : ℝ)).symm.le.trans ((pow_le_pow_right₀ one_le_two hk).trans
        (pow_le_pow_left₀ zero_le_two (by exact_mod_cast (show 2 ≤ 2 * k by omega)) k))
    have hmain : 2 * lam * μ * x ≤ ((2 * k : ℕ) : ℝ) ^ k * (lam * μ * x) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right h2k (show 0 ≤ lam * (μ * x) by positivity)
    linarith

/-- **Gallagher's $k$-step inductive logarithmic de-smoothing bound**: for every $k \in \mathbb{N}$,
there exists $C > 0$ such that for any $w \ge 0$, $\mu \ge 0$, $q, a \in \mathbb{N}$, $x \ge 0$,
and $0 < \lambda \le 1$, $\sup_{y \in [0, x]} |r_0(y; w, \mu, q, a)| \le C (\lambda \mu x +
\lambda^{-k(k+1)/2} \sup_{y \in [0, e x]} |r_k(y; w, \mu, q, a)|)$. -/
theorem exists_rieszLogError_zero_le_iterated (k : ℕ) :
    ∃ C > 0, ∀ (w : ℕ → ℝ), (∀ m, 0 ≤ w m) → ∀ {μ : ℝ}, 0 ≤ μ →
      ∀ (q a : ℕ) {x lam : ℝ}, 0 ≤ x → 0 < lam → lam ≤ 1 →
        sSup ((fun y ↦ |rieszLogError w μ 0 q a y|) '' Set.Icc 0 x) ≤
          C * (lam * μ * x +
            (lam ^ (k * (k + 1) / 2))⁻¹ *
              sSup ((fun y ↦ |rieszLogError w μ k q a y|) '' Set.Icc 0 (Real.exp 1 * x))) := by
  refine ⟨((2 * max k 1 : ℕ) : ℝ) ^ k, by positivity,
    fun w hw μ hμ q a x lam hx hlam_pos hlam_le ↦ ?_⟩
  refine (sSup_abs_rieszLogError_zero_le_pow k hw hμ q a hx hlam_pos hlam_le).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ (lam * μ * x)) (by positivity)
  have hk_tri : k ≤ k * (k + 1) / 2 := by
    rcases k with _ | n
    · simp
    · exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (Nat.mul_le_mul_left (n + 1) (by omega))
  have hpow_le : (lam ^ k)⁻¹ ≤ (lam ^ (k * (k + 1) / 2))⁻¹ := by
    rw [← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ ((one_le_inv₀ hlam_pos).mpr hlam_le) hk_tri
  have hsub_Icc : Set.Icc 0 (Real.exp lam * x) ⊆ Set.Icc 0 (Real.exp 1 * x) :=
    Set.Icc_subset_Icc_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlam_le) hx)
  have hsSup_mono :
      sSup ((fun t ↦ |rieszLogError w μ k q a t|) '' Set.Icc 0 (Real.exp lam * x)) ≤
        sSup ((fun t ↦ |rieszLogError w μ k q a t|) '' Set.Icc 0 (Real.exp 1 * x)) :=
    csSup_le_csSup (bddAbove_abs_rieszLogError_image_Icc w μ k q a (Real.exp 1 * x))
      ⟨|rieszLogError w μ k q a 0|, ⟨0, ⟨le_rfl, mul_nonneg (Real.exp_nonneg _) hx⟩, rfl⟩⟩
      (Set.image_mono hsub_Icc)
  have hsSup_nn :
      0 ≤ sSup ((fun t ↦ |rieszLogError w μ k q a t|) '' Set.Icc 0 (Real.exp lam * x)) :=
    (abs_nonneg _).trans (le_csSup (bddAbove_abs_rieszLogError_image_Icc w μ k q a _)
      ⟨0, ⟨le_rfl, mul_nonneg (Real.exp_nonneg _) hx⟩, rfl⟩)
  exact mul_le_mul hpow_le hsSup_mono hsSup_nn (by positivity)

/-- Maximum reduced-residue Riesz progression remainder
$E_k(x; w, \mu, q) = \max_{0 \le a < q,\, \gcd(a, q) = 1} \sup_{y \in [0, x]}
|r_k(y; w, \mu, q, a)|$ for $x \ge 0$ and $q \ge 1$ (and $0$ when $x < 0$ or $q = 0$). -/
noncomputable def maxRieszLogError (w : ℕ → ℝ) (μ : ℝ) (k q : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then 0
  else ((((range q).filter (fun a ↦ Nat.Coprime a q)).sup fun a : ℕ ↦
    Real.toNNReal (sSup ((fun y ↦ |rieszLogError w μ k q a y|) '' Set.Icc 0 x)) : NNReal) : ℝ)

/-- Definitional equation for `LargeSieve.maxRieszLogError`. -/
theorem maxRieszLogError_def (w : ℕ → ℝ) (μ : ℝ) (k q : ℕ) (x : ℝ) :
    maxRieszLogError w μ k q x =
      if x < 0 then 0
      else ((((range q).filter (fun a ↦ Nat.Coprime a q)).sup fun a : ℕ ↦
        Real.toNNReal
          (sSup ((fun y ↦ |rieszLogError w μ k q a y|) '' Set.Icc 0 x)) : NNReal) : ℝ) := by rfl

/-- `LargeSieve.maxRieszLogError` vanishes at modulus $q = 0$. -/
@[simp, grind =]
theorem maxRieszLogError_zero_modulus (w : ℕ → ℝ) (μ : ℝ) (k : ℕ) (x : ℝ) :
    maxRieszLogError w μ k 0 x = 0 := by simp [maxRieszLogError_def]

/-- `LargeSieve.maxRieszLogError` is always nonnegative. -/
@[simp]
theorem maxRieszLogError_nonneg (w : ℕ → ℝ) (μ : ℝ) (k q : ℕ) (x : ℝ) :
    0 ≤ maxRieszLogError w μ k q x := by
  rw [maxRieszLogError_def]; split_ifs <;> [exact le_rfl; exact NNReal.coe_nonneg _]

/-- For $q \ge 1$, the reduced residue classes $\{0 \le a < q : \gcd(a, q) = 1\}$ form a nonempty
`Finset`. -/
theorem filter_range_coprime_nonempty {q : ℕ} (hq : 1 ≤ q) :
    ((range q).filter (fun a ↦ Nat.Coprime a q)).Nonempty := by
  refine ⟨1 % q, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt 1 hq), ?_⟩⟩
  rcases eq_or_lt_of_le hq with rfl | hq2
  · decide
  · rw [Nat.mod_eq_of_lt hq2]; exact Nat.coprime_one_left q

/-- For $q \ge 1$ and $x \ge 0$, `LargeSieve.maxRieszLogError` coincides with the explicit
`Finset.sup'` over reduced residue classes $0 \le a < q$ with $\gcd(a, q) = 1$. -/
theorem maxRieszLogError_eq_sup' (w : ℕ → ℝ) (μ : ℝ) (k : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {x : ℝ} (hx : 0 ≤ x) :
    maxRieszLogError w μ k q x =
      ((range q).filter (fun a ↦ Nat.Coprime a q)).sup' (filter_range_coprime_nonempty hq)
        (fun a ↦ sSup ((fun y ↦ |rieszLogError w μ k q a y|) '' Set.Icc 0 x)) := by
  rw [maxRieszLogError_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]
  set U := (range q).filter (fun a ↦ Nat.Coprime a q)
  set f : ℕ → ℝ := fun a ↦ sSup ((fun y ↦ |rieszLogError w μ k q a y|) '' Set.Icc 0 x)
  have hf_nn : ∀ a, 0 ≤ f a := fun a ↦ (abs_nonneg _).trans
    (le_csSup (bddAbove_abs_rieszLogError_image_Icc w μ k q a x) ⟨0, ⟨le_rfl, hx⟩, rfl⟩)
  have hU := filter_range_coprime_nonempty hq
  refine le_antisymm ?_ ?_
  · have hsup_nn : 0 ≤ U.sup' hU f := (hf_nn hU.choose).trans (le_sup' f hU.choose_spec)
    rw [← Real.coe_toNNReal _ hsup_nn, NNReal.coe_le_coe]
    exact Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal (le_sup' f ha)
  · rw [sup'_le_iff]; intro a ha
    have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun b ↦ Real.toNNReal (f b)) ha)
    rwa [Real.coe_toNNReal _ (hf_nn a)] at hcoe

/-- Pointwise bound $|r_k(y; w, \mu, q, a)| \le E_k(x; w, \mu, q)$ for every $q \ge 1$, every
$a \in \mathbb{N}$ coprime to $q$, and every $y \in [0, x]$. -/
theorem abs_rieszLogError_le_maxRieszLogError (w : ℕ → ℝ) (μ : ℝ) (k : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {a : ℕ} (ha : Nat.Coprime a q) {x y : ℝ} (hy : y ∈ Set.Icc 0 x) :
    |rieszLogError w μ k q a y| ≤ maxRieszLogError w μ k q x := by
  have hx : 0 ≤ x := hy.1.trans hy.2
  rw [maxRieszLogError_eq_sup' w μ k hq hx,
    rieszLogError_congr_modEq w μ k q (Nat.mod_modEq a q).symm y]
  have ha_mem : a % q ∈ (range q).filter (fun r ↦ Nat.Coprime r q) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hq),
      by rw [Nat.Coprime, ← Nat.gcd_rec q a, Nat.gcd_comm]; exact ha⟩
  exact (le_csSup (bddAbove_abs_rieszLogError_image_Icc w μ k q (a % q) x) ⟨y, hy, rfl⟩).trans
    (le_sup' (fun r ↦ sSup ((fun t ↦ |rieszLogError w μ k q r t|) '' Set.Icc 0 x)) ha_mem)

/-- **Gallagher's modulus-summed $k$-step Bombieri–Vinogradov de-smoothing bound**: for every
$k \in \mathbb{N}$, there exists $C > 0$ such that for any finite modulus set
$Q \subseteq \mathbb{N}$, $w \ge 0$, $\mu : \mathbb{N} \to \mathbb{R}$ with $\mu(q) \ge 0$ on $Q$,
$x \ge 0$, and $0 < \lambda \le 1$, $\sum_{q \in Q} E_0(x; w, \mu(q), q) \le
C (\lambda x \sum_{q \in Q} \mu(q) + \lambda^{-k(k+1)/2} \sum_{q \in Q} E_k(e x; w, \mu(q), q))$. -/
theorem exists_sum_maxRieszLogError_zero_le (k : ℕ) :
    ∃ C > 0, ∀ (Q : Finset ℕ) {w : ℕ → ℝ}, (∀ m, 0 ≤ w m) →
      ∀ {μ : ℕ → ℝ}, (∀ q ∈ Q, 0 ≤ μ q) → ∀ {x lam : ℝ}, 0 ≤ x → 0 < lam → lam ≤ 1 →
        ∑ q ∈ Q, maxRieszLogError w (μ q) 0 q x ≤
          C * (lam * x * ∑ q ∈ Q, μ q +
            (lam ^ (k * (k + 1) / 2))⁻¹ *
              ∑ q ∈ Q, maxRieszLogError w (μ q) k q (Real.exp 1 * x)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_rieszLogError_zero_le_iterated k
  refine ⟨C, hC_pos, fun Q w hw μ hμ x lam hx hlam_pos hlam_le ↦ ?_⟩
  have h_each : ∀ q ∈ Q, maxRieszLogError w (μ q) 0 q x ≤
      C * (lam * μ q * x +
        (lam ^ (k * (k + 1) / 2))⁻¹ * maxRieszLogError w (μ q) k q (Real.exp 1 * x)) := by
    intro q hqQ
    by_cases hq0 : q = 0
    · subst hq0; simp only [maxRieszLogError_zero_modulus, mul_zero, add_zero]
      have := hμ 0 hqQ; positivity
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      have hexpx : 0 ≤ Real.exp 1 * x := mul_nonneg (Real.exp_nonneg _) hx
      rw [maxRieszLogError_eq_sup' w (μ q) 0 hq1 hx, sup'_le_iff]; intro a ha
      refine (hC w hw (hμ q hqQ) q a hx hlam_pos hlam_le).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (lam * μ q * x))
          hC_pos.le)
      rw [maxRieszLogError_eq_sup' w (μ q) k hq1 hexpx]
      exact le_sup' (fun r ↦ sSup ((fun t ↦ |rieszLogError w (μ q) k q r t|) ''
        Set.Icc 0 (Real.exp 1 * x))) ha
  refine (sum_le_sum h_each).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]; congr 2; rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Explicit `Finset.sup'` and `sSup` formulation of
`LargeSieve.exists_sum_maxRieszLogError_zero_le` over positive moduli
$Q \subseteq \mathbb{N}_{>0}$. -/
theorem exists_sum_sup_rieszLogError_zero_le (k : ℕ) :
    ∃ C > 0, ∀ {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 1 ≤ q) {w : ℕ → ℝ}, (∀ m, 0 ≤ w m) →
      ∀ {μ : ℕ → ℝ}, (∀ q ∈ Q, 0 ≤ μ q) → ∀ {x lam : ℝ}, 0 ≤ x → 0 < lam → lam ≤ 1 →
        (∑ q ∈ Q.attach, ((range q.val).filter (fun a ↦ Nat.Coprime a q.val)).sup'
          (filter_range_coprime_nonempty (hQ q.val q.property))
          (fun a ↦ sSup ((fun y ↦ |rieszLogError w (μ q.val) 0 q.val a y|) '' Set.Icc 0 x))) ≤
          C * (lam * x * ∑ q ∈ Q, μ q +
            (lam ^ (k * (k + 1) / 2))⁻¹ *
              ∑ q ∈ Q.attach, ((range q.val).filter (fun a ↦ Nat.Coprime a q.val)).sup'
                (filter_range_coprime_nonempty (hQ q.val q.property))
                (fun a ↦ sSup ((fun y ↦ |rieszLogError w (μ q.val) k q.val a y|) ''
                  Set.Icc 0 (Real.exp 1 * x)))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_sum_maxRieszLogError_zero_le k
  refine ⟨C, hC_pos, fun {Q} hQ {w} hw {μ} hμ {x lam} hx hlam_pos hlam_le ↦ ?_⟩
  have hexpx : 0 ≤ Real.exp 1 * x := mul_nonneg (Real.exp_nonneg _) hx
  have hlhs : (∑ q ∈ Q, maxRieszLogError w (μ q) 0 q x) = _ :=
    (sum_attach Q (fun q ↦ maxRieszLogError w (μ q) 0 q x)).symm.trans
      (sum_congr rfl fun q _ ↦ maxRieszLogError_eq_sup' w (μ q.val) 0 (hQ q.val q.property) hx)
  have hrhs : (∑ q ∈ Q, maxRieszLogError w (μ q) k q (Real.exp 1 * x)) = _ :=
    (sum_attach Q (fun q ↦ maxRieszLogError w (μ q) k q (Real.exp 1 * x))).symm.trans
      (sum_congr rfl fun q _ ↦ maxRieszLogError_eq_sup' w (μ q.val) k (hQ q.val q.property) hexpx)
  rw [← hlhs, ← hrhs]; exact hC Q hw hμ hx hlam_pos hlam_le

end RieszLogSmoothing

/-! ### Concrete `[Nontrivial]` witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- Concrete tight rank-one bilinear duality witness on `Fin 2`: for $u = (1, i)$ and $v = (1, 1)$,
the rank-one kernel $K(i, j) = u_i \overline{v_j}$ satisfies both primal and adjoint $\ell^2$
bounds with sharp constant $C = 4$ and attains equality $8 = 4 \cdot 2$ at $a = v$. -/
theorem rankOne_bilinear_duality_tight :
    let u : Fin 2 → ℂ := ![1, Complex.I]
    let v : Fin 2 → ℂ := ![1, 1]
    let K : Fin 2 → Fin 2 → ℂ := fun i j ↦ u i * star (v j)
    (∀ a : Fin 2 → ℂ, ∑ i : Fin 2, ‖∑ j : Fin 2, K i j * a j‖ ^ 2 ≤ 4 * ∑ j : Fin 2, ‖a j‖ ^ 2) ∧
      (∀ b : Fin 2 → ℂ,
        ∑ j : Fin 2, ‖∑ i : Fin 2, star (K i j) * b i‖ ^ 2 ≤ 4 * ∑ i : Fin 2, ‖b i‖ ^ 2) ∧
      ∑ i : Fin 2, ‖∑ j : Fin 2, K i j * v j‖ ^ 2 = 8 ∧
      4 * ∑ j : Fin 2, ‖v j‖ ^ 2 = 8 := by
  dsimp only
  set u : Fin 2 → ℂ := ![1, Complex.I]
  set v : Fin 2 → ℂ := ![1, 1]
  set K : Fin 2 → Fin 2 → ℂ := fun i j ↦ u i * star (v j)
  have hprimal : ∀ a : Fin 2 → ℂ,
      ∑ i : Fin 2, ‖∑ j : Fin 2, K i j * a j‖ ^ 2 ≤ 4 * ∑ j : Fin 2, ‖a j‖ ^ 2 := fun a ↦ by
    simp only [Fin.sum_univ_two, K, u, v, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
      mul_one, one_mul]
    rw [show ‖Complex.I * a 0 + Complex.I * a 1‖ = ‖a 0 + a 1‖ by
      rw [← mul_add, norm_mul, Complex.norm_I, one_mul]]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a 0) (a 1)) 2,
      sq_nonneg (‖a 0‖ - ‖a 1‖)]
  refine ⟨hprimal, (sum_norm_sum_mul_sq_le_iff_dual univ univ K (by norm_num)).mp hprimal, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, u, v, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, mul_one]
    rw [show ‖(1 : ℂ) + 1‖ = 2 by norm_num,
      show ‖Complex.I + Complex.I‖ = 2 by
        rw [← two_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]]
    norm_num
  · simp [Fin.sum_univ_two, v]; norm_num

/-- Sharpness of the nonnegativity hypothesis $C \ge 0$ in
`LargeSieve.sum_norm_sum_mul_sq_le_iff_dual`: for every $C < 0$, the equivalence fails on
`Fin 2` (with $I = \emptyset$, $J = \mathrm{univ}$, and $K = 0$). -/
theorem not_sum_norm_sum_mul_sq_le_iff_dual_of_neg {C : ℝ} (hC : C < 0) :
    ¬ ((∀ a : Fin 2 → ℂ,
          ∑ i ∈ (∅ : Finset (Fin 2)),
            ‖∑ j ∈ (univ : Finset (Fin 2)), (0 : Fin 2 → Fin 2 → ℂ) i j * a j‖ ^ 2 ≤
              C * ∑ j ∈ univ, ‖a j‖ ^ 2) ↔
        (∀ b : Fin 2 → ℂ,
          ∑ j ∈ (univ : Finset (Fin 2)),
            ‖∑ i ∈ (∅ : Finset (Fin 2)), star ((0 : Fin 2 → Fin 2 → ℂ) i j) * b i‖ ^ 2 ≤
              C * ∑ i ∈ ∅, ‖b i‖ ^ 2)) := by
  intro hiff
  have hlhs := hiff.mpr (by simp) (fun _ ↦ 1)
  simp only [sum_empty, Fin.sum_univ_two, norm_one, one_pow] at hlhs
  linarith

/-- Active $2$-term positive evaluation for Gallagher's continuous $L^2$ mean value theorem on
`Fin 2` with frequencies $\omega = (1, 2)$, coefficients $c = (1, 1)$, and $T = 1$: both the
vertical $L^2$ integral and the logarithmic window integral are strictly positive. -/
theorem gallagher_mean_value_two_term_pos :
    let ω : Fin 2 → ℝ := ![1, 2]
    let c : Fin 2 → ℂ := ![1, 1]
    (0 < ∫ t in (-1 : ℝ)..1, ‖∑ i : Fin 2, c i * (ω i : ℂ) ^ (-Complex.I * t)‖ ^ 2) ∧
      (0 < ∫ x in Set.Ioi (0 : ℝ),
        ‖∑ i ∈ (univ : Finset (Fin 2)) with x < ω i ∧ ω i ≤ x * Real.exp 1, c i‖ ^ 2 / x) := by
  dsimp only
  set ω : Fin 2 → ℝ := ![1, 2]
  set c : Fin 2 → ℂ := ![1, 1]
  have hω_pos : ∀ i ∈ (univ : Finset (Fin 2)), 0 < ω i := fun i _ ↦ by fin_cases i <;> simp [ω]
  refine ⟨?_, ?_⟩
  · set f : ℝ → ℝ := fun t ↦ ‖∑ i : Fin 2, c i * (ω i : ℂ) ^ (-Complex.I * t)‖ ^ 2
    have hf0 : 0 < f 0 := by simp [f, c, ω, Fin.sum_univ_two]
    exact intervalIntegral.integral_pos (by norm_num)
      (continuous_norm_sum_cpow_sq univ hω_pos c).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨by norm_num, by norm_num⟩, hf0⟩
  · set g : ℝ → ℝ := fun x ↦
      ‖∑ i ∈ (univ : Finset (Fin 2)) with x < ω i ∧ ω i ≤ x * Real.exp 1, c i‖ ^ 2 / x
    have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
      simpa only [div_one] using integrableOn_norm_sum_cpow_window_sq_div univ hω_pos c 1
    have he2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    set a₀ : ℝ := 2 / Real.exp 1
    have ha₀_pos : 0 < a₀ := div_pos zero_lt_two (Real.exp_pos 1)
    have ha₀_lt_one : a₀ < 1 := (div_lt_one (Real.exp_pos 1)).mpr he2
    have hsub : Set.Ioo a₀ 1 ⊆ Set.Ioi 0 := fun _ hx ↦ ha₀_pos.trans hx.1
    have hlo_on : ∀ x ∈ Set.Ioo a₀ 1, (4 : ℝ) ≤ g x := fun x ⟨hx1, hx2⟩ ↦ by
      have hx_pos : 0 < x := ha₀_pos.trans hx1
      have h2_lt : 2 < x * Real.exp 1 := (div_lt_iff₀ (Real.exp_pos 1)).mp hx1
      have hfilt : (univ : Finset (Fin 2)).filter (fun i ↦ x < ω i ∧ ω i ≤ x * Real.exp 1) =
          univ := by
        ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
        fin_cases i <;> simp [ω] <;> constructor <;> linarith
      dsimp [g]; rw [hfilt, Fin.sum_univ_two]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show ‖(1 : ℂ) + 1‖ ^ 2 = 4 by norm_num, le_div_iff₀ hx_pos]; linarith
    have hint_const : IntegrableOn (fun _ : ℝ ↦ (4 : ℝ)) (Set.Ioo a₀ 1) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hpos_const : 0 < ∫ _ in Set.Ioo a₀ 1, (4 : ℝ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ha₀_lt_one.le), smul_eq_mul]; linarith
    exact hpos_const.trans_le ((setIntegral_mono_on hint_const (hg_int.mono_set hsub)
      measurableSet_Ioo hlo_on).trans (setIntegral_mono_set hg_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ div_nonneg (sq_nonneg _) (le_of_lt hx))
      (Filter.Eventually.of_forall hsub)))

/-- Concrete non-zero evaluation of `LargeSieve.rieszLogSum` at $k = 0$: on odd integers up to
$y = 4$ weighted by $w(m) = m$, $\psi_0(4; w, 2, 1) = 1 + 3 = 4$. -/
theorem rieszLogSum_eval_zero :
    rieszLogSum (fun m ↦ (m : ℝ)) 0 2 1 4 = 4 := by
  rw [rieszLogSum_zero _ 2 1 (by norm_num), show ⌊(4 : ℝ)⌋₊ = 4 by norm_num,
    show (Icc 1 4).filter (fun m ↦ m ≡ 1 [MOD 2]) = {1, 3} by decide]
  norm_num

/-- Concrete strictly positive evaluation of `LargeSieve.rieszLogSum` at smoothing order $k = 1$:
$\psi_1(4; m \mapsto m, 2, 1) = \log 4 + 3 \log(4/3) > 0$. -/
theorem rieszLogSum_eval_one_pos :
    0 < rieszLogSum (fun m ↦ (m : ℝ)) 1 2 1 4 := by
  rw [rieszLogSum_of_one_le _ 1 2 1 (by norm_num), show ⌊(4 : ℝ)⌋₊ = 4 by norm_num,
    show (Icc 1 4).filter (fun m ↦ m ≡ 1 [MOD 2]) = {1, 3} by decide, sum_pair (by decide)]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one, Nat.cast_ofNat]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 1),
    Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]

end Witnesses

end LargeSieve
