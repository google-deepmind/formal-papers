module

public import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Univariate Fejér and de la Vallée Poussin Kernels, Circular Distance, and Reproduction

This module develops the classical real-variable trigonometric Fejér kernel $K_N$, the circular
distance on $\mathbb{R} / 2\pi\mathbb{Z}$ with quantitative off-peak and main-lobe estimates, and
the delayed de la Vallée Poussin kernel $V_m = 2 K_{2m} - K_m$ under standard Lean axioms.

## Main definitions

* `PaperLib.Quadrature.trigFejerKernel`: classical $N$-term trigonometric Fejér kernel
  $K_N(\psi) = \frac{1}{N} \sum_{k, l = 0}^{N - 1} \cos((k - l)\psi)$ ($0$ at $N = 0$).
* `PaperLib.Quadrature.deLaValleePoussinKernel`: delayed de la Vallée Poussin kernel
  $V_m(\psi) = 2 K_{2m}(\psi) - K_m(\psi)$.
* `PaperLib.Quadrature.torusDist`: circular distance $\inf_{k \in \mathbb{Z}} |\varphi - \psi +
  2\pi k|$ on $\mathbb{R} / 2\pi\mathbb{Z}$.
* `PaperLib.Quadrature.offPeakFejerSup`: supremum of $K_N$ over angles at circular distance at
  least $\delta$ from $0$.

## Main results

* `PaperLib.Quadrature.continuous_trigFejerKernel`, `PaperLib.Quadrature.trigFejerKernel_nonneg`,
  `PaperLib.Quadrature.trigFejerKernel_zero_left`, `PaperLib.Quadrature.trigFejerKernel_one_left`,
  `PaperLib.Quadrature.trigFejerKernel_zero_right`, `PaperLib.Quadrature.trigFejerKernel_neg`,
  `PaperLib.Quadrature.trigFejerKernel_add_two_pi`, `PaperLib.Quadrature.trigFejerKernel_periodic`,
  `PaperLib.Quadrature.trigFejerKernel_le`, `PaperLib.Quadrature.trigFejerKernel_eq_of_sin_eq_zero`,
  `PaperLib.Quadrature.trigFejerKernel_eq_sum_cos`,
  `PaperLib.Quadrature.trigFejerKernel_eq_sum_cos_succ`,
  `PaperLib.Quadrature.trigFejerKernel_eq_inv_mul_norm_sq_exp`,
  `PaperLib.Quadrature.trigFejerKernel_eq_sum_fourier_exp`,
  `PaperLib.Quadrature.trigFejerKernel_mul_sin_sq`,
  `PaperLib.Quadrature.trigFejerKernel_eq_sin_div_sin`,
  `PaperLib.Quadrature.integral_trigFejerKernel`,
  `PaperLib.Quadrature.intervalIntegral_trigFejerKernel`: symmetries, closed-form identities,
  Fourier expansions, and unit $L^1$ mass for `trigFejerKernel`.
* `PaperLib.Quadrature.deLaValleePoussinKernel_neg`,
  `PaperLib.Quadrature.deLaValleePoussinKernel_add_two_pi`,
  `PaperLib.Quadrature.continuous_deLaValleePoussinKernel`,
  `PaperLib.Quadrature.integral_abs_deLaValleePoussinKernel_le`,
  `PaperLib.Quadrature.reproducing_deLaValleePoussinKernel`,
  `PaperLib.Quadrature.isTrigPolyDegLE_eval_affine_cos_sin`,
  `PaperLib.Quadrature.exists_not_reproduced_by_deLaValleePoussinKernel`: $L^1$ bound
  $\le 3$, degree-$m$ trigonometric reproduction, affine trigonometric pullback, and degree-$2$
  sharpness.
* `PaperLib.Quadrature.torusDist_nonneg`, `PaperLib.Quadrature.torusDist_le_pi`,
  `PaperLib.Quadrature.torusDist_comm`, `PaperLib.Quadrature.torusDist_self`,
  `PaperLib.Quadrature.exists_int_abs_add_eq_torusDist`,
  `PaperLib.Quadrature.torusDist_eq_zero_iff`,
  `PaperLib.Quadrature.torusDist_eq_abs_of_abs_le_pi`,
  `PaperLib.Quadrature.torusDist_add_two_pi_mul_int`,
  `PaperLib.Quadrature.trigFejerKernel_sub_eq_of_torusDist_eq_zero`: circular torus distance API.
* `PaperLib.Quadrature.one_div_mul_sin_sq_le_pi_sq_div`,
  `PaperLib.Quadrature.trigFejerKernel_le_of_abs_le_pi`,
  `PaperLib.Quadrature.trigFejerKernel_le_pi_sq_of_abs_le_pi`,
  `PaperLib.Quadrature.trigFejerKernel_le_of_torusDist`,
  `PaperLib.Quadrature.trigFejerKernel_le_pi_sq_of_torusDist`,
  `PaperLib.Quadrature.offPeakFejerSup_nonneg`,
  `PaperLib.Quadrature.trigFejerKernel_sub_le_offPeakFejerSup`,
  `PaperLib.Quadrature.offPeakFejerSup_le`, `PaperLib.Quadrature.offPeakFejerSup_le_pi_sq`,
  `PaperLib.Quadrature.sin_div_half_sq_pos`, `PaperLib.Quadrature.sin_div_half_sq_lt_one`,
  `PaperLib.Quadrature.trigFejerKernel_mainLobe_ge`: quantitative off-peak decay and main-lobe
  lower bounds.

## References

* Ch. de la Vallée Poussin, *Leçons sur l'approximation des fonctions d'une variable réelle*,
  Gauthier-Villars (1919).
* A. Zygmund, *Trigonometric Series*, Cambridge University Press (2003, orig. 1959),
  doi:10.1017/cbo9781316036587.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, Cambridge University Press (2004),
  doi:10.1017/cbo9781139165372.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  Springer Monographs in Mathematics, Springer (2013), doi:10.1007/978-1-4614-6660-4.
* L. Grafakos, *Classical Fourier Analysis*, Graduate Texts in Mathematics, Springer (2014),
  doi:10.1007/978-1-4939-1194-3.
* G. Pólya and I. J. Schoenberg, *Remarks on de la Vallée Poussin means and convex conformal maps
  of the circle*, Pacific J. Math. **8** (1958), 295–334, doi:10.2140/pjm.1958.8.295.
* P. L. Butzer and R. J. Nessel, *Fourier Analysis and Approximation*, Birkhäuser (1971),
  doi:10.1007/978-3-0348-7448-9.
* Ruigang Zheng, Xiaosheng Zhuang, *On the existence and estimates of nested spherical designs*,
  arXiv:2405.10607 (2024) (source licensed under CC BY 4.0).

## Tags

Fejér kernel, de la Vallée Poussin kernel, trigonometric polynomial, circular distance, main lobe
-/

public section

noncomputable section

open MeasureTheory
open scoped Interval

namespace PaperLib.Quadrature

/-! ### 1. Trigonometric Fejér Kernel -/

/-- Classical trigonometric Fejér kernel
$K_N(\psi) = \frac{1}{N} \sum_{k = 0}^{N - 1} \sum_{l = 0}^{N - 1} \cos((k - l)\psi)$ for
$N \ge 1$ (and $0$ for $N = 0$). -/
def trigFejerKernel (N : ℕ) (ψ : ℝ) : ℝ :=
  if N = 0 then 0
  else (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
    Real.cos (((k : ℝ) - (l : ℝ)) * ψ)

/-- Defining equation for `PaperLib.Quadrature.trigFejerKernel`. -/
theorem trigFejerKernel_def (N : ℕ) (ψ : ℝ) :
    trigFejerKernel N ψ = if N = 0 then 0
      else (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        Real.cos (((k : ℝ) - (l : ℝ)) * ψ) := by
  rfl

/-- At `N = 0`, the trigonometric Fejér kernel vanishes identically. -/
@[simp]
theorem trigFejerKernel_zero_left (ψ : ℝ) : trigFejerKernel 0 ψ = 0 := by
  simp [trigFejerKernel_def]

/-- At `N = 1` (degree `0`), the trigonometric Fejér kernel is identically `1`. -/
@[simp]
theorem trigFejerKernel_one_left (ψ : ℝ) : trigFejerKernel 1 ψ = 1 := by
  simp [trigFejerKernel_def]

private lemma sum_cos_sub_eq_sq_add_sq (N : ℕ) (ψ : ℝ) :
    (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) =
      (∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * ψ)) ^ 2 +
        (∑ k ∈ Finset.range N, Real.sin ((k : ℝ) * ψ)) ^ 2 := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sub_mul, Real.cos_sub]

/-- Pointwise nonnegativity $K_N(\psi) \ge 0$ for all $N \in \mathbb{N}$ and
$\psi \in \mathbb{R}$. -/
theorem trigFejerKernel_nonneg (N : ℕ) (ψ : ℝ) : 0 ≤ trigFejerKernel N ψ := by
  rw [trigFejerKernel_def]
  split_ifs with hN
  · exact le_rfl
  · refine mul_nonneg (by positivity) ?_
    rw [sum_cos_sub_eq_sq_add_sq]
    positivity

/-- Peak value $K_N(0) = N$ for all $N \in \mathbb{N}$. -/
@[simp]
theorem trigFejerKernel_zero_right (N : ℕ) : trigFejerKernel N 0 = (N : ℝ) := by
  rw [trigFejerKernel_def]
  split_ifs with hN
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    simp [inv_mul_cancel_left₀ hN_pos.ne']

/-- Global upper bound $K_N(\psi) \le N$ for all $N \in \mathbb{N}$ and $\psi \in \mathbb{R}$. -/
theorem trigFejerKernel_le (N : ℕ) (ψ : ℝ) : trigFejerKernel N ψ ≤ (N : ℝ) := by
  rw [trigFejerKernel_def]
  split_ifs with hN
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum :
        (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) ≤
          ∑ _k ∈ Finset.range N, ∑ _l ∈ Finset.range N, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Real.cos_le_one _
    simpa [inv_mul_cancel_left₀ hN_pos.ne'] using
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)

/-- Evenness $K_N(-\psi) = K_N(\psi)$. -/
@[simp]
theorem trigFejerKernel_neg (N : ℕ) (ψ : ℝ) :
    trigFejerKernel N (-ψ) = trigFejerKernel N ψ := by
  rw [trigFejerKernel_def, trigFejerKernel_def]
  split_ifs with hN
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_neg, Real.cos_neg]

/-- $2\pi$-periodicity $K_N(\psi + 2\pi) = K_N(\psi)$. -/
theorem trigFejerKernel_add_two_pi (N : ℕ) (ψ : ℝ) :
    trigFejerKernel N (ψ + 2 * Real.pi) = trigFejerKernel N ψ := by
  rw [trigFejerKernel_def, trigFejerKernel_def]
  split_ifs with hN
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hper : (((k : ℝ) - (l : ℝ)) * (ψ + 2 * Real.pi)) =
        ((k : ℝ) - (l : ℝ)) * ψ + (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hper, Real.cos_add_int_mul_two_pi]

/-- $2\pi$-periodicity of `PaperLib.Quadrature.trigFejerKernel N` in `Function.Periodic` form. -/
theorem trigFejerKernel_periodic (N : ℕ) :
    Function.Periodic (trigFejerKernel N) (2 * Real.pi) :=
  fun ψ ↦ trigFejerKernel_add_two_pi N ψ

/-- Continuity of `PaperLib.Quadrature.trigFejerKernel N` on `ℝ`. -/
@[fun_prop]
theorem continuous_trigFejerKernel (N : ℕ) : Continuous (trigFejerKernel N) := by
  rw [funext (trigFejerKernel_def N)]
  split_ifs <;> fun_prop

/-- Whenever $\sin(\psi / 2) = 0$, $\psi \in 2\pi\mathbb{Z}$ and $K_N(\psi) = N$. -/
theorem trigFejerKernel_eq_of_sin_eq_zero (N : ℕ) {ψ : ℝ}
    (hψ : Real.sin (ψ / 2) = 0) :
    trigFejerKernel N ψ = (N : ℝ) := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hψ
  have hper : trigFejerKernel N (0 + k • (2 * Real.pi)) = trigFejerKernel N 0 :=
    (trigFejerKernel_periodic N).zsmul k 0
  have hψ_eq : ψ = 0 + k • (2 * Real.pi) := by rw [zsmul_eq_mul]; linarith
  rw [hψ_eq, hper, trigFejerKernel_zero_right]

/-- Complex-exponential norm-squared formula
$K_N(\psi) = \frac{1}{N} \left\|\sum_{r=0}^{N-1} e^{i r \psi}\right\|^2$ for $N \ge 1$. -/
theorem trigFejerKernel_eq_inv_mul_norm_sq_exp {N : ℕ} (hN : 1 ≤ N) (ψ : ℝ) :
    trigFejerKernel N ψ =
      (N : ℝ)⁻¹ * ‖∑ r ∈ Finset.range N, Complex.exp (Complex.I * (r : ℂ) * (ψ : ℂ))‖ ^ 2 := by
  have hN0 : N ≠ 0 := by omega
  rw [trigFejerKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN0, sum_cos_sub_eq_sq_add_sq]
  congr 1
  set z : ℂ := ∑ r ∈ Finset.range N, Complex.exp (Complex.I * (r : ℂ) * (ψ : ℂ))
  have hz_re : z.re = ∑ r ∈ Finset.range N, Real.cos ((r : ℝ) * ψ) := by
    dsimp only [z]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show Complex.I * (r : ℂ) * (ψ : ℂ) = (((r : ℝ) * ψ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hz_im : z.im = ∑ r ∈ Finset.range N, Real.sin ((r : ℝ) * ψ) := by
    dsimp only [z]
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show Complex.I * (r : ℂ) * (ψ : ℂ) = (((r : ℝ) * ψ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]
  rw [← hz_re, ← hz_im, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

private lemma double_sum_cos_eq_triangular (N : ℕ) (ψ : ℝ) :
    (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) =
      (N : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * ψ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hstep_lhs :
          (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
            Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) =
          (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) +
            1 + 2 * ∑ l ∈ Finset.range n, Real.cos (((n : ℝ) - (l : ℝ)) * ψ) := by
        rw [Finset.sum_range_succ]
        have h1 : (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (n + 1),
            Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) =
            (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) +
              ∑ k ∈ Finset.range n, Real.cos (((n : ℝ) - (k : ℝ)) * ψ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_range_succ,
            show ((k : ℝ) - (n : ℝ)) * ψ = -(((n : ℝ) - (k : ℝ)) * ψ) by ring, Real.cos_neg]
        rw [h1, Finset.sum_range_succ, sub_self, zero_mul, Real.cos_zero]
        ring
      have hrefl : (∑ l ∈ Finset.range n, Real.cos (((n : ℝ) - (l : ℝ)) * ψ)) =
          ∑ j ∈ Finset.Ico 1 (n + 1), Real.cos ((j : ℝ) * ψ) := by
        rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega,
          ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l < n := Finset.mem_range.mp hl
        have hsub : (n : ℝ) - ((n - 1 - l : ℕ) : ℝ) = ((1 + l : ℕ) : ℝ) := by
          have hnat : (n - 1 - l) + (1 + l) = n := by omega
          have hreal : ((n - 1 - l : ℕ) : ℝ) + ((1 + l : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [hsub]
      rw [hstep_lhs, ih, hrefl, Finset.sum_Ico_succ_top hn1]
      push_cast
      have hsplit :
          (∑ j ∈ Finset.Ico 1 n, ((n : ℝ) + 1 - (j : ℝ)) * Real.cos ((j : ℝ) * ψ)) =
          (∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * ψ)) +
            ∑ j ∈ Finset.Ico 1 n, Real.cos ((j : ℝ) * ψ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_Ico_succ_top hn1, hsplit]
      ring

/-- Triangular cosine-sum expansion of the Fejér kernel for $N \ge 1$:
$K_N(\psi) = 1 + \frac{2}{N} \sum_{k = 1}^{N - 1} (N - k) \cos(k\psi)$. -/
theorem trigFejerKernel_eq_sum_cos {N : ℕ} (hN : 1 ≤ N) (ψ : ℝ) :
    trigFejerKernel N ψ =
      1 + 2 * (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) := by
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [trigFejerKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN0,
    double_sum_cos_eq_triangular, mul_add, inv_mul_cancel₀ hN_pos.ne']
  ring

/-- Degree-$p$ triangular Fourier cosine expansion of $K_{p + 1}$:
$K_{p + 1}(\theta) = 1 + 2 \sum_{k = 1}^{p} \bigl(1 - \frac{k}{p + 1}\bigr) \cos(k\theta)$. -/
theorem trigFejerKernel_eq_sum_cos_succ (p : ℕ) (θ : ℝ) :
    trigFejerKernel (p + 1) θ =
      1 + 2 * ∑ k ∈ Finset.Icc 1 p, (1 - (k : ℝ) / ((p : ℝ) + 1)) * Real.cos ((k : ℝ) * θ) := by
  have hIco : Finset.Ico 1 (p + 1) = Finset.Icc 1 p := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [trigFejerKernel_eq_sum_cos (Nat.succ_pos p) θ, hIco, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : (p : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hp]

private lemma card_filter_sub_eq_natCast (N : ℕ) {k : ℤ}
    (hk : k ∈ Finset.Ioo (-(N : ℤ)) N) :
    (((Finset.range N ×ˢ Finset.range N).filter
      (fun x : ℕ × ℕ ↦ (x.1 : ℤ) - (x.2 : ℤ) = k)).card : ℝ) =
      (N : ℝ) - |(k : ℝ)| := by
  rw [Finset.mem_Ioo] at hk
  have hcard : ((Finset.range N ×ˢ Finset.range N).filter
      (fun x : ℕ × ℕ ↦ (x.1 : ℤ) - (x.2 : ℤ) = k)).card =
      (Finset.range (N - k.natAbs)).card := by
    by_cases hk0 : 0 ≤ k
    · refine Finset.card_bij (fun x _ ↦ x.2)
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢; omega)
        (fun x hx y hy hxy ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
          exact Prod.ext (by omega) hxy)
        (fun n hn ↦ ⟨(n + k.natAbs, n), by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hn ⊢; omega, rfl⟩)
    · refine Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢; omega)
        (fun x hx y hy hxy ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
          exact Prod.ext hxy (by omega))
        (fun m hm ↦ ⟨(m, m + k.natAbs), by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm ⊢; omega, rfl⟩)
  rw [hcard, Finset.card_range, Nat.cast_sub (by omega), ← Int.cast_abs, ← Nat.cast_natAbs]

/-- Complex-exponential Fourier expansion of `PaperLib.Quadrature.trigFejerKernel`:
$K_N(\psi) = \sum_{|k| < N} \bigl(1 - \frac{|k|}{N}\bigr) e^{i k \psi}$. -/
theorem trigFejerKernel_eq_sum_fourier_exp (N : ℕ) (ψ : ℝ) :
    ((trigFejerKernel N ψ : ℝ) : ℂ) =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        ((1 - |(k : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (ψ : ℂ)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hN_ne : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    rw [trigFejerKernel_eq_inv_mul_norm_sq_exp hN ψ, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast]
    set z : ℂ := ∑ r ∈ Finset.range N, Complex.exp (Complex.I * (r : ℂ) * (ψ : ℂ))
    have hsq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hprod : z * starRingEnd ℂ z =
        ∑ x ∈ Finset.range N ×ˢ Finset.range N,
          Complex.exp (Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℂ) * (ψ : ℂ)) := by
      dsimp only [z]
      rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun ⟨r, s⟩ _ ↦ ?_
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_natCast,
        Complex.conj_ofReal, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hmaps : ∀ x ∈ Finset.range N ×ˢ Finset.range N,
        (x.1 : ℤ) - (x.2 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) N := fun ⟨r, s⟩ hrs ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrs
      rw [Finset.mem_Ioo]; omega
    have hfib : (∑ x ∈ Finset.range N ×ˢ Finset.range N,
          Complex.exp (Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℂ) * (ψ : ℂ))) =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          (((N : ℝ) - |(k : ℝ)| : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (ψ : ℂ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hcongr : (∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter
            (fun x : ℕ × ℕ ↦ (x.1 : ℤ) - (x.2 : ℤ) = k),
            Complex.exp (Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℂ) * (ψ : ℂ))) =
          ∑ _x ∈ (Finset.range N ×ˢ Finset.range N).filter
            (fun x : ℕ × ℕ ↦ (x.1 : ℤ) - (x.2 : ℤ) = k),
            Complex.exp (Complex.I * (k : ℂ) * (ψ : ℂ)) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast,
        card_filter_sub_eq_natCast N hk]
    rw [hsq, hprod, hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc]; congr 1; push_cast; field_simp [hN_ne]

private lemma dirichlet_telescoping (n : ℕ) (ψ : ℝ) :
    (1 + 2 * ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * ψ)) * Real.sin (ψ / 2) =
      Real.sin (((n : ℝ) + 1 / 2) * ψ) := by
  induction n with
  | zero => simp; ring_nf
  | succ m ih =>
    have hlin : (1 + 2 * (∑ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * ψ) +
        Real.cos (((m + 1 : ℕ) : ℝ) * ψ))) * Real.sin (ψ / 2) =
        (1 + 2 * ∑ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * ψ)) * Real.sin (ψ / 2) +
          2 * Real.cos (((m + 1 : ℕ) : ℝ) * ψ) * Real.sin (ψ / 2) := by ring
    rw [Finset.sum_range_succ, hlin, ih]
    have hprod : 2 * Real.cos (((m + 1 : ℕ) : ℝ) * ψ) * Real.sin (ψ / 2) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * ψ) - Real.sin (((m : ℝ) + 1 / 2) * ψ) := by
      have ha : (((m + 1 : ℕ) : ℝ) + 1 / 2) * ψ = ((m + 1 : ℕ) : ℝ) * ψ + ψ / 2 := by
        push_cast; ring
      have hb : ((m : ℝ) + 1 / 2) * ψ = ((m + 1 : ℕ) : ℝ) * ψ - ψ / 2 := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    push_cast at hprod ⊢
    linarith

/-- Closed-form trigonometric identity $N K_N(\psi) \sin^2(\psi / 2) = \sin^2(N \psi / 2)$ for
all $N \ge 1$ and $\psi \in \mathbb{R}$. -/
theorem trigFejerKernel_mul_sin_sq {N : ℕ} (hN : 1 ≤ N) (ψ : ℝ) :
    (N : ℝ) * trigFejerKernel N ψ * Real.sin (ψ / 2) ^ 2 = Real.sin ((N : ℝ) * ψ / 2) ^ 2 := by
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [trigFejerKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN0,
    mul_inv_cancel_left₀ hN_pos.ne']
  clear hN hN0 hN_pos
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep :
        (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) =
        (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) +
          (1 + 2 * ∑ j ∈ Finset.range n, Real.cos (((j + 1 : ℕ) : ℝ) * ψ)) := by
      rw [Finset.sum_range_succ]
      have h1 : (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (n + 1),
          Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) =
          (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) +
            ∑ k ∈ Finset.range n, Real.cos (((n : ℝ) - (k : ℝ)) * ψ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_range_succ,
          show ((k : ℝ) - (n : ℝ)) * ψ = -(((n : ℝ) - (k : ℝ)) * ψ) by ring, Real.cos_neg]
      rw [h1, Finset.sum_range_succ, sub_self, zero_mul, Real.cos_zero]
      have href : (∑ l ∈ Finset.range n, Real.cos (((n : ℝ) - (l : ℝ)) * ψ)) =
          ∑ j ∈ Finset.range n, Real.cos (((j + 1 : ℕ) : ℝ) * ψ) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        have hsub : (n : ℝ) - ((n - 1 - j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
          have hnat : (n - 1 - j) + (j + 1) = n := by omega
          have hreal : ((n - 1 - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [hsub]
      rw [href]
      ring
    rw [hstep, add_mul, ih, sq (Real.sin (ψ / 2)), ← mul_assoc, dirichlet_telescoping]
    have hdiff : Real.sin (((n + 1 : ℕ) : ℝ) * ψ / 2) ^ 2 - Real.sin ((n : ℝ) * ψ / 2) ^ 2 =
        Real.sin (((n : ℝ) + 1 / 2) * ψ) * Real.sin (ψ / 2) := by
      have h1 : ((n + 1 : ℕ) : ℝ) * ψ / 2 =
          (((n : ℝ) + 1 / 2) * ψ) / 2 + ψ / 4 := by push_cast; ring
      have h2 : (n : ℝ) * ψ / 2 = (((n : ℝ) + 1 / 2) * ψ) / 2 - ψ / 4 := by ring
      have hs1 : Real.sin (((n + 1 : ℕ) : ℝ) * ψ / 2) + Real.sin ((n : ℝ) * ψ / 2) =
          2 * Real.sin ((((n : ℝ) + 1 / 2) * ψ) / 2) * Real.cos (ψ / 4) := by
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      have hs2 : Real.sin (((n + 1 : ℕ) : ℝ) * ψ / 2) - Real.sin ((n : ℝ) * ψ / 2) =
          2 * Real.cos ((((n : ℝ) + 1 / 2) * ψ) / 2) * Real.sin (ψ / 4) := by
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      have hsq_diff :
          Real.sin (((n + 1 : ℕ) : ℝ) * ψ / 2) ^ 2 - Real.sin ((n : ℝ) * ψ / 2) ^ 2 =
          (Real.sin (((n + 1 : ℕ) : ℝ) * ψ / 2) + Real.sin ((n : ℝ) * ψ / 2)) *
            (Real.sin (((n + 1 : ℕ) : ℝ) * ψ / 2) - Real.sin ((n : ℝ) * ψ / 2)) := by ring
      have hdbl1 : Real.sin (((n : ℝ) + 1 / 2) * ψ) =
          2 * Real.sin ((((n : ℝ) + 1 / 2) * ψ) / 2) *
            Real.cos ((((n : ℝ) + 1 / 2) * ψ) / 2) := by
        conv_lhs => rw [show ((n : ℝ) + 1 / 2) * ψ = 2 * ((((n : ℝ) + 1 / 2) * ψ) / 2) by ring]
        exact Real.sin_two_mul _
      have hdbl2 : Real.sin (ψ / 2) = 2 * Real.sin (ψ / 4) * Real.cos (ψ / 4) := by
        conv_lhs => rw [show ψ / 2 = 2 * (ψ / 4) by ring]
        exact Real.sin_two_mul _
      rw [hsq_diff, hs1, hs2, hdbl1, hdbl2]
      ring
    linarith

/-- Closed-form trigonometric quotient for `PaperLib.Quadrature.trigFejerKernel` when
$\sin(\psi / 2) \ne 0$ and $N \ge 1$. -/
theorem trigFejerKernel_eq_sin_div_sin {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ}
    (hψ : Real.sin (ψ / 2) ≠ 0) :
    trigFejerKernel N ψ =
      (N : ℝ)⁻¹ * (Real.sin ((N : ℝ) * ψ / 2) / Real.sin (ψ / 2)) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [div_pow]
  have hmul : (N : ℝ) * trigFejerKernel N ψ =
      Real.sin ((N : ℝ) * ψ / 2) ^ 2 / Real.sin (ψ / 2) ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hψ)).mpr (trigFejerKernel_mul_sin_sq hN ψ)
  rw [← hmul, inv_mul_cancel_left₀ hN_ne]

private lemma integral_cos_nat_mul_two_pi {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * φ + δ) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t + δ) / (k : ℝ))
        (Real.cos ((k : ℝ) * φ + δ)) φ := by
    intro φ _
    have h1 := ((hasDerivAt_id φ).const_mul (k : ℝ)).add_const δ
    have h2 := h1.sin.div_const (k : ℝ)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hk_pos.ne'] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun φ : ℝ ↦ Real.cos ((k : ℝ) * φ + δ)).intervalIntegrable
      (μ := volume) _ _)]
  have hper : Real.sin ((k : ℝ) * (2 * Real.pi) + δ) = Real.sin ((k : ℝ) * 0 + δ) := by
    rw [mul_zero, zero_add, show (k : ℝ) * (2 * Real.pi) + δ =
      δ + ((k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi]
  rw [hper, sub_self]

private lemma integral_sin_nat_mul_two_pi {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * φ + δ) = 0 := by
  have hshift : ∀ φ : ℝ,
      Real.sin ((k : ℝ) * φ + δ) = Real.cos ((k : ℝ) * φ + (δ - Real.pi / 2)) := by
    intro φ
    rw [show (k : ℝ) * φ + (δ - Real.pi / 2) = ((k : ℝ) * φ + δ) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  simp_rw [hshift]
  exact integral_cos_nat_mul_two_pi hk (δ - Real.pi / 2)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i, Continuous (f i)) :
    (∫ φ in a..b, ∑ i ∈ s, f i φ) = ∑ i ∈ s, ∫ φ in a..b, f i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hcs : Continuous (fun φ ↦ ∑ j ∈ s, f j φ) := by fun_prop
    have heq : (fun φ ↦ ∑ j ∈ insert i s, f j φ) = fun φ ↦ f i φ + ∑ j ∈ s, f j φ := by
      ext φ; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add ((hf i).intervalIntegrable (μ := volume) _ _)
      (hcs.intervalIntegrable (μ := volume) _ _), ih, Finset.sum_insert hi]

/-- Normalized integral $\frac{1}{2\pi} \int_0^{2\pi} K_N(\psi)\,d\psi = 1$ for every
$N \ge 1$. -/
theorem integral_trigFejerKernel {N : ℕ} (hN : 1 ≤ N) :
    (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), trigFejerKernel N ψ = 1 := by
  have hfun : trigFejerKernel N = fun ψ ↦ 1 + 2 * (N : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) :=
    funext (trigFejerKernel_eq_sum_cos hN)
  rw [hfun, intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
    ((by fun_prop : Continuous fun ψ : ℝ ↦ 2 * (N : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)).intervalIntegrable
      (μ := volume) _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum _ (fun _ ↦ by fun_prop)]
  have hsum0 : (∑ k ∈ Finset.Ico 1 N,
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ((N : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [intervalIntegral.integral_const_mul]
    have hcos0 := integral_cos_nat_mul_two_pi hk1 0
    simp only [add_zero] at hcos0
    rw [hcos0, mul_zero]
  rw [hsum0, mul_zero, add_zero, inv_mul_cancel₀ (by positivity)]

/-- Normalized integral $\frac{1}{2\pi} \int_{-\pi}^{\pi} K_N(\psi)\,d\psi = 1$ for every
$N \ge 1$. -/
theorem intervalIntegral_trigFejerKernel {N : ℕ} (hN : 1 ≤ N) :
    (2 * Real.pi)⁻¹ * ∫ ψ in (-Real.pi)..Real.pi, trigFejerKernel N ψ = 1 := by
  have hfun : trigFejerKernel N = fun ψ ↦ 1 + 2 * (N : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) :=
    funext (trigFejerKernel_eq_sum_cos hN)
  rw [hfun, intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
    ((by fun_prop : Continuous fun ψ : ℝ ↦ 2 * (N : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)).intervalIntegrable
      (μ := volume) _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_one,
    show Real.pi - -Real.pi = 2 * Real.pi by ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum _ (fun _ ↦ by fun_prop)]
  have hsum0 : (∑ k ∈ Finset.Ico 1 N,
      ∫ ψ in (-Real.pi)..Real.pi, ((N : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.cos t) hk_ne,
      integral_cos, smul_eq_mul, Real.sin_nat_mul_pi, mul_neg, Real.sin_neg,
      Real.sin_nat_mul_pi, neg_zero, sub_zero, mul_zero, mul_zero]
  rw [hsum0, mul_zero, add_zero, inv_mul_cancel₀ (by positivity)]

/-! ### 2. Delayed de la Vallée Poussin Kernel and Trigonometric Reproduction -/

/-- Delayed de la Vallée Poussin kernel $V_m(\psi) = 2 K_{2m}(\psi) - K_m(\psi)$. -/
def deLaValleePoussinKernel (m : ℕ) (ψ : ℝ) : ℝ :=
  2 * trigFejerKernel (2 * m) ψ - trigFejerKernel m ψ

/-- Defining equation for `PaperLib.Quadrature.deLaValleePoussinKernel`. -/
theorem deLaValleePoussinKernel_def (m : ℕ) (ψ : ℝ) :
    deLaValleePoussinKernel m ψ = 2 * trigFejerKernel (2 * m) ψ - trigFejerKernel m ψ := by
  rfl

/-- At `m = 0`, `deLaValleePoussinKernel 0` vanishes identically. -/
@[simp]
theorem deLaValleePoussinKernel_zero_left (ψ : ℝ) :
    deLaValleePoussinKernel 0 ψ = 0 := by
  simp [deLaValleePoussinKernel_def]

/-- Evenness $V_m(-\psi) = V_m(\psi)$. -/
@[simp]
theorem deLaValleePoussinKernel_neg (m : ℕ) (ψ : ℝ) :
    deLaValleePoussinKernel m (-ψ) = deLaValleePoussinKernel m ψ := by
  simp [deLaValleePoussinKernel_def]

/-- $2\pi$-periodicity $V_m(\psi + 2\pi) = V_m(\psi)$. -/
theorem deLaValleePoussinKernel_add_two_pi (m : ℕ) (ψ : ℝ) :
    deLaValleePoussinKernel m (ψ + 2 * Real.pi) = deLaValleePoussinKernel m ψ := by
  rw [deLaValleePoussinKernel_def, deLaValleePoussinKernel_def,
    trigFejerKernel_add_two_pi, trigFejerKernel_add_two_pi]

/-- Continuity of the delayed de la Vallée Poussin kernel $\psi \mapsto V_m(\psi)$. -/
@[fun_prop]
theorem continuous_deLaValleePoussinKernel (m : ℕ) :
    Continuous (deLaValleePoussinKernel m) := by
  rw [funext (deLaValleePoussinKernel_def m)]
  exact (continuous_const.mul (continuous_trigFejerKernel (2 * m))).sub
    (continuous_trigFejerKernel m)

/-- Normalized $L^1$ bound $\frac{1}{2\pi} \int_0^{2\pi} |V_m(\psi)|\,d\psi \le 3$ for every
$m \ge 1$. -/
theorem integral_abs_deLaValleePoussinKernel_le {m : ℕ} (hm : 1 ≤ m) :
    (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel m ψ| ≤ 3 := by
  have hcont_K2 : Continuous (trigFejerKernel (2 * m)) := continuous_trigFejerKernel (2 * m)
  have hcont_K1 : Continuous (trigFejerKernel m) := continuous_trigFejerKernel m
  have hcont_V : Continuous (fun ψ ↦ |deLaValleePoussinKernel m ψ|) :=
    (continuous_deLaValleePoussinKernel m).abs
  have hle_int : (∫ ψ in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel m ψ|) ≤
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), (2 * trigFejerKernel (2 * m) ψ + trigFejerKernel m ψ) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont_V.intervalIntegrable (μ := volume) _ _)
      (((continuous_const.mul hcont_K2).add hcont_K1).intervalIntegrable (μ := volume) _ _)
      fun ψ _ ↦ ?_
    rw [deLaValleePoussinKernel_def]
    have h1 := trigFejerKernel_nonneg (2 * m) ψ
    have h2 := trigFejerKernel_nonneg m ψ
    calc |2 * trigFejerKernel (2 * m) ψ - trigFejerKernel m ψ|
        ≤ |2 * trigFejerKernel (2 * m) ψ| + |trigFejerKernel m ψ| := abs_sub _ _
      _ = 2 * trigFejerKernel (2 * m) ψ + trigFejerKernel m ψ := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg h2]
  have hcont_2K2 : Continuous (fun ψ ↦ 2 * trigFejerKernel (2 * m) ψ) :=
    continuous_const.mul hcont_K2
  rw [intervalIntegral.integral_add (hcont_2K2.intervalIntegrable (μ := volume) _ _)
      (hcont_K1.intervalIntegrable (μ := volume) _ _),
    intervalIntegral.integral_const_mul] at hle_int
  have hmul := mul_le_mul_of_nonneg_left hle_int (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  have h2m := integral_trigFejerKernel (N := 2 * m) (by omega)
  have h1m := integral_trigFejerKernel (N := m) hm
  linarith

private lemma dvp_cos_expansion {m : ℕ} (hm : 1 ≤ m) (ψ : ℝ) :
    deLaValleePoussinKernel m ψ =
      1 + (∑ k ∈ Finset.Ico 1 (m + 1), 2 * Real.cos ((k : ℝ) * ψ)) +
        ∑ k ∈ Finset.Ico (m + 1) (2 * m),
          2 * (((2 * m : ℕ) : ℝ) - (k : ℝ)) / (m : ℝ) * Real.cos ((k : ℝ) * ψ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [deLaValleePoussinKernel_def, trigFejerKernel_eq_sum_cos (by omega),
    trigFejerKernel_eq_sum_cos hm]
  have hsplit2m : Finset.Ico 1 (2 * m) =
      Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) (2 * m) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (m + 1) (2 * m)) :=
    Finset.Ico_disjoint_Ico_consecutive 1 (m + 1) (2 * m)
  rw [hsplit2m, Finset.sum_union hdisj]
  have hsplitm : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hlow2m : (∑ k ∈ Finset.Ico 1 (m + 1),
      (((2 * m : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)) =
      (m : ℝ) * Real.cos ((m : ℝ) * ψ) +
        ∑ k ∈ Finset.Ico 1 m, (2 * (m : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) := by
    rw [hsplitm, Finset.sum_insert (by simp)]
    congr 1
    · push_cast; ring
    · exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hlow_target : (∑ k ∈ Finset.Ico 1 (m + 1), 2 * Real.cos ((k : ℝ) * ψ)) =
      2 * Real.cos ((m : ℝ) * ψ) + ∑ k ∈ Finset.Ico 1 m, 2 * Real.cos ((k : ℝ) * ψ) := by
    rw [hsplitm, Finset.sum_insert (by simp)]
  rw [hlow2m, hlow_target]
  have h2m_cast : (((2 * m : ℕ) : ℝ))⁻¹ = (2 * (m : ℝ))⁻¹ := by push_cast; rfl
  rw [h2m_cast]
  have hcomb : 2 * (2 * (2 * (m : ℝ))⁻¹ * ((m : ℝ) * Real.cos ((m : ℝ) * ψ) +
        ∑ k ∈ Finset.Ico 1 m, (2 * (m : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ))) -
      2 * (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) =
      2 * Real.cos ((m : ℝ) * ψ) + ∑ k ∈ Finset.Ico 1 m, 2 * Real.cos ((k : ℝ) * ψ) := by
    have hsum_diff :
        2 * (m : ℝ)⁻¹ *
            (∑ k ∈ Finset.Ico 1 m, (2 * (m : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)) -
          2 * (m : ℝ)⁻¹ *
            (∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)) =
        ∑ k ∈ Finset.Ico 1 m, 2 * Real.cos ((k : ℝ) * ψ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hm_pos.ne']; ring
    have halg : 2 * (2 * (2 * (m : ℝ))⁻¹ * ((m : ℝ) * Real.cos ((m : ℝ) * ψ) +
          ∑ k ∈ Finset.Ico 1 m, (2 * (m : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ))) =
        2 * Real.cos ((m : ℝ) * ψ) +
          2 * (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 m,
            (2 * (m : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) := by
      field_simp [hm_pos.ne']
    rw [halg]
    linarith
  have htail : 2 * (2 * (2 * (m : ℝ))⁻¹ *
      ∑ k ∈ Finset.Ico (m + 1) (2 * m),
        (((2 * m : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)) =
      ∑ k ∈ Finset.Ico (m + 1) (2 * m),
        2 * (((2 * m : ℕ) : ℝ) - (k : ℝ)) / (m : ℝ) * Real.cos ((k : ℝ) * ψ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hm_pos.ne']
  linarith

private lemma integral_harmonic_mul_cos_shift {j k : ℕ} (hk : 1 ≤ k) (a b θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) *
        (2 * Real.cos ((k : ℝ) * (θ - φ))) =
    if j = k then (2 * Real.pi) * (a * Real.cos ((k : ℝ) * θ) + b * Real.sin ((k : ℝ) * θ))
    else 0 := by
  have hprod_id : ∀ φ : ℝ,
      (a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) *
        (2 * Real.cos ((k : ℝ) * (θ - φ))) =
      a * Real.cos (((j + k : ℕ) : ℝ) * φ - (k : ℝ) * θ) +
        b * Real.sin (((j + k : ℕ) : ℝ) * φ - (k : ℝ) * θ) +
        (a * Real.cos (((j : ℝ) - (k : ℝ)) * φ + (k : ℝ) * θ) +
          b * Real.sin (((j : ℝ) - (k : ℝ)) * φ + (k : ℝ) * θ)) := by
    intro φ
    have hc1 : Real.cos (((j + k : ℕ) : ℝ) * φ - (k : ℝ) * θ) =
        Real.cos ((j : ℝ) * φ - (k : ℝ) * (θ - φ)) := by congr 1; push_cast; ring
    have hs1 : Real.sin (((j + k : ℕ) : ℝ) * φ - (k : ℝ) * θ) =
        Real.sin ((j : ℝ) * φ - (k : ℝ) * (θ - φ)) := by congr 1; push_cast; ring
    have hc2 : Real.cos (((j : ℝ) - (k : ℝ)) * φ + (k : ℝ) * θ) =
        Real.cos ((j : ℝ) * φ + (k : ℝ) * (θ - φ)) := by congr 1; ring
    have hs2 : Real.sin (((j : ℝ) - (k : ℝ)) * φ + (k : ℝ) * θ) =
        Real.sin ((j : ℝ) * φ + (k : ℝ) * (θ - φ)) := by congr 1; ring
    rw [hc1, hs1, hc2, hs2, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
    ring
  simp_rw [hprod_id]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable
        (μ := volume) _ _) ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable
        (μ := volume) _ _) ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hjk_pos : 1 ≤ j + k := by omega
  have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (((j + k : ℕ) : ℝ) * φ - (k : ℝ) * θ) = 0 := by
    simpa [sub_eq_add_neg] using integral_cos_nat_mul_two_pi hjk_pos (-(k : ℝ) * θ)
  have h2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (((j + k : ℕ) : ℝ) * φ - (k : ℝ) * θ) = 0 := by
    simpa [sub_eq_add_neg] using integral_sin_nat_mul_two_pi hjk_pos (-(k : ℝ) * θ)
  rw [h1, h2, mul_zero, mul_zero, add_zero, zero_add]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, sub_self, zero_mul, zero_add, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  · simp only [hjk, ↓reduceIte]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable
          (μ := volume) _ _) ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rcases lt_trichotomy j k with hlt | heq | hgt
    · have hkj1 : 1 ≤ k - j := by omega
      have hcast : ∀ φ : ℝ, ((j : ℝ) - (k : ℝ)) * φ + (k : ℝ) * θ =
          -(((k - j : ℕ) : ℝ) * φ + (-(k : ℝ) * θ)) := by
        intro φ; rw [Nat.cast_sub hlt.le]; ring
      simp_rw [hcast, Real.cos_neg, Real.sin_neg]
      rw [integral_cos_nat_mul_two_pi hkj1 _, intervalIntegral.integral_neg,
        integral_sin_nat_mul_two_pi hkj1 _, neg_zero, mul_zero, mul_zero, add_zero]
    · exact absurd heq hjk
    · have hjk1 : 1 ≤ j - k := by omega
      have hcast : ∀ φ : ℝ, ((j : ℝ) - (k : ℝ)) * φ + (k : ℝ) * θ =
          ((j - k : ℕ) : ℝ) * φ + (k : ℝ) * θ := by
        intro φ; rw [Nat.cast_sub hgt.le]
      simp_rw [hcast]
      rw [integral_cos_nat_mul_two_pi hjk1 _, integral_sin_nat_mul_two_pi hjk1 _,
        mul_zero, mul_zero, add_zero]

private lemma reproducing_single_harmonic {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m)
    (a b θ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) *
        deLaValleePoussinKernel m (θ - φ) =
      a * Real.cos ((j : ℝ) * θ) + b * Real.sin ((j : ℝ) * θ) := by
  have hfun : (fun φ ↦ (a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) *
      deLaValleePoussinKernel m (θ - φ)) =
      fun φ ↦ (a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) * 1 +
        (∑ k ∈ Finset.Ico 1 (m + 1),
          (a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) *
            (2 * Real.cos ((k : ℝ) * (θ - φ)))) +
        (∑ k ∈ Finset.Ico (m + 1) (2 * m),
          ((((2 * m : ℕ) : ℝ) - (k : ℝ)) / (m : ℝ)) *
            ((a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) *
              (2 * Real.cos ((k : ℝ) * (θ - φ))))) := by
    ext φ
    rw [dvp_cos_expansion hm (θ - φ), mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable
      (μ := volume) _ _) ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable
      (μ := volume) _ _) ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
    intervalIntegral_finset_sum _ (fun _ ↦ by fun_prop),
    intervalIntegral_finset_sum _ (fun _ ↦ by fun_prop)]
  have htail0 : (∑ k ∈ Finset.Ico (m + 1) (2 * m), ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((((2 * m : ℕ) : ℝ) - (k : ℝ)) / (m : ℝ)) *
        ((a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) *
          (2 * Real.cos ((k : ℝ) * (θ - φ))))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [intervalIntegral.integral_const_mul,
      integral_harmonic_mul_cos_shift (by omega) a b θ,
      ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  rw [htail0, add_zero]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      add_zero]
    have hmid0 : (∑ k ∈ Finset.Ico 1 (m + 1), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        a * (2 * Real.cos ((k : ℝ) * (θ - φ)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have h0 := integral_harmonic_mul_cos_shift (j := 0) hk1 a b θ
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
        add_zero, show (0 = k) ↔ False from iff_of_false (by omega) id, ↓reduceIte] at h0
      exact h0
    rw [hmid0, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hconst0 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) * 1) = 0 := by
      simp only [mul_one]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable
            (μ := volume) _ _) ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hc := integral_cos_nat_mul_two_pi hj1 0
      have hs := integral_sin_nat_mul_two_pi hj1 0
      simp only [add_zero] at hc hs
      rw [hc, hs, mul_zero, mul_zero, add_zero]
    have hmid_val : (∑ k ∈ Finset.Ico 1 (m + 1), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (a * Real.cos ((j : ℝ) * φ) + b * Real.sin ((j : ℝ) * φ)) *
          (2 * Real.cos ((k : ℝ) * (θ - φ)))) =
        (2 * Real.pi) * (a * Real.cos ((j : ℝ) * θ) + b * Real.sin ((j : ℝ) * θ)) := by
      rw [Finset.sum_eq_single j]
      · rw [integral_harmonic_mul_cos_shift hj1 a b θ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro k hk hkj
        rw [integral_harmonic_mul_cos_shift (Finset.mem_Ico.mp hk).1 a b θ,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj]
      · intro hj_not
        exact absurd (Finset.mem_Ico.mpr ⟨hj1, by omega⟩) hj_not
    rw [hconst0, zero_add, hmid_val, inv_mul_cancel_left₀ (by positivity)]

/-- Reproducing property of the delayed de la Vallée Poussin kernel: for every $m \ge 1$ and
every real trigonometric polynomial $T \colon \mathbb{R} \to \mathbb{R}$ of degree at most $m$,
$\frac{1}{2\pi} \int_0^{2\pi} T(\varphi) V_m(\theta - \varphi)\,d\varphi = T(\theta)$ for all
$\theta \in \mathbb{R}$. -/
theorem reproducing_deLaValleePoussinKernel {m : ℕ} (hm : 1 ≤ m) {T : ℝ → ℝ}
    (hT : Complex.IsTrigPolyDegLE m (fun θ ↦ (T θ : ℂ))) (θ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      T φ * deLaValleePoussinKernel m (θ - φ) = T θ := by
  obtain ⟨a, b, hTab⟩ := hT
  have hT_real : ∀ t : ℝ, T t = ∑ j ∈ Finset.range (m + 1),
      ((a j).re * Real.cos ((j : ℝ) * t) + (b j).re * Real.sin ((j : ℝ) * t)) := by
    intro t
    have hre := congrArg Complex.re (hTab t)
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : Complex.cos ((j : ℂ) * (t : ℂ)) = ((Real.cos ((j : ℝ) * t) : ℝ) : ℂ) := by
      rw [show (j : ℂ) * (t : ℂ) = (((j : ℝ) * t : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cos]
    have hs : Complex.sin ((j : ℂ) * (t : ℂ)) = ((Real.sin ((j : ℝ) * t) : ℝ) : ℂ) := by
      rw [show (j : ℂ) * (t : ℂ) = (((j : ℝ) * t : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_sin]
    rw [hc, hs]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hcont_V : Continuous (fun φ ↦ deLaValleePoussinKernel m (θ - φ)) :=
    (continuous_deLaValleePoussinKernel m).comp (by fun_prop)
  have hint_eq : (fun φ ↦ T φ * deLaValleePoussinKernel m (θ - φ)) =
      fun φ ↦ ∑ j ∈ Finset.range (m + 1),
        (((a j).re * Real.cos ((j : ℝ) * φ) + (b j).re * Real.sin ((j : ℝ) * φ)) *
          deLaValleePoussinKernel m (θ - φ)) := by
    ext φ; rw [hT_real φ, Finset.sum_mul]
  rw [hint_eq, intervalIntegral_finset_sum (Finset.range (m + 1))
    (f := fun j φ ↦ ((a j).re * Real.cos ((j : ℝ) * φ) + (b j).re * Real.sin ((j : ℝ) * φ)) *
      deLaValleePoussinKernel m (θ - φ))
    (fun _ ↦ (by fun_prop : Continuous _).mul hcont_V),
    Finset.mul_sum, hT_real θ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact reproducing_single_harmonic hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _ _ θ

/-- Evaluating any multivariate polynomial $P \in \mathbb{R}[X_\sigma]$ of total degree at most
$m$ along an affine trigonometric curve $i \mapsto a_i + b_i \cos\theta + c_i \sin\theta$ yields
a trigonometric polynomial of degree at most $m$. -/
theorem isTrigPolyDegLE_eval_affine_cos_sin {σ : Type*} {m : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ m) (a b c : σ → ℝ) :
    Complex.IsTrigPolyDegLE m
      (fun θ ↦ (MvPolynomial.eval (fun i ↦ a i + b i * Real.cos θ + c i * Real.sin θ) P : ℂ)) := by
  classical
  have hcoord (i : σ) :
      Complex.IsTrigPolyDegLE 1
        (fun θ ↦ ((a i + b i * Real.cos θ + c i * Real.sin θ : ℝ) : ℂ)) := by
    refine ((Complex.isTrigPolyDegLE_const (a i : ℂ) 1).add
      (Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl (b i) (c i))).congr fun θ ↦ ?_
    simp [Complex.ofReal_cos, Complex.ofReal_sin, add_assoc]
  refine (Complex.isTrigPolyDegLE_finsetSum P.support
    (F := fun μ θ ↦ (P.coeff μ : ℂ) *
      ∏ i ∈ μ.support, ((a i + b i * Real.cos θ + c i * Real.sin θ : ℝ) : ℂ) ^ μ i) fun μ hμ ↦
      ?_).congr fun θ ↦ by
        rw [MvPolynomial.eval_eq]
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
  have hprod : ∀ s : Finset σ, Complex.IsTrigPolyDegLE (∑ i ∈ s, μ i)
      (fun θ ↦ ∏ i ∈ s, ((a i + b i * Real.cos θ + c i * Real.sin θ : ℝ) : ℂ) ^ μ i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using Complex.isTrigPolyDegLE_const 1 0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((by simpa using (hcoord i).pow (μ i) :
        Complex.IsTrigPolyDegLE (μ i) _).mul ih).congr fun _ ↦ by simp [Finset.prod_insert hi]
  exact (((hprod μ.support).mono
    ((MvPolynomial.le_totalDegree hμ).trans hP)).smul (P.coeff μ : ℂ)).congr fun _ ↦ rfl

/-- Sharpness witness for `PaperLib.Quadrature.reproducing_deLaValleePoussinKernel`: at
$m = 1$, the degree-$2$ trigonometric polynomial $T(\theta) = \cos(2\theta)$ satisfies
$\frac{1}{2\pi} \int_0^{2\pi} T(\varphi) V_1(0 - \varphi)\,d\varphi = 0 \ne 1 = T(0)$. -/
theorem exists_not_reproduced_by_deLaValleePoussinKernel :
    ∃ T : ℝ → ℝ, Complex.IsTrigPolyDegLE 2 (fun θ ↦ (T θ : ℂ)) ∧
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        T φ * deLaValleePoussinKernel 1 (0 - φ) ≠ T 0 := by
  refine ⟨fun θ ↦ Real.cos (2 * θ), ?_, ?_⟩
  · exact Complex.isTrigPolyDegLE_two_cos_two_mul.congr fun θ ↦ by simp [Complex.ofReal_cos]
  · have hv1 : ∀ ψ : ℝ, deLaValleePoussinKernel 1 ψ = 1 + 2 * Real.cos ψ := fun ψ ↦ by
      have hexp := dvp_cos_expansion (m := 1) le_rfl ψ
      have hico1 : Finset.Ico 1 2 = {1} := rfl
      have hico2 : Finset.Ico 2 2 = ∅ := rfl
      rw [show 1 + 1 = 2 from rfl, show 2 * 1 = 2 from rfl, hico1, hico2] at hexp
      simpa using hexp
    have hfun : (fun φ : ℝ ↦ Real.cos (2 * φ) * deLaValleePoussinKernel 1 (0 - φ)) =
        fun φ ↦ Real.cos (((2 : ℕ) : ℝ) * φ + 0) +
          (1 * Real.cos (((2 : ℕ) : ℝ) * φ) + 0 * Real.sin (((2 : ℕ) : ℝ) * φ)) *
            (2 * Real.cos (((1 : ℕ) : ℝ) * (0 - φ))) := by
      ext φ
      rw [hv1]
      simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, add_zero, zero_mul]
      ring
    have hint0 :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.cos (2 * φ) * deLaValleePoussinKernel 1 (0 - φ)) = 0 := by
      rw [hfun, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
        integral_cos_nat_mul_two_pi (by omega) 0,
        integral_harmonic_mul_cos_shift (j := 2) (k := 1) le_rfl 1 0 0]
      simp
    rw [hint0, mul_zero]
    simp

/-! ### 3. Circular Torus Distance -/

/-- Circular distance on `ℝ / 2πℤ`: `torusDist φ ψ = inf_{k ∈ ℤ} |φ - ψ + 2π k|`. -/
def torusDist (φ ψ : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ k : ℤ, d = |φ - ψ + 2 * Real.pi * k|}

/-- Defining equation for `PaperLib.Quadrature.torusDist`. -/
theorem torusDist_def (φ ψ : ℝ) :
    torusDist φ ψ = sInf {d : ℝ | ∃ k : ℤ, d = |φ - ψ + 2 * Real.pi * k|} := by
  rfl

/-- Nonnegativity of `PaperLib.Quadrature.torusDist`. -/
theorem torusDist_nonneg (φ ψ : ℝ) : 0 ≤ torusDist φ ψ :=
  Real.sInf_nonneg fun _ ⟨_, hk⟩ ↦ hk ▸ abs_nonneg _

private lemma exists_int_abs_add_le_pi (φ ψ : ℝ) :
    ∃ k : ℤ, |φ - ψ + 2 * Real.pi * k| ≤ Real.pi := by
  let x : ℝ := (φ - ψ) / (2 * Real.pi)
  refine ⟨-⌊x + 1 / 2⌋, ?_⟩
  have hle : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hlt : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have habs : |x + ((-⌊x + 1 / 2⌋ : ℤ) : ℝ)| ≤ 1 / 2 := by
    rw [Int.cast_neg, abs_le]; constructor <;> linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  calc |φ - ψ + 2 * Real.pi * ((-⌊x + 1 / 2⌋ : ℤ) : ℝ)|
      = |(2 * Real.pi) * (x + ((-⌊x + 1 / 2⌋ : ℤ) : ℝ))| := by
        congr 1; dsimp only [x]; field_simp [Real.pi_ne_zero]
    _ = (2 * Real.pi) * |x + ((-⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos h2pi]
    _ ≤ (2 * Real.pi) * (1 / 2) := by gcongr
    _ = Real.pi := by ring

/-- Upper bound `torusDist φ ψ ≤ π`. -/
theorem torusDist_le_pi (φ ψ : ℝ) : torusDist φ ψ ≤ Real.pi := by
  rw [torusDist_def]
  obtain ⟨k, hk⟩ := exists_int_abs_add_le_pi φ ψ
  have hbdd : BddBelow {d : ℝ | ∃ m : ℤ, d = |φ - ψ + 2 * Real.pi * m|} :=
    ⟨0, fun d ⟨m, hm⟩ ↦ hm ▸ abs_nonneg _⟩
  exact (csInf_le hbdd ⟨k, rfl⟩).trans hk

/-- Symmetry `torusDist φ ψ = torusDist ψ φ`. -/
theorem torusDist_comm (φ ψ : ℝ) : torusDist φ ψ = torusDist ψ φ := by
  rw [torusDist_def, torusDist_def]
  congr 1; ext d
  constructor <;>
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    rw [← abs_neg]
    congr 1; push_cast; ring

/-- Reflexivity `torusDist φ φ = 0`. -/
@[simp]
theorem torusDist_self (φ : ℝ) : torusDist φ φ = 0 := by
  refine le_antisymm ?_ (torusDist_nonneg φ φ)
  rw [torusDist_def]
  have hbdd : BddBelow {d : ℝ | ∃ m : ℤ, d = |φ - φ + 2 * Real.pi * m|} :=
    ⟨0, fun d ⟨m, hm⟩ ↦ hm ▸ abs_nonneg _⟩
  exact csInf_le hbdd ⟨0, by simp⟩

/-- Attainment of the circular infimum `torusDist φ ψ` at an integer shift. -/
theorem exists_int_abs_add_eq_torusDist (φ ψ : ℝ) :
    ∃ k : ℤ, |φ - ψ + 2 * Real.pi * k| = torusDist φ ψ := by
  obtain ⟨k₀, hk₀⟩ := exists_int_abs_add_le_pi φ ψ
  have h2pi : 0 < 2 * Real.pi := by positivity
  let M : ℤ := ⌈|φ - ψ| / (2 * Real.pi)⌉ + 1
  have hM_ge : |φ - ψ| / (2 * Real.pi) + 1 ≤ M := by
    have h1 : |φ - ψ| / (2 * Real.pi) ≤ (⌈|φ - ψ| / (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
    dsimp only [M]; push_cast; linarith
  have hk₀_mem : k₀ ∈ Finset.Icc (-M) M := by
    rw [Finset.mem_Icc]
    have habs_k₀ : |(k₀ : ℝ)| < M := by
      have h1 : 2 * Real.pi * |(k₀ : ℝ)| ≤ Real.pi + |φ - ψ| := by
        calc 2 * Real.pi * |(k₀ : ℝ)|
            = |2 * Real.pi * k₀| := by rw [abs_mul, abs_of_pos h2pi]
          _ = |(φ - ψ + 2 * Real.pi * k₀) - (φ - ψ)| := by ring_nf
          _ ≤ |φ - ψ + 2 * Real.pi * k₀| + |φ - ψ| := abs_sub _ _
          _ ≤ Real.pi + |φ - ψ| := by gcongr
      have h2 : |(k₀ : ℝ)| ≤ (Real.pi + |φ - ψ|) / (2 * Real.pi) := (le_div_iff₀' h2pi).mpr h1
      have hpi_half : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
      have h3 : (Real.pi + |φ - ψ|) / (2 * Real.pi) < |φ - ψ| / (2 * Real.pi) + 1 := by
        rw [add_div, hpi_half]; linarith
      exact h2.trans_lt (h3.trans_le hM_ge)
    have hlt := abs_lt.mp habs_k₀
    exact ⟨by exact_mod_cast hlt.1.le, by exact_mod_cast hlt.2.le⟩
  let F : Finset ℝ := (Finset.Icc (-M) M).image (fun k : ℤ ↦ |φ - ψ + 2 * Real.pi * k|)
  have hF_ne : F.Nonempty := ⟨|φ - ψ + 2 * Real.pi * k₀|, Finset.mem_image_of_mem _ hk₀_mem⟩
  let m : ℝ := F.min' hF_ne
  obtain ⟨k_star, _, hk_star⟩ := Finset.mem_image.mp (Finset.min'_mem F hF_ne)
  have hm_le_pi : m ≤ Real.pi :=
    (Finset.min'_le F _ (Finset.mem_image_of_mem _ hk₀_mem)).trans hk₀
  have hm_lb : ∀ d ∈ {d : ℝ | ∃ k : ℤ, d = |φ - ψ + 2 * Real.pi * k|}, m ≤ d := by
    rintro d ⟨k, rfl⟩
    by_cases hk_mem : k ∈ Finset.Icc (-M) M
    · exact Finset.min'_le F _ (Finset.mem_image_of_mem _ hk_mem)
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_mem
      have hk_gt : (M : ℝ) < |(k : ℝ)| := by
        rcases hk_mem with hlt | hgt
        · exact (by exact_mod_cast (by omega : M < -k) : (M : ℝ) < -(k : ℝ)).trans_le
            (neg_le_abs _)
        · exact (by exact_mod_cast hgt : (M : ℝ) < (k : ℝ)).trans_le (le_abs_self _)
      have h2piM : |φ - ψ| + 2 * Real.pi ≤ 2 * Real.pi * M := by
        calc |φ - ψ| + 2 * Real.pi
            = 2 * Real.pi * (|φ - ψ| / (2 * Real.pi) + 1) := by field_simp [Real.pi_ne_zero]
          _ ≤ 2 * Real.pi * M := by gcongr
      have hfar : Real.pi < |φ - ψ + 2 * Real.pi * k| := by
        have hadd := abs_add_le (φ - ψ + 2 * Real.pi * k) (-(φ - ψ))
        have hsum_eq : (φ - ψ + 2 * Real.pi * k) + -(φ - ψ) = 2 * Real.pi * k := by ring
        rw [hsum_eq, abs_neg, abs_mul, abs_of_pos h2pi] at hadd
        nlinarith [Real.pi_pos]
      exact hm_le_pi.trans hfar.le
  have hdist_eq : torusDist φ ψ = m := by
    rw [torusDist_def]
    exact le_antisymm (csInf_le ⟨m, hm_lb⟩ ⟨k_star, hk_star.symm⟩)
      (le_csInf ⟨m, ⟨k_star, hk_star.symm⟩⟩ hm_lb)
  exact ⟨k_star, hk_star.trans hdist_eq.symm⟩

/-- Vanishing of `torusDist φ ψ` characterizes `φ - ψ ∈ 2πℤ`. -/
theorem torusDist_eq_zero_iff (φ ψ : ℝ) :
    torusDist φ ψ = 0 ↔ ∃ k : ℤ, φ - ψ = 2 * Real.pi * k := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_int_abs_add_eq_torusDist φ ψ
    rw [h, abs_eq_zero] at hm
    exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    refine le_antisymm ?_ (torusDist_nonneg φ ψ)
    rw [torusDist_def]
    have hbdd : BddBelow {d : ℝ | ∃ m : ℤ, d = |φ - ψ + 2 * Real.pi * m|} :=
      ⟨0, fun d ⟨m, hm⟩ ↦ hm ▸ abs_nonneg _⟩
    refine csInf_le hbdd ⟨-k, ?_⟩
    rw [hk]; push_cast; ring_nf; simp

/-- When `|φ - ψ| ≤ π`, `torusDist φ ψ` agrees with `|φ - ψ|`. -/
theorem torusDist_eq_abs_of_abs_le_pi {φ ψ : ℝ} (h : |φ - ψ| ≤ Real.pi) :
    torusDist φ ψ = |φ - ψ| := by
  refine le_antisymm ?_ ?_
  · rw [torusDist_def]
    have hbdd : BddBelow {d : ℝ | ∃ m : ℤ, d = |φ - ψ + 2 * Real.pi * m|} :=
      ⟨0, fun d ⟨m, hm⟩ ↦ hm ▸ abs_nonneg _⟩
    exact csInf_le hbdd ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ := exists_int_abs_add_eq_torusDist φ ψ
    rw [← hk]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hadd := abs_add_le (φ - ψ + 2 * Real.pi * k) (-(φ - ψ))
      have hsum_eq : (φ - ψ + 2 * Real.pi * k) + -(φ - ψ) = 2 * Real.pi * k := by ring
      rw [hsum_eq, abs_neg, abs_mul, abs_of_pos h2pi] at hadd
      nlinarith

/-- Invariance of `torusDist` under integer multiples of `2π`. -/
theorem torusDist_add_two_pi_mul_int (φ ψ : ℝ) (m : ℤ) :
    torusDist (φ + 2 * Real.pi * m) ψ = torusDist φ ψ := by
  rw [torusDist_def, torusDist_def]
  congr 1; ext d
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨m + k, by push_cast; ring_nf⟩
  · rintro ⟨k, rfl⟩; exact ⟨k - m, by push_cast; ring_nf⟩

/-- When `torusDist φ ψ = 0`, `trigFejerKernel N (φ - ψ)` attains its peak `N`. -/
theorem trigFejerKernel_sub_eq_of_torusDist_eq_zero (N : ℕ) {φ ψ : ℝ}
    (h : torusDist φ ψ = 0) :
    trigFejerKernel N (φ - ψ) = (N : ℝ) := by
  obtain ⟨k, hk⟩ := (torusDist_eq_zero_iff φ ψ).mp h
  have hper : trigFejerKernel N (0 + k • (2 * Real.pi)) = trigFejerKernel N 0 :=
    (trigFejerKernel_periodic N).zsmul k 0
  have hsub : φ - ψ = 0 + k • (2 * Real.pi) := by rw [zsmul_eq_mul, hk]; ring
  rw [hsub, hper, trigFejerKernel_zero_right]

/-! ### 4. Off-Peak Tail Bounds and Main-Lobe Lower Bound -/

/-- Jordan-type comparison `1 / (N * sin(δ / 2)^2) ≤ π^2 / (N * δ^2)` for `1 ≤ N` and
`0 < δ ≤ π`. -/
theorem one_div_mul_sin_sq_le_pi_sq_div {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    1 / ((N : ℝ) * Real.sin (δ / 2) ^ 2) ≤ Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) := by
  have hjordan : δ / Real.pi ≤ Real.sin (δ / 2) := by
    have h := Real.mul_le_sin (by linarith) (by linarith : δ / 2 ≤ Real.pi / 2)
    have heq : 2 / Real.pi * (δ / 2) = δ / Real.pi := by field_simp [Real.pi_ne_zero]
    rwa [heq] at h
  have hsin_sq : δ ^ 2 / Real.pi ^ 2 ≤ Real.sin (δ / 2) ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (div_pos hδ0 Real.pi_pos).le hjordan 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc 1 / ((N : ℝ) * Real.sin (δ / 2) ^ 2)
      ≤ 1 / ((N : ℝ) * (δ ^ 2 / Real.pi ^ 2)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsin_sq hN_pos.le)
    _ = Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) := by
        field_simp [Real.pi_ne_zero, hδ0.ne', hN_pos.ne']

/-- Off-peak upper bound for `PaperLib.Quadrature.trigFejerKernel` on `[-π, π]`. -/
theorem trigFejerKernel_le_of_abs_le_pi {N : ℕ} (hN : 1 ≤ N) {θ δ : ℝ}
    (hδ0 : 0 < δ) (hδθ : δ ≤ |θ|) (hθpi : |θ| ≤ Real.pi) :
    trigFejerKernel N θ ≤ 1 / ((N : ℝ) * Real.sin (δ / 2) ^ 2) := by
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (δ / 2) ≤ Real.sin (|θ| / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  have hsin_abs : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, neg_div]
  have hsin_sq_le : Real.sin (δ / 2) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [← hsin_abs]; exact pow_le_pow_left₀ hsin_pos.le hsin_le 2
  have hsin_θ_ne : Real.sin (θ / 2) ≠ 0 := fun h0 ↦ by
    rw [h0] at hsin_sq_le; linarith [sq_pos_of_pos hsin_pos]
  rw [trigFejerKernel_eq_sin_div_sin hN hsin_θ_ne, div_pow]
  calc (N : ℝ)⁻¹ * (Real.sin ((N : ℝ) * θ / 2) ^ 2 / Real.sin (θ / 2) ^ 2)
      ≤ (N : ℝ)⁻¹ * (1 / Real.sin (θ / 2) ^ 2) := by
        gcongr; exact Real.sin_sq_le_one _
    _ = 1 / ((N : ℝ) * Real.sin (θ / 2) ^ 2) := by rw [one_div, ← mul_inv, one_div]
    _ ≤ 1 / ((N : ℝ) * Real.sin (δ / 2) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- Off-peak `π² / (N δ²)` upper bound for `PaperLib.Quadrature.trigFejerKernel` on `[-π, π]`. -/
theorem trigFejerKernel_le_pi_sq_of_abs_le_pi {N : ℕ} (hN : 1 ≤ N) {θ δ : ℝ}
    (hδ0 : 0 < δ) (hδθ : δ ≤ |θ|) (hθpi : |θ| ≤ Real.pi) :
    trigFejerKernel N θ ≤ Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) :=
  (trigFejerKernel_le_of_abs_le_pi hN hδ0 hδθ hθpi).trans
    (one_div_mul_sin_sq_le_pi_sq_div hN hδ0 (hδθ.trans hθpi))

/-- Off-peak upper bound for `PaperLib.Quadrature.trigFejerKernel` in terms of `torusDist θ 0`
(the hypothesis `δ ≤ torusDist θ 0` automatically implies `δ ≤ π`). -/
theorem trigFejerKernel_le_of_torusDist {N : ℕ} (hN : 1 ≤ N) {θ δ : ℝ}
    (hδ0 : 0 < δ) (hθ : δ ≤ torusDist θ 0) :
    trigFejerKernel N θ ≤ 1 / ((N : ℝ) * Real.sin (δ / 2) ^ 2) := by
  obtain ⟨k, hk⟩ := exists_int_abs_add_eq_torusDist θ 0
  set θ' : ℝ := θ + 2 * Real.pi * k
  have hθ'_abs : |θ'| = torusDist θ 0 := by simpa [θ'] using hk
  have hper : trigFejerKernel N θ' = trigFejerKernel N θ := by
    have := (trigFejerKernel_periodic N).zsmul k θ
    simpa [θ', zsmul_eq_mul, mul_comm] using this
  rw [← hper]
  exact trigFejerKernel_le_of_abs_le_pi hN hδ0 (hθ.trans_eq hθ'_abs.symm)
    (hθ'_abs.symm ▸ torusDist_le_pi θ 0)

/-- Off-peak `π² / (N δ²)` upper bound in terms of `torusDist θ 0`. -/
theorem trigFejerKernel_le_pi_sq_of_torusDist {N : ℕ} (hN : 1 ≤ N) {θ δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (hθ : δ ≤ torusDist θ 0) :
    trigFejerKernel N θ ≤ Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) :=
  (trigFejerKernel_le_of_torusDist hN hδ0 hθ).trans
    (one_div_mul_sin_sq_le_pi_sq_div hN hδ0 hδpi)

/-- Supremum of `trigFejerKernel N` over angles at circular distance at least `δ` from `0`. -/
def offPeakFejerSup (N : ℕ) (δ : ℝ) : ℝ :=
  sSup (trigFejerKernel N '' {θ : ℝ | δ ≤ torusDist θ 0})

/-- Defining equation for `PaperLib.Quadrature.offPeakFejerSup`. -/
theorem offPeakFejerSup_def (N : ℕ) (δ : ℝ) :
    offPeakFejerSup N δ = sSup (trigFejerKernel N '' {θ : ℝ | δ ≤ torusDist θ 0}) := by
  rfl

/-- Nonnegativity of `PaperLib.Quadrature.offPeakFejerSup`. -/
theorem offPeakFejerSup_nonneg (N : ℕ) (δ : ℝ) : 0 ≤ offPeakFejerSup N δ :=
  Real.sSup_nonneg fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ trigFejerKernel_nonneg N θ

/-- Pointwise bound `trigFejerKernel N (φ - ψ) ≤ offPeakFejerSup N δ` when
`δ ≤ torusDist φ ψ`. -/
theorem trigFejerKernel_sub_le_offPeakFejerSup (N : ℕ) {φ ψ δ : ℝ}
    (h : δ ≤ torusDist φ ψ) :
    trigFejerKernel N (φ - ψ) ≤ offPeakFejerSup N δ := by
  rw [offPeakFejerSup_def]
  have hmem : φ - ψ ∈ {θ : ℝ | δ ≤ torusDist θ 0} := by simpa [torusDist_def] using h
  have hbdd : BddAbove (trigFejerKernel N '' {θ : ℝ | δ ≤ torusDist θ 0}) :=
    ⟨(N : ℝ), by rintro y ⟨θ, _, rfl⟩; exact trigFejerKernel_le N θ⟩
  exact le_csSup hbdd (Set.mem_image_of_mem _ hmem)

/-- Sharp `sin(δ / 2)⁻²` upper bound on `PaperLib.Quadrature.offPeakFejerSup N δ` for `1 ≤ N`
and `0 < δ ≤ π`. -/
theorem offPeakFejerSup_le {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    offPeakFejerSup N δ ≤ 1 / ((N : ℝ) * Real.sin (δ / 2) ^ 2) := by
  rw [offPeakFejerSup_def]
  have hpi_mem : Real.pi ∈ {θ : ℝ | δ ≤ torusDist θ 0} := by
    change δ ≤ torusDist Real.pi 0
    rw [torusDist_eq_abs_of_abs_le_pi (by simp), sub_zero, abs_of_pos Real.pi_pos]
    exact hδpi
  refine csSup_le ⟨trigFejerKernel N Real.pi, Set.mem_image_of_mem _ hpi_mem⟩ ?_
  rintro y ⟨θ, hθ, rfl⟩
  exact trigFejerKernel_le_of_torusDist hN hδ0 hθ

/-- Quadratic `π² / (N δ²)` upper bound on `PaperLib.Quadrature.offPeakFejerSup N δ` for `1 ≤ N`
and `0 < δ ≤ π`. -/
theorem offPeakFejerSup_le_pi_sq {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    offPeakFejerSup N δ ≤ Real.pi ^ 2 / ((N : ℝ) * δ ^ 2) :=
  (offPeakFejerSup_le hN hδ0 hδpi).trans (one_div_mul_sin_sq_le_pi_sq_div hN hδ0 hδpi)

/-- Positivity of the main-lobe constant `(sin (c / 2) / (c / 2)) ^ 2` for `0 < c < π`. -/
theorem sin_div_half_sq_pos {c : ℝ} (hc0 : 0 < c) (hcpi : c < Real.pi) :
    0 < (Real.sin (c / 2) / (c / 2)) ^ 2 := by
  have hsin : 0 < Real.sin (c / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- Strict upper bound `(sin (c / 2) / (c / 2)) ^ 2 < 1` for `0 < c`. -/
theorem sin_div_half_sq_lt_one {c : ℝ} (hc0 : 0 < c) :
    (Real.sin (c / 2) / (c / 2)) ^ 2 < 1 := by
  have hc2_pos : 0 < c / 2 := by linarith
  have hdiv_lt : Real.sin (c / 2) / (c / 2) < 1 := (div_lt_one hc2_pos).mpr (Real.sin_lt hc2_pos)
  have hneg_lt : -1 < Real.sin (c / 2) / (c / 2) := by
    by_cases hsin : 0 ≤ Real.sin (c / 2)
    · linarith [div_nonneg hsin hc2_pos.le]
    · push Not at hsin
      have hpi_le : Real.pi ≤ c / 2 := by
        by_contra hlt_pi; push Not at hlt_pi
        linarith [Real.sin_pos_of_pos_of_lt_pi hc2_pos hlt_pi]
      have h1_lt : (1 : ℝ) < c / 2 := by linarith [Real.two_le_pi]
      have hneg1_le : -1 ≤ Real.sin (c / 2) := Real.neg_one_le_sin _
      rw [lt_div_iff₀ hc2_pos]; linarith
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]
  exact ⟨hneg_lt, hdiv_lt⟩

/-- Main-lobe lower bound `trigFejerKernel N Δ ≥ (sin (c / 2) / (c / 2)) ^ 2 * N`
for `1 ≤ N`, `0 < c < π`, and `|Δ| ≤ c / N`. -/
theorem trigFejerKernel_mainLobe_ge {N : ℕ} (hN : 1 ≤ N) {c Δ : ℝ}
    (hc0 : 0 < c) (hcpi : c < Real.pi) (hΔ : |Δ| ≤ c / (N : ℝ)) :
    (Real.sin (c / 2) / (c / 2)) ^ 2 * (N : ℝ) ≤ trigFejerKernel N Δ := by
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hΔ0 : Δ = 0
  · subst hΔ0; rw [trigFejerKernel_zero_right]; nlinarith [sin_div_half_sq_lt_one hc0]
  · have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ0
    have hΔ_lt_pi : |Δ| < Real.pi :=
      hΔ.trans_lt ((div_le_div_of_nonneg_left hc0.le zero_lt_one hN_ge_one).trans_lt
        (by simpa using hcpi))
    have hsin_Δ_pos : 0 < Real.sin (|Δ| / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsin_Δ_ne : Real.sin (Δ / 2) ≠ 0 := by
      rcases le_total 0 Δ with h0 | h0
      · rw [show Δ / 2 = |Δ| / 2 from (by rw [abs_of_nonneg h0])]; exact hsin_Δ_pos.ne'
      · rw [show Δ / 2 = -(|Δ| / 2) from (by rw [abs_of_nonpos h0]; ring),
          Real.sin_neg, neg_ne_zero]
        exact hsin_Δ_pos.ne'
    set x : ℝ := (N : ℝ) * |Δ| / 2
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ c / 2 := by
      have hNΔ : (N : ℝ) * |Δ| ≤ c := (le_div_iff₀' hN_pos).mp hΔ
      dsimp only [x]; linarith
    have hconc : (x / (c / 2)) * Real.sin (c / 2) ≤ Real.sin x := by
      have hc2_pos : 0 < c / 2 := by linarith
      set t : ℝ := x / (c / 2)
      have hconv := (StrictConcaveOn.concaveOn strictConcaveOn_sin_Icc).2
        ⟨hc2_pos.le, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩
        (div_nonneg hx_pos.le hc2_pos.le) (sub_nonneg.mpr ((div_le_one hc2_pos).mpr hx_le))
        (add_sub_cancel t 1)
      have harg : t • (c / 2) + (1 - t) • (0 : ℝ) = x := by
        dsimp only [t]
        rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hc2_pos.ne']
      rw [harg, smul_eq_mul, smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at hconv
      exact hconv
    have hratio : Real.sin (c / 2) / (c / 2) * (N : ℝ) ≤ Real.sin x / Real.sin (|Δ| / 2) := by
      have h1 : Real.sin (c / 2) / (c / 2) * (N : ℝ) =
          ((x / (c / 2)) * Real.sin (c / 2)) / (|Δ| / 2) := by
        dsimp only [x]; field_simp [hΔ_pos.ne', hc0.ne']
      have h2 : ((x / (c / 2)) * Real.sin (c / 2)) / (|Δ| / 2) ≤ Real.sin x / (|Δ| / 2) :=
        div_le_div_of_nonneg_right hconc (by linarith)
      have h3 : Real.sin x / (|Δ| / 2) ≤ Real.sin x / Real.sin (|Δ| / 2) :=
        div_le_div_of_nonneg_left (Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)).le
          hsin_Δ_pos (Real.sin_le (by linarith))
      exact h1.le.trans (h2.trans h3)
    have hsin_c_pos : 0 < Real.sin (c / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsq_ratio : (Real.sin (c / 2) / (c / 2) * (N : ℝ)) ^ 2 ≤
        (Real.sin ((N : ℝ) * Δ / 2) / Real.sin (Δ / 2)) ^ 2 := by
      have habs_eq : (Real.sin ((N : ℝ) * Δ / 2) / Real.sin (Δ / 2)) ^ 2 =
          (Real.sin x / Real.sin (|Δ| / 2)) ^ 2 := by
        rcases le_total 0 Δ with h0 | h0
        · simp [x, abs_of_nonneg h0]
        · have h1 : (N : ℝ) * Δ / 2 = -x := by dsimp only [x]; rw [abs_of_nonpos h0]; ring
          have h2 : Δ / 2 = -(|Δ| / 2) := by rw [abs_of_nonpos h0]; ring
          rw [h1, h2, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
      rw [habs_eq]
      exact pow_le_pow_left₀ (by positivity) hratio 2
    rw [trigFejerKernel_eq_sin_div_sin hN hsin_Δ_ne]
    calc (Real.sin (c / 2) / (c / 2)) ^ 2 * (N : ℝ)
        = (N : ℝ)⁻¹ * (Real.sin (c / 2) / (c / 2) * (N : ℝ)) ^ 2 := by
          field_simp [hN_pos.ne']
      _ ≤ (N : ℝ)⁻¹ * (Real.sin ((N : ℝ) * Δ / 2) / Real.sin (Δ / 2)) ^ 2 := by gcongr

end PaperLib.Quadrature

end
