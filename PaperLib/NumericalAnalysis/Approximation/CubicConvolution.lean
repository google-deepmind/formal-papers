module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Keys Cubic Convolution Kernel and Tensor-Product Bicubic Interpolation

This module develops the one-parameter family of compactly supported Keys (1981) cubic convolution
interpolation kernels $w_a : \mathbb{R} \to \mathbb{R}$ ($a \in \mathbb{R}$), the induced
univariate cubic convolution interpolant on $\mathbb{Z}$, and the separable tensor-product bicubic
interpolant on $\mathbb{Z}^2$:

1. **Univariate Keys kernel (`CubicConvolution.keysKernel`)**: piecewise cubic radial kernel
   $$w_a(r) = \begin{cases}
     (a + 2)|r|^3 - (a + 3)|r|^2 + 1, & 0 \le |r| < 1, \\
     a |r|^3 - 5 a |r|^2 + 8 a |r| - 4 a, & 1 \le |r| < 2, \\
     0, & |r| \ge 2,
   \end{cases}$$
   with evenness, compact support in $[-2, 2]$, and the cardinal Kronecker-delta interpolation
   property $w_a(k) = \delta_{k, 0}$ for all $k \in \mathbb{Z}$.
2. **Global $C^1(\mathbb{R})$ regularity and sharp failure of $C^2(\mathbb{R})$**: explicit
   continuous derivative `keysKernelDeriv`, global differentiability and $C^1$ smoothness for
   every $a \in \mathbb{R}$, exact one-sided second derivatives at $r = 1$ ($4a + 6$ vs $-4a$)
   and $r = 2$ ($2a$ vs $0$), characterization of differentiability of $w_a'$ at $1$ ($a = -3/4$)
   and $2$ ($a = 0$), and proof that $w_a \notin C^2(\mathbb{R})$ for every $a \in \mathbb{R}$.
3. **Partition of unity, polynomial moments, and 1D Lebesgue function**: for every
   $t \in [0, 1]$, the four-point stencil weights satisfy the partition of unity
   $\sum_{m=-1}^2 w_a(t - m) = 1$, exact first and second moment identities
   $$\sum_{m=-1}^2 m \, w_a(t - m) = t - (2a + 1) t (1 - t)(1 - 2t), \qquad
     \sum_{m=-1}^2 m^2 w_a(t - m) = t^2 + 2(2a + 1) t^2 (1 - t),$$
   characterizing Keys's optimal parameter $a = -1/2$ by linear and quadratic exactness, together
   with the exact 1D Lebesgue function $\sum_{m=-1}^2 |w_{-1/2}(t - m)| = 1 + t(1 - t) \le 5/4$.
4. **Univariate cubic convolution interpolant (`CubicConvolution.cubicConv1D`)**: exact nodal
   interpolation on $\mathbb{Z}$, linearity, constant reproduction for all $a \in \mathbb{R}$,
   affine and quadratic reproduction at $a = -1/2$, local fixed-stencil representation, exact
   derivative formula, global $C^1(\mathbb{R})$ regularity, and the $5/4$ stability bound.
5. **Tensor-product 2D bicubic interpolant (`CubicConvolution.bicubicConv2D`)**: separable product
   kernel `keysKernel2D`, iterated 1D factorization, exact nodal interpolation on $\mathbb{Z}^2$,
   linearity, constant, affine, quadratic, and full biquadratic reproduction at $a = -1/2$,
   global $C^1(\mathbb{R}^2)$ regularity and continuity, the uniform $25/16$ Lebesgue stability
   bound on the $4 \times 4$ stencil, and concrete positive/negative sharpness witnesses.

## Main declarations

* `CubicConvolution.keysKernel`, `CubicConvolution.keysKernel_def`,
  `CubicConvolution.keysKernel_neg`, `CubicConvolution.keysKernel_zero`,
  `CubicConvolution.keysKernel_intCast`, `CubicConvolution.keysKernel_eq_zero_of_two_le`
* `CubicConvolution.keysKernelDeriv`, `CubicConvolution.hasDerivAt_keysKernel`,
  `CubicConvolution.continuous_keysKernel`, `CubicConvolution.continuous_keysKernelDeriv`,
  `CubicConvolution.contDiff_one_keysKernel`
* `CubicConvolution.hasDerivWithinAt_keysKernelDeriv_Iic_one`,
  `CubicConvolution.hasDerivWithinAt_keysKernelDeriv_Ici_one`,
  `CubicConvolution.hasDerivWithinAt_keysKernelDeriv_Iic_two`,
  `CubicConvolution.hasDerivWithinAt_keysKernelDeriv_Ici_two`,
  `CubicConvolution.not_differentiableAt_keysKernelDeriv_two_of_ne_zero`,
  `CubicConvolution.not_differentiableAt_keysKernelDeriv_one_of_ne`,
  `CubicConvolution.not_contDiff_two_keysKernel`
* `CubicConvolution.sum_keysKernel_eq_one`, `CubicConvolution.sum_mul_keysKernel_eq`,
  `CubicConvolution.sum_mul_keysKernel_eq_self`,
  `CubicConvolution.sum_mul_keysKernel_eq_self_iff`,
  `CubicConvolution.sum_sq_mul_keysKernel_eq`,
  `CubicConvolution.sum_sq_mul_keysKernel_neg_half`,
  `CubicConvolution.sum_sq_mul_keysKernel_eq_sq_iff`,
  `CubicConvolution.sum_abs_keysKernel_neg_half`,
  `CubicConvolution.sum_abs_keysKernel_neg_half_le`
* `CubicConvolution.cubicConv1D`, `CubicConvolution.cubicConv1D_intCast`,
  `CubicConvolution.cubicConv1D_add`, `CubicConvolution.cubicConv1D_smul`,
  `CubicConvolution.cubicConv1D_const`, `CubicConvolution.cubicConv1D_affine`,
  `CubicConvolution.cubicConv1D_affine_neg_half`,
  `CubicConvolution.cubicConv1D_quadratic_neg_half`,
  `CubicConvolution.hasDerivAt_cubicConv1D`, `CubicConvolution.continuous_cubicConv1D`,
  `CubicConvolution.contDiff_one_cubicConv1D`, `CubicConvolution.abs_cubicConv1D_neg_half_le`
* `CubicConvolution.keysKernel2D`, `CubicConvolution.bicubicConv2D`,
  `CubicConvolution.bicubicConv2D_intCast`, `CubicConvolution.bicubicConv2D_add`,
  `CubicConvolution.bicubicConv2D_smul`, `CubicConvolution.bicubicConv2D_const`,
  `CubicConvolution.bicubicConv2D_affine`, `CubicConvolution.bicubicConv2D_affine_neg_half`,
  `CubicConvolution.bicubicConv2D_quadratic_neg_half`,
  `CubicConvolution.bicubicConv2D_biquadratic_neg_half`,
  `CubicConvolution.continuous_bicubicConv2D`, `CubicConvolution.contDiff_one_bicubicConv2D`,
  `CubicConvolution.abs_bicubicConv2D_neg_half_le`
* Concrete positive and negative witnesses for quadratic/linear/cubic reproduction, non-$C^2$
  regularity at $a = -1/2$, and sharpness of the $25/16$ bicubic Lebesgue constant.

## References

* Shuzhi Xu, Yifan Guo, Hiroki Kawabe, Kentaro Yaji, *Data-driven multifidelity and multiscale
  topology optimization based on phasor-based evolutionary de-homogenization*, arXiv:2510.08830
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace CubicConvolution

/-! ### 1. Univariate Keys Cubic Convolution Kernel -/

/-- The univariate Keys (1981) cubic convolution interpolation kernel $w_a : \mathbb{R} \to
\mathbb{R}$ with free parameter $a \in \mathbb{R}$, supported in $[-2, 2]$. -/
noncomputable def keysKernel (a r : ℝ) : ℝ :=
  if |r| < 1 then
    (a + 2) * |r| ^ 3 - (a + 3) * |r| ^ 2 + 1
  else if |r| < 2 then
    a * |r| ^ 3 - 5 * a * |r| ^ 2 + 8 * a * |r| - 4 * a
  else 0

/-- Unfolding identity for `keysKernel`. -/
theorem keysKernel_def (a r : ℝ) :
    keysKernel a r =
      if |r| < 1 then
        (a + 2) * |r| ^ 3 - (a + 3) * |r| ^ 2 + 1
      else if |r| < 2 then
        a * |r| ^ 3 - 5 * a * |r| ^ 2 + 8 * a * |r| - 4 * a
      else 0 :=
  rfl

/-- Evaluation of `keysKernel` on the inner region $|r| < 1$. -/
theorem keysKernel_of_abs_lt_one (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    keysKernel a r = (a + 2) * |r| ^ 3 - (a + 3) * |r| ^ 2 + 1 := by
  rw [keysKernel_def, ite_eq_left hr]

/-- Evaluation of `keysKernel` on the outer active region $1 \le |r| < 2$. -/
theorem keysKernel_of_one_le_of_abs_lt_two (a : ℝ) {r : ℝ} (h1 : 1 ≤ |r|) (h2 : |r| < 2) :
    keysKernel a r = a * |r| ^ 3 - 5 * a * |r| ^ 2 + 8 * a * |r| - 4 * a := by
  rw [keysKernel_def, ite_eq_right (not_lt.mpr h1), ite_eq_left h2]

/-- Compact support of `keysKernel` in $[-2, 2]$: `keysKernel a r = 0` whenever $|r| \ge 2$. -/
theorem keysKernel_eq_zero_of_two_le (a : ℝ) {r : ℝ} (hr : 2 ≤ |r|) :
    keysKernel a r = 0 := by
  rw [keysKernel_def, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hr)]

/-- Evenness of the Keys kernel: $w_a(-r) = w_a(r)$. -/
@[simp, grind =]
theorem keysKernel_neg (a r : ℝ) : keysKernel a (-r) = keysKernel a r := by
  simp only [keysKernel_def, abs_neg]

/-- Value of the Keys kernel at the origin: $w_a(0) = 1$. -/
@[simp, grind =]
theorem keysKernel_zero (a : ℝ) : keysKernel a 0 = 1 := by
  rw [keysKernel_of_abs_lt_one a (by norm_num)]
  norm_num

/-- Value of the Keys kernel at $r = 1$: $w_a(1) = 0$. -/
@[simp, grind =]
theorem keysKernel_one (a : ℝ) : keysKernel a 1 = 0 := by
  rw [keysKernel_of_one_le_of_abs_lt_two a (by norm_num) (by norm_num)]
  norm_num
  ring

/-- Value of the Keys kernel at $r = 2$: $w_a(2) = 0$. -/
@[simp, grind =]
theorem keysKernel_two (a : ℝ) : keysKernel a 2 = 0 :=
  keysKernel_eq_zero_of_two_le a (by norm_num)

/-- Cardinal (Kronecker-delta) interpolation property of `keysKernel` on $\mathbb{Z}$:
$w_a(k) = 1$ if $k = 0$ and $w_a(k) = 0$ otherwise. -/
@[simp, grind =]
theorem keysKernel_intCast (a : ℝ) (k : ℤ) :
    keysKernel a (k : ℝ) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hpos : (0 : ℤ) < |k| := abs_pos.mpr hk
    by_cases h1 : |k| = 1
    · have hcase : k = 1 ∨ k = -1 := abs_eq (by norm_num) |>.mp h1
      rcases hcase with rfl | rfl <;> simp
    · have hge2 : (2 : ℤ) ≤ |k| := by omega
      have hge2R : (2 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast hge2
      exact keysKernel_eq_zero_of_two_le a hge2R

/-! ### 2. Global $C^1$ Regularity and Sharp Non-$C^2$ Regularity -/

/-- Explicit first derivative $w_a' : \mathbb{R} \to \mathbb{R}$ of the Keys cubic convolution
kernel. -/
noncomputable def keysKernelDeriv (a r : ℝ) : ℝ :=
  if |r| < 1 then
    3 * (a + 2) * r * |r| - 2 * (a + 3) * r
  else if |r| < 2 then
    if 0 ≤ r then
      3 * a * r ^ 2 - 10 * a * r + 8 * a
    else
      -3 * a * r ^ 2 - 10 * a * r - 8 * a
  else 0

/-- Unfolding identity for `keysKernelDeriv`. -/
theorem keysKernelDeriv_def (a r : ℝ) :
    keysKernelDeriv a r =
      if |r| < 1 then
        3 * (a + 2) * r * |r| - 2 * (a + 3) * r
      else if |r| < 2 then
        if 0 ≤ r then
          3 * a * r ^ 2 - 10 * a * r + 8 * a
        else
          -3 * a * r ^ 2 - 10 * a * r - 8 * a
      else 0 :=
  rfl

/-- Oddness of `keysKernelDeriv`: $w_a'(-r) = -w_a'(r)$. -/
@[simp, grind =]
theorem keysKernelDeriv_neg (a r : ℝ) :
    keysKernelDeriv a (-r) = -keysKernelDeriv a r := by
  simp only [keysKernelDeriv_def, abs_neg]
  split_ifs with h1 h2 h3 h4 h5
  · ring
  · have hr0 : r = 0 := by linarith
    subst hr0
    norm_num at h1
  · ring
  · ring
  · have hr0 : r = 0 := by linarith
    subst hr0
    norm_num at h1
  · ring

/-- Value of `keysKernelDeriv` at the origin: $w_a'(0) = 0$. -/
@[simp, grind =]
theorem keysKernelDeriv_zero (a : ℝ) : keysKernelDeriv a 0 = 0 := by
  rw [keysKernelDeriv_def, ite_eq_left (by norm_num)]
  norm_num

/-- Value of `keysKernelDeriv` at $r = 1$: $w_a'(1) = a$. -/
@[simp, grind =]
theorem keysKernelDeriv_one (a : ℝ) : keysKernelDeriv a 1 = a := by
  rw [keysKernelDeriv_def, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    ite_eq_left (by norm_num)]
  ring

/-- Value of `keysKernelDeriv` at $r = 2$: $w_a'(2) = 0$. -/
@[simp, grind =]
theorem keysKernelDeriv_two (a : ℝ) : keysKernelDeriv a 2 = 0 := by
  rw [keysKernelDeriv_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]

/-- Compact support of `keysKernelDeriv`: $w_a'(r) = 0$ whenever $|r| \ge 2$. -/
theorem keysKernelDeriv_eq_zero_of_two_le (a : ℝ) {r : ℝ} (hr : 2 ≤ |r|) :
    keysKernelDeriv a r = 0 := by
  rw [keysKernelDeriv_def, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hr)]

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hle : HasDerivWithinAt f f' (Iic x) x)
    (hge : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
  exact hle.union hge

private lemma continuousAt_of_Iic_Ici {f : ℝ → ℝ} {x : ℝ}
    (hle : ContinuousWithinAt f (Iic x) x)
    (hge : ContinuousWithinAt f (Ici x) x) :
    ContinuousAt f x := by
  rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := x)]
  exact hle.union hge

private lemma hasDerivAt_keysInnerPoly (a r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (a + 2) * s ^ 3 - (a + 3) * s ^ 2 + 1)
      (3 * (a + 2) * r ^ 2 - 2 * (a + 3) * r) r := by
  have h1 := ((hasDerivAt_pow 3 r).const_mul (a + 2)).sub
    ((hasDerivAt_pow 2 r).const_mul (a + 3))
  have h2 := h1.add_const (1 : ℝ)
  convert h2 using 1
  ring

private lemma hasDerivAt_keysOuterPoly (a r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ 3 - 5 * a * s ^ 2 + 8 * a * s - 4 * a)
      (3 * a * r ^ 2 - 10 * a * r + 8 * a) r := by
  have h1 := ((hasDerivAt_pow 3 r).const_mul a).sub ((hasDerivAt_pow 2 r).const_mul (5 * a))
  have h2 := (h1.add ((hasDerivAt_id' r).const_mul (8 * a))).sub_const (4 * a)
  convert h2 using 1
  ring

private lemma keysKernel_eq_innerPoly_of_Icc {a s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    keysKernel a s = (a + 2) * s ^ 3 - (a + 3) * s ^ 2 + 1 := by
  rcases h1.eq_or_lt with rfl | hlt
  · simp only [keysKernel_one]
    ring
  · rw [keysKernel_of_abs_lt_one a (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]

private lemma keysKernel_eq_outerPoly_of_Icc {a s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    keysKernel a s = a * s ^ 3 - 5 * a * s ^ 2 + 8 * a * s - 4 * a := by
  have h0 : 0 ≤ s := by linarith
  rcases h2.eq_or_lt with rfl | hlt
  · simp only [keysKernel_two]
    ring
  · rw [keysKernel_of_one_le_of_abs_lt_two a (by rwa [abs_of_nonneg h0])
      (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]

private lemma keysKernelDeriv_eq_innerPoly_of_Icc {a s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    keysKernelDeriv a s = 3 * (a + 2) * s ^ 2 - 2 * (a + 3) * s := by
  rcases h1.eq_or_lt with rfl | hlt
  · simp only [keysKernelDeriv_one]
    ring
  · rw [keysKernelDeriv_def, ite_eq_left (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
    ring

private lemma keysKernelDeriv_eq_outerPoly_of_Icc {a s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    keysKernelDeriv a s = 3 * a * s ^ 2 - 10 * a * s + 8 * a := by
  have h0 : 0 ≤ s := by linarith
  rcases h2.eq_or_lt with rfl | hlt
  · simp only [keysKernelDeriv_two]
    ring
  · rw [keysKernelDeriv_def, ite_eq_right (by rw [abs_of_nonneg h0]; linarith),
      ite_eq_left (by rwa [abs_of_nonneg h0]), ite_eq_left h0]

private lemma hasDerivAt_keysKernel_of_pos (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (keysKernel a) (keysKernelDeriv a r) r := by
  rcases lt_trichotomy r 1 with hlt1 | rfl | hgt1
  · refine ((hasDerivAt_keysInnerPoly a r).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hr hlt1] with s hs
      exact keysKernel_eq_innerPoly_of_Icc hs.1.le hs.2.le
    · rw [keysKernelDeriv_eq_innerPoly_of_Icc hr.le hlt1.le]
  · refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hp : HasDerivWithinAt (fun s : ℝ ↦ (a + 2) * s ^ 3 - (a + 3) * s ^ 2 + 1)
          (keysKernelDeriv a 1) (Iic 1) 1 := by
        convert (hasDerivAt_keysInnerPoly a 1).hasDerivWithinAt (s := Iic 1) using 1
        rw [keysKernelDeriv_one]
        ring
      refine hp.congr_of_eventuallyEq ?_ (keysKernel_eq_innerPoly_of_Icc zero_le_one le_rfl)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs0 hs1
      exact keysKernel_eq_innerPoly_of_Icc hs0.le hs1
    · have hp : HasDerivWithinAt (fun s : ℝ ↦ a * s ^ 3 - 5 * a * s ^ 2 + 8 * a * s - 4 * a)
          (keysKernelDeriv a 1) (Ici 1) 1 := by
        convert (hasDerivAt_keysOuterPoly a 1).hasDerivWithinAt (s := Ici 1) using 1
        rw [keysKernelDeriv_one]
        ring
      refine hp.congr_of_eventuallyEq ?_ (keysKernel_eq_outerPoly_of_Icc le_rfl (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with s hs2 hs1
      exact keysKernel_eq_outerPoly_of_Icc hs1 hs2.le
  · rcases lt_trichotomy r 2 with hlt2 | rfl | hgt2
    · refine ((hasDerivAt_keysOuterPoly a r).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
        exact keysKernel_eq_outerPoly_of_Icc hs.1.le hs.2.le
      · rw [keysKernelDeriv_eq_outerPoly_of_Icc hgt1.le hlt2.le]
    · refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hp : HasDerivWithinAt (fun s : ℝ ↦ a * s ^ 3 - 5 * a * s ^ 2 + 8 * a * s - 4 * a)
            (keysKernelDeriv a 2) (Iic 2) 2 := by
          convert (hasDerivAt_keysOuterPoly a 2).hasDerivWithinAt (s := Iic 2) using 1
          rw [keysKernelDeriv_two]
          ring
        refine hp.congr_of_eventuallyEq ?_ (keysKernel_eq_outerPoly_of_Icc (by norm_num) le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with s hs1 hs2
        exact keysKernel_eq_outerPoly_of_Icc hs1.le hs2
      · have hz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (keysKernelDeriv a 2) (Ici 2) 2 := by
          simpa [keysKernelDeriv_two] using (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt
        refine hz.congr (fun s hs ↦ ?_) (keysKernel_two a)
        exact keysKernel_eq_zero_of_two_le a (le_trans hs (le_abs_self s))
    · have hz : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (keysKernelDeriv a r) r := by
        rw [keysKernelDeriv_eq_zero_of_two_le a (le_trans hgt2.le (le_abs_self r))]
        exact hasDerivAt_const r (0 : ℝ)
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with s hs
      exact keysKernel_eq_zero_of_two_le a (le_trans hs.le (le_abs_self s))

/-- **Global differentiability of the Keys kernel**: for every $a, r \in \mathbb{R}$,
`keysKernel a` has derivative `keysKernelDeriv a r` at `r`. -/
theorem hasDerivAt_keysKernel (a r : ℝ) :
    HasDerivAt (keysKernel a) (keysKernelDeriv a r) r := by
  rcases lt_trichotomy 0 r with hr | rfl | hr
  · exact hasDerivAt_keysKernel_of_pos a hr
  · have hright : HasDerivWithinAt (keysKernel a) 0 (Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun s : ℝ ↦ (a + 2) * s ^ 3 - (a + 3) * s ^ 2 + 1)
          0 (Ici 0) 0 := by
        simpa using (hasDerivAt_keysInnerPoly a 0).hasDerivWithinAt (s := Ici 0)
      refine hp.congr_of_eventuallyEq ?_ (keysKernel_eq_innerPoly_of_Icc le_rfl zero_le_one)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs1 hs0
      exact keysKernel_eq_innerPoly_of_Icc hs0 hs1.le
    have hleft : HasDerivWithinAt (keysKernel a) 0 (Iic 0) 0 := by
      have hright' : HasDerivWithinAt (keysKernel a) 0 (Ici 0) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hright
      have hcomp := hright'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))
      simpa [Function.comp_def, keysKernel_neg] using hcomp
    simpa [keysKernelDeriv_zero] using hasDerivAt_of_Iic_Ici hleft hright
  · have hpos := hasDerivAt_keysKernel_of_pos a (neg_pos.mpr hr)
    have hcomp := hpos.comp r (hasDerivAt_neg r)
    simpa [Function.comp_def, keysKernel_neg, keysKernelDeriv_neg] using hcomp

/-- The derivative of `keysKernel a` equals `keysKernelDeriv a` everywhere on $\mathbb{R}$. -/
@[simp, grind =]
theorem deriv_keysKernel (a r : ℝ) : deriv (keysKernel a) r = keysKernelDeriv a r :=
  (hasDerivAt_keysKernel a r).deriv

/-- **Global continuity of the Keys kernel**: `keysKernel a` is continuous on $\mathbb{R}$ for
every $a \in \mathbb{R}$. -/
theorem continuous_keysKernel (a : ℝ) : Continuous (keysKernel a) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_keysKernel a r).continuousAt

private lemma continuousAt_keysKernelDeriv_of_nonneg (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousAt (keysKernelDeriv a) r := by
  rcases lt_trichotomy r 1 with hlt1 | rfl | hgt1
  · have hcont : ContinuousAt (fun s : ℝ ↦ 3 * (a + 2) * s * |s| - 2 * (a + 3) * s) r := by
      fun_prop
    refine hcont.congr ?_
    filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < r) hlt1] with s hs
    have habs : |s| < 1 := abs_lt.mpr hs
    rw [keysKernelDeriv_def, ite_eq_left habs]
  · refine continuousAt_of_Iic_Ici ?_ ?_
    · have hc : ContinuousWithinAt (fun s : ℝ ↦ 3 * (a + 2) * s ^ 2 - 2 * (a + 3) * s)
          (Iic 1) 1 := by fun_prop
      refine hc.congr_of_eventuallyEq ?_ (keysKernelDeriv_eq_innerPoly_of_Icc zero_le_one le_rfl)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs0 hs1
      exact keysKernelDeriv_eq_innerPoly_of_Icc hs0.le hs1
    · have hc : ContinuousWithinAt (fun s : ℝ ↦ 3 * a * s ^ 2 - 10 * a * s + 8 * a)
          (Ici 1) 1 := by fun_prop
      refine hc.congr_of_eventuallyEq ?_ (keysKernelDeriv_eq_outerPoly_of_Icc le_rfl (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with s hs2 hs1
      exact keysKernelDeriv_eq_outerPoly_of_Icc hs1 hs2.le
  · rcases lt_trichotomy r 2 with hlt2 | rfl | hgt2
    · have hc : ContinuousAt (fun s : ℝ ↦ 3 * a * s ^ 2 - 10 * a * s + 8 * a) r := by fun_prop
      refine hc.congr ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
      exact (keysKernelDeriv_eq_outerPoly_of_Icc hs.1.le hs.2.le).symm
    · refine continuousAt_of_Iic_Ici ?_ ?_
      · have hc : ContinuousWithinAt (fun s : ℝ ↦ 3 * a * s ^ 2 - 10 * a * s + 8 * a)
            (Iic 2) 2 := by fun_prop
        refine hc.congr_of_eventuallyEq ?_
          (keysKernelDeriv_eq_outerPoly_of_Icc (by norm_num) le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with s hs1 hs2
        exact keysKernelDeriv_eq_outerPoly_of_Icc hs1.le hs2
      · have hc : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Ici 2) 2 := continuousWithinAt_const
        refine hc.congr (fun s hs ↦ ?_) (keysKernelDeriv_two a)
        exact keysKernelDeriv_eq_zero_of_two_le a (le_trans hs (le_abs_self s))
    · have hc : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) r := continuousAt_const
      refine hc.congr ?_
      filter_upwards [Ioi_mem_nhds hgt2] with s hs
      exact (keysKernelDeriv_eq_zero_of_two_le a (le_trans hs.le (le_abs_self s))).symm

/-- **Global continuity of the first derivative**: `keysKernelDeriv a` is continuous on $\mathbb{R}$
for every $a \in \mathbb{R}$. -/
theorem continuous_keysKernelDeriv (a : ℝ) : Continuous (keysKernelDeriv a) := by
  refine continuous_iff_continuousAt.mpr fun r ↦ ?_
  rcases le_or_gt 0 r with hr | hr
  · exact continuousAt_keysKernelDeriv_of_nonneg a hr
  · have hpos := continuousAt_keysKernelDeriv_of_nonneg a (neg_pos.mpr hr).le
    have hcomp : ContinuousAt (fun s : ℝ ↦ -keysKernelDeriv a (-s)) r :=
      (hpos.comp continuous_neg.continuousAt).neg
    refine hcomp.congr ?_
    filter_upwards with s
    simp [keysKernelDeriv_neg]

/-- **Global $C^1(\mathbb{R})$ regularity of the Keys kernel**: `keysKernel a` is continuously
differentiable on $\mathbb{R}$ for every $a \in \mathbb{R}$. -/
theorem contDiff_one_keysKernel (a : ℝ) : ContDiff ℝ 1 (keysKernel a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_keysKernel a r).differentiableAt, ?_⟩
  have heq : deriv (keysKernel a) = keysKernelDeriv a := funext (deriv_keysKernel a)
  rw [heq]
  exact continuous_keysKernelDeriv a

/-- Left second derivative of `keysKernel a` at $r = 1$ equals $4a + 6$. -/
theorem hasDerivWithinAt_keysKernelDeriv_Iic_one (a : ℝ) :
    HasDerivWithinAt (keysKernelDeriv a) (4 * a + 6) (Iic 1) 1 := by
  have hp : HasDerivAt (fun s : ℝ ↦ 3 * (a + 2) * s ^ 2 - 2 * (a + 3) * s) (4 * a + 6) 1 := by
    have h1 := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (3 * (a + 2))).sub
      ((hasDerivAt_id' (1 : ℝ)).const_mul (2 * (a + 3)))
    convert h1 using 1
    ring
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (keysKernelDeriv_eq_innerPoly_of_Icc zero_le_one le_rfl)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
    with s hs0 hs1
  exact keysKernelDeriv_eq_innerPoly_of_Icc hs0.le hs1

/-- Right second derivative of `keysKernel a` at $r = 1$ equals $-4a$. -/
theorem hasDerivWithinAt_keysKernelDeriv_Ici_one (a : ℝ) :
    HasDerivWithinAt (keysKernelDeriv a) (-4 * a) (Ici 1) 1 := by
  have hp : HasDerivAt (fun s : ℝ ↦ 3 * a * s ^ 2 - 10 * a * s + 8 * a) (-4 * a) 1 := by
    have h1 := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (3 * a)).sub
      ((hasDerivAt_id' (1 : ℝ)).const_mul (10 * a))).add_const (8 * a)
    convert h1 using 1
    ring
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (keysKernelDeriv_eq_outerPoly_of_Icc le_rfl (by norm_num))
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    self_mem_nhdsWithin] with s hs2 hs1
  exact keysKernelDeriv_eq_outerPoly_of_Icc hs1 hs2.le

/-- Left second derivative of `keysKernel a` at $r = 2$ equals $2a$. -/
theorem hasDerivWithinAt_keysKernelDeriv_Iic_two (a : ℝ) :
    HasDerivWithinAt (keysKernelDeriv a) (2 * a) (Iic 2) 2 := by
  have hp : HasDerivAt (fun s : ℝ ↦ 3 * a * s ^ 2 - 10 * a * s + 8 * a) (2 * a) 2 := by
    have h1 := (((hasDerivAt_pow 2 (2 : ℝ)).const_mul (3 * a)).sub
      ((hasDerivAt_id' (2 : ℝ)).const_mul (10 * a))).add_const (8 * a)
    convert h1 using 1
    ring
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (keysKernelDeriv_eq_outerPoly_of_Icc (by norm_num) le_rfl)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    self_mem_nhdsWithin] with s hs1 hs2
  exact keysKernelDeriv_eq_outerPoly_of_Icc hs1.le hs2

/-- Right second derivative of `keysKernel a` at $r = 2$ equals $0$. -/
theorem hasDerivWithinAt_keysKernelDeriv_Ici_two (a : ℝ) :
    HasDerivWithinAt (keysKernelDeriv a) 0 (Ici 2) 2 := by
  refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun s hs ↦ ?_)
    (keysKernelDeriv_two a)
  exact keysKernelDeriv_eq_zero_of_two_le a (le_trans hs (le_abs_self s))

/-- For every $a \ne 0$, the derivative `keysKernelDeriv a` is not differentiable at $r = 2$
because its left second derivative is $2a$ while its right second derivative is $0$. -/
theorem not_differentiableAt_keysKernelDeriv_two_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    ¬ DifferentiableAt ℝ (keysKernelDeriv a) 2 := by
  intro hd
  have h1 := (uniqueDiffWithinAt_Iic (2 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt (hasDerivWithinAt_keysKernelDeriv_Iic_two a)
  have h2 := (uniqueDiffWithinAt_Ici (2 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt (hasDerivWithinAt_keysKernelDeriv_Ici_two a)
  apply ha
  linarith

/-- For every $a \ne -3/4$, the derivative `keysKernelDeriv a` is not differentiable at $r = 1$
because its left second derivative is $4a + 6$ while its right second derivative is $-4a$. -/
theorem not_differentiableAt_keysKernelDeriv_one_of_ne {a : ℝ} (ha : a ≠ -3 / 4) :
    ¬ DifferentiableAt ℝ (keysKernelDeriv a) 1 := by
  intro hd
  have h1 := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt (hasDerivWithinAt_keysKernelDeriv_Iic_one a)
  have h2 := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt (hasDerivWithinAt_keysKernelDeriv_Ici_one a)
  apply ha
  linarith

/-- Characterization of differentiability of `keysKernelDeriv a` at $r = 2$: it holds if and only
if $a = 0$. -/
theorem differentiableAt_keysKernelDeriv_two_iff (a : ℝ) :
    DifferentiableAt ℝ (keysKernelDeriv a) 2 ↔ a = 0 := by
  constructor
  · intro hd
    by_contra ha
    exact not_differentiableAt_keysKernelDeriv_two_of_ne_zero ha hd
  · rintro rfl
    have hL : HasDerivWithinAt (keysKernelDeriv 0) 0 (Iic 2) 2 := by
      simpa using hasDerivWithinAt_keysKernelDeriv_Iic_two 0
    exact (hasDerivAt_of_Iic_Ici hL (hasDerivWithinAt_keysKernelDeriv_Ici_two 0)).differentiableAt

/-- Characterization of differentiability of `keysKernelDeriv a` at $r = 1$: it holds if and only
if $a = -3/4$. -/
theorem differentiableAt_keysKernelDeriv_one_iff (a : ℝ) :
    DifferentiableAt ℝ (keysKernelDeriv a) 1 ↔ a = -3 / 4 := by
  constructor
  · intro hd
    by_contra ha
    exact not_differentiableAt_keysKernelDeriv_one_of_ne ha hd
  · rintro rfl
    have hL : HasDerivWithinAt (keysKernelDeriv (-3 / 4)) 3 (Iic 1) 1 := by
      convert hasDerivWithinAt_keysKernelDeriv_Iic_one (-3 / 4) using 1
      norm_num
    have hR : HasDerivWithinAt (keysKernelDeriv (-3 / 4)) 3 (Ici 1) 1 := by
      convert hasDerivWithinAt_keysKernelDeriv_Ici_one (-3 / 4) using 1
      norm_num
    exact (hasDerivAt_of_Iic_Ici hL hR).differentiableAt

/-- **Sharpness of $C^1$ regularity (global failure of $C^2$)**: for every $a \in \mathbb{R}$,
`keysKernel a` is not twice continuously differentiable on $\mathbb{R}$. -/
theorem not_contDiff_two_keysKernel (a : ℝ) : ¬ ContDiff ℝ 2 (keysKernel a) := by
  intro h2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h2
  have h1 : ContDiff ℝ 1 (keysKernelDeriv a) := by
    have heq : deriv (keysKernel a) = keysKernelDeriv a := funext (deriv_keysKernel a)
    simpa [heq] using h2.2.2
  have hdiff : Differentiable ℝ (keysKernelDeriv a) := h1.differentiable one_ne_zero
  by_cases ha : a = 0
  · subst ha
    exact not_differentiableAt_keysKernelDeriv_one_of_ne (by norm_num) (hdiff 1)
  · exact not_differentiableAt_keysKernelDeriv_two_of_ne_zero ha (hdiff 2)

/-! ### 3. Partition of Unity, Polynomial Moments, and 1D Lebesgue Function -/

private lemma sum_Icc_neg_one_two (g : ℤ → ℝ) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, g m = g (-1) + g 0 + g 1 + g 2 := by
  have hset : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
  rw [hset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true]
  ring

/-- Formula for the $m = -1$ stencil weight $w_a(t + 1)$ on $t \in [0, 1]$. -/
theorem keysKernel_sub_neg_one_of_mem_Icc (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    keysKernel a (t - (-1 : ℤ)) = a * t * (1 - t) ^ 2 := by
  have hval : t - (-1 : ℤ) = t + 1 := by push_cast; ring
  rw [hval, keysKernel_eq_outerPoly_of_Icc (by linarith [ht.1]) (by linarith [ht.2])]
  ring

/-- Formula for the $m = 0$ stencil weight $w_a(t)$ on $t \in [0, 1]$. -/
theorem keysKernel_sub_zero_of_mem_Icc (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    keysKernel a (t - (0 : ℤ)) = (a + 2) * t ^ 3 - (a + 3) * t ^ 2 + 1 := by
  simp only [Int.cast_zero, sub_zero]
  exact keysKernel_eq_innerPoly_of_Icc ht.1 ht.2

/-- Formula for the $m = 1$ stencil weight $w_a(t - 1)$ on $t \in [0, 1]$. -/
theorem keysKernel_sub_one_of_mem_Icc (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    keysKernel a (t - (1 : ℤ)) = -(a + 2) * t ^ 3 + (2 * a + 3) * t ^ 2 - a * t := by
  have hneg : keysKernel a (t - (1 : ℤ)) = keysKernel a (1 - t) := by
    rw [← keysKernel_neg]
    congr 1
    norm_num
  rw [hneg, keysKernel_eq_innerPoly_of_Icc (by linarith [ht.2]) (by linarith [ht.1])]
  ring

/-- Formula for the $m = 2$ stencil weight $w_a(t - 2)$ on $t \in [0, 1]$. -/
theorem keysKernel_sub_two_of_mem_Icc (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    keysKernel a (t - (2 : ℤ)) = a * t ^ 2 * (1 - t) := by
  have hneg : keysKernel a (t - (2 : ℤ)) = keysKernel a (2 - t) := by
    rw [← keysKernel_neg]
    congr 1
    norm_num
  rw [hneg, keysKernel_eq_outerPoly_of_Icc (by linarith [ht.2]) (by linarith [ht.1])]
  ring

/-- **Partition of unity**: for every $a \in \mathbb{R}$ and every $t \in [0, 1]$, the four active
stencil weights satisfy $\sum_{m=-1}^2 w_a(t - m) = 1$. -/
theorem sum_keysKernel_eq_one (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, keysKernel a (t - m) = 1 := by
  rw [sum_Icc_neg_one_two, keysKernel_sub_neg_one_of_mem_Icc a ht,
    keysKernel_sub_zero_of_mem_Icc a ht, keysKernel_sub_one_of_mem_Icc a ht,
    keysKernel_sub_two_of_mem_Icc a ht]
  ring

/-- **Exact first moment on the four-point stencil**: for every $a \in \mathbb{R}$ and
$t \in [0, 1]$,
$\sum_{m=-1}^2 m \, w_a(t - m) = t - (2a + 1) t (1 - t)(1 - 2t)$. -/
theorem sum_mul_keysKernel_eq (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, (m : ℝ) * keysKernel a (t - m) =
      t - (2 * a + 1) * t * (1 - t) * (1 - 2 * t) := by
  rw [sum_Icc_neg_one_two, keysKernel_sub_neg_one_of_mem_Icc a ht,
    keysKernel_sub_zero_of_mem_Icc a ht, keysKernel_sub_one_of_mem_Icc a ht,
    keysKernel_sub_two_of_mem_Icc a ht]
  push_cast
  ring

/-- **Linear exactness at Keys's parameter $a = -1/2$**: for every $t \in [0, 1]$,
$\sum_{m=-1}^2 m \, w_{-1/2}(t - m) = t$. -/
theorem sum_mul_keysKernel_eq_self {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, (m : ℝ) * keysKernel (-1 / 2) (t - m) = t := by
  rw [sum_mul_keysKernel_eq (-1 / 2) ht]
  ring

/-- **Characterization of linear exactness**: for $t \in (0, 1)$ with $t \ne 1/2$, the first
stencil moment equals $t$ if and only if $a = -1/2$. -/
theorem sum_mul_keysKernel_eq_self_iff (a : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t ≠ 1 / 2) :
    (∑ m ∈ Finset.Icc (-1 : ℤ) 2, (m : ℝ) * keysKernel a (t - m) = t) ↔ a = -1 / 2 := by
  rw [sum_mul_keysKernel_eq a ⟨ht.1.le, ht.2.le⟩]
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
  have ht2 : 1 - 2 * t ≠ 0 := by
    intro h
    apply ht'
    linarith
  constructor
  · intro h
    have hprod : (2 * a + 1) * (t * (1 - t) * (1 - 2 * t)) = 0 := by linarith
    have hfac : t * (1 - t) * (1 - 2 * t) ≠ 0 := mul_ne_zero (mul_ne_zero ht0 ht1) ht2
    have ha : 2 * a + 1 = 0 := (mul_eq_zero.mp hprod).resolve_right hfac
    linarith
  · rintro rfl
    ring

/-- **Exact second moment on the four-point stencil**: for every $a \in \mathbb{R}$ and
$t \in [0, 1]$,
$\sum_{m=-1}^2 m^2 w_a(t - m) = t^2 + 2(2a + 1) t^2 (1 - t)$. -/
theorem sum_sq_mul_keysKernel_eq (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, ((m : ℝ) ^ 2) * keysKernel a (t - m) =
      t ^ 2 + 2 * (2 * a + 1) * t ^ 2 * (1 - t) := by
  rw [sum_Icc_neg_one_two, keysKernel_sub_neg_one_of_mem_Icc a ht,
    keysKernel_sub_zero_of_mem_Icc a ht, keysKernel_sub_one_of_mem_Icc a ht,
    keysKernel_sub_two_of_mem_Icc a ht]
  push_cast
  ring

/-- **Quadratic exactness at Keys's parameter $a = -1/2$**: for every $t \in [0, 1]$,
$\sum_{m=-1}^2 m^2 w_{-1/2}(t - m) = t^2$. -/
theorem sum_sq_mul_keysKernel_neg_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, ((m : ℝ) ^ 2) * keysKernel (-1 / 2) (t - m) = t ^ 2 := by
  rw [sum_sq_mul_keysKernel_eq (-1 / 2) ht]
  ring

/-- **Characterization of quadratic exactness**: for every $t \in (0, 1)$, the second stencil
moment equals $t^2$ if and only if $a = -1/2$. -/
theorem sum_sq_mul_keysKernel_eq_sq_iff (a : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∑ m ∈ Finset.Icc (-1 : ℤ) 2, ((m : ℝ) ^ 2) * keysKernel a (t - m) = t ^ 2) ↔
      a = -1 / 2 := by
  rw [sum_sq_mul_keysKernel_eq a ⟨ht.1.le, ht.2.le⟩]
  have hpos : 0 < 2 * t ^ 2 * (1 - t) := by
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hsq : 0 < t ^ 2 := sq_pos_of_pos ht.1
    nlinarith
  constructor
  · intro h
    have hprod : (2 * a + 1) * (2 * t ^ 2 * (1 - t)) = 0 := by linarith
    have ha : 2 * a + 1 = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hpos)
    linarith
  · rintro rfl
    ring

/-- **Exact 1D Lebesgue function at $a = -1/2$**: for every $t \in [0, 1]$,
$\sum_{m=-1}^2 |w_{-1/2}(t - m)| = 1 + t (1 - t)$. -/
theorem sum_abs_keysKernel_neg_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, |keysKernel (-1 / 2) (t - m)| = 1 + t * (1 - t) := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [sum_Icc_neg_one_two, keysKernel_sub_neg_one_of_mem_Icc (-1 / 2) ht,
    keysKernel_sub_zero_of_mem_Icc (-1 / 2) ht, keysKernel_sub_one_of_mem_Icc (-1 / 2) ht,
    keysKernel_sub_two_of_mem_Icc (-1 / 2) ht]
  have hw_m1 : (-1 / 2 : ℝ) * t * (1 - t) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (1 - t)]
  have hw_0 : 0 ≤ ((-1 / 2 : ℝ) + 2) * t ^ 3 - ((-1 / 2 : ℝ) + 3) * t ^ 2 + 1 := by
    have hfac : ((-1 / 2 : ℝ) + 2) * t ^ 3 - ((-1 / 2 : ℝ) + 3) * t ^ 2 + 1 =
        (1 - t) * ((1 - t ^ 2) + t * (1 - t / 2)) := by ring
    rw [hfac]
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h2 : 0 ≤ t * (1 - t / 2) := by nlinarith
    nlinarith
  have hw_1 : 0 ≤ -((-1 / 2 : ℝ) + 2) * t ^ 3 + (2 * (-1 / 2) + 3) * t ^ 2 - (-1 / 2) * t := by
    have hfac : -((-1 / 2 : ℝ) + 2) * t ^ 3 + (2 * (-1 / 2) + 3) * t ^ 2 - (-1 / 2) * t =
        t * ((1 / 2 : ℝ) * (1 - t) + (3 / 2) * t * (1 - t) + t) := by ring
    rw [hfac]
    nlinarith
  have hw_2 : (-1 / 2 : ℝ) * t ^ 2 * (1 - t) ≤ 0 := by nlinarith [sq_nonneg t]
  rw [abs_of_nonpos hw_m1, abs_of_nonneg hw_0, abs_of_nonneg hw_1, abs_of_nonpos hw_2]
  ring

/-- **Uniform 1D Lebesgue constant bound at $a = -1/2$**: for every $t \in [0, 1]$,
$\sum_{m=-1}^2 |w_{-1/2}(t - m)| \le 5/4$. -/
theorem sum_abs_keysKernel_neg_half_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, |keysKernel (-1 / 2) (t - m)| ≤ 5 / 4 := by
  rw [sum_abs_keysKernel_neg_half ht]
  nlinarith [sq_nonneg (t - 1 / 2)]

/-! ### 4. Univariate Cubic Convolution Interpolant -/

/-- The 1D cubic convolution interpolant of a sequence $f : \mathbb{Z} \to \mathbb{R}$ with
Keys parameter $a \in \mathbb{R}$, evaluated via the active 4-point stencil around $\lfloor x
\rfloor$. -/
noncomputable def cubicConv1D (a : ℝ) (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (-1 : ℤ) 2, f (⌊x⌋ + m) * keysKernel a (x - (⌊x⌋ + m : ℤ))

/-- Unfolding identity for `cubicConv1D`. -/
theorem cubicConv1D_def (a : ℝ) (f : ℤ → ℝ) (x : ℝ) :
    cubicConv1D a f x =
      ∑ m ∈ Finset.Icc (-1 : ℤ) 2, f (⌊x⌋ + m) * keysKernel a (x - (⌊x⌋ + m : ℤ)) :=
  rfl

/-- **Exact nodal interpolation on $\mathbb{Z}$**: `cubicConv1D a f k = f k` for every
$k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem cubicConv1D_intCast (a : ℝ) (f : ℤ → ℝ) (k : ℤ) :
    cubicConv1D a f (k : ℝ) = f k := by
  rw [cubicConv1D_def, Int.floor_intCast]
  have hterm : ∀ m ∈ Finset.Icc (-1 : ℤ) 2,
      f (k + m) * keysKernel a ((k : ℝ) - (k + m : ℤ)) = if m = 0 then f k else 0 := by
    intro m _
    have hdiff : (k : ℝ) - (k + m : ℤ) = ((-m : ℤ) : ℝ) := by push_cast; ring
    rw [hdiff, keysKernel_intCast]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · omega
    · omega
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Additivity of `cubicConv1D` in the sampled data `f`. -/
@[simp]
theorem cubicConv1D_add (a : ℝ) (f g : ℤ → ℝ) (x : ℝ) :
    cubicConv1D a (fun k ↦ f k + g k) x = cubicConv1D a f x + cubicConv1D a g x := by
  simp only [cubicConv1D_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `cubicConv1D` in the sampled data `f`. -/
@[simp]
theorem cubicConv1D_smul (a c : ℝ) (f : ℤ → ℝ) (x : ℝ) :
    cubicConv1D a (fun k ↦ c * f k) x = c * cubicConv1D a f x := by
  simp only [cubicConv1D_def, mul_assoc, Finset.mul_sum]

/-- **Constant reproduction**: for every $a \in \mathbb{R}$, `cubicConv1D a` reproduces constant
sequences identically. -/
@[simp]
theorem cubicConv1D_const (a c x : ℝ) :
    cubicConv1D a (fun _ ↦ c) x = c := by
  rw [cubicConv1D_def, ← Finset.mul_sum]
  have ht : x - (⌊x⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have hsum : (∑ m ∈ Finset.Icc (-1 : ℤ) 2, keysKernel a (x - (⌊x⌋ + m : ℤ))) =
      ∑ m ∈ Finset.Icc (-1 : ℤ) 2, keysKernel a ((x - (⌊x⌋ : ℝ)) - m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hsum, sum_keysKernel_eq_one a ht, mul_one]

/-- **Exact evaluation of `cubicConv1D` on affine sequences** $k \mapsto c_0 + c_1 k$ for general
$a \in \mathbb{R}$, showing the $(2a + 1)$ fractional cubic discrepancy. -/
theorem cubicConv1D_affine (a c₀ c₁ x : ℝ) :
    cubicConv1D a (fun k ↦ c₀ + c₁ * (k : ℝ)) x =
      c₀ + c₁ * x -
        c₁ * (2 * a + 1) * (x - ⌊x⌋) * (1 - (x - ⌊x⌋)) * (1 - 2 * (x - ⌊x⌋)) := by
  set k : ℤ := ⌊x⌋
  set t : ℝ := x - (k : ℝ)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have hrew : cubicConv1D a (fun n ↦ c₀ + c₁ * (n : ℝ)) x =
      (c₀ + c₁ * (k : ℝ)) * (∑ m ∈ Finset.Icc (-1 : ℤ) 2, keysKernel a (t - m)) +
      c₁ * (∑ m ∈ Finset.Icc (-1 : ℤ) 2, (m : ℝ) * keysKernel a (t - m)) := by
    rw [cubicConv1D_def]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have harg : x - (k + m : ℤ) = t - m := by simp only [t]; push_cast; ring
    rw [harg]
    push_cast
    ring
  rw [hrew, sum_keysKernel_eq_one a ht, sum_mul_keysKernel_eq a ht]
  simp only [t]
  ring

/-- **Quadratic polynomial reproduction at $a = -1/2$**: `cubicConv1D (-1/2)` reproduces every
quadratic polynomial $k \mapsto c_0 + c_1 k + c_2 k^2$ identically on $\mathbb{R}$. -/
theorem cubicConv1D_quadratic_neg_half (c₀ c₁ c₂ x : ℝ) :
    cubicConv1D (-1 / 2) (fun k ↦ c₀ + c₁ * (k : ℝ) + c₂ * (k : ℝ) ^ 2) x =
      c₀ + c₁ * x + c₂ * x ^ 2 := by
  set k : ℤ := ⌊x⌋
  set t : ℝ := x - (k : ℝ)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have h0 := sum_keysKernel_eq_one (-1 / 2) ht
  have h1 := sum_mul_keysKernel_eq_self ht
  have h2 := sum_sq_mul_keysKernel_neg_half ht
  have hrew : cubicConv1D (-1 / 2) (fun n ↦ c₀ + c₁ * (n : ℝ) + c₂ * (n : ℝ) ^ 2) x =
      (c₀ + c₁ * (k : ℝ) + c₂ * (k : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc (-1 : ℤ) 2, keysKernel (-1 / 2) (t - m)) +
      (c₁ + 2 * c₂ * (k : ℝ)) *
        (∑ m ∈ Finset.Icc (-1 : ℤ) 2, (m : ℝ) * keysKernel (-1 / 2) (t - m)) +
      c₂ * (∑ m ∈ Finset.Icc (-1 : ℤ) 2, ((m : ℝ) ^ 2) * keysKernel (-1 / 2) (t - m)) := by
    rw [cubicConv1D_def]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have harg : x - (k + m : ℤ) = t - m := by simp only [t]; push_cast; ring
    rw [harg]
    push_cast
    ring
  rw [hrew, h0, h1, h2]
  simp only [t]
  ring

/-- **Affine reproduction at $a = -1/2$**: `cubicConv1D (-1/2)` reproduces every affine function
$k \mapsto c_0 + c_1 k$ identically on $\mathbb{R}$. -/
theorem cubicConv1D_affine_neg_half (c₀ c₁ x : ℝ) :
    cubicConv1D (-1 / 2) (fun k ↦ c₀ + c₁ * (k : ℝ)) x = c₀ + c₁ * x := by
  simpa using cubicConv1D_quadratic_neg_half c₀ c₁ 0 x

private lemma sum_active_eq_sum_of_subset {x : ℝ} {f : ℤ → ℝ} {S : Finset ℤ}
    {g : ℝ → ℝ} (hg : ∀ r : ℝ, 2 ≤ |r| → g r = 0)
    (hS : Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2) ⊆ S) :
    (∑ m ∈ Finset.Icc (-1 : ℤ) 2, f (⌊x⌋ + m) * g (x - (⌊x⌋ + m : ℤ))) =
      ∑ j ∈ S, f j * g (x - (j : ℝ)) := by
  have hbij : (∑ m ∈ Finset.Icc (-1 : ℤ) 2, f (⌊x⌋ + m) * g (x - (⌊x⌋ + m : ℤ))) =
      ∑ j ∈ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2), f j * g (x - (j : ℝ)) := by
    refine Finset.sum_bij (fun m _ ↦ ⌊x⌋ + m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ _ m₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - ⌊x⌋, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m _
      rfl
  rw [hbij]
  refine Finset.sum_subset hS fun j _ hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hge2 : 2 ≤ |x - (j : ℝ)| := by
    have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    by_cases hleft : j ≤ ⌊x⌋ - 2
    · have hjR : (j : ℝ) ≤ (⌊x⌋ : ℝ) - 2 := by exact_mod_cast hleft
      have hpos : 2 ≤ x - (j : ℝ) := by linarith
      exact le_trans hpos (le_abs_self _)
    · have hright : ⌊x⌋ + 3 ≤ j := by omega
      have hjR : (⌊x⌋ : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast hright
      have hneg : 2 ≤ -(x - (j : ℝ)) := by linarith
      exact le_trans hneg (neg_le_abs _)
  rw [hg _ hge2, mul_zero]

/-- **Fixed-stencil representation of `cubicConv1D`**: on any finite index set `S : Finset ℤ`
containing the active 4-point stencil `{⌊x⌋ - 1, ⌊x⌋, ⌊x⌋ + 1, ⌊x⌋ + 2}`, `cubicConv1D a f x`
equals the fixed sum `∑ j ∈ S, f j * keysKernel a (x - j)`. -/
theorem cubicConv1D_eq_sum_of_subset (a : ℝ) (f : ℤ → ℝ) {x : ℝ} {S : Finset ℤ}
    (hS : Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2) ⊆ S) :
    cubicConv1D a f x = ∑ j ∈ S, f j * keysKernel a (x - (j : ℝ)) :=
  sum_active_eq_sum_of_subset (fun _ hr ↦ keysKernel_eq_zero_of_two_le a hr) hS

private lemma floor_stencil_subset_of_mem_Ioo {x₀ x : ℝ}
    (hx : x ∈ Ioo ((⌊x₀⌋ : ℝ) - 1) ((⌊x₀⌋ : ℝ) + 2)) :
    Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2) ⊆ Finset.Icc (⌊x₀⌋ - 2) (⌊x₀⌋ + 3) := by
  have hlow : ⌊x₀⌋ - 1 ≤ ⌊x⌋ := by
    rw [Int.le_floor]
    exact_mod_cast hx.1.le
  have hhigh : ⌊x⌋ ≤ ⌊x₀⌋ + 1 := by
    have hlt : ⌊x⌋ < ⌊x₀⌋ + 2 := by
      have : (⌊x⌋ : ℝ) < ((⌊x₀⌋ + 2 : ℤ) : ℝ) := by
        push_cast
        linarith [Int.floor_le x, hx.2]
      exact_mod_cast this
    omega
  intro j hj
  rw [Finset.mem_Icc] at hj ⊢
  omega

/-- **Exact global derivative of `cubicConv1D`**: for every $a \in \mathbb{R}$, $f : \mathbb{Z} \to
\mathbb{R}$, and $x \in \mathbb{R}$, `cubicConv1D a f` is differentiable at $x$ with derivative
given by differentiating each active stencil term. -/
theorem hasDerivAt_cubicConv1D (a : ℝ) (f : ℤ → ℝ) (x : ℝ) :
    HasDerivAt (cubicConv1D a f)
      (∑ m ∈ Finset.Icc (-1 : ℤ) 2,
        f (⌊x⌋ + m) * keysKernelDeriv a (x - (⌊x⌋ + m : ℤ))) x := by
  let S : Finset ℤ := Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 3)
  have hsub_x : Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2) ⊆ S := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j ∈ S, f j * keysKernel a (s - (j : ℝ)))
      (∑ j ∈ S, f j * keysKernelDeriv a (x - (j : ℝ))) x := by
    have hterm : ∀ j ∈ S, HasDerivAt (fun s : ℝ ↦ f j * keysKernel a (s - (j : ℝ)))
        (f j * keysKernelDeriv a (x - (j : ℝ))) x := by
      intro j _
      have h1 := (hasDerivAt_keysKernel a (x - (j : ℝ))).comp x
        ((hasDerivAt_id x).sub_const (j : ℝ))
      simpa only [Function.comp_def, id_eq, mul_one] using h1.const_mul (f j)
    simpa only [Finset.sum_apply] using HasDerivAt.fun_sum hterm
  have hev : (fun s : ℝ ↦ ∑ j ∈ S, f j * keysKernel a (s - (j : ℝ))) =ᶠ[𝓝 x] cubicConv1D a f := by
    have hx_mem : x ∈ Ioo ((⌊x⌋ : ℝ) - 1) ((⌊x⌋ : ℝ) + 2) :=
      ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
    filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with s hs
    exact (cubicConv1D_eq_sum_of_subset a f (floor_stencil_subset_of_mem_Ioo hs)).symm
  have hd := hsum.congr_of_eventuallyEq hev.symm
  rwa [← sum_active_eq_sum_of_subset (fun _ hr ↦ keysKernelDeriv_eq_zero_of_two_le a hr) hsub_x]
    at hd

/-- **Global $C^1(\mathbb{R})$ regularity of `cubicConv1D`**: for every $a \in \mathbb{R}$ and
every sequence $f : \mathbb{Z} \to \mathbb{R}$, `cubicConv1D a f` is continuously differentiable
on $\mathbb{R}$. -/
theorem contDiff_one_cubicConv1D (a : ℝ) (f : ℤ → ℝ) :
    ContDiff ℝ 1 (cubicConv1D a f) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  let S : Finset ℤ := Finset.Icc (⌊x₀⌋ - 2) (⌊x₀⌋ + 3)
  have hC1 : ContDiff ℝ 1 (fun x : ℝ ↦ ∑ j ∈ S, f j * keysKernel a (x - (j : ℝ))) := by
    refine ContDiff.sum fun j _ ↦ ?_
    exact contDiff_const.mul ((contDiff_one_keysKernel a).comp (contDiff_id.sub contDiff_const))
  have hx₀ : x₀ ∈ Ioo ((⌊x₀⌋ : ℝ) - 1) ((⌊x₀⌋ : ℝ) + 2) :=
    ⟨by linarith [Int.floor_le x₀], by linarith [Int.lt_floor_add_one x₀]⟩
  refine hC1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with s hs
  exact cubicConv1D_eq_sum_of_subset a f (floor_stencil_subset_of_mem_Ioo hs)

/-- **Global continuity of `cubicConv1D`**: for every $a \in \mathbb{R}$ and every
$f : \mathbb{Z} \to \mathbb{R}$, `cubicConv1D a f` is continuous on $\mathbb{R}$. -/
theorem continuous_cubicConv1D (a : ℝ) (f : ℤ → ℝ) :
    Continuous (cubicConv1D a f) :=
  (contDiff_one_cubicConv1D a f).continuous

/-- **Uniform 1D Lebesgue stability bound at $a = -1/2$**: if $|f(\lfloor x \rfloor + m)| \le M$
on the active 4-point stencil $m \in \{-1, 0, 1, 2\}$, then
$|\mathrm{cubicConv1D}(-1/2, f, x)| \le \frac{5}{4} M$. -/
theorem abs_cubicConv1D_neg_half_le {f : ℤ → ℝ} {M : ℝ} (x : ℝ)
    (hM : ∀ m ∈ Finset.Icc (-1 : ℤ) 2, |f (⌊x⌋ + m)| ≤ M) :
    |cubicConv1D (-1 / 2) f x| ≤ (5 / 4) * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by decide))
  have ht : x - (⌊x⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  rw [cubicConv1D_def]
  calc
    |∑ m ∈ Finset.Icc (-1 : ℤ) 2, f (⌊x⌋ + m) * keysKernel (-1 / 2) (x - (⌊x⌋ + m : ℤ))|
      ≤ ∑ m ∈ Finset.Icc (-1 : ℤ) 2,
          |f (⌊x⌋ + m) * keysKernel (-1 / 2) (x - (⌊x⌋ + m : ℤ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc (-1 : ℤ) 2,
          M * |keysKernel (-1 / 2) ((x - (⌊x⌋ : ℝ)) - m)| := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [abs_mul]
        have harg : x - (⌊x⌋ + m : ℤ) = (x - (⌊x⌋ : ℝ)) - m := by push_cast; ring
        rw [harg]
        exact mul_le_mul_of_nonneg_right (hM m hm) (abs_nonneg _)
    _ = M * ∑ m ∈ Finset.Icc (-1 : ℤ) 2, |keysKernel (-1 / 2) ((x - (⌊x⌋ : ℝ)) - m)| := by
        rw [← Finset.mul_sum]
    _ ≤ M * (5 / 4) := mul_le_mul_of_nonneg_left (sum_abs_keysKernel_neg_half_le ht) hM0
    _ = (5 / 4) * M := mul_comm _ _

/-! ### 5. Tensor-Product 2D Bicubic Convolution Interpolation -/

/-- Separable tensor-product 2D Keys kernel $W_a(x, y) = w_a(x) w_a(y)$. -/
noncomputable def keysKernel2D (a x y : ℝ) : ℝ :=
  keysKernel a x * keysKernel a y

/-- Unfolding identity for `keysKernel2D`. -/
theorem keysKernel2D_def (a x y : ℝ) :
    keysKernel2D a x y = keysKernel a x * keysKernel a y :=
  rfl

/-- Cardinal interpolation property of `keysKernel2D` on $\mathbb{Z}^2$. -/
@[simp, grind =]
theorem keysKernel2D_intCast (a : ℝ) (i j : ℤ) :
    keysKernel2D a (i : ℝ) (j : ℝ) = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [keysKernel2D_def, keysKernel_intCast, keysKernel_intCast]
  split_ifs <;> simp_all

/-- Tensor-product 2D bicubic convolution interpolant of a discrete 2D grid
$I : \mathbb{Z} \to \mathbb{Z} \to \mathbb{R}$ with Keys parameter $a \in \mathbb{R}$. -/
noncomputable def bicubicConv2D (a : ℝ) (I : ℤ → ℤ → ℝ) (x y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (-1 : ℤ) 2, ∑ n ∈ Finset.Icc (-1 : ℤ) 2,
    I (⌊x⌋ + m) (⌊y⌋ + n) * keysKernel2D a (x - (⌊x⌋ + m : ℤ)) (y - (⌊y⌋ + n : ℤ))

/-- Unfolding identity for `bicubicConv2D`. -/
theorem bicubicConv2D_def (a : ℝ) (I : ℤ → ℤ → ℝ) (x y : ℝ) :
    bicubicConv2D a I x y =
      ∑ m ∈ Finset.Icc (-1 : ℤ) 2, ∑ n ∈ Finset.Icc (-1 : ℤ) 2,
        I (⌊x⌋ + m) (⌊y⌋ + n) * keysKernel2D a (x - (⌊x⌋ + m : ℤ)) (y - (⌊y⌋ + n : ℤ)) :=
  rfl

/-- **Iterated 1D separability of `bicubicConv2D`**: 2D bicubic convolution equals applying
`cubicConv1D` along $y$ followed by `cubicConv1D` along $x$. -/
theorem bicubicConv2D_eq_cubicConv1D (a : ℝ) (I : ℤ → ℤ → ℝ) (x y : ℝ) :
    bicubicConv2D a I x y = cubicConv1D a (fun i ↦ cubicConv1D a (I i) y) x := by
  rw [bicubicConv2D_def, cubicConv1D_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cubicConv1D_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [keysKernel2D_def]
  ring

/-- **Separable product factorization**: on a rank-1 product grid $(i, j) \mapsto f(i) g(j)$,
`bicubicConv2D` factors into the product of 1D cubic convolution interpolants. -/
theorem bicubicConv2D_mul (a : ℝ) (f g : ℤ → ℝ) (x y : ℝ) :
    bicubicConv2D a (fun i j ↦ f i * g j) x y = cubicConv1D a f x * cubicConv1D a g y := by
  rw [bicubicConv2D_eq_cubicConv1D]
  have hinner : (fun i ↦ cubicConv1D a (fun j ↦ f i * g j) y) =
      fun i ↦ cubicConv1D a g y * f i := by
    ext i
    rw [cubicConv1D_smul, mul_comm]
  rw [hinner, cubicConv1D_smul, mul_comm]

/-- **Exact nodal interpolation on $\mathbb{Z}^2$**: `bicubicConv2D a I i j = I i j` for all
$i, j \in \mathbb{Z}$. -/
@[simp, grind =]
theorem bicubicConv2D_intCast (a : ℝ) (I : ℤ → ℤ → ℝ) (i j : ℤ) :
    bicubicConv2D a I (i : ℝ) (j : ℝ) = I i j := by
  rw [bicubicConv2D_eq_cubicConv1D, cubicConv1D_intCast, cubicConv1D_intCast]

/-- Additivity of `bicubicConv2D` in the sampled grid `I`. -/
@[simp]
theorem bicubicConv2D_add (a : ℝ) (I J : ℤ → ℤ → ℝ) (x y : ℝ) :
    bicubicConv2D a (fun i j ↦ I i j + J i j) x y =
      bicubicConv2D a I x y + bicubicConv2D a J x y := by
  simp only [bicubicConv2D_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `bicubicConv2D` in the sampled grid `I`. -/
@[simp]
theorem bicubicConv2D_smul (a c : ℝ) (I : ℤ → ℤ → ℝ) (x y : ℝ) :
    bicubicConv2D a (fun i j ↦ c * I i j) x y = c * bicubicConv2D a I x y := by
  simp only [bicubicConv2D_def, mul_assoc, Finset.mul_sum]

/-- **Constant reproduction in 2D**: for every $a \in \mathbb{R}$, `bicubicConv2D a` reproduces
constant grids identically. -/
@[simp]
theorem bicubicConv2D_const (a c x y : ℝ) :
    bicubicConv2D a (fun _ _ ↦ c) x y = c := by
  rw [bicubicConv2D_eq_cubicConv1D]
  simp

/-- **Exact evaluation of `bicubicConv2D` on affine grids** $(i, j) \mapsto c_{00} + c_{10} i +
c_{01} j$ for general $a \in \mathbb{R}$. -/
theorem bicubicConv2D_affine (a c₀₀ c₁₀ c₀₁ x y : ℝ) :
    bicubicConv2D a (fun i j ↦ c₀₀ + c₁₀ * (i : ℝ) + c₀₁ * (j : ℝ)) x y =
      c₀₀ + c₁₀ * x + c₀₁ * y -
        c₁₀ * (2 * a + 1) * (x - ⌊x⌋) * (1 - (x - ⌊x⌋)) * (1 - 2 * (x - ⌊x⌋)) -
        c₀₁ * (2 * a + 1) * (y - ⌊y⌋) * (1 - (y - ⌊y⌋)) * (1 - 2 * (y - ⌊y⌋)) := by
  have hsplit : (fun i j : ℤ ↦ c₀₀ + c₁₀ * (i : ℝ) + c₀₁ * (j : ℝ)) =
      fun i j : ℤ ↦ (c₀₀ + c₁₀ * (i : ℝ)) + (0 + c₀₁ * (j : ℝ)) := by
    ext i j; ring
  rw [hsplit, bicubicConv2D_add, bicubicConv2D_eq_cubicConv1D, bicubicConv2D_eq_cubicConv1D]
  have h1 : (fun i : ℤ ↦ cubicConv1D a (fun _ : ℤ ↦ c₀₀ + c₁₀ * (i : ℝ)) y) =
      fun i : ℤ ↦ c₀₀ + c₁₀ * (i : ℝ) := by
    ext i; exact cubicConv1D_const a _ y
  have h2 : (fun _ : ℤ ↦ cubicConv1D a (fun j : ℤ ↦ 0 + c₀₁ * (j : ℝ)) y) =
      fun _ : ℤ ↦ c₀₁ * y -
        c₀₁ * (2 * a + 1) * (y - ⌊y⌋) * (1 - (y - ⌊y⌋)) * (1 - 2 * (y - ⌊y⌋)) := by
    ext _; rw [cubicConv1D_affine]; ring
  rw [h1, h2, cubicConv1D_affine, cubicConv1D_const]
  ring

private lemma cubicConv1D_pow_neg_half {p : ℕ} (hp : p < 3) (x : ℝ) :
    cubicConv1D (-1 / 2) (fun k ↦ (k : ℝ) ^ p) x = x ^ p := by
  match p with
  | 0 => simp
  | 1 => simpa using cubicConv1D_quadratic_neg_half 0 1 0 x
  | 2 => simpa using cubicConv1D_quadratic_neg_half 0 0 1 x
  | p + 3 => omega

private lemma bicubicConv2D_finset_sum {ι : Type*} (s : Finset ι) (a : ℝ)
    (F : ι → ℤ → ℤ → ℝ) (x y : ℝ) :
    bicubicConv2D a (fun i j ↦ ∑ u ∈ s, F u i j) x y =
      ∑ u ∈ s, bicubicConv2D a (F u) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert u s hu ih =>
    simp only [Finset.sum_insert hu, bicubicConv2D_add, ih]

/-- **Full biquadratic polynomial reproduction at $a = -1/2$**: `bicubicConv2D (-1/2)` reproduces
every polynomial of coordinate bidegree at most $(2, 2)$ on $\mathbb{R}^2$. -/
theorem bicubicConv2D_biquadratic_neg_half (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    bicubicConv2D (-1 / 2)
        (fun i j ↦ ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3,
          c p q * (i : ℝ) ^ p * (j : ℝ) ^ q) x y =
      ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, c p q * x ^ p * y ^ q := by
  rw [bicubicConv2D_finset_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [bicubicConv2D_finset_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hp3 : p < 3 := Finset.mem_range.mp hp
  have hq3 : q < 3 := Finset.mem_range.mp hq
  have hre : (fun i j : ℤ ↦ c p q * (i : ℝ) ^ p * (j : ℝ) ^ q) =
      fun i j : ℤ ↦ c p q * ((i : ℝ) ^ p * (j : ℝ) ^ q) := by
    ext i j; ring
  rw [hre, bicubicConv2D_smul, bicubicConv2D_mul,
    cubicConv1D_pow_neg_half hp3 x, cubicConv1D_pow_neg_half hq3 y]
  ring

/-- **Total-degree-2 quadratic reproduction in 2D at $a = -1/2$**: `bicubicConv2D (-1/2)`
reproduces every bivariate quadratic polynomial
$c_{00} + c_{10} x + c_{01} y + c_{20} x^2 + c_{11} x y + c_{02} y^2$ identically on
$\mathbb{R}^2$. -/
theorem bicubicConv2D_quadratic_neg_half (c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ x y : ℝ) :
    bicubicConv2D (-1 / 2)
        (fun i j ↦ c₀₀ + c₁₀ * (i : ℝ) + c₀₁ * (j : ℝ) + c₂₀ * (i : ℝ) ^ 2 +
          c₁₁ * (i : ℝ) * (j : ℝ) + c₀₂ * (j : ℝ) ^ 2) x y =
      c₀₀ + c₁₀ * x + c₀₁ * y + c₂₀ * x ^ 2 + c₁₁ * x * y + c₀₂ * y ^ 2 := by
  let c : ℕ → ℕ → ℝ := fun p q ↦
    match p, q with
    | 0, 0 => c₀₀
    | 1, 0 => c₁₀
    | 0, 1 => c₀₁
    | 2, 0 => c₂₀
    | 1, 1 => c₁₁
    | 0, 2 => c₀₂
    | _, _ => 0
  have h := bicubicConv2D_biquadratic_neg_half c x y
  have hlhs : (fun i j : ℤ ↦ ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3,
      c p q * (i : ℝ) ^ p * (j : ℝ) ^ q) =
      fun i j : ℤ ↦ c₀₀ + c₁₀ * (i : ℝ) + c₀₁ * (j : ℝ) + c₂₀ * (i : ℝ) ^ 2 +
        c₁₁ * (i : ℝ) * (j : ℝ) + c₀₂ * (j : ℝ) ^ 2 := by
    ext i j
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
    ring
  have hrhs : (∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, c p q * x ^ p * y ^ q) =
      c₀₀ + c₁₀ * x + c₀₁ * y + c₂₀ * x ^ 2 + c₁₁ * x * y + c₀₂ * y ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
    ring
  rw [hlhs, hrhs] at h
  exact h

/-- **Affine reproduction in 2D at $a = -1/2$**: `bicubicConv2D (-1/2)` reproduces every affine
function $(i, j) \mapsto c_{00} + c_{10} i + c_{01} j$ identically on $\mathbb{R}^2$. -/
theorem bicubicConv2D_affine_neg_half (c₀₀ c₁₀ c₀₁ x y : ℝ) :
    bicubicConv2D (-1 / 2) (fun i j ↦ c₀₀ + c₁₀ * (i : ℝ) + c₀₁ * (j : ℝ)) x y =
      c₀₀ + c₁₀ * x + c₀₁ * y := by
  simpa using bicubicConv2D_quadratic_neg_half c₀₀ c₁₀ c₀₁ 0 0 0 x y

/-- **Fixed-stencil representation of `bicubicConv2D`**: on any finite index sets `Sx, Sy`
containing the active 4-point stencils around `⌊x⌋` and `⌊y⌋`, `bicubicConv2D a I x y` equals
the fixed double sum `∑ i ∈ Sx, ∑ j ∈ Sy, I i j * keysKernel2D a (x - i) (y - j)`. -/
theorem bicubicConv2D_eq_sum_of_subset (a : ℝ) (I : ℤ → ℤ → ℝ) {x y : ℝ} {Sx Sy : Finset ℤ}
    (hx : Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2) ⊆ Sx)
    (hy : Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2) ⊆ Sy) :
    bicubicConv2D a I x y =
      ∑ i ∈ Sx, ∑ j ∈ Sy, I i j * keysKernel2D a (x - (i : ℝ)) (y - (j : ℝ)) := by
  rw [bicubicConv2D_eq_cubicConv1D, cubicConv1D_eq_sum_of_subset a _ hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cubicConv1D_eq_sum_of_subset a (I i) hy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [keysKernel2D_def]
  ring

/-- **Global $C^1(\mathbb{R}^2)$ regularity of `bicubicConv2D`**: for every $a \in \mathbb{R}$ and
every grid $I : \mathbb{Z} \to \mathbb{Z} \to \mathbb{R}$, the 2D bicubic interpolant is
continuously differentiable on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_one_bicubicConv2D (a : ℝ) (I : ℤ → ℤ → ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ bicubicConv2D a I p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  let Sx : Finset ℤ := Finset.Icc (⌊p₀.1⌋ - 2) (⌊p₀.1⌋ + 3)
  let Sy : Finset ℤ := Finset.Icc (⌊p₀.2⌋ - 2) (⌊p₀.2⌋ + 3)
  have hC1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      ∑ i ∈ Sx, ∑ j ∈ Sy, I i j * keysKernel2D a (p.1 - (i : ℝ)) (p.2 - (j : ℝ))) := by
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ keysKernel a (p.1 - (i : ℝ))) :=
      (contDiff_one_keysKernel a).comp (contDiff_fst.sub contDiff_const)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ keysKernel a (p.2 - (j : ℝ))) :=
      (contDiff_one_keysKernel a).comp (contDiff_snd.sub contDiff_const)
    simpa only [keysKernel2D_def] using contDiff_const.mul (h1.mul h2)
  have hx₀ : p₀.1 ∈ Ioo ((⌊p₀.1⌋ : ℝ) - 1) ((⌊p₀.1⌋ : ℝ) + 2) :=
    ⟨by linarith [Int.floor_le p₀.1], by linarith [Int.lt_floor_add_one p₀.1]⟩
  have hy₀ : p₀.2 ∈ Ioo ((⌊p₀.2⌋ : ℝ) - 1) ((⌊p₀.2⌋ : ℝ) + 2) :=
    ⟨by linarith [Int.floor_le p₀.2], by linarith [Int.lt_floor_add_one p₀.2]⟩
  have hnhds : Ioo ((⌊p₀.1⌋ : ℝ) - 1) ((⌊p₀.1⌋ : ℝ) + 2) ×ˢ
      Ioo ((⌊p₀.2⌋ : ℝ) - 1) ((⌊p₀.2⌋ : ℝ) + 2) ∈ 𝓝 p₀ :=
    prod_mem_nhds (Ioo_mem_nhds hx₀.1 hx₀.2) (Ioo_mem_nhds hy₀.1 hy₀.2)
  refine hC1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with p hp
  exact bicubicConv2D_eq_sum_of_subset a I
    (floor_stencil_subset_of_mem_Ioo hp.1) (floor_stencil_subset_of_mem_Ioo hp.2)

/-- **Global continuity of `bicubicConv2D`**: for every $a \in \mathbb{R}$ and every
$I : \mathbb{Z} \to \mathbb{Z} \to \mathbb{R}$, the 2D bicubic interpolant is continuous on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_bicubicConv2D (a : ℝ) (I : ℤ → ℤ → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ bicubicConv2D a I p.1 p.2) :=
  (contDiff_one_bicubicConv2D a I).continuous

/-- **Uniform 2D Lebesgue stability bound at $a = -1/2$**: if
$|I(\lfloor x \rfloor + m, \lfloor y \rfloor + n)| \le M$ on the active $4 \times 4$ stencil
$m, n \in \{-1, 0, 1, 2\}$, then $|\mathrm{bicubicConv2D}(-1/2, I, x, y)| \le \frac{25}{16} M$. -/
theorem abs_bicubicConv2D_neg_half_le {I : ℤ → ℤ → ℝ} {M : ℝ} (x y : ℝ)
    (hM : ∀ m ∈ Finset.Icc (-1 : ℤ) 2, ∀ n ∈ Finset.Icc (-1 : ℤ) 2,
      |I (⌊x⌋ + m) (⌊y⌋ + n)| ≤ M) :
    |bicubicConv2D (-1 / 2) I x y| ≤ (25 / 16) * M := by
  rw [bicubicConv2D_eq_cubicConv1D]
  have h1 : ∀ m ∈ Finset.Icc (-1 : ℤ) 2,
      |cubicConv1D (-1 / 2) (I (⌊x⌋ + m)) y| ≤ (5 / 4) * M :=
    fun m hm ↦ abs_cubicConv1D_neg_half_le y (hM m hm)
  calc
    |cubicConv1D (-1 / 2) (fun i ↦ cubicConv1D (-1 / 2) (I i) y) x|
      ≤ (5 / 4) * ((5 / 4) * M) := abs_cubicConv1D_neg_half_le x h1
    _ = (25 / 16) * M := by ring

/-! ### 6. Concrete Positive and Negative Sharpness Witnesses -/

/-- **Positive witness (quadratic reproduction at $a = -1/2$)**: `cubicConv1D (-1/2)` evaluates
$k \mapsto k^2$ at $x = 1/2$ to $1/4$. -/
theorem cubicConv1D_sq_neg_half_half_witness :
    cubicConv1D (-1 / 2) (fun k ↦ (k : ℝ) ^ 2) (1 / 2) = 1 / 4 := by
  have h := cubicConv1D_quadratic_neg_half 0 0 1 (1 / 2)
  simpa only [zero_add, zero_mul, one_mul] using h.trans (by norm_num)

/-- **Negative witness (failure of quadratic reproduction at $a = 0$)**: at $x = 1/2$,
`cubicConv1D 0` evaluates $k \mapsto k^2$ to $1/2 \ne (1/2)^2$. -/
theorem cubicConv1D_sq_zero_half_ne_witness :
    cubicConv1D 0 (fun k ↦ (k : ℝ) ^ 2) (1 / 2) = 1 / 2 ∧
      cubicConv1D 0 (fun k ↦ (k : ℝ) ^ 2) (1 / 2) ≠ (1 / 2 : ℝ) ^ 2 := by
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have hval : cubicConv1D 0 (fun k ↦ (k : ℝ) ^ 2) (1 / 2) = 1 / 2 := by
    rw [cubicConv1D_def, hfl]
    have hsum : (∑ m ∈ Finset.Icc (-1 : ℤ) 2,
        ((0 + m : ℤ) : ℝ) ^ 2 * keysKernel 0 (1 / 2 - (0 + m : ℤ))) =
        ∑ m ∈ Finset.Icc (-1 : ℤ) 2, ((m : ℝ) ^ 2) * keysKernel 0 ((1 / 2 : ℝ) - m) := by
      simp
    rw [hsum, sum_sq_mul_keysKernel_eq 0 (by norm_num)]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Negative witness (failure of linear reproduction at $a = 0$)**: at $x = 1/4$,
`cubicConv1D 0` evaluates $k \mapsto k$ to $5/32 \ne 1/4$. -/
theorem cubicConv1D_id_zero_quarter_ne_witness :
    cubicConv1D 0 (fun k ↦ (k : ℝ)) (1 / 4) = 5 / 32 ∧
      cubicConv1D 0 (fun k ↦ (k : ℝ)) (1 / 4) ≠ 1 / 4 := by
  have hfl : ⌊(1 / 4 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have hval : cubicConv1D 0 (fun k ↦ (k : ℝ)) (1 / 4) = 5 / 32 := by
    rw [cubicConv1D_def, hfl]
    have hsum : (∑ m ∈ Finset.Icc (-1 : ℤ) 2,
        ((0 + m : ℤ) : ℝ) * keysKernel 0 (1 / 4 - (0 + m : ℤ))) =
        ∑ m ∈ Finset.Icc (-1 : ℤ) 2, (m : ℝ) * keysKernel 0 ((1 / 4 : ℝ) - m) := by
      simp
    rw [hsum, sum_mul_keysKernel_eq 0 (by norm_num)]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Negative witness (failure of cubic reproduction even at $a = -1/2$)**: at $x = 1/4$,
`cubicConv1D (-1/2)` evaluates $k \mapsto k^3$ to $7/64 \ne (1/4)^3$. -/
theorem cubicConv1D_cube_neg_half_quarter_ne_witness :
    cubicConv1D (-1 / 2) (fun k ↦ (k : ℝ) ^ 3) (1 / 4) = 7 / 64 ∧
      cubicConv1D (-1 / 2) (fun k ↦ (k : ℝ) ^ 3) (1 / 4) ≠ (1 / 4 : ℝ) ^ 3 := by
  have hfl : ⌊(1 / 4 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have ht : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hval : cubicConv1D (-1 / 2) (fun k ↦ (k : ℝ) ^ 3) (1 / 4) = 7 / 64 := by
    rw [cubicConv1D_def, hfl, sum_Icc_neg_one_two]
    simp only [zero_add, keysKernel_sub_neg_one_of_mem_Icc (-1 / 2) ht,
      keysKernel_sub_zero_of_mem_Icc (-1 / 2) ht, keysKernel_sub_one_of_mem_Icc (-1 / 2) ht,
      keysKernel_sub_two_of_mem_Icc (-1 / 2) ht]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Non-$C^2$ witness at Keys's optimal parameter $a = -1/2$**: `keysKernel (-1/2)` is $C^1$
but not $C^2$ on $\mathbb{R}$. -/
theorem not_contDiff_two_keysKernel_neg_half_witness :
    ContDiff ℝ 1 (keysKernel (-1 / 2)) ∧ ¬ ContDiff ℝ 2 (keysKernel (-1 / 2)) :=
  ⟨contDiff_one_keysKernel (-1 / 2), not_contDiff_two_keysKernel (-1 / 2)⟩

/-- **Sharpness witness for the $25/16$ bicubic Lebesgue bound**: on the $\pm 1$-valued grid
$I(i, j) = s(i) s(j)$ where $s(k) = 1$ for $k \in \{0, 1\}$ and $s(k) = -1$ otherwise,
`bicubicConv2D (-1/2) I (1/2) (1/2) = 25/16`. -/
theorem bicubicConv2D_lebesgue_sharp_witness :
    let s : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = 1 then 1 else -1
    (∀ i j : ℤ, |s i * s j| ≤ 1) ∧
      bicubicConv2D (-1 / 2) (fun i j ↦ s i * s j) (1 / 2) (1 / 2) = 25 / 16 := by
  intro s
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [s, abs_mul]
    split_ifs <;> norm_num
  · rw [bicubicConv2D_mul]
    have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have h1d : cubicConv1D (-1 / 2) s (1 / 2) = 5 / 4 := by
      rw [cubicConv1D_def, hfl, sum_Icc_neg_one_two]
      simp only [zero_add, keysKernel_sub_neg_one_of_mem_Icc (-1 / 2) ht,
        keysKernel_sub_zero_of_mem_Icc (-1 / 2) ht, keysKernel_sub_one_of_mem_Icc (-1 / 2) ht,
        keysKernel_sub_two_of_mem_Icc (-1 / 2) ht, s]
      norm_num
    rw [h1d]
    norm_num

end CubicConvolution
