module

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Normalized $d$-Dimensional Quintic Wendland Smoothing Kernels

This module constructs and analyzes the normalized $d$-dimensional quintic ($C^2$) Wendland
smoothing kernel $W^{(d)}(\,\cdot\,; h)$ of cutoff radius $h > 0$ built from Wendland's radial
basis profile $\phi_{3,1}(u) = \frac{1}{20}\max(1 - u, 0)^4(4u + 1)$:

1. **Radial moment and polar normalization (`PaperLib.RadialBasis.wendlandSphNormConst`)**: exact
   rational evaluation of
   $\int_0^1 u^{d-1}(1 - u)^4(1 + 4u)\,du = \frac{120}{d(d+2)(d+3)(d+4)(d+5)}$, positivity of
   $\alpha_d(h) = \frac{(d+2)(d+3)(d+4)(d+5)}{120\,\omega_d\,h^d}$ for $h > 0$, and explicit closed
   forms $\alpha_1(h) = \frac{3}{2h}$, $\alpha_2(h) = \frac{7}{\pi h^2}$, and
   $\alpha_3(h) = \frac{21}{2\pi h^3}$.
2. **Normalized Wendland profile and radial mollifier instance
   (`PaperLib.RadialBasis.wendlandSphProfile`,
   `PaperLib.RadialBasis.isRadialMollifier_wendlandSphProfile`)**: polynomial representation on
   $[0, h]$, cutoff vanishing on $[h, \infty)$, polar integration against $(d-1)$-dimensional
   Hausdorff sphere measure (`TauCeti.integral_eq_integral_Ioi_setIntegral_sphere`,
   `TauCeti.euclideanHausdorffMeasure_sphere`), `IsRadialMollifier d h (wendlandSphProfile d h)`
   for every $d \ge 1$ and $h > 0$, and dimension-independence of `oneDimCompanion`.
3. **Global $C^2$ calculus, half-line $C^2$ derivative regularity, and scaling**:
   `ContDiff ℝ 2 (wendlandSphProfile d h)`, explicit first and second radial derivatives, strict
   negativity of the first derivative on $(0, h)$, `ContDiffOn ℝ 2 (deriv (wendlandSphProfile d h))
   (Set.Ici 0)`, and scale homogeneity $W^{(d)}(cr; ch) = c^{-d} W^{(d)}(r; h)$.

## Main declarations

* `PaperLib.RadialBasis.intervalIntegral_wendlandRadialMoment`: exact quintic radial moment
  identity.
* `PaperLib.RadialBasis.wendlandSphNormConst`, `PaperLib.RadialBasis.wendlandSphNormConst_pos`,
  `PaperLib.RadialBasis.wendlandSphNormConst_one`,
  `PaperLib.RadialBasis.wendlandSphNormConst_two`,
  `PaperLib.RadialBasis.wendlandSphNormConst_three`: polar normalization constant and $d = 1, 2, 3$
  values.
* `PaperLib.RadialBasis.wendlandSphProfile`, `PaperLib.RadialBasis.wendlandSphProfile_eq_of_Icc`,
  `PaperLib.RadialBasis.wendlandSphProfile_zero`, `PaperLib.RadialBasis.wendlandSphProfile_of_le`:
  normalized quintic Wendland radial profile.
* `PaperLib.RadialBasis.contDiff_wendlandSphProfile_two`,
  `PaperLib.RadialBasis.deriv_wendlandSphProfile`,
  `PaperLib.RadialBasis.deriv_deriv_wendlandSphProfile`,
  `PaperLib.RadialBasis.deriv_wendlandSphProfile_neg_of_Ioo`,
  `PaperLib.RadialBasis.contDiffOn_deriv_wendlandSphProfile_Ici`: $C^2$ regularity and radial
  derivatives.
* `PaperLib.RadialBasis.isRadialMollifier_wendlandSphProfile`,
  `PaperLib.RadialBasis.oneDimCompanion_wendlandSphProfile`,
  `PaperLib.RadialBasis.wendlandSphProfile_mul_scale`: `IsRadialMollifier` theorem,
  dimension-independent one-dimensional companion, and scale homogeneity.

## References

* Yu Fan, Xiaoliang Li, Shuoguo Zhang, Xiangyu Hu, Nikolaus A. Adams, *Analysis of the particle
  relaxation method for generating uniform particle distributions in smoothed particle
  hydrodynamics*, arXiv:2403.00623 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Measure Module Set Filter Metric
open scoped ENNReal Topology ContDiff

namespace PaperLib.RadialBasis

/-! ### 1. Quintic Wendland polynomial radial moment -/

/-- Exact polynomial Beta moment $\int_0^1 u^{d-1}(1 - u)^4(1 + 4u)\,du =
\frac{120}{d(d+2)(d+3)(d+4)(d+5)}$ for every integer $d \ge 1$. -/
theorem intervalIntegral_wendlandRadialMoment (d : ℕ) [NeZero d] :
    ∫ u in (0 : ℝ)..1, u ^ (d - 1) * (1 - u) ^ 4 * (1 + 4 * u) =
      120 / ((d : ℝ) * (d + 2) * (d + 3) * (d + 4) * (d + 5)) := by
  have hd_pos : 0 < d := NeZero.pos d
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  let F : ℝ → ℝ := fun u ↦
    u ^ (k + 1) / (k + 1 : ℝ) - 10 * u ^ (k + 3) / (k + 3 : ℝ) +
      20 * u ^ (k + 4) / (k + 4 : ℝ) - 15 * u ^ (k + 5) / (k + 5 : ℝ) +
      4 * u ^ (k + 6) / (k + 6 : ℝ)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (u ^ k * (1 - u) ^ 4 * (1 + 4 * u)) u := fun u _ ↦ by
    have h1 := (hasDerivAt_pow (k + 1) u).div_const (k + 1 : ℝ)
    have h2 := ((hasDerivAt_pow (k + 3) u).const_mul 10).div_const (k + 3 : ℝ)
    have h3 := ((hasDerivAt_pow (k + 4) u).const_mul 20).div_const (k + 4 : ℝ)
    have h4 := ((hasDerivAt_pow (k + 5) u).const_mul 15).div_const (k + 5 : ℝ)
    have h5 := ((hasDerivAt_pow (k + 6) u).const_mul 4).div_const (k + 6 : ℝ)
    convert (((h1.sub h2).add h3).sub h4).add h5 using 1
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk3 : (k + 3 : ℝ) ≠ 0 := by positivity
    have hk4 : (k + 4 : ℝ) ≠ 0 := by positivity
    have hk5 : (k + 5 : ℝ) ≠ 0 := by positivity
    have hk6 : (k + 6 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ k * (1 - u) ^ 4 * (1 + 4 * u)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ u ^ k * (1 - u) ^ 4 * (1 + 4 * u)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk3 : (k + 3 : ℝ) ≠ 0 := by positivity
  have hk4 : (k + 4 : ℝ) ≠ 0 := by positivity
  have hk5 : (k + 5 : ℝ) ≠ 0 := by positivity
  have hk6 : (k + 6 : ℝ) ≠ 0 := by positivity
  simp only [one_pow, zero_pow (by omega : k + 1 ≠ 0), zero_pow (by omega : k + 3 ≠ 0),
    zero_pow (by omega : k + 4 ≠ 0), zero_pow (by omega : k + 5 ≠ 0),
    zero_pow (by omega : k + 6 ≠ 0), mul_one, mul_zero, zero_div, add_zero, sub_zero]
  push_cast
  field_simp
  ring

/-! ### 2. Normalization constant and explicit values in dimensions $1, 2, 3$ -/

/-- Polar normalization constant $\alpha_d(h) = \frac{(d+2)(d+3)(d+4)(d+5)}{120\,\omega_d\,h^d}$
for the $d$-dimensional quintic Wendland smoothing kernel of cutoff radius $h$. -/
noncomputable def wendlandSphNormConst (d : ℕ) (h : ℝ) : ℝ :=
  ((d + 2 : ℝ) * (d + 3) * (d + 4) * (d + 5)) /
    (120 * (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * h ^ d)

/-- Definitional unfolding of `PaperLib.RadialBasis.wendlandSphNormConst`. -/
theorem wendlandSphNormConst_def (d : ℕ) (h : ℝ) :
    wendlandSphNormConst d h =
      ((d + 2 : ℝ) * (d + 3) * (d + 4) * (d + 5)) /
        (120 * (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          h ^ d) := by
  rfl

private lemma unitBall_volume_toReal_pos (d : ℕ) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
  ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne

/-- Strict positivity of `wendlandSphNormConst d h` for every $d \in \mathbb{N}$ and $h > 0$. -/
theorem wendlandSphNormConst_pos (d : ℕ) {h : ℝ} (hh : 0 < h) :
    0 < wendlandSphNormConst d h := by
  rw [wendlandSphNormConst]
  have hvol : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    unitBall_volume_toReal_pos d
  positivity

/-- Explicit normalization constant in dimension $1$: $\alpha_1(h) = \frac{3}{2h}$. -/
@[simp, grind =]
theorem wendlandSphNormConst_one (h : ℝ) :
    wendlandSphNormConst 1 h = 3 / (2 * h) := by
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = ENNReal.ofReal 2 := by
    simpa using InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)
      (0 : EuclideanSpace ℝ (Fin 1)) 1
  rw [wendlandSphNormConst, hball, ENNReal.toReal_ofReal (by norm_num)]
  norm_num
  rw [show (360 : ℝ) / (240 * h) = (120 * 3) / (120 * (2 * h)) by ring,
    mul_div_mul_left 3 (2 * h) (by norm_num)]

/-- Explicit normalization constant in dimension $2$: $\alpha_2(h) = \frac{7}{\pi h^2}$. -/
@[simp, grind =]
theorem wendlandSphNormConst_two (h : ℝ) :
    wendlandSphNormConst 2 h = 7 / (Real.pi * h ^ 2) := by
  rw [wendlandSphNormConst, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
  norm_num
  rw [show (840 : ℝ) / (120 * Real.pi * h ^ 2) = (120 * 7) / (120 * (Real.pi * h ^ 2)) by ring,
    mul_div_mul_left 7 (Real.pi * h ^ 2) (by norm_num)]

/-- Explicit normalization constant in dimension $3$: $\alpha_3(h) = \frac{21}{2\pi h^3}$. -/
@[simp, grind =]
theorem wendlandSphNormConst_three (h : ℝ) :
    wendlandSphNormConst 3 h = 21 / (2 * Real.pi * h ^ 3) := by
  rw [wendlandSphNormConst, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  rw [show (1680 : ℝ) / (120 * (Real.pi * 4 / 3) * h ^ 3) =
      (80 * 21) / (80 * (2 * Real.pi * h ^ 3)) by ring,
    mul_div_mul_left 21 (2 * Real.pi * h ^ 3) (by norm_num)]

/-! ### 3. Normalized quintic Wendland radial profile -/

/-- Normalized $d$-dimensional quintic Wendland smoothing kernel profile
$W^{(d)}(r; h) = \alpha_d(h) \cdot 20\,\phi_{3,1}(|r| / h)$. -/
noncomputable def wendlandSphProfile (d : ℕ) (h : ℝ) (r : ℝ) : ℝ :=
  wendlandSphNormConst d h * (20 * Wendland.wendlandPhi31 (|r| / h))

/-- Definitional unfolding of `PaperLib.RadialBasis.wendlandSphProfile`. -/
theorem wendlandSphProfile_def (d : ℕ) (h : ℝ) (r : ℝ) :
    wendlandSphProfile d h r =
      wendlandSphNormConst d h * (20 * Wendland.wendlandPhi31 (|r| / h)) := by
  rfl

/-- Evenness of `wendlandSphProfile d h`. -/
theorem wendlandSphProfile_even (d : ℕ) (h r : ℝ) :
    wendlandSphProfile d h (-r) = wendlandSphProfile d h r := by
  simp [wendlandSphProfile, abs_neg]

/-- Value of `wendlandSphProfile d h` at the origin: $W^{(d)}(0; h) = \alpha_d(h)$. -/
@[simp, grind =]
theorem wendlandSphProfile_zero (d : ℕ) (h : ℝ) :
    wendlandSphProfile d h 0 = wendlandSphNormConst d h := by
  simp [wendlandSphProfile]

/-- Polynomial representation of `wendlandSphProfile d h r` on $[0, h]$ for $h > 0$. -/
theorem wendlandSphProfile_eq_of_Icc (d : ℕ) {h r : ℝ} (hh : 0 < h) (hr : r ∈ Set.Icc 0 h) :
    wendlandSphProfile d h r =
      wendlandSphNormConst d h * (1 - r / h) ^ 4 * (1 + 4 * (r / h)) := by
  have hle : r / h ≤ 1 := (div_le_one hh).mpr hr.2
  rw [wendlandSphProfile, abs_of_nonneg hr.1, Wendland.wendlandPhi31_eq,
    max_eq_left (sub_nonneg.mpr hle)]
  ring

/-- Compact cutoff: `wendlandSphProfile d h r = 0` for $h > 0$ and $r \ge h$. -/
theorem wendlandSphProfile_of_le (d : ℕ) {h r : ℝ} (hh : 0 < h) (hr : h ≤ r) :
    wendlandSphProfile d h r = 0 := by
  have h1 : 1 ≤ |r| / h := (one_le_div hh).mpr (hr.trans (le_abs_self r))
  rw [wendlandSphProfile, Wendland.wendlandPhi31_of_one_le h1, mul_zero, mul_zero]

/-! ### 4. Global $C^2$ regularity, radial derivatives, and half-line smoothness -/

private lemma wendlandSphProfile_eq_comp_abs (d : ℕ) {h : ℝ} (hh : 0 < h) (r : ℝ) :
    wendlandSphProfile d h r =
      (20 * wendlandSphNormConst d h) * Wendland.wendlandPhi31 |r / h| := by
  rw [wendlandSphProfile, abs_div, abs_of_pos hh]
  ring

/-- Global $C^2(\mathbb{R})$ regularity of `wendlandSphProfile d h` for $h > 0$. -/
theorem contDiff_wendlandSphProfile_two (d : ℕ) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ 2 (wendlandSphProfile d h) := by
  have hfun : wendlandSphProfile d h =
      fun r : ℝ ↦ (20 * wendlandSphNormConst d h) *
        (fun u : ℝ ↦ Wendland.wendlandPhi31 |u|) (r / h) :=
    funext (wendlandSphProfile_eq_comp_abs d hh)
  rw [hfun]
  exact contDiff_const.mul (Wendland.contDiff_wendlandPhi31_abs.comp (contDiff_id.div_const h))

private lemma hasDerivAt_cutoff_one {P P' F F' : ℝ → ℝ}
    (hP : ∀ u, HasDerivAt P (P' u) u) (hP1 : P 1 = 0) (hP'1 : P' 1 = 0)
    (hFle : ∀ u ≤ 1, F u = P u) (hFge : ∀ u ≥ 1, F u = 0)
    (hF'le : ∀ u ≤ 1, F' u = P' u) (hF'ge : ∀ u ≥ 1, F' u = 0) (u : ℝ) :
    HasDerivAt F (F' u) u := by
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · rw [hF'le u hlt.le]
    refine (hP u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact hFle s hs.le
  · rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · have hp : HasDerivWithinAt P (F' 1) (Set.Iic 1) 1 := by
        rw [hF'le 1 le_rfl]
        exact (hP 1).hasDerivWithinAt
      exact hp.congr (fun s hs ↦ hFle s hs) (by rw [hFle 1 le_rfl])
    · have hz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (F' 1) (Set.Ici 1) 1 := by
        rw [hF'le 1 le_rfl, hP'1]
        exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt
      exact hz.congr (fun s hs ↦ hFge s hs) (by rw [hFle 1 le_rfl, hP1])
  · rw [hF'ge u hgt.le]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact hFge s hs.le

private def wendlandHalfDeriv1 (u : ℝ) : ℝ :=
  -u * max (1 - u) 0 ^ 3

private def wendlandHalfDeriv2 (u : ℝ) : ℝ :=
  max (1 - u) 0 ^ 2 * (4 * u - 1)

private def wendlandHalfDeriv3 (u : ℝ) : ℝ :=
  6 * max (1 - u) 0 * (1 - 2 * u)

private lemma hasDerivAt_wendlandPhi31_half (u : ℝ) :
    HasDerivAt Wendland.wendlandPhi31 (wendlandHalfDeriv1 u) u := by
  refine hasDerivAt_cutoff_one
    (P := fun s ↦ (1 / 20 : ℝ) * (1 - s) ^ 4 * (4 * s + 1))
    (P' := fun s ↦ -s * (1 - s) ^ 3)
    (fun s ↦ by
      convert ((((hasDerivAt_id' s).const_sub 1).pow 4).const_mul (1 / 20 : ℝ)).mul
        (((hasDerivAt_id' s).const_mul 4).add_const 1) using 1
      norm_num; ring)
    (by norm_num) (by norm_num)
    (fun s hs ↦ by rw [Wendland.wendlandPhi31_eq, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ Wendland.wendlandPhi31_of_one_le hs)
    (fun s hs ↦ by simp [wendlandHalfDeriv1, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by simp [wendlandHalfDeriv1, max_eq_right (sub_nonpos.mpr hs)]) u

private lemma hasDerivAt_wendlandHalfDeriv1 (u : ℝ) :
    HasDerivAt wendlandHalfDeriv1 (wendlandHalfDeriv2 u) u := by
  refine hasDerivAt_cutoff_one
    (P := fun s ↦ -s * (1 - s) ^ 3)
    (P' := fun s ↦ (1 - s) ^ 2 * (4 * s - 1))
    (fun s ↦ by
      convert (hasDerivAt_id' s).neg.mul (((hasDerivAt_id' s).const_sub 1).pow 3) using 1
      norm_num; ring)
    (by norm_num) (by norm_num)
    (fun s hs ↦ by simp [wendlandHalfDeriv1, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by simp [wendlandHalfDeriv1, max_eq_right (sub_nonpos.mpr hs)])
    (fun s hs ↦ by simp [wendlandHalfDeriv2, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by simp [wendlandHalfDeriv2, max_eq_right (sub_nonpos.mpr hs)]) u

private lemma hasDerivAt_wendlandHalfDeriv2 (u : ℝ) :
    HasDerivAt wendlandHalfDeriv2 (wendlandHalfDeriv3 u) u := by
  refine hasDerivAt_cutoff_one
    (P := fun s ↦ (1 - s) ^ 2 * (4 * s - 1))
    (P' := fun s ↦ 6 * (1 - s) * (1 - 2 * s))
    (fun s ↦ by
      convert (((hasDerivAt_id' s).const_sub 1).pow 2).mul
        (((hasDerivAt_id' s).const_mul 4).sub_const 1) using 1
      norm_num; ring)
    (by norm_num) (by norm_num)
    (fun s hs ↦ by simp [wendlandHalfDeriv2, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by simp [wendlandHalfDeriv2, max_eq_right (sub_nonpos.mpr hs)])
    (fun s hs ↦ by simp [wendlandHalfDeriv3, max_eq_left (sub_nonneg.mpr hs)])
    (fun s hs ↦ by simp [wendlandHalfDeriv3, max_eq_right (sub_nonpos.mpr hs)]) u

private lemma contDiff_wendlandHalfDeriv1 : ContDiff ℝ 2 wendlandHalfDeriv1 := by
  have hd1 : Differentiable ℝ wendlandHalfDeriv1 :=
    fun u ↦ (hasDerivAt_wendlandHalfDeriv1 u).differentiableAt
  have heq1 : deriv wendlandHalfDeriv1 = wendlandHalfDeriv2 :=
    funext fun u ↦ (hasDerivAt_wendlandHalfDeriv1 u).deriv
  have hd2 : Differentiable ℝ wendlandHalfDeriv2 :=
    fun u ↦ (hasDerivAt_wendlandHalfDeriv2 u).differentiableAt
  have heq2 : deriv wendlandHalfDeriv2 = wendlandHalfDeriv3 :=
    funext fun u ↦ (hasDerivAt_wendlandHalfDeriv2 u).deriv
  have hc3 : Continuous wendlandHalfDeriv3 := by
    unfold wendlandHalfDeriv3
    fun_prop
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hd1, by simp, ?_⟩
  rw [heq1, contDiff_one_iff_deriv, heq2]
  exact ⟨hd2, hc3⟩

private lemma deriv_wendlandPhi31_abs (u : ℝ) :
    deriv (fun s : ℝ ↦ Wendland.wendlandPhi31 |s|) u = -u * max (1 - |u|) 0 ^ 3 := by
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have hd : HasDerivAt (fun s : ℝ ↦ Wendland.wendlandPhi31 |s|) (wendlandHalfDeriv1 u) u := by
      refine (hasDerivAt_wendlandPhi31_half u).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with s hs
      rw [abs_of_pos hs]
    rw [hd.deriv, wendlandHalfDeriv1, abs_of_pos hu]
  · have hd0 : HasDerivWithinAt (fun s : ℝ ↦ Wendland.wendlandPhi31 |s|)
        (deriv (fun s : ℝ ↦ Wendland.wendlandPhi31 |s|) 0) (Set.Ici 0) 0 :=
      ((Wendland.contDiff_wendlandPhi31_abs.differentiable (by norm_num))
        0).hasDerivAt.hasDerivWithinAt
    have hr : HasDerivWithinAt (fun s : ℝ ↦ Wendland.wendlandPhi31 |s|) 0 (Set.Ici 0) 0 := by
      have hp : HasDerivWithinAt Wendland.wendlandPhi31 0 (Set.Ici 0) 0 := by
        simpa [wendlandHalfDeriv1] using (hasDerivAt_wendlandPhi31_half 0).hasDerivWithinAt
      exact hp.congr (fun s hs ↦ by rw [abs_of_nonneg hs]) (by simp)
    rw [(hd0.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hr.derivWithin (uniqueDiffWithinAt_Ici 0))]
    simp
  · have hc := ((hasDerivAt_wendlandPhi31_half (-u)).comp u (hasDerivAt_neg u)).deriv
    have heq : (Wendland.wendlandPhi31 ∘ Neg.neg) =ᶠ[𝓝 u]
        fun s : ℝ ↦ Wendland.wendlandPhi31 |s| := by
      filter_upwards [Iio_mem_nhds hu] with s hs
      simp [abs_of_neg hs]
    rw [← heq.deriv_eq, hc, wendlandHalfDeriv1, abs_of_neg hu]
    ring

private lemma differentiable_deriv_wendlandPhi31_abs :
    Differentiable ℝ (deriv fun r : ℝ ↦ Wendland.wendlandPhi31 |r|) := by
  have hc2 : ContDiff ℝ (1 + 1) (fun r : ℝ ↦ Wendland.wendlandPhi31 |r|) :=
    Wendland.contDiff_wendlandPhi31_abs
  exact ((contDiff_succ_iff_deriv.mp hc2).2.2).differentiable one_ne_zero

private lemma deriv_deriv_wendlandPhi31_abs (u : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Wendland.wendlandPhi31 |s|)) u =
      max (1 - |u|) 0 ^ 2 * (4 * |u| - 1) := by
  have hfun : deriv (fun s : ℝ ↦ Wendland.wendlandPhi31 |s|) =
      fun s ↦ -s * max (1 - |s|) 0 ^ 3 :=
    funext deriv_wendlandPhi31_abs
  rw [hfun]
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have hd : HasDerivAt (fun s : ℝ ↦ -s * max (1 - |s|) 0 ^ 3) (wendlandHalfDeriv2 u) u := by
      refine (hasDerivAt_wendlandHalfDeriv1 u).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with s hs
      simp [wendlandHalfDeriv1, abs_of_pos hs]
    rw [hd.deriv, wendlandHalfDeriv2, abs_of_pos hu]
  · have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ -s * max (1 - |s|) 0 ^ 3) 0 := by
      rw [← hfun]
      exact differentiable_deriv_wendlandPhi31_abs 0
    have hdr : HasDerivWithinAt (fun s : ℝ ↦ -s * max (1 - |s|) 0 ^ 3)
        (deriv (fun s : ℝ ↦ -s * max (1 - |s|) 0 ^ 3) 0) (Set.Ici 0) 0 :=
      hd1.hasDerivAt.hasDerivWithinAt
    have hr : HasDerivWithinAt (fun s : ℝ ↦ -s * max (1 - |s|) 0 ^ 3) (-1) (Set.Ici 0) 0 := by
      have hp : HasDerivWithinAt wendlandHalfDeriv1 (-1) (Set.Ici 0) 0 := by
        simpa [wendlandHalfDeriv2] using (hasDerivAt_wendlandHalfDeriv1 0).hasDerivWithinAt
      exact hp.congr (fun s hs ↦ by simp [wendlandHalfDeriv1, abs_of_nonneg hs])
        (by simp [wendlandHalfDeriv1])
    rw [(hdr.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hr.derivWithin (uniqueDiffWithinAt_Ici 0))]
    norm_num
  · have hc := (((hasDerivAt_wendlandHalfDeriv1 (-u)).comp u (hasDerivAt_neg u)).neg).deriv
    have heq : (fun s : ℝ ↦ -wendlandHalfDeriv1 (-s)) =ᶠ[𝓝 u]
        fun s : ℝ ↦ -s * max (1 - |s|) 0 ^ 3 := by
      filter_upwards [Iio_mem_nhds hu] with s hs
      simp [wendlandHalfDeriv1, abs_of_neg hs]
    rw [← heq.deriv_eq]
    change deriv (-(wendlandHalfDeriv1 ∘ Neg.neg)) u = _
    rw [hc, wendlandHalfDeriv2, abs_of_neg hu]
    ring

/-- Explicit first radial derivative of `wendlandSphProfile d h` on $\mathbb{R}$ for $h > 0$. -/
theorem deriv_wendlandSphProfile (d : ℕ) {h : ℝ} (hh : 0 < h) (r : ℝ) :
    deriv (wendlandSphProfile d h) r =
      -(20 * wendlandSphNormConst d h / h ^ 2) * r * max (1 - |r| / h) 0 ^ 3 := by
  have hfun : wendlandSphProfile d h =
      fun s : ℝ ↦ (20 * wendlandSphNormConst d h) *
        (fun u : ℝ ↦ Wendland.wendlandPhi31 |u|) (s / h) :=
    funext (wendlandSphProfile_eq_comp_abs d hh)
  have hd_abs : DifferentiableAt ℝ (fun u : ℝ ↦ Wendland.wendlandPhi31 |u|) (r / h) :=
    (Wendland.contDiff_wendlandPhi31_abs.differentiable (by norm_num)) (r / h)
  have hchain := ((hd_abs.hasDerivAt.comp r ((hasDerivAt_id' r).div_const h)).const_mul
    (20 * wendlandSphNormConst d h)).deriv
  rw [hfun]
  change deriv ((20 * wendlandSphNormConst d h) •
    ((fun u : ℝ ↦ Wendland.wendlandPhi31 |u|) ∘ fun s : ℝ ↦ s / h)) r = _
  rw [show ((20 * wendlandSphNormConst d h) •
    ((fun u : ℝ ↦ Wendland.wendlandPhi31 |u|) ∘ fun s : ℝ ↦ s / h)) =
    fun s : ℝ ↦ 20 * wendlandSphNormConst d h *
      ((fun u : ℝ ↦ Wendland.wendlandPhi31 |u|) ∘ fun t : ℝ ↦ t / h) s from rfl,
    hchain, deriv_wendlandPhi31_abs, abs_div, abs_of_pos hh]
  field_simp [hh.ne']

/-- Explicit second radial derivative of `wendlandSphProfile d h` on $\mathbb{R}$ for $h > 0$. -/
theorem deriv_deriv_wendlandSphProfile (d : ℕ) {h : ℝ} (hh : 0 < h) (r : ℝ) :
    deriv (deriv (wendlandSphProfile d h)) r =
      (20 * wendlandSphNormConst d h / h ^ 2) * max (1 - |r| / h) 0 ^ 2 *
        (4 * (|r| / h) - 1) := by
  have hd1_eq : deriv (wendlandSphProfile d h) = fun s : ℝ ↦
      (20 * wendlandSphNormConst d h / h) *
        ((deriv fun u : ℝ ↦ Wendland.wendlandPhi31 |u|) ∘ fun t : ℝ ↦ t / h) s := by
    ext s
    rw [Function.comp_apply, deriv_wendlandSphProfile d hh s, deriv_wendlandPhi31_abs, abs_div,
      abs_of_pos hh]
    field_simp [hh.ne']
  have hd2_abs : DifferentiableAt ℝ (deriv fun u : ℝ ↦ Wendland.wendlandPhi31 |u|) (r / h) :=
    differentiable_deriv_wendlandPhi31_abs (r / h)
  have hchain := ((hd2_abs.hasDerivAt.comp r ((hasDerivAt_id' r).div_const h)).const_mul
    (20 * wendlandSphNormConst d h / h)).deriv
  rw [hd1_eq, hchain, deriv_deriv_wendlandPhi31_abs, abs_div, abs_of_pos hh]
  field_simp [hh.ne']

/-- Strict negativity of `deriv (wendlandSphProfile d h)` on the open interval $(0, h)$. -/
theorem deriv_wendlandSphProfile_neg_of_Ioo (d : ℕ) {h r : ℝ} (hh : 0 < h)
    (hr : r ∈ Set.Ioo 0 h) :
    deriv (wendlandSphProfile d h) r < 0 := by
  rw [deriv_wendlandSphProfile d hh r, abs_of_pos hr.1]
  have hlt : 0 < 1 - r / h := sub_pos.mpr ((div_lt_one hh).mpr hr.2)
  have hmax : max (1 - r / h) 0 = 1 - r / h := max_eq_left hlt.le
  have hc : 0 < wendlandSphNormConst d h := wendlandSphNormConst_pos d hh
  have hr1 : 0 < r := hr.1
  rw [hmax]
  have hprod : 0 < (20 * wendlandSphNormConst d h / h ^ 2) * r * (1 - r / h) ^ 3 := by positivity
  linarith

/-- On the half-line $[0, \infty)$, the first radial derivative of `wendlandSphProfile d h` is
$C^2$. -/
theorem contDiffOn_deriv_wendlandSphProfile_Ici (d : ℕ) {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ 2 (deriv (wendlandSphProfile d h)) (Set.Ici 0) := by
  have hg : ContDiff ℝ 2
      (fun r : ℝ ↦ (20 * wendlandSphNormConst d h / h) * wendlandHalfDeriv1 (r / h)) :=
    contDiff_const.mul (contDiff_wendlandHalfDeriv1.comp (contDiff_id.div_const h))
  refine hg.contDiffOn.congr fun r hr ↦ ?_
  rw [deriv_wendlandSphProfile d hh r, abs_of_nonneg hr, wendlandHalfDeriv1]
  field_simp [hh.ne']

/-! ### 5. Radial mollifier theorem, dimension-independent 1D companion, and scaling -/

/-- For every dimension $d \ge 1$ and cutoff radius $h > 0$, `wendlandSphProfile d h` is a
$d$-dimensional compactly supported $C^1$ radial mollifier. -/
theorem isRadialMollifier_wendlandSphProfile (d : ℕ) [NeZero d] {h : ℝ} (hh : 0 < h) :
    IsRadialMollifier d h (wendlandSphProfile d h) where
  cutoff_pos := hh
  even := wendlandSphProfile_even d h
  contDiff := (contDiff_wendlandSphProfile_two d hh).of_le one_le_two
  pos_of_lt := by
    intro r hr0 hrh
    rw [wendlandSphProfile_eq_of_Icc d hh ⟨hr0, hrh.le⟩]
    have hc : 0 < wendlandSphNormConst d h := wendlandSphNormConst_pos d hh
    have h1 : 0 < 1 - r / h := sub_pos.mpr ((div_lt_one hh).mpr hrh)
    have h2 : 0 < 1 + 4 * (r / h) := by positivity
    positivity
  eq_zero_of_le := fun hr ↦ wendlandSphProfile_of_le d hh hr
  antitoneOn_nonneg := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (contDiff_wendlandSphProfile_two d hh).continuous.continuousOn
      ((contDiff_wendlandSphProfile_two d hh).differentiable (by norm_num)).differentiableOn
      fun r hr ↦ ?_
    have hr0 : 0 ≤ r := interior_subset hr
    rw [deriv_wendlandSphProfile d hh r]
    have hc : 0 ≤ wendlandSphNormConst d h := (wendlandSphNormConst_pos d hh).le
    have hmax : 0 ≤ max (1 - |r| / h) 0 := le_max_right _ _
    have hprod : 0 ≤ (20 * wendlandSphNormConst d h / h ^ 2) * r * max (1 - |r| / h) 0 ^ 3 := by
      positivity
    linarith
  integral_euclidean_eq_one := by
    let E := EuclideanSpace ℝ (Fin d)
    have hd_pos : 0 < d := NeZero.pos d
    have hfinrank : finrank ℝ E = d := finrank_euclideanSpace_fin
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (hfinrank ▸ hd_pos)
    have hf_cont : Continuous (fun x : E ↦ wendlandSphProfile d h ‖x‖) :=
      (contDiff_wendlandSphProfile_two d hh).continuous.comp continuous_norm
    have hf_supp : HasCompactSupport (fun x : E ↦ wendlandSphProfile d h ‖x‖) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E) h) fun x hx ↦ ?_
      have hgt : h < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
      exact wendlandSphProfile_of_le d hh hgt.le
    have hf_int : Integrable (fun x : E ↦ wendlandSphProfile d h ‖x‖) :=
      hf_cont.integrable_of_hasCompactSupport hf_supp
    rw [TauCeti.integral_eq_integral_Ioi_setIntegral_sphere (0 : E) hf_int]
    let volUnit : ℝ := (volume (ball (0 : E) 1)).toReal
    have hω_pos : 0 < volUnit := unitBall_volume_toReal_pos d
    have hsphere : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫ y in sphere (0 : E) r, wendlandSphProfile d h ‖y‖ ∂μHE[finrank ℝ E - 1]) =
          (d : ℝ) * volUnit * r ^ (d - 1) * wendlandSphProfile d h r := by
      intro r hr
      have hcongr : ∫ y in sphere (0 : E) r, wendlandSphProfile d h ‖y‖ ∂μHE[finrank ℝ E - 1] =
          ∫ _ in sphere (0 : E) r, wendlandSphProfile d h r ∂μHE[finrank ℝ E - 1] :=
        setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
          rw [mem_sphere_zero_iff_norm.mp hy]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def,
        TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hr, hfinrank, ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.ofReal_pow hr.le,
        ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rw [setIntegral_congr_fun measurableSet_Ioi hsphere]
    have hind : ∀ r ∈ Set.Ioi (0 : ℝ),
        (d : ℝ) * volUnit * r ^ (d - 1) * wendlandSphProfile d h r =
          (Set.Ioc (0 : ℝ) h).indicator
            (fun s ↦ (d : ℝ) * volUnit * s ^ (d - 1) * wendlandSphProfile d h s) r := by
      intro r hr
      by_cases hrh : r ≤ h
      · rw [indicator_of_mem (Set.mem_Ioc.mpr ⟨hr, hrh⟩)]
      · rw [indicator_of_notMem (fun hm ↦ hrh (Set.mem_Ioc.mp hm).2),
          wendlandSphProfile_of_le d hh (le_of_not_ge hrh), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      show Set.Ioc 0 h ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 h from inter_eq_left.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hh.le]
    have hsub := intervalIntegral.integral_comp_mul_right
      (fun r : ℝ ↦ (d : ℝ) * volUnit * r ^ (d - 1) * wendlandSphProfile d h r) hh.ne'
      (a := 0) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hsub
    have hmul : ∫ r in (0 : ℝ)..h, (d : ℝ) * volUnit * r ^ (d - 1) * wendlandSphProfile d h r =
        h * ∫ u in (0 : ℝ)..1,
          (d : ℝ) * volUnit * (u * h) ^ (d - 1) * wendlandSphProfile d h (u * h) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    rw [hmul]
    have hpoly : ∫ u in (0 : ℝ)..1,
        (d : ℝ) * volUnit * (u * h) ^ (d - 1) * wendlandSphProfile d h (u * h) =
        ∫ u in (0 : ℝ)..1, ((d : ℝ) * volUnit * h ^ (d - 1) * wendlandSphNormConst d h) *
          (u ^ (d - 1) * (1 - u) ^ 4 * (1 + 4 * u)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have huh : u * h ∈ Set.Icc 0 h := ⟨mul_nonneg hu.1 hh.le, mul_le_of_le_one_left hh.le hu.2⟩
      rw [wendlandSphProfile_eq_of_Icc d hh huh, mul_div_cancel_right₀ u hh.ne', mul_pow]
      ring
    rw [hpoly, intervalIntegral.integral_const_mul, intervalIntegral_wendlandRadialMoment d,
      wendlandSphNormConst_def]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hpow : h * h ^ (d - 1) = h ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))]
    change h * (((d : ℝ) * volUnit * h ^ (d - 1) *
        (((d + 2 : ℝ) * (d + 3) * (d + 4) * (d + 5)) / (120 * volUnit * h ^ d))) *
        (120 / ((d : ℝ) * (d + 2) * (d + 3) * (d + 4) * (d + 5)))) = 1
    have hrewrite : h * (((d : ℝ) * volUnit * h ^ (d - 1) *
        (((d + 2 : ℝ) * (d + 3) * (d + 4) * (d + 5)) / (120 * volUnit * h ^ d))) *
        (120 / ((d : ℝ) * (d + 2) * (d + 3) * (d + 4) * (d + 5)))) =
        ((d : ℝ) * volUnit * (h * h ^ (d - 1)) *
        (((d + 2 : ℝ) * (d + 3) * (d + 4) * (d + 5)) / (120 * volUnit * h ^ d))) *
        (120 / ((d : ℝ) * (d + 2) * (d + 3) * (d + 4) * (d + 5))) := by ring
    rw [hrewrite, hpow]
    have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (d : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (d : ℝ) + 4 ≠ 0 := by positivity
    have h5 : (d : ℝ) + 5 ≠ 0 := by positivity
    have hhd : h ^ d ≠ 0 := pow_ne_zero d hh.ne'
    field_simp [hd_ne, hω_pos.ne', hhd, h2, h3, h4, h5]

private lemma intervalIntegral_wendlandSphProfile_one {h : ℝ} (hh : 0 < h) :
    ∫ t in (-h)..h, wendlandSphProfile 1 h t = 1 := by
  have hcont : Continuous (wendlandSphProfile 1 h) :=
    (contDiff_wendlandSphProfile_two 1 hh).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-h) 0) (hcont.intervalIntegrable 0 h)]
  have hneg : ∫ t in (-h)..(0 : ℝ), wendlandSphProfile 1 h t =
      ∫ t in (0 : ℝ)..h, wendlandSphProfile 1 h t := by
    have hc := intervalIntegral.integral_comp_neg (f := wendlandSphProfile 1 h) (a := 0) (b := h)
    simpa only [neg_zero, wendlandSphProfile_even 1 h] using hc.symm
  rw [hneg]
  have hsub := intervalIntegral.integral_comp_mul_right (wendlandSphProfile 1 h) hh.ne'
    (a := 0) (b := 1)
  simp only [zero_mul, one_mul, smul_eq_mul] at hsub
  have hmul : ∫ t in (0 : ℝ)..h, wendlandSphProfile 1 h t =
      h * ∫ u in (0 : ℝ)..1, wendlandSphProfile 1 h (u * h) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  have hcongr : ∫ u in (0 : ℝ)..1, wendlandSphProfile 1 h (u * h) =
      wendlandSphNormConst 1 h * ∫ u in (0 : ℝ)..1, u ^ (1 - 1) * (1 - u) ^ 4 * (1 + 4 * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have huh : u * h ∈ Set.Icc 0 h := ⟨mul_nonneg hu.1 hh.le, mul_le_of_le_one_left hh.le hu.2⟩
    rw [wendlandSphProfile_eq_of_Icc 1 hh huh, mul_div_cancel_right₀ u hh.ne']
    simp [mul_assoc]
  rw [hmul, hcongr, intervalIntegral_wendlandRadialMoment 1, wendlandSphNormConst_one]
  norm_num
  field_simp [hh.ne']
  ring

/-- For every dimension $d \ge 1$ and cutoff $h > 0$, the one-dimensional normalized companion of
`wendlandSphProfile d h` coincides with `wendlandSphProfile 1 h`. -/
theorem oneDimCompanion_wendlandSphProfile (d : ℕ) [NeZero d] {h : ℝ} (hh : 0 < h) (r : ℝ) :
    oneDimCompanion h (wendlandSphProfile d h) r = wendlandSphProfile 1 h r := by
  have hmoll : IsRadialMollifier d h (wendlandSphProfile d h) :=
    isRadialMollifier_wendlandSphProfile d hh
  have hden_ne : (∫ t in (-h)..h, wendlandSphProfile d h t) ≠ 0 :=
    (@intervalIntegral_pos d h (wendlandSphProfile d h) hmoll).ne'
  have hc1 : wendlandSphNormConst 1 h ≠ 0 := (wendlandSphNormConst_pos 1 hh).ne'
  have hratio : ∀ s : ℝ, wendlandSphProfile d h s =
      (wendlandSphNormConst d h / wendlandSphNormConst 1 h) * wendlandSphProfile 1 h s := by
    intro s
    rw [wendlandSphProfile, wendlandSphProfile]
    field_simp [hc1]
  have hint : ∫ t in (-h)..h, wendlandSphProfile d h t =
      wendlandSphNormConst d h / wendlandSphNormConst 1 h := by
    simp_rw [hratio]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_wendlandSphProfile_one hh, mul_one]
  rw [oneDimCompanion_def, hratio r, ← hint, mul_div_cancel_left₀ _ hden_ne]

/-- Scale homogeneity $\alpha_d(ch) = c^{-d}\,\alpha_d(h)$ of the Wendland normalization constant
for $c > 0$ and $h > 0$. -/
theorem wendlandSphNormConst_mul_scale (d : ℕ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    wendlandSphNormConst d (c * h) = c⁻¹ ^ d * wendlandSphNormConst d h := by
  have hvol : (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≠ 0 :=
    (unitBall_volume_toReal_pos d).ne'
  have hcd : c ^ d ≠ 0 := pow_ne_zero d hc.ne'
  have hhd : h ^ d ≠ 0 := pow_ne_zero d hh.ne'
  rw [wendlandSphNormConst, wendlandSphNormConst, mul_pow, inv_pow]
  field_simp [hvol, hcd, hhd]

/-- Scale homogeneity $W^{(d)}(cr; ch) = c^{-d} W^{(d)}(r; h)$ for $c > 0$ and $h > 0$. -/
theorem wendlandSphProfile_mul_scale (d : ℕ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (r : ℝ) :
    wendlandSphProfile d (c * h) (c * r) = c⁻¹ ^ d * wendlandSphProfile d h r := by
  rw [wendlandSphProfile, wendlandSphProfile, wendlandSphNormConst_mul_scale d hc hh,
    abs_mul, abs_of_pos hc, mul_div_mul_left |r| h hc.ne', mul_assoc]

end PaperLib.RadialBasis

end
