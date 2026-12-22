/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.LatticeFuglede.Basic
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing

import PaperLib.Analysis.Fourier.RadialBessel
import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fourier Transform, Zero Spheres, and McMahon Spacing for the Euclidean Unit Ball

Exact evaluation of the Fourier transform of the indicator of the Euclidean unit ball
$B_d = B(0, 1) \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`, $d \ge 2$), exact
characterization of its zero set as concentric spheres, McMahon arithmetic-progression asymptotics
for the zero radii, and separation consequences for exponentially orthogonal sets. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact Fourier transform of the unit ball**:
   For $d \ge 2$ and $\xi \neq 0$,
   $\widehat{\mathbf{1}_{B_d}}(\xi) = \|\xi\|^{-d/2} J_{d/2}(2\pi \|\xi\|)$,
   evaluated via the Bochner–Hankel radial Fourier formula `MeasureTheory.fourier_radial` and the
   raising derivative `Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one`. At $\xi = 0$ the
   transform equals $\mathrm{vol}(B_d)$, specializing in $d = 2$ to $\pi$ and
   $\|\xi\|^{-1} J_1(2\pi \|\xi\|)$.
2. **Zero spheres and McMahon progression**:
   Defining `MeasureTheory.unitBallFourierZeroRadius d n := j_{d/2, n} / (2π)`, the zero set of
   $\widehat{\mathbf{1}_{B_d}}$ equals the union of concentric spheres
   $\bigcup_{n \ge 1} S(0, r_{d, n})$, and for every $d \in \mathbb{N}$ the radii satisfy
   $r_{d, n} = A + \frac{1}{2} n + O(1 / n)$ with $r_{d, n + 1} - r_{d, n} \to \frac{1}{2}$.
3. **Exponentially orthogonal sets and concrete witnesses**:
   Any exponentially orthogonal set $\Lambda$ on $B_d$ ($d \ge 2$) realizes only pairwise
   distances in $\{r_{d, n} : n \ge 1\}$ and is `unitBallFourierZeroRadius d 1`-uniformly
   discrete. In $d = 2$, an equilateral triangle of side length `unitBallFourierZeroRadius 2 1`
   is exponentially orthogonal on the unit disk, whereas `{0, (r_{2, 1} / 2) • e₀}` fails to be
   orthogonal.

## Main definitions

* `MeasureTheory.unitBallFourierZeroRadius`: the $n$-th zero radius $j_{d/2, n} / (2\pi)$ of
  the Fourier transform of the $d$-dimensional Euclidean unit ball.

## Main results

* `MeasureTheory.fourier_indicator_unitBall_zero`,
  `MeasureTheory.fourier_indicator_unitBall_eq_besselJ`,
  `MeasureTheory.fourier_indicator_unitDisk_zero`,
  `MeasureTheory.fourier_indicator_unitDisk_eq_besselJ_one`: exact Fourier transform of the
  indicator of the $d$-dimensional unit ball and its $d = 2$ planar disk specialization.
* `MeasureTheory.unitBallFourierZeroRadius_zero`,
  `MeasureTheory.strictMono_unitBallFourierZeroRadius`,
  `MeasureTheory.unitBallFourierZeroRadius_nonneg`,
  `MeasureTheory.unitBallFourierZeroRadius_pos`,
  `MeasureTheory.tendsto_unitBallFourierZeroRadius_atTop`,
  `MeasureTheory.besselJ_two_pi_mul_unitBallFourierZeroRadius`,
  `MeasureTheory.unitBallFourierZeroRadius_two`: monotonicity, positivity, divergence, and zero
  equations for `MeasureTheory.unitBallFourierZeroRadius`.
* `MeasureTheory.fourier_indicator_unitBall_eq_zero_iff`,
  `MeasureTheory.setOf_fourier_indicator_unitBall_eq_zero`,
  `MeasureTheory.exists_unitBallFourierZeroRadius_sub_linear_le`,
  `MeasureTheory.exists_tendsto_unitBallFourierZeroRadius_sub_linear`,
  `MeasureTheory.tendsto_unitBallFourierZeroRadius_succ_sub`: concentric zero-sphere
  characterization and McMahon arithmetic-progression asymptotics.
* `MeasureTheory.IsExponentialOrthogonal.exists_dist_eq_unitBallFourierZeroRadius`,
  `MeasureTheory.IsExponentialOrthogonal.unitBallFourierZeroRadius_one_le_dist`,
  `MeasureTheory.IsExponentialOrthogonal.isUniformlyDiscreteWith_unitBall`,
  `MeasureTheory.isExponentialOrthogonal_unitBall_iff`: radial quantization and uniform
  discreteness for exponentially orthogonal sets on the unit ball.
* `MeasureTheory.exists_three_points_isExponentialOrthogonal_unitDisk`,
  `MeasureTheory.not_isExponentialOrthogonal_unitDisk_half_first_zero`: planar unit-disk
  positive and negative witnesses.

## References

* B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic
  problem*, J. Funct. Anal. **16** (1974), no. 1, 101–121, `doi:10.1016/0022-1236(74)90072-x`.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, New York, 2014, `doi:10.1007/978-1-4939-1194-3`, `ISBN 978-1-4939-1193-6`.
* N. Lev and M. Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  Acta Math. **228** (2022), no. 2, 385–420, `doi:10.4310/acta.2022.v228.n2.a3`.
* Mihail N. Kolountzakis, *Fuglede's conjecture on orthogonal bases of exponentials*,
  arXiv:2509.05782 (2025) (source licensed under CC BY 4.0).

## Tags

Fourier transform, Euclidean unit ball, Bessel functions, McMahon asymptotics, Fuglede conjecture
-/

public section
noncomputable section

open Filter Metric Set
open scoped FourierTransform Real Topology

namespace MeasureTheory

/-! ### 1. Exact Fourier transform of the Euclidean unit ball -/

section UnitBallTransform

private lemma continuous_besselJ_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) : Continuous (Real.besselJ ν) := by
  rw [show Real.besselJ ν = fun r : ℝ ↦ (r / 2) ^ ν * Real.besselJOrderReduced ν (r ^ 2) from
    funext (Real.besselJ_eq_rpow_mul_besselJOrderReduced ν)]
  exact ((Real.continuous_rpow_const hν).comp (continuous_id.div_const 2)).mul
    ((Real.contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2))

private lemma indicator_unitBall_eq_norm_comp (d : ℕ) :
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (Set.Iio (1 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) ‖x‖ := by
  ext x
  simp [Metric.mem_ball, dist_zero_right, Set.indicator]

private lemma hasDerivAt_radialBesselAntideriv {ν c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ c⁻¹ * t ^ (ν + 1) * Real.besselJ (ν + 1) (c * t))
      (r ^ (ν + 1) * Real.besselJ ν (c * r)) r := by
  let H : ℝ → ℝ := fun u ↦ u ^ (ν + 1) * Real.besselJ (ν + 1) u
  have hH : HasDerivAt H ((c * r) ^ (ν + 1) * Real.besselJ ν (c * r)) (c * r) :=
    Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one ν (mul_pos hc hr)
  have hmul : HasDerivAt (fun t : ℝ ↦ c * t) c r := by
    simpa using (hasDerivAt_id' r).const_mul c
  have hcomp : HasDerivAt (fun t : ℝ ↦ c ^ (-(ν + 2)) * H (c * t))
      (c ^ (-(ν + 2)) * (((c * r) ^ (ν + 1) * Real.besselJ ν (c * r)) * c)) r :=
    (hH.comp r hmul).const_mul _
  have hev : (fun t : ℝ ↦ c ^ (-(ν + 2)) * H (c * t)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ c⁻¹ * t ^ (ν + 1) * Real.besselJ (ν + 1) (c * t) := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    dsimp only [H]
    rw [Real.mul_rpow hc.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc,
      show -(ν + 2) + (ν + 1) = -1 by ring, Real.rpow_neg_one]
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [Real.mul_rpow hc.le hr.le]
  calc c ^ (-(ν + 2)) * ((c ^ (ν + 1) * r ^ (ν + 1)) * Real.besselJ ν (c * r) * c)
      = (c ^ (-(ν + 2)) * c ^ (ν + 1) * c) * r ^ (ν + 1) * Real.besselJ ν (c * r) := by ring
    _ = (c ^ (-1 : ℝ) * c) * r ^ (ν + 1) * Real.besselJ ν (c * r) := by
        rw [← Real.rpow_add hc, show -(ν + 2) + (ν + 1) = -1 by ring]
    _ = r ^ (ν + 1) * Real.besselJ ν (c * r) := by
        rw [Real.rpow_neg_one, inv_mul_cancel₀ hc.ne', one_mul]

/-- At the origin $\xi = 0$, the Fourier transform of the indicator of the unit ball equals its
Lebesgue volume. -/
theorem fourier_indicator_unitBall_zero (d : ℕ) :
    𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) 0 =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) : ℂ) := by
  rw [fourier_indicator_eq_fourierMeasure measurableSet_ball, fourierMeasure_zero,
    Measure.real_def, Measure.restrict_apply_univ, Measure.real_def]

/-- **Fourier transform of the Euclidean unit ball** ($d \ge 2$): for every nonzero frequency
$\xi \in \mathbb{R}^d$,
$$\widehat{\mathbf{1}_{B(0, 1)}}(\xi) = \|\xi\|^{-d/2} J_{d/2}(2\pi \|\xi\|).$$ -/
theorem fourier_indicator_unitBall_eq_besselJ {d : ℕ} (hd : 2 ≤ d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ((‖ξ‖ ^ (-(d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * ‖ξ‖) : ℝ) : ℂ) := by
  -- Step 1: reduce to a radial integral on `(0, 1)` via Bochner–Hankel.
  let g : ℝ → ℂ := (Set.Iio (1 : ℝ)).indicator (fun _ ↦ (1 : ℂ))
  have hg_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ)) :=
    (indicator_unitBall_eq_norm_comp d).symm
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) volume := by
    rw [hg_eq, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const (hs := measure_ball_lt_top.ne)
  rw [← hg_eq, fourier_radial hd hg_int hξ]
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hν_nn : 0 ≤ ((d : ℝ) - 2) / 2 := by linarith
  have hν1_pos : 0 < (d : ℝ) / 2 := by linarith
  have hc_pos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity [norm_pos_iff.mpr hξ]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let c : ℝ := 2 * Real.pi * ‖ξ‖
  let ν : ℝ := ((d : ℝ) - 2) / 2
  have hν1 : ν + 1 = (d : ℝ) / 2 := by dsimp only [ν]; ring
  let f : ℝ → ℝ := fun r ↦ r ^ ((d : ℝ) / 2) * Real.besselJ ν (c * r)
  have hint_eq :
      (∫ r in Set.Ioi (0 : ℝ),
        g r * (Real.besselJ (((d : ℝ) - 2) / 2) (2 * Real.pi * r * ‖ξ‖) : ℂ) *
          ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
      ((∫ r in (0 : ℝ)..1, f r : ℝ) : ℂ) := by
    have hrewrite :
        (fun r : ℝ ↦
          g r * (Real.besselJ (((d : ℝ) - 2) / 2) (2 * Real.pi * r * ‖ξ‖) : ℂ) *
            ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
        (Set.Iio (1 : ℝ)).indicator (fun r : ℝ ↦ (f r : ℂ)) := by
      ext r
      by_cases hr : r < 1
      · simp only [g, Set.indicator_of_mem (Set.mem_Iio.mpr hr), one_mul, f, ν, c]
        rw [show 2 * Real.pi * r * ‖ξ‖ = 2 * Real.pi * ‖ξ‖ * r by ring, ← Complex.ofReal_mul,
          mul_comm]
      · simp [g, Set.indicator_of_notMem (show r ∉ Set.Iio (1 : ℝ) from hr)]
    rw [hrewrite, setIntegral_indicator measurableSet_Iio,
      show Set.Ioi (0 : ℝ) ∩ Set.Iio (1 : ℝ) = Set.Ioo (0 : ℝ) 1 from rfl,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_ofReal
  -- Step 2: evaluate the interval integral by FTC using the Bessel raising derivative.
  let Φ : ℝ → ℝ := fun r ↦ c⁻¹ * r ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (c * r)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    ((continuous_const.mul (Real.continuous_rpow_const hν1_pos.le)).mul
      ((continuous_besselJ_of_nonneg hν1_pos.le).comp (continuous_const.mul continuous_id))
      ).continuousOn
  have hf_int : IntervalIntegrable f volume 0 1 :=
    ((Real.continuous_rpow_const hν1_pos.le).mul
      ((continuous_besselJ_of_nonneg hν_nn).comp (continuous_const.mul continuous_id))
      ).intervalIntegrable 0 1
  have hΦ_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (f r) r := fun r hr ↦ by
    simpa only [Φ, f, hν1] using hasDerivAt_radialBesselAntideriv (ν := ν) hc_pos hr.1
  have hftc : ∫ r in (0 : ℝ)..1, f r = Φ 1 - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont hΦ_deriv hf_int
  have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow hν1_pos.ne']
  have hΦ1 : Φ 1 = c⁻¹ * Real.besselJ ((d : ℝ) / 2) c := by simp [Φ]
  -- Step 3: simplify prefactors.
  rw [hint_eq, hftc, hΦ0, sub_zero, hΦ1, ← Complex.ofReal_mul]
  congr 1
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc (2 * Real.pi * ‖ξ‖ ^ (-(((d : ℝ) - 2) / 2))) *
        ((2 * Real.pi * ‖ξ‖)⁻¹ * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * ‖ξ‖))
      = ((2 * Real.pi) * (2 * Real.pi)⁻¹) * (‖ξ‖ ^ (-(((d : ℝ) - 2) / 2)) * ‖ξ‖⁻¹) *
          Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * ‖ξ‖) := by
        rw [mul_inv_rev]; ring
    _ = ‖ξ‖ ^ (-(d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * ‖ξ‖) := by
        rw [mul_inv_cancel₀ h2pi_ne, one_mul, ← Real.rpow_neg_one ‖ξ‖, ← Real.rpow_add hξ_pos,
          show -(((d : ℝ) - 2) / 2) + -1 = -(d : ℝ) / 2 by ring]

/-- At $\xi = 0$, the Fourier transform of the indicator of the planar unit disk equals $\pi$. -/
theorem fourier_indicator_unitDisk_zero :
    𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ))) 0 =
      (Real.pi : ℂ) := by
  rw [fourier_indicator_unitBall_zero 2, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have hG : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  rw [h2, hG, Real.rpow_one, div_one]

/-- **Fourier transform of the planar unit disk** ($d = 2$): for every nonzero frequency
$\xi \in \mathbb{R}^2$,
$$\widehat{\mathbf{1}_{B(0, 1)}}(\xi) = \|\xi\|^{-1} J_1(2\pi \|\xi\|).$$ -/
theorem fourier_indicator_unitDisk_eq_besselJ_one {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ((‖ξ‖⁻¹ * Real.besselJ 1 (2 * Real.pi * ‖ξ‖) : ℝ) : ℂ) := by
  rw [fourier_indicator_unitBall_eq_besselJ (d := 2) (by omega) hξ]
  have hneg1 : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [hneg1, h1, Real.rpow_neg_one]

end UnitBallTransform

/-! ### 2. Zero radii, concentric zero spheres, and McMahon progression -/

section ZeroSpheres

/-- The $n$-th zero radius $r_{d, n} = j_{d/2, n} / (2\pi)$ of the Fourier transform of the
$d$-dimensional Euclidean unit ball, anchored at $r_{d, 0} = 0$. -/
@[expose] def unitBallFourierZeroRadius (d n : ℕ) : ℝ :=
  Real.besselJOrderZero ((d : ℝ) / 2) n / (2 * Real.pi)

/-- Unfolding formula for `MeasureTheory.unitBallFourierZeroRadius`. -/
lemma unitBallFourierZeroRadius_def (d n : ℕ) :
    unitBallFourierZeroRadius d n = Real.besselJOrderZero ((d : ℝ) / 2) n / (2 * Real.pi) := rfl

/-- Anchor value `unitBallFourierZeroRadius d 0 = 0`. -/
@[simp, grind =]
theorem unitBallFourierZeroRadius_zero (d : ℕ) : unitBallFourierZeroRadius d 0 = 0 := by
  simp [unitBallFourierZeroRadius_def]

/-- Strict monotonicity of `n ↦ unitBallFourierZeroRadius d n` for every dimension `d : ℕ`. -/
theorem strictMono_unitBallFourierZeroRadius (d : ℕ) :
    StrictMono (unitBallFourierZeroRadius d) :=
  (Real.strictMono_besselJOrderZero (by linarith [Nat.cast_nonneg (α := ℝ) d])).div_const
    (by positivity)

/-- Nonnegativity of `unitBallFourierZeroRadius d n` for all `d, n : ℕ`. -/
theorem unitBallFourierZeroRadius_nonneg (d n : ℕ) : 0 ≤ unitBallFourierZeroRadius d n :=
  div_nonneg (Real.besselJOrderZero_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]) n)
    (by positivity)

/-- Strict positivity `0 < unitBallFourierZeroRadius d n` for all `d : ℕ` and `n ≥ 1`. -/
theorem unitBallFourierZeroRadius_pos (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 < unitBallFourierZeroRadius d n :=
  div_pos (Real.besselJOrderZero_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) hn) (by positivity)

/-- Divergence `lim_{n → ∞} unitBallFourierZeroRadius d n = ∞`. -/
theorem tendsto_unitBallFourierZeroRadius_atTop (d : ℕ) :
    Tendsto (unitBallFourierZeroRadius d) atTop atTop := by
  have hlim :=
    Real.tendsto_besselJOrderZero_atTop (ν := (d : ℝ) / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
  exact hlim.atTop_div_const (by positivity)

/-- Every radius `unitBallFourierZeroRadius d n` (`n ≥ 1`) satisfies
`J_{d/2}(2π * unitBallFourierZeroRadius d n) = 0`. -/
@[simp, grind =]
theorem besselJ_two_pi_mul_unitBallFourierZeroRadius (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Real.besselJ ((d : ℝ) / 2) (2 * Real.pi * unitBallFourierZeroRadius d n) = 0 := by
  rw [unitBallFourierZeroRadius_def, mul_div_cancel₀ _ (by positivity)]
  exact Real.besselJ_besselJOrderZero (by linarith [Nat.cast_nonneg (α := ℝ) d]) hn

/-- In dimension `d = 2`, `unitBallFourierZeroRadius 2 n = Real.besselJNatZero 1 n / (2π)`. -/
@[simp, grind =]
theorem unitBallFourierZeroRadius_two (n : ℕ) :
    unitBallFourierZeroRadius 2 n = Real.besselJNatZero 1 n / (2 * Real.pi) := by
  rw [unitBallFourierZeroRadius_def, show ((2 : ℕ) : ℝ) / 2 = ((1 : ℕ) : ℝ) by norm_num,
    Real.besselJOrderZero_natCast]

/-- **Exact zero characterization for the Fourier transform of the unit ball** ($d \ge 2$):
`𝓕 ((Metric.ball 0 1).indicator 1) ξ = 0` if and only if `‖ξ‖ = unitBallFourierZeroRadius d n`
for some `n ≥ 1`. -/
theorem fourier_indicator_unitBall_eq_zero_iff {d : ℕ} (hd : 2 ≤ d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ = 0 ↔
      ∃ n : ℕ, 1 ≤ n ∧ ‖ξ‖ = unitBallFourierZeroRadius d n := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [fourier_indicator_unitBall_zero, norm_zero]
    have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    constructor
    · intro h
      exact absurd (Complex.ofReal_eq_zero.mp h) hvol_pos.ne'
    · rintro ⟨n, hn, hr⟩
      exact absurd hr.symm (unitBallFourierZeroRadius_pos d hn).ne'
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hpow_ne : ‖ξ‖ ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hξ_pos _).ne'
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [fourier_indicator_unitBall_eq_besselJ hd hξ, Complex.ofReal_eq_zero, mul_eq_zero,
      or_iff_right hpow_ne,
      Real.besselJ_eq_zero_iff_exists_besselJOrderZero (by linarith [Nat.cast_nonneg (α := ℝ) d])
        (mul_pos h2pi_pos hξ_pos)]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    rw [unitBallFourierZeroRadius_def, eq_div_iff h2pi_pos.ne', mul_comm]

/-- **Concentric zero spheres of the unit ball Fourier transform** ($d \ge 2$): the zero set of
`𝓕 ((Metric.ball 0 1).indicator 1)` is the union of concentric spheres centered at `0` of radii
`unitBallFourierZeroRadius d n` (`n ≥ 1`). -/
theorem setOf_fourier_indicator_unitBall_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    {ξ : EuclideanSpace ℝ (Fin d) |
      𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ = 0} =
      ⋃ n ≥ 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (unitBallFourierZeroRadius d n) := by
  ext ξ
  simp only [Set.mem_ofPred_eq, fourier_indicator_unitBall_eq_zero_iff hd ξ, Set.mem_iUnion,
    Metric.mem_sphere, dist_zero_right, exists_prop]

/-- **McMahon first-order asymptotic estimate** for the unit ball Fourier zero radii:
for every `d : ℕ`, there exist `A : ℝ` and `C > 0` such that
`|unitBallFourierZeroRadius d n - (A + (1 / 2 : ℝ) * n)| ≤ C / n` for all `n ≥ 1`. -/
theorem exists_unitBallFourierZeroRadius_sub_linear_le (d : ℕ) :
    ∃ A : ℝ, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |unitBallFourierZeroRadius d n - (A + (1 / 2 : ℝ) * n)| ≤ C / n := by
  have hν : (-1 : ℝ) < (d : ℝ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨C₀, hC₀, hbd⟩ := Real.exists_abs_besselJOrderZero_sub_besselMcMahonApprox_le hν
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let A : ℝ := ((d : ℝ) / 4 - 1 / 4) / 2
  refine ⟨A, (C₀ + 1) / (2 * Real.pi), div_pos (by linarith) h2pi, fun n hn ↦ ?_⟩
  have hdiff : unitBallFourierZeroRadius d n - (A + (1 / 2 : ℝ) * n) =
      (Real.besselJOrderZero ((d : ℝ) / 2) n -
        Real.besselMcMahonApprox ((d : ℝ) / 2) n) / (2 * Real.pi) := by
    rw [unitBallFourierZeroRadius_def, Real.besselMcMahonApprox_def]
    dsimp only [A]
    field_simp [Real.pi_ne_zero]
    ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [hdiff, abs_div, abs_of_pos h2pi]
  calc |Real.besselJOrderZero ((d : ℝ) / 2) n -
          Real.besselMcMahonApprox ((d : ℝ) / 2) n| / (2 * Real.pi)
      ≤ (C₀ / n) / (2 * Real.pi) := div_le_div_of_nonneg_right (hbd n hn) h2pi.le
    _ ≤ ((C₀ + 1) / n) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hn_pos.le) h2pi.le
    _ = (C₀ + 1) / (2 * Real.pi) / n := by ring

/-- **McMahon asymptotic limit** for the unit ball Fourier zero radii:
there exists `A : ℝ` such that `unitBallFourierZeroRadius d n - (A + (1 / 2) * n) → 0`. -/
theorem exists_tendsto_unitBallFourierZeroRadius_sub_linear (d : ℕ) :
    ∃ A : ℝ,
      Tendsto (fun n : ℕ ↦ unitBallFourierZeroRadius d n - (A + (1 / 2 : ℝ) * n))
        atTop (𝓝 0) := by
  obtain ⟨A, C, _, hbd⟩ := exists_unitBallFourierZeroRadius_sub_linear_le d
  have hlim : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨A, squeeze_zero_norm' ?_ hlim⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs] using hbd n hn

/-- **Asymptotic progression spacing `1 / 2`** for consecutive unit ball Fourier zero radii:
`lim_{n → ∞} (unitBallFourierZeroRadius d (n + 1) - unitBallFourierZeroRadius d n) = 1 / 2`. -/
theorem tendsto_unitBallFourierZeroRadius_succ_sub (d : ℕ) :
    Tendsto (fun n : ℕ ↦ unitBallFourierZeroRadius d (n + 1) - unitBallFourierZeroRadius d n)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hν : (-1 : ℝ) < (d : ℝ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hlim := (Real.tendsto_besselJOrderZero_succ_sub_atTop hν).div_const (2 * Real.pi)
  rw [show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]] at hlim
  refine hlim.congr fun n ↦ ?_
  simp [unitBallFourierZeroRadius_def, sub_div]

end ZeroSpheres

/-! ### 3. Exponentially orthogonal sets on the unit ball and planar witnesses -/

section OrthogonalAndWitnesses

/-- **Exact radial quantization for orthogonal exponentials on the unit ball** ($d \ge 2$):
if `Λ` is exponentially orthogonal on `Metric.ball 0 1`, then the Euclidean distance between any
two distinct elements `l₁, l₂ ∈ Λ` equals `unitBallFourierZeroRadius d n` for some `n ≥ 1`. -/
theorem IsExponentialOrthogonal.exists_dist_eq_unitBallFourierZeroRadius
    {d : ℕ} (hd : 2 ≤ d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ)
    {l₁ l₂ : EuclideanSpace ℝ (Fin d)} (h₁ : l₁ ∈ Λ) (h₂ : l₂ ∈ Λ) (hne : l₁ ≠ l₂) :
    ∃ n : ℕ, 1 ≤ n ∧ dist l₁ l₂ = unitBallFourierZeroRadius d n := by
  have hzero := (isExponentialOrthogonal_iff_fourier_sub_eq_zero measurableSet_ball
    measure_ball_lt_top.ne).mp hΛ l₁ h₁ l₂ h₂ hne
  rw [dist_eq_norm]
  exact (fourier_indicator_unitBall_eq_zero_iff hd (l₁ - l₂)).mp hzero

/-- Distinct frequencies in an exponentially orthogonal set on `Metric.ball 0 1` ($d \ge 2$) are
separated by at least `unitBallFourierZeroRadius d 1`. -/
theorem IsExponentialOrthogonal.unitBallFourierZeroRadius_one_le_dist
    {d : ℕ} (hd : 2 ≤ d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ)
    {l₁ l₂ : EuclideanSpace ℝ (Fin d)} (h₁ : l₁ ∈ Λ) (h₂ : l₂ ∈ Λ) (hne : l₁ ≠ l₂) :
    unitBallFourierZeroRadius d 1 ≤ dist l₁ l₂ := by
  obtain ⟨n, hn, hdist⟩ := hΛ.exists_dist_eq_unitBallFourierZeroRadius hd h₁ h₂ hne
  exact hdist ▸ (strictMono_unitBallFourierZeroRadius d).monotone hn

/-- Every exponentially orthogonal set on `Metric.ball 0 1` ($d \ge 2$) is
`(unitBallFourierZeroRadius d 1)`-uniformly discrete. -/
theorem IsExponentialOrthogonal.isUniformlyDiscreteWith_unitBall
    {d : ℕ} (hd : 2 ≤ d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ) :
    Metric.IsUniformlyDiscreteWith (unitBallFourierZeroRadius d 1) Λ :=
  Metric.isUniformlyDiscreteWith_iff.mpr
    ⟨unitBallFourierZeroRadius_pos d le_rfl,
      fun _ h₁ _ h₂ hne ↦ hΛ.unitBallFourierZeroRadius_one_le_dist hd h₁ h₂ hne⟩

/-- Characterization of exponential orthogonality on `Metric.ball 0 1` ($d \ge 2$):
every pair of distinct frequencies lies at distance `unitBallFourierZeroRadius d n` for some
`n ≥ 1`. -/
theorem isExponentialOrthogonal_unitBall_iff {d : ℕ} (hd : 2 ≤ d)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ ↔
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ∃ n : ℕ, 1 ≤ n ∧ dist l₁ l₂ = unitBallFourierZeroRadius d n := by
  rw [isExponentialOrthogonal_iff_fourier_sub_eq_zero measurableSet_ball measure_ball_lt_top.ne]
  refine forall₅_congr fun l₁ _ l₂ _ _ ↦ ?_
  rw [fourier_indicator_unitBall_eq_zero_iff hd (l₁ - l₂), dist_eq_norm]

/-- **Three-point positive witness on the planar unit disk**: in `EuclideanSpace ℝ (Fin 2)`, the
three vertices of an equilateral triangle of side length `unitBallFourierZeroRadius 2 1` are
pairwise distinct and form an exponentially orthogonal set on `Metric.ball 0 1`. -/
theorem exists_three_points_isExponentialOrthogonal_unitDisk :
    ∃ (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      dist p₀ p₁ = unitBallFourierZeroRadius 2 1 ∧
      dist p₀ p₂ = unitBallFourierZeroRadius 2 1 ∧
      dist p₁ p₂ = unitBallFourierZeroRadius 2 1 ∧
      IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {p₀, p₁, p₂} := by
  let r : ℝ := unitBallFourierZeroRadius 2 1
  have hr : 0 < r := unitBallFourierZeroRadius_pos 2 le_rfl
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / 2, r * Real.sqrt 3 / 2]
  have hnorm_sq : ∀ (a b : ℝ), ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hd01 : dist p₀ p₁ = r := by
    rw [dist_zero_left]
    have hsq : ‖p₁‖ ^ 2 = r ^ 2 := by
      dsimp only [p₁]; rw [hnorm_sq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  have hd02 : dist p₀ p₂ = r := by
    rw [dist_zero_left]
    have hsq : ‖p₂‖ ^ 2 = r ^ 2 := by
      dsimp only [p₂]; rw [hnorm_sq]
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  have hd12 : dist p₁ p₂ = r := by
    rw [dist_eq_norm]
    have hdiff : p₁ - p₂ = WithLp.toLp 2 ![r - r / 2, 0 - r * Real.sqrt 3 / 2] := by
      ext i; fin_cases i <;> simp [p₁, p₂]
    have hsq : ‖p₁ - p₂‖ ^ 2 = r ^ 2 := by
      rw [hdiff, hnorm_sq]
      rw [show r - r / 2 = r / 2 by ring, zero_sub, neg_sq, div_pow, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  have hne01 : p₀ ≠ p₁ := dist_pos.mp (hd01 ▸ hr)
  have hne02 : p₀ ≠ p₂ := dist_pos.mp (hd02 ▸ hr)
  have hne12 : p₁ ≠ p₂ := dist_pos.mp (hd12 ▸ hr)
  refine ⟨p₀, p₁, p₂, hne01, hne02, hne12, hd01, hd02, hd12, ?_⟩
  rw [isExponentialOrthogonal_unitBall_iff (d := 2) (by omega)]
  intro a ha b hb hab
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨1, le_rfl, hd01⟩
  · exact ⟨1, le_rfl, hd02⟩
  · exact ⟨1, le_rfl, dist_comm p₀ p₁ ▸ hd01⟩
  · exact absurd rfl hab
  · exact ⟨1, le_rfl, hd12⟩
  · exact ⟨1, le_rfl, dist_comm p₀ p₂ ▸ hd02⟩
  · exact ⟨1, le_rfl, dist_comm p₁ p₂ ▸ hd12⟩
  · exact absurd rfl hab

/-- **Negative witness on the planar unit disk**: `{0, (r_{2, 1} / 2) • e₀}` is not exponentially
orthogonal on `Metric.ball 0 1`, since its two points are strictly closer than the first zero radius
`unitBallFourierZeroRadius 2 1`. -/
theorem not_isExponentialOrthogonal_unitDisk_half_first_zero :
    ¬ IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      {0, (unitBallFourierZeroRadius 2 1 / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
  intro h
  let r : ℝ := unitBallFourierZeroRadius 2 1
  have hr : 0 < r := unitBallFourierZeroRadius_pos 2 le_rfl
  let ξ : EuclideanSpace ℝ (Fin 2) := (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hnorm : ‖ξ‖ = r / 2 := by
    have h1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le, h1, mul_one]
  have hne : ξ ≠ 0 := norm_pos_iff.mp (hnorm ▸ half_pos hr)
  have hle := h.unitBallFourierZeroRadius_one_le_dist (d := 2) (by omega)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _) hne
  rw [dist_zero_right, hnorm] at hle
  linarith

end OrthogonalAndWitnesses

end MeasureTheory
