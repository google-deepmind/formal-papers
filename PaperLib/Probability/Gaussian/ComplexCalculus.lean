/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex Gaussian Integration by Parts and Poincaré Inequalities

This module develops `L²` Poincaré inequalities and complex Wirtinger integration by parts for
standard real product Gaussians and diagonal proper complex Gaussians
`properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ ((v i : ℝ) : ℂ))`:

1. **`L²` Real Gaussian Poincaré inequality** on `ι → ℝ` for `ContDiff ℝ 1` functions with
   square-integrable values and coordinate partial derivatives
   (`ProbabilityTheory.variance_le_sum_integral_fderiv_sq_pi_of_memLp`).
2. **Real-to-complex Gaussian pushforward equivalence** identifying centered diagonal
   `properComplexGaussianMeasure` laws (including the isotropic case `((v : ℝ) : ℂ) • 1`) with
   scaled pushforwards of `2 |ι|` independent standard real Gaussians
   (`ProbabilityTheory.properComplexGaussianMeasure_zero_diagonal_eq_map_pi`,
   `ProbabilityTheory.properComplexGaussianMeasure_zero_smul_one_eq_map_pi`).
3. **Complex Gaussian integration by parts** for Banach-space-valued real-differentiable
   functions against `TauCeti.conjWirtingerDeriv` and `TauCeti.wirtingerDeriv`
   (`ProbabilityTheory.integral_mul_eq_smul_integral_conjWirtingerDeriv_properComplex`,
   `ProbabilityTheory.integral_star_mul_eq_smul_integral_wirtingerDeriv_properComplex`).
4. **Complex Gaussian Poincaré inequalities** in Wirtinger form for complex- and real-valued
   `C¹` maps (`ProbabilityTheory.integral_norm_sub_integral_sq_le_properComplex`,
   `ProbabilityTheory.variance_le_properComplex`).

## Main declarations (in `ProbabilityTheory`)

* `variance_le_sum_integral_fderiv_sq_pi_of_memLp`
* `properComplexGaussianMeasure_zero_diagonal_eq_map_pi`
* `properComplexGaussianMeasure_zero_smul_one_eq_map_pi`
* `integral_mul_eq_smul_integral_conjWirtingerDeriv_properComplex`
* `integral_star_mul_eq_smul_integral_wirtingerDeriv_properComplex`
* `integral_mul_eq_mul_integral_conjWirtingerDeriv_properComplex`
* `integral_star_mul_eq_mul_integral_wirtingerDeriv_properComplex`
* `integral_norm_sub_integral_sq_le_properComplex`
* `variance_le_properComplex`

## References

* Hongru Li, Zeyan Zhuang, Zixin Wang, Hengtao He, Shenghui Song, et al., *Task-Oriented
  Precoding for Edge Inference over Large-Scale MIMO Systems*, arXiv:2607.17877 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. L² Real Gaussian Poincaré inequality via Hermite-cubic radial cutoff -/

section RealGaussianPoincare

private def hermiteCutoffScalar (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else if t ≤ 2 then 1 - 3 * (t - 1) ^ 2 + 2 * (t - 1) ^ 3 else 0

private def hermiteCutoffScalarDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then 6 * (t - 1) * (t - 2) else 0

private lemma hermiteCutoffScalar_nonneg (t : ℝ) : 0 ≤ hermiteCutoffScalar t := by
  unfold hermiteCutoffScalar
  split_ifs with h1 h2
  · norm_num
  · have hs : 0 ≤ t - 1 := sub_nonneg.mpr (le_of_not_ge h1)
    have hfac : 1 - 3 * (t - 1) ^ 2 + 2 * (t - 1) ^ 3 =
        (2 - t) ^ 2 * (1 + 2 * (t - 1)) := by ring
    rw [hfac]
    positivity
  · norm_num

private lemma hermiteCutoffScalar_le_one (t : ℝ) : hermiteCutoffScalar t ≤ 1 := by
  unfold hermiteCutoffScalar
  split_ifs with h1 h2
  · norm_num
  · have h2' : t - 1 ≤ 1 := by linarith
    have hfac : 1 - (1 - 3 * (t - 1) ^ 2 + 2 * (t - 1) ^ 3) =
        (t - 1) ^ 2 * (3 - 2 * (t - 1)) := by ring
    linarith [mul_nonneg (sq_nonneg (t - 1)) (by linarith : 0 ≤ 3 - 2 * (t - 1))]
  · norm_num

private lemma hermiteCutoffScalar_eq_one {t : ℝ} (ht : t ≤ 1) : hermiteCutoffScalar t = 1 := by
  unfold hermiteCutoffScalar
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma hermiteCutoffScalar_eq_zero {t : ℝ} (ht : 2 ≤ t) : hermiteCutoffScalar t = 0 := by
  unfold hermiteCutoffScalar
  split_ifs with h1 h2
  · linarith
  · have h : t = 2 := le_antisymm h2 ht
    subst h
    norm_num
  · rfl

private lemma abs_hermiteCutoffScalarDeriv_le (t : ℝ) :
    |hermiteCutoffScalarDeriv t| ≤ 3 / 2 := by
  unfold hermiteCutoffScalarDeriv
  split_ifs with h1 h2
  · norm_num
  · have hneg : 6 * (t - 1) * (t - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [abs_of_nonpos hneg]
    nlinarith [sq_nonneg (2 * t - 3)]
  · norm_num

private lemma continuous_hermiteCutoffScalarDeriv : Continuous hermiteCutoffScalarDeriv := by
  unfold hermiteCutoffScalarDeriv
  refine Continuous.if_le continuous_const
    (Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun x hx ↦ ?_)
    continuous_id continuous_const fun x hx ↦ ?_
  · rw [hx]; norm_num
  · rw [hx]; norm_num

private lemma isLittleO_sq_id_nhds_zero :
    (fun h : ℝ ↦ h ^ 2) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
  exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)

private lemma hasDerivAt_hermiteCutoffScalar (t : ℝ) :
    HasDerivAt hermiteCutoffScalar (hermiteCutoffScalarDeriv t) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hev : hermiteCutoffScalar =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht1] with y hy
      exact hermiteCutoffScalar_eq_one (le_of_lt hy)
    have hd : hermiteCutoffScalarDeriv t = 0 := by simp [hermiteCutoffScalarDeriv, ht1.le]
    rw [hd]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · have hd : hermiteCutoffScalarDeriv 1 = 0 := by simp [hermiteCutoffScalarDeriv]
    rw [hd, hasDerivAt_iff_isLittleO_nhds_zero]
    have hO : (fun h : ℝ ↦ hermiteCutoffScalar (1 + h) - hermiteCutoffScalar 1 -
        h • (0 : ℝ)) =O[𝓝 0] fun h : ℝ ↦ h ^ 2 := by
      refine Asymptotics.isBigO_iff.mpr ⟨5, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
      rw [hermiteCutoffScalar_eq_one le_rfl, smul_zero, sub_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_pow]
      unfold hermiteCutoffScalar
      split_ifs with h1 h2
      · simp only [sub_self, abs_zero]; positivity
      · have hpos : 0 < h := by linarith
        have hlt : h ≤ 1 := by linarith
        have heq : 1 - 3 * (1 + h - 1) ^ 2 + 2 * (1 + h - 1) ^ 3 - 1 =
            (-3 + 2 * h) * h ^ 2 := by ring
        rw [heq, abs_mul, abs_pow, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith)
          (sq_nonneg h)
      · exfalso; linarith [abs_lt.mp hh]
    exact hO.trans_isLittleO isLittleO_sq_id_nhds_zero
  · rcases lt_trichotomy t 2 with ht2 | rfl | ht2
    · have hev : hermiteCutoffScalar =ᶠ[𝓝 t]
          fun y ↦ 1 - 3 * (y - 1) ^ 2 + 2 * (y - 1) ^ 3 := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨ht1, ht2⟩)] with y hy
        have h1 : ¬ y ≤ 1 := not_le.mpr hy.1
        have h2 : y ≤ 2 := hy.2.le
        simp [hermiteCutoffScalar, h1, h2]
      have hd : hermiteCutoffScalarDeriv t = 6 * (t - 1) * (t - 2) := by
        simp [hermiteCutoffScalarDeriv, not_le.mpr ht1, ht2.le]
      rw [hd]
      have hpoly : HasDerivAt (fun y : ℝ ↦ 1 - 3 * (y - 1) ^ 2 + 2 * (y - 1) ^ 3)
          (6 * (t - 1) * (t - 2)) t := by
        have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 t := (hasDerivAt_id t).sub_const 1
        convert ((hasDerivAt_const t (1 : ℝ)).sub ((hsub.pow 2).const_mul 3)).add
          ((hsub.pow 3).const_mul 2) using 1
        ring
      exact hpoly.congr_of_eventuallyEq hev
    · have hd : hermiteCutoffScalarDeriv 2 = 0 := by norm_num [hermiteCutoffScalarDeriv]
      rw [hd, hasDerivAt_iff_isLittleO_nhds_zero]
      have hO : (fun h : ℝ ↦ hermiteCutoffScalar (2 + h) - hermiteCutoffScalar 2 -
          h • (0 : ℝ)) =O[𝓝 0] fun h : ℝ ↦ h ^ 2 := by
        refine Asymptotics.isBigO_iff.mpr ⟨5, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
        rw [hermiteCutoffScalar_eq_zero le_rfl, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_pow]
        unfold hermiteCutoffScalar
        split_ifs with h1 h2
        · exfalso; linarith [abs_lt.mp hh]
        · have hle : h ≤ 0 := by linarith
          have heq : 1 - 3 * (2 + h - 1) ^ 2 + 2 * (2 + h - 1) ^ 3 =
              (3 + 2 * h) * h ^ 2 := by ring
          rw [heq, abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_right
            (by rw [abs_le]; constructor <;> linarith [abs_lt.mp hh]) (sq_nonneg _)
        · simp only [abs_zero]; positivity
      exact hO.trans_isLittleO isLittleO_sq_id_nhds_zero
    · have hev : hermiteCutoffScalar =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht2] with y hy
        exact hermiteCutoffScalar_eq_zero hy.le
      have hd : hermiteCutoffScalarDeriv t = 0 := by
        simp [hermiteCutoffScalarDeriv, not_le.mpr (by linarith : (1 : ℝ) < t), not_le.mpr ht2]
      rw [hd]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_hermiteCutoffScalar : ContDiff ℝ 1 hermiteCutoffScalar := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun t ↦ (hasDerivAt_hermiteCutoffScalar t).differentiableAt, ?_⟩
  have hfd : fderiv ℝ hermiteCutoffScalar =
      fun t ↦ hermiteCutoffScalarDeriv t • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    ext
    simp [(hasDerivAt_hermiteCutoffScalar t).hasFDerivAt.fderiv]
  rw [hfd]
  exact continuous_hermiteCutoffScalarDeriv.smul continuous_const

private def radialHermiteCutoff {ι : Type*} [Fintype ι] (R : ℝ) (x : ι → ℝ) : ℝ :=
  hermiteCutoffScalar ((∑ i, x i ^ 2) / R ^ 2)

private lemma contDiff_radialHermiteCutoff {ι : Type*} [Fintype ι] (R : ℝ) :
    ContDiff ℝ 1 (radialHermiteCutoff (ι := ι) R) := by
  unfold radialHermiteCutoff
  have hsq : ContDiff ℝ 1 (fun x : ι → ℝ ↦ (∑ i, x i ^ 2) / R ^ 2) :=
    (ContDiff.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.pow 2)).div_const
      (R ^ 2)
  exact contDiff_hermiteCutoffScalar.comp hsq

private lemma radialHermiteCutoff_nonneg {ι : Type*} [Fintype ι] (R : ℝ) (x : ι → ℝ) :
    0 ≤ radialHermiteCutoff R x :=
  hermiteCutoffScalar_nonneg _

private lemma radialHermiteCutoff_le_one {ι : Type*} [Fintype ι] (R : ℝ) (x : ι → ℝ) :
    radialHermiteCutoff R x ≤ 1 :=
  hermiteCutoffScalar_le_one _

private lemma radialHermiteCutoff_eq_one {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    {x : ι → ℝ} (hx : ∑ i, x i ^ 2 ≤ R ^ 2) : radialHermiteCutoff R x = 1 := by
  apply hermiteCutoffScalar_eq_one
  rw [div_le_one (sq_pos_of_pos hR)]
  exact hx

private lemma radialHermiteCutoff_eq_zero {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    {x : ι → ℝ} (hx : 2 * R ^ 2 ≤ ∑ i, x i ^ 2) : radialHermiteCutoff R x = 0 := by
  apply hermiteCutoffScalar_eq_zero
  rw [le_div_iff₀ (sq_pos_of_pos hR)]
  exact hx

private lemma fderiv_radialHermiteCutoff_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} (_hR : 0 < R) (x : ι → ℝ) (i : ι) :
    fderiv ℝ (radialHermiteCutoff R) x (Pi.single i 1) =
      hermiteCutoffScalarDeriv ((∑ j, x j ^ 2) / R ^ 2) * (2 * x i / R ^ 2) := by
  let q : (ι → ℝ) → ℝ := fun y ↦ (R ^ 2)⁻¹ * ∑ j, y j ^ 2
  have hq : HasFDerivAt q (∑ j, (2 * x j / R ^ 2) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
    have hsum : HasFDerivAt (fun y : ι → ℝ ↦ ∑ j : ι, y j ^ 2) (∑ j : ι, (2 * x j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
      refine HasFDerivAt.fun_sum (u := Finset.univ)
        (A := fun (j : ι) (y : ι → ℝ) ↦ y j ^ 2) fun j _ ↦ ?_
      simpa [mul_comm, two_mul] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt).pow 2
    convert hsum.const_smul (R ^ 2)⁻¹ using 1
    ext v
    simp [Finset.mul_sum, div_eq_inv_mul, mul_comm, mul_left_comm]
  have hcomp := (hasDerivAt_hermiteCutoffScalar (q x)).comp_hasFDerivAt x hq
  have hfn : hermiteCutoffScalar ∘ q = radialHermiteCutoff R := by
    ext y
    simp [radialHermiteCutoff, q, div_eq_inv_mul]
  rw [hfn] at hcomp
  rw [hcomp.fderiv]
  simp [q, Pi.single_apply, div_eq_inv_mul, mul_comm]

private lemma abs_fderiv_radialHermiteCutoff_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} (hR : 0 < R) (x : ι → ℝ) (i : ι) :
    |fderiv ℝ (radialHermiteCutoff R) x (Pi.single i 1)| ≤ 5 / R := by
  rw [fderiv_radialHermiteCutoff_single hR]
  by_cases h2 : (∑ j, x j ^ 2) / R ^ 2 ≤ 2
  · have hxi2 : x i ^ 2 ≤ 2 * R ^ 2 := by
      have hle : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      exact hle.trans ((div_le_iff₀ (sq_pos_of_pos hR)).mp h2)
    have hxi : |x i| ≤ Real.sqrt 2 * R := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs,
        show Real.sqrt 2 * R = Real.sqrt (2 * R ^ 2) from by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hR.le]]
      exact Real.sqrt_le_sqrt hxi2
    have hfac : |2 * x i / R ^ 2| ≤ 2 * Real.sqrt 2 / R := by
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hR),
        div_le_div_iff₀ (sq_pos_of_pos hR) hR]
      calc 2 * |x i| * R ≤ 2 * (Real.sqrt 2 * R) * R := by gcongr
        _ = 2 * Real.sqrt 2 * R ^ 2 := by ring
    have hroot : Real.sqrt 2 < 5 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_mul]
    calc |hermiteCutoffScalarDeriv ((∑ j, x j ^ 2) / R ^ 2)| * |2 * x i / R ^ 2|
        ≤ (3 / 2) * (2 * Real.sqrt 2 / R) :=
          mul_le_mul (abs_hermiteCutoffScalarDeriv_le _) hfac (abs_nonneg _) (by positivity)
      _ = 3 * Real.sqrt 2 / R := by ring
      _ ≤ 5 / R := by gcongr; linarith
  · have h0 : hermiteCutoffScalarDeriv ((∑ j, x j ^ 2) / R ^ 2) = 0 := by
      have h1 : ¬ (∑ j, x j ^ 2) / R ^ 2 ≤ 1 := fun h ↦ h2 (h.trans (by norm_num))
      simp [hermiteCutoffScalarDeriv, h1, h2]
    rw [h0, zero_mul, abs_zero]
    positivity

private lemma radialHermiteCutoff_eventuallyEq_zero_of_norm_gt {ι : Type*} [Fintype ι]
    {R : ℝ} (hR : 0 < R) {x : ι → ℝ} (hx : Real.sqrt 2 * R < ‖x‖) :
    radialHermiteCutoff R =ᶠ[𝓝 x] 0 := by
  have hx2 : 2 * R ^ 2 < ∑ j, x j ^ 2 := by
    have hnonempty : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hx0 : ‖x‖ = 0 := by
        simp [Pi.norm_def, hempty]
      linarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hR.le]
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hnonempty fun j ↦ ‖x j‖₊
    have hnorm : ‖x‖ = |x j| := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup hnonempty]
      exact congrArg NNReal.toReal hj
    have hj2 : 2 * R ^ 2 < x j ^ 2 := by
      have hpos : 0 ≤ Real.sqrt 2 * R := by positivity
      have hxabs : Real.sqrt 2 * R < |x j| := hnorm ▸ hx
      have hsq := sq_lt_sq' (by linarith) hxabs
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
      exact hsq
    exact hj2.trans_le (Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j))
  have hcont : Continuous (fun y : ι → ℝ ↦ ∑ j, y j ^ 2) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hx2] with y hy
  exact radialHermiteCutoff_eq_zero hR hy.le

private lemma radialHermiteCutoff_eventuallyEq_one_of_lt {ι : Type*} [Fintype ι]
    {R : ℝ} (hR : 0 < R) {x : ι → ℝ} (hx : ∑ j, x j ^ 2 < R ^ 2) :
    radialHermiteCutoff R =ᶠ[𝓝 x] 1 := by
  have hcont : Continuous (fun y : ι → ℝ ↦ ∑ j, y j ^ 2) := by fun_prop
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hx] with y hy
  exact radialHermiteCutoff_eq_one hR hy.le

/-- **L² Real Gaussian Poincaré inequality** on `ι → ℝ` for `C¹` functions with square-integrable
values and coordinate partial derivatives under `Measure.pi fun _ : ι ↦ gaussianReal 0 1`. -/
theorem variance_le_sum_integral_fderiv_sq_pi_of_memLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfm : MemLp f 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hdm : ∀ i, MemLp (fun x ↦ fderiv ℝ f x (Pi.single i 1)) 2
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    variance f (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ∑ i, ∫ x, fderiv ℝ f x (Pi.single i 1) ^ 2
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let fₙ (n : ℕ) (x : ι → ℝ) : ℝ := radialHermiteCutoff ((n : ℝ) + 1) x * f x
  have hR (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfₙ_smooth (n : ℕ) : ContDiff ℝ 1 (fₙ n) :=
    (contDiff_radialHermiteCutoff ((n : ℝ) + 1)).mul hf
  have hcompact_ball (n : ℕ) : IsCompact (Metric.closedBall (0 : ι → ℝ)
      (Real.sqrt 2 * ((n : ℝ) + 1))) := isCompact_closedBall _ _
  have hfₙ_bdd (n : ℕ) : ∃ A, ∀ x, |fₙ n x| ≤ A := by
    obtain ⟨A, hA⟩ := (hcompact_ball n).exists_bound_of_continuousOn
      (hfₙ_smooth n).continuous.continuousOn
    refine ⟨max A 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : ι → ℝ) (Real.sqrt 2 * ((n : ℝ) + 1))
    · exact (by simpa using hA x hx : |fₙ n x| ≤ A).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hev := radialHermiteCutoff_eventuallyEq_zero_of_norm_gt (hR n) hx
      simp [fₙ, hev.eq_of_nhds]
  have hdfₙ_bdd (n : ℕ) : ∃ B, ∀ x i, |fderiv ℝ (fₙ n) x (Pi.single i 1)| ≤ B := by
    let df_i (i : ι) (x : ι → ℝ) : ℝ := fderiv ℝ (fₙ n) x (Pi.single i 1)
    have hdf_cont (i : ι) : Continuous (df_i i) :=
      ((hfₙ_smooth n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    let Bᵢ (i : ι) : ℝ := Classical.choose
      ((hcompact_ball n).exists_bound_of_continuousOn (f := df_i i) (hdf_cont i).continuousOn)
    have hBᵢ (i : ι) : ∀ x ∈ Metric.closedBall (0 : ι → ℝ) (Real.sqrt 2 * ((n : ℝ) + 1)),
        ‖df_i i x‖ ≤ Bᵢ i :=
      Classical.choose_spec
        ((hcompact_ball n).exists_bound_of_continuousOn (f := df_i i) (hdf_cont i).continuousOn)
    refine ⟨∑ j : ι, max (Bᵢ j) 0, fun x i ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : ι → ℝ) (Real.sqrt 2 * ((n : ℝ) + 1))
    · exact ((by simpa [df_i] using hBᵢ i x hx : |fderiv ℝ (fₙ n) x (Pi.single i 1)| ≤ Bᵢ i).trans
        (le_max_left _ _)).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_right (Bᵢ j) 0) (Finset.mem_univ i))
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hev : fₙ n =ᶠ[𝓝 x] 0 := by
        filter_upwards [radialHermiteCutoff_eventuallyEq_zero_of_norm_gt (hR n) hx] with y hy
        simp [fₙ, hy]
      rw [hev.fderiv_eq]
      simpa using Finset.sum_nonneg fun j _ ↦ le_max_right (Bᵢ j) 0
  have hpoincare (n : ℕ) : variance (fₙ n) μ ≤
      ∑ i, ∫ x, fderiv ℝ (fₙ n) x (Pi.single i 1) ^ 2 ∂μ :=
    TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi
      (hfₙ_smooth n) (hfₙ_bdd n) (hdfₙ_bdd n)
  have hfₙ_mem (n : ℕ) : MemLp (fₙ n) 2 μ := by
    refine hfm.mono (hfₙ_smooth n).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (radialHermiteCutoff_nonneg _ _)]; exact radialHermiteCutoff_le_one _ _)
  have hlim_ev (x : ι → ℝ) : ∀ᶠ n : ℕ in atTop, fₙ n x = f x := by
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ j, x j ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsq : ∑ j, x j ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (hn.trans (Nat.le_succ n))
      nlinarith
    simp [fₙ, radialHermiteCutoff_eq_one (hR n) hsq]
  have hmean : Tendsto (fun n ↦ ∫ x, fₙ n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun n ↦ (hfₙ_smooth n).continuous.aestronglyMeasurable)
      (hfm.integrable one_le_two).norm (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
        ((hlim_ev x).mono fun n hn ↦ hn.symm))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (radialHermiteCutoff_nonneg _ _)]; exact radialHermiteCutoff_le_one _ _)
  have hsq : Tendsto (fun n ↦ ∫ x, fₙ n x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
      (fun n ↦ ((hfₙ_smooth n).continuous.pow 2).aestronglyMeasurable)
      hfm.integrable_sq (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
        ((hlim_ev x).mono fun n hn ↦ by simp [hn]))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hle1 : radialHermiteCutoff ((n : ℝ) + 1) x ^ 2 ≤ 1 := by
      have h0 := radialHermiteCutoff_nonneg ((n : ℝ) + 1) x
      have h1 := radialHermiteCutoff_le_one ((n : ℝ) + 1) x
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hle1
  have hvar : Tendsto (fun n ↦ variance (fₙ n) μ) atTop (𝓝 (variance f μ)) := by
    have hvar_eq : Var[f; μ] = ∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2 := by
      simpa only [Pi.pow_apply] using variance_eq_sub hfm
    rw [hvar_eq]
    simp only [variance_eq_sub (hfₙ_mem _), Pi.pow_apply]
    exact hsq.sub (hmean.pow 2)
  have hderiv (i : ι) : Tendsto (fun n ↦ ∫ x, fderiv ℝ (fₙ n) x (Pi.single i 1) ^ 2 ∂μ)
      atTop (𝓝 (∫ x, fderiv ℝ f x (Pi.single i 1) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * fderiv ℝ f x (Pi.single i 1) ^ 2 + 50 * f x ^ 2)
      (fun n ↦ (((hfₙ_smooth n).continuous_fderiv one_ne_zero).clm_apply
        continuous_const |>.pow 2).aestronglyMeasurable)
      (((hdm i).integrable_sq.const_mul 2).add (hfm.integrable_sq.const_mul 50))
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hprod : fderiv ℝ (fₙ n) x (Pi.single i 1) =
          radialHermiteCutoff ((n : ℝ) + 1) x * fderiv ℝ f x (Pi.single i 1) +
          fderiv ℝ (radialHermiteCutoff ((n : ℝ) + 1)) x (Pi.single i 1) * f x := by
        have hfd := fderiv_fun_mul ((contDiff_radialHermiteCutoff ((n : ℝ) + 1)).differentiable
          one_ne_zero x) (hf.differentiable one_ne_zero x)
        have heq := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hfd
        simpa [fₙ, add_apply, smul_apply, smul_eq_mul, mul_comm] using heq
      have hcut : |radialHermiteCutoff ((n : ℝ) + 1) x| ≤ 1 := by
        rw [abs_of_nonneg (radialHermiteCutoff_nonneg _ _)]
        exact radialHermiteCutoff_le_one _ _
      have hdc : |fderiv ℝ (radialHermiteCutoff ((n : ℝ) + 1)) x (Pi.single i 1)| ≤ 5 := by
        refine (abs_fderiv_radialHermiteCutoff_single_le (hR n) x i).trans ?_
        exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hab : |fderiv ℝ (fₙ n) x (Pi.single i 1)| ≤
          |fderiv ℝ f x (Pi.single i 1)| + 5 * |f x| := by
        rw [hprod]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
        · exact mul_le_of_le_one_left (abs_nonneg _) hcut
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq_le : fderiv ℝ (fₙ n) x (Pi.single i 1) ^ 2 ≤
          (|fderiv ℝ f x (Pi.single i 1)| + 5 * |f x|) ^ 2 := by
        rw [← sq_abs (fderiv ℝ (fₙ n) x (Pi.single i 1))]
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      nlinarith [sq_nonneg (|fderiv ℝ f x (Pi.single i 1)| - 5 * |f x|),
        sq_abs (fderiv ℝ f x (Pi.single i 1)), sq_abs (f x)]
    · obtain ⟨N, hN⟩ := exists_nat_gt (∑ j, x j ^ 2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : ∑ j, x j ^ 2 < ((n : ℝ) + 1) ^ 2 := by
        have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (hn.trans (Nat.le_succ n))
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        nlinarith [Finset.sum_nonneg (s := Finset.univ) fun (j : ι) _ ↦ sq_nonneg (x j)]
      have hev : fₙ n =ᶠ[𝓝 x] f := by
        filter_upwards [radialHermiteCutoff_eventuallyEq_one_of_lt (hR n) hlt] with y hy
        simp [fₙ, hy]
      rw [hev.fderiv_eq]
  have hsum_lim : Tendsto (fun n ↦ ∑ i, ∫ x, fderiv ℝ (fₙ n) x (Pi.single i 1) ^ 2 ∂μ)
      atTop (𝓝 (∑ i, ∫ x, fderiv ℝ f x (Pi.single i 1) ^ 2 ∂μ)) :=
    tendsto_finsetSum _ fun i _ ↦ hderiv i
  exact le_of_tendsto_of_tendsto' hvar hsum_lim hpoincare

end RealGaussianPoincare

/-! ### 2. Real-to-complex Gaussian pushforward equivalence -/

section RealToComplexPushforward

private def diagComplexRealScale {ι : Type*} (v : ι → ℝ≥0) (a : ι ⊕ ι) : ℝ :=
  Real.sqrt ((v (Sum.elim id id a) : ℝ) / 2)

private lemma diagComplexRealScale_inl {ι : Type*} (v : ι → ℝ≥0) (i : ι) :
    diagComplexRealScale v (Sum.inl i) = Real.sqrt ((v i : ℝ) / 2) := rfl

private lemma diagComplexRealScale_inr {ι : Type*} (v : ι → ℝ≥0) (i : ι) :
    diagComplexRealScale v (Sum.inr i) = Real.sqrt ((v i : ℝ) / 2) := rfl

private lemma diagComplexRealScale_sq {ι : Type*} (v : ι → ℝ≥0) (a : ι ⊕ ι) :
    diagComplexRealScale v a ^ 2 = (v (Sum.elim id id a) : ℝ) / 2 :=
  Real.sq_sqrt (div_nonneg (NNReal.coe_nonneg _) zero_le_two)

private def scaledPiToComplex {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) :
    (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℂ) :=
  (complexToRealPi ι).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a ↦
      diagComplexRealScale v a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a)

private lemma scaledPiToComplex_apply {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (x : ι ⊕ ι → ℝ) :
    scaledPiToComplex v x =
      (complexToRealPi ι).symm (fun a ↦ diagComplexRealScale v a * x a) := by
  ext i
  simp [scaledPiToComplex, complexToRealPi_symm_apply]

private lemma scaledPiToComplex_coord {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (x : ι ⊕ ι → ℝ)
    (i : ι) :
    scaledPiToComplex v x i =
      (Real.sqrt ((v i : ℝ) / 2) * x (Sum.inl i) : ℂ) +
        (Real.sqrt ((v i : ℝ) / 2) * x (Sum.inr i) : ℂ) * Complex.I := by
  simp [scaledPiToComplex_apply, complexToRealPi_symm_apply, diagComplexRealScale]

/-- **Real-to-complex Gaussian pushforward equivalence (diagonal case):**
the centered diagonal proper complex Gaussian `CN(0, diag(v))` is the pushforward of `2 |ι|`
independent standard real Gaussians under `(x_re, x_im) ↦ √(v / 2) (x_re + I x_im)`. -/
theorem properComplexGaussianMeasure_zero_diagonal_eq_map_pi
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0) :
    properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun i ↦ ((v i : ℝ) : ℂ)) =
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
        (fun x ↦ (complexToRealPi ι).symm
          (fun a ↦ Real.sqrt ((v (Sum.elim id id a) : ℝ) / 2) * x a)) := by
  let μπ : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  let d := diagComplexRealScale v
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal d
  have hcov : D * (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * D.transpose =
      complexGaussianRealCovariance (Matrix.diagonal fun i ↦ ((v i : ℝ) : ℂ)) := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b
    have him : ∀ i j : ι, (Matrix.diagonal (fun k ↦ ((v k : ℝ) : ℂ)) i j).im = 0 :=
      fun i j ↦ by by_cases hij : i = j <;> simp [hij]
    rcases a with i | i <;> rcases b with j | j
    · by_cases hij : i = j
      · subst hij; simp [d, ← sq, diagComplexRealScale_sq]
      · simp [hij]
    · simp [him]
    · simp [him]
    · by_cases hij : i = j
      · subst hij; simp [d, ← sq, diagComplexRealScale_sq]
      · simp [hij]
  have hstd : (μπ.map (WithLp.toLp 2)).map (fun z ↦ D.toEuclideanLin z + 0) =
      multivariateGaussian (complexToRealEuclidean ι 0)
        (complexGaussianRealCovariance (Matrix.diagonal fun i ↦ ((v i : ℝ) : ℂ))) := by
    rw [map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one,
      map_affine_multivariateGaussian 0 Matrix.PosSemidef.one D 0,
      map_zero, zero_add, hcov, map_zero]
  have hcomp :
      ((complexToRealEuclidean ι).symm : EuclideanSpace ℝ (ι ⊕ ι) → ι → ℂ) ∘
        (fun z ↦ D.toEuclideanLin z + 0) ∘ (WithLp.toLp 2 : (ι ⊕ ι → ℝ) → _) =
      fun x ↦ (complexToRealPi ι).symm
        (fun a ↦ Real.sqrt ((v (Sum.elim id id a) : ℝ) / 2) * x a) := by
    funext x
    ext i
    simp [complexToRealEuclidean_symm_apply, complexToRealPi_symm_apply, D, d,
      diagComplexRealScale, Matrix.mulVec_diagonal]
  rw [properComplexGaussianMeasure_def, ← hstd,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Function.comp_assoc, hcomp]

/-- **Real-to-complex Gaussian pushforward equivalence (isotropic case):**
`properComplexGaussianMeasure 0 (((v : ℝ) : ℂ) • 1)` is the pushforward of `2 |ι|` independent
standard real Gaussians under `x ↦ (complexToRealPi ι).symm (Real.sqrt (v / 2) • x)`. -/
theorem properComplexGaussianMeasure_zero_smul_one_eq_map_pi
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℝ≥0) :
    properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) =
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
        (fun x ↦ (complexToRealPi ι).symm (Real.sqrt ((v : ℝ) / 2) • x)) := by
  have hdiag : Matrix.diagonal (fun _ : ι ↦ ((v : ℝ) : ℂ)) = ((v : ℝ) : ℂ) • 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [← hdiag, properComplexGaussianMeasure_zero_diagonal_eq_map_pi]
  simp [Pi.smul_def]

end RealToComplexPushforward

/-! ### 3. Complex Gaussian integration by parts -/

section ComplexGaussianIBP

private lemma update_scaledPiToComplex_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ≥0) (x : ι ⊕ ι → ℝ) (i : ι) (u : ℝ) :
    scaledPiToComplex v (Function.update x (Sum.inl i) u) =
      scaledPiToComplex v (Function.update x (Sum.inl i) 0) +
        (u : ℝ) • ((Real.sqrt ((v i : ℝ) / 2) : ℝ) • (Pi.single i 1 : ι → ℂ)) := by
  ext j
  by_cases hij : j = i
  · subst hij
    simp [scaledPiToComplex_coord, Complex.real_smul]
    ring
  · simp [scaledPiToComplex_coord, hij]

private lemma update_scaledPiToComplex_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ≥0) (x : ι ⊕ ι → ℝ) (i : ι) (u : ℝ) :
    scaledPiToComplex v (Function.update x (Sum.inr i) u) =
      scaledPiToComplex v (Function.update x (Sum.inr i) 0) +
        (u : ℝ) • ((Real.sqrt ((v i : ℝ) / 2) : ℝ) •
          (Complex.I • (Pi.single i 1 : ι → ℂ))) := by
  ext j
  by_cases hij : j = i
  · subst hij
    simp [scaledPiToComplex_coord, Complex.real_smul, smul_eq_mul]
    ring
  · simp [scaledPiToComplex_coord, hij]

private lemma deriv_comp_scaledPiToComplex_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (v : ι → ℝ≥0)
    {f : (ι → ℂ) → W} (hf : Differentiable ℝ f) (x : ι ⊕ ι → ℝ) (i : ι) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (scaledPiToComplex v (Function.update x (Sum.inl i) t)))
      (Real.sqrt ((v i : ℝ) / 2) •
        fderiv ℝ f (scaledPiToComplex v (Function.update x (Sum.inl i) u))
          (Pi.single i 1)) u := by
  let dir : ι → ℂ := (Real.sqrt ((v i : ℝ) / 2) : ℝ) • (Pi.single i 1 : ι → ℂ)
  have hline : HasDerivAt (fun t : ℝ ↦ scaledPiToComplex v (Function.update x (Sum.inl i) t))
      dir u := by
    have h := ((hasDerivAt_id u).smul_const dir).const_add
      (scaledPiToComplex v (Function.update x (Sum.inl i) 0))
    have hfun : (fun t : ℝ ↦
        scaledPiToComplex v (Function.update x (Sum.inl i) 0) + t • dir) =
        fun t ↦ scaledPiToComplex v (Function.update x (Sum.inl i) t) :=
      funext fun t ↦ (update_scaledPiToComplex_inl v x i t).symm
    change HasDerivAt (fun t : ℝ ↦
      scaledPiToComplex v (Function.update x (Sum.inl i) 0) + t • dir) (1 • dir) u at h
    rw [one_smul, hfun] at h
    exact h
  have hcomp := (hf (scaledPiToComplex v
    (Function.update x (Sum.inl i) u))).hasFDerivAt.comp_hasDerivAt u hline
  change HasDerivAt (fun t : ℝ ↦ f (scaledPiToComplex v (Function.update x (Sum.inl i) t))) _ u
    at hcomp
  simpa only [dir, ContinuousLinearMap.map_smul_of_tower] using hcomp

private lemma deriv_comp_scaledPiToComplex_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (v : ι → ℝ≥0)
    {f : (ι → ℂ) → W} (hf : Differentiable ℝ f) (x : ι ⊕ ι → ℝ) (i : ι) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (scaledPiToComplex v (Function.update x (Sum.inr i) t)))
      (Real.sqrt ((v i : ℝ) / 2) •
        fderiv ℝ f (scaledPiToComplex v (Function.update x (Sum.inr i) u))
          (Complex.I • Pi.single i 1)) u := by
  let dir : ι → ℂ := (Real.sqrt ((v i : ℝ) / 2) : ℝ) • (Complex.I • (Pi.single i 1 : ι → ℂ))
  have hline : HasDerivAt (fun t : ℝ ↦ scaledPiToComplex v (Function.update x (Sum.inr i) t))
      dir u := by
    have h := ((hasDerivAt_id u).smul_const dir).const_add
      (scaledPiToComplex v (Function.update x (Sum.inr i) 0))
    have hfun : (fun t : ℝ ↦
        scaledPiToComplex v (Function.update x (Sum.inr i) 0) + t • dir) =
        fun t ↦ scaledPiToComplex v (Function.update x (Sum.inr i) t) :=
      funext fun t ↦ (update_scaledPiToComplex_inr v x i t).symm
    change HasDerivAt (fun t : ℝ ↦
      scaledPiToComplex v (Function.update x (Sum.inr i) 0) + t • dir) (1 • dir) u at h
    rw [one_smul, hfun] at h
    exact h
  have hcomp := (hf (scaledPiToComplex v
    (Function.update x (Sum.inr i) u))).hasFDerivAt.comp_hasDerivAt u hline
  change HasDerivAt (fun t : ℝ ↦ f (scaledPiToComplex v (Function.update x (Sum.inr i) t))) _ u
    at hcomp
  simpa only [dir, ContinuousLinearMap.map_smul_of_tower] using hcomp

private lemma integrable_real_part_ibp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (v : ι → ℝ≥0) (i : ι)
    (hvi : v i ≠ 0) {f : (ι → ℂ) → W} (hf : Differentiable ℝ f)
    (hzf : Integrable (fun z ↦ z i • f z)
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)))) :
    Integrable (fun x : ι ⊕ ι → ℝ ↦ x (Sum.inl i) • f (scaledPiToComplex v x))
        (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1) ∧
      Integrable (fun x : ι ⊕ ι → ℝ ↦ x (Sum.inr i) • f (scaledPiToComplex v x))
        (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1) := by
  let μπ : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  have hspos : 0 < Real.sqrt ((v i : ℝ) / 2) :=
    Real.sqrt_pos.mpr (div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvi)) zero_lt_two)
  have hmap : properComplexGaussianMeasure (0 : ι → ℂ)
      (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)) = μπ.map (scaledPiToComplex v) := by
    rw [properComplexGaussianMeasure_zero_diagonal_eq_map_pi]
    rfl
  have hpull : Integrable (fun x : ι ⊕ ι → ℝ ↦ scaledPiToComplex v x i • f (scaledPiToComplex v x))
      μπ := by
    rw [hmap] at hzf
    exact (integrable_map_measure hzf.aestronglyMeasurable
      (scaledPiToComplex v).continuous.measurable.aemeasurable).mp hzf
  have hm_inl : AEStronglyMeasurable
      (fun x : ι ⊕ ι → ℝ ↦ x (Sum.inl i) • f (scaledPiToComplex v x)) μπ :=
    ((continuous_apply (Sum.inl i)).smul (hf.continuous.comp
      (scaledPiToComplex v).continuous)).aestronglyMeasurable
  have hm_inr : AEStronglyMeasurable
      (fun x : ι ⊕ ι → ℝ ↦ x (Sum.inr i) • f (scaledPiToComplex v x)) μπ :=
    ((continuous_apply (Sum.inr i)).smul (hf.continuous.comp
      (scaledPiToComplex v).continuous)).aestronglyMeasurable
  refine ⟨(hpull.norm.const_mul (Real.sqrt ((v i : ℝ) / 2))⁻¹).mono' hm_inl
    (Filter.Eventually.of_forall fun x ↦ ?_),
    (hpull.norm.const_mul (Real.sqrt ((v i : ℝ) / 2))⁻¹).mono' hm_inr
    (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  · rw [norm_smul, Real.norm_eq_abs, norm_smul]
    have hre : Real.sqrt ((v i : ℝ) / 2) * |x (Sum.inl i)| ≤ ‖scaledPiToComplex v x i‖ := by
      have hcoord : (scaledPiToComplex v x i).re =
          Real.sqrt ((v i : ℝ) / 2) * x (Sum.inl i) := by
        simp [scaledPiToComplex_coord]
      calc Real.sqrt ((v i : ℝ) / 2) * |x (Sum.inl i)|
          = |(scaledPiToComplex v x i).re| := by
            rw [hcoord, abs_mul, abs_of_pos hspos]
        _ ≤ ‖scaledPiToComplex v x i‖ := Complex.abs_re_le_norm _
    calc |x (Sum.inl i)| * ‖f (scaledPiToComplex v x)‖
        = (Real.sqrt ((v i : ℝ) / 2))⁻¹ *
            (Real.sqrt ((v i : ℝ) / 2) * |x (Sum.inl i)|) * ‖f (scaledPiToComplex v x)‖ := by
          field_simp [hspos.ne']
      _ ≤ (Real.sqrt ((v i : ℝ) / 2))⁻¹ * ‖scaledPiToComplex v x i‖ *
            ‖f (scaledPiToComplex v x)‖ := by gcongr
      _ = (Real.sqrt ((v i : ℝ) / 2))⁻¹ * (‖scaledPiToComplex v x i‖ *
            ‖f (scaledPiToComplex v x)‖) := mul_assoc _ _ _
  · rw [norm_smul, Real.norm_eq_abs, norm_smul]
    have him : Real.sqrt ((v i : ℝ) / 2) * |x (Sum.inr i)| ≤ ‖scaledPiToComplex v x i‖ := by
      have hcoord : (scaledPiToComplex v x i).im =
          Real.sqrt ((v i : ℝ) / 2) * x (Sum.inr i) := by
        simp [scaledPiToComplex_coord]
      calc Real.sqrt ((v i : ℝ) / 2) * |x (Sum.inr i)|
          = |(scaledPiToComplex v x i).im| := by
            rw [hcoord, abs_mul, abs_of_pos hspos]
        _ ≤ ‖scaledPiToComplex v x i‖ := Complex.abs_im_le_norm _
    calc |x (Sum.inr i)| * ‖f (scaledPiToComplex v x)‖
        = (Real.sqrt ((v i : ℝ) / 2))⁻¹ *
            (Real.sqrt ((v i : ℝ) / 2) * |x (Sum.inr i)|) * ‖f (scaledPiToComplex v x)‖ := by
          field_simp [hspos.ne']
      _ ≤ (Real.sqrt ((v i : ℝ) / 2))⁻¹ * ‖scaledPiToComplex v x i‖ *
            ‖f (scaledPiToComplex v x)‖ := by gcongr
      _ = (Real.sqrt ((v i : ℝ) / 2))⁻¹ * (‖scaledPiToComplex v x i‖ *
            ‖f (scaledPiToComplex v x)‖) := mul_assoc _ _ _

private lemma integral_pi_update_ibp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (a : ι ⊕ ι) {F : (ι ⊕ ι → ℝ) → W} {G : (ι ⊕ ι → ℝ) → W}
    (hdiff : ∀ x u, HasDerivAt (fun t ↦ F (Function.update x a t)) (G (Function.update x a u)) u)
    (hxF : Integrable (fun x ↦ x a • F x) (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1))
    (hG : Integrable G (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1)) :
    ∫ x, x a • F x ∂(Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1) =
      ∫ x, G x ∂(Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1) := by
  let μπ : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  have hxF_ae : ∀ᵐ x ∂μπ,
      Integrable (fun t ↦ t • F (Function.update x a t)) (gaussianReal 0 1) := by
    have hmem := TauCeti.ae_memLp_pi_update (fun _ : ι ⊕ ι ↦ gaussianReal 0 1) a
      (memLp_one_iff_integrable.mpr hxF)
    filter_upwards [hmem] with x hx
    simpa only [Function.update_self] using memLp_one_iff_integrable.mp hx
  have hG_ae : ∀ᵐ x ∂μπ, Integrable (fun t ↦ G (Function.update x a t)) (gaussianReal 0 1) := by
    have hmem := TauCeti.ae_memLp_pi_update (fun _ : ι ⊕ ι ↦ gaussianReal 0 1) a
      (memLp_one_iff_integrable.mpr hG)
    filter_upwards [hmem] with x hx
    exact memLp_one_iff_integrable.mp hx
  have hslices : (fun x ↦ ∫ t, t • F (Function.update x a t) ∂gaussianReal 0 1) =ᵐ[μπ]
      fun x ↦ ∫ t, G (Function.update x a t) ∂gaussianReal 0 1 := by
    filter_upwards [hxF_ae, hG_ae] with x h1 h2
    have hderiv_eq : deriv (fun t ↦ F (Function.update x a t)) =
        fun t ↦ G (Function.update x a t) := funext fun t ↦ (hdiff x t).deriv
    have hxf' : Integrable (fun t ↦ (t - 0) • F (Function.update x a t)) (gaussianReal 0 1) := by
      simpa only [sub_zero] using h1
    have hdf' : Integrable (deriv (fun t ↦ F (Function.update x a t))) (gaussianReal 0 1) := by
      simpa only [hderiv_eq] using h2
    have hibp := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
      0 1 (fun t ↦ F (Function.update x a t)) (fun t ↦ (hdiff x t).differentiableAt) hxf' hdf'
    simpa only [sub_zero, NNReal.coe_one, one_smul, hderiv_eq] using hibp
  calc ∫ x, x a • F x ∂μπ
      = ∫ x, ∫ t, t • F (Function.update x a t) ∂gaussianReal 0 1 ∂μπ := by
        simpa only [Function.update_self] using
          (TauCeti.integral_integral_update_pi (fun _ : ι ⊕ ι ↦ gaussianReal 0 1) a hxF).symm
    _ = ∫ x, ∫ t, G (Function.update x a t) ∂gaussianReal 0 1 ∂μπ := integral_congr_ae hslices
    _ = ∫ x, G x ∂μπ :=
        TauCeti.integral_integral_update_pi (fun _ : ι ⊕ ι ↦ gaussianReal 0 1) a hG

private lemma integrable_re_im_smul_of_smul {ι : Type*} [Finite ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {μ : Measure (ι → ℂ)} {f : (ι → ℂ) → W} (hf : Differentiable ℝ f) (i : ι)
    (hzf : Integrable (fun z ↦ z i • f z) μ) :
    Integrable (fun z ↦ ((z i).re : ℝ) • f z) μ ∧
      Integrable (fun z ↦ ((z i).im : ℝ) • f z) μ := by
  have hm_re : AEStronglyMeasurable (fun z ↦ ((z i).re : ℝ) • f z) μ :=
    ((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ)
      i)).continuous.smul hf.continuous).aestronglyMeasurable
  have hm_im : AEStronglyMeasurable (fun z ↦ ((z i).im : ℝ) • f z) μ :=
    ((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ)
      i)).continuous.smul hf.continuous).aestronglyMeasurable
  refine ⟨hzf.norm.mono' hm_re (Filter.Eventually.of_forall fun z ↦ ?_),
    hzf.norm.mono' hm_im (Filter.Eventually.of_forall fun z ↦ ?_)⟩
  · rw [norm_smul, Real.norm_eq_abs, norm_smul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs, norm_smul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (norm_nonneg _)

private lemma integral_ibp_parts_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (v : ι → ℝ≥0) (i : ι) {f : (ι → ℂ) → W} (hf : Differentiable ℝ f)
    (hzf : Integrable (fun z ↦ z i • f z)
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hd1 : Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hdI : Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)))) :
    let ν := properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))
    (∫ z, ((z i).re : ℝ) • f z ∂ν =
        ((v i : ℝ) / 2) • ∫ z, fderiv ℝ f z (Pi.single i 1) ∂ν) ∧
      (∫ z, ((z i).im : ℝ) • f z ∂ν =
        ((v i : ℝ) / 2) • ∫ z, fderiv ℝ f z (Complex.I • Pi.single i 1) ∂ν) := by
  intro ν
  change Integrable (fun z ↦ z i • f z) ν at hzf
  change Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1)) ν at hd1
  change Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1)) ν at hdI
  let μπ : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  have hmap : ν = μπ.map (scaledPiToComplex v) := by
    dsimp [ν]; rw [properComplexGaussianMeasure_zero_diagonal_eq_map_pi]; rfl
  obtain ⟨hre_int, him_int⟩ := integrable_re_im_smul_of_smul hf i hzf
  have hre_asm : AEStronglyMeasurable (fun z : ι → ℂ ↦ ((z i).re : ℝ) • f z)
      (μπ.map (scaledPiToComplex v)) := by
    rw [← hmap]; exact hre_int.aestronglyMeasurable
  have him_asm : AEStronglyMeasurable (fun z : ι → ℂ ↦ ((z i).im : ℝ) • f z)
      (μπ.map (scaledPiToComplex v)) := by
    rw [← hmap]; exact him_int.aestronglyMeasurable
  by_cases hvi : v i = 0
  · have hz0 : ∀ x, (scaledPiToComplex v x i) = 0 := fun x ↦ by
      simp [scaledPiToComplex_coord, hvi]
    have hzero_re : ∫ z, ((z i).re : ℝ) • f z ∂ν = 0 := by
      rw [hmap, integral_map (scaledPiToComplex v).continuous.measurable.aemeasurable hre_asm]
      simp [hz0]
    have hzero_im : ∫ z, ((z i).im : ℝ) • f z ∂ν = 0 := by
      rw [hmap, integral_map (scaledPiToComplex v).continuous.measurable.aemeasurable him_asm]
      simp [hz0]
    simp [hvi, hzero_re, hzero_im]
  · obtain ⟨hx_inl, hx_inr⟩ := integrable_real_part_ibp v i hvi hf hzf
    have hd1_pull : Integrable
        (fun x : ι ⊕ ι → ℝ ↦ Real.sqrt ((v i : ℝ) / 2) •
          fderiv ℝ f (scaledPiToComplex v x) (Pi.single i 1)) μπ := by
      rw [hmap] at hd1
      exact ((integrable_map_measure hd1.aestronglyMeasurable
        (scaledPiToComplex v).continuous.measurable.aemeasurable).mp hd1).smul _
    have hdI_pull : Integrable
        (fun x : ι ⊕ ι → ℝ ↦ Real.sqrt ((v i : ℝ) / 2) •
          fderiv ℝ f (scaledPiToComplex v x) (Complex.I • Pi.single i 1)) μπ := by
      rw [hmap] at hdI
      exact ((integrable_map_measure hdI.aestronglyMeasurable
        (scaledPiToComplex v).continuous.measurable.aemeasurable).mp hdI).smul _
    have hibp_inl := integral_pi_update_ibp (Sum.inl i)
      (fun x u ↦ deriv_comp_scaledPiToComplex_inl v hf x i u) hx_inl hd1_pull
    have hibp_inr := integral_pi_update_ibp (Sum.inr i)
      (fun x u ↦ deriv_comp_scaledPiToComplex_inr v hf x i u) hx_inr hdI_pull
    have hre_map : ∫ z, ((z i).re : ℝ) • f z ∂ν =
        Real.sqrt ((v i : ℝ) / 2) •
          ∫ x, x (Sum.inl i) • f (scaledPiToComplex v x) ∂μπ := by
      rw [hmap, integral_map (scaledPiToComplex v).continuous.measurable.aemeasurable hre_asm,
        ← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [scaledPiToComplex_coord, smul_smul]
    have him_map : ∫ z, ((z i).im : ℝ) • f z ∂ν =
        Real.sqrt ((v i : ℝ) / 2) •
          ∫ x, x (Sum.inr i) • f (scaledPiToComplex v x) ∂μπ := by
      rw [hmap, integral_map (scaledPiToComplex v).continuous.measurable.aemeasurable him_asm,
        ← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [scaledPiToComplex_coord, smul_smul]
    have hre_rhs : ∫ x, Real.sqrt ((v i : ℝ) / 2) •
        fderiv ℝ f (scaledPiToComplex v x) (Pi.single i 1) ∂μπ =
        Real.sqrt ((v i : ℝ) / 2) • ∫ z, fderiv ℝ f z (Pi.single i 1) ∂ν := by
      rw [integral_smul, hmap, integral_map (scaledPiToComplex v).continuous.measurable.aemeasurable
        (hmap ▸ hd1).aestronglyMeasurable]
    have him_rhs : ∫ x, Real.sqrt ((v i : ℝ) / 2) •
        fderiv ℝ f (scaledPiToComplex v x) (Complex.I • Pi.single i 1) ∂μπ =
        Real.sqrt ((v i : ℝ) / 2) • ∫ z, fderiv ℝ f z (Complex.I • Pi.single i 1) ∂ν := by
      rw [integral_smul, hmap, integral_map (scaledPiToComplex v).continuous.measurable.aemeasurable
        (hmap ▸ hdI).aestronglyMeasurable]
    have hsq : Real.sqrt ((v i : ℝ) / 2) * Real.sqrt ((v i : ℝ) / 2) = (v i : ℝ) / 2 :=
      Real.mul_self_sqrt (div_nonneg (NNReal.coe_nonneg _) zero_le_two)
    constructor
    · rw [hre_map, hibp_inl, hre_rhs, smul_smul, hsq]
    · rw [him_map, hibp_inr, him_rhs, smul_smul, hsq]

/-- **Complex Gaussian integration by parts (diagonal covariance, vector-valued):**
for `z ~ CN(0, diag(v))` and `f : (ι → ℂ) → W` real-differentiable into a complex Banach space,
`𝔼[z_i • f(z)] = v_i • 𝔼[\bar∂f(z)(e_i)]`. -/
theorem integral_mul_eq_smul_integral_conjWirtingerDeriv_properComplex_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (v : ι → ℝ≥0) {f : (ι → ℂ) → W} (hf : Differentiable ℝ f) (i : ι)
    (hzf : Integrable (fun z ↦ z i • f z)
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hd1 : Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hdI : Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)))) :
    ∫ z, z i • f z
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)) =
      ((v i : ℝ) : ℂ) • ∫ z, TauCeti.conjWirtingerDeriv f z (Pi.single i 1)
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)) := by
  let ν := properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))
  obtain ⟨hre_int, him_int⟩ := integrable_re_im_smul_of_smul hf i hzf
  obtain ⟨hre, him⟩ := integral_ibp_parts_diagonal v i hf hzf hd1 hdI
  have hsplit : (fun z : ι → ℂ ↦ z i • f z) =
      fun z ↦ ((z i).re : ℝ) • f z + Complex.I • (((z i).im : ℝ) • f z) := by
    funext z
    conv_lhs => rw [← Complex.re_add_im (z i)]
    rw [add_smul]
    congr 1
    rw [mul_comm ((z i).im : ℂ) Complex.I, mul_smul, Complex.coe_smul]
  have hI_im : Integrable (fun z ↦ Complex.I • ((z i).im : ℝ) • f z) ν :=
    him_int.smul Complex.I
  have hI_dI : Integrable (fun z ↦ Complex.I • fderiv ℝ f z (Complex.I • Pi.single i 1)) ν :=
    hdI.smul Complex.I
  have hcw : (fun z : ι → ℂ ↦ TauCeti.conjWirtingerDeriv f z (Pi.single i 1)) =
      fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single i 1) +
        Complex.I • fderiv ℝ f z (Complex.I • Pi.single i 1)) := by
    funext z; exact TauCeti.conjWirtingerDeriv_apply f z (Pi.single i 1)
  rw [hsplit, integral_add hre_int hI_im, integral_smul, hre, him, hcw,
    integral_smul, integral_add hd1 hI_dI, integral_smul]
  rw [smul_smul ((v i : ℝ) : ℂ) (2 : ℂ)⁻¹]
  have hdiv : ((v i : ℝ) : ℂ) * (2 : ℂ)⁻¹ = (((v i : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hdiv, Complex.coe_smul, smul_add]
  congr 1
  rw [← Complex.coe_smul ((v i : ℝ) / 2) _, ← Complex.coe_smul ((v i : ℝ) / 2) _,
    smul_smul, smul_smul, mul_comm Complex.I (((v i : ℝ) / 2 : ℝ) : ℂ)]

/-- **Complex Gaussian integration by parts (conjugate variable, diagonal covariance):**
`𝔼[star (z_i) • f(z)] = v_i • 𝔼[∂f(z)(e_i)]`. -/
theorem integral_star_mul_eq_smul_integral_wirtingerDeriv_properComplex_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (v : ι → ℝ≥0) {f : (ι → ℂ) → W} (hf : Differentiable ℝ f) (i : ι)
    (hzf : Integrable (fun z ↦ z i • f z)
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hd1 : Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hdI : Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)))) :
    ∫ z, star (z i) • f z
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)) =
      ((v i : ℝ) : ℂ) • ∫ z, TauCeti.wirtingerDeriv f z (Pi.single i 1)
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)) := by
  let ν := properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))
  obtain ⟨hre_int, him_int⟩ := integrable_re_im_smul_of_smul hf i hzf
  obtain ⟨hre, him⟩ := integral_ibp_parts_diagonal v i hf hzf hd1 hdI
  have hsplit : (fun z : ι → ℂ ↦ star (z i) • f z) =
      fun z ↦ ((z i).re : ℝ) • f z - Complex.I • (((z i).im : ℝ) • f z) := by
    funext z
    rw [Complex.star_def]
    conv_lhs => rw [← Complex.re_add_im (z i)]
    rw [map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← sub_eq_add_neg, sub_smul]
    congr 1
    rw [mul_comm ((z i).im : ℂ) Complex.I, mul_smul, Complex.coe_smul]
  have hI_im : Integrable (fun z ↦ Complex.I • ((z i).im : ℝ) • f z) ν :=
    him_int.smul Complex.I
  have hI_dI : Integrable (fun z ↦ Complex.I • fderiv ℝ f z (Complex.I • Pi.single i 1)) ν :=
    hdI.smul Complex.I
  have hw : (fun z : ι → ℂ ↦ TauCeti.wirtingerDeriv f z (Pi.single i 1)) =
      fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single i 1) -
        Complex.I • fderiv ℝ f z (Complex.I • Pi.single i 1)) := by
    funext z; exact TauCeti.wirtingerDeriv_apply f z (Pi.single i 1)
  rw [hsplit, integral_sub hre_int hI_im, integral_smul, hre, him, hw,
    integral_smul, integral_sub hd1 hI_dI, integral_smul]
  rw [smul_smul ((v i : ℝ) : ℂ) (2 : ℂ)⁻¹]
  have hdiv : ((v i : ℝ) : ℂ) * (2 : ℂ)⁻¹ = (((v i : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hdiv, Complex.coe_smul, smul_sub]
  congr 1
  rw [← Complex.coe_smul ((v i : ℝ) / 2) _, ← Complex.coe_smul ((v i : ℝ) / 2) _,
    smul_smul, smul_smul, mul_comm Complex.I (((v i : ℝ) / 2 : ℝ) : ℂ)]

/-- **Complex Gaussian integration by parts (isotropic covariance, vector-valued):**
for `z ~ CN(0, v I)` and `f : (ι → ℂ) → W`, `𝔼[z_i • f(z)] = v • 𝔼[\bar∂f(z)(e_i)]`. -/
theorem integral_mul_eq_smul_integral_conjWirtingerDeriv_properComplex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (v : ℝ≥0) {f : (ι → ℂ) → W} (hf : Differentiable ℝ f) (i : ι)
    (hzf : Integrable (fun z ↦ z i • f z)
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hd1 : Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hdI : Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1))) :
    ∫ z, z i • f z ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) =
      ((v : ℝ) : ℂ) • ∫ z, TauCeti.conjWirtingerDeriv f z (Pi.single i 1)
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) := by
  have hdiag : ((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal fun _ : ι ↦ ((v : ℝ) : ℂ) := by
    ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
  simp_rw [hdiag] at hzf hd1 hdI ⊢
  exact integral_mul_eq_smul_integral_conjWirtingerDeriv_properComplex_diagonal
    (fun _ ↦ v) hf i hzf hd1 hdI

/-- **Complex Gaussian integration by parts (conjugate variable, isotropic covariance):**
`𝔼[star (z_i) • f(z)] = v • 𝔼[∂f(z)(e_i)]`. -/
theorem integral_star_mul_eq_smul_integral_wirtingerDeriv_properComplex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (v : ℝ≥0) {f : (ι → ℂ) → W} (hf : Differentiable ℝ f) (i : ι)
    (hzf : Integrable (fun z ↦ z i • f z)
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hd1 : Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hdI : Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1))) :
    ∫ z, star (z i) • f z ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) =
      ((v : ℝ) : ℂ) • ∫ z, TauCeti.wirtingerDeriv f z (Pi.single i 1)
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) := by
  have hdiag : ((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal fun _ : ι ↦ ((v : ℝ) : ℂ) := by
    ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
  simp_rw [hdiag] at hzf hd1 hdI ⊢
  exact integral_star_mul_eq_smul_integral_wirtingerDeriv_properComplex_diagonal
    (fun _ ↦ v) hf i hzf hd1 hdI

/-- **Scalar complex Gaussian integration by parts:**
for `f : (ι → ℂ) → ℂ`, `𝔼[z_i * f(z)] = v * 𝔼[\bar∂f(z)(e_i)]`. -/
theorem integral_mul_eq_mul_integral_conjWirtingerDeriv_properComplex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ≥0) {f : (ι → ℂ) → ℂ} (hf : Differentiable ℝ f) (i : ι)
    (hzf : Integrable (fun z ↦ z i * f z)
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hd1 : Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hdI : Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1))) :
    ∫ z, z i * f z ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) =
      ((v : ℝ) : ℂ) * ∫ z, TauCeti.conjWirtingerDeriv f z (Pi.single i 1)
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) := by
  simpa only [smul_eq_mul] using
    integral_mul_eq_smul_integral_conjWirtingerDeriv_properComplex v hf i hzf hd1 hdI

/-- **Scalar conjugate complex Gaussian integration by parts:**
for `f : (ι → ℂ) → ℂ`, `𝔼[star (z_i) * f(z)] = v * 𝔼[∂f(z)(e_i)]`. -/
theorem integral_star_mul_eq_mul_integral_wirtingerDeriv_properComplex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ≥0) {f : (ι → ℂ) → ℂ} (hf : Differentiable ℝ f) (i : ι)
    (hzf : Integrable (fun z ↦ z i * f z)
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hd1 : Integrable (fun z ↦ fderiv ℝ f z (Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hdI : Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1))
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1))) :
    ∫ z, star (z i) * f z ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) =
      ((v : ℝ) : ℂ) * ∫ z, TauCeti.wirtingerDeriv f z (Pi.single i 1)
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) := by
  simpa only [smul_eq_mul] using
    integral_star_mul_eq_smul_integral_wirtingerDeriv_properComplex v hf i hzf hd1 hdI

end ComplexGaussianIBP

/-! ### 4. Complex Gaussian Poincaré inequalities -/

section ComplexGaussianPoincare

private lemma fderiv_comp_scaledPiToComplex_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ≥0) {g : (ι → ℂ) → ℝ} (hg : Differentiable ℝ g) (x : ι ⊕ ι → ℝ) (i : ι) :
    fderiv ℝ (fun y ↦ g (scaledPiToComplex v y)) x (Pi.single (Sum.inl i) 1) =
      Real.sqrt ((v i : ℝ) / 2) * fderiv ℝ g (scaledPiToComplex v x) (Pi.single i 1) := by
  have hlin : HasFDerivAt (scaledPiToComplex v) (scaledPiToComplex v).toContinuousLinearMap x :=
    (scaledPiToComplex v).hasFDerivAt
  have hcomp := (hg (scaledPiToComplex v x)).hasFDerivAt.comp x hlin
  change HasFDerivAt (fun y ↦ g (scaledPiToComplex v y)) _ x at hcomp
  rw [hcomp.fderiv]
  have hev : scaledPiToComplex v (Pi.single (Sum.inl i) 1) =
      Real.sqrt ((v i : ℝ) / 2) • (Pi.single i 1 : ι → ℂ) := by
    ext j
    by_cases hij : j = i
    · subst hij; simp [scaledPiToComplex_coord, Complex.real_smul]
    · simp [scaledPiToComplex_coord, hij]
  simp [hev, smul_eq_mul]

private lemma fderiv_comp_scaledPiToComplex_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ≥0) {g : (ι → ℂ) → ℝ} (hg : Differentiable ℝ g) (x : ι ⊕ ι → ℝ) (i : ι) :
    fderiv ℝ (fun y ↦ g (scaledPiToComplex v y)) x (Pi.single (Sum.inr i) 1) =
      Real.sqrt ((v i : ℝ) / 2) *
        fderiv ℝ g (scaledPiToComplex v x) (Complex.I • Pi.single i 1) := by
  have hlin : HasFDerivAt (scaledPiToComplex v) (scaledPiToComplex v).toContinuousLinearMap x :=
    (scaledPiToComplex v).hasFDerivAt
  have hcomp := (hg (scaledPiToComplex v x)).hasFDerivAt.comp x hlin
  change HasFDerivAt (fun y ↦ g (scaledPiToComplex v y)) _ x at hcomp
  rw [hcomp.fderiv]
  have hev : scaledPiToComplex v (Pi.single (Sum.inr i) 1) =
      Real.sqrt ((v i : ℝ) / 2) • (Complex.I • (Pi.single i 1 : ι → ℂ)) := by
    ext j
    by_cases hij : j = i
    · subst hij; simp [scaledPiToComplex_coord, Complex.real_smul]
    · simp [scaledPiToComplex_coord, hij]
  simp [hev, smul_eq_mul]

private lemma wirtinger_norm_sq_parallelogram {ι : Type*} [NormedAddCommGroup ι] [NormedSpace ℂ ι]
    (f : ι → ℂ) (z e : ι) :
    2 * (‖TauCeti.wirtingerDeriv f z e‖ ^ 2 + ‖TauCeti.conjWirtingerDeriv f z e‖ ^ 2) =
      (Complex.reCLM (fderiv ℝ f z e)) ^ 2 +
        (Complex.reCLM (fderiv ℝ f z (Complex.I • e))) ^ 2 +
        (Complex.imCLM (fderiv ℝ f z e)) ^ 2 +
        (Complex.imCLM (fderiv ℝ f z (Complex.I • e))) ^ 2 := by
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
  have hhalf : ‖(2 : ℂ)⁻¹‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  rw [norm_smul, norm_smul, mul_pow, mul_pow, hhalf]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.reCLM_apply, Complex.imCLM_apply]
  ring

private lemma real_part_poincare_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ≥0) {g : (ι → ℂ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgm : MemLp g 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hd1 : ∀ i, MemLp (fun z ↦ fderiv ℝ g z (Pi.single i 1)) 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hdI : ∀ i, MemLp (fun z ↦ fderiv ℝ g z (Complex.I • Pi.single i 1)) 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)))) :
    let ν := properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))
    variance g ν ≤ ∑ i : ι, ((v i : ℝ) / 2) *
      ∫ z, (fderiv ℝ g z (Pi.single i 1) ^ 2 +
        fderiv ℝ g z (Complex.I • Pi.single i 1) ^ 2) ∂ν := by
  intro ν
  change MemLp g 2 ν at hgm
  change ∀ i, MemLp (fun z ↦ fderiv ℝ g z (Pi.single i 1)) 2 ν at hd1
  change ∀ i, MemLp (fun z ↦ fderiv ℝ g z (Complex.I • Pi.single i 1)) 2 ν at hdI
  let μπ : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  have hmap : ν = μπ.map (scaledPiToComplex v) := by
    dsimp [ν]
    rw [properComplexGaussianMeasure_zero_diagonal_eq_map_pi]
    rfl
  let gπ : (ι ⊕ ι → ℝ) → ℝ := fun x ↦ g (scaledPiToComplex v x)
  have hgπ_cd : ContDiff ℝ 1 gπ := hg.comp (scaledPiToComplex v).contDiff
  have hgπ_mem : MemLp gπ 2 μπ := by
    rw [hmap] at hgm
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable
      (scaledPiToComplex v).continuous.measurable.aemeasurable).mp hgm
  have hgπ_dm : ∀ a, MemLp (fun x ↦ fderiv ℝ gπ x (Pi.single a 1)) 2 μπ := by
    intro a
    rcases a with i | i
    · have heq : (fun x ↦ fderiv ℝ gπ x (Pi.single (Sum.inl i) 1)) =
          fun x ↦ Real.sqrt ((v i : ℝ) / 2) * fderiv ℝ g (scaledPiToComplex v x) (Pi.single i 1) :=
        funext fun x ↦ fderiv_comp_scaledPiToComplex_inl v (hg.differentiable one_ne_zero) x i
      rw [heq]
      have hi := hd1 i
      rw [hmap] at hi
      exact ((memLp_map_measure_iff hi.aestronglyMeasurable
        (scaledPiToComplex v).continuous.measurable.aemeasurable).mp hi).const_mul _
    · have heq : (fun x ↦ fderiv ℝ gπ x (Pi.single (Sum.inr i) 1)) =
          fun x ↦ Real.sqrt ((v i : ℝ) / 2) *
            fderiv ℝ g (scaledPiToComplex v x) (Complex.I • Pi.single i 1) :=
        funext fun x ↦ fderiv_comp_scaledPiToComplex_inr v (hg.differentiable one_ne_zero) x i
      rw [heq]
      have hi := hdI i
      rw [hmap] at hi
      exact ((memLp_map_measure_iff hi.aestronglyMeasurable
        (scaledPiToComplex v).continuous.measurable.aemeasurable).mp hi).const_mul _
  have hvar_eq : variance g ν = variance gπ μπ := by
    rw [hmap, variance_map hg.continuous.measurable.aemeasurable
      (scaledPiToComplex v).continuous.measurable.aemeasurable]
    rfl
  have hP := variance_le_sum_integral_fderiv_sq_pi_of_memLp hgπ_cd hgπ_mem hgπ_dm
  rw [← hvar_eq] at hP
  refine hP.trans_eq ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : Real.sqrt ((v i : ℝ) / 2) ^ 2 = (v i : ℝ) / 2 :=
    Real.sq_sqrt (div_nonneg (NNReal.coe_nonneg _) zero_le_two)
  have hsq1_int : Integrable (fun z ↦ fderiv ℝ g z (Pi.single i 1) ^ 2)
      (μπ.map (scaledPiToComplex v)) := by
    rw [← hmap]; exact (hd1 i).integrable_sq
  have hsqI_int : Integrable (fun z ↦ fderiv ℝ g z (Complex.I • Pi.single i 1) ^ 2)
      (μπ.map (scaledPiToComplex v)) := by
    rw [← hmap]; exact (hdI i).integrable_sq
  have heq1 : ∫ x, fderiv ℝ gπ x (Pi.single (Sum.inl i) 1) ^ 2 ∂μπ =
      ((v i : ℝ) / 2) * ∫ z, fderiv ℝ g z (Pi.single i 1) ^ 2 ∂ν := by
    have hfn : (fun x ↦ fderiv ℝ gπ x (Pi.single (Sum.inl i) 1) ^ 2) =
        fun x ↦ ((v i : ℝ) / 2) * fderiv ℝ g (scaledPiToComplex v x) (Pi.single i 1) ^ 2 := by
      funext x
      rw [fderiv_comp_scaledPiToComplex_inl v (hg.differentiable one_ne_zero) x i, mul_pow, hsq]
    rw [hfn, integral_const_mul, hmap,
      integral_map (scaledPiToComplex v).continuous.measurable.aemeasurable
        hsq1_int.aestronglyMeasurable]
  have heq2 : ∫ x, fderiv ℝ gπ x (Pi.single (Sum.inr i) 1) ^ 2 ∂μπ =
      ((v i : ℝ) / 2) * ∫ z, fderiv ℝ g z (Complex.I • Pi.single i 1) ^ 2 ∂ν := by
    have hfn : (fun x ↦ fderiv ℝ gπ x (Pi.single (Sum.inr i) 1) ^ 2) =
        fun x ↦ ((v i : ℝ) / 2) *
          fderiv ℝ g (scaledPiToComplex v x) (Complex.I • Pi.single i 1) ^ 2 := by
      funext x
      rw [fderiv_comp_scaledPiToComplex_inr v (hg.differentiable one_ne_zero) x i, mul_pow, hsq]
    rw [hfn, integral_const_mul, hmap,
      integral_map (scaledPiToComplex v).continuous.measurable.aemeasurable
        hsqI_int.aestronglyMeasurable]
  rw [heq1, heq2, ← mul_add, ← integral_add (hd1 i).integrable_sq (hdI i).integrable_sq]

/-- **Complex Gaussian Poincaré inequality (diagonal covariance, `ℂ`-valued):**
for `z ~ CN(0, diag(v))` and `f : (ι → ℂ) → ℂ` of class `C¹`,
`𝔼[‖f(z) - 𝔼f‖²] ≤ ∑_i v_i 𝔼[‖∂f(z)(e_i)‖² + ‖\bar∂f(z)(e_i)‖²]`. -/
theorem integral_norm_sub_integral_sq_le_properComplex_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0)
    {f : (ι → ℂ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hfm : MemLp f 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hdw : ∀ i, MemLp (fun z ↦ TauCeti.wirtingerDeriv f z (Pi.single i 1)) 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hdc : ∀ i, MemLp (fun z ↦ TauCeti.conjWirtingerDeriv f z (Pi.single i 1)) 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)))) :
    let ν := properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))
    ∫ z, ‖f z - ∫ y, f y ∂ν‖ ^ 2 ∂ν ≤
      ∑ i : ι, (v i : ℝ) * ∫ z,
        (‖TauCeti.wirtingerDeriv f z (Pi.single i 1)‖ ^ 2 +
          ‖TauCeti.conjWirtingerDeriv f z (Pi.single i 1)‖ ^ 2) ∂ν := by
  intro ν
  let u : (ι → ℂ) → ℝ := fun z ↦ (f z).re
  let w : (ι → ℂ) → ℝ := fun z ↦ (f z).im
  have hu_cd : ContDiff ℝ 1 u := Complex.reCLM.contDiff.comp hf
  have hw_cd : ContDiff ℝ 1 w := Complex.imCLM.contDiff.comp hf
  have hu_mem : MemLp u 2 ν := Complex.reCLM.comp_memLp' hfm
  have hw_mem : MemLp w 2 ν := Complex.imCLM.comp_memLp' hfm
  have hd_mem : ∀ i, MemLp (fun z ↦ fderiv ℝ f z (Pi.single i 1)) 2 ν := fun i ↦ by
    have heq : (fun z ↦ fderiv ℝ f z (Pi.single i 1)) =
        fun z ↦ TauCeti.wirtingerDeriv f z (Pi.single i 1) +
          TauCeti.conjWirtingerDeriv f z (Pi.single i 1) := by
      funext z; exact (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv f z (Pi.single i 1)).symm
    rw [heq]; exact (hdw i).add (hdc i)
  have hdI_mem : ∀ i, MemLp (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1)) 2 ν := fun i ↦ by
    have heq : (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single i 1)) =
        fun z ↦ Complex.I • TauCeti.wirtingerDeriv f z (Pi.single i 1) -
          Complex.I • TauCeti.conjWirtingerDeriv f z (Pi.single i 1) := by
      funext z
      rw [← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv f z (Complex.I • Pi.single i 1),
        (TauCeti.wirtingerDeriv f z).map_smul, (TauCeti.conjWirtingerDeriv f z).map_smulₛₗ,
        Complex.conj_I, neg_smul, sub_eq_add_neg]
    rw [heq]; exact ((hdw i).const_smul Complex.I).sub ((hdc i).const_smul Complex.I)
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hu_fderiv (z : ι → ℂ) (e : ι → ℂ) :
      fderiv ℝ u z e = Complex.reCLM (fderiv ℝ f z e) := by
    have hc := Complex.reCLM.hasFDerivAt.comp z (hf_diff z).hasFDerivAt
    change HasFDerivAt u _ z at hc
    rw [hc.fderiv]; rfl
  have hw_fderiv (z : ι → ℂ) (e : ι → ℂ) :
      fderiv ℝ w z e = Complex.imCLM (fderiv ℝ f z e) := by
    have hc := Complex.imCLM.hasFDerivAt.comp z (hf_diff z).hasFDerivAt
    change HasFDerivAt w _ z at hc
    rw [hc.fderiv]; rfl
  have hu_d1 : ∀ i, MemLp (fun z ↦ fderiv ℝ u z (Pi.single i 1)) 2 ν := fun i ↦ by
    simp_rw [hu_fderiv]; exact Complex.reCLM.comp_memLp' (hd_mem i)
  have hu_dI : ∀ i, MemLp (fun z ↦ fderiv ℝ u z (Complex.I • Pi.single i 1)) 2 ν := fun i ↦ by
    simp_rw [hu_fderiv]; exact Complex.reCLM.comp_memLp' (hdI_mem i)
  have hw_d1 : ∀ i, MemLp (fun z ↦ fderiv ℝ w z (Pi.single i 1)) 2 ν := fun i ↦ by
    simp_rw [hw_fderiv]; exact Complex.imCLM.comp_memLp' (hd_mem i)
  have hw_dI : ∀ i, MemLp (fun z ↦ fderiv ℝ w z (Complex.I • Pi.single i 1)) 2 ν := fun i ↦ by
    simp_rw [hw_fderiv]; exact Complex.imCLM.comp_memLp' (hdI_mem i)
  have hmean_re : (∫ y, f y ∂ν).re = ∫ y, u y ∂ν := by
    simpa only [Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm (hfm.integrable one_le_two)).symm
  have hmean_im : (∫ y, f y ∂ν).im = ∫ y, w y ∂ν := by
    simpa only [Complex.imCLM_apply] using
      (Complex.imCLM.integral_comp_comm (hfm.integrable one_le_two)).symm
  have hdecomp : ∫ z, ‖f z - ∫ y, f y ∂ν‖ ^ 2 ∂ν = variance u ν + variance w ν := by
    have hpt : (fun z ↦ ‖f z - ∫ y, f y ∂ν‖ ^ 2) =
        fun z ↦ (u z - ∫ y, u y ∂ν) ^ 2 + (w z - ∫ y, w y ∂ν) ^ 2 := by
      funext z
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        hmean_re, hmean_im, sq, sq]
    have h1 : Integrable (fun z ↦ (u z - ∫ y, u y ∂ν) ^ 2) ν :=
      (hu_mem.sub (memLp_const _)).integrable_sq
    have h2 : Integrable (fun z ↦ (w z - ∫ y, w y ∂ν) ^ 2) ν :=
      (hw_mem.sub (memLp_const _)).integrable_sq
    rw [hpt, integral_add h1 h2, ← variance_eq_integral hu_mem.aemeasurable,
      ← variance_eq_integral hw_mem.aemeasurable]
  have hPu := real_part_poincare_diagonal v hu_cd hu_mem hu_d1 hu_dI
  have hPw := real_part_poincare_diagonal v hw_cd hw_mem hw_d1 hw_dI
  rw [hdecomp]
  refine (add_le_add hPu hPw).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_u : Integrable (fun z ↦
      fderiv ℝ u z (Pi.single i 1) ^ 2 + fderiv ℝ u z (Complex.I • Pi.single i 1) ^ 2) ν :=
    (hu_d1 i).integrable_sq.add (hu_dI i).integrable_sq
  have hint_w : Integrable (fun z ↦
      fderiv ℝ w z (Pi.single i 1) ^ 2 + fderiv ℝ w z (Complex.I • Pi.single i 1) ^ 2) ν :=
    (hw_d1 i).integrable_sq.add (hw_dI i).integrable_sq
  rw [← mul_add, ← integral_add hint_u hint_w]
  have hintegrand : (fun z ↦
      (fderiv ℝ u z (Pi.single i 1) ^ 2 + fderiv ℝ u z (Complex.I • Pi.single i 1) ^ 2) +
        (fderiv ℝ w z (Pi.single i 1) ^ 2 + fderiv ℝ w z (Complex.I • Pi.single i 1) ^ 2)) =
      fun z ↦ 2 * (‖TauCeti.wirtingerDeriv f z (Pi.single i 1)‖ ^ 2 +
        ‖TauCeti.conjWirtingerDeriv f z (Pi.single i 1)‖ ^ 2) := by
    funext z
    rw [hu_fderiv, hu_fderiv, hw_fderiv, hw_fderiv, wirtinger_norm_sq_parallelogram]
    ring
  rw [hintegrand, integral_const_mul]
  ring

/-- **Complex Gaussian Poincaré inequality (isotropic covariance, `ℂ`-valued):**
for `z ~ CN(0, v I)` and `f : (ι → ℂ) → ℂ` of class `C¹`,
`𝔼[‖f(z) - 𝔼f‖²] ≤ v ∑_i 𝔼[‖∂f(z)(e_i)‖² + ‖\bar∂f(z)(e_i)‖²]`. -/
theorem integral_norm_sub_integral_sq_le_properComplex
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℝ≥0)
    {f : (ι → ℂ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hfm : MemLp f 2 (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hdw : ∀ i, MemLp (fun z ↦ TauCeti.wirtingerDeriv f z (Pi.single i 1)) 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hdc : ∀ i, MemLp (fun z ↦ TauCeti.conjWirtingerDeriv f z (Pi.single i 1)) 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1))) :
    ∫ z, ‖f z - ∫ y, f y ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)‖ ^ 2
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) ≤
      (v : ℝ) * ∑ i : ι, ∫ z,
        (‖TauCeti.wirtingerDeriv f z (Pi.single i 1)‖ ^ 2 +
          ‖TauCeti.conjWirtingerDeriv f z (Pi.single i 1)‖ ^ 2)
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) := by
  have hdiag : ((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal fun _ : ι ↦ ((v : ℝ) : ℂ) := by
    ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
  simp_rw [hdiag] at hfm hdw hdc ⊢
  rw [Finset.mul_sum]
  exact integral_norm_sub_integral_sq_le_properComplex_diagonal (fun _ ↦ v) hf hfm hdw hdc

/-- **Complex Gaussian Poincaré inequality (diagonal covariance, `ℝ`-valued):**
for `z ~ CN(0, diag(v))` and `f : (ι → ℂ) → ℝ` of class `C¹`,
`Var(f) ≤ 2 ∑_i v_i 𝔼[‖∂f(z)(e_i)‖²]`. -/
theorem variance_le_properComplex_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0)
    {f : (ι → ℂ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfm : MemLp f 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))))
    (hdw : ∀ i, MemLp (fun z ↦ TauCeti.wirtingerDeriv (fun y ↦ (f y : ℂ)) z (Pi.single i 1)) 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ)))) :
    let ν := properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun j ↦ ((v j : ℝ) : ℂ))
    variance f ν ≤ 2 * ∑ i : ι, (v i : ℝ) *
      ∫ z, ‖TauCeti.wirtingerDeriv (fun y ↦ (f y : ℂ)) z (Pi.single i 1)‖ ^ 2 ∂ν := by
  intro ν
  let g : (ι → ℂ) → ℂ := fun z ↦ (f z : ℂ)
  have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hf
  have hg_mem : MemLp g 2 ν := Complex.ofRealCLM.comp_memLp' hfm
  have hcw : ∀ i, (fun z ↦ TauCeti.conjWirtingerDeriv g z (Pi.single i 1)) =
      fun z ↦ star (TauCeti.wirtingerDeriv g z (Pi.single i 1)) := fun i ↦ by
    funext z; exact TauCeti.conjWirtingerDeriv_ofReal_comp_apply f z (Pi.single i 1)
  have hdc : ∀ i, MemLp (fun z ↦ TauCeti.conjWirtingerDeriv g z (Pi.single i 1)) 2 ν := fun i ↦ by
    rw [hcw i]; exact (hdw i).star
  have hP := integral_norm_sub_integral_sq_le_properComplex_diagonal v hg_cd hg_mem hdw hdc
  have hmean : ∫ y, g y ∂ν = ((∫ y, f y ∂ν : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integral_comp_comm (hfm.integrable one_le_two)
  have hvar : variance f ν = ∫ z, ‖g z - ∫ y, g y ∂ν‖ ^ 2 ∂ν := by
    rw [variance_eq_integral hfm.aemeasurable, hmean]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [g, ν]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hvar]
  refine hP.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm_eq : (fun z ↦
      ‖TauCeti.wirtingerDeriv g z (Pi.single i 1)‖ ^ 2 +
        ‖TauCeti.conjWirtingerDeriv g z (Pi.single i 1)‖ ^ 2) =
      fun z ↦ 2 * ‖TauCeti.wirtingerDeriv g z (Pi.single i 1)‖ ^ 2 := by
    funext z; rw [congrFun (hcw i) z, norm_star]; ring
  rw [hnorm_eq, integral_const_mul]
  ring

/-- **Complex Gaussian Poincaré inequality (isotropic covariance, `ℝ`-valued):**
for `z ~ CN(0, v I)` and `f : (ι → ℂ) → ℝ` of class `C¹`,
`Var(f) ≤ 2 v ∑_i 𝔼[‖∂f(z)(e_i)‖²]`. -/
theorem variance_le_properComplex
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℝ≥0)
    {f : (ι → ℂ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfm : MemLp f 2 (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)))
    (hdw : ∀ i, MemLp (fun z ↦ TauCeti.wirtingerDeriv (fun y ↦ (f y : ℂ)) z (Pi.single i 1)) 2
      (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1))) :
    variance f (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)) ≤
      2 * (v : ℝ) * ∑ i : ι, ∫ z,
        ‖TauCeti.wirtingerDeriv (fun y ↦ (f y : ℂ)) z (Pi.single i 1)‖ ^ 2
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) := by
  have hdiag : ((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal fun _ : ι ↦ ((v : ℝ) : ℂ) := by
    ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
  simp_rw [hdiag] at hfm hdw ⊢
  rw [mul_assoc, Finset.mul_sum]
  exact variance_le_properComplex_diagonal (fun _ ↦ v) hf hfm hdw

end ComplexGaussianPoincare

end ProbabilityTheory

