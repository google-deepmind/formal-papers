/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# Kernel Power Series, Scalar RKHS Structure, Schwarz Conjugation, and Sharp Uniform Bounds

Develops the kernel power series `Complex.weightedKernelSeries`, analyticity and termwise
differentiation on the open unit disc `Metric.ball (0 : ℂ) 1`, canonical weight examples (Hardy,
Bergman, polynomial-scale weights, and the exponential counterexample $w_n = 2^{-n}$), the
scalar reproducing kernel Hilbert space structure `RKHS ℂ (WeightedHardySpace w) ℂ ℂ`, explicit
reproducing kernel continuity and density, the Schwarz conjugation involution
`Complex.WeightedHardySpace.schwarzConj`, and the sharp uniform supremum inequality on
$\overline{\mathbb{D}}$ when $\sum_{n=0}^\infty w_n^{-1} < \infty$.

## Main declarations

* `Complex.weightedKernelSeries`, `Complex.weightedKernelSeries_def`,
  `Complex.weightedKernelSeries_zero`, `Complex.IsDiscWeight.summable_inv_mul_real_pow`,
  `Complex.isDiscWeight_iff_summable_ofReal_pow`,
  `Complex.IsDiscWeight.hasFPowerSeriesOnBall_weightedKernelSeries`,
  `Complex.IsDiscWeight.differentiableOn_weightedKernelSeries`,
  `Complex.IsDiscWeight.hasDerivAt_weightedKernelSeries`,
  `Complex.IsDiscWeight.deriv_weightedKernelSeries_zero`,
  `Complex.IsDiscWeight.re_weightedKernelSeries_ofReal_ge`,
  `Complex.weightedKernelSeries_const_one`, `Complex.weightedKernelSeries_bergman`,
  `Complex.isDiscWeight_nat_add_rpow_div`, `Complex.summable_half_pow_exp_counterexample`:
  kernel power series, analyticity and termwise differentiation, Hardy/Bergman closed forms,
  polynomial-scale admissibility, and the exponential non-example.
* `Complex.WeightedHardySpace.evalAtCLM`, `Complex.WeightedHardySpace.evalAtCLM_apply`,
  `Complex.WeightedHardySpace.rkhs`, `Complex.WeightedHardySpace.rkhs_coe_apply`,
  `Complex.WeightedHardySpace.continuous_reproducingKernel`,
  `Complex.WeightedHardySpace.continuousOn_reproducingKernel`,
  `Complex.WeightedHardySpace.dense_span_reproducingKernel`,
  `Complex.WeightedHardySpace.kerFun_eq_reproducingKernel`:
  extended point-evaluation functionals, scalar `RKHS` instance on `WeightedHardySpace w`,
  reproducing-kernel continuity and density, and identification with `RKHS.kerFun`.
* `Complex.WeightedHardySpace.differentiableOn_conj_conj`,
  `Complex.WeightedHardySpace.summable_coeff_conj_conj`,
  `Complex.WeightedHardySpace.schwarzConj`,
  `Complex.WeightedHardySpace.schwarzConj_def`,
  `Complex.WeightedHardySpace.schwarzConj_apply`,
  `Complex.WeightedHardySpace.schwarzConj_symm`,
  `Complex.WeightedHardySpace.isConjugation_schwarzConj`,
  `Complex.WeightedHardySpace.coeff_schwarzConj`,
  `Complex.WeightedHardySpace.schwarzConj_hilbertBasis`,
  `Complex.WeightedHardySpace.schwarzConj_reproducingKernel`,
  `Complex.WeightedHardySpace.inner_schwarzConj`,
  `Complex.WeightedHardySpace.schwarzConj_weightedEll2Iso`:
  Schwarz conjugation involution and its compatibility with Taylor coefficients, Hilbert basis,
  reproducing kernels, and coordinate conjugation on `ℓ²(ℕ, ℂ)`.
* `Complex.WeightedHardySpace.summable_norm_coeff_of_inv_summable`,
  `Complex.WeightedHardySpace.tsum_norm_coeff_le_sqrt_tsum_inv`,
  `Complex.WeightedHardySpace.norm_apply_le_sqrt_tsum_inv`,
  `Complex.WeightedHardySpace.tendstoUniformlyOn_partialSum_closedBall`,
  `Complex.WeightedHardySpace.continuousOn_taylorSeries_closedBall`,
  `Complex.WeightedHardySpace.sharpSupWitness`,
  `Complex.WeightedHardySpace.sharpSupWitness_ne_zero`,
  `Complex.WeightedHardySpace.norm_sharpSupWitness_sq`,
  `Complex.WeightedHardySpace.tendsto_sharpSupWitness_one`:
  uniform convergence on `Metric.closedBall (0 : ℂ) 1` and sharp supremum bound when
  `∑' n, (w n)⁻¹ < ∞`.

## References

* Molla Basir Ahamed, Taimur Rahman, *Complex symmetric weighted composition operators on the
  space $\mathcal{H}^2_2(\mathbb{D})$*, arXiv:2311.15192 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex

/-! ### Kernel Power Series and Weight Examples -/

section KernelSeriesAndWeights

/-- Kernel power series $S_w(\zeta) = \sum_{n=0}^\infty w_n^{-1} \zeta^n$ associated with a
weight sequence `w : ℕ → ℝ`. -/
def weightedKernelSeries (w : ℕ → ℝ) (ζ : ℂ) : ℂ :=
  ∑' n : ℕ, ((w n : ℂ)⁻¹) * ζ ^ n

/-- Definitional expansion of `Complex.weightedKernelSeries`. -/
theorem weightedKernelSeries_def (w : ℕ → ℝ) (ζ : ℂ) :
    weightedKernelSeries w ζ = ∑' n : ℕ, ((w n : ℂ)⁻¹) * ζ ^ n :=
  rfl

/-- Evaluation of `Complex.weightedKernelSeries` at `0`. -/
@[simp, grind =]
theorem weightedKernelSeries_zero (w : ℕ → ℝ) :
    weightedKernelSeries w 0 = (w 0 : ℂ)⁻¹ := by
  rw [weightedKernelSeries_def]
  refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
  · rw [zero_pow hn, mul_zero]
  · simp

/-- For a disc weight `w` and `0 ≤ t < 1`, the real series `n ↦ (w n)⁻¹ * t ^ n` is summable. -/
theorem IsDiscWeight.summable_inv_mul_real_pow {w : ℕ → ℝ} [IsDiscWeight w] {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) : Summable fun n : ℕ ↦ (w n)⁻¹ * t ^ n := by
  have hsqrt_mem : Real.sqrt t ∈ Ico (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg t, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)⟩
  refine (IsDiscWeight.summable_pow_two_mul_div (β := w) hsqrt_mem).congr fun n ↦ ?_
  rw [pow_mul, Real.sq_sqrt ht0, div_eq_mul_inv, mul_comm]

/-- A sequence `w : ℕ → ℝ` is a disc weight iff every `w n > 0` and
`n ↦ (w n : ℂ)⁻¹ * (t : ℂ) ^ n` is summable for all `0 ≤ t < 1`. -/
theorem isDiscWeight_iff_summable_ofReal_pow (w : ℕ → ℝ) :
    IsDiscWeight w ↔ (∀ n : ℕ, 0 < w n) ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 → Summable fun n : ℕ ↦ ((w n : ℂ)⁻¹) * (t : ℂ) ^ n := by
  refine ⟨fun hw ↦ ⟨fun n ↦ @IsDiscWeight.pos w hw n, fun t ht0 ht1 ↦ ?_⟩, fun ⟨hpos, h⟩ ↦ ?_⟩
  · have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hsqrt_lt : Real.sqrt t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
    have hr :=
      (@IsDiscWeight.summable_pow_two_mul_div w hw (Real.sqrt t) ⟨hsqrt_nn, hsqrt_lt⟩).congr
        fun n ↦ by rw [pow_mul, Real.sq_sqrt ht0, div_eq_mul_inv, mul_comm]
    refine (Complex.summable_ofReal.mpr hr).congr fun n ↦ ?_
    push_cast
    rfl
  · rw [isDiscWeight_iff_summable_pow_two_mul_div hpos]
    intro r hr
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hc := Complex.summable_ofReal.mp <| (h (r ^ 2) hr2_nn hr2_lt).congr fun n ↦ by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact hc.congr fun n ↦ by rw [pow_mul, div_eq_mul_inv, mul_comm]

/-- For a disc weight `w` and `ζ ∈ Metric.ball (0 : ℂ) 1`, the kernel series terms
`((w n : ℂ)⁻¹) * ζ ^ n` are absolutely summable. -/
theorem IsDiscWeight.summable_norm_weightedKernelSeries {w : ℕ → ℝ} [IsDiscWeight w] {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) : Summable fun n : ℕ ↦ ‖((w n : ℂ)⁻¹) * ζ ^ n‖ := by
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  refine (IsDiscWeight.summable_inv_mul_real_pow (w := w) (norm_nonneg ζ) hζ_lt).congr fun n ↦ ?_
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg (IsDiscWeight.nonneg n), norm_pow]

/-- For a disc weight `w` and `ζ ∈ Metric.ball (0 : ℂ) 1`, the kernel series terms
`((w n : ℂ)⁻¹) * ζ ^ n` are summable. -/
theorem IsDiscWeight.summable_weightedKernelSeries {w : ℕ → ℝ} [IsDiscWeight w] {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) : Summable fun n : ℕ ↦ ((w n : ℂ)⁻¹) * ζ ^ n :=
  (IsDiscWeight.summable_norm_weightedKernelSeries hζ).of_norm

/-- On `Metric.ball (0 : ℂ) 1`, `Complex.weightedKernelSeries w` has power series expansion
`FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ((w n : ℂ)⁻¹)` at `0`. -/
theorem IsDiscWeight.hasFPowerSeriesOnBall_weightedKernelSeries {w : ℕ → ℝ} [IsDiscWeight w] :
    HasFPowerSeriesOnBall (weightedKernelSeries w)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ((w n : ℂ)⁻¹)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ((w n : ℂ)⁻¹)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr)
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine (IsDiscWeight.summable_inv_mul_real_pow (w := w) r.coe_nonneg hr1).congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_inv,
      Complex.norm_of_nonneg (IsDiscWeight.nonneg n)]
  have hps : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hsum : p.sum = weightedKernelSeries w := by
    funext ζ
    rw [FormalMultilinearSeries.sum, weightedKernelSeries_def]
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rwa [hsum] at hps

/-- For a disc weight `w`, `Complex.weightedKernelSeries w` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscWeight.differentiableOn_weightedKernelSeries {w : ℕ → ℝ} [IsDiscWeight w] :
    DifferentiableOn ℂ (weightedKernelSeries w) (ball (0 : ℂ) 1) := by
  intro ζ hζ
  have hmem : ζ ∈ eball (0 : ℂ) 1 := by simpa [← ENNReal.coe_one, Metric.eball_coe] using hζ
  exact ((IsDiscWeight.hasFPowerSeriesOnBall_weightedKernelSeries (w := w)).analyticAt_of_mem
    hmem).differentiableAt.differentiableWithinAt

/-- For a disc weight `w`, `Complex.weightedKernelSeries w` is continuous on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscWeight.continuousOn_weightedKernelSeries {w : ℕ → ℝ} [IsDiscWeight w] :
    ContinuousOn (weightedKernelSeries w) (ball (0 : ℂ) 1) :=
  (IsDiscWeight.differentiableOn_weightedKernelSeries (w := w)).continuousOn

/-- Termwise derivative of `Complex.weightedKernelSeries w` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscWeight.hasDerivAt_weightedKernelSeries {w : ℕ → ℝ} [IsDiscWeight w] {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    HasDerivAt (weightedKernelSeries w)
      (∑' n : ℕ, ((n + 1 : ℂ) * ((w (n + 1) : ℂ)⁻¹)) * ζ ^ n) ζ := by
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  let r₀ : ℝ := (1 + ‖ζ‖) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [norm_nonneg ζ]
  have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; linarith
  have hζ_ball : ζ ∈ ball (0 : ℂ) r₀ := by
    rw [mem_ball_zero_iff]
    dsimp only [r₀]
    linarith
  let s : ℝ := (1 + r₀) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hr₀_lt_s : r₀ < s := by dsimp only [s]; linarith
  have hs_lt : s < 1 := by dsimp only [s]; linarith
  have hsum_s : Summable fun n : ℕ ↦ (w n)⁻¹ * s ^ n :=
    IsDiscWeight.summable_inv_mul_real_pow (w := w) hs_pos.le hs_lt
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n : ℕ, (w (n + 1))⁻¹ * s ^ (n + 1) ≤ C := by
    refine ⟨∑' k : ℕ, (w k)⁻¹ * s ^ k, fun n ↦ ?_⟩
    exact hsum_s.le_tsum (n + 1) fun k _ ↦ mul_nonneg (inv_nonneg.mpr (IsDiscWeight.nonneg k))
      (pow_nonneg hs_pos.le k)
  have hgeom : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * (r₀ / s) ^ n := by
    have hrs : ‖r₀ / s‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg hr₀_pos.le hs_pos.le)]
      exact (div_lt_one hs_pos).mpr hr₀_lt_s
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hrs
    have h2 := summable_geometric_of_lt_one (div_nonneg hr₀_pos.le hs_pos.le)
      ((div_lt_one hs_pos).mpr hr₀_lt_s)
    exact (h1.add h2).congr fun n ↦ by simp only [pow_one]; ring
  let g : ℕ → ℂ → ℂ := fun n z ↦ ((w n : ℂ)⁻¹) * z ^ n
  let g' : ℕ → ℂ → ℂ := fun n z ↦
    match n with
    | 0 => 0
    | m + 1 => ((m + 1 : ℂ) * ((w (m + 1) : ℂ)⁻¹)) * z ^ m
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => (C * s⁻¹) * (((m : ℝ) + 1) * (r₀ / s) ^ m)
  have hu : Summable u := by
    refine ((summable_nat_add_iff 1).mp ?_)
    exact (hgeom.mul_left (C * s⁻¹)).congr fun m ↦ rfl
  have hg_deriv : ∀ n z, z ∈ ball (0 : ℂ) r₀ → HasDerivAt (g n) (g' n z) z := fun n z _ ↦ by
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const z ((w 0 : ℂ)⁻¹)
    | succ m =>
      have hp := (hasDerivAt_pow (m + 1) z).const_mul ((w (m + 1) : ℂ)⁻¹)
      convert hp using 1
      dsimp only [g']
      push_cast
      ring
  have hg'_bound : ∀ n z, z ∈ ball (0 : ℂ) r₀ → ‖g' n z‖ ≤ u n := fun n z hz ↦ by
    cases n with
    | zero => simp [g', u]
    | succ m =>
      have hz_lt : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      have hm1_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hm1_eq : ‖(m + 1 : ℂ)‖ = (m : ℝ) + 1 := by
        rw [show (m + 1 : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg hm1_nn]
      calc
        ‖g' (m + 1) z‖
            = ((m : ℝ) + 1) * (w (m + 1))⁻¹ * ‖z‖ ^ m := by
              dsimp only [g']
              rw [norm_mul, norm_mul, norm_inv, hm1_eq,
                Complex.norm_of_nonneg (IsDiscWeight.nonneg _), norm_pow]
        _ ≤ ((m : ℝ) + 1) * (w (m + 1))⁻¹ * r₀ ^ m := by
              have hmn : 0 ≤ ((m : ℝ) + 1) * (w (m + 1))⁻¹ :=
                mul_nonneg hm1_nn (inv_nonneg.mpr (IsDiscWeight.nonneg _))
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg z) hz_lt.le m) hmn
        _ = ((w (m + 1))⁻¹ * s ^ (m + 1)) * s⁻¹ * (((m : ℝ) + 1) * (r₀ / s) ^ m) := by
              have hs_ne : s ≠ 0 := hs_pos.ne'
              have hpow_eq : r₀ ^ m = s ^ (m + 1) * s⁻¹ * (r₀ / s) ^ m := by
                calc
                  r₀ ^ m = (r₀ / s) ^ m * s ^ m := by
                    rw [div_pow r₀ s m, div_mul_cancel₀ _ (pow_ne_zero m hs_ne)]
                  _ = s ^ (m + 1) * s⁻¹ * (r₀ / s) ^ m := by
                    rw [pow_succ, mul_assoc (s ^ m) s s⁻¹, mul_inv_cancel₀ hs_ne, mul_one,
                      mul_comm]
              calc
                ((m : ℝ) + 1) * (w (m + 1))⁻¹ * r₀ ^ m
                    = ((m : ℝ) + 1) * (w (m + 1))⁻¹ * (s ^ (m + 1) * s⁻¹ * (r₀ / s) ^ m) := by
                        rw [hpow_eq]
                _ = ((w (m + 1))⁻¹ * s ^ (m + 1)) * s⁻¹ * (((m : ℝ) + 1) * (r₀ / s) ^ m) := by
                        ring
        _ ≤ (C * s⁻¹) * (((m : ℝ) + 1) * (r₀ / s) ^ m) := by
              have hfac : 0 ≤ s⁻¹ * (((m : ℝ) + 1) * (r₀ / s) ^ m) := by positivity
              calc
                ((w (m + 1))⁻¹ * s ^ (m + 1)) * s⁻¹ * (((m : ℝ) + 1) * (r₀ / s) ^ m)
                    = ((w (m + 1))⁻¹ * s ^ (m + 1)) *
                        (s⁻¹ * (((m : ℝ) + 1) * (r₀ / s) ^ m)) := by ring
                _ ≤ C * (s⁻¹ * (((m : ℝ) + 1) * (r₀ / s) ^ m)) :=
                      mul_le_mul_of_nonneg_right (hC m) hfac
                _ = u (m + 1) := by dsimp only [u]; ring
  have hg0 : Summable fun n : ℕ ↦ g n (0 : ℂ) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.mem_singleton.not.mp hn
    simp [g, zero_pow hn0]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
    (convex_ball (0 : ℂ) r₀).isPreconnected hg_deriv hg'_bound (mem_ball_self hr₀_pos) hg0 hζ_ball
  have hsum_eq : (∑' n : ℕ, g' n ζ) = ∑' n : ℕ, ((n + 1 : ℂ) * ((w (n + 1) : ℂ)⁻¹)) * ζ ^ n := by
    rw [Summable.tsum_eq_zero_add]
    · simp [g']
    · exact Summable.of_norm_bounded hu fun n ↦ hg'_bound n ζ hζ_ball
  rw [hsum_eq] at hderiv
  exact hderiv

/-- Derivative of `Complex.weightedKernelSeries w` at `0` equals `(w 1 : ℂ)⁻¹`. -/
theorem IsDiscWeight.deriv_weightedKernelSeries_zero {w : ℕ → ℝ} [IsDiscWeight w] :
    deriv (weightedKernelSeries w) 0 = (w 1 : ℂ)⁻¹ := by
  rw [(IsDiscWeight.hasDerivAt_weightedKernelSeries (w := w) (mem_ball_self zero_lt_one)).deriv]
  refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
  · rw [zero_pow hn, mul_zero]
  · simp

/-- Along `ℝ`, `Complex.weightedKernelSeries w (t : ℂ)` is real and equal to the real sum
`∑' n : ℕ, (w n)⁻¹ * t ^ n`. -/
theorem weightedKernelSeries_ofReal_eq (w : ℕ → ℝ) (t : ℝ) :
    weightedKernelSeries w (t : ℂ) = ((∑' n : ℕ, (w n)⁻¹ * t ^ n : ℝ) : ℂ) := by
  rw [weightedKernelSeries_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- Along `[0, 1)`, `(Complex.weightedKernelSeries w (t : ℂ)).re` is bounded below by
`(w 0)⁻¹`. -/
theorem IsDiscWeight.re_weightedKernelSeries_ofReal_ge {w : ℕ → ℝ} [IsDiscWeight w] {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (w 0)⁻¹ ≤ (weightedKernelSeries w (t : ℂ)).re := by
  rw [weightedKernelSeries_ofReal_eq w t, Complex.ofReal_re]
  have hsum := IsDiscWeight.summable_inv_mul_real_pow (w := w) ht0 ht1
  simpa using hsum.le_tsum 0 fun n _ ↦
    mul_nonneg (inv_nonneg.mpr (IsDiscWeight.nonneg n)) (pow_nonneg ht0 n)

/-- For the constant Hardy weight `w n = 1`, `weightedKernelSeries` is the Szegő kernel
`(1 - ζ)⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
theorem weightedKernelSeries_const_one {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    weightedKernelSeries (fun _ : ℕ ↦ (1 : ℝ)) ζ = (1 - ζ)⁻¹ := by
  simp only [weightedKernelSeries_def, Complex.ofReal_one, inv_one, one_mul]
  exact (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hζ)).tsum_eq

/-- For the Bergman weight `w n = (n + 1)⁻¹`, `weightedKernelSeries` is `((1 - ζ) ^ 2)⁻¹` on
`Metric.ball (0 : ℂ) 1`. -/
theorem weightedKernelSeries_bergman {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    weightedKernelSeries (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) ζ = ((1 - ζ) ^ 2)⁻¹ := by
  have h1z : 1 - ζ ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    rw [← h, norm_one] at h1
    exact lt_irrefl 1 h1)
  have hderiv_ker := IsDiscWeight.hasDerivAt_weightedKernelSeries (w := fun _ : ℕ ↦ (1 : ℝ)) hζ
  have hderiv_inv : HasDerivAt (fun z : ℂ ↦ (1 - z)⁻¹) (((1 - ζ) ^ 2)⁻¹) ζ := by
    have hsub : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) ζ := by
      simpa using (hasDerivAt_id ζ).const_sub (1 : ℂ)
    convert hsub.inv h1z using 1
    ring
  have heq : (fun z : ℂ ↦ (1 - z)⁻¹) =ᶠ[𝓝 ζ] weightedKernelSeries (fun _ : ℕ ↦ (1 : ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds hζ] with z hz
    exact (weightedKernelSeries_const_one hz).symm
  have hderiv_eq : (∑' n : ℕ, ((n + 1 : ℂ) * ((1 : ℂ)⁻¹)) * ζ ^ n) = ((1 - ζ) ^ 2)⁻¹ :=
    (hderiv_ker.congr_of_eventuallyEq heq).unique hderiv_inv
  rw [← hderiv_eq, weightedKernelSeries_def]
  refine tsum_congr fun n ↦ ?_
  push_cast
  simp

/-- Every polynomial-scale weight `n ↦ ((n : ℝ) + 2) ^ α / ((n : ℝ) + 1) ^ β` (`α, β : ℝ`)
is an admissible disc weight. -/
theorem isDiscWeight_nat_add_rpow_div (α β : ℝ) :
    IsDiscWeight (fun n : ℕ ↦ ((n : ℝ) + 2) ^ α / ((n : ℝ) + 1) ^ β) := by
  rw [isDiscWeight_iff_summable_pow_two_mul_div fun n ↦
    div_pos (Real.rpow_pos_of_pos (by positivity) α) (Real.rpow_pos_of_pos (by positivity) β)]
  intro r hr
  obtain ⟨k, hk⟩ := exists_nat_ge (|α| + |β|)
  have hk_α : -α ≤ (k : ℝ) :=
    (neg_le_abs α).trans ((le_add_of_nonneg_right (abs_nonneg β)).trans hk)
  have hk_β : β ≤ (k : ℝ) := (le_abs_self β).trans ((le_add_of_nonneg_left (abs_nonneg α)).trans hk)
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg r)]
    nlinarith [hr.1, hr.2]
  have hpow : Summable fun n : ℕ ↦ (3 : ℝ) ^ (2 * k) * ((n : ℝ) ^ (2 * k) * (r ^ 2) ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * k) hr2).mul_left ((3 : ℝ) ^ (2 * k))
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).mpr hpow).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · exact div_nonneg (pow_nonneg hr.1 _) (div_nonneg (Real.rpow_nonneg (by positivity) α)
      (Real.rpow_nonneg (by positivity) β))
  · have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hn2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 2 := by linarith
    have hn1' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by linarith
    have hle_n2 : ((n + 1 : ℕ) : ℝ) + 2 ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := hn1
      linarith
    have hle_n1 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((n + 1 : ℕ) : ℝ) := by linarith
    have hα : (((n + 1 : ℕ) : ℝ) + 2) ^ (-α) ≤ (3 * ((n + 1 : ℕ) : ℝ)) ^ k := by
      calc
        (((n + 1 : ℕ) : ℝ) + 2) ^ (-α)
            ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hn2 hk_α
        _ = (((n + 1 : ℕ) : ℝ) + 2) ^ k := Real.rpow_natCast _ k
        _ ≤ (3 * ((n + 1 : ℕ) : ℝ)) ^ k :=
              pow_le_pow_left₀ (by positivity) hle_n2 k
    have hβ : (((n + 1 : ℕ) : ℝ) + 1) ^ β ≤ (3 * ((n + 1 : ℕ) : ℝ)) ^ k := by
      calc
        (((n + 1 : ℕ) : ℝ) + 1) ^ β
            ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1' hk_β
        _ = (((n + 1 : ℕ) : ℝ) + 1) ^ k := Real.rpow_natCast _ k
        _ ≤ (3 * ((n + 1 : ℕ) : ℝ)) ^ k :=
              pow_le_pow_left₀ (by positivity) hle_n1 k
    have hinv_le : ((((n + 1 : ℕ) : ℝ) + 2) ^ α / (((n + 1 : ℕ) : ℝ) + 1) ^ β)⁻¹ ≤
        (3 : ℝ) ^ (2 * k) * ((n + 1 : ℕ) : ℝ) ^ (2 * k) := by
      calc
        ((((n + 1 : ℕ) : ℝ) + 2) ^ α / (((n + 1 : ℕ) : ℝ) + 1) ^ β)⁻¹
            = (((n + 1 : ℕ) : ℝ) + 1) ^ β * (((n + 1 : ℕ) : ℝ) + 2) ^ (-α) := by
                rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
        _ ≤ (3 * ((n + 1 : ℕ) : ℝ)) ^ k * (3 * ((n + 1 : ℕ) : ℝ)) ^ k :=
              mul_le_mul hβ hα (Real.rpow_nonneg (by positivity) _) (pow_nonneg (by positivity) k)
        _ = (3 : ℝ) ^ (2 * k) * ((n + 1 : ℕ) : ℝ) ^ (2 * k) := by
              rw [← pow_add, ← two_mul, mul_pow]
    calc
      r ^ (2 * (n + 1)) / ((((n + 1 : ℕ) : ℝ) + 2) ^ α / (((n + 1 : ℕ) : ℝ) + 1) ^ β)
          = ((((n + 1 : ℕ) : ℝ) + 2) ^ α / (((n + 1 : ℕ) : ℝ) + 1) ^ β)⁻¹ *
              r ^ (2 * (n + 1)) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((3 : ℝ) ^ (2 * k) * ((n + 1 : ℕ) : ℝ) ^ (2 * k)) * r ^ (2 * (n + 1)) :=
            mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hr.1 _)
      _ = (3 : ℝ) ^ (2 * k) * (((n + 1 : ℕ) : ℝ) ^ (2 * k) * (r ^ 2) ^ (n + 1)) := by
            rw [pow_mul]; ring

/-- The sequence $a_n = 2^{n/2} / (n + 1)$ is square-summable against the non-admissible weight
$w_n = 2^{-n}$, while $\sum_{n=0}^\infty a_n z^n$ diverges whenever $|z| > 1/\sqrt{2}$. -/
theorem summable_half_pow_exp_counterexample :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n *
      ‖(((2 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)‖ ^ 2) ∧
    ∀ z : ℂ, 1 / Real.sqrt 2 < ‖z‖ →
      ¬ Summable fun n : ℕ ↦ (((2 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) + 1) : ℝ) : ℂ) * z ^ n := by
  have hrpow_sq : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = 1 := fun n ↦ by
    have h2 : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
        Real.rpow_natCast]
    rw [h2, one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)]
  refine ⟨?_, fun z hz hsum ↦ ?_⟩
  · have hp2 : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
      have hp : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      refine ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ ?_
      simp [Nat.cast_add, Nat.cast_one]
    refine hp2.congr fun n ↦ ?_
    have ha_nn : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) + 1) := by positivity
    rw [Complex.norm_of_nonneg ha_nn, div_pow ((2 : ℝ) ^ ((n : ℝ) / 2)), ← mul_div_assoc,
      hrpow_sq n, one_div]
  · have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hr_gt : 1 < Real.sqrt 2 * ‖z‖ := by
      calc
        (1 : ℝ) = Real.sqrt 2 * (1 / Real.sqrt 2) := by field_simp [hsqrt_pos.ne']
        _ < Real.sqrt 2 * ‖z‖ := mul_lt_mul_of_pos_left hz hsqrt_pos
    have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (Real.sqrt 2 * ‖z‖) ^ n) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr_gt
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Real.sqrt 2 * ‖z‖) ^ n) atTop (𝓝 0) :=
        (tendsto_pow_const_div_const_pow_of_one_lt 0 hr_gt).congr fun n ↦ by simp only [pow_zero]
      simpa only [pow_one, add_div, zero_add] using h1.add h0
    have hnorm_tend :
        Tendsto (fun n : ℕ ↦ (Real.sqrt 2 * ‖z‖) ^ n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hlim := hsum.tendsto_atTop_zero.norm
      rw [norm_zero] at hlim
      refine hlim.congr fun n ↦ ?_
      have ha_nn : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) + 1) := by positivity
      have h2_eq : (2 : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt 2) ^ n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) n,
          ← Real.rpow_mul (by norm_num)]
        ring_nf
      rw [norm_mul, Complex.norm_of_nonneg ha_nn, norm_pow, h2_eq, mul_pow, div_mul_eq_mul_div]
    have hprod := hnorm_tend.mul hinv_tend
    rw [mul_zero] at hprod
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ by
      have hrn : (Real.sqrt 2 * ‖z‖) ^ n ≠ 0 := (pow_pos (zero_lt_one.trans hr_gt) n).ne'
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hrn, hn1]) hprod
    norm_num at h10

end KernelSeriesAndWeights

namespace WeightedHardySpace

/-! ### Scalar Reproducing Kernel Hilbert Space Structure -/

section ReproducingKernel

/-- Extended continuous point-evaluation functional `f ↦ f u` for arbitrary `u : ℂ` (evaluating to
`0` outside `Metric.ball (0 : ℂ) 1`). -/
def evalAtCLM (w : ℕ → ℝ) [IsDiscWeight w] (u : ℂ) : WeightedHardySpace w →L[ℂ] ℂ := by
  classical
  exact if hu : u ∈ ball (0 : ℂ) 1 then evalCLM w hu else 0

/-- Pointwise evaluation of `evalAtCLM w u`. -/
@[simp, grind =]
theorem evalAtCLM_apply {w : ℕ → ℝ} [IsDiscWeight w] (u : ℂ) (f : WeightedHardySpace w) :
    evalAtCLM w u f = f u := by
  classical
  simp only [evalAtCLM]
  split_ifs with hu
  · exact evalCLM_apply w hu f
  · simp [f.eq_zero_of_notMem hu]

/-- Explicit `RKHS ℂ (WeightedHardySpace w) ℂ ℂ` structure on `WeightedHardySpace w` (provided as
a `def` rather than a global instance so `WeightedHardySpace.instFunLike` remains the unique
global `FunLike` coercion). -/
@[instance_reducible]
def rkhs (w : ℕ → ℝ) [IsDiscWeight w] :
    RKHS ℂ (WeightedHardySpace w) ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi (evalAtCLM w)
  coeCLM_injective f g h := DFunLike.ext f g fun u ↦ by
    simpa [evalAtCLM_apply] using congr_fun h u

/-- Coercion of `f : WeightedHardySpace w` via `@RKHS.coeCLM` agrees with function application. -/
@[simp, grind =]
theorem rkhs_coe_apply {w : ℕ → ℝ} [IsDiscWeight w] (f : WeightedHardySpace w) (u : ℂ) :
    ((rkhs w).coeCLM f) u = f u :=
  evalAtCLM_apply u f

variable {w : ℕ → ℝ} [IsDiscWeight w]

/-- Inside `Metric.ball (0 : ℂ) 1`, `evalAtCLM w u` agrees with `evalCLM w hu`. -/
theorem evalAtCLM_eq_evalCLM {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    evalAtCLM w u = evalCLM w hu := by
  classical
  simp [evalAtCLM, hu]

/-- Outside `Metric.ball (0 : ℂ) 1`, `evalAtCLM w u = 0`. -/
theorem evalAtCLM_of_notMem {u : ℂ} (hu : u ∉ ball (0 : ℂ) 1) :
    evalAtCLM w u = 0 := by
  classical
  simp [evalAtCLM, hu]

/-- Continuity of `u ↦ reproducingKernel w u.2` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuous_reproducingKernel :
    Continuous fun u : ball (0 : ℂ) 1 ↦ reproducingKernel w u.property := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  suffices hsq : Tendsto (fun v : ball (0 : ℂ) 1 ↦
      ‖reproducingKernel w v.property - reproducingKernel w u.property‖ ^ 2) (𝓝 u) (𝓝 0) by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    exact hsqrt.congr fun v ↦ Real.sqrt_sq (norm_nonneg _)
  have hnorm_eq : ∀ v : ball (0 : ℂ) 1,
      ‖reproducingKernel w v.property - reproducingKernel w u.property‖ ^ 2 =
        (weightedKernelSeries w (star v.val * v.val) - weightedKernelSeries w (star u.val * v.val) -
          weightedKernelSeries w (star v.val * u.val) +
          weightedKernelSeries w (star u.val * u.val)).re := fun v ↦ by
    have hre : ‖reproducingKernel w v.property - reproducingKernel w u.property‖ ^ 2 =
        RCLike.re ⟪reproducingKernel w v.property - reproducingKernel w u.property,
          reproducingKernel w v.property - reproducingKernel w u.property⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [RCLike.re_to_complex, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_reproducingKernel_left, inner_reproducingKernel_left,
      inner_reproducingKernel_left, inner_reproducingKernel_left,
      reproducingKernel_apply_of_mem w v.property v.property, reproducingKernel_apply_of_mem w
          u.property v.property,
      reproducingKernel_apply_of_mem w v.property u.property, reproducingKernel_apply_of_mem w
          u.property u.property] at hre
    have hser : ∀ a b : ℂ,
        (∑' n : ℕ, (starRingEnd ℂ a * b) ^ n / (w n : ℂ)) =
          weightedKernelSeries w (star a * b) := fun a b ↦ by
      rw [weightedKernelSeries_def]
      refine tsum_congr fun n ↦ ?_
      rw [div_eq_inv_mul, Complex.star_def]
    rw [hser, hser, hser, hser] at hre
    rw [hre]
    simp only [Complex.sub_re, Complex.add_re]
    ring
  simp_rw [hnorm_eq]
  have hcont : ContinuousOn (weightedKernelSeries w) (ball (0 : ℂ) 1) :=
    IsDiscWeight.continuousOn_weightedKernelSeries
  have hmem : ∀ a b : ball (0 : ℂ) 1, star a.val * b.val ∈ ball (0 : ℂ) 1 := fun a b ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_star]
    nlinarith [norm_nonneg a.val, norm_nonneg b.val, mem_ball_zero_iff.mp a.property,
      mem_ball_zero_iff.mp b.property]
  have hvv : Tendsto (fun v : ball (0 : ℂ) 1 ↦ weightedKernelSeries w (star v.val * v.val))
      (𝓝 u) (𝓝 (weightedKernelSeries w (star u.val * u.val))) :=
    (hcont.continuousAt (isOpen_ball.mem_nhds (hmem u u))).tendsto.comp
      ((continuous_star.comp continuous_subtypeVal).mul continuous_subtypeVal).continuousAt
  have huv : Tendsto (fun v : ball (0 : ℂ) 1 ↦ weightedKernelSeries w (star u.val * v.val))
      (𝓝 u) (𝓝 (weightedKernelSeries w (star u.val * u.val))) :=
    (hcont.continuousAt (isOpen_ball.mem_nhds (hmem u u))).tendsto.comp
      (continuous_const.mul continuous_subtypeVal).continuousAt
  have hvu : Tendsto (fun v : ball (0 : ℂ) 1 ↦ weightedKernelSeries w (star v.val * u.val))
      (𝓝 u) (𝓝 (weightedKernelSeries w (star u.val * u.val))) :=
    (hcont.continuousAt (isOpen_ball.mem_nhds (hmem u u))).tendsto.comp
      ((continuous_star.comp continuous_subtypeVal).mul continuous_const).continuousAt
  have hcomb : Tendsto (fun v : ball (0 : ℂ) 1 ↦
      weightedKernelSeries w (star v.val * v.val) - weightedKernelSeries w (star u.val * v.val) -
        weightedKernelSeries w (star v.val * u.val) + weightedKernelSeries w (star u.val * u.val))
      (𝓝 u) (𝓝 0) := by
    have hsub1 := (hvv.sub huv).sub hvu
    have hadd := hsub1.add (tendsto_const_nhds (x := weightedKernelSeries w (star u.val * u.val)))
    simpa only [sub_self, zero_sub, neg_add_cancel] using hadd
  have hre_lim : Tendsto (fun v : ball (0 : ℂ) 1 ↦
      (weightedKernelSeries w (star v.val * v.val) - weightedKernelSeries w (star u.val * v.val) -
        weightedKernelSeries w (star v.val * u.val) +
        weightedKernelSeries w (star u.val * u.val)).re) (𝓝 u) (𝓝 0) := by
    have h0 : (0 : ℂ).re = 0 := Complex.zero_re
    simpa only [h0, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hcomb
  exact hre_lim

/-- `ContinuousOn` form of continuity of `reproducingKernel` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_reproducingKernel :
    ContinuousOn
      (fun u : ℂ ↦
        (by classical exact if hu : u ∈ ball (0 : ℂ) 1 then reproducingKernel w hu else 0 :
          WeightedHardySpace w))
      (ball (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_reproducingKernel (w := w)).congr fun u ↦ ?_
  dsimp only [Set.domRestrict_apply]
  split_ifs with hu
  · rfl
  · exact absurd u.property hu

/-- The `ℂ`-linear span of the reproducing kernels `{reproducingKernel w hu | u ∈ ball 0 1}` is
dense in `WeightedHardySpace w`. -/
theorem dense_span_reproducingKernel :
    Dense (Submodule.span ℂ
      {reproducingKernel w hu | (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1)} :
        Set (WeightedHardySpace w)) := by
  let S : Submodule ℂ (WeightedHardySpace w) :=
    Submodule.span ℂ {reproducingKernel w hu | (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1)}
  have horth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine ext fun u hu ↦ ?_
    have hmem : reproducingKernel w hu ∈ S :=
      Submodule.subset_span ⟨u, hu, rfl⟩
    rw [← inner_reproducingKernel_left w hu f]
    exact (Submodule.mem_orthogonal S f).mp hf _ hmem
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    ← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top,
    Submodule.top_coe]

/-- Identification of Mathlib's `RKHS.kerFun (WeightedHardySpace w) u 1` (with respect to `rkhs w`)
with `reproducingKernel w hu` for `u ∈ Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem kerFun_eq_reproducingKernel {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    @RKHS.kerFun ℂ _ ℂ ℂ _ _ (WeightedHardySpace w) _ _ (rkhs w) _ _ u 1 =
      reproducingKernel w hu := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [@RKHS.kerFun_inner ℂ _ ℂ ℂ _ _ (WeightedHardySpace w) _ _ (rkhs w),
    RCLike.inner_apply, map_one, mul_one, inner_reproducingKernel_left]
  exact @evalAtCLM_apply w _ u f

/-- Outside `Metric.ball (0 : ℂ) 1`, `RKHS.kerFun (WeightedHardySpace w) u 1` vanishes. -/
@[simp]
theorem kerFun_eq_zero_of_notMem {u : ℂ} (hu : u ∉ ball (0 : ℂ) 1) :
    @RKHS.kerFun ℂ _ ℂ ℂ _ _ (WeightedHardySpace w) _ _ (rkhs w) _ _ u 1 = 0 := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [@RKHS.kerFun_inner ℂ _ ℂ ℂ _ _ (WeightedHardySpace w) _ _ (rkhs w),
    RCLike.inner_apply, map_one, mul_one, inner_zero_left]
  change evalAtCLM w u f = 0
  rw [@evalAtCLM_apply w _ u f]
  exact f.eq_zero_of_notMem hu

/-- Continuity of `u ↦ RKHS.kerFun (WeightedHardySpace w) u 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_kerFun :
    ContinuousOn
      (fun u : ℂ ↦ @RKHS.kerFun ℂ _ ℂ ℂ _ _ (WeightedHardySpace w) _ _ (rkhs w) _ _ u 1)
      (ball (0 : ℂ) 1) := by
  refine (continuousOn_reproducingKernel (w := w)).congr fun u hu ↦ ?_
  rw [kerFun_eq_reproducingKernel hu]
  dsimp only
  split_ifs
  rfl

/-- Pointwise evaluation of the reproducing kernel matrix `RKHS.kernel` on
`Metric.ball (0 : ℂ) 1`. -/
theorem kernel_apply_of_mem {z u : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1) :
    @RKHS.kernel ℂ _ ℂ ℂ _ _ (WeightedHardySpace w) _ _ (rkhs w) _ _ z u 1 =
      weightedKernelSeries w (star u * z) := by
  rw [← @RKHS.kerFun_apply ℂ _ ℂ ℂ _ _ (WeightedHardySpace w) _ _ (rkhs w),
    kerFun_eq_reproducingKernel hu]
  change evalAtCLM w z (reproducingKernel w hu) = weightedKernelSeries w (star u * z)
  rw [evalAtCLM_apply, reproducingKernel_apply_of_mem w hu hz, weightedKernelSeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [div_eq_inv_mul, Complex.star_def]

end ReproducingKernel

/-! ### Schwarz Conjugation Involution -/

section SchwarzConjugation

/-- Holomorphicity of `z ↦ star (f (star z))` on `Metric.ball (0 : ℂ) 1` for
`f : WeightedHardySpace w`. -/
theorem differentiableOn_conj_conj {w : ℕ → ℝ} [IsDiscWeight w] (f : WeightedHardySpace w) :
    DifferentiableOn ℂ (fun z : ℂ ↦ star (f (star z))) (ball (0 : ℂ) 1) := by
  intro z hz
  have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have hd : DifferentiableAt ℂ (⇑(starRingEnd ℂ) ∘ ⇑f ∘ ⇑(starRingEnd ℂ)) z :=
    differentiableAt_conj_conj_iff.mpr
      (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsz))
  exact hd.differentiableWithinAt

private lemma iteratedDeriv_conj_conj (n : ℕ) (g : ℂ → ℂ) :
    iteratedDeriv n (fun z : ℂ ↦ star (g (star z))) =
      fun z : ℂ ↦ star (iteratedDeriv n g (star z)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact deriv_conj_conj (𝕜 := ℂ) (f := iteratedDeriv n g)

/-- Square-summability of weighted Taylor coefficients of `z ↦ star (f (star z))` for
`f : WeightedHardySpace w`. -/
theorem summable_coeff_conj_conj {w : ℕ → ℝ} [IsDiscWeight w] (f : WeightedHardySpace w) :
    Summable fun n : ℕ ↦
      ‖iteratedDeriv n (fun z : ℂ ↦ star (f (star z))) 0 / (n.factorial : ℂ)‖ ^ 2 * w n := by
  refine f.summable_norm_sq_mul.congr fun n ↦ ?_
  rw [iteratedDeriv_conj_conj]
  dsimp only
  rw [star_zero]
  have hfac : star (iteratedDeriv n f 0) / (n.factorial : ℂ) =
      star (iteratedDeriv n f 0 / (n.factorial : ℂ)) := by
    simp
  rw [hfac, norm_star, f.coeff_eq_iteratedDeriv]

/-- The Schwarz conjugation involution `f*(z) = star (f (star z))` as a conjugate-linear isometric
equivalence on `WeightedHardySpace w`. -/
def schwarzConj (w : ℕ → ℝ) [IsDiscWeight w] :
    WeightedHardySpace w ≃ₗᵢ⋆[ℂ] WeightedHardySpace w where
  toFun f :=
    ofHolomorphicOn (fun z : ℂ ↦ star (f (star z))) (differentiableOn_conj_conj f)
      (summable_coeff_conj_conj f)
  invFun f :=
    ofHolomorphicOn (fun z : ℂ ↦ star (f (star z))) (differentiableOn_conj_conj f)
      (summable_coeff_conj_conj f)
  left_inv f := by
    ext z hz
    have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
    rw [ofHolomorphicOn_apply_of_mem _ _ _ hz, ofHolomorphicOn_apply_of_mem _ _ _ hsz, star_star,
      star_star]
  right_inv f := by
    ext z hz
    have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
    rw [ofHolomorphicOn_apply_of_mem _ _ _ hz, ofHolomorphicOn_apply_of_mem _ _ _ hsz, star_star,
      star_star]
  map_add' f g := by
    ext z hz
    rw [add_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      add_apply, star_add]
  map_smul' c f := by
    ext z hz
    rw [smul_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz, smul_apply, star_mul, mul_comm]
    rfl
  norm_map' f := by
    have hsq : ‖ofHolomorphicOn (β := w) (fun z : ℂ ↦ star (f (star z)))
        (differentiableOn_conj_conj f) (summable_coeff_conj_conj f)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [coeff_ofHolomorphicOn, iteratedDeriv_conj_conj]
      dsimp only
      rw [star_zero]
      have hfac : star (iteratedDeriv n f 0) / (n.factorial : ℂ) =
          star (iteratedDeriv n f 0 / (n.factorial : ℂ)) := by
        simp
      rw [hfac, norm_star, f.coeff_eq_iteratedDeriv]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

variable {w : ℕ → ℝ} [IsDiscWeight w]

/-- Definitional expansion of `WeightedHardySpace.schwarzConj`. -/
theorem schwarzConj_def (f : WeightedHardySpace w) (z : ℂ) :
    schwarzConj w f z =
      ofHolomorphicOn (fun ζ : ℂ ↦ star (f (star ζ))) (differentiableOn_conj_conj f)
        (summable_coeff_conj_conj f) z :=
  rfl

/-- Pointwise evaluation of `WeightedHardySpace.schwarzConj` on all of `ℂ`. -/
@[simp, grind =]
theorem schwarzConj_apply (f : WeightedHardySpace w) (z : ℂ) :
    schwarzConj w f z = star (f (star z)) := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [schwarzConj_def, ofHolomorphicOn_apply_of_mem _ _ _ hz]
  · have hsz : star z ∉ ball (0 : ℂ) 1 := by simpa using hz
    rw [schwarzConj_def, ofHolomorphicOn_apply_of_notMem _ _ _ hz, f.eq_zero_of_notMem hsz,
      star_zero]

/-- `WeightedHardySpace.schwarzConj` is its own inverse. -/
@[simp]
theorem schwarzConj_symm : (schwarzConj w).symm = schwarzConj w :=
  rfl

/-- `WeightedHardySpace.schwarzConj` is a conjugation in the sense of
`InnerProductSpace.IsConjugation`. -/
theorem isConjugation_schwarzConj : InnerProductSpace.IsConjugation (schwarzConj w) :=
  fun f ↦ by ext z _; simp

/-- `schwarzConj` conjugates every Taylor coefficient at `0`. -/
@[simp, grind =]
theorem coeff_schwarzConj (f : WeightedHardySpace w) (n : ℕ) :
    (schwarzConj w f).coeff n = star (f.coeff n) := by
  change (ofHolomorphicOn (fun z : ℂ ↦ star (f (star z))) (differentiableOn_conj_conj f)
    (summable_coeff_conj_conj f)).coeff n = star (f.coeff n)
  rw [coeff_ofHolomorphicOn, iteratedDeriv_conj_conj]
  dsimp only
  rw [star_zero, f.coeff_eq_iteratedDeriv]
  simp

/-- Every monomial `monomial w n` is fixed by `schwarzConj`. -/
@[simp]
theorem schwarzConj_monomial (n : ℕ) : schwarzConj w (monomial w n) = monomial w n := by
  refine ext_coeff fun k ↦ ?_
  rw [coeff_schwarzConj, coeff_monomial]
  split_ifs <;> simp

/-- Every orthonormal basis vector `hilbertBasis w n` is fixed by `schwarzConj`. -/
@[simp]
theorem schwarzConj_hilbertBasis (n : ℕ) :
    schwarzConj w (hilbertBasis w n) = hilbertBasis w n := by
  refine ext_coeff fun k ↦ ?_
  rw [coeff_schwarzConj, coeff_hilbertBasis]
  split_ifs with h
  · subst h; simp
  · simp

/-- Action of `schwarzConj` on reproducing kernels: `schwarzConj w K_u = K_{star u}`. -/
@[simp]
theorem schwarzConj_reproducingKernel {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    schwarzConj w (reproducingKernel w hu) =
      reproducingKernel w (by simpa using hu : star u ∈ ball (0 : ℂ) 1) := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_schwarzConj, coeff_reproducingKernel, coeff_reproducingKernel]
  simp

/-- `schwarzConj` reverses complex inner products:
`⟪schwarzConj w f, schwarzConj w g⟫_ℂ = ⟪g, f⟫_ℂ`. -/
theorem inner_schwarzConj (f g : WeightedHardySpace w) :
    ⟪schwarzConj w f, schwarzConj w g⟫_ℂ = ⟪g, f⟫_ℂ :=
  InnerProductSpace.inner_conjLinearIsometryEquiv (schwarzConj w) f g

/-- Adjoint-like inner product identity for `schwarzConj`:
`⟪schwarzConj w f, g⟫_ℂ = ⟪schwarzConj w g, f⟫_ℂ`. -/
theorem inner_schwarzConj_left (f g : WeightedHardySpace w) :
    ⟪schwarzConj w f, g⟫_ℂ = ⟪schwarzConj w g, f⟫_ℂ :=
  (isConjugation_schwarzConj (w := w)).inner_left f g

/-- Intertwining between `schwarzConj` and coordinatewise conjugation `l2CoordConj ℕ` under
`weightedEll2Iso`. -/
theorem schwarzConj_weightedEll2Iso (f : WeightedHardySpace w) :
    weightedEll2Iso w (schwarzConj w f) =
      InnerProductSpace.l2CoordConj ℕ (weightedEll2Iso w f) := by
  ext n
  simp [weightedEll2Iso_apply_apply]

end SchwarzConjugation

/-! ### Sharp Uniform Supremum Inequality under Summable Inverse Weights -/

section SharpSupremum

/-- When `∑' n, (w n)⁻¹ < ∞`, every `f : WeightedHardySpace w` has absolutely summable Taylor
coefficients. -/
theorem summable_norm_coeff_of_inv_summable {w : ℕ → ℝ} [IsDiscWeight w]
    (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) (f : WeightedHardySpace w) :
    Summable fun n : ℕ ↦ ‖f.coeff n‖ := by
  refine ((f.summable_norm_sq_mul.add hinv).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  have hsqrt : 0 < Real.sqrt (w n) := Real.sqrt_pos.mpr (IsDiscWeight.pos n)
  have hamgm : (‖f.coeff n‖ * Real.sqrt (w n)) * (Real.sqrt (w n))⁻¹ ≤
      ((‖f.coeff n‖ * Real.sqrt (w n)) ^ 2 + ((Real.sqrt (w n))⁻¹) ^ 2) / 2 := by
    linarith [sq_nonneg (‖f.coeff n‖ * Real.sqrt (w n) - (Real.sqrt (w n))⁻¹)]
  have hprod : ‖f.coeff n‖ = (‖f.coeff n‖ * Real.sqrt (w n)) * (Real.sqrt (w n))⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ hsqrt.ne', mul_one]
  have hsq1 : (‖f.coeff n‖ * Real.sqrt (w n)) ^ 2 = ‖f.coeff n‖ ^ 2 * w n := by
    rw [mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
  have hsq2 : ((Real.sqrt (w n))⁻¹) ^ 2 = (w n)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
  linarith [hprod, hamgm, hsq1, hsq2]

/-- Cauchy–Schwarz bound for the `ℓ¹` norm of Taylor coefficients when `∑' n, (w n)⁻¹ < ∞`:
`∑' n : ℕ, ‖f.coeff n‖ ≤ Real.sqrt (∑' n : ℕ, (w n)⁻¹) * ‖f‖`. -/
theorem tsum_norm_coeff_le_sqrt_tsum_inv {w : ℕ → ℝ} [IsDiscWeight w]
    (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) (f : WeightedHardySpace w) :
    ∑' n : ℕ, ‖f.coeff n‖ ≤ Real.sqrt (∑' n : ℕ, (w n)⁻¹) * ‖f‖ := by
  have hsum_abs := summable_norm_coeff_of_inv_summable hinv f
  have hfin : ∀ s : Finset ℕ,
      (∑ n ∈ s, ‖f.coeff n‖) ^ 2 ≤ (∑' n : ℕ, (w n)⁻¹) * ‖f‖ ^ 2 := fun s ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun n ↦ (Real.sqrt (w n))⁻¹)
      (fun n ↦ ‖f.coeff n‖ * Real.sqrt (w n))
    have hlhs : (∑ n ∈ s, (Real.sqrt (w n))⁻¹ * (‖f.coeff n‖ * Real.sqrt (w n))) =
        ∑ n ∈ s, ‖f.coeff n‖ := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsqrt : 0 < Real.sqrt (w n) := Real.sqrt_pos.mpr (IsDiscWeight.pos n)
      rw [mul_comm ‖f.coeff n‖, ← mul_assoc, inv_mul_cancel₀ hsqrt.ne', one_mul]
    have h1_eq : (∑ n ∈ s, ((Real.sqrt (w n))⁻¹) ^ 2) = ∑ n ∈ s, (w n)⁻¹ :=
      Finset.sum_congr rfl fun n _ ↦ by rw [inv_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
    have h1 : (∑ n ∈ s, ((Real.sqrt (w n))⁻¹) ^ 2) ≤ ∑' n : ℕ, (w n)⁻¹ := by
      rw [h1_eq]
      exact hinv.sum_le_tsum s fun n _ ↦ inv_nonneg.mpr (IsDiscWeight.nonneg n)
    have h2_eq : (∑ n ∈ s, (‖f.coeff n‖ * Real.sqrt (w n)) ^ 2) =
        ∑ n ∈ s, ‖f.coeff n‖ ^ 2 * w n :=
      Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
    have h2 : (∑ n ∈ s, (‖f.coeff n‖ * Real.sqrt (w n)) ^ 2) ≤ ‖f‖ ^ 2 := by
      rw [h2_eq, norm_sq_eq_tsum]
      exact f.summable_norm_sq_mul.sum_le_tsum s fun n _ ↦
        mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n)
    rw [hlhs] at hcs
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ inv_nonneg.mpr (IsDiscWeight.nonneg _)))
  have hsq_le : (∑' n : ℕ, ‖f.coeff n‖) ^ 2 ≤ (∑' n : ℕ, (w n)⁻¹) * ‖f‖ ^ 2 := by
    have htend : Tendsto (fun s : Finset ℕ ↦ (∑ n ∈ s, ‖f.coeff n‖) ^ 2) atTop
        (𝓝 ((∑' n : ℕ, ‖f.coeff n‖) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.comp hsum_abs.hasSum
    exact le_of_tendsto htend (Eventually.of_forall hfin)
  calc
    ∑' n : ℕ, ‖f.coeff n‖
        = Real.sqrt ((∑' n : ℕ, ‖f.coeff n‖) ^ 2) :=
          (Real.sqrt_sq (tsum_nonneg fun _ ↦ norm_nonneg _)).symm
    _ ≤ Real.sqrt ((∑' n : ℕ, (w n)⁻¹) * ‖f‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (∑' n : ℕ, (w n)⁻¹) * ‖f‖ := by
          rw [Real.sqrt_mul (tsum_nonneg fun _ ↦ inv_nonneg.mpr (IsDiscWeight.nonneg _)),
            Real.sqrt_sq (norm_nonneg f)]

/-- Global uniform pointwise bound `‖f z‖ ≤ Real.sqrt (∑' n, (w n)⁻¹) * ‖f‖` under
`∑' n, (w n)⁻¹ < ∞`. -/
theorem norm_apply_le_sqrt_tsum_inv {w : ℕ → ℝ} [IsDiscWeight w]
    (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) (f : WeightedHardySpace w) (z : ℂ) :
    ‖f z‖ ≤ Real.sqrt (∑' n : ℕ, (w n)⁻¹) * ‖f‖ := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have hsum_z : ∑' n : ℕ, ‖z‖ ^ (2 * n) / w n ≤ ∑' n : ℕ, (w n)⁻¹ := by
      have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
      have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      have hr : ‖z‖ ∈ Ico (0 : ℝ) 1 := ⟨hz_nn, mem_ball_zero_iff.mp hz⟩
      exact (IsDiscWeight.summable_pow_two_mul_div (β := w) hr).tsum_le_tsum
        (fun n ↦ by
          rw [div_eq_mul_inv, mul_comm]
          exact mul_le_of_le_one_right (inv_nonneg.mpr (IsDiscWeight.nonneg n))
            (pow_le_one₀ hz_nn hz_le))
        hinv
    exact (f.norm_apply_le hz).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum_z) (norm_nonneg f))
  · rw [f.eq_zero_of_notMem hz, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)

/-- Uniform convergence of the Taylor partial sums of `f : WeightedHardySpace w` on the closed
unit disc `Metric.closedBall (0 : ℂ) 1` when `∑' n, (w n)⁻¹ < ∞`. -/
theorem tendstoUniformlyOn_partialSum_closedBall {w : ℕ → ℝ} [IsDiscWeight w]
    (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) (f : WeightedHardySpace w) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, f.coeff n * z ^ n)
      (fun z : ℂ ↦ ∑' n : ℕ, f.coeff n * z ^ n) atTop (closedBall (0 : ℂ) 1) := by
  refine tendstoUniformlyOn_tsum_nat (summable_norm_coeff_of_inv_summable hinv f)
    fun n z hz ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz))

/-- The Taylor series of `f : WeightedHardySpace w` is continuous on the closed unit disc
`Metric.closedBall (0 : ℂ) 1` when `∑' n, (w n)⁻¹ < ∞`. -/
theorem continuousOn_taylorSeries_closedBall {w : ℕ → ℝ} [IsDiscWeight w]
    (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) (f : WeightedHardySpace w) :
    ContinuousOn (fun z : ℂ ↦ ∑' n : ℕ, f.coeff n * z ^ n) (closedBall (0 : ℂ) 1) := by
  refine (tendstoUniformlyOn_partialSum_closedBall hinv f).continuousOn
    (Frequently.of_forall fun N ↦ ?_)
  exact (continuous_finsetSum (Finset.range N) fun n _ ↦
    continuous_const.mul (continuous_pow n)).continuousOn

/-- Square-summability of the Taylor coefficients `w_n⁻¹` of `sharpSupWitness`. -/
theorem summable_coeff_sharpSupWitness {w : ℕ → ℝ} [IsDiscWeight w]
    (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) :
    Summable fun n : ℕ ↦ ‖((w n : ℂ)⁻¹)‖ ^ 2 * w n := by
  refine hinv.congr fun n ↦ ?_
  rw [norm_inv, Complex.norm_of_nonneg (IsDiscWeight.nonneg n)]
  field_simp [(IsDiscWeight.pos n).ne']

/-- Extremal witness $f_0(z) = \sum_{n=0}^\infty w_n^{-1} z^n$ ($z \in \mathbb{D}$, `0` outside)
in `WeightedHardySpace w` when `∑' n, (w n)⁻¹ < ∞`. -/
def sharpSupWitness (w : ℕ → ℝ) [IsDiscWeight w]
    (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) : WeightedHardySpace w :=
  ofCoeff (fun n : ℕ ↦ ((w n : ℂ)⁻¹)) (summable_coeff_sharpSupWitness hinv)

variable {w : ℕ → ℝ} [IsDiscWeight w]

/-- Definitional expansion of `WeightedHardySpace.sharpSupWitness`. -/
theorem sharpSupWitness_def (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) (z : ℂ) :
    sharpSupWitness w hinv z = (ball (0 : ℂ) 1).indicator (weightedKernelSeries w) z :=
  rfl

/-- Pointwise evaluation of `sharpSupWitness` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem sharpSupWitness_apply_of_mem {hinv : Summable fun n : ℕ ↦ (w n)⁻¹} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    sharpSupWitness w hinv z = weightedKernelSeries w z := by
  rw [sharpSupWitness_def, indicator_of_mem hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `sharpSupWitness` vanishes. -/
@[grind =]
theorem sharpSupWitness_apply_of_notMem {hinv : Summable fun n : ℕ ↦ (w n)⁻¹} {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    sharpSupWitness w hinv z = 0 := by
  rw [sharpSupWitness_def, indicator_of_notMem hz]

/-- Taylor coefficients of `sharpSupWitness w hinv` at `0`. -/
@[simp, grind =]
theorem coeff_sharpSupWitness {hinv : Summable fun n : ℕ ↦ (w n)⁻¹} (n : ℕ) :
    (sharpSupWitness w hinv).coeff n = (w n : ℂ)⁻¹ :=
  rfl

/-- Exact squared norm of the extremal witness: `‖sharpSupWitness w hinv‖ ^ 2 = ∑' n, (w n)⁻¹`. -/
theorem norm_sharpSupWitness_sq (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) :
    ‖sharpSupWitness w hinv‖ ^ 2 = ∑' n : ℕ, (w n)⁻¹ := by
  rw [norm_sq_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_sharpSupWitness, norm_inv, Complex.norm_of_nonneg (IsDiscWeight.nonneg n)]
  field_simp [(IsDiscWeight.pos n).ne']

/-- The extremal witness `sharpSupWitness w hinv` is nonzero. -/
theorem sharpSupWitness_ne_zero (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) :
    sharpSupWitness w hinv ≠ 0 := by
  intro h0
  have hc0 := congrArg (fun f : WeightedHardySpace w ↦ f.coeff 0) h0
  rw [coeff_sharpSupWitness, coeff_zero] at hc0
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (IsDiscWeight.pos 0).ne') hc0

/-- Radial sharpness at $1^-$:
`‖sharpSupWitness w hinv (r : ℂ)‖ → Real.sqrt (∑' n, (w n)⁻¹) * ‖sharpSupWitness w hinv‖`
as `r → 1⁻`. -/
theorem tendsto_sharpSupWitness_one (hinv : Summable fun n : ℕ ↦ (w n)⁻¹) :
    Tendsto (fun r : ℝ ↦ ‖sharpSupWitness w hinv (r : ℂ)‖) (𝓝[<] 1)
      (𝓝 (Real.sqrt (∑' n : ℕ, (w n)⁻¹) * ‖sharpSupWitness w hinv‖)) := by
  have hlim_sum : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (w n)⁻¹ * r ^ n) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, (w n)⁻¹)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ (w n)⁻¹) hinv (fun n ↦ ?_) ?_
    · have hcont : Continuous fun r : ℝ ↦ (w n)⁻¹ * r ^ n := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with r hr
      intro n
      rw [Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.mpr (IsDiscWeight.nonneg n)) (pow_nonneg hr.1.le n))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (IsDiscWeight.nonneg n))
        (pow_le_one₀ hr.1.le hr.2.le)
  have htarget : Real.sqrt (∑' n : ℕ, (w n)⁻¹) * ‖sharpSupWitness w hinv‖ =
      ∑' n : ℕ, (w n)⁻¹ := by
    have hnorm : ‖sharpSupWitness w hinv‖ = Real.sqrt (∑' n : ℕ, (w n)⁻¹) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sharpSupWitness_sq hinv]
    rw [hnorm, Real.mul_self_sqrt (tsum_nonneg fun n ↦ inv_nonneg.mpr (IsDiscWeight.nonneg n))]
  rw [htarget]
  refine hlim_sum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with r hr
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]
    exact hr.2
  rw [sharpSupWitness_apply_of_mem hr_ball, weightedKernelSeries_ofReal_eq w r,
    Complex.norm_of_nonneg (tsum_nonneg fun n ↦
      mul_nonneg (inv_nonneg.mpr (IsDiscWeight.nonneg n)) (pow_nonneg hr.1.le n))]

end SharpSupremum

end WeightedHardySpace

end Complex
