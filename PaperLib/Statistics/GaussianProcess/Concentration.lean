/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.GaussianProcess.InformationGain
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Statistics.Bayesian.TiltedChannel
import PaperLib.Statistics.Sequential.Ville
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Probability.ConditionalExpectation

/-!
# Self-Normalized Gaussian Process Concentration and Uniform RKHS Confidence Bounds

Anytime-valid kernelized self-normalized noise concentration and uniform reproducing-kernel
Hilbert space (RKHS) posterior confidence bounds for sequential Gaussian process regression under
conditionally sub-Gaussian observation noise (Chowdhury and Gopalan, 2017; Abbasi-Yadkori, Pál,
and Szepesvári, 2011; Ville, 1939), proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.gpSelfNormSq`, `ProbabilityTheory.gpSelfNormSq_succ`,
  `ProbabilityTheory.gpMixtureSupermartingale`: kernelized self-normalized noise quadratic form,
  one-step Schur recursion, and Gaussian-mixture exponential process.
* `ProbabilityTheory.integral_exp_hubbardStratonovich_gaussianReal`,
  `ProbabilityTheory.supermartingale_gpMixtureSupermartingale`,
  `ProbabilityTheory.noiseFiltration`, `ProbabilityTheory.hasCondSubgaussianMGF_noiseFiltration`:
  Hubbard--Stratonovich Gaussian identity, supermartingale theorem, and `iIndepFun` bridge.
* `ProbabilityTheory.measureReal_forall_gpSelfNormSq_le`,
  `ProbabilityTheory.measureReal_forall_abs_sub_gpPostMean_le`,
  `ProbabilityTheory.measureReal_forall_abs_sub_gpPostMean_le_max`,
  `ProbabilityTheory.measureReal_forall_abs_sub_gpPostMean_le_of_one_le_sigma`,
  `ProbabilityTheory.measurable_kernel_of_compactSpace`,
  `ProbabilityTheory.measureReal_forall_abs_sub_gpPostMean_le_of_iIndepFun`: anytime-valid
  self-normalized and uniform RKHS confidence bounds plus compact-domain kernel measurability.
* `ProbabilityTheory.measureReal_forall_abs_sub_gpPostMean_le_zero_noise`,
  `ProbabilityTheory.exists_small_sigma_unscaled_gpPostMean_counterexample`: noiseless base case
  and small-`σ` sharpness witness for the `σ⁻¹` noise scaling.

## References

* Xinzhe Yuan, Zhuo Chen, Jianshu Zhang, Huan Xiong, Nanyang Ye, et al., *Unleashing LLMs in
  Bayesian Optimization: Preference-Guided Framework for Scientific Discovery*, arXiv:2605.17976
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory Matrix Real Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Kernelized self-normalized noise quadratic form and mixture process -/

section SelfNormalizedDefs
variable {X : Type*}

/-- Kernelized self-normalized noise quadratic form
$\|\varepsilon\|_2^2 - \sigma^2 \varepsilon^\top (K_x + \sigma^2 I_\iota)^{-1} \varepsilon$. -/
noncomputable def gpSelfNormSq (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (ε : ι → ℝ) : ℝ :=
  ε ⬝ᵥ ε - σ ^ 2 * (ε ⬝ᵥ ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ ε))

/-- Definitional equation for `ProbabilityTheory.gpSelfNormSq`. -/
theorem gpSelfNormSq_def (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (ε : ι → ℝ) : gpSelfNormSq k σ x ε =
      ε ⬝ᵥ ε - σ ^ 2 * (ε ⬝ᵥ ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ ε)) := by rfl

/-- On an empty index set, `gpSelfNormSq` vanishes. -/
@[simp, grind =]
theorem gpSelfNormSq_empty (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (x : ι → X) (ε : ι → ℝ) : gpSelfNormSq k σ x ε = 0 := by simp [gpSelfNormSq]

/-- At zero observation noise, `gpSelfNormSq` vanishes. -/
@[simp, grind =]
theorem gpSelfNormSq_zero_noise (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) : gpSelfNormSq k σ x 0 = 0 := by simp [gpSelfNormSq]

/-- For positive-semidefinite `k` and `σ ≠ 0`, `gpSelfNormSq k σ x ε` is nonnegative. -/
theorem gpSelfNormSq_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (ε : ι → ℝ) : 0 ≤ gpSelfNormSq k σ x ε :=
  sub_sq_mul_quadForm_nuggetMatrix_inv_nonneg hk hσ x ε

/-- Pointwise bound on the noise posterior mean for `σ ≠ 0`. -/
theorem abs_gpPostMean_le_inv_abs_mul_sqrt_gpSelfNormSq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (ε : ι → ℝ) (z : X) :
    |gpPostMean k σ x ε z| ≤ |σ|⁻¹ * Real.sqrt (gpSelfNormSq k σ x ε) * gpPostStd k σ x z := by
  have hcs := sq_mul_gpPostMean_le_gpPostVar_mul_quadForm hk hσ x ε z
  rw [← gpSelfNormSq_def] at hcs
  have habs := Real.abs_le_sqrt hcs
  rw [abs_mul, Real.sqrt_mul (gpPostVar_nonneg hk hσ x z), ← gpPostStd_def] at habs
  have hpos : 0 < |σ| := abs_pos.mpr hσ
  have hmul := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hpos.le)
  rw [inv_mul_cancel_left₀ hpos.ne'] at hmul; exact hmul.trans_eq (by ring)

/-- Pointwise bound on the noise posterior mean for `0 < σ`. -/
theorem abs_gpPostMean_le_inv_mul_sqrt_gpSelfNormSq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : 0 < σ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (ε : ι → ℝ) (z : X) :
    |gpPostMean k σ x ε z| ≤ σ⁻¹ * Real.sqrt (gpSelfNormSq k σ x ε) * gpPostStd k σ x z := by
  simpa [abs_of_pos hσ] using abs_gpPostMean_le_inv_abs_mul_sqrt_gpSelfNormSq hk hσ.ne' x ε z

/-- **One-step recursion for `gpSelfNormSq`** on `Fin (n + 1)` when `k` is PSD and `σ ≠ 0`. -/
theorem gpSelfNormSq_succ {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    {n : ℕ} (x : Fin (n + 1) → X) (ε : Fin (n + 1) → ℝ) :
    gpSelfNormSq k σ x ε = gpSelfNormSq k σ (x ∘ Fin.castSucc) (ε ∘ Fin.castSucc) +
      (gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last n)) * ε (Fin.last n) ^ 2 +
        2 * σ ^ 2 * gpPostMean k σ (x ∘ Fin.castSucc) (ε ∘ Fin.castSucc) (x (Fin.last n)) *
          ε (Fin.last n) -
        σ ^ 2 * gpPostMean k σ (x ∘ Fin.castSucc) (ε ∘ Fin.castSucc) (x (Fin.last n)) ^ 2) /
      (σ ^ 2 + gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last n))) := by
  set x₀ := x ∘ Fin.castSucc; set ε₀ := ε ∘ Fin.castSucc
  set z := x (Fin.last n); set e := ε (Fin.last n)
  set m := gpPostMean k σ x₀ ε₀ z; set v := gpPostVar k σ x₀ z
  have hden : σ ^ 2 + v ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hσ) (gpPostVar_nonneg hk hσ x₀ z)).ne'
  have hdot : ε ⬝ᵥ ε = ε₀ ⬝ᵥ ε₀ + e ^ 2 := by simp [dotProduct, Fin.sum_univ_castSucc, ε₀, e, sq]
  rw [gpSelfNormSq_def, gpSelfNormSq_def, hdot, quadForm_nuggetMatrix_inv_succ hk hσ x ε]
  change ε₀ ⬝ᵥ ε₀ + e ^ 2 - σ ^ 2 * (ε₀ ⬝ᵥ ((nuggetMatrix (RKHS.gramMatrix k x₀) (σ ^ 2))⁻¹ *ᵥ
    ε₀) + (e - m) ^ 2 / (σ ^ 2 + v)) = ε₀ ⬝ᵥ ε₀ - σ ^ 2 * (ε₀ ⬝ᵥ ((nuggetMatrix
      (RKHS.gramMatrix k x₀) (σ ^ 2))⁻¹ *ᵥ ε₀)) + (v * e ^ 2 + 2 * σ ^ 2 * m * e -
        σ ^ 2 * m ^ 2) / (σ ^ 2 + v)
  field_simp [hden]; ring

/-- Chowdhury--Gopalan Gaussian-mixture exponential process. -/
noncomputable def gpMixtureSupermartingale {Ω : Type*} (k : X → X → ℝ) (σ R : ℝ)
    (x : ℕ → Ω → X) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k (fun i : Fin n ↦ x i ω)).det)⁻¹ *
    Real.exp (gpSelfNormSq k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) / (2 * R ^ 2))

/-- Definitional equation for `ProbabilityTheory.gpMixtureSupermartingale`. -/
theorem gpMixtureSupermartingale_def {Ω : Type*} (k : X → X → ℝ) (σ R : ℝ) (x : ℕ → Ω → X)
    (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : gpMixtureSupermartingale k σ R x ε n ω =
      (Real.sqrt (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k (fun i : Fin n ↦ x i ω)).det)⁻¹ *
        Real.exp (gpSelfNormSq k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) /
          (2 * R ^ 2)) := by rfl

/-- At horizon `n = 0`, `gpMixtureSupermartingale` evaluates to `1`. -/
@[simp, grind =]
theorem gpMixtureSupermartingale_zero {Ω : Type*} (k : X → X → ℝ) (σ R : ℝ) (x : ℕ → Ω → X)
    (ε : ℕ → Ω → ℝ) (ω : Ω) : gpMixtureSupermartingale k σ R x ε 0 ω = 1 := by
  simp [gpMixtureSupermartingale]

/-- Function-level horizon-`0` identity `gpMixtureSupermartingale k σ R x ε 0 = 1`. -/
theorem gpMixtureSupermartingale_zero_fun {Ω : Type*} (k : X → X → ℝ) (σ R : ℝ)
    (x : ℕ → Ω → X) (ε : ℕ → Ω → ℝ) : gpMixtureSupermartingale k σ R x ε 0 = 1 := by ext; simp

/-- Every coordinate of `gpMixtureSupermartingale` is nonnegative everywhere. -/
theorem gpMixtureSupermartingale_nonneg {Ω : Type*} (k : X → X → ℝ) (σ R : ℝ) (x : ℕ → Ω → X)
    (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ gpMixtureSupermartingale k σ R x ε n ω :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

/-- For positive-semidefinite `k`, `gpMixtureSupermartingale` is strictly positive everywhere. -/
theorem gpMixtureSupermartingale_pos {Ω : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (σ R : ℝ) (x : ℕ → Ω → X) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 < gpMixtureSupermartingale k σ R x ε n ω :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr
    (det_one_add_inv_sq_smul_gramMatrix_pos hk σ (fun i : Fin n ↦ x i ω)))) (Real.exp_pos _)

/-- Exponential representation of `gpMixtureSupermartingale` via `gpSampleInfoGain`. -/
theorem gpMixtureSupermartingale_eq_exp {Ω : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (σ R : ℝ) (x : ℕ → Ω → X) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gpMixtureSupermartingale k σ R x ε n ω =
      Real.exp (gpSelfNormSq k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) / (2 * R ^ 2) -
        gpSampleInfoGain k σ (fun i : Fin n ↦ x i ω)) := by
  set D := (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k (fun i : Fin n ↦ x i ω)).det
  have hD : 0 < D := det_one_add_inv_sq_smul_gramMatrix_pos hk σ (fun i : Fin n ↦ x i ω)
  have hsqrt : (Real.sqrt D)⁻¹ = Real.exp (-gpSampleInfoGain k σ (fun i : Fin n ↦ x i ω)) := by
    rw [show -gpSampleInfoGain k σ (fun i : Fin n ↦ x i ω) = Real.log (Real.sqrt D)⁻¹ by
      rw [gpSampleInfoGain_def, Real.log_inv, Real.log_sqrt hD.le]; ring,
      Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hD))]
  rw [gpMixtureSupermartingale_def, hsqrt, ← Real.exp_add]; congr 1; ring

/-- Strict threshold equivalence for `gpMixtureSupermartingale < 1 / δ`. -/
theorem gpMixtureSupermartingale_lt_one_div_iff {Ω : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (σ : ℝ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (x : ℕ → Ω → X) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gpMixtureSupermartingale k σ R x ε n ω < 1 / δ ↔
      gpSelfNormSq k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) <
        2 * R ^ 2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i ω) + Real.log (1 / δ)) := by
  conv_lhs => rw [gpMixtureSupermartingale_eq_exp hk, ← Real.exp_log (one_div_pos.mpr hδ)]
  rw [Real.exp_lt_exp, sub_lt_iff_lt_add', div_lt_iff₀ (by positivity : 0 < 2 * R ^ 2), mul_comm]

/-- Non-strict threshold equivalence for `gpMixtureSupermartingale ≤ 1 / δ`. -/
theorem gpMixtureSupermartingale_le_one_div_iff {Ω : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (σ : ℝ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (x : ℕ → Ω → X) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gpMixtureSupermartingale k σ R x ε n ω ≤ 1 / δ ↔
      gpSelfNormSq k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) ≤
        2 * R ^ 2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i ω) + Real.log (1 / δ)) := by
  conv_lhs => rw [gpMixtureSupermartingale_eq_exp hk, ← Real.exp_log (one_div_pos.mpr hδ)]
  rw [Real.exp_le_exp, sub_le_iff_le_add', div_le_iff₀ (by positivity : 0 < 2 * R ^ 2), mul_comm]

end SelfNormalizedDefs

/-! ### 2. Hubbard--Stratonovich Gaussian identity, supermartingale, and filtration bridge -/

section MixtureSupermartingale
variable {X : Type*}

/-- **Scalar Hubbard--Stratonovich Gaussian integral identity** along
$\xi(z) = m / R^2 + (s / (R \sigma)) z$ under $z \sim \mathcal{N}(0, 1)$. -/
theorem integral_exp_hubbardStratonovich_gaussianReal {σ R : ℝ} (hσ : σ ≠ 0) (hR : R ≠ 0)
    (s m e : ℝ) : (∫ z, Real.exp ((m / R ^ 2 + s / (R * σ) * z) * e -
        R ^ 2 * (m / R ^ 2 + s / (R * σ) * z) ^ 2 / 2) ∂gaussianReal 0 1) =
      (Real.sqrt (1 + σ⁻¹ ^ 2 * s ^ 2))⁻¹ * Real.exp ((s ^ 2 * e ^ 2 + 2 * σ ^ 2 * m * e -
        σ ^ 2 * m ^ 2) / (2 * R ^ 2 * (σ ^ 2 + s ^ 2))) := by
  set c₀ : ℝ := (2 * m * e - m ^ 2) / (2 * R ^ 2)
  set b₀ : ℝ := s / (R * σ) * (e - m); set t₀ : ℝ := σ⁻¹ ^ 2 * s ^ 2
  have ht₀ : 0 < 1 + ((1 : ℝ≥0) : ℝ) * t₀ := by positivity
  have hden : σ ^ 2 + s ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hσ) (sq_nonneg s)).ne'
  have hfun : (fun z : ℝ ↦ Real.exp ((m / R ^ 2 + s / (R * σ) * z) * e -
        R ^ 2 * (m / R ^ 2 + s / (R * σ) * z) ^ 2 / 2)) =
      fun z : ℝ ↦ Real.exp c₀ * Real.exp (b₀ * z - t₀ * z ^ 2 / 2) := by
    ext z; rw [← Real.exp_add]; congr 1; dsimp only [c₀, b₀, t₀]; field_simp [hσ, hR]; ring
  rw [hfun, integral_const_mul, ← tiltedPartitionZ_def, tiltedPartitionZ_gaussianReal 1 ht₀ b₀]
  simp only [NNReal.coe_one, one_mul]
  rw [mul_comm (Real.exp c₀), mul_assoc, ← Real.exp_add]; congr 2; dsimp only [c₀, b₀, t₀]
  have h1t : 1 + σ⁻¹ ^ 2 * s ^ 2 ≠ 0 := by positivity
  field_simp [hσ, hR, hden, h1t]; ring

/-- **Pointwise one-step Gaussian-mixture factorization** of `gpMixtureSupermartingale`. -/
theorem gpMixtureSupermartingale_succ_eq_integral {Ω : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {σ R : ℝ} (hσ : σ ≠ 0) (hR : R ≠ 0)
    (x : ℕ → Ω → X) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    let m := gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) (x n ω)
    let s := gpPostStd k σ (fun i : Fin n ↦ x i ω) (x n ω)
    gpMixtureSupermartingale k σ R x ε (n + 1) ω = gpMixtureSupermartingale k σ R x ε n ω *
      ∫ z, Real.exp ((m / R ^ 2 + s / (R * σ) * z) * ε n ω -
        R ^ 2 * (m / R ^ 2 + s / (R * σ) * z) ^ 2 / 2) ∂gaussianReal 0 1 := by
  intro m s
  set x₀ : Fin n → X := fun i ↦ x i ω; set ε₀ : Fin n → ℝ := fun i ↦ ε i ω
  set x₁ : Fin (n + 1) → X := fun i ↦ x i ω; set ε₁ : Fin (n + 1) → ℝ := fun i ↦ ε i ω
  have hs_sq : s ^ 2 = gpPostVar k σ x₀ (x n ω) := sq_gpPostStd hk hσ x₀ (x n ω)
  have hdet_pos : 0 < (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x₀).det :=
    det_one_add_inv_sq_smul_gramMatrix_pos hk σ x₀
  have hdet_step : (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x₁).det =
      (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x₀).det * (1 + σ⁻¹ ^ 2 * s ^ 2) := by
    rw [det_one_add_inv_sq_smul_gramMatrix_succ hk hσ x₁]
    exact congrArg (_ * ·) (by rw [hs_sq]; rfl)
  have hnorm_step : gpSelfNormSq k σ x₁ ε₁ / (2 * R ^ 2) = gpSelfNormSq k σ x₀ ε₀ / (2 * R ^ 2) +
      (s ^ 2 * ε n ω ^ 2 + 2 * σ ^ 2 * m * ε n ω - σ ^ 2 * m ^ 2) /
        (2 * R ^ 2 * (σ ^ 2 + s ^ 2)) := by
    rw [gpSelfNormSq_succ hk hσ x₁ ε₁]
    change (gpSelfNormSq k σ x₀ ε₀ +
      (gpPostVar k σ x₀ (x n ω) * ε n ω ^ 2 + 2 * σ ^ 2 * m * ε n ω - σ ^ 2 * m ^ 2) /
        (σ ^ 2 + gpPostVar k σ x₀ (x n ω))) / (2 * R ^ 2) = _
    rw [← hs_sq]
    have hden : σ ^ 2 + s ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hσ) (sq_nonneg s)).ne'
    field_simp [hR, hden]
  rw [integral_exp_hubbardStratonovich_gaussianReal hσ hR s m (ε n ω),
    gpMixtureSupermartingale_def k σ R x ε (n + 1) ω, gpMixtureSupermartingale_def k σ R x ε n ω]
  change (Real.sqrt (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x₁).det)⁻¹ *
    Real.exp (gpSelfNormSq k σ x₁ ε₁ / (2 * R ^ 2)) =
    (Real.sqrt (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x₀).det)⁻¹ *
      Real.exp (gpSelfNormSq k σ x₀ ε₀ / (2 * R ^ 2)) * _
  rw [hdet_step, Real.sqrt_mul hdet_pos.le, mul_inv, hnorm_step, Real.exp_add]; ring

private lemma measurable_det_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) : Measurable[m] (fun ω ↦ (A ω).det) := by
  simp_rw [Matrix.det_apply']; refine Finset.measurable_fun_sum _ fun p _ ↦ ?_
  have hp : Measurable[m] (fun ω ↦ ∏ i, A ω (p i) i) := by
    simpa using Finset.measurable_prod (Finset.univ : Finset ι) fun i _ ↦ hA (p i) i
  simpa using hp.const_mul (Equiv.Perm.sign p : ℝ)

private lemma measurable_inv_apply_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) (i j : ι) :
    Measurable[m] (fun ω ↦ (A ω)⁻¹ i j) := by
  have hadj : Measurable[m] (fun ω ↦ (A ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]; refine measurable_det_of_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [measurable_const]
    · simp [Matrix.updateRow_ne hr, hA r c]
  have hinv : ∀ ω, (A ω)⁻¹ i j = ((A ω).det)⁻¹ * (A ω).adjugate i j := fun ω ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [hinv]; exact (measurable_det_of_entries hA).inv.mul hadj

private lemma measurable_quad_nuggetInv {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {k : X → X → ℝ} (σ : ℝ) {x : ℕ → Ω → X}
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω))) (n : ℕ)
    {u v : Fin n → Ω → ℝ} (hu : ∀ i, Measurable[ℱ n] (u i)) (hv : ∀ j, Measurable[ℱ n] (v j)) :
    Measurable[ℱ n] (fun ω ↦ (fun i ↦ u i ω) ⬝ᵥ
      ((nuggetMatrix (RKHS.gramMatrix k (fun r : Fin n ↦ x r ω)) (σ ^ 2))⁻¹ *ᵥ fun j ↦ v j ω)) := by
  have hM : ∀ i j : Fin n, Measurable[ℱ n]
      (fun ω ↦ nuggetMatrix (RKHS.gramMatrix k (fun r : Fin n ↦ x r ω)) (σ ^ 2) i j) := fun i j ↦ by
    have hij : max (i : ℕ) (j : ℕ) ≤ n := max_le i.isLt.le j.isLt.le
    by_cases heq : i = j
    · subst heq
      simpa [nuggetMatrix_apply] using ((hk_meas i i).mono (ℱ.mono hij) le_rfl).add_const _
    · simpa [nuggetMatrix_apply, Matrix.one_apply_ne heq] using
        (hk_meas i j).mono (ℱ.mono hij) le_rfl
  simp_rw [dotProduct, Matrix.mulVec, dotProduct]
  exact Finset.measurable_fun_sum _ fun i _ ↦ (hu i).mul
    (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_inv_apply_of_entries hM i j).mul (hv j))

/-- Strong `ℱ`-adaptedness of `gpMixtureSupermartingale`. -/
theorem stronglyAdapted_gpMixtureSupermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {k : X → X → ℝ} (σ R : ℝ) {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n)) :
    StronglyAdapted ℱ (gpMixtureSupermartingale k σ R x ε) := fun n ↦ by
  refine Measurable.stronglyMeasurable ?_
  have hG : ∀ i j : Fin n, Measurable[ℱ n]
      (fun ω ↦ (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k (fun r : Fin n ↦ x r ω)) i j) := fun i j ↦ by
    have h_ij := (hk_meas i j).mono (ℱ.mono (max_le i.isLt.le j.isLt.le)) le_rfl
    by_cases heq : i = j
    · subst heq; simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        RKHS.gramMatrix_apply, smul_eq_mul]; exact (h_ij.const_mul (σ⁻¹ ^ 2)).const_add 1
    · simp only [Matrix.add_apply, Matrix.one_apply_ne heq, zero_add, Matrix.smul_apply,
        RKHS.gramMatrix_apply, smul_eq_mul]; exact h_ij.const_mul (σ⁻¹ ^ 2)
  have hε_i : ∀ i : Fin n, Measurable[ℱ n] (ε i) := fun i ↦ (hε_meas i).mono (ℱ.mono i.isLt) le_rfl
  have hsn : Measurable[ℱ n]
      (fun ω ↦ gpSelfNormSq k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω)) := by
    simp_rw [gpSelfNormSq_def]
    exact (Finset.measurable_fun_sum _ fun i _ ↦ (hε_i i).mul (hε_i i)).sub
      ((measurable_quad_nuggetInv σ hk_meas n hε_i hε_i).const_mul (σ ^ 2))
  exact (Real.continuous_sqrt.measurable.comp (measurable_det_of_entries hG)).inv.mul
    (Real.continuous_exp.measurable.comp (hsn.div_const (2 * R ^ 2)))

private lemma setLIntegral_exp_condSubgaussian_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {M₀ Ξ E : Ω → ℝ} {R : ℝ} (hM₀_meas : Measurable[m] M₀)
    (hM₀_nn : ∀ ω, 0 ≤ M₀ ω) (hΞ_meas : Measurable[m] Ξ) (hE_meas : Measurable E)
    (hsubG : HasCondSubgaussianMGF m hm E (R ^ 2).toNNReal P)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫⁻ ω in A, ENNReal.ofReal (M₀ ω * Real.exp (Ξ ω * E ω - R ^ 2 * Ξ ω ^ 2 / 2)) ∂P) ≤
      ∫⁻ ω in A, ENNReal.ofReal (M₀ ω) ∂P := by
  have h_pref : @Measurable Ω ℝ≥0∞ m _
      (A.indicator fun ω ↦ ENNReal.ofReal (M₀ ω * Real.exp (-R ^ 2 * Ξ ω ^ 2 / 2))) :=
    (ENNReal.measurable_ofReal.comp (hM₀_meas.mul (Real.continuous_exp.measurable.comp
      ((hΞ_meas.pow_const 2).const_mul (-R ^ 2) |>.div_const 2)))).indicator hA
  let F : Ω × Ω → ℝ≥0∞ := fun p ↦
    A.indicator (fun ω ↦ ENNReal.ofReal (M₀ ω * Real.exp (-R ^ 2 * Ξ ω ^ 2 / 2))) p.1 *
      ENNReal.ofReal (Real.exp (Ξ p.1 * E p.2))
  have hF_meas : @Measurable (Ω × Ω) ℝ≥0∞ (m.prod mΩ) _ F :=
    (h_pref.comp (@measurable_fst Ω Ω m mΩ)).mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((hΞ_meas.comp (@measurable_fst Ω Ω m mΩ)).mul
        (hE_meas.comp (@measurable_snd Ω Ω m mΩ)))))
  have hF_diag : ∀ ω, F (Function.diag ω) = A.indicator (fun ω' ↦
      ENNReal.ofReal (M₀ ω' * Real.exp (Ξ ω' * E ω' - R ^ 2 * Ξ ω' ^ 2 / 2))) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [F, Function.diag, Set.indicator_of_mem hω,
        ← ENNReal.ofReal_mul (mul_nonneg (hM₀_nn ω) (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
      congr 3; ring
    · simp [F, Function.diag, Set.indicator_of_notMem hω]
  have hlhs : (∫⁻ ω in A,
      ENNReal.ofReal (M₀ ω * Real.exp (Ξ ω * E ω - R ^ 2 * Ξ ω ^ 2 / 2)) ∂P) =
      ∫⁻ p, F p ∂((P.trim hm) ⊗ₘ condExpKernel P m) := by
    rw [← lintegral_indicator (hm A hA)]; simp_rw [← hF_diag]
    rw [compProd_trim_condExpKernel hm, @lintegral_map Ω (Ω × Ω) mΩ (m.prod mΩ) P F
      Function.diag hF_meas ((measurable_id'' hm).prodMk measurable_id)]
  have hae : ∀ᵐ ω₁ ∂(P.trim hm), (∫⁻ ω₂, F (ω₁, ω₂) ∂(condExpKernel P m ω₁)) ≤
      A.indicator (fun ω ↦ ENNReal.ofReal (M₀ ω)) ω₁ := by
    filter_upwards [Kernel.HasSubgaussianMGF.ae_forall_integrable_exp_mul hsubG,
      hsubG.mgf_le] with ω₁ hint hmgf
    dsimp only [F]
    rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (hint (Ξ ω₁))
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    have hm_le : (∫ ω₂, Real.exp (Ξ ω₁ * E ω₂) ∂(condExpKernel P m ω₁)) ≤
        Real.exp (R ^ 2 * Ξ ω₁ ^ 2 / 2) := by
      simpa [mgf, Real.coe_toNNReal _ (sq_nonneg R)] using hmgf (Ξ ω₁)
    by_cases hω₁ : ω₁ ∈ A
    · simp only [Set.indicator_of_mem hω₁]
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hm_le) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (hM₀_nn ω₁) (Real.exp_pos _).le), mul_assoc,
        ← Real.exp_add, show -R ^ 2 * Ξ ω₁ ^ 2 / 2 + R ^ 2 * Ξ ω₁ ^ 2 / 2 = 0 by ring,
        Real.exp_zero, mul_one]
    · simp [Set.indicator_of_notMem hω₁]
  rw [hlhs, Measure.lintegral_compProd hF_meas]
  exact (lintegral_mono_ae hae).trans_eq
    ((lintegral_trim hm ((ENNReal.measurable_ofReal.comp hM₀_meas).indicator hA)).trans
      (lintegral_indicator (hm A hA) _))

/-- **Chowdhury--Gopalan mixture supermartingale theorem**: under conditionally `R`-sub-Gaussian
observation noise, `gpMixtureSupermartingale k σ R x ε` is an `ℱ`-supermartingale. -/
theorem supermartingale_gpMixtureSupermartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P) :
    Supermartingale (gpMixtureSupermartingale k σ R x ε) ℱ P := by
  let M := gpMixtureSupermartingale k σ R x ε
  have hadp : StronglyAdapted ℱ M := stronglyAdapted_gpMixtureSupermartingale σ R hk_meas hε_meas
  have hstep : ∀ (n : ℕ) {A : Set Ω}, MeasurableSet[ℱ n] A →
      (∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂P) ≤ ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂P := by
    intro n A hA
    let μ₀ : Ω → ℝ := fun ω ↦
      gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) (x n ω)
    let s₀ : Ω → ℝ := fun ω ↦ gpPostStd k σ (fun i : Fin n ↦ x i ω) (x n ω)
    let ξ : Ω → ℝ → ℝ := fun ω z ↦ μ₀ ω / R ^ 2 + s₀ ω / (R * σ) * z
    have hkvec : ∀ i : Fin n, Measurable[ℱ n] (fun ω ↦ k (x n ω) (x i ω)) := fun i ↦
      (hk_meas n i).mono (ℱ.mono (max_le le_rfl i.isLt.le)) le_rfl
    have hε_i : ∀ j : Fin n, Measurable[ℱ n] (ε j) := fun j ↦
      (hε_meas j).mono (ℱ.mono j.isLt) le_rfl
    have hk_eq : ∀ ω, RKHS.kernelVec k (fun i : Fin n ↦ x i ω) (x n ω) =
        fun i : Fin n ↦ k (x n ω) (x i ω) := fun _ ↦ funext fun _ ↦ RKHS.kernelVec_apply _ _ _ _
    have hμ₀ : Measurable[ℱ n] μ₀ := by
      simp_rw [μ₀, gpPostMean_def, hk_eq]; exact measurable_quad_nuggetInv σ hk_meas n hkvec hε_i
    have hs₀ : Measurable[ℱ n] s₀ := by
      have hvar : Measurable[ℱ n] (fun ω ↦ gpPostVar k σ (fun i : Fin n ↦ x i ω) (x n ω)) := by
        simp_rw [gpPostVar_def, hk_eq]
        exact ((hk_meas n n).mono (ℱ.mono (max_le le_rfl le_rfl)) le_rfl).sub
          (measurable_quad_nuggetInv σ hk_meas n hkvec hkvec)
      simp_rw [s₀, gpPostStd_def]; exact Real.continuous_sqrt.measurable.comp hvar
    have hMn_m : Measurable[ℱ n] (M n) := (hadp n).measurable
    have hεn : Measurable (ε n) := (hε_meas n).mono (ℱ.le (n + 1)) le_rfl
    have hM_succ : ∀ ω, ENNReal.ofReal (M (n + 1) ω) = ∫⁻ z, ENNReal.ofReal
        (M n ω * Real.exp (ξ ω z * ε n ω - R ^ 2 * ξ ω z ^ 2 / 2)) ∂gaussianReal 0 1 := fun ω ↦ by
      have hfac := gpMixtureSupermartingale_succ_eq_integral hk hσ.ne' hR.ne' x ε n ω
      change M (n + 1) ω =
        M n ω * ∫ z, Real.exp (ξ ω z * ε n ω - R ^ 2 * ξ ω z ^ 2 / 2) ∂gaussianReal 0 1 at hfac
      rw [hfac, ← integral_const_mul]
      set c₀ := (2 * μ₀ ω * ε n ω - μ₀ ω ^ 2) / (2 * R ^ 2)
      set b₀ := s₀ ω / (R * σ) * (ε n ω - μ₀ ω)
      have hint_z : Integrable (fun z ↦ M n ω * Real.exp (ξ ω z * ε n ω - R ^ 2 * ξ ω z ^ 2 / 2))
          (gaussianReal 0 1) := by
        refine ((integrable_exp_mul_gaussianReal b₀).const_mul (M n ω * Real.exp c₀)).mono'
          (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (gpMixtureSupermartingale_nonneg k σ R x ε n ω)
          (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (gpMixtureSupermartingale_nonneg k σ R x ε n ω)
        have hq : ξ ω z * ε n ω - R ^ 2 * ξ ω z ^ 2 / 2 =
            (c₀ + b₀ * z) - (s₀ ω / σ) ^ 2 * z ^ 2 / 2 := by
          dsimp only [ξ, c₀, b₀]; field_simp [hσ.ne', hR.ne']; ring
        linarith [show 0 ≤ (s₀ ω / σ) ^ 2 * z ^ 2 / 2 by positivity]
      exact ofReal_integral_eq_lintegral_ofReal hint_z (Eventually.of_forall fun _ ↦
        mul_nonneg (gpMixtureSupermartingale_nonneg k σ R x ε n ω) (Real.exp_pos _).le)
    have hjoint : Measurable (fun p : Ω × ℝ ↦ ENNReal.ofReal
        (M n p.1 * Real.exp (ξ p.1 p.2 * ε n p.1 - R ^ 2 * ξ p.1 p.2 ^ 2 / 2))) := by
      have hξ' : Measurable (fun p : Ω × ℝ ↦ ξ p.1 p.2) :=
        (((hμ₀.mono (ℱ.le n) le_rfl).comp measurable_fst).div_const (R ^ 2)).add
          ((((hs₀.mono (ℱ.le n) le_rfl).comp measurable_fst).div_const (R * σ)).mul measurable_snd)
      exact ENNReal.measurable_ofReal.comp (((hMn_m.mono (ℱ.le n) le_rfl).comp measurable_fst).mul
        (Real.continuous_exp.measurable.comp ((hξ'.mul (hεn.comp measurable_fst)).sub
          ((hξ'.pow_const 2).const_mul (R ^ 2) |>.div_const 2))))
    simp_rw [hM_succ]; rw [lintegral_lintegral_swap hjoint.aemeasurable]
    refine (lintegral_mono fun z ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact setLIntegral_exp_condSubgaussian_le (ℱ.le n) hMn_m
      (gpMixtureSupermartingale_nonneg k σ R x ε n)
      ((hμ₀.div_const (R ^ 2)).add ((hs₀.div_const (R * σ)).mul_const z)) hεn (hsubG n) hA
  have hint : ∀ n, Integrable (M n) P := fun n ↦ by
    have hl_le : (∫⁻ ω, ENNReal.ofReal (M n ω) ∂P) ≤ 1 := by
      induction n with
      | zero => simp [M]
      | succ n ih =>
        have h := hstep n MeasurableSet.univ; simp only [Measure.restrict_univ] at h
        exact h.trans ih
    exact ⟨((hadp n).mono (ℱ.le n)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
        (gpMixtureSupermartingale_nonneg k σ R x ε n))).mpr (hl_le.trans_lt ENNReal.one_lt_top)⟩
  refine supermartingale_of_setIntegral_succ_le hadp hint fun n A hA ↦ ?_
  have hof := hstep n hA
  rwa [← ofReal_integral_eq_lintegral_ofReal (hint (n + 1)).integrableOn
      (Eventually.of_forall (gpMixtureSupermartingale_nonneg k σ R x ε (n + 1))),
    ← ofReal_integral_eq_lintegral_ofReal (hint n).integrableOn
      (Eventually.of_forall (gpMixtureSupermartingale_nonneg k σ R x ε n)),
    ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (ℱ.le n A hA) fun ω _ ↦
      gpMixtureSupermartingale_nonneg k σ R x ε n ω)] at hof

/-- **Sub-Gaussian independence-to-conditioning bridge**. -/
theorem HasSubgaussianMGF.hasCondSubgaussianMGF_of_indep {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {X : Ω → ℝ} {c : ℝ≥0} (hX : Measurable X)
    (hindep : Indep m (MeasurableSpace.comap X inferInstance) P)
    (hsubG : HasSubgaussianMGF X c P) : HasCondSubgaussianMGF m hm X c P := by
  refine Kernel.HasSubgaussianMGF.of_rat (fun t ↦ ?_) fun q ↦ ?_
  · rw [condExpKernel_comp_trim hm]; exact hsubG.integrable_exp_mul t
  · let f : Ω → ℝ := fun ω ↦ Real.exp ((q : ℝ) * X ω)
    have hf_c : StronglyMeasurable[MeasurableSpace.comap X inferInstance] f :=
      Measurable.stronglyMeasurable ((Real.continuous_exp.measurable.comp
        (measurable_id.const_mul (q : ℝ))).comp (comap_measurable X))
    have hce := (stronglyMeasurable_condExp.ae_eq_trim_iff hm stronglyMeasurable_const).mpr
      (MeasureTheory.condExp_indep_eq hX.comap_le hm hf_c hindep.symm)
    filter_upwards [(condExp_ae_eq_trim_integral_condExpKernel hm
      (hsubG.integrable_exp_mul q)).symm.trans hce] with ω' hω'
    simpa [mgf, f, hω'] using hsubG.mgf_le q

/-- Canonical strict-past noise history filtration
$\mathcal{F}_n = \bigvee_{i < n} \sigma(\varepsilon_i)$. -/
def noiseFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (ε : ℕ → Ω → ℝ)
    (hε : ∀ n, Measurable (ε n)) : Filtration ℕ mΩ where
  seq n := ⨆ i < n, MeasurableSpace.comap (ε i) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hi ↦ hi.trans_le hmn
  le' _ := iSup₂_le fun i _ ↦ (hε i).comap_le

/-- Level-`n` σ-algebra of `ProbabilityTheory.noiseFiltration`. -/
@[simp, grind =]
theorem noiseFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (ε : ℕ → Ω → ℝ)
    (hε : ∀ n, Measurable (ε n)) (n : ℕ) :
    noiseFiltration ε hε n = ⨆ i < n, MeasurableSpace.comap (ε i) inferInstance := by rfl

/-- At horizon `0`, `noiseFiltration` is the trivial σ-algebra `⊥`. -/
@[grind =]
theorem noiseFiltration_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] (ε : ℕ → Ω → ℝ)
    (hε : ∀ n, Measurable (ε n)) : noiseFiltration ε hε 0 = ⊥ := by simp

/-- For `i < n`, `ε i` is measurable with respect to `noiseFiltration ε hε n`. -/
theorem measurable_noiseFiltration_of_lt {Ω : Type*} [mΩ : MeasurableSpace Ω] (ε : ℕ → Ω → ℝ)
    (hε : ∀ n, Measurable (ε n)) {i n : ℕ} (hi : i < n) :
    Measurable[noiseFiltration ε hε n] (ε i) :=
  (comap_measurable (ε i)).mono (le_iSup₂_of_le i hi le_rfl) le_rfl

/-- Each noise coordinate `ε n` is measurable at level `n + 1` of `noiseFiltration`. -/
theorem measurable_noiseFiltration_succ {Ω : Type*} [mΩ : MeasurableSpace Ω] (ε : ℕ → Ω → ℝ)
    (hε : ∀ n, Measurable (ε n)) (n : ℕ) : Measurable[noiseFiltration ε hε (n + 1)] (ε n) :=
  measurable_noiseFiltration_of_lt ε hε (Nat.lt_succ_self n)

/-- Under `iIndepFun ε P`, `ε n` is independent of `noiseFiltration ε hε n`. -/
theorem indep_noiseFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℕ → Ω → ℝ} (hε : ∀ n, Measurable (ε n)) (hindep : iIndepFun ε P) (n : ℕ) :
    Indep (noiseFiltration ε hε n) (MeasurableSpace.comap (ε n) inferInstance) P := by
  simpa [noiseFiltration_apply] using indep_iSup_of_disjoint (fun i ↦ (hε i).comap_le) hindep
    (by simp [Set.disjoint_singleton_right] : Disjoint {i : ℕ | i < n} ({n} : Set ℕ))

/-- **Independent sub-Gaussian filtration bridge** via `noiseFiltration`. -/
theorem hasCondSubgaussianMGF_noiseFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} {c : ℝ≥0}
    (hε : ∀ n, Measurable (ε n)) (hindep : iIndepFun ε P)
    (hsubG : ∀ n, HasSubgaussianMGF (ε n) c P) (n : ℕ) :
    HasCondSubgaussianMGF (noiseFiltration ε hε n) ((noiseFiltration ε hε).le n) (ε n) c P :=
  (hsubG n).hasCondSubgaussianMGF_of_indep ((noiseFiltration ε hε).le n) (hε n)
    (indep_noiseFiltration hε hindep n)

end MixtureSupermartingale

/-! ### 3. Chowdhury--Gopalan anytime self-normalized & uniform RKHS confidence bounds -/

section ChowdhuryGopalanBounds
variable {X : Type*}

private lemma measureReal_mono_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S T : Set Ω} (h : S ⊆ T) : P.real S ≤ P.real T :=
  ENNReal.toReal_mono (measure_ne_top P _) (measure_mono h)

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ S) : P.real S = 1 := by
  have h0 : P Sᶜ = 0 := ae_iff.mp h
  have hPS : P S = 1 := le_antisymm prob_le_one <| measure_univ.symm.trans_le <|
    (measure_mono fun ω _ ↦ by_cases (p := ω ∈ S) Or.inl Or.inr).trans <|
      (measure_union_le S Sᶜ).trans_eq (by rw [h0, add_zero])
  rw [measureReal_def, hPS, ENNReal.toReal_one]

private lemma measureReal_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S T : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ S → ω ∈ T) : P.real S ≤ P.real T := by
  let A := {ω | ω ∈ S → ω ∈ T}; have h0 : P Aᶜ = 0 := ae_iff.mp h
  refine ENNReal.toReal_mono (measure_ne_top P _) ?_
  exact (measure_mono fun ω hS ↦ by_cases (fun hA : ω ∈ A ↦ Or.inl ⟨hS, hA⟩) Or.inr).trans
    ((measure_union_le (S ∩ A) Aᶜ).trans
      (by rw [h0, add_zero]; exact measure_mono fun _ hω ↦ hω.2 hω.1))

/-- **Anytime self-normalized concentration (strict inequality, `0 < R`)** via Ville's maximal
inequality applied to `gpMixtureSupermartingale`. -/
theorem measureReal_forall_gpSelfNormSq_lt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ n : ℕ, gpSelfNormSq k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) <
      2 * R ^ 2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i ω) + Real.log (1 / δ))} := by
  let M := gpMixtureSupermartingale k σ R x ε
  have hsm := supermartingale_gpMixtureSupermartingale hk hσ hR hk_meas hε_meas hsubG
  have hville := hsm.measureReal_exists_one_div_le_le
    (fun n ↦ Eventually.of_forall (gpMixtureSupermartingale_nonneg k σ R x ε n)) (by simp) hδ.1
  let B : Set Ω := {ω | ∃ n : ℕ, 1 / δ ≤ M n ω}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋃ n : ℕ, {ω | 1 / δ ≤ M n ω} by ext ω; simp [B]]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_le measurable_const ((hsm.stronglyAdapted n).mono (ℱ.le n)).measurable
  have hcompl : 1 - δ ≤ P.real Bᶜ := by rw [measureReal_compl hB_meas, probReal_univ]; linarith
  refine hcompl.trans_eq (congrArg P.real ?_)
  ext ω; simp only [B, mem_compl_iff, mem_ofPred_eq, not_exists, not_le, M,
    gpMixtureSupermartingale_lt_one_div_iff hk σ hR hδ.1]

/-- **Chowdhury--Gopalan Theorem 1 (anytime self-normalized noise concentration, `0 ≤ R`)**. -/
theorem measureReal_forall_gpSelfNormSq_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ n : ℕ, gpSelfNormSq k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) ≤
      2 * R ^ 2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i ω) + Real.log (1 / δ))} := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hae_zero : ∀ n : ℕ, ∀ᵐ ω ∂P, ε n ω = 0 := fun n ↦ by
      have h0 : HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) 0 P := by simpa using hsubG n
      have hcomp := Kernel.HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero' h0
      rwa [condExpKernel_comp_trim (ℱ.le n)] at hcomp
    refine (by linarith [hδ.1] : 1 - δ ≤ 1).trans_eq (measureReal_eq_one_of_ae ?_).symm
    filter_upwards [ae_all_iff.mpr hae_zero] with ω hω n
    simp [show (fun i : Fin n ↦ ε i ω) = 0 from funext fun i ↦ hω i]
  · exact (measureReal_forall_gpSelfNormSq_lt hk hσ hR_pos hk_meas hε_meas hsubG hδ).trans
      (measureReal_mono_subset fun _ hω n ↦ (hω n).le)

/-- **Deterministic-design self-normalized concentration** under `iIndepFun` and marginal
`HasSubgaussianMGF` (requiring neither `StandardBorelSpace Ω` nor a filtration). -/
theorem measureReal_forall_gpSelfNormSq_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) (x : ℕ → X) {ε : ℕ → Ω → ℝ}
    (hindep : iIndepFun ε P) (hsubG : ∀ n, HasSubgaussianMGF (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ n : ℕ, gpSelfNormSq k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ ε i ω) ≤
      2 * R ^ 2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i) + Real.log (1 / δ))} := by
  let ε' : ℕ → Ω → ℝ := fun n ↦ (hsubG n).aemeasurable.mk (ε n)
  have hε'_meas : ∀ n, Measurable (ε' n) := fun n ↦ (hsubG n).aemeasurable.measurable_mk
  have hε'_ae : ∀ n, ε n =ᵐ[P] ε' n := fun n ↦ (hsubG n).aemeasurable.ae_eq_mk
  let E : Ω → (ℕ → ℝ) := fun ω n ↦ ε' n ω
  have hE_meas : Measurable E := Measurable.of_eval hε'_meas
  let P₀ : Measure (ℕ → ℝ) := P.map E
  have _ : IsProbabilityMeasure P₀ :=
    ⟨by rw [Measure.map_apply hE_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let coord : ℕ → (ℕ → ℝ) → ℝ := fun n v ↦ v n
  have hcoord : ∀ n, Measurable (coord n) := measurable_pi_apply
  have hindep₀ : iIndepFun coord P₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [Measure.map_apply hE_meas (Finset.measurableSet_biInter S fun i hi ↦ hcoord i (hsets i hi)),
      show E ⁻¹' (⋂ i ∈ S, coord i ⁻¹' sets i) = ⋂ i ∈ S, ε' i ⁻¹' sets i by ext; simp [E, coord],
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hindep.congr hε'_ae) S hsets]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Measure.map_apply hE_meas (hcoord i (hsets i hi))]; rfl
  have hsubG₀ : ∀ n, HasSubgaussianMGF (coord n) (R ^ 2).toNNReal P₀ := fun n ↦ by
    rw [← HasSubgaussianMGF.id_map_iff (hcoord n).aemeasurable, Measure.map_map (hcoord n) hE_meas]
    exact (HasSubgaussianMGF.id_map_iff (hε'_meas n).aemeasurable).mpr ((hsubG n).congr (hε'_ae n))
  let ℱ₀ := noiseFiltration coord hcoord
  have hbound₀ := measureReal_forall_gpSelfNormSq_le hk hσ hR
    (fun _ _ ↦ measurable_const : ∀ i j, Measurable[ℱ₀ (max i j)] (fun _ : ℕ → ℝ ↦ k (x i) (x j)))
    (measurable_noiseFiltration_succ coord hcoord)
    (hasCondSubgaussianMGF_noiseFiltration hcoord hindep₀ hsubG₀) hδ
  let S₀ : Set (ℕ → ℝ) := {v | ∀ n : ℕ, gpSelfNormSq k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ v i)
    ≤ 2 * R ^ 2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i) + Real.log (1 / δ))}
  have hS₀_meas : MeasurableSet S₀ := by
    rw [show S₀ = ⋂ n : ℕ, {v : ℕ → ℝ | gpSelfNormSq k σ (fun i : Fin n ↦ x i)
      (fun i : Fin n ↦ v i) ≤ 2 * R ^ 2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i) +
        Real.log (1 / δ))} by ext; simp [S₀]]
    refine MeasurableSet.iInter fun n ↦ measurableSet_le ?_ measurable_const
    simp_rw [gpSelfNormSq_def, dotProduct, Matrix.mulVec, dotProduct]; fun_prop
  rw [show {v : ℕ → ℝ | ∀ n : ℕ, gpSelfNormSq k σ (fun i : Fin n ↦ x i)
      (fun i : Fin n ↦ coord i v) ≤ 2 * R ^ 2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i) +
        Real.log (1 / δ))} = S₀ from rfl,
    show P₀.real S₀ = P.real (E ⁻¹' S₀) by
      rw [measureReal_def, measureReal_def, Measure.map_apply hE_meas hS₀_meas]] at hbound₀
  refine hbound₀.trans (measureReal_le_of_ae_imp ?_)
  filter_upwards [ae_all_iff.mpr hε'_ae] with ω hω hS n
  rw [show (fun i : Fin n ↦ ε i ω) = fun i : Fin n ↦ ε' i ω from funext fun i ↦ hω i]; exact hS n

private lemma posSemidef_of_rkhs_kernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) : Matrix.PosSemidef k := by
  have hinner : ∀ a b : X, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k b a :=
    fun a b ↦ by simp [hker]
  have hsymm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    rw [← hinner b a, real_inner_comm, hinner a b]
  rw [posSemidef_iff_isPsdKernel, RKHS.isPsdKernel_iff]
  refine ⟨hsymm, fun T z ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩⟩
  · ext i j; simp [hsymm (z j) (z i)]
  · have hsum : ⟪∑ i, c i • RKHS.kerFun H (z i) 1, ∑ j, c j • RKHS.kerFun H (z j) 1⟫_ℝ =
        c ⬝ᵥ (RKHS.gramMatrix k z *ᵥ c) := by
      rw [sum_inner, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, hinner, hsymm (z j) (z i),
        RKHS.gramMatrix_apply]; ring
    simp only [star_trivial, ← hsum, real_inner_self_eq_norm_sq]; exact sq_nonneg _

section RKHSConfidence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- **Deterministic RKHS ridge error decomposition** into bias and self-normalized noise. -/
theorem abs_sub_gpPostMean_le_add_mul_gpPostStd {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {σ : ℝ} (hσ : 0 < σ) {f : H} {B : ℝ}
    (hf : ‖f‖ ≤ B) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (ε y : ι → ℝ)
    (hy : ∀ i, y i = f (x i) + ε i) (z : X) :
    |f z - gpPostMean k σ x y z| ≤
      (B + σ⁻¹ * Real.sqrt (gpSelfNormSq k σ x ε)) * gpPostStd k σ x z := by
  have hy_eq : y = (fun i ↦ f (x i)) + ε := funext hy
  have hbias : |f z - gpPostMean k σ x (fun i ↦ f (x i)) z| ≤ B * gpPostStd k σ x z :=
    (abs_sub_gpPostMean_le_norm_mul_gpPostStd hker hσ.ne' f x z).trans
      (mul_le_mul_of_nonneg_right hf (gpPostStd_nonneg k σ x z))
  have hnoise :=
    abs_gpPostMean_le_inv_mul_sqrt_gpSelfNormSq (posSemidef_of_rkhs_kernel hker) hσ x ε z
  rw [show f z - gpPostMean k σ x y z =
      (f z - gpPostMean k σ x (fun i ↦ f (x i)) z) - gpPostMean k σ x ε z by
    rw [hy_eq, gpPostMean_add]; ring]
  exact (abs_sub _ _).trans ((add_le_add hbias hnoise).trans_eq (by ring))

private lemma rkhs_width_step_of_selfNormSq_le {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {σ R B G : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    {f : H} (hf : ‖f‖ ≤ B) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (ε y : ι → ℝ)
    (hy : ∀ i, y i = f (x i) + ε i) (hsn : gpSelfNormSq k σ x ε ≤ 2 * R ^ 2 * G) (z : X) :
    |f z - gpPostMean k σ x y z| ≤ (B + σ⁻¹ * R * Real.sqrt (2 * G)) * gpPostStd k σ x z := by
  have hsqrt : Real.sqrt (gpSelfNormSq k σ x ε) ≤ R * Real.sqrt (2 * G) :=
    (Real.sqrt_le_sqrt (by linarith : gpSelfNormSq k σ x ε ≤ R ^ 2 * (2 * G))).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR])
  refine (abs_sub_gpPostMean_le_add_mul_gpPostStd hker hσ hf x ε y hy z).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (gpPostStd_nonneg k σ x z)
  linarith [mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr hσ.le)]

private lemma width_mono_gain (B : ℝ) {σ R g₁ g₂ s : ℝ} (hσ : 0 ≤ σ) (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hg : g₁ ≤ g₂) :
    (B + σ⁻¹ * R * Real.sqrt (2 * g₁)) * s ≤ (B + σ⁻¹ * R * Real.sqrt (2 * g₂)) * s := by
  refine mul_le_mul_of_nonneg_right ?_ hs
  have hsq := Real.sqrt_le_sqrt (by linarith : 2 * g₁ ≤ 2 * g₂)
  linarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg (inv_nonneg.mpr hσ) hR)]

section Adapted
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}

/-- **Chowdhury--Gopalan Theorem 2 (anytime uniform RKHS confidence bound, sample form)**. -/
theorem measureReal_forall_abs_sub_gpPostMean_le {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {f : H} {B σ R : ℝ} (hf : ‖f‖ ≤ B)
    (hσ : 0 < σ) (hR : 0 ≤ R) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
    (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ y i ω) z| ≤
        (B + σ⁻¹ * R * Real.sqrt
          (2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i ω) + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i ω) z} :=
  (measureReal_forall_gpSelfNormSq_le (posSemidef_of_rkhs_kernel hker) hσ hR hk_meas hε_meas hsubG
    hδ).trans (measureReal_mono_subset fun ω hω n z ↦ rkhs_width_step_of_selfNormSq_le hker hσ hR
      hf (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ ε i ω) (fun i : Fin n ↦ y i ω) (fun i ↦ hy i ω)
      (hω n) z)

/-- **Chowdhury--Gopalan Theorem 2 (maximal information gain form)** under `∀ z, k z z ≤ C`. -/
theorem measureReal_forall_abs_sub_gpPostMean_le_max {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    {f : H} {B σ R : ℝ} (hf : ‖f‖ ≤ B) (hσ : 0 < σ) (hR : 0 ≤ R) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
    (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ y i ω) z| ≤
        (B + σ⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ n + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i ω) z} :=
  (measureReal_forall_abs_sub_gpPostMean_le hker hf hσ hR hy hk_meas hε_meas hsubG hδ).trans
    (measureReal_mono_subset fun _ hω n z ↦ (hω n z).trans (width_mono_gain B hσ.le hR
      (gpPostStd_nonneg k σ _ z) (add_le_add_left
        (le_gpMaxInfoGain (posSemidef_of_rkhs_kernel hker) hσ.ne' hC _) _)))

/-- Maximal-information-gain RKHS confidence bound with `+ 1` slack inside the square root. -/
theorem measureReal_forall_abs_sub_gpPostMean_le_max_add_one {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    {f : H} {B σ R : ℝ} (hf : ‖f‖ ≤ B) (hσ : 0 < σ) (hR : 0 ≤ R) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
    (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ y i ω) z| ≤
        (B + σ⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i ω) z} :=
  (measureReal_forall_abs_sub_gpPostMean_le_max hker hC hf hσ hR hy hk_meas hε_meas hsubG hδ).trans
    (measureReal_mono_subset fun _ hω n z ↦ (hω n z).trans
      (width_mono_gain B hσ.le hR (gpPostStd_nonneg k σ _ z) (by linarith)))

/-- **Chowdhury--Gopalan unscaled confidence bound (`1 ≤ σ`)**: drops `σ⁻¹` when `1 ≤ σ`. -/
theorem measureReal_forall_abs_sub_gpPostMean_le_of_one_le_sigma {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    {f : H} {B σ R : ℝ} (hf : ‖f‖ ≤ B) (hσ : 1 ≤ σ) (hR : 0 ≤ R) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
    (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ y i ω) z| ≤
        (B + R * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i ω) z} := by
  refine (measureReal_forall_abs_sub_gpPostMean_le_max_add_one hker hC hf (zero_lt_one.trans_le hσ)
    hR hy hk_meas hε_meas hsubG hδ).trans (measureReal_mono_subset fun _ hω n z ↦ (hω n z).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (gpPostStd_nonneg k σ _ z)
  have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hσ)
    hR) (Real.sqrt_nonneg (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / δ))))
  linarith

end Adapted

section DeterministicDesign
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Deterministic-design uniform RKHS confidence bound (sample information gain)**. -/
theorem measureReal_forall_abs_sub_gpPostMean_le_of_iIndepFun {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {f : H} {B σ R : ℝ} (hf : ‖f‖ ≤ B)
    (hσ : 0 < σ) (hR : 0 ≤ R) (x : ℕ → X) {ε y : ℕ → Ω → ℝ} (hy : ∀ n ω, y n ω = f (x n) + ε n ω)
    (hindep : iIndepFun ε P) (hsubG : ∀ n, HasSubgaussianMGF (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ y i ω) z| ≤
        (B + σ⁻¹ * R * Real.sqrt
          (2 * (gpSampleInfoGain k σ (fun i : Fin n ↦ x i) + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i) z} :=
  (measureReal_forall_gpSelfNormSq_le_of_iIndepFun (posSemidef_of_rkhs_kernel hker) hσ hR x hindep
    hsubG hδ).trans (measureReal_mono_subset fun ω hω n z ↦ rkhs_width_step_of_selfNormSq_le hker
      hσ hR hf (fun i : Fin n ↦ x i) (fun i : Fin n ↦ ε i ω) (fun i : Fin n ↦ y i ω)
      (fun i ↦ hy i ω) (hω n) z)

/-- **Deterministic-design uniform RKHS confidence bound (maximal information gain)**. -/
theorem measureReal_forall_abs_sub_gpPostMean_le_max_of_iIndepFun {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    {f : H} {B σ R : ℝ} (hf : ‖f‖ ≤ B) (hσ : 0 < σ) (hR : 0 ≤ R) (x : ℕ → X) {ε y : ℕ → Ω → ℝ}
    (hy : ∀ n ω, y n ω = f (x n) + ε n ω) (hindep : iIndepFun ε P)
    (hsubG : ∀ n, HasSubgaussianMGF (ε n) (R ^ 2).toNNReal P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ y i ω) z| ≤
        (B + σ⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ n + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i) z} :=
  (measureReal_forall_abs_sub_gpPostMean_le_of_iIndepFun hker hf hσ hR x hy hindep hsubG hδ).trans
    (measureReal_mono_subset fun _ hω n z ↦ (hω n z).trans (width_mono_gain B hσ.le hR
      (gpPostStd_nonneg k σ _ z) (add_le_add_left
        (le_gpMaxInfoGain (posSemidef_of_rkhs_kernel hker) hσ.ne' hC _) _)))

/-- **Deterministic-design unscaled RKHS confidence bound (`1 ≤ σ`)**. -/
theorem measureReal_forall_abs_sub_gpPostMean_le_of_one_le_sigma_of_iIndepFun {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    {f : H} {B σ R : ℝ} (hf : ‖f‖ ≤ B) (hσ : 1 ≤ σ) (hR : 0 ≤ R) (x : ℕ → X) {ε y : ℕ → Ω → ℝ}
    (hy : ∀ n ω, y n ω = f (x n) + ε n ω) (hindep : iIndepFun ε P)
    (hsubG : ∀ n, HasSubgaussianMGF (ε n) (R ^ 2).toNNReal P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ y i ω) z| ≤
        (B + R * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i) z} := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ
  refine (measureReal_forall_abs_sub_gpPostMean_le_max_of_iIndepFun hker hC hf hσ_pos hR x hy
    hindep hsubG hδ).trans (measureReal_mono_subset fun _ hω n z ↦ (hω n z).trans ?_)
  have hle : gpMaxInfoGain k σ n + Real.log (1 / δ) ≤
      gpMaxInfoGain k σ n + 1 + Real.log (1 / δ) := by linarith
  refine (width_mono_gain B hσ_pos.le hR (gpPostStd_nonneg k σ _ z) hle).trans
    (mul_le_mul_of_nonneg_right ?_ (gpPostStd_nonneg k σ _ z))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hσ) hR)
    (Real.sqrt_nonneg (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / δ))))
  linarith

end DeterministicDesign

/-- Continuity of the canonical RKHS feature map `z ↦ RKHS.kerFun H z 1` when `k` is jointly
continuous on `X × X`. -/
theorem continuous_kerFun_of_continuous_kernel [TopologicalSpace X] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) (hk_cont : Continuous (Function.uncurry k)) :
    Continuous (fun z : X ↦ RKHS.kerFun H z 1) := by
  rw [continuous_iff_continuousAt]; intro z₀; rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hinner : ∀ a b : X, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k b a :=
    fun a b ↦ by simp [hker]
  have hdist : ∀ z : X, dist (RKHS.kerFun H z 1) (RKHS.kerFun H z₀ 1) =
      Real.sqrt (k z z - 2 * k z₀ z + k z₀ z₀) := fun z ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner, hinner, hinner]
  simp_rw [hdist]
  have hq : Continuous (fun z : X ↦ k z z - 2 * k z₀ z + k z₀ z₀) :=
    ((hk_cont.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_const.mul (hk_cont.comp (continuous_const.prodMk continuous_id)))).add
        continuous_const
  exact (Real.continuous_sqrt.comp hq).tendsto' z₀ 0
    (by simp [show k z₀ z₀ - 2 * k z₀ z₀ + k z₀ z₀ = 0 by ring])

end RKHSConfidence

/-- **Compact-domain kernel-measurability helper (without `SecondCountableTopology X`)**. -/
theorem measurable_kernel_of_compactSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {k : X → X → ℝ} (hk_cont : Continuous (Function.uncurry k))
    {x : ℕ → Ω → X} (hx : ∀ n, Measurable[ℱ n] (x n)) (i j : ℕ) :
    Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)) :=
  ((HasCompactSupport.of_compactSpace (Function.uncurry k)).measurable_of_prod hk_cont).comp
    (((hx i).mono (ℱ.mono (le_max_left i j)) le_rfl).prodMk
      ((hx j).mono (ℱ.mono (le_max_right i j)) le_rfl))

end ChowdhuryGopalanBounds

/-! ### 4. Noiseless base case (`R = 0`) and small-`σ` sharpness witness -/

section Witnesses
variable {X : Type*}

/-- **Noiseless base case (`R = 0`)**: under zero conditional sub-Gaussian variance parameter,
the uniform RKHS posterior bound holds with probability `1`. -/
theorem measureReal_forall_abs_sub_gpPostMean_le_zero_noise {Ω H : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {k : X → X → ℝ} (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b)
    {f : H} {B σ : ℝ} (hf : ‖f‖ ≤ B) (hσ : 0 < σ) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
    (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) 0 P) :
    P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ y i ω) z| ≤
        B * gpPostStd k σ (fun i : Fin n ↦ x i ω) z} = 1 := by
  have hae_zero : ∀ n : ℕ, ∀ᵐ ω ∂P, ε n ω = 0 := fun n ↦ by
    have hcomp := Kernel.HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero' (hsubG n)
    rwa [condExpKernel_comp_trim (ℱ.le n)] at hcomp
  refine measureReal_eq_one_of_ae ?_; filter_upwards [ae_all_iff.mpr hae_zero] with ω hω n z
  simpa [show (fun i : Fin n ↦ ε i ω) = 0 from funext fun i ↦ hω i] using
    abs_sub_gpPostMean_le_add_mul_gpPostStd hker hσ hf (fun i : Fin n ↦ x i ω)
      (fun i : Fin n ↦ ε i ω) (fun i : Fin n ↦ y i ω) (fun i ↦ hy i ω) z

/-- **Small-`σ` sharpness witness**: on `X = Unit` with `k _ _ = 1`, `B = 0`, `R = 1`, `δ = 1 / 2`,
and `ε 0 ∼ gaussianReal 0 1`, there exists `σ ∈ (0, 1)` (`σ = 1 / 100`) where omitting `σ⁻¹`
violates the `(1 - δ)` coverage guarantee (`P.real E < 1 - δ`). -/
theorem exists_small_sigma_unscaled_gpPostMean_counterexample :
    let k : Unit → Unit → ℝ := fun _ _ ↦ 1
    let P : Measure ℝ := gaussianReal 0 1
    let x : ℕ → Unit := fun _ ↦ ()
    let ε : ℕ → ℝ → ℝ := fun n ω ↦ if n = 0 then ω else 0
    ∃ σ ∈ Set.Ioo (0 : ℝ) 1, Matrix.PosSemidef k ∧ iIndepFun ε P ∧
      (∀ n, HasSubgaussianMGF (ε n) ((1 : ℝ) ^ 2).toNNReal P) ∧
      P.real {ω : ℝ | ∀ (n : ℕ) (z : Unit),
        |(0 : ℝ) - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ ε i ω) z| ≤
          ((0 : ℝ) + 1 * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / (1 / 2))))) *
            gpPostStd k σ (fun i : Fin n ↦ x i) z} < 1 - 1 / 2 := by
  intro k P x ε; refine ⟨1 / 100, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [posSemidef_iff_isPsdKernel, RKHS.isPsdKernel_iff]
    refine ⟨fun _ _ ↦ rfl, fun T z ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩⟩
    · ext i j; simp [k]
    · simp only [star_trivial, show c ⬝ᵥ (RKHS.gramMatrix k z *ᵥ c) = (∑ i, c i) ^ 2 by
        simp [dotProduct, Matrix.mulVec, RKHS.gramMatrix_apply, k, ← Finset.sum_mul, sq]]
      exact sq_nonneg _
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _; classical
    have hconst : ∀ i ≠ 0, P (ε i ⁻¹' sets i) = if (0 : ℝ) ∈ sets i then 1 else 0 := fun i hi ↦ by
      have hεi : ε i = fun _ ↦ 0 := funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim
      split_ifs with h0
      · rw [hεi, Set.preimage_const_of_mem h0]; exact measure_univ
      · rw [hεi, Set.preimage_const_of_notMem h0]; exact measure_empty
    by_cases hall : ∀ i ∈ S, i ≠ 0 → (0 : ℝ) ∈ sets i
    · by_cases h0S : 0 ∈ S
      · have hinter : (⋂ i ∈ S, ε i ⁻¹' sets i) = ε 0 ⁻¹' sets 0 := by
          ext ω; simp only [Set.mem_iInter]; refine ⟨fun h ↦ h 0 h0S, fun h0ω i hiS ↦ ?_⟩
          by_cases hi0 : i = 0; · subst hi0; exact h0ω
          · simp [ε, hi0, hall i hiS hi0]
        rw [hinter, ← Finset.mul_prod_erase S _ h0S, Finset.prod_eq_one fun i hi ↦ by
          rw [hconst i (Finset.ne_of_mem_erase hi), ite_eq_left_iff.mpr fun h ↦
            (h (hall i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))).elim], mul_one]
      · rw [show (⋂ i ∈ S, ε i ⁻¹' sets i) = Set.univ by
          ext ω; simp only [Set.mem_iInter, Set.mem_univ, iff_true]; intro i hiS
          have hi0 : i ≠ 0 := fun h ↦ h0S (h ▸ hiS); simp [ε, hi0, hall i hiS hi0], measure_univ]
        symm; refine Finset.prod_eq_one fun i hi ↦ ?_; have hi0 : i ≠ 0 := fun h ↦ h0S (h ▸ hi)
        rw [hconst i hi0, ite_eq_left_iff.mpr fun h ↦ (h (hall i hi hi0)).elim]
    · push Not at hall; obtain ⟨i₀, hi₀S, hi₀_ne, hi₀_not⟩ := hall
      rw [show (⋂ i ∈ S, ε i ⁻¹' sets i) = ∅ by
        ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀S, by simp [ε, hi₀_ne, hi₀_not]⟩, measure_empty]
      symm; refine Finset.prod_eq_zero hi₀S ?_
      rw [hconst i₀ hi₀_ne, ite_eq_right_iff.mpr fun h ↦ (hi₀_not h).elim]
  · intro n; rw [show ((1 : ℝ) ^ 2).toNNReal = 1 by norm_num]
    by_cases hn : n = 0
    · subst hn; simpa [ε, P] using hasSubgaussianMGF_id_gaussianReal 1
    · rw [show ε n = fun _ ↦ 0 from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
      exact ⟨fun _ ↦ by simp, fun _ ↦ by
        simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
        exact Real.one_le_exp (by positivity)⟩
  · set σ : ℝ := 1 / 100
    have hσ_pos : 0 < σ := by norm_num [σ]
    have hden_pos : 0 < 1 + σ ^ 2 := by positivity
    have hinv_mat : (nuggetMatrix (RKHS.gramMatrix k (fun i : Fin 1 ↦ x i)) (σ ^ 2))⁻¹ 0 0 =
        (1 + σ ^ 2)⁻¹ := by
      have hM : nuggetMatrix (RKHS.gramMatrix k (fun i : Fin 1 ↦ x i)) (σ ^ 2) =
          Matrix.of fun (_ _ : Fin 1) ↦ 1 + σ ^ 2 := by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [k]
      have hmul : (Matrix.of fun (_ _ : Fin 1) ↦ 1 + σ ^ 2) *
          (Matrix.of fun (_ _ : Fin 1) ↦ (1 + σ ^ 2)⁻¹) = 1 := by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [Matrix.mul_apply, hden_pos.ne']
      rw [hM, Matrix.inv_eq_right_inv hmul]; rfl
    have hmean : ∀ ω : ℝ, gpPostMean k σ (fun i : Fin 1 ↦ x i) (fun i : Fin 1 ↦ ε i ω) () =
        (1 + σ ^ 2)⁻¹ * ω := fun ω ↦ by
      simp only [gpPostMean_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
        Fin.val_zero, RKHS.kernelVec_apply, hinv_mat, k, ε, ↓reduceIte, one_mul]
    have hvar : gpPostVar k σ (fun i : Fin 1 ↦ x i) () = σ ^ 2 / (1 + σ ^ 2) := by
      simp only [gpPostVar_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
        RKHS.kernelVec_apply, hinv_mat, k]; field_simp [hden_pos.ne']; ring
    have hstd : gpPostStd k σ (fun i : Fin 1 ↦ x i) () = σ / Real.sqrt (1 + σ ^ 2) := by
      rw [gpPostStd_def, hvar, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ_pos.le]
    have hinfo : gpMaxInfoGain k σ 1 = 2⁻¹ * Real.log (1 + σ⁻¹ ^ 2) := by
      have hsample : ∀ y : Fin 1 → Unit, gpSampleInfoGain k σ y = 2⁻¹ * Real.log (1 + σ⁻¹ ^ 2) :=
        fun y ↦ by
          have hmat : 1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k y =
              Matrix.of fun (_ _ : Fin 1) ↦ 1 + σ⁻¹ ^ 2 := by
            ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [k]
          rw [gpSampleInfoGain_def, hmat, Matrix.det_fin_one, Matrix.of_apply]
      rw [gpMaxInfoGain_def, show Set.range (fun y : Fin 1 → Unit ↦ gpSampleInfoGain k σ y) =
        {2⁻¹ * Real.log (1 + σ⁻¹ ^ 2)} by
          ext r; simp only [Set.mem_range, hsample, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨fun _ ↦ (), hr.symm⟩⟩, csSup_singleton]
    have hlog_sig : Real.log (1 + σ⁻¹ ^ 2) ≤ 200 :=
      (Real.log_le_log (by positivity) (by norm_num [σ] : 1 + σ⁻¹ ^ 2 ≤ (101 : ℝ) ^ 2)).trans
        (by rw [Real.log_pow]; norm_num
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101)])
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      norm_num; linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    set β : ℝ := Real.sqrt (2 * (gpMaxInfoGain k σ 1 + 1 + Real.log (1 / (1 / 2))))
    have hβ_sq : β ^ 2 ≤ 204 := by
      have h_in : 0 ≤ 2 * (gpMaxInfoGain k σ 1 + 1 + Real.log (1 / (1 / 2))) := by
        rw [hinfo]
        have h1 : 0 ≤ Real.log (1 + σ⁻¹ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg σ⁻¹])
        have h2 : 0 ≤ Real.log (1 / (1 / 2 : ℝ)) := by norm_num; exact Real.log_nonneg one_le_two
        linarith
      rw [Real.sq_sqrt h_in, hinfo]; linarith
    have hthresh : β * (σ / Real.sqrt (1 + σ ^ 2)) / (1 + σ ^ 2)⁻¹ ≤ 1 / 4 := by
      have hrt_ne : Real.sqrt (1 + σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
      rw [show β * (σ / Real.sqrt (1 + σ ^ 2)) / (1 + σ ^ 2)⁻¹ = σ * Real.sqrt (1 + σ ^ 2) * β by
        field_simp [hden_pos.ne', hrt_ne]; rw [Real.sq_sqrt hden_pos.le],
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, mul_pow, Real.sq_sqrt hden_pos.le]
      nlinarith [sq_nonneg β, show σ ^ 2 * (1 + σ ^ 2) ≤ 2 / 10000 by norm_num [σ]]
    let E : Set ℝ := {ω : ℝ | ∀ (n : ℕ) (z : Unit),
      |(0 : ℝ) - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ ε i ω) z| ≤
        ((0 : ℝ) + 1 * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / (1 / 2))))) *
          gpPostStd k σ (fun i : Fin n ↦ x i) z}
    have hE_sub : E ⊆ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := fun ω hω ↦ by
      have h1 := hω 1 ()
      rw [zero_sub, abs_neg, hmean ω, abs_mul, abs_of_pos (inv_pos.mpr hden_pos),
        zero_add, one_mul, hstd] at h1
      change (1 + σ ^ 2)⁻¹ * |ω| ≤ β * (σ / Real.sqrt (1 + σ ^ 2)) at h1; rw [mul_comm] at h1
      exact abs_le.mp (((le_div_iff₀ (inv_pos.mpr hden_pos)).mpr h1).trans hthresh)
    have hpdf_le : ∀ u : ℝ, gaussianPDFReal 0 1 u ≤ 1 / 2 := fun u ↦ by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ zero_lt_two (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]))
      have hexp : Real.exp (-u ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      exact (mul_le_mul hinv hexp (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one _)
    have hIcc_le : P.real (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) ≤ 1 / 4 := by
      have hp :=
        gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero (Set.Icc (-(1 / 4 : ℝ)) (1 / 4))
      have hint_le : (∫ u in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), gaussianPDFReal 0 1 u) ≤
          ∫ _u in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (1 / 2 : ℝ) :=
        setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (by simp [Real.volume_Icc])) hpdf_le
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hint_le
      have hnn : 0 ≤ ∫ u in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), gaussianPDFReal 0 1 u :=
        setIntegral_nonneg measurableSet_Icc fun u _ ↦ gaussianPDFReal_nonneg 0 1 u
      rw [measureReal_def, show P = gaussianReal 0 1 from rfl, hp, ENNReal.toReal_ofReal hnn]
      linarith
    have hPE_le := measureReal_mono_subset (P := P) hE_sub
    change P.real E < 1 - 1 / 2; linarith

end Witnesses

end ProbabilityTheory
