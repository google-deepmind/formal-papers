/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.TanhApproximation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Tanh Neural Network Exponential, Trigonometric, and Parallel Product-Sum Approximation

This module builds on `PaperLib.NumericalAnalysis.NeuralNetwork.TanhApproximation` to establish
exponential Bernstein-ellipse convergence rates for `Real.tanh` networks approximating
`t ↦ Real.exp (-a * t)` and `x ↦ Real.sin (ω * x)` on `[0, 1]`, constant-size width-3 depth-2
`Real.tanh` multiplication networks (`13` parameters, at most `11` nonzero parameters), parallel
product and product-sum assembly with additive nonzero parameter bounds, and concrete positive
and negative sharpness witnesses. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Bernstein-ellipse exponential and sine approximation**:
  `NeuralNetwork.exists_tanh_ann_approx_exp_neg`,
  `NeuralNetwork.exists_tanh_ann_approx_sin`.
- **Scalar multiplication and parallel assembly**:
  `NeuralNetwork.exists_tanh_ann_approx_mul`,
  `NeuralNetwork.exists_tanh_ann_approx_parallel_mul`,
  `NeuralNetwork.exists_tanh_ann_approx_parallel_mul_sum`.
- **Positive benchmarks and sharpness witnesses**:
  `NeuralNetwork.tanh_strictMono_and_abs_lt_one`,
  `NeuralNetwork.exists_tanh_ann_approx_sin_concrete`,
  `NeuralNetwork.exists_tanh_ann_approx_exp_neg_concrete`,
  `NeuralNetwork.exists_tanh_ann_approx_mul_unit`,
  `NeuralNetwork.no_singleLayer_ann_approx_quadratic`,
  `NeuralNetwork.no_singleLayer_ann_approx_sin`,
  `NeuralNetwork.no_zeroBias_tanh_ann_approx_one`.

## References

- T. De Ryck, S. Lanthaler, and S. Mishra, *On the approximation of functions by tanh neural
  networks*, Neural Networks (2021), doi:10.1016/j.neunet.2021.08.015.
- G. A. Anastassiou, *Multivariate hyperbolic tangent neural network approximation*, Computers &
  Mathematics with Applications **61** (2011), no. 4, 809–821, doi:10.1016/j.camwa.2010.12.029.
- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  doi:10.1007/978-3-662-02888-9.
* Yuval Zelig, Shai Dekel, *Numerical Methods For PDEs Over Manifolds Using Spectral Physics
  Informed Neural Networks*, arXiv:2302.05322 (2023) (source licensed under CC BY 4.0).

## Tags

neural networks, hyperbolic tangent, Bernstein ellipse, function approximation
-/

public section

open scoped BigOperators Matrix Polynomial

namespace NeuralNetwork

/-! ### Bernstein-Ellipse Exponential and Trigonometric Approximation -/

section BernsteinExpAndSin

private lemma bernsteinSemiMajor_two : Complex.bernsteinSemiMajor 2 = 5 / 4 := by
  rw [Complex.bernsteinSemiMajor_def]
  norm_num

private lemma bernsteinSemiMinor_two : Complex.bernsteinSemiMinor 2 = 3 / 4 := by
  rw [Complex.bernsteinSemiMinor_def]
  norm_num

private lemma abs_re_lt_of_mem_bernsteinEllipse_two {w : ℂ}
    (hw : w ∈ Complex.bernsteinEllipse 2) : |w.re| < 5 / 4 := by
  have hmem := (Complex.mem_bernsteinEllipse_iff (by norm_num : (1 : ℝ) < 2)).mp hw
  rw [bernsteinSemiMajor_two, bernsteinSemiMinor_two] at hmem
  have hsq : w.re ^ 2 < (5 / 4 : ℝ) ^ 2 := by
    have hdiv : (w.re / (5 / 4)) ^ 2 < 1 := by linarith [sq_nonneg (w.im / (3 / 4))]
    rw [div_pow] at hdiv
    nlinarith
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (by norm_num))

private lemma abs_im_lt_of_mem_bernsteinEllipse_two {w : ℂ}
    (hw : w ∈ Complex.bernsteinEllipse 2) : |w.im| < 3 / 4 := by
  have hmem := (Complex.mem_bernsteinEllipse_iff (by norm_num : (1 : ℝ) < 2)).mp hw
  rw [bernsteinSemiMajor_two, bernsteinSemiMinor_two] at hmem
  have hsq : w.im ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    have hdiv : (w.im / (3 / 4)) ^ 2 < 1 := by linarith [sq_nonneg (w.re / (5 / 4))]
    rw [div_pow] at hdiv
    nlinarith
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (by norm_num))

private lemma exists_tanh_ann_approx_of_bernsteinEllipse_two
    (g : ℝ → ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (F : ℂ → ℂ) (M : ℝ) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ)
    (hg : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
      g t = f ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse 2, ‖F w‖ ≤ M)
    (hM_rate : 2 * M * (2 : ℝ) ^ (-(n : ℤ)) ≤ δ / 2) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.paramCount ≤ 3 * n + 4 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ t) 0 - g t| < δ := by
  -- Step 1: Truncate the Chebyshev series of `F` on `[-1, 1]` to degree `≤ n` within `δ / 2`.
  let P : ℝ[X] := Polynomial.Chebyshev.bernsteinChebyshevPartialSum F n
  have hP_deg : P.natDegree ≤ n :=
    Polynomial.natDegree_le_iff_degree_le.mpr
      (Polynomial.mem_degreeLE.mp
        (Polynomial.Chebyshev.bernsteinChebyshevPartialSum_mem_degreeLE F n))
  have hcheb := Polynomial.Chebyshev.norm_sub_bernsteinChebyshevPartialSum_le
    (by norm_num : (1 : ℝ) < 2) f hF_diff hF_ext hF_bound n
  have hcheb_half : ‖f - P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ δ / 2 := by
    have hdiv1 : (2 * M * (2 : ℝ) ^ (-(n : ℤ))) / ((2 : ℝ) - 1) =
        2 * M * (2 : ℝ) ^ (-(n : ℤ)) := by norm_num
    exact hcheb.trans (hdiv1.symm ▸ hM_rate)
  -- Step 2: Approximate `P` on `[-1, 1]` by a depth-2 `tanh` network and pull back along `2t - 1`.
  obtain ⟨ΦI, hinI, houtI, hlenI, _, hparamI, hpolyI⟩ :=
    exists_tanh_ann_approx_polynomial_Icc P (half_pos hδ)
  let L : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ 2, fun _ ↦ -1⟩
  have hcomp_eq : ΦI.inDim = (ANN.single L).outDim := by rw [hinI, ANN.outDim_single]
  let Φ : ANN := ΦI.comp (ANN.single L) hcomp_eq
  refine ⟨Φ, rfl, houtI, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [ANN.length_comp, hlenI, ANN.length_single]
  · have hdims : Φ.dims = ΦI.dims := by
      rw [ANN.dims_comp, ANN.dims_single]
      have hhead : ΦI.dims.head ΦI.dims_ne_nil = 1 := ΦI.chain.head_dims.trans hinI
      simpa [hhead] using List.cons_head_tail ΦI.dims_ne_nil
    rw [ANN.paramCount_eq_of_dims_eq hdims]
    exact hparamI.trans (by omega)
  · have hx_mem : 2 * t - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hreal : Φ.realizeAt Real.tanh (ANN.inDim_single L) houtI (fun _ ↦ t) 0 =
        ΦI.realizeAt Real.tanh hinI houtI (fun _ ↦ 2 * t - 1) 0 := by
      rw [ANN.realizeAt_comp ΦI (ANN.single L) hcomp_eq Real.tanh
        (ANN.inDim_single L) (ANN.outDim_single L) hinI houtI]
      congr 2
      ext i
      fin_cases i
      change L.eval (fun _ ↦ t) 0 = 2 * t - 1
      simp only [L, AffineLayer.eval_def, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.sum_univ_one]
      ring
    have hpoly_t := hpolyI (2 * t - 1) hx_mem
    have hcheb_t : |f ⟨2 * t - 1, hx_mem⟩ - P.eval (2 * t - 1)| ≤ δ / 2 := by
      have hpt := ContinuousMap.norm_coe_le_norm
        (f - P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨2 * t - 1, hx_mem⟩
      rw [sub_apply, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, Real.norm_eq_abs] at hpt
      exact hpt.trans hcheb_half
    rw [hg t ht, hreal]
    calc |ΦI.realizeAt Real.tanh hinI houtI (fun _ ↦ 2 * t - 1) 0 - f ⟨2 * t - 1, hx_mem⟩|
        ≤ |ΦI.realizeAt Real.tanh hinI houtI (fun _ ↦ 2 * t - 1) 0 - P.eval (2 * t - 1)| +
            |P.eval (2 * t - 1) - f ⟨2 * t - 1, hx_mem⟩| :=
          abs_sub_le _ _ _
      _ = |ΦI.realizeAt Real.tanh hinI houtI (fun _ ↦ 2 * t - 1) 0 - P.eval (2 * t - 1)| +
            |f ⟨2 * t - 1, hx_mem⟩ - P.eval (2 * t - 1)| := by
          rw [abs_sub_comm (P.eval (2 * t - 1))]
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hpoly_t hcheb_t
      _ = δ := add_halves δ

private lemma exp_bound_of_ceil {A δ : ℝ} (hδ : 0 < δ) :
    2 * Real.exp A * (2 : ℝ) ^ (-(⌈(A + Real.log (4 / δ)) / Real.log 2⌉₊ : ℤ)) ≤ δ / 2 := by
  set n : ℕ := ⌈(A + Real.log (4 / δ)) / Real.log 2⌉₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle_n : A + Real.log (4 / δ) ≤ (n : ℝ) * Real.log 2 := by
    by_cases hnonneg : 0 ≤ (A + Real.log (4 / δ)) / Real.log 2
    · exact (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
    · have hneg : A + Real.log (4 / δ) < 0 := by
        by_contra hge
        push Not at hge
        exact hnonneg (div_nonneg hge hlog2.le)
      exact hneg.le.trans (mul_nonneg (Nat.cast_nonneg n) hlog2.le)
  have hexp_le : Real.exp A * 4 / δ ≤ (2 : ℝ) ^ n := by
    calc Real.exp A * 4 / δ
        = Real.exp A * (4 / δ) := by ring
      _ = Real.exp A * Real.exp (Real.log (4 / δ)) := by
          rw [Real.exp_log (div_pos (by norm_num) hδ)]
      _ = Real.exp (A + Real.log (4 / δ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hle_n
      _ = (2 : ℝ) ^ n := by
          rw [mul_comm (n : ℝ) (Real.log 2),
            ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ h2n_pos zero_lt_two]
  have h4 : Real.exp A * 4 ≤ (2 : ℝ) ^ n * δ := (div_le_iff₀ hδ).mp hexp_le
  linarith

/-- Uniform approximation of `t ↦ Real.exp (-a * t)` (`a ≥ 0`) within `δ > 0` on `[0, 1]` by a
2-layer `Real.tanh` network (`inDim = 1, outDim = 1, length = 2`) with
`paramCount ≤ 3 * ⌈(a / 8 + Real.log (4 / δ)) / Real.log 2⌉₊ + 4`. -/
theorem exists_tanh_ann_approx_exp_neg {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.paramCount ≤ 3 * ⌈(a / 8 + Real.log (4 / δ)) / Real.log 2⌉₊ + 4 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ t) 0 - Real.exp (-a * t)| < δ := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ Real.exp (-a * (x.val + 1) / 2), by fun_prop⟩
  let F : ℂ → ℂ := fun w ↦ Complex.exp (-(a : ℂ) * (w + 1) / 2)
  have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2) :=
    (by fun_prop : Differentiable ℂ F).differentiableOn
  have hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ) := by
    intro x
    simp only [F, f, ContinuousMap.coe_mk]
    push_cast
    rfl
  have hF_bound : ∀ w ∈ Complex.bernsteinEllipse 2, ‖F w‖ ≤ Real.exp (a / 8) := by
    intro w hw
    have hw_re := abs_re_lt_of_mem_bernsteinEllipse_two hw
    have hre_gt : -5 / 4 < w.re := by linarith [(abs_lt.mp hw_re).1]
    have hre_eq : (-(a : ℂ) * (w + 1) / 2).re = -a * (w.re + 1) / 2 := by
      simp [Complex.div_ofNat_re, Complex.mul_re]
    rw [Complex.norm_exp, hre_eq]
    apply Real.exp_le_exp.mpr
    nlinarith
  refine exists_tanh_ann_approx_of_bernsteinEllipse_two
    (fun t ↦ Real.exp (-a * t)) f F (Real.exp (a / 8))
    ⌈(a / 8 + Real.log (4 / δ)) / Real.log 2⌉₊ hδ
    (fun t _ ↦ by
      simp only [f, ContinuousMap.coe_mk]
      congr 1
      ring)
    hF_diff hF_ext hF_bound (exp_bound_of_ceil hδ)

private lemma norm_complex_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]
    simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]
    simp
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ * ‖Complex.I‖ /
          ‖(2 : ℂ)‖ := by
        rw [norm_div, norm_mul]
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) * 1 / 2 := by
        rw [Complex.norm_I, Complex.norm_two]
        gcongr
        exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2, mul_one]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        have hle1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
        have hle2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs z.im)
        linarith
    _ = Real.exp |z.im| := by ring

/-- Uniform approximation of `x ↦ Real.sin (ω * x)` (`ω ≥ 0`) within `δ > 0` on `[0, 1]` by a
2-layer `Real.tanh` network (`inDim = 1, outDim = 1, length = 2`) with
`paramCount ≤ 3 * ⌈(ω + Real.log (4 / δ)) / Real.log 2⌉₊ + 4`. -/
theorem exists_tanh_ann_approx_sin {ω δ : ℝ} (hω : 0 ≤ ω) (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.paramCount ≤ 3 * ⌈(ω + Real.log (4 / δ)) / Real.log 2⌉₊ + 4 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 - Real.sin (ω * x)| < δ := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun u ↦ Real.sin (ω * (u.val + 1) / 2), by fun_prop⟩
  let F : ℂ → ℂ := fun w ↦ Complex.sin ((ω : ℂ) * (w + 1) / 2)
  have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2) :=
    (by fun_prop : Differentiable ℂ F).differentiableOn
  have hF_ext : ∀ u : Set.Icc (-1 : ℝ) 1, F (u.val : ℂ) = (f u : ℂ) := by
    intro u
    simp only [F, f, ContinuousMap.coe_mk]
    push_cast
    rfl
  have hF_bound : ∀ w ∈ Complex.bernsteinEllipse 2, ‖F w‖ ≤ Real.exp ω := by
    intro w hw
    have hw_im := abs_im_lt_of_mem_bernsteinEllipse_two hw
    have him_eq : ((ω : ℂ) * (w + 1) / 2).im = ω * w.im / 2 := by
      simp [Complex.div_ofNat_im, Complex.mul_im]
    refine (norm_complex_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    rw [him_eq, abs_div, abs_mul, abs_of_nonneg hω, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  refine exists_tanh_ann_approx_of_bernsteinEllipse_two
    (fun x ↦ Real.sin (ω * x)) f F (Real.exp ω)
    ⌈(ω + Real.log (4 / δ)) / Real.log 2⌉₊ hδ
    (fun x _ ↦ by
      simp only [f, ContinuousMap.coe_mk]
      congr 1
      ring)
    hF_diff hF_ext hF_bound (exp_bound_of_ceil hδ)

end BernsteinExpAndSin

/-! ### Scalar Multiplication and Parallel Product-Sum Networks -/

section MulAndParallelAssembly

private lemma tanh_eq_two_mul_sigmoid_sub_one (s : ℝ) :
    Real.tanh s = 2 * Real.sigmoid (2 * s) - 1 := by
  have h := Real.sigmoid_eq_one_add_tanh_div_two (2 * s)
  rw [mul_div_cancel_left₀ s two_ne_zero] at h
  linarith

private lemma tanh_div_two_eq (u : ℝ) : Real.tanh (u / 2) = 2 * Real.sigmoid u - 1 := by
  linarith [Real.sigmoid_eq_one_add_tanh_div_two u]

private lemma exists_sigmoid_second_diff_eq (c x y η : ℝ) :
    ∃ θ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ θ₂ ∈ Set.Ioo (0 : ℝ) 1,
      Real.sigmoid (c + η * (x + y)) - Real.sigmoid (c + η * x) -
          Real.sigmoid (c + η * y) + Real.sigmoid c =
        η ^ 2 * x * y * iteratedDeriv 2 Real.sigmoid (c + η * (θ₂ * x + θ₁ * y)) := by
  -- Step 1: Apply the mean value theorem in the `y`-direction to the `x`-increment `h`.
  let h : ℝ → ℝ := fun t ↦ Real.sigmoid (c + η * (x + t * y)) - Real.sigmoid (c + η * t * y)
  let h' : ℝ → ℝ := fun t ↦
    η * y * (iteratedDeriv 1 Real.sigmoid (c + η * (x + t * y)) -
      iteratedDeriv 1 Real.sigmoid (c + η * t * y))
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t _
    have hd1 : DifferentiableAt ℝ Real.sigmoid (c + η * (x + t * y)) :=
      (contDiff_sigmoid.differentiable (by decide)) _
    have hd2 : DifferentiableAt ℝ Real.sigmoid (c + η * t * y) :=
      (contDiff_sigmoid.differentiable (by decide)) _
    have ha1 : HasDerivAt (fun s : ℝ ↦ c + η * (x + s * y)) (η * y) t := by
      simpa using ((((hasDerivAt_id' t).mul_const y).const_add x).const_mul η).const_add c
    have ha2 : HasDerivAt (fun s : ℝ ↦ c + η * s * y) (η * y) t := by
      simpa using (((hasDerivAt_id' t).const_mul η).mul_const y).const_add c
    have hc1 : HasDerivAt (fun s ↦ Real.sigmoid (c + η * (x + s * y)))
        (iteratedDeriv 1 Real.sigmoid (c + η * (x + t * y)) * (η * y)) t := by
      rw [iteratedDeriv_one]
      simpa [Function.comp_def] using hd1.hasDerivAt.comp t ha1
    have hc2 : HasDerivAt (fun s ↦ Real.sigmoid (c + η * s * y))
        (iteratedDeriv 1 Real.sigmoid (c + η * t * y) * (η * y)) t := by
      rw [iteratedDeriv_one]
      simpa [Function.comp_def] using hd2.hasDerivAt.comp t ha2
    convert hc1.fun_sub hc2 using 1
    dsimp [h']
    ring
  obtain ⟨θ₁, hθ₁, hslope1⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one
    (by fun_prop : ContinuousOn h (Set.Icc 0 1)) hh_deriv
  -- Step 2: Apply the mean value theorem in the `x`-direction to `σ'`.
  let g : ℝ → ℝ := fun s ↦ iteratedDeriv 1 Real.sigmoid (c + η * (s * x + θ₁ * y))
  let g' : ℝ → ℝ := fun s ↦
    η * x * iteratedDeriv 2 Real.sigmoid (c + η * (s * x + θ₁ * y))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((contDiff_sigmoid.continuous_iteratedDeriv (m := 1) (by decide)).comp
      (by fun_prop)).continuousOn
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s _
    have hd : DifferentiableAt ℝ (iteratedDeriv 1 Real.sigmoid) (c + η * (s * x + θ₁ * y)) :=
      (contDiff_sigmoid.differentiable_iteratedDeriv (m := 1) (WithTop.coe_lt_top _)) _
    have ha : HasDerivAt (fun u : ℝ ↦ c + η * (u * x + θ₁ * y)) (η * x) s := by
      simpa using ((((hasDerivAt_id' s).mul_const x).add_const (θ₁ * y)).const_mul η).const_add c
    have hc : HasDerivAt g
        (deriv (iteratedDeriv 1 Real.sigmoid) (c + η * (s * x + θ₁ * y)) * (η * x)) s := by
      simpa [g, Function.comp_def] using hd.hasDerivAt.comp s ha
    convert hc using 1
    dsimp [g']
    rw [iteratedDeriv_succ]
    ring
  obtain ⟨θ₂, hθ₂, hslope2⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont hg_deriv
  refine ⟨θ₁, hθ₁, θ₂, hθ₂, ?_⟩
  have h1 : Real.sigmoid (c + η * (x + y)) - Real.sigmoid (c + η * x) -
      Real.sigmoid (c + η * y) + Real.sigmoid c = (h 1 - h 0) / (1 - 0) := by
    rw [sub_zero, div_one]
    simp only [h, zero_mul, add_zero, mul_zero, one_mul, mul_one, sub_eq_add_neg]
    ring
  have h2 : iteratedDeriv 1 Real.sigmoid (c + η * (x + θ₁ * y)) -
      iteratedDeriv 1 Real.sigmoid (c + η * θ₁ * y) = (g 1 - g 0) / (1 - 0) := by
    rw [sub_zero, div_one]
    simp only [g, zero_mul, zero_add, one_mul, mul_assoc, sub_eq_add_neg]
  rw [h1, ← hslope1]
  dsimp [h']
  rw [h2, ← hslope2]
  dsimp [g']
  ring

private lemma abs_iteratedDeriv_three_sigmoid_le (u : ℝ) :
    |iteratedDeriv 3 Real.sigmoid u| ≤ 13 := by
  rw [Real.iteratedDeriv_three_sigmoid_eq]
  have hs0 : 0 < Real.sigmoid u := Real.sigmoid_pos u
  have hs1 : Real.sigmoid u < 1 := Real.sigmoid_lt_one u
  have habs1 : |Real.sigmoid u| ≤ 1 := abs_le.mpr ⟨by linarith, hs1.le⟩
  have habs2 : |1 - Real.sigmoid u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs3 : |1 - 6 * Real.sigmoid u + 6 * Real.sigmoid u ^ 2| ≤ 13 := by
    have hsq : Real.sigmoid u ^ 2 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ Real.sigmoid u ^ 2 := sq_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul]
  calc |Real.sigmoid u| * |1 - Real.sigmoid u| * |1 - 6 * Real.sigmoid u + 6 * Real.sigmoid u ^ 2|
      ≤ 1 * 1 * 13 := by gcongr
    _ = 13 := by norm_num

private lemma abs_iteratedDeriv_two_sigmoid_sub_le (c z : ℝ) :
    |iteratedDeriv 2 Real.sigmoid z - iteratedDeriv 2 Real.sigmoid c| ≤ 13 * |z - c| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := iteratedDeriv 2 Real.sigmoid) (f' := iteratedDeriv 3 Real.sigmoid)
    (s := Set.univ) (C := 13)
    (fun u _ ↦ by
      rw [congrFun (iteratedDeriv_succ (n := 2)) u]
      exact ((contDiff_sigmoid.differentiable_iteratedDeriv (m := 2) (WithTop.coe_lt_top _))
        u).hasDerivAt.hasDerivWithinAt)
    (fun u _ ↦ by simpa [Real.norm_eq_abs] using abs_iteratedDeriv_three_sigmoid_le u)
    convex_univ (Set.mem_univ c) (Set.mem_univ z)
  simpa [Real.norm_eq_abs] using h

/-- Constant-size scalar multiplication network: for any `B > 0` and `δ > 0`, there exists a
2-layer `Real.tanh` network (`inDim = 2, outDim = 1, length = 2`) with hidden width `3`, total
parameter count `13`, and at most `11` nonzero parameters approximating `(x, y) ↦ x * y` uniformly
within `δ` on `[-B, B]^2`. -/
theorem exists_tanh_ann_approx_mul {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 2, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.dimAt 1 = 3 ∧ Φ.paramCount = 13 ∧ Φ.nonzeroParamCount ≤ 11 ∧
      ∀ x y : ℝ, |x| ≤ B → |y| ≤ B →
        |Φ.realizeAt Real.tanh hin hout ![x, y] 0 - x * y| < δ := by
  -- Step 1: Choose finite-difference step `η` and assemble the 3-neuron hidden layer.
  have hc2 : iteratedDeriv 2 Real.sigmoid 1 ≠ 0 := by
    simp [Real.iteratedDeriv_two_sigmoid_eq_zero_iff]
  let η : ℝ := min 1 (δ * |iteratedDeriv 2 Real.sigmoid 1| / (56 * B ^ 3))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (mul_pos hδ (abs_pos.mpr hc2)) (by positivity))
  have hη_le : η ≤ δ * |iteratedDeriv 2 Real.sigmoid 1| / (56 * B ^ 3) := min_le_right _ _
  let κ : ℝ := (η ^ 2 * iteratedDeriv 2 Real.sigmoid 1)⁻¹
  let W₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, _ => η / 2
    | 1, 0 => η / 2
    | 2, 1 => η / 2
    | _, _ => 0
  let b₁ : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let w₂ : Fin 3 → ℝ := fun i ↦
    match i.val with
    | 0 => κ / 2
    | _ => -(κ / 2)
  let b₂ : ℝ := κ * Real.sigmoid 1 - κ / 2
  let Φ : ANN := ANN.singleHiddenLayer W₁ b₁ w₂ b₂
  refine ⟨Φ, rfl, rfl, rfl, rfl, ?_, ?_, fun x y hx hy ↦ ?_⟩
  · rw [ANN.paramCount_singleHiddenLayer]
  · -- Step 2: Count nonzero entries (2 entries of `W₁` are zero, leaving `≤ 4 + 3 + 3 + 1 = 11`).
    change (AffineLayer.nnzWeight W₁ + AffineLayer.nnzBias b₁) +
        (AffineLayer.nnzWeight (Matrix.of fun (_ : Fin 1) j ↦ w₂ j) +
          AffineLayer.nnzBias (fun (_ : Fin 1) ↦ b₂)) ≤ 11
    have hw1 : AffineLayer.nnzWeight W₁ ≤ 4 := by
      rw [AffineLayer.nnzWeight_def, Fin.sum_univ_three]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, W₁, Matrix.of_apply,
        nzInd_zero]
      have h00 := nzInd_le_one (η / 2)
      omega
    have hb1 : AffineLayer.nnzBias b₁ ≤ 3 := by
      rw [AffineLayer.nnzBias_def, Fin.sum_univ_three]
      dsimp [b₁]
      have h0 := nzInd_le_one ((1 : ℝ) / 2)
      omega
    have hw2 : AffineLayer.nnzWeight (Matrix.of fun (_ : Fin 1) j ↦ w₂ j) ≤ 3 := by
      rw [AffineLayer.nnzWeight_def, Fin.sum_univ_one, Fin.sum_univ_three]
      simp only [Matrix.of_apply]
      have h0 := nzInd_le_one (w₂ 0)
      have h1 := nzInd_le_one (w₂ 1)
      have h2 := nzInd_le_one (w₂ 2)
      omega
    have hb2 : AffineLayer.nnzBias (fun (_ : Fin 1) ↦ b₂) ≤ 1 := by
      rw [AffineLayer.nnzBias_def, Fin.sum_univ_one]
      exact nzInd_le_one b₂
    omega
  · -- Step 3: Express the realization as a scaled second difference of `Real.sigmoid` and bound.
    have hreal : Φ.realize Real.tanh ![x, y] 0 =
        κ * (Real.sigmoid (1 + η * (x + y)) - Real.sigmoid (1 + η * x) -
          Real.sigmoid (1 + η * y) + Real.sigmoid 1) := by
      change (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realize Real.tanh ![x, y] 0 = _
      rw [ANN.realize_singleHiddenLayer, Fin.sum_univ_three]
      have hr0 : (W₁.mulVec ![x, y]) 0 + b₁ 0 = (1 + η * (x + y)) / 2 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W₁, b₁, Matrix.of_apply,
          Fin.val_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hr1 : (W₁.mulVec ![x, y]) 1 + b₁ 1 = (1 + η * x) / 2 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W₁, b₁, Matrix.of_apply,
          Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hr2 : (W₁.mulVec ![x, y]) 2 + b₁ 2 = (1 + η * y) / 2 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W₁, b₁, Matrix.of_apply,
          Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hr0, hr1, hr2, tanh_div_two_eq, tanh_div_two_eq, tanh_div_two_eq]
      simp only [w₂, b₂, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    change |Φ.realize Real.tanh ![x, y] 0 - x * y| < δ
    rw [hreal]
    obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hdiff⟩ := exists_sigmoid_second_diff_eq 1 x y η
    rw [hdiff]
    set z : ℝ := 1 + η * (θ₂ * x + θ₁ * y)
    have hden_ne : η ^ 2 * iteratedDeriv 2 Real.sigmoid 1 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hη_pos.ne') hc2
    have hsub_eq : κ * (η ^ 2 * x * y * iteratedDeriv 2 Real.sigmoid z) - x * y =
        κ * (η ^ 2 * x * y *
          (iteratedDeriv 2 Real.sigmoid z - iteratedDeriv 2 Real.sigmoid 1)) := by
      dsimp [κ]
      field_simp [hden_ne]
    have hz_bound : |z - 1| ≤ 2 * η * B := by
      have hzeq : z - 1 = η * (θ₂ * x + θ₁ * y) := by dsimp [z]; ring
      rw [hzeq, abs_mul, abs_of_pos hη_pos]
      calc η * |θ₂ * x + θ₁ * y|
          ≤ η * (|θ₂ * x| + |θ₁ * y|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hη_pos.le
        _ = η * (|θ₂| * |x| + |θ₁| * |y|) := by rw [abs_mul, abs_mul]
        _ ≤ η * (1 * B + 1 * B) := by
            gcongr
            · exact abs_le.mpr ⟨by linarith [hθ₂.1], hθ₂.2.le⟩
            · exact abs_le.mpr ⟨by linarith [hθ₁.1], hθ₁.2.le⟩
        _ = 2 * η * B := by ring
    have hσ2_bound : |iteratedDeriv 2 Real.sigmoid z - iteratedDeriv 2 Real.sigmoid 1| ≤
        26 * η * B := by
      calc |iteratedDeriv 2 Real.sigmoid z - iteratedDeriv 2 Real.sigmoid 1|
          ≤ 13 * |z - 1| := abs_iteratedDeriv_two_sigmoid_sub_le 1 z
        _ ≤ 13 * (2 * η * B) := mul_le_mul_of_nonneg_left hz_bound (by norm_num)
        _ = 26 * η * B := by ring
    have hκ_abs : |κ| = (η ^ 2 * |iteratedDeriv 2 Real.sigmoid 1|)⁻¹ := by
      dsimp [κ]
      rw [abs_inv, abs_mul, abs_pow, abs_of_pos hη_pos]
    rw [hsub_eq, abs_mul, abs_mul, abs_mul, hκ_abs, abs_mul, abs_pow, abs_of_pos hη_pos]
    calc (η ^ 2 * |iteratedDeriv 2 Real.sigmoid 1|)⁻¹ *
            (η ^ 2 * |x| * |y| *
              |iteratedDeriv 2 Real.sigmoid z - iteratedDeriv 2 Real.sigmoid 1|)
        ≤ (η ^ 2 * |iteratedDeriv 2 Real.sigmoid 1|)⁻¹ *
            (η ^ 2 * B * B * (26 * η * B)) := by
          gcongr
      _ = η * (26 * B ^ 3 / |iteratedDeriv 2 Real.sigmoid 1|) := by
          have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη_pos.ne'
          have hc2_abs : |iteratedDeriv 2 Real.sigmoid 1| ≠ 0 := abs_ne_zero.mpr hc2
          field_simp [hη2, hc2_abs]
      _ ≤ (δ * |iteratedDeriv 2 Real.sigmoid 1| / (56 * B ^ 3)) *
            (26 * B ^ 3 / |iteratedDeriv 2 Real.sigmoid 1|) := by
          gcongr
      _ = (26 / 56 : ℝ) * δ := by
          have hc2_abs : |iteratedDeriv 2 Real.sigmoid 1| ≠ 0 := abs_ne_zero.mpr hc2
          have hB3 : B ^ 3 ≠ 0 := pow_ne_zero 3 hB.ne'
          field_simp [hc2_abs, hB3]
      _ < δ := by linarith

private lemma continuous_tanh' : Continuous Real.tanh := by
  rw [funext tanh_eq_two_mul_sigmoid_sub_one]
  fun_prop

private lemma hasDerivAt_tanh_sub_id (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.tanh s - s) (-(Real.tanh t ^ 2)) t := by
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have hsig : HasDerivAt (fun s : ℝ ↦ Real.sigmoid (2 * s))
      (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) t :=
    (Real.hasDerivAt_sigmoid (2 * t)).comp t h2t
  have hsub : HasDerivAt (fun s : ℝ ↦ 2 * Real.sigmoid (2 * s) - 1 - s)
      (2 * (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) - 1) t := by
    simpa using ((hsig.const_mul 2).sub_const 1).fun_sub (hasDerivAt_id' t)
  have hfun : (fun s : ℝ ↦ Real.tanh s - s) = fun s : ℝ ↦ 2 * Real.sigmoid (2 * s) - 1 - s := by
    ext s
    rw [tanh_eq_two_mul_sigmoid_sub_one]
  rw [hfun]
  convert hsub using 1
  rw [tanh_eq_two_mul_sigmoid_sub_one]
  ring

private lemma abs_tanh_le_abs (u : ℝ) : |Real.tanh u| ≤ |u| := by
  wlog hu : 0 ≤ u generalizing u
  · have hneg := this (-u) (by linarith)
    simpa [Real.tanh_neg] using hneg
  have ht_nn : 0 ≤ Real.tanh u := by
    rw [tanh_eq_two_mul_sigmoid_sub_one]
    have hsig : Real.sigmoid 0 ≤ Real.sigmoid (2 * u) := Real.sigmoid_le (by linarith)
    rw [Real.sigmoid_zero] at hsig
    linarith
  rw [abs_of_nonneg ht_nn, abs_of_nonneg hu]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s ↦ Real.tanh s - s) (fun t ↦ -(Real.tanh t ^ 2)) hu_pos
      (continuous_tanh'.sub continuous_id).continuousOn (fun t _ ↦ hasDerivAt_tanh_sub_id t)
    have hnonpos : (Real.tanh u - u - (Real.tanh 0 - 0)) / (u - 0) ≤ 0 := by
      rw [← hslope]
      exact neg_nonpos.mpr (sq_nonneg _)
    simp only [Real.tanh_zero, sub_zero] at hnonpos
    have hmul : Real.tanh u - u = ((Real.tanh u - u) / u) * u :=
      (div_mul_cancel₀ _ hu_pos.ne').symm
    linarith [mul_nonpos_of_nonpos_of_nonneg hnonpos hu_pos.le]

private lemma abs_tanh_sub_self_le (u : ℝ) : |Real.tanh u - u| ≤ |u| ^ 3 := by
  wlog hu : 0 ≤ u generalizing u
  · have hneg := this (-u) (by linarith)
    rw [Real.tanh_neg, abs_neg, show -Real.tanh u - -u = -(Real.tanh u - u) by ring,
      abs_neg] at hneg
    exact hneg
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s ↦ Real.tanh s - s) (fun t ↦ -(Real.tanh t ^ 2)) hu_pos
      (continuous_tanh'.sub continuous_id).continuousOn (fun t _ ↦ hasDerivAt_tanh_sub_id t)
    have heq : Real.tanh u - u = -(u * Real.tanh ξ ^ 2) := by
      simp only [Real.tanh_zero, sub_zero] at hslope
      have hne : u ≠ 0 := hu_pos.ne'
      field_simp [hne] at hslope
      linarith
    rw [heq, abs_neg, abs_mul, abs_pow, abs_of_pos hu_pos]
    have hξ_le : |ξ| ≤ u := by
      rw [abs_of_pos hξ.1]
      exact hξ.2.le
    calc u * |Real.tanh ξ| ^ 2
        ≤ u * |ξ| ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs ξ) 2)
            hu_pos.le
      _ ≤ u * u ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hξ_le 2) hu_pos.le
      _ = u ^ 3 := by ring

private lemma nonzeroParamCount_comp_le_of_col_card_le_one {m k n : ℕ}
    (L₂ : AffineLayer k n) (L₁ : AffineLayer m k) (hbias : L₂.bias = 0)
    (hcol : ∀ r : Fin k, ∑ i : Fin n, nzInd (L₂.weight i r) ≤ 1) :
    (L₂.comp L₁).nonzeroParamCount ≤ L₁.nonzeroParamCount := by
  have hw : AffineLayer.nnzWeight (L₂.comp L₁).weight ≤ AffineLayer.nnzWeight L₁.weight := by
    rw [AffineLayer.nnzWeight_def, AffineLayer.nnzWeight_def]
    calc ∑ i : Fin n, ∑ j : Fin m, nzInd ((L₂.weight * L₁.weight) i j)
        ≤ ∑ i : Fin n, ∑ j : Fin m,
            ∑ r : Fin k, nzInd (L₂.weight i r) * nzInd (L₁.weight r j) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Matrix.mul_apply]
          exact (nzInd_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ nzInd_mul_le _ _)
      _ = ∑ j : Fin m, ∑ r : Fin k,
            nzInd (L₁.weight r j) * (∑ i : Fin n, nzInd (L₂.weight i r)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ ≤ ∑ j : Fin m, ∑ r : Fin k, nzInd (L₁.weight r j) * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦
            Nat.mul_le_mul_left _ (hcol r)
      _ = ∑ r : Fin k, ∑ j : Fin m, nzInd (L₁.weight r j) := by
          simp only [mul_one]
          exact Finset.sum_comm
  have hb : AffineLayer.nnzBias (L₂.comp L₁).bias ≤ AffineLayer.nnzBias L₁.bias := by
    rw [AffineLayer.nnzBias_def, AffineLayer.nnzBias_def, AffineLayer.bias_comp, hbias, add_zero]
    calc ∑ i : Fin n, nzInd (L₂.weight.mulVec L₁.bias i)
        ≤ ∑ i : Fin n, ∑ r : Fin k, nzInd (L₂.weight i r) * nzInd (L₁.bias r) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Matrix.mulVec, dotProduct]
          exact (nzInd_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ nzInd_mul_le _ _)
      _ = ∑ r : Fin k, nzInd (L₁.bias r) * (∑ i : Fin n, nzInd (L₂.weight i r)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ ≤ ∑ r : Fin k, nzInd (L₁.bias r) * 1 := by
          refine Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_left _ (hcol r)
      _ = ∑ r : Fin k, nzInd (L₁.bias r) := by simp
  rw [AffineLayer.nonzeroParamCount_def, AffineLayer.nonzeroParamCount_def]
  exact Nat.add_le_add hw hb

private lemma nonzeroParamCount_chain_matrix_left_comp_le {m k n : ℕ}
    (W : Matrix (Fin n) (Fin k) ℝ)
    (hcol : ∀ r : Fin k, ∑ i : Fin n, nzInd (W i r) ≤ 1) :
    ∀ c : ANNChain m k,
      ((ANNChain.single (⟨W, 0⟩ : AffineLayer k n)).comp c).nonzeroParamCount ≤
        c.nonzeroParamCount
  | .single L₁ => nonzeroParamCount_comp_le_of_col_card_le_one ⟨W, 0⟩ L₁ rfl hcol
  | .cons head tail => by
    rw [ANNChain.comp_cons, ANNChain.nonzeroParamCount_cons, ANNChain.nonzeroParamCount_cons]
    exact Nat.add_le_add_left (nonzeroParamCount_chain_matrix_left_comp_le W hcol tail) _

private lemma nonzeroParamCount_matrixANN_comp_le_of_col_card_le_one {k n : ℕ}
    (W : Matrix (Fin n) (Fin k) ℝ) (Φ : ANN) (h : (ANN.matrixANN W).inDim = Φ.outDim)
    (hcol : ∀ r : Fin k, ∑ i : Fin n, nzInd (W i r) ≤ 1) :
    ((ANN.matrixANN W).comp Φ h).nonzeroParamCount ≤ Φ.nonzeroParamCount := by
  rcases Φ with ⟨m', n', c⟩
  change k = n' at h
  subst h
  exact nonzeroParamCount_chain_matrix_left_comp_le W hcol c

private lemma exists_scaled_parallel_front {d L : ℕ} (Φ₁ Φ₂ : ANN)
    (hin₁ : Φ₁.inDim = d) (hout₁ : Φ₁.outDim = 1) (hlen₁ : Φ₁.length = L)
    (hin₂ : Φ₂.inDim = d) (hout₂ : Φ₂.outDim = 1) (hlen₂ : Φ₂.length = L) (τ : ℝ) :
    ∃ Φ_front : ANN, ∃ hin_f : Φ_front.inDim = d, ∃ hout_f : Φ_front.outDim = 2,
      Φ_front.length = L ∧
      Φ_front.nonzeroParamCount ≤ Φ₁.nonzeroParamCount + Φ₂.nonzeroParamCount ∧
      ∀ x : Fin d → ℝ,
        Φ_front.realizeAt Real.tanh hin_f hout_f x =
          ![τ * Φ₁.realizeAt Real.tanh hin₁ hout₁ x 0,
            τ * Φ₂.realizeAt Real.tanh hin₂ hout₂ x 0] := by
  -- Duplicate input into `Φ₁ ‖ Φ₂` and postcompose with diagonal `τ • I₂`.
  let Φ_par : ANN := Φ₁.parallel₂ Φ₂ (hlen₁.trans hlen₂.symm)
  let W_dup : Matrix (Fin (Φ₁.inDim + Φ₂.inDim)) (Fin d) ℝ := Matrix.of fun i j ↦
    Fin.addCases
      (fun i₁ ↦ if (i₁.cast hin₁ : Fin d) = j then 1 else 0)
      (fun i₂ ↦ if (i₂.cast hin₂ : Fin d) = j then 1 else 0)
      i
  have hin_dup : Φ_par.inDim = (ANN.matrixANN W_dup).outDim := rfl
  let Φ_dup : ANN := Φ_par.comp (ANN.matrixANN W_dup) hin_dup
  have hL1 : 1 ≤ L := hlen₁ ▸ Φ₁.one_le_length
  have hlen_dup : Φ_dup.length = L := by
    change (Φ_par.comp (ANN.matrixANN W_dup) hin_dup).length = L
    rw [ANN.length_comp, ANN.length_parallel₂, ANN.length_matrixANN, hlen₁]
    omega
  have hnnz_dup : Φ_dup.nonzeroParamCount ≤ Φ₁.nonzeroParamCount + Φ₂.nonzeroParamCount := by
    refine (ANN.nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one Φ_par W_dup hin_dup
      fun r ↦ ?_).trans_eq (ANN.nonzeroParamCount_parallel₂ Φ₁ Φ₂ _)
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) r
    · simp only [W_dup, Matrix.of_apply, Fin.addCases_left]
      rw [Finset.sum_eq_single (i₁.cast hin₁)]
      · simp [nzInd_le_one]
      · intro j _ hj
        simp [hj.symm]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    · simp only [W_dup, Matrix.of_apply, Fin.addCases_right]
      rw [Finset.sum_eq_single (i₂.cast hin₂)]
      · simp [nzInd_le_one]
      · intro j _ hj
        simp [hj.symm]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
  have hout_sum : Φ₁.outDim + Φ₂.outDim = 2 := by rw [hout₁, hout₂]
  let W_scale : Matrix (Fin 2) (Fin (Φ₁.outDim + Φ₂.outDim)) ℝ :=
    Matrix.of fun i k ↦ if i = k.cast hout_sum then τ else 0
  have hin_front : (ANN.matrixANN W_scale).inDim = Φ_dup.outDim := rfl
  let Φ_front : ANN := (ANN.matrixANN W_scale).comp Φ_dup hin_front
  refine ⟨Φ_front, rfl, rfl, ?_, ?_, fun x ↦ ?_⟩
  · change ((ANN.matrixANN W_scale).comp Φ_dup hin_front).length = L
    rw [ANN.length_comp, ANN.length_matrixANN, hlen_dup]
    omega
  · refine (nonzeroParamCount_matrixANN_comp_le_of_col_card_le_one W_scale Φ_dup hin_front
      fun r ↦ ?_).trans hnnz_dup
    simp only [W_scale, Matrix.of_apply]
    rw [Finset.sum_eq_single (r.cast hout_sum)]
    · simp [nzInd_le_one]
    · intro i _ hi
      simp [hi]
    · intro hr
      exact (hr (Finset.mem_univ _)).elim
  · change Φ_front.realize Real.tanh x = _
    have hdup_vec : W_dup.mulVec x = Fin.append (castVec hin₁ x) (castVec hin₂ x) := by
      ext i
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simp only [Matrix.mulVec, dotProduct, W_dup, Matrix.of_apply, Fin.addCases_left,
          Fin.append_left, castVec_apply]
        rw [Finset.sum_eq_single (i₁.cast hin₁)]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · intro hi
          exact (hi (Finset.mem_univ _)).elim
      · simp only [Matrix.mulVec, dotProduct, W_dup, Matrix.of_apply, Fin.addCases_right,
          Fin.append_right, castVec_apply]
        rw [Finset.sum_eq_single (i₂.cast hin₂)]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · intro hi
          exact (hi (Finset.mem_univ _)).elim
    have hdup_real : Φ_dup.realize Real.tanh x =
        Fin.append (Φ₁.realize Real.tanh (castVec hin₁ x))
          (Φ₂.realize Real.tanh (castVec hin₂ x)) := by
      change (Φ_par.comp (ANN.matrixANN W_dup) hin_dup).realize Real.tanh x = _
      rw [ANN.realize_comp_matrixANN]
      change Φ_par.realize Real.tanh (W_dup.mulVec x) = _
      rw [hdup_vec]
      exact ANN.realize_parallel₂ Φ₁ Φ₂ (hlen₁.trans hlen₂.symm) Real.tanh
        (castVec hin₁ x) (castVec hin₂ x)
    have h1 : Φ_front.realize Real.tanh x =
        W_scale.mulVec (castVec hin_front (Φ_dup.realize Real.tanh x)) :=
      ANN.realize_matrixANN_comp W_scale Φ_dup hin_front Real.tanh x
    rw [h1]
    have h2 : W_scale.mulVec (castVec hin_front (Φ_dup.realize Real.tanh x)) =
        W_scale.mulVec (Fin.append (Φ₁.realize Real.tanh (castVec hin₁ x))
          (Φ₂.realize Real.tanh (castVec hin₂ x))) :=
      congrArg W_scale.mulVec hdup_real
    rw [h2]
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, W_scale, Matrix.of_apply]
      let i₁₀ : Fin Φ₁.outDim := (0 : Fin 1).cast hout₁.symm
      have h0_eq : (0 : Fin 2) = (i₁₀.castAdd Φ₂.outDim).cast hout_sum := Fin.ext rfl
      rw [Finset.sum_eq_single (i₁₀.castAdd Φ₂.outDim)]
      · simp only [← h0_eq, Fin.append_left]
        simp [i₁₀, ANN.realizeAt_apply]
      · intro k _ hk
        have hne : (0 : Fin 2) ≠ k.cast hout_sum := by
          intro heq
          apply hk
          exact Fin.ext (Fin.ext_iff.mp heq).symm
        simp [hne]
      · intro hk
        exact (hk (Finset.mem_univ _)).elim
    · simp only [Matrix.mulVec, dotProduct, W_scale, Matrix.of_apply]
      let i₂₀ : Fin Φ₂.outDim := (0 : Fin 1).cast hout₂.symm
      have h1_eq : (1 : Fin 2) = (i₂₀.natAdd Φ₁.outDim).cast hout_sum := by
        apply Fin.ext
        simp [i₂₀, hout₁]
      rw [Finset.sum_eq_single (i₂₀.natAdd Φ₁.outDim)]
      · simp only [← h1_eq, Fin.append_right]
        simp [i₂₀, ANN.realizeAt_apply]
      · intro k _ hk
        have hne : (1 : Fin 2) ≠ k.cast hout_sum := by
          intro heq
          apply hk
          apply Fin.ext
          have hkv : k.val = 1 := (Fin.ext_iff.mp heq).symm
          simp [i₂₀, hout₁, hkv]
        simp [hne]
      · intro hk
        exact (hk (Finset.mem_univ _)).elim

private lemma abs_inv_sq_mul_tanh_prod_sub_lt {M τ y₁ y₂ δ : ℝ}
    (hM_pos : 0 < M) (hδ : 0 < δ) (hτ_pos : 0 < τ) (hτ_le_one : τ ≤ 1)
    (hτ_le : τ ≤ δ / (6 * M ^ 4)) (hy₁ : |y₁| ≤ M) (hy₂ : |y₂| ≤ M) :
    |τ⁻¹ ^ 2 * (Real.tanh (τ * y₁) * Real.tanh (τ * y₂)) - y₁ * y₂| < δ / 2 := by
  set z₁ : ℝ := Real.tanh (τ * y₁)
  set z₂ : ℝ := Real.tanh (τ * y₂)
  have hsub : τ⁻¹ ^ 2 * (z₁ * z₂) - y₁ * y₂ =
      τ⁻¹ ^ 2 * ((z₁ - τ * y₁) * z₂ + τ * y₁ * (z₂ - τ * y₂)) := by
    have hτne : τ ≠ 0 := hτ_pos.ne'
    field_simp [hτne]
    ring
  have hz₁_err : |z₁ - τ * y₁| ≤ τ ^ 3 * M ^ 3 := by
    calc |z₁ - τ * y₁|
        ≤ |τ * y₁| ^ 3 := abs_tanh_sub_self_le (τ * y₁)
      _ = τ ^ 3 * |y₁| ^ 3 := by rw [abs_mul, abs_of_pos hτ_pos, mul_pow]
      _ ≤ τ ^ 3 * M ^ 3 := by gcongr
  have hz₂_err : |z₂ - τ * y₂| ≤ τ ^ 3 * M ^ 3 := by
    calc |z₂ - τ * y₂|
        ≤ |τ * y₂| ^ 3 := abs_tanh_sub_self_le (τ * y₂)
      _ = τ ^ 3 * |y₂| ^ 3 := by rw [abs_mul, abs_of_pos hτ_pos, mul_pow]
      _ ≤ τ ^ 3 * M ^ 3 := by gcongr
  have hz₂_norm : |z₂| ≤ τ * M := by
    calc |z₂|
        ≤ |τ * y₂| := abs_tanh_le_abs (τ * y₂)
      _ = τ * |y₂| := by rw [abs_mul, abs_of_pos hτ_pos]
      _ ≤ τ * M := mul_le_mul_of_nonneg_left hy₂ hτ_pos.le
  have hτy₁_norm : |τ * y₁| ≤ τ * M := by
    rw [abs_mul, abs_of_pos hτ_pos]
    exact mul_le_mul_of_nonneg_left hy₁ hτ_pos.le
  rw [hsub, abs_mul, abs_pow, abs_inv, abs_of_pos hτ_pos]
  calc τ⁻¹ ^ 2 * |(z₁ - τ * y₁) * z₂ + τ * y₁ * (z₂ - τ * y₂)|
      ≤ τ⁻¹ ^ 2 * (|(z₁ - τ * y₁) * z₂| + |τ * y₁ * (z₂ - τ * y₂)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ = τ⁻¹ ^ 2 * (|z₁ - τ * y₁| * |z₂| + |τ * y₁| * |z₂ - τ * y₂|) := by
        rw [abs_mul, abs_mul]
    _ ≤ τ⁻¹ ^ 2 * ((τ ^ 3 * M ^ 3) * (τ * M) + (τ * M) * (τ ^ 3 * M ^ 3)) := by
        gcongr
    _ = 2 * τ ^ 2 * M ^ 4 := by
        have hτne : τ ≠ 0 := hτ_pos.ne'
        field_simp [hτne]
        ring
    _ ≤ 2 * τ * M ^ 4 := by
        have hτsq : τ ^ 2 ≤ τ := by nlinarith
        gcongr
    _ ≤ 2 * (δ / (6 * M ^ 4)) * M ^ 4 := by gcongr
    _ = δ / 3 := by
        have hMne : M ≠ 0 := hM_pos.ne'
        field_simp [hMne]
        norm_num
    _ < δ / 2 := by linarith

/-- Parallel product of two equal-depth scalar `Real.tanh` networks: given `Φ₁, Φ₂` of common
input dimension `d`, output dimension `1`, and depth `L` bounded on `S ⊆ ℝ^d` by `M₁, M₂`, and
given `δ > 0`, there exists a `Real.tanh` network `Φ` of depth `L + 2` with
`Φ.nonzeroParamCount ≤ Φ₁.nonzeroParamCount + Φ₂.nonzeroParamCount + 11` approximating
`x ↦ Φ₁(x) * Φ₂(x)` uniformly within `δ` on `S`. -/
theorem exists_tanh_ann_approx_parallel_mul {d L : ℕ} (Φ₁ Φ₂ : ANN)
    (hin₁ : Φ₁.inDim = d) (hout₁ : Φ₁.outDim = 1) (hlen₁ : Φ₁.length = L)
    (hin₂ : Φ₂.inDim = d) (hout₂ : Φ₂.outDim = 1) (hlen₂ : Φ₂.length = L)
    (S : Set (Fin d → ℝ)) (M₁ M₂ : ℝ)
    (hM₁ : ∀ x ∈ S, |Φ₁.realizeAt Real.tanh hin₁ hout₁ x 0| ≤ M₁)
    (hM₂ : ∀ x ∈ S, |Φ₂.realizeAt Real.tanh hin₂ hout₂ x 0| ≤ M₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = d, ∃ hout : Φ.outDim = 1, Φ.length = L + 2 ∧
      Φ.nonzeroParamCount ≤ Φ₁.nonzeroParamCount + Φ₂.nonzeroParamCount + 11 ∧
      ∀ x ∈ S,
        |Φ.realizeAt Real.tanh hin hout x 0 -
          Φ₁.realizeAt Real.tanh hin₁ hout₁ x 0 * Φ₂.realizeAt Real.tanh hin₂ hout₂ x 0| < δ := by
  -- Step 1: Choose scaling `τ` and build the scaled multiplication back-end `Φ_mulS`.
  let M : ℝ := max (max M₁ M₂) 1
  have hM_one : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  let τ : ℝ := min 1 (δ / (6 * M ^ 4))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hτ_le_one : τ ≤ 1 := min_le_left _ _
  have hτ_le : τ ≤ δ / (6 * M ^ 4) := min_le_right _ _
  obtain ⟨Φ_mul, hin_mul, hout_mul, hlen_mul, _, _, hnnz_mul, happrox_mul⟩ :=
    exists_tanh_ann_approx_mul zero_lt_one (by positivity : 0 < δ * τ ^ 2 / 2)
  let Φ_mulS : ANN := ANN.scalarMul (τ⁻¹ ^ 2) Φ_mul
  have hlen_mulS : Φ_mulS.length = 2 := (ANN.length_scalarMul _ _).trans hlen_mul
  have hnnz_mulS : Φ_mulS.nonzeroParamCount ≤ 11 :=
    (ANN.nonzeroParamCount_scalarMul_le _ _).trans hnnz_mul
  -- Step 2: Build the scaled parallel front network `Φ_front` and chain with `Φ_mulS`.
  obtain ⟨Φ_front, hin_front, hout_front, hlen_front, hnnz_front, hfront_real⟩ :=
    exists_scaled_parallel_front Φ₁ Φ₂ hin₁ hout₁ hlen₁ hin₂ hout₂ hlen₂ τ
  have hin_chain : Φ_mulS.inDim = Φ_front.outDim := hin_mul.trans hout_front.symm
  let Φ : ANN := Φ_mulS.chainAct Φ_front hin_chain
  have hinΦ : Φ.inDim = d := hin_front
  have houtΦ : Φ.outDim = 1 := hout_mul
  refine ⟨Φ, hinΦ, houtΦ, ?_, ?_, fun x hx ↦ ?_⟩
  · change (Φ_mulS.chainAct Φ_front hin_chain).length = L + 2
    rw [ANN.length_chainAct, hlen_front, hlen_mulS]
  · change (Φ_mulS.chainAct Φ_front hin_chain).nonzeroParamCount ≤ _
    rw [ANN.nonzeroParamCount_chainAct]
    exact Nat.add_le_add hnnz_front hnnz_mulS
  · -- Step 3: Split total error into multiplication error (`< δ / 2`) and `tanh` error (`< δ / 2`).
    set y₁ : ℝ := Φ₁.realizeAt Real.tanh hin₁ hout₁ x 0
    set y₂ : ℝ := Φ₂.realizeAt Real.tanh hin₂ hout₂ x 0
    have hy₁_M : |y₁| ≤ M :=
      (hM₁ x hx).trans ((le_max_left M₁ M₂).trans (le_max_left _ 1))
    have hy₂_M : |y₂| ≤ M :=
      (hM₂ x hx).trans ((le_max_right M₁ M₂).trans (le_max_left _ 1))
    set z₁ : ℝ := Real.tanh (τ * y₁)
    set z₂ : ℝ := Real.tanh (τ * y₂)
    have hmul_step :
        |Φ.realizeAt Real.tanh hinΦ houtΦ x 0 - τ⁻¹ ^ 2 * (z₁ * z₂)| < δ / 2 := by
      have hcomp_val : Φ.realizeAt Real.tanh hinΦ houtΦ x 0 =
          τ⁻¹ ^ 2 * Φ_mul.realizeAt Real.tanh hin_mul hout_mul ![z₁, z₂] 0 := by
        have h1 : Φ.realizeAt Real.tanh hinΦ houtΦ x 0 =
            Φ_mulS.realize Real.tanh
              (castVec hin_chain
                (multidimAct Real.tanh (Φ_front.realize Real.tanh (castVec hin_front x))))
              (Fin.cast houtΦ.symm 0) :=
          congrFun (ANN.realize_chainAct Φ_mulS Φ_front hin_chain Real.tanh (castVec hin_front x))
            (Fin.cast houtΦ.symm 0)
        rw [h1]
        have hvec2 : castVec hin_chain
            (multidimAct Real.tanh (Φ_front.realize Real.tanh (castVec hin_front x))) =
            castVec hin_mul ![z₁, z₂] := by
          ext i
          have hfi := congrFun (hfront_real x) (i.cast hin_mul)
          simp only [ANN.realizeAt_apply] at hfi
          have hidx : i.cast hin_chain = (i.cast hin_mul).cast hout_front.symm := Fin.ext rfl
          simp only [castVec_apply, multidimAct_apply, hidx, hfi]
          change Real.tanh _ = ![z₁, z₂] (i.cast hin_mul)
          generalize i.cast hin_mul = j
          fin_cases j <;> rfl
        rw [hvec2]
        exact congrFun (ANN.realize_scalarMul (τ⁻¹ ^ 2) Φ_mul Real.tanh
          (castVec hin_mul ![z₁, z₂])) (Fin.cast houtΦ.symm 0)
      rw [hcomp_val, ← mul_sub, abs_mul, abs_pow, abs_inv, abs_of_pos hτ_pos]
      have hmul := happrox_mul z₁ z₂ (Real.abs_tanh_lt_one _).le (Real.abs_tanh_lt_one _).le
      calc τ⁻¹ ^ 2 * |Φ_mul.realizeAt Real.tanh hin_mul hout_mul ![z₁, z₂] 0 - z₁ * z₂|
          < τ⁻¹ ^ 2 * (δ * τ ^ 2 / 2) := mul_lt_mul_of_pos_left hmul (by positivity)
        _ = δ / 2 := by
            have hτne : τ ≠ 0 := hτ_pos.ne'
            field_simp [hτne]
    have happrox_tanh : |τ⁻¹ ^ 2 * (z₁ * z₂) - y₁ * y₂| < δ / 2 :=
      abs_inv_sq_mul_tanh_prod_sub_lt hM_pos hδ hτ_pos hτ_le_one hτ_le hy₁_M hy₂_M
    calc |Φ.realizeAt Real.tanh hinΦ houtΦ x 0 - y₁ * y₂|
        ≤ |Φ.realizeAt Real.tanh hinΦ houtΦ x 0 - τ⁻¹ ^ 2 * (z₁ * z₂)| +
            |τ⁻¹ ^ 2 * (z₁ * z₂) - y₁ * y₂| :=
          abs_sub_le _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hmul_step happrox_tanh
      _ = δ := add_halves δ

/-- Parallel product-sum assembly: given `K` pairs of equal-depth scalar `Real.tanh` networks
`(Φ₁ k, Φ₂ k)` (`inDim = d, outDim = 1, length = L`) bounded on `S ⊆ ℝ^d` by `M₁ k, M₂ k`, and
given `δ > 0`, there exists a `Real.tanh` network `Φ` of depth `L + 2` with
`Φ.nonzeroParamCount ≤ ∑ k, ((Φ₁ k).nonzeroParamCount + (Φ₂ k).nonzeroParamCount + 11) + 1`
approximating `x ↦ ∑ k : Fin K, Φ₁ k x * Φ₂ k x` uniformly within `δ` on `S`. -/
theorem exists_tanh_ann_approx_parallel_mul_sum {K d L : ℕ} (Φ₁ Φ₂ : Fin K → ANN)
    (hin₁ : ∀ k, (Φ₁ k).inDim = d) (hout₁ : ∀ k, (Φ₁ k).outDim = 1)
    (hlen₁ : ∀ k, (Φ₁ k).length = L)
    (hin₂ : ∀ k, (Φ₂ k).inDim = d) (hout₂ : ∀ k, (Φ₂ k).outDim = 1)
    (hlen₂ : ∀ k, (Φ₂ k).length = L)
    (S : Set (Fin d → ℝ)) (M₁ M₂ : Fin K → ℝ)
    (hM₁ : ∀ k, ∀ x ∈ S, |(Φ₁ k).realizeAt Real.tanh (hin₁ k) (hout₁ k) x 0| ≤ M₁ k)
    (hM₂ : ∀ k, ∀ x ∈ S, |(Φ₂ k).realizeAt Real.tanh (hin₂ k) (hout₂ k) x 0| ≤ M₂ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = d, ∃ hout : Φ.outDim = 1, Φ.length = L + 2 ∧
      Φ.nonzeroParamCount ≤
        (∑ k : Fin K, ((Φ₁ k).nonzeroParamCount + (Φ₂ k).nonzeroParamCount + 11)) + 1 ∧
      ∀ x ∈ S,
        |Φ.realizeAt Real.tanh hin hout x 0 -
          ∑ k : Fin K,
            (Φ₁ k).realizeAt Real.tanh (hin₁ k) (hout₁ k) x 0 *
              (Φ₂ k).realizeAt Real.tanh (hin₂ k) (hout₂ k) x 0| < δ := by
  classical
  have hex : ∀ k : Fin K, ∃ Ψ : ANN, ∃ hinΨ : Ψ.inDim = d, ∃ houtΨ : Ψ.outDim = 1,
      Ψ.length = L + 2 ∧
      Ψ.nonzeroParamCount ≤ (Φ₁ k).nonzeroParamCount + (Φ₂ k).nonzeroParamCount + 11 ∧
      ∀ x ∈ S,
        |Ψ.realizeAt Real.tanh hinΨ houtΨ x 0 -
          (Φ₁ k).realizeAt Real.tanh (hin₁ k) (hout₁ k) x 0 *
            (Φ₂ k).realizeAt Real.tanh (hin₂ k) (hout₂ k) x 0| < δ / (K + 1) :=
    fun k ↦ exists_tanh_ann_approx_parallel_mul (Φ₁ k) (Φ₂ k)
      (hin₁ k) (hout₁ k) (hlen₁ k) (hin₂ k) (hout₂ k) (hlen₂ k) S (M₁ k) (M₂ k)
      (hM₁ k) (hM₂ k) (div_pos hδ (by positivity))
  choose Ψ hinΨ houtΨ hlenΨ hnnzΨ herrΨ using hex
  let Φ : ANN := ANN.sumSameLength (L + 2) 1 d Ψ hlenΨ hinΨ houtΨ
  have hinΦ : Φ.inDim = d := ANN.inDim_sumSameLength _ _ _ _ _ _ _
  have houtΦ : Φ.outDim = 1 := ANN.outDim_sumSameLength _ _ _ _ _ _ _
  refine ⟨Φ, hinΦ, houtΦ, ANN.length_sumSameLength _ _ _ _ _ _ _ (by omega), ?_, fun x hx ↦ ?_⟩
  · exact (ANN.nonzeroParamCount_sumSameLength_le (L + 2) d Ψ hlenΨ hinΨ houtΨ).trans
      (Nat.add_le_add_right (Finset.sum_le_sum fun k _ ↦ hnnzΨ k) 1)
  · have hreal : Φ.realizeAt Real.tanh hinΦ houtΦ x 0 =
        ∑ k : Fin K, (Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 := by
      have hvec := congrFun (ANN.realizeAt_sumSameLength (L + 2) 1 d Ψ hlenΨ hinΨ houtΨ
        Real.tanh hinΦ houtΦ x) 0
      exact hvec.trans (Finset.sum_apply (0 : Fin 1) Finset.univ
        (fun k ↦ (Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x))
    rw [hreal, ← Finset.sum_sub_distrib]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simpa using hδ
    · have hsum_lt :
          ∑ k : Fin K,
            |(Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 -
              (Φ₁ k).realizeAt Real.tanh (hin₁ k) (hout₁ k) x 0 *
                (Φ₂ k).realizeAt Real.tanh (hin₂ k) (hout₂ k) x 0| <
            ∑ _k : Fin K, δ / ((K : ℝ) + 1) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ herrΨ k x hx
      calc |∑ k : Fin K,
              ((Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 -
                (Φ₁ k).realizeAt Real.tanh (hin₁ k) (hout₁ k) x 0 *
                  (Φ₂ k).realizeAt Real.tanh (hin₂ k) (hout₂ k) x 0)|
          ≤ ∑ k : Fin K,
              |(Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 -
                (Φ₁ k).realizeAt Real.tanh (hin₁ k) (hout₁ k) x 0 *
                  (Φ₂ k).realizeAt Real.tanh (hin₂ k) (hout₂ k) x 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _k : Fin K, δ / ((K : ℝ) + 1) := hsum_lt
        _ = ((K : ℝ) / ((K : ℝ) + 1)) * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ < 1 * δ := by
            have hlt1 : (K : ℝ) / ((K : ℝ) + 1) < 1 :=
              (div_lt_one (by positivity)).mpr (by linarith)
            exact mul_lt_mul_of_pos_right hlt1 hδ
        _ = δ := one_mul δ

end MulAndParallelAssembly

/-! ### Concrete Positive Witnesses and Quantitative Sharpness Counterexamples -/

section ConcreteWitnesses

/-- Fundamental analytic properties of `Real.tanh`: strict monotonicity and strict range
containment in `(-1, 1)`. -/
theorem tanh_strictMono_and_abs_lt_one :
    StrictMono Real.tanh ∧ ∀ x : ℝ, |Real.tanh x| < 1 := by
  refine ⟨fun a b hab ↦ ?_, Real.abs_tanh_lt_one⟩
  rw [tanh_eq_two_mul_sigmoid_sub_one, tanh_eq_two_mul_sigmoid_sub_one]
  linarith [Real.sigmoid_lt (by linarith : 2 * a < 2 * b)]

/-- Concrete trigonometric benchmark: a 2-layer `Real.tanh` network (`inDim = 1, outDim = 1,
length = 2`) with `paramCount ≤ 3 * ⌈(Real.pi + Real.log 40) / Real.log 2⌉₊ + 4` approximates
`x ↦ Real.sin (Real.pi * x)` within `1 / 10` on `[0, 1]`. -/
theorem exists_tanh_ann_approx_sin_concrete :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.paramCount ≤ 3 * ⌈(Real.pi + Real.log 40) / Real.log 2⌉₊ + 4 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 - Real.sin (Real.pi * x)| < 1 / 10 := by
  obtain ⟨Φ, hin, hout, hlen, hparam, happrox⟩ :=
    exists_tanh_ann_approx_sin Real.pi_pos.le (by norm_num : (0 : ℝ) < 1 / 10)
  have h40 : (4 : ℝ) / (1 / 10) = 40 := by norm_num
  rw [h40] at hparam
  exact ⟨Φ, hin, hout, hlen, hparam, happrox⟩

/-- Concrete exponential decay benchmark: a 2-layer `Real.tanh` network (`inDim = 1, outDim = 1,
length = 2`) with `paramCount ≤ 3 * ⌈(1 / 8 + Real.log 40) / Real.log 2⌉₊ + 4` approximates
`t ↦ Real.exp (-t)` within `1 / 10` on `[0, 1]`. -/
theorem exists_tanh_ann_approx_exp_neg_concrete :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.paramCount ≤ 3 * ⌈(1 / 8 + Real.log 40) / Real.log 2⌉₊ + 4 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ t) 0 - Real.exp (-t)| < 1 / 10 := by
  obtain ⟨Φ, hin, hout, hlen, hparam, happrox⟩ :=
    exists_tanh_ann_approx_exp_neg zero_le_one (by norm_num : (0 : ℝ) < 1 / 10)
  have h40 : (4 : ℝ) / (1 / 10) = 40 := by norm_num
  rw [h40] at hparam
  refine ⟨Φ, hin, hout, hlen, hparam, fun t ht ↦ ?_⟩
  simpa only [neg_one_mul] using happrox t ht

/-- Concrete unit-square multiplication witness: for any `δ > 0`, a width-3 depth-2 `Real.tanh`
network (`13` parameters, at most `11` nonzero parameters) approximates `(x, y) ↦ x * y` within
`δ` on `[-1, 1]^2`. -/
theorem exists_tanh_ann_approx_mul_unit {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 2, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.dimAt 1 = 3 ∧ Φ.paramCount = 13 ∧ Φ.nonzeroParamCount ≤ 11 ∧
      ∀ x y : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 →
        |Φ.realizeAt Real.tanh hin hout ![x, y] 0 - x * y| < δ := by
  obtain ⟨Φ, hin, hout, hlen, hdim, hparam, hnnz, happrox⟩ :=
    exists_tanh_ann_approx_mul zero_lt_one hδ
  exact ⟨Φ, hin, hout, hlen, hdim, hparam, hnnz,
    fun x y hx hy ↦ happrox x y (abs_le.mpr hx) (abs_le.mpr hy)⟩

/-- Depth-2 sharpness lower bound for polynomials: no single-layer (`Φ.length = 1`) network can
approximate `x ↦ x ^ 2` uniformly within `1 / 4` on `[-1, 1]`. -/
theorem no_singleLayer_ann_approx_quadratic :
    ¬ ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 - x ^ 2| < 1 / 4 := by
  rintro ⟨⟨m, n, c⟩, hin, hout, hlen, happrox⟩
  change m = 1 at hin
  change n = 1 at hout
  subst hin
  subst hout
  cases c with
  | single L =>
    have hneg := happrox (-1) ⟨le_rfl, by norm_num⟩
    have hzero := happrox 0 ⟨by norm_num, by norm_num⟩
    have hpos := happrox 1 ⟨by norm_num, le_rfl⟩
    simp only [ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_single, AffineLayer.eval_def,
      Pi.add_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one] at hneg hzero hpos
    linarith [abs_lt.mp hneg, abs_lt.mp hzero, abs_lt.mp hpos]
  | cons _ tail =>
    have := tail.one_le_length
    simp only [ANN.length_mk, ANNChain.length_cons] at hlen
    omega

/-- Depth-2 sharpness lower bound for trigonometric functions: no single-layer (`Φ.length = 1`)
network can approximate `x ↦ Real.sin (Real.pi * x)` uniformly within `1 / 3` on `[0, 1]`. -/
theorem no_singleLayer_ann_approx_sin :
    ¬ ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 - Real.sin (Real.pi * x)| < 1 / 3 := by
  rintro ⟨⟨m, n, c⟩, hin, hout, hlen, happrox⟩
  change m = 1 at hin
  change n = 1 at hout
  subst hin
  subst hout
  cases c with
  | single L =>
    have h0 := happrox 0 ⟨le_rfl, zero_le_one⟩
    have hhalf := happrox (1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 := happrox 1 ⟨zero_le_one, le_rfl⟩
    simp only [ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_single, AffineLayer.eval_def,
      Pi.add_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one] at h0 hhalf h1
    simp only [mul_zero, Real.sin_zero, mul_one, Real.sin_pi,
      show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h0 hhalf h1
    linarith [abs_lt.mp h0, abs_lt.mp hhalf, abs_lt.mp h1]
  | cons _ tail =>
    have := tail.one_le_length
    simp only [ANN.length_mk, ANNChain.length_cons] at hlen
    omega

private lemma realize_tanh_zero_of_bias_zero :
    ∀ {m n : ℕ} (c : ANNChain m n), (∀ j : ℕ, (c.layerAt j).bias = 0) →
      c.realize Real.tanh 0 = 0
  | _, _, .single L, hb => by
    have hb0 : L.bias = 0 := hb 0
    ext i
    rw [ANNChain.realize_single, AffineLayer.eval_def]
    simp [hb0]
  | _, _, @ANNChain.cons _ k _ head tail, hb => by
    have hb0 : head.bias = 0 := hb 0
    have hhead0 : head.eval 0 = 0 := by
      ext i
      rw [AffineLayer.eval_def]
      simp [hb0]
    have hact0 : multidimAct Real.tanh (0 : Fin k → ℝ) = 0 := by
      ext i
      simp
    rw [ANNChain.realize_cons, hhead0, hact0]
    exact realize_tanh_zero_of_bias_zero tail fun j ↦ hb (j + 1)

/-- Bias necessity lower bound: no bias-free `Real.tanh` network (`∀ j, (Φ.layerAt j).bias = 0`)
can approximate the constant function `1` uniformly within `1 / 2` on `[-1, 1]`. -/
theorem no_zeroBias_tanh_ann_approx_one :
    ¬ ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1,
      (∀ j : ℕ, (Φ.layerAt j).bias = 0) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 - 1| < 1 / 2 := by
  rintro ⟨⟨m, n, c⟩, hin, hout, hb, happrox⟩
  change m = 1 at hin
  change n = 1 at hout
  subst hin
  subst hout
  have hzero := happrox 0 ⟨by norm_num, by norm_num⟩
  have h0 : c.realize Real.tanh 0 = 0 := realize_tanh_zero_of_bias_zero c hb
  have hfun0 : (fun (_ : Fin 1) ↦ (0 : ℝ)) = 0 := rfl
  simp only [ANN.realizeAt_rfl, ANN.realize_mk, hfun0, h0, Pi.zero_apply] at hzero
  norm_num at hzero

end ConcreteWitnesses

end NeuralNetwork
