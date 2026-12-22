module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.NumericalAnalysis.CircularConvolution
public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# 2D Spatial Pooling, Upsampling, Batch Normalization, and Convolutional ResNet Stability

This module extends `PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.Basic` and
`PaperLib.NumericalAnalysis.CircularConvolution` with 2D feature-map operators and global
Euclidean stability bounds:

1. **Swish / SiLU global derivative and Lipschitz bounds**: `PaperLib.NeuralNetwork.swish_eq_div`,
   `PaperLib.NeuralNetwork.deriv_swish`, `PaperLib.NeuralNetwork.neg_fifth_le_deriv_swish`,
   `PaperLib.NeuralNetwork.deriv_swish_le`, `PaperLib.NeuralNetwork.lipschitzWith_swish`, and
   `PaperLib.NeuralNetwork.lipschitzWith_compMap_swish`.
2. **Euclidean feature-map identification, 2D average pooling, and 2D nearest-neighbor upsampling**:
   `PaperLib.NeuralNetwork.featureMapEuclidEquiv`, `PaperLib.NeuralNetwork.avgPool2x2`,
   `PaperLib.NeuralNetwork.upsample2x2`, exact left-inverse recovery
   `PaperLib.NeuralNetwork.avgPool2x2_upsample2x2`, `ContDiff` regularity, sharp Euclidean
   contraction `(1 / 2)` for `PaperLib.NeuralNetwork.avgPool2x2`, and exact Euclidean scaling
   (`2`) for `PaperLib.NeuralNetwork.upsample2x2`.
3. **Batch normalization in 2D and 1D**: `PaperLib.NeuralNetwork.BatchNorm2DParams`,
   `PaperLib.NeuralNetwork.featureBatchNorm2D`, `PaperLib.NeuralNetwork.BatchNorm1DParams`,
   `PaperLib.NeuralNetwork.vecBatchNorm`, batch channel mean and variance
   (`PaperLib.NeuralNetwork.batchChannelMean2D`, `PaperLib.NeuralNetwork.batchChannelVar2D`),
   `ContDiff` smoothness, and global Lipschitz bounds.
4. **Same-padding convolution and convolutional ResNet stability**:
   `PaperLib.NeuralNetwork.conv2DKernelFrobNormSq`,
   `PaperLib.NeuralNetwork.Conv2DLayer.sameEvalSquare`, global Euclidean Lipschitz continuity for
   `sameEval` and `sameEvalSquare`, `PaperLib.NeuralNetwork.ConvResNetBlock2D`, and Euclidean
   stability under `X - h • K₁(act(N(K₂ X)))`.

## Main definitions

- Feature maps, pooling, upsampling: `PaperLib.NeuralNetwork.featureMapEuclidEquiv`,
  `PaperLib.NeuralNetwork.avgPool2x2`, `PaperLib.NeuralNetwork.upsample2x2`.
- Batch normalization: `PaperLib.NeuralNetwork.BatchNorm2DParams`,
  `PaperLib.NeuralNetwork.featureBatchNorm2D`, `PaperLib.NeuralNetwork.batchNorm2DLipBound`,
  `PaperLib.NeuralNetwork.batchChannelMean2D`, `PaperLib.NeuralNetwork.batchChannelVar2D`,
  `PaperLib.NeuralNetwork.BatchNorm1DParams`, `PaperLib.NeuralNetwork.vecBatchNorm`,
  `PaperLib.NeuralNetwork.batchNorm1DLipBound`.
- Convolution Frobenius norm and ResNet blocks:
  `PaperLib.NeuralNetwork.conv2DKernelFrobNormSq`,
  `PaperLib.NeuralNetwork.Conv2DLayer.sameEvalSquare`,
  `PaperLib.NeuralNetwork.ConvResNetBlock2D`, `PaperLib.NeuralNetwork.ConvResNetBlock2D.eval`.

## Main results

- Swish bounds: `PaperLib.NeuralNetwork.swish_eq_div`, `PaperLib.NeuralNetwork.deriv_swish`,
  `PaperLib.NeuralNetwork.neg_fifth_le_deriv_swish`, `PaperLib.NeuralNetwork.deriv_swish_le`,
  `PaperLib.NeuralNetwork.abs_deriv_swish_le`, `PaperLib.NeuralNetwork.lipschitzWith_swish`,
  `PaperLib.NeuralNetwork.lipschitzWith_compMap_swish`.
- Feature maps, pooling, upsampling: `PaperLib.NeuralNetwork.norm_featureMapEuclidEquiv_sq`,
  `PaperLib.NeuralNetwork.avgPool2x2_upsample2x2`, `PaperLib.NeuralNetwork.contDiff_avgPool2x2`,
  `PaperLib.NeuralNetwork.contDiff_upsample2x2`,
  `PaperLib.NeuralNetwork.norm_avgPool2x2_euclid_le`,
  `PaperLib.NeuralNetwork.norm_avgPool2x2_sub_euclid_le`,
  `PaperLib.NeuralNetwork.norm_upsample2x2_euclid`,
  `PaperLib.NeuralNetwork.norm_upsample2x2_sub_euclid`.
- Batch normalization: `PaperLib.NeuralNetwork.contDiff_featureBatchNorm2D`,
  `PaperLib.NeuralNetwork.norm_featureBatchNorm2D_sub_euclid_le`,
  `PaperLib.NeuralNetwork.featureBatchNorm2D_shift_mean`,
  `PaperLib.NeuralNetwork.contDiff_vecBatchNorm`,
  `PaperLib.NeuralNetwork.lipschitzWith_vecBatchNorm`.
- Convolution Lipschitz and ResNet stability:
  `PaperLib.NeuralNetwork.conv2DKernelFrobNormSq_nonneg`,
  `PaperLib.NeuralNetwork.Conv2DLayer.norm_sameEval_sub_euclid_le`,
  `PaperLib.NeuralNetwork.Conv2DLayer.contDiff_sameEvalSquare`,
  `PaperLib.NeuralNetwork.Conv2DLayer.norm_sameEvalSquare_sub_euclid_le`,
  `PaperLib.NeuralNetwork.ConvResNetBlock2D.eval_zero_stepSize`,
  `PaperLib.NeuralNetwork.ConvResNetBlock2D.contDiff_eval`,
  `PaperLib.NeuralNetwork.ConvResNetBlock2D.norm_eval_sub_euclid_le`.

## References

- E. Haber and L. Ruthotto, *Stable architectures for deep neural networks*, Inverse Problems
  (2017), `doi:10.1088/1361-6420/aa9a90`.
- S. Ioffe and C. Szegedy, *Batch Normalization: Accelerating Deep Network Training by Reducing
  Internal Covariate Shift*, International Conference on Machine Learning (2015),
  `doi:10.48550/arxiv.1502.03167`.
- P. Ramachandran, B. Zoph, and Q. V. Le, *Searching for Activation Functions* (2017),
  `doi:10.48550/arxiv.1710.05941`.
- S. G. Mallat, *A Wavelet Tour of Signal Processing*, Academic Press, San Diego, CA, 1999,
  `doi:10.1016/b978-0-12-466606-1.x5000-4`.
- J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, Classics in Applied Mathematics **30**, SIAM, Philadelphia, PA, 2000,
  `doi:10.1137/1.9780898719468`.
* Matthias Chung, Emma Hart, Julianne Chung, Bas Peters, Eldad Haber, *Paired Autoencoders for
  Likelihood-free Estimation in Inverse Problems*, arXiv:2405.13220 (2024) (source licensed
  under CC BY 4.0).
-/

public section

section
open NeuralNetwork
open scoped BigOperators NNReal

namespace PaperLib.NeuralNetwork

/-! ### 1. Global Derivative and Lipschitz Bounds for Swish / SiLU -/

section SwishLipschitz

/-- Algebraic quotient representation `swish z = z / (1 + exp (-z))`. -/
theorem swish_eq_div (z : ℝ) : swish z = z / (1 + Real.exp (-z)) := by
  rw [swish_def, Real.sigmoid_def, div_eq_mul_inv]

/-- Pointwise derivative formula for `swish`. -/
theorem deriv_swish (z : ℝ) :
    deriv swish z = Real.sigmoid z + z * Real.sigmoid z * (1 - Real.sigmoid z) :=
  (hasDerivAt_swish z).deriv

private lemma five_mul_le_exp_add_seven {u : ℝ} (hu : 0 ≤ u) :
    5 * u ≤ Real.exp u + 7 := by
  have hsum : ∑ k ∈ Finset.range 3, u ^ k / (k.factorial : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu 3
  have hpoly : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hsq : 0 ≤ (u - 4) ^ 2 / 2 := by positivity
  linarith

/-- Sharp global lower bound `-(1 / 5) ≤ deriv swish z` on `ℝ`. -/
theorem neg_fifth_le_deriv_swish (z : ℝ) : -(1 / 5 : ℝ) ≤ deriv swish z := by
  rw [deriv_swish]
  by_cases hz : 0 ≤ z
  · have hs0 : 0 ≤ Real.sigmoid z := Real.sigmoid_nonneg z
    have hs1 : 0 ≤ 1 - Real.sigmoid z := sub_nonneg.mpr (Real.sigmoid_le_one z)
    have hnonneg : 0 ≤ Real.sigmoid z + z * Real.sigmoid z * (1 - Real.sigmoid z) :=
      add_nonneg hs0 (mul_nonneg (mul_nonneg hz hs0) hs1)
    linarith
  · push Not at hz
    set t : ℝ := -z
    have ht : 0 < t := neg_pos.mpr hz
    have h5t : 5 * t ≤ Real.exp t + 7 := five_mul_le_exp_add_seven ht.le
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have heinv : 0 < 6 * Real.exp (-t) := by positivity
    have hprod : 5 * t * Real.exp t ≤ Real.exp t * Real.exp t + 7 * Real.exp t + 6 := by
      have h1 : 5 * t ≤ Real.exp t + 7 + 6 * Real.exp (-t) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      have hexp_inv : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [hexp_inv]
    have hden_pos : 0 < 1 + Real.exp t := by positivity
    have hsig : Real.sigmoid z = 1 / (1 + Real.exp t) := by
      rw [Real.sigmoid_def]; simp [t]
    have hid : Real.sigmoid z + z * Real.sigmoid z * (1 - Real.sigmoid z) =
        (1 + Real.exp t - t * Real.exp t) / (1 + Real.exp t) ^ 2 := by
      rw [hsig, show z = -t by ring]; field_simp [hden_pos.ne']; ring
    rw [hid, show -(1 / 5 : ℝ) = (-1) / 5 by ring, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

/-- Global upper bound `deriv swish z ≤ 6 / 5` on `ℝ`. -/
theorem deriv_swish_le (z : ℝ) : deriv swish z ≤ 6 / 5 := by
  rw [deriv_swish]
  by_cases hz : 0 ≤ z
  · have h5z : 5 * z ≤ Real.exp z + 7 := five_mul_le_exp_add_seven hz
    have hexp_neg_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
    have hprod : 5 * z * Real.exp (-z) ≤
        1 + 7 * Real.exp (-z) + 6 * (Real.exp (-z) * Real.exp (-z)) := by
      have hexp_inv : Real.exp z * Real.exp (-z) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h6 : 0 ≤ 6 * (Real.exp (-z) * Real.exp (-z)) := by positivity
      have h2 := mul_le_mul_of_nonneg_right h5z hexp_neg_pos.le
      linarith [hexp_inv]
    have hden_pos : 0 < 1 + Real.exp (-z) := by positivity
    have hsig : Real.sigmoid z = 1 / (1 + Real.exp (-z)) := by
      rw [Real.sigmoid_def, one_div]
    have hid : Real.sigmoid z + z * Real.sigmoid z * (1 - Real.sigmoid z) =
        (1 + Real.exp (-z) + z * Real.exp (-z)) / (1 + Real.exp (-z)) ^ 2 := by
      rw [hsig]; field_simp [hden_pos.ne']; ring
    rw [hid, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · push Not at hz
    have hs0 : 0 ≤ Real.sigmoid z := Real.sigmoid_nonneg z
    have hs1 : 0 ≤ 1 - Real.sigmoid z := sub_nonneg.mpr (Real.sigmoid_le_one z)
    have hnonpos : z * Real.sigmoid z * (1 - Real.sigmoid z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz.le hs0) hs1
    linarith [Real.sigmoid_le_one z]

/-- Global magnitude bound `|deriv swish z| ≤ 6 / 5` on `ℝ`. -/
theorem abs_deriv_swish_le (z : ℝ) : |deriv swish z| ≤ 6 / 5 :=
  abs_le.mpr ⟨by linarith [neg_fifth_le_deriv_swish z], deriv_swish_le z⟩

/-- `swish` is globally `(6 / 5)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_swish : LipschitzWith (6 / 5 : ℝ≥0) swish := by
  have hdiff : Differentiable ℝ swish :=
    (contDiff_swish (k := (1 : WithTop ℕ∞))).differentiable (by simp)
  refine lipschitzWith_of_nnNorm_deriv_le hdiff fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact_mod_cast abs_deriv_swish_le z

/-- Coordinatewise `swish` is globally `(6 / 5)`-Lipschitz in the Euclidean norm on `ℝ^n`. -/
theorem lipschitzWith_compMap_swish {n : ℕ} :
    LipschitzWith (6 / 5 : ℝ≥0)
      (EuclideanSpace.compMap swish : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  EuclideanSpace.lipschitzWith_compMap lipschitzWith_swish

end SwishLipschitz

/-! ### 2. Euclidean Feature-Map Identification, 2D Average Pooling, and Upsampling -/

section FeatureMapAndPooling

/-- Continuous linear equivalence identifying `Fin H → Fin W → Fin C → ℝ` with
`EuclideanSpace ℝ (Fin H × Fin W × Fin C)`, equipping 2D feature maps with the Euclidean
$\ell^2$ norm. -/
noncomputable def featureMapEuclidEquiv (H W C : ℕ) :
    (Fin H → Fin W → Fin C → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin H × Fin W × Fin C) :=
  let e : (Fin H → Fin W → Fin C → ℝ) ≃ₗ[ℝ] (Fin H × Fin W × Fin C → ℝ) :=
    { toFun := fun x p ↦ x p.1 p.2.1 p.2.2
      invFun := fun f r s c ↦ f (r, s, c)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (e.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin H × Fin W × Fin C ↦ ℝ)).symm)

lemma featureMapEuclidEquiv_def (H W C : ℕ) (x : Fin H → Fin W → Fin C → ℝ) :
    featureMapEuclidEquiv H W C x =
      WithLp.toLp 2 (fun p : Fin H × Fin W × Fin C ↦ x p.1 p.2.1 p.2.2) := by
  rw [featureMapEuclidEquiv]; rfl

@[simp, grind =]
lemma featureMapEuclidEquiv_apply (H W C : ℕ) (x : Fin H → Fin W → Fin C → ℝ)
    (p : Fin H × Fin W × Fin C) :
    featureMapEuclidEquiv H W C x p = x p.1 p.2.1 p.2.2 := by
  rw [featureMapEuclidEquiv_def]

@[simp, grind =]
lemma featureMapEuclidEquiv_symm_apply (H W C : ℕ)
    (v : EuclideanSpace ℝ (Fin H × Fin W × Fin C)) (r : Fin H) (s : Fin W) (c : Fin C) :
    (featureMapEuclidEquiv H W C).symm v r s c = v (r, s, c) := by
  rw [featureMapEuclidEquiv]; rfl

/-- Squared Euclidean $\ell^2$ norm formula for `featureMapEuclidEquiv H W C x`. -/
theorem norm_featureMapEuclidEquiv_sq (H W C : ℕ) (x : Fin H → Fin W → Fin C → ℝ) :
    ‖featureMapEuclidEquiv H W C x‖ ^ 2 =
      ∑ r : Fin H, ∑ s : Fin W, ∑ c : Fin C, (x r s c) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [featureMapEuclidEquiv_apply]

private theorem contDiff_featureMapCoord {H W C : ℕ} {k : WithTop ℕ∞}
    (r : Fin H) (s : Fin W) (c : Fin C) :
    ContDiff ℝ k (fun x : Fin H → Fin W → Fin C → ℝ ↦ x r s c) :=
  (contDiff_apply ℝ (fun _ : Fin C ↦ ℝ) c).comp
    ((contDiff_apply ℝ (fun _ : Fin W ↦ Fin C → ℝ) s).comp
      (contDiff_apply ℝ (fun _ : Fin H ↦ Fin W → Fin C → ℝ) r))

/-- Two-dimensional $2 \times 2$ spatial average pooling halving spatial dimensions from
`(2 * H) × (2 * W)` to `H × W` while preserving the number of channels `C`. -/
noncomputable def avgPool2x2 {H W C : ℕ} (x : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    Fin H → Fin W → Fin C → ℝ :=
  fun r s c ↦
    (x ⟨2 * r.val, by omega⟩ ⟨2 * s.val, by omega⟩ c +
      x ⟨2 * r.val, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c +
      x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val, by omega⟩ c +
      x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c) / 4

lemma avgPool2x2_def {H W C : ℕ} (x : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    avgPool2x2 x = fun r s c ↦
      (x ⟨2 * r.val, by omega⟩ ⟨2 * s.val, by omega⟩ c +
        x ⟨2 * r.val, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c +
        x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val, by omega⟩ c +
        x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c) / 4 := by
  rfl

@[simp, grind =]
lemma avgPool2x2_apply {H W C : ℕ} (x : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ)
    (r : Fin H) (s : Fin W) (c : Fin C) :
    avgPool2x2 x r s c =
      (x ⟨2 * r.val, by omega⟩ ⟨2 * s.val, by omega⟩ c +
        x ⟨2 * r.val, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c +
        x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val, by omega⟩ c +
        x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c) / 4 := by
  rw [avgPool2x2]

@[simp, grind =]
theorem avgPool2x2_zero {H W C : ℕ} :
    avgPool2x2 (0 : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) = 0 := by
  ext r s c; simp

@[simp, grind =]
theorem avgPool2x2_add {H W C : ℕ} (x y : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    avgPool2x2 (x + y) = avgPool2x2 x + avgPool2x2 y := by
  ext r s c; simp only [avgPool2x2_apply, Pi.add_apply]; ring

@[simp, grind =]
theorem avgPool2x2_smul {H W C : ℕ} (a : ℝ) (x : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    avgPool2x2 (a • x) = a • avgPool2x2 x := by
  ext r s c; simp only [avgPool2x2_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem avgPool2x2_sub {H W C : ℕ} (x y : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    avgPool2x2 (x - y) = avgPool2x2 x - avgPool2x2 y := by
  ext r s c; simp only [avgPool2x2_apply, Pi.sub_apply]; ring

/-- Two-dimensional $2 \times 2$ average pooling is `ContDiff ℝ n` for every regularity `n`. -/
theorem contDiff_avgPool2x2 {H W C : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (avgPool2x2 (H := H) (W := W) (C := C)) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  have hfun : (fun x : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ ↦ avgPool2x2 x r s c) =
      fun x ↦ (x ⟨2 * r.val, by omega⟩ ⟨2 * s.val, by omega⟩ c +
        x ⟨2 * r.val, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c +
        x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val, by omega⟩ c +
        x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c) / 4 := by
    ext x; rw [avgPool2x2_apply]
  rw [hfun]
  exact (((((contDiff_featureMapCoord _ _ c).add
    (contDiff_featureMapCoord _ _ c)).add
    (contDiff_featureMapCoord _ _ c)).add
    (contDiff_featureMapCoord _ _ c))).div_const 4

/-- Two-dimensional $2 \times 2$ average pooling is continuous on feature-map space. -/
theorem continuous_avgPool2x2 {H W C : ℕ} :
    Continuous (avgPool2x2 (H := H) (W := W) (C := C)) :=
  (contDiff_avgPool2x2 (n := 0)).continuous

private lemma four_avg_sq_le (a₁ a₂ a₃ a₄ : ℝ) :
    ((a₁ + a₂ + a₃ + a₄) / 4) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) / 4 := by
  have h1 : 0 ≤ (a₁ - a₂) ^ 2 + (a₁ - a₃) ^ 2 + (a₁ - a₄) ^ 2 +
      (a₂ - a₃) ^ 2 + (a₂ - a₄) ^ 2 + (a₃ - a₄) ^ 2 := by positivity
  linarith

private lemma sum_fin_two_mul {M : ℕ} (f : Fin (2 * M) → ℝ) :
    ∑ k : Fin (2 * M), f k =
      ∑ r : Fin M, (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩) := by
  let e : Fin M × Fin 2 ≃ Fin (2 * M) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
      left_inv := fun p ↦ by
        ext
        · dsimp; omega
        · dsimp; omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

private lemma sum_fin_two_mul_2d {H W C : ℕ}
    (g : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    ∑ r' : Fin (2 * H), ∑ s' : Fin (2 * W), ∑ c : Fin C, g r' s' c =
      ∑ r : Fin H, ∑ s : Fin W, ∑ c : Fin C,
        (g ⟨2 * r.val, by omega⟩ ⟨2 * s.val, by omega⟩ c +
          g ⟨2 * r.val, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c +
          g ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val, by omega⟩ c +
          g ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c) := by
  rw [sum_fin_two_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_fin_two_mul, sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [← Finset.sum_add_distrib, add_assoc]

private lemma sum3_le_mul_sum3 {H W C : ℕ} (a : ℝ)
    {f g : Fin H → Fin W → Fin C → ℝ} (h : ∀ r s c, f r s c ≤ a * g r s c) :
    (∑ r : Fin H, ∑ s : Fin W, ∑ c : Fin C, f r s c) ≤
      a * ∑ r : Fin H, ∑ s : Fin W, ∑ c : Fin C, g r s c := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ h r s c

/-- Sharp squared Euclidean contraction bound `‖avgPool2x2 x‖₂² ≤ (1 / 4) * ‖x‖₂²`. -/
theorem norm_avgPool2x2_euclid_sq_le {H W C : ℕ}
    (x : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    ‖featureMapEuclidEquiv H W C (avgPool2x2 x)‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖featureMapEuclidEquiv (2 * H) (2 * W) C x‖ ^ 2 := by
  rw [norm_featureMapEuclidEquiv_sq, norm_featureMapEuclidEquiv_sq,
    sum_fin_two_mul_2d (fun r' s' c ↦ (x r' s' c) ^ 2)]
  refine sum3_le_mul_sum3 _ fun r s c ↦ ?_
  rw [avgPool2x2_apply]
  have h4 := four_avg_sq_le
    (x ⟨2 * r.val, by omega⟩ ⟨2 * s.val, by omega⟩ c)
    (x ⟨2 * r.val, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c)
    (x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val, by omega⟩ c)
    (x ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val + 1, by omega⟩ c)
  linarith

/-- Sharp Euclidean norm contraction bound `‖avgPool2x2 x‖₂ ≤ (1 / 2) * ‖x‖₂`. -/
theorem norm_avgPool2x2_euclid_le {H W C : ℕ}
    (x : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    ‖featureMapEuclidEquiv H W C (avgPool2x2 x)‖ ≤
      (1 / 2 : ℝ) * ‖featureMapEuclidEquiv (2 * H) (2 * W) C x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
  exact norm_avgPool2x2_euclid_sq_le x

/-- Sharp Euclidean Lipschitz difference bound for `avgPool2x2` with constant `1 / 2`. -/
theorem norm_avgPool2x2_sub_euclid_le {H W C : ℕ}
    (x y : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    ‖featureMapEuclidEquiv H W C (avgPool2x2 x - avgPool2x2 y)‖ ≤
      (1 / 2 : ℝ) * ‖featureMapEuclidEquiv (2 * H) (2 * W) C (x - y)‖ := by
  rw [← avgPool2x2_sub]
  exact norm_avgPool2x2_euclid_le (x - y)

/-- Two-dimensional $2 \times$ spatial nearest-neighbor upsampling doubling spatial dimensions
from `H × W` to `(2 * H) × (2 * W)` while preserving channels `C`. -/
def upsample2x2 {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ) :
    Fin (2 * H) → Fin (2 * W) → Fin C → ℝ :=
  fun r s c ↦ x ⟨r.val / 2, by omega⟩ ⟨s.val / 2, by omega⟩ c

lemma upsample2x2_def {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ) :
    upsample2x2 x = fun r s c ↦ x ⟨r.val / 2, by omega⟩ ⟨s.val / 2, by omega⟩ c := by
  rfl

@[simp, grind =]
lemma upsample2x2_apply {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ)
    (r : Fin (2 * H)) (s : Fin (2 * W)) (c : Fin C) :
    upsample2x2 x r s c = x ⟨r.val / 2, by omega⟩ ⟨s.val / 2, by omega⟩ c := by
  rw [upsample2x2]

@[simp, grind =]
theorem upsample2x2_zero {H W C : ℕ} :
    upsample2x2 (0 : Fin H → Fin W → Fin C → ℝ) = 0 := by
  ext r s c; simp

@[simp, grind =]
theorem upsample2x2_add {H W C : ℕ} (x y : Fin H → Fin W → Fin C → ℝ) :
    upsample2x2 (x + y) = upsample2x2 x + upsample2x2 y := by
  ext r s c; simp [upsample2x2_apply]

@[simp, grind =]
theorem upsample2x2_smul {H W C : ℕ} (a : ℝ) (x : Fin H → Fin W → Fin C → ℝ) :
    upsample2x2 (a • x) = a • upsample2x2 x := by
  ext r s c; simp [upsample2x2_apply]

@[simp, grind =]
theorem upsample2x2_sub {H W C : ℕ} (x y : Fin H → Fin W → Fin C → ℝ) :
    upsample2x2 (x - y) = upsample2x2 x - upsample2x2 y := by
  ext r s c; simp [upsample2x2_apply]

/-- Two-dimensional $2 \times$ upsampling is `ContDiff ℝ n` for every regularity `n`. -/
theorem contDiff_upsample2x2 {H W C : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (upsample2x2 (H := H) (W := W) (C := C)) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  have hfun : (fun x : Fin H → Fin W → Fin C → ℝ ↦ upsample2x2 x r s c) =
      fun x ↦ x ⟨r.val / 2, by omega⟩ ⟨s.val / 2, by omega⟩ c := by
    ext x; rw [upsample2x2_apply]
  rw [hfun]
  exact contDiff_featureMapCoord _ _ c

/-- Two-dimensional $2 \times$ upsampling is continuous on feature-map space. -/
theorem continuous_upsample2x2 {H W C : ℕ} :
    Continuous (upsample2x2 (H := H) (W := W) (C := C)) :=
  (contDiff_upsample2x2 (n := 0)).continuous

/-- Left-inverse identity: average pooling reverses $2 \times$ nearest-neighbor upsampling
identically, `avgPool2x2 (upsample2x2 x) = x`. -/
@[simp, grind =]
theorem avgPool2x2_upsample2x2 {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ) :
    avgPool2x2 (upsample2x2 x) = x := by
  ext r s c
  simp only [avgPool2x2_apply, upsample2x2_apply]
  have hr0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin H) = r := by ext; dsimp; omega
  have hr1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin H) = r := by ext; dsimp; omega
  have hs0 : (⟨(2 * s.val) / 2, by omega⟩ : Fin W) = s := by ext; dsimp; omega
  have hs1 : (⟨(2 * s.val + 1) / 2, by omega⟩ : Fin W) = s := by ext; dsimp; omega
  rw [hr0, hr1, hs0, hs1]
  ring

/-- Exact squared Euclidean scaling identity `‖upsample2x2 x‖₂² = 4 * ‖x‖₂²`. -/
theorem norm_upsample2x2_euclid_sq {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ) :
    ‖featureMapEuclidEquiv (2 * H) (2 * W) C (upsample2x2 x)‖ ^ 2 =
      4 * ‖featureMapEuclidEquiv H W C x‖ ^ 2 := by
  rw [norm_featureMapEuclidEquiv_sq, norm_featureMapEuclidEquiv_sq,
    sum_fin_two_mul_2d (fun r' s' c ↦ (upsample2x2 x r' s' c) ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [upsample2x2_apply]
  have hr0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin H) = r := by ext; dsimp; omega
  have hr1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin H) = r := by ext; dsimp; omega
  have hs0 : (⟨(2 * s.val) / 2, by omega⟩ : Fin W) = s := by ext; dsimp; omega
  have hs1 : (⟨(2 * s.val + 1) / 2, by omega⟩ : Fin W) = s := by ext; dsimp; omega
  rw [hr0, hr1, hs0, hs1]
  ring

/-- Exact Euclidean scaling identity `‖upsample2x2 x‖₂ = 2 * ‖x‖₂`. -/
theorem norm_upsample2x2_euclid {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ) :
    ‖featureMapEuclidEquiv (2 * H) (2 * W) C (upsample2x2 x)‖ =
      2 * ‖featureMapEuclidEquiv H W C x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact norm_upsample2x2_euclid_sq x

/-- Exact Euclidean difference scaling identity `‖upsample2x2 x - upsample2x2 y‖₂ = 2 * ‖x - y‖₂`.
-/
theorem norm_upsample2x2_sub_euclid {H W C : ℕ} (x y : Fin H → Fin W → Fin C → ℝ) :
    ‖featureMapEuclidEquiv (2 * H) (2 * W) C (upsample2x2 x - upsample2x2 y)‖ =
      2 * ‖featureMapEuclidEquiv H W C (x - y)‖ := by
  rw [← upsample2x2_sub]
  exact norm_upsample2x2_euclid (x - y)

end FeatureMapAndPooling

/-! ### 3. Channelwise 2D Batch Normalization and 1D Feature Batch Normalization -/

section BatchNorm

/-- Parameters for channelwise affine batch normalization on `C`-channel 2D feature maps:
per-channel mean `mean`, variance `var`, affine scale `scale`, affine shift `shift`, and
numerical stability constant `eps`. -/
@[ext]
structure BatchNorm2DParams (C : ℕ) where
  /-- Per-channel mean `μ ∈ ℝ^C`. -/
  mean : Fin C → ℝ
  /-- Per-channel variance `v ∈ ℝ^C`. -/
  var : Fin C → ℝ
  /-- Per-channel learnable scale `γ ∈ ℝ^C`. -/
  scale : Fin C → ℝ
  /-- Per-channel learnable bias `β ∈ ℝ^C`. -/
  shift : Fin C → ℝ
  /-- Numerical stability denominator offset `ε > 0`. -/
  eps : ℝ

/-- Channelwise 2D batch normalization operator:
`(featureBatchNorm2D p x) r s c = γ_c * ((x r s c - μ_c) / √(v_c + ε)) + β_c`. -/
noncomputable def featureBatchNorm2D {H W C : ℕ} (p : BatchNorm2DParams C)
    (x : Fin H → Fin W → Fin C → ℝ) : Fin H → Fin W → Fin C → ℝ :=
  fun r s c ↦ p.scale c * ((x r s c - p.mean c) / Real.sqrt (p.var c + p.eps)) + p.shift c

lemma featureBatchNorm2D_def {H W C : ℕ} (p : BatchNorm2DParams C)
    (x : Fin H → Fin W → Fin C → ℝ) :
    featureBatchNorm2D p x = fun r s c ↦
      p.scale c * ((x r s c - p.mean c) / Real.sqrt (p.var c + p.eps)) + p.shift c := by
  rfl

@[simp, grind =]
lemma featureBatchNorm2D_apply {H W C : ℕ} (p : BatchNorm2DParams C)
    (x : Fin H → Fin W → Fin C → ℝ) (r : Fin H) (s : Fin W) (c : Fin C) :
    featureBatchNorm2D p x r s c =
      p.scale c * ((x r s c - p.mean c) / Real.sqrt (p.var c + p.eps)) + p.shift c := by
  rw [featureBatchNorm2D]

/-- Exact global Euclidean Lipschitz constant `sup_c |γ_c| / √(v_c + ε)` of
`featureBatchNorm2D p`. -/
noncomputable def batchNorm2DLipBound {C : ℕ} (p : BatchNorm2DParams C) : ℝ≥0 :=
  Finset.univ.sup fun c : Fin C ↦ ⟨|p.scale c| / Real.sqrt (p.var c + p.eps), by positivity⟩

lemma le_batchNorm2DLipBound {C : ℕ} (p : BatchNorm2DParams C) (c : Fin C) :
    |p.scale c| / Real.sqrt (p.var c + p.eps) ≤ (batchNorm2DLipBound p : ℝ) := by
  let f : Fin C → ℝ≥0 := fun c' ↦ ⟨|p.scale c'| / Real.sqrt (p.var c' + p.eps), by positivity⟩
  have hle : f c ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ c)
  have hcoe : ((f c : ℝ≥0) : ℝ) ≤ ((batchNorm2DLipBound p : ℝ≥0) : ℝ) := by
    exact_mod_cast (by simpa only [f, batchNorm2DLipBound] using hle)
  exact hcoe

/-- Channelwise 2D batch normalization `featureBatchNorm2D p` is `ContDiff ℝ n` for every
regularity order `n`. -/
theorem contDiff_featureBatchNorm2D {H W C : ℕ} (p : BatchNorm2DParams C) {n : WithTop ℕ∞} :
    ContDiff ℝ n (featureBatchNorm2D (H := H) (W := W) p) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  have hfun : (fun x : Fin H → Fin W → Fin C → ℝ ↦ featureBatchNorm2D p x r s c) =
      fun x ↦ p.scale c * ((x r s c - p.mean c) / Real.sqrt (p.var c + p.eps)) + p.shift c := by
    ext x; rw [featureBatchNorm2D_apply]
  rw [hfun]
  exact (contDiff_const.mul
    (((contDiff_featureMapCoord r s c).sub contDiff_const).div_const _)).add contDiff_const

/-- Channelwise 2D batch normalization `featureBatchNorm2D p` is continuous. -/
theorem continuous_featureBatchNorm2D {H W C : ℕ} (p : BatchNorm2DParams C) :
    Continuous (featureBatchNorm2D (H := H) (W := W) p) :=
  (contDiff_featureBatchNorm2D p (n := 0)).continuous

/-- Global Euclidean Lipschitz bound for `featureBatchNorm2D p`:
`‖N(x) - N(y)‖₂ ≤ batchNorm2DLipBound p * ‖x - y‖₂`. -/
theorem norm_featureBatchNorm2D_sub_euclid_le {H W C : ℕ} (p : BatchNorm2DParams C)
    (x y : Fin H → Fin W → Fin C → ℝ) :
    ‖featureMapEuclidEquiv H W C (featureBatchNorm2D p x - featureBatchNorm2D p y)‖ ≤
      (batchNorm2DLipBound p : ℝ) * ‖featureMapEuclidEquiv H W C (x - y)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_featureMapEuclidEquiv_sq, norm_featureMapEuclidEquiv_sq]
  refine sum3_le_mul_sum3 _ fun r s c ↦ ?_
  have hdiff :
      (featureBatchNorm2D p x - featureBatchNorm2D p y) r s c =
        (p.scale c / Real.sqrt (p.var c + p.eps)) * (x r s c - y r s c) := by
    simp only [Pi.sub_apply, featureBatchNorm2D_apply]
    ring
  rw [hdiff, mul_pow]
  have habs :
      (p.scale c / Real.sqrt (p.var c + p.eps)) ^ 2 ≤ (batchNorm2DLipBound p : ℝ) ^ 2 := by
    have hc : |p.scale c / Real.sqrt (p.var c + p.eps)| ≤ (batchNorm2DLipBound p : ℝ) := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact le_batchNorm2DLipBound p c
    have hneg : -(batchNorm2DLipBound p : ℝ) ≤ p.scale c / Real.sqrt (p.var c + p.eps) := by
      linarith [neg_abs_le (p.scale c / Real.sqrt (p.var c + p.eps))]
    have hpos : p.scale c / Real.sqrt (p.var c + p.eps) ≤ (batchNorm2DLipBound p : ℝ) :=
      (le_abs_self _).trans hc
    exact sq_le_sq' hneg hpos
  exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)

/-- Mini-batch per-channel spatial mean over a batch of `B` feature maps of size `H × W × C`. -/
noncomputable def batchChannelMean2D {B H W C : ℕ}
    (X : Fin B → Fin H → Fin W → Fin C → ℝ) (c : Fin C) : ℝ :=
  (∑ b : Fin B, ∑ r : Fin H, ∑ s : Fin W, X b r s c) / ((B * H * W : ℕ) : ℝ)

/-- Mini-batch per-channel spatial variance over a batch of `B` feature maps of size `H × W × C`.
-/
noncomputable def batchChannelVar2D {B H W C : ℕ}
    (X : Fin B → Fin H → Fin W → Fin C → ℝ) (c : Fin C) : ℝ :=
  (∑ b : Fin B, ∑ r : Fin H, ∑ s : Fin W, (X b r s c - batchChannelMean2D X c) ^ 2) /
    ((B * H * W : ℕ) : ℝ)

lemma batchChannelVar2D_nonneg {B H W C : ℕ}
    (X : Fin B → Fin H → Fin W → Fin C → ℝ) (c : Fin C) :
    0 ≤ batchChannelVar2D X c := by
  rw [batchChannelVar2D]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Channelwise constant-shift invariance of centered batch normalization: shifting channel `c` of
every feature map and mean by `δ c` leaves `featureBatchNorm2D` unchanged. -/
theorem featureBatchNorm2D_shift_mean {H W C : ℕ} (p : BatchNorm2DParams C) (δ : Fin C → ℝ)
    (x : Fin H → Fin W → Fin C → ℝ) :
    featureBatchNorm2D { p with mean := fun c ↦ p.mean c + δ c }
        (fun r s c ↦ x r s c + δ c) =
      featureBatchNorm2D p x := by
  ext r s c
  simp [featureBatchNorm2D_apply]

/-- Parameters for affine batch normalization on `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure BatchNorm1DParams (d : ℕ) where
  /-- Coordinatewise mean `μ ∈ ℝ^d`. -/
  mean : Fin d → ℝ
  /-- Coordinatewise variance `v ∈ ℝ^d`. -/
  var : Fin d → ℝ
  /-- Coordinatewise learnable scale `γ ∈ ℝ^d`. -/
  scale : Fin d → ℝ
  /-- Coordinatewise learnable shift `β ∈ ℝ^d`. -/
  shift : Fin d → ℝ
  /-- Numerical stability denominator offset `ε > 0`. -/
  eps : ℝ

/-- Affine batch normalization on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecBatchNorm {d : ℕ} (p : BatchNorm1DParams d)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    p.scale i * ((v i - p.mean i) / Real.sqrt (p.var i + p.eps)) + p.shift i

lemma vecBatchNorm_def {d : ℕ} (p : BatchNorm1DParams d) (v : EuclideanSpace ℝ (Fin d)) :
    vecBatchNorm p v = WithLp.toLp 2 fun i ↦
      p.scale i * ((v i - p.mean i) / Real.sqrt (p.var i + p.eps)) + p.shift i := by
  rw [vecBatchNorm]

@[simp, grind =]
lemma vecBatchNorm_apply {d : ℕ} (p : BatchNorm1DParams d) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    vecBatchNorm p v i =
      p.scale i * ((v i - p.mean i) / Real.sqrt (p.var i + p.eps)) + p.shift i := by
  rw [vecBatchNorm_def]

/-- Exact global Euclidean Lipschitz constant `sup_i |γ_i| / √(v_i + ε)` of `vecBatchNorm p`. -/
noncomputable def batchNorm1DLipBound {d : ℕ} (p : BatchNorm1DParams d) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin d ↦ ⟨|p.scale i| / Real.sqrt (p.var i + p.eps), by positivity⟩

lemma le_batchNorm1DLipBound {d : ℕ} (p : BatchNorm1DParams d) (i : Fin d) :
    |p.scale i| / Real.sqrt (p.var i + p.eps) ≤ (batchNorm1DLipBound p : ℝ) := by
  let f : Fin d → ℝ≥0 := fun i' ↦ ⟨|p.scale i'| / Real.sqrt (p.var i' + p.eps), by positivity⟩
  have hle : f i ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i)
  have hcoe : ((f i : ℝ≥0) : ℝ) ≤ ((batchNorm1DLipBound p : ℝ≥0) : ℝ) := by
    exact_mod_cast (by simpa only [f, batchNorm1DLipBound] using hle)
  exact hcoe

/-- `vecBatchNorm p` is `ContDiff ℝ n` on `EuclideanSpace ℝ (Fin d)` for every regularity `n`. -/
theorem contDiff_vecBatchNorm {d : ℕ} (p : BatchNorm1DParams d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (vecBatchNorm p) := by
  have hfun : vecBatchNorm p = fun v : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 fun i ↦
        p.scale i * ((v i - p.mean i) / Real.sqrt (p.var i + p.eps)) + p.shift i := by
    ext v i; rw [vecBatchNorm_apply]
  rw [hfun]
  refine contDiff_piLp' 2 fun i ↦ ?_
  exact (contDiff_const.mul
    (((contDiff_piLp_apply 2 (i := i)).sub contDiff_const).div_const _)).add contDiff_const

/-- `vecBatchNorm p` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_vecBatchNorm {d : ℕ} (p : BatchNorm1DParams d) :
    Continuous (vecBatchNorm p) :=
  (contDiff_vecBatchNorm p (n := 0)).continuous

/-- Global Euclidean Lipschitz continuity of `vecBatchNorm p`. -/
theorem lipschitzWith_vecBatchNorm {d : ℕ} (p : BatchNorm1DParams d) :
    LipschitzWith (batchNorm1DLipBound p) (vecBatchNorm p) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (batchNorm1DLipBound p).coe_nonneg
    (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff : vecBatchNorm p u i - vecBatchNorm p v i =
      (p.scale i / Real.sqrt (p.var i + p.eps)) * (u i - v i) := by
    simp only [vecBatchNorm_apply]; ring
  rw [PiLp.sub_apply, PiLp.sub_apply, hdiff, mul_pow]
  have habs :
      (p.scale i / Real.sqrt (p.var i + p.eps)) ^ 2 ≤ (batchNorm1DLipBound p : ℝ) ^ 2 := by
    have hi : |p.scale i / Real.sqrt (p.var i + p.eps)| ≤ (batchNorm1DLipBound p : ℝ) := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact le_batchNorm1DLipBound p i
    have hneg : -(batchNorm1DLipBound p : ℝ) ≤ p.scale i / Real.sqrt (p.var i + p.eps) := by
      linarith [neg_abs_le (p.scale i / Real.sqrt (p.var i + p.eps))]
    have hpos : p.scale i / Real.sqrt (p.var i + p.eps) ≤ (batchNorm1DLipBound p : ℝ) :=
      (le_abs_self _).trans hi
    exact sq_le_sq' hneg hpos
  exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)

end BatchNorm

/-! ### 4. Same-Padding Convolution Lipschitz Bounds and Convolutional ResNet Stability -/

section ConvLipschitzAndResNet

/-- Squared Frobenius norm `‖L.kernel‖_F^2 = ∑ c kh kw i, (L.kernel c kh kw i)^2` of the 4D
convolution kernel tensor of `L`. -/
def conv2DKernelFrobNormSq {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) : ℝ :=
  ∑ c : Fin outCh, ∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh, (L.kernel c kh kw i) ^ 2

lemma conv2DKernelFrobNormSq_def {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) :
    conv2DKernelFrobNormSq L =
      ∑ c : Fin outCh, ∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
        (L.kernel c kh kw i) ^ 2 := by
  rw [conv2DKernelFrobNormSq]

theorem conv2DKernelFrobNormSq_nonneg {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) :
    0 ≤ conv2DKernelFrobNormSq L := by
  rw [conv2DKernelFrobNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_zeroPad2D_sq_le {padTop padLeft outH outW inH inW ch : ℕ}
    (z : Fin inH → Fin inW → Fin ch → ℝ) :
    ∑ r : Fin outH, ∑ s : Fin outW, ∑ i : Fin ch,
        (zeroPad2D padTop padLeft outH outW z r s i) ^ 2 ≤
      ∑ r₀ : Fin inH, ∑ s₀ : Fin inW, ∑ i : Fin ch, (z r₀ s₀ i) ^ 2 := by
  rcases Nat.eq_zero_or_pos inH with rfl | hinH
  · have h0 : ∀ (r : Fin outH) (s : Fin outW) (i : Fin ch),
        (zeroPad2D padTop padLeft outH outW z r s i) ^ 2 = 0 := by
      intro r s i
      simp only [zeroPad2D_apply]
      split_ifs with h
      · omega
      · simp
    have hL0 : (∑ r : Fin outH, ∑ s : Fin outW, ∑ i : Fin ch,
        (zeroPad2D padTop padLeft outH outW z r s i) ^ 2) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun i _ ↦
        h0 r s i
    rw [hL0]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _
  rcases Nat.eq_zero_or_pos inW with rfl | hinW
  · have h0 : ∀ (r : Fin outH) (s : Fin outW) (i : Fin ch),
        (zeroPad2D padTop padLeft outH outW z r s i) ^ 2 = 0 := by
      intro r s i
      simp only [zeroPad2D_apply]
      split_ifs with h
      · omega
      · simp
    have hL0 : (∑ r : Fin outH, ∑ s : Fin outW, ∑ i : Fin ch,
        (zeroPad2D padTop padLeft outH outW z r s i) ^ 2) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun i _ ↦
        h0 r s i
    rw [hL0]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _
  let S_out := Fin outH × Fin outW
  let S_in := Fin inH × Fin inW
  let fOut : S_out → ℝ := fun p ↦ ∑ i : Fin ch, (zeroPad2D padTop padLeft outH outW z p.1 p.2 i) ^ 2
  let fIn : S_in → ℝ := fun q ↦ ∑ i : Fin ch, (z q.1 q.2 i) ^ 2
  have hL : (∑ r : Fin outH, ∑ s : Fin outW, ∑ i : Fin ch,
      (zeroPad2D padTop padLeft outH outW z r s i) ^ 2) = ∑ p : S_out, fOut p :=
    (Fintype.sum_prod_type' (fun r s ↦
      ∑ i : Fin ch, (zeroPad2D padTop padLeft outH outW z r s i) ^ 2)).symm
  have hR : (∑ r₀ : Fin inH, ∑ s₀ : Fin inW, ∑ i : Fin ch, (z r₀ s₀ i) ^ 2) =
      ∑ q : S_in, fIn q :=
    (Fintype.sum_prod_type' (fun r₀ s₀ ↦ ∑ i : Fin ch, (z r₀ s₀ i) ^ 2)).symm
  rw [hL, hR]
  let dom : Finset S_out := Finset.univ.filter fun p : S_out ↦
    padTop ≤ p.1.val ∧ p.1.val < padTop + inH ∧ padLeft ≤ p.2.val ∧ p.2.val < padLeft + inW
  let e : S_out → S_in := fun p ↦
    if h : padTop ≤ p.1.val ∧ p.1.val < padTop + inH ∧
        padLeft ≤ p.2.val ∧ p.2.val < padLeft + inW then
      (⟨p.1.val - padTop, by omega⟩, ⟨p.2.val - padLeft, by omega⟩)
    else (⟨0, hinH⟩, ⟨0, hinW⟩)
  have hzero : ∑ p ∈ Finset.univ \ dom, fOut p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, dom] at hp
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [zeroPad2D_apply, hp]
  have hsplit : (∑ p : S_out, fOut p) = ∑ p ∈ dom, fOut p := by
    rw [← Finset.sum_sdiff (Finset.subset_univ dom), hzero, zero_add]
  rw [hsplit]
  refine Finset.sum_le_sum_of_injOn e ?_ (Finset.subset_univ _) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : padTop ≤ p₁.1.val ∧ p₁.1.val < padTop + inH ∧
        padLeft ≤ p₁.2.val ∧ p₁.2.val < padLeft + inW := by
      simpa only [Finset.mem_coe, dom, Finset.mem_filter, Finset.mem_univ, true_and] using hp₁
    have h2 : padTop ≤ p₂.1.val ∧ p₂.1.val < padTop + inH ∧
        padLeft ≤ p₂.2.val ∧ p₂.2.val < padLeft + inW := by
      simpa only [Finset.mem_coe, dom, Finset.mem_filter, Finset.mem_univ, true_and] using hp₂
    dsimp only [e] at heq
    split_ifs at heq
    have hfst := congrArg (fun q : S_in ↦ q.1.val) heq
    have hsnd := congrArg (fun q : S_in ↦ q.2.val) heq
    dsimp only at hfst hsnd
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p hp
    have hp' : padTop ≤ p.1.val ∧ p.1.val < padTop + inH ∧
        padLeft ≤ p.2.val ∧ p.2.val < padLeft + inW := by
      simpa only [dom, Finset.mem_filter, Finset.mem_univ, true_and] using hp
    dsimp only [fOut, fIn, e]
    split_ifs
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [zeroPad2D_apply]
    split_ifs
    exact le_rfl
  · intro q _ _
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private def samePadShiftIdx {M k : ℕ}
    (r : Fin (validOutDim (M + samePadTotal k) k)) (kh : Fin k) :
    Fin (M + samePadTotal k) :=
  ⟨r.val + kh.val, by
    have hkh : kh.val < k := kh.isLt
    have hk : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le kh.val) hkh)
    have hr : r.val < M := Nat.lt_of_lt_of_eq r.isLt (validOutDim_samePad hk)
    have hs : samePadTotal k = k - 1 := samePadTotal_def k
    omega⟩

private lemma sum_valid_shifted_pad_sq_le {H W kH kW inCh : ℕ}
    (p : Fin (H + samePadTotal kH) → Fin (W + samePadTotal kW) → Fin inCh → ℝ)
    (kh : Fin kH) (kw : Fin kW) :
    ∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
      ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
      ∑ i : Fin inCh, (p (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2 ≤
      ∑ r' : Fin (H + samePadTotal kH), ∑ s' : Fin (W + samePadTotal kW),
        ∑ i : Fin inCh, (p r' s' i) ^ 2 := by
  let S_v := Fin (validOutDim (H + samePadTotal kH) kH) ×
    Fin (validOutDim (W + samePadTotal kW) kW)
  let S_p := Fin (H + samePadTotal kH) × Fin (W + samePadTotal kW)
  let fV : S_v → ℝ := fun v ↦
    ∑ i : Fin inCh, (p (samePadShiftIdx v.1 kh) (samePadShiftIdx v.2 kw) i) ^ 2
  let fP : S_p → ℝ := fun q ↦ ∑ i : Fin inCh, (p q.1 q.2 i) ^ 2
  have hL : (∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
      ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
      ∑ i : Fin inCh, (p (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2) =
      ∑ v : S_v, fV v :=
    (Fintype.sum_prod_type' (fun r s ↦
      ∑ i : Fin inCh, (p (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2)).symm
  have hR : (∑ r' : Fin (H + samePadTotal kH), ∑ s' : Fin (W + samePadTotal kW),
      ∑ i : Fin inCh, (p r' s' i) ^ 2) = ∑ q : S_p, fP q :=
    (Fintype.sum_prod_type' (fun r' s' ↦ ∑ i : Fin inCh, (p r' s' i) ^ 2)).symm
  let e : S_v → S_p := fun v ↦ (samePadShiftIdx v.1 kh, samePadShiftIdx v.2 kw)
  rw [hL, hR]
  refine Finset.sum_le_sum_of_injOn e ?_ (Finset.subset_univ _) ?_ ?_
  · intro v₁ _ v₂ _ heq
    have hfst := congrArg (fun q : S_p ↦ q.1.val) heq
    have hsnd := congrArg (fun q : S_p ↦ q.2.val) heq
    dsimp only [e, samePadShiftIdx] at hfst hsnd
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro v _
    exact le_rfl
  · intro _ _ _
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma zeroPad2D_sub_shift {padTop padLeft outH outW inH inW ch : ℕ}
    (x y : Fin inH → Fin inW → Fin ch → ℝ) (a : Fin outH) (b : Fin outW) (i : Fin ch) :
    zeroPad2D padTop padLeft outH outW x a b i -
        zeroPad2D padTop padLeft outH outW y a b i =
      zeroPad2D padTop padLeft outH outW (x - y) a b i := by
  simp only [zeroPad2D_apply]
  split_ifs <;> simp

end ConvLipschitzAndResNet

/-- Global Euclidean Lipschitz continuity of same-padding 2D convolution `L.sameEval`:
`‖L.sameEval x - L.sameEval y‖₂ ≤ √(kH * kW * ‖L.kernel‖_F^2) * ‖x - y‖₂`. -/
theorem Conv2DLayer.norm_sameEval_sub_euclid_le {inCh outCh kH kW H W : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (x y : Fin H → Fin W → Fin inCh → ℝ) :
    ‖featureMapEuclidEquiv (validOutDim (H + samePadTotal kH) kH)
        (validOutDim (W + samePadTotal kW) kW) outCh (L.sameEval x - L.sameEval y)‖ ≤
      Real.sqrt ((kH * kW : ℕ) * conv2DKernelFrobNormSq L) *
        ‖featureMapEuclidEquiv H W inCh (x - y)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  have hnonneg : 0 ≤ ((kH * kW : ℕ) : ℝ) * conv2DKernelFrobNormSq L :=
    mul_nonneg (Nat.cast_nonneg _) (conv2DKernelFrobNormSq_nonneg L)
  rw [mul_pow, Real.sq_sqrt hnonneg, norm_featureMapEuclidEquiv_sq, norm_featureMapEuclidEquiv_sq]
  let pad := zeroPad2D (samePadBefore kH) (samePadBefore kW)
    (H + samePadTotal kH) (W + samePadTotal kW) (x - y)
  have hdiff : ∀ (r : Fin (validOutDim (H + samePadTotal kH) kH))
      (s : Fin (validOutDim (W + samePadTotal kW) kW)) (c : Fin outCh),
      (L.sameEval x - L.sameEval y) r s c =
        ∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
          L.kernel c kh kw i * pad (samePadShiftIdx r kh) (samePadShiftIdx s kw) i := by
    intro r s c
    simp only [Pi.sub_apply, Conv2DLayer.sameEval_apply, Conv2DLayer.validEval_apply, pad]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kh _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kw _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, zeroPad2D_sub_shift]
    rfl
  have hcs : ∀ (r : Fin (validOutDim (H + samePadTotal kH) kH))
      (s : Fin (validOutDim (W + samePadTotal kW) kW)) (c : Fin outCh),
      ((L.sameEval x - L.sameEval y) r s c) ^ 2 ≤
        (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh, (L.kernel c kh kw i) ^ 2) *
          (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
            (pad (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2) := by
    intro r s c
    rw [hdiff r s c]
    simp only [← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsum_rc :
      (∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
        ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
        ∑ c : Fin outCh, ((L.sameEval x - L.sameEval y) r s c) ^ 2) ≤
      conv2DKernelFrobNormSq L *
        ∑ kh : Fin kH, ∑ kw : Fin kW,
          ∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
          ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
          ∑ i : Fin inCh, (pad (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2 := by
    calc
      (∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
        ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
        ∑ c : Fin outCh, ((L.sameEval x - L.sameEval y) r s c) ^ 2)
          ≤ ∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
              ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
              ∑ c : Fin outCh,
                (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh, (L.kernel c kh kw i) ^ 2) *
                  (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
                    (pad (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun c _ ↦
              hcs r s c
      _ = conv2DKernelFrobNormSq L *
            ∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
            ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
            ∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
              (pad (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2 := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, conv2DKernelFrobNormSq_def]
      _ = conv2DKernelFrobNormSq L *
            ∑ kh : Fin kH, ∑ kw : Fin kW,
              ∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
              ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
              ∑ i : Fin inCh, (pad (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2 := by
            congr 1
            rw [Finset.sum_congr rfl (fun r _ ↦ Finset.sum_comm), Finset.sum_comm]
            refine Finset.sum_congr rfl fun kh _ ↦ ?_
            rw [Finset.sum_congr rfl (fun r _ ↦ Finset.sum_comm), Finset.sum_comm]
  have hpad_sum :
      (∑ kh : Fin kH, ∑ kw : Fin kW,
        ∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
        ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
        ∑ i : Fin inCh, (pad (samePadShiftIdx r kh) (samePadShiftIdx s kw) i) ^ 2) ≤
      ((kH * kW : ℕ) : ℝ) * ∑ r₀ : Fin H, ∑ s₀ : Fin W, ∑ i : Fin inCh, ((x - y) r₀ s₀ i) ^ 2 := by
    calc
      _ ≤ ∑ _kh : Fin kH, ∑ _kw : Fin kW,
            ∑ r₀ : Fin H, ∑ s₀ : Fin W, ∑ i : Fin inCh, ((x - y) r₀ s₀ i) ^ 2 :=
          Finset.sum_le_sum fun kh _ ↦ Finset.sum_le_sum fun kw _ ↦
            (sum_valid_shifted_pad_sq_le pad kh kw).trans (sum_zeroPad2D_sq_le (x - y))
      _ = ((kH * kW : ℕ) : ℝ) *
            ∑ r₀ : Fin H, ∑ s₀ : Fin W, ∑ i : Fin inCh, ((x - y) r₀ s₀ i) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; ring
  calc
    (∑ r : Fin (validOutDim (H + samePadTotal kH) kH),
      ∑ s : Fin (validOutDim (W + samePadTotal kW) kW),
      ∑ c : Fin outCh, ((L.sameEval x - L.sameEval y) r s c) ^ 2)
        ≤ conv2DKernelFrobNormSq L *
            (((kH * kW : ℕ) : ℝ) *
              ∑ r₀ : Fin H, ∑ s₀ : Fin W, ∑ i : Fin inCh, ((x - y) r₀ s₀ i) ^ 2) :=
          hsum_rc.trans (mul_le_mul_of_nonneg_left hpad_sum (conv2DKernelFrobNormSq_nonneg L))
    _ = ((kH * kW : ℕ) : ℝ) * conv2DKernelFrobNormSq L *
          ∑ r₀ : Fin H, ∑ s₀ : Fin W, ∑ i : Fin inCh, ((x - y) r₀ s₀ i) ^ 2 := by ring

/-- Shape-preserving same-padding 2D convolution evaluation for kernels with `1 ≤ kH` and
`1 ≤ kW`, returning a feature map of identical spatial dimensions `Fin H → Fin W → Fin outCh → ℝ`.
-/
def Conv2DLayer.sameEvalSquare {inCh outCh kH kW H W : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW)
    (x : Fin H → Fin W → Fin inCh → ℝ) : Fin H → Fin W → Fin outCh → ℝ :=
  fun r s c ↦
    L.sameEval x
      (r.cast (validOutDim_samePad hkH).symm)
      (s.cast (validOutDim_samePad hkW).symm) c

lemma Conv2DLayer.sameEvalSquare_def {inCh outCh kH kW H W : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW)
    (x : Fin H → Fin W → Fin inCh → ℝ) :
    L.sameEvalSquare hkH hkW x =
      fun r s c ↦
        L.sameEval x
          (r.cast (validOutDim_samePad hkH).symm)
          (s.cast (validOutDim_samePad hkW).symm) c := by
  rfl

@[simp, grind =]
lemma Conv2DLayer.sameEvalSquare_apply {inCh outCh kH kW H W : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW)
    (x : Fin H → Fin W → Fin inCh → ℝ) (r : Fin H) (s : Fin W) (c : Fin outCh) :
    L.sameEvalSquare hkH hkW x r s c =
      L.sameEval x
        (r.cast (validOutDim_samePad hkH).symm)
        (s.cast (validOutDim_samePad hkW).symm) c := by
  rw [Conv2DLayer.sameEvalSquare]

theorem Conv2DLayer.sameEvalSquare_zero {inCh outCh kH kW H W : ℕ}
    {L : Conv2DLayer inCh outCh kH kW} (hb : L.bias = 0) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) :
    L.sameEvalSquare hkH hkW (0 : Fin H → Fin W → Fin inCh → ℝ) = 0 := by
  ext r s c
  rw [Conv2DLayer.sameEvalSquare_apply, Conv2DLayer.sameEval_zero hb]
  rfl

theorem Conv2DLayer.sameEvalSquare_add {inCh outCh kH kW H W : ℕ}
    {L : Conv2DLayer inCh outCh kH kW} (hb : L.bias = 0) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW)
    (x y : Fin H → Fin W → Fin inCh → ℝ) :
    L.sameEvalSquare hkH hkW (x + y) =
      L.sameEvalSquare hkH hkW x + L.sameEvalSquare hkH hkW y := by
  ext r s c
  rw [Conv2DLayer.sameEvalSquare_apply, Conv2DLayer.sameEval_add hb]
  rfl

theorem Conv2DLayer.sameEvalSquare_smul {inCh outCh kH kW H W : ℕ}
    {L : Conv2DLayer inCh outCh kH kW} (hb : L.bias = 0) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW)
    (a : ℝ) (x : Fin H → Fin W → Fin inCh → ℝ) :
    L.sameEvalSquare hkH hkW (a • x) = a • L.sameEvalSquare hkH hkW x := by
  ext r s c
  rw [Conv2DLayer.sameEvalSquare_apply, Conv2DLayer.sameEval_smul hb]
  rfl

/-- Shape-preserving same-padding 2D convolution is `ContDiff ℝ n` for every order `n`. -/
theorem Conv2DLayer.contDiff_sameEvalSquare {inCh outCh kH kW H W : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) {n : WithTop ℕ∞} :
    ContDiff ℝ n (L.sameEvalSquare (H := H) (W := W) hkH hkW) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  have hfun : (fun x : Fin H → Fin W → Fin inCh → ℝ ↦ L.sameEvalSquare hkH hkW x r s c) =
      fun x ↦ L.sameEval x
        (r.cast (validOutDim_samePad hkH).symm)
        (s.cast (validOutDim_samePad hkW).symm) c := by
    ext x; rw [Conv2DLayer.sameEvalSquare_apply]
  rw [hfun]
  exact (contDiff_apply ℝ (fun _ : Fin outCh ↦ ℝ) c).comp
    ((contDiff_apply ℝ (fun _ : Fin (validOutDim (W + samePadTotal kW) kW) ↦ Fin outCh → ℝ) _).comp
      ((contDiff_apply ℝ _ _).comp L.contDiff_sameEval))

/-- Shape-preserving same-padding 2D convolution is continuous. -/
theorem Conv2DLayer.continuous_sameEvalSquare {inCh outCh kH kW H W : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) :
    Continuous (L.sameEvalSquare (H := H) (W := W) hkH hkW) :=
  (L.contDiff_sameEvalSquare hkH hkW (n := 0)).continuous

/-- Global Euclidean Lipschitz continuity of `L.sameEvalSquare`. -/
theorem Conv2DLayer.norm_sameEvalSquare_sub_euclid_le {inCh outCh kH kW H W : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW)
    (x y : Fin H → Fin W → Fin inCh → ℝ) :
    ‖featureMapEuclidEquiv H W outCh (L.sameEvalSquare hkH hkW x - L.sameEvalSquare hkH hkW y)‖ ≤
      Real.sqrt ((kH * kW : ℕ) * conv2DKernelFrobNormSq L) *
        ‖featureMapEuclidEquiv H W inCh (x - y)‖ := by
  have hnorm_eq :
      ‖featureMapEuclidEquiv H W outCh
          (L.sameEvalSquare hkH hkW x - L.sameEvalSquare hkH hkW y)‖ =
        ‖featureMapEuclidEquiv (validOutDim (H + samePadTotal kH) kH)
          (validOutDim (W + samePadTotal kW) kW) outCh (L.sameEval x - L.sameEval y)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_featureMapEuclidEquiv_sq, norm_featureMapEuclidEquiv_sq]
    let eH : Fin H ≃ Fin (validOutDim (H + samePadTotal kH) kH) :=
      finCongr (validOutDim_samePad hkH).symm
    let eW : Fin W ≃ Fin (validOutDim (W + samePadTotal kW) kW) :=
      finCongr (validOutDim_samePad hkW).symm
    rw [← Fintype.sum_equiv eH _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Fintype.sum_equiv eW _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rfl
  rw [hnorm_eq]
  exact L.norm_sameEval_sub_euclid_le x y

section ConvLipschitzAndResNet

/-- A 2D convolutional ResNet residual block implementing
$\mathbf{X}_{i+1} = \mathbf{X}_i - h\,\mathbf{K}_1(\sigma(N(\mathbf{K}_2 \mathbf{X}_i)))$
over `C`-channel 2D feature maps with `kH × kW` same-padding convolutions `conv1`, `conv2`,
channelwise batch normalization `norm`, and scalar activation `act`. -/
structure ConvResNetBlock2D (C kH kW : ℕ) where
  /-- Residual step size `h`. -/
  stepSize : ℝ
  /-- Outer `C → C` same-padding convolution $\mathbf{K}_1$. -/
  conv1 : Conv2DLayer C C kH kW
  /-- Inner `C → C` same-padding convolution $\mathbf{K}_2$. -/
  conv2 : Conv2DLayer C C kH kW
  /-- Channelwise 2D batch normalization parameters $N$. -/
  norm : BatchNorm2DParams C
  /-- Elementwise scalar nonlinearity $\sigma$. -/
  act : ℝ → ℝ

namespace ConvResNetBlock2D

/-- Evaluate a 2D convolutional ResNet residual block on a feature map `x` of size `H × W × C`
whenever `1 ≤ kH` and `1 ≤ kW`. -/
noncomputable def eval {C kH kW H W : ℕ} (blk : ConvResNetBlock2D C kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) (x : Fin H → Fin W → Fin C → ℝ) :
    Fin H → Fin W → Fin C → ℝ :=
  x - blk.stepSize • blk.conv1.sameEvalSquare hkH hkW
    (fun r s c ↦ blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c))

lemma eval_def {C kH kW H W : ℕ} (blk : ConvResNetBlock2D C kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) (x : Fin H → Fin W → Fin C → ℝ) :
    blk.eval hkH hkW x =
      x - blk.stepSize • blk.conv1.sameEvalSquare hkH hkW
        (fun r s c ↦
          blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c)) := by
  rw [eval]

@[simp, grind =]
lemma eval_apply {C kH kW H W : ℕ} (blk : ConvResNetBlock2D C kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) (x : Fin H → Fin W → Fin C → ℝ)
    (r : Fin H) (s : Fin W) (c : Fin C) :
    blk.eval hkH hkW x r s c =
      x r s c - blk.stepSize *
        blk.conv1.sameEvalSquare hkH hkW
          (fun r' s' c' ↦
            blk.act
              (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r' s' c'))
          r s c := by
  rw [eval_def]; rfl

/-- At step size `h = 0`, the convolutional ResNet block reduces to the identity map. -/
theorem eval_zero_stepSize {C kH kW H W : ℕ} (blk : ConvResNetBlock2D C kH kW)
    (hz : blk.stepSize = 0) (hkH : 1 ≤ kH) (hkW : 1 ≤ kW)
    (x : Fin H → Fin W → Fin C → ℝ) :
    blk.eval hkH hkW x = x := by
  ext r s c
  simp [eval_apply, hz]

/-- If `blk.act` is `ContDiff ℝ n`, then `blk.eval` is `ContDiff ℝ n` on feature-map space. -/
theorem contDiff_eval {C kH kW H W : ℕ} (blk : ConvResNetBlock2D C kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) {n : WithTop ℕ∞} (hact : ContDiff ℝ n blk.act) :
    ContDiff ℝ n (blk.eval (H := H) (W := W) hkH hkW) := by
  have hinner : ContDiff ℝ n fun x : Fin H → Fin W → Fin C → ℝ ↦
      fun r s c ↦
        blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c) := by
    refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
    exact hact.comp ((contDiff_featureMapCoord r s c).comp
      ((contDiff_featureBatchNorm2D blk.norm).comp (blk.conv2.contDiff_sameEvalSquare hkH hkW)))
  have houter : ContDiff ℝ n fun x : Fin H → Fin W → Fin C → ℝ ↦
      blk.stepSize • blk.conv1.sameEvalSquare hkH hkW
        (fun r s c ↦
          blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c)) := by
    have h0 : ContDiff ℝ n
        ((fun _ : Fin H → Fin W → Fin C → ℝ ↦ blk.stepSize) •
          (blk.conv1.sameEvalSquare (H := H) (W := W) hkH hkW ∘ fun x r s c ↦
            blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c))) :=
      (contDiff_const (c := blk.stepSize)).smul
        ((blk.conv1.contDiff_sameEvalSquare hkH hkW).comp hinner)
    exact h0
  have hfun : blk.eval (H := H) (W := W) hkH hkW = fun x ↦
      x - blk.stepSize • blk.conv1.sameEvalSquare hkH hkW
        (fun r s c ↦
          blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c)) := by
    ext x r s c; rw [eval_apply]; rfl
  rw [hfun]
  exact contDiff_id.sub houter

/-- If `blk.act` is continuous, then `blk.eval` is continuous on feature-map space. -/
theorem continuous_eval {C kH kW H W : ℕ} (blk : ConvResNetBlock2D C kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) (hact : Continuous blk.act) :
    Continuous (blk.eval (H := H) (W := W) hkH hkW) := by
  have hinner : Continuous fun x : Fin H → Fin W → Fin C → ℝ ↦
      fun r s c ↦
        blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c) :=
    continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_pi fun c ↦
      hact.comp ((continuous_apply c).comp ((continuous_apply s).comp ((continuous_apply r).comp
        ((continuous_featureBatchNorm2D blk.norm).comp
          (blk.conv2.continuous_sameEvalSquare hkH hkW)))))
  have houter : Continuous fun x : Fin H → Fin W → Fin C → ℝ ↦
      blk.stepSize • blk.conv1.sameEvalSquare hkH hkW
        (fun r s c ↦
          blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c)) := by
    have h0 : Continuous
        ((fun _ : Fin H → Fin W → Fin C → ℝ ↦ blk.stepSize) •
          (blk.conv1.sameEvalSquare (H := H) (W := W) hkH hkW ∘ fun x r s c ↦
            blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c))) :=
      (continuous_const (y := blk.stepSize)).smul
        ((blk.conv1.continuous_sameEvalSquare hkH hkW).comp hinner)
    exact h0
  have hfun : blk.eval (H := H) (W := W) hkH hkW = fun x ↦
      x - blk.stepSize • blk.conv1.sameEvalSquare hkH hkW
        (fun r s c ↦
          blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) r s c)) := by
    ext x r s c; rw [eval_apply]; rfl
  rw [hfun]
  exact continuous_id.sub houter

/-- Global Euclidean Lipschitz stability bound for `ConvResNetBlock2D.eval`: when `blk.act` is
`K_act`-Lipschitz,
`‖blk.eval x - blk.eval y‖₂ ≤ (1 + |h| * L₁ * K_act * L_N * L₂) * ‖x - y‖₂`,
where `Lᵢ = √(kH * kW * ‖Kᵢ‖_F^2)` and `L_N = batchNorm2DLipBound blk.norm`. -/
theorem norm_eval_sub_euclid_le {C kH kW H W : ℕ} (blk : ConvResNetBlock2D C kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) {K_act : ℝ≥0} (hact : LipschitzWith K_act blk.act)
    (x y : Fin H → Fin W → Fin C → ℝ) :
    ‖featureMapEuclidEquiv H W C (blk.eval hkH hkW x - blk.eval hkH hkW y)‖ ≤
      (1 + |blk.stepSize| *
          Real.sqrt ((kH * kW : ℕ) * conv2DKernelFrobNormSq blk.conv1) *
          (K_act : ℝ) * (batchNorm2DLipBound blk.norm : ℝ) *
          Real.sqrt ((kH * kW : ℕ) * conv2DKernelFrobNormSq blk.conv2)) *
        ‖featureMapEuclidEquiv H W C (x - y)‖ := by
  let L₁ := Real.sqrt ((kH * kW : ℕ) * conv2DKernelFrobNormSq blk.conv1)
  let L₂ := Real.sqrt ((kH * kW : ℕ) * conv2DKernelFrobNormSq blk.conv2)
  let L_N := (batchNorm2DLipBound blk.norm : ℝ)
  let g : (Fin H → Fin W → Fin C → ℝ) → (Fin H → Fin W → Fin C → ℝ) := fun z r s c ↦
    blk.act (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW z) r s c)
  have hact_norm :
      ‖featureMapEuclidEquiv H W C (g x - g y)‖ ≤
        (K_act : ℝ) *
          ‖featureMapEuclidEquiv H W C
            (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) -
              featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW y))‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K_act.coe_nonneg (norm_nonneg _))).mp ?_
    rw [mul_pow, norm_featureMapEuclidEquiv_sq, norm_featureMapEuclidEquiv_sq]
    refine sum3_le_mul_sum3 _ fun r s c ↦ ?_
    have hpt :
        |(g x - g y) r s c| ≤
          (K_act : ℝ) *
            |(featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) -
              featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW y)) r s c| := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, g] using hact.norm_sub_le _ _
    rw [← sq_abs ((g x - g y) r s c),
      ← sq_abs ((featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) -
        featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW y)) r s c), ← mul_pow]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg K_act.coe_nonneg (abs_nonneg _))).mpr hpt
  have hbn :
      ‖featureMapEuclidEquiv H W C
          (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) -
            featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW y))‖ ≤
        L_N *
          ‖featureMapEuclidEquiv H W C
            (blk.conv2.sameEvalSquare hkH hkW x - blk.conv2.sameEvalSquare hkH hkW y)‖ :=
    norm_featureBatchNorm2D_sub_euclid_le blk.norm _ _
  have hconv2 :
      ‖featureMapEuclidEquiv H W C
          (blk.conv2.sameEvalSquare hkH hkW x - blk.conv2.sameEvalSquare hkH hkW y)‖ ≤
        L₂ * ‖featureMapEuclidEquiv H W C (x - y)‖ :=
    blk.conv2.norm_sameEvalSquare_sub_euclid_le hkH hkW x y
  have hconv1 :
      ‖featureMapEuclidEquiv H W C
          (blk.conv1.sameEvalSquare hkH hkW (g x) - blk.conv1.sameEvalSquare hkH hkW (g y))‖ ≤
        L₁ * ‖featureMapEuclidEquiv H W C (g x - g y)‖ :=
    blk.conv1.norm_sameEvalSquare_sub_euclid_le hkH hkW (g x) (g y)
  have hres :
      blk.eval hkH hkW x - blk.eval hkH hkW y =
        (x - y) - blk.stepSize •
          (blk.conv1.sameEvalSquare hkH hkW (g x) - blk.conv1.sameEvalSquare hkH hkW (g y)) := by
    ext r s c
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eval_apply, g]
    ring
  rw [hres, map_sub, map_smul]
  have htri :
      ‖featureMapEuclidEquiv H W C (x - y) -
          blk.stepSize •
            featureMapEuclidEquiv H W C
              (blk.conv1.sameEvalSquare hkH hkW (g x) -
                blk.conv1.sameEvalSquare hkH hkW (g y))‖ ≤
        ‖featureMapEuclidEquiv H W C (x - y)‖ +
          |blk.stepSize| *
            ‖featureMapEuclidEquiv H W C
              (blk.conv1.sameEvalSquare hkH hkW (g x) -
                blk.conv1.sameEvalSquare hkH hkW (g y))‖ := by
    calc
      _ ≤ ‖featureMapEuclidEquiv H W C (x - y)‖ +
            ‖blk.stepSize •
              featureMapEuclidEquiv H W C
                (blk.conv1.sameEvalSquare hkH hkW (g x) -
                  blk.conv1.sameEvalSquare hkH hkW (g y))‖ := norm_sub_le _ _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]
  have hchain :
      |blk.stepSize| *
          ‖featureMapEuclidEquiv H W C
            (blk.conv1.sameEvalSquare hkH hkW (g x) -
              blk.conv1.sameEvalSquare hkH hkW (g y))‖ ≤
        |blk.stepSize| * L₁ * (K_act : ℝ) * L_N * L₂ * ‖featureMapEuclidEquiv H W C (x - y)‖ := by
    calc
      |blk.stepSize| *
          ‖featureMapEuclidEquiv H W C
            (blk.conv1.sameEvalSquare hkH hkW (g x) -
              blk.conv1.sameEvalSquare hkH hkW (g y))‖
          ≤ |blk.stepSize| * (L₁ * ‖featureMapEuclidEquiv H W C (g x - g y)‖) := by
              gcongr
      _ ≤ |blk.stepSize| *
            (L₁ * ((K_act : ℝ) *
              ‖featureMapEuclidEquiv H W C
                (featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW x) -
                  featureBatchNorm2D blk.norm (blk.conv2.sameEvalSquare hkH hkW y))‖)) := by
              gcongr
      _ ≤ |blk.stepSize| *
            (L₁ * ((K_act : ℝ) *
              (L_N *
                ‖featureMapEuclidEquiv H W C
                  (blk.conv2.sameEvalSquare hkH hkW x -
                    blk.conv2.sameEvalSquare hkH hkW y)‖))) := by
              gcongr
      _ ≤ |blk.stepSize| *
            (L₁ * ((K_act : ℝ) * (L_N * (L₂ * ‖featureMapEuclidEquiv H W C (x - y)‖)))) := by
              gcongr
      _ = _ := by ring
  linarith

end ConvResNetBlock2D

/-! ### 5. Concrete Pooling, Upsampling, and ResNet Stability Witnesses -/

private def constMap2x2 : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1

private def checkerMap2x2 : Fin 2 → Fin 2 → Fin 1 → ℝ :=
  fun r s _ ↦ if (r.val + s.val) % 2 = 0 then 1 else -1

/-- Concrete positive and negative non-vacuity witness for `avgPool2x2` and `upsample2x2` on
`2 × 2 × 1` feature maps: constant inputs achieve exact equality in the `(1 / 2)` Euclidean
contraction bound (`‖avgPool2x2 x‖₂ = (1 / 2) * ‖x‖₂ = 1`), checkerboard inputs are annihilated
to zero while having norm `2`, and `avgPool2x2 (upsample2x2 (avgPool2x2 const)) = avgPool2x2 const`
while `upsample2x2` scales norms by `2`. -/
private theorem exists_avgPool2x2_upsample2x2_witness :
    ∃ (x_const x_osc : Fin 2 → Fin 2 → Fin 1 → ℝ),
      ‖featureMapEuclidEquiv 1 1 1 (avgPool2x2 x_const)‖ =
        (1 / 2 : ℝ) * ‖featureMapEuclidEquiv 2 2 1 x_const‖ ∧
      ‖featureMapEuclidEquiv 2 2 1 x_osc‖ = 2 ∧
      avgPool2x2 (H := 1) (W := 1) (C := 1) x_osc = 0 ∧
      ‖featureMapEuclidEquiv 1 1 1 (avgPool2x2 x_osc)‖ <
        (1 / 2 : ℝ) * ‖featureMapEuclidEquiv 2 2 1 x_osc‖ ∧
      avgPool2x2 (upsample2x2 (avgPool2x2 (H := 1) (W := 1) (C := 1) x_const)) =
        avgPool2x2 x_const ∧
      ‖featureMapEuclidEquiv 2 2 1
          (upsample2x2 (avgPool2x2 (H := 1) (W := 1) (C := 1) x_const))‖ =
        2 * ‖featureMapEuclidEquiv 1 1 1 (avgPool2x2 x_const)‖ := by
  refine ⟨constMap2x2, checkerMap2x2, ?_, ?_, ?_, ?_,
    avgPool2x2_upsample2x2 (avgPool2x2 (H := 1) (W := 1) (C := 1) constMap2x2),
    norm_upsample2x2_euclid (avgPool2x2 (H := 1) (W := 1) (C := 1) constMap2x2)⟩
  · have hpool : ‖featureMapEuclidEquiv 1 1 1 (avgPool2x2 constMap2x2)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_featureMapEuclidEquiv_sq]
      simp [avgPool2x2_apply, constMap2x2]; norm_num
    have hconst : ‖featureMapEuclidEquiv 2 2 1 constMap2x2‖ = 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [norm_featureMapEuclidEquiv_sq]
      simp [constMap2x2]; norm_num
    rw [hpool, hconst]; norm_num
  · refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_featureMapEuclidEquiv_sq]
    simp [checkerMap2x2]; norm_num
  · ext r s c
    fin_cases r; fin_cases s; fin_cases c
    simp [avgPool2x2_apply, checkerMap2x2]
  · have hosc : ‖featureMapEuclidEquiv 2 2 1 checkerMap2x2‖ = 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [norm_featureMapEuclidEquiv_sq]
      simp [checkerMap2x2]; norm_num
    have hpool0 : ‖featureMapEuclidEquiv 1 1 1 (avgPool2x2 checkerMap2x2)‖ = 0 := by
      refine (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp ?_
      rw [norm_featureMapEuclidEquiv_sq]
      simp [avgPool2x2_apply, checkerMap2x2]
    rw [hosc, hpool0]; norm_num

private def idConv1x1 : Conv2DLayer 1 1 1 1 :=
  { kernel := fun _ _ _ _ ↦ 1, bias := fun _ ↦ 0 }

private def unitBN1 : BatchNorm2DParams 1 :=
  { mean := fun _ ↦ 0, var := fun _ ↦ 0, scale := fun _ ↦ 1, shift := fun _ ↦ 0, eps := 1 }

private noncomputable def swishResNetWitnessBlk : ConvResNetBlock2D 1 1 1 :=
  { stepSize := 1 / 2, conv1 := idConv1x1, conv2 := idConv1x1, norm := unitBN1, act := swish }

/-- Concrete non-vacuity witness for `ConvResNetBlock2D` with `swish` activation:
a nontrivial `1 × 1` single-channel ResNet block with step size `1 / 2` satisfies the global
Euclidean Lipschitz stability bound (`≤ (1 + (1 / 2) * 1 * (6 / 5) * 1 * 1) * ‖x - y‖₂`),
differs strictly from the identity map (`eval x₀ ≠ x₀` for `x₀ ≡ 1`), and collapses to the
identity when `stepSize = 0`. -/
private theorem exists_convResNetBlock2D_swish_witness :
    ∃ (blk : ConvResNetBlock2D 1 1 1) (x₀ : Fin 1 → Fin 1 → Fin 1 → ℝ),
      blk.stepSize ≠ 0 ∧
      blk.eval (by decide) (by decide) x₀ ≠ x₀ ∧
      (∀ x y : Fin 1 → Fin 1 → Fin 1 → ℝ,
        ‖featureMapEuclidEquiv 1 1 1
            (blk.eval (by decide) (by decide) x - blk.eval (by decide) (by decide) y)‖ ≤
          (1 + (1 / 2 : ℝ) * (6 / 5 : ℝ)) * ‖featureMapEuclidEquiv 1 1 1 (x - y)‖) := by
  refine ⟨swishResNetWitnessBlk, (fun _ _ _ ↦ 1), by norm_num [swishResNetWitnessBlk], ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrFun heq 0) 0) 0
    simp only [ConvResNetBlock2D.eval_apply, swishResNetWitnessBlk, idConv1x1, unitBN1,
      Conv2DLayer.sameEvalSquare_apply, Conv2DLayer.sameEval_apply, Conv2DLayer.validEval_apply,
      featureBatchNorm2D_apply, zeroPad2D_apply, Fin.sum_univ_one] at h0
    have hpos : 0 < swish 1 := (swish_pos_iff 1).mpr zero_lt_one
    norm_num at h0
    linarith
  · intro x y
    have hlip := swishResNetWitnessBlk.norm_eval_sub_euclid_le (by decide) (by decide)
      lipschitzWith_swish x y
    have hnorm1 : conv2DKernelFrobNormSq idConv1x1 = 1 := by
      simp [conv2DKernelFrobNormSq_def, idConv1x1]
    have hbn : (batchNorm2DLipBound unitBN1 : ℝ) = 1 := by
      rw [batchNorm2DLipBound]
      let f : Fin 1 → ℝ≥0 := fun c ↦
        ⟨|unitBN1.scale c| / Real.sqrt (unitBN1.var c + unitBN1.eps), by positivity⟩
      have hf0 : (f 0 : ℝ) = 1 := by
        change |unitBN1.scale 0| / Real.sqrt (unitBN1.var 0 + unitBN1.eps) = 1
        simp [unitBN1]
      have hsup : Finset.univ.sup f = 1 := by
        refine le_antisymm (Finset.sup_le fun c _ ↦ ?_) ?_
        · rw [Subsingleton.elim c 0]
          exact NNReal.coe_le_coe.mp (by rw [hf0]; norm_num)
        · have h0 : f 0 ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ (0 : Fin 1))
          have h1 : (1 : ℝ≥0) = f 0 := NNReal.coe_injective (by rw [hf0]; norm_num)
          exact h1 ▸ h0
      exact_mod_cast hsup
    have hcoeff :
        1 + |swishResNetWitnessBlk.stepSize| *
            Real.sqrt (((1 * 1 : ℕ) : ℝ) * conv2DKernelFrobNormSq swishResNetWitnessBlk.conv1) *
            ((6 / 5 : ℝ≥0) : ℝ) * (batchNorm2DLipBound swishResNetWitnessBlk.norm : ℝ) *
            Real.sqrt (((1 * 1 : ℕ) : ℝ) * conv2DKernelFrobNormSq swishResNetWitnessBlk.conv2) =
          1 + (1 / 2 : ℝ) * (6 / 5 : ℝ) := by
      simp [swishResNetWitnessBlk, hnorm1, hbn]
    rw [hcoeff] at hlip
    exact hlip

end ConvLipschitzAndResNet

end PaperLib.NeuralNetwork

end
