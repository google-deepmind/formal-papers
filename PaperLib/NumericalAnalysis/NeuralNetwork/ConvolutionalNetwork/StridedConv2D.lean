module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.FeatureTensor

/-!
# Strided Multi-Channel 2D Convolutional Layers and Block-Toeplitz Affine Embeddings

This module defines strided, zero-padded multi-channel two-dimensional convolutional layers
(`PaperLib.NeuralNetwork.StridedConv2DLayer`), proves their algebraic, geometric, and topological
properties, constructs exact block-Toeplitz flattened `AffineLayer` realizations
(`PaperLib.NeuralNetwork.StridedConv2DLayer.toAffineLayer`) with weight-sharing parameter bounds,
and establishes exact bidirectional bridges to `PaperLib.NeuralNetwork.Conv2DLayer`:

1. **Strided 2D convolutional layers**: `PaperLib.NeuralNetwork.StridedConv2DLayer`,
   `PaperLib.NeuralNetwork.StridedConv2DLayer.paramCount`,
   `PaperLib.NeuralNetwork.StridedConv2DLayer.eval`, zero-bias linearity
   (`eval_zero_of_bias_zero`, `eval_add_of_bias_zero`, `eval_smul_of_bias_zero`), continuity
   (`continuous_eval`), interior shift equivariance at unit stride (`eval_shiftFeature2D_apply`,
   `eval_shiftFeature2D_eq`), and exact interior response on spatially constant fields
   (`eval_constFeature2D_of_inBounds`, `eval_constFeature2D_eq_zero_of_sum_zero`,
   `eval_constFeature2D_unit_stride`).
2. **Block-Toeplitz affine embedding**:
   `PaperLib.NeuralNetwork.StridedConv2DLayer.toAffineLayer`, exact realization identity
   `PaperLib.NeuralNetwork.StridedConv2DLayer.toAffineLayer_eval`, and weight-sharing parameter
   bounds `paramCount_le_toAffineLayer` / `paramCount_lt_toAffineLayer`.
3. **Bridges to `PaperLib.NeuralNetwork.Conv2DLayer`**:
   `PaperLib.NeuralNetwork.Conv2DLayer.toStridedLayer`,
   `PaperLib.NeuralNetwork.StridedConv2DLayer.toConv2DLayer`, roundtrip and parameter-count
   preservation, and exact evaluation agreements
   `PaperLib.NeuralNetwork.Conv2DLayer.validEval_eq_stridedEval`,
   `PaperLib.NeuralNetwork.Conv2DLayer.paddedEval_eq_stridedEval`, and
   `PaperLib.NeuralNetwork.Conv2DLayer.sameEval_odd_eq_stridedEval`.

## Main definitions

- Strided 2D convolutional layers: `PaperLib.NeuralNetwork.StridedConv2DLayer`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.paramCount`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval`.
- Block-Toeplitz affine realization: `PaperLib.NeuralNetwork.StridedConv2DLayer.toAffineLayer`.
- Bidirectional bridges with `PaperLib.NeuralNetwork.Conv2DLayer`:
  `PaperLib.NeuralNetwork.Conv2DLayer.toStridedLayer`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.toConv2DLayer`.

## Main results

- Strided 2D convolutional layer properties:
  `PaperLib.NeuralNetwork.StridedConv2DLayer.continuous_eval`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval_zero_of_bias_zero`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval_add_of_bias_zero`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval_smul_of_bias_zero`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval_shiftFeature2D_apply`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval_shiftFeature2D_eq`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval_constFeature2D_of_inBounds`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval_constFeature2D_eq_zero_of_sum_zero`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.eval_constFeature2D_unit_stride`.
- Block-Toeplitz affine realization and weight-sharing bounds:
  `PaperLib.NeuralNetwork.StridedConv2DLayer.toAffineLayer_eval`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.paramCount_le_toAffineLayer`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.paramCount_lt_toAffineLayer`.
- Bidirectional bridges with `PaperLib.NeuralNetwork.Conv2DLayer`:
  `PaperLib.NeuralNetwork.Conv2DLayer.toConv2DLayer_toStridedLayer`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.toStridedLayer_toConv2DLayer`,
  `PaperLib.NeuralNetwork.Conv2DLayer.paramCount_toStridedLayer`,
  `PaperLib.NeuralNetwork.StridedConv2DLayer.paramCount_toConv2DLayer`,
  `PaperLib.NeuralNetwork.Conv2DLayer.validEval_eq_stridedEval`,
  `PaperLib.NeuralNetwork.Conv2DLayer.paddedEval_eq_stridedEval`,
  `PaperLib.NeuralNetwork.Conv2DLayer.sameEval_odd_eq_stridedEval`.

## References

- S. G. Mallat, *A Wavelet Tour of Signal Processing*, Academic Press, San Diego, CA, 1999,
  `doi:10.1016/b978-0-12-466606-1.x5000-4`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
- D.-X. Zhou, *Universality of deep convolutional neural networks*, Appl. Comput. Harmon. Anal.
  **48** (2019), 787–794, `doi:10.1016/j.acha.2019.06.004`.
- C. F. Higham and D. J. Higham, *Deep Learning: An Introduction for Applied Mathematicians*,
  SIAM Review (2019), `doi:10.1137/18m1165748`.
* Ali Vaziri, Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*,
  arXiv:2410.09663 (2024) (source licensed under CC BY 4.0).
-/

public section

section
open NeuralNetwork

namespace PaperLib.NeuralNetwork

/-! ### Strided Two-Dimensional Multi-Channel Convolutional Layers -/

section StridedLayers

/-- A strided two-dimensional multi-channel convolutional layer mapping input feature tensors
of shape `(inCh, inH, inW)` to output feature tensors of shape `(outCh, outH, outW)` with kernel
size `(kH, kW)`, symmetric zero-padding `(padH, padW)`, and stride `(strideH, strideW)`. -/
@[ext]
structure StridedConv2DLayer
    (inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ) where
  /-- Four-way filter weight tensor `K ∈ ℝ^{outCh × inCh × kH × kW}`. -/
  weight : Fin outCh → Fin inCh → Matrix (Fin kH) (Fin kW) ℝ
  /-- Per-output-channel bias vector `b ∈ ℝ^{outCh}`. -/
  bias : Fin outCh → ℝ

namespace StridedConv2DLayer

section General
variable {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}

/-- Number of trainable scalar parameters `outCh * (inCh * kH * kW + 1)` in a
`StridedConv2DLayer`. -/
def paramCount :
    StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW → ℕ
  | _ => outCh * (inCh * kH * kW + 1)

@[simp, grind =]
lemma paramCount_eq
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    L.paramCount = outCh * (inCh * kH * kW + 1) := by rfl

/-- Multi-channel two-dimensional strided cross-correlation evaluation with integer-indexed
zero-padding and bias. -/
def eval (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    Fin outCh → Matrix (Fin outH) (Fin outW) ℝ :=
  fun o ↦ Matrix.of fun i j ↦
    (∑ c : Fin inCh, ∑ u : Fin kH, ∑ v : Fin kW,
      L.weight o c u v *
        intZeroPad2D (x c) ((strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ))
          ((strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ))) + L.bias o

lemma eval_def
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    L.eval x = fun o ↦ Matrix.of fun i j ↦
      (∑ c : Fin inCh, ∑ u : Fin kH, ∑ v : Fin kW,
        L.weight o c u v *
          intZeroPad2D (x c) ((strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ))
            ((strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ))) + L.bias o := by rfl

@[simp, grind =]
lemma eval_apply
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ)
    (o : Fin outCh) (i : Fin outH) (j : Fin outW) :
    L.eval x o i j =
      (∑ c : Fin inCh, ∑ u : Fin kH, ∑ v : Fin kW,
        L.weight o c u v *
          intZeroPad2D (x c) ((strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ))
            ((strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ))) + L.bias o := by rfl

/-- When `L.bias = 0`, `L.eval` maps the zero feature tensor to `0`. -/
theorem eval_zero_of_bias_zero
    {L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW}
    (hb : L.bias = 0) :
    L.eval 0 = 0 := by
  ext o i j; simp [hb]

/-- When `L.bias = 0`, `L.eval` is additive on multi-channel 2D feature tensors. -/
theorem eval_add_of_bias_zero
    {L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW}
    (hb : L.bias = 0) (x y : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    L.eval (x + y) = L.eval x + L.eval y := by
  ext o i j
  simp only [eval_apply, hb, Pi.zero_apply, add_zero, Pi.add_apply, intZeroPad2D_add, mul_add,
    Finset.sum_add_distrib, Matrix.add_apply]

/-- When `L.bias = 0`, `L.eval` is homogeneous under real scalar multiplication. -/
theorem eval_smul_of_bias_zero
    {L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW}
    (hb : L.bias = 0) (a : ℝ) (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    L.eval (a • x) = a • L.eval x := by
  ext o i j
  simp only [eval_apply, hb, Pi.zero_apply, add_zero, Pi.smul_apply, intZeroPad2D_smul,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Every strided two-dimensional convolutional layer defines a continuous map between
multi-channel feature spaces. -/
theorem continuous_eval
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    Continuous L.eval := by
  refine continuous_pi fun o ↦ continuous_matrix fun i j ↦ ?_
  change Continuous fun x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ ↦
    (∑ c : Fin inCh, ∑ u : Fin kH, ∑ v : Fin kW,
      L.weight o c u v *
        intZeroPad2D (x c) ((strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ))
          ((strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ))) + L.bias o
  refine (continuous_finsetSum _ fun c _ ↦
    continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦ ?_).add continuous_const
  exact continuous_const.mul ((continuous_intZeroPad2D _ _).comp (continuous_apply c))

/-- Exact interior response on spatially constant feature tensors: at any output node `(i, j)`
whose receptive field lies inside `[0, inH) × [0, inW)`, `L.eval (constFeature2D inH inW val)`
equals `(∑ c, val c * ∑ u, ∑ v, L.weight o c u v) + L.bias o`. -/
theorem eval_constFeature2D_of_inBounds
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (val : Fin inCh → ℝ) (o : Fin outCh) {i : Fin outH} {j : Fin outW}
    (hi : ∀ u : Fin kH,
      0 ≤ (strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ) ∧
      (strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ) < (inH : ℤ))
    (hj : ∀ v : Fin kW,
      0 ≤ (strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ) ∧
      (strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ) < (inW : ℤ)) :
    L.eval (constFeature2D inH inW val) o i j =
      (∑ c : Fin inCh, val c * ∑ u : Fin kH, ∑ v : Fin kW, L.weight o c u v) + L.bias o := by
  rw [eval_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases hi u with ⟨hu₀, hu₁⟩
  rcases hj v with ⟨hv₀, hv₁⟩
  rw [intZeroPad2D_of_inBounds _ hu₀ hu₁ hv₀ hv₁, constFeature2D_apply, mul_comm]

/-- Zero-sum differential stencils with zero channel bias annihilate spatially constant feature
tensors at every interior output node. -/
theorem eval_constFeature2D_eq_zero_of_sum_zero
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (val : Fin inCh → ℝ) {o : Fin outCh} {i : Fin outH} {j : Fin outW}
    (hsum : ∀ c : Fin inCh, (∑ u : Fin kH, ∑ v : Fin kW, L.weight o c u v) = 0)
    (hbias : L.bias o = 0)
    (hi : ∀ u : Fin kH,
      0 ≤ (strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ) ∧
      (strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ) < (inH : ℤ))
    (hj : ∀ v : Fin kW,
      0 ≤ (strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ) ∧
      (strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ) < (inW : ℤ)) :
    L.eval (constFeature2D inH inW val) o i j = 0 := by
  rw [L.eval_constFeature2D_of_inBounds val o hi hj, hbias]
  simp [hsum]

end General

/-- Pointwise interior shift equivariance at unit stride (`strideH = 1`, `strideW = 1`): if every
nonzero pixel `(i₀, j₀)` of `x` stays in `[0, inH) × [0, inW)` when shifted by `(δr, δc)`, then
evaluating `L` on `shiftFeature2D δr δc x` at `(i', j') = (i + δr, j + δc)` equals `L.eval x` at
`(i, j)`. -/
theorem eval_shiftFeature2D_apply {inCh outCh inH inW kH kW padH padW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW 1 1 outH outW)
    {δr δc : ℤ} {x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ}
    (hsupp : ∀ (c : Fin inCh) (i₀ : Fin inH) (j₀ : Fin inW), x c i₀ j₀ ≠ 0 →
      0 ≤ (i₀.val : ℤ) + δr ∧ (i₀.val : ℤ) + δr < (inH : ℤ) ∧
      0 ≤ (j₀.val : ℤ) + δc ∧ (j₀.val : ℤ) + δc < (inW : ℤ))
    (o : Fin outCh) {i i' : Fin outH} {j j' : Fin outW}
    (hi : (i'.val : ℤ) = (i.val : ℤ) + δr) (hj : (j'.val : ℤ) = (j.val : ℤ) + δc) :
    L.eval (shiftFeature2D δr δc x) o i' j' = L.eval x o i j := by
  simp only [eval_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [intZeroPad2D_shiftFeature2D hsupp]
  congr 2 <;> omega

/-- Global operator shift equivariance at unit stride: when `outH = inH = H`, `outW = inW = W`,
`L.bias = 0`, and `x` is supported away from both the `(δr, δc)` shift boundary and the kernel
receptive-field boundary, `L.eval` commutes globally with `shiftFeature2D δr δc`. -/
theorem eval_shiftFeature2D_eq {inCh outCh H W kH kW padH padW : ℕ}
    {L : StridedConv2DLayer inCh outCh H W kH kW padH padW 1 1 H W}
    (hb : L.bias = 0) {δr δc : ℤ} {x : Fin inCh → Matrix (Fin H) (Fin W) ℝ}
    (hsupp : ∀ (c : Fin inCh) (i₀ : Fin H) (j₀ : Fin W), x c i₀ j₀ ≠ 0 →
      0 ≤ (i₀.val : ℤ) + δr ∧ (i₀.val : ℤ) + δr < (H : ℤ) ∧
      0 ≤ (j₀.val : ℤ) + δc ∧ (j₀.val : ℤ) + δc < (W : ℤ))
    (hmargin : ∀ (c : Fin inCh) (i₀ : Fin H) (j₀ : Fin W), x c i₀ j₀ ≠ 0 →
      ∀ (u : Fin kH) (v : Fin kW),
        0 ≤ (i₀.val : ℤ) + (padH : ℤ) - (u.val : ℤ) ∧
        (i₀.val : ℤ) + (padH : ℤ) - (u.val : ℤ) < (H : ℤ) ∧
        0 ≤ (j₀.val : ℤ) + (padW : ℤ) - (v.val : ℤ) ∧
        (j₀.val : ℤ) + (padW : ℤ) - (v.val : ℤ) < (W : ℤ)) :
    L.eval (shiftFeature2D δr δc x) = shiftFeature2D δr δc (L.eval x) := by
  ext o i' j'
  by_cases hin : 0 ≤ (i'.val : ℤ) - δr ∧ (i'.val : ℤ) - δr < (H : ℤ) ∧
      0 ≤ (j'.val : ℤ) - δc ∧ (j'.val : ℤ) - δc < (W : ℤ)
  · rcases hin with ⟨hr₀, hr₁, hs₀, hs₁⟩
    rw [shiftFeature2D_apply, intZeroPad2D_of_inBounds _ hr₀ hr₁ hs₀ hs₁]
    exact L.eval_shiftFeature2D_apply hsupp o (by dsimp only; omega) (by dsimp only; omega)
  · rw [shiftFeature2D_apply, intZeroPad2D_of_outOfBounds _ hin, eval_apply, hb, Pi.zero_apply,
      add_zero]
    refine Finset.sum_eq_zero fun c _ ↦
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [intZeroPad2D_shiftFeature2D hsupp]
    simp only [Nat.cast_one, one_mul]
    set R := (i'.val : ℤ) + (u.val : ℤ) - (padH : ℤ) - δr
    set S := (j'.val : ℤ) + (v.val : ℤ) - (padW : ℤ) - δc
    suffices hz : intZeroPad2D (x c) R S = 0 by rw [hz, mul_zero]
    by_cases hRS : 0 ≤ R ∧ R < (H : ℤ) ∧ 0 ≤ S ∧ S < (W : ℤ)
    · rcases hRS with ⟨hR₀, hR₁, hS₀, hS₁⟩
      rw [intZeroPad2D_of_inBounds _ hR₀ hR₁ hS₀ hS₁]
      by_contra hnz
      have hm := hmargin c ⟨R.toNat, by omega⟩ ⟨S.toNat, by omega⟩ hnz u v
      dsimp only at hm
      exact hin ⟨by omega, by omega, by omega, by omega⟩
    · exact intZeroPad2D_of_outOfBounds _ hRS

/-- Unit-stride specialization of `eval_constFeature2D_of_inBounds` at interior nodes satisfying
`padH ≤ i.val`, `i.val + kH ≤ inH + padH`, `padW ≤ j.val`, and `j.val + kW ≤ inW + padW`. -/
theorem eval_constFeature2D_unit_stride {inCh outCh inH inW kH kW padH padW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW 1 1 outH outW)
    (val : Fin inCh → ℝ) (o : Fin outCh) {i : Fin outH} {j : Fin outW}
    (hi₀ : padH ≤ i.val) (hi₁ : i.val + kH ≤ inH + padH)
    (hj₀ : padW ≤ j.val) (hj₁ : j.val + kW ≤ inW + padW) :
    L.eval (constFeature2D inH inW val) o i j =
      (∑ c : Fin inCh, val c * ∑ u : Fin kH, ∑ v : Fin kW, L.weight o c u v) + L.bias o :=
  L.eval_constFeature2D_of_inBounds val o
    (fun u ↦ ⟨by have := u.isLt; omega, by have := u.isLt; omega⟩)
    (fun v ↦ ⟨by have := v.isLt; omega, by have := v.isLt; omega⟩)

/-! #### Block-Toeplitz Flattened `AffineLayer` Representation -/

private lemma sum_ite_eq_intZeroPad2D {H W : ℕ} (M : Matrix (Fin H) (Fin W) ℝ)
    (w : ℝ) (R S : ℤ) :
    (∑ r : Fin H, ∑ s : Fin W,
      if R = (r.val : ℤ) ∧ S = (s.val : ℤ) then w * M r s else 0) =
    w * intZeroPad2D M R S := by
  by_cases h : 0 ≤ R ∧ R < (H : ℤ) ∧ 0 ≤ S ∧ S < (W : ℤ)
  · rcases h with ⟨hR₀, hR₁, hS₀, hS₁⟩
    set r₀ : Fin H := ⟨R.toNat, by omega⟩
    set s₀ : Fin W := ⟨S.toNat, by omega⟩
    have hr₀_val : (r₀.val : ℤ) = R := Int.toNat_of_nonneg hR₀
    have hs₀_val : (s₀.val : ℤ) = S := Int.toNat_of_nonneg hS₀
    rw [intZeroPad2D_of_inBounds M hR₀ hR₁ hS₀ hS₁,
      Fintype.sum_eq_single r₀ (fun r hr ↦ Finset.sum_eq_zero fun s _ ↦
        ite_eq_right fun ⟨hR, _⟩ ↦ hr (Fin.ext (Int.ofNat.inj (hr₀_val.trans hR).symm))),
      Fintype.sum_eq_single s₀ (fun s hs ↦
        ite_eq_right fun ⟨_, hS⟩ ↦ hs (Fin.ext (Int.ofNat.inj (hs₀_val.trans hS).symm))),
      ite_eq_left ⟨hr₀_val.symm, hs₀_val.symm⟩]
  · rw [intZeroPad2D_of_outOfBounds M h, mul_zero]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    exact ite_eq_right fun ⟨hR, hS⟩ ↦
      h ⟨hR ▸ Int.natCast_nonneg _, hR ▸ Int.ofNat_lt.mpr r.isLt,
        hS ▸ Int.natCast_nonneg _, hS ▸ Int.ofNat_lt.mpr s.isLt⟩

section ToAffine
variable {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}

/-- Exact block-Toeplitz `AffineLayer (inCh * inH * inW) (outCh * outH * outW)` representing
`L` under row-major flattening `feature2DVectorEquiv`. -/
def toAffineLayer
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    AffineLayer (inCh * inH * inW) (outCh * outH * outW) where
  weight := Matrix.of fun p q ↦
    let outIdx := (feature2DIndexEquiv outCh outH outW).symm p
    let inIdx := (feature2DIndexEquiv inCh inH inW).symm q
    ∑ u : Fin kH, ∑ v : Fin kW,
      if (strideH : ℤ) * (outIdx.2.1.val : ℤ) + (u.val : ℤ) - (padH : ℤ) = (inIdx.2.1.val : ℤ) ∧
          (strideW : ℤ) * (outIdx.2.2.val : ℤ) + (v.val : ℤ) - (padW : ℤ) = (inIdx.2.2.val : ℤ) then
        L.weight outIdx.1 inIdx.1 u v
      else 0
  bias p := L.bias ((feature2DIndexEquiv outCh outH outW).symm p).1

lemma toAffineLayer_def
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    L.toAffineLayer =
      { weight := Matrix.of fun p q ↦
          let outIdx := (feature2DIndexEquiv outCh outH outW).symm p
          let inIdx := (feature2DIndexEquiv inCh inH inW).symm q
          ∑ u : Fin kH, ∑ v : Fin kW,
            if (strideH : ℤ) * (outIdx.2.1.val : ℤ) + (u.val : ℤ) - (padH : ℤ) =
                  (inIdx.2.1.val : ℤ) ∧
                (strideW : ℤ) * (outIdx.2.2.val : ℤ) + (v.val : ℤ) - (padW : ℤ) =
                  (inIdx.2.2.val : ℤ) then
              L.weight outIdx.1 inIdx.1 u v
            else 0
        bias := fun p ↦ L.bias ((feature2DIndexEquiv outCh outH outW).symm p).1 } := by rfl

/-- Evaluating `L.toAffineLayer` on `feature2DVectorEquiv inCh inH inW x` reproduces the
flattened output `feature2DVectorEquiv outCh outH outW (L.eval x)` identically. -/
@[simp, grind =]
theorem toAffineLayer_eval
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    L.toAffineLayer.eval (feature2DVectorEquiv inCh inH inW x) =
      feature2DVectorEquiv outCh outH outW (L.eval x) := by
  ext p
  obtain ⟨⟨o, i, j⟩, rfl⟩ := (feature2DIndexEquiv outCh outH outW).surjective p
  rw [feature2DVectorEquiv_indexEquiv, eval_apply, AffineLayer.eval_apply]
  simp only [toAffineLayer, Equiv.symm_apply_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct, ← (feature2DIndexEquiv inCh inH inW).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, feature2DVectorEquiv_indexEquiv]
  calc
    (∑ r : Fin inH, ∑ s : Fin inW,
        (∑ u : Fin kH, ∑ v : Fin kW,
          if (strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ) = (r.val : ℤ) ∧
              (strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ) = (s.val : ℤ) then
            L.weight o c u v
          else 0) * x c r s)
      = ∑ r : Fin inH, ∑ s : Fin inW, ∑ u : Fin kH, ∑ v : Fin kW,
          if (strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ) = (r.val : ℤ) ∧
              (strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ) = (s.val : ℤ) then
            L.weight o c u v * x c r s
          else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ u : Fin kH, ∑ v : Fin kW, ∑ r : Fin inH, ∑ s : Fin inW,
          if (strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ) = (r.val : ℤ) ∧
              (strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ) = (s.val : ℤ) then
            L.weight o c u v * x c r s
          else 0 := by
        exact (Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ ↦
            (Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm).trans Finset.sum_comm))
    _ = ∑ u : Fin kH, ∑ v : Fin kW,
          L.weight o c u v *
            intZeroPad2D (x c) ((strideH : ℤ) * (i.val : ℤ) + (u.val : ℤ) - (padH : ℤ))
              ((strideW : ℤ) * (j.val : ℤ) + (v.val : ℤ) - (padW : ℤ)) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        exact sum_ite_eq_intZeroPad2D (x c) (L.weight o c u v) _ _

/-- Weight-sharing parameter bound: whenever `kH * kW ≤ inH * inW` and `1 ≤ outH * outW`, a
strided 2D convolutional layer uses no more scalar parameters than its flattened
`AffineLayer`. -/
theorem paramCount_le_toAffineLayer
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (hk : kH * kW ≤ inH * inW) (hout : 1 ≤ outH * outW) :
    L.paramCount ≤ L.toAffineLayer.paramCount := by
  rw [paramCount_eq, AffineLayer.paramCount_eq]
  have h₁ : inCh * (kH * kW) + 1 ≤ inCh * (inH * inW) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left inCh hk) 1
  have h₂ : inCh * (inH * inW) + 1 ≤ (outH * outW) * (inCh * (inH * inW) + 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (inCh * (inH * inW) + 1) hout
  calc
    outCh * (inCh * kH * kW + 1)
      = outCh * (inCh * (kH * kW) + 1) := by rw [Nat.mul_assoc inCh kH kW]
    _ ≤ outCh * ((outH * outW) * (inCh * (inH * inW) + 1)) :=
      Nat.mul_le_mul_left outCh (h₁.trans h₂)
    _ = outCh * outH * outW * (inCh * inH * inW + 1) := by ring

/-- Strict weight-sharing parameter reduction: whenever `1 ≤ outCh`, `kH * kW ≤ inH * inW`, and
`1 < outH * outW`, a strided 2D convolutional layer uses strictly fewer parameters than its
flattened `AffineLayer`. -/
theorem paramCount_lt_toAffineLayer
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (hc : 1 ≤ outCh) (hk : kH * kW ≤ inH * inW) (hout : 1 < outH * outW) :
    L.paramCount < L.toAffineLayer.paramCount := by
  rw [paramCount_eq, AffineLayer.paramCount_eq]
  have h₁ : inCh * (kH * kW) + 1 ≤ inCh * (inH * inW) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left inCh hk) 1
  have h₂ : inCh * (inH * inW) + 1 < (outH * outW) * (inCh * (inH * inW) + 1) := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hout (Nat.succ_pos _)
  calc
    outCh * (inCh * kH * kW + 1)
      = outCh * (inCh * (kH * kW) + 1) := by rw [Nat.mul_assoc inCh kH kW]
    _ < outCh * ((outH * outW) * (inCh * (inH * inW) + 1)) :=
      Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h₁ h₂) hc
    _ = outCh * outH * outW * (inCh * inH * inW + 1) := by ring

end ToAffine

end StridedConv2DLayer

end StridedLayers

/-! ### Bridges Between `Conv2DLayer` and `StridedConv2DLayer` -/

section BasicLayerBridge

/-- Project a `StridedConv2DLayer` back to its underlying spatial-agnostic `Conv2DLayer`
by permuting the kernel index axes `(o, c, u, v) ↦ (o, u, v, c)`. -/
def StridedConv2DLayer.toConv2DLayer
    {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    Conv2DLayer inCh outCh kH kW where
  kernel o u v c := L.weight o c u v
  bias := L.bias

lemma StridedConv2DLayer.toConv2DLayer_def
    {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    L.toConv2DLayer =
      { kernel := fun o u v c ↦ L.weight o c u v
        bias := L.bias } := by rfl

@[simp, grind =]
lemma StridedConv2DLayer.toConv2DLayer_kernel
    {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (o : Fin outCh) (u : Fin kH) (v : Fin kW) (c : Fin inCh) :
    L.toConv2DLayer.kernel o u v c = L.weight o c u v := by rfl

@[simp, grind =]
lemma StridedConv2DLayer.toConv2DLayer_bias
    {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    L.toConv2DLayer.bias = L.bias := by rfl

/-- Promote a `Conv2DLayer` to a `StridedConv2DLayer` with explicit spatial dimensions, padding,
and strides by permuting the kernel index axes `(o, u, v, c) ↦ (o, c, u, v)`. -/
def Conv2DLayer.toStridedLayer {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (inH inW padH padW strideH strideW outH outW : ℕ) :
    StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW where
  weight o c := Matrix.of fun u v ↦ L.kernel o u v c
  bias := L.bias

lemma Conv2DLayer.toStridedLayer_def {inCh outCh kH kW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (inH inW padH padW strideH strideW outH outW : ℕ) :
    L.toStridedLayer inH inW padH padW strideH strideW outH outW =
      { weight := fun o c ↦ Matrix.of fun u v ↦ L.kernel o u v c
        bias := L.bias } := by rfl

@[simp, grind =]
lemma Conv2DLayer.toStridedLayer_weight {inCh outCh kH kW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (inH inW padH padW strideH strideW outH outW : ℕ)
    (o : Fin outCh) (c : Fin inCh) (u : Fin kH) (v : Fin kW) :
    (L.toStridedLayer inH inW padH padW strideH strideW outH outW).weight o c u v =
      L.kernel o u v c := by rfl

@[simp, grind =]
lemma Conv2DLayer.toStridedLayer_bias {inCh outCh kH kW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (inH inW padH padW strideH strideW outH outW : ℕ) :
    (L.toStridedLayer inH inW padH padW strideH strideW outH outW).bias = L.bias := by rfl

/-- Roundtrip identity: projecting `L.toStridedLayer ...` back to `Conv2DLayer` recovers `L`. -/
@[simp, grind =]
theorem Conv2DLayer.toConv2DLayer_toStridedLayer {inCh outCh kH kW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW)
    (inH inW padH padW strideH strideW outH outW : ℕ) :
    (L.toStridedLayer inH inW padH padW strideH strideW outH outW).toConv2DLayer = L := by
  ext o u v c <;> rfl

/-- `PaperLib.NeuralNetwork.Conv2DLayer.toStridedLayer` preserves the scalar parameter count
`paramCount`. -/
@[grind =]
theorem Conv2DLayer.paramCount_toStridedLayer {inCh outCh kH kW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW)
    (inH inW padH padW strideH strideW outH outW : ℕ) :
    (L.toStridedLayer inH inW padH padW strideH strideW outH outW).paramCount =
      L.paramCount := by
  rw [StridedConv2DLayer.paramCount_eq, Conv2DLayer.paramCount_eq]
  congr 1
  ring

/-- Valid-mode `Conv2DLayer.validEval` under pixel-major layout `feature2DPixelEquiv` agrees
identically with unpadded unit-stride `StridedConv2DLayer.eval`. -/
theorem Conv2DLayer.validEval_eq_stridedEval {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    L.validEval (feature2DPixelEquiv inCh inH inW x) =
      feature2DPixelEquiv outCh (validOutDim inH kH) (validOutDim inW kW)
        ((L.toStridedLayer inH inW 0 0 1 1
          (validOutDim inH kH) (validOutDim inW kW)).eval x) := by
  ext r s o
  rw [Conv2DLayer.validEval_apply, feature2DPixelEquiv_apply, StridedConv2DLayer.eval_apply,
    Conv2DLayer.toStridedLayer_bias]
  congr 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kh _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kw _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Conv2DLayer.toStridedLayer_weight, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero]
  have hr : r.val < inH + 1 - kH := by rw [← validOutDim_def]; exact r.isLt
  have hs : s.val < inW + 1 - kW := by rw [← validOutDim_def]; exact s.isLt
  have hkh := kh.isLt; have hkw := kw.isLt
  have hzin : 0 ≤ (r.val : ℤ) + (kh.val : ℤ) ∧ (r.val : ℤ) + (kh.val : ℤ) < (inH : ℤ) ∧
      0 ≤ (s.val : ℤ) + (kw.val : ℤ) ∧ (s.val : ℤ) + (kw.val : ℤ) < (inW : ℤ) := by omega
  rw [intZeroPad2D_of_inBounds (x c) hzin.1 hzin.2.1 hzin.2.2.1 hzin.2.2.2,
    feature2DPixelEquiv_apply]
  congr 2

/-- Symmetrically padded `Conv2DLayer.paddedEval` under `feature2DPixelEquiv` agrees identically
with unit-stride zero-padded `StridedConv2DLayer.eval`. -/
theorem Conv2DLayer.paddedEval_eq_stridedEval {inCh outCh kH kW padH padW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    L.paddedEval padH padW (feature2DPixelEquiv inCh inH inW x) =
      feature2DPixelEquiv outCh (validOutDim (inH + 2 * padH) kH)
        (validOutDim (inW + 2 * padW) kW)
        ((L.toStridedLayer inH inW padH padW 1 1
          (validOutDim (inH + 2 * padH) kH) (validOutDim (inW + 2 * padW) kW)).eval x) := by
  ext r s o
  rw [Conv2DLayer.paddedEval_apply, Conv2DLayer.validEval_apply, feature2DPixelEquiv_apply,
    StridedConv2DLayer.eval_apply, Conv2DLayer.toStridedLayer_bias]
  congr 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kh _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kw _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Conv2DLayer.toStridedLayer_weight, zeroPad2D_feature2DPixelEquiv]
  congr 2 <;> dsimp <;> ring

/-- Same-padding `Conv2DLayer.sameEval` for odd kernels `(2 * padH + 1) × (2 * padW + 1)` under
`feature2DPixelEquiv` agrees pointwise at every `(r, s) : Fin inH × Fin inW` with unit-stride
`StridedConv2DLayer.eval` at padding `(padH, padW)`. -/
theorem Conv2DLayer.sameEval_odd_eq_stridedEval {inCh outCh padH padW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh (2 * padH + 1) (2 * padW + 1))
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ)
    (r : Fin inH) (s : Fin inW) :
    L.sameEval (feature2DPixelEquiv inCh inH inW x)
        ⟨r.val, by simp⟩
        ⟨s.val, by simp⟩ =
      feature2DPixelEquiv outCh inH inW
        ((L.toStridedLayer inH inW padH padW 1 1 inH inW).eval x) r s := by
  ext o
  rw [Conv2DLayer.sameEval_apply, Conv2DLayer.validEval_apply, feature2DPixelEquiv_apply,
    StridedConv2DLayer.eval_apply, Conv2DLayer.toStridedLayer_bias]
  congr 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kh _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kw _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Conv2DLayer.toStridedLayer_weight, zeroPad2D_feature2DPixelEquiv,
    samePadBefore_two_mul_add_one, samePadBefore_two_mul_add_one]
  congr 2 <;> dsimp <;> ring

/-- Roundtrip identity: promoting `L.toConv2DLayer` with matching shape and padding parameters
recovers `L`. -/
@[simp, grind =]
theorem StridedConv2DLayer.toStridedLayer_toConv2DLayer
    {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    L.toConv2DLayer.toStridedLayer inH inW padH padW strideH strideW outH outW = L := by
  ext o c u v <;> rfl

/-- `StridedConv2DLayer.toConv2DLayer` preserves the scalar parameter count `paramCount`. -/
@[grind =]
theorem StridedConv2DLayer.paramCount_toConv2DLayer
    {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    L.toConv2DLayer.paramCount = L.paramCount := by
  rw [Conv2DLayer.paramCount_eq, StridedConv2DLayer.paramCount_eq]
  congr 1
  ring

end BasicLayerBridge

end PaperLib.NeuralNetwork

end
