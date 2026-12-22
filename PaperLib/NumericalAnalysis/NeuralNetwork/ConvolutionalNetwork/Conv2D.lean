module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.StridedConv2D

/-!
# Multi-Layer 2D Convolutional Neural Networks and Matrix-Pair Surrogates

This module builds inductively chained multi-layer two-dimensional convolutional networks on top
of `PaperLib.NeuralNetwork.StridedConv2DLayer`, embeds them faithfully into flattened feedforward
`NeuralNetwork.ANNChain` / `NeuralNetwork.ANN` architectures, defines channel-stacked
matrix-state and matrix-pair spatio-temporal surrogate evaluations, and establishes
finite-difference Laplacian stencil and weight-sharing separation benchmarks:

1. **Multi-layer 2D convolutional chains (`PaperLib.NeuralNetwork.Conv2DChain`)**: depth
   (`length`), hidden length (`hiddenLength`), total scalar parameter count (`paramCount`),
   activated forward realization (`realize`), continuity (`continuous_realize`), and exact
   flattening isomorphism `toANNChain` / `realize_toANNChain`.
2. **Bundled 2D convolutional networks (`PaperLib.NeuralNetwork.Conv2DNet`)**: bundled network
   wrapper with `length`, `paramCount`, `toANN`, `realize`, channel-stacked matrix realization
   `evalMatrix`, spatio-temporal state-control matrix-pair evaluation `evalMatrixPair`,
   row-stacking equivalence `evalMatrixPair_eq_fromRows`, and joint continuity
   `continuous_evalMatrixPair`.
3. **Finite-difference Laplacian and weight-sharing benchmarks**: `laplacianStencil2D` and
   `laplacianConv2DLayer` with exact interior five-point Laplacian realization, constant-field
   annihilation, second-order quadratic consistency, and the `benchmarkConv2DChain` parameter
   separation and nonlinearity witness.

## Main definitions

- Multi-layer 2D convolutional chains: `PaperLib.NeuralNetwork.Conv2DChain`,
  `PaperLib.NeuralNetwork.Conv2DChain.length`, `PaperLib.NeuralNetwork.Conv2DChain.hiddenLength`,
  `PaperLib.NeuralNetwork.Conv2DChain.paramCount`, `PaperLib.NeuralNetwork.Conv2DChain.realize`,
  `PaperLib.NeuralNetwork.Conv2DChain.toANNChain`.
- Bundled 2D convolutional networks and matrix-pair surrogates:
  `PaperLib.NeuralNetwork.Conv2DNet`, `PaperLib.NeuralNetwork.Conv2DNet.length`,
  `PaperLib.NeuralNetwork.Conv2DNet.paramCount`, `PaperLib.NeuralNetwork.Conv2DNet.toANN`,
  `PaperLib.NeuralNetwork.Conv2DNet.realize`, `PaperLib.NeuralNetwork.Conv2DNet.evalMatrix`,
  `PaperLib.NeuralNetwork.Conv2DNet.evalMatrixPair`.
- Finite-difference Laplacian and weight-sharing benchmark:
  `PaperLib.NeuralNetwork.laplacianStencil2D`, `PaperLib.NeuralNetwork.laplacianConv2DLayer`,
  `PaperLib.NeuralNetwork.benchmarkConv2DLayer`, `PaperLib.NeuralNetwork.benchmarkConv2DChain`.

## Main results

- Multi-layer 2D convolutional chains:
  `PaperLib.NeuralNetwork.Conv2DChain.one_le_length`,
  `PaperLib.NeuralNetwork.Conv2DChain.continuous_realize`,
  `PaperLib.NeuralNetwork.Conv2DChain.length_toANNChain`,
  `PaperLib.NeuralNetwork.Conv2DChain.hiddenLength_toANNChain`,
  `PaperLib.NeuralNetwork.Conv2DChain.realize_toANNChain`.
- Bundled 2D convolutional networks and matrix-pair surrogates:
  `PaperLib.NeuralNetwork.Conv2DNet.one_le_length`,
  `PaperLib.NeuralNetwork.Conv2DNet.realize_toANN`,
  `PaperLib.NeuralNetwork.Conv2DNet.continuous_realize`,
  `PaperLib.NeuralNetwork.Conv2DNet.continuous_evalMatrix`,
  `PaperLib.NeuralNetwork.Conv2DNet.evalMatrixPair_eq_fromRows`,
  `PaperLib.NeuralNetwork.Conv2DNet.continuous_evalMatrixPair`.
- Finite-difference Laplacian and weight-sharing benchmark:
  `PaperLib.NeuralNetwork.paramCount_laplacianConv2DLayer`,
  `PaperLib.NeuralNetwork.eval_laplacianConv2DLayer_interior`,
  `PaperLib.NeuralNetwork.eval_laplacianConv2DLayer_constFeature2D`,
  `PaperLib.NeuralNetwork.eval_laplacianConv2DLayer_quadratic`,
  `PaperLib.NeuralNetwork.benchmarkConv2DChain_properties`.

## References

- S. G. Mallat, *A Wavelet Tour of Signal Processing*, Academic Press, San Diego, CA, 1999,
  `doi:10.1016/b978-0-12-466606-1.x5000-4`.
- R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, Philadelphia, PA, 2007, `doi:10.1137/1.9780898717839`.
- D.-X. Zhou, *Universality of deep convolutional neural networks*, Appl. Comput. Harmon. Anal.
  **48** (2019), 787–794, `doi:10.1016/j.acha.2019.06.004`.
- C. F. Higham and D. J. Higham, *Deep Learning: An Introduction for Applied Mathematicians*,
  SIAM Review (2019), `doi:10.1137/18m1165748`.
- E. Haber and L. Ruthotto, *Stable architectures for deep neural networks*, Inverse Problems
  (2017), `doi:10.1088/1361-6420/aa9a90`.
* Ali Vaziri, Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*,
  arXiv:2410.09663 (2024) (source licensed under CC BY 4.0).
-/

public section

section
open NeuralNetwork

namespace PaperLib.NeuralNetwork

/-! ### Multi-Layer 2D Convolutional Networks and Matrix-Pair Surrogates -/

section Conv2DNetwork

/-- A nonempty inductively chained sequence of compatible strided 2D convolutional layers mapping
input shape `(inCh, inH, inW)` to output shape `(outCh, outH, outW)`. -/
inductive Conv2DChain : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type
  /-- Single-layer 2D convolutional chain. -/
  | single {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
      (layer : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
      Conv2DChain inCh inH inW outCh outH outW
  /-- Prepending a strided 2D convolutional layer `head` before a compatible chain `tail`. -/
  | cons {inCh midCh outCh inH inW midH midW outH outW kH kW padH padW strideH strideW : ℕ}
      (head : StridedConv2DLayer inCh midCh inH inW kH kW padH padW strideH strideW midH midW)
      (tail : Conv2DChain midCh midH midW outCh outH outW) :
      Conv2DChain inCh inH inW outCh outH outW

namespace Conv2DChain

/-- Number of convolutional layers (depth `L ≥ 1`) in a `Conv2DChain`. -/
def length : {inCh inH inW outCh outH outW : ℕ} →
    Conv2DChain inCh inH inW outCh outH outW → ℕ
  | _, _, _, _, _, _, single _ => 1
  | _, _, _, _, _, _, cons _ tail => tail.length + 1

@[simp, grind =]
lemma length_single {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    (single L).length = 1 := by rfl

@[simp, grind =]
lemma length_cons
    {inCh midCh outCh inH inW midH midW outH outW kH kW padH padW strideH strideW : ℕ}
    (head : StridedConv2DLayer inCh midCh inH inW kH kW padH padW strideH strideW midH midW)
    (tail : Conv2DChain midCh midH midW outCh outH outW) :
    (cons head tail).length = tail.length + 1 := by rfl

/-- Every `Conv2DChain` contains at least one convolutional layer. -/
theorem one_le_length {inCh inH inW outCh outH outW : ℕ}
    (c : Conv2DChain inCh inH inW outCh outH outW) : 1 ≤ c.length := by
  cases c with
  | single _ => exact le_rfl
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Number of hidden convolutional layers `c.length - 1` of a `Conv2DChain`. -/
def hiddenLength {inCh inH inW outCh outH outW : ℕ}
    (c : Conv2DChain inCh inH inW outCh outH outW) : ℕ :=
  c.length - 1

@[simp, grind =]
lemma hiddenLength_single {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    (single L).hiddenLength = 0 := by rfl

@[simp, grind =]
lemma hiddenLength_cons
    {inCh midCh outCh inH inW midH midW outH outW kH kW padH padW strideH strideW : ℕ}
    (head : StridedConv2DLayer inCh midCh inH inW kH kW padH padW strideH strideW midH midW)
    (tail : Conv2DChain midCh midH midW outCh outH outW) :
    (cons head tail).hiddenLength = tail.length := by rfl

/-- Total trainable convolutional parameter count across all layers of a `Conv2DChain`. -/
def paramCount : {inCh inH inW outCh outH outW : ℕ} →
    Conv2DChain inCh inH inW outCh outH outW → ℕ
  | _, _, _, _, _, _, single L => L.paramCount
  | _, _, _, _, _, _, cons head tail => head.paramCount + tail.paramCount

@[simp, grind =]
lemma paramCount_single {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    (single L).paramCount = outCh * (inCh * kH * kW + 1) := by
  exact L.paramCount_eq

@[simp, grind =]
lemma paramCount_cons
    {inCh midCh outCh inH inW midH midW outH outW kH kW padH padW strideH strideW : ℕ}
    (head : StridedConv2DLayer inCh midCh inH inW kH kW padH padW strideH strideW midH midW)
    (tail : Conv2DChain midCh midH midW outCh outH outW) :
    (cons head tail).paramCount = head.paramCount + tail.paramCount := by rfl

/-- Forward realization of a `Conv2DChain` with scalar activation `a : ℝ → ℝ`, applying
`actFeature2D a` after every hidden layer and leaving the final layer unactivated. -/
def realize {inCh inH inW outCh outH outW : ℕ} :
    Conv2DChain inCh inH inW outCh outH outW → (ℝ → ℝ) →
    (Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) →
    (Fin outCh → Matrix (Fin outH) (Fin outW) ℝ)
  | single L, _, x => L.eval x
  | cons head tail, a, x => tail.realize a (actFeature2D a (head.eval x))

@[simp, grind =]
lemma realize_single {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW)
    (a : ℝ → ℝ) (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    (single L).realize a x = L.eval x := by rfl

@[simp, grind =]
lemma realize_cons
    {inCh midCh outCh inH inW midH midW outH outW kH kW padH padW strideH strideW : ℕ}
    (head : StridedConv2DLayer inCh midCh inH inW kH kW padH padW strideH strideW midH midW)
    (tail : Conv2DChain midCh midH midW outCh outH outW)
    (a : ℝ → ℝ) (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    (cons head tail).realize a x = tail.realize a (actFeature2D a (head.eval x)) := by rfl

/-- Whenever `a : ℝ → ℝ` is continuous, `c.realize a` is continuous on feature space. -/
theorem continuous_realize {inCh inH inW outCh outH outW : ℕ}
    (c : Conv2DChain inCh inH inW outCh outH outW) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (c.realize a) := by
  induction c with
  | single L => exact L.continuous_eval
  | cons head tail ih =>
    exact ih.comp ((continuous_actFeature2D ha).comp head.continuous_eval)

/-- Embed a `Conv2DChain` into an equivalent flattened `ANNChain` via layerwise
`StridedConv2DLayer.toAffineLayer`. -/
def toANNChain : {inCh inH inW outCh outH outW : ℕ} →
    Conv2DChain inCh inH inW outCh outH outW →
    ANNChain (inCh * inH * inW) (outCh * outH * outW)
  | _, _, _, _, _, _, single L => ANNChain.single L.toAffineLayer
  | _, _, _, _, _, _, cons head tail => ANNChain.cons head.toAffineLayer tail.toANNChain

@[simp, grind =]
lemma toANNChain_single {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    (single L).toANNChain = ANNChain.single L.toAffineLayer := by rfl

@[simp, grind =]
lemma toANNChain_cons
    {inCh midCh outCh inH inW midH midW outH outW kH kW padH padW strideH strideW : ℕ}
    (head : StridedConv2DLayer inCh midCh inH inW kH kW padH padW strideH strideW midH midW)
    (tail : Conv2DChain midCh midH midW outCh outH outW) :
    (cons head tail).toANNChain = ANNChain.cons head.toAffineLayer tail.toANNChain := by rfl

/-- Flattening a `Conv2DChain` to `ANNChain` preserves network depth. -/
@[simp, grind =]
theorem length_toANNChain {inCh inH inW outCh outH outW : ℕ}
    (c : Conv2DChain inCh inH inW outCh outH outW) :
    c.toANNChain.length = c.length := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

/-- Flattening a `Conv2DChain` to `ANNChain` preserves hidden-layer count. -/
@[simp, grind =]
theorem hiddenLength_toANNChain {inCh inH inW outCh outH outW : ℕ}
    (c : Conv2DChain inCh inH inW outCh outH outW) :
    c.toANNChain.hiddenLength = c.hiddenLength := by
  rw [ANNChain.hiddenLength_def, hiddenLength, length_toANNChain]

/-- Exact realization equivalence between `c.toANNChain` and `c` under `feature2DVectorEquiv`. -/
@[simp, grind =]
theorem realize_toANNChain {inCh inH inW outCh outH outW : ℕ}
    (c : Conv2DChain inCh inH inW outCh outH outW) (a : ℝ → ℝ)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    c.toANNChain.realize a (feature2DVectorEquiv inCh inH inW x) =
      feature2DVectorEquiv outCh outH outW (c.realize a x) := by
  induction c with
  | single L => exact L.toAffineLayer_eval x
  | cons head tail ih =>
    rw [toANNChain_cons, ANNChain.realize_cons, head.toAffineLayer_eval,
      ← feature2DVectorEquiv_actFeature2D, ih, realize_cons]

end Conv2DChain

/-- Bundled two-dimensional multi-channel convolutional neural network mapping input shape
`(inCh, inH, inW)` to output shape `(outCh, outH, outW)`. -/
@[ext]
structure Conv2DNet (inCh inH inW outCh outH outW : ℕ) where
  /-- Underlying nonempty chain of strided 2D convolutional layers. -/
  chain : Conv2DChain inCh inH inW outCh outH outW

namespace Conv2DNet

section General
variable {inCh inH inW outCh outH outW : ℕ}

/-- Number of convolutional layers in `Φ`. -/
def length (Φ : Conv2DNet inCh inH inW outCh outH outW) : ℕ := Φ.chain.length

lemma length_def (Φ : Conv2DNet inCh inH inW outCh outH outW) :
    Φ.length = Φ.chain.length := by rfl

@[simp, grind =]
lemma length_mk (c : Conv2DChain inCh inH inW outCh outH outW) :
    (Conv2DNet.mk c).length = c.length := by rfl

/-- Every `Conv2DNet` contains at least one convolutional layer. -/
theorem one_le_length (Φ : Conv2DNet inCh inH inW outCh outH outW) : 1 ≤ Φ.length :=
  Φ.chain.one_le_length

/-- Total convolutional scalar parameter count of `Φ`. -/
def paramCount (Φ : Conv2DNet inCh inH inW outCh outH outW) : ℕ := Φ.chain.paramCount

lemma paramCount_def (Φ : Conv2DNet inCh inH inW outCh outH outW) :
    Φ.paramCount = Φ.chain.paramCount := by rfl

@[simp, grind =]
lemma paramCount_mk (c : Conv2DChain inCh inH inW outCh outH outW) :
    (Conv2DNet.mk c).paramCount = c.paramCount := by rfl

/-- Embed `Φ` as a bundled feedforward `ANN` on flattened coordinate spaces. -/
@[expose] def toANN (Φ : Conv2DNet inCh inH inW outCh outH outW) : ANN :=
  ⟨inCh * inH * inW, outCh * outH * outW, Φ.chain.toANNChain⟩

lemma toANN_def (Φ : Conv2DNet inCh inH inW outCh outH outW) :
    Φ.toANN = ⟨inCh * inH * inW, outCh * outH * outW, Φ.chain.toANNChain⟩ := rfl

/-- Feature-space realization of `Φ` with scalar activation `a : ℝ → ℝ`. -/
def realize (Φ : Conv2DNet inCh inH inW outCh outH outW) (a : ℝ → ℝ)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    Fin outCh → Matrix (Fin outH) (Fin outW) ℝ :=
  Φ.chain.realize a x

lemma realize_def (Φ : Conv2DNet inCh inH inW outCh outH outW) (a : ℝ → ℝ)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    Φ.realize a x = Φ.chain.realize a x := by rfl

@[simp, grind =]
lemma realize_mk (c : Conv2DChain inCh inH inW outCh outH outW) (a : ℝ → ℝ)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    (Conv2DNet.mk c).realize a x = c.realize a x := by rfl

/-- Realization of `Φ.toANN` on flattened inputs agrees identically with `Φ.realize a`. -/
@[simp, grind =]
theorem realize_toANN (Φ : Conv2DNet inCh inH inW outCh outH outW) (a : ℝ → ℝ)
    (x : Fin inCh → Matrix (Fin inH) (Fin inW) ℝ) :
    Φ.toANN.realize a (feature2DVectorEquiv inCh inH inW x) =
      feature2DVectorEquiv outCh outH outW (Φ.realize a x) :=
  Φ.chain.realize_toANNChain a x

/-- Whenever `a : ℝ → ℝ` is continuous, `Φ.realize a` is continuous on feature space. -/
theorem continuous_realize (Φ : Conv2DNet inCh inH inW outCh outH outW)
    {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (Φ.realize a) :=
  Φ.chain.continuous_realize ha

/-- Channel-stacked matrix realization mapping `Matrix (Fin (inCh * inH)) (Fin inW) ℝ` to
`Matrix (Fin (outCh * outH)) (Fin outW) ℝ` via `feature2DMatrixEquiv`. -/
def evalMatrix (Φ : Conv2DNet inCh inH inW outCh outH outW) (a : ℝ → ℝ)
    (M : Matrix (Fin (inCh * inH)) (Fin inW) ℝ) :
    Matrix (Fin (outCh * outH)) (Fin outW) ℝ :=
  feature2DMatrixEquiv outCh outH outW
    (Φ.realize a ((feature2DMatrixEquiv inCh inH inW).symm M))

lemma evalMatrix_def (Φ : Conv2DNet inCh inH inW outCh outH outW) (a : ℝ → ℝ)
    (M : Matrix (Fin (inCh * inH)) (Fin inW) ℝ) :
    Φ.evalMatrix a M = feature2DMatrixEquiv outCh outH outW
      (Φ.realize a ((feature2DMatrixEquiv inCh inH inW).symm M)) := by rfl

/-- Whenever `a : ℝ → ℝ` is continuous, `Φ.evalMatrix a` is continuous. -/
theorem continuous_evalMatrix (Φ : Conv2DNet inCh inH inW outCh outH outW)
    {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (Φ.evalMatrix a) :=
  (continuous_feature2DMatrixEquiv outCh outH outW).comp
    ((Φ.continuous_realize ha).comp (continuous_feature2DMatrixEquiv_symm inCh inH inW))

end General

/-- Spatio-temporal matrix-pair surrogate evaluation mapping state matrix
`X : Matrix (Fin (C_x * H)) (Fin W) ℝ` and control matrix
`U : Matrix (Fin (C_u * H)) (Fin W) ℝ` to `Matrix (Fin (C_x * H)) (Fin W) ℝ` by unpacking
channels, concatenating via `concatChannels2D`, evaluating `Φ`, and repacking into a matrix. -/
def evalMatrixPair {C_x C_u H W : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H W C_x H W) (a : ℝ → ℝ)
    (X : Matrix (Fin (C_x * H)) (Fin W) ℝ) (U : Matrix (Fin (C_u * H)) (Fin W) ℝ) :
    Matrix (Fin (C_x * H)) (Fin W) ℝ :=
  feature2DMatrixEquiv C_x H W
    (Φ.realize a (concatChannels2D
      ((feature2DMatrixEquiv C_x H W).symm X)
      ((feature2DMatrixEquiv C_u H W).symm U)))

lemma evalMatrixPair_def {C_x C_u H W : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H W C_x H W) (a : ℝ → ℝ)
    (X : Matrix (Fin (C_x * H)) (Fin W) ℝ) (U : Matrix (Fin (C_u * H)) (Fin W) ℝ) :
    Φ.evalMatrixPair a X U =
      feature2DMatrixEquiv C_x H W
        (Φ.realize a (concatChannels2D
          ((feature2DMatrixEquiv C_x H W).symm X)
          ((feature2DMatrixEquiv C_u H W).symm U))) := by rfl

/-- Evaluating `Φ.evalMatrixPair a X U` coincides identically with evaluating `Φ.evalMatrix a` on
the vertically row-stacked state-control matrix `Matrix.fromRows X U`. -/
theorem evalMatrixPair_eq_fromRows {C_x C_u H W : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H W C_x H W) (a : ℝ → ℝ)
    (X : Matrix (Fin (C_x * H)) (Fin W) ℝ) (U : Matrix (Fin (C_u * H)) (Fin W) ℝ) :
    Φ.evalMatrixPair a X U =
      Φ.evalMatrix a
        ((Matrix.fromRows X U).reindex (rowStackFinEquiv C_x C_u H) (Equiv.refl (Fin W))) := by
  rw [evalMatrixPair_def, evalMatrix_def]
  congr 2
  apply (feature2DMatrixEquiv (C_x + C_u) H W).injective
  rw [LinearEquiv.apply_symm_apply, feature2DMatrixEquiv_concatChannels2D,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Whenever `a : ℝ → ℝ` is continuous, `(X, U) ↦ Φ.evalMatrixPair a X U` is jointly continuous
on `Matrix (Fin (C_x * H)) (Fin W) ℝ × Matrix (Fin (C_u * H)) (Fin W) ℝ`. -/
theorem continuous_evalMatrixPair {C_x C_u H W : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H W C_x H W) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous fun p : Matrix (Fin (C_x * H)) (Fin W) ℝ × Matrix (Fin (C_u * H)) (Fin W) ℝ ↦
      Φ.evalMatrixPair a p.1 p.2 := by
  refine (continuous_feature2DMatrixEquiv C_x H W).comp ((Φ.continuous_realize ha).comp ?_)
  exact continuous_concatChannels2D.comp
    (((continuous_feature2DMatrixEquiv_symm C_x H W).comp continuous_fst).prodMk
      ((continuous_feature2DMatrixEquiv_symm C_u H W).comp continuous_snd))

end Conv2DNet

end Conv2DNetwork

/-! ### Finite-Difference 2D Laplacian Stencil and Weight-Sharing Benchmarks -/

section Benchmarks

/-- The `3 × 3` five-point discrete Laplacian stencil matrix with center `-4 / h ^ 2`, four axial
neighbors `1 / h ^ 2`, and zero corners. -/
noncomputable def laplacianStencil2D (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun u v ↦
    if u.val = 1 ∧ v.val = 1 then -4 / h ^ 2
    else if (u.val = 1 ∧ (v.val = 0 ∨ v.val = 2)) ∨
        (v.val = 1 ∧ (u.val = 0 ∨ u.val = 2)) then 1 / h ^ 2
    else 0

/-- Same-padded unit-stride `3 × 3` strided convolutional layer realizing the `C`-channel 2D
five-point finite-difference Laplacian with grid spacing `h`. -/
noncomputable def laplacianConv2DLayer (C H W : ℕ) (h : ℝ) :
    StridedConv2DLayer C C H W 3 3 1 1 1 1 H W where
  weight o c := if o = c then laplacianStencil2D h else 0
  bias := 0

/-- Total convolutional parameter count of `laplacianConv2DLayer C H W h` is `C * (C * 9 + 1)`. -/
@[grind =]
lemma paramCount_laplacianConv2DLayer (C H W : ℕ) (h : ℝ) :
    (laplacianConv2DLayer C H W h).paramCount = C * (C * 9 + 1) := by
  simp [laplacianConv2DLayer, Nat.mul_assoc]

private lemma intZeroPad2D_eq_of_val {H W : ℕ} (M : Matrix (Fin H) (Fin W) ℝ)
    (r c : ℤ) (i : Fin H) (j : Fin W) (hr : r = (i.val : ℤ)) (hc : c = (j.val : ℤ)) :
    intZeroPad2D M r c = M i j := by
  rw [hr, hc, intZeroPad2D_natCast]

/-- At every interior grid node `(i, j)` (`1 ≤ i.val`, `i.val + 1 < H`, `1 ≤ j.val`,
`j.val + 1 < W`), evaluating `laplacianConv2DLayer C H W h` reproduces the exact five-point
finite-difference Laplacian
`(x_{i-1,j} + x_{i+1,j} + x_{i,j-1} + x_{i,j+1} - 4 x_{i,j}) / h ^ 2`. -/
theorem eval_laplacianConv2DLayer_interior {C H W : ℕ} (h : ℝ)
    (x : Fin C → Matrix (Fin H) (Fin W) ℝ) (c : Fin C) {i : Fin H} {j : Fin W}
    (hi₁ : 1 ≤ i.val) (hi₂ : i.val + 1 < H) (hj₁ : 1 ≤ j.val) (hj₂ : j.val + 1 < W) :
    (laplacianConv2DLayer C H W h).eval x c i j =
      (x c ⟨i.val - 1, by omega⟩ j + x c ⟨i.val + 1, hi₂⟩ j +
        x c i ⟨j.val - 1, by omega⟩ + x c i ⟨j.val + 1, hj₂⟩ - 4 * x c i j) / h ^ 2 := by
  rw [StridedConv2DLayer.eval_apply]
  simp only [laplacianConv2DLayer, Pi.zero_apply, add_zero]
  rw [Fintype.sum_eq_single c fun c' hc' ↦ by simp [hc'.symm]]
  simp only [↓reduceIte, Fin.sum_univ_three, laplacianStencil2D, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, one_mul]
  have h01 : intZeroPad2D (x c) ((i.val : ℤ) + 0 - 1) ((j.val : ℤ) + 1 - 1) =
      x c ⟨i.val - 1, by omega⟩ j :=
    intZeroPad2D_eq_of_val _ _ _ _ _ (by dsimp; omega) (by omega)
  have h10 : intZeroPad2D (x c) ((i.val : ℤ) + 1 - 1) ((j.val : ℤ) + 0 - 1) =
      x c i ⟨j.val - 1, by omega⟩ :=
    intZeroPad2D_eq_of_val _ _ _ _ _ (by omega) (by dsimp; omega)
  have h11 : intZeroPad2D (x c) ((i.val : ℤ) + 1 - 1) ((j.val : ℤ) + 1 - 1) = x c i j :=
    intZeroPad2D_eq_of_val _ _ _ _ _ (by omega) (by omega)
  have h12 : intZeroPad2D (x c) ((i.val : ℤ) + 1 - 1) ((j.val : ℤ) + 2 - 1) =
      x c i ⟨j.val + 1, hj₂⟩ :=
    intZeroPad2D_eq_of_val _ _ _ _ _ (by omega) (by dsimp; omega)
  have h21 : intZeroPad2D (x c) ((i.val : ℤ) + 2 - 1) ((j.val : ℤ) + 1 - 1) =
      x c ⟨i.val + 1, hi₂⟩ j :=
    intZeroPad2D_eq_of_val _ _ _ _ _ (by dsimp; omega) (by omega)
  rw [h01, h10, h11, h12, h21]
  norm_num
  ring

/-- The discrete Laplacian convolutional layer annihilates every spatially constant feature tensor
at all interior grid nodes. -/
theorem eval_laplacianConv2DLayer_constFeature2D {C H W : ℕ} (h : ℝ)
    (val : Fin C → ℝ) (c : Fin C) {i : Fin H} {j : Fin W}
    (hi₁ : 1 ≤ i.val) (hi₂ : i.val + 1 < H) (hj₁ : 1 ≤ j.val) (hj₂ : j.val + 1 < W) :
    (laplacianConv2DLayer C H W h).eval (constFeature2D H W val) c i j = 0 := by
  rw [eval_laplacianConv2DLayer_interior h _ c hi₁ hi₂ hj₁ hj₂]
  simp only [constFeature2D_apply]
  ring

/-- Exact second-order consistency of `laplacianConv2DLayer`: for `0 < h`, evaluating on any
quadratic grid potential `α₀ + α₁ (i h) + α₂ (j h) + (β₁ / 2) (i h)^2 + (β₂ / 2) (j h)^2` at any
interior node `(i, j)` recovers the exact continuous Laplacian `β₁ + β₂`. -/
theorem eval_laplacianConv2DLayer_quadratic {C H W : ℕ} {h : ℝ} (hh : 0 < h)
    (α₀ α₁ α₂ β₁ β₂ : ℝ) (c : Fin C) {i : Fin H} {j : Fin W}
    (hi₁ : 1 ≤ i.val) (hi₂ : i.val + 1 < H) (hj₁ : 1 ≤ j.val) (hj₂ : j.val + 1 < W) :
    (laplacianConv2DLayer C H W h).eval
      (fun _ ↦ Matrix.of fun r s ↦
        α₀ + α₁ * ((r.val : ℝ) * h) + α₂ * ((s.val : ℝ) * h) +
          (β₁ / 2) * ((r.val : ℝ) * h) ^ 2 + (β₂ / 2) * ((s.val : ℝ) * h) ^ 2) c i j =
      β₁ + β₂ := by
  rw [eval_laplacianConv2DLayer_interior h _ c hi₁ hi₂ hj₁ hj₂]
  simp only [Matrix.of_apply, Nat.cast_sub hi₁, Nat.cast_sub hj₁, Nat.cast_add, Nat.cast_one]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  field_simp [hh2]
  ring

/-- Center-impulse `3 × 3` two-channel convolutional layer on a `3 × 3` spatial grid used as the
building block of `benchmarkConv2DChain`. -/
def benchmarkConv2DLayer : StridedConv2DLayer 2 2 3 3 3 3 1 1 1 1 3 3 where
  weight o c := Matrix.of fun u v ↦ if o = c ∧ u.val = 1 ∧ v.val = 1 then 1 else 0
  bias := 0

private lemma eval_benchmarkConv2DLayer (x : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) :
    benchmarkConv2DLayer.eval x = x := by
  ext o i j
  rw [StridedConv2DLayer.eval_apply]
  simp only [benchmarkConv2DLayer, Pi.zero_apply, add_zero, Matrix.of_apply]
  rw [Fintype.sum_eq_single o fun c hc ↦
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hc.symm]]
  rw [Fintype.sum_eq_single (1 : Fin 3) fun u hu ↦
    Finset.sum_eq_zero fun v _ ↦ by
      have hu1 : u.val ≠ 1 := fun h ↦ hu (Fin.ext h)
      simp [hu1]]
  rw [Fintype.sum_eq_single (1 : Fin 3) fun v hv ↦ by
    have hv1 : v.val ≠ 1 := fun h ↦ hv (Fin.ext h)
    simp [hv1]]
  simp only [Fin.val_one, and_self, ↓reduceIte, one_mul, Nat.cast_one]
  have hi : (i.val : ℤ) + 1 - 1 = (i.val : ℤ) := by omega
  have hj : (j.val : ℤ) + 1 - 1 = (j.val : ℤ) := by omega
  rw [hi, hj, intZeroPad2D_natCast]

/-- Concrete depth-`2` multi-channel `3 × 3` convolutional chain on a `2`-channel `3 × 3` grid. -/
def benchmarkConv2DChain : Conv2DChain 2 3 3 2 3 3 :=
  Conv2DChain.cons benchmarkConv2DLayer (Conv2DChain.single benchmarkConv2DLayer)

/-- Benchmark separation theorem for `benchmarkConv2DChain` with rectifier activation `max 0`:
depth is `2`, convolutional parameter count `76` is strictly smaller than the flattened dense ANN
parameter count `684`, realization is continuous and agrees with `toANNChain` under
`feature2DVectorEquiv`, and the network map is strictly nonlinear. -/
theorem benchmarkConv2DChain_properties :
    benchmarkConv2DChain.length = 2 ∧
    benchmarkConv2DChain.toANNChain.length = 2 ∧
    benchmarkConv2DChain.paramCount = 76 ∧
    benchmarkConv2DChain.toANNChain.paramCount = 684 ∧
    benchmarkConv2DChain.paramCount < benchmarkConv2DChain.toANNChain.paramCount ∧
    Continuous (benchmarkConv2DChain.realize (max 0)) ∧
    (∃ x y : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ,
      benchmarkConv2DChain.realize (max 0) (x + y) ≠
        benchmarkConv2DChain.realize (max 0) x + benchmarkConv2DChain.realize (max 0) y) := by
  have hp₁ : benchmarkConv2DChain.paramCount = 76 := by
    simp [benchmarkConv2DChain, benchmarkConv2DLayer]
  have hp₂ : benchmarkConv2DChain.toANNChain.paramCount = 684 := by
    simp [benchmarkConv2DChain]
  refine ⟨rfl, rfl, hp₁, hp₂, by omega,
    benchmarkConv2DChain.continuous_realize (continuous_const.max continuous_id), ?_⟩
  refine ⟨constFeature2D 3 3 (fun _ ↦ -1), constFeature2D 3 3 (fun _ ↦ 1), ?_⟩
  intro hlin
  have hval := congrArg (fun z ↦ z 0 0 0) hlin
  simp only [benchmarkConv2DChain, Conv2DChain.realize_cons, Conv2DChain.realize_single,
    eval_benchmarkConv2DLayer, actFeature2D_apply, Pi.add_apply, Matrix.add_apply,
    constFeature2D_apply] at hval
  norm_num at hval

end Benchmarks

end PaperLib.NeuralNetwork

end
