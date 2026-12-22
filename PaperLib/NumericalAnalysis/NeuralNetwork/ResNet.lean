module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Residual Neural Networks, Smooth Activations, and Hadamard Sobolev Embeddings

Reusable mathematical theory for Residual Neural Networks (`ResNet`), parallel block ResNets
(`BlockResNet`), smooth scalar activations (`Real.tanh`, `reluPow α` for `α ≥ 2` vs non-smooth
`relu`), Hadamard-product boundary-constrained ansatzes (`hadamardProd`), and smooth-to-Sobolev
(`C¹ → W^{1,2}` / `H¹` / mixed-Dirichlet `H¹_{Γ_D}`) embeddings on bounded domains in `ℝ^d`:

1. **Residual Neural Networks**: skip-connection layers `h ↦ h + multidimAct σ (W *ᵥ h + b)`,
   input/output matrices `V ∈ ℝ^{N × d}` and `a ∈ ℝ^{N × m}`, hidden recursion `evalHidden`,
   realizations `eval` / `evalEuclid`, parameter count `N * d + L * (N * N + N) + N * m`,
   continuity, and `ContDiff ℝ k` smoothness.
2. **Parallel Block ResNets**: shared input block composed with `P` parallel ResNet blocks summed
   across `Fin P`, with parameter count, continuity, and `ContDiff ℝ k` smoothness.
3. **Power-ReLU activations and sharpness**: `reluPow α x = (relu x) ^ α`, derivative
   `(α : ℝ) * reluPow (α - 1) x` and `ContDiff ℝ 1` smoothness for `2 ≤ α`, contrasted with `relu`
   failing differentiability at `0`.
4. **Hadamard product and `C¹ → H¹_{Γ_D}` embeddings**: `hadamardProd b ψ`, `w1pOfContDiffOne`,
   `sobolevH1VecOfContDiffOne`, a.e. value/gradient/partial-derivative/symmetric-strain formulas,
   and mixed-Dirichlet admissibility on bounded Lipschitz domains.
5. **Non-vacuity and sharpness witnesses**: nontrivial `Real.tanh` and `reluPow 2` Sobolev
   witnesses on `B(0, 1)` with nonzero symmetric strain, and `relu` vs `reluPow 2` / `Real.tanh`
   sharpness.

## Main declarations

- **ResNets & BlockResNets**: `NeuralNetwork.ResNetLayer`, `NeuralNetwork.ResNetLayer.eval`,
  `NeuralNetwork.ResNetLayer.paramCount`, `NeuralNetwork.ResNet`, `NeuralNetwork.ResNet.evalHidden`,
  `NeuralNetwork.ResNet.eval`, `NeuralNetwork.ResNet.evalEuclid`, `NeuralNetwork.ResNet.paramCount`,
  `NeuralNetwork.ResNet.continuous_eval`, `NeuralNetwork.ResNet.continuous_evalEuclid`,
  `NeuralNetwork.ResNet.contDiff_eval`, `NeuralNetwork.ResNet.contDiff_evalEuclid`,
  `NeuralNetwork.BlockResNet`, `NeuralNetwork.BlockResNet.eval`,
  `NeuralNetwork.BlockResNet.evalEuclid`, `NeuralNetwork.BlockResNet.paramCount`,
  `NeuralNetwork.BlockResNet.continuous_eval`, `NeuralNetwork.BlockResNet.continuous_evalEuclid`,
  `NeuralNetwork.BlockResNet.contDiff_eval`, `NeuralNetwork.BlockResNet.contDiff_evalEuclid`.
- **Activations**: `NeuralNetwork.reluPow`, `NeuralNetwork.continuous_reluPow`,
  `NeuralNetwork.hasDerivAt_reluPow`, `NeuralNetwork.contDiff_one_reluPow`,
  `NeuralNetwork.contDiff_one_reluPow_two`, `NeuralNetwork.deriv_relu_of_neg`,
  `NeuralNetwork.deriv_relu_of_pos`, `NeuralNetwork.not_differentiableAt_relu_zero`.
- **Hadamard product & Sobolev embeddings**: `NeuralNetwork.hadamardProd`,
  `NeuralNetwork.continuous_hadamardProd`, `NeuralNetwork.contDiff_hadamardProd`,
  `NeuralNetwork.w1pOfContDiffOne`, `NeuralNetwork.value_w1pOfContDiffOne_ae`,
  `NeuralNetwork.gradient_w1pOfContDiffOne_ae`, `NeuralNetwork.sobolevH1VecOfContDiffOne`,
  `NeuralNetwork.sobolevH1VecValueL_sobolevH1VecOfContDiffOne_ae`,
  `NeuralNetwork.w1pPartialDerivL_sobolevH1VecOfContDiffOne_ae`,
  `NeuralNetwork.sobolevSymmStrainL_sobolevH1VecOfContDiffOne_ae`,
  `NeuralNetwork.sobolevH1VecOfContDiffOne_mem_mixedDirichletSubmodule`,
  `NeuralNetwork.hadamardProd_resNet_mem_mixedDirichletSubmodule`,
  `NeuralNetwork.hadamardProd_blockResNet_mem_mixedDirichletSubmodule`.
- **Witnesses**: `NeuralNetwork.exists_nontrivial_hadamard_resNet_tanh_mixedDirichlet`,
  `NeuralNetwork.exists_nontrivial_hadamard_blockResNet_reluPow_two_mixedDirichlet`,
  `NeuralNetwork.relu_vs_smooth_activation_sharpness`.

## References

* Jianguo Huang, Chunmei Wang, Haoqin Wang, *Adaptive Learning on the Grids for Elliptic
  Hemivariational Inequalities*, arXiv:2104.04881 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Residual Neural Networks (`ResNetLayer` and `ResNet`) -/

section ResNet

/-- A single width-preserving residual layer on `ℝ^N`, storing `weight : Matrix (Fin N) (Fin N) ℝ`
and `bias : Fin N → ℝ`, with residual map `h ↦ h + multidimAct σ (weight *ᵥ h + bias)`. -/
@[ext]
structure ResNetLayer (N : ℕ) where
  /-- Weight matrix `W ∈ ℝ^{N × N}` of the residual block. -/
  weight : Matrix (Fin N) (Fin N) ℝ
  /-- Bias vector `b ∈ ℝ^N` of the residual block. -/
  bias : Fin N → ℝ

namespace ResNetLayer

/-- Number of scalar parameters `N * N + N` in a width-`N` residual layer. -/
def paramCount {N : ℕ} (_ : ResNetLayer N) : ℕ := N * N + N

lemma paramCount_def {N : ℕ} (L : ResNetLayer N) : L.paramCount = N * N + N := by rfl

@[simp, grind =]
lemma paramCount_apply {N : ℕ} (L : ResNetLayer N) : L.paramCount = N * N + N := by rfl

/-- Residual update `h ↦ h + multidimAct σ (L.weight.mulVec h + L.bias)` on `Fin N → ℝ`. -/
def eval {N : ℕ} (σ : ℝ → ℝ) (L : ResNetLayer N) (h : Fin N → ℝ) : Fin N → ℝ :=
  h + multidimAct σ (L.weight.mulVec h + L.bias)

lemma eval_def {N : ℕ} (σ : ℝ → ℝ) (L : ResNetLayer N) (h : Fin N → ℝ) :
    L.eval σ h = h + multidimAct σ (L.weight.mulVec h + L.bias) := by rfl

@[simp, grind =]
lemma eval_apply {N : ℕ} (σ : ℝ → ℝ) (L : ResNetLayer N) (h : Fin N → ℝ) (i : Fin N) :
    L.eval σ h i = h i + σ ((L.weight.mulVec h) i + L.bias i) := by rfl

private lemma continuous_mulVec_const {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    Continuous (fun x : Fin m → ℝ ↦ M.mulVec x) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : Fin m → ℝ ↦ ∑ j : Fin m, M i j * x j
  fun_prop

private lemma contDiff_mulVec_const {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (fun x : Fin m → ℝ ↦ M.mulVec x) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun x : Fin m → ℝ ↦ ∑ j : Fin m, M i j * x j
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j)

/-- If the scalar activation `σ : ℝ → ℝ` is continuous, then `L.eval σ` is continuous. -/
theorem continuous_eval {N : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) (L : ResNetLayer N) :
    Continuous (L.eval σ) :=
  continuous_id.add
    ((continuous_multidimAct hσ).comp ((continuous_mulVec_const L.weight).add continuous_const))

/-- If the scalar activation `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `L.eval σ` is `ContDiff ℝ k`. -/
theorem contDiff_eval {N : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (L : ResNetLayer N) : ContDiff ℝ k (L.eval σ) :=
  contDiff_id.add
    ((contDiff_multidimAct hσ).comp ((contDiff_mulVec_const L.weight).add contDiff_const))

end ResNetLayer

/-- A Residual Neural Network (`ResNet inDim width outDim depth`) mapping `ℝ^{inDim}` to
`ℝ^{outDim}` with hidden width `width` and `depth` identity-skip residual blocks:
`h₀ = V x`, `h_{ℓ+1} = h_ℓ + σ(W_ℓ h_ℓ + b_ℓ)`, and `φ(x) = aᵀ h_depth`. -/
@[ext]
structure ResNet (inDim width outDim depth : ℕ) where
  /-- Input linear projection `V ∈ ℝ^{width × inDim}`. -/
  inputMatrix : Matrix (Fin width) (Fin inDim) ℝ
  /-- Indexed family of `depth` width-preserving residual blocks. -/
  layers : Fin depth → ResNetLayer width
  /-- Output readout matrix `a ∈ ℝ^{width × outDim}` applied via `aᵀ *ᵥ h_depth`. -/
  outputMatrix : Matrix (Fin width) (Fin outDim) ℝ

namespace ResNet

/-- Total scalar parameter count `N * d + L * (N * N + N) + N * m` of `ResNet d N m L`. -/
def paramCount {inDim width outDim depth : ℕ} (_ : ResNet inDim width outDim depth) : ℕ :=
  width * inDim + depth * (width * width + width) + width * outDim

lemma paramCount_def {inDim width outDim depth : ℕ} (Φ : ResNet inDim width outDim depth) :
    Φ.paramCount = width * inDim + depth * (width * width + width) + width * outDim := by rfl

@[simp, grind =]
lemma paramCount_apply {inDim width outDim depth : ℕ} (Φ : ResNet inDim width outDim depth) :
    Φ.paramCount = width * inDim + depth * (width * width + width) + width * outDim := by rfl

private def evalLayersAux {width : ℕ} (σ : ℝ → ℝ) :
    ∀ {depth : ℕ}, (Fin depth → ResNetLayer width) → (Fin width → ℝ) → (Fin width → ℝ)
  | 0, _, h => h
  | _ + 1, ls, h => (ls (Fin.last _)).eval σ (evalLayersAux σ (fun i ↦ ls i.castSucc) h)

private lemma continuous_evalLayersAux {width : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    ∀ {depth : ℕ} (ls : Fin depth → ResNetLayer width), Continuous (evalLayersAux σ ls)
  | 0, _ => continuous_id
  | _ + 1, ls =>
      ((ls (Fin.last _)).continuous_eval hσ).comp
        (continuous_evalLayersAux hσ (fun i ↦ ls i.castSucc))

private lemma contDiff_evalLayersAux {width : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) :
    ∀ {depth : ℕ} (ls : Fin depth → ResNetLayer width), ContDiff ℝ k (evalLayersAux σ ls)
  | 0, _ => contDiff_id
  | _ + 1, ls =>
      ((ls (Fin.last _)).contDiff_eval hσ).comp
        (contDiff_evalLayersAux hσ (fun i ↦ ls i.castSucc))

/-- Hidden state `h_depth ∈ ℝ^{width}` obtained by applying `V *ᵥ x` followed by the `depth`
residual blocks of `Φ` with scalar activation `σ`. -/
def evalHidden {inDim width outDim depth : ℕ} (σ : ℝ → ℝ)
    (Φ : ResNet inDim width outDim depth) (x : Fin inDim → ℝ) : Fin width → ℝ :=
  evalLayersAux σ Φ.layers (Φ.inputMatrix.mulVec x)

@[simp, grind =]
lemma evalHidden_zero {inDim width outDim : ℕ} (σ : ℝ → ℝ)
    (Φ : ResNet inDim width outDim 0) (x : Fin inDim → ℝ) :
    Φ.evalHidden σ x = Φ.inputMatrix.mulVec x := by rfl

@[simp, grind =]
lemma evalHidden_succ {inDim width outDim depth : ℕ} (σ : ℝ → ℝ)
    (Φ : ResNet inDim width outDim (depth + 1)) (x : Fin inDim → ℝ) :
    Φ.evalHidden σ x =
      (Φ.layers (Fin.last depth)).eval σ
        (ResNet.evalHidden σ ⟨Φ.inputMatrix, fun i ↦ Φ.layers i.castSucc, Φ.outputMatrix⟩ x) := by
  rfl

/-- Coordinate realization `φ(x) = aᵀ *ᵥ h_depth(x)` of a `ResNet` on `Fin inDim → ℝ`. -/
def eval {inDim width outDim depth : ℕ} (σ : ℝ → ℝ)
    (Φ : ResNet inDim width outDim depth) (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  Φ.outputMatrix.transpose.mulVec (Φ.evalHidden σ x)

lemma eval_def {inDim width outDim depth : ℕ} (σ : ℝ → ℝ)
    (Φ : ResNet inDim width outDim depth) (x : Fin inDim → ℝ) :
    Φ.eval σ x = Φ.outputMatrix.transpose.mulVec (Φ.evalHidden σ x) := by rfl

/-- Euclidean realization of a `ResNet` mapping `EuclideanSpace ℝ (Fin inDim)` to
`EuclideanSpace ℝ (Fin outDim)`. -/
def evalEuclid {inDim width outDim depth : ℕ} (σ : ℝ → ℝ) (Φ : ResNet inDim width outDim depth)
    (x : EuclideanSpace ℝ (Fin inDim)) : EuclideanSpace ℝ (Fin outDim) :=
  WithLp.toLp 2 (Φ.eval σ x.ofLp)

lemma evalEuclid_def {inDim width outDim depth : ℕ} (σ : ℝ → ℝ)
    (Φ : ResNet inDim width outDim depth) (x : EuclideanSpace ℝ (Fin inDim)) :
    Φ.evalEuclid σ x = WithLp.toLp 2 (Φ.eval σ x.ofLp) := by rfl

@[simp, grind =]
lemma evalEuclid_apply {inDim width outDim depth : ℕ} (σ : ℝ → ℝ)
    (Φ : ResNet inDim width outDim depth) (x : EuclideanSpace ℝ (Fin inDim)) (i : Fin outDim) :
    Φ.evalEuclid σ x i = Φ.eval σ x.ofLp i := by rfl

/-- If `σ : ℝ → ℝ` is continuous, then `Φ.evalHidden σ` is continuous. -/
theorem continuous_evalHidden {inDim width outDim depth : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (Φ : ResNet inDim width outDim depth) : Continuous (Φ.evalHidden σ) :=
  (continuous_evalLayersAux hσ Φ.layers).comp (ResNetLayer.continuous_mulVec_const Φ.inputMatrix)

/-- If `σ : ℝ → ℝ` is continuous, then `Φ.eval σ` is continuous on `Fin inDim → ℝ`. -/
theorem continuous_eval {inDim width outDim depth : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (Φ : ResNet inDim width outDim depth) : Continuous (Φ.eval σ) :=
  (ResNetLayer.continuous_mulVec_const Φ.outputMatrix.transpose).comp (Φ.continuous_evalHidden hσ)

/-- If `σ : ℝ → ℝ` is continuous, then `Φ.evalEuclid σ` is continuous between Euclidean spaces. -/
theorem continuous_evalEuclid {inDim width outDim depth : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (Φ : ResNet inDim width outDim depth) : Continuous (Φ.evalEuclid σ) :=
  (PiLp.continuous_toLp 2 _).comp ((Φ.continuous_eval hσ).comp (PiLp.continuous_ofLp 2 _))

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `Φ.evalHidden σ` is `ContDiff ℝ k`. -/
theorem contDiff_evalHidden {inDim width outDim depth : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (Φ : ResNet inDim width outDim depth) : ContDiff ℝ k (Φ.evalHidden σ) :=
  (contDiff_evalLayersAux hσ Φ.layers).comp (ResNetLayer.contDiff_mulVec_const Φ.inputMatrix)

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `Φ.eval σ` is `ContDiff ℝ k` on `Fin inDim → ℝ`. -/
theorem contDiff_eval {inDim width outDim depth : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (Φ : ResNet inDim width outDim depth) : ContDiff ℝ k (Φ.eval σ) :=
  (ResNetLayer.contDiff_mulVec_const Φ.outputMatrix.transpose).comp (Φ.contDiff_evalHidden hσ)

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `Φ.evalEuclid σ` is `ContDiff ℝ k` between Euclidean
spaces. -/
theorem contDiff_evalEuclid {inDim width outDim depth : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (Φ : ResNet inDim width outDim depth) :
    ContDiff ℝ k (Φ.evalEuclid σ) :=
  (PiLp.contDiff_toLp (p := 2)).comp ((Φ.contDiff_eval hσ).comp (PiLp.contDiff_ofLp (p := 2)))

end ResNet

end ResNet

/-! ### 2. Parallel Block Residual Neural Networks (`BlockResNet`) -/

section BlockResNet

/-- A Parallel Block Residual Neural Network consisting of a shared input ResNet block
`inputBlock : ResNet inDim inWidth midDim inDepth` followed by `numBlocks` parallel ResNet blocks
`parallelBlocks : Fin numBlocks → ResNet midDim parWidth outDim parDepth`, realizing
`B(x) = ∑ p : Fin numBlocks, B_p(B_in(x))`. -/
@[ext]
structure BlockResNet
    (inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ) where
  /-- Shared input ResNet mapping `ℝ^{inDim}` to intermediate representation `ℝ^{midDim}`. -/
  inputBlock : ResNet inDim inWidth midDim inDepth
  /-- Parallel ResNet blocks mapping `ℝ^{midDim}` to `ℝ^{outDim}` summed at the output. -/
  parallelBlocks : Fin numBlocks → ResNet midDim parWidth outDim parDepth

namespace BlockResNet

/-- Total scalar parameter count `inputBlock.paramCount + numBlocks * parBlockParamCount` of a
`BlockResNet`. -/
def paramCount {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks) : ℕ :=
  B.inputBlock.paramCount +
    numBlocks * (parWidth * midDim + parDepth * (parWidth * parWidth + parWidth) +
      parWidth * outDim)

lemma paramCount_def {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks) :
    B.paramCount = B.inputBlock.paramCount +
      numBlocks * (parWidth * midDim + parDepth * (parWidth * parWidth + parWidth) +
        parWidth * outDim) := by rfl

@[simp, grind =]
lemma paramCount_apply {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks) :
    B.paramCount =
      inWidth * inDim + inDepth * (inWidth * inWidth + inWidth) + inWidth * midDim +
        numBlocks * (parWidth * midDim + parDepth * (parWidth * parWidth + parWidth) +
          parWidth * outDim) := by simp [paramCount_def]

lemma paramCount_eq_add_sum {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks) :
    B.paramCount = B.inputBlock.paramCount + ∑ p : Fin numBlocks, (B.parallelBlocks p).paramCount :=
  by simp

/-- Coordinate realization `B(x) = ∑ p, B_p(B_in(x))` of a `BlockResNet` on `Fin inDim → ℝ`. -/
def eval {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ} (σ : ℝ → ℝ)
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks)
    (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  ∑ p : Fin numBlocks, (B.parallelBlocks p).eval σ (B.inputBlock.eval σ x)

lemma eval_def {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ} (σ : ℝ → ℝ)
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks)
    (x : Fin inDim → ℝ) :
    B.eval σ x = ∑ p : Fin numBlocks, (B.parallelBlocks p).eval σ (B.inputBlock.eval σ x) := by rfl

@[simp, grind =]
lemma eval_apply {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ} (σ : ℝ → ℝ)
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks)
    (x : Fin inDim → ℝ) (i : Fin outDim) :
    B.eval σ x i =
      ∑ p : Fin numBlocks, (B.parallelBlocks p).eval σ (B.inputBlock.eval σ x) i := by
  simp [eval_def]

/-- Euclidean realization of a `BlockResNet` mapping `EuclideanSpace ℝ (Fin inDim)` to
`EuclideanSpace ℝ (Fin outDim)`. -/
def evalEuclid {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ} (σ : ℝ → ℝ)
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks)
    (x : EuclideanSpace ℝ (Fin inDim)) : EuclideanSpace ℝ (Fin outDim) :=
  WithLp.toLp 2 (B.eval σ x.ofLp)

lemma evalEuclid_def {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    (σ : ℝ → ℝ) (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks)
    (x : EuclideanSpace ℝ (Fin inDim)) : B.evalEuclid σ x = WithLp.toLp 2 (B.eval σ x.ofLp) := by
  rfl

@[simp, grind =]
lemma evalEuclid_apply {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    (σ : ℝ → ℝ) (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks)
    (x : EuclideanSpace ℝ (Fin inDim)) (i : Fin outDim) : B.evalEuclid σ x i = B.eval σ x.ofLp i :=
  by rfl

/-- Euclidean evaluation of a `BlockResNet` equals the sum of Euclidean evaluations of its parallel
blocks composed with the Euclidean evaluation of its input block. -/
theorem evalEuclid_eq_sum {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    (σ : ℝ → ℝ) (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks)
    (x : EuclideanSpace ℝ (Fin inDim)) : B.evalEuclid σ x =
      ∑ p : Fin numBlocks, (B.parallelBlocks p).evalEuclid σ (B.inputBlock.evalEuclid σ x) := by
  ext i; simp [ResNet.evalEuclid_def]

/-- If `σ : ℝ → ℝ` is continuous, then `B.eval σ` is continuous on `Fin inDim → ℝ`. -/
theorem continuous_eval {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    {σ : ℝ → ℝ} (hσ : Continuous σ)
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks) :
    Continuous (B.eval σ) := by
  refine continuous_pi fun i ↦ ?_
  have hfun : (fun x ↦ B.eval σ x i) =
      fun x ↦ ∑ p : Fin numBlocks, (B.parallelBlocks p).eval σ (B.inputBlock.eval σ x) i := by
    funext x; simp
  rw [hfun]
  have hp : ∀ p : Fin numBlocks,
      Continuous fun x ↦ (B.parallelBlocks p).eval σ (B.inputBlock.eval σ x) i := fun p ↦
    (continuous_apply i).comp
      (((B.parallelBlocks p).continuous_eval hσ).comp (B.inputBlock.continuous_eval hσ))
  fun_prop

/-- If `σ : ℝ → ℝ` is continuous, then `B.evalEuclid σ` is continuous between Euclidean spaces. -/
theorem continuous_evalEuclid {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    {σ : ℝ → ℝ} (hσ : Continuous σ)
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks) :
    Continuous (B.evalEuclid σ) :=
  (PiLp.continuous_toLp 2 _).comp ((B.continuous_eval hσ).comp (PiLp.continuous_ofLp 2 _))

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `B.eval σ` is `ContDiff ℝ k` on `Fin inDim → ℝ`. -/
theorem contDiff_eval {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks) :
    ContDiff ℝ k (B.eval σ) := by
  change ContDiff ℝ k
    fun x ↦ ∑ p : Fin numBlocks, (B.parallelBlocks p).eval σ (B.inputBlock.eval σ x)
  exact ContDiff.sum fun p _ ↦
    ((B.parallelBlocks p).contDiff_eval hσ).comp (B.inputBlock.contDiff_eval hσ)

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `B.evalEuclid σ` is `ContDiff ℝ k` between Euclidean
spaces. -/
theorem contDiff_evalEuclid {inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks : ℕ}
    {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (B : BlockResNet inDim midDim inWidth inDepth parWidth parDepth outDim numBlocks) :
    ContDiff ℝ k (B.evalEuclid σ) :=
  (PiLp.contDiff_toLp (p := 2)).comp ((B.contDiff_eval hσ).comp (PiLp.contDiff_ofLp (p := 2)))
end BlockResNet
end BlockResNet

/-! ### 3. Power-ReLU Activations (`reluPow`) and Differentiability Sharpness -/

section Activations

/-- Rectified power scalar activation `reluPow α x = (relu x) ^ α = (max x 0) ^ α`. -/
def reluPow (α : ℕ) (x : ℝ) : ℝ := (relu x) ^ α

lemma reluPow_def (α : ℕ) (x : ℝ) : reluPow α x = (relu x) ^ α := by rfl

@[simp, grind =] lemma reluPow_zero_exp (x : ℝ) : reluPow 0 x = 1 := by rfl

@[simp, grind =] lemma reluPow_one (x : ℝ) : reluPow 1 x = relu x := pow_one (relu x)

@[simp, grind =] lemma reluPow_apply_zero {α : ℕ} (hα : α ≠ 0) : reluPow α 0 = 0 := by
  rw [reluPow_def, relu_zero, zero_pow hα]

lemma reluPow_nonneg (α : ℕ) (x : ℝ) : 0 ≤ reluPow α x := pow_nonneg (relu_nonneg x) α

lemma reluPow_eq_pow_of_nonneg (α : ℕ) {x : ℝ} (hx : 0 ≤ x) : reluPow α x = x ^ α := by
  rw [reluPow_def, relu_eq_self_of_nonneg hx]

lemma reluPow_eq_zero_of_nonpos {α : ℕ} (hα : α ≠ 0) {x : ℝ} (hx : x ≤ 0) :
    reluPow α x = 0 := by rw [reluPow_def, relu_eq_zero_of_nonpos hx, zero_pow hα]

/-- Every rectified power activation `reluPow α` is continuous on `ℝ`. -/
theorem continuous_reluPow (α : ℕ) : Continuous (reluPow α) := continuous_relu.pow α

/-- On `(-∞, 0)`, `relu` vanishes on a neighborhood of `x` and hence has derivative `0`. -/
theorem hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt relu 0 x := by
  have heq : relu =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with _ hy using relu_eq_zero_of_nonpos (le_of_lt hy)
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

/-- On `(0, ∞)`, `relu` agrees with `id` on a neighborhood of `x` and hence has derivative `1`. -/
theorem hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt relu 1 x := by
  have heq : relu =ᶠ[𝓝 x] fun y : ℝ ↦ y := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with _ hy using relu_eq_self_of_nonneg (le_of_lt hy)
  exact (hasDerivAt_id x).congr_of_eventuallyEq heq

/-- For `x < 0`, `deriv relu x = 0`. -/
theorem deriv_relu_of_neg {x : ℝ} (hx : x < 0) : deriv relu x = 0 :=
  (hasDerivAt_relu_of_neg hx).deriv

/-- For `0 < x`, `deriv relu x = 1`. -/
theorem deriv_relu_of_pos {x : ℝ} (hx : 0 < x) : deriv relu x = 1 :=
  (hasDerivAt_relu_of_pos hx).deriv

/-- `relu` is not differentiable at `0` because its left and right slopes are `0` and `1`. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ relu 0 := by
  intro hd
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt
  have hpos : Tendsto (fun t : ℝ ↦ t⁻¹ • (relu (0 + t) - relu 0)) (𝓝[>] 0) (𝓝 1) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [relu_eq_self_of_nonneg ht.le, inv_mul_cancel₀ ht.ne']
  have hneg : Tendsto (fun t : ℝ ↦ t⁻¹ • (relu (0 + t) - relu 0)) (𝓝[<] 0) (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [relu_eq_zero_of_nonpos ht.le]
  have h1 := tendsto_nhds_unique (hlim.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)) hpos
  have h0 := tendsto_nhds_unique (hlim.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)) hneg
  linarith

/-- For every integer exponent `α ≥ 2` and every `x : ℝ`, `reluPow α` has classical derivative
`(α : ℝ) * reluPow (α - 1) x` at `x`. -/
theorem hasDerivAt_reluPow {α : ℕ} (hα : 2 ≤ α) (x : ℝ) :
    HasDerivAt (reluPow α) ((α : ℝ) * reluPow (α - 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : reluPow α =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with _ hy
      exact reluPow_eq_zero_of_nonpos (by omega) (le_of_lt hy)
    rw [reluPow_eq_zero_of_nonpos (by omega) hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [reluPow_apply_zero (by omega), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • (reluPow α (0 + t) - reluPow α 0)‖ ≤ |t| ^ (α - 1) := fun t ↦ by
      rw [zero_add, reluPow_apply_zero (by omega), sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv]
      rcases le_or_gt t 0 with ht | ht
      · rw [reluPow_eq_zero_of_nonpos (by omega) ht, abs_zero, mul_zero]
        exact pow_nonneg (abs_nonneg t) _
      · rw [reluPow_eq_pow_of_nonneg α ht.le, abs_of_pos ht, abs_pow, abs_of_pos ht]
        obtain ⟨k, rfl⟩ : ∃ k, α = k + 2 := ⟨α - 2, by omega⟩
        rw [pow_succ' t (k + 1), ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]; rfl
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (α - 1))) :=
      (continuous_abs.pow (α - 1)).tendsto 0
    rw [abs_zero, zero_pow (by omega)] at htend
    exact squeeze_zero_norm hbound (htend.mono_left nhdsWithin_le_nhds)
  · have heq : reluPow α =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ α := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with _ hy
      exact reluPow_eq_pow_of_nonneg α (le_of_lt hy)
    rw [reluPow_eq_pow_of_nonneg (α - 1) hx.le]
    exact (hasDerivAt_pow α x).congr_of_eventuallyEq heq

/-- For every integer exponent `α ≥ 2`, `reluPow α` is `C¹` (`ContDiff ℝ 1`) on `ℝ`. -/
theorem contDiff_one_reluPow {α : ℕ} (hα : 2 ≤ α) : ContDiff ℝ 1 (reluPow α) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_reluPow hα x).differentiableAt, ?_⟩
  rw [show deriv (reluPow α) = fun x ↦ (α : ℝ) * reluPow (α - 1) x from
    funext fun x ↦ (hasDerivAt_reluPow hα x).deriv]
  exact continuous_const.mul (continuous_reluPow (α - 1))

/-- The squared rectifier activation `reluPow 2` (`ReLU²`) is `ContDiff ℝ 1` on `ℝ`. -/
theorem contDiff_one_reluPow_two : ContDiff ℝ 1 (reluPow 2) := contDiff_one_reluPow le_rfl

end Activations

/-! ### 4. Hadamard Product and Smooth-to-Sobolev (`C¹ → H¹`) Embedding -/

section HadamardAndSobolev

/-- Pointwise Euclidean Hadamard (componentwise) product `(b ⊙ ψ)(x)_i = b(x)_i * ψ(x)_i` of two
vector fields on `EuclideanSpace ℝ (Fin d)`. -/
def hadamardProd {d : ℕ} (b ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ b x i * ψ x i)

lemma hadamardProd_def {d : ℕ} (b ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    hadamardProd b ψ x = WithLp.toLp 2 (fun i ↦ b x i * ψ x i) := by rfl

@[simp, grind =]
lemma hadamardProd_apply {d : ℕ} (b ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : hadamardProd b ψ x i = b x i * ψ x i := by rfl

/-- Commutativity of the pointwise Euclidean Hadamard product. -/
theorem hadamardProd_comm {d : ℕ} (b ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hadamardProd b ψ = hadamardProd ψ b := by funext x; ext i; simp [mul_comm]

/-- Associativity of the pointwise Euclidean Hadamard product. -/
theorem hadamardProd_assoc {d : ℕ} (a b ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hadamardProd (hadamardProd a b) ψ = hadamardProd a (hadamardProd b ψ) := by
  funext x; ext i; simp [mul_assoc]

@[simp, grind =]
lemma hadamardProd_zero_left {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hadamardProd 0 ψ = 0 := by funext x; ext i; simp

@[simp, grind =]
lemma hadamardProd_zero_right {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hadamardProd b 0 = 0 := by funext x; ext i; simp

/-- Distributivity of `hadamardProd` over vector-field addition on the right. -/
theorem hadamardProd_add {d : ℕ} (b ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hadamardProd b (ψ₁ + ψ₂) = hadamardProd b ψ₁ + hadamardProd b ψ₂ := by
  funext x; ext i; simp [mul_add]

/-- Compatibility of `hadamardProd` with real scalar multiplication on the right. -/
theorem hadamardProd_smul {d : ℕ} (c : ℝ)
    (b ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hadamardProd b (c • ψ) = c • hadamardProd b ψ := by funext x; ext i; simp [mul_left_comm]

/-- If `b x = 0`, then `(hadamardProd b ψ) x = 0` regardless of `ψ`. -/
theorem hadamardProd_eq_zero_of_left_eq_zero {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : b x = 0) : hadamardProd b ψ x = 0 := by ext i; simp [hx]

/-- If `b x i = 0`, then the `i`-th coordinate `(hadamardProd b ψ) x i` vanishes. -/
theorem hadamardProd_apply_eq_zero_of_left_eq_zero {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hx : b x i = 0) : hadamardProd b ψ x i = 0 := by
  simp [hx]

/-- Continuity of `hadamardProd b ψ` from continuity of `b` and `ψ`. -/
theorem continuous_hadamardProd {d : ℕ}
    {b ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : Continuous b) (hψ : Continuous ψ) : Continuous (hadamardProd b ψ) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 _ i).comp hb).mul ((PiLp.continuous_apply 2 _ i).comp hψ)

/-- `ContDiff ℝ k` regularity of `hadamardProd b ψ` from `ContDiff ℝ k` regularity of `b` and
`ψ`. -/
theorem contDiff_hadamardProd {d : ℕ} {k : WithTop ℕ∞}
    {b ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ContDiff ℝ k b) (hψ : ContDiff ℝ k ψ) : ContDiff ℝ k (hadamardProd b ψ) :=
  contDiff_piLp' 2 fun i ↦ ((contDiff_piLp 2).mp hb i).mul ((contDiff_piLp 2).mp hψ i)

private lemma memLp_of_continuous_on_isBounded {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  hf.continuousOn.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure
    Ω.isOpen.measurableSet subset_closure 2

private lemma continuous_gradient_of_contDiff_one {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (∇ u) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hu.continuous_fderiv one_ne_zero)

/-- Canonical scalar `C¹ → W^{1,2}(Ω)` embedding on a bounded open set
`Ω : Opens (EuclideanSpace ℝ (Fin d))`: every `u : EuclideanSpace ℝ (Fin d) → ℝ` satisfying
`ContDiff ℝ 1 u` defines an element of `TauCeti.W1p volume Ω 2` whose value is `u` and whose weak
gradient is the classical gradient `∇ u`. -/
noncomputable def w1pOfContDiffOne {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    TauCeti.W1p volume Ω 2 :=
  let hv := memLp_of_continuous_on_isBounded hΩ hu.continuous
  let hg := memLp_of_continuous_on_isBounded hΩ (continuous_gradient_of_contDiff_one hu)
  TauCeti.W1p.mk (hv.toLp u) (hg.toLp (∇ u)) <| by
    refine (((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu.contDiffOn).congr_ae
      hv.coeFn_toLp.symm).congr_ae_deriv ?_)
    filter_upwards [hg.coeFn_toLp] with x hx using by rw [hx]

/-- Almost everywhere on `Ω`, the value of `w1pOfContDiffOne hΩ hu` equals `u`. -/
theorem value_w1pOfContDiffOne_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    TauCeti.W1p.value (w1pOfContDiffOne hΩ hu) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u := by
  rw [w1pOfContDiffOne, TauCeti.W1p.value_mk]
  exact (memLp_of_continuous_on_isBounded hΩ hu.continuous).coeFn_toLp

/-- Almost everywhere on `Ω`, the weak gradient of `w1pOfContDiffOne hΩ hu` equals the classical
gradient `∇ u`. -/
theorem gradient_w1pOfContDiffOne_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    TauCeti.W1p.gradient (w1pOfContDiffOne hΩ hu) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ u := by
  rw [w1pOfContDiffOne, TauCeti.W1p.gradient_mk]
  exact (memLp_of_continuous_on_isBounded hΩ (continuous_gradient_of_contDiff_one hu)).coeFn_toLp

/-- Almost everywhere on `Ω`, the `j`-th weak partial derivative of `w1pOfContDiffOne hΩ hu` equals
`x ↦ fderiv ℝ u x (EuclideanSpace.single j 1)`. -/
theorem w1pPartialDerivL_w1pOfContDiffOne_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (j : Fin d) :
    TauCeti.PDE.w1pPartialDerivL j (w1pOfContDiffOne hΩ hu) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ fderiv ℝ u x (EuclideanSpace.single j 1) := by
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (w1pOfContDiffOne hΩ hu),
    gradient_w1pOfContDiffOne_ae hΩ hu] with x hx1 hx2
  rw [hx1, hx2, gradient, InnerProductSpace.toDual_symm_apply]

private lemma contDiff_coord_of_contDiff {d : ℕ} {k : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ k u) (i : Fin d) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ u x i) :=
  (contDiff_piLp 2).mp hu i

/-- Canonical vector-valued `C¹ → H¹(Ω; ℝ^d)` embedding on a bounded open set `Ω`: every vector
field `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` satisfying `ContDiff ℝ 1 u` defines
an element of `TauCeti.PDE.SobolevH1Vec Ω`. -/
noncomputable def sobolevH1VecOfContDiffOne {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u) :
    TauCeti.PDE.SobolevH1Vec Ω :=
  WithLp.toLp 2 fun i : Fin d ↦ w1pOfContDiffOne hΩ (contDiff_coord_of_contDiff hu i)

private lemma sobolevH1VecOfContDiffOne_coord {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u) (i : Fin d) :
    sobolevH1VecOfContDiffOne hΩ hu i = w1pOfContDiffOne hΩ (contDiff_coord_of_contDiff hu i) :=
  rfl

/-- Almost everywhere on `Ω`, the `i`-th value component of `sobolevH1VecOfContDiffOne hΩ hu`
equals `x ↦ u x i`. -/
theorem sobolevH1VecValueL_sobolevH1VecOfContDiffOne_ae {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u) (i : Fin d) :
    TauCeti.PDE.sobolevH1VecValueL (sobolevH1VecOfContDiffOne hΩ hu) i =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ u x i := by
  rw [TauCeti.PDE.sobolevH1VecValueL_apply, sobolevH1VecOfContDiffOne_coord]
  exact value_w1pOfContDiffOne_ae hΩ (contDiff_coord_of_contDiff hu i)

private lemma fderiv_coord_apply {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u)
    (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ u y i) x v = (fderiv ℝ u x v) i := by
  let projL : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hfd := (projL.hasFDerivAt.comp x ((hu.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  change fderiv ℝ (projL ∘ u) x v = (fderiv ℝ u x v) i
  rw [hfd, ContinuousLinearMap.comp_apply]; rfl

/-- Almost everywhere on `Ω`, the `(i, j)` weak partial derivative of
`sobolevH1VecOfContDiffOne hΩ hu` equals the classical directional derivative
`x ↦ (fderiv ℝ u x (EuclideanSpace.single j 1)) i`. -/
theorem w1pPartialDerivL_sobolevH1VecOfContDiffOne_ae {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u)
    (i j : Fin d) :
    TauCeti.PDE.w1pPartialDerivL j (sobolevH1VecOfContDiffOne hΩ hu i) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (fderiv ℝ u x (EuclideanSpace.single j 1)) i := by
  rw [sobolevH1VecOfContDiffOne_coord]
  filter_upwards [w1pPartialDerivL_w1pOfContDiffOne_ae hΩ (contDiff_coord_of_contDiff hu i) j]
    with x hx using hx.trans (fderiv_coord_apply hu x (EuclideanSpace.single j 1) i)

/-- Almost everywhere on `Ω`, the `(i, j)` entry of the weak linearized symmetric strain
`sobolevSymmStrainL (sobolevH1VecOfContDiffOne hΩ hu)` equals the classical symmetric strain
`(1 / 2) * ((fderiv ℝ u x e_j) i + (fderiv ℝ u x e_i) j)`. -/
theorem sobolevSymmStrainL_sobolevH1VecOfContDiffOne_ae {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u)
    (i j : Fin d) :
    TauCeti.PDE.sobolevSymmStrainL (sobolevH1VecOfContDiffOne hΩ hu) i j =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (1 / 2 : ℝ) *
        ((fderiv ℝ u x (EuclideanSpace.single j 1)) i +
          (fderiv ℝ u x (EuclideanSpace.single i 1)) j) := by
  rw [TauCeti.PDE.sobolevSymmStrainL_apply]
  let p₁ := TauCeti.PDE.w1pPartialDerivL j (sobolevH1VecOfContDiffOne hΩ hu i)
  let p₂ := TauCeti.PDE.w1pPartialDerivL i (sobolevH1VecOfContDiffOne hΩ hu j)
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (p₁ + p₂), Lp.coeFn_add p₁ p₂,
    w1pPartialDerivL_sobolevH1VecOfContDiffOne_ae hΩ hu i j,
    w1pPartialDerivL_sobolevH1VecOfContDiffOne_ae hΩ hu j i] with x hsmul hadd h1 h2
  change ((1 / 2 : ℝ) • (p₁ + p₂) : Lp ℝ 2 _) x = _
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, smul_eq_mul, h1, h2]

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if `u : ℝ^d → ℝ^d` is `ContDiff ℝ 1` and
vanishes pointwise on `ΓD ⊆ frontier Ω`, then `sobolevH1VecOfContDiffOne _ hu` belongs to the
mixed-Dirichlet Sobolev space `TauCeti.PDE.mixedDirichletSubmodule hd hΩ ΓD`. -/
theorem sobolevH1VecOfContDiffOne_mem_mixedDirichletSubmodule {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u)
    (hu0 : ∀ x ∈ ΓD, u x = 0) :
    sobolevH1VecOfContDiffOne (isBoundedLipschitzDomain_iff.mp hΩ).1 hu ∈
      TauCeti.PDE.mixedDirichletSubmodule hd hΩ ΓD := by
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  rw [TauCeti.PDE.mem_mixedDirichletSubmodule_iff]
  refine PiLp.ext fun i ↦ Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  rw [TauCeti.PDE.vecPartialBoundaryTraceL_apply]
  have hui := contDiff_coord_of_contDiff hu i
  have htr : TauCeti.PDE.frontierTraceEuclidL hd hΩ (sobolevH1VecOfContDiffOne hbdd hu i) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ u x i := by
    rw [sobolevH1VecOfContDiffOne_coord]
    exact TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hui.continuous.continuousOn
      (value_w1pOfContDiffOne_ae hbdd hui)
  have hpart := (TauCeti.PDE.partialBoundaryTraceL_ae_eq hd hΩ ΓD
    (sobolevH1VecOfContDiffOne hbdd hu i)).trans (ae_restrict_of_ae htr)
  have hcl0 : ∀ x ∈ closure ΓD, u x i = 0 :=
    closure_minimal (fun x hx ↦ by change u x i = 0; rw [hu0 x hx, PiLp.zero_apply])
      (isClosed_eq hui.continuous continuous_const)
  have hmem_cl :
      ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD,
        x ∈ closure ΓD ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ae_restrict_of_ae_restrict_of_subset (subset_inter subset_closure hΓD)
      (ae_restrict_mem (isClosed_closure.measurableSet.inter isClosed_frontier.measurableSet))
  filter_upwards [hpart, hmem_cl] with x hx hxcl
  rw [hx, hcl0 x hxcl.1, Pi.zero_apply]

/-- **Hadamard-product ResNet admissibility in `H¹_{Γ_D}(Ω; ℝ^d)`**: on any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), if the scalar activation `σ : ℝ → ℝ` is `C¹`, the smooth distance/cutoff factor
`b : ℝ^d → ℝ^d` is `C¹` and vanishes on `ΓD ⊆ frontier Ω`, and `Φ : ResNet d N d L` is any residual
neural network, then `hadamardProd b (Φ.evalEuclid σ)` defines an element of
`TauCeti.PDE.mixedDirichletSubmodule hd hΩ ΓD`. -/
theorem hadamardProd_resNet_mem_mixedDirichletSubmodule {d N L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : ContDiff ℝ 1 b)
    (hb0 : ∀ x ∈ ΓD, b x = 0) (Φ : ResNet d N d L) :
    sobolevH1VecOfContDiffOne (isBoundedLipschitzDomain_iff.mp hΩ).1
      (contDiff_hadamardProd hb (Φ.contDiff_evalEuclid hσ)) ∈
      TauCeti.PDE.mixedDirichletSubmodule hd hΩ ΓD :=
  sobolevH1VecOfContDiffOne_mem_mixedDirichletSubmodule hd hΩ hΓD
    (contDiff_hadamardProd hb (Φ.contDiff_evalEuclid hσ))
    fun _ hx ↦ hadamardProd_eq_zero_of_left_eq_zero (Φ.evalEuclid σ) (hb0 _ hx)

/-- **Hadamard-product BlockResNet admissibility in `H¹_{Γ_D}(Ω; ℝ^d)`**: on any bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`), if `σ : ℝ → ℝ` is `C¹`, `b : ℝ^d → ℝ^d` is `C¹` and vanishes on
`ΓD ⊆ frontier Ω`, and `B : BlockResNet d midDim inWidth inDepth parWidth parDepth d numBlocks` is
any parallel block residual neural network, then `hadamardProd b (B.evalEuclid σ)` defines an
element of `TauCeti.PDE.mixedDirichletSubmodule hd hΩ ΓD`. -/
theorem hadamardProd_blockResNet_mem_mixedDirichletSubmodule
    {d midDim inWidth inDepth parWidth parDepth numBlocks : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : ContDiff ℝ 1 b)
    (hb0 : ∀ x ∈ ΓD, b x = 0)
    (B : BlockResNet d midDim inWidth inDepth parWidth parDepth d numBlocks) :
    sobolevH1VecOfContDiffOne (isBoundedLipschitzDomain_iff.mp hΩ).1
      (contDiff_hadamardProd hb (B.contDiff_evalEuclid hσ)) ∈
      TauCeti.PDE.mixedDirichletSubmodule hd hΩ ΓD :=
  sobolevH1VecOfContDiffOne_mem_mixedDirichletSubmodule hd hΩ hΓD
    (contDiff_hadamardProd hb (B.contDiff_evalEuclid hσ))
    fun _ hx ↦ hadamardProd_eq_zero_of_left_eq_zero (B.evalEuclid σ) (hb0 _ hx)

end HadamardAndSobolev

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private def benchmarkCutoffBall2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)

private lemma contDiff_benchmarkCutoffBall2 {k : WithTop ℕ∞} :
    ContDiff ℝ k benchmarkCutoffBall2 :=
  contDiff_piLp' 2 fun _ ↦
    contDiff_const.sub (((contDiff_piLp_apply 2).pow 2).add ((contDiff_piLp_apply 2).pow 2))

private lemma benchmarkCutoffBall2_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    benchmarkCutoffBall2 x = 0 := by
  rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
  have hn : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at hn
  ext i; simp [benchmarkCutoffBall2, hn]

private lemma fderiv_coord0_apply_e0 {f : EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f 0)
    (h1d : HasDerivAt (fun t : ℝ ↦ f (t • EuclideanSpace.single 0 1)) c 0) :
    fderiv ℝ f 0 (EuclideanSpace.single 0 1) = c := by
  let γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
  have hf' : HasFDerivAt f (fderiv ℝ f 0) (γ 0) := by
    rw [show γ 0 = 0 by simp [γ]]; exact hf.hasFDerivAt
  have hγ' : HasDerivAt γ (EuclideanSpace.single 0 1) 0 := by
    simpa [γ] using γ.hasDerivAt (x := 0)
  exact (hf'.comp_hasDerivAt 0 hγ').unique h1d

private lemma single0_coord (t : ℝ) :
    (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = t ∧
      (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by
  have h0 : ⟪t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = t := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp
  have h1 : ⟪t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp [EuclideanSpace.single]
  rw [EuclideanSpace.inner_single_right, one_mul] at h0 h1
  exact ⟨h0, h1⟩

private lemma lp2_ne_zero_of_continuous_pos_at_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g) (hg0 : g 0 ≠ 0)
    (hae : p =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g) :
    p ≠ 0 := by
  intro hp0
  have hae0 := hae.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hp0)
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | g x ≠ 0} :=
    isOpen_ne_fun hg_cont continuous_const
  have hpos := (Ω.isOpen.inter hopen).measure_pos volume ⟨0, h0, hg0⟩
  have h1 : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {x | g x ≠ 0} = 0 :=
    ae_iff.mp hae0
  rw [Measure.restrict_apply hopen.measurableSet, inter_comm] at h1
  exact hpos.ne' h1

private lemma hadamard_ball_nontrivial_and_strain_ne_zero
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hψ : ContDiff ℝ 1 ψ)
    {a c : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (heval : ∀ x : EuclideanSpace ℝ (Fin 2), ψ x 0 = a * x 0 + c) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := isBounded_ball
    let hu := contDiff_hadamardProd (contDiff_benchmarkCutoffBall2 (k := 1)) hψ
    let u := sobolevH1VecOfContDiffOne hbdd hu
    u ≠ 0 ∧ TauCeti.PDE.sobolevSymmStrainL u ≠ 0 := by
  intro Ω hbdd hu u
  have hval_coord : ∀ x : EuclideanSpace ℝ (Fin 2),
      hadamardProd benchmarkCutoffBall2 ψ x 0 =
        (1 - (x 0 ^ 2 + x 1 ^ 2)) * (a * x 0 + c) := fun x ↦ by
    rw [hadamardProd_apply, heval x]; rfl
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    mem_ball_self zero_lt_one
  refine ⟨fun hu0 ↦ ?_, fun hs0 ↦ ?_⟩
  · have hval0 : TauCeti.PDE.sobolevH1VecValueL u 0 = 0 := by rw [hu0, map_zero, PiLp.zero_apply]
    have hpos : hadamardProd benchmarkCutoffBall2 ψ 0 0 ≠ 0 := by
      rw [hval_coord 0]; simpa using hc
    exact lp2_ne_zero_of_continuous_pos_at_zero h0_mem
      (contDiff_coord_of_contDiff hu 0).continuous hpos
      (sobolevH1VecValueL_sobolevH1VecOfContDiffOne_ae hbdd hu 0) hval0
  · have hs00 : TauCeti.PDE.w1pPartialDerivL 0 (u 0) = 0 := by
      rw [← TauCeti.PDE.sobolevSymmStrainL_diag u 0, hs0, PiLp.zero_apply, PiLp.zero_apply]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (fderiv ℝ (hadamardProd benchmarkCutoffBall2 ψ) x (EuclideanSpace.single 0 1)) 0
    let applyE0 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single 0 1)
    let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hg_cont : Continuous g :=
      proj0.continuous.comp (applyE0.continuous.comp (hu.continuous_fderiv one_ne_zero))
    have hg0 : g 0 = a := by
      change (fderiv ℝ (hadamardProd benchmarkCutoffBall2 ψ) 0 (EuclideanSpace.single 0 1)) 0 = a
      rw [← fderiv_coord_apply hu 0 (EuclideanSpace.single 0 1) 0]
      refine fderiv_coord0_apply_e0
        ((contDiff_coord_of_contDiff hu 0).differentiable one_ne_zero 0) ?_
      have h1d_eq : (fun t : ℝ ↦
          hadamardProd benchmarkCutoffBall2 ψ (t • EuclideanSpace.single 0 1) 0) =
          fun t : ℝ ↦ (1 - t ^ 2) * (a * t + c) := by
        ext t; obtain ⟨hc0, hc1⟩ := single0_coord t; rw [hval_coord, hc0, hc1]; ring
      rw [h1d_eq]
      have hd_left : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - (2 : ℝ) * (0 : ℝ) ^ (2 - 1)) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow 2 (0 : ℝ))
      have hd_right : HasDerivAt (fun t : ℝ ↦ a * t + c) (a * 1 + 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul a).add (hasDerivAt_const (0 : ℝ) c)
      simpa using hd_left.fun_mul hd_right
    exact lp2_ne_zero_of_continuous_pos_at_zero h0_mem hg_cont (by rwa [hg0])
      (w1pPartialDerivL_sobolevH1VecOfContDiffOne_ae hbdd hu 0 0) hs00

/-- **Intended-domain witness 1 (`Real.tanh`-activated Hadamard `ResNet` in `H¹_{∂Ω}(B(0, 1); ℝ²)`
with nonzero symmetric strain)**: on `Ω = B(0, 1) ⊆ ℝ²`, there exist a smooth cutoff `b` vanishing
on `∂Ω` and `Φ : ResNet 2 2 2 1` whose `Real.tanh` Hadamard ansatz lies in
`mixedDirichletSubmodule _ _ (frontier Ω)`, is nonzero in `H¹(Ω; ℝ²)`, and has nonzero symmetric
strain. -/
theorem exists_nontrivial_hadamard_resNet_tanh_mixedDirichlet :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (by decide) le_rfl le_rfl
        zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
    ∃ (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hb : ContDiff ℝ 1 b) (Φ : ResNet 2 2 2 1),
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), b x = 0) ∧
      let u := sobolevH1VecOfContDiffOne (isBoundedLipschitzDomain_iff.mp hLip).1
        (contDiff_hadamardProd hb (Φ.contDiff_evalEuclid (contDiff_tanh (k := 1))))
      u ∈ TauCeti.PDE.mixedDirichletSubmodule (by decide) hLip
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        u ≠ 0 ∧ TauCeti.PDE.sobolevSymmStrainL u ≠ 0 := by
  intro Ω hLip; let L₀ : ResNetLayer 2 := ⟨0, fun _ ↦ 1⟩
  let Φ : ResNet 2 2 2 1 := ⟨1, fun _ ↦ L₀, 1⟩
  refine ⟨benchmarkCutoffBall2, contDiff_benchmarkCutoffBall2, Φ,
    fun _ hx ↦ benchmarkCutoffBall2_eq_zero_on_frontier hx,
    hadamardProd_resNet_mem_mixedDirichletSubmodule (by decide) hLip Subset.rfl
      (contDiff_tanh (k := 1)) contDiff_benchmarkCutoffBall2
      (fun _ hx ↦ benchmarkCutoffBall2_eq_zero_on_frontier hx) Φ, ?_⟩
  exact hadamard_ball_nontrivial_and_strain_ne_zero (a := 1) (c := Real.tanh 1)
    (Φ.contDiff_evalEuclid (contDiff_tanh (k := 1)))
    (tanh_pos_of_pos zero_lt_one).ne' one_ne_zero fun x ↦ by
      simp [Φ, L₀, ResNet.evalEuclid_apply, ResNet.eval_def, ResNet.evalHidden_succ,
        ResNet.evalHidden_zero, ResNetLayer.eval_apply, Matrix.transpose_one, Matrix.one_mulVec]

/-- **Intended-domain witness 2 (`reluPow 2`-activated Hadamard `BlockResNet` in
`H¹_{∂Ω}(B(0, 1); ℝ²)` with nonzero symmetric strain)**: on `Ω = B(0, 1) ⊆ ℝ²`, there exist a smooth
cutoff `b` vanishing on `∂Ω` and `B : BlockResNet 2 2 2 1 2 1 2 2` whose `reluPow 2` Hadamard ansatz
lies in `mixedDirichletSubmodule _ _ (frontier Ω)`, is nonzero in `H¹(Ω; ℝ²)`, and has nonzero
symmetric strain. -/
theorem exists_nontrivial_hadamard_blockResNet_reluPow_two_mixedDirichlet :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (by decide) le_rfl le_rfl
        zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
    ∃ (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hb : ContDiff ℝ 1 b) (B : BlockResNet 2 2 2 1 2 1 2 2),
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), b x = 0) ∧
      let u := sobolevH1VecOfContDiffOne (isBoundedLipschitzDomain_iff.mp hLip).1
        (contDiff_hadamardProd hb (B.contDiff_evalEuclid contDiff_one_reluPow_two))
      u ∈ TauCeti.PDE.mixedDirichletSubmodule (by decide) hLip
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        u ≠ 0 ∧ TauCeti.PDE.sobolevSymmStrainL u ≠ 0 := by
  intro Ω hLip; let L₀ : ResNetLayer 2 := ⟨0, fun _ ↦ 1⟩
  let Φ_in : ResNet 2 2 2 1 := ⟨1, fun _ ↦ L₀, 1⟩
  let Φ_par : ResNet 2 2 2 1 := ⟨1, fun _ ↦ ⟨0, 0⟩, 1⟩
  let B : BlockResNet 2 2 2 1 2 1 2 2 := ⟨Φ_in, fun _ ↦ Φ_par⟩
  refine ⟨benchmarkCutoffBall2, contDiff_benchmarkCutoffBall2, B,
    fun _ hx ↦ benchmarkCutoffBall2_eq_zero_on_frontier hx,
    hadamardProd_blockResNet_mem_mixedDirichletSubmodule (by decide) hLip Subset.rfl
      contDiff_one_reluPow_two contDiff_benchmarkCutoffBall2
      (fun _ hx ↦ benchmarkCutoffBall2_eq_zero_on_frontier hx) B, ?_⟩
  have hr1 : reluPow 2 1 = 1 := by rw [reluPow_eq_pow_of_nonneg 2 zero_le_one, one_pow]
  have hr0 : reluPow 2 0 = 0 := reluPow_apply_zero two_ne_zero
  exact hadamard_ball_nontrivial_and_strain_ne_zero (a := 2) (c := 2)
    (B.contDiff_evalEuclid contDiff_one_reluPow_two) two_ne_zero two_ne_zero fun x ↦ by
      simp [B, Φ_in, Φ_par, L₀, BlockResNet.evalEuclid_apply, BlockResNet.eval_apply,
        ResNet.eval_def, ResNet.evalHidden_succ, ResNet.evalHidden_zero, ResNetLayer.eval_apply,
        Matrix.transpose_one, Matrix.one_mulVec, Matrix.zero_mulVec, hr1, hr0]

/-- **Activation regularity sharpness (`relu` vs `reluPow 2` and `Real.tanh`)**: `relu = reluPow 1`
is neither `C¹` (`¬ ContDiff ℝ 1 relu`) nor differentiable at `0` (with piecewise constant
derivatives `0` on `(-∞, 0)` and `1` on `(0, ∞)`), whereas `reluPow 2` is `C¹` (`ContDiff ℝ 1`) but
not `C²` (`¬ ContDiff ℝ 2 (reluPow 2)`), and `Real.tanh` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem relu_vs_smooth_activation_sharpness :
    ¬ ContDiff ℝ 1 relu ∧
      ¬ DifferentiableAt ℝ relu 0 ∧
      ContDiff ℝ 1 (reluPow 2) ∧
      ¬ ContDiff ℝ 2 (reluPow 2) ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) Real.tanh := by
  have hnot_c1_relu : ¬ ContDiff ℝ 1 relu := fun hc ↦
    not_differentiableAt_relu_zero ((hc.differentiable one_ne_zero) 0)
  have hnot_c2_relu2 : ¬ ContDiff ℝ 2 (reluPow 2) := by
    intro hc2
    have hd_deriv : Differentiable ℝ (deriv (reluPow 2)) := hc2.differentiable_deriv_two
    have hderiv_eq : deriv (reluPow 2) = fun x ↦ (2 : ℝ) * relu x := by
      ext x; simpa [reluPow_one] using (hasDerivAt_reluPow (α := 2) le_rfl x).deriv
    rw [hderiv_eq] at hd_deriv
    have hmul := (hd_deriv 0).const_mul (1 / 2 : ℝ)
    rw [show (fun x : ℝ ↦ (1 / 2 : ℝ) * ((2 : ℝ) * relu x)) = relu by ext x; ring] at hmul
    exact not_differentiableAt_relu_zero hmul
  exact ⟨hnot_c1_relu, not_differentiableAt_relu_zero, contDiff_one_reluPow_two, hnot_c2_relu2,
    contDiff_tanh⟩

end Witnesses

end NeuralNetwork
