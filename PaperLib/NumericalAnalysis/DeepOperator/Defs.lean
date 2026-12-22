module

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Deep Operator Networks: Sensor Encoders, Uniform MLPs, and Smooth Realizations

This module develops foundational domain-agnostic infrastructure for Deep Operator Networks
(DeepONets) on top of `PaperLib.NumericalAnalysis.NeuralNetwork.Defs` and
`PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed`:

1. **Sensor evaluation encoders (`sensorEncode`, `scalarSensorEncode`)**: flatten evaluations of a
   vector-valued field `g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` across `N`
   prescribed sensor locations in `EuclideanSpace ℝ (Fin d)` into `Fin (N * m) → ℝ` via
   `finProdFinEquiv : Fin N × Fin m ≃ Fin (N * m)`, establishing linearity, squared Euclidean norm
   preservation across sensors, kernel characterization (`sensorEncode sensors g = 0 ↔ ∀ k,
   g (sensors k) = 0`), and compatibility with scalar sensor evaluation (`m = 1`).
2. **Node-layer depth, uniform-width MLPs, and exact parameter-count laws**: define the total
   node-layer depth `nodeDepth Φ = Φ.dims.length` (`= Φ.hiddenLength + 2`) alongside the canonical
   uniform-width multi-layer perceptron `uniformMLP inDim width outDim hiddenLayers`, proving its
   structural invariants, exact hidden-layer parameter-count formula
   `width * (inDim + 1) + h * (width * (width + 1)) + outDim * (width + 1)`, invariance across
   arbitrary networks with uniform hidden widths, and the `2 * (width * (width + 1))` discrepancy
   between node-layer depth and hidden-layer count conventions.
3. **Scalar and vector-valued DeepONets (`DeepONet`)**: bundle dimension-compatible branch and trunk
   `NeuralNetwork.ANN` subnetworks with latent width `latentPerCoord` per output coordinate,
   defining the block inner-product readout `DeepONet.eval` into `EuclideanSpace ℝ (Fin outDim)` and
   scalar readout `DeepONet.evalScalar` (`outDim = 1`), proving coincidence of the scalar full dot
   product with coordinate `0` of the block readout, continuity, spatial and joint `ContDiff ℝ k`
   smoothness (including `ContDiff ℝ ⊤` for `Real.tanh`), uniform-width parameter counts, and
   concrete non-degenerate two-dimensional witnesses.

## Main declarations

- **Sensor evaluation encoders**:
  `DeepOperator.sensorEncode`, `DeepOperator.sensorEncode_eq_zero_iff`,
  `DeepOperator.sensorEncode_norm_sq`, `DeepOperator.scalarSensorEncode`,
  `DeepOperator.scalarSensorEncode_eq_zero_iff`, `DeepOperator.castVec_sensorEncode_one`.
- **Node-layer depth and uniform-width MLPs**:
  `DeepOperator.nodeDepth`, `DeepOperator.nodeDepth_eq_hiddenLength_add_two`,
  `DeepOperator.dims_eq_inDim_cons_hiddenDim_append`,
  `DeepOperator.uniformMLPChain`, `DeepOperator.uniformMLP`,
  `DeepOperator.uniformMLP_length`, `DeepOperator.uniformMLP_hiddenLength`,
  `DeepOperator.uniformMLP_dims`, `DeepOperator.uniformMLP_hasPosDims`,
  `DeepOperator.uniformMLP_paramCount_succ`,
  `DeepOperator.uniformMLP_paramCount_of_three_le_nodeDepth`,
  `DeepOperator.uniformMLP_paramCount_hidden_eq_nodeDepth_add`,
  `DeepOperator.paramCount_eq_of_hiddenDim_replicate`,
  `DeepOperator.paramCount_eq_of_nodeDepth`.
- **Scalar and vector-valued DeepONets**:
  `DeepOperator.DeepONet`, `DeepOperator.DeepONet.paramCount`,
  `DeepOperator.DeepONet.uniform`, `DeepOperator.DeepONet.paramCount_uniform`,
  `DeepOperator.DeepONet.paramCount_of_hiddenDim_replicate`,
  `DeepOperator.DeepONet.branchEval`, `DeepOperator.DeepONet.trunkEval`,
  `DeepOperator.DeepONet.evalCoord`, `DeepOperator.DeepONet.eval`,
  `DeepOperator.DeepONet.evalScalar`, `DeepOperator.DeepONet.evalScalar_eq_eval_zero`,
  `DeepOperator.DeepONet.continuous_eval`, `DeepOperator.DeepONet.contDiff_eval`,
  `DeepOperator.DeepONet.contDiff_eval_uncurry`, `DeepOperator.DeepONet.contDiff_eval_tanh`,
  `DeepOperator.DeepONet.contDiff_evalScalar`.
- **Non-vacuity and architectural witnesses**:
  `DeepOperator.exists_nontrivial_deepONet`,
  `DeepOperator.exists_deepONet_nonconst_eval`,
  `DeepOperator.exists_uniform_deepONet_paramCount`.

## References

* Ottar Hellan, *Mesh motion in fluid-structure interaction with deep operator networks*,
  arXiv:2402.00774 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DeepOperator

/-! ### Sensor Evaluation Encoders -/

section SensorEncoding

variable {N d m : ℕ}

/-- Encode evaluations of a vector-valued field
`g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` across `N` sensor locations
`sensors : Fin N → EuclideanSpace ℝ (Fin d)` into a flattened coordinate vector `Fin (N * m) → ℝ`
via `finProdFinEquiv : Fin N × Fin m ≃ Fin (N * m)`. -/
def sensorEncode (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) : Fin (N * m) → ℝ :=
  fun q ↦ g (sensors (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2

lemma sensorEncode_def (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    sensorEncode sensors g =
      fun q ↦ g (sensors (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2 := rfl

@[simp, grind =]
lemma sensorEncode_apply (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (q : Fin (N * m)) :
    sensorEncode sensors g q =
      g (sensors (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2 := rfl

/-- Row-major evaluation of `sensorEncode` at `finProdFinEquiv (k, j)` returns `g (sensors k) j`. -/
@[grind =]
lemma sensorEncode_finProdFinEquiv (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (k : Fin N) (j : Fin m) :
    sensorEncode sensors g (finProdFinEquiv (k, j)) = g (sensors k) j := by simp

@[simp, grind =]
lemma sensorEncode_zero (sensors : Fin N → EuclideanSpace ℝ (Fin d)) :
    sensorEncode sensors (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) = 0 := rfl

@[simp, grind =]
lemma sensorEncode_add (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    sensorEncode sensors (g₁ + g₂) = sensorEncode sensors g₁ + sensorEncode sensors g₂ := rfl

@[simp, grind =]
lemma sensorEncode_sub (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    sensorEncode sensors (g₁ - g₂) = sensorEncode sensors g₁ - sensorEncode sensors g₂ := rfl

@[simp, grind =]
lemma sensorEncode_neg (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    sensorEncode sensors (-g) = -sensorEncode sensors g := rfl

@[simp, grind =]
lemma sensorEncode_smul (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    sensorEncode sensors (c • g) = c • sensorEncode sensors g := rfl

/-- The sum of squared entries of `sensorEncode sensors g` equals the sum of squared Euclidean
norms of `g` across all `N` sensor locations. -/
theorem sensorEncode_norm_sq (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    ∑ q : Fin (N * m), (sensorEncode sensors g q) ^ 2 = ∑ k : Fin N, ‖g (sensors k)‖ ^ 2 := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [sensorEncode_finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ (EuclideanSpace.real_norm_sq_eq (g (sensors k))).symm

/-- `sensorEncode sensors g` vanishes if and only if `g` vanishes at every sensor location. -/
theorem sensorEncode_eq_zero_iff (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    sensorEncode sensors g = 0 ↔ ∀ k : Fin N, g (sensors k) = 0 := by
  refine ⟨fun h k ↦ ?_, fun h ↦ by ext q; simp [h]⟩
  ext j
  simpa using congrFun h (finProdFinEquiv (k, j))

/-- Two fields have identical `sensorEncode` vectors if and only if they agree at every sensor. -/
theorem sensorEncode_eq_iff (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    sensorEncode sensors g₁ = sensorEncode sensors g₂ ↔
      ∀ k : Fin N, g₁ (sensors k) = g₂ (sensors k) := by
  rw [← sub_eq_zero, ← sensorEncode_sub, sensorEncode_eq_zero_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

/-- Encode evaluations of a scalar field `g : EuclideanSpace ℝ (Fin d) → ℝ` across `N` sensor
locations `sensors : Fin N → EuclideanSpace ℝ (Fin d)` into `Fin N → ℝ`. -/
def scalarSensorEncode (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Fin N → ℝ :=
  fun k ↦ g (sensors k)

lemma scalarSensorEncode_def (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarSensorEncode sensors g = fun k ↦ g (sensors k) := rfl

@[simp, grind =]
lemma scalarSensorEncode_apply (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin N) :
    scalarSensorEncode sensors g k = g (sensors k) := rfl

@[simp, grind =]
lemma scalarSensorEncode_zero (sensors : Fin N → EuclideanSpace ℝ (Fin d)) :
    scalarSensorEncode sensors (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := rfl

@[simp, grind =]
lemma scalarSensorEncode_add (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarSensorEncode sensors (g₁ + g₂) =
      scalarSensorEncode sensors g₁ + scalarSensorEncode sensors g₂ := rfl

@[simp, grind =]
lemma scalarSensorEncode_sub (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarSensorEncode sensors (g₁ - g₂) =
      scalarSensorEncode sensors g₁ - scalarSensorEncode sensors g₂ := rfl

@[simp, grind =]
lemma scalarSensorEncode_neg (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarSensorEncode sensors (-g) = -scalarSensorEncode sensors g := rfl

@[simp, grind =]
lemma scalarSensorEncode_smul (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarSensorEncode sensors (c • g) = c • scalarSensorEncode sensors g := rfl

/-- `scalarSensorEncode sensors g` vanishes if and only if `g` vanishes at every sensor. -/
theorem scalarSensorEncode_eq_zero_iff (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarSensorEncode sensors g = 0 ↔ ∀ k : Fin N, g (sensors k) = 0 := by
  simp [funext_iff]

/-- Compatibility between `sensorEncode` in the one-component case `m = 1` and
`scalarSensorEncode`: transporting `Fin (N * 1) → ℝ` along `(Nat.mul_one N).symm` recovers scalar
sensor evaluation of the `0`-th coordinate. -/
theorem castVec_sensorEncode_one (sensors : Fin N → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)) :
    NeuralNetwork.castVec (Nat.mul_one N).symm (sensorEncode sensors G) =
      scalarSensorEncode sensors (fun x ↦ G x 0) := by
  ext k
  have hk : k.cast (Nat.mul_one N).symm = finProdFinEquiv (k, (0 : Fin 1)) := by
    ext; simp [finProdFinEquiv]
  simp [hk]

end SensorEncoding

/-! ### Node-Layer Depth, Uniform-Width MLPs, and Parameter-Count Laws -/

section UniformMLP

/-- Total number of node layers `Φ.dims.length` of an `ANN` (counting input layer, all hidden
layers, and output layer). -/
def nodeDepth (Φ : NeuralNetwork.ANN) : ℕ := Φ.dims.length

lemma nodeDepth_def (Φ : NeuralNetwork.ANN) : nodeDepth Φ = Φ.dims.length := rfl

@[simp, grind =]
lemma nodeDepth_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    nodeDepth (NeuralNetwork.ANN.single L) = 2 := rfl

/-- Every `ANN` has affine depth `Φ.length = Φ.hiddenLength + 1`. -/
theorem length_eq_hiddenLength_add_one (Φ : NeuralNetwork.ANN) :
    Φ.length = Φ.hiddenLength + 1 := by
  have hpos := Φ.one_le_length; rw [Φ.hiddenLength_def]; omega

/-- The node-layer depth of any `ANN` equals `Φ.length + 1`. -/
theorem nodeDepth_eq_length_add_one (Φ : NeuralNetwork.ANN) : nodeDepth Φ = Φ.length + 1 :=
  Φ.length_dims

/-- Fundamental depth identity relating node-layer depth and hidden-layer count:
`nodeDepth Φ = Φ.hiddenLength + 2`. -/
theorem nodeDepth_eq_hiddenLength_add_two (Φ : NeuralNetwork.ANN) :
    nodeDepth Φ = Φ.hiddenLength + 2 := by
  rw [nodeDepth_eq_length_add_one, length_eq_hiddenLength_add_one]

/-- Every `ANN` has at least two node layers (`2 ≤ nodeDepth Φ`). -/
theorem two_le_nodeDepth (Φ : NeuralNetwork.ANN) : 2 ≤ nodeDepth Φ := Φ.two_le_length_dims

/-- Recovering the hidden-layer count from the node-layer depth:
`Φ.hiddenLength = nodeDepth Φ - 2`. -/
theorem hiddenLength_eq_nodeDepth_sub_two (Φ : NeuralNetwork.ANN) :
    Φ.hiddenLength = nodeDepth Φ - 2 := by
  rw [nodeDepth_eq_hiddenLength_add_two]; omega

private lemma chain_dims_eq_cons_hiddenDim_append {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) :
    c.dims = m :: (c.hiddenDim ++ [n]) := by
  cases c with
  | single _ => rfl
  | cons _ tail =>
    rw [NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.hiddenDim_cons]
    congr 1
    have hlast := List.dropLast_append_getLast tail.dims_ne_nil
    rw [tail.getLast_dims] at hlast
    exact hlast.symm

/-- Decomposition of the dimension tuple `Φ.dims` of any `ANN` into its input dimension,
hidden-dimension list, and output dimension. -/
theorem dims_eq_inDim_cons_hiddenDim_append (Φ : NeuralNetwork.ANN) :
    Φ.dims = Φ.inDim :: (Φ.hiddenDim ++ [Φ.outDim]) :=
  chain_dims_eq_cons_hiddenDim_append Φ.chain

/-- Canonical `ANNChain` for a uniform-width multi-layer perceptron with input dimension `inDim`,
hidden width `width`, output dimension `outDim`, and `hiddenLayers` hidden layers (`0` hidden
layers gives a single zero affine layer `[inDim, outDim]`). -/
def uniformMLPChain (inDim width outDim : ℕ) : ℕ → NeuralNetwork.ANNChain inDim outDim
  | 0 => NeuralNetwork.ANNChain.single ⟨0, 0⟩
  | h + 1 =>
    NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer inDim width)
      (uniformMLPChain width width outDim h)

@[simp, grind =]
lemma uniformMLPChain_zero (inDim width outDim : ℕ) :
    uniformMLPChain inDim width outDim 0 = NeuralNetwork.ANNChain.single ⟨0, 0⟩ := rfl

@[simp, grind =]
lemma uniformMLPChain_succ (inDim width outDim h : ℕ) :
    uniformMLPChain inDim width outDim (h + 1) =
      NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer inDim width)
        (uniformMLPChain width width outDim h) := rfl

@[simp, grind =]
theorem uniformMLPChain_length (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLPChain inDim width outDim hiddenLayers).length = hiddenLayers + 1 := by
  induction hiddenLayers generalizing inDim with
  | zero => rfl
  | succ h ih => simp [ih]

@[simp, grind =]
theorem uniformMLPChain_hiddenLength (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLPChain inDim width outDim hiddenLayers).hiddenLength = hiddenLayers := by
  rw [NeuralNetwork.ANNChain.hiddenLength_def, uniformMLPChain_length]
  omega

@[simp, grind =]
theorem uniformMLPChain_dims (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLPChain inDim width outDim hiddenLayers).dims =
      inDim :: (List.replicate hiddenLayers width ++ [outDim]) := by
  induction hiddenLayers generalizing inDim with
  | zero => rfl
  | succ h ih => simp [ih, List.replicate_succ]

@[simp, grind =]
theorem uniformMLPChain_hiddenDim (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLPChain inDim width outDim hiddenLayers).hiddenDim =
      List.replicate hiddenLayers width := by
  rw [NeuralNetwork.ANNChain.hiddenDim_def, uniformMLPChain_dims, List.tail_cons,
    List.dropLast_append_of_ne_nil (by simp)]
  simp

/-- Bundled canonical uniform-width multi-layer perceptron `ANN` with input dimension `inDim`,
hidden-layer width `width`, output dimension `outDim`, and `hiddenLayers` hidden layers. -/
def uniformMLP (inDim width outDim hiddenLayers : ℕ) : NeuralNetwork.ANN :=
  ⟨inDim, outDim, uniformMLPChain inDim width outDim hiddenLayers⟩

lemma uniformMLP_def (inDim width outDim hiddenLayers : ℕ) :
    uniformMLP inDim width outDim hiddenLayers =
      ⟨inDim, outDim, uniformMLPChain inDim width outDim hiddenLayers⟩ := rfl

/-- Input dimension of `uniformMLP`. -/
@[simp, grind =]
theorem uniformMLP_inDim (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).inDim = inDim := rfl

/-- Output dimension of `uniformMLP`. -/
@[simp, grind =]
theorem uniformMLP_outDim (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).outDim = outDim := rfl

@[simp, grind =]
lemma uniformMLP_chain (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).chain =
      uniformMLPChain inDim width outDim hiddenLayers := rfl

/-- A `uniformMLP` with `hiddenLayers` hidden layers has `hiddenLayers + 1` affine layers. -/
@[simp, grind =]
theorem uniformMLP_length (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).length = hiddenLayers + 1 :=
  uniformMLPChain_length inDim width outDim hiddenLayers

/-- A `uniformMLP` constructed with parameter `hiddenLayers` has hidden length `hiddenLayers`. -/
@[simp, grind =]
theorem uniformMLP_hiddenLength (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).hiddenLength = hiddenLayers :=
  uniformMLPChain_hiddenLength inDim width outDim hiddenLayers

/-- Node-layer depth of `uniformMLP`: `hiddenLayers + 2` node layers. -/
@[simp, grind =]
theorem uniformMLP_nodeDepth (inDim width outDim hiddenLayers : ℕ) :
    nodeDepth (uniformMLP inDim width outDim hiddenLayers) = hiddenLayers + 2 := by
  rw [nodeDepth_eq_hiddenLength_add_two, uniformMLP_hiddenLength]

/-- Dimension tuple `[inDim, width, ..., width, outDim]` of `uniformMLP`. -/
@[simp, grind =]
theorem uniformMLP_dims (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).dims =
      inDim :: (List.replicate hiddenLayers width ++ [outDim]) :=
  uniformMLPChain_dims inDim width outDim hiddenLayers

/-- Hidden-layer dimension list `List.replicate hiddenLayers width` of `uniformMLP`. -/
@[simp, grind =]
theorem uniformMLP_hiddenDim (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).hiddenDim =
      List.replicate hiddenLayers width :=
  uniformMLPChain_hiddenDim inDim width outDim hiddenLayers

/-- Exact characterization of strictly positive layer dimensions for `uniformMLP`. -/
@[simp, grind =]
theorem uniformMLP_hasPosDims_iff (inDim width outDim hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).HasPosDims ↔
      0 < inDim ∧ (0 < hiddenLayers → 0 < width) ∧ 0 < outDim := by
  rw [NeuralNetwork.ANN.hasPosDims_def, uniformMLP_dims]
  simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨h inDim (Or.inl rfl), fun hh ↦ ?_, h outDim (Or.inr (Or.inr rfl))⟩
    exact h width (Or.inr (Or.inl ⟨hh.ne', rfl⟩))
  · rintro ⟨hin, hw, hout⟩ d (rfl | ⟨hne, rfl⟩ | rfl)
    · exact hin
    · exact hw (Nat.pos_of_ne_zero hne)
    · exact hout

/-- When `inDim`, `width`, and `outDim` are strictly positive, `uniformMLP` has strictly positive
layer dimensions for every hidden-layer count `hiddenLayers`. -/
theorem uniformMLP_hasPosDims {inDim width outDim : ℕ}
    (hin : 0 < inDim) (hw : 0 < width) (hout : 0 < outDim) (hiddenLayers : ℕ) :
    (uniformMLP inDim width outDim hiddenLayers).HasPosDims :=
  (uniformMLP_hasPosDims_iff inDim width outDim hiddenLayers).mpr ⟨hin, fun _ ↦ hw, hout⟩

/-- Parameter count of a `uniformMLP` with `0` hidden layers (a single affine layer). -/
@[simp, grind =]
theorem uniformMLP_paramCount_zero (inDim width outDim : ℕ) :
    (uniformMLP inDim width outDim 0).paramCount = outDim * (inDim + 1) := rfl

/-- Exact parameter-count law for a `uniformMLP` with `h + 1 ≥ 1` hidden layers of width `width`:
input layer `width * (inDim + 1)`, `h` interior hidden-to-hidden layers `h * (width * (width + 1))`,
and readout layer `outDim * (width + 1)`. -/
@[simp, grind =]
theorem uniformMLP_paramCount_succ (inDim width outDim h : ℕ) :
    (uniformMLP inDim width outDim (h + 1)).paramCount =
      width * (inDim + 1) + h * (width * (width + 1)) + outDim * (width + 1) := by
  induction h generalizing inDim with
  | zero =>
    simp [uniformMLP_def]
  | succ h' ih =>
    have step : (uniformMLP inDim width outDim (h' + 2)).paramCount =
        width * (inDim + 1) + (uniformMLP width width outDim (h' + 1)).paramCount := rfl
    rw [step, ih width]
    ring

/-- Parameter-count formula for `uniformMLP` whenever `1 ≤ hiddenLayers`. -/
theorem uniformMLP_paramCount_of_pos (inDim width outDim : ℕ) {hiddenLayers : ℕ}
    (hh : 1 ≤ hiddenLayers) :
    (uniformMLP inDim width outDim hiddenLayers).paramCount =
      width * (inDim + 1) + (hiddenLayers - 1) * (width * (width + 1)) +
        outDim * (width + 1) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp

/-- Node-layer convention parameter count: a uniform-width MLP of node-layer depth `d ≥ 3`
has `d - 2 ≥ 1` hidden layers and `d - 3` interior hidden-to-hidden weight layers. -/
theorem uniformMLP_paramCount_of_three_le_nodeDepth (inDim width outDim : ℕ) {d : ℕ}
    (hd : 3 ≤ d) :
    (uniformMLP inDim width outDim (d - 2)).paramCount =
      width * (inDim + 1) + (d - 3) * (width * (width + 1)) + outDim * (width + 1) := by
  rw [uniformMLP_paramCount_of_pos inDim width outDim (by omega)]
  have hd3 : d - 2 - 1 = d - 3 := by omega
  rw [hd3]

/-- Exact `2 * (width * (width + 1))` parameter discrepancy when an integer `d ≥ 3` is interpreted
as the hidden-layer count (`d` hidden layers, node-layer depth `d + 2`) rather than the node-layer
depth (`d - 2` hidden layers, node-layer depth `d`). -/
theorem uniformMLP_paramCount_hidden_eq_nodeDepth_add (inDim width outDim : ℕ) {d : ℕ}
    (hd : 3 ≤ d) :
    (uniformMLP inDim width outDim d).paramCount =
      (uniformMLP inDim width outDim (d - 2)).paramCount + 2 * (width * (width + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have hsub : k + 3 - 2 = k + 1 := by omega
  rw [hsub, uniformMLP_paramCount_succ, uniformMLP_paramCount_succ]
  ring

/-- Any `ANN` (with arbitrary weights and biases) whose hidden-dimension list is
`List.replicate hiddenLayers width` has the same dimension tuple as `uniformMLP`. -/
theorem dims_eq_uniformMLP_dims_of_hiddenDim {Φ : NeuralNetwork.ANN} {width hiddenLayers : ℕ}
    (h : Φ.hiddenDim = List.replicate hiddenLayers width) :
    Φ.dims = (uniformMLP Φ.inDim width Φ.outDim hiddenLayers).dims := by
  rw [dims_eq_inDim_cons_hiddenDim_append Φ, h, uniformMLP_dims]

/-- Any `ANN` (with arbitrary weights and biases) whose hidden-dimension list is
`List.replicate (h + 1) width` satisfies the exact uniform-width MLP parameter-count formula. -/
theorem paramCount_eq_of_hiddenDim_replicate {Φ : NeuralNetwork.ANN} {width h : ℕ}
    (hdim : Φ.hiddenDim = List.replicate (h + 1) width) :
    Φ.paramCount =
      width * (Φ.inDim + 1) + h * (width * (width + 1)) + Φ.outDim * (width + 1) := by
  rw [NeuralNetwork.ANN.paramCount_eq_of_dims_eq (dims_eq_uniformMLP_dims_of_hiddenDim hdim),
    uniformMLP_paramCount_succ]

/-- Node-layer parameter-count formula for an arbitrary `ANN` with `3 ≤ nodeDepth Φ` whose hidden
layers all have width `width`. -/
theorem paramCount_eq_of_nodeDepth {Φ : NeuralNetwork.ANN} {width : ℕ}
    (hd : 3 ≤ nodeDepth Φ) (hw : ∀ w ∈ Φ.hiddenDim, w = width) :
    Φ.paramCount =
      width * (Φ.inDim + 1) + (nodeDepth Φ - 3) * (width * (width + 1)) +
        Φ.outDim * (width + 1) := by
  have hrep : Φ.hiddenDim = List.replicate (nodeDepth Φ - 2) width := by
    rw [← hiddenLength_eq_nodeDepth_sub_two, ← Φ.length_hiddenDim]
    exact List.eq_replicate_length.mpr hw
  rw [NeuralNetwork.ANN.paramCount_eq_of_dims_eq (dims_eq_uniformMLP_dims_of_hiddenDim hrep),
    uniformMLP_paramCount_of_three_le_nodeDepth _ _ _ hd]

end UniformMLP

/-! ### Scalar and Vector-Valued Deep Operator Networks -/

section DeepONet

/-- A Deep Operator Network (`DeepONet`) with branch input dimension `branchInDim`, trunk query
dimension `trunkInDim`, Euclidean output dimension `outDim`, and per-coordinate latent width
`latentPerCoord`. Both branch and trunk subnetworks output `outDim * latentPerCoord` channels. -/
@[ext]
structure DeepONet (branchInDim trunkInDim outDim latentPerCoord : ℕ) where
  /-- Branch subnetwork mapping encoded input-field sensor values to latent coefficients. -/
  branch : NeuralNetwork.ANN
  /-- Trunk subnetwork mapping spatial/spatio-temporal query coordinates to latent basis values. -/
  trunk : NeuralNetwork.ANN
  /-- Interface law matching `branch.inDim` with `branchInDim`. -/
  branch_inDim : branch.inDim = branchInDim
  /-- Interface law matching `trunk.inDim` with `trunkInDim`. -/
  trunk_inDim : trunk.inDim = trunkInDim
  /-- Interface law matching `branch.outDim` with `outDim * latentPerCoord`. -/
  branch_outDim : branch.outDim = outDim * latentPerCoord
  /-- Interface law matching `trunk.outDim` with `outDim * latentPerCoord`. -/
  trunk_outDim : trunk.outDim = outDim * latentPerCoord

namespace DeepONet

variable {branchInDim trunkInDim outDim latentPerCoord : ℕ}

/-- Total scalar parameter count `D.branch.paramCount + D.trunk.paramCount` of a `DeepONet`. -/
def paramCount (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) : ℕ :=
  D.branch.paramCount + D.trunk.paramCount

lemma paramCount_def (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) :
    D.paramCount = D.branch.paramCount + D.trunk.paramCount := rfl

@[simp, grind =]
lemma paramCount_mk (branch trunk : NeuralNetwork.ANN)
    (hbi : branch.inDim = branchInDim) (hti : trunk.inDim = trunkInDim)
    (hbo : branch.outDim = outDim * latentPerCoord)
    (hto : trunk.outDim = outDim * latentPerCoord) :
    (DeepONet.mk branch trunk hbi hti hbo hto).paramCount =
      branch.paramCount + trunk.paramCount := rfl

/-- Canonical uniform-width `DeepONet` whose branch network is a `uniformMLP` with `branchHidden`
hidden layers of width `branchWidth` and whose trunk network is a `uniformMLP` with `trunkHidden`
hidden layers of width `trunkWidth`. -/
def uniform (branchInDim branchWidth branchHidden trunkInDim trunkWidth trunkHidden
    outDim latentPerCoord : ℕ) :
    DeepONet branchInDim trunkInDim outDim latentPerCoord where
  branch := uniformMLP branchInDim branchWidth (outDim * latentPerCoord) branchHidden
  trunk := uniformMLP trunkInDim trunkWidth (outDim * latentPerCoord) trunkHidden
  branch_inDim := rfl
  trunk_inDim := rfl
  branch_outDim := rfl
  trunk_outDim := rfl

@[simp, grind =]
lemma branch_uniform (branchInDim branchWidth branchHidden trunkInDim trunkWidth trunkHidden
    outDim latentPerCoord : ℕ) :
    (uniform branchInDim branchWidth branchHidden trunkInDim trunkWidth trunkHidden
      outDim latentPerCoord).branch =
      uniformMLP branchInDim branchWidth (outDim * latentPerCoord) branchHidden := rfl

@[simp, grind =]
lemma trunk_uniform (branchInDim branchWidth branchHidden trunkInDim trunkWidth trunkHidden
    outDim latentPerCoord : ℕ) :
    (uniform branchInDim branchWidth branchHidden trunkInDim trunkWidth trunkHidden
      outDim latentPerCoord).trunk =
      uniformMLP trunkInDim trunkWidth (outDim * latentPerCoord) trunkHidden := rfl

/-- Exact parameter-count formula for any `DeepONet` (with arbitrary trained weights and biases)
whose branch and trunk subnetworks have `h_b + 1` hidden layers of width `w_b` and `h_t + 1`
hidden layers of width `w_t`, respectively. -/
theorem paramCount_of_hiddenDim_replicate
    (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {w_b h_b w_t h_t : ℕ}
    (hb : D.branch.hiddenDim = List.replicate (h_b + 1) w_b)
    (ht : D.trunk.hiddenDim = List.replicate (h_t + 1) w_t) :
    D.paramCount =
      (w_b * (branchInDim + 1) + h_b * (w_b * (w_b + 1)) +
        (outDim * latentPerCoord) * (w_b + 1)) +
      (w_t * (trunkInDim + 1) + h_t * (w_t * (w_t + 1)) +
        (outDim * latentPerCoord) * (w_t + 1)) := by
  rw [paramCount_def, paramCount_eq_of_hiddenDim_replicate hb,
    paramCount_eq_of_hiddenDim_replicate ht, D.branch_inDim, D.branch_outDim,
    D.trunk_inDim, D.trunk_outDim]

/-- Exact parameter-count formula for `DeepONet.uniform` with `h_b + 1` branch hidden layers of
width `w_b` and `h_t + 1` trunk hidden layers of width `w_t`. -/
theorem paramCount_uniform
    (branchInDim w_b h_b trunkInDim w_t h_t outDim latentPerCoord : ℕ) :
    (uniform branchInDim w_b (h_b + 1) trunkInDim w_t (h_t + 1)
      outDim latentPerCoord).paramCount =
      (w_b * (branchInDim + 1) + h_b * (w_b * (w_b + 1)) +
        (outDim * latentPerCoord) * (w_b + 1)) +
      (w_t * (trunkInDim + 1) + h_t * (w_t * (w_t + 1)) +
        (outDim * latentPerCoord) * (w_t + 1)) :=
  paramCount_of_hiddenDim_replicate _
    (uniformMLP_hiddenDim _ _ _ _) (uniformMLP_hiddenDim _ _ _ _)

/-- Node-layer convention parameter-count formula for any `DeepONet` whose branch and trunk
subnetworks have node-layer depths `≥ 3` and uniform hidden widths `w_b` and `w_t`. -/
theorem paramCount_of_nodeDepth
    (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {w_b w_t : ℕ}
    (hdb : 3 ≤ nodeDepth D.branch) (hwb : ∀ w ∈ D.branch.hiddenDim, w = w_b)
    (hdt : 3 ≤ nodeDepth D.trunk) (hwt : ∀ w ∈ D.trunk.hiddenDim, w = w_t) :
    D.paramCount =
      (w_b * (branchInDim + 1) + (nodeDepth D.branch - 3) * (w_b * (w_b + 1)) +
        (outDim * latentPerCoord) * (w_b + 1)) +
      (w_t * (trunkInDim + 1) + (nodeDepth D.trunk - 3) * (w_t * (w_t + 1)) +
        (outDim * latentPerCoord) * (w_t + 1)) := by
  rw [paramCount_def, DeepOperator.paramCount_eq_of_nodeDepth hdb hwb,
    DeepOperator.paramCount_eq_of_nodeDepth hdt hwt, D.branch_inDim, D.branch_outDim,
    D.trunk_inDim, D.trunk_outDim]

/-- Evaluation `(Fin branchInDim → ℝ) → (Fin (outDim * latentPerCoord) → ℝ)` of the branch
subnetwork with scalar activation `a`. -/
def branchEval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) : Fin (outDim * latentPerCoord) → ℝ :=
  D.branch.realizeAt a D.branch_inDim D.branch_outDim g_enc

lemma branchEval_def (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) :
    D.branchEval a g_enc = D.branch.realizeAt a D.branch_inDim D.branch_outDim g_enc := rfl

/-- Evaluation `EuclideanSpace ℝ (Fin trunkInDim) → (Fin (outDim * latentPerCoord) → ℝ)` of the
trunk subnetwork with scalar activation `a`. -/
def trunkEval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin trunkInDim)) : Fin (outDim * latentPerCoord) → ℝ :=
  D.trunk.realizeAt a D.trunk_inDim D.trunk_outDim x.ofLp

lemma trunkEval_def (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    D.trunkEval a x = D.trunk.realizeAt a D.trunk_inDim D.trunk_outDim x.ofLp := rfl

/-- Coordinatewise block inner-product readout of a vector-valued `DeepONet`: for output coordinate
`i : Fin outDim`, contracts the `i`-th latent block of `branchEval` against the `i`-th latent block
of `trunkEval` via `finProdFinEquiv (i, j)`. -/
def evalCoord (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) (i : Fin outDim) : ℝ :=
  ∑ j : Fin latentPerCoord,
    D.branchEval a g_enc (finProdFinEquiv (i, j)) * D.trunkEval a x (finProdFinEquiv (i, j))

lemma evalCoord_def (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    D.evalCoord a g_enc x = fun i ↦ ∑ j : Fin latentPerCoord,
      D.branchEval a g_enc (finProdFinEquiv (i, j)) * D.trunkEval a x (finProdFinEquiv (i, j)) :=
  rfl

@[simp, grind =]
lemma evalCoord_apply (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) (i : Fin outDim) :
    D.evalCoord a g_enc x i = ∑ j : Fin latentPerCoord,
      D.branchEval a g_enc (finProdFinEquiv (i, j)) * D.trunkEval a x (finProdFinEquiv (i, j)) :=
  rfl

/-- Euclidean vector-valued realization `EuclideanSpace ℝ (Fin outDim)` of a `DeepONet` at encoded
branch input `g_enc : Fin branchInDim → ℝ` and query point
`x : EuclideanSpace ℝ (Fin trunkInDim)`. -/
def eval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    EuclideanSpace ℝ (Fin outDim) :=
  WithLp.toLp 2 (D.evalCoord a g_enc x)

lemma eval_def (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    D.eval a g_enc x = WithLp.toLp 2 (D.evalCoord a g_enc x) := rfl

/-- Underlying coordinate tuple `(D.eval a g_enc x).ofLp` equals `D.evalCoord a g_enc x`. -/
lemma ofLp_eval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    (D.eval a g_enc x).ofLp = D.evalCoord a g_enc x := rfl

@[simp, grind =]
lemma eval_apply (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) (i : Fin outDim) :
    D.eval a g_enc x i = ∑ j : Fin latentPerCoord,
      D.branchEval a g_enc (finProdFinEquiv (i, j)) * D.trunkEval a x (finProdFinEquiv (i, j)) :=
  rfl

/-- Squared Euclidean norm expansion of `D.eval a g_enc x`. -/
theorem eval_norm_sq (D : DeepONet branchInDim trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    ‖D.eval a g_enc x‖ ^ 2 = ∑ i : Fin outDim, (D.evalCoord a g_enc x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- Scalar `DeepONet` readout (`outDim = 1`) given by the full inner product
`∑ k : Fin (1 * latentPerCoord), b k * t k` of the branch and trunk latent vectors. -/
def evalScalar (D : DeepONet branchInDim trunkInDim 1 latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) : ℝ :=
  ∑ k : Fin (1 * latentPerCoord), D.branchEval a g_enc k * D.trunkEval a x k

lemma evalScalar_def (D : DeepONet branchInDim trunkInDim 1 latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    D.evalScalar a g_enc x =
      ∑ k : Fin (1 * latentPerCoord), D.branchEval a g_enc k * D.trunkEval a x k := rfl

/-- For `outDim = 1`, the scalar full inner product `D.evalScalar a g_enc x` coincides identically
with coordinate `0` of the block inner-product vector readout `D.eval a g_enc x`. -/
theorem evalScalar_eq_eval_zero (D : DeepONet branchInDim trunkInDim 1 latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    D.evalScalar a g_enc x = D.eval a g_enc x 0 := by
  rw [evalScalar_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one,
    eval_apply]

/-- Equivalent form matching `D.evalScalar` with `D.evalCoord` at coordinate `0`. -/
theorem evalScalar_eq_evalCoord_zero (D : DeepONet branchInDim trunkInDim 1 latentPerCoord)
    (a : ℝ → ℝ) (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    D.evalScalar a g_enc x = D.evalCoord a g_enc x 0 :=
  D.evalScalar_eq_eval_zero a g_enc x

/-! #### Continuity and `ContDiff` Smoothness of DeepONet Realizations -/

/-- For every continuous activation `a : ℝ → ℝ`, `D.branchEval a` is continuous. -/
theorem continuous_branchEval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {a : ℝ → ℝ} (ha : Continuous a) : Continuous (D.branchEval a) :=
  D.branch.continuous_realizeAt ha D.branch_inDim D.branch_outDim

/-- For every continuous activation `a : ℝ → ℝ`, `D.trunkEval a` is continuous on
`EuclideanSpace ℝ (Fin trunkInDim)`. -/
theorem continuous_trunkEval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {a : ℝ → ℝ} (ha : Continuous a) : Continuous (D.trunkEval a) :=
  (D.trunk.continuous_realizeAt ha D.trunk_inDim D.trunk_outDim).comp (PiLp.continuous_ofLp 2 _)

/-- For every continuous activation `a : ℝ → ℝ` and fixed `g_enc`, each readout coordinate
`x ↦ D.evalCoord a g_enc x i` is continuous. -/
theorem continuous_evalCoord (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {a : ℝ → ℝ} (ha : Continuous a) (g_enc : Fin branchInDim → ℝ) (i : Fin outDim) :
    Continuous (fun x ↦ D.evalCoord a g_enc x i) := by
  have htr : Continuous (D.trunkEval a) := D.continuous_trunkEval ha
  change Continuous (fun x ↦ ∑ j : Fin latentPerCoord,
    D.branchEval a g_enc (finProdFinEquiv (i, j)) * D.trunkEval a x (finProdFinEquiv (i, j)))
  fun_prop

/-- For every continuous activation `a : ℝ → ℝ` and encoded input `g_enc`, the spatial output field
`x ↦ D.eval a g_enc x` is continuous from `EuclideanSpace ℝ (Fin trunkInDim)` to
`EuclideanSpace ℝ (Fin outDim)`. -/
theorem continuous_eval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {a : ℝ → ℝ} (ha : Continuous a) (g_enc : Fin branchInDim → ℝ) :
    Continuous (fun x ↦ D.eval a g_enc x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ D.continuous_evalCoord ha g_enc i)

/-- Joint continuity of `(g_enc, x) ↦ D.eval a g_enc x` whenever `a` is continuous. -/
theorem continuous_eval_uncurry (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin trunkInDim) ↦
      D.eval a p.1 p.2) := by
  have hbr : Continuous (D.branchEval a) := D.continuous_branchEval ha
  have htr : Continuous (D.trunkEval a) := D.continuous_trunkEval ha
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  change Continuous (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin trunkInDim) ↦
    ∑ j : Fin latentPerCoord,
      D.branchEval a p.1 (finProdFinEquiv (i, j)) * D.trunkEval a p.2 (finProdFinEquiv (i, j)))
  fun_prop

/-- Spatial continuity of `D.evalScalar` (`outDim = 1`) whenever `a` is continuous. -/
theorem continuous_evalScalar (D : DeepONet branchInDim trunkInDim 1 latentPerCoord)
    {a : ℝ → ℝ} (ha : Continuous a) (g_enc : Fin branchInDim → ℝ) :
    Continuous (fun x ↦ D.evalScalar a g_enc x) := by
  have hfun : (fun x ↦ D.evalScalar a g_enc x) = fun x ↦ (D.eval a g_enc x).ofLp 0 :=
    funext (D.evalScalar_eq_eval_zero a g_enc)
  rw [hfun]
  exact (continuous_apply (0 : Fin 1)).comp
    ((PiLp.continuous_ofLp 2 _).comp (D.continuous_eval ha g_enc))

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then `D.branchEval a` is `ContDiff ℝ k`. -/
theorem contDiff_branchEval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) : ContDiff ℝ k (D.branchEval a) :=
  (NeuralNetwork.contDiff_castVec D.branch_outDim.symm).comp
    ((D.branch.contDiff_realize ha).comp (NeuralNetwork.contDiff_castVec D.branch_inDim))

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then `D.trunkEval a` is `ContDiff ℝ k` on
`EuclideanSpace ℝ (Fin trunkInDim)`. -/
theorem contDiff_trunkEval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) : ContDiff ℝ k (D.trunkEval a) :=
  ((NeuralNetwork.contDiff_castVec D.trunk_outDim.symm).comp
    ((D.trunk.contDiff_realize ha).comp (NeuralNetwork.contDiff_castVec D.trunk_inDim))).comp
    (PiLp.contDiff_ofLp (p := 2))

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then each readout coordinate `x ↦ D.evalCoord a g_enc x i`
is `ContDiff ℝ k`. -/
theorem contDiff_evalCoord (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (g_enc : Fin branchInDim → ℝ)
    (i : Fin outDim) : ContDiff ℝ k (fun x ↦ D.evalCoord a g_enc x i) := by
  refine ContDiff.sum fun j _ ↦ contDiff_const.mul ?_
  exact (contDiff_apply ℝ (fun _ : Fin (outDim * latentPerCoord) ↦ ℝ)
    (finProdFinEquiv (i, j))).comp (D.contDiff_trunkEval ha)

/-- Spatial smoothness of `DeepONet` realizations: if the scalar activation `a : ℝ → ℝ` satisfies
`ContDiff ℝ k a`, then for every encoded branch input `g_enc`, the spatial output field
`x ↦ D.eval a g_enc x` is `ContDiff ℝ k` from `EuclideanSpace ℝ (Fin trunkInDim)` to
`EuclideanSpace ℝ (Fin outDim)`. -/
theorem contDiff_eval (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (g_enc : Fin branchInDim → ℝ) :
    ContDiff ℝ k (fun x ↦ D.eval a g_enc x) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ D.contDiff_evalCoord ha g_enc i)

/-- Joint `ContDiff ℝ k` smoothness of `(g_enc, x) ↦ D.eval a g_enc x` whenever `ContDiff ℝ k a`. -/
theorem contDiff_eval_uncurry (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) :
    ContDiff ℝ k (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin trunkInDim) ↦
      D.eval a p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
  refine ContDiff.sum fun j _ ↦ ?_
  have hb : ContDiff ℝ k (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin trunkInDim) ↦
      D.branchEval a p.1 (finProdFinEquiv (i, j))) :=
    (contDiff_apply ℝ (fun _ : Fin (outDim * latentPerCoord) ↦ ℝ)
      (finProdFinEquiv (i, j))).comp ((D.contDiff_branchEval ha).comp contDiff_fst)
  have ht : ContDiff ℝ k (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin trunkInDim) ↦
      D.trunkEval a p.2 (finProdFinEquiv (i, j))) :=
    (contDiff_apply ℝ (fun _ : Fin (outDim * latentPerCoord) ↦ ℝ)
      (finProdFinEquiv (i, j))).comp ((D.contDiff_trunkEval ha).comp contDiff_snd)
  exact hb.mul ht

/-- Every `Real.tanh`-activated `DeepONet` defines a smooth (`C^∞`, i.e. `ContDiff ℝ k` for every
`k : WithTop ℕ∞`, including `k = ⊤`) spatial field `x ↦ D.eval Real.tanh g_enc x`. -/
theorem contDiff_eval_tanh (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    {k : WithTop ℕ∞} (g_enc : Fin branchInDim → ℝ) :
    ContDiff ℝ k (fun x ↦ D.eval Real.tanh g_enc x) :=
  D.contDiff_eval NeuralNetwork.contDiff_tanh g_enc

/-- Spatial `ContDiff ℝ k` smoothness of the scalar `DeepONet` readout `D.evalScalar` (`outDim = 1`)
whenever `ContDiff ℝ k a`. -/
theorem contDiff_evalScalar (D : DeepONet branchInDim trunkInDim 1 latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (g_enc : Fin branchInDim → ℝ) :
    ContDiff ℝ k (fun x ↦ D.evalScalar a g_enc x) := by
  have hfun : (fun x ↦ D.evalScalar a g_enc x) = fun x ↦ (D.eval a g_enc x).ofLp 0 :=
    funext (D.evalScalar_eq_eval_zero a g_enc)
  rw [hfun]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((PiLp.contDiff_ofLp (p := 2)).comp (D.contDiff_eval ha g_enc))

/-- Smoothness (`C^∞`) of the scalar `Real.tanh`-activated `DeepONet` readout `D.evalScalar`. -/
theorem contDiff_evalScalar_tanh (D : DeepONet branchInDim trunkInDim 1 latentPerCoord)
    {k : WithTop ℕ∞} (g_enc : Fin branchInDim → ℝ) :
    ContDiff ℝ k (fun x ↦ D.evalScalar Real.tanh g_enc x) :=
  D.contDiff_evalScalar NeuralNetwork.contDiff_tanh g_enc

end DeepONet

end DeepONet

/-! ### Non-Vacuity and Architectural Witnesses -/

section Witnesses

private def witnessBranchLayer1 : NeuralNetwork.AffineLayer 4 2 :=
  ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0, 0⟩

private def witnessReadoutLayer : NeuralNetwork.AffineLayer 2 4 :=
  ⟨Matrix.of fun p i ↦ if p.val = 0 ∧ i.val = 0 then 1 else 0, 0⟩

private def witnessTrunkLayer1 : NeuralNetwork.AffineLayer 2 2 :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else 0, 0⟩

private def witnessDeepONet2D : DeepONet (2 * 2) 2 2 2 :=
  ⟨⟨4, 4, NeuralNetwork.ANNChain.cons witnessBranchLayer1
      (NeuralNetwork.ANNChain.single witnessReadoutLayer)⟩,
   ⟨2, 4, NeuralNetwork.ANNChain.cons witnessTrunkLayer1
      (NeuralNetwork.ANNChain.single witnessReadoutLayer)⟩,
   rfl, rfl, rfl, rfl⟩

private def witnessSensors2D : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => WithLp.toLp 2 ![1, 1]

private def witnessField2D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

private def witnessQueryOne : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma tanh_one_ne_zero : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_ne_zero
    (div_ne_zero (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num)).ne') two_ne_zero)
    (Real.cosh_pos 1).ne'

private lemma witnessDeepONet2D_eval_queryOne_zero :
    witnessDeepONet2D.eval Real.tanh (sensorEncode witnessSensors2D witnessField2D)
      witnessQueryOne 0 = Real.tanh 1 * Real.tanh 1 := by
  have hpair00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := rfl
  have hpair01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := rfl
  rw [DeepONet.eval_apply, Fin.sum_univ_two, hpair00, hpair01]
  have hb0 : witnessDeepONet2D.branchEval Real.tanh
      (sensorEncode witnessSensors2D witnessField2D) 0 = Real.tanh 1 := by
    have hsymm0 : (finProdFinEquiv.symm (0 : Fin (2 * 2))).2 = (0 : Fin 2) := by
      rw [← hpair00, Equiv.symm_apply_apply]
    simp [DeepONet.branchEval_def, witnessDeepONet2D, witnessReadoutLayer, witnessBranchLayer1,
      witnessField2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hsymm0]
  have hb1 : witnessDeepONet2D.branchEval Real.tanh
      (sensorEncode witnessSensors2D witnessField2D) 1 = 0 := by
    simp [DeepONet.branchEval_def, witnessDeepONet2D, witnessReadoutLayer, witnessBranchLayer1,
      Matrix.mulVec, dotProduct]
  have ht0 : witnessDeepONet2D.trunkEval Real.tanh witnessQueryOne 0 = Real.tanh 1 := by
    simp [DeepONet.trunkEval_def, witnessDeepONet2D, witnessReadoutLayer, witnessTrunkLayer1,
      witnessQueryOne, Matrix.mulVec, dotProduct]
  rw [hb0, hb1, ht0, zero_mul, add_zero]

private lemma witnessDeepONet2D_eval_queryOne_ne_zero :
    witnessDeepONet2D.eval Real.tanh (sensorEncode witnessSensors2D witnessField2D)
      witnessQueryOne ≠ 0 := by
  intro hev
  have h0 : witnessDeepONet2D.eval Real.tanh
      (sensorEncode witnessSensors2D witnessField2D) witnessQueryOne 0 = 0 := by
    rw [hev]; rfl
  rw [witnessDeepONet2D_eval_queryOne_zero] at h0
  exact mul_ne_zero tanh_one_ne_zero tanh_one_ne_zero h0

private lemma witnessDeepONet2D_eval_zero_query :
    witnessDeepONet2D.eval Real.tanh (sensorEncode witnessSensors2D witnessField2D) 0 = 0 := by
  ext i
  have ht : ∀ p : Fin 4, witnessDeepONet2D.trunkEval Real.tanh 0 p = 0 := fun p ↦ by
    simp [DeepONet.trunkEval_def, witnessDeepONet2D, witnessReadoutLayer, witnessTrunkLayer1,
      Matrix.mulVec, dotProduct]
  simp [ht]

/-- Joint non-vacuity witness: there exists a 2D vector-valued `DeepONet` (`N = d = m = outDim =
latentPerCoord = 2`) whose branch and trunk subnetworks have strictly positive dimensions and `≥ 1`
hidden layer, with sensors, field `g`, and queries `x₁, x₂` satisfying `sensorEncode sensors g ≠ 0`,
`ContDiff ℝ ⊤`, nonzero output at `x₁`, zero output for `g = 0`, and distinct values at `x₁, x₂`. -/
theorem exists_nontrivial_deepONet :
    ∃ (D : DeepONet (2 * 2) 2 2 2) (sensors : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      D.branch.HasPosDims ∧ D.trunk.HasPosDims ∧
      1 ≤ D.branch.hiddenLength ∧ 1 ≤ D.trunk.hiddenLength ∧ sensorEncode sensors g ≠ 0 ∧
      ContDiff ℝ ⊤ (fun x ↦ D.eval Real.tanh (sensorEncode sensors g) x) ∧
      D.eval Real.tanh (sensorEncode sensors g) x₁ ≠ 0 ∧
      D.eval Real.tanh (sensorEncode sensors 0) x₁ = 0 ∧
      D.eval Real.tanh (sensorEncode sensors g) x₁ ≠
        D.eval Real.tanh (sensorEncode sensors g) x₂ := by
  refine ⟨witnessDeepONet2D, witnessSensors2D, witnessField2D, witnessQueryOne, 0,
    by simp [witnessDeepONet2D], by simp [witnessDeepONet2D],
    by simp [witnessDeepONet2D], by simp [witnessDeepONet2D], ?_,
    witnessDeepONet2D.contDiff_eval_tanh _, witnessDeepONet2D_eval_queryOne_ne_zero, ?_, ?_⟩
  · intro henc
    have h0 := congrFun henc (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
    rw [sensorEncode_finProdFinEquiv] at h0; exact one_ne_zero h0
  · ext i
    have hb : ∀ p : Fin 4, witnessDeepONet2D.branchEval Real.tanh 0 p = 0 := fun p ↦ by
      simp [DeepONet.branchEval_def, witnessDeepONet2D, witnessReadoutLayer, witnessBranchLayer1,
        Matrix.mulVec, dotProduct]
    simp [hb]
  · rw [witnessDeepONet2D_eval_zero_query]; exact witnessDeepONet2D_eval_queryOne_ne_zero

/-- Spatial nonconstancy and `C^∞` smoothness witness for a 2D vector-valued `DeepONet`. -/
theorem exists_deepONet_nonconst_eval :
    ∃ (D : DeepONet (2 * 2) 2 2 2) (sensors : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      D.branch.HasPosDims ∧ D.trunk.HasPosDims ∧
      ContDiff ℝ ⊤ (fun x ↦ D.eval Real.tanh (sensorEncode sensors g) x) ∧
      D.eval Real.tanh (sensorEncode sensors g) x₁ ≠
        D.eval Real.tanh (sensorEncode sensors g) x₂ := by
  obtain ⟨D, sensors, g, x₁, x₂, hbp, htp, _, _, _, hs, _, _, hne⟩ := exists_nontrivial_deepONet
  exact ⟨D, sensors, g, x₁, x₂, hbp, htp, hs, hne⟩

/-- Uniform-width 2D vector-valued DeepONet benchmark (`branchInDim = 20`, `trunkInDim = 2`,
`outDim = 2`, `latentPerCoord = 16`, hidden width `64`, node-layer depth `5`) with `22336`
parameters. -/
theorem exists_uniform_deepONet_paramCount :
    ∃ D : DeepONet 20 2 2 16,
      D.branch.HasPosDims ∧ D.trunk.HasPosDims ∧
      D.branch.hiddenDim = List.replicate 3 64 ∧ D.trunk.hiddenDim = List.replicate 3 64 ∧
      nodeDepth D.branch = 5 ∧ nodeDepth D.trunk = 5 ∧ D.paramCount = 22336 := by
  refine ⟨DeepONet.uniform 20 64 3 2 64 3 2 16,
    uniformMLP_hasPosDims (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) 3,
    uniformMLP_hasPosDims (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) 3,
    by simp, by simp, by simp, by simp, ?_⟩
  have hp := DeepONet.paramCount_uniform 20 64 2 2 64 2 2 16; norm_num at hp; exact hp

end Witnesses

end DeepOperator
