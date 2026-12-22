module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Dense
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Multilayer Feedforward Neural Networks and Parameter Spaces

This module formalizes multilayer feedforward neural networks with arbitrary per-layer scalar
activation functions (including the output layer), their weight and bias parameter spaces, exact
parameter counts and module dimensions, prefix and suffix forward evaluation, single-parameter
perturbations, and the exact compatibility bridge to `TauCeti.Neuromanifold.MLPSpec` (whose output
layer uses the identity activation). All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.NeuralNetwork.FeedforwardNet`: architecture of depth `k` over scalar type `K` with layer
  widths `width : Fin (k + 1) → ℕ` and layer activations `activation : Fin k → K → K`.
* `PaperLib.NeuralNetwork.FeedforwardNet.uniform`: architecture applying a single scalar activation
  at every layer.
* `PaperLib.NeuralNetwork.FeedforwardNet.toMLPSpec`: underlying `TauCeti.Neuromanifold.MLPSpec`
  retaining widths and hidden-layer activations.
* `PaperLib.NeuralNetwork.FeedforwardNet.weightCount`,
  `PaperLib.NeuralNetwork.FeedforwardNet.biasCount`,
  `PaperLib.NeuralNetwork.FeedforwardNet.paramCount`: exact counts of weights, biases, and total
  parameters.
* `PaperLib.NeuralNetwork.FeedforwardNet.parameterEquiv`,
  `PaperLib.NeuralNetwork.FeedforwardNet.parameterLinearEquiv`: flattening equivalence and linear
  equivalence identifying `A.Parameters` with functions on `A.ParameterIndex`.
* `PaperLib.NeuralNetwork.FeedforwardNet.updateWeight`,
  `PaperLib.NeuralNetwork.FeedforwardNet.updateBias`: single-entry weight and bias updates.
* `PaperLib.NeuralNetwork.FeedforwardNet.stepLayer`,
  `PaperLib.NeuralNetwork.FeedforwardNet.evalLayer`,
  `PaperLib.NeuralNetwork.FeedforwardNet.preActivation`,
  `PaperLib.NeuralNetwork.FeedforwardNet.eval`,
  `PaperLib.NeuralNetwork.FeedforwardNet.evalFrom`: single-layer transition, layerwise forward
  evaluation, pre-activation vectors, network output, and suffix evaluation from an intermediate
  layer.

## Main results

* `PaperLib.NeuralNetwork.FeedforwardNet.card_weightIndex`,
  `PaperLib.NeuralNetwork.FeedforwardNet.card_biasIndex`,
  `PaperLib.NeuralNetwork.FeedforwardNet.card_parameterIndex`,
  `PaperLib.NeuralNetwork.FeedforwardNet.finrank_parameters`: exact cardinalities of weight, bias,
  and parameter index sets and free-module dimension `Module.finrank K A.Parameters = A.paramCount`.
* `PaperLib.NeuralNetwork.FeedforwardNet.evalFrom_evalLayer`: prefix-suffix factorization
  `A.evalFrom θ m (A.evalLayer θ a₀ m) = A.eval θ a₀`.
* `PaperLib.NeuralNetwork.FeedforwardNet.eval_updateWeight_eq`,
  `PaperLib.NeuralNetwork.FeedforwardNet.eval_updateBias_eq`: localization of single-parameter
  updates to a single coordinate of layer `ℓ + 1`.
* `PaperLib.NeuralNetwork.FeedforwardNet.evalLayer_eq_toMLPSpec_evalPrefix`,
  `PaperLib.NeuralNetwork.FeedforwardNet.preActivation_last_eq_toMLPSpec_realize`,
  `PaperLib.NeuralNetwork.FeedforwardNet.eval_eq_activation_toMLPSpec_realize`: compatibility with
  `TauCeti.Neuromanifold.MLPSpec`.
* `PaperLib.NeuralNetwork.FeedforwardNet.uniform_sigmoid_evalLayer_succ_mem_Ioo`: every post-input
  activation of a real logistic-sigmoid network lies strictly in `(0, 1)`.

## References

* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press, 2009, ISBN 978-0-521-11862-0.
* C. F. Higham and D. J. Higham, *Deep Learning: An Introduction for Applied Mathematicians*,
  SIAM Review 61 (2019), no. 4, 860–891, doi:10.1137/18M1165748.
* Mee Seong Im, Venkat R. Dasari, *Computational complexity reduction of deep neural networks*,
  arXiv:2207.14620 (2022) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib
namespace NeuralNetwork

/-- Architecture of a `k`-layer feedforward neural network over scalar type `K`, specifying the
neuron count `width ℓ` of each layer `0 ≤ ℓ ≤ k` (input layer `0`, hidden layers `1, …, k - 1`,
output layer `k`) and the scalar activation function `activation ℓ` applied coordinatewise when
passing from layer `ℓ` to layer `ℓ + 1`. -/
@[ext]
structure FeedforwardNet (K : Type*) (k : ℕ) where
  /-- Number of neurons in layer `ℓ`, for `ℓ : Fin (k + 1)`. -/
  width : Fin (k + 1) → ℕ
  /-- Scalar activation function applied at transition `ℓ : Fin k` (producing layer `ℓ + 1`). -/
  activation : Fin k → K → K

instance instInhabitedFeedforwardNet (K : Type*) (k : ℕ) : Inhabited (FeedforwardNet K k) :=
  ⟨⟨0, fun _ ↦ id⟩⟩

namespace FeedforwardNet

section Architecture

variable {K : Type*} {k : ℕ}

/-- Feedforward architecture applying the same scalar activation `σ` at every layer. -/
@[expose]
def uniform (width : Fin (k + 1) → ℕ) (σ : K → K) : FeedforwardNet K k where
  width := width
  activation := fun _ ↦ σ

@[simp]
theorem uniform_width (width : Fin (k + 1) → ℕ) (σ : K → K) :
    (uniform width σ).width = width := rfl

@[simp]
theorem uniform_activation (width : Fin (k + 1) → ℕ) (σ : K → K) (ℓ : Fin k) :
    (uniform width σ).activation ℓ = σ := rfl

/-- Underlying `TauCeti.Neuromanifold.MLPSpec` retaining the layer widths and hidden-layer
activations while setting the output activation to `id`. -/
@[expose]
def toMLPSpec (A : FeedforwardNet K k) : TauCeti.Neuromanifold.MLPSpec K k where
  width := A.width
  activation := fun j ↦ A.activation ⟨j.val, by omega⟩

@[simp]
theorem toMLPSpec_width (A : FeedforwardNet K k) : A.toMLPSpec.width = A.width := rfl

@[simp]
theorem toMLPSpec_activation (A : FeedforwardNet K k) (j : Fin (k - 1)) :
    A.toMLPSpec.activation j = A.activation ⟨j.val, by omega⟩ := rfl

/-- Weight matrix and bias vector at transition `ℓ : Fin k` from layer `ℓ` to layer `ℓ + 1`. -/
abbrev LayerParameters (A : FeedforwardNet K k) (ℓ : Fin k) : Type _ :=
  Matrix (Fin (A.width ℓ.succ)) (Fin (A.width ℓ.castSucc)) K × (Fin (A.width ℓ.succ) → K)

/-- Full affine parameter space assigning a weight matrix and bias vector to each layer transition
`ℓ : Fin k`. -/
abbrev Parameters (A : FeedforwardNet K k) : Type _ :=
  (ℓ : Fin k) → A.LayerParameters ℓ

/-- Finite index type of all scalar connection weights `(ℓ, j, u)` across layers `ℓ : Fin k`. -/
abbrev WeightIndex (A : FeedforwardNet K k) : Type :=
  Σ ℓ : Fin k, Fin (A.width ℓ.succ) × Fin (A.width ℓ.castSucc)

/-- Finite index type of all scalar neuron biases `(ℓ, j)` across layers `ℓ : Fin k`. -/
abbrev BiasIndex (A : FeedforwardNet K k) : Type :=
  Σ ℓ : Fin k, Fin (A.width ℓ.succ)

/-- Disjoint-union index type enumerating all scalar weights and biases of `A`. -/
abbrev ParameterIndex (A : FeedforwardNet K k) : Type :=
  A.WeightIndex ⊕ A.BiasIndex

/-- Total number of scalar edge weights `∑ ℓ : Fin k, n_ℓ * n_{ℓ+1}` across all layers. -/
def weightCount (A : FeedforwardNet K k) : ℕ :=
  ∑ ℓ : Fin k, A.width ℓ.castSucc * A.width ℓ.succ

/-- Total number of scalar neuron biases `∑ ℓ : Fin k, n_{ℓ+1}` across all post-input layers. -/
def biasCount (A : FeedforwardNet K k) : ℕ :=
  ∑ ℓ : Fin k, A.width ℓ.succ

/-- Total number of scalar parameters (weights plus biases) of `A`. -/
def paramCount (A : FeedforwardNet K k) : ℕ :=
  A.weightCount + A.biasCount

/-- Summation formula for the total edge-weight count of `A`. -/
theorem weightCount_eq_sum (A : FeedforwardNet K k) :
    A.weightCount = ∑ ℓ : Fin k, A.width ℓ.castSucc * A.width ℓ.succ := (rfl)

/-- Summation formula for the total neuron-bias count of `A`. -/
theorem biasCount_eq_sum (A : FeedforwardNet K k) :
    A.biasCount = ∑ ℓ : Fin k, A.width ℓ.succ := (rfl)

/-- Decomposition of the total parameter count into weights plus biases. -/
theorem paramCount_eq_add (A : FeedforwardNet K k) :
    A.paramCount = A.weightCount + A.biasCount := (rfl)

/-- The cardinality of `A.WeightIndex` equals `A.weightCount`. -/
theorem card_weightIndex (A : FeedforwardNet K k) :
    Fintype.card A.WeightIndex = A.weightCount := by
  simp only [WeightIndex, weightCount, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Nat.mul_comm _ _

/-- The cardinality of `A.BiasIndex` equals `A.biasCount`. -/
theorem card_biasIndex (A : FeedforwardNet K k) :
    Fintype.card A.BiasIndex = A.biasCount := by
  simp only [BiasIndex, biasCount, Fintype.card_sigma, Fintype.card_fin]

/-- The cardinality of `A.ParameterIndex` equals `A.paramCount = A.weightCount + A.biasCount`. -/
theorem card_parameterIndex (A : FeedforwardNet K k) :
    Fintype.card A.ParameterIndex = A.paramCount := by
  rw [Fintype.card_sum, A.card_weightIndex, A.card_biasIndex, paramCount]

/-- Canonical flattening equivalence identifying structured layerwise parameters `A.Parameters` with
flat coordinate vectors `A.ParameterIndex → K` via `TauCeti.Neuromanifold.denseParameterEquiv`. -/
def parameterEquiv (A : FeedforwardNet K k) : A.Parameters ≃ (A.ParameterIndex → K) where
  toFun θ := Sum.elim
    (fun idx ↦
      (TauCeti.Neuromanifold.denseParameterEquiv K
        (Fin (A.width idx.1.succ)) (Fin (A.width idx.1.castSucc))).symm
        (θ idx.1) (Sum.inl idx.2))
    (fun idx ↦
      (TauCeti.Neuromanifold.denseParameterEquiv K
        (Fin (A.width idx.1.succ)) (Fin (A.width idx.1.castSucc))).symm
        (θ idx.1) (Sum.inr idx.2))
  invFun p ℓ :=
    TauCeti.Neuromanifold.denseParameterEquiv K
      (Fin (A.width ℓ.succ)) (Fin (A.width ℓ.castSucc))
      (Sum.elim (fun q ↦ p (Sum.inl ⟨ℓ, q⟩)) (fun j ↦ p (Sum.inr ⟨ℓ, j⟩)))
  left_inv θ := by
    funext ℓ
    apply Prod.ext
    · ext j u
      simp
    · funext j
      simp
  right_inv p := by
    funext idx
    rcases idx with ⟨ℓ, j, u⟩ | ⟨ℓ, j⟩ <;> simp

@[simp]
theorem parameterEquiv_inl (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) :
    A.parameterEquiv θ (Sum.inl ⟨ℓ, j, u⟩) = (θ ℓ).1 j u := by
  simp [parameterEquiv]

@[simp]
theorem parameterEquiv_inr (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) :
    A.parameterEquiv θ (Sum.inr ⟨ℓ, j⟩) = (θ ℓ).2 j := by
  simp [parameterEquiv]

@[simp]
theorem parameterEquiv_symm_fst (A : FeedforwardNet K k) (p : A.ParameterIndex → K) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) :
    (A.parameterEquiv.symm p ℓ).1 j u = p (Sum.inl ⟨ℓ, j, u⟩) := by
  simp [parameterEquiv]

@[simp]
theorem parameterEquiv_symm_snd (A : FeedforwardNet K k) (p : A.ParameterIndex → K) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) :
    (A.parameterEquiv.symm p ℓ).2 j = p (Sum.inr ⟨ℓ, j⟩) := by
  simp [parameterEquiv]

/-- Linear equivalence identifying the `K`-module `A.Parameters` of layerwise weight matrices and
bias vectors with `A.ParameterIndex → K`. -/
def parameterLinearEquiv [Semiring K] (A : FeedforwardNet K k) :
    A.Parameters ≃ₗ[K] (A.ParameterIndex → K) where
  __ := A.parameterEquiv
  map_add' θ₁ θ₂ := by
    funext idx
    rcases idx with ⟨ℓ, j, u⟩ | ⟨ℓ, j⟩ <;> simp [parameterEquiv]
  map_smul' c θ := by
    funext idx
    rcases idx with ⟨ℓ, j, u⟩ | ⟨ℓ, j⟩ <;> simp [parameterEquiv]

@[simp]
theorem coe_parameterLinearEquiv [Semiring K] (A : FeedforwardNet K k) (θ : A.Parameters) :
    A.parameterLinearEquiv θ = A.parameterEquiv θ := (rfl)

@[simp]
theorem coe_parameterLinearEquiv_symm [Semiring K] (A : FeedforwardNet K k)
    (p : A.ParameterIndex → K) :
    A.parameterLinearEquiv.symm p = A.parameterEquiv.symm p := (rfl)

/-- Over any semiring satisfying the strong rank condition (in particular any field such as `ℝ`),
the `K`-module dimension `Module.finrank K A.Parameters` equals `A.paramCount`. -/
theorem finrank_parameters [Semiring K] [StrongRankCondition K] (A : FeedforwardNet K k) :
    Module.finrank K A.Parameters = A.paramCount := by
  rw [A.parameterLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    A.card_parameterIndex]

/-- Replace the single connection weight `(θ ℓ).1 j u` with `val`, leaving all other weights and
all biases unchanged. -/
def updateWeight (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) (val : K) : A.Parameters :=
  A.parameterEquiv.symm (Function.update (A.parameterEquiv θ) (Sum.inl ⟨ℓ, j, u⟩) val)

/-- Replace the single neuron bias `(θ ℓ).2 j` with `val`, leaving all weights and all other biases
unchanged. -/
def updateBias (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (val : K) : A.Parameters :=
  A.parameterEquiv.symm (Function.update (A.parameterEquiv θ) (Sum.inr ⟨ℓ, j⟩) val)

/-- Updating weight `(ℓ, j, u)` corresponds under `parameterEquiv` to `Function.update`. -/
@[simp]
theorem parameterEquiv_updateWeight (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) (val : K) :
    A.parameterEquiv (A.updateWeight θ ℓ j u val) =
      Function.update (A.parameterEquiv θ) (Sum.inl ⟨ℓ, j, u⟩) val :=
  A.parameterEquiv.apply_symm_apply _

/-- Updating bias `(ℓ, j)` corresponds under `parameterEquiv` to `Function.update`. -/
@[simp]
theorem parameterEquiv_updateBias (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (val : K) :
    A.parameterEquiv (A.updateBias θ ℓ j val) =
      Function.update (A.parameterEquiv θ) (Sum.inr ⟨ℓ, j⟩) val :=
  A.parameterEquiv.apply_symm_apply _

@[simp]
theorem updateWeight_self (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) :
    A.updateWeight θ ℓ j u ((θ ℓ).1 j u) = θ := by
  simp only [updateWeight, ← parameterEquiv_inl, Function.update_eq_self,
    Equiv.symm_apply_apply]

@[simp]
theorem updateBias_self (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) :
    A.updateBias θ ℓ j ((θ ℓ).2 j) = θ := by
  simp only [updateBias, ← parameterEquiv_inr, Function.update_eq_self,
    Equiv.symm_apply_apply]

@[simp]
theorem updateWeight_fst_same (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) (val : K) :
    (A.updateWeight θ ℓ j u val ℓ).1 j u = val := by
  simp only [updateWeight, parameterEquiv_symm_fst, Function.update_self]

theorem updateWeight_fst_of_ne (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j j' : Fin (A.width ℓ.succ)) (u u' : Fin (A.width ℓ.castSucc)) (val : K)
    (h : (j', u') ≠ (j, u)) :
    (A.updateWeight θ ℓ j u val ℓ).1 j' u' = (θ ℓ).1 j' u' := by
  simp only [updateWeight, parameterEquiv_symm_fst]
  rw [Function.update_of_ne]
  · exact A.parameterEquiv_inl θ ℓ j' u'
  · intro heq
    exact h (eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2)

@[simp]
theorem updateWeight_snd (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ ℓ' : Fin k)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) (val : K) :
    (A.updateWeight θ ℓ j u val ℓ').2 = (θ ℓ').2 := by
  funext j'
  simp only [updateWeight, parameterEquiv_symm_snd, Function.update_of_ne Sum.inr_ne_inl,
    parameterEquiv_inr]

theorem updateWeight_of_ne_layer (A : FeedforwardNet K k) (θ : A.Parameters) {ℓ ℓ' : Fin k}
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) (val : K) (hℓ : ℓ' ≠ ℓ) :
    A.updateWeight θ ℓ j u val ℓ' = θ ℓ' := by
  apply Prod.ext
  · ext j' u'
    simp only [updateWeight, parameterEquiv_symm_fst]
    rw [Function.update_of_ne]
    · exact A.parameterEquiv_inl θ ℓ' j' u'
    · intro heq
      exact hℓ (Sigma.mk.inj (Sum.inl.inj heq)).1
  · exact A.updateWeight_snd θ ℓ ℓ' j u val

@[simp]
theorem updateBias_snd_same (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (val : K) :
    (A.updateBias θ ℓ j val ℓ).2 j = val := by
  simp only [updateBias, parameterEquiv_symm_snd, Function.update_self]

theorem updateBias_snd_of_ne (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    {j j' : Fin (A.width ℓ.succ)} (val : K) (hj : j' ≠ j) :
    (A.updateBias θ ℓ j val ℓ).2 j' = (θ ℓ).2 j' := by
  simp only [updateBias, parameterEquiv_symm_snd]
  rw [Function.update_of_ne]
  · exact A.parameterEquiv_inr θ ℓ j'
  · intro heq
    exact hj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2)

@[simp]
theorem updateBias_fst (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ ℓ' : Fin k)
    (j : Fin (A.width ℓ.succ)) (val : K) :
    (A.updateBias θ ℓ j val ℓ').1 = (θ ℓ').1 := by
  ext j' u'
  simp only [updateBias, parameterEquiv_symm_fst, Function.update_of_ne Sum.inl_ne_inr,
    parameterEquiv_inl]

theorem updateBias_of_ne_layer (A : FeedforwardNet K k) (θ : A.Parameters) {ℓ ℓ' : Fin k}
    (j : Fin (A.width ℓ.succ)) (val : K) (hℓ : ℓ' ≠ ℓ) :
    A.updateBias θ ℓ j val ℓ' = θ ℓ' := by
  apply Prod.ext
  · exact A.updateBias_fst θ ℓ ℓ' j val
  · funext j'
    simp only [updateBias, parameterEquiv_symm_snd]
    rw [Function.update_of_ne]
    · exact A.parameterEquiv_inr θ ℓ' j'
    · intro heq
      exact hℓ (Sigma.mk.inj (Sum.inr.inj heq)).1

end Architecture

section Forward

variable {K : Type*} {k : ℕ}

section Semiring

variable [NonUnitalNonAssocSemiring K]

/-- Single-layer feedforward map at transition `ℓ : Fin k`, composing the dense affine layer
`TauCeti.Neuromanifold.dense (θ ℓ)` with coordinatewise activation `A.activation ℓ`. -/
def stepLayer (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (a : Fin (A.width ℓ.castSucc) → K) : Fin (A.width ℓ.succ) → K :=
  TauCeti.Neuromanifold.activation (A.activation ℓ) () (TauCeti.Neuromanifold.dense (θ ℓ) a)

/-- Coordinate formula for a single feedforward layer transition:
`a_j^{(ℓ+1)} = σ_{ℓ+1}(∑_u W_{j,u}^{(ℓ)} a_u^{(ℓ)} + b_j^{(ℓ)})`. -/
theorem stepLayer_coord (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (a : Fin (A.width ℓ.castSucc) → K) (j : Fin (A.width ℓ.succ)) :
    A.stepLayer θ ℓ a j = A.activation ℓ (∑ u, (θ ℓ).1 j u * a u + (θ ℓ).2 j) := by
  simp only [stepLayer, TauCeti.Neuromanifold.activation_apply,
    TauCeti.Neuromanifold.dense_apply, Pi.add_apply, mulVec, dotProduct]

/-- Compact matrix-vector form of a single layer transition:
`stepLayer θ ℓ a = σ̃_{ℓ+1}(W^{(ℓ)} a + b^{(ℓ)})`. -/
theorem stepLayer_eq_activation_mulVec_add (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (a : Fin (A.width ℓ.castSucc) → K) :
    A.stepLayer θ ℓ a =
      TauCeti.Neuromanifold.activation (A.activation ℓ) () ((θ ℓ).1 *ᵥ a + (θ ℓ).2) := by
  rw [stepLayer, TauCeti.Neuromanifold.dense_apply]

/-- Forward layer activations `a^{(0)}, a^{(1)}, …, a^{(k)}` induced by parameters `θ` on input
vector `a₀ : Fin (A.width 0) → K`. -/
def evalLayer (A : FeedforwardNet K k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → K) :
    (m : Fin (k + 1)) → Fin (A.width m) → K :=
  Fin.induction a₀ (A.stepLayer θ)

/-- Affine pre-activation vector `z^{(ℓ+1)} = W^{(ℓ)} a^{(ℓ)} + b^{(ℓ)}` entering layer `ℓ + 1`. -/
def preActivation (A : FeedforwardNet K k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → K)
    (ℓ : Fin k) : Fin (A.width ℓ.succ) → K :=
  TauCeti.Neuromanifold.dense (θ ℓ) (A.evalLayer θ a₀ ℓ.castSucc)

/-- Final output vector `a^{(k)}` of the `k`-layer feedforward network on input `a₀`. -/
def eval (A : FeedforwardNet K k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → K) :
    Fin (A.width (Fin.last k)) → K :=
  A.evalLayer θ a₀ (Fin.last k)

/-- Suffix evaluation propagating an intermediate activation vector `a : Fin (A.width m) → K` from
layer `m` through layers `m + 1, …, k` to the output layer `Fin.last k`. -/
def evalFrom (A : FeedforwardNet K k) (θ : A.Parameters) :
    (m : Fin (k + 1)) → (Fin (A.width m) → K) → Fin (A.width (Fin.last k)) → K :=
  Fin.reverseInduction id fun ℓ cont a ↦ cont (A.stepLayer θ ℓ a)

@[simp]
theorem evalLayer_zero (A : FeedforwardNet K k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → K) :
    A.evalLayer θ a₀ 0 = a₀ :=
  Fin.induction_zero ..

theorem evalLayer_succ_eq_stepLayer (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) :
    A.evalLayer θ a₀ ℓ.succ = A.stepLayer θ ℓ (A.evalLayer θ a₀ ℓ.castSucc) :=
  Fin.induction_succ ..

/-- Representation of `preActivation` via `TauCeti.Neuromanifold.dense`. -/
theorem preActivation_eq_dense (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) :
    A.preActivation θ a₀ ℓ =
      TauCeti.Neuromanifold.dense (θ ℓ) (A.evalLayer θ a₀ ℓ.castSucc) := (rfl)

/-- Matrix-vector form of the affine pre-activation `z^{(ℓ+1)} = W^{(ℓ)} a^{(ℓ)} + b^{(ℓ)}`. -/
theorem preActivation_eq_mulVec_add (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) :
    A.preActivation θ a₀ ℓ = (θ ℓ).1 *ᵥ A.evalLayer θ a₀ ℓ.castSucc + (θ ℓ).2 := by
  rw [preActivation, TauCeti.Neuromanifold.dense_apply]

/-- Coordinate formula for the affine pre-activation `z_j^{(ℓ+1)}`. -/
theorem preActivation_coord (A : FeedforwardNet K k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → K)
    (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) :
    A.preActivation θ a₀ ℓ j =
      ∑ u, (θ ℓ).1 j u * A.evalLayer θ a₀ ℓ.castSucc u + (θ ℓ).2 j := by
  simp only [preActivation_eq_mulVec_add, Pi.add_apply, mulVec, dotProduct]

/-- Compact layer recursion `a^{(ℓ+1)} = σ̃_{ℓ+1}(z^{(ℓ+1)})`. -/
theorem evalLayer_succ (A : FeedforwardNet K k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → K)
    (ℓ : Fin k) :
    A.evalLayer θ a₀ ℓ.succ =
      TauCeti.Neuromanifold.activation (A.activation ℓ) () (A.preActivation θ a₀ ℓ) :=
  Fin.induction_succ ..

/-- Coordinate layer recursion `a_j^{(ℓ+1)} = σ_{ℓ+1}(z_j^{(ℓ+1)})`. -/
theorem evalLayer_succ_coord (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) :
    A.evalLayer θ a₀ ℓ.succ j = A.activation ℓ (A.preActivation θ a₀ ℓ j) := by
  rw [evalLayer_succ, TauCeti.Neuromanifold.activation_apply]

theorem eval_eq_evalLayer_last (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) :
    A.eval θ a₀ = A.evalLayer θ a₀ (Fin.last k) := (rfl)

@[simp]
theorem evalFrom_last (A : FeedforwardNet K k) (θ : A.Parameters)
    (a : Fin (A.width (Fin.last k)) → K) :
    A.evalFrom θ (Fin.last k) a = a := by
  simp only [evalFrom, Fin.reverseInduction_last, id_eq]

@[simp]
theorem evalFrom_castSucc (A : FeedforwardNet K k) (θ : A.Parameters) (ℓ : Fin k)
    (a : Fin (A.width ℓ.castSucc) → K) :
    A.evalFrom θ ℓ.castSucc a = A.evalFrom θ ℓ.succ (A.stepLayer θ ℓ a) := by
  simp only [evalFrom, Fin.reverseInduction_castSucc]

/-- Prefix-suffix factorization of forward propagation: evaluating from any intermediate layer `m`
on the prefix activation `A.evalLayer θ a₀ m` yields the full output `A.eval θ a₀`. -/
@[simp]
theorem evalFrom_evalLayer (A : FeedforwardNet K k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → K)
    (m : Fin (k + 1)) :
    A.evalFrom θ m (A.evalLayer θ a₀ m) = A.eval θ a₀ := by
  induction m using Fin.reverseInduction with
  | last => rw [evalFrom_last, eval_eq_evalLayer_last]
  | cast _ ih => rw [evalFrom_castSucc, ← evalLayer_succ_eq_stepLayer, ih]

@[simp]
theorem evalFrom_zero (A : FeedforwardNet K k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → K) :
    A.evalFrom θ 0 a₀ = A.eval θ a₀ := by
  simpa only [evalLayer_zero] using A.evalFrom_evalLayer θ a₀ 0

/-- Layer `m` activation depends only on the parameters at transitions strictly preceding `m`. -/
theorem evalLayer_congr (A : FeedforwardNet K k) {θ θ' : A.Parameters} (a₀ : Fin (A.width 0) → K)
    (m : Fin (k + 1)) (h : ∀ i : Fin k, i.castSucc < m → θ i = θ' i) :
    A.evalLayer θ a₀ m = A.evalLayer θ' a₀ m := by
  induction m using Fin.induction with
  | zero => simp only [evalLayer_zero]
  | succ ℓ ih =>
    have hprev : A.evalLayer θ a₀ ℓ.castSucc = A.evalLayer θ' a₀ ℓ.castSucc :=
      ih fun i hi ↦ h i (hi.trans ℓ.castSucc_lt_succ)
    rw [evalLayer_succ_eq_stepLayer, evalLayer_succ_eq_stepLayer, hprev]
    simp only [stepLayer, h ℓ ℓ.castSucc_lt_succ]

/-- Suffix evaluation from layer `m` depends only on transitions at or after `m`. -/
theorem evalFrom_congr (A : FeedforwardNet K k) {θ θ' : A.Parameters} (m : Fin (k + 1))
    (a : Fin (A.width m) → K) (h : ∀ i : Fin k, m ≤ i.castSucc → θ i = θ' i) :
    A.evalFrom θ m a = A.evalFrom θ' m a := by
  induction m using Fin.reverseInduction with
  | last => simp only [evalFrom_last]
  | cast ℓ ih =>
    rw [evalFrom_castSucc, evalFrom_castSucc]
    have hstep : A.stepLayer θ ℓ a = A.stepLayer θ' ℓ a := by
      simp only [stepLayer, h ℓ le_rfl]
    rw [hstep]
    exact ih _ fun i hi ↦ h i (le_of_lt (ℓ.castSucc_lt_succ.trans_le hi))

/-- Updating weight `(ℓ, j, u)` leaves all activations up to layer `ℓ` unchanged and alters layer
`ℓ + 1` only at coordinate `j`. -/
theorem evalLayer_updateWeight_of_le (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ))
    (u : Fin (A.width ℓ.castSucc)) (val : K) {m : Fin (k + 1)} (hm : m ≤ ℓ.castSucc) :
    A.evalLayer (A.updateWeight θ ℓ j u val) a₀ m = A.evalLayer θ a₀ m :=
  A.evalLayer_congr a₀ m fun _ hi ↦
    A.updateWeight_of_ne_layer θ j u val (Fin.castSucc_lt_castSucc_iff.mp (hi.trans_le hm)).ne

/-- Updating bias `(ℓ, j)` leaves all activations up to layer `ℓ` unchanged. -/
theorem evalLayer_updateBias_of_le (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (val : K)
    {m : Fin (k + 1)} (hm : m ≤ ℓ.castSucc) :
    A.evalLayer (A.updateBias θ ℓ j val) a₀ m = A.evalLayer θ a₀ m :=
  A.evalLayer_congr a₀ m fun _ hi ↦
    A.updateBias_of_ne_layer θ j val (Fin.castSucc_lt_castSucc_iff.mp (hi.trans_le hm)).ne

/-- Updating weight `(ℓ, j, u)` leaves all pre-activations `j' ≠ j` at layer `ℓ + 1` unchanged. -/
theorem preActivation_updateWeight_of_ne (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) {j j' : Fin (A.width ℓ.succ)}
    (u : Fin (A.width ℓ.castSucc)) (val : K) (hj : j' ≠ j) :
    A.preActivation (A.updateWeight θ ℓ j u val) a₀ ℓ j' = A.preActivation θ a₀ ℓ j' := by
  rw [preActivation_coord, preActivation_coord,
    A.evalLayer_updateWeight_of_le θ a₀ ℓ j u val le_rfl, A.updateWeight_snd]
  congr 1
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  rw [A.updateWeight_fst_of_ne θ ℓ j j' u u' val (fun h ↦ hj (Prod.mk.inj h).1)]

/-- Updating bias `(ℓ, j)` updates pre-activation `j` at layer `ℓ + 1` by replacing `(θ ℓ).2 j`
with `val`. -/
theorem preActivation_updateBias_same (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (val : K) :
    A.preActivation (A.updateBias θ ℓ j val) a₀ ℓ j =
      ∑ u, (θ ℓ).1 j u * A.evalLayer θ a₀ ℓ.castSucc u + val := by
  rw [preActivation_coord, A.evalLayer_updateBias_of_le θ a₀ ℓ j val le_rfl,
    A.updateBias_fst, A.updateBias_snd_same]

/-- Updating bias `(ℓ, j)` leaves all pre-activations `j' ≠ j` at layer `ℓ + 1` unchanged. -/
theorem preActivation_updateBias_of_ne (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) {j j' : Fin (A.width ℓ.succ)} (val : K)
    (hj : j' ≠ j) :
    A.preActivation (A.updateBias θ ℓ j val) a₀ ℓ j' = A.preActivation θ a₀ ℓ j' := by
  rw [preActivation_coord, preActivation_coord,
    A.evalLayer_updateBias_of_le θ a₀ ℓ j val le_rfl, A.updateBias_fst,
    A.updateBias_snd_of_ne θ ℓ val hj]

/-- Updating weight `(ℓ, j, u)` replaces only neuron `j` of `A.evalLayer θ a₀ ℓ.succ`. -/
theorem evalLayer_succ_updateWeight (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ))
    (u : Fin (A.width ℓ.castSucc)) (val : K) :
    A.evalLayer (A.updateWeight θ ℓ j u val) a₀ ℓ.succ =
      Function.update (A.evalLayer θ a₀ ℓ.succ) j
        (A.activation ℓ (A.preActivation (A.updateWeight θ ℓ j u val) a₀ ℓ j)) := by
  funext j'
  by_cases hj : j' = j
  · subst hj
    rw [Function.update_self, evalLayer_succ_coord]
  · rw [Function.update_of_ne hj, evalLayer_succ_coord, evalLayer_succ_coord,
      A.preActivation_updateWeight_of_ne θ a₀ ℓ u val hj]

/-- Updating bias `(ℓ, j)` replaces only neuron `j` of `A.evalLayer θ a₀ ℓ.succ`. -/
theorem evalLayer_succ_updateBias (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (val : K) :
    A.evalLayer (A.updateBias θ ℓ j val) a₀ ℓ.succ =
      Function.update (A.evalLayer θ a₀ ℓ.succ) j
        (A.activation ℓ (A.preActivation (A.updateBias θ ℓ j val) a₀ ℓ j)) := by
  funext j'
  by_cases hj : j' = j
  · subst hj
    rw [Function.update_self, evalLayer_succ_coord]
  · rw [Function.update_of_ne hj, evalLayer_succ_coord, evalLayer_succ_coord,
      A.preActivation_updateBias_of_ne θ a₀ ℓ val hj]

/-- Localization of a single weight update `(ℓ, j, u)` inside full network evaluation. -/
theorem eval_updateWeight_eq (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ))
    (u : Fin (A.width ℓ.castSucc)) (val : K) :
    A.eval (A.updateWeight θ ℓ j u val) a₀ =
      A.evalFrom θ ℓ.succ
        (Function.update (A.evalLayer θ a₀ ℓ.succ) j
          (A.activation ℓ (A.preActivation (A.updateWeight θ ℓ j u val) a₀ ℓ j))) := by
  rw [← A.evalFrom_evalLayer (A.updateWeight θ ℓ j u val) a₀ ℓ.succ,
    A.evalLayer_succ_updateWeight]
  exact A.evalFrom_congr ℓ.succ _ fun _ hi ↦
    A.updateWeight_of_ne_layer θ j u val
      (Fin.castSucc_lt_castSucc_iff.mp (ℓ.castSucc_lt_succ.trans_le hi)).ne'

/-- Localization of a single bias update `(ℓ, j)` inside full network evaluation. -/
theorem eval_updateBias_eq (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (val : K) :
    A.eval (A.updateBias θ ℓ j val) a₀ =
      A.evalFrom θ ℓ.succ
        (Function.update (A.evalLayer θ a₀ ℓ.succ) j
          (A.activation ℓ (A.preActivation (A.updateBias θ ℓ j val) a₀ ℓ j))) := by
  rw [← A.evalFrom_evalLayer (A.updateBias θ ℓ j val) a₀ ℓ.succ,
    A.evalLayer_succ_updateBias]
  exact A.evalFrom_congr ℓ.succ _ fun _ hi ↦
    A.updateBias_of_ne_layer θ j val
      (Fin.castSucc_lt_castSucc_iff.mp (ℓ.castSucc_lt_succ.trans_le hi)).ne'

/-- Every hidden-layer (and input-layer) activation of `A` coincides with `evalPrefix` of the
underlying `TauCeti.Neuromanifold.MLPSpec`. -/
theorem evalLayer_eq_toMLPSpec_evalPrefix (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (m : Fin (k + 1)) (hm : m.val < k) :
    A.evalLayer θ a₀ m = A.toMLPSpec.evalPrefix θ a₀ m := by
  let θM : A.toMLPSpec.Parameters := θ
  let aM : Fin (A.toMLPSpec.width 0) → K := a₀
  change A.evalLayer θ a₀ m = A.toMLPSpec.evalPrefix θM aM m
  induction m using Fin.induction with
  | zero =>
    rw [evalLayer_zero, TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
  | succ ℓ ih =>
    have hℓ : ℓ.val + 1 < k := hm
    have hprev : A.evalLayer θ a₀ ℓ.castSucc = A.toMLPSpec.evalPrefix θM aM ℓ.castSucc :=
      ih (by simp only [Fin.val_castSucc]; omega)
    funext j
    rw [evalLayer_succ_coord, preActivation_eq_mulVec_add, Pi.add_apply, hprev,
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ,
      A.toMLPSpec.layerActivation_of_lt ℓ hℓ, toMLPSpec_activation]
    rfl

/-- In positive depth `k + 1`, the final pre-activation `z^{(k+1)}` equals the linear-output
realization `A.toMLPSpec.realize θ a₀`. -/
theorem preActivation_last_eq_toMLPSpec_realize (A : FeedforwardNet K (k + 1)) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) :
    A.preActivation θ a₀ (Fin.last k) = A.toMLPSpec.realize θ a₀ := by
  let θM : A.toMLPSpec.Parameters := θ
  let aM : Fin (A.toMLPSpec.width 0) → K := a₀
  rw [preActivation_eq_mulVec_add,
    A.evalLayer_eq_toMLPSpec_evalPrefix θ a₀ (Fin.last k).castSucc (by simp)]
  exact (TauCeti.Neuromanifold.MLPSpec.realize_succ A.toMLPSpec θM aM).symm

/-- In positive depth `k + 1`, `A.eval θ a₀` applies the output activation `A.activation (last k)`
coordinatewise to `A.toMLPSpec.realize θ a₀`. -/
theorem eval_eq_activation_toMLPSpec_realize (A : FeedforwardNet K (k + 1)) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) :
    A.eval θ a₀ =
      TauCeti.Neuromanifold.activation (A.activation (Fin.last k)) ()
        (A.toMLPSpec.realize θ a₀) := by
  change A.evalLayer θ a₀ (Fin.last k).succ = _
  rw [evalLayer_succ, preActivation_last_eq_toMLPSpec_realize]
  rfl

end Semiring

section Ring

variable [NonAssocRing K]

/-- Exact affine dependence of `z_j^{(ℓ+1)}` on the single weight `w_{j,u}^{(ℓ)}`. -/
theorem preActivation_updateWeight_same (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ))
    (u : Fin (A.width ℓ.castSucc)) (val : K) :
    A.preActivation (A.updateWeight θ ℓ j u val) a₀ ℓ j =
      A.preActivation θ a₀ ℓ j + (val - (θ ℓ).1 j u) * A.evalLayer θ a₀ ℓ.castSucc u := by
  classical
  rw [preActivation_coord, preActivation_coord,
    A.evalLayer_updateWeight_of_le θ a₀ ℓ j u val le_rfl, A.updateWeight_snd]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ (fun u' ↦ (θ ℓ).1 j u' * A.evalLayer θ a₀ ℓ.castSucc u')
      (Finset.mem_univ u), A.updateWeight_fst_same]
  have hsum :
      ∑ u' ∈ Finset.univ.erase u,
          (A.updateWeight θ ℓ j u val ℓ).1 j u' * A.evalLayer θ a₀ ℓ.castSucc u' =
        ∑ u' ∈ Finset.univ.erase u, (θ ℓ).1 j u' * A.evalLayer θ a₀ ℓ.castSucc u' := by
    refine Finset.sum_congr rfl fun u' hu' ↦ ?_
    rw [A.updateWeight_fst_of_ne θ ℓ j j u u' val
      (fun h ↦ (Finset.ne_of_mem_erase hu') (Prod.mk.inj h).2)]
  rw [hsum, sub_mul]
  abel

/-- Exact affine dependence of `z_j^{(ℓ+1)}` on the single bias `b_j^{(ℓ)}`. -/
theorem preActivation_updateBias_same_eq_add_sub (A : FeedforwardNet K k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → K) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (val : K) :
    A.preActivation (A.updateBias θ ℓ j val) a₀ ℓ j =
      A.preActivation θ a₀ ℓ j + (val - (θ ℓ).2 j) := by
  rw [preActivation_updateBias_same, preActivation_coord]
  abel

end Ring

/-- Every hidden-layer and output-layer activation of a uniform logistic-sigmoid network lies in
the open unit interval `(0, 1)`. -/
theorem uniform_sigmoid_evalLayer_succ_mem_Ioo (width : Fin (k + 1) → ℕ)
    (θ : (uniform width Real.sigmoid).Parameters) (a₀ : Fin (width 0) → ℝ) (ℓ : Fin k)
    (j : Fin (width ℓ.succ)) :
    (uniform width Real.sigmoid).evalLayer θ a₀ ℓ.succ j ∈ Set.Ioo (0 : ℝ) 1 := by
  let A := uniform width Real.sigmoid
  have h := A.evalLayer_succ_coord θ a₀ ℓ j
  rw [h, uniform_activation]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

end Forward

end FeedforwardNet

-- Private non-vacuity check on a genuine 2-layer real logistic network with widths [3, 2, 2].
example :
    let A := FeedforwardNet.uniform (![3, 2, 2] : Fin 3 → ℕ) Real.sigmoid
    A.weightCount = 10 ∧ A.biasCount = 4 ∧ A.paramCount = 14 ∧
      Module.finrank ℝ A.Parameters = 14 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [FeedforwardNet.weightCount, Fin.sum_univ_two]
  · simp [FeedforwardNet.biasCount, Fin.sum_univ_two]
  · simp [FeedforwardNet.paramCount, FeedforwardNet.weightCount, FeedforwardNet.biasCount,
      Fin.sum_univ_two]
  · rw [FeedforwardNet.finrank_parameters]
    simp [FeedforwardNet.paramCount, FeedforwardNet.weightCount, FeedforwardNet.biasCount,
      Fin.sum_univ_two]

end NeuralNetwork
end PaperLib
