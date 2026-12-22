/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.HenonLayer
public import PaperLib.NumericalAnalysis.NeuralNetwork.SmoothApproximation

import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.IsotopyExtension
import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.RidgeFlow
import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.RidgeSplitting
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

/-!
# Neural Hénon Symplectomorphisms and Universal Symplectic Approximation

Neural Hénon architectures (`Dynamics.HenonNetLayer` and `Dynamics.HenonNet`) built by feeding
arbitrary-depth scalar feedforward networks `NeuralNetwork.ANNChain n 1` (including shallow
`length = 2` realizations via `ANN.ofShallowParams`) into four-fold reversible Hénon layers
`henonLayer`, together with exact analytical invertibility, `C^k` and `C^∞` regularity, exact
symplecticity independent of network weights, universal approximation of compactly supported
Hamiltonian flows, universal approximation of global symplectic embeddings `ℝ^{2k} → ℝ^{2n}` by
linear–HénonNet compositions, and affine-activation (`id`) sharpness counterexamples under standard
Lean axioms.

## Main definitions

- `Dynamics.HenonNetLayer`, `Dynamics.HenonNet`: single neural Hénon layer and finite-depth
  neural Hénon symplectomorphism architectures.
- `Dynamics.HenonNetLayer.toANN`, `Dynamics.HenonNetLayer.evalPotential`,
  `Dynamics.HenonNetLayer.eval`, `Dynamics.HenonNetLayer.evalInv`,
  `Dynamics.HenonNetLayer.ofANN`, `Dynamics.HenonNetLayer.ofShallowParams`: layer realizations,
  analytical inverses, and shallow-parameter embeddings.
- `Dynamics.HenonNet.id`, `Dynamics.HenonNet.depth`, `Dynamics.HenonNet.single`,
  `Dynamics.HenonNet.comp`, `Dynamics.HenonNet.eval`, `Dynamics.HenonNet.evalInv`,
  `Dynamics.HenonNet.evalEquiv`, `Dynamics.HenonNet.IsShallow`: composite architecture
  operations, phase-space permutation realization, and depth-`2` potential shallowness.

## Main results

- `Dynamics.HenonNet.evalInv_eval`, `Dynamics.HenonNet.eval_evalInv`,
  `Dynamics.HenonNet.contDiff_eval`, `Dynamics.HenonNet.contDiff_infty_eval`,
  `Dynamics.HenonNet.isSymplecticMap_eval`, `Dynamics.HenonNet.isSymplecticMap_evalInv`: exact
  invertibility for every activation, `C^k` and `C^∞` regularity, and global symplecticity
  independent of weights and shifts.
- `Dynamics.HenonNet.exists_eval_approx_compactSupport_hamiltonianFlow` and its specializations to
  `Real.tanh`, `Real.sigmoid`, and `Real.softplus`: universal approximation of compactly
  supported Hamiltonian flows by shallow neural Hénon symplectomorphisms.
- `Dynamics.HenonNet.exists_comp_euclidJacobian_approx_on_compact`,
  `Dynamics.HenonNet.exists_comp_symplecticStiefel_approx_on_compact`,
  `Dynamics.HenonNet.exists_comp_symplecticGroup_approx_on_compact`,
  `Dynamics.HenonNet.exists_eval_approx_on_compact_of_euclidJacobian_eq_one`, and their
  `Real.tanh` specializations: universal approximation of global symplectic embeddings
  `ℝ^{2k} → ℝ^{2n}` on compact sets.
- `Dynamics.HenonNet.exists_isShallow_and_not_isShallow`,
  `Dynamics.HenonNetLayer.exists_translation_eval_id`,
  `Dynamics.HenonNet.exists_translation_eval_id`,
  `Dynamics.HenonNet.not_exists_comp_linear_eval_id_approx_ridgeFlow`,
  `Dynamics.HenonNet.not_exists_eval_id_approx_ridgeFlow`: non-vacuity of `IsShallow` and
  sharpness counterexamples showing affine-activation translation collapse.

## References

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press (2017), ISBN 978-0-19-879489-9, doi:10.1093/oso/9780198794899.001.0001.
- K. Hornik, *Approximation capabilities of multilayer feedforward networks*, Neural Networks **4**
  (1991), 251–257.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill (1991), ISBN 0-07-054236-8.
* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).

## Tags

HénonNet, symplectic neural network, symplectomorphism, Hamiltonian flow, universal approximation
-/

public section

namespace Dynamics

open Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Neural Hénon Layers -/

/-- A single neural Hénon layer on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`, pairing a scalar-output
feedforward network chain `potential : NeuralNetwork.ANNChain n 1` of arbitrary depth with a
phase-space shift vector `shift : EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure HenonNetLayer (n : ℕ) where
  /-- Scalar feedforward potential network mapping `ℝ^n` to `ℝ^1`. -/
  potential : NeuralNetwork.ANNChain n 1
  /-- Shift vector `η ∈ ℝ^n` appearing in the reversible Hénon step. -/
  shift : EuclideanSpace ℝ (Fin n)

namespace HenonNetLayer

section LayerOps

variable {n : ℕ}

/-- Bundle the scalar potential chain of `L : HenonNetLayer n` as a `NeuralNetwork.ANN` with
input dimension `n` and output dimension `1`. -/
@[expose] def toANN (L : HenonNetLayer n) : NeuralNetwork.ANN := ⟨n, 1, L.potential⟩

theorem toANN_def (L : HenonNetLayer n) : L.toANN = ⟨n, 1, L.potential⟩ := by rfl

@[simp, grind =] theorem toANN_inDim (L : HenonNetLayer n) : L.toANN.inDim = n := by rfl

@[simp, grind =] theorem toANN_outDim (L : HenonNetLayer n) : L.toANN.outDim = 1 := by rfl

@[simp, grind =] theorem toANN_chain (L : HenonNetLayer n) : L.toANN.chain = L.potential := by rfl

@[simp, grind =] theorem length_toANN (L : HenonNetLayer n) :
    L.toANN.length = L.potential.length := by rfl

/-- Scalar potential `EuclideanSpace ℝ (Fin n) → ℝ` realized by `L.potential` under scalar
activation `a : ℝ → ℝ`. -/
def evalPotential (L : HenonNetLayer n) (a : ℝ → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  L.toANN.realizeEuclidScalar a rfl rfl

theorem evalPotential_def (L : HenonNetLayer n) (a : ℝ → ℝ) :
    L.evalPotential a = L.toANN.realizeEuclidScalar a rfl rfl := by rfl

theorem evalPotential_apply (L : HenonNetLayer n) (a : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    L.evalPotential a y = L.toANN.realizeEuclidScalar a rfl rfl y := by rfl

/-- If `a` is `C^k`, then the scalar potential `L.evalPotential a` is `C^k`. -/
@[fun_prop]
theorem contDiff_evalPotential (L : HenonNetLayer n) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) : ContDiff ℝ k (L.evalPotential a) := by
  rw [evalPotential_def]; exact L.toANN.contDiff_realizeEuclidScalar ha rfl rfl

/-- If `a` is continuous, then the scalar potential `L.evalPotential a` is continuous. -/
@[fun_prop]
theorem continuous_evalPotential (L : HenonNetLayer n) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (L.evalPotential a) := by
  rw [evalPotential_def]; exact L.toANN.continuous_realizeEuclidScalar ha rfl rfl

/-- Forward four-fold symplectic Hénon map realized by `L` with activation `a`. -/
noncomputable def eval (L : HenonNetLayer n) (a : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  henonLayer (L.evalPotential a) L.shift

theorem eval_def (L : HenonNetLayer n) (a : ℝ → ℝ) :
    L.eval a = henonLayer (L.evalPotential a) L.shift := by rfl

theorem eval_apply (L : HenonNetLayer n) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    L.eval a z = henonLayer (L.evalPotential a) L.shift z := by rfl

/-- Exact analytical inverse of the four-fold neural Hénon layer `L.eval a`. -/
noncomputable def evalInv (L : HenonNetLayer n) (a : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  henonLayerInv (L.evalPotential a) L.shift

theorem evalInv_def (L : HenonNetLayer n) (a : ℝ → ℝ) :
    L.evalInv a = henonLayerInv (L.evalPotential a) L.shift := by rfl

theorem evalInv_apply (L : HenonNetLayer n) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    L.evalInv a z = henonLayerInv (L.evalPotential a) L.shift z := by rfl

/-- Exact left-inverse identity `L.evalInv a (L.eval a z) = z` for every activation `a : ℝ → ℝ`
without any smoothness assumption. -/
@[simp, grind =]
theorem evalInv_eval (L : HenonNetLayer n) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    L.evalInv a (L.eval a z) = z := by
  rw [eval_def, evalInv_def]; exact henonLayerInv_henonLayer (L.evalPotential a) L.shift z

/-- Exact right-inverse identity `L.eval a (L.evalInv a z) = z` for every activation `a : ℝ → ℝ`
without any smoothness assumption. -/
@[simp, grind =]
theorem eval_evalInv (L : HenonNetLayer n) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    L.eval a (L.evalInv a z) = z := by
  rw [eval_def, evalInv_def]; exact henonLayer_henonLayerInv (L.evalPotential a) L.shift z

/-- Every neural Hénon layer `L.eval a` is bijective for every activation `a : ℝ → ℝ`. -/
theorem bijective_eval (L : HenonNetLayer n) (a : ℝ → ℝ) : Function.Bijective (L.eval a) :=
  Function.bijective_iff_has_inverse.mpr ⟨L.evalInv a, L.evalInv_eval a, L.eval_evalInv a⟩

/-- If `a` is `C^{k + 1}`, then the layer map `L.eval a` is `C^k`. -/
@[fun_prop]
theorem contDiff_eval (L : HenonNetLayer n) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ (k + 1) a) : ContDiff ℝ k (L.eval a) := by
  rw [eval_def]; exact contDiff_henonLayer (L.contDiff_evalPotential ha) L.shift

/-- If `a` is `C^{k + 1}`, then the inverse layer map `L.evalInv a` is `C^k`. -/
@[fun_prop]
theorem contDiff_evalInv (L : HenonNetLayer n) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ (k + 1) a) : ContDiff ℝ k (L.evalInv a) := by
  rw [evalInv_def]; exact contDiff_henonLayerInv (L.contDiff_evalPotential ha) L.shift

/-- If `a` is `C^2`, then `L.eval a` is globally symplectic regardless of weights and shifts. -/
theorem isSymplecticMap_eval (L : HenonNetLayer n) {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) :
    IsSymplecticMap (L.eval a) := by
  rw [eval_def]; exact isSymplecticMap_henonLayer (L.contDiff_evalPotential ha) L.shift

/-- If `a` is `C^2`, then `L.evalInv a` is globally symplectic regardless of weights and shifts. -/
theorem isSymplecticMap_evalInv (L : HenonNetLayer n) {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) :
    IsSymplecticMap (L.evalInv a) := by
  rw [evalInv_def]; exact isSymplecticMap_henonLayerInv (L.contDiff_evalPotential ha) L.shift

/-- Construct a `HenonNetLayer n` from an arbitrary scalar-output `NeuralNetwork.ANN` with
`hin : Φ.inDim = n` and `hout : Φ.outDim = 1` together with a shift `η`. -/
def ofANN (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = 1)
    (η : EuclideanSpace ℝ (Fin n)) : HenonNetLayer n where
  potential := Φ.chain.cast hin hout
  shift := η

theorem ofANN_def (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = 1)
    (η : EuclideanSpace ℝ (Fin n)) :
    ofANN Φ hin hout η = ⟨Φ.chain.cast hin hout, η⟩ := by rfl

@[simp, grind =] theorem ofANN_shift (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 1) (η : EuclideanSpace ℝ (Fin n)) :
    (ofANN Φ hin hout η).shift = η := by rfl

@[simp, grind =] theorem length_ofANN (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 1) (η : EuclideanSpace ℝ (Fin n)) :
    (ofANN Φ hin hout η).potential.length = Φ.length := by
  rcases Φ with ⟨m, k, ch⟩
  rw [ofANN_def, NeuralNetwork.ANNChain.length_cast, NeuralNetwork.ANN.length_mk]

@[simp, grind =] theorem evalPotential_ofANN (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 1) (η : EuclideanSpace ℝ (Fin n)) (a : ℝ → ℝ) :
    (ofANN Φ hin hout η).evalPotential a = Φ.realizeEuclidScalar a hin hout := by
  funext x
  rcases Φ with ⟨m, k, ch⟩
  change (NeuralNetwork.ANN.mk n 1 (ch.cast hin hout)).realizeEuclidScalar a rfl rfl x =
    (NeuralNetwork.ANN.mk m k ch).realizeEuclidScalar a hin hout x
  rw [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_apply,
    NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cast,
    NeuralNetwork.castVec_apply, NeuralNetwork.castVec_rfl,
    NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_apply,
    NeuralNetwork.ANN.realize_mk]
  rfl

theorem evalPotential_ofANN_apply (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 1) (η : EuclideanSpace ℝ (Fin n)) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ofANN Φ hin hout η).evalPotential a x = Φ.realizeEuclidScalar a hin hout x := by
  rw [evalPotential_ofANN]

/-- Construct a shallow (`length = 2`) `HenonNetLayer n` from shallow network parameters
`P : ShallowNetwork.Params n N` (via `NeuralNetwork.ANN.ofShallowParams P`) and shift `η`. -/
def ofShallowParams {N : ℕ} (P : ShallowNetwork.Params n N)
    (η : EuclideanSpace ℝ (Fin n)) : HenonNetLayer n :=
  ofANN (NeuralNetwork.ANN.ofShallowParams P) (NeuralNetwork.ANN.ofShallowParams_inDim P)
    (NeuralNetwork.ANN.ofShallowParams_outDim P) η

theorem ofShallowParams_def {N : ℕ} (P : ShallowNetwork.Params n N)
    (η : EuclideanSpace ℝ (Fin n)) :
    ofShallowParams P η =
      ofANN (NeuralNetwork.ANN.ofShallowParams P) (NeuralNetwork.ANN.ofShallowParams_inDim P)
        (NeuralNetwork.ANN.ofShallowParams_outDim P) η := by rfl

@[simp, grind =] theorem ofShallowParams_shift {N : ℕ} (P : ShallowNetwork.Params n N)
    (η : EuclideanSpace ℝ (Fin n)) : (ofShallowParams P η).shift = η := by rfl

@[simp, grind =] theorem length_ofShallowParams {N : ℕ} (P : ShallowNetwork.Params n N)
    (η : EuclideanSpace ℝ (Fin n)) : (ofShallowParams P η).potential.length = 2 := by
  rw [ofShallowParams_def, length_ofANN, NeuralNetwork.ANN.ofShallowParams_length]

@[simp, grind =] theorem evalPotential_ofShallowParams {N : ℕ} (P : ShallowNetwork.Params n N)
    (η : EuclideanSpace ℝ (Fin n)) (a : ℝ → ℝ) :
    (ofShallowParams P η).evalPotential a = ShallowNetwork.eval a P := by
  rw [ofShallowParams_def, evalPotential_ofANN,
    NeuralNetwork.ANN.realizeEuclidScalar_ofShallowParams_eq]

theorem evalPotential_ofShallowParams_apply {N : ℕ} (P : ShallowNetwork.Params n N)
    (η : EuclideanSpace ℝ (Fin n)) (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (ofShallowParams P η).evalPotential a x = ShallowNetwork.eval a P x := by
  rw [evalPotential_ofShallowParams]

end LayerOps

end HenonNetLayer

/-! ### 2. Neural Hénon Symplectomorphisms (`HenonNet`) -/

/-- A neural Hénon symplectomorphism (HénonNet) on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` consisting
of an ordered finite list of neural Hénon layers applied head-first (`H = H_M ∘ ... ∘ H_1`). -/
@[ext]
structure HenonNet (n : ℕ) where
  /-- Ordered list of four-fold neural Hénon layers, applied head-first. -/
  layers : List (HenonNetLayer n)

namespace HenonNet

section Architecture

variable {n : ℕ}

/-- The depth-`0` identity `HenonNet n` with empty layer list. -/
def id (n : ℕ) : HenonNet n := ⟨[]⟩

theorem id_def (n : ℕ) : HenonNet.id n = ⟨[]⟩ := by rfl

@[simp, grind =] theorem layers_id (n : ℕ) : (HenonNet.id n).layers = [] := by rfl

/-- Canonical `Inhabited` instance for `HenonNet n`, given by `HenonNet.id n`. -/
instance instInhabited (n : ℕ) : Inhabited (HenonNet n) := ⟨HenonNet.id n⟩

@[simp, grind =] theorem default_eq_id (n : ℕ) : (default : HenonNet n) = HenonNet.id n := by rfl

/-- Number of four-fold Hénon layers in `H : HenonNet n`. -/
def depth (H : HenonNet n) : ℕ := H.layers.length

theorem depth_def (H : HenonNet n) : H.depth = H.layers.length := by rfl

@[simp, grind =] theorem depth_mk (layers : List (HenonNetLayer n)) :
    (HenonNet.mk layers).depth = layers.length := by rfl

@[simp, grind =] theorem depth_id (n : ℕ) : (HenonNet.id n).depth = 0 := by rfl

/-- Construct a depth-`1` `HenonNet n` from a single `HenonNetLayer n`. -/
def single (L : HenonNetLayer n) : HenonNet n := ⟨[L]⟩

theorem single_def (L : HenonNetLayer n) : HenonNet.single L = ⟨[L]⟩ := by rfl

@[simp, grind =] theorem layers_single (L : HenonNetLayer n) :
    (HenonNet.single L).layers = [L] := by rfl

@[simp, grind =] theorem depth_single (L : HenonNetLayer n) :
    (HenonNet.single L).depth = 1 := by rfl

/-- Sequential composition `H₂.comp H₁` applying `H₁` first and `H₂` second, with layer list
`H₁.layers ++ H₂.layers`. -/
def comp (H₂ H₁ : HenonNet n) : HenonNet n := ⟨H₁.layers ++ H₂.layers⟩

theorem comp_def (H₂ H₁ : HenonNet n) : H₂.comp H₁ = ⟨H₁.layers ++ H₂.layers⟩ := by rfl

@[simp, grind =] theorem layers_comp (H₂ H₁ : HenonNet n) :
    (H₂.comp H₁).layers = H₁.layers ++ H₂.layers := by rfl

@[simp, grind =] theorem depth_comp (H₂ H₁ : HenonNet n) :
    (H₂.comp H₁).depth = H₁.depth + H₂.depth := by simp [depth_def]

@[simp, grind =] theorem comp_id (H : HenonNet n) : H.comp (HenonNet.id n) = H := by ext; simp

@[simp, grind =] theorem id_comp (H : HenonNet n) : (HenonNet.id n).comp H = H := by ext; simp

theorem comp_assoc (H₃ H₂ H₁ : HenonNet n) :
    (H₃.comp H₂).comp H₁ = H₃.comp (H₂.comp H₁) := by ext; simp [List.append_assoc]

/-- Forward map on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` realized by `H : HenonNet n` under scalar
activation `a : ℝ → ℝ`. -/
noncomputable def eval (H : HenonNet n) (a : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  henonComp (H.layers.map fun L ↦ (L.evalPotential a, L.shift))

theorem eval_def (H : HenonNet n) (a : ℝ → ℝ) :
    H.eval a = henonComp (H.layers.map fun L ↦ (L.evalPotential a, L.shift)) := by rfl

theorem eval_apply (H : HenonNet n) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    H.eval a z = henonComp (H.layers.map fun L ↦ (L.evalPotential a, L.shift)) z := by rfl

@[simp, grind =] theorem eval_id (a : ℝ → ℝ) : (HenonNet.id n).eval a = _root_.id := by
  rw [eval_def, layers_id, List.map_nil, henonComp_nil]

@[simp, grind =] theorem eval_single (L : HenonNetLayer n) (a : ℝ → ℝ) :
    (HenonNet.single L).eval a = L.eval a := by
  rw [eval_def, layers_single, List.map_singleton, henonComp_singleton, L.eval_def]

@[simp, grind =] theorem eval_comp (H₂ H₁ : HenonNet n) (a : ℝ → ℝ) :
    (H₂.comp H₁).eval a = H₂.eval a ∘ H₁.eval a := by
  rw [eval_def, layers_comp, List.map_append, henonComp_append, eval_def, eval_def]

/-- Exact analytical inverse map realized by `H : HenonNet n` under scalar activation `a : ℝ → ℝ`,
reversing layer order and replacing each four-fold layer with its exact inverse. -/
noncomputable def evalInv (H : HenonNet n) (a : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  henonCompInv (H.layers.map fun L ↦ (L.evalPotential a, L.shift))

theorem evalInv_def (H : HenonNet n) (a : ℝ → ℝ) :
    H.evalInv a = henonCompInv (H.layers.map fun L ↦ (L.evalPotential a, L.shift)) := by rfl

theorem evalInv_apply (H : HenonNet n) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    H.evalInv a z = henonCompInv (H.layers.map fun L ↦ (L.evalPotential a, L.shift)) z := by rfl

@[simp, grind =] theorem evalInv_id (a : ℝ → ℝ) : (HenonNet.id n).evalInv a = _root_.id := by
  rw [evalInv_def, layers_id, List.map_nil, henonCompInv_nil]

@[simp, grind =] theorem evalInv_single (L : HenonNetLayer n) (a : ℝ → ℝ) :
    (HenonNet.single L).evalInv a = L.evalInv a := by
  rw [evalInv_def, layers_single, List.map_singleton, henonCompInv_singleton, L.evalInv_def]

@[simp, grind =] theorem evalInv_comp (H₂ H₁ : HenonNet n) (a : ℝ → ℝ) :
    (H₂.comp H₁).evalInv a = H₁.evalInv a ∘ H₂.evalInv a := by
  rw [evalInv_def, layers_comp, List.map_append, henonCompInv_append, evalInv_def, evalInv_def]

/-- Exact analytical left-inverse identity `H.evalInv a (H.eval a z) = z` valid for EVERY
activation `a : ℝ → ℝ` without any smoothness assumption. -/
@[simp, grind =]
theorem evalInv_eval (H : HenonNet n) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    H.evalInv a (H.eval a z) = z := by
  rw [eval_def, evalInv_def]; exact henonCompInv_henonComp _ z

/-- Exact analytical right-inverse identity `H.eval a (H.evalInv a z) = z` valid for EVERY
activation `a : ℝ → ℝ` without any smoothness assumption. -/
@[simp, grind =]
theorem eval_evalInv (H : HenonNet n) (a : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    H.eval a (H.evalInv a z) = z := by
  rw [eval_def, evalInv_def]; exact henonComp_henonCompInv _ z

/-- Every `H.eval a` is a global bijection on phase space for every activation `a : ℝ → ℝ`. -/
theorem bijective_eval (H : HenonNet n) (a : ℝ → ℝ) : Function.Bijective (H.eval a) :=
  Function.bijective_iff_has_inverse.mpr ⟨H.evalInv a, H.evalInv_eval a, H.eval_evalInv a⟩

/-- Every `H.evalInv a` is a global bijection on phase space for every activation `a : ℝ → ℝ`. -/
theorem bijective_evalInv (H : HenonNet n) (a : ℝ → ℝ) : Function.Bijective (H.evalInv a) :=
  Function.bijective_iff_has_inverse.mpr ⟨H.eval a, H.eval_evalInv a, H.evalInv_eval a⟩

/-- Bundled phase-space permutation induced by `H.eval a` with exact analytical inverse
`H.evalInv a`. -/
noncomputable def evalEquiv (H : HenonNet n) (a : ℝ → ℝ) :
    Equiv.Perm (EuclideanSpace ℝ (Fin n ⊕ Fin n)) where
  toFun := H.eval a
  invFun := H.evalInv a
  left_inv := H.evalInv_eval a
  right_inv := H.eval_evalInv a

theorem evalEquiv_def (H : HenonNet n) (a : ℝ → ℝ) :
    H.evalEquiv a = ⟨H.eval a, H.evalInv a, H.evalInv_eval a, H.eval_evalInv a⟩ := by rfl

@[simp, grind =] theorem evalEquiv_apply (H : HenonNet n) (a : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : H.evalEquiv a z = H.eval a z := by rfl

@[simp, grind =] theorem evalEquiv_symm_apply (H : HenonNet n) (a : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : (H.evalEquiv a).symm z = H.evalInv a z := by rfl

theorem evalEquiv_id (a : ℝ → ℝ) : (HenonNet.id n).evalEquiv a = Equiv.refl _ := by ext z; simp

theorem evalEquiv_comp (H₂ H₁ : HenonNet n) (a : ℝ → ℝ) :
    (H₂.comp H₁).evalEquiv a = (H₁.evalEquiv a).trans (H₂.evalEquiv a) := by ext z; simp

/-- If `a` is `C^{k + 1}`, then the composite `H.eval a` is `C^k` regardless of network weights. -/
@[fun_prop]
theorem contDiff_eval (H : HenonNet n) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ (k + 1) a) : ContDiff ℝ k (H.eval a) := by
  rw [eval_def]
  refine contDiff_henonComp fun p hp ↦ ?_
  obtain ⟨L, _, rfl⟩ := List.mem_map.mp hp
  exact L.contDiff_evalPotential ha

/-- If `a` is `C^{k + 1}`, then the inverse composite `H.evalInv a` is `C^k`. -/
@[fun_prop]
theorem contDiff_evalInv (H : HenonNet n) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ (k + 1) a) : ContDiff ℝ k (H.evalInv a) := by
  rw [evalInv_def]
  refine contDiff_henonCompInv fun p hp ↦ ?_
  obtain ⟨L, _, rfl⟩ := List.mem_map.mp hp
  exact L.contDiff_evalPotential ha

/-- If `a` is `C^∞`, then `H.eval a` is `C^∞`. -/
@[fun_prop]
theorem contDiff_infty_eval (H : HenonNet n) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (H.eval a) :=
  H.contDiff_eval (k := ∞) (by simpa using ha)

/-- If `a` is `C^∞`, then `H.evalInv a` is `C^∞`. -/
@[fun_prop]
theorem contDiff_infty_evalInv (H : HenonNet n) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (H.evalInv a) :=
  H.contDiff_evalInv (k := ∞) (by simpa using ha)

/-- If `a` is `C^1`, then `H.eval a` is continuous. -/
@[fun_prop]
theorem continuous_eval (H : HenonNet n) {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) :
    Continuous (H.eval a) :=
  (H.contDiff_eval (k := 0) (by simpa using ha)).continuous

/-- If `a` is `C^1`, then `H.evalInv a` is continuous. -/
@[fun_prop]
theorem continuous_evalInv (H : HenonNet n) {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) :
    Continuous (H.evalInv a) :=
  (H.contDiff_evalInv (k := 0) (by simpa using ha)).continuous

/-- Exact symplecticity independent of network weights: whenever `a` is `C^2`, `H.eval a` is a
global symplectic map on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem isSymplecticMap_eval (H : HenonNet n) {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) :
    IsSymplecticMap (H.eval a) := by
  rw [eval_def]
  refine isSymplecticMap_henonComp fun p hp ↦ ?_
  obtain ⟨L, _, rfl⟩ := List.mem_map.mp hp
  exact L.contDiff_evalPotential ha

/-- Exact symplecticity of the analytical inverse: whenever `a` is `C^2`, `H.evalInv a` is a
global symplectic map on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem isSymplecticMap_evalInv (H : HenonNet n) {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) :
    IsSymplecticMap (H.evalInv a) := by
  rw [evalInv_def]
  refine isSymplecticMap_henonCompInv fun p hp ↦ ?_
  obtain ⟨L, _, rfl⟩ := List.mem_map.mp hp
  exact L.contDiff_evalPotential ha

/-- Predicate asserting that every layer potential in `H : HenonNet n` is a shallow (depth-`2`)
feedforward neural network (`L.potential.length = 2`). -/
def IsShallow (H : HenonNet n) : Prop :=
  ∀ L ∈ H.layers, L.potential.length = 2

theorem isShallow_def (H : HenonNet n) :
    H.IsShallow ↔ ∀ L ∈ H.layers, L.potential.length = 2 := Iff.rfl

@[grind =] theorem isShallow_iff (H : HenonNet n) :
    H.IsShallow ↔ ∀ L ∈ H.layers, L.potential.length = 2 := Iff.rfl

@[simp, grind =] theorem isShallow_mk (layers : List (HenonNetLayer n)) :
    (HenonNet.mk layers).IsShallow ↔ ∀ L ∈ layers, L.potential.length = 2 := Iff.rfl

@[simp, grind =] theorem isShallow_id (n : ℕ) : (HenonNet.id n).IsShallow := by simp [isShallow_iff]

@[simp, grind =] theorem isShallow_single (L : HenonNetLayer n) :
    (HenonNet.single L).IsShallow ↔ L.potential.length = 2 := by simp [isShallow_iff]

@[simp, grind =] theorem isShallow_comp (H₂ H₁ : HenonNet n) :
    (H₂.comp H₁).IsShallow ↔ H₁.IsShallow ∧ H₂.IsShallow := by
  simp only [isShallow_iff, layers_comp, List.mem_append]; aesop

/-- Any `HenonNet` whose layers are built from `HenonNetLayer.ofShallowParams` is shallow. -/
theorem isShallow_of_ofShallowParams {M : ℕ} (N : Fin M → ℕ)
    (P : (j : Fin M) → ShallowNetwork.Params n (N j))
    (η : Fin M → EuclideanSpace ℝ (Fin n)) :
    (HenonNet.mk (List.ofFn fun j ↦ HenonNetLayer.ofShallowParams (P j) (η j))).IsShallow := by
  rw [isShallow_mk]
  intro L hL
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
  exact HenonNetLayer.length_ofShallowParams (P j) (η j)

/-- Non-vacuity witness: for every `n : ℕ`, there exist both a shallow (`IsShallow`, depth `1`)
and a non-shallow (`¬ IsShallow`, depth `1`, single affine layer potential) `HenonNet n`. -/
theorem exists_isShallow_and_not_isShallow (n : ℕ) :
    ∃ H₁ H₂ : HenonNet n, H₁.depth = 1 ∧ H₁.IsShallow ∧ H₂.depth = 1 ∧ ¬ H₂.IsShallow := by
  let L₁ : HenonNetLayer n := HenonNetLayer.ofShallowParams (ShallowNetwork.Params.zero n 1) 0
  let L₂ : HenonNetLayer n := ⟨NeuralNetwork.ANNChain.single ⟨0, 0⟩, 0⟩
  refine ⟨HenonNet.single L₁, HenonNet.single L₂, depth_single L₁, ?_, depth_single L₂, ?_⟩
  · simp [L₁]
  · simp [L₂]

end Architecture

/-! ### 3. Universal Approximation of Compactly Supported Hamiltonian Flows -/

section FlowApproximation

/-- **Universal approximation of compactly supported Hamiltonian flows by HénonNets**: for any
non-polynomial `C^∞` activation `a : ℝ → ℝ`, any smooth time-dependent Hamiltonian `H` vanishing
outside a spatial ball on `[0, 1]` with time-`1` flow `ψ 1`, any translation `c`, any compact set
`K ⊆ ℝ^{2n}`, and any `ε > 0`, there exists a shallow `HenonNet n` whose realization `net.eval a`
is a global `C^∞` bijective symplectomorphism uniformly `ε`-close to `z ↦ ψ 1 z + c` on `K`. -/
theorem exists_eval_approx_compactSupport_hamiltonianFlow {n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {R_H : ℝ} (hRH : 0 < R_H)
    (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, R_H ≤ ‖z‖ → H t z = 0)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hψ0 : ∀ z, ψ 0 z = z)
    (hψ_ode : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ψ s z)
        ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t)
    (c : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : HenonNet n,
      net.IsShallow ∧ ContDiff ℝ ∞ (net.eval a) ∧ IsSymplecticMap (net.eval a) ∧
        Function.Bijective (net.eval a) ∧ ∀ z ∈ K, ‖net.eval a z - (ψ 1 z + c)‖ < ε := by
  -- Step 1: Approximate the shifted time-1 flow on a ball containing K by smooth Hénon layers.
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
  let R : ℝ := max 0 R₀
  have hK_sub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_right 0 R₀))
  obtain ⟨layers, hlayers_props, hlayers_approx⟩ :=
    exists_henonComp_approx_compactSupport_hamiltonianFlow hRH hH hsupp hψ0 hψ_ode c
      (le_max_left 0 R₀) (half_pos hε)
  let M : ℕ := layers.length
  let V : Fin M → EuclideanSpace ℝ (Fin n) → ℝ := fun j ↦ layers[j].1
  let η : Fin M → EuclideanSpace ℝ (Fin n) := fun j ↦ layers[j].2
  have hlayers_eq : List.ofFn (fun j : Fin M ↦ (V j, η j)) = layers := by
    refine List.ext_getElem (by simp [M]) fun i hi _ ↦ ?_
    simp [V, η]
  -- Step 2: Obtain a uniform C^1 gradient perturbation radius and tolerance for `layers`.
  have hV_smooth : ∀ j : Fin M, ContDiff ℝ ∞ (V j) := fun j ↦
    (hlayers_props (layers[j]) (List.getElem_mem j.isLt)).1
  have hV_c2 : ∀ j : Fin M, ContDiff ℝ 2 (V j) := fun j ↦ (hV_smooth j).of_le (by simp)
  have hV_c1 : ∀ j : Fin M, ContDiff ℝ 1 (V j) := fun j ↦ (hV_smooth j).of_le (by simp)
  obtain ⟨R_pot, -, δ, hδ, hstab⟩ :=
    exists_henonComp_sub_lt_of_gradient_sub_lt hV_c2 η hK (half_pos hε)
  -- Step 3: Approximate each scalar potential in C^1 on `closedBall 0 R_pot` by a shallow network.
  have happrox_each : ∀ j : Fin M, ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
      (hout : Φ.outDim = 1), Φ.length = 2 ∧
      (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_pot,
        |Φ.realizeEuclidScalar a hin hout u - V j u| < δ) ∧
      (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_pot,
        ‖gradient (Φ.realizeEuclidScalar a hin hout) u - gradient (V j) u‖ < δ) := fun j ↦
    NeuralNetwork.ANN.exists_realizeEuclidScalar_c1_approx_of_not_polynomial ha hnp
      (isCompact_closedBall 0 R_pot) (hV_c1 j) hδ
  choose Φ hin hout hlen _ hgrad using happrox_each
  let net : HenonNet n :=
    ⟨List.ofFn fun j : Fin M ↦ HenonNetLayer.ofANN (Φ j) (hin j) (hout j) (η j)⟩
  let Vtilde : Fin M → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j ↦ (Φ j).realizeEuclidScalar a (hin j) (hout j)
  have hnet_eval : net.eval a = henonComp (List.ofFn fun j : Fin M ↦ (Vtilde j, η j)) := by
    rw [eval_def]
    congr 1
    rw [List.map_ofFn]
    congr 1
    funext j
    simp [Vtilde]
  -- Step 4: Verify shallowness, smoothness, symplecticity, bijectivity, and ε-closeness on K.
  refine ⟨net, ?_, net.contDiff_infty_eval ha, net.isSymplecticMap_eval (ha.of_le (by simp)),
    net.bijective_eval a, fun z hz ↦ ?_⟩
  · rw [isShallow_mk]
    intro L hL
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
    rw [HenonNetLayer.length_ofANN]
    exact hlen j
  · have hpert : ‖net.eval a z - henonComp layers z‖ < ε / 2 := by
      rw [hnet_eval, ← hlayers_eq]
      exact hstab Vtilde (fun j u hu ↦ hgrad j u hu) z hz
    have hflow : ‖henonComp layers z - (ψ 1 z + c)‖ < ε / 2 := hlayers_approx z (hK_sub hz)
    calc ‖net.eval a z - (ψ 1 z + c)‖
        = ‖(net.eval a z - henonComp layers z) + (henonComp layers z - (ψ 1 z + c))‖ := by
          abel_nf
      _ ≤ ‖net.eval a z - henonComp layers z‖ + ‖henonComp layers z - (ψ 1 z + c)‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hpert hflow
      _ = ε := add_halves ε

/-- Specialization of `exists_eval_approx_compactSupport_hamiltonianFlow` to the hyperbolic tangent
activation `Real.tanh`. -/
theorem exists_eval_tanh_approx_compactSupport_hamiltonianFlow {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {R_H : ℝ} (hRH : 0 < R_H)
    (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, R_H ≤ ‖z‖ → H t z = 0)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hψ0 : ∀ z, ψ 0 z = z)
    (hψ_ode : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ψ s z)
        ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t)
    (c : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : HenonNet n,
      net.IsShallow ∧ ContDiff ℝ ∞ (net.eval Real.tanh) ∧ IsSymplecticMap (net.eval Real.tanh) ∧
        Function.Bijective (net.eval Real.tanh) ∧
        ∀ z ∈ K, ‖net.eval Real.tanh z - (ψ 1 z + c)‖ < ε :=
  exists_eval_approx_compactSupport_hamiltonianFlow NeuralNetwork.contDiff_tanh
    NeuralNetwork.not_exists_polynomial_eval_tanh hRH hH hsupp hψ0 hψ_ode c hK hε

/-- Specialization of `exists_eval_approx_compactSupport_hamiltonianFlow` to the logistic sigmoid
activation `Real.sigmoid`. -/
theorem exists_eval_sigmoid_approx_compactSupport_hamiltonianFlow {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {R_H : ℝ} (hRH : 0 < R_H)
    (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, R_H ≤ ‖z‖ → H t z = 0)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hψ0 : ∀ z, ψ 0 z = z)
    (hψ_ode : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ψ s z)
        ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t)
    (c : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : HenonNet n,
      net.IsShallow ∧ ContDiff ℝ ∞ (net.eval Real.sigmoid) ∧
        IsSymplecticMap (net.eval Real.sigmoid) ∧ Function.Bijective (net.eval Real.sigmoid) ∧
        ∀ z ∈ K, ‖net.eval Real.sigmoid z - (ψ 1 z + c)‖ < ε :=
  exists_eval_approx_compactSupport_hamiltonianFlow (contDiff_sigmoid.of_le le_top)
    NeuralNetwork.not_exists_polynomial_eval_sigmoid hRH hH hsupp hψ0 hψ_ode c hK hε

/-- Specialization of `exists_eval_approx_compactSupport_hamiltonianFlow` to the softplus
activation `Real.softplus`. -/
theorem exists_eval_softplus_approx_compactSupport_hamiltonianFlow {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {R_H : ℝ} (hRH : 0 < R_H)
    (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, R_H ≤ ‖z‖ → H t z = 0)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hψ0 : ∀ z, ψ 0 z = z)
    (hψ_ode : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ψ s z)
        ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t)
    (c : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : HenonNet n,
      net.IsShallow ∧ ContDiff ℝ ∞ (net.eval Real.softplus) ∧
        IsSymplecticMap (net.eval Real.softplus) ∧ Function.Bijective (net.eval Real.softplus) ∧
        ∀ z ∈ K, ‖net.eval Real.softplus z - (ψ 1 z + c)‖ < ε :=
  exists_eval_approx_compactSupport_hamiltonianFlow NeuralNetwork.contDiff_softplus
    NeuralNetwork.not_exists_polynomial_eval_softplus hRH hH hsupp hψ0 hψ_ode c hK hε

end FlowApproximation

/-! ### 4. Universal Approximation of Global Symplectic Embeddings -/

section EmbeddingApproximation

private lemma injective_toEuclideanLin_of_mem_symplecticStiefelSet {k n : ℕ}
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    Function.Injective (fun z : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ Matrix.toEuclideanLin U z) := by
  have hinj := Matrix.mulVec_injective_of_mem_symplecticStiefelSet hU
  intro u v huv
  exact WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp huv))

private lemma bijective_toEuclideanLin_of_mem_symplecticGroup {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    Function.Bijective (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ Matrix.toEuclideanLin S z) := by
  have hunit : IsUnit S.det := SymplecticGroup.symplectic_det hS
  have hL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hunit
  have hR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hunit
  refine Function.bijective_iff_has_inverse.mpr ⟨fun w ↦ Matrix.toEuclideanLin S⁻¹ w, ?_, ?_⟩
  · intro z
    apply WithLp.ofLp_injective 2
    change S⁻¹ *ᵥ (S *ᵥ z.ofLp) = z.ofLp
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  · intro w
    apply WithLp.ofLp_injective 2
    change S *ᵥ (S⁻¹ *ᵥ w.ofLp) = w.ofLp
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- **Universal approximation of global symplectic embeddings with `U₀ = euclidJacobian Φ 0`**:
for any non-polynomial `C^∞` activation `a : ℝ → ℝ`, any injective `C^∞` symplectic map
`Φ : ℝ^{2k} → ℝ^{2n}`, any compact `Ω ⊆ ℝ^{2k}`, and any `ε > 0`, one has `k ≤ n`,
`euclidJacobian Φ 0 ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`, and there exists a shallow
`HenonNet n` whose composition with `Matrix.toEuclideanLin (euclidJacobian Φ 0)` is an injective
`C^∞` symplectic embedding uniformly `ε`-close to `Φ` on `Ω`. -/
theorem exists_comp_euclidJacobian_approx_on_compact {k n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    k ≤ n ∧ euclidJacobian Φ 0 ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ ∧
      ∃ net : HenonNet n,
        net.IsShallow ∧
        ContDiff ℝ ∞ (fun z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        Function.Injective (fun z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        IsSymplecticMap (fun z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        ∀ z ∈ Ω, ‖Φ z - net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)‖ < ε := by
  obtain ⟨hkn, hU₀, R_H, H, ψ, hRH, hH_smooth, _, hH_vanish, hψ0, hψ_ode, _, hΦ_eq⟩ :=
    exists_compactSupport_hamiltonianFlow_comp_linear_eq_on_compact hΦ_smooth hΦ_inj hΦ_symp hΩ
  let L₀ : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    (Matrix.toEuclideanLin (euclidJacobian Φ 0)).toContinuousLinearMap
  have hK : IsCompact (L₀ '' Ω) := hΩ.image L₀.continuous
  obtain ⟨net, hshallow, hnet_smooth, hnet_symp, hnet_bij, hnet_approx⟩ :=
    exists_eval_approx_compactSupport_hamiltonianFlow ha hnp hRH hH_smooth
      (fun t _ z hz ↦ hH_vanish t z hz) hψ0 (fun z t _ ↦ hψ_ode t z) (Φ 0) hK hε
  refine ⟨hkn, hU₀, net, hshallow, hnet_smooth.comp L₀.contDiff,
    hnet_bij.injective.comp (injective_toEuclideanLin_of_mem_symplecticStiefelSet hU₀),
    hnet_symp.comp (isSymplecticMap_toEuclideanLin_iff.mpr hU₀), fun z hz ↦ ?_⟩
  have hmem : L₀ z ∈ L₀ '' Ω := mem_image_of_mem L₀ hz
  have happ := hnet_approx (L₀ z) hmem
  rw [show L₀ z = Matrix.toEuclideanLin (euclidJacobian Φ 0) z from rfl, hΦ_eq z hz] at happ
  rwa [norm_sub_rev]

/-- **Universal approximation of global symplectic embeddings by linear–HénonNet compositions**:
for any non-polynomial `C^∞` activation `a : ℝ → ℝ`, any injective `C^∞` symplectic map
`Φ : ℝ^{2k} → ℝ^{2n}`, any compact `Ω ⊆ ℝ^{2k}`, and any `ε > 0`, one has `k ≤ n` and there exist
`U₀ ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` and a shallow `HenonNet n` whose
composition `z ↦ net.eval a (Matrix.toEuclideanLin U₀ z)` is an injective `C^∞` symplectic
embedding uniformly `ε`-close to `Φ` on `Ω`. -/
theorem exists_comp_symplecticStiefel_approx_on_compact {k n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    k ≤ n ∧ ∃ (U₀ : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ) (net : HenonNet n),
      U₀ ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ ∧
      net.IsShallow ∧
      ContDiff ℝ ∞ (fun z ↦ net.eval a (Matrix.toEuclideanLin U₀ z)) ∧
      Function.Injective (fun z ↦ net.eval a (Matrix.toEuclideanLin U₀ z)) ∧
      IsSymplecticMap (fun z ↦ net.eval a (Matrix.toEuclideanLin U₀ z)) ∧
      ∀ z ∈ Ω, ‖Φ z - net.eval a (Matrix.toEuclideanLin U₀ z)‖ < ε := by
  obtain ⟨hkn, hU₀, net, hshallow, hsm, hinj, hsymp, happrox⟩ :=
    exists_comp_euclidJacobian_approx_on_compact ha hnp hΦ_smooth hΦ_inj hΦ_symp hΩ hε
  exact ⟨hkn, euclidJacobian Φ 0, net, hU₀, hshallow, hsm, hinj, hsymp, happrox⟩

/-- Equidimensional (`k = n`) global symplectic diffeomorphism approximation: any injective `C^∞`
symplectic map `Φ : ℝ^{2n} → ℝ^{2n}` has `euclidJacobian Φ 0 ∈ Matrix.symplecticGroup (Fin n) ℝ`
and is uniformly approximated on any compact `Ω` by a global `C^∞` bijective symplectomorphism of
the form `z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)` with a shallow
`HenonNet n`. -/
theorem exists_comp_symplecticGroup_approx_on_compact {n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    euclidJacobian Φ 0 ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      ∃ net : HenonNet n,
        net.IsShallow ∧
        ContDiff ℝ ∞ (fun z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        Function.Bijective (fun z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        IsSymplecticMap (fun z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        ∀ z ∈ Ω, ‖Φ z - net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)‖ < ε := by
  obtain ⟨_, _, net, hshallow, hsm, _, hsymp, happrox⟩ :=
    exists_comp_euclidJacobian_approx_on_compact ha hnp hΦ_smooth hΦ_inj hΦ_symp hΩ hε
  have hS₀ : euclidJacobian Φ 0 ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    mem_symplecticGroup_iff_poissonMatrix.mpr (isSymplecticMap_iff.mp hΦ_symp 0).2
  have hbij :
      Function.Bijective (fun z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) :=
    (net.bijective_eval a).comp (bijective_toEuclideanLin_of_mem_symplecticGroup hS₀)
  exact ⟨hS₀, net, hshallow, hsm, hbij, hsymp, happrox⟩

/-- Standalone HénonNet approximation without any linear layer when `euclidJacobian Φ 0 = 1`:
any injective `C^∞` symplectic map `Φ : ℝ^{2n} → ℝ^{2n}` with `euclidJacobian Φ 0 = 1` is
uniformly approximated on any compact `Ω` by a standalone shallow `HenonNet n` realization
`net.eval a`. -/
theorem exists_eval_approx_on_compact_of_euclidJacobian_eq_one {n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    (hJac : euclidJacobian Φ 0 = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : HenonNet n,
      net.IsShallow ∧ ContDiff ℝ ∞ (net.eval a) ∧ Function.Bijective (net.eval a) ∧
        IsSymplecticMap (net.eval a) ∧ ∀ z ∈ Ω, ‖Φ z - net.eval a z‖ < ε := by
  obtain ⟨_, net, hshallow, hsm, hbij, hsymp, happrox⟩ :=
    exists_comp_symplecticGroup_approx_on_compact ha hnp hΦ_smooth hΦ_inj hΦ_symp hΩ hε
  have hid : (fun z ↦ Matrix.toEuclideanLin (euclidJacobian Φ 0) z) = _root_.id := by
    funext z
    rw [hJac]
    apply WithLp.ofLp_injective 2
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *ᵥ z.ofLp = z.ofLp
    exact Matrix.one_mulVec z.ofLp
  have heq : (fun z ↦ net.eval a (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) = net.eval a := by
    funext z; exact congrArg (net.eval a) (congrFun hid z)
  rw [heq] at hsm hbij hsymp
  refine ⟨net, hshallow, hsm, hbij, hsymp, fun z hz ↦ ?_⟩
  have hz' := happrox z hz
  rwa [congrFun hid z] at hz'

/-- `Real.tanh` specialization of `exists_comp_symplecticStiefel_approx_on_compact`. -/
theorem exists_comp_symplecticStiefel_tanh_approx_on_compact {k n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    k ≤ n ∧ ∃ (U₀ : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ) (net : HenonNet n),
      U₀ ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ ∧
      net.IsShallow ∧
      ContDiff ℝ ∞ (fun z ↦ net.eval Real.tanh (Matrix.toEuclideanLin U₀ z)) ∧
      Function.Injective (fun z ↦ net.eval Real.tanh (Matrix.toEuclideanLin U₀ z)) ∧
      IsSymplecticMap (fun z ↦ net.eval Real.tanh (Matrix.toEuclideanLin U₀ z)) ∧
      ∀ z ∈ Ω, ‖Φ z - net.eval Real.tanh (Matrix.toEuclideanLin U₀ z)‖ < ε :=
  exists_comp_symplecticStiefel_approx_on_compact NeuralNetwork.contDiff_tanh
    NeuralNetwork.not_exists_polynomial_eval_tanh hΦ_smooth hΦ_inj hΦ_symp hΩ hε

/-- `Real.tanh` specialization of `exists_comp_symplecticGroup_approx_on_compact`. -/
theorem exists_comp_symplecticGroup_tanh_approx_on_compact {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    euclidJacobian Φ 0 ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      ∃ net : HenonNet n,
        net.IsShallow ∧
        ContDiff ℝ ∞ (fun z ↦ net.eval Real.tanh (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        Function.Bijective
          (fun z ↦ net.eval Real.tanh (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        IsSymplecticMap
          (fun z ↦ net.eval Real.tanh (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)) ∧
        ∀ z ∈ Ω, ‖Φ z - net.eval Real.tanh (Matrix.toEuclideanLin (euclidJacobian Φ 0) z)‖ < ε :=
  exists_comp_symplecticGroup_approx_on_compact NeuralNetwork.contDiff_tanh
    NeuralNetwork.not_exists_polynomial_eval_tanh hΦ_smooth hΦ_inj hΦ_symp hΩ hε

/-- `Real.tanh` specialization of `exists_eval_approx_on_compact_of_euclidJacobian_eq_one`. -/
theorem exists_eval_tanh_approx_on_compact_of_euclidJacobian_eq_one {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    (hJac : euclidJacobian Φ 0 = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : HenonNet n,
      net.IsShallow ∧ ContDiff ℝ ∞ (net.eval Real.tanh) ∧
        Function.Bijective (net.eval Real.tanh) ∧ IsSymplecticMap (net.eval Real.tanh) ∧
        ∀ z ∈ Ω, ‖Φ z - net.eval Real.tanh z‖ < ε :=
  exists_eval_approx_on_compact_of_euclidJacobian_eq_one NeuralNetwork.contDiff_tanh
    NeuralNetwork.not_exists_polynomial_eval_tanh hΦ_smooth hΦ_inj hΦ_symp hJac hΩ hε

end EmbeddingApproximation

end HenonNet

/-! ### 5. Affine-Activation (`id`) Sharpness Witness -/

section AffineSharpness

private lemma gradient_inner_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (w : E) (b : ℝ) (y : E) :
    gradient (fun u : E ↦ ⟪w, u⟫_ℝ + b) y = w := by
  have hf : HasFDerivAt (fun u : E ↦ ⟪w, u⟫_ℝ + b) (InnerProductSpace.toDual ℝ E w) y :=
    (((innerSL ℝ w).hasFDerivAt (x := y)).add_const b).congr_fderiv (by ext v; simp)
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

namespace HenonNetLayer

/-- Under the identity activation `id`, every single four-fold Hénon layer `L : HenonNetLayer n`
of arbitrary potential depth and width acts as a pure phase-space translation
`z ↦ z + phasePair (2 • (L.shift + w)) (2 • (L.shift + w))`. -/
theorem exists_translation_eval_id {n : ℕ} (L : HenonNetLayer n) :
    ∃ c : EuclideanSpace ℝ (Fin n ⊕ Fin n), ∀ z, L.eval _root_.id z = z + c := by
  obtain ⟨w, b, haff⟩ :=
    NeuralNetwork.ANN.exists_affine_realizeEuclidScalar_id (d := n) L.toANN rfl rfl
  have hgrad : ∀ y, gradient (L.evalPotential _root_.id) y = w := fun y ↦ by
    have hfun : L.evalPotential _root_.id = fun u ↦ ⟪w, u⟫_ℝ + b := funext fun u ↦ by
      rw [L.evalPotential_apply]
      exact haff u
    rw [hfun, gradient_inner_add_const]
  let δ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • (L.shift + w)
  refine ⟨phasePair δ δ, fun z ↦ ?_⟩
  set x := phaseQ z
  set y := phaseP z
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin n),
      henonStep (L.evalPotential _root_.id) L.shift (phasePair u v) =
        phasePair (v + L.shift) (u + w) := fun u v ↦ by
    rw [henonStep_phasePair, hgrad v]
  rw [L.eval_apply, henonLayer_apply]
  conv_lhs => rw [← phasePair_phaseQ_phaseP z]
  conv_rhs => rw [← phasePair_phaseQ_phaseP z]
  rw [hstep x y, hstep (y + L.shift) (x + w),
    hstep (x + w + L.shift) (y + L.shift + w),
    hstep (y + L.shift + w + L.shift) (x + w + L.shift + w)]
  rw [phasePair_add]
  refine phasePair_inj.mpr ⟨?_, ?_⟩ <;> dsimp [δ] <;> module

end HenonNetLayer

namespace HenonNet

/-- **Translation theorem for affine activation `id`**: for any `n : ℕ` and any
`net : HenonNet n` of arbitrary depth and arbitrary layer widths, `net.eval id` is a pure
phase-space translation `z ↦ z + c`. -/
theorem exists_translation_eval_id {n : ℕ} (net : HenonNet n) :
    ∃ c : EuclideanSpace ℝ (Fin n ⊕ Fin n), ∀ z, net.eval _root_.id z = z + c := by
  rcases net with ⟨layers⟩
  induction layers with
  | nil =>
    exact ⟨0, fun z ↦ by
      change (HenonNet.id n).eval _root_.id z = _
      simp only [eval_id, _root_.id_eq, add_zero]⟩
  | cons L rest ih =>
    obtain ⟨c₁, hc₁⟩ := L.exists_translation_eval_id
    obtain ⟨c₂, hc₂⟩ := ih
    refine ⟨c₁ + c₂, fun z ↦ ?_⟩
    have hsplit : HenonNet.mk (L :: rest) = (HenonNet.mk rest).comp (HenonNet.single L) := by
      ext; simp
    rw [hsplit, eval_comp, Function.comp_apply, eval_single, hc₁ z, hc₂, add_assoc]

/-- **Sharpness of non-polynomial activation (`id` fails embedding approximation)**: in
every positive dimension `n ≥ 1`, the cubic ridge Hamiltonian flow
`Φ = ridgeHamiltonianFlow (1 / 3) (phasePair e₀ 0) 3 1` is a global `C^∞` bijective
symplectomorphism with `euclidJacobian Φ 0 = 1`, yet no composition `z ↦ net.eval id (U₀ z)` of an
arbitrary linear matrix `U₀` and an arbitrary-depth `id`-activated `net : HenonNet n` can
uniformly approximate `Φ` within `1 / 2` on the closed unit ball. -/
theorem not_exists_comp_linear_eval_id_approx_ridgeFlow {n : ℕ} (hn : 1 ≤ n) :
    ∃ Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n),
      ContDiff ℝ ∞ Φ ∧ Function.Bijective Φ ∧ IsSymplecticMap Φ ∧ euclidJacobian Φ 0 = 1 ∧
      ¬ ∃ (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (net : HenonNet n),
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1,
          ‖Φ z - net.eval _root_.id (Matrix.toEuclideanLin U₀ z)‖ < 1 / 2 := by
  -- Step 1: Construct the cubic ridge flow `Φ` and verify C^∞, bijectivity, symplecticity, DΦ(0)=1.
  let u₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  let ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n) := phasePair u₀ 0
  let Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    ridgeHamiltonianFlow (1 / 3) ξ 3 1
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  have hξ_norm : ‖ξ‖ = 1 := by simp [ξ, hu₀_norm]
  have hΦ_smooth : ContDiff ℝ ∞ Φ := contDiff_ridgeHamiltonianFlow _ _ _ _
  have hΦ_bij : Function.Bijective Φ :=
    Function.bijective_iff_has_inverse.mpr ⟨ridgeHamiltonianFlow (1 / 3) ξ 3 (-1),
      ridgeHamiltonianFlow_neg_time _ _ _ _, ridgeHamiltonianFlow_self_neg_time _ _ _ _⟩
  have hΦ_symp : IsSymplecticMap Φ := isSymplecticMap_ridgeHamiltonianFlow _ _ _ _
  have hΦ_jac : euclidJacobian Φ 0 = 1 := by
    have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ⟪ξ, z⟫_ℝ)
        (innerSL ℝ ξ) 0 := (innerSL ℝ ξ).hasFDerivAt
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ⟪ξ, z⟫_ℝ ^ 2)
        (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] ℝ) 0 := by simpa using hinner.pow 2
    have hadd : HasFDerivAt Φ (ContinuousLinearMap.id ℝ _) 0 := by
      simpa using ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))).add
        (hsq.smul_const (Matrix.toEuclideanLin (poissonMatrix n) ξ))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [Φ, ridgeHamiltonianFlow_apply])
    rw [euclidJacobian_def, hadd.fderiv]
    exact Matrix.toEuclideanLin.injective (by simp)
  -- Step 2: Reduce any `id`-activated `net` composed with `U₀` to an affine map `L₀ z + c`.
  refine ⟨Φ, hΦ_smooth, hΦ_bij, hΦ_symp, hΦ_jac, ?_⟩
  rintro ⟨U₀, net, happrox⟩
  obtain ⟨c, hc⟩ := net.exists_translation_eval_id
  let L₀ := Matrix.toEuclideanLin U₀
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hp_mem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hξ_norm]
  have hm_mem : -ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hξ_norm]
  have h0 := happrox 0 h0_mem
  have hp := happrox ξ hp_mem
  have hm := happrox (-ξ) hm_mem
  have hlin : (L₀ ξ + c) + (L₀ (-ξ) + c) - (2 : ℝ) • (L₀ 0 + c) = 0 := by
    rw [map_neg, map_zero, zero_add]; module
  -- Step 3: Evaluate the second difference at `0, ±ξ` to derive `2 < 2`.
  have hΦ_combo : Φ ξ + Φ (-ξ) - (2 : ℝ) • Φ 0 = (2 : ℝ) • phasePair 0 (-u₀) := by
    have h0' : Φ 0 = 0 := by simp [Φ, ridgeHamiltonianFlow_apply]
    have hp' : Φ ξ = ξ + phasePair 0 (-u₀) := by simp [Φ, ridgeHamiltonianFlow_apply, ξ, hu₀_norm]
    have hm' : Φ (-ξ) = -ξ + phasePair 0 (-u₀) := by
      simp [Φ, ridgeHamiltonianFlow_apply, ξ, hu₀_norm]
    rw [hp', hm', h0']; module
  have herr_eq : (2 : ℝ) • phasePair 0 (-u₀) =
      (Φ ξ - (L₀ ξ + c)) + (Φ (-ξ) - (L₀ (-ξ) + c)) - (2 : ℝ) • (Φ 0 - (L₀ 0 + c)) := by
    calc (2 : ℝ) • phasePair 0 (-u₀)
        = (Φ ξ + Φ (-ξ) - (2 : ℝ) • Φ 0) -
            ((L₀ ξ + c) + (L₀ (-ξ) + c) - (2 : ℝ) • (L₀ 0 + c)) := by rw [hΦ_combo, hlin, sub_zero]
      _ = _ := by module
  have hnorm_lhs : ‖(2 : ℝ) • phasePair (0 : EuclideanSpace ℝ (Fin n)) (-u₀)‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_phasePair_zero_left, norm_neg, hu₀_norm,
      mul_one]
  have hnorm_rhs :
      ‖(Φ ξ - (L₀ ξ + c)) + (Φ (-ξ) - (L₀ (-ξ) + c)) - (2 : ℝ) • (Φ 0 - (L₀ 0 + c))‖ < 2 := by
    have hp' : ‖Φ ξ - (L₀ ξ + c)‖ < 1 / 2 := by simpa [L₀, hc] using hp
    have hm' : ‖Φ (-ξ) - (L₀ (-ξ) + c)‖ < 1 / 2 := by simpa [L₀, hc] using hm
    have h0' : ‖Φ 0 - (L₀ 0 + c)‖ < 1 / 2 := by simpa [L₀, hc] using h0
    have h2 : ‖(2 : ℝ) • (Φ 0 - (L₀ 0 + c))‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have hsub := norm_sub_le ((Φ ξ - (L₀ ξ + c)) + (Φ (-ξ) - (L₀ (-ξ) + c)))
      ((2 : ℝ) • (Φ 0 - (L₀ 0 + c)))
    linarith [norm_add_le (Φ ξ - (L₀ ξ + c)) (Φ (-ξ) - (L₀ (-ξ) + c))]
  rw [← herr_eq, hnorm_lhs] at hnorm_rhs
  exact lt_irrefl (2 : ℝ) hnorm_rhs

/-- Sharpness corollary for standalone `HenonNet`: in every positive dimension `n ≥ 1`,
the cubic ridge Hamiltonian flow `Φ` cannot be approximated within `1 / 2` on the closed unit
ball by any `id`-activated `net : HenonNet n`. -/
theorem not_exists_eval_id_approx_ridgeFlow {n : ℕ} (hn : 1 ≤ n) :
    ∃ Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n),
      ContDiff ℝ ∞ Φ ∧ Function.Bijective Φ ∧ IsSymplecticMap Φ ∧ euclidJacobian Φ 0 = 1 ∧
      ¬ ∃ net : HenonNet n,
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1,
          ‖Φ z - net.eval _root_.id z‖ < 1 / 2 := by
  obtain ⟨Φ, hsm, hbij, hsymp, hjac, hno⟩ :=
    not_exists_comp_linear_eval_id_approx_ridgeFlow hn
  refine ⟨Φ, hsm, hbij, hsymp, hjac, fun ⟨net, happrox⟩ ↦ hno ⟨1, net, fun z hz ↦ ?_⟩⟩
  have hid : Matrix.toEuclideanLin (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) z = z :=
    WithLp.ofLp_injective 2 (Matrix.one_mulVec z.ofLp)
  rw [hid]
  exact happrox z hz

end HenonNet

end AffineSharpness

end Dynamics
