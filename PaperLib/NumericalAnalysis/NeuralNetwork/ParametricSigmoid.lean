/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.Basic
public import PaperLib.Statistics.Nonparametric.HigherMoments

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parameter-Space Calculus and Levenberg–Marquardt Training for Sigmoid Networks

This module parameterizes univariate single-hidden-layer feedforward neural networks
(`NeuralNetwork.ANN.singleHiddenLayer1D`) of arbitrary hidden width `N : ℕ` by flat Euclidean
parameter vectors `θ : EuclideanSpace ℝ (Fin (3 * N + 1))`, develops parameter-space smoothness
(`ContDiff`) and Fréchet calculus for `Real.sigmoid`-activated realizations and empirical
residuals, proves local strict Mean Squared Error (MSE) descent along Levenberg–Marquardt
backpropagation steps, establishes empirical universal approximation with arbitrarily small MSE,
and defines the zero-variance-guarded sample Pearson correlation coefficient `samplePearsonR`.
All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NeuralNetwork.paramHiddenWeight`, `PaperLib.NeuralNetwork.paramHiddenBias`,
  `PaperLib.NeuralNetwork.paramReadoutWeight`, `PaperLib.NeuralNetwork.paramReadoutBias`,
  `PaperLib.NeuralNetwork.paramsOfSingleHiddenLayer1D`: flat coordinate extraction and packing
  between `(w₁, b₁, w₂, b₂)` and `EuclideanSpace ℝ (Fin (3 * N + 1))`.
- `PaperLib.NeuralNetwork.ANN.singleHiddenLayer1DOfParams`: parameterized `1D → 1D`
  single-hidden-layer `NeuralNetwork.ANN` network associated with `θ`.
- `PaperLib.NeuralNetwork.singleHiddenLayer1DGrad`,
  `PaperLib.NeuralNetwork.singleHiddenLayer1DJacobian`,
  `PaperLib.NeuralNetwork.singleHiddenLayer1DResidual`: parameter-space gradient vector,
  empirical residual Jacobian matrix, and empirical residual vector for `Real.sigmoid` networks.
- `PaperLib.NeuralNetwork.samplePearsonR`: zero-variance-guarded sample Pearson correlation
  coefficient.

## Main results

- `PaperLib.NeuralNetwork.paramsOfSingleHiddenLayer1D_self`,
  `PaperLib.NeuralNetwork.ANN.singleHiddenLayer1DOfParams_paramsOfSingleHiddenLayer1D`,
  `PaperLib.NeuralNetwork.ANN.realize_singleHiddenLayer1DOfParams`: round-trip coordinate
  identities and network evaluation formula.
- `PaperLib.NeuralNetwork.contDiff_realize_singleHiddenLayer1DOfParams`,
  `PaperLib.NeuralNetwork.hasFDerivAt_realize_singleHiddenLayer1DOfParams`,
  `PaperLib.NeuralNetwork.hasGradientAt_realize_singleHiddenLayer1DOfParams`,
  `PaperLib.NeuralNetwork.hasFDerivAt_singleHiddenLayer1DResidual`,
  `PaperLib.NeuralNetwork.contDiff_singleHiddenLayer1DResidual`: `C^m` parameter regularity and
  exact Fréchet derivatives / gradients of network realizations and residuals.
- `PaperLib.NeuralNetwork.transpose_singleHiddenLayer1DJacobian_mulVec_eq`,
  `PaperLib.NeuralNetwork.hasGradientAt_half_norm_sq_singleHiddenLayer1DResidual`,
  `PaperLib.NeuralNetwork.mse_lmStep_lt_singleHiddenLayer1D`: backpropagation normal-gradient
  identity and local strict empirical MSE decrease along Levenberg–Marquardt steps.
- `PaperLib.NeuralNetwork.exists_singleHiddenLayer1DOfParams_mse_lt`: empirical universal
  approximation in flat parameter space with uniform error `< ε` and empirical MSE `< ε ^ 2`.
- `PaperLib.NeuralNetwork.samplePearsonR_eq_empiricalCorrelation`,
  `PaperLib.NeuralNetwork.samplePearsonR_comm`,
  `PaperLib.NeuralNetwork.abs_samplePearsonR_le_one`,
  `PaperLib.NeuralNetwork.samplePearsonR_self_eq_one`,
  `PaperLib.NeuralNetwork.samplePearsonR_self_eq_one_of_pos`: identification with
  `ProbabilityTheory.empiricalCorrelation`, symmetry, Cauchy–Schwarz bound, and unit
  self-correlation.

## References

- G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Math. Control Signals
  Systems **2** (1989), 303–314, `doi:10.1007/bf02551274`.
- K. Levenberg, *A method for the solution of certain non-linear problems in least squares*,
  Quart. Appl. Math. **2** (1944), no. 2, 164–168, `doi:10.1090/qam/10666`.
- D. W. Marquardt, *An algorithm for least-squares estimation of nonlinear parameters*, J. Soc.
  Industr. Appl. Math. **11** (1963), no. 2, 431–441, `doi:10.1137/0111030`.
- J. M. Nocedal and S. J. Wright, *Numerical Optimization*, Springer Series in Operations Research,
  Springer, 1999, `doi:10.1007/b98874`.
* Timir Karmakar, Amrita Mandal, *Intelligent backpropagated neural networks application on
  Couette-Poiseuille flow of variable viscosity in a composite porous channel filled with an
  anisotropic porous layer*, arXiv:2510.08745 (2025) (source licensed under CC BY 4.0).

## Tags

neural network, logistic sigmoid, parameter space, backpropagation, Levenberg-Marquardt,
universal approximation, Pearson correlation
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.NeuralNetwork

/-! ### Flat Euclidean Parameterization of 1D Single-Hidden-Layer Networks -/

section Parameterization

/-- Hidden-layer input weight `w₁ k` extracted from `θ : EuclideanSpace ℝ (Fin (3 * N + 1))`. -/
@[expose] def paramHiddenWeight (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1)))
    (k : Fin N) : ℝ :=
  θ ⟨k.val, by omega⟩

/-- Definitional expansion of `PaperLib.NeuralNetwork.paramHiddenWeight`. -/
lemma paramHiddenWeight_def (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (k : Fin N) :
    paramHiddenWeight N θ k = θ ⟨k.val, by omega⟩ := rfl

/-- Hidden-layer bias `b₁ k` extracted from `θ : EuclideanSpace ℝ (Fin (3 * N + 1))`. -/
@[expose] def paramHiddenBias (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (k : Fin N) : ℝ :=
  θ ⟨N + k.val, by omega⟩

/-- Definitional expansion of `PaperLib.NeuralNetwork.paramHiddenBias`. -/
lemma paramHiddenBias_def (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (k : Fin N) :
    paramHiddenBias N θ k = θ ⟨N + k.val, by omega⟩ := rfl

/-- Readout-layer weight `w₂ k` extracted from `θ : EuclideanSpace ℝ (Fin (3 * N + 1))`. -/
@[expose] def paramReadoutWeight (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1)))
    (k : Fin N) : ℝ :=
  θ ⟨2 * N + k.val, by omega⟩

/-- Definitional expansion of `PaperLib.NeuralNetwork.paramReadoutWeight`. -/
lemma paramReadoutWeight_def (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (k : Fin N) :
    paramReadoutWeight N θ k = θ ⟨2 * N + k.val, by omega⟩ := rfl

/-- Scalar readout bias `b₂` extracted from `θ : EuclideanSpace ℝ (Fin (3 * N + 1))`. -/
@[expose] def paramReadoutBias (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) : ℝ :=
  θ ⟨3 * N, by omega⟩

/-- Definitional expansion of `PaperLib.NeuralNetwork.paramReadoutBias`. -/
lemma paramReadoutBias_def (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    paramReadoutBias N θ = θ ⟨3 * N, by omega⟩ := rfl

/-- Pack univariate single-hidden-layer parameters `(w₁, b₁, w₂, b₂)` into a flat Euclidean vector
`θ : EuclideanSpace ℝ (Fin (3 * N + 1))`. -/
@[expose] def paramsOfSingleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    EuclideanSpace ℝ (Fin (3 * N + 1)) :=
  WithLp.toLp 2 fun idx : Fin (3 * N + 1) ↦
    if h1 : idx.val < N then w₁ ⟨idx.val, h1⟩
    else if h2 : idx.val < 2 * N then b₁ ⟨idx.val - N, by omega⟩
    else if h3 : idx.val < 3 * N then w₂ ⟨idx.val - 2 * N, by omega⟩
    else b₂

/-- Definitional expansion of `PaperLib.NeuralNetwork.paramsOfSingleHiddenLayer1D`. -/
lemma paramsOfSingleHiddenLayer1D_def {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂ =
      WithLp.toLp 2 (fun idx : Fin (3 * N + 1) ↦
        if h1 : idx.val < N then w₁ ⟨idx.val, h1⟩
        else if h2 : idx.val < 2 * N then b₁ ⟨idx.val - N, by omega⟩
        else if h3 : idx.val < 3 * N then w₂ ⟨idx.val - 2 * N, by omega⟩
        else b₂) := rfl

@[simp, grind =]
lemma paramHiddenWeight_paramsOfSingleHiddenLayer1D {N : ℕ}
    (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) (k : Fin N) :
    paramHiddenWeight N (paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂) k = w₁ k := by
  simp [paramHiddenWeight_def, paramsOfSingleHiddenLayer1D_def, k.isLt]

@[simp, grind =]
lemma paramHiddenBias_paramsOfSingleHiddenLayer1D {N : ℕ}
    (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) (k : Fin N) :
    paramHiddenBias N (paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂) k = b₁ k := by
  simp only [paramHiddenBias_def, paramsOfSingleHiddenLayer1D_def]
  split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))

@[simp, grind =]
lemma paramReadoutWeight_paramsOfSingleHiddenLayer1D {N : ℕ}
    (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) (k : Fin N) :
    paramReadoutWeight N (paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂) k = w₂ k := by
  simp only [paramReadoutWeight_def, paramsOfSingleHiddenLayer1D_def]
  split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))

@[simp, grind =]
lemma paramReadoutBias_paramsOfSingleHiddenLayer1D {N : ℕ}
    (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    paramReadoutBias N (paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂) = b₂ := by
  simp only [paramReadoutBias_def, paramsOfSingleHiddenLayer1D_def]
  split_ifs <;> first | omega | rfl

/-- Round-trip recovery of a flat parameter vector `θ : EuclideanSpace ℝ (Fin (3 * N + 1))` from
its four extracted parameter blocks. -/
@[simp, grind =]
theorem paramsOfSingleHiddenLayer1D_self (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    paramsOfSingleHiddenLayer1D (paramHiddenWeight N θ) (paramHiddenBias N θ)
      (paramReadoutWeight N θ) (paramReadoutBias N θ) = θ := by
  ext idx
  simp only [paramsOfSingleHiddenLayer1D_def, paramHiddenWeight_def, paramHiddenBias_def,
    paramReadoutWeight_def, paramReadoutBias_def]
  split_ifs with h1 h2 h3
  · rfl
  · exact congrArg θ (Fin.ext (by dsimp; omega))
  · exact congrArg θ (Fin.ext (by dsimp; omega))
  · exact congrArg θ (Fin.ext (by dsimp; omega))

namespace ANN

/-- Construct a univariate single-hidden-layer network `NeuralNetwork.ANN.singleHiddenLayer1D`
of width `N` from a flat Euclidean parameter vector `θ : EuclideanSpace ℝ (Fin (3 * N + 1))`. -/
@[expose] def singleHiddenLayer1DOfParams (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer1D (paramHiddenWeight N θ) (paramHiddenBias N θ)
    (paramReadoutWeight N θ) (paramReadoutBias N θ)

/-- Definitional expansion of `PaperLib.NeuralNetwork.ANN.singleHiddenLayer1DOfParams`. -/
lemma singleHiddenLayer1DOfParams_def (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    singleHiddenLayer1DOfParams N θ =
      NeuralNetwork.ANN.singleHiddenLayer1D (paramHiddenWeight N θ) (paramHiddenBias N θ)
        (paramReadoutWeight N θ) (paramReadoutBias N θ) := rfl

@[simp, grind =] lemma inDim_singleHiddenLayer1DOfParams (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) : (singleHiddenLayer1DOfParams N θ).inDim = 1 := rfl

/-- Input dimension of `ANN.singleHiddenLayer1DOfParams` is `1 ≠ 0`, enabling `0` indexing. -/
instance instNeZeroInDimSingleHiddenLayer1DOfParams (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    NeZero (singleHiddenLayer1DOfParams N θ).inDim := ⟨Nat.one_ne_zero⟩

@[simp, grind =] lemma outDim_singleHiddenLayer1DOfParams (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) : (singleHiddenLayer1DOfParams N θ).outDim = 1 := rfl

/-- Output dimension of `ANN.singleHiddenLayer1DOfParams` is `1 ≠ 0`, enabling `0` indexing. -/
instance instNeZeroOutDimSingleHiddenLayer1DOfParams (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    NeZero (singleHiddenLayer1DOfParams N θ).outDim := ⟨Nat.one_ne_zero⟩

@[simp, grind =] lemma length_singleHiddenLayer1DOfParams (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) : (singleHiddenLayer1DOfParams N θ).length = 2 := rfl

@[simp, grind =] lemma dims_singleHiddenLayer1DOfParams (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    (singleHiddenLayer1DOfParams N θ).dims = [1, N, 1] := rfl

@[simp, grind =]
lemma paramCount_singleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).paramCount = 3 * N + 1 := by
  rw [NeuralNetwork.ANN.singleHiddenLayer1D_def,
    NeuralNetwork.ANN.paramCount_singleHiddenLayer]
  ring

@[simp, grind =]
lemma paramCount_singleHiddenLayer1DOfParams (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    (singleHiddenLayer1DOfParams N θ).paramCount = 3 * N + 1 := by
  rw [singleHiddenLayer1DOfParams_def, paramCount_singleHiddenLayer1D]

/-- Round-trip identity `singleHiddenLayer1DOfParams N (paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂) =
NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂`. -/
@[simp, grind =]
theorem singleHiddenLayer1DOfParams_paramsOfSingleHiddenLayer1D {N : ℕ}
    (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    singleHiddenLayer1DOfParams N (paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂) =
      NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂ := by
  rw [singleHiddenLayer1DOfParams_def]
  congr 1
  · funext k; exact paramHiddenWeight_paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂ k
  · funext k; exact paramHiddenBias_paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂ k
  · funext k; exact paramReadoutWeight_paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂ k
  · exact paramReadoutBias_paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂

/-- Evaluation formula for `ANN.singleHiddenLayer1DOfParams N θ`. -/
@[simp, grind =]
theorem realize_singleHiddenLayer1DOfParams (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1)))
    (a : ℝ → ℝ) (x : Fin 1 → ℝ) :
    (singleHiddenLayer1DOfParams N θ).realize a x 0 =
      ∑ k : Fin N, paramReadoutWeight N θ k *
        a (paramHiddenWeight N θ k * x 0 + paramHiddenBias N θ k) + paramReadoutBias N θ :=
  NeuralNetwork.ANN.realize_singleHiddenLayer1D _ _ _ _ a x

end ANN

end Parameterization

/-! ### Parameter-Space Smoothness and Fréchet Calculus for `Real.sigmoid` -/

section SigmoidParamCalculus

private noncomputable abbrev hiddenWeightCLM (N : ℕ) (k : Fin N) :
    EuclideanSpace ℝ (Fin (3 * N + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) ⟨k.val, by omega⟩

private noncomputable abbrev hiddenBiasCLM (N : ℕ) (k : Fin N) :
    EuclideanSpace ℝ (Fin (3 * N + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) ⟨N + k.val, by omega⟩

private noncomputable abbrev readoutWeightCLM (N : ℕ) (k : Fin N) :
    EuclideanSpace ℝ (Fin (3 * N + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) ⟨2 * N + k.val, by omega⟩

private noncomputable abbrev readoutBiasCLM (N : ℕ) :
    EuclideanSpace ℝ (Fin (3 * N + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) ⟨3 * N, by omega⟩

private lemma realize_singleHiddenLayer1DOfParams_apply_eq_sum_proj (N : ℕ) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    (ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x] 0 =
      (∑ k : Fin N, readoutWeightCLM N k θ *
        Real.sigmoid (hiddenWeightCLM N k θ * x + hiddenBiasCLM N k θ)) +
        readoutBiasCLM N θ := by
  simp only [ANN.realize_singleHiddenLayer1DOfParams, Matrix.cons_val_zero, PiLp.proj_apply]
  rfl

/-- For every regularity order `m : WithTop ℕ∞` and input `x : ℝ`, the `Real.sigmoid`-activated
network realization is `ContDiff ℝ m` as a function of the flat parameter vector `θ`. -/
@[fun_prop]
theorem contDiff_realize_singleHiddenLayer1DOfParams (N : ℕ) (m : WithTop ℕ∞) (x : ℝ) :
    ContDiff ℝ m
      (fun θ : EuclideanSpace ℝ (Fin (3 * N + 1)) ↦
        (ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x] 0) := by
  simp_rw [realize_singleHiddenLayer1DOfParams_apply_eq_sum_proj]
  refine (ContDiff.sum fun k _ ↦ (readoutWeightCLM N k).contDiff.mul
    (NeuralNetwork.contDiff_sigmoid'.comp (((hiddenWeightCLM N k).contDiff.mul contDiff_const).add
      (hiddenBiasCLM N k).contDiff))).add (readoutBiasCLM N).contDiff

/-- Explicit parameter-space gradient vector `∇_θ (Φ_θ(x))` of a `Real.sigmoid`-activated 1D
single-hidden-layer network at input `x : ℝ` and parameter vector `θ`. -/
@[expose] noncomputable def singleHiddenLayer1DGrad (N : ℕ) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) : EuclideanSpace ℝ (Fin (3 * N + 1)) :=
  paramsOfSingleHiddenLayer1D
    (fun k ↦
      let s := Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k)
      paramReadoutWeight N θ k * (s * (1 - s)) * x)
    (fun k ↦
      let s := Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k)
      paramReadoutWeight N θ k * (s * (1 - s)))
    (fun k ↦ Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k))
    1

/-- Definitional expansion of `PaperLib.NeuralNetwork.singleHiddenLayer1DGrad`. -/
lemma singleHiddenLayer1DGrad_def (N : ℕ) (x : ℝ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    singleHiddenLayer1DGrad N x θ = paramsOfSingleHiddenLayer1D
      (fun k ↦ let s := Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k)
        paramReadoutWeight N θ k * (s * (1 - s)) * x)
      (fun k ↦ let s := Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k)
        paramReadoutWeight N θ k * (s * (1 - s)))
      (fun k ↦ Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k)) 1 := rfl

@[simp, grind =]
lemma paramHiddenWeight_singleHiddenLayer1DGrad (N : ℕ) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (k : Fin N) :
    paramHiddenWeight N (singleHiddenLayer1DGrad N x θ) k =
      paramReadoutWeight N θ k *
        (Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k) *
          (1 - Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k))) * x := by
  simp [singleHiddenLayer1DGrad_def]

@[simp, grind =]
lemma paramHiddenBias_singleHiddenLayer1DGrad (N : ℕ) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (k : Fin N) :
    paramHiddenBias N (singleHiddenLayer1DGrad N x θ) k =
      paramReadoutWeight N θ k *
        (Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k) *
          (1 - Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k))) := by
  simp [singleHiddenLayer1DGrad_def]

@[simp, grind =]
lemma paramReadoutWeight_singleHiddenLayer1DGrad (N : ℕ) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (k : Fin N) :
    paramReadoutWeight N (singleHiddenLayer1DGrad N x θ) k =
      Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k) := by
  simp [singleHiddenLayer1DGrad_def]

@[simp, grind =]
lemma paramReadoutBias_singleHiddenLayer1DGrad (N : ℕ) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    paramReadoutBias N (singleHiddenLayer1DGrad N x θ) = 1 := by
  simp [singleHiddenLayer1DGrad_def]

private lemma sum_range_shift_eq {N : ℕ} (F : ℕ → ℝ) (f : Fin N → ℝ)
    (hf : ∀ k : Fin N, F k.val = f k) : (∑ k ∈ Finset.range N, F k) = ∑ k : Fin N, f k := by
  rw [← Fin.sum_univ_eq_sum_range F N]
  exact Finset.sum_congr rfl fun k _ ↦ hf k

private lemma inner_paramsOfSingleHiddenLayer1D {N : ℕ} (gw₁ gb₁ gw₂ : Fin N → ℝ) (gb₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    inner ℝ (paramsOfSingleHiddenLayer1D gw₁ gb₁ gw₂ gb₂) u =
      (∑ k : Fin N, (gw₁ k * paramHiddenWeight N u k + gb₁ k * paramHiddenBias N u k +
        gw₂ k * paramReadoutWeight N u k)) + gb₂ * paramReadoutBias N u := by
  let p := paramsOfSingleHiddenLayer1D gw₁ gb₁ gw₂ gb₂
  let F : ℕ → ℝ := fun m ↦ if hm : m < 3 * N + 1 then p.ofLp ⟨m, hm⟩ * u.ofLp ⟨m, hm⟩ else 0
  have hF : ∀ (m : ℕ) (hm : m < 3 * N + 1), F m = p.ofLp ⟨m, hm⟩ * u.ofLp ⟨m, hm⟩ := by
    intro m hm; simp only [F, hm, ↓reduceDIte]
  have hsum_all : inner ℝ p u = ∑ m ∈ Finset.range (3 * N + 1), F m := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [← Fin.sum_univ_eq_sum_range F (3 * N + 1)]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [hF idx.val idx.isLt, mul_comm]
  have hlast : F (3 * N) = gb₂ * paramReadoutBias N u := by
    rw [hF (3 * N) (by omega)]
    exact congrArg (· * paramReadoutBias N u) (paramReadoutBias_paramsOfSingleHiddenLayer1D ..)
  have h1 : (∑ k ∈ Finset.range N, F k) = ∑ k : Fin N, gw₁ k * paramHiddenWeight N u k :=
    sum_range_shift_eq F _ fun k ↦ by
      rw [hF k.val (by omega)]
      exact congrArg (· * paramHiddenWeight N u k)
        (paramHiddenWeight_paramsOfSingleHiddenLayer1D _ _ _ _ k)
  have h2 : (∑ k ∈ Finset.range N, F (N + k)) =
      ∑ k : Fin N, gb₁ k * paramHiddenBias N u k :=
    sum_range_shift_eq (fun k ↦ F (N + k)) _ fun k ↦ by
      rw [hF (N + k.val) (by omega)]
      exact congrArg (· * paramHiddenBias N u k)
        (paramHiddenBias_paramsOfSingleHiddenLayer1D _ _ _ _ k)
  have h3 : (∑ k ∈ Finset.range N, F (2 * N + k)) =
      ∑ k : Fin N, gw₂ k * paramReadoutWeight N u k :=
    sum_range_shift_eq (fun k ↦ F (2 * N + k)) _ fun k ↦ by
      rw [hF (2 * N + k.val) (by omega)]
      exact congrArg (· * paramReadoutWeight N u k)
        (paramReadoutWeight_paramsOfSingleHiddenLayer1D _ _ _ _ k)
  rw [hsum_all, Finset.sum_range_succ, hlast,
    show 3 * N = 2 * N + N by ring, Finset.sum_range_add, h3,
    show 2 * N = N + N by ring, Finset.sum_range_add, h1, h2]
  simp only [Finset.sum_add_distrib]

/-- Fréchet derivative of the scalar `Real.sigmoid` network realization with respect to `θ`. -/
theorem hasFDerivAt_realize_singleHiddenLayer1DOfParams (N : ℕ) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    HasFDerivAt
      (fun θ' : EuclideanSpace ℝ (Fin (3 * N + 1)) ↦
        (ANN.singleHiddenLayer1DOfParams N θ').realize Real.sigmoid ![x] 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (3 * N + 1)))
        (singleHiddenLayer1DGrad N x θ)) θ := by
  have hfn :
      (fun θ' : EuclideanSpace ℝ (Fin (3 * N + 1)) ↦
        (ANN.singleHiddenLayer1DOfParams N θ').realize Real.sigmoid ![x] 0) =
      (∑ k : Fin N, fun θ' ↦
        readoutWeightCLM N k θ' *
          Real.sigmoid (hiddenWeightCLM N k θ' * x + hiddenBiasCLM N k θ')) +
        readoutBiasCLM N := by
    ext θ'
    simp only [realize_singleHiddenLayer1DOfParams_apply_eq_sum_proj, Pi.add_apply,
      Finset.sum_apply]
  rw [hfn]
  let z : Fin N → ℝ := fun k ↦ hiddenWeightCLM N k θ * x + hiddenBiasCLM N k θ
  let df_k : Fin N → EuclideanSpace ℝ (Fin (3 * N + 1)) →L[ℝ] ℝ := fun k ↦
    readoutWeightCLM N k θ •
      ((Real.sigmoid (z k) * (1 - Real.sigmoid (z k))) •
        (x • hiddenWeightCLM N k + hiddenBiasCLM N k)) +
      Real.sigmoid (z k) • readoutWeightCLM N k
  have hterm : ∀ k : Fin N,
      HasFDerivAt
        (fun θ' ↦ readoutWeightCLM N k θ' *
          Real.sigmoid (hiddenWeightCLM N k θ' * x + hiddenBiasCLM N k θ'))
        (df_k k) θ := fun k ↦ by
    have h_aff :
        HasFDerivAt (fun θ' ↦ hiddenWeightCLM N k θ' * x + hiddenBiasCLM N k θ')
          (x • hiddenWeightCLM N k + hiddenBiasCLM N k) θ :=
      ((hiddenWeightCLM N k).hasFDerivAt.mul_const x).add (hiddenBiasCLM N k).hasFDerivAt
    have h_sig := (Real.hasDerivAt_sigmoid (z k)).comp_hasFDerivAt θ h_aff
    exact (readoutWeightCLM N k).hasFDerivAt.mul h_sig
  have hsum :=
    (HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k).add (readoutBiasCLM N).hasFDerivAt
  have hderiv :
      (∑ k ∈ Finset.univ, df_k k) + readoutBiasCLM N =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (3 * N + 1)))
        (singleHiddenLayer1DGrad N x θ) := by
    ext u
    rw [InnerProductSpace.toDual_apply_apply, singleHiddenLayer1DGrad_def,
      inner_paramsOfSingleHiddenLayer1D]
    simp only [df_k, z, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, PiLp.proj_apply]
    refine congrArg (· + paramReadoutBias N u) (Finset.sum_congr rfl fun k _ ↦ ?_)
    change paramReadoutWeight N θ k *
        ((Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k) *
          (1 - Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k))) *
          (x * paramHiddenWeight N u k + paramHiddenBias N u k)) +
      Real.sigmoid (paramHiddenWeight N θ k * x + paramHiddenBias N θ k) *
        paramReadoutWeight N u k = _
    ring
  exact hderiv ▸ hsum

/-- Gradient of the scalar `Real.sigmoid` network realization with respect to `θ`. -/
theorem hasGradientAt_realize_singleHiddenLayer1DOfParams (N : ℕ) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    HasGradientAt
      (fun θ' : EuclideanSpace ℝ (Fin (3 * N + 1)) ↦
        (ANN.singleHiddenLayer1DOfParams N θ').realize Real.sigmoid ![x] 0)
      (singleHiddenLayer1DGrad N x θ) θ := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (hasFDerivAt_realize_singleHiddenLayer1DOfParams N x θ).hasGradientAt

/-- Empirical residual Jacobian matrix `J ∈ ℝ^{ι × (3N + 1)}` with entries
`J_{i, j} = ∂/∂θ_j (Φ_θ(x_i) - y_i)`. -/
@[expose] noncomputable def singleHiddenLayer1DJacobian {ι : Type*} (N : ℕ) (x : ι → ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) : Matrix ι (Fin (3 * N + 1)) ℝ :=
  Matrix.of fun i j ↦ singleHiddenLayer1DGrad N (x i) θ j

/-- Definitional expansion of `PaperLib.NeuralNetwork.singleHiddenLayer1DJacobian`. -/
lemma singleHiddenLayer1DJacobian_def {ι : Type*} (N : ℕ) (x : ι → ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    singleHiddenLayer1DJacobian N x θ =
      Matrix.of fun i j ↦ singleHiddenLayer1DGrad N (x i) θ j := rfl

/-- Entrywise evaluation of `PaperLib.NeuralNetwork.singleHiddenLayer1DJacobian`. -/
@[simp, grind =]
lemma singleHiddenLayer1DJacobian_apply {ι : Type*} (N : ℕ) (x : ι → ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (i : ι) (j : Fin (3 * N + 1)) :
    singleHiddenLayer1DJacobian N x θ i j = singleHiddenLayer1DGrad N (x i) θ j := rfl

/-- Empirical residual map `r(θ) ∈ ℝ^ι` with `i`-th entry
`(ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 - y i`. -/
@[expose] noncomputable def singleHiddenLayer1DResidual {ι : Type*} (N : ℕ)
    (x y : ι → ℝ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i : ι ↦
    (ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 - y i

/-- Definitional expansion of `PaperLib.NeuralNetwork.singleHiddenLayer1DResidual`. -/
lemma singleHiddenLayer1DResidual_def {ι : Type*} (N : ℕ) (x y : ι → ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    singleHiddenLayer1DResidual N x y θ =
      WithLp.toLp 2 fun i : ι ↦
        (ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 - y i := rfl

/-- Coordinate evaluation of `PaperLib.NeuralNetwork.singleHiddenLayer1DResidual`. -/
@[simp, grind =]
lemma singleHiddenLayer1DResidual_apply {ι : Type*} (N : ℕ) (x y : ι → ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) (i : ι) :
    (singleHiddenLayer1DResidual N x y θ).ofLp i =
      (ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 - y i := rfl

/-- Squared Euclidean norm of `singleHiddenLayer1DResidual N x y θ` as a finite sum of squared
pointwise errors. -/
@[simp, grind =]
lemma norm_sq_singleHiddenLayer1DResidual {ι : Type*} [Fintype ι] (N : ℕ) (x y : ι → ℝ)
    (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    ‖singleHiddenLayer1DResidual N x y θ‖ ^ 2 =
      ∑ i : ι,
        ((ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 - y i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- For every regularity order `m : WithTop ℕ∞`, the empirical residual map
`singleHiddenLayer1DResidual N x y` is `ContDiff ℝ m` in `θ`. -/
@[fun_prop]
theorem contDiff_singleHiddenLayer1DResidual {ι : Type*} [Fintype ι] (N : ℕ)
    (m : WithTop ℕ∞) (x y : ι → ℝ) :
    ContDiff ℝ m (singleHiddenLayer1DResidual N x y) := by
  let W := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hpi : ContDiff ℝ m fun θ : EuclideanSpace ℝ (Fin (3 * N + 1)) ↦
      fun i : ι ↦ (ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 - y i :=
    contDiff_pi.mpr fun i ↦ (contDiff_realize_singleHiddenLayer1DOfParams N m (x i)).sub
      contDiff_const
  exact W.contDiff.comp hpi

/-- Fréchet differentiability of the empirical residual map `singleHiddenLayer1DResidual N x y` at
any parameter vector `θ`, with Jacobian `singleHiddenLayer1DJacobian N x θ`. -/
theorem hasFDerivAt_singleHiddenLayer1DResidual {ι : Type*} [Finite ι] (N : ℕ)
    (x y : ι → ℝ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    let _ := Fintype.ofFinite ι
    HasFDerivAt (singleHiddenLayer1DResidual N x y)
      (Matrix.toEuclideanLin (singleHiddenLayer1DJacobian N x θ)).toContinuousLinearMap θ := by
  let _ := Fintype.ofFinite ι
  let W := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.toContinuousLinearMap
  let df : EuclideanSpace ℝ (Fin (3 * N + 1)) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i : ι ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (3 * N + 1)))
        (singleHiddenLayer1DGrad N (x i) θ)
  have hpi :
      HasFDerivAt
        (fun θ' : EuclideanSpace ℝ (Fin (3 * N + 1)) ↦ fun i : ι ↦
          (ANN.singleHiddenLayer1DOfParams N θ').realize Real.sigmoid ![x i] 0 - y i)
        df θ :=
    hasFDerivAt_pi.mpr fun i ↦
      (hasFDerivAt_realize_singleHiddenLayer1DOfParams N (x i) θ).sub_const (y i)
  have hcomp :
      W.comp df =
        (Matrix.toEuclideanLin (singleHiddenLayer1DJacobian N x θ)).toContinuousLinearMap := by
    ext u i
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (3 * N + 1)))
      (singleHiddenLayer1DGrad N (x i) θ)) u =
      ((singleHiddenLayer1DJacobian N x θ) *ᵥ u.ofLp) i
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.mulVec, singleHiddenLayer1DJacobian_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  dsimp only
  rw [← hcomp]
  exact W.hasFDerivAt.comp θ hpi

end SigmoidParamCalculus

/-! ### Levenberg–Marquardt Backpropagation Descent Theorem -/

section LevenbergMarquardtDescent

private lemma toMatrix_singleHiddenLayer1DJacobian {ι : Type*} [Fintype ι] (N : ℕ)
    (x : ι → ℝ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    singleHiddenLayer1DJacobian N x θ =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (3 * N + 1)) ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis
        (Matrix.toEuclideanLin (singleHiddenLayer1DJacobian N x θ)) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- Backpropagation normal-gradient identity: `Jᵀ *ᵥ r` equals the residual-weighted sum of the
per-sample parameter gradients `∑ i, (Φ_θ(x_i) - y_i) • ∇_θ Φ_θ(x_i)`. -/
theorem transpose_singleHiddenLayer1DJacobian_mulVec_eq {ι : Type*} [Fintype ι] (N : ℕ)
    (x y : ι → ℝ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    WithLp.toLp 2 ((singleHiddenLayer1DJacobian N x θ)ᵀ *ᵥ
      (singleHiddenLayer1DResidual N x y θ).ofLp) =
      ∑ i : ι, ((ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 - y i) •
        singleHiddenLayer1DGrad N (x i) θ := by
  ext j; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Gradient of the half-sum-of-squares loss `(1 / 2) * ‖r(θ)‖ ^ 2` with respect to `θ`. -/
theorem hasGradientAt_half_norm_sq_singleHiddenLayer1DResidual {ι : Type*} [Fintype ι] (N : ℕ)
    (x y : ι → ℝ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))) :
    HasGradientAt (fun θ' ↦ (1 / 2 : ℝ) * ‖singleHiddenLayer1DResidual N x y θ'‖ ^ 2)
      (WithLp.toLp 2 ((singleHiddenLayer1DJacobian N x θ)ᵀ *ᵥ
        (singleHiddenLayer1DResidual N x y θ).ofLp)) θ :=
  PaperLib.Optimization.hasGradientAt_half_norm_sq (hasFDerivAt_singleHiddenLayer1DResidual N x y θ)
    (toMatrix_singleHiddenLayer1DJacobian N x θ)

/-- **Levenberg–Marquardt Backpropagation Descent Theorem**: for any finite nonempty dataset
`(x, y) : ι → ℝ`, hidden width `N : ℕ`, positive damping `lam > 0`, and non-stationary parameter
vector `θ` where `Jᵀ *ᵥ r.ofLp ≠ 0`, moving along
`PaperLib.Optimization.lmStep J r.ofLp lam` strictly decreases the empirical Mean Squared Error
`‖r(θ + t • d)‖ ^ 2 / Fintype.card ι` for all sufficiently small `t > 0`. -/
theorem mse_lmStep_lt_singleHiddenLayer1D {ι : Type*} [Fintype ι] [Nonempty ι]
    (N : ℕ) (x y : ι → ℝ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1)))
    {lam : ℝ} (hlam : 0 < lam)
    (hgrad : (singleHiddenLayer1DJacobian N x θ)ᵀ *ᵥ
      (singleHiddenLayer1DResidual N x y θ).ofLp ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀,
      ‖singleHiddenLayer1DResidual N x y
          (θ + t • WithLp.toLp 2
            (PaperLib.Optimization.lmStep (singleHiddenLayer1DJacobian N x θ)
              (singleHiddenLayer1DResidual N x y θ).ofLp lam))‖ ^ 2 /
        (Fintype.card ι : ℝ) <
        ‖singleHiddenLayer1DResidual N x y θ‖ ^ 2 / (Fintype.card ι : ℝ) :=
  PaperLib.Optimization.mse_lmStep_lt (hasFDerivAt_singleHiddenLayer1DResidual N x y θ)
    (toMatrix_singleHiddenLayer1DJacobian N x θ) hlam hgrad

end LevenbergMarquardtDescent

/-! ### Empirical Universal Approximation and Sample Pearson Correlation -/

section UniversalApproxAndCorrelation

/-- **Empirical Universal Approximation Theorem**: for any continuous function `f : ℝ → ℝ` on
`Set.Icc a b`, any finite sample locations `x : ι → ℝ` in `Set.Icc a b`, and any `ε > 0`, there
exist a hidden width `N : ℕ` and parameter vector `θ : EuclideanSpace ℝ (Fin (3 * N + 1))` whose
`Real.sigmoid` network achieves uniform error `< ε` on `Set.Icc a b` and empirical mean squared
error `< ε ^ 2` on `(x, f ∘ x)`. -/
theorem exists_singleHiddenLayer1DOfParams_mse_lt {ι : Type*} [Fintype ι]
    {a b ε : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (x : ι → ℝ) (hx : ∀ i : ι, x i ∈ Set.Icc a b) (hε : 0 < ε) :
    ∃ (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))),
      (∀ t ∈ Set.Icc a b,
        |(ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![t] 0 - f t| < ε) ∧
      ‖singleHiddenLayer1DResidual N x (f ∘ x) θ‖ ^ 2 / (Fintype.card ι : ℝ) < ε ^ 2 := by
  obtain ⟨N, w₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc hf hε
  let θ := paramsOfSingleHiddenLayer1D w₁ b₁ w₂ b₂
  have hunif : ∀ t ∈ Set.Icc a b,
      |(ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![t] 0 - f t| < ε := by
    intro t ht
    have heq : (ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![t] 0 =
        (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize
          Real.sigmoid (fun _ ↦ t) 0 := by
      have hlhs : (ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![t] 0 =
          ∑ k : Fin N, w₂ k * Real.sigmoid (w₁ k * t + b₁ k) + b₂ := by simp [θ]
      exact hlhs.trans
        (NeuralNetwork.ANN.realize_singleHiddenLayer1D w₁ b₁ w₂ b₂ Real.sigmoid (fun _ ↦ t)).symm
    rw [heq]
    exact happrox t ht
  refine ⟨N, θ, hunif, ?_⟩
  rw [norm_sq_singleHiddenLayer1DResidual]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sq_pos_of_pos hε]
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_lt :
        (∑ i : ι,
          ((ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 -
            (f ∘ x) i) ^ 2) <
        ∑ _i : ι, ε ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      have habs : |(ANN.singleHiddenLayer1DOfParams N θ).realize Real.sigmoid ![x i] 0 -
          f (x i)| < ε := hunif (x i) (hx i)
      obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
      dsimp only [Function.comp_apply]
      exact sq_lt_sq' (by linarith) hhi
    have hsum_eps : (∑ _i : ι, ε ^ 2) = (Fintype.card ι : ℝ) * ε ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eps] at hsum_lt
    exact (div_lt_iff₀ hcard_pos).mpr (by simpa only [mul_comm] using hsum_lt)

/-- Sample Pearson correlation coefficient `r(y, yhat)` between targets `y` and predictions
`yhat`, explicitly guarded to return `0` whenever either sample has zero variance. -/
@[expose] noncomputable def samplePearsonR {ι : Type*} [Fintype ι] (y yhat : ι → ℝ) : ℝ :=
  if ProbabilityTheory.sampleVariance y = 0 ∨ ProbabilityTheory.sampleVariance yhat = 0 then 0
  else ProbabilityTheory.sampleCovariance y yhat /
    (ProbabilityTheory.sampleStdDev y * ProbabilityTheory.sampleStdDev yhat)

/-- Definitional expansion of `PaperLib.NeuralNetwork.samplePearsonR`. -/
lemma samplePearsonR_def {ι : Type*} [Fintype ι] (y yhat : ι → ℝ) :
    samplePearsonR y yhat =
      if ProbabilityTheory.sampleVariance y = 0 ∨ ProbabilityTheory.sampleVariance yhat = 0 then 0
      else ProbabilityTheory.sampleCovariance y yhat /
        (ProbabilityTheory.sampleStdDev y * ProbabilityTheory.sampleStdDev yhat) := rfl

/-- Identification of `PaperLib.NeuralNetwork.samplePearsonR` with
`ProbabilityTheory.empiricalCorrelation` via totalized division on zero-variance inputs. -/
theorem samplePearsonR_eq_empiricalCorrelation {ι : Type*} [Fintype ι] (y yhat : ι → ℝ) :
    samplePearsonR y yhat = ProbabilityTheory.empiricalCorrelation y yhat := by
  rw [samplePearsonR_def, ProbabilityTheory.empiricalCorrelation_def]
  split_ifs with h
  · rcases h with hy0 | hyhat0
    · simp [ProbabilityTheory.sampleStdDev_def, hy0]
    · simp [ProbabilityTheory.sampleStdDev_def, hyhat0]
  · rfl

/-- Symmetry of `PaperLib.NeuralNetwork.samplePearsonR`. -/
theorem samplePearsonR_comm {ι : Type*} [Fintype ι] (y yhat : ι → ℝ) :
    samplePearsonR y yhat = samplePearsonR yhat y := by
  rw [samplePearsonR_eq_empiricalCorrelation, samplePearsonR_eq_empiricalCorrelation,
    ProbabilityTheory.empiricalCorrelation_comm]

/-- On an empty index type, `PaperLib.NeuralNetwork.samplePearsonR` vanishes. -/
@[simp, grind =]
lemma samplePearsonR_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (y yhat : ι → ℝ) :
    samplePearsonR y yhat = 0 := by
  simp [samplePearsonR_eq_empiricalCorrelation]

/-- Cauchy–Schwarz bound: `|samplePearsonR y yhat| ≤ 1` for all finite samples `y, yhat`. -/
theorem abs_samplePearsonR_le_one {ι : Type*} [Fintype ι] (y yhat : ι → ℝ) :
    |samplePearsonR y yhat| ≤ 1 := by
  rw [samplePearsonR_eq_empiricalCorrelation]
  exact ProbabilityTheory.abs_empiricalCorrelation_le_one y yhat

/-- Self-correlation equals `1` whenever `y` has nonzero sample variance. -/
theorem samplePearsonR_self_eq_one {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : ProbabilityTheory.sampleVariance y ≠ 0) : samplePearsonR y y = 1 := by
  rw [samplePearsonR_eq_empiricalCorrelation]
  exact ProbabilityTheory.empiricalCorrelation_self
    (lt_of_le_of_ne (ProbabilityTheory.sampleVariance_nonneg y) hy.symm)

/-- Self-correlation equals `1` whenever `0 < ProbabilityTheory.sampleVariance y`. -/
theorem samplePearsonR_self_eq_one_of_pos {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : 0 < ProbabilityTheory.sampleVariance y) : samplePearsonR y y = 1 :=
  samplePearsonR_self_eq_one hy.ne'

end UniversalApproxAndCorrelation

/-! ### Non-Vacuity Witness -/

section Witness

private theorem singleHiddenLayer1D_lm_descent_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![0, 1]
    let θ : EuclideanSpace ℝ (Fin (3 * 1 + 1)) := paramsOfSingleHiddenLayer1D ![0] ![0] ![1] 0
    let J := singleHiddenLayer1DJacobian 1 x θ
    let r := singleHiddenLayer1DResidual 1 x y θ
    (Jᵀ *ᵥ r.ofLp) 0 = -1 / 8 ∧ Jᵀ *ᵥ r.ofLp ≠ 0 ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀,
        ‖singleHiddenLayer1DResidual 1 x y
            (θ + t • WithLp.toLp 2 (PaperLib.Optimization.lmStep J r.ofLp 1))‖ ^ 2 /
          (Fintype.card (Fin 2) : ℝ) <
          ‖r‖ ^ 2 / (Fintype.card (Fin 2) : ℝ)) ∧
      ProbabilityTheory.sampleVariance y ≠ 0 ∧ samplePearsonR y y = 1 := by
  intro x y θ J r
  have hgrad0 : (Jᵀ *ᵥ r.ofLp) 0 = -1 / 8 := by
    dsimp [J, r, θ, x, y]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      singleHiddenLayer1DJacobian_apply, singleHiddenLayer1DResidual_apply,
      ANN.realize_singleHiddenLayer1DOfParams, singleHiddenLayer1DGrad_def,
      paramHiddenWeight_paramsOfSingleHiddenLayer1D, paramHiddenBias_paramsOfSingleHiddenLayer1D,
      paramReadoutWeight_paramsOfSingleHiddenLayer1D, paramReadoutBias_paramsOfSingleHiddenLayer1D,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_one]
    simp only [paramsOfSingleHiddenLayer1D_def, WithLp.ofLp_toLp, Fin.val_zero,
      Nat.reduceMul, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceDIte, mul_zero, zero_mul, zero_add,
      Real.sigmoid_zero]
    norm_num
  have hgrad : Jᵀ *ᵥ r.ofLp ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    rw [hgrad0, Pi.zero_apply] at h00
    norm_num at h00
  have hvar : ProbabilityTheory.sampleVariance y ≠ 0 := by
    rw [ne_eq, ProbabilityTheory.sampleVariance_eq_zero_iff]
    push Not
    exact ⟨0, 1, by simp [y]⟩
  exact ⟨hgrad0, hgrad, mse_lmStep_lt_singleHiddenLayer1D 1 x y θ zero_lt_one hgrad,
    hvar, samplePearsonR_self_eq_one hvar⟩

end Witness

end PaperLib.NeuralNetwork
