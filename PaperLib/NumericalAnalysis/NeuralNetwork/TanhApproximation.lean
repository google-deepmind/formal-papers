module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Tanh Neural Network Polynomial Approximation and Sparse Parameter Algebra

This module develops nonzero parameter counting for feedforward artificial neural networks
(`NeuralNetwork.ANN`) under parallelization, sparse matrix composition, equal-depth summation,
output scaling, and activation-separated concatenation, together with higher-order sigmoid
derivative polynomials, forward-difference error bounds, and uniform approximation of univariate
polynomials on compact intervals by single-hidden-layer `Real.tanh` networks.

See `PaperLib.NumericalAnalysis.NeuralNetwork.TanhFunctionApprox` for Bernstein-ellipse
exponential and trigonometric rates, scalar multiplication networks, parallel product-sum
assembly, and concrete positive and negative witnesses.

## Main declarations

- **Nonzero parameter count and chain combinators (`namespace NeuralNetwork`)**:
  `NeuralNetwork.AffineLayer.nonzeroParamCount`, `NeuralNetwork.ANNChain.nonzeroParamCount`,
  `NeuralNetwork.ANN.nonzeroParamCount`, `NeuralNetwork.ANN.nonzeroParamCount_le_paramCount`,
  `NeuralNetwork.ANN.nonzeroParamCount_parallelize`,
  `NeuralNetwork.ANN.nonzeroParamCount_parallel₂`,
  `NeuralNetwork.AffineLayer.nonzeroParamCount_comp_le_of_row_card_le_one`,
  `NeuralNetwork.AffineLayer.nonzeroParamCount_comp_le_add_one`,
  `NeuralNetwork.AffineLayer.nonzeroParamCount_comp_le_add_outDim`,
  `NeuralNetwork.ANN.nonzeroParamCount_sumANN_comp_le`,
  `NeuralNetwork.ANN.nonzeroParamCount_sumSameLength_le`,
  `NeuralNetwork.ANN.nonzeroParamCount_scalarMul_le`,
  `NeuralNetwork.ANNChain.concatAct`, `NeuralNetwork.ANN.chainAct`.
- **Higher-order sigmoid derivatives (`namespace Real`)**:
  `Real.sigmoidDerivPoly`, `Real.iteratedDeriv_sigmoid_eq_eval`,
  `Real.natDegree_sigmoidDerivPoly`, `Real.leadingCoeff_sigmoidDerivPoly`,
  `Real.exists_forall_iteratedDeriv_sigmoid_ne_zero`, `Real.sigmoid_eq_one_add_tanh_div_two`.
- **Forward differences and polynomial approximation (`namespace NeuralNetwork`)**:
  `NeuralNetwork.fwdDiff`, `NeuralNetwork.fwdDiff_eq_sum`,
  `NeuralNetwork.abs_fwdDiff_sub_pow_mul_iteratedDeriv_le`,
  `NeuralNetwork.exists_tanh_ann_approx_polynomial_Icc`,
  `NeuralNetwork.exists_tanh_ann_approx_polynomial`.

## References

* Yuval Zelig, Shai Dekel, *Numerical Methods For PDEs Over Manifolds Using Spectral Physics
  Informed Neural Networks*, arXiv:2302.05322 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

/-! ### Nonzero Parameter Count for Artificial Neural Networks -/

namespace NeuralNetwork

section NonzeroParamCount

/-- Indicator returning `1` if `x ≠ 0` and `0` if `x = 0`. -/
noncomputable def nzInd (x : ℝ) : ℕ :=
  by classical exact if x = 0 then 0 else 1

@[simp, grind =]
lemma nzInd_zero : nzInd 0 = 0 := by
  classical simp [nzInd]

lemma nzInd_of_ne_zero {x : ℝ} (hx : x ≠ 0) : nzInd x = 1 := by
  classical simp [nzInd, hx]

lemma nzInd_le_one (x : ℝ) : nzInd x ≤ 1 := by
  classical
  rw [nzInd]
  split_ifs <;> omega

lemma nzInd_mul_le (a b : ℝ) : nzInd (a * b) ≤ nzInd a * nzInd b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, nzInd_of_ne_zero]

lemma nzInd_add_le (a b : ℝ) : nzInd (a + b) ≤ nzInd a + nzInd b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · simp [ha, hb, nzInd_of_ne_zero]
  · simp [ha, hb, nzInd_of_ne_zero]
  · simp only [nzInd_of_ne_zero ha, nzInd_of_ne_zero hb]
    exact (nzInd_le_one (a + b)).trans (by omega)

lemma nzInd_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    nzInd (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nzInd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nzInd_add_le _ _).trans (Nat.add_le_add_left ih _)

namespace AffineLayer

/-- Number of nonzero scalar entries in a matrix `W : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def nnzWeight {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin m, nzInd (W i j)

lemma nnzWeight_def {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    nnzWeight W = ∑ i : Fin n, ∑ j : Fin m, nzInd (W i j) := rfl

@[simp, grind =]
lemma nnzWeight_zero {m n : ℕ} : nnzWeight (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  simp [nnzWeight_def]

lemma nnzWeight_le {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : nnzWeight W ≤ n * m := by
  rw [nnzWeight_def]
  calc ∑ i : Fin n, ∑ j : Fin m, nzInd (W i j)
      ≤ ∑ _i : Fin n, ∑ _j : Fin m, 1 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ nzInd_le_one _
    _ = n * m := by simp

/-- Number of nonzero scalar entries in a bias vector `b : Fin n → ℝ`. -/
noncomputable def nnzBias {n : ℕ} (b : Fin n → ℝ) : ℕ :=
  ∑ i : Fin n, nzInd (b i)

lemma nnzBias_def {n : ℕ} (b : Fin n → ℝ) : nnzBias b = ∑ i : Fin n, nzInd (b i) := rfl

@[simp, grind =]
lemma nnzBias_zero {n : ℕ} : nnzBias (0 : Fin n → ℝ) = 0 := by
  simp [nnzBias_def]

lemma nnzBias_le {n : ℕ} (b : Fin n → ℝ) : nnzBias b ≤ n := by
  rw [nnzBias_def]
  exact (Finset.sum_le_sum fun i _ ↦ nzInd_le_one (b i)).trans_eq (by simp)

/-- Number of nonzero scalar weights and biases stored in an `AffineLayer m n`. -/
noncomputable def nonzeroParamCount {m n : ℕ} (L : AffineLayer m n) : ℕ :=
  nnzWeight L.weight + nnzBias L.bias

lemma nonzeroParamCount_def {m n : ℕ} (L : AffineLayer m n) :
    L.nonzeroParamCount = nnzWeight L.weight + nnzBias L.bias := rfl

@[simp, grind =]
lemma nonzeroParamCount_zero {m n : ℕ} :
    (⟨0, 0⟩ : AffineLayer m n).nonzeroParamCount = 0 := by
  simp [nonzeroParamCount_def]

/-- Nonzero parameter count of an affine layer never exceeds its total parameter count. -/
theorem nonzeroParamCount_le_paramCount {m n : ℕ} (L : AffineLayer m n) :
    L.nonzeroParamCount ≤ L.paramCount := by
  rw [nonzeroParamCount_def, paramCount_eq]
  have hw := nnzWeight_le L.weight
  have hb := nnzBias_le L.bias
  nlinarith

@[simp, grind =]
lemma nonzeroParamCount_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (L : AffineLayer m n) :
    (L.cast hm hn).nonzeroParamCount = L.nonzeroParamCount := by
  subst hm; subst hn; rfl

private lemma nnzWeight_mul_le_of_row_le_one {m k n : ℕ}
    (W₂ : Matrix (Fin n) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin m) ℝ)
    (hrow : ∀ r : Fin k, ∑ j : Fin m, nzInd (W₁ r j) ≤ 1) :
    nnzWeight (W₂ * W₁) ≤ nnzWeight W₂ := by
  rw [nnzWeight_def, nnzWeight_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ j : Fin m, nzInd ((W₂ * W₁) i j)
      = ∑ j : Fin m, nzInd (∑ r : Fin k, W₂ i r * W₁ r j) := by
        simp [Matrix.mul_apply]
    _ ≤ ∑ j : Fin m, ∑ r : Fin k, nzInd (W₂ i r * W₁ r j) :=
        Finset.sum_le_sum fun j _ ↦ nzInd_sum_le _ _
    _ ≤ ∑ j : Fin m, ∑ r : Fin k, nzInd (W₂ i r) * nzInd (W₁ r j) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ nzInd_mul_le _ _
    _ = ∑ r : Fin k, nzInd (W₂ i r) * ∑ j : Fin m, nzInd (W₁ r j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ r : Fin k, nzInd (W₂ i r) * 1 :=
        Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_left _ (hrow r)
    _ = ∑ r : Fin k, nzInd (W₂ i r) := by simp

/-- Sparse fan-out left composition: if `L₁.bias = 0` and every row of `L₁.weight` has at most
one nonzero entry, then `(L₂.comp L₁).nonzeroParamCount ≤ L₂.nonzeroParamCount`. -/
theorem nonzeroParamCount_comp_le_of_row_card_le_one {m k n : ℕ}
    (L₂ : AffineLayer k n) (L₁ : AffineLayer m k) (hbias : L₁.bias = 0)
    (hrow : ∀ r : Fin k, ∑ j : Fin m, nzInd (L₁.weight r j) ≤ 1) :
    (L₂.comp L₁).nonzeroParamCount ≤ L₂.nonzeroParamCount := by
  have hcomp_bias : (L₂.comp L₁).bias = L₂.bias := by simp [hbias]
  rw [nonzeroParamCount_def, nonzeroParamCount_def, hcomp_bias, weight_comp]
  exact Nat.add_le_add_right (nnzWeight_mul_le_of_row_le_one L₂.weight L₁.weight hrow) _

/-- Sparse readout right composition: composing `L₁ : AffineLayer m k` with a scalar-output
layer `L₂ : AffineLayer k 1` yields at most `L₁.nonzeroParamCount + 1` nonzero parameters. -/
theorem nonzeroParamCount_comp_le_add_one {m k : ℕ}
    (L₂ : AffineLayer k 1) (L₁ : AffineLayer m k) :
    (L₂.comp L₁).nonzeroParamCount ≤ L₁.nonzeroParamCount + 1 := by
  rw [nonzeroParamCount_def, nonzeroParamCount_def, weight_comp]
  have hw : nnzWeight (L₂.weight * L₁.weight) ≤ nnzWeight L₁.weight := by
    rw [nnzWeight_def, nnzWeight_def, Fin.sum_univ_one]
    calc ∑ j : Fin m, nzInd ((L₂.weight * L₁.weight) 0 j)
        = ∑ j : Fin m, nzInd (∑ r : Fin k, L₂.weight 0 r * L₁.weight r j) := by
          simp [Matrix.mul_apply]
      _ ≤ ∑ j : Fin m, ∑ r : Fin k, nzInd (L₂.weight 0 r * L₁.weight r j) :=
          Finset.sum_le_sum fun j _ ↦ nzInd_sum_le _ _
      _ ≤ ∑ j : Fin m, ∑ r : Fin k, nzInd (L₂.weight 0 r) * nzInd (L₁.weight r j) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ nzInd_mul_le _ _
      _ = ∑ r : Fin k, nzInd (L₂.weight 0 r) * ∑ j : Fin m, nzInd (L₁.weight r j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ r : Fin k, 1 * ∑ j : Fin m, nzInd (L₁.weight r j) :=
          Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ (nzInd_le_one _)
      _ = ∑ r : Fin k, ∑ j : Fin m, nzInd (L₁.weight r j) := by simp
  have hb : nnzBias (L₂.comp L₁).bias ≤ 1 := by
    simpa using nnzBias_le (L₂.comp L₁).bias
  omega

/-- Sparse readout right composition with positive hidden width `0 < k`:
`(L₂.comp L₁).nonzeroParamCount ≤ L₁.nonzeroParamCount + k`. -/
theorem nonzeroParamCount_comp_le_add_outDim {m k : ℕ} (hk : 0 < k)
    (L₂ : AffineLayer k 1) (L₁ : AffineLayer m k) :
    (L₂.comp L₁).nonzeroParamCount ≤ L₁.nonzeroParamCount + k :=
  (nonzeroParamCount_comp_le_add_one L₂ L₁).trans (by omega)

/-- Sparse readout right composition when `L₂.bias = 0` (holding for all `k`, including `k = 0`):
`(L₂.comp L₁).nonzeroParamCount ≤ L₁.nonzeroParamCount + k`. -/
theorem nonzeroParamCount_comp_le_of_bias_zero {m k : ℕ}
    (L₂ : AffineLayer k 1) (L₁ : AffineLayer m k) (hb : L₂.bias = 0) :
    (L₂.comp L₁).nonzeroParamCount ≤ L₁.nonzeroParamCount + k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : (L₂.comp L₁).bias = 0 := by
      ext i
      fin_cases i
      simp [hb]
    rw [nonzeroParamCount_def, hzero, nnzBias_zero, add_zero, add_zero, nnzWeight_def,
      Fin.sum_univ_one]
    simp [Matrix.mul_apply]
  · exact nonzeroParamCount_comp_le_add_outDim hk L₂ L₁

/-- Nonzero parameter count of `AffineLayer.parallelize L` equals the sum of nonzero parameter
counts of the constituent layers. -/
theorem nonzeroParamCount_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → AffineLayer (inDim k) (outDim k)) :
    (parallelize L).nonzeroParamCount = ∑ k : Fin n, (L k).nonzeroParamCount := by
  change nnzWeight (sigmaBlockDiagMatrix fun k ↦ (L k).weight) +
      nnzBias (sigmaConcatVec fun k ↦ (L k).bias) =
    ∑ k : Fin n, (nnzWeight (L k).weight + nnzBias (L k).bias)
  have hw : nnzWeight (sigmaBlockDiagMatrix fun k ↦ (L k).weight) =
      ∑ k : Fin n, nnzWeight (L k).weight := by
    rw [nnzWeight_def, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nnzWeight_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sigmaBlockDiagMatrix_apply_same]
    · intro l _ hlk
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [sigmaBlockDiagMatrix_apply_ne (fun l ↦ (L l).weight) hlk.symm i j, nzInd_zero]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hb : nnzBias (sigmaConcatVec fun k ↦ (L k).bias) =
      ∑ k : Fin n, nnzBias (L k).bias := by
    rw [nnzBias_def, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nnzBias_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sigmaConcatVec_apply]
  rw [hw, hb, Finset.sum_add_distrib]

private lemma blockDiag₂Matrix_castAdd_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i₁ : Fin n₁) (j₁ : Fin m₁) :
    blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁) = A i₁ j₁ := by
  have h := congrFun (mulVec_blockDiag₂Matrix A B (Pi.single j₁ 1) 0) (Fin.castAdd n₂ i₁)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Pi.single_apply] using h

private lemma blockDiag₂Matrix_castAdd_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i₁ : Fin n₁) (j₂ : Fin m₂) :
    blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂) = 0 := by
  have h := congrFun (mulVec_blockDiag₂Matrix A B 0 (Pi.single j₂ 1)) (Fin.castAdd n₂ i₁)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Pi.single_apply] using h

private lemma blockDiag₂Matrix_natAdd_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i₂ : Fin n₂) (j₁ : Fin m₁) :
    blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁) = 0 := by
  have h := congrFun (mulVec_blockDiag₂Matrix A B (Pi.single j₁ 1) 0) (Fin.natAdd n₁ i₂)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Pi.single_apply] using h

private lemma blockDiag₂Matrix_natAdd_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i₂ : Fin n₂) (j₂ : Fin m₂) :
    blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂) = B i₂ j₂ := by
  have h := congrFun (mulVec_blockDiag₂Matrix A B 0 (Pi.single j₂ 1)) (Fin.natAdd n₁ i₂)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Pi.single_apply] using h

/-- Nonzero parameter count of binary parallelization `L₁.parallel₂ L₂` is additive. -/
theorem nonzeroParamCount_parallel₂ {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : AffineLayer m₁ n₁) (L₂ : AffineLayer m₂ n₂) :
    (L₁.parallel₂ L₂).nonzeroParamCount = L₁.nonzeroParamCount + L₂.nonzeroParamCount := by
  change nnzWeight (blockDiag₂Matrix L₁.weight L₂.weight) +
      nnzBias (Fin.append L₁.bias L₂.bias) =
    (nnzWeight L₁.weight + nnzBias L₁.bias) + (nnzWeight L₂.weight + nnzBias L₂.bias)
  have hw : nnzWeight (blockDiag₂Matrix L₁.weight L₂.weight) =
      nnzWeight L₁.weight + nnzWeight L₂.weight := by
    rw [nnzWeight_def, nnzWeight_def, nnzWeight_def, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Fin.sum_univ_add]
      simp [blockDiag₂Matrix_castAdd_castAdd, blockDiag₂Matrix_castAdd_natAdd]
    · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Fin.sum_univ_add]
      simp [blockDiag₂Matrix_natAdd_castAdd, blockDiag₂Matrix_natAdd_natAdd]
  have hb : nnzBias (Fin.append L₁.bias L₂.bias) = nnzBias L₁.bias + nnzBias L₂.bias := by
    rw [nnzBias_def, nnzBias_def, nnzBias_def, Fin.sum_univ_add]
    simp
  omega

end AffineLayer

namespace ANNChain

/-- Total number of nonzero scalar parameters in an `ANNChain`. -/
noncomputable def nonzeroParamCount : {m n : ℕ} → ANNChain m n → ℕ
  | _, _, single L => L.nonzeroParamCount
  | _, _, cons head tail => head.nonzeroParamCount + tail.nonzeroParamCount

@[simp, grind =]
lemma nonzeroParamCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).nonzeroParamCount = L.nonzeroParamCount := rfl

@[simp, grind =]
lemma nonzeroParamCount_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).nonzeroParamCount = head.nonzeroParamCount + tail.nonzeroParamCount := rfl

@[simp, grind =]
lemma nonzeroParamCount_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) :
    (c.cast hm hn).nonzeroParamCount = c.nonzeroParamCount := by
  subst hm; subst hn; rfl

lemma nonzeroParamCount_eq_sum_layerAt {m n : ℕ} (c : ANNChain m n) :
    c.nonzeroParamCount = ∑ j ∈ Finset.range c.length, (c.layerAt j).nonzeroParamCount := by
  induction c with
  | single L => simp
  | cons head tail ih =>
    rw [nonzeroParamCount_cons, length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]

/-- Nonzero parameter count of an `ANNChain` never exceeds its total parameter count. -/
theorem nonzeroParamCount_le_paramCount {m n : ℕ} (c : ANNChain m n) :
    c.nonzeroParamCount ≤ c.paramCount := by
  induction c with
  | single L => exact L.nonzeroParamCount_le_paramCount
  | cons head tail ih =>
    exact Nat.add_le_add head.nonzeroParamCount_le_paramCount ih

lemma nonzeroParamCount_parallelizeAux {n : ℕ} (Φ : Fin n → ANN) (j r : ℕ) :
    (parallelizeAux Φ j r).nonzeroParamCount =
      ∑ k : Fin n, ∑ s ∈ Finset.range (r + 1), ((Φ k).layerAt (j + s)).nonzeroParamCount := by
  induction r generalizing j with
  | zero =>
    change (AffineLayer.parallelize fun k ↦ (Φ k).layerAt j).nonzeroParamCount = _
    rw [AffineLayer.nonzeroParamCount_parallelize]
    simp
  | succ r ih =>
    change (AffineLayer.parallelize fun k ↦ (Φ k).layerAt j).nonzeroParamCount +
        ((parallelizeAux Φ (j + 1) r).cast rfl _).nonzeroParamCount = _
    rw [nonzeroParamCount_cast, AffineLayer.nonzeroParamCount_parallelize, ih (j + 1),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_succ' (fun s ↦ ((Φ k).layerAt (j + s)).nonzeroParamCount) (r + 1),
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [add_assoc, add_comm 1 s]

lemma nonzeroParamCount_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : ANNChain m₁ n₁) (c₂ : ANNChain m₂ n₂)
    (h : c₁.length = c₂.length) :
    (c₁.parallel₂ c₂ h).nonzeroParamCount = c₁.nonzeroParamCount + c₂.nonzeroParamCount := by
  induction c₁ generalizing m₂ n₂ with
  | single L₁ =>
    cases c₂ with
    | single L₂ => exact L₁.nonzeroParamCount_parallel₂ L₂
    | cons _ t₂ => have := t₂.one_le_length; simp at h; omega
  | cons h₁ t₁ ih =>
    cases c₂ with
    | single _ => have := t₁.one_le_length; simp at h; omega
    | cons h₂ t₂ =>
      change (h₁.parallel₂ h₂).nonzeroParamCount +
          (t₁.parallel₂ t₂ (Nat.succ.inj h)).nonzeroParamCount = _
      rw [h₁.nonzeroParamCount_parallel₂ h₂, ih t₂ (Nat.succ.inj h),
        nonzeroParamCount_cons, nonzeroParamCount_cons]
      ring

end ANNChain

namespace ANN

/-- Total number of nonzero scalar parameters in an `ANN`. -/
noncomputable def nonzeroParamCount (Φ : ANN) : ℕ := Φ.chain.nonzeroParamCount

@[simp, grind =]
lemma nonzeroParamCount_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).nonzeroParamCount = c.nonzeroParamCount := rfl

@[simp, grind =]
lemma nonzeroParamCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).nonzeroParamCount = L.nonzeroParamCount := rfl

lemma nonzeroParamCount_eq_sum_layerAt (Φ : ANN) :
    Φ.nonzeroParamCount = ∑ j ∈ Finset.range Φ.length, (Φ.layerAt j).nonzeroParamCount :=
  Φ.chain.nonzeroParamCount_eq_sum_layerAt

/-- Nonzero parameter count of an `ANN` never exceeds its total parameter count. -/
theorem nonzeroParamCount_le_paramCount (Φ : ANN) :
    Φ.nonzeroParamCount ≤ Φ.paramCount :=
  Φ.chain.nonzeroParamCount_le_paramCount

/-- Nonzero parameter count of synchronous `n`-fold parallelization `ANN.parallelize L Φ` equals
`∑ k, (Φ k).nonzeroParamCount` whenever every constituent network has depth `L`. -/
theorem nonzeroParamCount_parallelize {n L : ℕ} (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ).nonzeroParamCount = ∑ k : Fin n, (Φ k).nonzeroParamCount := by
  have hin : ∑ k : Fin n, (Φ k).dimAt 0 = (parallelize L Φ).inDim := by simp
  have hout : ∑ k : Fin n, (Φ k).dimAt (0 + (L - 1) + 1) = (parallelize L Φ).outDim := by
    rw [outDim_parallelize_raw]
    simp
  change ((ANNChain.parallelizeAux Φ 0 (L - 1)).cast hin hout).nonzeroParamCount = _
  rw [ANNChain.nonzeroParamCount_cast, ANNChain.nonzeroParamCount_parallelizeAux]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hk0 : Fin n := ⟨0, hn⟩
    have hL1 : 1 ≤ L := hL hk0 ▸ (Φ hk0).one_le_length
    have hsub : (L - 1) + 1 = L := Nat.sub_add_cancel hL1
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum : ∑ s ∈ Finset.range L, ((Φ k).layerAt (0 + s)).nonzeroParamCount =
        ∑ s ∈ Finset.range (Φ k).length, ((Φ k).layerAt s).nonzeroParamCount := by
      rw [hL k]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [zero_add]
    exact hsum.trans (nonzeroParamCount_eq_sum_layerAt (Φ k)).symm

/-- Nonzero parameter count of binary parallelization `Φ₁.parallel₂ Φ₂ h` is additive. -/
theorem nonzeroParamCount_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).nonzeroParamCount = Φ₁.nonzeroParamCount + Φ₂.nonzeroParamCount :=
  Φ₁.chain.nonzeroParamCount_parallel₂ Φ₂.chain h

/-- Precomposing an `ANN` on the right with `matrixANN W` where each row of `W` has at most one
nonzero entry does not increase `nonzeroParamCount`. -/
theorem nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one (Φ : ANN) {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) (h : Φ.inDim = (matrixANN W).outDim)
    (hrow : ∀ r : Fin m, ∑ j : Fin n, nzInd (W r j) ≤ 1) :
    (Φ.comp (matrixANN W) h).nonzeroParamCount ≤ Φ.nonzeroParamCount := by
  rcases Φ with ⟨m', p', c⟩
  change m' = m at h
  subst h
  cases c with
  | single L =>
    exact AffineLayer.nonzeroParamCount_comp_le_of_row_card_le_one L ⟨W, 0⟩ rfl hrow
  | cons head tail =>
    simp only [comp, nonzeroParamCount_mk, ANNChain.nonzeroParamCount_cons]
    exact Nat.add_le_add_right
      (AffineLayer.nonzeroParamCount_comp_le_of_row_card_le_one head ⟨W, 0⟩ rfl hrow) _

private lemma nonzeroParamCount_chain_comp_outDim_one_le {m n : ℕ}
    (L₂ : AffineLayer n 1) (c : ANNChain m n) :
    ((ANNChain.single L₂).comp c).nonzeroParamCount ≤ c.nonzeroParamCount + 1 := by
  induction c with
  | single L₁ =>
    exact AffineLayer.nonzeroParamCount_comp_le_add_one L₂ L₁
  | cons head tail ih =>
    rw [ANNChain.comp_cons, ANNChain.nonzeroParamCount_cons, ANNChain.nonzeroParamCount_cons,
      add_assoc]
    exact Nat.add_le_add_left (ih L₂) _

/-- Postcomposing an `ANN` with `sumANN 1 K` adds at most `1` nonzero parameter (and at most `K`
when `1 ≤ K`). -/
theorem nonzeroParamCount_sumANN_comp_le (K : ℕ) (Φ : ANN)
    (h : (sumANN 1 K).inDim = Φ.outDim) :
    ((sumANN 1 K).comp Φ h).nonzeroParamCount ≤ Φ.nonzeroParamCount + 1 := by
  rcases Φ with ⟨m', n', c⟩
  change K * 1 = n' at h
  have hcast : ((sumANN 1 K).comp ⟨m', n', c⟩ h).chain =
      (ANNChain.single ⟨(sumMatrix 1 K).submatrix id (Fin.cast h.symm), 0⟩).comp c := by
    subst h
    rfl
  rw [nonzeroParamCount_mk, hcast]
  exact nonzeroParamCount_chain_comp_outDim_one_le _ c

/-- Nonzero parameter count of `ANN.parallelizeConstInOut L m p Φ` equals
`∑ k, (Φ k).nonzeroParamCount`. -/
theorem nonzeroParamCount_parallelizeConstInOut {n : ℕ} (L m p : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p) :
    (parallelizeConstInOut L m p Φ hL hin hout).nonzeroParamCount =
      ∑ k : Fin n, (Φ k).nonzeroParamCount := by
  have hin' : (parallelize L Φ).inDim = n * m := by simp [hin]
  have hout' : (parallelize L Φ).outDim = n * p := by rw [outDim_parallelize hL]; simp [hout]
  change ((parallelize L Φ).chain.cast hin' hout').nonzeroParamCount = _
  rw [ANNChain.nonzeroParamCount_cast]
  exact nonzeroParamCount_parallelize Φ hL

/-- Nonzero parameter count of an equal-depth scalar sum `ANN.sumSameLength L 1 d Φ` is at most
`(∑ k, (Φ k).nonzeroParamCount) + 1`. -/
theorem nonzeroParamCount_sumSameLength_le {n : ℕ} (L d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = 1) :
    (sumSameLength L 1 d Φ hL hin hout).nonzeroParamCount ≤
      (∑ k : Fin n, (Φ k).nonzeroParamCount) + 1 := by
  rw [sumSameLength_def]
  refine (nonzeroParamCount_sumANN_comp_le n _ _).trans (Nat.add_le_add_right ?_ 1)
  change ((parallelizeConstInOut L d 1 Φ hL hin hout).comp (matrixANN (extensionMatrix d n))
    (by rw [inDim_parallelizeConstInOut, outDim_matrixANN])).nonzeroParamCount ≤ _
  refine (nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one _ (extensionMatrix d n) _
    fun r ↦ ?_).trans_eq (nonzeroParamCount_parallelizeConstInOut L d 1 Φ hL hin hout)
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  have hrow : ∀ j : Fin d, extensionMatrix d n (finProdFinEquiv (k, i)) j =
      if i = j then 1 else 0 := fun j ↦ by
    change (if (finProdFinEquiv.symm (finProdFinEquiv (k, i))).2 = j then 1 else 0) = _
    rw [Equiv.symm_apply_apply]
  simp only [hrow]
  rw [Finset.sum_eq_single i]
  · simp [nzInd_le_one]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma nzInd_mul_le (τ z : ℝ) : nzInd (τ * z) ≤ nzInd z := by
  by_cases hτ : τ = 0 <;> by_cases hz : z = 0 <;> simp [nzInd, hτ, hz]

private lemma nonzeroParamCount_scalar_left_comp_le {m n : ℕ} (r : ℝ) (L₁ : AffineLayer m n) :
    (({ weight := r • (1 : Matrix (Fin n) (Fin n) ℝ), bias := 0 } :
        AffineLayer n n).comp L₁).nonzeroParamCount ≤ L₁.nonzeroParamCount := by
  have hw : (({ weight := r • (1 : Matrix (Fin n) (Fin n) ℝ), bias := 0 } :
      AffineLayer n n).comp L₁).weight = r • L₁.weight := by
    rw [AffineLayer.weight_comp, Matrix.smul_mul, Matrix.one_mul]
  have hb : (({ weight := r • (1 : Matrix (Fin n) (Fin n) ℝ), bias := 0 } :
      AffineLayer n n).comp L₁).bias = r • L₁.bias := by
    rw [AffineLayer.bias_comp, Matrix.smul_mulVec, Matrix.one_mulVec, add_zero]
  rw [AffineLayer.nonzeroParamCount_def, AffineLayer.nonzeroParamCount_def, hw, hb]
  exact Nat.add_le_add
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ nzInd_mul_le r (L₁.weight i j))
    (Finset.sum_le_sum fun i _ ↦ nzInd_mul_le r (L₁.bias i))

private lemma nonzeroParamCount_chain_scalar_left_comp_le {m n : ℕ} (r : ℝ) :
    ∀ c : ANNChain m n,
      ((ANNChain.single ({ weight := r • (1 : Matrix (Fin n) (Fin n) ℝ), bias := 0 } :
        AffineLayer n n)).comp c).nonzeroParamCount ≤ c.nonzeroParamCount
  | .single L₁ => nonzeroParamCount_scalar_left_comp_le r L₁
  | .cons head tail => by
    rw [ANNChain.comp_cons, ANNChain.nonzeroParamCount_cons, ANNChain.nonzeroParamCount_cons]
    exact Nat.add_le_add_left (nonzeroParamCount_chain_scalar_left_comp_le r tail) _

/-- Scalar multiplication `ANN.scalarMul r Φ` does not increase `nonzeroParamCount`. -/
theorem nonzeroParamCount_scalarMul_le (r : ℝ) (Φ : ANN) :
    (scalarMul r Φ).nonzeroParamCount ≤ Φ.nonzeroParamCount := by
  rcases Φ with ⟨m, n, c⟩
  change ((ANNChain.single ({ weight := r • (1 : Matrix (Fin n) (Fin n) ℝ), bias := 0 } :
    AffineLayer n n)).comp c).nonzeroParamCount ≤ c.nonzeroParamCount
  exact nonzeroParamCount_chain_scalar_left_comp_le r c

end ANN

/-! ### Activation-Separated Concatenation -/

namespace ANNChain

/-- Activation-separated concatenation of two `ANNChain`s `c₁ : ANNChain m k` and
`c₂ : ANNChain k n`, applying the hidden activation between `c₁` and `c₂` without fusing
boundary affine layers. -/
def concatAct {m k n : ℕ} : ANNChain m k → ANNChain k n → ANNChain m n
  | single L, c₂ => cons L c₂
  | cons head tail, c₂ => cons head (concatAct tail c₂)

@[simp, grind =]
lemma concatAct_single {m k n : ℕ} (L : AffineLayer m k) (c₂ : ANNChain k n) :
    (single L).concatAct c₂ = cons L c₂ := rfl

@[simp, grind =]
lemma concatAct_cons {m r k n : ℕ} (head : AffineLayer m r) (tail : ANNChain r k)
    (c₂ : ANNChain k n) :
    (cons head tail).concatAct c₂ = cons head (tail.concatAct c₂) := rfl

@[simp, grind =]
lemma length_concatAct {m k n : ℕ} (c₁ : ANNChain m k) (c₂ : ANNChain k n) :
    (c₁.concatAct c₂).length = c₁.length + c₂.length := by
  induction c₁ with
  | single L => simp [add_comm]
  | cons head tail ih => simp [ih]; omega

@[simp, grind =]
lemma nonzeroParamCount_concatAct {m k n : ℕ} (c₁ : ANNChain m k) (c₂ : ANNChain k n) :
    (c₁.concatAct c₂).nonzeroParamCount = c₁.nonzeroParamCount + c₂.nonzeroParamCount := by
  induction c₁ with
  | single L => rfl
  | cons head tail ih => simp [ih, add_assoc]

@[simp, grind =]
theorem realize_concatAct {m k n : ℕ} (c₁ : ANNChain m k) (c₂ : ANNChain k n)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (c₁.concatAct c₂).realize a x = c₂.realize a (multidimAct a (c₁.realize a x)) := by
  induction c₁ with
  | single L => rfl
  | cons head tail ih => simp [ih]

end ANNChain

namespace ANN

/-- Activation-separated serial composition `Φ₂.chainAct Φ₁ h`, applying the hidden activation
after `Φ₁`'s output before feeding into `Φ₂` (preserving exact additivity of both depth and
nonzero parameter counts). -/
def chainAct (Φ₂ Φ₁ : ANN) (h : Φ₂.inDim = Φ₁.outDim) : ANN :=
  ⟨Φ₁.inDim, Φ₂.outDim, Φ₁.chain.concatAct (h ▸ Φ₂.chain)⟩

@[simp, grind =]
lemma inDim_chainAct (Φ₂ Φ₁ : ANN) (h : Φ₂.inDim = Φ₁.outDim) :
    (Φ₂.chainAct Φ₁ h).inDim = Φ₁.inDim := rfl

@[simp, grind =]
lemma outDim_chainAct (Φ₂ Φ₁ : ANN) (h : Φ₂.inDim = Φ₁.outDim) :
    (Φ₂.chainAct Φ₁ h).outDim = Φ₂.outDim := rfl

@[simp, grind =]
theorem length_chainAct (Φ₂ Φ₁ : ANN) (h : Φ₂.inDim = Φ₁.outDim) :
    (Φ₂.chainAct Φ₁ h).length = Φ₁.length + Φ₂.length := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.length_concatAct c₁ c₂

@[simp, grind =]
theorem nonzeroParamCount_chainAct (Φ₂ Φ₁ : ANN) (h : Φ₂.inDim = Φ₁.outDim) :
    (Φ₂.chainAct Φ₁ h).nonzeroParamCount = Φ₁.nonzeroParamCount + Φ₂.nonzeroParamCount := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.nonzeroParamCount_concatAct c₁ c₂

@[simp, grind =]
theorem realize_chainAct (Φ₂ Φ₁ : ANN) (h : Φ₂.inDim = Φ₁.outDim) (a : ℝ → ℝ)
    (x : Fin Φ₁.inDim → ℝ) :
    (Φ₂.chainAct Φ₁ h).realize a x = Φ₂.realize a (castVec h (multidimAct a (Φ₁.realize a x))) := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  cases h
  exact ANNChain.realize_concatAct c₁ c₂ a x

end ANN

end NonzeroParamCount

end NeuralNetwork

/-! ### Higher-Order Sigmoid Derivatives and Hyperbolic Tangent Bridge -/

namespace Real

section SigmoidDerivPoly

/-- Polynomial `P_n ∈ ℝ[X]` expressing the `n`-th derivative of `Real.sigmoid` via
`iteratedDeriv n Real.sigmoid x = (sigmoidDerivPoly n).eval (Real.sigmoid x)`. -/
noncomputable def sigmoidDerivPoly : ℕ → ℝ[X]
  | 0 => Polynomial.X
  | n + 1 => Polynomial.derivative (sigmoidDerivPoly n) * (Polynomial.X * (1 - Polynomial.X))

@[simp, grind =]
lemma sigmoidDerivPoly_zero : sigmoidDerivPoly 0 = Polynomial.X := rfl

@[simp, grind =]
lemma sigmoidDerivPoly_succ (n : ℕ) :
    sigmoidDerivPoly (n + 1) =
      Polynomial.derivative (sigmoidDerivPoly n) * (Polynomial.X * (1 - Polynomial.X)) := rfl

/-- Every iterated derivative of `Real.sigmoid` evaluates as `sigmoidDerivPoly n` composed
with `Real.sigmoid`. -/
theorem iteratedDeriv_sigmoid_eq_eval (n : ℕ) (x : ℝ) :
    iteratedDeriv n sigmoid x = (sigmoidDerivPoly n).eval (sigmoid x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n sigmoid = fun y ↦ (sigmoidDerivPoly n).eval (sigmoid y) :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    exact (((sigmoidDerivPoly n).hasDerivAt (sigmoid x)).comp x
      (hasDerivAt_sigmoid x)).deriv.trans (by simp [sigmoidDerivPoly_succ])

private lemma natDegree_and_leadingCoeff_sigmoidDerivPoly :
    ∀ n : ℕ, (sigmoidDerivPoly n).natDegree = n + 1 ∧
      (sigmoidDerivPoly n).leadingCoeff = (-1 : ℝ) ^ n * (n.factorial : ℝ)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨hdeg, hlc⟩ := natDegree_and_leadingCoeff_sigmoidDerivPoly n
    set P := sigmoidDerivPoly n
    set Q : ℝ[X] := Polynomial.X * (1 - Polynomial.X)
    have hQ_eq : Q = -Polynomial.X ^ 2 + Polynomial.X := by ring
    have hQ_deg_lt : (Polynomial.X : ℝ[X]).natDegree < (-Polynomial.X ^ 2 : ℝ[X]).natDegree := by
      simp
    have hQ_deg : Q.natDegree = 2 := by
      rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hQ_deg_lt]
      simp
    have hQ_lc : Q.leadingCoeff = -1 := by
      have hX2 : (Polynomial.X : ℝ[X]).coeff 2 = 0 := Polynomial.coeff_X_of_ne_one (by decide)
      rw [Polynomial.leadingCoeff, hQ_deg, hQ_eq]
      simp [hX2]
    have hdP_deg : (Polynomial.derivative P).natDegree = n := by
      rw [Polynomial.natDegree_derivative, hdeg]
      simp
    have hdP_lc : (Polynomial.derivative P).leadingCoeff =
        (-1 : ℝ) ^ n * ((n + 1).factorial : ℝ) := by
      rw [Polynomial.leadingCoeff, hdP_deg, Polynomial.coeff_derivative, ← hdeg,
        ← Polynomial.leadingCoeff, hlc, hdeg, Nat.factorial_succ]
      push_cast
      ring
    have hmul_ne : (Polynomial.derivative P).leadingCoeff * Q.leadingCoeff ≠ 0 := by
      rw [hdP_lc, hQ_lc]
      positivity
    rw [sigmoidDerivPoly_succ]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_mul' hmul_ne, hdP_deg, hQ_deg]
    · rw [Polynomial.leadingCoeff_mul' hmul_ne, hdP_lc, hQ_lc]
      ring

/-- Degree formula `(sigmoidDerivPoly n).natDegree = n + 1`. -/
@[simp, grind =]
theorem natDegree_sigmoidDerivPoly (n : ℕ) : (sigmoidDerivPoly n).natDegree = n + 1 :=
  (natDegree_and_leadingCoeff_sigmoidDerivPoly n).1

/-- Leading coefficient formula `(sigmoidDerivPoly n).leadingCoeff = (-1)^n * n!`. -/
@[simp, grind =]
theorem leadingCoeff_sigmoidDerivPoly (n : ℕ) :
    (sigmoidDerivPoly n).leadingCoeff = (-1 : ℝ) ^ n * (n.factorial : ℝ) :=
  (natDegree_and_leadingCoeff_sigmoidDerivPoly n).2

theorem sigmoidDerivPoly_ne_zero (n : ℕ) : sigmoidDerivPoly n ≠ 0 := by
  intro h0
  have hlc := leadingCoeff_sigmoidDerivPoly n
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  have hne : (-1 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 := by positivity
  exact hne hlc.symm

/-- Pigeonhole nonvanishing witness: for any `N : ℕ`, there exists `c : ℝ` at which all
derivatives `iteratedDeriv m Real.sigmoid c` (`m ≤ N`) are nonzero. -/
theorem exists_forall_iteratedDeriv_sigmoid_ne_zero (N : ℕ) :
    ∃ c : ℝ, ∀ m ≤ N, iteratedDeriv m sigmoid c ≠ 0 := by
  let Q : ℝ[X] := ∏ m ∈ Finset.range (N + 1), sigmoidDerivPoly m
  have hQ_ne : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ sigmoidDerivPoly_ne_zero m
  let D : ℕ := Q.natDegree + 1
  let S : Finset ℝ := (Finset.range D).image (fun k : ℕ ↦ sigmoid (k : ℝ))
  have hinj : Function.Injective (fun k : ℕ ↦ sigmoid (k : ℝ)) :=
    fun a b hab ↦ Nat.cast_injective (sigmoid_injective hab)
  have hS_card : S.card = D :=
    (Finset.card_image_of_injective (Finset.range D) hinj).trans (Finset.card_range D)
  have hroots_lt : Q.roots.toFinset.card < S.card := by
    have h1 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
    have h2 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  obtain ⟨y, hyS, hy_not_root⟩ := Finset.exists_mem_notMem_of_card_lt_card hroots_lt
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hyS
  refine ⟨(k : ℝ), fun m hm ↦ ?_⟩
  have heval_ne : Q.eval (sigmoid (k : ℝ)) ≠ 0 := by
    intro hev
    exact hy_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hev))
  rw [Polynomial.eval_prod] at heval_ne
  rw [iteratedDeriv_sigmoid_eq_eval]
  exact Finset.prod_ne_zero_iff.mp heval_ne m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- Algebraic identity expressing `Real.sigmoid z` in terms of `Real.tanh (z / 2)`. -/
theorem sigmoid_eq_one_add_tanh_div_two (z : ℝ) :
    sigmoid z = (1 + tanh (z / 2)) / 2 := by
  rw [sigmoid_def, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have h1 : 1 + exp (-z) ≠ 0 := by positivity
  have h2 : exp (z / 2) + exp (-(z / 2)) ≠ 0 := by positivity
  have hexp : exp (z / 2) * exp (-z) = exp (-(z / 2)) := by
    rw [← exp_add]
    ring_nf
  field_simp [h1, h2]
  linear_combination -2 * hexp

end SigmoidDerivPoly

end Real

/-! ### Forward Differences and Polynomial Approximation with Tanh Networks -/

namespace NeuralNetwork

section ForwardDifferenceAndPoly

/-- Forward difference operator `Δ_η^m f(x)` of order `m` with step size `η`. -/
def fwdDiff (f : ℝ → ℝ) (η : ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | m + 1, x => fwdDiff f η m (x + η) - fwdDiff f η m x

@[simp, grind =]
lemma fwdDiff_zero (f : ℝ → ℝ) (η x : ℝ) : fwdDiff f η 0 x = f x := rfl

@[simp, grind =]
lemma fwdDiff_succ (f : ℝ → ℝ) (η : ℝ) (m : ℕ) (x : ℝ) :
    fwdDiff f η (m + 1) x = fwdDiff f η m (x + η) - fwdDiff f η m x := rfl

private lemma fwdDiff_succ_eq_fwdDiff_sub (f : ℝ → ℝ) (η : ℝ) :
    ∀ (m : ℕ) (x : ℝ), fwdDiff f η (m + 1) x = fwdDiff (fun t ↦ f (t + η) - f t) η m x
  | 0, _ => rfl
  | m + 1, x => by
    have h1 := fwdDiff_succ_eq_fwdDiff_sub f η m (x + η)
    have h2 := fwdDiff_succ_eq_fwdDiff_sub f η m x
    change fwdDiff f η (m + 1) (x + η) - fwdDiff f η (m + 1) x =
      fwdDiff (fun t ↦ f (t + η) - f t) η m (x + η) -
        fwdDiff (fun t ↦ f (t + η) - f t) η m x
    rw [h1, h2]

/-- Explicit binomial expansion of the `m`-th forward difference `fwdDiff f η m x`. -/
theorem fwdDiff_eq_sum (f : ℝ → ℝ) (η : ℝ) (m : ℕ) (x : ℝ) :
    fwdDiff f η m x =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (x + (j : ℝ) * η) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [fwdDiff_succ, ih (x + η), ih x]
    have hS1 :
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (x + η + (j : ℝ) * η) =
        (∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (x + ((j + 1 : ℕ) : ℝ) * η)) +
          f (x + ((m + 1 : ℕ) : ℝ) * η) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : x + η + (j : ℝ) * η = x + ((j + 1 : ℕ) : ℝ) * η := by
          push_cast
          ring
        rw [harg]
      · have harg : x + η + (m : ℝ) * η = x + ((m + 1 : ℕ) : ℝ) * η := by
          push_cast
          ring
        rw [harg]
    have hS2 :
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (x + (j : ℝ) * η) =
        (-1 : ℝ) ^ m * f x +
          ∑ j ∈ Finset.range m,
            (-1 : ℝ) ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ) *
              f (x + ((j + 1 : ℕ) : ℝ) * η) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hT :
        ∑ j ∈ Finset.range (m + 2),
          (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * f (x + (j : ℝ) * η) =
        (-1 : ℝ) ^ (m + 1) * f x +
          (∑ j ∈ Finset.range m,
            (-1 : ℝ) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℝ) *
              f (x + ((j + 1 : ℕ) : ℝ) * η)) +
          f (x + ((m + 1 : ℕ) : ℝ) * η) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
        Nat.sub_zero, Nat.choose_zero_right, Nat.cast_zero, zero_mul, add_zero]
      congr 1
      rw [add_comm]
    have hmid :
        (∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (x + ((j + 1 : ℕ) : ℝ) * η)) -
        (∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ) *
            f (x + ((j + 1 : ℕ) : ℝ) * η)) =
        ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℝ) *
            f (x + ((j + 1 : ℕ) : ℝ) * η) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hpow1 : m - j = (m - (j + 1)) + 1 := by omega
      have hpow2 : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
      rw [hpow1, hpow2, pow_succ, Nat.choose_succ_succ m j]
      push_cast
      ring
    have hpow : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by ring
    linear_combination hS1 - hS2 - hT + hmid + (-f x) * hpow

private lemma iteratedDeriv_sub_shift (f : ℝ → ℝ) (η : ℝ) :
    ∀ (k : ℕ), ContDiff ℝ k f →
      ∀ x : ℝ, iteratedDeriv k (fun t ↦ f (t + η) - f t) x =
        iteratedDeriv k f (x + η) - iteratedDeriv k f x
  | 0, _, x => by simp
  | k + 1, hf, x => by
    have hfk : ContDiff ℝ k f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hfun : iteratedDeriv k (fun t ↦ f (t + η) - f t) =
        fun t ↦ iteratedDeriv k f (t + η) - iteratedDeriv k f t :=
      funext (iteratedDeriv_sub_shift f η k hfk)
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
    have hd : Differentiable ℝ (iteratedDeriv k f) :=
      hf.differentiable_iteratedDeriv (m := k) (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    have h0 : HasDerivAt (fun t : ℝ ↦ t + η) 1 x := (hasDerivAt_id' x).add_const η
    have h1 : HasDerivAt (fun t ↦ iteratedDeriv k f (t + η))
        (deriv (iteratedDeriv k f) (x + η)) x := by
      simpa [Function.comp_def] using (hd (x + η)).hasDerivAt.comp x h0
    exact (h1.fun_sub (hd x).hasDerivAt).deriv

private lemma exists_iteratedDeriv_eq_slope {f : ℝ → ℝ} {k n : ℕ} (hkn : k < n)
    (hf : ContDiff ℝ n f) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioo a b,
      iteratedDeriv (k + 1) f c = (iteratedDeriv k f b - iteratedDeriv k f a) / (b - a) := by
  have hcont : ContinuousOn (iteratedDeriv k f) (Set.Icc a b) :=
    (hf.continuous_iteratedDeriv (m := k) (Nat.cast_le.mpr hkn.le)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := fun x _ ↦ by
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv (m := k) (Nat.cast_lt.mpr hkn)) x).hasDerivAt
  exact exists_hasDerivAt_eq_slope (iteratedDeriv k f) (iteratedDeriv (k + 1) f) hab hcont hderiv

/-- Mean-value error bound for forward differences: if `0 ≤ η` and
`|iteratedDeriv (m + 1) f y| ≤ M` on `[0, m * η]`, then
`|fwdDiff f η m 0 - η ^ m * iteratedDeriv m f 0| ≤ m * η ^ (m + 1) * M`. -/
theorem abs_fwdDiff_sub_pow_mul_iteratedDeriv_le {f : ℝ → ℝ} {η M : ℝ}
    (hη : 0 ≤ η) : ∀ (m : ℕ), ContDiff ℝ (m + 1) f →
    (∀ y ∈ Set.Icc (0 : ℝ) (m * η), |iteratedDeriv (m + 1) f y| ≤ M) →
    |fwdDiff f η m 0 - η ^ m * iteratedDeriv m f 0| ≤ m * η ^ (m + 1) * M
  | 0, _, _ => by simp
  | m + 1, hf, hM => by
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · have h0 : fwdDiff f 0 (m + 1) 0 = 0 := by
        rw [fwdDiff_succ, add_zero, sub_self]
      rw [h0]
      simp
    · let h : ℝ → ℝ := fun t ↦ f (t + η) - f t
      have hf1 : ContDiff ℝ (m + 1) f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ (m + 1)))
      have hh_cont : ContDiff ℝ (m + 1) h :=
        (hf1.comp (contDiff_id.add contDiff_const)).sub hf1
      have hh_bound : ∀ y ∈ Set.Icc (0 : ℝ) ((m : ℝ) * η),
          |iteratedDeriv (m + 1) h y| ≤ η * M := by
        intro y hy
        rw [iteratedDeriv_sub_shift f η (m + 1) hf1 y]
        obtain ⟨ζ, hζ, hslope⟩ := exists_iteratedDeriv_eq_slope (k := m + 1) (n := m + 2)
          (Nat.lt_succ_self (m + 1)) hf (by linarith : y < y + η)
        have hdiff_eq : iteratedDeriv (m + 1) f (y + η) - iteratedDeriv (m + 1) f y =
            η * iteratedDeriv (m + 2) f ζ := by
          rw [hslope, show y + η - y = η by ring]
          field_simp [hη_pos.ne']
        have hζ_mem : ζ ∈ Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * η) := by
          refine ⟨by linarith [hy.1, hζ.1], ?_⟩
          have h1 : ζ < y + η := hζ.2
          have h2 : y ≤ (m : ℝ) * η := hy.2
          push_cast
          linarith
        rw [hdiff_eq, abs_mul, abs_of_pos hη_pos]
        exact mul_le_mul_of_nonneg_left (hM ζ hζ_mem) hη_pos.le
      have hIH := abs_fwdDiff_sub_pow_mul_iteratedDeriv_le hη m hh_cont hh_bound
      rw [← fwdDiff_succ_eq_fwdDiff_sub f η m 0] at hIH
      have hm_le : m < m + 2 := by omega
      obtain ⟨ξ, hξ, hslope1⟩ := exists_iteratedDeriv_eq_slope (k := m) (n := m + 2)
        hm_le hf hη_pos
      obtain ⟨ζ', hζ', hslope2⟩ := exists_iteratedDeriv_eq_slope (k := m + 1) (n := m + 2)
        (Nat.lt_succ_self (m + 1)) hf hξ.1
      have hm_h : iteratedDeriv m h 0 = η * iteratedDeriv (m + 1) f ξ := by
        rw [iteratedDeriv_sub_shift f η m (hf.of_le (Nat.cast_le.mpr hm_le.le)) 0,
          zero_add, hslope1, sub_zero]
        field_simp [hη_pos.ne']
      have hdiff2 : iteratedDeriv (m + 1) f ξ - iteratedDeriv (m + 1) f 0 =
          ξ * iteratedDeriv (m + 2) f ζ' := by
        rw [hslope2, sub_zero]
        field_simp [hξ.1.ne']
      have hζ'_mem : ζ' ∈ Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * η) := by
        refine ⟨hζ'.1.le, ?_⟩
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have h2 : ξ ≤ ((m + 1 : ℕ) : ℝ) * η :=
          hξ.2.le.trans (le_mul_of_one_le_left hη_pos.le h1)
        exact hζ'.2.le.trans h2
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, by positivity⟩)
      have hterm2 : |η ^ m * iteratedDeriv m h 0 - η ^ (m + 1) * iteratedDeriv (m + 1) f 0| ≤
          η ^ (m + 2) * M := by
        have heq : η ^ m * iteratedDeriv m h 0 - η ^ (m + 1) * iteratedDeriv (m + 1) f 0 =
            η ^ (m + 1) * (ξ * iteratedDeriv (m + 2) f ζ') := by
          rw [hm_h, ← hdiff2]
          ring
        rw [heq, abs_mul, abs_mul, abs_of_pos (pow_pos hη_pos _), abs_of_pos hξ.1]
        calc η ^ (m + 1) * (ξ * |iteratedDeriv (m + 2) f ζ'|)
            ≤ η ^ (m + 1) * (η * M) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hξ.2.le (hM ζ' hζ'_mem) (abs_nonneg _) hη_pos.le)
                (pow_nonneg hη_pos.le _)
          _ = η ^ (m + 2) * M := by ring
      calc |fwdDiff f η (m + 1) 0 - η ^ (m + 1) * iteratedDeriv (m + 1) f 0|
          = |(fwdDiff f η (m + 1) 0 - η ^ m * iteratedDeriv m h 0) +
              (η ^ m * iteratedDeriv m h 0 - η ^ (m + 1) * iteratedDeriv (m + 1) f 0)| := by
            ring_nf
        _ ≤ |fwdDiff f η (m + 1) 0 - η ^ m * iteratedDeriv m h 0| +
              |η ^ m * iteratedDeriv m h 0 - η ^ (m + 1) * iteratedDeriv (m + 1) f 0| :=
            abs_add_le _ _
        _ ≤ (m : ℝ) * η ^ (m + 1) * (η * M) + η ^ (m + 2) * M :=
            add_le_add hIH hterm2
        _ = ((m + 1 : ℕ) : ℝ) * η ^ (m + 1 + 1) * M := by
            push_cast
            ring

private lemma iteratedDeriv_sigmoid_affine (c x : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun s ↦ Real.sigmoid (c + s * x)) t =
        x ^ k * iteratedDeriv k Real.sigmoid (c + t * x)
  | 0, t => by simp
  | k + 1, t => by
    have hfun : iteratedDeriv k (fun s ↦ Real.sigmoid (c + s * x)) =
        fun s ↦ x ^ k * iteratedDeriv k Real.sigmoid (c + s * x) :=
      funext (iteratedDeriv_sigmoid_affine c x k)
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
    have hd : DifferentiableAt ℝ (iteratedDeriv k Real.sigmoid) (c + t * x) :=
      (contDiff_sigmoid.differentiable_iteratedDeriv (m := k) (WithTop.coe_lt_top _))
        (c + t * x)
    have h0 : HasDerivAt (fun s : ℝ ↦ c + s * x) x t := by
      simpa using ((hasDerivAt_id' t).mul_const x).const_add c
    have hcomp : HasDerivAt (fun s ↦ iteratedDeriv k Real.sigmoid (c + s * x))
        (deriv (iteratedDeriv k Real.sigmoid) (c + t * x) * x) t := by
      simpa [Function.comp_def] using hd.hasDerivAt.comp t h0
    rw [(hcomp.const_mul (x ^ k)).deriv]
    ring

/-- Uniform approximation of any real polynomial `P : ℝ[X]` within `δ > 0` on `[-1, 1]` by a
2-layer `Real.tanh` network (`inDim = 1, outDim = 1, length = 2`) with hidden width
`P.natDegree + 1` and `paramCount ≤ 3 * P.natDegree + 4`. -/
theorem exists_tanh_ann_approx_polynomial_Icc (P : ℝ[X]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.dimAt 1 = P.natDegree + 1 ∧ Φ.paramCount ≤ 3 * P.natDegree + 4 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 - P.eval x| < δ := by
  classical
  set d : ℕ := P.natDegree
  obtain ⟨c, hc⟩ := Real.exists_forall_iteratedDeriv_sigmoid_ne_zero d
  let M : ℕ → ℝ := fun m ↦ Classical.choose (Real.exists_abs_iteratedDeriv_sigmoid_le m)
  have hM : ∀ m z, |iteratedDeriv m Real.sigmoid z| ≤ M m :=
    fun m ↦ Classical.choose_spec (Real.exists_abs_iteratedDeriv_sigmoid_le m)
  have hM_nn : ∀ m, 0 ≤ M m := fun m ↦ (abs_nonneg _).trans (hM m 0)
  let C_P : ℝ := ∑ m ∈ Finset.range (d + 1),
    |P.coeff m| * (m : ℝ) * M (m + 1) / |iteratedDeriv m Real.sigmoid c|
  have hCP_nn : 0 ≤ C_P :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg m)) (hM_nn (m + 1)))
      (abs_nonneg _)
  let η : ℝ := min 1 (δ / (2 * (C_P + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hη_le : η ≤ δ / (2 * (C_P + 1)) := min_le_right _ _
  let α : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.range (d + 1),
    if j ≤ m then
      P.coeff m * (η ^ m * iteratedDeriv m Real.sigmoid c)⁻¹ *
        (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)
    else 0
  let w₁ : Fin (d + 1) → ℝ := fun j ↦ (j : ℝ) * η / 2
  let b₁ : Fin (d + 1) → ℝ := fun _ ↦ c / 2
  let w₂ : Fin (d + 1) → ℝ := fun j ↦ α j / 2
  let b₂ : ℝ := ∑ j : Fin (d + 1), α j / 2
  let Φ : ANN := ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂
  refine ⟨Φ, rfl, rfl, rfl, rfl, ?_, fun x hx ↦ ?_⟩
  · have hpc : Φ.paramCount = (d + 1) * (1 + 1) + ((d + 1) + 1) :=
      ANN.paramCount_singleHiddenLayer _ _ _ _
    omega
  · have hreal : (ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize
          Real.tanh (fun _ ↦ x) 0 =
        ∑ m ∈ Finset.range (d + 1),
          P.coeff m * (η ^ m * iteratedDeriv m Real.sigmoid c)⁻¹ *
            fwdDiff (fun t ↦ Real.sigmoid (c + t * x)) η m 0 := by
      rw [ANN.realize_singleHiddenLayer1D]
      have hsig_step :
          (∑ j : Fin (d + 1), w₂ j * Real.tanh (w₁ j * x + b₁ j)) + b₂ =
          ∑ j : Fin (d + 1), α j * Real.sigmoid (c + (j : ℝ) * η * x) := by
        dsimp [w₁, b₁, w₂, b₂]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.sigmoid_eq_one_add_tanh_div_two (c + (j : ℝ) * η * x)]
        have harg : (c + (j : ℝ) * η * x) / 2 = (j : ℝ) * η / 2 * x + c / 2 := by ring
        rw [harg]
        ring
      rw [hsig_step, Fin.sum_univ_eq_sum_range (fun j ↦ α j * Real.sigmoid (c + (j : ℝ) * η * x))]
      simp only [α, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [fwdDiff_eq_sum, Finset.mul_sum]
      have hfilter : (Finset.range (d + 1)).filter (· ≤ m) = Finset.range (m + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨fun ⟨_, hjm⟩ ↦ hjm, fun hjm ↦ ⟨hjm.trans hmd, hjm⟩⟩
      simp only [ite_mul, zero_mul, ← Finset.sum_filter, hfilter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zero_add]
      ring
    have hPeval : P.eval x = ∑ m ∈ Finset.range (d + 1), P.coeff m * x ^ m :=
      P.eval_eq_sum_range x
    have hgoal : |Φ.realize Real.tanh (fun _ ↦ x) 0 - P.eval x| < δ := by
      rw [hreal, hPeval, ← Finset.sum_sub_distrib]
      have hx_abs : |x| ≤ 1 := abs_le.mpr hx
      have hterm : ∀ m ∈ Finset.range (d + 1),
          |P.coeff m * (η ^ m * iteratedDeriv m Real.sigmoid c)⁻¹ *
              fwdDiff (fun t ↦ Real.sigmoid (c + t * x)) η m 0 - P.coeff m * x ^ m| ≤
            η * (|P.coeff m| * (m : ℝ) * M (m + 1) / |iteratedDeriv m Real.sigmoid c|) := by
        intro m hm
        have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hcm : iteratedDeriv m Real.sigmoid c ≠ 0 := hc m hmd
        have hden_ne : η ^ m * iteratedDeriv m Real.sigmoid c ≠ 0 :=
          mul_ne_zero (pow_ne_zero m hη_pos.ne') hcm
        have hg_cont : ContDiff ℝ (m + 1) (fun t ↦ Real.sigmoid (c + t * x)) :=
          contDiff_sigmoid.of_le le_top |>.comp
            (contDiff_const.add (contDiff_id.mul contDiff_const))
        have hg_bound : ∀ y ∈ Set.Icc (0 : ℝ) ((m : ℝ) * η),
            |iteratedDeriv (m + 1) (fun t ↦ Real.sigmoid (c + t * x)) y| ≤ M (m + 1) := by
          intro y _
          rw [iteratedDeriv_sigmoid_affine, abs_mul, abs_pow]
          calc |x| ^ (m + 1) * |iteratedDeriv (m + 1) Real.sigmoid (c + y * x)|
              ≤ 1 ^ (m + 1) * M (m + 1) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx_abs _) (hM (m + 1) _)
                  (abs_nonneg _) (by positivity)
            _ = M (m + 1) := by simp
        have hfd := abs_fwdDiff_sub_pow_mul_iteratedDeriv_le hη_pos.le m hg_cont hg_bound
        rw [iteratedDeriv_sigmoid_affine c x m 0, zero_mul, add_zero] at hfd
        have hdiff_eq :
            P.coeff m * (η ^ m * iteratedDeriv m Real.sigmoid c)⁻¹ *
                fwdDiff (fun t ↦ Real.sigmoid (c + t * x)) η m 0 - P.coeff m * x ^ m =
              P.coeff m * (η ^ m * iteratedDeriv m Real.sigmoid c)⁻¹ *
                (fwdDiff (fun t ↦ Real.sigmoid (c + t * x)) η m 0 -
                  η ^ m * (x ^ m * iteratedDeriv m Real.sigmoid c)) := by
          have hinv : (η ^ m * iteratedDeriv m Real.sigmoid c)⁻¹ *
              (η ^ m * (x ^ m * iteratedDeriv m Real.sigmoid c)) = x ^ m := by
            field_simp [hden_ne]
          rw [mul_sub]
          congr 1
          rw [mul_assoc, hinv]
        rw [hdiff_eq, abs_mul, abs_mul, abs_inv, abs_mul, abs_pow, abs_of_pos hη_pos]
        calc |P.coeff m| * (η ^ m * |iteratedDeriv m Real.sigmoid c|)⁻¹ *
                |fwdDiff (fun t ↦ Real.sigmoid (c + t * x)) η m 0 -
                  η ^ m * (x ^ m * iteratedDeriv m Real.sigmoid c)|
            ≤ |P.coeff m| * (η ^ m * |iteratedDeriv m Real.sigmoid c|)⁻¹ *
                ((m : ℝ) * η ^ (m + 1) * M (m + 1)) :=
              mul_le_mul_of_nonneg_left hfd (by positivity)
          _ = η * (|P.coeff m| * (m : ℝ) * M (m + 1) / |iteratedDeriv m Real.sigmoid c|) := by
              have hηm : η ^ m ≠ 0 := pow_ne_zero m hη_pos.ne'
              have hcm_abs : |iteratedDeriv m Real.sigmoid c| ≠ 0 := abs_ne_zero.mpr hcm
              field_simp [hηm, hcm_abs]
              ring
      calc |∑ m ∈ Finset.range (d + 1),
              (P.coeff m * (η ^ m * iteratedDeriv m Real.sigmoid c)⁻¹ *
                fwdDiff (fun t ↦ Real.sigmoid (c + t * x)) η m 0 - P.coeff m * x ^ m)|
          ≤ ∑ m ∈ Finset.range (d + 1),
              |P.coeff m * (η ^ m * iteratedDeriv m Real.sigmoid c)⁻¹ *
                fwdDiff (fun t ↦ Real.sigmoid (c + t * x)) η m 0 - P.coeff m * x ^ m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range (d + 1),
              η * (|P.coeff m| * (m : ℝ) * M (m + 1) / |iteratedDeriv m Real.sigmoid c|) :=
            Finset.sum_le_sum hterm
        _ = η * C_P := (Finset.mul_sum _ _ _).symm
        _ ≤ (δ / (2 * (C_P + 1))) * C_P := mul_le_mul_of_nonneg_right hη_le hCP_nn
        _ < δ := by
            have h1 : C_P / (C_P + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            have hCP_pos : 0 < C_P + 1 := by linarith
            have hrew : (δ / (2 * (C_P + 1))) * C_P = (δ / 2) * (C_P / (C_P + 1)) := by
              field_simp [hCP_pos.ne']
            rw [hrew]
            calc (δ / 2) * (C_P / (C_P + 1))
                < (δ / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hδ)
              _ = δ / 2 := mul_one _
              _ < δ := half_lt_self hδ
    exact hgoal

/-- Uniform approximation of any real polynomial `P : ℝ[X]` within `δ > 0` on `[a, b]` (`a < b`)
by a 2-layer `Real.tanh` network (`inDim = 1, outDim = 1, length = 2`) with hidden width
`P.natDegree + 1` and `paramCount ≤ 3 * P.natDegree + 4`. -/
theorem exists_tanh_ann_approx_polynomial {a b : ℝ} (hab : a < b) (P : ℝ[X]) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1, Φ.length = 2 ∧
      Φ.dimAt 1 = P.natDegree + 1 ∧ Φ.paramCount ≤ 3 * P.natDegree + 4 ∧
      ∀ x ∈ Set.Icc a b,
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 - P.eval x| < δ := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let uPoly : ℝ[X] := Polynomial.C ((b - a) / 2) * Polynomial.X + Polynomial.C ((a + b) / 2)
  have huPoly_deg : uPoly.natDegree = 1 := by
    have hlt : (Polynomial.C ((a + b) / 2) : ℝ[X]).natDegree <
        (Polynomial.C ((b - a) / 2) * Polynomial.X : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ (div_ne_zero hba two_ne_zero)]
      exact zero_lt_one
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X _ (div_ne_zero hba two_ne_zero)]
  let Q : ℝ[X] := P.comp uPoly
  have hQ_deg : Q.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, huPoly_deg, mul_one]
  obtain ⟨ΦQ, hinQ, houtQ, hlenQ, hdimQ, hparamQ, happroxQ⟩ :=
    exists_tanh_ann_approx_polynomial_Icc Q hδ
  let L : AffineLayer 1 1 :=
    ⟨Matrix.of fun _ _ ↦ 2 / (b - a), fun _ ↦ -(a + b) / (b - a)⟩
  have hcomp_eq : ΦQ.inDim = (ANN.single L).outDim := by rw [hinQ, ANN.outDim_single]
  set Φ : ANN := ΦQ.comp (ANN.single L) hcomp_eq
  have hinΦ : Φ.inDim = 1 := rfl
  refine ⟨Φ, hinΦ, houtQ, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [ANN.length_comp, hlenQ, ANN.length_single]
  · rw [ANN.dimAt_comp, ANN.length_single]
    simp [hdimQ, hQ_deg]
  · have hdims : Φ.dims = ΦQ.dims := by
      rw [ANN.dims_comp, ANN.dims_single]
      have hhead : ΦQ.dims.head ΦQ.dims_ne_nil = 1 := ΦQ.chain.head_dims.trans hinQ
      simpa [hhead] using List.cons_head_tail ΦQ.dims_ne_nil
    rw [ANN.paramCount_eq_of_dims_eq hdims, ← hQ_deg]
    exact hparamQ
  · let u : ℝ := (2 / (b - a)) * x + -(a + b) / (b - a)
    have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
      have hpos : 0 < b - a := sub_pos.mpr hab
      have hu1 : u + 1 = 2 * (x - a) / (b - a) := by
        dsimp [u]
        field_simp [hba]
        ring
      have hu2 : 1 - u = 2 * (b - x) / (b - a) := by
        dsimp [u]
        field_simp [hba]
        ring
      have h1 : 0 ≤ u + 1 := hu1 ▸ div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hx.1)) hpos.le
      have h2 : 0 ≤ 1 - u := hu2 ▸ div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hx.2)) hpos.le
      exact ⟨by linarith, by linarith⟩
    have hreal : Φ.realizeAt Real.tanh hinΦ houtQ (fun _ ↦ x) 0 =
        ΦQ.realizeAt Real.tanh hinQ houtQ (fun _ ↦ u) 0 := by
      rw [ANN.realizeAt_comp ΦQ (ANN.single L) hcomp_eq Real.tanh
        hinΦ (ANN.outDim_single L) hinQ houtQ]
      congr 2
      ext i
      fin_cases i
      simp [L, Matrix.mulVec, dotProduct, u]
    have hQeval : Q.eval u = P.eval x := by
      rw [Polynomial.eval_comp]
      congr 1
      simp only [uPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, u]
      field_simp [hba]
      ring
    rw [hreal, ← hQeval]
    exact happroxQ u hu_mem

end ForwardDifferenceAndPoly

end NeuralNetwork




