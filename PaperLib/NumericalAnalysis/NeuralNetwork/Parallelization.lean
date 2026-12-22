module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Synchronous Parallelization of Artificial Neural Networks

This module formalizes block vector concatenation and splitting, block-diagonal matrices,
and synchronous parallelization of equal-length artificial neural networks (both heterogeneous
`n`-fold parallelization `ANN.parallelize`, binary parallelization `ANN.parallel₂`, and
homogeneous-endpoint parallelization `ANN.parallelizeConstInOut`), together with their
dimension invariants, positivity preservation, and realization theorems.

## Main declarations

- Heterogeneous block vectors and block-diagonal matrices:
  `NeuralNetwork.sigmaConcatVec`, `NeuralNetwork.sigmaBlockVec`,
  `NeuralNetwork.sigmaBlockDiagMatrix`, `NeuralNetwork.mulVec_sigmaBlockDiagMatrix`.
- Homogeneous block vectors:
  `NeuralNetwork.concatVec`, `NeuralNetwork.blockVec`,
  `NeuralNetwork.blockVec_concatVec`, `NeuralNetwork.concatVec_blockVec`.
- Binary block-diagonal matrices:
  `NeuralNetwork.blockDiag₂Matrix`, `NeuralNetwork.mulVec_blockDiag₂Matrix`.
- Layer parallelization:
  `NeuralNetwork.AffineLayer.parallelize`, `NeuralNetwork.AffineLayer.eval_parallelize`,
  `NeuralNetwork.AffineLayer.parallel₂`, `NeuralNetwork.AffineLayer.eval_parallel₂`.
- Chain parallelization:
  `NeuralNetwork.ANNChain.parallelizeAux`, `NeuralNetwork.ANNChain.parallel₂`.
- Bundled ANN parallelization:
  `NeuralNetwork.ANN.parallelize`, `NeuralNetwork.ANN.inDim_parallelize`,
  `NeuralNetwork.ANN.outDim_parallelize`, `NeuralNetwork.ANN.length_parallelize`,
  `NeuralNetwork.ANN.dimAt_parallelize`, `NeuralNetwork.ANN.hasPosDims_parallelize`,
  `NeuralNetwork.ANN.realize_parallelize`,
  `NeuralNetwork.ANN.parallel₂`, `NeuralNetwork.ANN.realize_parallel₂`,
  `NeuralNetwork.ANN.parallelizeConstInOut`, `NeuralNetwork.ANN.inDim_parallelizeConstInOut`,
  `NeuralNetwork.ANN.outDim_parallelizeConstInOut`,
  `NeuralNetwork.ANN.length_parallelizeConstInOut`,
  `NeuralNetwork.ANN.dimAt_parallelizeConstInOut`,
  `NeuralNetwork.ANN.dimAt_parallelizeConstInOut_of_eq`,
  `NeuralNetwork.ANN.realize_parallelizeConstInOut`.
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Heterogeneous Block Vectors and Block-Diagonal Matrices -/

section SigmaBlockVectors

/-- Concatenate a dependent family of vectors `v k : Fin (d k) → ℝ` into a single vector of
length `∑ k : Fin n, d k` via `finSigmaFinEquiv`. -/
def sigmaConcatVec {n : ℕ} {d : Fin n → ℕ} (v : (k : Fin n) → Fin (d k) → ℝ) :
    Fin (∑ k : Fin n, d k) → ℝ :=
  fun idx ↦ v (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2

lemma sigmaConcatVec_def {n : ℕ} {d : Fin n → ℕ} (v : (k : Fin n) → Fin (d k) → ℝ) :
    sigmaConcatVec v = fun idx ↦ v (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 :=
  rfl

/-- Extract the `k`-th block `Fin (d k) → ℝ` from a concatenated vector of length
`∑ k : Fin n, d k`. -/
def sigmaBlockVec {n : ℕ} {d : Fin n → ℕ} (x : Fin (∑ k : Fin n, d k) → ℝ) (k : Fin n) :
    Fin (d k) → ℝ :=
  fun i ↦ x (finSigmaFinEquiv ⟨k, i⟩)

lemma sigmaBlockVec_def {n : ℕ} {d : Fin n → ℕ} (x : Fin (∑ k : Fin n, d k) → ℝ) (k : Fin n) :
    sigmaBlockVec x k = fun i ↦ x (finSigmaFinEquiv ⟨k, i⟩) :=
  rfl

@[simp, grind =]
lemma sigmaConcatVec_apply {n : ℕ} {d : Fin n → ℕ} (v : (k : Fin n) → Fin (d k) → ℝ)
    (k : Fin n) (i : Fin (d k)) :
    sigmaConcatVec v (finSigmaFinEquiv ⟨k, i⟩) = v k i := by
  dsimp [sigmaConcatVec]
  rw [Equiv.symm_apply_apply]

@[simp, grind =]
lemma sigmaBlockVec_apply {n : ℕ} {d : Fin n → ℕ} (x : Fin (∑ k : Fin n, d k) → ℝ)
    (k : Fin n) (i : Fin (d k)) :
    sigmaBlockVec x k i = x (finSigmaFinEquiv ⟨k, i⟩) :=
  rfl

@[simp, grind =]
lemma sigmaBlockVec_sigmaConcatVec {n : ℕ} {d : Fin n → ℕ}
    (v : (k : Fin n) → Fin (d k) → ℝ) (k : Fin n) :
    sigmaBlockVec (sigmaConcatVec v) k = v k := by
  ext i; simp

@[simp, grind =]
lemma sigmaConcatVec_sigmaBlockVec {n : ℕ} {d : Fin n → ℕ}
    (x : Fin (∑ k : Fin n, d k) → ℝ) :
    sigmaConcatVec (sigmaBlockVec x) = x := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  simp

@[simp, grind =]
lemma sigmaConcatVec_zero {n : ℕ} {d : Fin n → ℕ} :
    sigmaConcatVec (fun (k : Fin n) ↦ (0 : Fin (d k) → ℝ)) = 0 := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  simp

@[simp]
lemma sigmaConcatVec_add {n : ℕ} {d : Fin n → ℕ}
    (u v : (k : Fin n) → Fin (d k) → ℝ) :
    sigmaConcatVec (fun k ↦ u k + v k) = sigmaConcatVec u + sigmaConcatVec v := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  simp

@[simp]
lemma sigmaConcatVec_smul {n : ℕ} {d : Fin n → ℕ} (c : ℝ)
    (v : (k : Fin n) → Fin (d k) → ℝ) :
    sigmaConcatVec (fun k ↦ c • v k) = c • sigmaConcatVec v := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  simp

@[simp, grind =]
lemma sigmaBlockVec_zero {n : ℕ} {d : Fin n → ℕ} (k : Fin n) :
    sigmaBlockVec (0 : Fin (∑ l : Fin n, d l) → ℝ) k = 0 := rfl

@[simp, grind =]
lemma sigmaBlockVec_add {n : ℕ} {d : Fin n → ℕ}
    (x y : Fin (∑ l : Fin n, d l) → ℝ) (k : Fin n) :
    sigmaBlockVec (x + y) k = sigmaBlockVec x k + sigmaBlockVec y k := rfl

@[simp, grind =]
lemma sigmaBlockVec_smul {n : ℕ} {d : Fin n → ℕ} (c : ℝ)
    (x : Fin (∑ l : Fin n, d l) → ℝ) (k : Fin n) :
    sigmaBlockVec (c • x) k = c • sigmaBlockVec x k := rfl

@[simp]
lemma multidimAct_sigmaConcatVec (a : ℝ → ℝ) {n : ℕ} {d : Fin n → ℕ}
    (v : (k : Fin n) → Fin (d k) → ℝ) :
    multidimAct a (sigmaConcatVec v) = sigmaConcatVec (fun k ↦ multidimAct a (v k)) := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  simp

@[simp, grind =]
lemma sigmaBlockVec_multidimAct (a : ℝ → ℝ) {n : ℕ} {d : Fin n → ℕ}
    (x : Fin (∑ l : Fin n, d l) → ℝ) (k : Fin n) :
    sigmaBlockVec (multidimAct a x) k = multidimAct a (sigmaBlockVec x k) := rfl

/-- Block-diagonal matrix assembled from a dependent family of matrices
`W k : Matrix (Fin (outDim k)) (Fin (inDim k)) ℝ`. -/
def sigmaBlockDiagMatrix {n : ℕ} {inDim outDim : Fin n → ℕ}
    (W : (k : Fin n) → Matrix (Fin (outDim k)) (Fin (inDim k)) ℝ) :
    Matrix (Fin (∑ k : Fin n, outDim k)) (Fin (∑ k : Fin n, inDim k)) ℝ :=
  Matrix.of fun i j ↦
    let pi := finSigmaFinEquiv.symm i
    let pj := finSigmaFinEquiv.symm j
    if h : pi.1 = pj.1 then W pi.1 pi.2 (pj.2.cast (congrArg inDim h.symm)) else 0

@[simp, grind =]
lemma sigmaBlockDiagMatrix_apply_same {n : ℕ} {inDim outDim : Fin n → ℕ}
    (W : (k : Fin n) → Matrix (Fin (outDim k)) (Fin (inDim k)) ℝ)
    (k : Fin n) (i : Fin (outDim k)) (j : Fin (inDim k)) :
    sigmaBlockDiagMatrix W (finSigmaFinEquiv ⟨k, i⟩) (finSigmaFinEquiv ⟨k, j⟩) = W k i j := by
  change (let pi := finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k, i⟩)
    let pj := finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k, j⟩)
    if h : pi.1 = pj.1 then W pi.1 pi.2 (pj.2.cast (congrArg inDim h.symm)) else 0) = W k i j
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

lemma sigmaBlockDiagMatrix_apply_ne {n : ℕ} {inDim outDim : Fin n → ℕ}
    (W : (k : Fin n) → Matrix (Fin (outDim k)) (Fin (inDim k)) ℝ)
    {k l : Fin n} (hkl : k ≠ l) (i : Fin (outDim k)) (j : Fin (inDim l)) :
    sigmaBlockDiagMatrix W (finSigmaFinEquiv ⟨k, i⟩) (finSigmaFinEquiv ⟨l, j⟩) = 0 := by
  change (let pi := finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k, i⟩)
    let pj := finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, j⟩)
    if h : pi.1 = pj.1 then W pi.1 pi.2 (pj.2.cast (congrArg inDim h.symm)) else 0) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [hkl]

/-- Action of a block-diagonal matrix `sigmaBlockDiagMatrix W` on a concatenated vector
`sigmaConcatVec v` acts blockwise as `(W k).mulVec (v k)`. -/
@[simp]
theorem mulVec_sigmaBlockDiagMatrix {n : ℕ} {inDim outDim : Fin n → ℕ}
    (W : (k : Fin n) → Matrix (Fin (outDim k)) (Fin (inDim k)) ℝ)
    (v : (k : Fin n) → Fin (inDim k) → ℝ) :
    (sigmaBlockDiagMatrix W).mulVec (sigmaConcatVec v) =
      sigmaConcatVec (fun k ↦ (W k).mulVec (v k)) := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  rw [sigmaConcatVec_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · intro l _ hlk
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [sigmaBlockDiagMatrix_apply_ne W hlk.symm, zero_mul]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

end SigmaBlockVectors

/-! ### Homogeneous Block Vectors and Binary Block-Diagonal Matrices -/

section HomogeneousAndBinaryBlocks

/-- Concatenate `n` vectors of uniform length `m` into a vector of length `n * m` via
`finProdFinEquiv`. -/
def concatVec {n m : ℕ} (v : Fin n → Fin m → ℝ) : Fin (n * m) → ℝ :=
  fun idx ↦ v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

lemma concatVec_def {n m : ℕ} (v : Fin n → Fin m → ℝ) :
    concatVec v = fun idx ↦ v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 :=
  rfl

/-- Extract the `k`-th block `Fin m → ℝ` from a vector of length `n * m`. -/
def blockVec {n m : ℕ} (x : Fin (n * m) → ℝ) (k : Fin n) : Fin m → ℝ :=
  fun i ↦ x (finProdFinEquiv (k, i))

lemma blockVec_def {n m : ℕ} (x : Fin (n * m) → ℝ) (k : Fin n) :
    blockVec x k = fun i ↦ x (finProdFinEquiv (k, i)) :=
  rfl

@[simp, grind =]
lemma concatVec_apply {n m : ℕ} (v : Fin n → Fin m → ℝ) (k : Fin n) (i : Fin m) :
    concatVec v (finProdFinEquiv (k, i)) = v k i := by
  dsimp [concatVec]
  rw [Equiv.symm_apply_apply]

@[simp, grind =]
lemma blockVec_apply {n m : ℕ} (x : Fin (n * m) → ℝ) (k : Fin n) (i : Fin m) :
    blockVec x k i = x (finProdFinEquiv (k, i)) :=
  rfl

@[simp, grind =]
lemma blockVec_concatVec {n m : ℕ} (v : Fin n → Fin m → ℝ) (k : Fin n) :
    blockVec (concatVec v) k = v k := by
  ext i; simp

@[simp, grind =]
lemma concatVec_blockVec {n m : ℕ} (x : Fin (n * m) → ℝ) :
    concatVec (blockVec x) = x := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

@[simp, grind =]
lemma concatVec_zero {n m : ℕ} :
    concatVec (fun (_ : Fin n) ↦ (0 : Fin m → ℝ)) = 0 := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

@[simp]
lemma concatVec_add {n m : ℕ} (u v : Fin n → Fin m → ℝ) :
    concatVec (fun k ↦ u k + v k) = concatVec u + concatVec v := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

@[simp]
lemma concatVec_smul {n m : ℕ} (c : ℝ) (v : Fin n → Fin m → ℝ) :
    concatVec (fun k ↦ c • v k) = c • concatVec v := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

@[simp, grind =]
lemma blockVec_zero {n m : ℕ} (k : Fin n) :
    blockVec (0 : Fin (n * m) → ℝ) k = 0 := rfl

@[simp, grind =]
lemma blockVec_add {n m : ℕ} (x y : Fin (n * m) → ℝ) (k : Fin n) :
    blockVec (x + y) k = blockVec x k + blockVec y k := rfl

@[simp, grind =]
lemma blockVec_smul {n m : ℕ} (c : ℝ) (x : Fin (n * m) → ℝ) (k : Fin n) :
    blockVec (c • x) k = c • blockVec x k := rfl

@[simp]
lemma multidimAct_concatVec (a : ℝ → ℝ) {n m : ℕ} (v : Fin n → Fin m → ℝ) :
    multidimAct a (concatVec v) = concatVec (fun k ↦ multidimAct a (v k)) := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

@[simp, grind =]
lemma blockVec_multidimAct (a : ℝ → ℝ) {n m : ℕ} (x : Fin (n * m) → ℝ) (k : Fin n) :
    blockVec (multidimAct a x) k = multidimAct a (blockVec x k) := rfl

/-- Compatibility between `finSigmaFinEquiv` on a constant family of dimensions and
`finProdFinEquiv`. -/
lemma finSigmaFinEquiv_val_of_const {n m : ℕ} {d : Fin n → ℕ} (hd : ∀ k, d k = m)
    (k : Fin n) (i : Fin (d k)) :
    (finSigmaFinEquiv ⟨k, i⟩ : ℕ) = (finProdFinEquiv (k, i.cast (hd k)) : ℕ) := by
  rw [finSigmaFinEquiv_apply, finProdFinEquiv_apply_val]
  simp [hd, Nat.mul_comm, Nat.add_comm]

/-- Transporting a `sigmaConcatVec` along a uniform-block dimension equality yields `concatVec`. -/
lemma castVec_sigmaConcatVec_eq_concatVec {n m : ℕ} {d : Fin n → ℕ}
    (hd : ∀ k, d k = m) (hsum : n * m = ∑ k : Fin n, d k)
    (v : (k : Fin n) → Fin (d k) → ℝ) :
    castVec hsum (sigmaConcatVec v) = concatVec (fun k ↦ castVec (hd k).symm (v k)) := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [castVec_apply, concatVec_apply, castVec_apply]
  have heq : (finProdFinEquiv (k, i)).cast hsum = finSigmaFinEquiv ⟨k, i.cast (hd k).symm⟩ := by
    apply Fin.ext
    simpa using (finSigmaFinEquiv_val_of_const hd k (i.cast (hd k).symm)).symm
  rw [heq, sigmaConcatVec_apply]

/-- Transporting a `concatVec` into a sigma-indexed sum space yields `sigmaConcatVec`. -/
lemma castVec_concatVec_eq_sigmaConcatVec {n m : ℕ} {d : Fin n → ℕ}
    (hd : ∀ k, d k = m) (hsum : ∑ k : Fin n, d k = n * m)
    (v : Fin n → Fin m → ℝ) :
    castVec hsum (concatVec v) = sigmaConcatVec (fun k ↦ castVec (hd k) (v k)) := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  rw [castVec_apply, sigmaConcatVec_apply, castVec_apply]
  have heq : (finSigmaFinEquiv ⟨k, i⟩).cast hsum = finProdFinEquiv (k, i.cast (hd k)) := by
    apply Fin.ext
    simpa using finSigmaFinEquiv_val_of_const hd k i
  rw [heq, concatVec_apply]

/-- Binary block-diagonal matrix `diag(A, B)` of shape `(n₁ + n₂) × (m₁ + m₂)`. -/
def blockDiag₂Matrix {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Matrix (Fin (n₁ + n₂)) (Fin (m₁ + m₂)) ℝ :=
  Matrix.of fun i j ↦
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ A i₁ j₁) (fun _ ↦ 0) j)
      (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ B i₂ j₂) j)
      i

@[simp, grind =]
lemma multidimAct_append (a : ℝ → ℝ) {m₁ m₂ : ℕ} (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    multidimAct a (Fin.append x₁ x₂) = Fin.append (multidimAct a x₁) (multidimAct a x₂) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp

/-- Action of `blockDiag₂Matrix A B` on `Fin.append x₁ x₂` equals
`Fin.append (A.mulVec x₁) (B.mulVec x₂)`. -/
@[simp, grind =]
theorem mulVec_blockDiag₂Matrix {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (blockDiag₂Matrix A B).mulVec (Fin.append x₁ x₂) =
      Fin.append (A.mulVec x₁) (B.mulVec x₂) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, blockDiag₂Matrix]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, blockDiag₂Matrix]

end HomogeneousAndBinaryBlocks

/-! ### Parallelization of Affine Layers -/

namespace AffineLayer

/-- Block-diagonal parallelization of an `n`-tuple of affine layers `L k`. -/
def parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → AffineLayer (inDim k) (outDim k)) :
    AffineLayer (∑ k : Fin n, inDim k) (∑ k : Fin n, outDim k) where
  weight := sigmaBlockDiagMatrix (fun k ↦ (L k).weight)
  bias := sigmaConcatVec (fun k ↦ (L k).bias)

/-- Evaluating `AffineLayer.parallelize L` on `sigmaConcatVec v` evaluates each layer blockwise. -/
@[simp]
theorem eval_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → AffineLayer (inDim k) (outDim k))
    (v : (k : Fin n) → Fin (inDim k) → ℝ) :
    (parallelize L).eval (sigmaConcatVec v) = sigmaConcatVec (fun k ↦ (L k).eval (v k)) := by
  rw [eval_def, parallelize, mulVec_sigmaBlockDiagMatrix, ← sigmaConcatVec_add]
  rfl

/-- Binary block-diagonal parallelization of two affine layers `L₁` and `L₂`. -/
def parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : AffineLayer m₁ n₁) (L₂ : AffineLayer m₂ n₂) :
    AffineLayer (m₁ + m₂) (n₁ + n₂) where
  weight := blockDiag₂Matrix L₁.weight L₂.weight
  bias := Fin.append L₁.bias L₂.bias

/-- Evaluating `L₁.parallel₂ L₂` on `Fin.append x₁ x₂` evaluates `L₁` and `L₂` on each block. -/
@[simp, grind =]
theorem eval_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : AffineLayer m₁ n₁) (L₂ : AffineLayer m₂ n₂)
    (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (L₁.parallel₂ L₂).eval (Fin.append x₁ x₂) = Fin.append (L₁.eval x₁) (L₂.eval x₂) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [eval_def, parallel₂]

end AffineLayer

/-! ### Chain-Level Parallelization -/

namespace ANNChain

/-- Recursive chain builder for `n`-fold synchronous parallelization over `r + 1` layers starting
at level `j`. -/
def parallelizeAux {n : ℕ} (Φ : Fin n → ANN) (j : ℕ) :
    (r : ℕ) →
      ANNChain (∑ k : Fin n, (Φ k).dimAt j) (∑ k : Fin n, (Φ k).dimAt (j + r + 1))
  | 0 =>
    single (AffineLayer.parallelize (fun k ↦ (Φ k).layerAt j))
  | r + 1 =>
    have h : j + (r + 1) + 1 = (j + 1) + r + 1 := by omega
    cons (AffineLayer.parallelize (fun k ↦ (Φ k).layerAt j))
      ((parallelizeAux Φ (j + 1) r).cast rfl (by simp [h]))

@[simp, grind =]
lemma length_parallelizeAux {n : ℕ} (Φ : Fin n → ANN) (j r : ℕ) :
    (parallelizeAux Φ j r).length = r + 1 := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp [parallelizeAux, ih]

lemma dimAt_parallelizeAux {n : ℕ} (Φ : Fin n → ANN) (j r i : ℕ) (hi : i ≤ r + 1) :
    (parallelizeAux Φ j r).dimAt i = ∑ k : Fin n, (Φ k).dimAt (j + i) := by
  induction r generalizing j i with
  | zero =>
    match i with
    | 0 => simp [parallelizeAux]
    | 1 => simp [parallelizeAux]
    | _ + 2 => omega
  | succ r ih =>
    cases i with
    | zero => simp [parallelizeAux]
    | succ i' =>
      simp only [parallelizeAux, dimAt_cons_succ, dimAt_cast]
      rw [ih (j + 1) i' (by omega)]
      congr 1; ext k; congr 1; omega

/-- Binary synchronous parallelization of two equal-length `ANNChain`s. -/
def parallel₂ : {m₁ n₁ m₂ n₂ : ℕ} → (c₁ : ANNChain m₁ n₁) → (c₂ : ANNChain m₂ n₂) →
    c₁.length = c₂.length → ANNChain (m₁ + m₂) (n₁ + n₂)
  | _, _, _, _, single L₁, single L₂, _ =>
    single (L₁.parallel₂ L₂)
  | _, _, _, _, cons h₁ t₁, cons h₂ t₂, hlen =>
    cons (h₁.parallel₂ h₂) (t₁.parallel₂ t₂ (Nat.succ.inj hlen))
  | _, _, _, _, single _, cons _ t₂, hlen =>
    False.elim (by have := t₂.one_le_length; simp at hlen; omega)
  | _, _, _, _, cons _ t₁, single _, hlen =>
    False.elim (by have := t₁.one_le_length; simp at hlen; omega)

@[simp, grind =]
lemma length_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : ANNChain m₁ n₁) (c₂ : ANNChain m₂ n₂)
    (h : c₁.length = c₂.length) :
    (c₁.parallel₂ c₂ h).length = c₁.length := by
  induction c₁ generalizing m₂ n₂ with
  | single L₁ =>
    cases c₂ with
    | single L₂ => rfl
    | cons _ t₂ => have := t₂.one_le_length; simp at h; omega
  | cons h₁ t₁ ih =>
    cases c₂ with
    | single _ => have := t₁.one_le_length; simp at h; omega
    | cons h₂ t₂ => simp [parallel₂, ih t₂ (Nat.succ.inj h)]

@[simp, grind =]
lemma dimAt_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : ANNChain m₁ n₁) (c₂ : ANNChain m₂ n₂)
    (h : c₁.length = c₂.length) (k : ℕ) :
    (c₁.parallel₂ c₂ h).dimAt k = c₁.dimAt k + c₂.dimAt k := by
  induction c₁ generalizing m₂ n₂ k with
  | single L₁ =>
    cases c₂ with
    | single L₂ =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
    | cons _ t₂ => have := t₂.one_le_length; simp at h; omega
  | cons h₁ t₁ ih =>
    cases c₂ with
    | single _ => have := t₁.one_le_length; simp at h; omega
    | cons h₂ t₂ =>
      cases k with
      | zero => rfl
      | succ k' => exact ih t₂ (Nat.succ.inj h) k'

/-- Realization of a binary parallelization acts independently on the two concatenated input
blocks. -/
@[simp, grind =]
theorem realize_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : ANNChain m₁ n₁) (c₂ : ANNChain m₂ n₂)
    (h : c₁.length = c₂.length) (a : ℝ → ℝ) (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (c₁.parallel₂ c₂ h).realize a (Fin.append x₁ x₂) =
      Fin.append (c₁.realize a x₁) (c₂.realize a x₂) := by
  induction c₁ generalizing m₂ n₂ with
  | single L₁ =>
    cases c₂ with
    | single L₂ => simp [parallel₂]
    | cons _ t₂ => have := t₂.one_le_length; simp at h; omega
  | cons h₁ t₁ ih =>
    cases c₂ with
    | single _ => have := t₁.one_le_length; simp at h; omega
    | cons h₂ t₂ =>
      simp [parallel₂, ih t₂ (Nat.succ.inj h)]

end ANNChain

/-! ### Bundled ANN Parallelization -/

namespace ANN

/-- Auxiliary layerwise realization of `r + 1` consecutive layers of `Φ` starting at index `j`. -/
private def realizeFrom (Φ : ANN) (a : ℝ → ℝ) (j : ℕ) :
    (r : ℕ) → (Fin (Φ.dimAt j) → ℝ) → (Fin (Φ.dimAt (j + r + 1)) → ℝ)
  | 0, x => (Φ.layerAt j).eval x
  | r + 1, x =>
    castVec (congrArg Φ.dimAt (by omega : j + (r + 1) + 1 = (j + 1) + r + 1))
      (realizeFrom Φ a (j + 1) r (multidimAct a ((Φ.layerAt j).eval x)))

private lemma realize_parallelizeAux {n : ℕ} (Φ : Fin n → ANN) (a : ℝ → ℝ) (j : ℕ) :
    ∀ (r : ℕ) (v : (k : Fin n) → Fin ((Φ k).dimAt j) → ℝ),
      (ANNChain.parallelizeAux Φ j r).realize a (sigmaConcatVec v) =
        sigmaConcatVec (fun k ↦ realizeFrom (Φ k) a j r (v k))
  | 0, v => by
    simp [ANNChain.parallelizeAux, realizeFrom]
  | r + 1, v => by
    have h : j + (r + 1) + 1 = (j + 1) + r + 1 := by omega
    simp only [ANNChain.parallelizeAux, ANNChain.realize_cons, ANNChain.realize_cast,
      castVec_rfl, AffineLayer.eval_parallelize, multidimAct_sigmaConcatVec]
    rw [realize_parallelizeAux Φ a (j + 1) r]
    ext idx
    obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    rw [castVec_apply]
    have hidx : (finSigmaFinEquiv ⟨k, i⟩).cast (by simp [h] :
        ∑ l : Fin n, (Φ l).dimAt (j + (r + 1) + 1) =
          ∑ l : Fin n, (Φ l).dimAt ((j + 1) + r + 1)) =
        finSigmaFinEquiv ⟨k, i.cast (congrArg (Φ k).dimAt h)⟩ := by
      apply Fin.ext
      simp only [Fin.val_cast, finSigmaFinEquiv_apply]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact congrArg (Φ _).dimAt h
    rw [hidx, sigmaConcatVec_apply, sigmaConcatVec_apply]
    rfl

private lemma dimAt_cons_mk_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (j : ℕ) :
    (ANN.mk m n (ANNChain.cons head tail)).dimAt (j + 1) = (ANN.mk k n tail).dimAt j := rfl

private lemma castVec_castVec_eq_self {m n : ℕ} (h₁ : m = n) (h₂ : n = m) (x : Fin m → ℝ) :
    castVec h₁ (castVec h₂ x) = x := by
  subst h₁
  rfl

private lemma realizeFrom_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) (j : ℕ) :
    ∀ (r : ℕ) (x : Fin ((ANN.mk m n (ANNChain.cons head tail)).dimAt (j + 1)) → ℝ),
      realizeFrom ⟨m, n, ANNChain.cons head tail⟩ a (j + 1) r x =
        castVec (by
            have h1 : j + 1 + r + 1 = (j + r + 1) + 1 := by omega
            rw [h1]
            exact dimAt_cons_mk_succ head tail (j + r + 1))
          (realizeFrom ⟨k, n, tail⟩ a j r (castVec (dimAt_cons_mk_succ head tail j).symm x))
  | 0, x => rfl
  | r + 1, x => by
    simp only [realizeFrom]
    have hx : multidimAct a (((ANN.mk m n (ANNChain.cons head tail)).layerAt (j + 1)).eval x) =
        castVec (dimAt_cons_mk_succ head tail (j + 1))
          (multidimAct a (((ANN.mk k n tail).layerAt j).eval
            (castVec (dimAt_cons_mk_succ head tail j).symm x))) := rfl
    rw [realizeFrom_cons_succ head tail a (j + 1) r, hx, castVec_castVec_eq_self, castVec_castVec]
    rfl

private lemma realizeFrom_zero_eq_realize (Φ : ANN) (a : ℝ → ℝ) (x : Fin (Φ.dimAt 0) → ℝ) :
    realizeFrom Φ a 0 (Φ.length - 1) x =
      castVec (by have := Φ.one_le_length; rw [Nat.zero_add, Nat.sub_add_cancel this, dimAt_length])
        (Φ.realize a (castVec Φ.dimAt_zero.symm x)) := by
  rcases Φ with ⟨m, n, c⟩
  induction c with
  | single L => rfl
  | cons head tail ih =>
    rename_i m' k' n'
    have hpos : 1 ≤ tail.length := tail.one_le_length
    have hsplit : (ANN.mk m' n' (ANNChain.cons head tail)).length - 1 =
        ((ANN.mk k' n' tail).length - 1) + 1 := by
      simp only [length_mk, ANNChain.length_cons]; omega
    have hcast : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂),
        realizeFrom ⟨m', n', ANNChain.cons head tail⟩ a 0 r₁ x =
          castVec (congrArg (fun r ↦ (ANN.mk m' n' (ANNChain.cons head tail)).dimAt (0 + r + 1)) hr)
            (realizeFrom ⟨m', n', ANNChain.cons head tail⟩ a 0 r₂ x) := by
      rintro r₁ _ rfl; rfl
    rw [hcast _ _ hsplit]
    simp only [realizeFrom]
    rw [realizeFrom_cons_succ head tail a 0 ((ANN.mk k' n' tail).length - 1), castVec_castVec,
      castVec_castVec, ih, castVec_castVec]
    rfl

/-- Synchronous `n`-fold parallelization `P_n(Φ₀, ..., Φ_{n-1})` of an `n`-tuple of networks
with prescribed depth `L` (exact when `1 ≤ L` and `∀ k, (Φ k).length = L`). -/
def parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → ANN) : ANN :=
  ANN.mk
    (∑ k : Fin n, (Φ k).inDim)
    (∑ k : Fin n, (Φ k).dimAt ((L - 1) + 1))
    ((ANNChain.parallelizeAux Φ 0 (L - 1)).cast (by simp) (by simp))

@[simp, grind =]
lemma inDim_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → ANN) :
    (parallelize L Φ).inDim = ∑ k : Fin n, (Φ k).inDim := rfl

lemma outDim_parallelize_raw {n : ℕ} (L : ℕ) (Φ : Fin n → ANN) :
    (parallelize L Φ).outDim = ∑ k : Fin n, (Φ k).dimAt ((L - 1) + 1) := rfl

/-- Output dimension of `ANN.parallelize L Φ` when every network has depth `L`. -/
theorem outDim_parallelize {n : ℕ} {L : ℕ} {Φ : Fin n → ANN} (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ).outDim = ∑ k : Fin n, (Φ k).outDim := by
  rw [outDim_parallelize_raw]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : 1 ≤ L := hL k ▸ (Φ k).one_le_length
  rw [Nat.sub_add_cancel h1, ← hL k, dimAt_length]

/-- Depth of `ANN.parallelize L Φ` for `1 ≤ L`. -/
theorem length_parallelize {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (Φ : Fin n → ANN) :
    (parallelize L Φ).length = L := by
  simp only [parallelize, length_mk, ANNChain.length_cast, ANNChain.length_parallelizeAux]
  omega

/-- Level-`i` dimension of `ANN.parallelize L Φ` for `1 ≤ L` and `i ≤ L`. -/
theorem dimAt_parallelize {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (Φ : Fin n → ANN)
    {i : ℕ} (hi : i ≤ L) :
    (parallelize L Φ).dimAt i = ∑ k : Fin n, (Φ k).dimAt i := by
  simp only [parallelize, dimAt_mk, ANNChain.dimAt_cast]
  have hi' : i ≤ (L - 1) + 1 := by omega
  simpa using ANNChain.dimAt_parallelizeAux Φ 0 (L - 1) i hi'

/-- Synchronous parallelization of a nonempty family of equal-length positive-dimension ANNs
has strictly positive dimensions. -/
theorem hasPosDims_parallelize {n : ℕ} (hn : 0 < n) {L : ℕ} {Φ : Fin n → ANN}
    (hL : ∀ k, (Φ k).length = L) (hpos : ∀ k, (Φ k).HasPosDims) :
    (parallelize L Φ).HasPosDims := by
  have k₀ : Fin n := ⟨0, hn⟩
  have hL1 : 1 ≤ L := hL k₀ ▸ (Φ k₀).one_le_length
  rw [hasPosDims_iff]
  intro i hi
  rw [length_parallelize hL1] at hi
  rw [dimAt_parallelize hL1 Φ hi]
  have hk₀ : 0 < (Φ k₀).dimAt i :=
    ((Φ k₀).hasPosDims_iff.mp (hpos k₀)) i (by rw [hL k₀]; exact hi)
  exact lt_of_lt_of_le hk₀
    (Finset.single_le_sum (f := fun k ↦ (Φ k).dimAt i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k₀))

/-- Realization of `ANN.parallelize L Φ` on a sigma-concatenated input vector evaluates each
constituent network `Φ k` independently on its block `v k`. -/
theorem realize_parallelize {n : ℕ} {L : ℕ} {Φ : Fin n → ANN}
    (hL : ∀ k, (Φ k).length = L) (a : ℝ → ℝ)
    (v : (k : Fin n) → Fin (Φ k).inDim → ℝ) :
    (parallelize L Φ).realize a (sigmaConcatVec v) =
      castVec (outDim_parallelize hL)
        (sigmaConcatVec (fun k ↦ (Φ k).realize a (v k))) := by
  have hout_sum : ∑ k : Fin n, (Φ k).dimAt ((L - 1) + 1) = ∑ k : Fin n, (Φ k).outDim := by
    rw [← outDim_parallelize_raw]; exact outDim_parallelize hL
  have hrhs : castVec (outDim_parallelize hL) (sigmaConcatVec (fun k ↦ (Φ k).realize a (v k))) =
      castVec hout_sum (sigmaConcatVec (fun k ↦ (Φ k).realize a (v k))) := rfl
  rw [hrhs]
  simp only [parallelize, realize_mk, ANNChain.realize_cast]
  have hv : castVec (by simp : ∑ k : Fin n, (Φ k).dimAt 0 = ∑ k : Fin n, (Φ k).inDim)
      (sigmaConcatVec v) = sigmaConcatVec (fun k ↦ castVec (Φ k).dimAt_zero (v k)) := by
    ext idx
    obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    rw [castVec_apply]
    have hidx : (finSigmaFinEquiv ⟨k, i⟩).cast
        (by simp : ∑ l : Fin n, (Φ l).dimAt 0 = ∑ l : Fin n, (Φ l).inDim) =
        finSigmaFinEquiv ⟨k, i.cast (Φ k).dimAt_zero⟩ := by
      apply Fin.ext
      simp only [Fin.val_cast, finSigmaFinEquiv_apply, dimAt_zero]
    rw [hidx, sigmaConcatVec_apply, sigmaConcatVec_apply, castVec_apply]
  rw [hv, realize_parallelizeAux]
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  have hout_all : ∀ l : Fin n, (Φ l).dimAt ((L - 1) + 1) = (Φ l).outDim := fun l ↦ by
    have hl : 1 ≤ L := hL l ▸ (Φ l).one_le_length
    rw [Nat.sub_add_cancel hl, ← hL l, dimAt_length]
  have houtk : (Φ k).dimAt ((L - 1) + 1) = (Φ k).outDim := hout_all k
  have hfrom : realizeFrom (Φ k) a 0 (L - 1) (castVec (Φ k).dimAt_zero (v k)) =
      castVec (by rw [Nat.zero_add, houtk]) ((Φ k).realize a (v k)) := by
    have hL' : L - 1 = (Φ k).length - 1 := by rw [← hL k]
    have hstep : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂),
        realizeFrom (Φ k) a 0 r₁ (castVec (Φ k).dimAt_zero (v k)) =
          castVec (congrArg (fun r ↦ (Φ k).dimAt (0 + r + 1)) hr)
            (realizeFrom (Φ k) a 0 r₂ (castVec (Φ k).dimAt_zero (v k))) := by
      rintro r₁ _ rfl; rfl
    rw [hstep (L - 1) ((Φ k).length - 1) hL', realizeFrom_zero_eq_realize,
      castVec_castVec_eq_self, castVec_castVec]
  rw [castVec_apply, castVec_apply]
  have hleft : (finSigmaFinEquiv ⟨k, i⟩).cast (by simp :
      ∑ l : Fin n, (Φ l).dimAt ((L - 1) + 1) = ∑ l : Fin n, (Φ l).dimAt (0 + (L - 1) + 1)) =
      finSigmaFinEquiv ⟨k, i.cast (by simp)⟩ := by
    apply Fin.ext; simp
  have hright : (finSigmaFinEquiv ⟨k, i⟩).cast hout_sum =
      finSigmaFinEquiv ⟨k, i.cast houtk⟩ := by
    apply Fin.ext
    simp only [Fin.val_cast, finSigmaFinEquiv_apply]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ hout_all (Fin.castLE k.isLt.le l)
  rw [hleft, hright, sigmaConcatVec_apply, sigmaConcatVec_apply, hfrom, castVec_apply]
  rfl

/-- Binary synchronous parallelization of two equal-length bundled ANNs `Φ₁` and `Φ₂`. -/
def parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) : ANN :=
  ⟨Φ₁.inDim + Φ₂.inDim, Φ₁.outDim + Φ₂.outDim, Φ₁.chain.parallel₂ Φ₂.chain h⟩

@[simp, grind =]
lemma inDim_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).inDim = Φ₁.inDim + Φ₂.inDim := rfl

@[simp, grind =]
lemma outDim_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).outDim = Φ₁.outDim + Φ₂.outDim := rfl

@[simp, grind =]
lemma length_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).length = Φ₁.length :=
  Φ₁.chain.length_parallel₂ Φ₂.chain h

@[simp, grind =]
lemma dimAt_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) (k : ℕ) :
    (Φ₁.parallel₂ Φ₂ h).dimAt k = Φ₁.dimAt k + Φ₂.dimAt k :=
  Φ₁.chain.dimAt_parallel₂ Φ₂.chain h k

/-- Binary parallelization of two equal-length positive-dimension ANNs has strictly positive
dimensions. -/
theorem hasPosDims_parallel₂ {Φ₁ Φ₂ : ANN} (h : Φ₁.length = Φ₂.length)
    (h₁ : Φ₁.HasPosDims) :
    (Φ₁.parallel₂ Φ₂ h).HasPosDims := by
  rw [hasPosDims_iff]
  intro k hk
  rw [length_parallel₂] at hk
  rw [dimAt_parallel₂]
  exact Nat.add_pos_left ((Φ₁.hasPosDims_iff.mp h₁) k hk) _

/-- Realization of `Φ₁.parallel₂ Φ₂ h` on `Fin.append x₁ x₂` equals
`Fin.append (Φ₁.realize a x₁) (Φ₂.realize a x₂)`. -/
@[simp, grind =]
theorem realize_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) (a : ℝ → ℝ)
    (x₁ : Fin Φ₁.inDim → ℝ) (x₂ : Fin Φ₂.inDim → ℝ) :
    (Φ₁.parallel₂ Φ₂ h).realize a (Fin.append x₁ x₂) =
      Fin.append (Φ₁.realize a x₁) (Φ₂.realize a x₂) :=
  Φ₁.chain.realize_parallel₂ Φ₂.chain h a x₁ x₂

/-- Synchronous `n`-fold parallelization of ANNs sharing common depth `L`, input dimension `m`,
and output dimension `p`, cast so that input dimension is `n * m` and output dimension is
`n * p`. -/
def parallelizeConstInOut {n : ℕ} (L m p : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p) : ANN :=
  ANN.mk (n * m) (n * p)
    ((parallelize L Φ).chain.cast
      (by simp [hin])
      (by rw [outDim_parallelize hL]; simp [hout]))

@[simp, grind =]
lemma inDim_parallelizeConstInOut {n : ℕ} (L m p : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p) :
    (parallelizeConstInOut L m p Φ hL hin hout).inDim = n * m := rfl

@[simp, grind =]
lemma outDim_parallelizeConstInOut {n : ℕ} (L m p : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p) :
    (parallelizeConstInOut L m p Φ hL hin hout).outDim = n * p := rfl

/-- Depth of `ANN.parallelizeConstInOut L m p Φ` for `1 ≤ L`. -/
theorem length_parallelizeConstInOut {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (m p : ℕ)
    (Φ : Fin n → ANN) (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p) :
    (parallelizeConstInOut L m p Φ hL hin hout).length = L := by
  simp only [parallelizeConstInOut, length_mk, ANNChain.length_cast]
  exact length_parallelize hpos Φ

/-- Level-`i` dimension of `ANN.parallelizeConstInOut L m p Φ` for `1 ≤ L` and `i ≤ L`. -/
theorem dimAt_parallelizeConstInOut {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (m p : ℕ)
    (Φ : Fin n → ANN) (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p)
    {i : ℕ} (hi : i ≤ L) :
    (parallelizeConstInOut L m p Φ hL hin hout).dimAt i = ∑ k : Fin n, (Φ k).dimAt i := by
  simp only [parallelizeConstInOut, dimAt_mk, ANNChain.dimAt_cast]
  exact dimAt_parallelize hpos Φ hi

/-- If every constituent network has the same width `d` at level `i ≤ L`, then
`ANN.parallelizeConstInOut L m p Φ` has width `n * d` at level `i`. -/
theorem dimAt_parallelizeConstInOut_of_eq {n : ℕ} {L : ℕ} (hpos : 1 ≤ L) (m p d : ℕ)
    (Φ : Fin n → ANN) (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p)
    {i : ℕ} (hi : i ≤ L) (hd : ∀ k, (Φ k).dimAt i = d) :
    (parallelizeConstInOut L m p Φ hL hin hout).dimAt i = n * d := by
  rw [dimAt_parallelizeConstInOut hpos m p Φ hL hin hout hi]
  simp [hd]

/-- Realization of `ANN.parallelizeConstInOut L m p Φ` on a uniform block vector `concatVec v`
evaluates each `Φ k` independently on block `v k`. -/
theorem realize_parallelizeConstInOut {n : ℕ} (L m p : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = m) (hout : ∀ k, (Φ k).outDim = p)
    (a : ℝ → ℝ) (v : Fin n → Fin m → ℝ) :
    (parallelizeConstInOut L m p Φ hL hin hout).realize a (concatVec v) =
      concatVec (fun k ↦ (Φ k).realizeAt a (hin k) (hout k) (v k)) := by
  simp only [parallelizeConstInOut, realize_mk, ANNChain.realize_cast]
  change castVec _ ((parallelize L Φ).realize a (castVec _ (concatVec v))) = _
  have hsum_in : (parallelize L Φ).inDim = n * m := by simp [hin]
  have hsum_out : n * p = ∑ k : Fin n, (Φ k).outDim := by simp [hout]
  have hvec : castVec hsum_in (concatVec v) = sigmaConcatVec (fun k ↦ castVec (hin k) (v k)) :=
    castVec_concatVec_eq_sigmaConcatVec hin (by simp [hin]) v
  rw [hvec, realize_parallelize hL, castVec_castVec]
  exact castVec_sigmaConcatVec_eq_concatVec hout hsum_out
    (fun k ↦ (Φ k).realize a (castVec (hin k) (v k)))

end ANN

end NeuralNetwork
