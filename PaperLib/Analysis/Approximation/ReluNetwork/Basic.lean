/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Metrizable.Basic

/-!
# Deep ReLU Neural Networks: Parameters, Evaluation, Row-Zeroing, and Compactness

Core infrastructure for deep feedforward ReLU neural networks (Schmidt-Hieber 2020; Petersen–
Voigtlaender 2018; Lee–Kwon–Chae 2022):

1. **Vector ReLU activation (`reluVec`)**: `z ↦ (Real.relu (z i - v i))_i`, continuity, and
   `1`-Lipschitz property.
2. **Normed parameter spaces & evaluation (`Params`, `FlatParams`, `layerEval`, `eval`)**:
   depth-`L`, width-profile `p` weights and shifts endowed via `Params.flattenEquiv` with
   `NormedAddCommGroup`, `NormedSpace ℝ`, `FiniteDimensional ℝ`, `ProperSpace`, and `maxEntryNorm`;
   forward evaluation, truncations (`initParams`, `tailParams`), continuity, measurability,
   `Matrix.maxRowL1Norm` Lipschitz bounds (`matrixOpNorm`, `evalLipschitz`), and box bounds.
3. **Sparsity, compactness, attainment, and row-zeroing (`totalSparsity`, `IsWeightBounded`,
   `networkClass`, `totalNetworkClass`, `totalParamsSet`)**: $\ell^0$ counts, Heine–Borel
   compactness, Weierstrass attainment, countable dense infima, Borel measurability of infimal
   losses, and row-zeroing (`exists_params_eq_eval_totalSparsity_le`).

## References

* J. Schmidt-Hieber, *Nonparametric regression using deep neural networks with ReLU activation
  function*, Ann. Statist. **48** (2020), no. 4, 1875–1897, DOI `10.1214/19-aos1875`.
* P. Petersen and F. Voigtlaender, *Optimal approximation of piecewise smooth functions using
  deep ReLU neural networks*, Neural Networks **108** (2018), 296–330,
  DOI `10.1016/j.neunet.2018.08.019`.
* Jeyong Lee, Hyeok Kyu Kwon, Minwoo Chae, *Rates of convergence for nonparametric estimation of
  singular distributions using generative adversarial networks*, arXiv:2202.02890 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped NNReal

namespace ReluNetwork

/-! ### 1. Dimension Transport and Block Matrix Primitives -/

section Helpers

/-- Transport a real vector across a provably equal `Fin` dimension. -/
@[expose] def castVec {m n : ℕ} (h : m = n) (v : Fin m → ℝ) : Fin n → ℝ := v ∘ Fin.cast h.symm

@[simp, grind =] theorem castVec_apply {m n : ℕ} (h : m = n) (v : Fin m → ℝ) (i : Fin n) :
    castVec h v i = v (Fin.cast h.symm i) := rfl
@[simp] theorem castVec_rfl {m : ℕ} (v : Fin m → ℝ) : castVec rfl v = v := rfl
theorem castVec_castVec {m n k : ℕ} (h₁ : m = n) (h₂ : n = k) (v : Fin m → ℝ) :
    castVec h₂ (castVec h₁ v) = castVec (h₁.trans h₂) v := rfl

/-- Transport a real matrix across provably equal `Fin` row and column dimensions. -/
@[expose] def castMatrix {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) : Matrix (Fin m₂) (Fin n₂) ℝ :=
  Matrix.of fun i k ↦ W (Fin.cast hm.symm i) (Fin.cast hn.symm k)

@[simp, grind =] theorem castMatrix_apply {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) (i : Fin m₂) (k : Fin n₂) :
    castMatrix hm hn W i k = W (Fin.cast hm.symm i) (Fin.cast hn.symm k) := rfl

theorem castMatrix_mulVec_castVec {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) (v : Fin n₁ → ℝ) :
    (castMatrix hm hn W).mulVec (castVec hn v) = castVec hm (W.mulVec v) := by
  ext i; simp only [Matrix.mulVec_apply_eq_sum, castMatrix_apply, castVec_apply]
  exact Fintype.sum_equiv (Fin.castOrderIso hn.symm).toEquiv _ _ fun _ ↦ rfl

theorem castMatrix_mulVec {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) (v : Fin n₂ → ℝ) :
    (castMatrix hm hn W).mulVec v = castVec hm (W.mulVec (castVec hn.symm v)) := by
  simpa [castVec_castVec, castVec_rfl] using castMatrix_mulVec_castVec hm hn W (castVec hn.symm v)

/-- Vertical stacking of two matrices with the same number of columns. -/
@[expose] def stackMatrix {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ :=
  Matrix.of (Fin.addCases (fun i k ↦ A i k) (fun i k ↦ B i k))

theorem stackMatrix_mulVec {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (v : Fin n → ℝ) :
    (stackMatrix A B).mulVec v = Fin.append (A.mulVec v) (B.mulVec v) := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
    simp [stackMatrix, Matrix.mulVec_apply_eq_sum]

@[simp, grind =] theorem stackMatrix_apply_left {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (i : Fin m₁) (k : Fin n) :
    stackMatrix A B (Fin.castAdd m₂ i) k = A i k := by simp [stackMatrix]
@[simp, grind =] theorem stackMatrix_apply_right {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (i : Fin m₂) (k : Fin n) :
    stackMatrix A B (Fin.natAdd m₁ i) k = B i k := by simp [stackMatrix]

/-- Horizontal concatenation of two matrices with the same number of rows. -/
@[expose] def rowConcatMatrix {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) : Matrix (Fin m) (Fin (n₁ + n₂)) ℝ :=
  Matrix.of (fun i ↦ Fin.addCases (A i) (B i))

theorem rowConcatMatrix_mulVec {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (u : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) :
    (rowConcatMatrix A B).mulVec (Fin.append u v) = A.mulVec u + B.mulVec v := by
  ext i; simp only [Pi.add_apply, Matrix.mulVec_apply_eq_sum, rowConcatMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by simp

@[simp, grind =] theorem rowConcatMatrix_apply_left {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (i : Fin m) (k : Fin n₁) :
    rowConcatMatrix A B i (Fin.castAdd n₂ k) = A i k := by simp [rowConcatMatrix]
@[simp, grind =] theorem rowConcatMatrix_apply_right {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (i : Fin m) (k : Fin n₂) :
    rowConcatMatrix A B i (Fin.natAdd n₁ k) = B i k := by simp [rowConcatMatrix]

/-- Block-diagonal matrix with blocks `A` and `B`. -/
@[expose] def blockDiagMatrix {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ :=
  Matrix.of (Fin.addCases (fun i ↦ Fin.addCases (A i) (fun _ ↦ 0))
    (fun i ↦ Fin.addCases (fun _ ↦ 0) (B i)))

theorem blockDiagMatrix_mulVec {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (u : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) :
    (blockDiagMatrix A B).mulVec (Fin.append u v) = Fin.append (A.mulVec u) (B.mulVec v) := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
    simp [blockDiagMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]

@[simp, grind =] theorem blockDiagMatrix_apply_castAdd_castAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₁) (k : Fin n₁) :
    blockDiagMatrix A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ k) = A i k := by simp [blockDiagMatrix]
@[simp, grind =] theorem blockDiagMatrix_apply_castAdd_natAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₁) (k : Fin n₂) :
    blockDiagMatrix A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ k) = 0 := by simp [blockDiagMatrix]
@[simp, grind =] theorem blockDiagMatrix_apply_natAdd_castAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₂) (k : Fin n₁) :
    blockDiagMatrix A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ k) = 0 := by simp [blockDiagMatrix]
@[simp, grind =] theorem blockDiagMatrix_apply_natAdd_natAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₂) (k : Fin n₂) :
    blockDiagMatrix A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ k) = B i k := by simp [blockDiagMatrix]

end Helpers

/-! ### 2. Vector ReLU Activation -/

section ReluVec

/-- Coordinatewise shifted ReLU activation `z ↦ (Real.relu (z i - v i))_i` on `Fin r → ℝ`. -/
@[expose] def reluVec {r : ℕ} (v z : Fin r → ℝ) : Fin r → ℝ := fun i ↦ Real.relu (z i - v i)

/-- Definitional expansion of `ReluNetwork.reluVec`. -/
theorem reluVec_def {r : ℕ} (v z : Fin r → ℝ) :
    reluVec v z = fun i ↦ Real.relu (z i - v i) := rfl
@[simp, grind =] theorem reluVec_apply {r : ℕ} (v z : Fin r → ℝ) (i : Fin r) :
    reluVec v z i = Real.relu (z i - v i) := rfl
/-- Evaluating `reluVec v` at `v` yields `0`. -/
@[simp, grind =] theorem reluVec_self {r : ℕ} (v : Fin r → ℝ) : reluVec v v = 0 := by ext; simp
/-- Every coordinate of `reluVec v z` is nonnegative. -/
theorem reluVec_nonneg {r : ℕ} (v z : Fin r → ℝ) (i : Fin r) :
    0 ≤ reluVec v z i := Real.relu_nonneg _
/-- Identity representation `reluVec 0 z - reluVec 0 (-z) = z`. -/
theorem reluVec_sub_reluVec_neg {r : ℕ} (z : Fin r → ℝ) : reluVec 0 z - reluVec 0 (-z) = z := by
  ext i; simp [Real.relu_sub_relu_neg]
/-- `reluVec` commutes with vector concatenation `Fin.append`. -/
theorem reluVec_append {r₁ r₂ : ℕ} (v₁ z₁ : Fin r₁ → ℝ) (v₂ z₂ : Fin r₂ → ℝ) :
    reluVec (Fin.append v₁ v₂) (Fin.append z₁ z₂) = Fin.append (reluVec v₁ z₁) (reluVec v₂ z₂) :=
  funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
theorem reluVec_castVec {m n : ℕ} (h : m = n) (v z : Fin m → ℝ) :
    reluVec (castVec h v) (castVec h z) = castVec h (reluVec v z) := rfl

/-- Coordinatewise Lipschitz bound
`|reluVec v₁ z₁ i - reluVec v₂ z₂ i| ≤ |z₁ i - z₂ i| + |v₁ i - v₂ i|`. -/
theorem abs_reluVec_sub_le {r : ℕ} (v₁ v₂ z₁ z₂ : Fin r → ℝ) (i : Fin r) :
    |reluVec v₁ z₁ i - reluVec v₂ z₂ i| ≤ |z₁ i - z₂ i| + |v₁ i - v₂ i| := by
  refine (Real.abs_relu_sub_relu_le _ _).trans ?_
  rw [show (z₁ i - v₁ i) - (z₂ i - v₂ i) = (z₁ i - z₂ i) + (v₂ i - v₁ i) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (v₂ i) (v₁ i)])

/-- Supremum-metric distance bound
`dist (reluVec v₁ z₁) (reluVec v₂ z₂) ≤ dist z₁ z₂ + dist v₁ v₂`. -/
theorem dist_reluVec_le {r : ℕ} (v₁ v₂ z₁ z₂ : Fin r → ℝ) :
    dist (reluVec v₁ z₁) (reluVec v₂ z₂) ≤ dist z₁ z₂ + dist v₁ v₂ := by
  refine (dist_pi_le_iff (add_nonneg dist_nonneg dist_nonneg)).mpr fun i ↦ ?_
  rw [Real.dist_eq]
  exact (abs_reluVec_sub_le v₁ v₂ z₁ z₂ i).trans <| add_le_add
    (by simpa [Real.dist_eq] using dist_le_pi_dist z₁ z₂ i)
    (by simpa [Real.dist_eq] using dist_le_pi_dist v₁ v₂ i)

/-- `reluVec v` is `1`-Lipschitz with respect to the supremum metric on `Fin r → ℝ`. -/
theorem lipschitzWith_reluVec {r : ℕ} (v : Fin r → ℝ) : LipschitzWith 1 (reluVec v) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by simpa using dist_reluVec_le v v z₁ z₂

/-- As a function of the shift vector `v`, `v ↦ reluVec v z` is `1`-Lipschitz on `Fin r → ℝ`. -/
theorem lipschitzWith_reluVec_shift {r : ℕ} (z : Fin r → ℝ) :
    LipschitzWith 1 (fun v ↦ reluVec v z) :=
  LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by simpa using dist_reluVec_le v₁ v₂ z z

/-- Joint continuity of `(v, z) ↦ reluVec v z`. -/
@[fun_prop] theorem continuous_reluVec_uncurry {r : ℕ} :
    Continuous (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ reluVec p.1 p.2) :=
  continuous_pi fun i ↦ Real.continuous_relu.comp
    (((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst))

/-- Continuity of `reluVec v` for fixed shift `v`. -/
@[fun_prop] theorem continuous_reluVec {r : ℕ} (v : Fin r → ℝ) : Continuous (reluVec v) :=
  (lipschitzWith_reluVec v).continuous

end ReluVec

/-! ### 3. Parameters, Layer Evaluation, and Network Evaluation -/

section ParametersAndEval

/-- Parameters of a depth-`L` feedforward ReLU neural network with layer width profile
`p : Fin (L + 2) → ℕ`. `L = 0` corresponds to a purely linear map `W₀ z`, while `L ≥ 1` gives
`W_L ∘ reluVec v_L ∘ W_{L-1} ∘ ... ∘ W_1 ∘ reluVec v_1 ∘ W_0`. -/
@[ext]
structure Params (L : ℕ) (p : Fin (L + 2) → ℕ) where
  /-- Layer weight matrices `W_j ∈ ℝ^{p_{j+1} × p_j}` for `j : Fin (L + 1)`. -/
  weights : (j : Fin (L + 1)) → Matrix (Fin (p j.succ)) (Fin (p j.castSucc)) ℝ
  /-- Hidden-layer shift vectors `v_{j+1} ∈ ℝ^{p_{j+1}}` for `j : Fin L`. -/
  shifts : (j : Fin L) → Fin (p j.succ.castSucc) → ℝ

/-- All-zero parameter tuple of depth `L` and architecture `p`. -/
@[expose] def zeroParams (L : ℕ) (p : Fin (L + 2) → ℕ) : Params L p where
  weights _ := 0
  shifts _ := 0

@[simp, grind =] theorem zeroParams_weights (L : ℕ) (p : Fin (L + 2) → ℕ) :
    (zeroParams L p).weights = 0 := rfl
@[simp, grind =] theorem zeroParams_shifts (L : ℕ) (p : Fin (L + 2) → ℕ) :
    (zeroParams L p).shifts = 0 := rfl

/-- Canonical `Inhabited` instance for `Params L p`, witnessed by `zeroParams L p`. -/
instance instInhabitedParams (L : ℕ) (p : Fin (L + 2) → ℕ) : Inhabited (Params L p) :=
  ⟨zeroParams L p⟩

/-- Flat Cartesian product of real arrays representing `Params L p` under the entrywise
supremum norm. -/
abbrev FlatParams (L : ℕ) (p : Fin (L + 2) → ℕ) : Type :=
  ((j : Fin (L + 1)) → Fin (p j.succ) → Fin (p j.castSucc) → ℝ) ×
    ((j : Fin L) → Fin (p j.succ.castSucc) → ℝ)

namespace Params

variable {L : ℕ} {p : Fin (L + 2) → ℕ}

/-- Entrywise additive commutative group structure on `Params L p`. -/
instance instAddCommGroup : AddCommGroup (Params L p) where
  zero := { weights := 0, shifts := 0 }
  add θ₁ θ₂ := { weights := θ₁.weights + θ₂.weights, shifts := θ₁.shifts + θ₂.shifts }
  neg θ := { weights := -θ.weights, shifts := -θ.shifts }
  sub θ₁ θ₂ := { weights := θ₁.weights - θ₂.weights, shifts := θ₁.shifts - θ₂.shifts }
  nsmul n θ := { weights := n • θ.weights, shifts := n • θ.shifts }
  zsmul z θ := { weights := z • θ.weights, shifts := z • θ.shifts }
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Entrywise real scalar module structure on `Params L p`. -/
instance instModule : Module ℝ (Params L p) where
  smul c θ := { weights := c • θ.weights, shifts := c • θ.shifts }
  one_smul _ := Params.ext (one_smul ℝ _) (one_smul ℝ _)
  mul_smul _ _ _ := Params.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Params.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Params.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Params.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Params.ext (zero_smul ℝ _) (zero_smul ℝ _)

/-- `zeroParams L p` coincides with `0 : Params L p`. -/
theorem zeroParams_eq_zero : zeroParams L p = (0 : Params L p) := rfl

@[simp, grind =] theorem zero_weights : (0 : Params L p).weights = 0 := rfl
@[simp, grind =] theorem zero_shifts : (0 : Params L p).shifts = 0 := rfl
@[simp, grind =] theorem add_weights (θ₁ θ₂ : Params L p) :
    (θ₁ + θ₂).weights = θ₁.weights + θ₂.weights := rfl
@[simp, grind =] theorem add_shifts (θ₁ θ₂ : Params L p) :
    (θ₁ + θ₂).shifts = θ₁.shifts + θ₂.shifts := rfl
@[simp, grind =] theorem neg_weights (θ : Params L p) : (-θ).weights = -θ.weights := rfl
@[simp, grind =] theorem neg_shifts (θ : Params L p) : (-θ).shifts = -θ.shifts := rfl
@[simp, grind =] theorem sub_weights (θ₁ θ₂ : Params L p) :
    (θ₁ - θ₂).weights = θ₁.weights - θ₂.weights := rfl
@[simp, grind =] theorem sub_shifts (θ₁ θ₂ : Params L p) :
    (θ₁ - θ₂).shifts = θ₁.shifts - θ₂.shifts := rfl
@[simp, grind =] theorem smul_weights (c : ℝ) (θ : Params L p) :
    (c • θ).weights = c • θ.weights := rfl
@[simp, grind =] theorem smul_shifts (c : ℝ) (θ : Params L p) :
    (c • θ).shifts = c • θ.shifts := rfl

variable (L p) in
/-- Linear equivalence flattening `Params L p` into the finite product space `FlatParams L p`. -/
@[expose] def flattenEquiv : Params L p ≃ₗ[ℝ] FlatParams L p where
  toFun θ := (fun j r c ↦ θ.weights j r c, fun j r ↦ θ.shifts j r)
  invFun q := { weights := fun j ↦ Matrix.of (q.1 j), shifts := q.2 }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv θ := by ext <;> rfl
  right_inv q := by rcases q with ⟨_, _⟩; rfl

@[simp, grind =] theorem flattenEquiv_apply_fst (θ : Params L p)
    (j : Fin (L + 1)) (r : Fin (p j.succ)) (c : Fin (p j.castSucc)) :
    (flattenEquiv L p θ).1 j r c = θ.weights j r c := rfl
@[simp, grind =] theorem flattenEquiv_apply_snd (θ : Params L p)
    (j : Fin L) (r : Fin (p j.succ.castSucc)) : (flattenEquiv L p θ).2 j r = θ.shifts j r := rfl
@[simp, grind =] theorem flattenEquiv_symm_apply_weights (q : FlatParams L p) (j : Fin (L + 1)) :
    ((flattenEquiv L p).symm q).weights j = Matrix.of (q.1 j) := rfl
@[simp, grind =] theorem flattenEquiv_symm_apply_shifts (q : FlatParams L p) (j : Fin L) :
    ((flattenEquiv L p).symm q).shifts j = q.2 j := rfl

/-- Induced supremum-normed additive commutative group structure on `Params L p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (Params L p) :=
  NormedAddCommGroup.induced (Params L p) (FlatParams L p)
    (flattenEquiv L p) (flattenEquiv L p).injective

/-- Induced real normed space structure on `Params L p`. -/
instance instNormedSpace : NormedSpace ℝ (Params L p) :=
  NormedSpace.induced ℝ (Params L p) (FlatParams L p) (flattenEquiv L p)

/-- Finite-dimensionality of `Params L p` over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (Params L p) :=
  FiniteDimensional.of_injective (flattenEquiv L p).toLinearMap (flattenEquiv L p).injective

/-- Heine–Borel properness of `Params L p`. -/
instance instProperSpace : ProperSpace (Params L p) := FiniteDimensional.proper ℝ (Params L p)

/-- The parameter norm `‖θ‖` coincides with the supremum norm of `flattenEquiv L p θ`. -/
theorem norm_eq_norm_flattenEquiv (θ : Params L p) : ‖θ‖ = ‖flattenEquiv L p θ‖ := rfl

/-- `flattenEquiv L p` is an isometry onto `FlatParams L p`. -/
theorem isometry_flattenEquiv (L : ℕ) (p : Fin (L + 2) → ℕ) : Isometry (flattenEquiv L p) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

variable (L p) in
/-- Linear isometric equivalence between `Params L p` and `FlatParams L p`. -/
@[expose] def flattenIsometryEquiv : Params L p ≃ₗᵢ[ℝ] FlatParams L p where
  __ := flattenEquiv L p
  norm_map' _ := rfl

@[simp, grind =] theorem flattenIsometryEquiv_apply (θ : Params L p) :
    flattenIsometryEquiv L p θ = flattenEquiv L p θ := rfl

/-- Entrywise maximum norm `max_{j, r, c} |W_j(r, c)| ∨ max_{j, r} |v_j(r)|` (with empty
suprema evaluating to `0`). -/
@[expose] def maxEntryNorm (θ : Params L p) : ℝ :=
  ((max
    (Finset.univ.sup fun j : Fin (L + 1) ↦ Finset.univ.sup fun r : Fin (p j.succ) ↦
      Finset.univ.sup fun c : Fin (p j.castSucc) ↦ ‖θ.weights j r c‖₊)
    (Finset.univ.sup fun j : Fin L ↦
      Finset.univ.sup fun r : Fin (p j.succ.castSucc) ↦ ‖θ.shifts j r‖₊) : ℝ≥0) : ℝ)

/-- `maxEntryNorm θ` equals the induced parameter norm `‖θ‖`. -/
theorem maxEntryNorm_eq_norm (θ : Params L p) : θ.maxEntryNorm = ‖θ‖ := by
  rw [norm_eq_norm_flattenEquiv, Prod.norm_def, Pi.norm_def, Pi.norm_def]
  simp only [maxEntryNorm, Pi.nnNorm_def, flattenEquiv_apply_fst, flattenEquiv_apply_snd,
    NNReal.coe_max]

/-- `maxEntryNorm θ` is always nonnegative. -/
theorem maxEntryNorm_nonneg (θ : Params L p) : 0 ≤ θ.maxEntryNorm := by
  rw [maxEntryNorm_eq_norm]; exact norm_nonneg θ

/-- The zero parameter tuple has `maxEntryNorm` equal to `0`. -/
@[simp, grind =] theorem maxEntryNorm_zero : (0 : Params L p).maxEntryNorm = 0 := by
  rw [maxEntryNorm_eq_norm, norm_zero]

/-- Every weight matrix entry is bounded in absolute value by `θ.maxEntryNorm`. -/
theorem abs_weights_le_maxEntryNorm (θ : Params L p)
    (j : Fin (L + 1)) (r : Fin (p j.succ)) (c : Fin (p j.castSucc)) :
    |θ.weights j r c| ≤ θ.maxEntryNorm := by
  rw [← Real.norm_eq_abs, ← coe_nnNorm, maxEntryNorm]
  exact NNReal.coe_le_coe.mpr <| le_max_of_le_left <| (Finset.le_sup (Finset.mem_univ c)).trans <|
    (Finset.le_sup (Finset.mem_univ r)).trans <| Finset.le_sup (f := fun j ↦ Finset.univ.sup
      fun r ↦ Finset.univ.sup fun c ↦ ‖θ.weights j r c‖₊) (Finset.mem_univ j)

/-- Every shift vector entry is bounded in absolute value by `θ.maxEntryNorm`. -/
theorem abs_shifts_le_maxEntryNorm (θ : Params L p) (j : Fin L) (r : Fin (p j.succ.castSucc)) :
    |θ.shifts j r| ≤ θ.maxEntryNorm := by
  rw [← Real.norm_eq_abs, ← coe_nnNorm, maxEntryNorm]
  exact NNReal.coe_le_coe.mpr <| le_max_of_le_right <| (Finset.le_sup (Finset.mem_univ r)).trans <|
    Finset.le_sup (f := fun j ↦ Finset.univ.sup fun r ↦ ‖θ.shifts j r‖₊) (Finset.mem_univ j)

/-- Characterization of `θ.maxEntryNorm ≤ B` for `0 ≤ B` by entrywise bounds. -/
theorem maxEntryNorm_le_iff (θ : Params L p) {B : ℝ} (hB : 0 ≤ B) :
    θ.maxEntryNorm ≤ B ↔ (∀ j r c, |θ.weights j r c| ≤ B) ∧ (∀ j r, |θ.shifts j r| ≤ B) := by
  refine ⟨fun h ↦ ⟨fun j r c ↦ (abs_weights_le_maxEntryNorm θ j r c).trans h,
    fun j r ↦ (abs_shifts_le_maxEntryNorm θ j r).trans h⟩, fun ⟨hw, hs⟩ ↦ ?_⟩
  lift B to ℝ≥0 using hB
  rw [maxEntryNorm, NNReal.coe_le_coe, max_le_iff]
  refine ⟨Finset.sup_le fun j _ ↦ Finset.sup_le fun r _ ↦ Finset.sup_le fun c _ ↦ ?_,
    Finset.sup_le fun j _ ↦ Finset.sup_le fun r _ ↦ ?_⟩ <;>
    [simpa [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hw j r c;
     simpa [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hs j r]

/-- Continuity of `maxEntryNorm` on `Params L p`. -/
@[fun_prop] theorem continuous_maxEntryNorm : Continuous (maxEntryNorm (L := L) (p := p)) := by
  simpa only [funext maxEntryNorm_eq_norm] using continuous_norm

end Params

/-- Forward pre-activation evaluation through layer `j : Fin (L + 1)`, defined by `Fin.induction`
on `j` (`0 ↦ W_0 z`, `j.succ ↦ W_{j+1} (reluVec v_{j+1} prev)`). -/
@[expose] def layerEval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin (L + 1)) (z : Fin (p 0) → ℝ) : Fin (p j.succ) → ℝ :=
  Fin.induction (motive := fun j : Fin (L + 1) ↦ (Fin (p 0) → ℝ) → (Fin (p j.succ) → ℝ))
    (fun z ↦ (θ.weights 0).mulVec z)
    (fun j prev z ↦ (θ.weights j.succ).mulVec (reluVec (θ.shifts j) (prev z))) j z

/-- Definitional equation for `ReluNetwork.layerEval`. -/
theorem layerEval_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin (L + 1)) (z : Fin (p 0) → ℝ) :
    layerEval θ j z = Fin.induction
      (motive := fun j : Fin (L + 1) ↦ (Fin (p 0) → ℝ) → (Fin (p j.succ) → ℝ))
      (fun z ↦ (θ.weights 0).mulVec z)
      (fun j prev z ↦ (θ.weights j.succ).mulVec (reluVec (θ.shifts j) (prev z))) j z := rfl

@[simp, grind =] theorem layerEval_zero {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (z : Fin (p 0) → ℝ) : layerEval θ 0 z = (θ.weights 0).mulVec z := by
  rw [layerEval_def]; exact congrFun (Fin.induction_zero _ _) z

@[simp, grind =] theorem layerEval_succ {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin L) (z : Fin (p 0) → ℝ) :
    layerEval θ j.succ z =
      (θ.weights j.succ).mulVec (reluVec (θ.shifts j) (layerEval θ j.castSucc z)) := by
  rw [layerEval_def]; exact (congrFun (Fin.induction_succ _ _ j) z).trans rfl

theorem layerEval_congr_idx {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    {j₁ j₂ : Fin (L + 1)} (hj : j₁ = j₂) (z : Fin (p 0) → ℝ) :
    layerEval θ j₁ z = castVec (by rw [hj]) (layerEval θ j₂ z) := by subst hj; rfl

/-- Full forward evaluation `eval θ : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)`. -/
@[expose] def eval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (z : Fin (p 0) → ℝ) :
    Fin (p (Fin.last (L + 1))) → ℝ := layerEval θ (Fin.last L) z

/-- Definitional equation for `ReluNetwork.eval`. -/
theorem eval_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (z : Fin (p 0) → ℝ) :
    eval θ z = layerEval θ (Fin.last L) z := rfl

/-- Evaluation of a `0`-hidden-layer network reduces to the single linear map `W₀ z`. -/
theorem eval_zero {p : Fin 2 → ℕ} (θ : Params 0 p) (z : Fin (p 0) → ℝ) :
    eval θ z = (θ.weights 0).mulVec z := (eval_def θ z).trans (layerEval_zero θ z)

@[simp, grind =] theorem eval_zeroParams (L : ℕ) (p : Fin (L + 2) → ℕ) (z : Fin (p 0) → ℝ) :
    eval (zeroParams L p) z = 0 := by
  suffices h : ∀ j : Fin (L + 1), layerEval (zeroParams L p) j z = 0 from h (Fin.last L)
  refine Fin.induction (by rw [layerEval_zero]; exact Matrix.zero_mulVec z) fun j ih ↦ ?_
  rw [layerEval_succ, ih]; exact Matrix.zero_mulVec _
@[simp, grind =] theorem eval_zero_param (L : ℕ) (p : Fin (L + 2) → ℕ) (z : Fin (p 0) → ℝ) :
    eval (0 : Params L p) z = 0 := eval_zeroParams L p z

/-- Prefix truncation removing the final output layer of a depth-`(L + 1)` parameter tuple. -/
@[expose] def initParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p) :
    Params L (fun j ↦ p j.castSucc) where
  weights j := θ.weights j.castSucc
  shifts j := θ.shifts j.castSucc

@[simp, grind =] theorem initParams_weights {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin (L + 1)) : (initParams θ).weights j = θ.weights j.castSucc := rfl
@[simp, grind =] theorem initParams_shifts {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin L) : (initParams θ).shifts j = θ.shifts j.castSucc := rfl
@[simp, grind =] theorem initParams_zero {L : ℕ} {p : Fin (L + 3) → ℕ} :
    initParams (0 : Params (L + 1) p) = 0 := rfl

private lemma layerEval_initParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin (L + 1)) (z : Fin (p 0) → ℝ) :
    layerEval (initParams θ) j z = layerEval θ j.castSucc z := by
  induction j using Fin.induction with
  | zero => exact (layerEval_zero (initParams θ) z).trans (layerEval_zero θ z).symm
  | succ j ih =>
    refine (layerEval_succ (initParams θ) j z).trans
      (Eq.trans ?_ (layerEval_succ θ j.castSucc z).symm)
    change (θ.weights j.castSucc.succ).mulVec
        (reluVec (θ.shifts j.castSucc) (layerEval (initParams θ) j.castSucc z)) =
      (θ.weights j.castSucc.succ).mulVec
        (reluVec (θ.shifts j.castSucc) (layerEval θ j.castSucc.castSucc z))
    rw [ih]

/-- Inductive step decomposition peeling off the final affine layer of a depth-`(L + 1)`
network. -/
theorem eval_succ {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p) (z : Fin (p 0) → ℝ) :
    eval θ z = (θ.weights (Fin.last (L + 1))).mulVec
      (reluVec (θ.shifts (Fin.last L)) (eval (initParams θ) z)) := by
  change layerEval θ (Fin.last L).succ z = _
  rw [layerEval_succ]; congr 2; exact (layerEval_initParams θ (Fin.last L) z).symm

/-- Suffix truncation removing the first linear+ReLU layer of a depth-`(L + 1)` parameter
tuple. -/
@[expose] def tailParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p) :
    Params L (fun j ↦ p j.succ) where
  weights j := θ.weights j.succ
  shifts j := θ.shifts j.succ

@[simp, grind =] theorem tailParams_weights {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin (L + 1)) : (tailParams θ).weights j = θ.weights j.succ := rfl
@[simp, grind =] theorem tailParams_shifts {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin L) : (tailParams θ).shifts j = θ.shifts j.succ := rfl
@[simp, grind =] theorem tailParams_zero {L : ℕ} {p : Fin (L + 3) → ℕ} :
    tailParams (0 : Params (L + 1) p) = 0 := rfl

private lemma layerEval_tailParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin (L + 1)) (z : Fin (p 0) → ℝ) :
    layerEval (tailParams θ) j (reluVec (θ.shifts 0) ((θ.weights 0).mulVec z)) =
      layerEval θ j.succ z := by
  induction j using Fin.induction with
  | zero => rw [layerEval_zero, layerEval_succ θ 0 z,
      show layerEval θ (0 : Fin (L + 1)).castSucc z = (θ.weights 0).mulVec z from
        layerEval_zero θ z]; rfl
  | succ j ih => rw [layerEval_succ, ih, layerEval_succ]; rfl

/-- Front-layer decomposition peeling off the first linear map and ReLU activation of a
depth-`(L + 1)` network. -/
theorem eval_tail {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p) (z : Fin (p 0) → ℝ) :
    eval θ z = eval (tailParams θ) (reluVec (θ.shifts 0) ((θ.weights 0).mulVec z)) := by
  rw [eval_def, eval_def]; exact (layerEval_tailParams θ (Fin.last L) z).symm

/-- Row `ℓ¹` operator norm (`ℓ^∞ → ℓ^∞` operator norm) `max_i ∑_k |W i k|` of a real matrix. -/
@[expose] def matrixOpNorm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin m ↦ ∑ k : Fin n, ‖W i k‖₊

/-- Definitional equation for `ReluNetwork.matrixOpNorm`. -/
theorem matrixOpNorm_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixOpNorm W = Finset.univ.sup fun i : Fin m ↦ ∑ k : Fin n, ‖W i k‖₊ := rfl

/-- `matrixOpNorm W` coerces to `Matrix.maxRowL1Norm W` from
`PaperLib.Analysis.Matrix.OperatorNormSchur`. -/
theorem matrixOpNorm_coe_eq_maxRowL1Norm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixOpNorm W : ℝ) = Matrix.maxRowL1Norm W := by
  refine le_antisymm ?_ ?_
  · rw [show (matrixOpNorm W : ℝ) ≤ Matrix.maxRowL1Norm W ↔
        matrixOpNorm W ≤ ⟨Matrix.maxRowL1Norm W, Matrix.maxRowL1Norm_nonneg W⟩ from Iff.rfl]
    refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_sum]
    change (∑ k : Fin n, (‖W i k‖₊ : ℝ)) ≤ Matrix.maxRowL1Norm W
    simpa [Matrix.rowL1Norm_def, Real.norm_eq_abs] using Matrix.rowL1Norm_le_maxRowL1Norm W i
  · rw [Matrix.maxRowL1Norm_le_iff]
    refine ⟨(matrixOpNorm W).val_nonneg, fun i ↦ ?_⟩
    have hsup : (∑ k : Fin n, ‖W i k‖₊) ≤ matrixOpNorm W :=
      Finset.le_sup (f := fun i' : Fin m ↦ ∑ k : Fin n, ‖W i' k‖₊) (Finset.mem_univ i)
    simpa [Matrix.rowL1Norm_def] using (NNReal.coe_le_coe.mpr hsup)

/-- Left multiplication by `W` is `Matrix.maxRowL1Norm W`-Lipschitz for the supremum metric. -/
theorem lipschitzWith_mulVec_maxRowL1Norm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    LipschitzWith ⟨Matrix.maxRowL1Norm W, Matrix.maxRowL1Norm_nonneg W⟩ W.mulVec := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
  exact Matrix.norm_mulVec_le_maxRowL1Norm_mul W (x - y)

/-- Left multiplication by `W` is `matrixOpNorm W`-Lipschitz for the supremum metric. -/
theorem lipschitzWith_mulVec {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    LipschitzWith (matrixOpNorm W) W.mulVec := by
  have heq : matrixOpNorm W = ⟨Matrix.maxRowL1Norm W, Matrix.maxRowL1Norm_nonneg W⟩ :=
    Nonneg.ext (matrixOpNorm_coe_eq_maxRowL1Norm W)
  simpa only [heq] using lipschitzWith_mulVec_maxRowL1Norm W

/-- Explicit product of layer `ℓ^∞ → ℓ^∞` operator norms bounding the Lipschitz constant of
`eval θ`. -/
@[expose] def evalLipschitz {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) : ℝ≥0 :=
  ∏ j : Fin (L + 1), matrixOpNorm (θ.weights j)

/-- Definitional equation for `ReluNetwork.evalLipschitz`. -/
theorem evalLipschitz_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    evalLipschitz θ = ∏ j : Fin (L + 1), matrixOpNorm (θ.weights j) := rfl

/-- `evalLipschitz θ` coerces to `∏ j, Matrix.maxRowL1Norm (θ.weights j)`. -/
theorem evalLipschitz_coe_eq_prod_maxRowL1Norm {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    (evalLipschitz θ : ℝ) = ∏ j : Fin (L + 1), Matrix.maxRowL1Norm (θ.weights j) := by
  simp [evalLipschitz_def, matrixOpNorm_coe_eq_maxRowL1Norm]

private lemma finset_Iic_succ_eq {n : ℕ} (j : Fin n) :
    Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
  ext a; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff]; omega

/-- Each prefix `layerEval θ j` is Lipschitz with constant equal to the prefix product of
`matrixOpNorm (θ.weights k)` over `k ≤ j`. -/
theorem lipschitzWith_layerEval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin (L + 1)) :
    LipschitzWith (∏ k ∈ Finset.Iic j, matrixOpNorm (θ.weights k)) (layerEval θ j) := by
  induction j using Fin.induction with
  | zero =>
    rw [show Finset.Iic (0 : Fin (L + 1)) = {0} by ext; simp, Finset.prod_singleton,
      show layerEval θ 0 = (θ.weights 0).mulVec from funext (layerEval_zero θ)]
    exact lipschitzWith_mulVec (θ.weights 0)
  | succ j ih =>
    rw [show layerEval θ j.succ =
        (θ.weights j.succ).mulVec ∘ (reluVec (θ.shifts j)) ∘ layerEval θ j.castSucc from
        funext (layerEval_succ θ j),
      show (∏ k ∈ Finset.Iic j.succ, matrixOpNorm (θ.weights k)) =
        matrixOpNorm (θ.weights j.succ) *
          (1 * ∏ k ∈ Finset.Iic j.castSucc, matrixOpNorm (θ.weights k)) by
        rw [one_mul, finset_Iic_succ_eq, Finset.prod_insert (by simp [Fin.le_def])]]
    exact (lipschitzWith_mulVec (θ.weights j.succ)).comp
      ((lipschitzWith_reluVec (θ.shifts j)).comp ih)

/-- `eval θ` is `evalLipschitz θ`-Lipschitz for the supremum metric on `Fin _ → ℝ`. -/
theorem lipschitzWith_eval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    LipschitzWith (evalLipschitz θ) (eval θ) := by
  have huniv : Finset.Iic (Fin.last L) = Finset.univ := by ext a; simp [Fin.le_last]
  rw [evalLipschitz_def, show eval θ = layerEval θ (Fin.last L) from funext (eval_def θ), ← huniv]
  exact lipschitzWith_layerEval θ (Fin.last L)

/-- Every ReLU network `eval θ` admits a global Lipschitz constant `K : ℝ≥0`. -/
theorem exists_lipschitzWith_eval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    ∃ K : ℝ≥0, LipschitzWith K (eval θ) := ⟨evalLipschitz θ, lipschitzWith_eval θ⟩

/-- Continuity of `layerEval θ j` on `Fin (p 0) → ℝ`. -/
@[fun_prop] theorem continuous_layerEval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin (L + 1)) : Continuous (layerEval θ j) := (lipschitzWith_layerEval θ j).continuous

/-- Continuity of ReLU deep neural network evaluation `eval θ`. -/
@[fun_prop] theorem continuous_eval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    Continuous (eval θ) := (lipschitzWith_eval θ).continuous
/-- Borel measurability of `eval θ` in the input vector. -/
@[fun_prop] theorem measurable_eval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    Measurable (eval θ) := (continuous_eval θ).measurable

private lemma continuous_weights_entry {L : ℕ} {p : Fin (L + 2) → ℕ}
    (j : Fin (L + 1)) (r : Fin (p j.succ)) (c : Fin (p j.castSucc)) :
    Continuous (fun θ : Params L p ↦ θ.weights j r c) :=
  (continuous_apply c).comp <| (continuous_apply r).comp <| (continuous_apply j).comp <|
    continuous_fst.comp (Params.isometry_flattenEquiv L p).continuous
private lemma continuous_shifts {L : ℕ} {p : Fin (L + 2) → ℕ} (j : Fin L) :
    Continuous (fun θ : Params L p ↦ θ.shifts j) :=
  (continuous_apply j).comp (continuous_snd.comp (Params.isometry_flattenEquiv L p).continuous)

/-- Prefix truncation `θ ↦ initParams θ` is continuous. -/
@[fun_prop] theorem continuous_initParams {L : ℕ} {p : Fin (L + 3) → ℕ} :
    Continuous (initParams (L := L) (p := p)) := by
  rw [(Params.isometry_flattenEquiv L _).isUniformInducing.isInducing.continuous_iff]
  exact (continuous_pi fun j : Fin (L + 1) ↦ continuous_pi fun r ↦ continuous_pi fun c ↦
      continuous_weights_entry j.castSucc r c).prodMk
    (continuous_pi fun j : Fin L ↦ continuous_pi fun r ↦
      (continuous_apply r).comp (continuous_shifts j.castSucc))

/-- Suffix truncation `θ ↦ tailParams θ` is continuous. -/
@[fun_prop] theorem continuous_tailParams {L : ℕ} {p : Fin (L + 3) → ℕ} :
    Continuous (tailParams (L := L) (p := p)) := by
  rw [(Params.isometry_flattenEquiv L _).isUniformInducing.isInducing.continuous_iff]
  exact (continuous_pi fun j : Fin (L + 1) ↦ continuous_pi fun r ↦ continuous_pi fun c ↦
      continuous_weights_entry j.succ r c).prodMk
    (continuous_pi fun j : Fin L ↦ continuous_pi fun r ↦
      (continuous_apply r).comp (continuous_shifts j.succ))

private lemma continuous_layerEval_uncurry {L : ℕ} {p : Fin (L + 2) → ℕ} (j : Fin (L + 1)) :
    Continuous (fun q : Params L p × (Fin (p 0) → ℝ) ↦ layerEval q.1 j q.2) := by
  induction j using Fin.induction with
  | zero =>
    refine continuous_pi fun r ↦ ?_
    simp only [layerEval_zero, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun c _ ↦
      ((continuous_weights_entry 0 r c).comp continuous_fst).mul
        ((continuous_apply c).comp continuous_snd)
  | succ j ih =>
    have hact := continuous_reluVec_uncurry.comp
      (((continuous_shifts j).comp continuous_fst).prodMk ih)
    refine continuous_pi fun r ↦ ?_
    simp only [layerEval_succ, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun c _ ↦
      ((continuous_weights_entry j.succ r c).comp continuous_fst).mul
        ((continuous_apply c).comp hact)

/-- Joint continuity of `(θ, z) ↦ eval θ z` in parameters and inputs. -/
theorem continuous_eval_uncurry {L : ℕ} {p : Fin (L + 2) → ℕ} :
    Continuous (fun q : Params L p × (Fin (p 0) → ℝ) ↦ eval q.1 q.2) :=
  continuous_layerEval_uncurry (Fin.last L)

/-- For every fixed input `z`, parameter evaluation `θ ↦ eval θ z` is continuous. -/
@[fun_prop] theorem continuous_eval_param {L : ℕ} {p : Fin (L + 2) → ℕ} (z : Fin (p 0) → ℝ) :
    Continuous (fun θ : Params L p ↦ eval θ z) :=
  continuous_eval_uncurry.comp (continuous_id.prodMk continuous_const)

/-- Recursive layer-wise pointwise magnitude bound for networks with weight bound `B` on an
input box `∀ k, |z k| ≤ R`. -/
@[expose] def layerBoxBound (L : ℕ) (p : Fin (L + 2) → ℕ) (B R : ℝ) (j : Fin (L + 1)) : ℝ :=
  Fin.induction (motive := fun _ : Fin (L + 1) ↦ ℝ) ((p 0 : ℝ) * B * R)
    (fun j prev ↦ (p j.succ.castSucc : ℝ) * B * (prev + B)) j

/-- Definitional equation for `ReluNetwork.layerBoxBound`. -/
theorem layerBoxBound_def (L : ℕ) (p : Fin (L + 2) → ℕ) (B R : ℝ) (j : Fin (L + 1)) :
    layerBoxBound L p B R j = Fin.induction (motive := fun _ : Fin (L + 1) ↦ ℝ)
      ((p 0 : ℝ) * B * R) (fun j prev ↦ (p j.succ.castSucc : ℝ) * B * (prev + B)) j := rfl
@[simp, grind =] theorem layerBoxBound_zero (L : ℕ) (p : Fin (L + 2) → ℕ) (B R : ℝ) :
    layerBoxBound L p B R 0 = (p 0 : ℝ) * B * R := by
  rw [layerBoxBound_def]; exact Fin.induction_zero _ _
@[simp, grind =] theorem layerBoxBound_succ (L : ℕ) (p : Fin (L + 2) → ℕ) (B R : ℝ) (j : Fin L) :
    layerBoxBound L p B R j.succ =
      (p j.succ.castSucc : ℝ) * B * (layerBoxBound L p B R j.castSucc + B) := by
  rw [layerBoxBound_def]; exact (Fin.induction_succ _ _ j).trans rfl

private lemma abs_mulVec_le_of_entry_bound {m n : ℕ} {W : Matrix (Fin m) (Fin n) ℝ}
    {v : Fin n → ℝ} {B _M : ℝ} (hB : 0 ≤ B) (_hM : 0 ≤ _M)
    (hW : ∀ i k, |W i k| ≤ B) (hv : ∀ k, |v k| ≤ _M) (i : Fin m) :
    |W.mulVec v i| ≤ (n : ℝ) * B * _M := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
  rw [abs_mul]; exact mul_le_mul (hW i k) (hv k) (abs_nonneg _) hB

end ParametersAndEval

/-! ### 4. Sparsity, Weight Bounds, and Function Classes -/

section SparsityAndClasses

/-- Number of nonzero entries `|W|₀` of a real matrix `W`. -/
@[expose] def matrixSparsity {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  ({idx : Fin m × Fin n | W idx.1 idx.2 ≠ 0}).ncard

/-- Definitional equation for `ReluNetwork.matrixSparsity`. -/
theorem matrixSparsity_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity W = ({idx : Fin m × Fin n | W idx.1 idx.2 ≠ 0}).ncard := rfl

/-- Number of nonzero entries `|v|₀` of a real vector `v`. -/
@[expose] def vecSparsity {r : ℕ} (v : Fin r → ℝ) : ℕ := ({i : Fin r | v i ≠ 0}).ncard

/-- Definitional equation for `ReluNetwork.vecSparsity`. -/
theorem vecSparsity_def {r : ℕ} (v : Fin r → ℝ) :
    vecSparsity v = ({i : Fin r | v i ≠ 0}).ncard := rfl

@[simp, grind =] theorem matrixSparsity_zero (m n : ℕ) :
    matrixSparsity (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [matrixSparsity_def]
@[simp, grind =] theorem vecSparsity_zero (r : ℕ) :
    vecSparsity (0 : Fin r → ℝ) = 0 := by simp [vecSparsity_def]
@[simp, grind =] theorem matrixSparsity_neg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity (-W) = matrixSparsity W := by simp [matrixSparsity_def]
@[simp, grind =] theorem vecSparsity_neg {r : ℕ} (v : Fin r → ℝ) :
    vecSparsity (-v) = vecSparsity v := by simp [vecSparsity_def]

/-- Row-sum decomposition `matrixSparsity W = ∑ i, vecSparsity (W i)`. -/
theorem matrixSparsity_eq_sum_rows {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity W = ∑ i : Fin m, vecSparsity (W i) := by
  classical
  have hfin : matrixSparsity W = (Finset.univ.filter fun p : Fin m × Fin n ↦ W p.1 p.2 ≠ 0).card :=
    by rw [matrixSparsity_def, ← Set.ncard_coe_finset]; congr 1; ext ⟨i, k⟩; simp
  have hrow (i : Fin m) : vecSparsity (W i) = (Finset.univ.filter fun k : Fin n ↦ W i k ≠ 0).card :=
    by rw [vecSparsity_def, ← Set.ncard_coe_finset]; congr 1; ext k; simp
  rw [hfin]; simp_rw [hrow, ← Finset.card_sigma]
  exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun _ hp ↦ by simpa using hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) fun q hq ↦ ⟨(q.1, q.2), by simpa using hq, rfl⟩

/-- Upper bound `matrixSparsity W ≤ m * n`. -/
theorem matrixSparsity_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity W ≤ m * n := by
  rw [matrixSparsity_def]; exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)

/-- Upper bound `vecSparsity v ≤ r`. -/
theorem vecSparsity_le {r : ℕ} (v : Fin r → ℝ) : vecSparsity v ≤ r := by
  rw [vecSparsity_def]; exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)

/-- Vector sparsity splits additively under `Fin.append`. -/
theorem vecSparsity_append {r₁ r₂ : ℕ} (u : Fin r₁ → ℝ) (v : Fin r₂ → ℝ) :
    vecSparsity (Fin.append u v) = vecSparsity u + vecSparsity v := by
  have h {n} (w : Fin n → ℝ) : vecSparsity w = ∑ i : Fin n, if w i ≠ 0 then 1 else 0 := by
    classical
    rw [vecSparsity_def, show {i | w i ≠ 0} = ↑(Finset.univ.filter fun i ↦ w i ≠ 0) by ext; simp,
      Set.ncard_coe_finset, Finset.card_filter]
  rw [h, h, h, Fin.sum_univ_add]; simp

theorem matrixSparsity_castMatrix {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) : matrixSparsity (castMatrix hm hn W) = matrixSparsity W := by
  subst hm hn; rfl

theorem vecSparsity_castVec {m n : ℕ} (h : m = n) (v : Fin m → ℝ) :
    vecSparsity (castVec h v) = vecSparsity v := by subst h; rfl

theorem matrixSparsity_smul_le {m n : ℕ} (c : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity (c • W) ≤ matrixSparsity W :=
  Set.ncard_le_ncard fun _ hik ↦ (mul_ne_zero_iff.mp hik).2

theorem matrixSparsity_stackMatrix {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) :
    matrixSparsity (stackMatrix A B) = matrixSparsity A + matrixSparsity B := by
  simp_rw [matrixSparsity_eq_sum_rows, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [show (stackMatrix A B) (Fin.castAdd m₂ i) = A i by ext k; simp]
  · rw [show (stackMatrix A B) (Fin.natAdd m₁ i) = B i by ext k; simp]

theorem matrixSparsity_rowConcatMatrix {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) :
    matrixSparsity (rowConcatMatrix A B) = matrixSparsity A + matrixSparsity B := by
  simp_rw [matrixSparsity_eq_sum_rows, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (rowConcatMatrix A B) i = Fin.append (A i) (B i) from
    funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)), vecSparsity_append]

theorem matrixSparsity_blockDiagMatrix {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    matrixSparsity (blockDiagMatrix A B) = matrixSparsity A + matrixSparsity B := by
  simp_rw [matrixSparsity_eq_sum_rows, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [show (blockDiagMatrix A B) (Fin.castAdd m₂ i) = Fin.append (A i) 0 from
      funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)), vecSparsity_append]; simp
  · rw [show (blockDiagMatrix A B) (Fin.natAdd m₁ i) = Fin.append 0 (B i) from
      funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)), vecSparsity_append]; simp

theorem matrixSparsity_one (m : ℕ) : matrixSparsity (1 : Matrix (Fin m) (Fin m) ℝ) = m := by
  rw [matrixSparsity_eq_sum_rows]
  have hrow (i : Fin m) : vecSparsity ((1 : Matrix (Fin m) (Fin m) ℝ) i) = 1 := by
    rw [vecSparsity_def, show {k : Fin m | (1 : Matrix (Fin m) (Fin m) ℝ) i k ≠ 0} = {i} by
      ext k; simp [Matrix.one_apply, eq_comm], Set.ncard_singleton]
  simp [hrow]

/-- Hidden-layer sparsity `∑_{j=1}^L (|W_j|₀ + |v_j|₀)`, excluding the input weight matrix `W₀`.
Matches Lee–Kwon–Chae (2022) and Schmidt-Hieber (2020) Eq. (3). -/
@[expose] def hiddenSparsity {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) : ℕ :=
  ∑ j : Fin L, (matrixSparsity (θ.weights j.succ) + vecSparsity (θ.shifts j))

/-- Definitional equation for `ReluNetwork.hiddenSparsity`. -/
theorem hiddenSparsity_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    hiddenSparsity θ =
      ∑ j : Fin L, (matrixSparsity (θ.weights j.succ) + vecSparsity (θ.shifts j)) := rfl

@[simp, grind =] theorem hiddenSparsity_zeroParams (L : ℕ) (p : Fin (L + 2) → ℕ) :
    hiddenSparsity (zeroParams L p) = 0 := by simp [hiddenSparsity_def]
@[simp, grind =] theorem hiddenSparsity_zero {p : Fin 2 → ℕ} (θ : Params 0 p) :
    hiddenSparsity θ = 0 := by simp [hiddenSparsity_def]

/-- Total parameter sparsity `|W₀|₀ + hiddenSparsity θ` across all weight matrices and shifts. -/
@[expose] def totalSparsity {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) : ℕ :=
  matrixSparsity (θ.weights 0) + hiddenSparsity θ

/-- Definitional equation for `ReluNetwork.totalSparsity`. -/
theorem totalSparsity_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    totalSparsity θ = matrixSparsity (θ.weights 0) + hiddenSparsity θ := rfl

/-- Sum decomposition `totalSparsity θ = ∑ j, |W_j|₀ + ∑ j, |v_j|₀`. -/
theorem totalSparsity_eq_sum {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    totalSparsity θ = (∑ j : Fin (L + 1), matrixSparsity (θ.weights j)) +
      ∑ j : Fin L, vecSparsity (θ.shifts j) := by
  rw [totalSparsity_def, hiddenSparsity_def, Fin.sum_univ_succ, Finset.sum_add_distrib]; ring

@[simp, grind =] theorem totalSparsity_zeroParams (L : ℕ) (p : Fin (L + 2) → ℕ) :
    totalSparsity (zeroParams L p) = 0 := by
  rw [totalSparsity_def, hiddenSparsity_zeroParams, zeroParams_weights, add_zero]
  exact matrixSparsity_zero _ _
@[simp, grind =] theorem totalSparsity_zero (L : ℕ) (p : Fin (L + 2) → ℕ) :
    totalSparsity (0 : Params L p) = 0 := totalSparsity_zeroParams L p

/-- `hiddenSparsity θ ≤ totalSparsity θ`. -/
theorem hiddenSparsity_le_totalSparsity {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    hiddenSparsity θ ≤ totalSparsity θ := Nat.le_add_left _ _

/-- Monotonicity of `totalSparsity` under entrywise support inclusion. -/
theorem totalSparsity_le_of_entrywise {L : ℕ} {p : Fin (L + 2) → ℕ} (θ₁ θ₂ : Params L p)
    (hw : ∀ j i k, θ₁.weights j i k ≠ 0 → θ₂.weights j i k ≠ 0)
    (hs : ∀ j i, θ₁.shifts j i ≠ 0 → θ₂.shifts j i ≠ 0) :
    totalSparsity θ₁ ≤ totalSparsity θ₂ := by
  simp_rw [totalSparsity_eq_sum]
  exact Nat.add_le_add (Finset.sum_le_sum fun j _ ↦ Set.ncard_le_ncard fun ⟨i, k⟩ h ↦ hw j i k h)
    (Finset.sum_le_sum fun j _ ↦ Set.ncard_le_ncard fun i h ↦ hs j i h)

/-- Entrywise `ℓ^∞` bound on all weights and shifts of `θ`: every entry of `W_j` and `v_j` has
absolute value at most `B`. -/
@[expose] def IsWeightBounded {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (B : ℝ) : Prop :=
  (∀ j i k, |θ.weights j i k| ≤ B) ∧ (∀ j i, |θ.shifts j i| ≤ B)

/-- Unfolding lemma for `ReluNetwork.IsWeightBounded`. -/
theorem isWeightBounded_iff {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (B : ℝ) :
    IsWeightBounded θ B ↔ (∀ j i k, |θ.weights j i k| ≤ B) ∧ (∀ j i, |θ.shifts j i| ≤ B) :=
  Iff.rfl

/-- `IsWeightBounded` is monotone in `B`. -/
theorem IsWeightBounded.mono {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p} {B₁ B₂ : ℝ}
    (hθ : IsWeightBounded θ B₁) (hB : B₁ ≤ B₂) : IsWeightBounded θ B₂ :=
  ⟨fun j i k ↦ (hθ.1 j i k).trans hB, fun j i ↦ (hθ.2 j i).trans hB⟩

/-- Zero parameters are weight-bounded for every `B ≥ 0`. -/
theorem isWeightBounded_zeroParams {L : ℕ} {p : Fin (L + 2) → ℕ} {B : ℝ} (hB : 0 ≤ B) :
    IsWeightBounded (zeroParams L p) B :=
  ⟨fun _ _ _ ↦ by simpa using hB, fun _ _ ↦ by simpa using hB⟩

/-- For `B ≥ 0`, `θ.maxEntryNorm ≤ B` is equivalent to `IsWeightBounded θ B`. -/
theorem Params.maxEntryNorm_le_iff_isWeightBounded {L : ℕ} {p : Fin (L + 2) → ℕ}
    (θ : Params L p) {B : ℝ} (hB : 0 ≤ B) : θ.maxEntryNorm ≤ B ↔ IsWeightBounded θ B :=
  (θ.maxEntryNorm_le_iff hB).trans (isWeightBounded_iff θ B).symm

/-- For `B ≥ 0`, `‖θ‖ ≤ B` is equivalent to `IsWeightBounded θ B`. -/
theorem Params.norm_le_iff_isWeightBounded {L : ℕ} {p : Fin (L + 2) → ℕ}
    (θ : Params L p) {B : ℝ} (hB : 0 ≤ B) : ‖θ‖ ≤ B ↔ IsWeightBounded θ B := by
  rw [← θ.maxEntryNorm_eq_norm]; exact θ.maxEntryNorm_le_iff_isWeightBounded hB

private lemma layerBoxBound_nonneg (L : ℕ) (p : Fin (L + 2) → ℕ) {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (j : Fin (L + 1)) : 0 ≤ layerBoxBound L p B R j := by
  induction j using Fin.induction with
  | zero => rw [layerBoxBound_zero]; positivity
  | succ _ ih => rw [layerBoxBound_succ]; exact mul_nonneg (by positivity) (add_nonneg ih hB)

/-- Layerwise box magnitude bound `|layerEval θ j z i| ≤ layerBoxBound L p B R j` when
`IsWeightBounded θ B` (`0 ≤ B`) and `∀ k, |z k| ≤ R` (`0 ≤ R`). -/
theorem abs_layerEval_le {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hθ : IsWeightBounded θ B) {z : Fin (p 0) → ℝ}
    (hz : ∀ k, |z k| ≤ R) (j : Fin (L + 1)) (i : Fin (p j.succ)) :
    |layerEval θ j z i| ≤ layerBoxBound L p B R j := by
  induction j using Fin.induction with
  | zero => rw [layerEval_zero, layerBoxBound_zero]
            exact abs_mulVec_le_of_entry_bound hB hR (hθ.1 0) hz i
  | succ j ih =>
    rw [layerEval_succ, layerBoxBound_succ]
    refine abs_mulVec_le_of_entry_bound hB
      (add_nonneg (layerBoxBound_nonneg L p hB hR j.castSucc) hB) (hθ.1 j.succ) (fun k ↦ ?_) i
    rw [reluVec_apply, abs_of_nonneg (Real.relu_nonneg _)]
    exact (Real.relu_le_abs _).trans ((abs_sub _ _).trans (add_le_add (ih k) (hθ.2 j k)))

/-- Closed-form uniform box bound `|eval θ z i| ≤ (R + L * B) * ∏ j, max (p j.castSucc * B) 1`
valid for every architecture `p`, every `B ≥ 0`, and every `R ≥ 0`. -/
theorem abs_eval_le {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hθ : IsWeightBounded θ B) {z : Fin (p 0) → ℝ}
    (hz : ∀ k, |z k| ≤ R) (i : Fin (p (Fin.last (L + 1)))) :
    |eval θ z i| ≤ (R + (L : ℝ) * B) * ∏ j : Fin (L + 1), max ((p j.castSucc : ℝ) * B) 1 := by
  have hbound : ∀ j : Fin (L + 1), layerBoxBound L p B R j ≤
      (R + (j.val : ℝ) * B) * ∏ k ∈ Finset.Iic j, max ((p k.castSucc : ℝ) * B) 1 := by
    intro j; induction j using Fin.induction with
    | zero =>
      rw [layerBoxBound_zero, show Finset.Iic (0 : Fin (L + 1)) = {0} by ext; simp,
        Finset.prod_singleton, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, mul_comm R]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR
    | succ j ih =>
      rw [layerBoxBound_succ]
      set P := ∏ k ∈ Finset.Iic j.castSucc, max ((p k.castSucc : ℝ) * B) 1
      have hBP : B ≤ B * P := le_mul_of_one_le_right hB <|
        Finset.prod_induction (f := fun k : Fin (L + 1) ↦ max ((p k.castSucc : ℝ) * B) 1)
          (fun x ↦ 1 ≤ x)
          (fun _ _ ha hb ↦ ha.trans (le_mul_of_one_le_right (zero_le_one.trans ha) hb))
          le_rfl fun _ _ ↦ le_max_right _ _
      have hadd : layerBoxBound L p B R j.castSucc + B ≤ (R + (j.succ.val : ℝ) * B) * P := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        rw [show (j.castSucc.val : ℝ) = (j.val : ℝ) by simp] at ih; linarith
      rw [finset_Iic_succ_eq, Finset.prod_insert (by simp [Fin.le_def])]
      exact (mul_le_mul (le_max_left _ _) hadd
        (add_nonneg (layerBoxBound_nonneg L p hB hR j.castSucc) hB)
        (le_trans zero_le_one (le_max_right _ _))).trans_eq (by ring)
  have huniv : Finset.Iic (Fin.last L) = Finset.univ := by ext a; simp [Fin.le_last]
  rw [eval_def]
  simpa [huniv] using (abs_layerEval_le hB hR hθ hz (Fin.last L) i).trans (hbound (Fin.last L))

/-- Simplified box bound for `B = 1` and positive layer widths `0 < p j.castSucc`. -/
theorem abs_eval_le_of_isWeightBounded_one {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p}
    {R : ℝ} (hR : 0 ≤ R) (hθ : IsWeightBounded θ 1) (hp : ∀ j : Fin (L + 1), 0 < p j.castSucc)
    {z : Fin (p 0) → ℝ} (hz : ∀ k, |z k| ≤ R) (i : Fin (p (Fin.last (L + 1)))) :
    |eval θ z i| ≤ (R + (L : ℝ)) * ∏ j : Fin (L + 1), (p j.castSucc : ℝ) := by
  have h := abs_eval_le zero_le_one hR hθ hz i
  have hprod (j : Fin (L + 1)) : max ((p j.castSucc : ℝ) * 1) 1 = (p j.castSucc : ℝ) := by
    rw [mul_one, max_eq_left]; exact_mod_cast hp j
  simp only [mul_one] at h hprod; simpa [hprod] using h

/-- Lipschitz bound on `eval θ` for weight-bounded networks (`IsWeightBounded θ B`, `0 ≤ B`):
`eval θ` is Lipschitz with constant `∏ j, (p j.castSucc : ℝ≥0) * ⟨B, hB⟩`. -/
theorem lipschitzWith_eval_of_isWeightBounded {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p}
    {B : ℝ} (hB : 0 ≤ B) (hθ : IsWeightBounded θ B) :
    LipschitzWith (∏ j : Fin (L + 1), (p j.castSucc : ℝ≥0) * ⟨B, hB⟩) (eval θ) := by
  refine (lipschitzWith_eval θ).weaken (Finset.prod_le_prod fun j _ ↦ Finset.sup_le fun i _ ↦ ?_)
  have hsum : (∑ k : Fin (p j.castSucc), ‖θ.weights j i k‖₊) ≤
      ∑ _k : Fin (p j.castSucc), Real.toNNReal B := Finset.sum_le_sum fun k _ ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal B hB, coe_nnNorm, Real.norm_eq_abs]; exact hθ.1 j i k
  exact hsum.trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; ext; exact Real.coe_toNNReal B hB)

/-- The class `D(L, p, s, F)` of ReLU deep neural network functions with entrywise parameter
bound `1`, hidden sparsity `hiddenSparsity θ ≤ s`, and uniform output bound `‖f‖_∞ ≤ F`. -/
@[expose] def networkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    Set ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) :=
  {f | ∃ θ : Params L p,
    eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F}

/-- Definitional equation for `ReluNetwork.networkClass`. -/
theorem networkClass_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    networkClass L p s F = {f | ∃ θ : Params L p,
      eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F} := rfl
@[simp, grind =] theorem mem_networkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} :
    f ∈ networkClass L p s F ↔ ∃ θ : Params L p,
      eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F := Iff.rfl

/-- Total-sparsity ReLU network class with `totalSparsity θ ≤ s` (counting `W₀` as well). -/
@[expose] def totalNetworkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    Set ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) :=
  {f | ∃ θ : Params L p,
    eval θ = f ∧ IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F}

/-- Definitional equation for `ReluNetwork.totalNetworkClass`. -/
theorem totalNetworkClass_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    totalNetworkClass L p s F = {f | ∃ θ : Params L p,
      eval θ = f ∧ IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F} := rfl
@[simp, grind =] theorem mem_totalNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} :
    f ∈ totalNetworkClass L p s F ↔ ∃ θ : Params L p,
      eval θ = f ∧ IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F := Iff.rfl

/-- Unbounded ReLU network class `D(L, p, s, ∞)` without the global `L^∞` output cap. -/
@[expose] def unboundedNetworkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) :
    Set ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) :=
  {f | ∃ θ : Params L p, eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s}

/-- Definitional equation for `ReluNetwork.unboundedNetworkClass`. -/
theorem unboundedNetworkClass_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) :
    unboundedNetworkClass L p s =
      {f | ∃ θ : Params L p, eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s} := rfl
@[simp, grind =] theorem mem_unboundedNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} :
    f ∈ unboundedNetworkClass L p s ↔
      ∃ θ : Params L p, eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s := Iff.rfl

/-- Every function in `totalNetworkClass` belongs to `networkClass`. -/
theorem totalNetworkClass_subset_networkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    totalNetworkClass L p s F ⊆ networkClass L p s F := fun _ ⟨θ, h1, h2, h3, h4⟩ ↦
  ⟨θ, h1, h2, (hiddenSparsity_le_totalSparsity θ).trans h3, h4⟩

/-- Every function in `networkClass` belongs to `unboundedNetworkClass`. -/
theorem networkClass_subset_unboundedNetworkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    networkClass L p s F ⊆ unboundedNetworkClass L p s :=
  fun _ ⟨θ, h1, h2, h3, _⟩ ↦ ⟨θ, h1, h2, h3⟩

/-- Monotonicity of `networkClass` in `s` and `F`. -/
theorem networkClass_mono {L : ℕ} {p : Fin (L + 2) → ℕ} {s₁ s₂ : ℕ} {F₁ F₂ : ℝ}
    (hs : s₁ ≤ s₂) (hF : F₁ ≤ F₂) : networkClass L p s₁ F₁ ⊆ networkClass L p s₂ F₂ :=
  fun _ ⟨θ, h1, h2, h3, h4⟩ ↦ ⟨θ, h1, h2, h3.trans hs, fun z i ↦ (h4 z i).trans hF⟩

/-- The zero function belongs to `networkClass L p s F` whenever `0 ≤ F`. -/
theorem zero_mem_networkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    (0 : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) ∈ networkClass L p s F :=
  ⟨zeroParams L p, funext (eval_zeroParams L p), isWeightBounded_zeroParams zero_le_one,
    by simp, fun _ _ ↦ by simpa using hF⟩

/-- The zero function belongs to `totalNetworkClass L p s F` whenever `0 ≤ F`. -/
theorem zero_mem_totalNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    (0 : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) ∈ totalNetworkClass L p s F :=
  ⟨zeroParams L p, funext (eval_zeroParams L p), isWeightBounded_zeroParams zero_le_one,
    by simp, fun _ _ ↦ by simpa using hF⟩

end SparsityAndClasses

/-! ### 5. Row-Zeroing Total-Sparsity Lemma -/

section RowZeroing

/-- **Row-zeroing lemma**: for `1 ≤ L`, any weight-bounded parameter tuple `θ : Params L p` with
`hiddenSparsity θ ≤ s` can be replaced (without changing `eval θ`, the weight bound `B ≥ 0`, or
the hidden layers) by `θ' : Params L p` whose input matrix `W₀'` vanishes on every row `k`
corresponding to an all-zero column of `W₁`. Consequently `|W₀'|₀ ≤ p₀ * |W₁|₀` and
`totalSparsity θ' ≤ (p₀ + 1) * s`. -/
theorem exists_params_eq_eval_totalSparsity_le {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {B : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) {θ : Params L p} (hθ : IsWeightBounded θ B)
    (hs : hiddenSparsity θ ≤ s) :
    ∃ θ' : Params L p, eval θ' = eval θ ∧ IsWeightBounded θ' B ∧
      hiddenSparsity θ' ≤ hiddenSparsity θ ∧
      matrixSparsity (θ'.weights 0) ≤ p 0 * matrixSparsity (θ.weights 1) ∧
      totalSparsity θ' ≤ (p 0 + 1) * s := by
  classical
  cases L with
  | zero => exact absurd hL (by decide)
  | succ L' =>
    let W₀' : Matrix (Fin (p (0 : Fin (L' + 2)).succ)) (Fin (p (0 : Fin (L' + 2)).castSucc)) ℝ :=
      Matrix.of fun k l ↦
        if ∃ i : Fin (p (1 : Fin (L' + 2)).succ), θ.weights 1 i k ≠ 0 then θ.weights 0 k l else 0
    let θ' : Params (L' + 1) p :=
      { weights := Fin.cases W₀' fun j : Fin (L' + 1) ↦ θ.weights j.succ, shifts := θ.shifts }
    have hW0_eq : θ'.weights 0 = W₀' := rfl
    have heval : eval θ' = eval θ := by
      ext z i; rw [eval_tail, eval_tail]
      have htail : tailParams θ' = tailParams θ := by ext <;> rfl
      have hmul : (θ.weights 1).mulVec (reluVec (θ.shifts 0) ((θ'.weights 0).mulVec z)) =
          (θ.weights 1).mulVec (reluVec (θ.shifts 0) ((θ.weights 0).mulVec z)) := by
        ext r; simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : ∃ i' : Fin (p (1 : Fin (L' + 2)).succ), θ.weights 1 i' k ≠ 0
        · refine congrArg (fun x ↦ θ.weights 1 r k * Real.relu (x - θ.shifts 0 k)) ?_
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun l _ ↦ congrArg (· * z l) ?_
          change W₀' k l = θ.weights 0 k l; dsimp only [W₀', Matrix.of_apply]
          exact ite_eq_left_iff.mpr fun hne ↦ absurd hk hne
        · have hz : θ.weights 1 r k = 0 := by by_contra hne; exact hk ⟨r, hne⟩
          simp [hz]
      rw [htail]
      cases L' with
      | zero => rw [eval_zero, eval_zero]; exact congrFun hmul i
      | succ _ =>
        rw [eval_tail, eval_tail]
        exact congrFun (congrArg (eval (tailParams (tailParams θ)))
          (congrArg (reluVec ((tailParams θ).shifts 0)) hmul)) i
    have hbd' : IsWeightBounded θ' B := by
      refine ⟨Fin.cases (fun r' c' ↦ ?_) (fun j' r' c' ↦ hθ.1 j'.succ r' c'), hθ.2⟩
      simp only [hW0_eq, W₀', Matrix.of_apply]; split_ifs <;> [exact hθ.1 0 r' c'; simpa using hB]
    have hhid' : hiddenSparsity θ' = hiddenSparsity θ := by simp [hiddenSparsity_def, θ']
    have hrow0 : matrixSparsity (θ'.weights 0) ≤ p 0 * matrixSparsity (θ.weights 1) := by
      let active : Finset (Fin (p (0 : Fin (L' + 2)).succ)) :=
        Finset.univ.filter fun k ↦ ∃ i : Fin (p (1 : Fin (L' + 2)).succ), θ.weights 1 i k ≠ 0
      have hW0_sp : matrixSparsity (θ'.weights 0) ≤ active.card * p 0 := by
        rw [hW0_eq, matrixSparsity_eq_sum_rows]
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul])
        split_ifs with hk
        · exact vecSparsity_le _
        · rw [show W₀' k = 0 from funext fun l ↦ by
            simp only [W₀', Matrix.of_apply, Pi.zero_apply, ite_eq_right_iff]
            exact fun hex ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hex⟩) hk,
            vecSparsity_zero]
      have hact_le : active.card ≤ matrixSparsity (θ.weights 1) := by
        rw [matrixSparsity_def]
        choose idx hidx using (fun k hk ↦ (Finset.mem_filter.mp hk).2 :
          ∀ k ∈ active, ∃ i : Fin (p (1 : Fin (L' + 2)).succ), θ.weights 1 i k ≠ 0)
        have hsub : (Finset.image (fun k : active ↦ (idx k.val k.property, k.val))
            Finset.univ).card ≤ ({q : Fin (p (1 : Fin (L' + 2)).succ) ×
              Fin (p (1 : Fin (L' + 2)).castSucc) | θ.weights 1 q.1 q.2 ≠ 0}).ncard := by
          rw [← Set.ncard_coe_finset]; refine Set.ncard_le_ncard fun ⟨i, k⟩ hik ↦ ?_
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hik) with ⟨⟨k', hk'⟩, _, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact hidx k' hk'
        rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h)),
          Finset.card_univ, Fintype.card_coe] at hsub
      exact hW0_sp.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hact_le))
    have hW1_le : matrixSparsity (θ.weights 1) ≤ hiddenSparsity θ := by
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin (L' + 1) ↦ matrixSparsity (θ.weights j.succ) + vecSparsity (θ.shifts j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (L' + 1)))
      rw [hiddenSparsity_def]; exact (Nat.le_add_right _ _).trans (by simpa using hsingle)
    exact ⟨θ', heval, hbd', hhid'.le, hrow0, by
      rw [totalSparsity_def, hhid']
      exact (Nat.add_le_add_right hrow0 _).trans <| (Nat.add_le_add
        (Nat.mul_le_mul_left _ (hW1_le.trans hs)) hs).trans_eq (by ring)⟩

/-- For `1 ≤ L`, every function in `networkClass L p s F` lies in
`totalNetworkClass L p ((p 0 + 1) * s) F`. -/
theorem networkClass_subset_totalNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hL : 1 ≤ L) : networkClass L p s F ⊆ totalNetworkClass L p ((p 0 + 1) * s) F := by
  rintro f ⟨θ, rfl, hbd, hsp, hF⟩
  obtain ⟨θ', heval, hbd', _, _, htot⟩ :=
    exists_params_eq_eval_totalSparsity_le hL zero_le_one hbd hsp
  exact ⟨θ', heval, hbd', htot, fun z i ↦ heval ▸ hF z i⟩

end RowZeroing

/-! ### 6. Compactness, Attainment, Measurability, and Concrete Witnesses -/

section CompactnessAndAttainment

open Filter Set Topology

/-- The entrywise weight-bounded set `{θ | IsWeightBounded θ B}` is closed in `Params L p`. -/
theorem isClosed_isWeightBounded {L : ℕ} {p : Fin (L + 2) → ℕ} (B : ℝ) :
    IsClosed {θ : Params L p | IsWeightBounded θ B} := by
  rw [show {θ : Params L p | IsWeightBounded θ B} = (⋂ j, ⋂ i, ⋂ k, {θ : Params L p |
      |θ.weights j i k| ≤ B}) ∩ (⋂ j, ⋂ i, {θ : Params L p | |θ.shifts j i| ≤ B}) by
    ext θ; simp [isWeightBounded_iff]]
  exact (isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
      isClosed_le (continuous_abs.comp (continuous_weights_entry j i k)) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_le
      (continuous_abs.comp ((continuous_apply i).comp (continuous_shifts j))) continuous_const)

/-- The entrywise weight-bounded set `{θ | IsWeightBounded θ B}` is compact in `Params L p`. -/
theorem isCompact_isWeightBounded {L : ℕ} {p : Fin (L + 2) → ℕ} (B : ℝ) :
    IsCompact {θ : Params L p | IsWeightBounded θ B} := by
  refine (isCompact_closedBall (0 : Params L p) (max B 0)).of_isClosed_subset
    (isClosed_isWeightBounded B) fun θ hθ ↦ ?_
  simpa [Metric.mem_closedBall, Params.norm_le_iff_isWeightBounded θ (le_max_right B 0)] using
    hθ.mono (le_max_left B 0)

/-- The entrywise norm sublevel set `{θ | θ.maxEntryNorm ≤ B}` is closed. -/
theorem isClosed_maxEntryNorm_le {L : ℕ} {p : Fin (L + 2) → ℕ} (B : ℝ) :
    IsClosed {θ : Params L p | θ.maxEntryNorm ≤ B} :=
  isClosed_le Params.continuous_maxEntryNorm continuous_const

/-- The entrywise norm sublevel set `{θ | θ.maxEntryNorm ≤ B}` is compact. -/
theorem isCompact_maxEntryNorm_le {L : ℕ} {p : Fin (L + 2) → ℕ} (B : ℝ) :
    IsCompact {θ : Params L p | θ.maxEntryNorm ≤ B} := by
  simpa [Metric.closedBall, dist_zero_right, Params.maxEntryNorm_eq_norm] using
    isCompact_closedBall (0 : Params L p) B

/-- Lower semicontinuity of `ℓ₀` sparsity: `{θ | totalSparsity θ ≤ s}` is closed. -/
theorem isClosed_totalSparsity_le {L : ℕ} {p : Fin (L + 2) → ℕ} (s : ℕ) :
    IsClosed {θ : Params L p | totalSparsity θ ≤ s} := by
  classical
  rw [← isOpen_compl_iff, show {θ : Params L p | totalSparsity θ ≤ s}ᶜ =
      {θ : Params L p | s < totalSparsity θ} by ext θ; simp, isOpen_iff_mem_nhds]
  intro θ₀ hθ₀
  let U : Set (Params L p) :=
    (⋂ j : Fin (L + 1), ⋂ rc ∈ Finset.univ.filter (fun rc : _ × _ ↦ θ₀.weights j rc.1 rc.2 ≠ 0),
        {θ | θ.weights j rc.1 rc.2 ≠ 0}) ∩
      (⋂ j : Fin L, ⋂ r ∈ Finset.univ.filter (fun r ↦ θ₀.shifts j r ≠ 0),
        {θ | θ.shifts j r ≠ 0})
  have hU : IsOpen U := (isOpen_iInter_of_finite fun j ↦ isOpen_biInter_finset fun rc _ ↦
      isOpen_compl_singleton.preimage (continuous_weights_entry j rc.1 rc.2)).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_biInter_finset fun r _ ↦
      isOpen_compl_singleton.preimage ((continuous_apply r).comp (continuous_shifts j)))
  refine Filter.mem_of_superset (hU.mem_nhds (by simp [U])) fun θ hθ ↦ ?_
  simp only [U, mem_inter_iff, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ofPred_eq] at hθ
  exact lt_of_lt_of_le hθ₀ (totalSparsity_le_of_entrywise θ₀ θ (fun j r c h ↦ hθ.1 j (r, c) h) hθ.2)

/-- The uniform output-norm bound set `{θ | ∀ z, ‖eval θ z‖ ≤ F}` is closed. -/
theorem isClosed_eval_bound {L : ℕ} {p : Fin (L + 2) → ℕ} (F : ℝ) :
    IsClosed {θ : Params L p | ∀ z, ‖eval θ z‖ ≤ F} := by
  rw [show {θ : Params L p | ∀ z, ‖eval θ z‖ ≤ F} =
      ⋂ z : Fin (p 0) → ℝ, {θ : Params L p | ‖eval θ z‖ ≤ F} by ext θ; simp]
  exact isClosed_iInter fun z ↦
    isClosed_le (continuous_norm.comp (continuous_eval_param z)) continuous_const

/-- Sparse bounded feedforward ReLU parameter set: `1`-weight-bounded parameters with
`totalSparsity θ ≤ s` and uniform output norm bound `∀ z, ‖eval θ z‖ ≤ F`. -/
@[expose] def totalParamsSet (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) : Set (Params L p) :=
  {θ | IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z, ‖eval θ z‖ ≤ F}

/-- Definitional expansion of `ReluNetwork.totalParamsSet`. -/
theorem totalParamsSet_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    totalParamsSet L p s F =
      {θ | IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z, ‖eval θ z‖ ≤ F} := rfl
@[simp, grind =] theorem mem_totalParamsSet {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    {θ : Params L p} : θ ∈ totalParamsSet L p s F ↔
      IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z, ‖eval θ z‖ ≤ F := Iff.rfl

/-- The zero parameter tuple belongs to `totalParamsSet L p s F` whenever `0 ≤ F`. -/
theorem zero_mem_totalParamsSet {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    (0 : Params L p) ∈ totalParamsSet L p s F :=
  ⟨isWeightBounded_zeroParams zero_le_one, by simp, fun z ↦ by simp [hF]⟩

/-- `totalParamsSet L p s F` is nonempty whenever `0 ≤ F`. -/
theorem nonempty_totalParamsSet {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    (totalParamsSet L p s F).Nonempty := ⟨0, zero_mem_totalParamsSet hF⟩

/-- Monotonicity of `totalParamsSet` in `s` and `F`. -/
theorem totalParamsSet_mono {L : ℕ} {p : Fin (L + 2) → ℕ} {s₁ s₂ : ℕ} {F₁ F₂ : ℝ}
    (hs : s₁ ≤ s₂) (hF : F₁ ≤ F₂) : totalParamsSet L p s₁ F₁ ⊆ totalParamsSet L p s₂ F₂ :=
  fun _ hθ ↦ ⟨hθ.1, hθ.2.1.trans hs, fun z ↦ (hθ.2.2 z).trans hF⟩

/-- **Heine–Borel compactness** of `totalParamsSet L p s F` in `Params L p`. -/
theorem isCompact_totalParamsSet (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    IsCompact (totalParamsSet L p s F) := by
  rw [show totalParamsSet L p s F = ({θ : Params L p | IsWeightBounded θ 1} ∩
      {θ : Params L p | totalSparsity θ ≤ s}) ∩ {θ : Params L p | ∀ z, ‖eval θ z‖ ≤ F} by
    ext θ; simp [totalParamsSet, and_assoc]]
  exact ((isCompact_isWeightBounded 1).inter_right (isClosed_totalSparsity_le s)).inter_right
    (isClosed_eval_bound F)

/-- For `F ≥ 0`, the image of `totalParamsSet L p s F` under `eval` equals
`totalNetworkClass L p s F`. -/
theorem eval_image_totalParamsSet {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    eval '' totalParamsSet L p s F = totalNetworkClass L p s F := by
  ext f; constructor
  · rintro ⟨θ, ⟨hbd, hsp, hn⟩, rfl⟩
    exact ⟨θ, rfl, hbd, hsp, fun z i ↦ (pi_norm_le_iff_of_nonneg hF).mp (hn z) i⟩
  · rintro ⟨θ, rfl, hbd, hsp, hb⟩
    exact ⟨θ, ⟨hbd, hsp, fun z ↦ (pi_norm_le_iff_of_nonneg hF).mpr (hb z)⟩, rfl⟩

/-- Function class realized by `totalParamsSet L p s F` truncated via `Set.indicator K` to
a domain `K : Set (Fin (p 0) → ℝ)`. -/
@[expose] def totalTruncatedNetworkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ)
    (K : Set (Fin (p 0) → ℝ)) :
    Set ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) :=
  {Set.indicator K (eval θ) | θ ∈ totalParamsSet L p s F}

/-- Definitional expansion of `ReluNetwork.totalTruncatedNetworkClass`. -/
theorem totalTruncatedNetworkClass_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ)
    (K : Set (Fin (p 0) → ℝ)) : totalTruncatedNetworkClass L p s F K =
      {Set.indicator K (eval θ) | θ ∈ totalParamsSet L p s F} := rfl
@[simp, grind =] theorem mem_totalTruncatedNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ}
    {F : ℝ} {K : Set (Fin (p 0) → ℝ)} {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} :
    f ∈ totalTruncatedNetworkClass L p s F K ↔
      ∃ θ ∈ totalParamsSet L p s F, Set.indicator K (eval θ) = f := Iff.rfl

/-- Truncating on `Set.univ` recovers `totalNetworkClass L p s F` when `0 ≤ F`. -/
theorem totalTruncatedNetworkClass_univ {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) : totalTruncatedNetworkClass L p s F Set.univ = totalNetworkClass L p s F := by
  simpa [totalTruncatedNetworkClass, Set.image] using eval_image_totalParamsSet hF

/-- The zero function belongs to `totalTruncatedNetworkClass L p s F K` whenever `0 ≤ F`. -/
theorem zero_mem_totalTruncatedNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) (K : Set (Fin (p 0) → ℝ)) :
    (0 : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) ∈
      totalTruncatedNetworkClass L p s F K :=
  ⟨0, zero_mem_totalParamsSet hF, funext fun z ↦ funext fun _ ↦ by
    by_cases hz : z ∈ K <;> simp [hz]⟩

/-- Pointwise norm bound `‖f z‖ ≤ F` for `f ∈ totalTruncatedNetworkClass L p s F K` (`0 ≤ F`). -/
theorem norm_le_of_mem_totalTruncatedNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) {K : Set (Fin (p 0) → ℝ)} {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)}
    (hf : f ∈ totalTruncatedNetworkClass L p s F K) (z : Fin (p 0) → ℝ) : ‖f z‖ ≤ F := by
  obtain ⟨θ, hθ, rfl⟩ := hf
  by_cases hz : z ∈ K <;> [simpa [hz] using hθ.2.2 z; simpa [hz] using hF]

/-- Scalar-valued specialization of `totalTruncatedNetworkClass` when `p (Fin.last (L + 1)) = 1`. -/
@[expose] def totalTruncatedScalarClass (L : ℕ) (p : Fin (L + 2) → ℕ)
    (hp : p (Fin.last (L + 1)) = 1) (s : ℕ) (F : ℝ) (K : Set (Fin (p 0) → ℝ)) :
    Set ((Fin (p 0) → ℝ) → ℝ) :=
  {Set.indicator K (fun z ↦ eval θ z ⟨0, by omega⟩) | θ ∈ totalParamsSet L p s F}
/-- Definitional expansion of `ReluNetwork.totalTruncatedScalarClass`. -/
theorem totalTruncatedScalarClass_def (L : ℕ) (p : Fin (L + 2) → ℕ)
    (hp : p (Fin.last (L + 1)) = 1) (s : ℕ) (F : ℝ) (K : Set (Fin (p 0) → ℝ)) :
    totalTruncatedScalarClass L p hp s F K =
      {Set.indicator K (fun z ↦ eval θ z ⟨0, by omega⟩) | θ ∈ totalParamsSet L p s F} := rfl
@[simp, grind =] theorem mem_totalTruncatedScalarClass {L : ℕ} {p : Fin (L + 2) → ℕ}
    {hp : p (Fin.last (L + 1)) = 1} {s : ℕ} {F : ℝ} {K : Set (Fin (p 0) → ℝ)}
    {f : (Fin (p 0) → ℝ) → ℝ} : f ∈ totalTruncatedScalarClass L p hp s F K ↔
      ∃ θ ∈ totalParamsSet L p s F,
        Set.indicator K (fun z ↦ eval θ z ⟨0, by omega⟩) = f := Iff.rfl
/-- The zero scalar function belongs to `totalTruncatedScalarClass L p hp s F K` (`0 ≤ F`). -/
theorem zero_mem_totalTruncatedScalarClass {L : ℕ} {p : Fin (L + 2) → ℕ}
    {hp : p (Fin.last (L + 1)) = 1} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) (K : Set (Fin (p 0) → ℝ)) :
    (0 : (Fin (p 0) → ℝ) → ℝ) ∈ totalTruncatedScalarClass L p hp s F K :=
  ⟨0, zero_mem_totalParamsSet hF, funext fun _ ↦ by simp⟩
/-- Pointwise bound `|f z| ≤ F` for `f ∈ totalTruncatedScalarClass L p hp s F K` (`0 ≤ F`). -/
theorem abs_le_of_mem_totalTruncatedScalarClass {L : ℕ} {p : Fin (L + 2) → ℕ}
    {hp : p (Fin.last (L + 1)) = 1} {s : ℕ} {F : ℝ} (hF : 0 ≤ F)
    {K : Set (Fin (p 0) → ℝ)} {f : (Fin (p 0) → ℝ) → ℝ}
    (hf : f ∈ totalTruncatedScalarClass L p hp s F K) (z : Fin (p 0) → ℝ) : |f z| ≤ F := by
  obtain ⟨θ, hθ, rfl⟩ := hf; by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (eval θ z) ⟨0, by omega⟩).trans (hθ.2.2 z)
  · simpa [Set.indicator_of_notMem hz] using hF
/-- Relationship between `totalTruncatedScalarClass` and `totalTruncatedNetworkClass` via
evaluation at the unique output coordinate `⟨0, _⟩`. -/
theorem mem_totalTruncatedScalarClass_iff_exists_mem_totalTruncatedNetworkClass
    {L : ℕ} {p : Fin (L + 2) → ℕ} {hp : p (Fin.last (L + 1)) = 1} {s : ℕ} {F : ℝ}
    {K : Set (Fin (p 0) → ℝ)} {f : (Fin (p 0) → ℝ) → ℝ} :
    f ∈ totalTruncatedScalarClass L p hp s F K ↔
      ∃ g ∈ totalTruncatedNetworkClass L p s F K, ∀ z, f z = g z ⟨0, by omega⟩ := by
  refine ⟨fun ⟨θ, hθ, hf⟩ ↦ ⟨_, ⟨θ, hθ, rfl⟩, fun z ↦ ?_⟩,
    fun ⟨_, ⟨θ, hθ, rfl⟩, hg⟩ ↦ ⟨θ, hθ, funext fun z ↦ ?_⟩⟩ <;>
    [rw [← hf]; rw [hg z]] <;> by_cases hz : z ∈ K <;> simp [hz]

/-- **Weierstrass attainment** on `totalParamsSet L p s F`: any real objective continuous on
`totalParamsSet L p s F` attains its global minimum whenever `0 ≤ F`. -/
theorem exists_minimizer_on_totalParamsSet {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) {loss : Params L p → ℝ} (hcont : ContinuousOn loss (totalParamsSet L p s F)) :
    ∃ θ₀ ∈ totalParamsSet L p s F, ∀ θ ∈ totalParamsSet L p s F, loss θ₀ ≤ loss θ :=
  (isCompact_totalParamsSet L p s F).exists_isMinOn (nonempty_totalParamsSet hF) hcont
/-- **Continuous objective attainment** on `totalNetworkClass L p s F`. -/
theorem exists_minimizer_on_totalNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) {J : ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) → ℝ}
    (hcont : ContinuousOn (fun θ : Params L p ↦ J (eval θ)) (totalParamsSet L p s F)) :
    ∃ f₀ ∈ totalNetworkClass L p s F, ∀ f ∈ totalNetworkClass L p s F, J f₀ ≤ J f := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := exists_minimizer_on_totalParamsSet hF hcont
  rw [← eval_image_totalParamsSet hF]
  exact ⟨eval θ₀, ⟨θ₀, hθ₀, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmin θ hθ⟩
/-- **Continuous objective attainment** on `totalTruncatedNetworkClass L p s F K`. -/
theorem exists_minimizer_on_totalTruncatedNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ}
    {F : ℝ} (hF : 0 ≤ F) {K : Set (Fin (p 0) → ℝ)}
    {J : ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) → ℝ}
    (hcont : ContinuousOn (fun θ : Params L p ↦ J (Set.indicator K (eval θ)))
      (totalParamsSet L p s F)) : ∃ f₀ ∈ totalTruncatedNetworkClass L p s F K,
      ∀ f ∈ totalTruncatedNetworkClass L p s F K, J f₀ ≤ J f := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := exists_minimizer_on_totalParamsSet hF hcont
  exact ⟨Set.indicator K (eval θ₀), ⟨θ₀, hθ₀, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmin θ hθ⟩
/-- **Finite-sample empirical-risk attainment** on `totalParamsSet L p s F`. -/
theorem exists_empiricalRisk_minimizer_on_totalParamsSet {L n : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F : ℝ} (hF : 0 ≤ F) (z : Fin n → (Fin (p 0) → ℝ))
    (ℓ : Fin n → (Fin (p (Fin.last (L + 1))) → ℝ) → ℝ) (hℓ : ∀ i, Continuous (ℓ i)) :
    ∃ θ₀ ∈ totalParamsSet L p s F, ∀ θ ∈ totalParamsSet L p s F,
      (∑ i : Fin n, ℓ i (eval θ₀ (z i))) ≤ ∑ i : Fin n, ℓ i (eval θ (z i)) :=
  exists_minimizer_on_totalParamsSet hF
    (continuous_finsetSum _ fun i _ ↦ (hℓ i).comp (continuous_eval_param (z i))).continuousOn

/-- **Separable countable-infimum representation**: there exists a fixed countable dense subset
`D ⊆ totalParamsSet L p s F` along which the infimum of every continuous objective over
`totalParamsSet L p s F` is unchanged. -/
theorem exists_countable_dense_iInf_totalParamsSet (L : ℕ) (p : Fin (L + 2) → ℕ)
    (s : ℕ) (F : ℝ) : ∃ D : Set (Params L p),
      D ⊆ totalParamsSet L p s F ∧ D.Countable ∧ totalParamsSet L p s F ⊆ closure D ∧
      ∀ loss : Params L p → ℝ, ContinuousOn loss (totalParamsSet L p s F) →
        sInf (loss '' totalParamsSet L p s F) = sInf (loss '' D) ∧
          (⨅ θ : totalParamsSet L p s F, loss θ) = (⨅ θ : D, loss θ) := by
  obtain ⟨D, hDS, hDc, hScl⟩ := (isCompact_totalParamsSet L p s F).exists_countable_dense_subset
  refine ⟨D, hDS, hDc, hScl, fun loss hcont ↦ ?_⟩
  have hsInf_eq : sInf (loss '' totalParamsSet L p s F) = sInf (loss '' D) := by
    rcases (totalParamsSet L p s F).eq_empty_or_nonempty with hS | hS
    · simp [hS, Set.eq_empty_of_subset hDS hS]
    · have hD_ne : D.Nonempty := Set.ne_empty_iff_nonempty.mp fun hD ↦
        hS.ne_empty (by rwa [hD, closure_empty, Set.subset_empty_iff] at hScl)
      have hS_bdd := (isCompact_totalParamsSet L p s F).bddBelow_image hcont
      refine le_antisymm (csInf_le_csInf hS_bdd (hD_ne.image loss) (Set.image_mono hDS))
        (le_csInf (hS.image loss) fun _ ⟨θ, hθS, hθeq⟩ ↦ ?_)
      subst hθeq; obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.mp (hScl hθS)
      exact ge_of_tendsto ((hcont θ hθS).tendsto.comp <|
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu
            (Eventually.of_forall fun n ↦ hDS (huD n)))
        (Eventually.of_forall fun n ↦ csInf_le (hS_bdd.mono (Set.image_mono hDS)) ⟨u n, huD n, rfl⟩)
  exact ⟨hsInf_eq, by simpa [iInf, ← Set.image_eq_range] using hsInf_eq⟩

/-- **Borel measurability of infimal losses** over `totalParamsSet L p s F`. -/
theorem measurable_sInf_totalParamsSet {Ω : Type*} [MeasurableSpace Ω]
    (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) (loss : Ω → Params L p → ℝ)
    (hmeas : ∀ θ ∈ totalParamsSet L p s F, Measurable fun ω ↦ loss ω θ)
    (hcont : ∀ ω, ContinuousOn (loss ω) (totalParamsSet L p s F)) :
    Measurable fun ω ↦ sInf ((loss ω) '' totalParamsSet L p s F) := by
  obtain ⟨D, hDS, hDc, _, hEq⟩ := exists_countable_dense_iInf_totalParamsSet L p s F
  rw [show (fun ω ↦ sInf ((loss ω) '' totalParamsSet L p s F)) = fun ω ↦ sInf ((loss ω) '' D)
    from funext fun ω ↦ (hEq (loss ω) (hcont ω)).1]
  exact Measurable.sInf hDc fun θ hθ ↦ hmeas θ (hDS hθ)

/-- Indexed infimum version of `measurable_sInf_totalParamsSet`. -/
theorem measurable_iInf_totalParamsSet {Ω : Type*} [MeasurableSpace Ω]
    (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) (loss : Ω → Params L p → ℝ)
    (hmeas : ∀ θ ∈ totalParamsSet L p s F, Measurable fun ω ↦ loss ω θ)
    (hcont : ∀ ω, ContinuousOn (loss ω) (totalParamsSet L p s F)) :
    Measurable fun ω ↦ ⨅ θ : totalParamsSet L p s F, loss ω θ := by
  simpa only [iInf, ← Set.image_eq_range] using
    measurable_sInf_totalParamsSet L p s F loss hmeas hcont

private def depth1Params (W₀ : Matrix (Fin 2) (Fin 2) ℝ) (W₁ : Matrix (Fin 1) (Fin 2) ℝ)
    (v₀ : Fin 2 → ℝ) : Params 1 ![2, 2, 1] where
  weights := Fin.cases W₀ (Fin.cases W₁ fun j ↦ j.elim0)
  shifts := Fin.cases v₀ fun j ↦ j.elim0

private lemma eval_depth1Params (W₀ : Matrix (Fin 2) (Fin 2) ℝ) (W₁ : Matrix (Fin 1) (Fin 2) ℝ)
    (v₀ : Fin 2 → ℝ) (z : Fin 2 → ℝ) :
    eval (depth1Params W₀ W₁ v₀) z = W₁.mulVec (reluVec v₀ (W₀.mulVec z)) :=
  (eval_succ (depth1Params W₀ W₁ v₀) z).trans <|
    congrArg (fun x ↦ W₁.mulVec (reluVec v₀ x)) (eval_zero (initParams (depth1Params W₀ W₁ v₀)) z)

private lemma mem_totalParamsSet_depth1Params {W₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {W₁ : Matrix (Fin 1) (Fin 2) ℝ} {v₀ : Fin 2 → ℝ} {s : ℕ} {F : ℝ}
    (h0 : ∀ r c, |W₀ r c| ≤ 1) (h1 : ∀ r c, |W₁ r c| ≤ 1) (hv : ∀ r, |v₀ r| ≤ 1)
    (hsp : matrixSparsity W₀ + matrixSparsity W₁ + vecSparsity v₀ ≤ s)
    (hF : ∀ z : Fin 2 → ℝ, ‖W₁.mulVec (reluVec v₀ (W₀.mulVec z))‖ ≤ F) :
    depth1Params W₀ W₁ v₀ ∈ totalParamsSet 1 ![2, 2, 1] s F := by
  refine ⟨⟨Fin.cases h0 (Fin.cases h1 fun j ↦ j.elim0), Fin.cases hv fun j ↦ j.elim0⟩,
    by rwa [totalSparsity_eq_sum, Fin.sum_univ_two, Fin.sum_univ_one], fun z ↦ ?_⟩
  exact (show eval (depth1Params W₀ W₁ v₀) z = W₁.mulVec (reluVec v₀ (W₀.mulVec z)) from
    eval_depth1Params W₀ W₁ v₀ z) ▸ hF z

/-- **Concrete non-vacuity witness** (`L = 1`, `p = ![2, 2, 1]`, `s = 4`, `F = 2`): exhibits a
nonzero parameter tuple `θ ∈ totalParamsSet 1 ![2, 2, 1] 4 2` realizing `eval θ ≠ 0`. -/
theorem exists_nonzero_mem_totalParamsSet :
    ∃ θ ∈ totalParamsSet 1 ![2, 2, 1] 4 2, θ ≠ 0 ∧ eval θ ≠ 0 := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let W₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  let v₀ : Fin 2 → ℝ := ![-1, -1]
  refine ⟨depth1Params W₀ W₁ v₀, mem_totalParamsSet_depth1Params
    (fun r c ↦ by fin_cases r <;> fin_cases c <;> simp [W₀])
    (fun r c ↦ by fin_cases r; fin_cases c <;> simp [W₁])
    (fun r ↦ by fin_cases r <;> simp [v₀]) ?_ (fun z ↦ ?_), fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hW0 : matrixSparsity W₀ ≤ 1 := (Set.ncard_le_ncard (t := {(0, 0)}) fun ⟨r, c⟩ h ↦ by
      fin_cases r <;> fin_cases c <;> simp_all [W₀]).trans_eq (Set.ncard_singleton _)
    have hW1 : matrixSparsity W₁ ≤ 1 := (Set.ncard_le_ncard (t := {(0, 1)}) fun ⟨r, c⟩ h ↦ by
      fin_cases r; fin_cases c <;> simp_all [W₁]).trans_eq (Set.ncard_singleton _)
    have := vecSparsity_le v₀; omega
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i
    simp [W₀, W₁, v₀, Matrix.mulVec, dotProduct, reluVec_apply, Real.relu_def]
  · have h00 :=
      congrArg (fun ψ : Params 1 ![2, 2, 1] ↦ ψ.weights 0 ⟨0, by decide⟩ ⟨0, by decide⟩) h0
    change (1 : ℝ) = 0 at h00; norm_num at h00
  · have hval : eval (depth1Params W₀ W₁ v₀) (0 : Fin 2 → ℝ) ⟨0, by decide⟩ = (0 : ℝ) :=
      congrFun (congrFun h0 0) ⟨0, by decide⟩
    rw [eval_depth1Params] at hval
    simp [W₀, W₁, v₀, Matrix.mulVec, dotProduct, reluVec_apply, Real.relu_def] at hval

/-- **Non-constant piecewise-linear ramp witness** (`L = 1`, `p = ![2, 2, 1]`, `s = 5`, `F = 1`):
exhibits `θ ∈ totalParamsSet 1 ![2, 2, 1] 5 1` realizing `eval θ ![0, 0] ≠ eval θ ![1, 0]`. -/
theorem exists_nonconstant_mem_totalParamsSet :
    ∃ θ ∈ totalParamsSet 1 ![2, 2, 1] 5 1, eval θ ![0, 0] ≠ eval θ ![1, 0] := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
  let W₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, -1]]
  let v₀ : Fin 2 → ℝ := ![0, 1]
  refine ⟨depth1Params W₀ W₁ v₀, mem_totalParamsSet_depth1Params
    (fun r c ↦ by fin_cases r <;> fin_cases c <;> simp [W₀])
    (fun r c ↦ by fin_cases r; fin_cases c <;> simp [W₁])
    (fun r ↦ by fin_cases r <;> simp [v₀]) ?_ (fun z ↦ ?_), fun heq ↦ ?_⟩
  · have hW0 : matrixSparsity W₀ ≤ 2 := (Set.ncard_le_ncard (t := {(0, 0), (1, 0)})
      fun ⟨r, c⟩ h ↦ by fin_cases r <;> fin_cases c <;> simp_all [W₀]).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    have := matrixSparsity_le W₁
    have : vecSparsity v₀ ≤ 1 := (Set.ncard_le_ncard (t := {1}) fun r h ↦ by
      fin_cases r <;> simp_all [v₀]).trans_eq (Set.ncard_singleton _)
    omega
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i
    simp only [W₀, W₁, v₀, Matrix.mulVec, dotProduct, reluVec_apply, Real.norm_eq_abs]
    have hsum (x : ℝ) : |Real.relu x - Real.relu (x - 1)| ≤ 1 := by
      rw [abs_le]; rcases le_total x 0 with _ | _ <;> rcases le_total (x - 1) 0 with _ | _ <;>
        simp [Real.relu_def, *] <;> constructor <;> linarith
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using hsum (z 0)
  · have hval := congrArg (fun v : Fin 1 → ℝ ↦ v 0) heq
    change eval (depth1Params W₀ W₁ v₀) (![0, 0] : Fin 2 → ℝ) ⟨0, by decide⟩ =
      eval (depth1Params W₀ W₁ v₀) (![1, 0] : Fin 2 → ℝ) ⟨0, by decide⟩ at hval
    rw [eval_depth1Params, eval_depth1Params] at hval
    simp [W₀, W₁, v₀, Matrix.mulVec, dotProduct, reluVec_apply, Real.relu_def] at hval

end CompactnessAndAttainment

end ReluNetwork
