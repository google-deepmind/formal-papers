module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Complete Consensus Projectors, Balanced Consensus Weights, and Kronecker Contraction Bounds

Spectral and Kronecker-lift foundations for consensus and accelerated gossip iterations over
arbitrary real inner product spaces:

1. **Complete consensus projector complements (`Matrix.completeConsensus`)**: Hermitianness,
   positive semidefiniteness, trace, unit-vector outer-product form, constant-vector fixed points,
   and mutual annihilation with `Matrix.consensusProjMatrix`.
2. **Balanced consensus weights (`Matrix.IsBalancedConsensus`)**: square real matrices fixing `1`
   on both sides (`W *ᵥ 1 = 1 ∧ 1 ᵥ* W = 1`), subsuming `doublyStochastic ℝ ι`, closed under
   multiplication, transpose, and powers, absorbing `Matrix.completeConsensus`, and intertwining
   `Π` via `Π * W = W - J`.
3. **Kronecker consensus/disagreement splitting & spectral contraction**: orthogonal splitting of
   `PiLp 2 (fun _ : ι ↦ E)`, Euclidean operator-norm domination
   `(‖toEuclideanCLM A‖ ^ 2 • 1 - Aᵀ * A).PosSemidef`, lifted operator-norm and top singular-value
   contraction bounds, and the sharp `(1 + ‖toEuclideanCLM (W - J)‖)` bound for `W - 1`.
4. **Concrete non-degenerate witnesses**: a non-symmetric lazy directed `3`-cycle doubly stochastic
   matrix on `Fin 3` with exact contraction factor `1 / 2 < 1`, a non-balanced row-stochastic
   witness on `Fin 2`, and the `Fin 2` doubly stochastic witness with entries `0.01` and `0.99`
   achieving `‖(W - 1) *ᵥ v‖ = 1.98 * ‖v‖ > √2 * ‖v‖` despite
   `‖toEuclideanCLM (W - J)‖ = 0.98 < 1`.

## Main declarations

* `Matrix.isHermitian_completeConsensus`, `Matrix.completeConsensus_eq_vecMulVec_consensusUnitVec`,
  `Matrix.posSemidef_completeConsensus`, `Matrix.completeConsensus_mulVec_const`,
  `Matrix.trace_completeConsensus`, `Matrix.consensusProjMatrix_eq_one_sub_completeConsensus`,
  `Matrix.consensusProjMatrix_mul_completeConsensus`,
  `Matrix.completeConsensus_mul_consensusProjMatrix`.
* `Matrix.IsBalancedConsensus`, `Matrix.isBalancedConsensus_def`, `Matrix.isBalancedConsensus_iff`,
  `Matrix.IsBalancedConsensus.of_mem_doublyStochastic`, `Matrix.IsBalancedConsensus.mul`,
  `Matrix.IsBalancedConsensus.transpose`, `Matrix.IsBalancedConsensus.completeConsensus`,
  `Matrix.IsBalancedConsensus.one`, `Matrix.IsBalancedConsensus.mul_completeConsensus`,
  `Matrix.IsBalancedConsensus.completeConsensus_mul`,
  `Matrix.IsBalancedConsensus.consensusProj_mul_eq`,
  `Matrix.IsBalancedConsensus.mul_consensusProj_eq`, `Matrix.IsBalancedConsensus.sum_mulVec`.
* `Matrix.kronIdMap_completeConsensus_apply`, `Matrix.inner_kronIdMap_completeConsensus_sub`,
  `Matrix.norm_sq_eq_completeConsensus_add_sub`,
  `Matrix.kronIdMap_completeConsensus_eq_of_isBalancedConsensus`,
  `Matrix.kronIdMap_sub_completeConsensus_eq`, `Matrix.l2OpNorm_sq_sub_mul_transpose_posSemidef`,
  `Matrix.l2OpNorm_consensusProjMatrix`, `Matrix.norm_kronIdMap_le_l2OpNorm_mul_norm`,
  `Matrix.norm_kronIdMap_le_singularValues_zero_mul_norm`,
  `Matrix.norm_kronIdMap_sq_le_of_isBalancedConsensus`,
  `Matrix.norm_kronIdMap_le_of_isBalancedConsensus`, `Matrix.norm_kronIdMap_sub_one_le`.
* `Matrix.lazyDirectedCycleFin3`, `Matrix.nearBipartiteGossipFin2`, `Matrix.disagreementVecFin2`,
  `Matrix.l2OpNorm_lazyDirectedCycleFin3_sub_completeConsensus`,
  `Matrix.norm_kronIdMap_lazyDirectedCycleFin3_sub_lt`,
  `Matrix.l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus`,
  `Matrix.sqrt_two_mul_lt_norm_nearBipartiteGossipFin2_sub_one`.

## References

* Yan Huang, Jinming Xu, Jiming Chen, Karl Henrik Johansson, *An Optimistic Gradient Tracking
  Method for Distributed Minimax Optimization*, arXiv:2508.21431 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

open scoped BigOperators InnerProductSpace

/-! ### 1. Complete Consensus Projector Complements -/

section CompleteConsensusComplements

variable {ι : Type*} [Fintype ι]

/-- `Matrix.completeConsensus ι` is Hermitian. -/
theorem isHermitian_completeConsensus : (completeConsensus ι).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_completeConsensus ι)

/-- Symmetric rank-one outer-product factorization `J = r rᵀ` in terms of
`Matrix.consensusUnitVec`. -/
theorem completeConsensus_eq_vecMulVec_consensusUnitVec :
    completeConsensus ι = vecMulVec (consensusUnitVec ι) (consensusUnitVec ι) := by
  ext i j; simp [vecMulVec_apply, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- `Matrix.completeConsensus ι` is positive semidefinite. -/
theorem posSemidef_completeConsensus : (completeConsensus ι).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_completeConsensus fun x ↦ by
    rw [completeConsensus_eq_vecMulVec_consensusUnitVec, vecMulVec_mulVec, dotProduct_smul,
      star_trivial, op_smul_eq_smul, smul_eq_mul, dotProduct_comm x (consensusUnitVec ι)]
    exact mul_self_nonneg _

/-- `Matrix.completeConsensus ι` fixes every constant vector. -/
@[simp] theorem completeConsensus_mulVec_const (c : ℝ) :
    completeConsensus ι *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ι _ ⟨i⟩)
  rw [completeConsensus_mulVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hne]

/-- On a nonempty finite index type, `Matrix.completeConsensus ι` has trace `1`. -/
@[simp] theorem trace_completeConsensus [Nonempty ι] : (completeConsensus ι).trace = 1 := by
  simp [trace]

section Decidable

variable [DecidableEq ι]

/-- `Matrix.consensusProjMatrix ι` equals `1 - Matrix.completeConsensus ι`. -/
theorem consensusProjMatrix_eq_one_sub_completeConsensus :
    consensusProjMatrix ι = 1 - completeConsensus ι := by
  rw [completeConsensus_eq_one_sub_consensusProjMatrix, sub_sub_cancel]

/-- Orthogonal projectors `consensusProjMatrix ι` and `completeConsensus ι` annihilate on the
left. -/
@[simp] theorem consensusProjMatrix_mul_completeConsensus :
    consensusProjMatrix ι * completeConsensus ι = 0 := by
  rw [consensusProjMatrix_eq_one_sub_completeConsensus, sub_mul, one_mul,
    completeConsensus_mul_self, sub_self]

/-- Orthogonal projectors `completeConsensus ι` and `consensusProjMatrix ι` annihilate on the
right. -/
@[simp] theorem completeConsensus_mul_consensusProjMatrix :
    completeConsensus ι * consensusProjMatrix ι = 0 := by
  rw [consensusProjMatrix_eq_one_sub_completeConsensus, mul_sub, mul_one,
    completeConsensus_mul_self, sub_self]

end Decidable

end CompleteConsensusComplements

/-! ### 2. Balanced Consensus Weight Matrices -/

section BalancedConsensus

/-- A real `ι × ι` matrix `W` is a *balanced consensus* matrix if both its rows and columns have
unit sum (`W *ᵥ 1 = 1 ∧ 1 ᵥ* W = 1`), without requiring entrywise nonnegativity. -/
@[expose]
def IsBalancedConsensus {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) : Prop :=
  W *ᵥ 1 = 1 ∧ 1 ᵥ* W = 1

variable {ι : Type*} [Fintype ι]

/-- Definitional expansion of `Matrix.IsBalancedConsensus`. -/
theorem isBalancedConsensus_def (W : Matrix ι ι ℝ) :
    W.IsBalancedConsensus ↔ W *ᵥ 1 = 1 ∧ 1 ᵥ* W = 1 := Iff.rfl

/-- Simp and grind characterization of `Matrix.IsBalancedConsensus`. -/
@[simp, grind =] theorem isBalancedConsensus_iff {W : Matrix ι ι ℝ} :
    W.IsBalancedConsensus ↔ W *ᵥ 1 = 1 ∧ 1 ᵥ* W = 1 := Iff.rfl

/-- Row-sum and column-sum characterization of `Matrix.IsBalancedConsensus`. -/
theorem isBalancedConsensus_iff_sum {W : Matrix ι ι ℝ} :
    W.IsBalancedConsensus ↔ (∀ i, ∑ j, W i j = 1) ∧ ∀ j, ∑ i, W i j = 1 := by
  simp [funext_iff, mulVec, vecMul, dotProduct]

namespace IsBalancedConsensus

/-- Right consensus fixed-point equation `W *ᵥ 1 = 1`. -/
theorem mulVec_one {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) : W *ᵥ 1 = 1 := hW.1

/-- Left balance equation `1 ᵥ* W = 1`. -/
theorem one_vecMul {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) : 1 ᵥ* W = 1 := hW.2

/-- Every doubly stochastic real matrix is a balanced consensus matrix. -/
theorem of_mem_doublyStochastic [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) : W.IsBalancedConsensus :=
  ⟨mulVec_one_of_mem_doublyStochastic hW, one_vecMul_of_mem_doublyStochastic hW⟩

/-- Balanced consensus matrices are closed under matrix multiplication. -/
theorem mul {W₁ W₂ : Matrix ι ι ℝ} (h₁ : W₁.IsBalancedConsensus)
    (h₂ : W₂.IsBalancedConsensus) : (W₁ * W₂).IsBalancedConsensus :=
  ⟨by rw [← mulVec_mulVec, h₂.1, h₁.1], by rw [← vecMul_vecMul, h₁.2, h₂.2]⟩

/-- Balanced consensus matrices are closed under transposition. -/
theorem transpose {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) : Wᵀ.IsBalancedConsensus :=
  ⟨by rw [← vecMul_transpose, transpose_transpose, hW.2],
    by rw [← mulVec_transpose, transpose_transpose, hW.1]⟩

/-- The uniform averaging matrix `Matrix.completeConsensus ι` is a balanced consensus matrix. -/
theorem completeConsensus : (Matrix.completeConsensus ι).IsBalancedConsensus :=
  ⟨Matrix.completeConsensus_mulVec_one, Matrix.one_vecMul_completeConsensus⟩

/-- The identity matrix is a balanced consensus matrix. -/
theorem one [DecidableEq ι] : (1 : Matrix ι ι ℝ).IsBalancedConsensus :=
  ⟨one_mulVec 1, vecMul_one 1⟩

/-- Every natural power of a balanced consensus matrix is a balanced consensus matrix. -/
theorem pow [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) (k : ℕ) :
    (W ^ k).IsBalancedConsensus := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul hW

/-- Right absorption of `Matrix.completeConsensus ι` by a balanced consensus matrix. -/
theorem mul_completeConsensus {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) :
    W * Matrix.completeConsensus ι = Matrix.completeConsensus ι := by
  ext i j; simp [Matrix.mul_apply, ← Finset.sum_mul, (isBalancedConsensus_iff_sum.mp hW).1 i]

/-- Left absorption of `Matrix.completeConsensus ι` by a balanced consensus matrix. -/
theorem completeConsensus_mul {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) :
    Matrix.completeConsensus ι * W = Matrix.completeConsensus ι := by
  rw [← transpose_inj, transpose_mul, transpose_completeConsensus,
    hW.transpose.mul_completeConsensus]

/-- Left multiplication by `Matrix.consensusProjMatrix ι` gives
`W - Matrix.completeConsensus ι`. -/
theorem consensusProj_mul_eq [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) :
    consensusProjMatrix ι * W = W - Matrix.completeConsensus ι := by
  rw [consensusProjMatrix_eq_one_sub_completeConsensus, sub_mul, one_mul, hW.completeConsensus_mul]

/-- Right multiplication by `Matrix.consensusProjMatrix ι` gives
`W - Matrix.completeConsensus ι`. -/
theorem mul_consensusProj_eq [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) :
    W * consensusProjMatrix ι = W - Matrix.completeConsensus ι := by
  rw [consensusProjMatrix_eq_one_sub_completeConsensus, mul_sub, mul_one, hW.mul_completeConsensus]

/-- Applying a balanced consensus matrix preserves the coordinate sum of any real vector. -/
theorem sum_mulVec {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus) (x : ι → ℝ) :
    ∑ i, (W *ᵥ x) i = ∑ i, x i := by
  calc ∑ i, (W *ᵥ x) i = 1 ⬝ᵥ (W *ᵥ x) := by simp [dotProduct]
    _ = (1 ᵥ* W) ⬝ᵥ x := dotProduct_mulVec 1 W x
    _ = 1 ⬝ᵥ x := by rw [hW.2]
    _ = ∑ i, x i := by simp [dotProduct]

end IsBalancedConsensus

end BalancedConsensus

/-! ### 3. Kronecker Consensus/Disagreement Splitting and Operator-Norm Contraction -/

section KroneckerSplitting

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- At each node `i`, `kronIdMap (completeConsensus ι) x` evaluates to `(card ι)⁻¹ • ∑ j, x j`. -/
theorem kronIdMap_completeConsensus_apply (x : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    kronIdMap (completeConsensus ι) x i = (Fintype.card ι : ℝ)⁻¹ • ∑ j, x j := by
  rw [kronIdMap_apply, Finset.smul_sum]; simp only [completeConsensus_apply]

/-- `kronIdMap (completeConsensus ι)` annihilates every disagreement vector
`x - kronIdMap (completeConsensus ι) x`. -/
@[simp] theorem kronIdMap_completeConsensus_sub_self (x : PiLp 2 fun _ : ι ↦ E) :
    kronIdMap (completeConsensus ι) (x - kronIdMap (completeConsensus ι) x) = 0 := by
  rw [map_sub, ← LinearMap.comp_apply, ← kronIdMap_mul, completeConsensus_mul_self, sub_self]

/-- Orthogonality between `kronIdMap (completeConsensus ι) x` and the disagreement residual
`x - kronIdMap (completeConsensus ι) x` in `PiLp 2 (fun _ : ι ↦ E)`. -/
theorem inner_kronIdMap_completeConsensus_sub (x : PiLp 2 fun _ : ι ↦ E) :
    ⟪kronIdMap (completeConsensus ι) x, x - kronIdMap (completeConsensus ι) x⟫_ℝ = 0 := by
  rw [inner_kronIdMap_left, transpose_completeConsensus, kronIdMap_completeConsensus_sub_self,
    inner_zero_right]

/-- Pythagorean decomposition of `‖x‖ ^ 2` into consensus and disagreement components. -/
theorem norm_sq_eq_completeConsensus_add_sub (x : PiLp 2 fun _ : ι ↦ E) :
    ‖x‖ ^ 2 =
      ‖kronIdMap (completeConsensus ι) x‖ ^ 2 + ‖x - kronIdMap (completeConsensus ι) x‖ ^ 2 := by
  conv_lhs => rw [← add_sub_cancel (kronIdMap (completeConsensus ι) x) x]
  rw [norm_add_sq_real, inner_kronIdMap_completeConsensus_sub, mul_zero, add_zero]

/-- Balanced consensus Kronecker lifts preserve `kronIdMap (completeConsensus ι) x`. -/
theorem kronIdMap_completeConsensus_eq_of_isBalancedConsensus {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (x : PiLp 2 fun _ : ι ↦ E) :
    kronIdMap (completeConsensus ι) (kronIdMap W x) = kronIdMap (completeConsensus ι) x := by
  rw [← LinearMap.comp_apply, ← kronIdMap_mul, hW.completeConsensus_mul]

/-- For balanced consensus `W`, the disagreement residual after `kronIdMap W` equals
`kronIdMap (W - completeConsensus ι) (x - kronIdMap (completeConsensus ι) x)`. -/
theorem kronIdMap_sub_completeConsensus_eq {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    (x : PiLp 2 fun _ : ι ↦ E) :
    kronIdMap (W - completeConsensus ι) (x - kronIdMap (completeConsensus ι) x) =
      kronIdMap W x - kronIdMap (completeConsensus ι) x := by
  rw [kronIdMap_sub, LinearMap.sub_apply, map_sub, kronIdMap_completeConsensus_sub_self, sub_zero,
    ← LinearMap.comp_apply, ← kronIdMap_mul, hW.mul_completeConsensus]

section SpectralNorm

variable [DecidableEq ι]

/-- For any square real matrix `A`, `‖toEuclideanCLM A‖ ^ 2 • 1 - Aᵀ * A` is positive
semidefinite. -/
theorem l2OpNorm_sq_sub_mul_transpose_posSemidef (A : Matrix ι ι ℝ) :
    (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef := by
  have hAA : (Aᵀ * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_one.smul (IsSelfAdjoint.all _)).sub hAA) fun v ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hsq : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A u‖ ^ 2 ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm u) 2
  have hu : ‖u‖ ^ 2 = v ⬝ᵥ v := by rw [PiLp.norm_sq_eq_of_L2]; simp [u, dotProduct, sq]
  have hAu : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A u‖ ^ 2 = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [toEuclideanCLM_toLp, PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  have hquad : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hu, hAu] at hsq
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hquad]
  linarith

/-- The Euclidean `ℓ²` operator norm of `Matrix.consensusProjMatrix ι` is at most `1`. -/
theorem l2OpNorm_consensusProjMatrix_le_one :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  have hsq : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hproj : (consensusProjMatrix ι *ᵥ u.ofLp) ⬝ᵥ (consensusProjMatrix ι *ᵥ u.ofLp) =
        u.ofLp ⬝ᵥ (consensusProjMatrix ι *ᵥ u.ofLp) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_consensusProjMatrix, mulVec_mulVec,
        consensusProjMatrix_mul_self, dotProduct_comm]
    have hdot : ∑ i, ‖(toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι) u).ofLp i‖ ^ 2 =
        (consensusProjMatrix ι *ᵥ u.ofLp) ⬝ᵥ (consensusProjMatrix ι *ᵥ u.ofLp) := by
      simp [dotProduct, sq]
    have hudot : ∑ i, ‖u.ofLp i‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by simp [dotProduct, sq]
    rw [hdot, hproj, dotProduct_consensusProjMatrix_mulVec_eq_sub, hudot]
    linarith [sq_nonneg (consensusUnitVec ι ⬝ᵥ u.ofLp)]
  simpa using le_of_sq_le_sq hsq (norm_nonneg u)

/-- On a nontrivial finite type, `Matrix.consensusProjMatrix ι` has `ℓ²` operator norm `1`. -/
@[simp] theorem l2OpNorm_consensusProjMatrix [Nontrivial ι] :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι)‖ = 1 := by
  refine le_antisymm l2OpNorm_consensusProjMatrix_le_one ?_
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let v : ι → ℝ := Pi.single i₀ 1 - Pi.single i₁ 1
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hfix : consensusProjMatrix ι *ᵥ v = v := by
    ext i; rw [consensusProjMatrix_mulVec_apply, show ∑ j, v j = 0 by simp [v], zero_div, sub_zero]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hi₀ : u.ofLp i₀ = 0 := congrFun (congrArg WithLp.ofLp h0) i₀; simp [u, v, hne] at hi₀
  have hbound : ‖u‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι)‖ * ‖u‖ := by
    have hle := (toEuclideanCLM (n := ι) (𝕜 := ℝ) (consensusProjMatrix ι)).le_opNorm u
    rwa [toEuclideanCLM_toLp, hfix] at hle
  exact (le_mul_iff_one_le_left hu_pos).mp hbound

/-- Kronecker operator-norm bound `‖kronIdMap A x‖ ≤ ‖toEuclideanCLM A‖ * ‖x‖`. -/
theorem norm_kronIdMap_le_l2OpNorm_mul_norm (A : Matrix ι ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap A x‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ * ‖x‖ :=
  norm_kronIdMap_le_of_mul_transpose (norm_nonneg _)
    (l2OpNorm_sq_sub_mul_transpose_posSemidef A) x

/-- Kronecker operator-norm bound in terms of `(toEuclideanLin A).singularValues 0`. -/
theorem norm_kronIdMap_le_singularValues_zero_mul_norm (A : Matrix ι ι ℝ)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap A x‖ ≤ (toEuclideanLin A).singularValues 0 * ‖x‖ := by
  rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin A)]
  exact norm_kronIdMap_le_l2OpNorm_mul_norm A x

/-- Consensus-preserving squared contraction inequality for balanced consensus `W`. -/
theorem norm_kronIdMap_sq_le_of_isBalancedConsensus {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap W x‖ ^ 2 ≤ ‖kronIdMap (completeConsensus ι) x‖ ^ 2 +
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 *
          ‖x - kronIdMap (completeConsensus ι) x‖ ^ 2 := by
  have hsplit := norm_sq_eq_completeConsensus_add_sub (kronIdMap W x)
  rw [kronIdMap_completeConsensus_eq_of_isBalancedConsensus hW x,
    ← kronIdMap_sub_completeConsensus_eq hW x] at hsplit
  have hdis : ‖kronIdMap (W - completeConsensus ι) (x - kronIdMap (completeConsensus ι) x)‖ ^ 2 ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 *
        ‖x - kronIdMap (completeConsensus ι) x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_kronIdMap_le_l2OpNorm_mul_norm (W - completeConsensus ι) _) 2
  linarith

/-- Nonexpansiveness `‖kronIdMap W x‖ ≤ ‖x‖` when
`‖toEuclideanCLM (W - completeConsensus ι)‖ ≤ 1`. -/
theorem norm_kronIdMap_le_of_isBalancedConsensus {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    (hσ : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ≤ 1)
    (x : PiLp 2 fun _ : ι ↦ E) : ‖kronIdMap W x‖ ≤ ‖x‖ := by
  have hσ_sq : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hσ 2
  have hmul := mul_le_of_le_one_left (sq_nonneg ‖x - kronIdMap (completeConsensus ι) x‖) hσ_sq
  have hsq : ‖kronIdMap W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_kronIdMap_sq_le_of_isBalancedConsensus hW x,
      norm_sq_eq_completeConsensus_add_sub x, hmul]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Sharp operator-norm bound for `W - 1` on `x - kronIdMap (completeConsensus ι) x`. -/
theorem norm_kronIdMap_sub_one_le (W : Matrix ι ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap (W - 1) (x - kronIdMap (completeConsensus ι) x)‖ ≤
      (1 + ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖) *
        ‖x - kronIdMap (completeConsensus ι) x‖ := by
  set d : PiLp 2 fun _ : ι ↦ E := x - kronIdMap (completeConsensus ι) x
  have heq : kronIdMap (W - 1) d = kronIdMap (W - completeConsensus ι) d - d := by
    rw [kronIdMap_sub, kronIdMap_sub, LinearMap.sub_apply, LinearMap.sub_apply, kronIdMap_id,
      LinearMap.id_apply, kronIdMap_completeConsensus_sub_self, sub_zero]
  calc ‖kronIdMap (W - 1) d‖ = ‖kronIdMap (W - completeConsensus ι) d - d‖ := by rw [heq]
    _ ≤ ‖kronIdMap (W - completeConsensus ι) d‖ + ‖d‖ := norm_sub_le _ _
    _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ * ‖d‖ + ‖d‖ :=
        add_le_add_left (norm_kronIdMap_le_l2OpNorm_mul_norm (W - completeConsensus ι) d) _
    _ = (1 + ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖) * ‖d‖ := by ring

end SpectralNorm

end KroneckerSplitting

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Non-symmetric lazy directed `3`-cycle doubly stochastic matrix on `Fin 3` with weights `1 / 2`
on `j = i` and `j = i + 1`. -/
@[expose]
noncomputable def lazyDirectedCycleFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0

/-- Definitional expansion of `Matrix.lazyDirectedCycleFin3`. -/
theorem lazyDirectedCycleFin3_def :
    lazyDirectedCycleFin3 =
      Matrix.of fun i j : Fin 3 ↦ if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0 := rfl

/-- Entry formula for `Matrix.lazyDirectedCycleFin3`. -/
@[simp] theorem lazyDirectedCycleFin3_apply (i j : Fin 3) :
    lazyDirectedCycleFin3 i j = if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0 := rfl

/-- `Matrix.lazyDirectedCycleFin3` is doubly stochastic. -/
theorem lazyDirectedCycleFin3_mem_doublyStochastic :
    lazyDirectedCycleFin3 ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [lazyDirectedCycleFin3, of_apply]; split_ifs <;> norm_num
  · fin_cases i <;> simp [lazyDirectedCycleFin3, Fin.sum_univ_three] <;> norm_num
  · fin_cases j <;> simp [lazyDirectedCycleFin3, Fin.sum_univ_three] <;> norm_num

/-- `Matrix.lazyDirectedCycleFin3` is a balanced consensus matrix. -/
theorem isBalancedConsensus_lazyDirectedCycleFin3 : lazyDirectedCycleFin3.IsBalancedConsensus :=
  IsBalancedConsensus.of_mem_doublyStochastic lazyDirectedCycleFin3_mem_doublyStochastic

/-- `Matrix.lazyDirectedCycleFin3` is genuinely non-symmetric (`W 0 1 = 1 / 2 ≠ 0 = W 1 0`). -/
theorem not_isSymm_lazyDirectedCycleFin3 : ¬ lazyDirectedCycleFin3.IsSymm := fun hsymm ↦ by
  have h01 := congrFun (congrFun hsymm 0) 1; simp [lazyDirectedCycleFin3] at h01

private lemma lazyDirectedCycleFin3_sub_gram :
    (lazyDirectedCycleFin3 - completeConsensus (Fin 3))ᵀ *
        (lazyDirectedCycleFin3 - completeConsensus (Fin 3)) =
      (1 / 4 : ℝ) • consensusProjMatrix (Fin 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lazyDirectedCycleFin3, Function.swap, Matrix.mul_apply, Fin.sum_univ_three,
      consensusProjMatrix_apply] <;> norm_num

/-- `lazyDirectedCycleFin3 - completeConsensus (Fin 3)` has exact Euclidean `ℓ²` operator norm
`1 / 2`. -/
theorem l2OpNorm_lazyDirectedCycleFin3_sub_completeConsensus :
    ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
        (lazyDirectedCycleFin3 - completeConsensus (Fin 3))‖ = 1 / 2 := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := lazyDirectedCycleFin3 - completeConsensus (Fin 3)
  set T := toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M
  have hstar : toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Mᵀ * M) = star T * T := by
    have hMs : Mᵀ = star M := by
      rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [hMs, map_mul, map_star]
  have hsq : ‖T‖ * ‖T‖ = 1 / 4 := by
    calc ‖T‖ * ‖T‖ = ‖star T * T‖ := (CStarRing.norm_star_mul_self (x := T)).symm
      _ = ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Mᵀ * M)‖ := by rw [← hstar]
      _ = ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) ((1 / 4 : ℝ) • consensusProjMatrix (Fin 3))‖ := by
            rw [lazyDirectedCycleFin3_sub_gram]
      _ = 1 / 4 := by rw [map_smul, norm_smul, l2OpNorm_consensusProjMatrix]; norm_num
  nlinarith [norm_nonneg T]

/-- Strict spectral gap
`‖toEuclideanCLM (lazyDirectedCycleFin3 - completeConsensus (Fin 3))‖ < 1`. -/
theorem l2OpNorm_lazyDirectedCycleFin3_sub_completeConsensus_lt_one :
    ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
        (lazyDirectedCycleFin3 - completeConsensus (Fin 3))‖ < 1 := by
  rw [l2OpNorm_lazyDirectedCycleFin3_sub_completeConsensus]; norm_num

/-- Strict contraction of `lazyDirectedCycleFin3` on every nonzero disagreement vector. -/
theorem norm_kronIdMap_lazyDirectedCycleFin3_sub_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : PiLp 2 fun _ : Fin 3 ↦ E}
    (hx : x ≠ kronIdMap (completeConsensus (Fin 3)) x) :
    ‖kronIdMap lazyDirectedCycleFin3 x - kronIdMap (completeConsensus (Fin 3)) x‖ <
      ‖x - kronIdMap (completeConsensus (Fin 3)) x‖ := by
  have hd_pos : 0 < ‖x - kronIdMap (completeConsensus (Fin 3)) x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [← kronIdMap_sub_completeConsensus_eq isBalancedConsensus_lazyDirectedCycleFin3 x]
  have hle := norm_kronIdMap_le_l2OpNorm_mul_norm
    (lazyDirectedCycleFin3 - completeConsensus (Fin 3))
    (x - kronIdMap (completeConsensus (Fin 3)) x)
  rw [l2OpNorm_lazyDirectedCycleFin3_sub_completeConsensus] at hle
  linarith

/-- A row-stochastic matrix with non-unit column sums is not a balanced consensus matrix. -/
theorem not_isBalancedConsensus_colZeroFin2 :
    ¬ (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0).IsBalancedConsensus := fun h ↦ by
  have hcol := (isBalancedConsensus_iff_sum.mp h).2 0; simp at hcol

/-- Near-bipartite `2 × 2` doubly stochastic gossip matrix with diagonal entries `0.01` and
off-diagonal entries `0.99`. -/
@[expose]
noncomputable def nearBipartiteGossipFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (0.01 : ℝ) else 0.99

/-- Definitional expansion of `Matrix.nearBipartiteGossipFin2`. -/
theorem nearBipartiteGossipFin2_def :
    nearBipartiteGossipFin2 = Matrix.of fun i j : Fin 2 ↦ if i = j then (0.01 : ℝ) else 0.99 := rfl

/-- Entry formula for `Matrix.nearBipartiteGossipFin2`. -/
@[simp] theorem nearBipartiteGossipFin2_apply (i j : Fin 2) :
    nearBipartiteGossipFin2 i j = if i = j then (0.01 : ℝ) else 0.99 := rfl

/-- `Matrix.nearBipartiteGossipFin2` is doubly stochastic. -/
theorem nearBipartiteGossipFin2_mem_doublyStochastic :
    nearBipartiteGossipFin2 ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [nearBipartiteGossipFin2, of_apply]; split_ifs <;> norm_num
  · fin_cases i <;> simp [nearBipartiteGossipFin2, Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;> simp [nearBipartiteGossipFin2, Fin.sum_univ_two] <;> norm_num

/-- `Matrix.nearBipartiteGossipFin2` is a balanced consensus matrix. -/
theorem isBalancedConsensus_nearBipartiteGossipFin2 :
    nearBipartiteGossipFin2.IsBalancedConsensus :=
  IsBalancedConsensus.of_mem_doublyStochastic nearBipartiteGossipFin2_mem_doublyStochastic

private lemma nearBipartiteGossipFin2_sub_completeConsensus_eq :
    nearBipartiteGossipFin2 - completeConsensus (Fin 2) =
      (-0.98 : ℝ) • consensusProjMatrix (Fin 2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nearBipartiteGossipFin2, consensusProjMatrix_apply] <;> norm_num

/-- `nearBipartiteGossipFin2 - completeConsensus (Fin 2)` has exact Euclidean `ℓ²` operator norm
`0.98`. -/
theorem l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus :
    ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (nearBipartiteGossipFin2 - completeConsensus (Fin 2))‖ = 0.98 := by
  rw [nearBipartiteGossipFin2_sub_completeConsensus_eq, map_smul, norm_smul,
    l2OpNorm_consensusProjMatrix]; norm_num

/-- `nearBipartiteGossipFin2` satisfies
`‖toEuclideanCLM (W - completeConsensus (Fin 2))‖ < 1`. -/
theorem l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus_lt_one :
    ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (nearBipartiteGossipFin2 - completeConsensus (Fin 2))‖ < 1 := by
  rw [l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus]; norm_num

/-- Canonical nonzero disagreement vector `(1, -1)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def disagreementVecFin2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1

/-- Definitional expansion of `Matrix.disagreementVecFin2`. -/
theorem disagreementVecFin2_def :
    disagreementVecFin2 = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1 := rfl

/-- Coordinate formula for `Matrix.disagreementVecFin2`. -/
@[simp] theorem disagreementVecFin2_apply (i : Fin 2) :
    disagreementVecFin2 i = if i = 0 then (1 : ℝ) else -1 := rfl

/-- `Matrix.disagreementVecFin2` has zero consensus mean and Euclidean norm `√2`. -/
theorem kronIdMap_completeConsensus_disagreementVecFin2 :
    kronIdMap (completeConsensus (Fin 2)) disagreementVecFin2 = 0 ∧
      ‖disagreementVecFin2‖ = Real.sqrt 2 := by
  refine ⟨?_, ?_⟩
  · ext i; rw [kronIdMap_completeConsensus_apply]; simp [disagreementVecFin2, Fin.sum_univ_two]
  · have hsq : ‖disagreementVecFin2‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [disagreementVecFin2]; norm_num
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsq.symm).symm

/-- On `Matrix.disagreementVecFin2`, `nearBipartiteGossipFin2 - 1` scales the Euclidean norm by
exact factor `1.98`, attaining `1 + ‖toEuclideanCLM (W - completeConsensus (Fin 2))‖`. -/
theorem norm_nearBipartiteGossipFin2_sub_one_mulVec :
    ‖WithLp.toLp 2 ((nearBipartiteGossipFin2 - 1) *ᵥ disagreementVecFin2.ofLp)‖ =
      1.98 * ‖disagreementVecFin2‖ := by
  have heig : WithLp.toLp 2 ((nearBipartiteGossipFin2 - 1) *ᵥ disagreementVecFin2.ofLp) =
      (-1.98 : ℝ) • disagreementVecFin2 := by
    ext i; fin_cases i <;>
      simp [nearBipartiteGossipFin2, disagreementVecFin2, mulVec, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  rw [heig, norm_smul]; norm_num

/-- Despite `‖toEuclideanCLM (nearBipartiteGossipFin2 - completeConsensus (Fin 2))‖ < 1`, the
Euclidean norm `‖(W - 1) *ᵥ v‖` strictly exceeds `√2 * ‖v‖` on `Matrix.disagreementVecFin2`. -/
theorem sqrt_two_mul_lt_norm_nearBipartiteGossipFin2_sub_one :
    Real.sqrt 2 * ‖disagreementVecFin2‖ <
      ‖WithLp.toLp 2 ((nearBipartiteGossipFin2 - 1) *ᵥ disagreementVecFin2.ofLp)‖ := by
  rw [norm_nearBipartiteGossipFin2_sub_one_mulVec]
  have hv_pos : 0 < ‖disagreementVecFin2‖ := by
    rw [kronIdMap_completeConsensus_disagreementVecFin2.2]; exact Real.sqrt_pos.mpr zero_lt_two
  have hlt : Real.sqrt 2 < 1.98 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact mul_lt_mul_of_pos_right hlt hv_pos

end Witnesses

end Matrix
