module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Abstract Operator Spaces and Ruan's Matrix Norm Axioms

Matrix-normed calculus of abstract operator spaces over an `RCLike` field `𝕜` (`ℝ` or `ℂ`) in the
sense of Ruan (1988): scalar-matrix Euclidean operator norms, bimodule actions, block direct sums,
Ruan's axioms `(R₁)`–`(R₂)`, invariance/embedding bounds, and the normed space `OpMatrix 𝕜 m n E`.

## Main declarations

- `Matrix.toEuclideanRectCLM`, `Matrix.l2OpNorm`, `Matrix.opSMulLeft`, `Matrix.opSMulRight`,
  `Matrix.opBimodule`, `Matrix.finBlockDiag`, `Matrix.conjTranspose_finBlockDiag`,
  `Matrix.finBlockDiag_mul`, `Matrix.finBlockDiag_diagonal`, `Matrix.finBlockDiag_one_one`:
  Euclidean scalar-matrix operator norm, bimodule actions, and block-diagonal calculus.
- `OperatorSpace`, `OperatorSpace.embedMatrix`, `OperatorSpace.padMatrix`: Ruan's operator space
  typeclass and isometric zero-extension along arbitrary index injections and upper-left padding.
- `OpMatrix`, `OpMatrix.ofMatrixL`, `OpMatrix.embedMatrixₗᵢ`: normed `𝕜`-space wrapper on
  `Matrix (Fin m) (Fin n) E`, product-topology continuous linear equivalence, and completeness.

## References

* Junhyung Lyle Kim, George Kollias, Amir Kalev, Ken X. Wei, Anastasios Kyrillidis, *Fast
  quantum state reconstruction via accelerated non-convex programming*, arXiv:2104.07006 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped ENNReal NNReal Matrix

/-! ### Scalar Matrix Euclidean Operator Norm, Bimodule Action, and Block-Diagonal Calculus -/

namespace Matrix
section L2OpNorm
variable {𝕜 l m n : Type*} [RCLike 𝕜]
/-- The Euclidean (`ℓ²` to `ℓ²`) operator norm of a rectangular scalar matrix `α : Matrix m n 𝕜`,
defined as the operator norm of `EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m`. -/
noncomputable def l2OpNorm [Fintype m] [Fintype n] [DecidableEq n] (α : Matrix m n 𝕜) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap α‖

/-- Definitional unfolding of `Matrix.l2OpNorm` as the operator norm on Euclidean spaces. -/
lemma l2OpNorm_def [Fintype m] [Fintype n] [DecidableEq n] (α : Matrix m n 𝕜) :
    l2OpNorm α = ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap α‖ := rfl

/-- Continuous linear map on Euclidean spaces represented by a rectangular scalar matrix
`α : Matrix m n 𝕜`, sending `EuclideanSpace 𝕜 n` to `EuclideanSpace 𝕜 m`. -/
noncomputable abbrev toEuclideanRectCLM [Fintype m] [Fintype n] [DecidableEq n]
    (α : Matrix m n 𝕜) : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
  (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap α

/-- The identity scalar matrix has `Matrix.l2OpNorm` at most `1` (including empty index types). -/
lemma l2OpNorm_one_le [Fintype n] [DecidableEq n] : l2OpNorm (1 : Matrix n n 𝕜) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_one_le
section FixedDim
variable [Fintype m] [Fintype n] [DecidableEq n]
/-- The zero scalar matrix has Euclidean operator norm `0`. -/
@[simp] lemma l2OpNorm_zero : l2OpNorm (0 : Matrix m n 𝕜) = 0 := by simp [l2OpNorm_def]

/-- Negation preserves `Matrix.l2OpNorm`. -/
@[simp] lemma l2OpNorm_neg (α : Matrix m n 𝕜) : l2OpNorm (-α) = l2OpNorm α := by simp [l2OpNorm_def]

/-- The Euclidean operator norm `Matrix.l2OpNorm` is nonnegative. -/
@[simp] lemma l2OpNorm_nonneg (α : Matrix m n 𝕜) : 0 ≤ l2OpNorm α := norm_nonneg _

/-- A scalar matrix has Euclidean operator norm `0` if and only if it is the zero matrix. -/
@[simp] lemma l2OpNorm_eq_zero_iff (α : Matrix m n 𝕜) : l2OpNorm α = 0 ↔ α = 0 := by
  rw [l2OpNorm_def, norm_eq_zero]
  exact ((Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap).map_eq_zero_iff

/-- Scalar homogeneity of `Matrix.l2OpNorm`. -/
@[simp] lemma l2OpNorm_smul (c : 𝕜) (α : Matrix m n 𝕜) :
    l2OpNorm (c • α) = ‖c‖ * l2OpNorm α := by rw [l2OpNorm_def, l2OpNorm_def, map_smul, norm_smul]

/-- Triangle inequality for `Matrix.l2OpNorm`. -/
lemma l2OpNorm_add_le (α β : Matrix m n 𝕜) : l2OpNorm (α + β) ≤ l2OpNorm α + l2OpNorm β := by
  rw [l2OpNorm_def, l2OpNorm_def, l2OpNorm_def, map_add]; exact norm_add_le _ _

/-- Every entry of a scalar matrix is bounded in norm by `Matrix.l2OpNorm`. -/
lemma norm_entry_le_l2OpNorm (α : Matrix m n 𝕜) (i : m) (j : n) : ‖α i j‖ ≤ l2OpNorm α := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.norm_apply_le_l2_opNorm α i j

private lemma l2OpNorm_conjTranspose_mul_self (α : Matrix m n 𝕜) :
    l2OpNorm (αᴴ * α) = l2OpNorm α * l2OpNorm α := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose_mul_self α

private lemma l2OpNorm_map_star_le (α : Matrix m n 𝕜) : l2OpNorm (α.map star) ≤ l2OpNorm α := by
  rw [l2OpNorm_def, l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (toEuclideanRectCLM (α.map star))
    (norm_nonneg (toEuclideanRectCLM α)) fun x ↦ ?_
  let xs : EuclideanSpace 𝕜 n := WithLp.toLp 2 (star x.ofLp)
  have hxs : ‖xs‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, xs])
  have hT : ‖toEuclideanRectCLM (α.map star) x‖ = ‖toEuclideanRectCLM α xs‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (toEuclideanRectCLM (α.map star) x).ofLp i =
          star ((toEuclideanRectCLM α xs).ofLp i) := by
        simp [xs, Matrix.mulVec, dotProduct]
      change ‖(toEuclideanRectCLM (α.map star) x).ofLp i‖ ^ 2 =
        ‖(toEuclideanRectCLM α xs).ofLp i‖ ^ 2
      rw [hi, norm_star]
  rw [hT, ← hxs]; exact (toEuclideanRectCLM α).le_opNorm xs

/-- An isometry matrix satisfying `Uᴴ * U = 1` has Euclidean operator norm at most `1`. -/
lemma l2OpNorm_le_one_of_conjTranspose_mul_self {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) :
    l2OpNorm U ≤ 1 := by
  refine (sq_le_sq₀ (l2OpNorm_nonneg U) zero_le_one).mp ?_
  rw [sq, ← l2OpNorm_conjTranspose_mul_self, hU, one_pow]; exact l2OpNorm_one_le
end FixedDim
/-- Submultiplicativity of `Matrix.l2OpNorm` under rectangular matrix multiplication. -/
lemma l2OpNorm_mul_le [Fintype l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (α : Matrix l m 𝕜) (β : Matrix m n 𝕜) : l2OpNorm (α * β) ≤ l2OpNorm α * l2OpNorm β := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_mul α β

/-- Conjugate transposition preserves `Matrix.l2OpNorm`. -/
@[simp] lemma l2OpNorm_conjTranspose [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (α : Matrix m n 𝕜) : l2OpNorm αᴴ = l2OpNorm α := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose α

/-- Transposition preserves `Matrix.l2OpNorm`. -/
@[simp] lemma l2OpNorm_transpose [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (α : Matrix m n 𝕜) : l2OpNorm αᵀ = l2OpNorm α := by
  have hstar : l2OpNorm (α.map star) = l2OpNorm α := le_antisymm (l2OpNorm_map_star_le α) <| by
    have h := l2OpNorm_map_star_le (α.map star)
    have h2 : (α.map star).map star = α := by ext; simp
    rwa [h2] at h
  have h : αᵀ = (α.map star)ᴴ := by ext; simp
  rw [h, l2OpNorm_conjTranspose, hstar]

/-- The identity matrix on a nonempty finite index type has Euclidean operator norm `1`. -/
@[simp] lemma l2OpNorm_one [Fintype n] [DecidableEq n] [Nonempty n] :
    l2OpNorm (1 : Matrix n n 𝕜) = 1 :=
  le_antisymm l2OpNorm_one_le <| by
    obtain ⟨i⟩ := ‹Nonempty n›; simpa using norm_entry_le_l2OpNorm (1 : Matrix n n 𝕜) i i

/-- A single-entry scalar matrix `Matrix.single i j c` has Euclidean operator norm `‖c‖`. -/
@[simp] lemma l2OpNorm_single [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (i : m) (j : n) (c : 𝕜) : l2OpNorm (Matrix.single i j c) = ‖c‖ := by
  refine le_antisymm ?_ (by simpa using norm_entry_le_l2OpNorm (Matrix.single i j c) i j)
  rw [l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (toEuclideanRectCLM (Matrix.single i j c))
    (norm_nonneg c) fun x ↦ ?_
  have hTx : toEuclideanRectCLM (Matrix.single i j c) x =
      (PiLp.single 2 i (c * x.ofLp j) : EuclideanSpace 𝕜 m) := by
    ext i'
    change (Matrix.single i j c *ᵥ x.ofLp) i' =
      (PiLp.single 2 i (c * x.ofLp j) : EuclideanSpace 𝕜 m).ofLp i'
    rw [Matrix.single_mulVec, PiLp.ofLp_single]; by_cases h : i' = i <;> simp [h]
  rw [hTx, PiLp.norm_single, norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg c)

private lemma l2OpNorm_reindex_le {m' n' : Type*} [Fintype m] [Fintype m']
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (α : Matrix m n 𝕜) :
    l2OpNorm (Matrix.reindex e₁ e₂ α) ≤ l2OpNorm α := by
  rw [l2OpNorm_def, l2OpNorm_def]
  let U₁ := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₁
  let U₂ := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₂
  refine ContinuousLinearMap.opNorm_le_bound (toEuclideanRectCLM (Matrix.reindex e₁ e₂ α))
    (norm_nonneg (toEuclideanRectCLM α)) fun x' ↦ ?_
  have hT' : toEuclideanRectCLM (Matrix.reindex e₁ e₂ α) x' =
      U₁ (toEuclideanRectCLM α (U₂.symm x')) := by
    ext i'
    change (Matrix.reindex e₁ e₂ α *ᵥ x'.ofLp) i' = (α *ᵥ (U₂.symm x').ofLp) (e₁.symm i')
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e₂.symm _ _ fun j' ↦ by simp [U₂]
  rw [hT', U₁.norm_map]
  exact ((toEuclideanRectCLM α).le_opNorm (U₂.symm x')).trans_eq (by rw [U₂.symm.norm_map])

/-- Reindexing rows and columns by equivalences preserves `Matrix.l2OpNorm`. -/
lemma l2OpNorm_reindex {m' n' : Type*} [Fintype m] [Fintype m']
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (α : Matrix m n 𝕜) :
    l2OpNorm (Matrix.reindex e₁ e₂ α) = l2OpNorm α :=
  le_antisymm (l2OpNorm_reindex_le e₁ e₂ α)
    (by simpa using l2OpNorm_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ α))

/-- Taking a submatrix along row and column equivalences preserves `Matrix.l2OpNorm`. -/
@[simp] lemma l2OpNorm_submatrix_equiv {m' n' : Type*} [Fintype m] [Fintype m']
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (α : Matrix m n 𝕜) :
    l2OpNorm (α.submatrix e₁ e₂) = l2OpNorm α := l2OpNorm_reindex e₁.symm e₂.symm α

/-- The Euclidean operator norm of a block-diagonal scalar matrix equals the maximum of its
diagonal block norms. -/
@[simp] lemma l2OpNorm_fromBlocks_zero {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (α : Matrix m₁ n₁ 𝕜) (β : Matrix m₂ n₂ 𝕜) :
    l2OpNorm (Matrix.fromBlocks α 0 0 β) = max (l2OpNorm α) (l2OpNorm β) := by
  rw [l2OpNorm_def, l2OpNorm_def, l2OpNorm_def]
  set T := toEuclideanRectCLM (Matrix.fromBlocks α 0 0 β)
  set T₁ := toEuclideanRectCLM α; set T₂ := toEuclideanRectCLM β
  refine le_antisymm ?_ (max_le ?_ ?_)
  · set M := max ‖T₁‖ ‖T₂‖
    have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg T₁)
    refine ContinuousLinearMap.opNorm_le_bound T hM fun x ↦ ?_
    let x₁ : EuclideanSpace 𝕜 n₁ := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
    let x₂ : EuclideanSpace 𝕜 n₂ := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
    have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂]
    have hTx : ‖T x‖ ^ 2 = ‖T₁ x₁‖ ^ 2 + ‖T₂ x₂‖ ^ 2 := by
      simp [T, T₁, T₂, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        Matrix.fromBlocks_mulVec, x₁, x₂]
    have h1 := (T₁.le_opNorm x₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left ‖T₁‖ ‖T₂‖) (norm_nonneg _))
    have h2 := (T₂.le_opNorm x₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right ‖T₁‖ ‖T₂‖) (norm_nonneg _))
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
    calc ‖T x‖ ^ 2 = ‖T₁ x₁‖ ^ 2 + ‖T₂ x₂‖ ^ 2 := hTx
      _ ≤ (M * ‖x₁‖) ^ 2 + (M * ‖x₂‖) ^ 2 :=
        add_le_add (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) |>.mpr h1)
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) |>.mpr h2)
      _ = M ^ 2 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by ring
      _ = (M * ‖x‖) ^ 2 := by rw [← hx]; ring
  · refine ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg T) fun x₁ ↦ ?_
    let x : EuclideanSpace 𝕜 (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim x₁.ofLp 0)
    have hx : ‖x‖ = ‖x₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x])
    have hTx : ‖T x‖ = ‖T₁ x₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp [T, T₁, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec, x])
    have hb := T.le_opNorm x; rwa [hx, hTx] at hb
  · refine ContinuousLinearMap.opNorm_le_bound T₂ (norm_nonneg T) fun x₂ ↦ ?_
    let x : EuclideanSpace 𝕜 (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim 0 x₂.ofLp)
    have hx : ‖x‖ = ‖x₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x])
    have hTx : ‖T x‖ = ‖T₂ x₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp [T, T₂, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec, x])
    have hb := T.le_opNorm x; rwa [hx, hTx] at hb

/-- The `d × d` all-ones scalar matrix has Euclidean operator norm `d`. -/
lemma l2OpNorm_ones (d : ℕ) : l2OpNorm (Matrix.of fun (_ _ : Fin d) ↦ (1 : 𝕜)) = d := by
  set J : Matrix (Fin d) (Fin d) 𝕜 := Matrix.of fun _ _ ↦ 1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim J 0]
  · have hJJ : Jᴴ * J = (d : 𝕜) • J := by ext; simp [J, Matrix.mul_apply]
    have hsq : l2OpNorm J * l2OpNorm J = (d : ℝ) * l2OpNorm J := by
      rw [← l2OpNorm_conjTranspose_mul_self, hJJ, l2OpNorm_smul, RCLike.norm_natCast]
    have hentry : (1 : ℝ) ≤ l2OpNorm J := by
      simpa [J] using norm_entry_le_l2OpNorm J ⟨0, hd⟩ ⟨0, hd⟩
    exact mul_right_cancel₀ (zero_lt_one.trans_le hentry).ne' hsq
end L2OpNorm
section OpBimodule
variable {R E p l m n q : Type*}
/-- Left action of a scalar matrix `α : Matrix l m R` on an `E`-valued matrix `x : Matrix m n E`,
with `(i, j)` entry `∑ k, α i k • x k j`. -/
def opSMulLeft [Fintype m] [AddCommMonoid E] [SMul R E]
    (α : Matrix l m R) (x : Matrix m n E) : Matrix l n E := Matrix.of fun i j ↦ ∑ k, α i k • x k j

/-- Definitional unfolding of the left scalar-matrix action `Matrix.opSMulLeft`. -/
lemma opSMulLeft_def [Fintype m] [AddCommMonoid E] [SMul R E]
    (α : Matrix l m R) (x : Matrix m n E) :
    opSMulLeft α x = Matrix.of fun i j ↦ ∑ k, α i k • x k j := rfl

/-- Entrywise evaluation of `Matrix.opSMulLeft α x` at `(i, j)`. -/
@[simp, grind =] lemma opSMulLeft_apply [Fintype m] [AddCommMonoid E] [SMul R E]
    (α : Matrix l m R) (x : Matrix m n E) (i : l) (j : n) :
    opSMulLeft α x i j = ∑ k, α i k • x k j := rfl

/-- The identity matrix acts trivially on the left under `Matrix.opSMulLeft`. -/
@[simp] lemma opSMulLeft_one [Semiring R] [Fintype m] [DecidableEq m] [AddCommMonoid E]
    [Module R E] (x : Matrix m n E) : opSMulLeft (1 : Matrix m m R) x = x := by
  ext; simp [Matrix.one_apply]

/-- Left scalar-matrix action associativity `(α' * α) · x = α' · (α · x)`. -/
lemma opSMulLeft_mul {p' : Type*} [Semiring R] [Fintype p] [Fintype m]
    [AddCommMonoid E] [Module R E] (α' : Matrix p' p R) (α : Matrix p m R) (x : Matrix m n E) :
    opSMulLeft (α' * α) x = opSMulLeft α' (opSMulLeft α x) := by
  ext; simp only [opSMulLeft_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- Right action of a scalar matrix `β : Matrix n q R` on an `E`-valued matrix `x : Matrix m n E`,
with `(i, j)` entry `∑ k, β k j • x i k`. -/
def opSMulRight [Fintype n] [AddCommMonoid E] [SMul R E]
    (x : Matrix m n E) (β : Matrix n q R) : Matrix m q E := Matrix.of fun i j ↦ ∑ k, β k j • x i k

/-- Definitional unfolding of the right scalar-matrix action `Matrix.opSMulRight`. -/
lemma opSMulRight_def [Fintype n] [AddCommMonoid E] [SMul R E]
    (x : Matrix m n E) (β : Matrix n q R) :
    opSMulRight x β = Matrix.of fun i j ↦ ∑ k, β k j • x i k := rfl

/-- Entrywise evaluation of `Matrix.opSMulRight x β` at `(i, j)`. -/
@[simp, grind =] lemma opSMulRight_apply [Fintype n] [AddCommMonoid E] [SMul R E]
    (x : Matrix m n E) (β : Matrix n q R) (i : m) (j : q) :
    opSMulRight x β i j = ∑ k, β k j • x i k := rfl

/-- The identity matrix acts trivially on the right under `Matrix.opSMulRight`. -/
@[simp] lemma opSMulRight_one [Semiring R] [Fintype n] [DecidableEq n] [AddCommMonoid E]
    [Module R E] (x : Matrix m n E) : opSMulRight x (1 : Matrix n n R) = x := by
  ext; simp [Matrix.one_apply]

/-- Right scalar-matrix action associativity `x · (β * β') = (x · β) · β'`. -/
lemma opSMulRight_mul {q' : Type*} [CommSemiring R] [Fintype n] [Fintype q]
    [AddCommMonoid E] [Module R E] (x : Matrix m n E) (β : Matrix n q R) (β' : Matrix q q' R) :
    opSMulRight x (β * β') = opSMulRight (opSMulRight x β) β' := by
  ext; simp only [opSMulRight_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, mul_smul]

/-- Two-sided scalar matrix bimodule action sending `(α, x, β)` to `α · x · β`. -/
def opBimodule [Semiring R] [Fintype m] [Fintype n] [AddCommMonoid E] [Module R E]
    (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) : Matrix p q E :=
  opSMulRight (opSMulLeft α x) β

/-- Definitional unfolding of `Matrix.opBimodule` as right action after left action. -/
lemma opBimodule_def [Semiring R] [Fintype m] [Fintype n] [AddCommMonoid E] [Module R E]
    (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    opBimodule α x β = opSMulRight (opSMulLeft α x) β := rfl
section BimoduleSemiring
variable [Semiring R] [Fintype m] [Fintype n] [AddCommMonoid E] [Module R E]
/-- Acting on the left by the zero scalar matrix yields the zero matrix. -/
@[simp] lemma opBimodule_zero_left (x : Matrix m n E) (β : Matrix n q R) :
    opBimodule (0 : Matrix p m R) x β = 0 := by ext; simp [opBimodule_def]

/-- The scalar bimodule action on the zero vector-valued matrix is zero. -/
@[simp] lemma opBimodule_zero_mid (α : Matrix p m R) (β : Matrix n q R) :
    opBimodule α (0 : Matrix m n E) β = 0 := by ext; simp [opBimodule_def]

/-- Acting on the right by the zero scalar matrix yields the zero matrix. -/
@[simp] lemma opBimodule_zero_right (α : Matrix p m R) (x : Matrix m n E) :
    opBimodule α x (0 : Matrix n q R) = 0 := by ext; simp [opBimodule_def]

/-- Additivity of `Matrix.opBimodule` in the left scalar matrix argument. -/
lemma opBimodule_add_left (α₁ α₂ : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    opBimodule (α₁ + α₂) x β = opBimodule α₁ x β + opBimodule α₂ x β := by
  ext; simp [opBimodule_def, add_smul, smul_add, Finset.sum_add_distrib]

/-- Additivity of `Matrix.opBimodule` in the middle vector-valued matrix argument. -/
lemma opBimodule_add_mid (α : Matrix p m R) (x y : Matrix m n E) (β : Matrix n q R) :
    opBimodule α (x + y) β = opBimodule α x β + opBimodule α y β := by
  ext; simp [opBimodule_def, smul_add, Finset.sum_add_distrib]

/-- Additivity of `Matrix.opBimodule` in the right scalar matrix argument. -/
lemma opBimodule_add_right (α : Matrix p m R) (x : Matrix m n E) (β₁ β₂ : Matrix n q R) :
    opBimodule α x (β₁ + β₂) = opBimodule α x β₁ + opBimodule α x β₂ := by
  ext; simp [opBimodule_def, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Matrix.opBimodule` in the middle vector-valued matrix argument. -/
lemma opBimodule_smul_mid {S : Type*} [DistribSMul S E] [SMulCommClass R S E]
    (α : Matrix p m R) (c : S) (x : Matrix m n E) (β : Matrix n q R) :
    opBimodule α (c • x) β = c • opBimodule α x β := by
  ext; simp [opBimodule_def, Finset.smul_sum, smul_comm]

/-- Unitality `I_m · x · I_n = x` of `Matrix.opBimodule`. -/
@[simp] lemma opBimodule_one_one [DecidableEq m] [DecidableEq n] (x : Matrix m n E) :
    opBimodule (1 : Matrix m m R) x (1 : Matrix n n R) = x := by simp [opBimodule_def]

/-- Applying an `R`-linear map entrywise commutes with `Matrix.opBimodule`. -/
@[simp] lemma map_opBimodule {F Fₗ : Type*} [AddCommMonoid F] [Module R F]
    [FunLike Fₗ E F] [LinearMapClass Fₗ R E F]
    (f : Fₗ) (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    (opBimodule α x β).map f = opBimodule α (x.map f) β := by
  ext; simp [opBimodule_def, map_sum, map_smul]

/-- Sandwiching a matrix between matrix units extracts entry `(i, j)` into position `(i₀, j₀)`. -/
@[simp] lemma opBimodule_single_single [DecidableEq p] [DecidableEq m] [DecidableEq n]
    [DecidableEq q] (i₀ : p) (i : m) (x : Matrix m n E) (j : n) (j₀ : q) :
    opBimodule (Matrix.single i₀ i (1 : R)) x (Matrix.single j j₀ (1 : R)) =
      Matrix.single i₀ j₀ (x i j) := by
  ext i' j'
  rw [opBimodule_def, opSMulRight_apply, Matrix.single_apply, Finset.sum_eq_single j]
  · rw [opSMulLeft_apply, Finset.sum_eq_single i]
    · by_cases hi : i₀ = i' <;> by_cases hj : j₀ = j' <;> simp [hi, hj]
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro l _ hl; simp [hl.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Sandwiching a matrix between row and column unit vectors extracts the `1 × 1` matrix with
entry `x i j`. -/
lemma opBimodule_single_extract [DecidableEq m] [DecidableEq n]
    (x : Matrix m n E) (i : m) (j : n) :
    opBimodule (Matrix.single (0 : Fin 1) i (1 : R)) x
      (Matrix.single j (0 : Fin 1) (1 : R)) = Matrix.of fun _ _ ↦ x i j := by
  rw [opBimodule_single_single]; ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp

/-- Reindexing a matrix by equivalences equals the bimodule action by reindexed identity
matrices. -/
lemma opBimodule_reindex_one {m' n' : Type*} [DecidableEq m] [DecidableEq n]
    (e₁ : m ≃ m') (e₂ : n ≃ n') (x : Matrix m n E) :
    opBimodule (Matrix.reindex e₁ (.refl m) (1 : Matrix m m R)) x
      (Matrix.reindex (.refl n) e₂ (1 : Matrix n n R)) = Matrix.reindex e₁ e₂ x := by
  ext i' j'
  rw [opBimodule_def, opSMulRight_apply, Finset.sum_eq_single (e₂.symm j')]
  · rw [opSMulLeft_apply, Finset.sum_eq_single (e₁.symm i')]
    · simp [Matrix.reindex_apply, Matrix.one_apply]
    · intro k _ hk; simp [Matrix.reindex_apply, Ne.symm hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro l _ hl; simp [Matrix.reindex_apply, hl]
  · intro h; exact False.elim (h (Finset.mem_univ _))
end BimoduleSemiring
/-- Sandwiching a `1 × 1` matrix with entry `v` between column and row unit vectors yields
`Matrix.single i j v`. -/
lemma opBimodule_single_place [Semiring R] [DecidableEq m] [DecidableEq n]
    [AddCommMonoid E] [Module R E] (i : m) (j : n) (v : E) :
    opBimodule (Matrix.single i (0 : Fin 1) (1 : R)) (Matrix.of fun (_ _ : Fin 1) ↦ v)
      (Matrix.single (0 : Fin 1) j (1 : R)) = Matrix.single i j v := by simp
section BimoduleCommSemiring
variable [CommSemiring R] [Fintype m] [Fintype n] [AddCommMonoid E] [Module R E]
/-- Commutativity `α · (x · β) = α · x · β` of left and right scalar-matrix actions. -/
lemma opSMulLeft_opSMulRight (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    opSMulLeft α (opSMulRight x β) = opBimodule α x β := by
  rw [opBimodule_def]; ext i j
  simp only [opSMulLeft_apply, opSMulRight_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← mul_smul, ← mul_smul, mul_comm]

/-- Entrywise double-sum formula for `Matrix.opBimodule α x β` over a commutative semiring. -/
@[simp, grind =]
lemma opBimodule_apply (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) (i : p) (j : q) :
    opBimodule α x β i j = ∑ k, ∑ l, (α i k * β l j) • x k l := by
  rw [← opSMulLeft_opSMulRight]; simp [Finset.smul_sum, mul_smul]

/-- Scalar homogeneity of `Matrix.opBimodule` in the left scalar matrix argument. -/
lemma opBimodule_smul_left (c : R) (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    opBimodule (c • α) x β = c • opBimodule α x β := by
  ext; simp [opBimodule_apply, Finset.smul_sum, mul_assoc, mul_smul]

/-- Scalar homogeneity of `Matrix.opBimodule` in the right scalar matrix argument. -/
lemma opBimodule_smul_right (α : Matrix p m R) (x : Matrix m n E) (c : R) (β : Matrix n q R) :
    opBimodule α x (c • β) = c • opBimodule α x β := by
  ext i j; simp only [opBimodule_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← mul_smul, mul_left_comm]

/-- Two-sided associativity `α' · (α · x · β) · β' = (α' * α) · x · (β * β')`. -/
lemma opBimodule_opBimodule {p' q' : Type*} [Fintype p] [Fintype q]
    (α' : Matrix p' p R) (α : Matrix p m R) (x : Matrix m n E)
    (β : Matrix n q R) (β' : Matrix q q' R) :
    opBimodule α' (opBimodule α x β) β' = opBimodule (α' * α) x (β * β') := by
  have hcomm : opSMulRight (opSMulLeft α' (opSMulLeft α x)) β =
      opSMulLeft α' (opSMulRight (opSMulLeft α x) β) := by
    rw [opSMulLeft_opSMulRight, opBimodule_def]
  rw [opBimodule_def, opBimodule_def, ← hcomm, ← opSMulLeft_mul, ← opSMulRight_mul,
    ← opBimodule_def]

/-- Transposition reverses the factors in `Matrix.opBimodule`: `(α · x · β)ᵀ = βᵀ · xᵀ · αᵀ`. -/
lemma transpose_opBimodule (α : Matrix p m R) (x : Matrix m n E) (β : Matrix n q R) :
    (opBimodule α x β)ᵀ = opBimodule βᵀ xᵀ αᵀ := by
  ext j i; simp only [Matrix.transpose_apply, opBimodule_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- On scalar matrices over a commutative semiring, `Matrix.opBimodule α x β` reduces to the
matrix product `α * x * β`. -/
@[simp] lemma opBimodule_self (α : Matrix p m R) (x : Matrix m n R) (β : Matrix n q R) :
    opBimodule α x β = α * x * β := by
  have hL : opSMulLeft α x = α * x := by ext; simp [Matrix.mul_apply]
  have hR : ∀ y : Matrix p n R, opSMulRight y β = y * β := fun _ ↦ by
    ext; simp [Matrix.mul_apply, mul_comm]
  rw [opBimodule_def, hL, hR]
end BimoduleCommSemiring
end OpBimodule
section FinBlockDiag
variable {m₁ m₂ n₁ n₂ : ℕ}
/-- Block-diagonal direct sum of `x : Matrix (Fin m₁) (Fin n₁) E` and
`y : Matrix (Fin m₂) (Fin n₂) E` inside `Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) E`. -/
def finBlockDiag {E : Type*} [Zero E] (x : Matrix (Fin m₁) (Fin n₁) E)
    (y : Matrix (Fin m₂) (Fin n₂) E) : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) E :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x 0 0 y)

/-- Definitional unfolding of `Matrix.finBlockDiag` via `finSumFinEquiv` and
`Matrix.fromBlocks`. -/
lemma finBlockDiag_def {E : Type*} [Zero E] (x : Matrix (Fin m₁) (Fin n₁) E)
    (y : Matrix (Fin m₂) (Fin n₂) E) :
    finBlockDiag x y =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x 0 0 y) := rfl
section Eval
variable {E : Type*} [Zero E] (x : Matrix (Fin m₁) (Fin n₁) E) (y : Matrix (Fin m₂) (Fin n₂) E)
/-- The upper-left block of `Matrix.finBlockDiag x y` evaluates to `x`. -/
@[simp] lemma finBlockDiag_castAdd_castAdd (i : Fin m₁) (j : Fin n₁) :
    finBlockDiag x y (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = x i j := by simp [finBlockDiag_def]

/-- The upper-right off-diagonal block of `Matrix.finBlockDiag x y` vanishes. -/
@[simp] lemma finBlockDiag_castAdd_natAdd (i : Fin m₁) (j : Fin n₂) :
    finBlockDiag x y (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by simp [finBlockDiag_def]

/-- The lower-left off-diagonal block of `Matrix.finBlockDiag x y` vanishes. -/
@[simp] lemma finBlockDiag_natAdd_castAdd (i : Fin m₂) (j : Fin n₁) :
    finBlockDiag x y (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by simp [finBlockDiag_def]

/-- The lower-right block of `Matrix.finBlockDiag x y` evaluates to `y`. -/
@[simp] lemma finBlockDiag_natAdd_natAdd (i : Fin m₂) (j : Fin n₂) :
    finBlockDiag x y (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = y i j := by simp [finBlockDiag_def]

/-- The block-diagonal direct sum of two zero matrices is zero. -/
@[simp] lemma finBlockDiag_zero_zero :
    finBlockDiag (0 : Matrix (Fin m₁) (Fin n₁) E) (0 : Matrix (Fin m₂) (Fin n₂) E) = 0 := by
  simp [finBlockDiag_def]

/-- Transposition distributes across `Matrix.finBlockDiag`. -/
@[simp] lemma transpose_finBlockDiag : (finBlockDiag x y)ᵀ = finBlockDiag xᵀ yᵀ := by
  ext i j; rcases h1 : finSumFinEquiv.symm i with _ | _ <;>
    rcases h2 : finSumFinEquiv.symm j with _ | _ <;> simp [finBlockDiag_def, h1, h2]
end Eval
/-- Block-diagonal direct sum preserves entrywise addition. -/
lemma finBlockDiag_add {E : Type*} [AddZeroClass E] (x₁ x₂ : Matrix (Fin m₁) (Fin n₁) E)
    (y₁ y₂ : Matrix (Fin m₂) (Fin n₂) E) :
    finBlockDiag (x₁ + x₂) (y₁ + y₂) = finBlockDiag x₁ y₁ + finBlockDiag x₂ y₂ := by
  ext i j; rcases h1 : finSumFinEquiv.symm i with _ | _ <;>
    rcases h2 : finSumFinEquiv.symm j with _ | _ <;> simp [finBlockDiag_def, h1, h2]

/-- Block-diagonal direct sum preserves scalar multiplication. -/
lemma finBlockDiag_smul {R E : Type*} [Zero E] [SMulZeroClass R E] (c : R)
    (x : Matrix (Fin m₁) (Fin n₁) E) (y : Matrix (Fin m₂) (Fin n₂) E) :
    finBlockDiag (c • x) (c • y) = c • finBlockDiag x y := by
  ext i j; rcases h1 : finSumFinEquiv.symm i with _ | _ <;>
    rcases h2 : finSumFinEquiv.symm j with _ | _ <;> simp [finBlockDiag_def, h1, h2]

/-- Applying a zero-preserving map entrywise commutes with `Matrix.finBlockDiag`. -/
@[simp] lemma map_finBlockDiag {E F Fₗ : Type*} [Zero E] [Zero F] [FunLike Fₗ E F]
    [ZeroHomClass Fₗ E F] (f : Fₗ) (x : Matrix (Fin m₁) (Fin n₁) E)
    (y : Matrix (Fin m₂) (Fin n₂) E) :
    (finBlockDiag x y).map f = finBlockDiag (x.map f) (y.map f) := by
  ext i j; rcases h1 : finSumFinEquiv.symm i with _ | _ <;>
    rcases h2 : finSumFinEquiv.symm j with _ | _ <;> simp [finBlockDiag_def, h1, h2]

/-- The Euclidean operator norm of `Matrix.finBlockDiag α β` equals the maximum of the block
norms `l2OpNorm α` and `l2OpNorm β`. -/
@[simp] lemma l2OpNorm_finBlockDiag {𝕜 : Type*} [RCLike 𝕜] (α : Matrix (Fin m₁) (Fin n₁) 𝕜)
    (β : Matrix (Fin m₂) (Fin n₂) 𝕜) :
    l2OpNorm (finBlockDiag α β) = max (l2OpNorm α) (l2OpNorm β) :=
  by rw [finBlockDiag_def, l2OpNorm_reindex, l2OpNorm_fromBlocks_zero]
end FinBlockDiag
section FinBlockDiagAlgebra
/-- Conjugate transposition distributes across `Matrix.finBlockDiag`:
$(x \oplus y)^* = x^* \oplus y^*$. -/
@[simp]
theorem conjTranspose_finBlockDiag {E : Type*} [AddMonoid E] [StarAddMonoid E]
    {m₁ m₂ n₁ n₂ : ℕ} (x : Matrix (Fin m₁) (Fin n₁) E) (y : Matrix (Fin m₂) (Fin n₂) E) :
    (finBlockDiag x y)ᴴ = finBlockDiag xᴴ yᴴ := by
  ext j i
  refine Fin.addCases (fun j₁ ↦ Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i)
    (fun j₂ ↦ Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i) j <;> simp

/-- Rectangular matrix multiplication distributes across conformable `Matrix.finBlockDiag` blocks:
$(x_1 \oplus y_1)(x_2 \oplus y_2) = (x_1 x_2) \oplus (y_1 y_2)$. -/
theorem finBlockDiag_mul {E : Type*} [NonUnitalNonAssocSemiring E]
    {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
    (x₁ : Matrix (Fin m₁) (Fin n₁) E) (y₁ : Matrix (Fin m₂) (Fin n₂) E)
    (x₂ : Matrix (Fin n₁) (Fin p₁) E) (y₂ : Matrix (Fin n₂) (Fin p₂) E) :
    finBlockDiag x₁ y₁ * finBlockDiag x₂ y₂ = finBlockDiag (x₁ * x₂) (y₁ * y₂) := by
  ext i k
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k)
    (fun i₂ ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k) i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add]

/-- Block-diagonal sum of two diagonal matrices is the diagonal matrix of `Fin.addCases`. -/
@[simp]
lemma finBlockDiag_diagonal {E : Type*} [Zero E] {m n : ℕ} (f : Fin m → E) (g : Fin n → E) :
    finBlockDiag (Matrix.diagonal f) (Matrix.diagonal g) = Matrix.diagonal (Fin.addCases f g) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · simp [Matrix.diagonal_apply]
  · have hne : Fin.castAdd n i₁ ≠ Fin.natAdd m j₂ := by simp [Fin.ext_iff]; omega
    simp [hne]
  · have hne : Fin.natAdd m i₂ ≠ Fin.castAdd n j₁ := by simp [Fin.ext_iff]; omega
    simp [hne]
  · simp [Matrix.diagonal_apply]

/-- Block-diagonal sum of two constant diagonal matrices is the constant diagonal matrix. -/
lemma finBlockDiag_diagonal_const {E : Type*} [Zero E] {m n : ℕ} (a : E) :
    finBlockDiag (Matrix.diagonal fun _ : Fin m ↦ a) (Matrix.diagonal fun _ : Fin n ↦ a) =
      Matrix.diagonal fun _ : Fin (m + n) ↦ a := by
  rw [finBlockDiag_diagonal]; congr 1; funext i; exact Fin.addCases_castAdd_natAdd (fun _ ↦ a) i

/-- Block-diagonal sum of two identity matrices is the identity matrix. -/
@[simp]
lemma finBlockDiag_one_one {R : Type*} [Zero R] [One R] {m n : ℕ} :
    finBlockDiag (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  simpa only [Matrix.diagonal_one] using finBlockDiag_diagonal_const (m := m) (n := n) (1 : R)
end FinBlockDiagAlgebra
end Matrix

/-! ### Ruan's Abstract Operator Space Typeclass and Elementary Matrix-Norm Bounds -/

/-- Ruan's abstract operator space over `𝕜` (`ℝ` or `ℂ`): a normed `𝕜`-space `E` equipped with a
sequence of matrix norms on `Matrix (Fin m) (Fin n) E` extending the norm on `E` at level `(1, 1)`
and satisfying Ruan's scalar bimodule submultiplicativity `(R₁)` and `L∞` block-diagonal identity
`(R₂)`. -/
@[ext]
class OperatorSpace (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- The `(m, n)` matrix norm on `Matrix (Fin m) (Fin n) E`. -/
  matrixNorm (m n : ℕ) : Matrix (Fin m) (Fin n) E → ℝ
  /-- Level `(1, 1)` isometric compatibility with the norm on `E`. -/
  matrixNorm_one_one (v : E) : matrixNorm 1 1 (Matrix.of fun _ _ ↦ v) = ‖v‖
  /-- Triangle inequality at every matrix level `(m, n)`. -/
  matrixNorm_add_le {m n : ℕ} (x y : Matrix (Fin m) (Fin n) E) :
    matrixNorm m n (x + y) ≤ matrixNorm m n x + matrixNorm m n y
  /-- Scalar homogeneity at every matrix level `(m, n)`. -/
  matrixNorm_smul {m n : ℕ} (c : 𝕜) (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm m n (c • x) = ‖c‖ * matrixNorm m n x
  /-- Ruan's axiom `(R₁)`: scalar matrix bimodule submultiplicativity. -/
  ruan_bimodule_le {p m n q : ℕ} (α : Matrix (Fin p) (Fin m) 𝕜)
    (x : Matrix (Fin m) (Fin n) E) (β : Matrix (Fin n) (Fin q) 𝕜) :
    matrixNorm p q (Matrix.opBimodule α x β) ≤
      Matrix.l2OpNorm α * matrixNorm m n x * Matrix.l2OpNorm β
  /-- Ruan's axiom `(R₂)`: `L∞` norm identity on block-diagonal sums. -/
  ruan_blockDiag {m₁ m₂ n₁ n₂ : ℕ} (x : Matrix (Fin m₁) (Fin n₁) E)
    (y : Matrix (Fin m₂) (Fin n₂) E) :
    matrixNorm (m₁ + m₂) (n₁ + n₂) (Matrix.finBlockDiag x y) =
      max (matrixNorm m₁ n₁ x) (matrixNorm m₂ n₂ y)
attribute [simp] OperatorSpace.matrixNorm_one_one OperatorSpace.matrixNorm_smul
  OperatorSpace.ruan_blockDiag
namespace OperatorSpace
section CoreAPI
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
/-- Level `(1, 1)` matrix norm equals the norm of the `(0, 0)` entry for every `1 × 1` matrix. -/
lemma matrixNorm_one_one_eq (x : Matrix (Fin 1) (Fin 1) E) : matrixNorm 𝕜 1 1 x = ‖x 0 0‖ := by
  have hx : x = Matrix.of fun _ _ ↦ x 0 0 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  conv_lhs => rw [hx]
  exact matrixNorm_one_one (x 0 0)

/-- The zero `(m, n)` matrix has operator-space norm `0`, including when `m = 0` or `n = 0`. -/
@[simp] lemma matrixNorm_zero (m n : ℕ) :
    matrixNorm 𝕜 m n (0 : Matrix (Fin m) (Fin n) E) = 0 := by
  simpa using matrixNorm_smul (𝕜 := 𝕜) (0 : 𝕜) (0 : Matrix (Fin m) (Fin n) E)

/-- Negation preserves `OperatorSpace.matrixNorm` at every matrix level `(m, n)`. -/
@[simp] lemma matrixNorm_neg {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m n (-x) = matrixNorm 𝕜 m n x := by simpa using matrixNorm_smul (𝕜 := 𝕜) (-1 : 𝕜) x

/-- Triangle inequality for matrix differences in `OperatorSpace.matrixNorm`. -/
lemma matrixNorm_sub_le {m n : ℕ} (x y : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m n (x - y) ≤ matrixNorm 𝕜 m n x + matrixNorm 𝕜 m n y := by
  rw [sub_eq_add_neg, ← matrixNorm_neg (𝕜 := 𝕜) y]; exact matrixNorm_add_le x (-y)

/-- Reverse triangle inequality for `OperatorSpace.matrixNorm`. -/
lemma abs_matrixNorm_sub_le {m n : ℕ} (x y : Matrix (Fin m) (Fin n) E) :
    |matrixNorm 𝕜 m n x - matrixNorm 𝕜 m n y| ≤ matrixNorm 𝕜 m n (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := matrixNorm_add_le (𝕜 := 𝕜) (x - y) y; rw [sub_add_cancel] at h; linarith
  · have h := matrixNorm_add_le (𝕜 := 𝕜) (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, matrixNorm_neg] at h; linarith

/-- Finite-sum triangle inequality for `OperatorSpace.matrixNorm`. -/
lemma matrixNorm_sum_le {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m n (∑ a ∈ s, f a) ≤ ∑ a ∈ s, matrixNorm 𝕜 m n (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrixNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Every matrix entry is bounded in norm by the operator-space matrix norm. -/
lemma norm_entry_le_matrixNorm {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) (i : Fin m) (j : Fin n) :
    ‖x i j‖ ≤ matrixNorm 𝕜 m n x := by
  rw [← matrixNorm_one_one (𝕜 := 𝕜) (x i j), ← Matrix.opBimodule_single_extract (R := 𝕜) x i j]
  simpa using ruan_bimodule_le (Matrix.single (0 : Fin 1) i (1 : 𝕜)) x
    (Matrix.single j (0 : Fin 1) (1 : 𝕜))

/-- When `m, n ≥ 1`, the maximum entry norm is bounded by `OperatorSpace.matrixNorm`. -/
lemma sup_norm_entry_le_matrixNorm {m n : ℕ} [NeZero m] [NeZero n] (x : Matrix (Fin m) (Fin n) E) :
    Finset.sup' Finset.univ Finset.univ_nonempty (fun p : Fin m × Fin n ↦ ‖x p.1 p.2‖) ≤
      matrixNorm 𝕜 m n x :=
  Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ norm_entry_le_matrixNorm x p.1 p.2

/-- Nonnegativity of `OperatorSpace.matrixNorm` at every matrix level `(m, n)`. -/
@[simp] lemma matrixNorm_nonneg {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    0 ≤ matrixNorm 𝕜 m n x := by
  have h := matrixNorm_add_le (𝕜 := 𝕜) x (-x)
  rw [add_neg_cancel, matrixNorm_zero, matrixNorm_neg] at h; linarith

/-- Block-diagonal zero-padding `x ⊕ 0_{m₂,n₂}` preserves `OperatorSpace.matrixNorm`. -/
lemma matrixNorm_finBlockDiag_zero {m m₂ n n₂ : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 (m + m₂) (n + n₂) (Matrix.finBlockDiag x (0 : Matrix (Fin m₂) (Fin n₂) E)) =
      matrixNorm 𝕜 m n x := by simp

/-- Vanishing of `OperatorSpace.matrixNorm` characterizes the zero matrix. -/
@[simp] lemma matrixNorm_eq_zero_iff {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m n x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, matrixNorm_zero]⟩
  ext i j
  exact norm_eq_zero.mp (le_antisymm (hx ▸ norm_entry_le_matrixNorm x i j) (norm_nonneg _))

/-- Matrix-unit placement is isometric in every operator space. -/
@[simp] lemma matrixNorm_single {m n : ℕ} (i : Fin m) (j : Fin n) (v : E) :
    matrixNorm 𝕜 m n (Matrix.single i j v) = ‖v‖ := by
  refine le_antisymm ?_ (by simpa using norm_entry_le_matrixNorm (𝕜 := 𝕜) (Matrix.single i j v) i j)
  rw [← Matrix.opBimodule_single_place (R := 𝕜) i j v]
  simpa using ruan_bimodule_le (Matrix.single i (0 : Fin 1) (1 : 𝕜))
    (Matrix.of fun (_ _ : Fin 1) ↦ v) (Matrix.single (0 : Fin 1) j (1 : 𝕜))

/-- The `(m, n)` matrix norm is bounded above by the `ℓ¹` sum of the norms of all entries. -/
lemma matrixNorm_le_sum_norm {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m n x ≤ ∑ i, ∑ j, ‖x i j‖ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  refine (matrixNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact (matrixNorm_sum_le Finset.univ _).trans (by simp [matrixNorm_single])

private lemma ruan_bimodule_le_of_norm_le_one {p m n q : ℕ} {α : Matrix (Fin p) (Fin m) 𝕜}
    (hα : Matrix.l2OpNorm α ≤ 1) (x : Matrix (Fin m) (Fin n) E)
    {β : Matrix (Fin n) (Fin q) 𝕜} (hβ : Matrix.l2OpNorm β ≤ 1) :
    matrixNorm 𝕜 p q (Matrix.opBimodule α x β) ≤ matrixNorm 𝕜 m n x := by
  refine (ruan_bimodule_le α x β).trans ?_
  calc Matrix.l2OpNorm α * matrixNorm 𝕜 m n x * Matrix.l2OpNorm β
      ≤ 1 * matrixNorm 𝕜 m n x * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hα (matrixNorm_nonneg x)) hβ
          (Matrix.l2OpNorm_nonneg β) (mul_nonneg zero_le_one (matrixNorm_nonneg x))
    _ = matrixNorm 𝕜 m n x := by ring

private lemma matrixNorm_reindex_le {m m' n n' : ℕ} (e₁ : Fin m ≃ Fin m') (e₂ : Fin n ≃ Fin n')
    (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m' n' (Matrix.reindex e₁ e₂ x) ≤ matrixNorm 𝕜 m n x := by
  rw [← Matrix.opBimodule_reindex_one (R := 𝕜) e₁ e₂ x]
  exact ruan_bimodule_le_of_norm_le_one
    (by rw [Matrix.l2OpNorm_reindex]; exact Matrix.l2OpNorm_one_le) x
    (by rw [Matrix.l2OpNorm_reindex]; exact Matrix.l2OpNorm_one_le)

/-- Permutation / equivalence invariance of `OperatorSpace.matrixNorm`. -/
lemma matrixNorm_reindex {m m' n n' : ℕ} (e₁ : Fin m ≃ Fin m') (e₂ : Fin n ≃ Fin n')
    (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m' n' (Matrix.reindex e₁ e₂ x) = matrixNorm 𝕜 m n x :=
  le_antisymm (matrixNorm_reindex_le e₁ e₂ x)
    (by simpa using matrixNorm_reindex_le (𝕜 := 𝕜) e₁.symm e₂.symm (Matrix.reindex e₁ e₂ x))

/-- Taking a submatrix along row and column equivalences preserves `OperatorSpace.matrixNorm`. -/
@[simp] lemma matrixNorm_submatrix_equiv {m m' n n' : ℕ} (e₁ : Fin m' ≃ Fin m)
    (e₂ : Fin n' ≃ Fin n) (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m' n' (x.submatrix e₁ e₂) = matrixNorm 𝕜 m n x :=
  matrixNorm_reindex e₁.symm e₂.symm x

/-- Two-sided unitary invariance of `OperatorSpace.matrixNorm`. -/
lemma matrixNorm_opBimodule_unitary {m n : ℕ} {U : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) 𝕜) (x : Matrix (Fin m) (Fin n) E)
    {V : Matrix (Fin n) (Fin n) 𝕜} (hV : V ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    matrixNorm 𝕜 m n (Matrix.opBimodule U x V) = matrixNorm 𝕜 m n x := by
  refine le_antisymm
    (ruan_bimodule_le_of_norm_le_one
      (Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (Unitary.star_mul_self_of_mem hU)) x
      (Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (Unitary.star_mul_self_of_mem hV))) ?_
  have hinv := ruan_bimodule_le_of_norm_le_one (𝕜 := 𝕜)
    (α := Uᴴ) (Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self
      (Unitary.star_mul_self_of_mem (Unitary.star_mem hU)))
    (Matrix.opBimodule U x V)
    (β := Vᴴ) (Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self
      (Unitary.star_mul_self_of_mem (Unitary.star_mem hV)))
  have hU1 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hV1 : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  rwa [Matrix.opBimodule_opBimodule, hU1, hV1, Matrix.opBimodule_one_one] at hinv
end CoreAPI
/-- Nonnegative-real bundled version of `OperatorSpace.matrixNorm`. -/
def nnMatrixNorm (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [OperatorSpace 𝕜 E] (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) : ℝ≥0 :=
  ⟨matrixNorm 𝕜 m n x, matrixNorm_nonneg x⟩

/-- Coercing `OperatorSpace.nnMatrixNorm` to `ℝ` recovers `OperatorSpace.matrixNorm`. -/
@[simp] lemma coe_nnMatrixNorm {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [OperatorSpace 𝕜 E] {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    (nnMatrixNorm 𝕜 m n x : ℝ) = matrixNorm 𝕜 m n x := rfl
section EmbeddingAndPadding
section Algebraic
variable {E : Type*} [AddCommMonoid E] {m m' n n' : ℕ}
/-- Zero-extends an `(m, n)` matrix into an `(m', n')` matrix along arbitrary index injections
`ι : Fin m ↪ Fin m'` and `κ : Fin n ↪ Fin n'`, placing `x i j` at `(ι i, κ j)` and `0` elsewhere. -/
def embedMatrix (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n') (x : Matrix (Fin m) (Fin n) E) :
    Matrix (Fin m') (Fin n') E := ∑ i : Fin m, ∑ j : Fin n, Matrix.single (ι i) (κ j) (x i j)

/-- Definitional unfolding of `OperatorSpace.embedMatrix` as a finite sum of matrix units. -/
lemma embedMatrix_def (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n') (x : Matrix (Fin m) (Fin n) E) :
    embedMatrix ι κ x = ∑ i : Fin m, ∑ j : Fin n, Matrix.single (ι i) (κ j) (x i j) := rfl

/-- At an embedded index pair `(ι i, κ j)`, `OperatorSpace.embedMatrix ι κ x` evaluates to
`x i j`. -/
@[simp] lemma embedMatrix_apply_embed (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n')
    (x : Matrix (Fin m) (Fin n) E) (i : Fin m) (j : Fin n) :
    embedMatrix ι κ x (ι i) (κ j) = x i j := by
  simp only [embedMatrix_def, Matrix.sum_apply, Matrix.single_apply, ← Fintype.sum_prod_type']
  rw [Finset.sum_eq_single (i, j)]; · simp
  · rintro ⟨a, b⟩ _ hab; simp only [EmbeddingLike.apply_eq_iff_eq, ite_eq_right_iff, and_imp]
    rintro rfl rfl; exact (hab rfl).elim
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Outside `Set.range ι × Set.range κ`, every entry of `OperatorSpace.embedMatrix ι κ x`
vanishes. -/
lemma embedMatrix_apply_eq_zero (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n')
    (x : Matrix (Fin m) (Fin n) E) {i' : Fin m'} {j' : Fin n'}
    (h : ¬(i' ∈ Set.range ι ∧ j' ∈ Set.range κ)) : embedMatrix ι κ x i' j' = 0 := by
  simp only [embedMatrix_def, Matrix.sum_apply, Matrix.single_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : ¬(ι i = i' ∧ κ j = j') := fun ⟨hi, hj⟩ ↦ h ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; simp [hne]

/-- Compressing `embedMatrix ι κ x` along `(ι, κ)` recovers `x`. -/
@[simp] lemma submatrix_embedMatrix (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n')
    (x : Matrix (Fin m) (Fin n) E) : (embedMatrix ι κ x).submatrix ι κ = x := by ext i j; simp

/-- Zero-extension along index injections maps the zero matrix to `0`. -/
@[simp] lemma embedMatrix_zero (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n') :
    embedMatrix ι κ (0 : Matrix (Fin m) (Fin n) E) = 0 := by simp [embedMatrix_def]

/-- Zero-extension along index injections is additive. -/
lemma embedMatrix_add (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n') (x y : Matrix (Fin m) (Fin n) E) :
    embedMatrix ι κ (x + y) = embedMatrix ι κ x + embedMatrix ι κ y := by
  ext i' j'; by_cases h : i' ∈ Set.range ι ∧ j' ∈ Set.range κ
  · rcases h with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩; simp
  · simp [embedMatrix_apply_eq_zero ι κ _ h]

/-- Zero-pads an `(m, n)` matrix into an `(m', n')` matrix along the upper-left corner via the
order embeddings `Fin.castLEEmb hm` and `Fin.castLEEmb hn`. -/
def padMatrix (hm : m ≤ m') (hn : n ≤ n') (x : Matrix (Fin m) (Fin n) E) :
    Matrix (Fin m') (Fin n') E := embedMatrix (Fin.castLEEmb hm) (Fin.castLEEmb hn) x

/-- Definitional equality expressing `OperatorSpace.padMatrix` as `OperatorSpace.embedMatrix`
along `Fin.castLEEmb`. -/
lemma padMatrix_eq_embedMatrix (hm : m ≤ m') (hn : n ≤ n') (x : Matrix (Fin m) (Fin n) E) :
    padMatrix hm hn x = embedMatrix (Fin.castLEEmb hm) (Fin.castLEEmb hn) x := rfl

/-- Inside the upper-left `(m, n)` block, `OperatorSpace.padMatrix hm hn x` agrees with `x`. -/
@[simp] lemma padMatrix_castLE_castLE (hm : m ≤ m') (hn : n ≤ n') (x : Matrix (Fin m) (Fin n) E)
    (i : Fin m) (j : Fin n) : padMatrix hm hn x (Fin.castLE hm i) (Fin.castLE hn j) = x i j :=
  embedMatrix_apply_embed (Fin.castLEEmb hm) (Fin.castLEEmb hn) x i j

/-- Entrywise piecewise formula for `OperatorSpace.padMatrix hm hn x`. -/
lemma padMatrix_apply (hm : m ≤ m') (hn : n ≤ n') (x : Matrix (Fin m) (Fin n) E)
    (i' : Fin m') (j' : Fin n') : padMatrix hm hn x i' j' =
      if hi : i'.val < m then if hj : j'.val < n then x ⟨i'.val, hi⟩ ⟨j'.val,
        hj⟩ else 0 else 0 := by
  by_cases h : i'.val < m ∧ j'.val < n
  · rcases h with ⟨hi, hj⟩
    let i₀ : Fin m := ⟨i'.val, hi⟩; let j₀ : Fin n := ⟨j'.val, hj⟩
    have hval := padMatrix_castLE_castLE hm hn x i₀ j₀
    have hi' : Fin.castLE hm i₀ = i' := Fin.ext rfl
    have hj' : Fin.castLE hn j₀ = j' := Fin.ext rfl
    rw [hi', hj'] at hval; simp [hval, i₀, j₀, hi, hj]
  · rw [padMatrix_eq_embedMatrix, embedMatrix_apply_eq_zero _ _ _ fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦
      h ⟨hi ▸ i.isLt, hj ▸ j.isLt⟩]
    by_cases hi : i'.val < m
    · have hj : ¬j'.val < n := fun hj ↦ h ⟨hi, hj⟩; simp [hi, hj]
    · simp [hi]

/-- Upper-left zero-padding maps the zero matrix to `0`. -/
@[simp] lemma padMatrix_zero (hm : m ≤ m') (hn : n ≤ n') :
    padMatrix hm hn (0 : Matrix (Fin m) (Fin n) E) = 0 :=
  embedMatrix_zero (Fin.castLEEmb hm) (Fin.castLEEmb hn)

/-- Upper-left zero-padding is additive. -/
lemma padMatrix_add (hm : m ≤ m') (hn : n ≤ n') (x y : Matrix (Fin m) (Fin n) E) :
    padMatrix hm hn (x + y) = padMatrix hm hn x + padMatrix hm hn y :=
  embedMatrix_add (Fin.castLEEmb hm) (Fin.castLEEmb hn) x y
end Algebraic
/-- Zero-extension along identity index embeddings is the identity map on matrices. -/
@[simp] lemma embedMatrix_refl {E : Type*} [AddCommMonoid E] {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) E) :
    embedMatrix (Function.Embedding.refl (Fin m)) (Function.Embedding.refl (Fin n)) x = x := by
  ext i j; exact embedMatrix_apply_embed (.refl _) (.refl _) x i j

/-- Upper-left zero-padding to the same dimensions is the identity map on matrices. -/
@[simp] lemma padMatrix_refl {E : Type*} [AddCommMonoid E] {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) E) : padMatrix (le_refl m) (le_refl n) x = x := by
  ext; simp [padMatrix_apply]

/-- Zero-extension along index injections preserves scalar multiplication. -/
lemma embedMatrix_smul {R E : Type*} [AddCommMonoid E] [DistribSMul R E] {m m' n n' : ℕ}
    (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n') (c : R) (x : Matrix (Fin m) (Fin n) E) :
    embedMatrix ι κ (c • x) = c • embedMatrix ι κ x := by
  ext i' j'; by_cases h : i' ∈ Set.range ι ∧ j' ∈ Set.range κ
  · rcases h with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩; simp
  · simp [embedMatrix_apply_eq_zero ι κ _ h]

/-- Upper-left zero-padding preserves scalar multiplication. -/
lemma padMatrix_smul {R E : Type*} [AddCommMonoid E] [DistribSMul R E] {m m' n n' : ℕ}
    (hm : m ≤ m') (hn : n ≤ n') (c : R) (x : Matrix (Fin m) (Fin n) E) :
    padMatrix hm hn (c • x) = c • padMatrix hm hn x :=
  embedMatrix_smul (Fin.castLEEmb hm) (Fin.castLEEmb hn) c x

/-- Applying an additive monoid homomorphism entrywise commutes with
`OperatorSpace.embedMatrix`. -/
@[simp] lemma map_embedMatrix {E F Fₗ : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [FunLike Fₗ E F] [AddMonoidHomClass Fₗ E F] {m m' n n' : ℕ}
    (f : Fₗ) (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n') (x : Matrix (Fin m) (Fin n) E) :
    (embedMatrix ι κ x).map f = embedMatrix ι κ (x.map f) := by
  ext i' j'; by_cases h : i' ∈ Set.range ι ∧ j' ∈ Set.range κ
  · rcases h with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩; simp
  · simp [embedMatrix_apply_eq_zero ι κ _ h, map_zero]

/-- Applying an additive monoid homomorphism entrywise commutes with `OperatorSpace.padMatrix`. -/
@[simp] lemma map_padMatrix {E F Fₗ : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [FunLike Fₗ E F] [AddMonoidHomClass Fₗ E F] {m m' n n' : ℕ}
    (f : Fₗ) (hm : m ≤ m') (hn : n ≤ n') (x : Matrix (Fin m) (Fin n) E) :
    (padMatrix hm hn x).map f = padMatrix hm hn (x.map f) :=
  map_embedMatrix f (Fin.castLEEmb hm) (Fin.castLEEmb hn) x
section NormedEmbed
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  {m m' n n' : ℕ}
private def embedInclMatrix (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {p p' : ℕ} (ι : Fin p ↪ Fin p') :
    Matrix (Fin p') (Fin p) 𝕜 := Matrix.of fun i' i ↦ if i' = ι i then 1 else 0

private lemma conjTranspose_mul_embedInclMatrix {p p' : ℕ} (ι : Fin p ↪ Fin p') :
    (embedInclMatrix 𝕜 ι)ᴴ * embedInclMatrix 𝕜 ι = 1 := by
  ext i₁ i₂; rw [Matrix.mul_apply, Finset.sum_eq_single (ι i₁)]
  · by_cases h : i₁ = i₂ <;> simp [embedInclMatrix, Matrix.one_apply, h]
  · intro k _ hk; simp [embedInclMatrix, hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma l2OpNorm_embedInclMatrix_le_one {p p' : ℕ} (ι : Fin p ↪ Fin p') :
    Matrix.l2OpNorm (embedInclMatrix 𝕜 ι) ≤ 1 :=
  Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (conjTranspose_mul_embedInclMatrix ι)

/-- Compressing an `(m', n')` matrix along index injections `ι : Fin m ↪ Fin m'` and
`κ : Fin n ↪ Fin n'` is contractive in `OperatorSpace.matrixNorm`. -/
lemma matrixNorm_submatrix_embedding_le (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n')
    (y : Matrix (Fin m') (Fin n') E) :
    matrixNorm 𝕜 m n (y.submatrix ι κ) ≤ matrixNorm 𝕜 m' n' y := by
  have hsub : y.submatrix ι κ =
      Matrix.opBimodule (embedInclMatrix 𝕜 ι)ᵀ y (embedInclMatrix 𝕜 κ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.opBimodule_apply, embedInclMatrix,
      Matrix.transpose_apply]
    rw [Finset.sum_eq_single (ι i)]
    · rw [Finset.sum_eq_single (κ j)]; · simp
      · intro j' _ hj'; simp [hj']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro i' _ hi'; simp [hi']
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsub]
  exact ruan_bimodule_le_of_norm_le_one
    (by rw [Matrix.l2OpNorm_transpose]; exact l2OpNorm_embedInclMatrix_le_one ι) y
    (l2OpNorm_embedInclMatrix_le_one κ)

/-- Zero-extension along arbitrary index injections `ι : Fin m ↪ Fin m'` and `κ : Fin n ↪ Fin n'`
is isometric in `OperatorSpace.matrixNorm`. -/
@[simp] lemma matrixNorm_embedMatrix (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n')
    (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m' n' (embedMatrix ι κ x) = matrixNorm 𝕜 m n x := by
  have hemb : embedMatrix ι κ x =
      Matrix.opBimodule (embedInclMatrix 𝕜 ι) x (embedInclMatrix 𝕜 κ)ᵀ := by
    ext i' j'
    simp only [embedMatrix_def, Matrix.sum_apply, Matrix.single_apply,
      Matrix.opBimodule_apply, embedInclMatrix, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : i' = ι i <;> by_cases h2 : j' = κ j <;> simp [h1, h2, eq_comm]
  refine le_antisymm ?_
    (by simpa using matrixNorm_submatrix_embedding_le (𝕜 := 𝕜) ι κ (embedMatrix ι κ x))
  rw [hemb]
  exact ruan_bimodule_le_of_norm_le_one (l2OpNorm_embedInclMatrix_le_one ι) x
    (by rw [Matrix.l2OpNorm_transpose]; exact l2OpNorm_embedInclMatrix_le_one κ)

/-- Isometric invariance of `OperatorSpace.matrixNorm` under zero-padding to larger matrix
dimensions. -/
@[simp] lemma matrixNorm_padMatrix (hm : m ≤ m') (hn : n ≤ n') (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm 𝕜 m' n' (padMatrix hm hn x) = matrixNorm 𝕜 m n x :=
  matrixNorm_embedMatrix (Fin.castLEEmb hm) (Fin.castLEEmb hn) x
end NormedEmbed
end EmbeddingAndPadding
end OperatorSpace

/-! ### Normed Matrix Space Wrapper `OpMatrix 𝕜 m n E` -/

/-- Type wrapper equipping `Matrix (Fin m) (Fin n) E` with the normed `𝕜`-space structure induced
by `[OperatorSpace 𝕜 E]`. Carrying `𝕜` as a type parameter ensures `NormedAddCommGroup` and
`CompleteSpace` synthesize `[OperatorSpace 𝕜 E]` with zero unresolved scalar metavariables. -/
@[ext]
structure OpMatrix (𝕜 : Type*) (m n : ℕ) (E : Type*) where
  /-- Underlying `(m, n)` matrix with entries in `E`. -/
  toMatrix : Matrix (Fin m) (Fin n) E
namespace OpMatrix
section Algebra
variable {R 𝕜 : Type*} {m n : ℕ} {E : Type*}
/-- Canonical bijection between `Matrix (Fin m) (Fin n) E` and `OpMatrix 𝕜 m n E`. -/
def ofMatrix : Matrix (Fin m) (Fin n) E ≃ OpMatrix 𝕜 m n E :=
  ⟨mk, toMatrix, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Unwrapping `OpMatrix.ofMatrix x` recovers the underlying matrix `x`. -/
@[simp] lemma toMatrix_ofMatrix (x : Matrix (Fin m) (Fin n) E) :
    (ofMatrix (𝕜 := 𝕜) x).toMatrix = x := rfl

/-- Wrapping `y.toMatrix` with `OpMatrix.ofMatrix` recovers `y`. -/
@[simp] lemma ofMatrix_toMatrix (y : OpMatrix 𝕜 m n E) : ofMatrix (𝕜 := 𝕜) y.toMatrix = y := rfl

/-- The inverse of `OpMatrix.ofMatrix` extracts the underlying matrix `y.toMatrix`. -/
@[simp] lemma ofMatrix_symm_apply (y : OpMatrix 𝕜 m n E) :
    (ofMatrix (𝕜 := 𝕜)).symm y = y.toMatrix := rfl

/-- Zero matrix in `OpMatrix 𝕜 m n E`. -/
instance instZero [Zero E] : Zero (OpMatrix 𝕜 m n E) := ⟨⟨0⟩⟩

/-- Entrywise addition on `OpMatrix 𝕜 m n E`. -/
instance instAdd [Add E] : Add (OpMatrix 𝕜 m n E) := ⟨fun x y ↦ ⟨x.toMatrix + y.toMatrix⟩⟩

/-- Entrywise negation on `OpMatrix 𝕜 m n E`. -/
instance instNeg [Neg E] : Neg (OpMatrix 𝕜 m n E) := ⟨fun x ↦ ⟨-x.toMatrix⟩⟩

/-- Entrywise subtraction on `OpMatrix 𝕜 m n E`. -/
instance instSub [Sub E] : Sub (OpMatrix 𝕜 m n E) := ⟨fun x y ↦ ⟨x.toMatrix - y.toMatrix⟩⟩

/-- Entrywise scalar multiplication on `OpMatrix 𝕜 m n E`. -/
instance instSMul [SMul R E] : SMul R (OpMatrix 𝕜 m n E) := ⟨fun c x ↦ ⟨c • x.toMatrix⟩⟩

/-- The underlying matrix of `0 : OpMatrix 𝕜 m n E` is `0`. -/
@[simp] lemma toMatrix_zero [Zero E] : (0 : OpMatrix 𝕜 m n E).toMatrix = 0 := rfl

/-- Extracting the underlying matrix preserves addition on `OpMatrix 𝕜 m n E`. -/
@[simp] lemma toMatrix_add [Add E] (x y : OpMatrix 𝕜 m n E) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl

/-- Extracting the underlying matrix preserves negation on `OpMatrix 𝕜 m n E`. -/
@[simp] lemma toMatrix_neg [Neg E] (x : OpMatrix 𝕜 m n E) : (-x).toMatrix = -x.toMatrix := rfl

/-- Extracting the underlying matrix preserves subtraction on `OpMatrix 𝕜 m n E`. -/
@[simp] lemma toMatrix_sub [Sub E] (x y : OpMatrix 𝕜 m n E) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl

/-- Extracting the underlying matrix preserves scalar multiplication on `OpMatrix 𝕜 m n E`. -/
@[simp] lemma toMatrix_smul [SMul R E] (c : R) (x : OpMatrix 𝕜 m n E) :
    (c • x).toMatrix = c • x.toMatrix := rfl

/-- `OpMatrix.ofMatrix` maps the zero matrix to `0`. -/
@[simp] lemma ofMatrix_zero [Zero E] : ofMatrix (𝕜 := 𝕜) (0 : Matrix (Fin m) (Fin n) E) = 0 := rfl

/-- `OpMatrix.ofMatrix` preserves matrix addition. -/
@[simp] lemma ofMatrix_add [Add E] (x y : Matrix (Fin m) (Fin n) E) :
    ofMatrix (𝕜 := 𝕜) (x + y) = ofMatrix x + ofMatrix y := rfl

/-- `OpMatrix.ofMatrix` preserves matrix negation. -/
@[simp] lemma ofMatrix_neg [Neg E] (x : Matrix (Fin m) (Fin n) E) :
    ofMatrix (𝕜 := 𝕜) (-x) = -ofMatrix x := rfl

/-- `OpMatrix.ofMatrix` preserves matrix subtraction. -/
@[simp] lemma ofMatrix_sub [Sub E] (x y : Matrix (Fin m) (Fin n) E) :
    ofMatrix (𝕜 := 𝕜) (x - y) = ofMatrix x - ofMatrix y := rfl

/-- `OpMatrix.ofMatrix` preserves scalar multiplication. -/
@[simp] lemma ofMatrix_smul [SMul R E] (c : R) (x : Matrix (Fin m) (Fin n) E) :
    ofMatrix (𝕜 := 𝕜) (c • x) = c • ofMatrix x := rfl

/-- Additive commutative monoid structure on `OpMatrix 𝕜 m n E`. -/
instance instAddCommMonoid [AddCommMonoid E] : AddCommMonoid (OpMatrix 𝕜 m n E) :=
  Function.Injective.addCommMonoid toMatrix (fun _ _ ↦ OpMatrix.ext) rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `OpMatrix 𝕜 m n E`. -/
instance instAddCommGroup [AddCommGroup E] : AddCommGroup (OpMatrix 𝕜 m n E) :=
  Function.Injective.addCommGroup toMatrix (fun _ _ ↦ OpMatrix.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `OpMatrix 𝕜 m n E`. -/
instance instModule [Semiring R] [AddCommMonoid E] [Module R E] : Module R (OpMatrix 𝕜 m n E) :=
  Function.Injective.module R ⟨⟨toMatrix, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ OpMatrix.ext)
    (fun _ _ ↦ rfl)
section LinearEquiv
variable [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
/-- Linear equivalence between `Matrix (Fin m) (Fin n) E` and `OpMatrix 𝕜 m n E`. -/
def ofMatrixₗ : Matrix (Fin m) (Fin n) E ≃ₗ[𝕜] OpMatrix 𝕜 m n E :=
  { ofMatrix (𝕜 := 𝕜) with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluating `OpMatrix.ofMatrixₗ` agrees with `OpMatrix.ofMatrix`. -/
@[simp] lemma ofMatrixₗ_apply (x : Matrix (Fin m) (Fin n) E) : ofMatrixₗ (𝕜 := 𝕜) x = ofMatrix x :=
  rfl

/-- Evaluating `(OpMatrix.ofMatrixₗ).symm` extracts the underlying matrix `y.toMatrix`. -/
@[simp] lemma ofMatrixₗ_symm_apply (y : OpMatrix 𝕜 m n E) :
    (ofMatrixₗ (𝕜 := 𝕜)).symm y = y.toMatrix := rfl
end LinearEquiv
end Algebra
section Normed
variable {𝕜 : Type*} {m n : ℕ} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
/-- Operator-space matrix norm on `OpMatrix 𝕜 m n E`. -/
noncomputable instance instNorm : Norm (OpMatrix 𝕜 m n E) :=
  ⟨fun y ↦ OperatorSpace.matrixNorm 𝕜 m n y.toMatrix⟩

/-- Definitional unfolding of the norm on `OpMatrix 𝕜 m n E` as `OperatorSpace.matrixNorm`. -/
lemma norm_def (y : OpMatrix 𝕜 m n E) : ‖y‖ = OperatorSpace.matrixNorm 𝕜 m n y.toMatrix := rfl

/-- Bundled `NormedSpace.Core` witness for `OpMatrix 𝕜 m n E`. -/
theorem normedCore : NormedSpace.Core 𝕜 (OpMatrix 𝕜 m n E) where
  norm_nonneg y := OperatorSpace.matrixNorm_nonneg y.toMatrix
  norm_smul c y := OperatorSpace.matrixNorm_smul c y.toMatrix
  norm_triangle x y := OperatorSpace.matrixNorm_add_le x.toMatrix y.toMatrix
  norm_eq_zero_iff y := (OperatorSpace.matrixNorm_eq_zero_iff y.toMatrix).trans
    ⟨OpMatrix.ext, congrArg toMatrix⟩

/-- Normed additive group structure on `OpMatrix 𝕜 m n E` given by `OperatorSpace.matrixNorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (OpMatrix 𝕜 m n E) :=
  NormedAddCommGroup.ofCore normedCore

/-- Normed `𝕜`-space structure on `OpMatrix 𝕜 m n E`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (OpMatrix 𝕜 m n E) :=
  NormedSpace.ofCore normedCore

/-- The norm of `OpMatrix.ofMatrix x` equals `OperatorSpace.matrixNorm 𝕜 m n x`. -/
@[simp] lemma norm_ofMatrix (x : Matrix (Fin m) (Fin n) E) :
    ‖ofMatrix (𝕜 := 𝕜) x‖ = OperatorSpace.matrixNorm 𝕜 m n x := rfl

/-- Matrix-unit placement `v ↦ [v]_{i,j}` bundled as a `𝕜`-linear isometry into
`OpMatrix 𝕜 m n E`. -/
noncomputable def singleLinearIsometry (i : Fin m) (j : Fin n) :
    E →ₗᵢ[𝕜] OpMatrix 𝕜 m n E where
  toFun v := ofMatrix (Matrix.single i j v)
  map_add' u v := OpMatrix.ext <| Matrix.ext fun a b ↦ by by_cases h : i = a ∧ j = b <;> simp [h]
  map_smul' c v := OpMatrix.ext <| Matrix.ext fun a b ↦ by by_cases h : i = a ∧ j = b <;> simp [h]
  norm_map' v := OperatorSpace.matrixNorm_single i j v

/-- The underlying matrix of `OpMatrix.singleLinearIsometry i j v` is `Matrix.single i j v`. -/
@[simp] lemma toMatrix_singleLinearIsometry (i : Fin m) (j : Fin n) (v : E) :
    (singleLinearIsometry (𝕜 := 𝕜) i j v).toMatrix = Matrix.single i j v := rfl

/-- Zero-extension along index injections `ι : Fin m ↪ Fin m'` and `κ : Fin n ↪ Fin n'` bundled as
a `𝕜`-linear isometry `OpMatrix 𝕜 m n E →ₗᵢ[𝕜] OpMatrix 𝕜 m' n' E`. -/
noncomputable def embedMatrixₗᵢ {m' n' : ℕ} (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n') :
    OpMatrix 𝕜 m n E →ₗᵢ[𝕜] OpMatrix 𝕜 m' n' E where
  toFun y := ofMatrix (OperatorSpace.embedMatrix ι κ y.toMatrix)
  map_add' x y := by simp [← ofMatrix_add, OperatorSpace.embedMatrix_add]
  map_smul' c y := by simp [← ofMatrix_smul, OperatorSpace.embedMatrix_smul]
  norm_map' y := OperatorSpace.matrixNorm_embedMatrix ι κ y.toMatrix

/-- The underlying matrix of `OpMatrix.embedMatrixₗᵢ ι κ y` is
`OperatorSpace.embedMatrix ι κ y.toMatrix`. -/
@[simp] lemma toMatrix_embedMatrixₗᵢ {m' n' : ℕ} (ι : Fin m ↪ Fin m') (κ : Fin n ↪ Fin n')
    (y : OpMatrix 𝕜 m n E) :
    (embedMatrixₗᵢ (𝕜 := 𝕜) ι κ y).toMatrix = OperatorSpace.embedMatrix ι κ y.toMatrix := rfl

/-- Continuous linear equivalence between `Matrix (Fin m) (Fin n) E` (equipped with the product
norm topology of `E^{Fin m × Fin n}`) and `OpMatrix 𝕜 m n E` (equipped with
`OperatorSpace.matrixNorm`), establishing that `OperatorSpace.matrixNorm` induces the product
topology. -/
noncomputable def ofMatrixL : Matrix (Fin m) (Fin n) E ≃L[𝕜] OpMatrix 𝕜 m n E where
  toLinearEquiv := ofMatrixₗ (𝕜 := 𝕜)
  continuous_toFun := by
    suffices Continuous fun x : Matrix (Fin m) (Fin n) E ↦
        ∑ i : Fin m, ∑ j : Fin n, singleLinearIsometry (𝕜 := 𝕜) i j (x i j) by
      refine this.congr fun x ↦ OpMatrix.ext ?_
      change (ofMatrixₗ (𝕜 := 𝕜)).symm.toAddMonoidHom
          (∑ i : Fin m, ∑ j : Fin n, singleLinearIsometry (𝕜 := 𝕜) i j (x i j)) = x
      simp only [map_sum]
      exact (Matrix.matrix_eq_sum_single x).symm
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact (singleLinearIsometry (𝕜 := 𝕜) i j).continuous.comp
      ((continuous_apply j).comp (continuous_apply i))
  continuous_invFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    let f : OpMatrix 𝕜 m n E →L[𝕜] E := LinearMap.mkContinuous
      { toFun := fun y ↦ y.toMatrix i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun y ↦ by
        rw [one_mul, norm_def]; exact OperatorSpace.norm_entry_le_matrixNorm y.toMatrix i j)
    exact f.continuous

/-- Evaluating `OpMatrix.ofMatrixL` agrees with `OpMatrix.ofMatrix`. -/
@[simp] lemma ofMatrixL_apply (x : Matrix (Fin m) (Fin n) E) :
    ofMatrixL (𝕜 := 𝕜) x = ofMatrix x := rfl

/-- Evaluating `(OpMatrix.ofMatrixL).symm` extracts the underlying matrix `y.toMatrix`. -/
@[simp] lemma ofMatrixL_symm_apply (y : OpMatrix 𝕜 m n E) :
    (ofMatrixL (𝕜 := 𝕜)).symm y = y.toMatrix := rfl

/-- Completeness of `OpMatrix 𝕜 m n E` inherited coordinatewise from `[CompleteSpace E]`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (OpMatrix 𝕜 m n E) :=
  let e : Matrix (Fin m) (Fin n) E ≃ᵤ OpMatrix 𝕜 m n E :=
    { toEquiv := ofMatrix (𝕜 := 𝕜)
      uniformContinuous_toFun := uniformContinuous_addMonoidHom_of_continuous
        (f := (ofMatrixₗ (𝕜 := 𝕜)).toAddMonoidHom) (ofMatrixL (𝕜 := 𝕜)).continuous
      uniformContinuous_invFun := uniformContinuous_addMonoidHom_of_continuous
        (f := (ofMatrixₗ (𝕜 := 𝕜)).symm.toAddMonoidHom) (ofMatrixL (𝕜 := 𝕜)).symm.continuous }
  e.completeSpace_iff.mp inferInstance
end Normed
end OpMatrix
