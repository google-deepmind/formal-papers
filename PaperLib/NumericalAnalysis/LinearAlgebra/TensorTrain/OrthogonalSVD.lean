module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral

/-!
# Tensor Trains, Uniform-Mode Unfoldings, and TT-SVD Orthogonal Decompositions

This module develops uniform-mode unfoldings and orthogonal projection geometry for
finite-dimensional tensor-train decompositions `T : TensorTrain.TTDecomposition d (fun _ ↦ n) r ℝ`
on uniform-mode real tensors `(Fin d → Fin n) → ℝ`, built directly on
`TensorTrain.TTDecomposition`, `TensorTrain.prefixUnfolding`, and `TensorTrain.spliceIdxEquiv`:

1. **Canonical index splittings and `k`-th unfoldings**:
   `TensorTrain.finPrefixEquiv`, `TensorTrain.finSuffixEquiv`, `TensorTrain.finSplitEquiv`,
   `TensorTrain.finPrefixStepEquiv`, `TensorTrain.finSuffixStepEquiv`, and
   `TensorTrain.unfolding` (factored onto `TensorTrain.prefixUnfolding`), together with
   Frobenius-norm preservation (`TensorTrain.frobNormSq_unfolding`,
   `TensorTrain.frobNorm_unfolding`), linearity (`unfolding_add`, `unfolding_sub`,
   `unfolding_smul`), and rank-one outer-product factorization (`unfolding_outerProd`).
2. **Prefix unfolding matrices and orthogonal projectors**:
   `TensorTrain.TTDecomposition.prefixUnfoldMat`, `TensorTrain.TTDecomposition.stepMat`,
   `TensorTrain.TTDecomposition.prefixProj`, `TensorTrain.TTDecomposition.stepProj`, Kronecker step
   recurrence (`TensorTrain.TTDecomposition.prefixUnfoldMat_succ_eq_kronecker_mul`), full-prefix
   evaluation (`TensorTrain.TTDecomposition.eval_eq_prefixUnfoldMat_last`), and projected last-core
   reconstruction (`TensorTrain.TTDecomposition.unfolding_eval_last_eq`).
3. **Left-orthogonality and TT-SVD Pythagorean error decompositions**:
   `TensorTrain.TTDecomposition.IsLeftOrthogonal`, preservation of orthonormal columns across all
   prefix matrices (`TensorTrain.TTDecomposition.isOrthonormalCols_prefixUnfoldMat`), the
   single-step Kronecker-projector isometry and Pythagorean recursion
   (`TensorTrain.TTDecomposition.frobNormSq_stepProj_sub_eq`,
   `TensorTrain.TTDecomposition.frobNormSq_proj_sub_eq_add`,
   `TensorTrain.TTDecomposition.frobNormSq_prefixProj_sub_eq_sum`), and the final-core perturbation
   decomposition (`TensorTrain.TTDecomposition.frobNormSq_sub_eval_eq_add`).

## Main declarations

- `TensorTrain.finPrefixEquiv`, `TensorTrain.finSuffixEquiv`, `TensorTrain.finSplitEquiv`,
  `TensorTrain.finPrefixStepEquiv`, `TensorTrain.finSuffixStepEquiv`, `TensorTrain.unfolding`,
  `TensorTrain.rank_unfolding_eq_rank_prefixUnfolding`, `TensorTrain.frobNormSq_unfolding`,
  `TensorTrain.frobNorm_unfolding`, `TensorTrain.unfolding_outerProd`.
- `TensorTrain.TTDecomposition.prefixUnfoldMat`, `TensorTrain.TTDecomposition.stepMat`,
  `TensorTrain.TTDecomposition.prefixProj`, `TensorTrain.TTDecomposition.stepProj`,
  `TensorTrain.TTDecomposition.prefixUnfoldMat_succ_eq_kronecker_mul`,
  `TensorTrain.TTDecomposition.eval_eq_prefixUnfoldMat_last`,
  `TensorTrain.TTDecomposition.unfolding_eval_last_eq`.
- `TensorTrain.TTDecomposition.IsLeftOrthogonal`,
  `TensorTrain.TTDecomposition.isOrthonormalCols_prefixUnfoldMat`,
  `TensorTrain.TTDecomposition.frobNormSq_stepProj_sub_eq`,
  `TensorTrain.TTDecomposition.frobNormSq_proj_sub_eq_add`,
  `TensorTrain.TTDecomposition.frobNormSq_prefixProj_sub_eq_sum`,
  `TensorTrain.TTDecomposition.frobNormSq_sub_eval_eq_add`.
- `TensorTrain.witnessLeftOrthogonalFinTwo`, `TensorTrain.witnessNonOrthogonalFinTwo`.
-/

public section

open scoped Kronecker Matrix

namespace TensorTrain

open PaperLib.Matrix

/-! ### 1. Canonical index bijections and `k`-th tensor unfoldings -/

section IndexBijections

/-- Canonical equivalence identifying `Fin k → α` with prefix-indexed tuples
`(q : {q : Fin d // q.1 < k}) → α` for `k ≤ d`. -/
@[expose] def finPrefixEquiv {α : Type*} (d k : ℕ) (hk : k ≤ d) :
    (Fin k → α) ≃ ((q : {q : Fin d // q.val < k}) → α) where
  toFun f q := f ⟨q.val.val, q.property⟩
  invFun u i := u ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩, i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `TensorTrain.finPrefixEquiv`. -/
@[simp, grind =] theorem finPrefixEquiv_apply {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (f : Fin k → α) (q : {q : Fin d // q.val < k}) :
    finPrefixEquiv d k hk f q = f ⟨q.val.val, q.property⟩ := rfl

/-- Inverse application of `TensorTrain.finPrefixEquiv`. -/
@[simp, grind =] theorem finPrefixEquiv_symm_apply {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (u : (q : {q : Fin d // q.val < k}) → α) (i : Fin k) :
    (finPrefixEquiv d k hk).symm u i = u ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩, i.isLt⟩ := rfl

/-- Canonical equivalence identifying `Fin (d - k) → α` with suffix-indexed tuples
`(q : {q : Fin d // k ≤ q.1}) → α` for `k ≤ d`. -/
@[expose] def finSuffixEquiv {α : Type*} (d k : ℕ) (hk : k ≤ d) :
    (Fin (d - k) → α) ≃ ((q : {q : Fin d // k ≤ q.val}) → α) where
  toFun g q := g ⟨q.val.val - k, by have := q.val.isLt; omega⟩
  invFun v j := v ⟨⟨k + j.val, by omega⟩, Nat.le_add_right k j.val⟩
  left_inv g := funext fun j ↦ congrArg g (Fin.ext (by dsimp; omega))
  right_inv v := funext fun q ↦
    congrArg v (Subtype.ext (Fin.ext (by have := q.property; dsimp; omega)))

/-- Forward application of `TensorTrain.finSuffixEquiv`. -/
@[simp, grind =] theorem finSuffixEquiv_apply {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (g : Fin (d - k) → α) (q : {q : Fin d // k ≤ q.val}) :
    finSuffixEquiv d k hk g q = g ⟨q.val.val - k, by have := q.val.isLt; omega⟩ := rfl

/-- Inverse application of `TensorTrain.finSuffixEquiv`. -/
@[simp, grind =] theorem finSuffixEquiv_symm_apply {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (v : (q : {q : Fin d // k ≤ q.val}) → α) (j : Fin (d - k)) :
    (finSuffixEquiv d k hk).symm v j = v ⟨⟨k + j.val, by omega⟩, Nat.le_add_right k j.val⟩ := rfl

/-- Canonical bijection splitting a `d`-tuple `Fin d → α` into its prefix of length `k` and
suffix of length `d - k` for any `k ≤ d`. -/
@[expose] def finSplitEquiv {α : Type*} (d k : ℕ) (hk : k ≤ d) :
    (Fin d → α) ≃ (Fin k → α) × (Fin (d - k) → α) where
  toFun idx :=
    (fun i ↦ idx ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
     fun j ↦ idx ⟨k + j.val, by omega⟩)
  invFun p t :=
    if h : t.val < k then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - k, by omega⟩
  left_inv idx := by
    funext t; by_cases h : t.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg idx (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ ?_)
    have hnot : ¬ (k + j.val < k) := by omega
    simp only [hnot, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- Evaluation of the left component of `TensorTrain.finSplitEquiv`. -/
@[simp, grind =] theorem finSplitEquiv_apply_fst {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (idx : Fin d → α) (i : Fin k) :
    (finSplitEquiv d k hk idx).1 i = idx ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := rfl

/-- Evaluation of the right component of `TensorTrain.finSplitEquiv`. -/
@[simp, grind =] theorem finSplitEquiv_apply_snd {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (idx : Fin d → α) (j : Fin (d - k)) :
    (finSplitEquiv d k hk idx).2 j = idx ⟨k + j.val, by omega⟩ := rfl

/-- Evaluation of `(TensorTrain.finSplitEquiv d k hk).symm` at an index `t : Fin d`. -/
theorem finSplitEquiv_symm_apply {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (p : (Fin k → α) × (Fin (d - k) → α)) (t : Fin d) :
    (finSplitEquiv d k hk).symm p t =
      if h : t.val < k then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - k, by omega⟩ := rfl

/-- Compatibility identifying `(finSplitEquiv d k hk).symm` on `Fin n` with
`TensorTrain.spliceIdxEquiv`. -/
theorem finSplitEquiv_symm_eq_spliceIdxEquiv {d n : ℕ} (k : ℕ) (hk : k ≤ d)
    (i : Fin k → Fin n) (j : Fin (d - k) → Fin n) :
    (finSplitEquiv d k hk).symm (i, j) =
      spliceIdxEquiv d (fun _ ↦ n) k (finPrefixEquiv d k hk i, finSuffixEquiv d k hk j) := by
  funext t
  rw [finSplitEquiv_symm_apply, spliceIdxEquiv_apply, spliceIdx_def]
  by_cases h : t.val < k
  · simp only [h, ↓reduceDIte]; rfl
  · simp only [h, ↓reduceDIte]; rfl

/-- Canonical prefix-step bijection appending one coordinate to a `k`-tuple to form a
`(k + 1)`-tuple. -/
@[expose] def finPrefixStepEquiv {α : Type*} (k : ℕ) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p t := if h : t.val < k then p.1 ⟨t.val, h⟩ else p.2
  invFun f := (fun i ↦ f i.castSucc, f (Fin.last k))
  left_inv p := Prod.ext (funext fun i ↦ by simp [i.isLt]) (by simp)
  right_inv f := by
    funext t; by_cases h : t.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))

/-- Evaluation of `TensorTrain.finPrefixStepEquiv` at an index `t : Fin (k + 1)`. -/
theorem finPrefixStepEquiv_apply {α : Type*} (k : ℕ) (p : (Fin k → α) × α) (t : Fin (k + 1)) :
    finPrefixStepEquiv k p t = if h : t.val < k then p.1 ⟨t.val, h⟩ else p.2 := rfl

/-- Evaluation of `(TensorTrain.finPrefixStepEquiv k).symm` on `f : Fin (k + 1) → α`. -/
@[simp, grind =] theorem finPrefixStepEquiv_symm_apply {α : Type*} (k : ℕ)
    (f : Fin (k + 1) → α) :
    (finPrefixStepEquiv k).symm f = (fun i : Fin k ↦ f i.castSucc, f (Fin.last k)) := rfl

/-- Canonical suffix-step bijection prepending one coordinate to a `(d - (k + 1))`-tuple to form a
`(d - k)`-tuple for `k + 1 ≤ d`. -/
@[expose] def finSuffixStepEquiv {α : Type*} (d k : ℕ) (hk : k + 1 ≤ d) :
    α × (Fin (d - (k + 1)) → α) ≃ (Fin (d - k) → α) where
  toFun p t := if h : t.val = 0 then p.1 else p.2 ⟨t.val - 1, by omega⟩
  invFun g := (g ⟨0, by omega⟩, fun j ↦ g ⟨j.val + 1, by omega⟩)
  left_inv p := by
    refine Prod.ext (by simp) (funext fun j ↦ ?_)
    have hne : j.val + 1 ≠ 0 := Nat.succ_ne_zero j.val
    simp only [hne, ↓reduceDIte]; exact congrArg p.2 (Fin.ext rfl)
  right_inv g := by
    funext t; by_cases h : t.val = 0
    · simp only [h, ↓reduceDIte]; exact congrArg g (Fin.ext (by dsimp; omega))
    · simp only [h, ↓reduceDIte]; exact congrArg g (Fin.ext (by dsimp; omega))

/-- Evaluation of `TensorTrain.finSuffixStepEquiv` at `t : Fin (d - k)`. -/
theorem finSuffixStepEquiv_apply {α : Type*} (d k : ℕ) (hk : k + 1 ≤ d)
    (p : α × (Fin (d - (k + 1)) → α)) (t : Fin (d - k)) :
    finSuffixStepEquiv d k hk p t = if h : t.val = 0 then p.1 else p.2 ⟨t.val - 1, by omega⟩ := rfl

/-- Compatibility between `finSplitEquiv` at `k + 1` and `k` via `finPrefixStepEquiv` and
`finSuffixStepEquiv`: shifting mode `k` from the prefix to the suffix leaves the assembled
`d`-tuple unchanged. -/
theorem finSplitEquiv_symm_prefixStep {α : Type*} (d k : ℕ) (hk : k + 1 ≤ d)
    (a : Fin k → α) (x : α) (b : Fin (d - (k + 1)) → α) :
    (finSplitEquiv d (k + 1) hk).symm (finPrefixStepEquiv k (a, x), b) =
      (finSplitEquiv d k (Nat.le_of_succ_le hk)).symm
        (a, finSuffixStepEquiv d k hk (x, b)) := by
  funext t
  rw [finSplitEquiv_symm_apply, finSplitEquiv_symm_apply]
  by_cases hlt : t.val < k
  · have hlt1 : t.val < k + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hlt1, finPrefixStepEquiv_apply]
  · by_cases heq : t.val = k
    · have hlt1 : t.val < k + 1 := by omega
      have hsub : t.val - k = 0 := by omega
      simp [hlt, hlt1, hsub, finPrefixStepEquiv_apply, finSuffixStepEquiv_apply]
    · have hnot1 : ¬ (t.val < k + 1) := by omega
      have hsub : t.val - k ≠ 0 := by omega
      simp only [hlt, hnot1, ↓reduceDIte, finSuffixStepEquiv_apply, hsub]
      exact congrArg b (Fin.ext (by dsimp; omega))

end IndexBijections

section Unfolding

/-- The canonical uniform-mode **`k`-th unfolding** (matricization) of a `d`-mode tensor
`T : (Fin d → Fin n) → R` for `k ≤ d`, factored onto `TensorTrain.prefixUnfolding` via
`finPrefixEquiv` and `finSuffixEquiv`. -/
def unfolding {d n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → R) :
    Matrix (Fin k → Fin n) (Fin (d - k) → Fin n) R :=
  (prefixUnfolding T k).submatrix (finPrefixEquiv d k hk) (finSuffixEquiv d k hk)

/-- Definitional expansion of `TensorTrain.unfolding`. -/
theorem unfolding_def {d n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → R) :
    unfolding k hk T = Matrix.of fun i j ↦ T ((finSplitEquiv d k hk).symm (i, j)) := by
  ext i j
  simp [unfolding, finSplitEquiv_symm_eq_spliceIdxEquiv]

/-- Entrywise evaluation of `TensorTrain.unfolding`. -/
@[simp, grind =] theorem unfolding_apply {d n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ d)
    (T : (Fin d → Fin n) → R) (i : Fin k → Fin n) (j : Fin (d - k) → Fin n) :
    unfolding k hk T i j = T ((finSplitEquiv d k hk).symm (i, j)) := by
  simp [unfolding, finSplitEquiv_symm_eq_spliceIdxEquiv]

/-- Matrix rank of `TensorTrain.unfolding` equals the rank of `TensorTrain.prefixUnfolding`. -/
theorem rank_unfolding_eq_rank_prefixUnfolding {d n : ℕ} {R : Type*} [CommRing R]
    (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → R) :
    (unfolding k hk T).rank = (prefixUnfolding T k).rank :=
  Matrix.rank_submatrix (prefixUnfolding T k) (finPrefixEquiv d k hk) (finSuffixEquiv d k hk)

/-- Unfolding the zero tensor yields the zero matrix. -/
@[simp, grind =] theorem unfolding_zero {d n : ℕ} {R : Type*} [Zero R] (k : ℕ) (hk : k ≤ d) :
    unfolding k hk (0 : (Fin d → Fin n) → R) = 0 := by ext i j; simp

/-- `TensorTrain.unfolding` is additive. -/
theorem unfolding_add {d n : ℕ} {R : Type*} [Add R] (k : ℕ) (hk : k ≤ d)
    (T₁ T₂ : (Fin d → Fin n) → R) :
    unfolding k hk (T₁ + T₂) = unfolding k hk T₁ + unfolding k hk T₂ := by ext i j; simp

/-- `TensorTrain.unfolding` preserves subtraction. -/
theorem unfolding_sub {d n : ℕ} {R : Type*} [Sub R] (k : ℕ) (hk : k ≤ d)
    (T₁ T₂ : (Fin d → Fin n) → R) :
    unfolding k hk (T₁ - T₂) = unfolding k hk T₁ - unfolding k hk T₂ := by ext i j; simp

/-- `TensorTrain.unfolding` commutes with scalar multiplication. -/
theorem unfolding_smul {d n : ℕ} {α R : Type*} [SMul α R] (k : ℕ) (hk : k ≤ d) (c : α)
    (T : (Fin d → Fin n) → R) :
    unfolding k hk (c • T) = c • unfolding k hk T := by ext i j; simp

/-- Step-shift compatibility between the `(k + 1)`-th and `k`-th unfoldings. -/
theorem unfolding_succ_prefixStep {d n : ℕ} {R : Type*} (k : ℕ) (hk : k + 1 ≤ d)
    (T : (Fin d → Fin n) → R) (a : Fin k → Fin n) (x : Fin n) (b : Fin (d - (k + 1)) → Fin n) :
    unfolding (k + 1) hk T (finPrefixStepEquiv k (a, x)) b =
      unfolding k (Nat.le_of_succ_le hk) T a (finSuffixStepEquiv d k hk (x, b)) := by
  simp only [unfolding_apply, finSplitEquiv_symm_prefixStep]

/-- The `k`-th unfolding of a rank-one outer product `Matrix.outerProd u` factors as the outer
product `Matrix.vecMulVec` of its prefix and suffix outer products. -/
theorem unfolding_outerProd {d n : ℕ} {R : Type*} [CommSemiring R]
    (k : ℕ) (hk : k ≤ d) (u : Fin d → Fin n → R) :
    unfolding k hk (Matrix.outerProd u) =
      Matrix.vecMulVec
        (Matrix.outerProd fun i : Fin k ↦ u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
        (Matrix.outerProd fun j : Fin (d - k) ↦ u ⟨k + j.val, by omega⟩) := by
  ext a b
  simp only [unfolding_apply, Matrix.outerProd_apply, Matrix.vecMulVec_apply]
  let e : Fin k ⊕ Fin (d - k) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  rw [← e.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hlt : (e (Sum.inl i)).val < k := by simp [e, i.isLt]
    simp only [finSplitEquiv_symm_apply, hlt, ↓reduceDIte]
    exact congrArg₂ u (Fin.ext (by simp [e])) (congrArg a (Fin.ext (by simp [e])))
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : ¬ ((e (Sum.inr j)).val < k) := by simp [e]
    simp only [finSplitEquiv_symm_apply, hnot, ↓reduceDIte]
    exact congrArg₂ u (Fin.ext (by simp [e])) (congrArg b (Fin.ext (by simp [e])))

/-- Squared Frobenius norm invariance under `TensorTrain.unfolding`:
`∑ i, ∑ j, (unfolding k hk T i j) ^ 2 = ∑ idx, (T idx) ^ 2`. -/
theorem frobNormSq_unfolding {d n : ℕ} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → ℝ) :
    ∑ i : Fin k → Fin n, ∑ j : Fin (d - k) → Fin n, (unfolding k hk T i j) ^ 2 =
      ∑ idx : Fin d → Fin n, (T idx) ^ 2 := by
  simp_rw [unfolding_apply, finSplitEquiv_symm_eq_spliceIdxEquiv]
  rw [← Fintype.sum_prod_type']
  let e := (Equiv.prodCongr (finPrefixEquiv d k hk) (finSuffixEquiv d k hk)).trans
    (spliceIdxEquiv d (fun _ ↦ n) k)
  exact e.sum_comp fun idx ↦ (T idx) ^ 2

/-- Matrix Frobenius norm `PaperLib.Matrix.frobNorm` of `unfolding k hk T` equals the tensor
Frobenius norm `Matrix.frobeniusNorm T`. -/
theorem frobNorm_unfolding {d n : ℕ} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → ℝ) :
    frobNorm (unfolding k hk T) = Matrix.frobeniusNorm T := by
  rw [frobNorm_def, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def,
    frobNormSq_unfolding]
  congr 1
  exact Finset.sum_congr rfl fun idx _ ↦ sq (T idx)

/-- Squared matrix Frobenius norm of `unfolding k hk T` equals `Matrix.frobeniusNorm T ^ 2`. -/
theorem frobNorm_sq_unfolding {d n : ℕ} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → ℝ) :
    frobNorm (unfolding k hk T) ^ 2 = Matrix.frobeniusNorm T ^ 2 := by
  rw [frobNorm_unfolding]

end Unfolding

/-- General matrix Frobenius Pythagorean identity: if `Aᵀ * B = 0`, then
`‖A + B‖_F^2 = ‖A‖_F^2 + ‖B‖_F^2`. -/
theorem frobNorm_add_sq_of_transpose_mul_eq_zero {m q : Type*}
    [Fintype m] [Fintype q] {A B : Matrix m q ℝ} (h : Aᵀ * B = 0) :
    frobNorm (A + B) ^ 2 = frobNorm A ^ 2 + frobNorm B ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  have hcross : ∑ i : m, ∑ j : q, A i j * B i j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congr_fun (congr_fun h j) j
    rw [Matrix.mul_apply, Matrix.zero_apply] at hj
    exact hj
  have hadd : ∑ i : m, ∑ j : q, ((A + B) i j) ^ 2 =
      ∑ i : m, ∑ j : q, ((A i j) ^ 2 + (B i j) ^ 2 + 2 * (A i j * B i j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.add_apply]; ring
  rw [hadd]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross]
  ring

/-! ### 2. Prefix unfolding matrices, Kronecker step matrices, and orthogonal projectors -/

namespace TTDecomposition

section PrefixAndProjectors

private def extendPrefixIdx {d n : ℕ} (k : ℕ) (_hk : k + 1 ≤ d)
    (f : Fin (k + 1) → Fin n) (p : Fin d) : Fin n :=
  if h : p.val < k + 1 then f ⟨p.val, h⟩ else f ⟨0, Nat.zero_lt_succ k⟩

variable {d n : ℕ} {r : Fin (d + 1) → ℕ}

/-- Left-unfolded `k`-th core matrix `coreLeftMat (T.cores ⟨k, hk⟩)` typed with explicit bond
indices `⟨k, _⟩` and `⟨k + 1, _⟩`. -/
@[expose] def coreMat (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k + 1 ≤ d) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) × Fin n)
      (Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) ℝ :=
  coreLeftMat (T.cores ⟨k, hk⟩)

/-- Entrywise evaluation of `TensorTrain.TTDecomposition.coreMat`. -/
@[simp, grind =] theorem coreMat_apply (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : ℕ)
    (hk : k + 1 ≤ d) (α : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)) (x : Fin n)
    (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    T.coreMat k hk (α, x) β = T.cores ⟨k, hk⟩ α x β := by
  rw [coreMat, coreLeftMat_apply]

/-- Matricized `k`-th prefix contraction matrix
`T.prefixUnfoldMat k hk : Matrix (Fin k → Fin n) (Fin (r ⟨k, _⟩)) ℝ` of a uniform-mode
`TTDecomposition`, built directly from row `0` of `TTDecomposition.prefixMat`. -/
def prefixUnfoldMat [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin k → Fin n) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ
  | 0, _ => Matrix.of fun _ β ↦ if β.val = 0 then (1 : ℝ) else 0
  | k + 1, hk => Matrix.of fun f β ↦
      T.prefixMat (k + 1) hk (extendPrefixIdx k hk f) ⟨0, NeZero.pos (r 0)⟩ β

/-- Base-case entrywise evaluation of `TTDecomposition.prefixUnfoldMat` at `k = 0`. -/
@[simp, grind =] theorem prefixUnfoldMat_zero_apply [NeZero (r 0)]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (h₀ : 0 ≤ d) (f : Fin 0 → Fin n)
    (β : Fin (r ⟨0, Nat.lt_succ_of_le h₀⟩)) :
    T.prefixUnfoldMat 0 h₀ f β = if β.val = 0 then (1 : ℝ) else 0 := by
  rfl

/-- Base case `k = 0` of `TTDecomposition.prefixUnfoldMat` when `r 0 = 1`. -/
theorem prefixUnfoldMat_zero [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (h₀ : 0 ≤ d) (hr0 : r 0 = 1) :
    T.prefixUnfoldMat 0 h₀ = Matrix.of fun _ _ ↦ 1 := by
  ext f β
  have hβ : β.val = 0 := by
    have hlt : β.val < r ⟨0, Nat.lt_succ_of_le h₀⟩ := β.isLt
    have hr : r ⟨0, Nat.lt_succ_of_le h₀⟩ = 1 := hr0
    omega
  rw [prefixUnfoldMat_zero_apply, Matrix.of_apply]
  simp [hβ]

/-- `TTDecomposition.prefixUnfoldMat` coincides entrywise with row `0` of
`TTDecomposition.prefixMat`. -/
theorem prefixUnfoldMat_apply_eq_prefixMat [NeZero (r 0)]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k ≤ d) (idx : Fin d → Fin n)
    (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    T.prefixUnfoldMat k hk (fun i : Fin k ↦ idx ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) β =
      T.prefixMat k hk idx ⟨0, NeZero.pos (r 0)⟩ β := by
  cases k with
  | zero =>
    rw [prefixUnfoldMat_zero_apply, prefixMat_zero, Matrix.one_apply]
    split_ifs with h1 h2 h3
    · rfl
    · exact False.elim (h2 (Fin.ext h1.symm))
    · exact False.elim (h1 (congrArg Fin.val h3).symm)
    · rfl
  | succ k =>
    change T.prefixMat (k + 1) hk (extendPrefixIdx k hk _) ⟨0, NeZero.pos (r 0)⟩ β = _
    have heq := T.prefixMat_eq_of_eq_lt (k + 1) hk
      (i := extendPrefixIdx k hk (fun i : Fin (k + 1) ↦ idx ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))
      (j := idx) fun q hq ↦ by simp [extendPrefixIdx, hq]
    rw [heq]

/-- Full tensor-train evaluation equals column `0` of the final prefix unfolding matrix
`T.prefixUnfoldMat d le_rfl`. -/
theorem eval_eq_prefixUnfoldMat_last [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (idx : Fin d → Fin n) :
    T.eval idx = T.prefixUnfoldMat d le_rfl idx ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [eval_def]
  exact (T.prefixUnfoldMat_apply_eq_prefixMat d le_rfl idx _).symm

/-- Entrywise step recurrence for `TTDecomposition.prefixUnfoldMat`. -/
theorem prefixUnfoldMat_succ_apply [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) (f : Fin (k + 1) → Fin n)
    (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    T.prefixUnfoldMat (k + 1) hk f β =
      ∑ α : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        T.prefixUnfoldMat k (Nat.le_of_succ_le hk) (fun i ↦ f i.castSucc) α *
          T.cores ⟨k, hk⟩ α (f (Fin.last k)) β := by
  change T.prefixMat (k + 1) hk (extendPrefixIdx k hk f) ⟨0, NeZero.pos (r 0)⟩ β = _
  rw [prefixMat_succ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hklt : k < k + 1 := Nat.lt_succ_self k
  have h1 : T.prefixMat k (Nat.le_of_succ_le hk) (extendPrefixIdx k hk f)
      ⟨0, NeZero.pos (r 0)⟩ α =
      T.prefixUnfoldMat k (Nat.le_of_succ_le hk) (fun i ↦ f i.castSucc) α := by
    rw [← T.prefixUnfoldMat_apply_eq_prefixMat k (Nat.le_of_succ_le hk) (extendPrefixIdx k hk f) α]
    congr 1; funext i
    simp [extendPrefixIdx, Nat.lt_succ_of_lt i.isLt]; rfl
  have h2 : T.slice ⟨k, hk⟩ (extendPrefixIdx k hk f ⟨k, hk⟩) α β =
      T.cores ⟨k, hk⟩ α (f (Fin.last k)) β := by
    rw [slice_apply]
    simp [extendPrefixIdx, hklt, Fin.last]
  rw [h1, h2]

/-- The Kronecker-lifted step matrix `(prefixUnfoldMat k ⊗ₖ 1)` reindexed to rows
`Fin (k + 1) → Fin n` via `(finPrefixStepEquiv k).symm`. -/
def stepMat [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k + 1 ≤ d) :
    Matrix (Fin (k + 1) → Fin n)
      (Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) × Fin n) ℝ :=
  (T.prefixUnfoldMat k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
    (finPrefixStepEquiv k).symm id

/-- Definitional expansion of `TTDecomposition.stepMat`. -/
theorem stepMat_def [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) :
    T.stepMat k hk =
      (T.prefixUnfoldMat k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (finPrefixStepEquiv k).symm id := by rfl

/-- Step factorization `prefixUnfoldMat (k + 1) = stepMat k * T.coreMat k hk`. -/
theorem prefixUnfoldMat_succ_eq_stepMat_mul [NeZero (r 0)]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k + 1 ≤ d) :
    T.prefixUnfoldMat (k + 1) hk = T.stepMat k hk * T.coreMat k hk := by
  ext f β
  rw [prefixUnfoldMat_succ_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (f (Fin.last k))]
  · simp [stepMat, Matrix.kroneckerMap_apply]
  · intro x _ hx
    simp [stepMat, Matrix.kroneckerMap_apply, Ne.symm hx]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Reindexing `prefixUnfoldMat (k + 1)` by `finPrefixStepEquiv k` recovers the Kronecker
contraction `(prefixUnfoldMat k ⊗ₖ 1) * T.coreMat k hk`. -/
theorem prefixUnfoldMat_succ_eq_kronecker_mul [NeZero (r 0)]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k + 1 ≤ d) :
    (T.prefixUnfoldMat (k + 1) hk).submatrix (finPrefixStepEquiv k) id =
      (T.prefixUnfoldMat k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        T.coreMat k hk := by
  ext p β
  rw [Matrix.submatrix_apply, id_eq, prefixUnfoldMat_succ_eq_stepMat_mul, Matrix.mul_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [stepMat]

/-- The prefix Gram projector `P_k = prefixUnfoldMat k * (prefixUnfoldMat k)ᵀ`. -/
def prefixProj [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ :=
  T.prefixUnfoldMat k hk * (T.prefixUnfoldMat k hk)ᵀ

/-- Definitional expansion of `TTDecomposition.prefixProj`. -/
theorem prefixProj_def [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (k : ℕ) (hk : k ≤ d) :
    T.prefixProj k hk = T.prefixUnfoldMat k hk * (T.prefixUnfoldMat k hk)ᵀ := by rfl

/-- At `k = 0`, `T.prefixProj 0 h₀ = 1`. -/
@[simp] theorem prefixProj_zero [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (h₀ : 0 ≤ d) : T.prefixProj 0 h₀ = 1 := by
  ext f g
  have hfg : f = g := Subsingleton.elim f g
  subst hfg
  rw [prefixProj_def, Matrix.mul_apply, Matrix.one_apply_eq]
  simp only [Matrix.transpose_apply, prefixUnfoldMat_zero_apply]
  rw [Finset.sum_eq_single ⟨0, NeZero.pos (r 0)⟩]
  · simp
  · intro β _ hβ
    have hne : β.val ≠ 0 := fun h ↦ hβ (Fin.ext h)
    simp [hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- The step Kronecker projector `Q_k = stepMat k * (stepMat k)ᵀ` on `Fin (k + 1) → Fin n`. -/
def stepProj [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k + 1 ≤ d) :
    Matrix (Fin (k + 1) → Fin n) (Fin (k + 1) → Fin n) ℝ :=
  T.stepMat k hk * (T.stepMat k hk)ᵀ

/-- Definitional expansion of `TTDecomposition.stepProj`. -/
theorem stepProj_def [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) :
    T.stepProj k hk = T.stepMat k hk * (T.stepMat k hk)ᵀ := by rfl

/-- Reindexing `T.stepProj k hk` by `finPrefixStepEquiv k` yields `T.prefixProj k _ ⊗ₖ 1`. -/
theorem stepProj_submatrix [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) :
    (T.stepProj k hk).submatrix (finPrefixStepEquiv k) (finPrefixStepEquiv k) =
      T.prefixProj k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.submatrix_apply, stepProj_def, stepMat_def, prefixProj_def, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Equiv.symm_apply_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single x₁]
  · by_cases hx : x₁ = x₂
    · subst hx; simp
    · have hx' : x₂ ≠ x₁ := Ne.symm hx
      simp [hx, hx']
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma unfolding_eval_last_eq_aux {m n : ℕ} {r : Fin (m + 2) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last (m + 1)))] (T : TTDecomposition (m + 1) (fun _ ↦ n) r ℝ)
    (C : (Fin (m + 1) → Fin n) → ℝ) (k : ℕ) (hk : k ≤ m + 1) (hkm : k = m)
    (hlast : ∀ (α : Fin (r (⟨k, by omega⟩ : Fin (m + 1)).castSucc)) (x : Fin n),
      T.cores ⟨k, by omega⟩ α x
          (Fin.cast (congr_arg r (Fin.ext (by simp; omega)))
            ⟨0, NeZero.pos (r (Fin.last (m + 1)))⟩) =
        ((T.prefixUnfoldMat k hk)ᵀ * unfolding k hk C) α (fun _ ↦ x)) :
    unfolding k hk T.eval =
      T.prefixUnfoldMat k hk * (T.prefixUnfoldMat k hk)ᵀ * unfolding k hk C := by
  subst k
  rw [Matrix.mul_assoc]
  ext a b
  simp only [unfolding_apply, eval_eq_prefixUnfoldMat_last, prefixUnfoldMat_succ_apply,
    Matrix.mul_apply]
  have hpref : (fun i : Fin m ↦
      (finSplitEquiv (m + 1) m hk).symm (a, b) i.castSucc) = a := by
    funext i
    have hi : (i.castSucc : Fin (m + 1)).val < m := i.isLt
    simp only [finSplitEquiv_symm_apply, hi, ↓reduceDIte]
    exact congrArg a (Fin.ext rfl)
  have hlast_idx :
      (finSplitEquiv (m + 1) m hk).symm (a, b) (Fin.last m) = b ⟨0, by omega⟩ := by
    have hnot : ¬ ((Fin.last m : Fin (m + 1)).val < m) := by simp
    simp only [finSplitEquiv_symm_apply, hnot, ↓reduceDIte]
    exact congrArg b (Fin.ext (by simp))
  have hb : (fun _ : Fin (m + 1 - m) ↦ b ⟨0, by omega⟩) = b := by
    funext t
    exact congrArg b (Fin.ext (by omega))
  rw [hpref, hlast_idx]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hl := hlast α (b ⟨0, by omega⟩)
  rw [hb, Matrix.mul_apply] at hl
  have hcast :
      Fin.cast (congr_arg r (Fin.ext (by simp : (⟨m, by omega⟩ : Fin (m + 1)).succ.val =
        (Fin.last (m + 1)).val))) ⟨0, NeZero.pos (r (Fin.last (m + 1)))⟩ =
        ⟨0, NeZero.pos (r (Fin.last (m + 1)))⟩ :=
    Fin.ext rfl
  rw [hcast] at hl
  rw [hl]
  simp only [unfolding_apply]

/-- **Projected last-core reconstruction**: when `1 ≤ d` and the last TT-core entry at `β = 0` is
given by `T.cores (d - 1) α x 0 = ((prefixUnfoldMat (d - 1))ᵀ * C^{(d - 1)}) α (fun _ ↦ x)`, the
`(d - 1)`-th unfolding of `T.eval` equals
`prefixUnfoldMat (d - 1) * (prefixUnfoldMat (d - 1))ᵀ * unfolding (d - 1) C`. -/
theorem unfolding_eval_last_eq [NeZero (r 0)] [NeZero (r (Fin.last d))] (hd : 1 ≤ d)
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (C : (Fin d → Fin n) → ℝ)
    (hlast : ∀ (α : Fin (r (⟨d - 1, by omega⟩ : Fin d).castSucc)) (x : Fin n),
      T.cores ⟨d - 1, by omega⟩ α x
          (Fin.cast (congr_arg r (Fin.ext (by simp; omega))) ⟨0, NeZero.pos (r (Fin.last d))⟩) =
        ((T.prefixUnfoldMat (d - 1) (Nat.sub_le d 1))ᵀ *
          unfolding (d - 1) (Nat.sub_le d 1) C) α (fun _ ↦ x)) :
    unfolding (d - 1) (Nat.sub_le d 1) T.eval =
      T.prefixUnfoldMat (d - 1) (Nat.sub_le d 1) *
        (T.prefixUnfoldMat (d - 1) (Nat.sub_le d 1))ᵀ *
        unfolding (d - 1) (Nat.sub_le d 1) C := by
  cases d with
  | zero => omega
  | succ m =>
    exact unfolding_eval_last_eq_aux T C (m + 1 - 1) (Nat.sub_le (m + 1) 1)
      (Nat.add_sub_cancel m 1) hlast

end PrefixAndProjectors

/-! ### 3. Left-orthogonality and TT-SVD orthogonal decompositions -/

section LeftOrthogonal

/-- A tensor train `T : TTDecomposition d n r R` is **left-orthogonal** if every non-terminal
left-unfolded core `coreLeftMat (T.cores k)` (`k + 1 < d`) has orthonormal columns. -/
def IsLeftOrthogonal {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) : Prop :=
  ∀ k : Fin d, k.val + 1 < d → (coreLeftMat (T.cores k)).IsOrthonormalCols

/-- Definitional expansion of `TensorTrain.TTDecomposition.IsLeftOrthogonal`. -/
theorem isLeftOrthogonal_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [Semiring R] (T : TTDecomposition d n r R) :
    T.IsLeftOrthogonal ↔
      ∀ k : Fin d, k.val + 1 < d → (coreLeftMat (T.cores k)).IsOrthonormalCols := Iff.rfl

/-- Characterization of `TensorTrain.TTDecomposition.IsLeftOrthogonal`. -/
@[grind =] theorem isLeftOrthogonal_iff {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [Semiring R] {T : TTDecomposition d n r R} :
    T.IsLeftOrthogonal ↔
      ∀ k : Fin d, k.val + 1 < d → (coreLeftMat (T.cores k)).IsOrthonormalCols := Iff.rfl

private lemma isOrthonormalCols_kronecker {m₁ n₁ m₂ n₂ R : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq n₁] [DecidableEq n₂] [CommSemiring R]
    {Q₁ : Matrix m₁ n₁ R} {Q₂ : Matrix m₂ n₂ R}
    (h₁ : Q₁.IsOrthonormalCols) (h₂ : Q₂.IsOrthonormalCols) :
    (Q₁ ⊗ₖ Q₂).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at h₁ h₂ ⊢
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  have h1 := congr_fun (congr_fun h₁ a₁) b₁
  have h2 := congr_fun (congr_fun h₂ a₂) b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1 h2
  have hfac :
      (∑ x : m₁, ∑ y : m₂, Q₁ x a₁ * Q₂ y a₂ * (Q₁ x b₁ * Q₂ y b₂)) =
        (∑ x : m₁, Q₁ x a₁ * Q₁ x b₁) * (∑ y : m₂, Q₂ y a₂ * Q₂ y b₂) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hfac, h1, h2]
  by_cases ha : a₁ = b₁ <;> by_cases hb : a₂ = b₂ <;> simp [ha, hb]

private lemma isOrthonormalCols_submatrix_equiv_left {m m' p R : Type*}
    [Fintype m] [Fintype m'] [DecidableEq p] [Semiring R]
    (e : m' ≃ m) {Q : Matrix m p R} (hQ : Q.IsOrthonormalCols) :
    (Q.submatrix e id).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  ext a b
  have h := congr_fun (congr_fun hQ a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at h ⊢
  rw [e.sum_comp (fun j ↦ Q j a * Q j b)]
  exact h

variable {d n : ℕ} {r : Fin (d + 1) → ℕ}

/-- The base prefix matrix `prefixUnfoldMat 0` has orthonormal columns when `r 0 = 1`. -/
theorem isOrthonormalCols_prefixUnfoldMat_zero [NeZero (r 0)]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (h₀ : 0 ≤ d) (hr0 : r 0 = 1) :
    (T.prefixUnfoldMat 0 h₀).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, T.prefixUnfoldMat_zero h₀ hr0]
  ext a b
  have hab : a = b := by
    have ha : a.val < r ⟨0, Nat.lt_succ_of_le h₀⟩ := a.isLt
    have hb : b.val < r ⟨0, Nat.lt_succ_of_le h₀⟩ := b.isLt
    have hr : r ⟨0, Nat.lt_succ_of_le h₀⟩ = 1 := hr0
    exact Fin.ext (by dsimp; omega)
  subst hab
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  change ∑ _ : Fin 0 → Fin n, (1 : ℝ) * 1 = 1
  simp

/-- **Left-orthogonality of prefix matrices**: if `T` is left-orthogonal and `r 0 = 1`, then
every prefix matrix `T.prefixUnfoldMat k` with `k < d` has orthonormal columns. -/
theorem isOrthonormalCols_prefixUnfoldMat [NeZero (r 0)]
    {T : TTDecomposition d (fun _ ↦ n) r ℝ} (hr0 : r 0 = 1) (hT : T.IsLeftOrthogonal)
    (k : ℕ) (hk : k < d) :
    (T.prefixUnfoldMat k (Nat.le_of_lt hk)).IsOrthonormalCols := by
  induction k with
  | zero => exact isOrthonormalCols_prefixUnfoldMat_zero T (Nat.zero_le d) hr0
  | succ k ih =>
    have hk' : k < d := Nat.lt_of_succ_lt hk
    have hstep : (T.stepMat k (Nat.le_of_lt hk)).IsOrthonormalCols :=
      isOrthonormalCols_submatrix_equiv_left (finPrefixStepEquiv k).symm
        (isOrthonormalCols_kronecker (ih hk') Matrix.isOrthonormalCols_one)
    rw [prefixUnfoldMat_succ_eq_stepMat_mul]
    exact hstep.mul (hT ⟨k, hk'⟩ hk)

/-- The Kronecker step matrix `T.stepMat k` has orthonormal columns for every `k + 1 ≤ d` when
`r 0 = 1` and `T.IsLeftOrthogonal`. -/
theorem isOrthonormalCols_stepMat [NeZero (r 0)]
    {T : TTDecomposition d (fun _ ↦ n) r ℝ} (hr0 : r 0 = 1) (hT : T.IsLeftOrthogonal)
    (k : ℕ) (hk : k + 1 ≤ d) :
    (T.stepMat k hk).IsOrthonormalCols :=
  isOrthonormalCols_submatrix_equiv_left (finPrefixStepEquiv k).symm
    (isOrthonormalCols_kronecker (isOrthonormalCols_prefixUnfoldMat hr0 hT k hk)
      Matrix.isOrthonormalCols_one)

private lemma proj_symm_idemp {m r' : Type*} [Fintype m] [Fintype r'] [DecidableEq r']
    {U : Matrix m r' ℝ} (hU : U.IsOrthonormalCols) :
    (U * Uᵀ)ᵀ = U * Uᵀ ∧ (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], ?_⟩
  calc (U * Uᵀ) * (U * Uᵀ)
      = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (1 : Matrix r' r' ℝ) * Uᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hU]
    _ = U * Uᵀ := by rw [Matrix.mul_one]

/-- **Step Kronecker-projection Frobenius identity**: for any tensor `C : (Fin d → Fin n) → ℝ`
and `k + 1 ≤ d`, the residual of `C^{(k + 1)}` under `Q_k = T.stepProj k` has the same squared
Frobenius norm as the residual of `C^{(k)}` under `P_k = T.prefixProj k`. -/
theorem frobNormSq_stepProj_sub_eq [NeZero (r 0)] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) (C : (Fin d → Fin n) → ℝ) :
    frobNorm (T.stepProj k hk * unfolding (k + 1) hk C - unfolding (k + 1) hk C) ^ 2 =
      frobNorm (T.prefixProj k (Nat.le_of_succ_le hk) *
        unfolding k (Nat.le_of_succ_le hk) C - unfolding k (Nat.le_of_succ_le hk) C) ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  have hentry : ∀ (a : Fin k → Fin n) (x : Fin n) (b : Fin (d - (k + 1)) → Fin n),
      (T.stepProj k hk * unfolding (k + 1) hk C) (finPrefixStepEquiv k (a, x)) b =
        (T.prefixProj k (Nat.le_of_succ_le hk) * unfolding k (Nat.le_of_succ_le hk) C)
          a (finSuffixStepEquiv d k hk (x, b)) := by
    intro a x b
    rw [Matrix.mul_apply, ← (finPrefixStepEquiv k).sum_comp, Fintype.sum_prod_type]
    have hsub : ∀ a' x',
        T.stepProj k hk (finPrefixStepEquiv k (a, x)) (finPrefixStepEquiv k (a', x')) =
          (T.prefixProj k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (a, x) (a', x') := fun a' x' ↦ by
      simpa using congr_fun (congr_fun (T.stepProj_submatrix k hk) (a, x)) (a', x')
    simp_rw [hsub, Matrix.kroneckerMap_apply, Matrix.one_apply, unfolding_succ_prefixStep]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'
      simp [Ne.symm hx']
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [← (finPrefixStepEquiv k).sum_comp, Fintype.sum_prod_type]
  have hrew :
      (∑ a : Fin k → Fin n, ∑ x : Fin n, ∑ b : Fin (d - (k + 1)) → Fin n,
        ((T.stepProj k hk * unfolding (k + 1) hk C - unfolding (k + 1) hk C)
          (finPrefixStepEquiv k (a, x)) b) ^ 2) =
      ∑ a : Fin k → Fin n, ∑ p : Fin n × (Fin (d - (k + 1)) → Fin n),
        ((T.prefixProj k (Nat.le_of_succ_le hk) * unfolding k (Nat.le_of_succ_le hk) C -
          unfolding k (Nat.le_of_succ_le hk) C) a (finSuffixStepEquiv d k hk p)) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.sub_apply, hentry a x b, unfolding_succ_prefixStep]
  rw [hrew]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (finSuffixStepEquiv d k hk).sum_comp fun c ↦
    ((T.prefixProj k (Nat.le_of_succ_le hk) * unfolding k (Nat.le_of_succ_le hk) C -
      unfolding k (Nat.le_of_succ_le hk) C) a c) ^ 2

/-- **TT-SVD single-step Pythagorean recursion**: for a left-orthogonal tensor train `T` with
`r 0 = 1`, any `k + 1 < d`, and any tensor `C : (Fin d → Fin n) → ℝ`,
`‖P_{k+1} C^{(k+1)} - C^{(k+1)}‖_F^2 = ‖P_{k+1} C^{(k+1)} - Q_k C^{(k+1)}‖_F^2 +
‖P_k C^{(k)} - C^{(k)}‖_F^2`. -/
theorem frobNormSq_proj_sub_eq_add [NeZero (r 0)]
    {T : TTDecomposition d (fun _ ↦ n) r ℝ} (hr0 : r 0 = 1) (hT : T.IsLeftOrthogonal)
    (k : ℕ) (hk : k + 1 < d) (C : (Fin d → Fin n) → ℝ) :
    frobNorm
        (T.prefixProj (k + 1) (Nat.le_of_lt hk) * unfolding (k + 1) (Nat.le_of_lt hk) C -
          unfolding (k + 1) (Nat.le_of_lt hk) C) ^ 2 =
      frobNorm
        (T.prefixProj (k + 1) (Nat.le_of_lt hk) * unfolding (k + 1) (Nat.le_of_lt hk) C -
          T.stepProj k (Nat.le_of_lt hk) * unfolding (k + 1) (Nat.le_of_lt hk) C) ^ 2 +
      frobNorm
        (T.prefixProj k (Nat.le_of_succ_le (Nat.le_of_lt hk)) *
          unfolding k (Nat.le_of_succ_le (Nat.le_of_lt hk)) C -
          unfolding k (Nat.le_of_succ_le (Nat.le_of_lt hk)) C) ^ 2 := by
  have hk_le : k + 1 ≤ d := Nat.le_of_lt hk
  let P := T.prefixProj (k + 1) hk_le
  let Q := T.stepProj k hk_le
  let M := unfolding (k + 1) hk_le C
  have hQ_orth : (T.stepMat k hk_le).IsOrthonormalCols := isOrthonormalCols_stepMat hr0 hT k hk_le
  have hP_orth : (T.prefixUnfoldMat (k + 1) hk_le).IsOrthonormalCols :=
    isOrthonormalCols_prefixUnfoldMat hr0 hT (k + 1) hk
  have hQ_symm : Qᵀ = Q := (proj_symm_idemp hQ_orth).1
  have hQ_idemp : Q * Q = Q := (proj_symm_idemp hQ_orth).2
  have hP_symm : Pᵀ = P := (proj_symm_idemp hP_orth).1
  have hPQ : P * Q = P := by
    let V := T.stepMat k hk_le
    let W := T.coreMat k hk_le
    have hU : T.prefixUnfoldMat (k + 1) hk_le = V * W :=
      prefixUnfoldMat_succ_eq_stepMat_mul T k hk_le
    calc P * Q = (V * W) * (V * W)ᵀ * (V * Vᵀ) := by
          simp only [P, Q, prefixProj_def, stepProj_def, hU, V]
      _ = V * W * Wᵀ * (Vᵀ * V) * Vᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = V * W * Wᵀ * Vᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hQ_orth, Matrix.mul_one]
      _ = P := by simp only [P, prefixProj_def, hU, Matrix.transpose_mul, Matrix.mul_assoc]
  have horth : (P * M - Q * M)ᵀ * (Q * M - M) = 0 := by
    calc (P * M - Q * M)ᵀ * (Q * M - M)
        = (Mᵀ * Pᵀ - Mᵀ * Qᵀ) * (Q * M - M) := by
          rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
      _ = Mᵀ * (P - Q) * (Q * M - M) := by rw [hP_symm, hQ_symm, ← Matrix.mul_sub]
      _ = Mᵀ * ((P * Q - Q * Q) * M - (P - Q) * M) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hPQ, hQ_idemp, sub_self, Matrix.mul_zero]
  have hsplit : P * M - M = (P * M - Q * M) + (Q * M - M) := by abel
  rw [show frobNorm (P * M - M) ^ 2 =
      frobNorm (P * M - Q * M) ^ 2 + frobNorm (Q * M - M) ^ 2 from by
    rw [hsplit]; exact frobNorm_add_sq_of_transpose_mul_eq_zero horth]
  rw [frobNormSq_stepProj_sub_eq T k hk_le C]

/-- **Telescoped TT-SVD orthogonal error decomposition**: for a left-orthogonal tensor train `T`
with `r 0 = 1`, any `m < d`, and any tensor `C : (Fin d → Fin n) → ℝ`,
`‖P_m C^{(m)} - C^{(m)}‖_F^2 = ∑_{k < m} ‖P_{k+1} C^{(k+1)} - Q_k C^{(k+1)}‖_F^2`. -/
theorem frobNormSq_prefixProj_sub_eq_sum [NeZero (r 0)]
    {T : TTDecomposition d (fun _ ↦ n) r ℝ} (hr0 : r 0 = 1) (hT : T.IsLeftOrthogonal)
    (m : ℕ) (hm : m < d) (C : (Fin d → Fin n) → ℝ) :
    frobNorm (T.prefixProj m (Nat.le_of_lt hm) * unfolding m (Nat.le_of_lt hm) C -
      unfolding m (Nat.le_of_lt hm) C) ^ 2 =
      ∑ k : Fin m,
        frobNorm
          (T.prefixProj (k.val + 1) (Nat.le_of_lt (Nat.lt_of_le_of_lt k.isLt hm)) *
              unfolding (k.val + 1) (Nat.le_of_lt (Nat.lt_of_le_of_lt k.isLt hm)) C -
            T.stepProj k.val (Nat.le_of_lt (Nat.lt_of_le_of_lt k.isLt hm)) *
              unfolding (k.val + 1) (Nat.le_of_lt (Nat.lt_of_le_of_lt k.isLt hm)) C) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [frobNormSq_proj_sub_eq_add hr0 hT m hm C, Fin.sum_univ_castSucc, add_comm]
    congr 1; exact ih (Nat.lt_of_succ_lt hm)

/-- **Final-core perturbation Pythagorean decomposition**: if `1 ≤ d`, `r 0 = 1`, `T` is
left-orthogonal, and `unfolding (d - 1) _ T.eval = P_{d - 1} * Chat^{(d - 1)}`, then for every
target tensor `Cstar : (Fin d → Fin n) → ℝ`,
`‖Cstar - T.eval‖_F^2 = ‖Cstar^{(d-1)} - P_{d-1} Cstar^{(d-1)}‖_F^2 +
‖P_{d-1} (Cstar^{(d-1)} - Chat^{(d-1)})‖_F^2`. -/
theorem frobNormSq_sub_eval_eq_add [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {T : TTDecomposition d (fun _ ↦ n) r ℝ} (hd : 1 ≤ d) (hr0 : r 0 = 1)
    (hT : T.IsLeftOrthogonal) (Cstar Chat : (Fin d → Fin n) → ℝ)
    (heval : unfolding (d - 1) (Nat.sub_le d 1) T.eval =
      T.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) Chat) :
    Matrix.frobeniusNorm (Cstar - T.eval) ^ 2 =
      frobNorm (unfolding (d - 1) (Nat.sub_le d 1) Cstar -
        T.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) Cstar) ^ 2 +
      frobNorm (T.prefixProj (d - 1) (Nat.sub_le d 1) *
        (unfolding (d - 1) (Nat.sub_le d 1) Cstar -
          unfolding (d - 1) (Nat.sub_le d 1) Chat)) ^ 2 := by
  have hd_lt : d - 1 < d := by omega
  let P := T.prefixProj (d - 1) (Nat.sub_le d 1)
  let X := unfolding (d - 1) (Nat.sub_le d 1) Cstar
  let Y := unfolding (d - 1) (Nat.sub_le d 1) Chat
  have hP_orth : (T.prefixUnfoldMat (d - 1) (Nat.sub_le d 1)).IsOrthonormalCols :=
    isOrthonormalCols_prefixUnfoldMat hr0 hT (d - 1) hd_lt
  have hP_symm : Pᵀ = P := (proj_symm_idemp hP_orth).1
  have hP_idemp : P * P = P := (proj_symm_idemp hP_orth).2
  have horth : (X - P * X)ᵀ * (P * (X - Y)) = 0 := by
    calc (X - P * X)ᵀ * (P * (X - Y))
        = (Xᵀ - Xᵀ * Pᵀ) * (P * (X - Y)) := by rw [Matrix.transpose_sub, Matrix.transpose_mul]
      _ = Xᵀ * (P - P * P) * (X - Y) := by
          rw [hP_symm]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = 0 := by rw [hP_idemp, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  have hsplit : X - P * Y = (X - P * X) + P * (X - Y) := by rw [Matrix.mul_sub]; abel
  rw [← frobNorm_sq_unfolding (d - 1) (Nat.sub_le d 1), unfolding_sub, heval]
  change frobNorm (X - P * Y) ^ 2 =
    frobNorm (X - P * X) ^ 2 + frobNorm (P * (X - Y)) ^ 2
  rw [hsplit]
  exact frobNorm_add_sq_of_transpose_mul_eq_zero horth

end LeftOrthogonal

end TTDecomposition

/-! ### 4. Concrete `d = 2, n = 2` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Concrete left-orthogonal rank-1 tensor train on `d = 2, n = 2` with first core column
`(3/5, 4/5)ᵀ` and second core column `(1, 0)ᵀ`. -/
@[expose] noncomputable def witnessLeftOrthogonalFinTwo :
    TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ where
  cores k _ s _ :=
    if k = 0 then (if s = 0 then (3 : ℝ) / 5 else 4 / 5)
    else (if s = 0 then (1 : ℝ) else 0)

/-- `witnessLeftOrthogonalFinTwo` is left-orthogonal. -/
theorem isLeftOrthogonal_witnessLeftOrthogonalFinTwo :
    witnessLeftOrthogonalFinTwo.IsLeftOrthogonal := by
  intro k hk
  have hk0 : k = 0 := Fin.ext (by omega)
  subst hk0
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab : a = b := Subsingleton.elim a b
  subst hab
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  simp only [Matrix.transpose_apply, coreLeftMat_apply, witnessLeftOrthogonalFinTwo,
    Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num

/-- `witnessLeftOrthogonalFinTwo` evaluates to `3 / 5 ≠ 0` at `(0, 0)`. -/
theorem eval_witnessLeftOrthogonalFinTwo_ne_zero :
    witnessLeftOrthogonalFinTwo.eval (fun _ ↦ 0) ≠ 0 := by
  rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
    TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_one]
  simp [TTDecomposition.slice_apply, witnessLeftOrthogonalFinTwo]

/-- Concrete non-left-orthogonal tensor train on `d = 2, n = 2` with identically zero cores. -/
@[expose] def witnessNonOrthogonalFinTwo : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ where
  cores _ _ _ _ := 0

/-- `witnessNonOrthogonalFinTwo` fails to be left-orthogonal. -/
theorem not_isLeftOrthogonal_witnessNonOrthogonalFinTwo :
    ¬ witnessNonOrthogonalFinTwo.IsLeftOrthogonal := by
  intro h
  have h0 := h 0 (by decide)
  have h0' : (0 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
    convert h0
    ext ⟨α, s⟩ β
    simp [coreLeftMat_apply, witnessNonOrthogonalFinTwo]
  exact Matrix.not_isOrthonormalCols_zero h0'

end Witnesses

end TensorTrain
