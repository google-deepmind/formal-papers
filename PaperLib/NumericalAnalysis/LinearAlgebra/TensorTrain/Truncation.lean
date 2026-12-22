module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.OrthogonalSVD

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-! # Tensor-Train Truncation, Adaptive Quasi-Optimality, and Additive Quantum-Number Sectors
Rank-prescribed and tolerance-prescribed sequential TT-SVD truncation on uniform-mode real tensors
`X : (Fin d → Fin n) → ℝ`, Euclidean and operator-weighted quasi-optimality, simultaneous per-bond
adaptive rank optimality, and block-diagonal truncation preserving additive `U(1)` sectors.

## Main declarations

- `TensorTrain.tensorEuclideanEquiv`, `TensorTrain.ttRankVec`,
  `TensorTrain.TTDecomposition.suffixUnfoldMat`,
  `TensorTrain.unfolding_eval_eq_prefixUnfoldMat_mul_suffixUnfoldMat`, `TensorTrain.maxTTRank`.
- `TensorTrain.InQuantumSector`, `TensorTrain.IsSectorGradedTT`,
`TensorTrain.sectorTTTruncRanksRank`, `TensorTrain.sectorTTTruncRanksTT`,
`TensorTrain.sectorTTTruncRanks`, `TensorTrain.sectorTTTruncTolRank`,
`TensorTrain.sectorTTTruncTolTT`, `TensorTrain.sectorTTTruncTol`,
`TensorTrain.isSectorGradedTT_sectorTTTruncRanksTT`, `TensorTrain.norm_sub_sectorTTTruncRanks_le`,
`TensorTrain.norm_sub_sectorTTTruncTol_le`, `TensorTrain.ttRankVec_sectorTTTruncTol_le_of_dist_le`.
- `TensorTrain.ttTruncRanksRank`, `TensorTrain.ttTruncRanksTT`, `TensorTrain.ttTruncRanks`,
  `TensorTrain.sq_norm_sub_ttTruncRanks_le_sum_singularValues`,
  `TensorTrain.norm_sub_ttTruncRanks_le`, `TensorTrain.ttTruncRanks_eq_self_of_ttRankVec_le`,
  `TensorTrain.exists_leftOrthogonal_eval_eq_and_rank_eq`,
  `TensorTrain.sqrt_inner_sub_ttTruncRanks_le`.
- `TensorTrain.ttTruncTolRank`, `TensorTrain.ttTruncTolTT`, `TensorTrain.ttTruncTol`,
  `TensorTrain.norm_sub_ttTruncTol_le`, `TensorTrain.ttRankVec_ttTruncTol_le_of_dist_le`,
  `TensorTrain.maxTTRank_ttTruncTol_le_of_dist_le`.
- `TensorTrain.ghzWeighted3`, `TensorTrain.norm_sub_ttTruncRanks_one_ghzWeighted3_bounds`,
  `TensorTrain.wState3`, `TensorTrain.maxTTRank_wState3`,
  `TensorTrain.sectorTTTruncRanks_one_wState3_spec`.

## References

* Markus Bachmayr, Sebastian Krämer, Max Pfeffer, *Low-rank eigenvalue solvers for block-sparse
  matrix product states*, arXiv:2604.16118 (2026) (source licensed under CC BY 4.0). -/

public section

open scoped InnerProductSpace Kronecker Matrix

namespace TensorTrain

/-! ### 1. Euclidean `L²` bridge, unfolding rank vector, suffix contractions, and max TT rank -/
section RankProfile

/-- Canonical `ℝ`-linear equivalence identifying `(Fin d → Fin n) → ℝ` with
`EuclideanSpace ℝ (Fin d → Fin n)`. -/
def tensorEuclideanEquiv (d n : ℕ) :
    ((Fin d → Fin n) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d → Fin n) :=
  (WithLp.linearEquiv 2 ℝ ((Fin d → Fin n) → ℝ)).symm
/-- Definitional expansion of `TensorTrain.tensorEuclideanEquiv`. -/
theorem tensorEuclideanEquiv_def (d n : ℕ) :
    tensorEuclideanEquiv d n = (WithLp.linearEquiv 2 ℝ ((Fin d → Fin n) → ℝ)).symm := by rfl
@[simp, grind =] theorem ofLp_tensorEuclideanEquiv (d n : ℕ) (X : (Fin d → Fin n) → ℝ)
    (α : Fin d → Fin n) : (tensorEuclideanEquiv d n X).ofLp α = X α := by rfl
@[simp, grind =] theorem tensorEuclideanEquiv_symm_apply (d n : ℕ)
    (z : EuclideanSpace ℝ (Fin d → Fin n)) (α : Fin d → Fin n) :
    (tensorEuclideanEquiv d n).symm z α = z.ofLp α := by rfl
@[simp, grind =] theorem inner_tensorEuclideanEquiv (d n : ℕ) (X Y : (Fin d → Fin n) → ℝ) :
    ⟪tensorEuclideanEquiv d n X, tensorEuclideanEquiv d n Y⟫_ℝ = Matrix.frobeniusInner X Y := by
  rw [PiLp.inner_apply, Matrix.frobeniusInner_def]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [mul_comm]
@[simp, grind =] theorem norm_tensorEuclideanEquiv (d n : ℕ) (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n X‖ = Matrix.frobeniusNorm X := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.frobeniusNorm_nonneg X)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [Real.norm_eq_abs, sq]
variable {d n : ℕ}
/-- Euclidean norm of `X` equals the Frobenius norm of `unfolding k hk X` (`k ≤ d`). -/
theorem norm_tensorEuclideanEquiv_eq_frobNorm_unfolding (k : ℕ) (hk : k ≤ d)
    (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n X‖ = PaperLib.Matrix.frobNorm (unfolding k hk X) := by
  rw [norm_tensorEuclideanEquiv, frobNorm_unfolding]
/-- Squared Euclidean norm of `X` equals the squared Frobenius norm of `unfolding k hk X`. -/
theorem sq_norm_tensorEuclideanEquiv_eq_frobNorm_sq_unfolding (k : ℕ) (hk : k ≤ d)
    (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n X‖ ^ 2 = PaperLib.Matrix.frobNorm (unfolding k hk X) ^ 2 := by
  rw [norm_tensorEuclideanEquiv_eq_frobNorm_unfolding k hk X]
/-- Interior **TT unfolding rank vector** `k ↦ (prefixUnfolding X (k.1 + 1)).rank` of `X`,
factored onto `TensorTrain.prefixUnfolding`. -/
noncomputable def ttRankVec (X : (Fin d → Fin n) → ℝ) : Fin (d - 1) → ℕ :=
  fun k ↦ (prefixUnfolding X (k.val + 1)).rank
/-- Definitional expansion of `TensorTrain.ttRankVec`. -/
theorem ttRankVec_def (X : (Fin d → Fin n) → ℝ) :
    ttRankVec X = fun k : Fin (d - 1) ↦ (prefixUnfolding X (k.val + 1)).rank := by rfl
@[simp, grind =] theorem ttRankVec_apply (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec X k = (prefixUnfolding X (k.val + 1)).rank := by rfl
/-- Compatibility identifying `ttRankVec X k` with `(unfolding (k.1 + 1) _ X).rank`. -/
theorem ttRankVec_apply_eq_rank_unfolding (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec X k = (unfolding (k.val + 1) (by omega) X).rank :=
  (rank_unfolding_eq_rank_prefixUnfolding (k.val + 1) (by omega) X).symm
/-- The TT unfolding rank vector of `0` is `0`. -/
@[simp] theorem ttRankVec_zero : ttRankVec (0 : (Fin d → Fin n) → ℝ) = 0 := by ext k; simp
/-- Nonzero scalar multiplication preserves `TensorTrain.ttRankVec`. -/
theorem ttRankVec_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (X : (Fin d → Fin n) → ℝ) :
    ttRankVec (c • X) = ttRankVec X := by
  ext k; rw [ttRankVec_apply, ttRankVec_apply, prefixUnfolding_smul,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
/-- Subadditivity of `TensorTrain.ttRankVec` under tensor addition. -/
theorem ttRankVec_add_le (X Y : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec (X + Y) k ≤ ttRankVec X k + ttRankVec Y k := by
  rw [ttRankVec_apply_eq_rank_unfolding, ttRankVec_apply_eq_rank_unfolding,
    ttRankVec_apply_eq_rank_unfolding, unfolding_add]
  exact Matrix.rank_add_le _ _

private def extendSuffixIdx {d n : ℕ} (m : ℕ) (hm : m < d)
    (g : Fin (d - m) → Fin n) (p : Fin d) : Fin n :=
  if h : m ≤ p.val then g ⟨p.val - m, by omega⟩ else g ⟨0, by omega⟩

/-- Matricized `m`-th suffix contraction matrix
`T.suffixUnfoldMat m hm : Matrix (Fin (r ⟨m, _⟩)) (Fin (d - m) → Fin n) ℝ` of a uniform-mode
`TTDecomposition`, built directly from column `0` of `TTDecomposition.suffixMat`. -/
def TTDecomposition.suffixUnfoldMat {r : Fin (d + 1) → ℕ} [NeZero (r (Fin.last d))]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (m : ℕ) (hm : m ≤ d) :
    Matrix (Fin (r ⟨m, Nat.lt_succ_of_le hm⟩)) (Fin (d - m) → Fin n) ℝ :=
  if hlt : m < d then Matrix.of fun α g ↦
    T.suffixMat m hm (extendSuffixIdx m hlt g) α ⟨0, NeZero.pos (r (Fin.last d))⟩
  else Matrix.of fun α _ ↦ if α.val = 0 then (1 : ℝ) else 0

/-- Base-case entrywise evaluation of `TTDecomposition.suffixUnfoldMat` at `m = d`. -/
@[simp, grind =] theorem TTDecomposition.suffixUnfoldMat_last_apply {r : Fin (d + 1) → ℕ}
    [NeZero (r (Fin.last d))] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (α : Fin (r ⟨d, Nat.lt_succ_of_le le_rfl⟩)) (g : Fin (d - d) → Fin n) :
    T.suffixUnfoldMat d le_rfl α g = if α.val = 0 then (1 : ℝ) else 0 := by
  rw [TTDecomposition.suffixUnfoldMat, dite_eq_right (lt_irrefl d), Matrix.of_apply]

/-- Base case `m = d` of `TTDecomposition.suffixUnfoldMat` when `r (Fin.last d) = 1`. -/
theorem TTDecomposition.suffixUnfoldMat_last {r : Fin (d + 1) → ℕ} [NeZero (r (Fin.last d))]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (hrd : r (Fin.last d) = 1) :
    T.suffixUnfoldMat d le_rfl = Matrix.of fun _ _ ↦ 1 := by
  ext α g; have hα : α.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq α.isLt hrd)
  simp [hα]

/-- `TTDecomposition.suffixUnfoldMat` coincides entrywise with column `0` of
`TTDecomposition.suffixMat`. -/
theorem TTDecomposition.suffixUnfoldMat_apply_eq_suffixMat {r : Fin (d + 1) → ℕ}
    [NeZero (r (Fin.last d))] (T : TTDecomposition d (fun _ ↦ n) r ℝ) (m : ℕ) (hm : m ≤ d)
    (idx : Fin d → Fin n) (α : Fin (r ⟨m, Nat.lt_succ_of_le hm⟩)) :
    T.suffixUnfoldMat m hm α (fun j : Fin (d - m) ↦ idx ⟨m + j.val, by omega⟩) =
      T.suffixMat m hm idx α ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  by_cases hlt : m < d
  · rw [TTDecomposition.suffixUnfoldMat, dite_eq_left hlt, Matrix.of_apply]
    exact congrFun (congrFun (T.suffixMat_eq_of_eq_ge m hm fun q hq ↦ by
      simp [extendSuffixIdx, hq]) α) _
  · have hmd : m = d := le_antisymm hm (Nat.le_of_not_lt hlt); subst hmd
    rw [TTDecomposition.suffixUnfoldMat_last_apply, T.suffixMat_last, Matrix.one_apply]
    split_ifs with h1 h2 h3 <;> try rfl
    · exact False.elim (h2 (Fin.ext (by simpa using h1)))
    · exact False.elim (h1 (by simpa using congrArg Fin.val h3))

/-- Entrywise step recurrence for `TTDecomposition.suffixUnfoldMat` when `m < d`. -/
theorem TTDecomposition.suffixUnfoldMat_step_apply {r : Fin (d + 1) → ℕ} [NeZero (r (Fin.last d))]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (m : ℕ) (hm : m < d)
    (α : Fin (r ⟨m, Nat.lt_succ_of_le hm.le⟩)) (g : Fin (d - m) → Fin n) :
    T.suffixUnfoldMat m hm.le α g =
      ∑ β : Fin (r ⟨m + 1, Nat.lt_succ_of_le hm⟩),
        T.cores ⟨m, hm⟩ α (g ⟨0, by omega⟩) β *
          T.suffixUnfoldMat (m + 1) hm β fun j ↦ g ⟨j.val + 1, by omega⟩ := by
  let idx := (finSplitEquiv d m hm.le).symm (fun _ ↦ g ⟨0, by omega⟩, g)
  have hg : (fun j : Fin (d - m) ↦ idx ⟨m + j.val, by omega⟩) = g :=
    funext fun j ↦ by simp [idx, finSplitEquiv_symm_apply]
  have hm_eq : idx ⟨m, hm⟩ = g ⟨0, by omega⟩ := by simp [idx, finSplitEquiv_symm_apply]
  have hsuf : (fun j : Fin (d - (m + 1)) ↦ idx ⟨m + 1 + j.val, by omega⟩) =
      fun j ↦ g ⟨j.val + 1, by omega⟩ := funext fun j ↦ by
    simp only [idx, finSplitEquiv_symm_apply, show ¬ (m + 1 + j.val < m) by omega, ↓reduceDIte]
    exact congrArg g (Fin.ext (by dsimp; omega))
  nth_rw 1 [← hg]
  rw [T.suffixUnfoldMat_apply_eq_suffixMat m hm.le idx α,
    T.suffixMat_eq_slice_mul m hm idx, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [T.slice_apply, hm_eq, ← T.suffixUnfoldMat_apply_eq_suffixMat (m + 1) hm idx β, hsuf]

/-- **Prefix–suffix unfolding factorization**:
`unfolding m hm T.eval = T.prefixUnfoldMat m hm * T.suffixUnfoldMat m hm` for every `m ≤ d`. -/
theorem unfolding_eval_eq_prefixUnfoldMat_mul_suffixUnfoldMat {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (m : ℕ) (hm : m ≤ d) :
    unfolding m hm T.eval = T.prefixUnfoldMat m hm * T.suffixUnfoldMat m hm := by
  ext a b; let idx := (finSplitEquiv d m hm).symm (a, b)
  rw [unfolding_apply, Matrix.mul_apply, T.eval_eq_prefixMat_mul_suffixMat m hm idx,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hpref : T.prefixUnfoldMat m hm a α = T.prefixMat m hm idx ⟨0, NeZero.pos (r 0)⟩ α := by
    rw [← T.prefixUnfoldMat_apply_eq_prefixMat m hm idx α]
    exact congrArg (fun f ↦ T.prefixUnfoldMat m hm f α)
      (funext fun i ↦ by simp [idx, finSplitEquiv_symm_apply, i.isLt])
  have hsuf : T.suffixUnfoldMat m hm α b =
      T.suffixMat m hm idx α ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
    rw [← T.suffixUnfoldMat_apply_eq_suffixMat m hm idx α]
    refine congrArg (T.suffixUnfoldMat m hm α) (funext fun j ↦ ?_)
    simp only [idx, finSplitEquiv_symm_apply, show ¬ (m + j.val < m) by omega, ↓reduceDIte]
    exact congrArg b (Fin.ext (by dsimp; omega))
  rw [hpref, hsuf]

/-- Every interior unfolding rank `ttRankVec T.eval k` is bounded by `r ⟨k.1 + 1, _⟩`. -/
theorem ttRankVec_eval_le {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d (fun _ ↦ n) r ℝ) (k : Fin (d - 1)) :
    ttRankVec T.eval k ≤ r ⟨k.val + 1, by omega⟩ :=
  rank_prefixUnfolding_eval_le T (k.val + 1) (by omega)
/-- **Maximum TT rank** `sup_k ttRankVec X k` of `X : (Fin d → Fin n) → ℝ` (`0` when `d ≤ 1`). -/
noncomputable def maxTTRank (X : (Fin d → Fin n) → ℝ) : ℕ := Finset.univ.sup (ttRankVec X)
/-- Definitional expansion of `TensorTrain.maxTTRank`. -/
theorem maxTTRank_def (X : (Fin d → Fin n) → ℝ) :
    maxTTRank X = Finset.univ.sup (ttRankVec X) := by rfl
/-- Each interior unfolding rank is bounded by `maxTTRank X`. -/
theorem ttRankVec_le_maxTTRank (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec X k ≤ maxTTRank X := Finset.le_sup (Finset.mem_univ k)
@[grind =] theorem maxTTRank_le_iff {X : (Fin d → Fin n) → ℝ} {r : ℕ} :
    maxTTRank X ≤ r ↔ ∀ k : Fin (d - 1), ttRankVec X k ≤ r := by simp [maxTTRank]
/-- The maximum TT rank of `0` is `0`. -/
@[simp] theorem maxTTRank_zero : maxTTRank (0 : (Fin d → Fin n) → ℝ) = 0 := by simp [maxTTRank]

end RankProfile

/-! ### Private Engine: Graded Fiber Singular Basis and Sequential TT-SVD Sweep -/
section GradedEngine
private lemma adjoint_comp_toEuclideanLin_transpose {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] (A : Matrix γ δ ℝ) :
    LinearMap.adjoint (Matrix.toEuclideanLin Aᵀ) ∘ₗ Matrix.toEuclideanLin Aᵀ =
      Matrix.toEuclideanLin (A * Aᵀ) := by
  classical
  have hct : (Aᵀ)ᴴ = A := by ext r c; simp [Matrix.conjTranspose_apply]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]; ext x a; simp [Matrix.toEuclideanLin]

section FiberSVD
variable {α β : Type*} [Fintype α] [Fintype β]
private abbrev FiberIdx (qRow : α → ℕ) : Type _ :=
  Σ q : Set.range qRow, Fin (Module.finrank ℝ (EuclideanSpace ℝ {a : α // qRow a = q.val}))
private lemma card_fiberIdx (qRow : α → ℕ) : Fintype.card (FiberIdx qRow) = Fintype.card α := by
  classical
  let eqv : (Σ q : Set.range qRow, {a : α // qRow a = q.val}) ≃ α :=
    { toFun := fun p ↦ p.2.val, invFun := fun a ↦ ⟨⟨qRow a, ⟨a, rfl⟩⟩, ⟨a, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, ha⟩⟩ ↦ by dsimp at ha ⊢; subst ha; rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.card_sigma.trans ((Finset.sum_congr rfl fun q _ ↦ ?_).trans
    (Fintype.card_sigma.symm.trans (Fintype.card_congr eqv)))
  rw [Fintype.card_fin, finrank_euclideanSpace]
private noncomputable def fiberBlock (qRow : α → ℕ) (M : Matrix α β ℝ) (q : Set.range qRow) :
    Matrix {a : α // qRow a = q.val} β ℝ := Matrix.of fun a b ↦ M a.val b
variable [DecidableEq α]
private noncomputable def fiberVec (qRow : α → ℕ) (M : Matrix α β ℝ) (p : FiberIdx qRow) :
    EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun a ↦ if h : qRow a = p.1.val then
    ((Matrix.toEuclideanLin (fiberBlock qRow M p.1)ᵀ).rightSingularBasis p.2).ofLp ⟨a, h⟩ else 0
private noncomputable def fiberEigval (qRow : α → ℕ) (M : Matrix α β ℝ) (p : FiberIdx qRow) : ℝ :=
  ((Matrix.toEuclideanLin (fiberBlock qRow M p.1)ᵀ).singularValues p.2) ^ 2
private lemma orthonormal_fiberVec (qRow : α → ℕ) (M : Matrix α β ℝ) :
    Orthonormal ℝ (fiberVec qRow M) := by
  classical
  refine orthonormal_iff_ite.mpr fun ⟨q₁, i₁⟩ ⟨q₂, i₂⟩ ↦ ?_
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  by_cases hq : q₁ = q₂
  · subst hq
    let v := (Matrix.toEuclideanLin (fiberBlock qRow M q₁)ᵀ).rightSingularBasis
    have hv := orthonormal_iff_ite.mp v.orthonormal i₁ i₂
    rw [PiLp.inner_apply] at hv; simp only [RCLike.inner_apply, conj_trivial] at hv
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : α ↦ qRow a = q₁.val))]
    · rw [Finset.sum_subtype (p := fun a : α ↦ qRow a = q₁.val) _ (fun _ ↦ by simp)]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (by simpa [Sigma.mk.inj_iff] using hv)
      simp [fiberVec, x.property, v]
    · intro a _ ha; simp [fiberVec, show qRow a ≠ q₁.val by simpa using ha]
  · refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans (by simp [hq])
    by_cases ha₁ : qRow a = q₁.val
    · simp [fiberVec, show qRow a ≠ q₂.val from fun h₂ ↦ hq (Subtype.ext (ha₁.symm.trans h₂))]
    · simp [fiberVec, ha₁]
private lemma adjoint_comp_self_fiberVec {qRow : α → ℕ} {M : Matrix α β ℝ}
    (hblock : ∀ a₁ a₂ : α, qRow a₁ ≠ qRow a₂ → (M * Mᵀ) a₁ a₂ = 0) (p : FiberIdx qRow) :
    (LinearMap.adjoint (Matrix.toEuclideanLin Mᵀ) ∘ₗ Matrix.toEuclideanLin Mᵀ)
        (fiberVec qRow M p) = fiberEigval qRow M p • fiberVec qRow M p := by
  classical
  rcases p with ⟨q, i⟩
  let Lq := Matrix.toEuclideanLin (fiberBlock qRow M q)ᵀ
  have hv := Lq.adjoint_comp_self_rightSingularBasis i
  rw [adjoint_comp_toEuclideanLin_transpose (fiberBlock qRow M q)] at hv
  rw [adjoint_comp_toEuclideanLin_transpose M]; ext a
  change ((M * Mᵀ) *ᵥ (fiberVec qRow M ⟨q, i⟩).ofLp) a =
    fiberEigval qRow M ⟨q, i⟩ * (fiberVec qRow M ⟨q, i⟩).ofLp a
  rw [Matrix.mulVec, dotProduct]
  by_cases ha : qRow a = q.val
  · have hcoord := congr_arg
      (fun z : EuclideanSpace ℝ {a : α // qRow a = q.val} ↦ z.ofLp ⟨a, ha⟩) hv
    change ((fiberBlock qRow M q * (fiberBlock qRow M q)ᵀ) *ᵥ
        (Lq.rightSingularBasis i).ofLp) ⟨a, ha⟩ =
      (Lq.singularValues i ^ 2) * (Lq.rightSingularBasis i).ofLp ⟨a, ha⟩ at hcoord
    rw [Matrix.mulVec, dotProduct] at hcoord
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a₂ : α ↦ qRow a₂ = q.val))]
    · rw [Finset.sum_subtype (p := fun a₂ : α ↦ qRow a₂ = q.val) _ (fun _ ↦ by simp)]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (hcoord.trans ?_)
      · have hMM : (M * Mᵀ) a x.val = (fiberBlock qRow M q * (fiberBlock qRow M q)ᵀ) ⟨a, ha⟩ x := by
          simp [fiberBlock, Matrix.mul_apply]
        simp [fiberVec, x.property, Lq, hMM]
      · simp [fiberVec, fiberEigval, ha, Lq]
    · intro a₂ _ ha₂; simp [fiberVec, show qRow a₂ ≠ q.val by simpa using ha₂]
  · simp only [fiberVec, ha, ↓reduceDIte, mul_zero]; refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
    by_cases ha₂ : qRow a₂ = q.val
    · rw [hblock a a₂ (fun h ↦ ha (h.trans ha₂)), zero_mul]
    · simp [ha₂]
private noncomputable def sortedFiberEquiv (qRow : α → ℕ) (M : Matrix α β ℝ) :
    Fin (Fintype.card α) ≃ FiberIdx qRow :=
  let e₀ := (finCongr (card_fiberIdx qRow).symm).trans (Fintype.equivFin (FiberIdx qRow)).symm
  (Tuple.sortDesc (fun k : Fin (Fintype.card α) ↦ fiberEigval qRow M (e₀ k))).trans e₀
private noncomputable def sortedFiberBasis (qRow : α → ℕ) (M : Matrix α β ℝ) :
    OrthonormalBasis (Fin (Fintype.card α)) ℝ (EuclideanSpace ℝ α) :=
  let v := fun k ↦ fiberVec qRow M (sortedFiberEquiv qRow M k)
  have hon := (orthonormal_fiberVec qRow M).comp _ (sortedFiberEquiv qRow M).injective
  OrthonormalBasis.mk hon <| (Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace]).ge
private noncomputable def sectorLeftSingularCols (qRow : α → ℕ) (M : Matrix α β ℝ) (s : ℕ) :
    Matrix α (Fin (min s (Fintype.card α))) ℝ :=
  Matrix.of fun a j ↦
    (sortedFiberBasis qRow M (Fin.castLE (min_le_right s (Fintype.card α)) j)).ofLp a
private noncomputable def sectorLeftSingularLabel (qRow : α → ℕ) (M : Matrix α β ℝ) (s : ℕ) :
    Fin (min s (Fintype.card α)) → ℕ :=
  fun j ↦ (sortedFiberEquiv qRow M (Fin.castLE (min_le_right s (Fintype.card α)) j)).1.val
private lemma isOrthonormalCols_sectorLeftSingularCols (qRow : α → ℕ) (M : Matrix α β ℝ) (s : ℕ) :
    (sectorLeftSingularCols qRow M s).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  let b := sortedFiberBasis qRow M
  have hb := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE (min_le_right s (Fintype.card α)) j₁)
    (Fin.castLE (min_le_right s (Fintype.card α)) j₂)
  rw [PiLp.inner_apply] at hb; simp only [RCLike.inner_apply, conj_trivial] at hb
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (by simpa [Fin.castLE_inj] using hb)
  simp [sectorLeftSingularCols, b, mul_comm]
private lemma sector_eq_of_sectorLeftSingularCols_ne_zero (qRow : α → ℕ) (M : Matrix α β ℝ)
    (s : ℕ) (a : α) (j : Fin (min s (Fintype.card α)))
    (hne : sectorLeftSingularCols qRow M s a j ≠ 0) :
    qRow a = sectorLeftSingularLabel qRow M s j := by
  by_contra hne_q; dsimp only [sectorLeftSingularLabel] at hne_q
  exact hne (by simp [sectorLeftSingularCols, sortedFiberBasis, fiberVec, hne_q])
end FiberSVD

section TailAndProjectors
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
private noncomputable def svdTailSq (M : Matrix α β ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (min (Fintype.card β) (Fintype.card α)) ↦ r ≤ (j : ℕ)),
    ((Matrix.toEuclideanLin M).singularValues j) ^ 2
private lemma svdTailSq_eq_sum_range_left (M : Matrix α β ℝ) (r : ℕ) :
    svdTailSq M r = ∑ i ∈ Finset.range (Fintype.card α),
      if r ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0 := by
  dsimp [svdTailSq]
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    if r ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0)]
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _)) fun i hi hni ↦ ?_
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ β) ≤ i := by
    rw [finrank_euclideanSpace, Finset.mem_range] at *; omega
  rw [(Matrix.toEuclideanLin M).singularValues_of_finrank_le hfin]; split_ifs <;> norm_num
private lemma svdTailSq_eq_sum_range_right (M : Matrix α β ℝ) (r : ℕ) :
    svdTailSq M r = ∑ i ∈ Finset.range (Fintype.card β),
      if r ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0 := by
  dsimp [svdTailSq]
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    if r ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0)]
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _)) fun i hi hni ↦ ?_
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ α) ≤ i := by
    rw [finrank_euclideanSpace, Finset.mem_range] at *; omega
  rw [(Matrix.toEuclideanLin M).singularValues_of_finrank_le_right hfin]; split_ifs <;> norm_num
private lemma frobNorm_sq_sectorLeftSingularCols_sub_eq [DecidableEq α] {qRow : α → ℕ}
    {M : Matrix α β ℝ} (hblock : ∀ a₁ a₂ : α, qRow a₁ ≠ qRow a₂ → (M * Mᵀ) a₁ a₂ = 0) (s : ℕ) :
    PaperLib.Matrix.frobNorm (sectorLeftSingularCols qRow M s *
        (sectorLeftSingularCols qRow M s)ᵀ * M - M) ^ 2 = svdTailSq M s := by
  let b := sortedFiberBasis qRow M
  let μ : Fin (Fintype.card α) → ℝ := fun k ↦ fiberEigval qRow M (sortedFiberEquiv qRow M k)
  let W := sectorLeftSingularCols qRow M s
  have hμ_anti : Antitone μ := by
    let e₀ := (finCongr (card_fiberIdx qRow).symm).trans (Fintype.equivFin (FiberIdx qRow)).symm
    exact Tuple.antitone_sortDesc (fun k : Fin (Fintype.card α) ↦ fiberEigval qRow M (e₀ k))
  have heig : ∀ k : Fin (Fintype.card α),
      (LinearMap.adjoint (Matrix.toEuclideanLin Mᵀ) ∘ₗ Matrix.toEuclideanLin Mᵀ) (b k) =
        μ k • b k := fun k ↦ by
    simp only [b, sortedFiberBasis, OrthonormalBasis.coe_mk, μ]
    exact adjoint_comp_self_fiberVec hblock _
  have hσ := (Matrix.toEuclideanLin Mᵀ).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    b hμ_anti heig
  have hMt_norm : ∀ k : Fin (Fintype.card α), ‖Matrix.toEuclideanLin Mᵀ (b k)‖ ^ 2 = μ k :=
    fun k ↦ by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        heig k, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
  have hWW_apply : ∀ k : Fin (Fintype.card α),
      Matrix.toEuclideanLin (1 - W * Wᵀ) (b k) = if (k : ℕ) < s then 0 else b k := fun k ↦ by
    have hWT : ∀ j : Fin (min s (Fintype.card α)),
        (Matrix.toEuclideanLin Wᵀ (b k)).ofLp j = if (j : ℕ) = (k : ℕ) then 1 else 0 := fun j ↦ by
      have hb_ij := orthonormal_iff_ite.mp b.orthonormal
        (Fin.castLE (min_le_right s (Fintype.card α)) j) k
      rw [PiLp.inner_apply] at hb_ij; simp only [RCLike.inner_apply, conj_trivial] at hb_ij
      change (Wᵀ *ᵥ (b k).ofLp) j = _; rw [Matrix.mulVec, dotProduct]
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (by simpa [Fin.ext_iff] using hb_ij)
      simp [W, sectorLeftSingularCols, b, mul_comm]
    rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    by_cases hks : (k : ℕ) < s
    · let j₀ : Fin (min s (Fintype.card α)) := ⟨k.val, Nat.lt_min.mpr ⟨hks, k.isLt⟩⟩
      have hWbk : Matrix.toLpLin 2 2 W (Matrix.toLpLin 2 2 Wᵀ (b k)) = b k := by
        ext a; change (W *ᵥ (Matrix.toEuclideanLin Wᵀ (b k)).ofLp) a = (b k).ofLp a
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
        · rw [hWT j₀]; simp [j₀, W, sectorLeftSingularCols, b]
        · intro j _ hj; rw [hWT j]; simp [show (j : ℕ) ≠ (k : ℕ) from fun h ↦ hj (Fin.ext h)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hWbk, sub_self, ite_eq_left hks]
    · have hWbk : Matrix.toEuclideanLin Wᵀ (b k) = 0 := by
        ext j; change (Matrix.toEuclideanLin Wᵀ (b k)).ofLp j = 0
        rw [hWT j, ite_eq_right (by have := j.isLt; omega)]
      change b k - Matrix.toLpLin 2 2 W (Matrix.toEuclideanLin Wᵀ (b k)) = _
      rw [hWbk, map_zero, sub_zero, ite_eq_right hks]
  have hres : (W * Wᵀ * M - M)ᵀ = (-1 : ℝ) • (Mᵀ * (1 - W * Wᵀ)) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_sub, Matrix.mul_one]; ext i j; simp
  have htr_sv : (Matrix.toEuclideanLin Mᵀ).singularValues =
      (Matrix.toEuclideanLin M).singularValues := by
    have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [← PaperLib.Matrix.frobNorm_transpose, hres, PaperLib.Matrix.frobNorm_smul, abs_neg,
    abs_one, one_mul, PaperLib.Matrix.frobNorm_eq_unitarilyInvariant_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b, svdTailSq_eq_sum_range_left,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      if s ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : Matrix.toEuclideanLin (Mᵀ * (1 - W * Wᵀ)) (b k) =
      Matrix.toEuclideanLin Mᵀ (Matrix.toEuclideanLin (1 - W * Wᵀ) (b k)) := by
    simp [Matrix.toEuclideanLin]
  rw [hcomp, hWW_apply k]
  by_cases hks : (k : ℕ) < s
  · simp [hks, not_le_of_gt hks]
  · have hle : s ≤ (k : ℕ) := Nat.le_of_not_lt hks
    rw [ite_eq_right hks, ite_eq_left hle, hMt_norm k, ← hσ k, htr_sv]
attribute [irreducible] sectorLeftSingularCols sectorLeftSingularLabel
private lemma frobNorm_mul_of_isOrthonormalCols {q : Type*} [Fintype q] {V : Matrix α β ℝ}
    (hV : V.IsOrthonormalCols) (B : Matrix β q ℝ) :
    PaperLib.Matrix.frobNorm (V * B) ^ 2 = PaperLib.Matrix.frobNorm B ^ 2 := by
  rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, PaperLib.Matrix.frobNorm_sq_eq_sum_sq,
    Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset β))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : ∑ i : α, ((V * B) i c) ^ 2 = ((V * B)ᵀ * (V * B)) c c := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply, sq]
  have h2 : ((V * B)ᵀ * (V * B)) c c = (Bᵀ * B) c c := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ,
      Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul]
  have h3 : (Bᵀ * B) c c = ∑ j : β, (B j c) ^ 2 := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply, sq]
  rw [h1, h2, h3]
private lemma frobNorm_proj_mul_le {q : Type*} [Fintype q] {V : Matrix α β ℝ}
    (hV : V.IsOrthonormalCols) (Z : Matrix α q ℝ) :
    PaperLib.Matrix.frobNorm ((V * Vᵀ) * Z) ^ 2 ≤ PaperLib.Matrix.frobNorm Z ^ 2 := by
  let Q := V * Vᵀ
  have horth : (Q * Z)ᵀ * (Z - Q * Z) = 0 := by
    have hQ : Qᵀ = Q ∧ Q * Q = Q := ⟨by simp [Q, Matrix.transpose_mul], by
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ, Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul]⟩
    calc (Q * Z)ᵀ * (Z - Q * Z) = Zᵀ * (Qᵀ - Qᵀ * Q) * Z := by
          simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hQ.1, hQ.2, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  have hpyth : PaperLib.Matrix.frobNorm Z ^ 2 =
      PaperLib.Matrix.frobNorm (Q * Z) ^ 2 + PaperLib.Matrix.frobNorm (Z - Q * Z) ^ 2 := by
    conv_lhs => rw [show Z = Q * Z + (Z - Q * Z) by abel]
    exact frobNorm_add_sq_of_transpose_mul_eq_zero horth
  linarith [sq_nonneg (PaperLib.Matrix.frobNorm (Z - Q * Z))]
private lemma norm_toEuclideanLin_of_isOrthonormalCols {V : Matrix α β ℝ}
    (hV : V.IsOrthonormalCols) (z : EuclideanSpace ℝ β) : ‖Matrix.toEuclideanLin V z‖ = ‖z‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hconj : Vᴴ = Vᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
  have hmul : Matrix.toEuclideanLin Vᵀ (Matrix.toEuclideanLin V z) =
      Matrix.toEuclideanLin (Vᵀ * V) z := by simp [Matrix.toEuclideanLin]
  rw [hmul, Matrix.isOrthonormalCols_iff.mp hV, ← real_inner_self_eq_norm_sq]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
private lemma norm_transpose_toEuclideanLin_le_of_isOrthonormalCols [DecidableEq α]
    {V : Matrix α β ℝ} (hV : V.IsOrthonormalCols) (y : EuclideanSpace ℝ α) :
    ‖Matrix.toEuclideanLin Vᵀ y‖ ≤ 1 * ‖y‖ := by
  rw [one_mul]
  by_cases h0 : ‖Matrix.toEuclideanLin Vᵀ y‖ = 0
  · rw [h0]; exact norm_nonneg y
  · have hpos : 0 < ‖Matrix.toEuclideanLin Vᵀ y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hconj : Vᴴ = Vᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    have hsq : ‖Matrix.toEuclideanLin Vᵀ y‖ ^ 2 ≤ ‖Matrix.toEuclideanLin Vᵀ y‖ * ‖y‖ := by
      calc ‖Matrix.toEuclideanLin Vᵀ y‖ ^ 2
          = ⟪Matrix.toEuclideanLin Vᵀ y, Matrix.toEuclideanLin Vᵀ y⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᵀ y), y⟫_ℝ := by
            rw [← hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              LinearMap.adjoint_inner_left, real_inner_comm]
        _ ≤ ‖Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᵀ y)‖ * ‖y‖ := real_inner_le_norm _ _
        _ = ‖Matrix.toEuclideanLin Vᵀ y‖ * ‖y‖ := by
            rw [norm_toEuclideanLin_of_isOrthonormalCols hV]
    nlinarith
private lemma singularValues_proj_mul_eq {q : Type*} [Fintype q] [DecidableEq q]
    {V : Matrix α β ℝ} (hV : V.IsOrthonormalCols) (A : Matrix α q ℝ) :
    (Matrix.toEuclideanLin ((V * Vᵀ) * A)).singularValues =
      (Matrix.toEuclideanLin (Vᵀ * A)).singularValues :=
  LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
    have hcomp : Matrix.toEuclideanLin ((V * Vᵀ) * A) x =
        Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Vᵀ * A) x) := by
      simp [Matrix.toEuclideanLin, Matrix.mul_assoc]
    rw [hcomp, norm_toEuclideanLin_of_isOrthonormalCols hV]
private lemma svdTailSq_card_eq_zero (M : Matrix α β ℝ) : svdTailSq M (Fintype.card α) = 0 := by
  dsimp [svdTailSq]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; have := j.isLt; omega
private noncomputable def adaptiveStepRank (τ : ℝ) (M : Matrix α β ℝ) : ℕ := by
  classical exact if hτ : 0 ≤ τ then
    Nat.find (⟨Fintype.card α, (svdTailSq_card_eq_zero M).trans_le hτ⟩ : ∃ r, svdTailSq M r ≤ τ)
  else Fintype.card α
private lemma svdTailSq_adaptiveStepRank_le {τ : ℝ} (hτ : 0 ≤ τ) (M : Matrix α β ℝ) :
    svdTailSq M (adaptiveStepRank τ M) ≤ τ := by
  classical dsimp [adaptiveStepRank]; rw [dite_eq_left hτ]
  exact Nat.find_spec (⟨Fintype.card α, (svdTailSq_card_eq_zero M).trans_le hτ⟩ :
    ∃ r, svdTailSq M r ≤ τ)
private lemma adaptiveStepRank_le_of_svdTailSq_le {τ : ℝ} (hτ : 0 ≤ τ) {M : Matrix α β ℝ}
    {s : ℕ} (hs : svdTailSq M s ≤ τ) : adaptiveStepRank τ M ≤ s := by
  classical dsimp [adaptiveStepRank]; rw [dite_eq_left hτ]; exact Nat.find_min' _ hs
end TailAndProjectors

section Sweep
private abbrev RankPolicy (d n : ℕ) :=
  ∀ (k : Fin (d - 1)) {rPrev : ℕ}, Matrix (Fin rPrev × Fin n) (Fin (d - (k.val + 1)) → Fin n) ℝ → ℕ
private structure SweepState (n k : ℕ) where
  r : ℕ
  U : Matrix (Fin k → Fin n) (Fin r) ℝ
  q : Fin r → ℕ
private noncomputable def sweepStepMat {n k r : ℕ} (U : Matrix (Fin k → Fin n) (Fin r) ℝ) :
    Matrix (Fin (k + 1) → Fin n) (Fin r × Fin n) ℝ :=
  (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (finPrefixStepEquiv k).symm id
variable {d n : ℕ}
private noncomputable def ttSweepState (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : (k : ℕ) → k < d → SweepState n k
  | 0, _ => ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  | k + 1, hk =>
      let prev := ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk)
      let M := (sweepStepMat prev.U)ᵀ * unfolding (k + 1) (Nat.le_of_lt hk) X
      let qRow : Fin prev.r × Fin n → ℕ := fun p ↦ prev.q p.1 + w p.2
      let sk := chooseRank ⟨k, by omega⟩ M
      ⟨min sk (Fintype.card (Fin prev.r × Fin n)),
       sweepStepMat prev.U * sectorLeftSingularCols qRow M sk, sectorLeftSingularLabel qRow M sk⟩
private noncomputable def ttSVDSweepRank (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (j : Fin (d + 1)) : ℕ :=
  if hj : j.val < d then (ttSweepState w chooseRank X j.val hj).r else 1
private lemma ttSVDSweepRank_of_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (j : Fin (d + 1)) (hj : j.val < d) :
    ttSVDSweepRank w chooseRank X j = (ttSweepState w chooseRank X j.val hj).r := dite_eq_left hj
private lemma ttSVDSweepRank_succ_of_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin d) (hk1 : k.val + 1 < d) :
    let st := ttSweepState w chooseRank X k.val k.isLt
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.val + 1) (Nat.le_of_lt hk1) X
    ttSVDSweepRank w chooseRank X k.succ =
      min (chooseRank ⟨k.val, by omega⟩ M) (Fintype.card (Fin st.r × Fin n)) := dite_eq_left hk1
private lemma ttSVDSweepRank_zero (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : ttSVDSweepRank w chooseRank X 0 = 1 := by
  by_cases hd : 0 < d <;> simp [ttSVDSweepRank, hd, ttSweepState]
private lemma ttSVDSweepRank_last (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : ttSVDSweepRank w chooseRank X (Fin.last d) = 1 := by
  simp [ttSVDSweepRank]
private instance instNeZeroTtSVDSweepRankZero (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : NeZero (ttSVDSweepRank w chooseRank X 0) :=
  ⟨by rw [ttSVDSweepRank_zero]; exact one_ne_zero⟩
private instance instNeZeroTtSVDSweepRankLast (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : NeZero (ttSVDSweepRank w chooseRank X (Fin.last d)) :=
  ⟨by rw [ttSVDSweepRank_last]; exact one_ne_zero⟩
private noncomputable def ttSVDSweep (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) :
    TTDecomposition d (fun _ ↦ n) (ttSVDSweepRank w chooseRank X) ℝ where
  cores k α x β :=
    let st := ttSweepState w chooseRank X k.val k.isLt
    have hrk : ttSVDSweepRank w chooseRank X k.castSucc = st.r := dite_eq_left k.isLt
    if hk1 : k.val + 1 < d then
      let M := (sweepStepMat st.U)ᵀ * unfolding (k.val + 1) (Nat.le_of_lt hk1) X
      let qRow : Fin st.r × Fin n → ℕ := fun p ↦ st.q p.1 + w p.2
      let sk := chooseRank ⟨k.val, by omega⟩ M
      have hrk1 : ttSVDSweepRank w chooseRank X k.succ =
          min sk (Fintype.card (Fin st.r × Fin n)) := dite_eq_left hk1
      sectorLeftSingularCols qRow M sk (finCongr hrk α, x) (finCongr hrk1 β)
    else (st.Uᵀ * unfolding k.val (Nat.le_of_lt k.isLt) X) (finCongr hrk α) (fun _ ↦ x)
private noncomputable def ttSVDBond (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (N : ℕ) (j : Fin (d + 1))
    (α : Fin (ttSVDSweepRank w chooseRank X j)) : ℕ :=
  if hj : j.val < d then
    (ttSweepState w chooseRank X j.val hj).q (finCongr (ttSVDSweepRank_of_lt w chooseRank X j hj) α)
  else N
private lemma ttSVDBond_of_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (N : ℕ) (j : Fin (d + 1)) (hj : j.val < d)
    (α : Fin (ttSVDSweepRank w chooseRank X j)) :
    ttSVDBond w chooseRank X N j α = (ttSweepState w chooseRank X j.val hj).q
      (finCongr (ttSVDSweepRank_of_lt w chooseRank X j hj) α) := dite_eq_left hj
private lemma ttSVDBond_succ_of_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (N : ℕ) (k : Fin d) (hk1 : k.val + 1 < d)
    (α : Fin (ttSVDSweepRank w chooseRank X k.succ)) :
    let st := ttSweepState w chooseRank X k.val k.isLt
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.val + 1) (Nat.le_of_lt hk1) X
    ttSVDBond w chooseRank X N k.succ α =
      sectorLeftSingularLabel (fun q : Fin st.r × Fin n ↦ st.q q.1 + w q.2) M
        (chooseRank ⟨k.val, by omega⟩ M)
        (finCongr (ttSVDSweepRank_succ_of_lt w chooseRank X k hk1) α) := dite_eq_left hk1
private lemma ttSVDBond_of_not_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (N : ℕ) (j : Fin (d + 1)) (hj : ¬ j.val < d)
    (α : Fin (ttSVDSweepRank w chooseRank X j)) :
    ttSVDBond w chooseRank X N j α = N := dite_eq_right hj
private lemma core_ttSVDSweep_of_lt_apply (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin d) (hk1 : k.val + 1 < d)
    (α : Fin (ttSVDSweepRank w chooseRank X k.castSucc)) (x : Fin n)
    (β : Fin (ttSVDSweepRank w chooseRank X k.succ)) :
    let st := ttSweepState w chooseRank X k.val k.isLt
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.val + 1) (Nat.le_of_lt hk1) X
    let sk := chooseRank ⟨k.val, by omega⟩ M
    (ttSVDSweep w chooseRank X).cores k α x β =
      sectorLeftSingularCols (fun q : Fin st.r × Fin n ↦ st.q q.1 + w q.2) M sk
        (finCongr (ttSVDSweepRank_of_lt w chooseRank X k.castSucc k.isLt) α, x)
        (finCongr (ttSVDSweepRank_succ_of_lt w chooseRank X k hk1) β) := by
  change (if h : k.val + 1 < d then _ else _) = _; rw [dite_eq_left hk1]
private lemma core_ttSVDSweep_of_not_lt_apply (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin d) (hk1 : ¬ k.val + 1 < d)
    (α : Fin (ttSVDSweepRank w chooseRank X k.castSucc)) (x : Fin n)
    (β : Fin (ttSVDSweepRank w chooseRank X k.succ)) :
    (ttSVDSweep w chooseRank X).cores k α x β =
      ((ttSweepState w chooseRank X k.val k.isLt).Uᵀ * unfolding k.val (Nat.le_of_lt k.isLt) X)
        (finCongr (ttSVDSweepRank_of_lt w chooseRank X k.castSucc k.isLt) α) (fun _ ↦ x) := by
  change (if h : k.val + 1 < d then _ else _) = _; rw [dite_eq_right hk1]
private lemma isLeftOrthogonal_ttSVDSweep (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : (ttSVDSweep w chooseRank X).IsLeftOrthogonal := by
  rw [TTDecomposition.isLeftOrthogonal_def]; intro k hk1; rw [Matrix.isOrthonormalCols_iff]
  let st := ttSweepState w chooseRank X k.val k.isLt
  let M := (sweepStepMat st.U)ᵀ * unfolding (k.val + 1) (Nat.le_of_lt hk1) X
  let qRow : Fin st.r × Fin n → ℕ := fun p ↦ st.q p.1 + w p.2
  let sk := chooseRank ⟨k.val, by omega⟩ M
  let C := sectorLeftSingularCols qRow M sk
  have hC := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_sectorLeftSingularCols qRow M sk)
  let eL := Equiv.prodCongr (finCongr (ttSVDSweepRank_of_lt w chooseRank X k.castSucc k.isLt))
    (Equiv.refl (Fin n))
  let eR := finCongr (ttSVDSweepRank_succ_of_lt w chooseRank X k hk1)
  ext β₁ β₂; have hentry := congr_fun (congr_fun hC (eR β₁)) (eR β₂)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry; simp only [Matrix.transpose_apply] at hentry
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Finset.sum_congr rfl fun ⟨α, x⟩ _ ↦ ?_).trans
    ((eL.sum_comp (fun q ↦ C q (eR β₁) * C q (eR β₂))).trans (hentry.trans (by simp [eR])))
  simp_rw [Matrix.transpose_apply, coreLeftMat_apply,
    core_ttSVDSweep_of_lt_apply w chooseRank X k hk1]
  rfl
private lemma ttSVDSweepRank_eq (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    let st := ttSweepState w chooseRank X k.val (by have hk : k.val < d - 1 := k.isLt; omega)
    let M := (sweepStepMat st.U)ᵀ *
      unfolding (k.val + 1) (by have hk : k.val < d - 1 := k.isLt; omega) X
    ttSVDSweepRank w chooseRank X ⟨k.val + 1, by have hk : k.val < d - 1 := k.isLt; omega⟩ =
      min (chooseRank k M) (Fintype.card (Fin st.r × Fin n)) := by
  have hk1 : k.val + 1 < d := by have hk : k.val < d - 1 := k.isLt; omega
  exact ttSVDSweepRank_succ_of_lt w chooseRank X ⟨k.val, Nat.lt_of_succ_lt hk1⟩ hk1
private lemma prefixUnfoldMat_ttSVDSweep_apply (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (m : ℕ) (hm : m < d) (f : Fin m → Fin n)
    (β : Fin (ttSVDSweepRank w chooseRank X ⟨m, Nat.lt_succ_of_lt hm⟩)) :
    (ttSVDSweep w chooseRank X).prefixUnfoldMat m (Nat.le_of_lt hm) f β =
      (ttSweepState w chooseRank X m hm).U f
        (finCongr (ttSVDSweepRank_of_lt w chooseRank X ⟨m, Nat.lt_succ_of_lt hm⟩ hm) β) := by
  induction m with
  | zero =>
    have hβ0 : β.val = 0 := Nat.lt_one_iff.mp
      (lt_of_lt_of_eq β.isLt (ttSVDSweepRank_zero w chooseRank X))
    rw [TTDecomposition.prefixUnfoldMat_zero_apply]; simp [hβ0, ttSweepState]
  | succ m ih =>
    have hm' : m < d := Nat.lt_of_succ_lt hm
    rw [TTDecomposition.prefixUnfoldMat_succ_apply]
    simp_rw [ih hm' (fun i ↦ f i.castSucc), core_ttSVDSweep_of_lt_apply w chooseRank X ⟨m, hm'⟩ hm]
    let st := ttSweepState w chooseRank X m hm'
    let M := (sweepStepMat st.U)ᵀ * unfolding (m + 1) (Nat.le_of_lt hm) X
    let qRow : Fin st.r × Fin n → ℕ := fun p ↦ st.q p.1 + w p.2
    let sm := chooseRank ⟨m, by omega⟩ M
    let C := sectorLeftSingularCols qRow M sm
    let em := finCongr (ttSVDSweepRank_of_lt w chooseRank X ⟨m, Nat.lt_succ_of_lt hm'⟩ hm')
    let em1 := finCongr (ttSVDSweepRank_succ_of_lt w chooseRank X ⟨m, hm'⟩ hm)
    have hrhs : (ttSweepState w chooseRank X (m + 1) hm).U f
        ((finCongr (ttSVDSweepRank_of_lt w chooseRank X ⟨m + 1, Nat.lt_succ_of_lt hm⟩ hm)) β) =
        ∑ p : Fin st.r × Fin n, sweepStepMat st.U f p * C p (em1 β) := Matrix.mul_apply
    refine (em.sum_comp (fun i ↦ st.U (fun t ↦ f t.castSucc) i *
      C (i, f (Fin.last m)) (em1 β))).trans (Eq.trans ?_ hrhs.symm)
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (f (Fin.last m))]
    · simp [sweepStepMat, Matrix.kroneckerMap_apply]
    · intro x _ hx; simp [sweepStepMat, Matrix.kroneckerMap_apply, Ne.symm hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
private lemma prefixProj_ttSVDSweep (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (m : ℕ) (hm : m < d) :
    (ttSVDSweep w chooseRank X).prefixProj m (Nat.le_of_lt hm) =
      (ttSweepState w chooseRank X m hm).U * (ttSweepState w chooseRank X m hm).Uᵀ := by
  let e := finCongr (ttSVDSweepRank_of_lt w chooseRank X ⟨m, Nat.lt_succ_of_lt hm⟩ hm)
  ext a₁ a₂; rw [TTDecomposition.prefixProj_def, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, prefixUnfoldMat_ttSVDSweep_apply w chooseRank X m hm]
  exact e.sum_comp fun i ↦
    (ttSweepState w chooseRank X m hm).U a₁ i * (ttSweepState w chooseRank X m hm).U a₂ i
private lemma stepProj_ttSVDSweep (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : ℕ) (hk : k + 1 < d) :
    let V := sweepStepMat (ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk)).U
    (ttSVDSweep w chooseRank X).stepProj k (Nat.le_of_lt hk) = V * Vᵀ := by
  intro V; have hk_lt : k < d := Nat.lt_of_succ_lt hk
  let eMid := Equiv.prodCongr
    (finCongr (ttSVDSweepRank_of_lt w chooseRank X ⟨k, Nat.lt_succ_of_lt hk_lt⟩ hk_lt))
    (Equiv.refl (Fin n))
  ext f₁ f₂; rw [TTDecomposition.stepProj_def, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, TTDecomposition.stepMat_def, Matrix.submatrix_apply, id_eq,
    Matrix.kroneckerMap_apply, prefixUnfoldMat_ttSVDSweep_apply w chooseRank X k hk_lt]
  exact eMid.sum_comp fun p ↦ V f₁ p * V f₂ p
private lemma isOrthonormalCols_sweepStepMat_ttSweepState (w : Fin n → ℕ)
    (chooseRank : RankPolicy d n) (X : (Fin d → Fin n) → ℝ) (k : ℕ) (hk : k + 1 < d) :
    (sweepStepMat (ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk)).U).IsOrthonormalCols := by
  have hk_lt : k < d := Nat.lt_of_succ_lt hk
  have hS := Matrix.isOrthonormalCols_iff.mp <|
    TTDecomposition.isOrthonormalCols_stepMat (ttSVDSweepRank_zero w chooseRank X)
      (isLeftOrthogonal_ttSVDSweep w chooseRank X) k (Nat.le_of_lt hk)
  let eMid := Equiv.prodCongr (finCongr
    (ttSVDSweepRank_of_lt w chooseRank X ⟨k, Nat.lt_succ_of_lt hk_lt⟩ hk_lt)) (Equiv.refl (Fin n))
  rw [Matrix.isOrthonormalCols_iff]; ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  have hentry := congr_fun (congr_fun hS (eMid.symm (i₁, x₁))) (eMid.symm (i₂, x₂))
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry; rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Finset.sum_congr rfl fun f _ ↦ ?_).trans (by simpa using hentry)
  simp [TTDecomposition.stepMat_def, sweepStepMat, eMid, Matrix.kroneckerMap_apply,
    prefixUnfoldMat_ttSVDSweep_apply w chooseRank X k hk_lt]
private lemma prefix_sector_ttSweepState (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (m : ℕ) (hm : m < d)
    (a : Fin m → Fin n) (i : Fin (ttSweepState w chooseRank X m hm).r)
    (hne : (ttSweepState w chooseRank X m hm).U a i ≠ 0) :
    (∑ t : Fin m, w (a t)) = (ttSweepState w chooseRank X m hm).q i := by
  induction m with
  | zero => simp [ttSweepState]
  | succ m ih =>
    have hm' : m < d := Nat.lt_of_succ_lt hm
    let prev := ttSweepState w chooseRank X m hm'
    let V := sweepStepMat prev.U; let M := Vᵀ * unfolding (m + 1) (Nat.le_of_lt hm) X
    let qRow : Fin prev.r × Fin n → ℕ := fun p ↦ prev.q p.1 + w p.2
    let sm := chooseRank ⟨m, by omega⟩ M
    have hmul : (V * sectorLeftSingularCols qRow M sm) a (Fin.cast rfl i) ≠ 0 := hne
    rw [Matrix.mul_apply] at hmul; obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
    have hVp : V a p ≠ 0 := left_ne_zero_of_mul hp
    have hqC : qRow p = (ttSweepState w chooseRank X (m + 1) hm).q i :=
      sector_eq_of_sectorLeftSingularCols_ne_zero qRow M sm p (Fin.cast rfl i)
        (right_ne_zero_of_mul hp)
    simp only [V, sweepStepMat, Matrix.submatrix_apply, finPrefixStepEquiv_symm_apply, id_eq,
      Matrix.kroneckerMap_apply, Matrix.one_apply] at hVp
    have hx : a (Fin.last m) = p.2 := by by_contra hnx; simp [hnx] at hVp
    have hU : prev.U (fun t : Fin m ↦ a t.castSucc) p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hVp
    rw [Fin.sum_univ_castSucc, ih hm' (fun t : Fin m ↦ a t.castSucc) p.1 hU, hx, ← hqC]
private lemma sum_w_finSplitEquiv_symm (w : Fin n → ℕ) (k : ℕ) (hk : k ≤ d)
    (a : Fin k → Fin n) (b : Fin (d - k) → Fin n) :
    (∑ q : Fin d, w ((finSplitEquiv d k hk).symm (a, b) q)) =
      (∑ t : Fin k, w (a t)) + ∑ u : Fin (d - k), w (b u) := by
  let e : Fin k ⊕ Fin (d - k) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  rw [← e.sum_comp, Fintype.sum_sum_type]; congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ ?_
  · simp only [finSplitEquiv_symm_apply, show (e (Sum.inl t)).val < k by simp [e, t.isLt],
      ↓reduceDIte]
    exact congrArg w (congrArg a (Fin.ext (by simp [e])))
  · simp only [finSplitEquiv_symm_apply, show ¬ (e (Sum.inr t)).val < k by simp [e], ↓reduceDIte]
    exact congrArg w (congrArg b (Fin.ext (by simp [e])))
private lemma stepMat_gram_block_zero (w : Fin n → ℕ) (chooseRank : RankPolicy d n) (N : ℕ)
    {X : (Fin d → Fin n) → ℝ} (hX : ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0)
    (k : ℕ) (hk : k + 1 < d) :
    let st := ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk)
    let M := (sweepStepMat st.U)ᵀ * unfolding (k + 1) (Nat.le_of_lt hk) X
    ∀ p₁ p₂ : Fin st.r × Fin n,
      st.q p₁.1 + w p₁.2 ≠ st.q p₂.1 + w p₂.2 → (M * Mᵀ) p₁ p₂ = 0 := by
  intro st M p₁ p₂ hne
  have hM_sector : ∀ (p : Fin st.r × Fin n) (b : Fin (d - (k + 1)) → Fin n),
      M p b ≠ 0 → (st.q p.1 + w p.2) + ∑ u : Fin (d - (k + 1)), w (b u) = N := by
    intro p b hMne; dsimp only [M] at hMne
    rw [Matrix.mul_apply, ← (finPrefixStepEquiv k).sum_comp, Fintype.sum_prod_type] at hMne
    obtain ⟨a, _, ha_sum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hMne
    obtain ⟨x, _, hx_mul⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_sum
    simp only [Matrix.transpose_apply, sweepStepMat, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      id_eq, Matrix.kroneckerMap_apply, Matrix.one_apply, unfolding_apply] at hx_mul
    have hxp : x = p.2 := by by_contra hnx; simp [hnx] at hx_mul
    subst hxp; have hU : st.U a p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hx_mul
    have htot : ∑ q : Fin d, w ((finSplitEquiv d (k + 1) (Nat.le_of_lt hk)).symm
        (finPrefixStepEquiv k (a, p.2), b) q) = N := by
      by_contra hneN; exact right_ne_zero_of_mul hx_mul (hX _ hneN)
    rw [sum_w_finSplitEquiv_symm, Fin.sum_univ_castSucc] at htot
    have hcongr : (∑ t : Fin k, w (finPrefixStepEquiv k (a, p.2) t.castSucc)) =
        ∑ t : Fin k, w (a t) :=
      Finset.sum_congr rfl fun t _ ↦ by simp [finPrefixStepEquiv_apply, t.isLt]
    have hlast : finPrefixStepEquiv k (a, p.2) (Fin.last k) = p.2 := by
      simp [finPrefixStepEquiv_apply]
    rw [hcongr, prefix_sector_ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk) a p.1 hU, hlast]
      at htot; exact htot
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases h1 : M p₁ b = 0
  · simp [h1]
  · by_cases h2 : M p₂ b = 0
    · simp [h2]
    · have := hM_sector p₁ b h1; have := hM_sector p₂ b h2; omega
private lemma sq_norm_sub_ttSVDSweep_eq_sum (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (hd : 1 ≤ d) (N : ℕ) {X : (Fin d → Fin n) → ℝ}
    (hX : ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0) :
    ‖tensorEuclideanEquiv d n (X - (ttSVDSweep w chooseRank X).eval)‖ ^ 2 =
      ∑ k : Fin (d - 1),
        let st := ttSweepState w chooseRank X k.val (by omega)
        let M := (sweepStepMat st.U)ᵀ * unfolding (k.val + 1) (by omega) X
        svdTailSq M (chooseRank k M) := by
  let G := ttSVDSweep w chooseRank X
  have hG : G.IsLeftOrthogonal := isLeftOrthogonal_ttSVDSweep w chooseRank X
  have hr0 : ttSVDSweepRank w chooseRank X 0 = 1 := ttSVDSweepRank_zero w chooseRank X
  have hd_lt : d - 1 < d := by omega
  have hlast :
      ∀ (α : Fin (ttSVDSweepRank w chooseRank X (⟨d - 1, hd_lt⟩ : Fin d).castSucc)) (x : Fin n),
        G.cores ⟨d - 1, hd_lt⟩ α x
            (Fin.cast (congr_arg (ttSVDSweepRank w chooseRank X) (Fin.ext (by simp; omega)))
              ⟨0, NeZero.pos (ttSVDSweepRank w chooseRank X (Fin.last d))⟩) =
          ((G.prefixUnfoldMat (d - 1) (Nat.sub_le d 1))ᵀ *
            unfolding (d - 1) (Nat.sub_le d 1) X) α (fun _ ↦ x) := fun α x ↦ by
    rw [core_ttSVDSweep_of_not_lt_apply w chooseRank X ⟨d - 1, hd_lt⟩ (by dsimp; omega) α x _,
      Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply,
      prefixUnfoldMat_ttSVDSweep_apply w chooseRank X (d - 1) hd_lt a α]
  have heval : unfolding (d - 1) (Nat.sub_le d 1) G.eval =
      G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) X := by
    rw [TTDecomposition.prefixProj_def]; exact TTDecomposition.unfolding_eval_last_eq hd G X hlast
  have herr := TTDecomposition.frobNormSq_sub_eval_eq_add hd hr0 hG X X heval
  rw [sub_self, Matrix.mul_zero, PaperLib.Matrix.frobNorm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero] at herr
  have hneg_frob : PaperLib.Matrix.frobNorm (unfolding (d - 1) (Nat.sub_le d 1) X -
      G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) X) ^ 2 =
      PaperLib.Matrix.frobNorm (G.prefixProj (d - 1) (Nat.sub_le d 1) *
        unfolding (d - 1) (Nat.sub_le d 1) X - unfolding (d - 1) (Nat.sub_le d 1) X) ^ 2 := by
    have hneg : unfolding (d - 1) (Nat.sub_le d 1) X -
        G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) X = (-1 : ℝ) •
          (G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) X -
            unfolding (d - 1) (Nat.sub_le d 1) X) := by ext i j; simp
    rw [hneg, PaperLib.Matrix.frobNorm_smul, abs_neg, abs_one, one_mul]
  rw [norm_tensorEuclideanEquiv, herr, hneg_frob,
    TTDecomposition.frobNormSq_prefixProj_sub_eq_sum hr0 hG (d - 1) hd_lt X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : k.val + 1 < d := by omega
  let st := ttSweepState w chooseRank X k.val (Nat.lt_of_succ_lt hk1)
  let V := sweepStepMat st.U; let Xk := unfolding (k.val + 1) (Nat.le_of_lt hk1) X
  let M := Vᵀ * Xk
  let C := sectorLeftSingularCols (fun p : Fin st.r × Fin n ↦ st.q p.1 + w p.2) M (chooseRank k M)
  have hdiff : G.prefixProj (k.val + 1) (Nat.le_of_lt hk1) * Xk -
      G.stepProj k.val (Nat.le_of_lt hk1) * Xk = V * (C * Cᵀ * M - M) := by
    rw [prefixProj_ttSVDSweep w chooseRank X (k.val + 1) hk1,
      stepProj_ttSVDSweep w chooseRank X k.val hk1]
    change (V * C) * (V * C)ᵀ * Xk - (V * Vᵀ) * Xk = V * (C * Cᵀ * M - M)
    simp only [M, Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_assoc]
  change PaperLib.Matrix.frobNorm (G.prefixProj (k.val + 1) (Nat.le_of_lt hk1) * Xk -
      G.stepProj k.val (Nat.le_of_lt hk1) * Xk) ^ 2 = svdTailSq M (chooseRank k M)
  rw [hdiff, frobNorm_mul_of_isOrthonormalCols
    (isOrthonormalCols_sweepStepMat_ttSweepState w chooseRank X k.val hk1)]
  exact frobNorm_sq_sectorLeftSingularCols_sub_eq
    (stepMat_gram_block_zero w chooseRank N hX k.val hk1) (chooseRank k M)
private lemma svdTailSq_unfolding_eq (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) (s : ℕ) :
    svdTailSq (unfolding (k.val + 1) (by omega) X) s =
      ∑ j : {j : Fin (min (n ^ (k.val + 1)) (n ^ (d - (k.val + 1)))) // s ≤ (j.val : ℕ)},
        ((Matrix.toEuclideanLin
          (unfolding (k.val + 1) (by omega) X)).singularValues j.val) ^ 2 := by
  have hcast : min (n ^ (k.val + 1)) (n ^ (d - (k.val + 1))) =
      min (Fintype.card (Fin (d - (k.val + 1)) → Fin n))
        (Fintype.card (Fin (k.val + 1) → Fin n)) := by simp [Nat.min_comm]
  symm; refine Finset.sum_bij (fun j _ ↦ Fin.cast hcast j.val) (fun j _ ↦ by simp [j.property])
    (fun j₁ _ j₂ _ h ↦ Subtype.ext (Fin.ext (by simpa [Fin.ext_iff] using h))) (fun m hm ↦ ?_)
    fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact ⟨⟨Fin.cast hcast.symm m, hm⟩, Finset.mem_univ _, by simp⟩
private lemma svdTailSq_step_le_unfolding (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) (s : ℕ) :
    let st := ttSweepState w chooseRank X k.val (by omega)
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.val + 1) (by omega) X
    svdTailSq M s ≤
      ∑ j : {j : Fin (min (n ^ (k.val + 1)) (n ^ (d - (k.val + 1)))) // s ≤ (j.val : ℕ)},
        ((Matrix.toEuclideanLin
          (unfolding (k.val + 1) (by omega) X)).singularValues j.val) ^ 2 := by
  intro st M; have hk1 : k.val + 1 < d := by omega
  rw [← svdTailSq_unfolding_eq X k s, svdTailSq_eq_sum_range_right, svdTailSq_eq_sum_range_right]
  have hV_orth := isOrthonormalCols_sweepStepMat_ttSweepState w chooseRank X k.val hk1
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hsi
  · refine pow_le_pow_left₀ ((Matrix.toEuclideanLin M).singularValues_nonneg i) ?_ 2
    have hcomp : Matrix.toEuclideanLin M = Matrix.toEuclideanLin (sweepStepMat st.U)ᵀ ∘ₗ
        Matrix.toEuclideanLin (unfolding (k.val + 1) (by omega) X) := by
      ext x; simp [M, Matrix.toEuclideanLin]
    rw [hcomp]; simpa only [one_mul] using LinearMap.singularValues_comp_le _ _
      (norm_transpose_toEuclideanLin_le_of_isOrthonormalCols hV_orth) i
  · exact le_rfl
private lemma unfolding_singularValues_tail_le_frobNorm_sub
    (X Y : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) {s : ℕ} (hY : ttRankVec Y k ≤ s) :
    (∑ j : {j : Fin (min (n ^ (k.val + 1)) (n ^ (d - (k.val + 1)))) // s ≤ (j.val : ℕ)},
      ((Matrix.toEuclideanLin (unfolding (k.val + 1) (by omega) X)).singularValues j.val) ^ 2) ≤
      ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← svdTailSq_unfolding_eq X k s]
  have hYr : (unfolding (k.val + 1) (by omega) Y).rank ≤ s := by
    rw [← ttRankVec_apply_eq_rank_unfolding]; exact hY
  refine (Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    (unfolding (k.val + 1) (by omega) X) hYr).trans_eq ?_
  rw [← PaperLib.Matrix.frobNorm_eq_frobenius_norm, ← unfolding_sub,
    ← sq_norm_tensorEuclideanEquiv_eq_frobNorm_sq_unfolding (k.val + 1) (by omega) (X - Y)]
end Sweep
end GradedEngine

/-! ### 2. Additive Quantum-Number Sectors and Block-Diagonal TT-SVD -/

section QuantumSector
variable {d n : ℕ}
/-- Predicate asserting that `X` is supported on the additive quantum-number sector `N`. -/
def InQuantumSector (w : Fin n → ℕ) (N : ℕ) (X : (Fin d → Fin n) → ℝ) : Prop :=
  ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0
/-- Definitional expansion of `TensorTrain.InQuantumSector`. -/
theorem inQuantumSector_def (w : Fin n → ℕ) (N : ℕ) (X : (Fin d → Fin n) → ℝ) :
    InQuantumSector w N X ↔ ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0 := by rfl
@[grind =] theorem inQuantumSector_iff {w : Fin n → ℕ} {N : ℕ} {X : (Fin d → Fin n) → ℝ} :
    InQuantumSector w N X ↔ ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0 := by rfl
/-- The zero tensor belongs to every quantum-number sector. -/
theorem inQuantumSector_zero (w : Fin n → ℕ) (N : ℕ) :
    InQuantumSector w N (0 : (Fin d → Fin n) → ℝ) := fun _ _ ↦ rfl
/-- Under zero mode weights `w = 0`, every tensor lies in the `N = 0` sector. -/
theorem inQuantumSector_zero_weights (X : (Fin d → Fin n) → ℝ) :
    InQuantumSector (0 : Fin n → ℕ) 0 X := fun _ hne ↦ by simp at hne
/-- Predicate asserting that `(T, qBond)` is **sector-graded** with respect to `w` and `N`. -/
def IsSectorGradedTT {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (w : Fin n → ℕ) (N : ℕ) (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (qBond : (k : Fin (d + 1)) → Fin (r k) → ℕ) : Prop :=
  qBond 0 ⟨0, NeZero.pos (r 0)⟩ = 0 ∧
    qBond (Fin.last d) ⟨0, NeZero.pos (r (Fin.last d))⟩ = N ∧
    ∀ (k : Fin d) (i : Fin (r k.castSucc)) (x : Fin n) (j : Fin (r k.succ)),
      T.cores k i x j ≠ 0 → qBond k.castSucc i + w x = qBond k.succ j
/-- Definitional expansion of `TensorTrain.IsSectorGradedTT`. -/
theorem isSectorGradedTT_def {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (w : Fin n → ℕ) (N : ℕ) (T : TTDecomposition d (fun _ ↦ n) r ℝ)
    (qBond : (k : Fin (d + 1)) → Fin (r k) → ℕ) :
    IsSectorGradedTT w N T qBond ↔
      qBond 0 ⟨0, NeZero.pos (r 0)⟩ = 0 ∧
        qBond (Fin.last d) ⟨0, NeZero.pos (r (Fin.last d))⟩ = N ∧
        ∀ (k : Fin d) (i : Fin (r k.castSucc)) (x : Fin n) (j : Fin (r k.succ)),
          T.cores k i x j ≠ 0 → qBond k.castSucc i + w x = qBond k.succ j := by rfl
@[grind =] theorem isSectorGradedTT_iff {r : Fin (d + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last d))] {w : Fin n → ℕ} {N : ℕ}
    {T : TTDecomposition d (fun _ ↦ n) r ℝ} {qBond : (k : Fin (d + 1)) → Fin (r k) → ℕ} :
    IsSectorGradedTT w N T qBond ↔
      qBond 0 ⟨0, NeZero.pos (r 0)⟩ = 0 ∧
        qBond (Fin.last d) ⟨0, NeZero.pos (r (Fin.last d))⟩ = N ∧
        ∀ (k : Fin d) (i : Fin (r k.castSucc)) (x : Fin n) (j : Fin (r k.succ)),
          T.cores k i x j ≠ 0 → qBond k.castSucc i + w x = qBond k.succ j := by rfl
/-- Every sector-graded tensor train evaluates to a tensor in `InQuantumSector w N`. -/
theorem inQuantumSector_eval_of_isSectorGradedTT {r : Fin (d + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last d))] {w : Fin n → ℕ} {N : ℕ}
    {T : TTDecomposition d (fun _ ↦ n) r ℝ} {qBond : (k : Fin (d + 1)) → Fin (r k) → ℕ}
    (hT : IsSectorGradedTT w N T qBond) : InQuantumSector w N T.eval := by
  obtain ⟨hq0, hqd, hcore⟩ := hT
  have hpref : ∀ (α : Fin d → Fin n) (k : ℕ) (hk : k ≤ d)
      (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)),
      T.prefixMat k hk α ⟨0, NeZero.pos (r 0)⟩ β ≠ 0 →
        (∑ t : Fin k, w (α ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩)) =
          qBond ⟨k, Nat.lt_succ_of_le hk⟩ β := fun α k ↦ by
    induction k with
    | zero =>
      intro _ β hne; rw [TTDecomposition.prefixMat_zero, Matrix.one_apply] at hne
      split_ifs at hne with h0
      · have hβ : β = ⟨0, NeZero.pos (r 0)⟩ := h0.symm; subst hβ; simpa using hq0.symm
      · exact False.elim (hne rfl)
    | succ k ih =>
      intro hk β hne; rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply] at hne
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Fin.sum_univ_castSucc]
      exact (congrArg (· + w (α ⟨k, hk⟩)) (ih (Nat.le_of_succ_le hk) i
        (left_ne_zero_of_mul hi))).trans (hcore ⟨k, hk⟩ i (α ⟨k, hk⟩) β
        (by rw [← TTDecomposition.slice_apply]; exact right_ne_zero_of_mul hi))
  intro α hneN; by_contra heval; rw [TTDecomposition.eval_def] at heval
  exact hneN ((hpref α d le_rfl ⟨0, NeZero.pos (r (Fin.last d))⟩ heval).trans hqd)
private lemma isSectorGradedTT_ttSVDSweep (hd : 1 ≤ d) (w : Fin n → ℕ) (N : ℕ)
    (chooseRank : RankPolicy d n) {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    IsSectorGradedTT w N (ttSVDSweep w chooseRank X) (ttSVDBond w chooseRank X N) := by
  refine ⟨by rw [ttSVDBond_of_lt w chooseRank X N 0 (by simp; omega)]; rfl,
    ttSVDBond_of_not_lt w chooseRank X N (Fin.last d) (by simp) _, fun k i x j hne ↦ ?_⟩
  rw [ttSVDBond_of_lt w chooseRank X N k.castSucc k.isLt i]
  by_cases hk1 : k.val + 1 < d
  · rw [ttSVDBond_succ_of_lt w chooseRank X N k hk1 j]
    rw [core_ttSVDSweep_of_lt_apply w chooseRank X k hk1] at hne
    exact sector_eq_of_sectorLeftSingularCols_ne_zero _ _ _ _ _ hne
  · have hnot_succ : ¬ k.succ.val < d := by simp; omega
    rw [ttSVDBond_of_not_lt w chooseRank X N k.succ hnot_succ j]
    rw [core_ttSVDSweep_of_not_lt_apply w chooseRank X k hk1 i x j, Matrix.mul_apply] at hne
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have htot : ∑ q : Fin d,
        w ((finSplitEquiv d k.val (Nat.le_of_lt k.isLt)).symm (a, fun _ ↦ x) q) = N := by
      by_contra hneN; rw [unfolding_apply] at ha; exact right_ne_zero_of_mul ha (hX _ hneN)
    rw [sum_w_finSplitEquiv_symm,
      prefix_sector_ttSweepState w chooseRank X k.val k.isLt a _ (left_ne_zero_of_mul ha)] at htot
    have hsuf : (∑ _ : Fin (d - k.val), w x) = w x := by simp [show d - k.val = 1 by omega]
    rwa [hsuf] at htot
/-- Bond-rank profile produced by `TensorTrain.sectorTTTruncRanksTT`. -/
noncomputable def sectorTTTruncRanksRank (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) : Fin (d + 1) → ℕ := ttSVDSweepRank w (fun k _ _ ↦ s k) X
/-- Left boundary rank of `sectorTTTruncRanksRank` equals `1`. -/
@[simp, grind =] theorem sectorTTTruncRanksRank_zero (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) : sectorTTTruncRanksRank w s X 0 = 1 := ttSVDSweepRank_zero w _ X
/-- Right boundary rank of `sectorTTTruncRanksRank` equals `1`. -/
@[simp, grind =] theorem sectorTTTruncRanksRank_last (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) :
    sectorTTTruncRanksRank w s X (Fin.last d) = 1 := ttSVDSweepRank_last w _ X
/-- Left boundary rank of `sectorTTTruncRanksRank` is nonzero. -/
instance instNeZeroSectorTTTruncRanksRankZero (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) :
    NeZero (sectorTTTruncRanksRank w s X 0) := instNeZeroTtSVDSweepRankZero w _ X
/-- Right boundary rank of `sectorTTTruncRanksRank` is nonzero. -/
instance instNeZeroSectorTTTruncRanksRankLast (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) :
    NeZero (sectorTTTruncRanksRank w s X (Fin.last d)) := instNeZeroTtSVDSweepRankLast w _ X
/-- **Sector-adapted rank-prescribed TT-SVD tensor train**. -/
noncomputable def sectorTTTruncRanksTT (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) : TTDecomposition d (fun _ ↦ n) (sectorTTTruncRanksRank w s X) ℝ :=
  ttSVDSweep w (fun k _ _ ↦ s k) X
/-- Evaluated tensor of `TensorTrain.sectorTTTruncRanksTT`. -/
noncomputable def sectorTTTruncRanks (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) : (Fin d → Fin n) → ℝ := (sectorTTTruncRanksTT w s X).eval
/-- Definitional expansion of `TensorTrain.sectorTTTruncRanks`. -/
theorem sectorTTTruncRanks_def (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    sectorTTTruncRanks w s X = (sectorTTTruncRanksTT w s X).eval := by rfl
@[simp, grind =] theorem sectorTTTruncRanks_apply (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) (α : Fin d → Fin n) :
    sectorTTTruncRanks w s X α = (sectorTTTruncRanksTT w s X).eval α := by rfl
/-- Bond quantum-number labels associated with `TensorTrain.sectorTTTruncRanksTT`. -/
noncomputable def sectorTTTruncRanksBond (w : Fin n → ℕ) (N : ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) (j : Fin (d + 1)) :
    Fin (sectorTTTruncRanksRank w s X j) → ℕ := ttSVDBond w (fun k _ _ ↦ s k) X N j
/-- `sectorTTTruncRanksTT w s X` is unconditionally left-orthogonal. -/
theorem isLeftOrthogonal_sectorTTTruncRanksTT (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) : (sectorTTTruncRanksTT w s X).IsLeftOrthogonal :=
  isLeftOrthogonal_ttSVDSweep w (fun k _ _ ↦ s k) X
/-- Every interior bond rank of `sectorTTTruncRanksTT w s X` is at most `s k`. -/
theorem sectorTTTruncRanksRank_le (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    sectorTTTruncRanksRank w s X ⟨k.val + 1, by omega⟩ ≤ s k := by
  dsimp [sectorTTTruncRanksRank]; rw [ttSVDSweepRank_eq]; exact Nat.min_le_left _ _
/-- Every interior unfolding rank of `sectorTTTruncRanks w s X` is at most `s k`. -/
theorem ttRankVec_sectorTTTruncRanks_le (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec (sectorTTTruncRanks w s X) k ≤ s k :=
  (ttRankVec_eval_le _ k).trans (sectorTTTruncRanksRank_le w s X k)
/-- For `1 ≤ d` and `InQuantumSector w N X`, `sectorTTTruncRanksTT` is `(w, N)`-sector graded. -/
theorem isSectorGradedTT_sectorTTTruncRanksTT (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ}
    (s : Fin (d - 1) → ℕ) {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    IsSectorGradedTT w N (sectorTTTruncRanksTT w s X) (sectorTTTruncRanksBond w N s X) :=
  isSectorGradedTT_ttSVDSweep hd w N (fun k _ _ ↦ s k) hX
/-- If `1 ≤ d` and `InQuantumSector w N X`, `sectorTTTruncRanks w s X` lies in the `N`-sector. -/
theorem inQuantumSector_sectorTTTruncRanks (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ}
    (s : Fin (d - 1) → ℕ) {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    InQuantumSector w N (sectorTTTruncRanks w s X) :=
  inQuantumSector_eval_of_isSectorGradedTT (isSectorGradedTT_sectorTTTruncRanksTT hd s hX)
/-- **Global unfolding singular-value tail bound for sector-adapted TT-SVD**. -/
theorem sq_norm_sub_sectorTTTruncRanks_le_sum_singularValues (hd : 1 ≤ d)
    {w : Fin n → ℕ} {N : ℕ} (s : Fin (d - 1) → ℕ) {X : (Fin d → Fin n) → ℝ}
    (hX : InQuantumSector w N X) :
    ‖tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)‖ ^ 2 ≤
      ∑ k : Fin (d - 1),
        ∑ j : {j : Fin (min (n ^ (k.val + 1)) (n ^ (d - (k.val + 1)))) // s k ≤ (j.val : ℕ)},
          ((Matrix.toEuclideanLin
            (unfolding (k.val + 1) (by omega) X)).singularValues j.val) ^ 2 := by
  have heq : sectorTTTruncRanks w s X = (ttSVDSweep w (fun k _ _ ↦ s k) X).eval := rfl
  rw [heq, sq_norm_sub_ttSVDSweep_eq_sum w (fun k _ _ ↦ s k) hd N hX]
  exact Finset.sum_le_sum fun k _ ↦ svdTailSq_step_le_unfolding w (fun k _ _ ↦ s k) X k (s k)
/-- **Euclidean `√(d - 1)` quasi-optimality for sector-adapted TT-SVD**. -/
theorem norm_sub_sectorTTTruncRanks_le (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ}
    {s : Fin (d - 1) → ℕ} {X Y : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X)
    (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k) :
    ‖tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)‖ ≤
      Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hd))]
  calc ‖tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)‖ ^ 2
      ≤ ∑ k : Fin (d - 1),
          ∑ j : {j : Fin (min (n ^ (k.val + 1)) (n ^ (d - (k.val + 1)))) // s k ≤ (j.val : ℕ)},
            ((Matrix.toEuclideanLin
              (unfolding (k.val + 1) (by omega) X)).singularValues j.val) ^ 2 :=
        sq_norm_sub_sectorTTTruncRanks_le_sum_singularValues hd s hX
    _ ≤ ∑ _k : Fin (d - 1), ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ unfolding_singularValues_tail_le_frobNorm_sub X Y k (hY k)
    _ = ((d : ℝ) - 1) * ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 := by simp [Nat.cast_sub hd]
/-- **Operator-weighted energy-norm quasi-optimality for sector-adapted TT-SVD**. -/
theorem sqrt_inner_sub_sectorTTTruncRanks_le (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ}
    {s : Fin (d - 1) → ℕ} {X Y : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X)
    (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d → Fin n)}
    {c_low c_high : ℝ} (hclow : 0 < c_low) (hchigh : 0 ≤ c_high)
    (hlow : ∀ z, c_low * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hhigh : ∀ z, ⟪A z, z⟫_ℝ ≤ c_high * ‖z‖ ^ 2) :
    Real.sqrt ⟪A (tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)),
        tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)⟫_ℝ ≤
      Real.sqrt (c_high / c_low) * Real.sqrt (d - 1 : ℝ) *
        Real.sqrt ⟪A (tensorEuclideanEquiv d n (X - Y)),
          tensorEuclideanEquiv d n (X - Y)⟫_ℝ := by
  let et := tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)
  let eY := tensorEuclideanEquiv d n (X - Y)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hnorm_sq : ‖et‖ ^ 2 ≤ ((d : ℝ) - 1) * ‖eY‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg et) (norm_sub_sectorTTTruncRanks_le hd hX hY) 2
    rwa [mul_pow, Real.sq_sqrt hd_nn] at hsq
  have heY_bound : ‖eY‖ ^ 2 ≤ ⟪A eY, eY⟫_ℝ / c_low :=
    (le_div_iff₀ hclow).mpr (by linarith [hlow eY])
  have hquad : ⟪A et, et⟫_ℝ ≤ (c_high / c_low) * ((d : ℝ) - 1) * ⟪A eY, eY⟫_ℝ :=
    (hhigh et).trans <| (mul_le_mul_of_nonneg_left hnorm_sq hchigh).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heY_bound hd_nn) hchigh).trans_eq
        (by ring)
  exact (Real.sqrt_le_sqrt hquad).trans_eq <| by
    rw [Real.sqrt_mul (mul_nonneg (div_nonneg hchigh hclow.le) hd_nn),
      Real.sqrt_mul (div_nonneg hchigh hclow.le)]
/-- Bond-rank profile produced by `TensorTrain.sectorTTTruncTolTT`. -/
noncomputable def sectorTTTruncTolRank (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    Fin (d + 1) → ℕ := ttSVDSweepRank w (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) X
/-- Left boundary rank of `sectorTTTruncTolRank` equals `1`. -/
@[simp, grind =] theorem sectorTTTruncTolRank_zero (w : Fin n → ℕ) (ε : ℝ)
    (X : (Fin d → Fin n) → ℝ) : sectorTTTruncTolRank w ε X 0 = 1 := ttSVDSweepRank_zero w _ X
/-- Right boundary rank of `sectorTTTruncTolRank` equals `1`. -/
@[simp, grind =] theorem sectorTTTruncTolRank_last (w : Fin n → ℕ) (ε : ℝ)
    (X : (Fin d → Fin n) → ℝ) : sectorTTTruncTolRank w ε X (Fin.last d) = 1 :=
  ttSVDSweepRank_last w _ X
/-- Left boundary rank of `sectorTTTruncTolRank` is nonzero. -/
instance instNeZeroSectorTTTruncTolRankZero (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    NeZero (sectorTTTruncTolRank w ε X 0) := instNeZeroTtSVDSweepRankZero w _ X
/-- Right boundary rank of `sectorTTTruncTolRank` is nonzero. -/
instance instNeZeroSectorTTTruncTolRankLast (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    NeZero (sectorTTTruncTolRank w ε X (Fin.last d)) := instNeZeroTtSVDSweepRankLast w _ X
/-- **Sector-adapted tolerance-prescribed adaptive TT-SVD tensor train**. -/
noncomputable def sectorTTTruncTolTT (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    TTDecomposition d (fun _ ↦ n) (sectorTTTruncTolRank w ε X) ℝ :=
  ttSVDSweep w (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) X
/-- Evaluated tensor of `TensorTrain.sectorTTTruncTolTT`. -/
noncomputable def sectorTTTruncTol (w : Fin n → ℕ) (ε : ℝ)
    (X : (Fin d → Fin n) → ℝ) : (Fin d → Fin n) → ℝ := (sectorTTTruncTolTT w ε X).eval
/-- Definitional expansion of `TensorTrain.sectorTTTruncTol`. -/
theorem sectorTTTruncTol_def (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    sectorTTTruncTol w ε X = (sectorTTTruncTolTT w ε X).eval := by rfl
@[simp, grind =] theorem sectorTTTruncTol_apply (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ)
    (α : Fin d → Fin n) : sectorTTTruncTol w ε X α = (sectorTTTruncTolTT w ε X).eval α := by rfl
/-- Bond quantum-number labels associated with `TensorTrain.sectorTTTruncTolTT`. -/
noncomputable def sectorTTTruncTolBond (w : Fin n → ℕ) (N : ℕ) (ε : ℝ)
    (X : (Fin d → Fin n) → ℝ) (j : Fin (d + 1)) :
    Fin (sectorTTTruncTolRank w ε X j) → ℕ :=
  ttSVDBond w (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) X N j
/-- `sectorTTTruncTolTT w ε X` is unconditionally left-orthogonal. -/
theorem isLeftOrthogonal_sectorTTTruncTolTT (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    (sectorTTTruncTolTT w ε X).IsLeftOrthogonal :=
  isLeftOrthogonal_ttSVDSweep w (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) X
/-- For `1 ≤ d` and `InQuantumSector w N X`, `sectorTTTruncTolTT` is `(w, N)`-sector graded. -/
theorem isSectorGradedTT_sectorTTTruncTolTT (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ} (ε : ℝ)
    {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    IsSectorGradedTT w N (sectorTTTruncTolTT w ε X) (sectorTTTruncTolBond w N ε X) :=
  isSectorGradedTT_ttSVDSweep hd w N (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) hX
/-- If `1 ≤ d` and `InQuantumSector w N X`, `sectorTTTruncTol w ε X` lies in the `N`-sector. -/
theorem inQuantumSector_sectorTTTruncTol (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ} (ε : ℝ)
    {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    InQuantumSector w N (sectorTTTruncTol w ε X) :=
  inQuantumSector_eval_of_isSectorGradedTT (isSectorGradedTT_sectorTTTruncTolTT hd ε hX)
/-- **Tolerance accuracy for sector-adapted adaptive TT-SVD**. -/
theorem norm_sub_sectorTTTruncTol_le (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    ‖tensorEuclideanEquiv d n (X - sectorTTTruncTol w ε X)‖ ≤ ε := by
  refine (sq_le_sq₀ (norm_nonneg _) hε).mp ?_
  rw [show sectorTTTruncTol w ε X =
      (ttSVDSweep w (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) X).eval from rfl,
    sq_norm_sub_ttSVDSweep_eq_sum w _ hd N hX]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp [sq_nonneg ε]
  · have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd2)
    have hτ : 0 ≤ ε ^ 2 / ((d : ℝ) - 1) := div_nonneg (sq_nonneg ε) hd_pos.le
    refine (Finset.sum_le_sum fun _ _ ↦ svdTailSq_adaptiveStepRank_le hτ _).trans ?_
    simp [Nat.cast_sub hd, mul_div_cancel₀ _ hd_pos.ne']
/-- **Simultaneous per-bond rank optimality for sector-adapted adaptive TT-SVD**. -/
theorem sectorTTTruncTolRank_le_of_dist_le (w : Fin n → ℕ) {ε : ℝ}
    {s : Fin (d - 1) → ℕ} {X Y : (Fin d → Fin n) → ℝ}
    (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) (k : Fin (d - 1)) :
    sectorTTTruncTolRank w ε X ⟨k.val + 1, by omega⟩ ≤ s k := by
  have hd2 : 2 ≤ d := by have := k.isLt; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd2)
  have hτ : 0 ≤ ε ^ 2 / ((d : ℝ) - 1) := div_nonneg (sq_nonneg _) hd_pos.le
  have hdist_sq : ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 ≤ ε ^ 2 / ((d : ℝ) - 1) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hdist 2
    rw [mul_pow, Real.sq_sqrt hd_pos.le] at hsq; exact (le_div_iff₀ hd_pos).mpr (by linarith)
  dsimp [sectorTTTruncTolRank]; rw [ttSVDSweepRank_eq]
  refine (Nat.min_le_left _ _).trans (adaptiveStepRank_le_of_svdTailSq_le hτ ?_)
  open scoped Matrix.Norms.Frobenius in
  have hk1 : k.val + 1 < d := by omega
  let policy : RankPolicy d n := fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / ((d : ℝ) - 1)) M
  let V := sweepStepMat (ttSweepState w policy X k.val (Nat.lt_of_succ_lt hk1)).U
  let Q := V * Vᵀ; let Xk := unfolding (k.val + 1) (Nat.le_of_lt hk1) X
  let Yk := unfolding (k.val + 1) (Nat.le_of_lt hk1) Y
  have hV_orth := isOrthonormalCols_sweepStepMat_ttSweepState w policy X k.val hk1
  have hYk_rank : Yk.rank ≤ s k := by
    change (unfolding (k.val + 1) (Nat.le_of_lt hk1) Y).rank ≤ s k
    rw [← ttRankVec_apply_eq_rank_unfolding]; exact hY k
  have htail_eq : svdTailSq (Vᵀ * Xk) (s k) = svdTailSq (Q * Xk) (s k) := by
    rw [svdTailSq_eq_sum_range_right, svdTailSq_eq_sum_range_right,
      singularValues_proj_mul_eq hV_orth Xk]
  calc svdTailSq (Vᵀ * Xk) (s k) = svdTailSq (Q * Xk) (s k) := htail_eq
    _ ≤ ‖Q * Xk - Q * Yk‖ ^ 2 := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
        (Q * Xk) ((Matrix.rank_mul_le_right Q Yk).trans hYk_rank)
    _ = PaperLib.Matrix.frobNorm (Q * (Xk - Yk)) ^ 2 := by
        rw [← Matrix.mul_sub, PaperLib.Matrix.frobNorm_eq_frobenius_norm]
    _ ≤ PaperLib.Matrix.frobNorm (Xk - Yk) ^ 2 := frobNorm_proj_mul_le hV_orth (Xk - Yk)
    _ = ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 := by
        rw [← unfolding_sub, sq_norm_tensorEuclideanEquiv_eq_frobNorm_sq_unfolding]
    _ ≤ ε ^ 2 / ((d : ℝ) - 1) := hdist_sq
/-- Unfolding rank corollary of `sectorTTTruncTolRank_le_of_dist_le`. -/
theorem ttRankVec_sectorTTTruncTol_le_of_dist_le (w : Fin n → ℕ) {ε : ℝ}
    {s : Fin (d - 1) → ℕ} {X Y : (Fin d → Fin n) → ℝ}
    (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) (k : Fin (d - 1)) :
    ttRankVec (sectorTTTruncTol w ε X) k ≤ s k :=
  (ttRankVec_eval_le _ k).trans (sectorTTTruncTolRank_le_of_dist_le w hY hdist k)
/-- Maximum TT-rank optimality for `sectorTTTruncTol`. -/
theorem maxTTRank_sectorTTTruncTol_le_of_dist_le (w : Fin n → ℕ) {ε : ℝ}
    {X Y : (Fin d → Fin n) → ℝ}
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) :
    maxTTRank (sectorTTTruncTol w ε X) ≤ maxTTRank Y :=
  maxTTRank_le_iff.mpr fun k ↦
    ttRankVec_sectorTTTruncTol_le_of_dist_le w (fun j ↦ ttRankVec_le_maxTTRank Y j) hdist k
end QuantumSector

/-! ### 3. Rank-Prescribed TT-SVD Truncation (`ttTruncRanksTT`, `ttTruncRanks`) -/
section RankPrescribed
variable {d n : ℕ}
/-- Bond-rank profile produced by `TensorTrain.ttTruncRanksTT`. -/
noncomputable abbrev ttTruncRanksRank (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    Fin (d + 1) → ℕ := sectorTTTruncRanksRank 0 s X
/-- **Sequential rank-prescribed TT-SVD tensor train** `ttTruncRanksTT s X`. -/
noncomputable def ttTruncRanksTT (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    TTDecomposition d (fun _ ↦ n) (ttTruncRanksRank s X) ℝ := sectorTTTruncRanksTT 0 s X
/-- Definitional expansion of `TensorTrain.ttTruncRanksTT`. -/
theorem ttTruncRanksTT_def (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    ttTruncRanksTT s X = sectorTTTruncRanksTT 0 s X := by rfl
/-- **Rank-prescribed TT-SVD truncation** `ttTruncRanks s X := (ttTruncRanksTT s X).eval`. -/
noncomputable def ttTruncRanks (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    (Fin d → Fin n) → ℝ := (ttTruncRanksTT s X).eval
/-- Definitional expansion of `TensorTrain.ttTruncRanks`. -/
theorem ttTruncRanks_def (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    ttTruncRanks s X = (ttTruncRanksTT s X).eval := by rfl
@[simp, grind =] theorem ttTruncRanks_apply (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ)
    (α : Fin d → Fin n) : ttTruncRanks s X α = (ttTruncRanksTT s X).eval α := by rfl
/-- `ttTruncRanksTT s X` is unconditionally left-orthogonal. -/
theorem isLeftOrthogonal_ttTruncRanksTT (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    (ttTruncRanksTT s X).IsLeftOrthogonal := isLeftOrthogonal_sectorTTTruncRanksTT 0 s X
/-- Every interior bond rank of `ttTruncRanksTT s X` is at most `s k`. -/
theorem ttTruncRanksRank_le (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttTruncRanksRank s X ⟨k.val + 1, by omega⟩ ≤ s k := sectorTTTruncRanksRank_le 0 s X k
/-- Every interior unfolding rank of `ttTruncRanks s X` is at most `s k`. -/
theorem ttRankVec_ttTruncRanks_le (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ)
    (k : Fin (d - 1)) :
    ttRankVec (ttTruncRanks s X) k ≤ s k := ttRankVec_sectorTTTruncRanks_le 0 s X k
/-- **Global unfolding singular-value tail bound** for `ttTruncRanks s X` (`1 ≤ d`). -/
theorem sq_norm_sub_ttTruncRanks_le_sum_singularValues (hd : 1 ≤ d) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n (X - ttTruncRanks s X)‖ ^ 2 ≤
      ∑ k : Fin (d - 1),
        ∑ j : {j : Fin (min (n ^ (k.val + 1)) (n ^ (d - (k.val + 1)))) // s k ≤ (j.val : ℕ)},
          ((Matrix.toEuclideanLin (unfolding (k.val + 1) (by omega) X)).singularValues j.val) ^ 2 :=
  sq_norm_sub_sectorTTTruncRanks_le_sum_singularValues hd s (inQuantumSector_zero_weights X)
/-- **Euclidean `√(d - 1)` quasi-optimality of TT-SVD**. -/
theorem norm_sub_ttTruncRanks_le (hd : 1 ≤ d) {s : Fin (d - 1) → ℕ}
    {X Y : (Fin d → Fin n) → ℝ} (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k) :
    ‖tensorEuclideanEquiv d n (X - ttTruncRanks s X)‖ ≤
      Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ :=
  norm_sub_sectorTTTruncRanks_le hd (inQuantumSector_zero_weights X) hY
/-- **Exact reconstruction**: if `1 ≤ d` and `∀ k, ttRankVec X k ≤ s k`, `ttTruncRanks s X = X`. -/
theorem ttTruncRanks_eq_self_of_ttRankVec_le (hd : 1 ≤ d) {s : Fin (d - 1) → ℕ}
    {X : (Fin d → Fin n) → ℝ} (hX : ∀ k : Fin (d - 1), ttRankVec X k ≤ s k) :
    ttTruncRanks s X = X := by
  have hle := norm_sub_ttTruncRanks_le hd (X := X) hX
  rw [sub_self, map_zero, norm_zero, mul_zero] at hle
  exact (sub_eq_zero.mp ((tensorEuclideanEquiv d n).map_eq_zero_iff.mp
    (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))))).symm
/-- **Left-orthogonal TT realization of bounded TT ranks** (`1 ≤ d`). -/
theorem exists_leftOrthogonal_eval_eq_of_ttRankVec_le (hd : 1 ≤ d) {s : Fin (d - 1) → ℕ}
    {X : (Fin d → Fin n) → ℝ} (hX : ∀ k : Fin (d - 1), ttRankVec X k ≤ s k) :
    ∃ (r : Fin (d + 1) → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last d)))
      (T : TTDecomposition d (fun _ ↦ n) r ℝ),
      r 0 = 1 ∧ r (Fin.last d) = 1 ∧ T.IsLeftOrthogonal ∧
        (∀ k : Fin (d - 1), r ⟨k.val + 1, by omega⟩ ≤ s k) ∧ T.eval = X :=
  ⟨ttTruncRanksRank s X, inferInstance, inferInstance, ttTruncRanksTT s X,
    sectorTTTruncRanksRank_zero 0 s X, sectorTTTruncRanksRank_last 0 s X,
    isLeftOrthogonal_ttTruncRanksTT s X, ttTruncRanksRank_le s X,
    ttTruncRanks_eq_self_of_ttRankVec_le hd hX⟩
/-- **Exact left-orthogonal TT realization** with interior bond ranks `ttRankVec X` (`1 ≤ d`). -/
theorem exists_leftOrthogonal_eval_eq_and_rank_eq (hd : 1 ≤ d) (X : (Fin d → Fin n) → ℝ) :
    ∃ (r : Fin (d + 1) → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last d)))
      (T : TTDecomposition d (fun _ ↦ n) r ℝ),
      r 0 = 1 ∧ r (Fin.last d) = 1 ∧ T.IsLeftOrthogonal ∧
        (∀ k : Fin (d - 1), r ⟨k.val + 1, by omega⟩ = ttRankVec X k) ∧ T.eval = X := by
  obtain ⟨r, _, _, T, hr0, hrd, horth, hle, heval⟩ :=
    exists_leftOrthogonal_eval_eq_of_ttRankVec_le hd (s := ttRankVec X) (fun _ ↦ le_rfl)
  exact ⟨r, inferInstance, inferInstance, T, hr0, hrd, horth,
    fun k ↦ le_antisymm (hle k) (heval ▸ ttRankVec_eval_le T k), heval⟩
/-- **Operator-weighted energy-norm quasi-optimality of TT-SVD**. -/
theorem sqrt_inner_sub_ttTruncRanks_le (hd : 1 ≤ d) {s : Fin (d - 1) → ℕ}
    {X Y : (Fin d → Fin n) → ℝ} (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d → Fin n)}
    {c_low c_high : ℝ} (hclow : 0 < c_low) (hchigh : 0 ≤ c_high)
    (hlow : ∀ z, c_low * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hhigh : ∀ z, ⟪A z, z⟫_ℝ ≤ c_high * ‖z‖ ^ 2) :
    Real.sqrt ⟪A (tensorEuclideanEquiv d n (X - ttTruncRanks s X)),
        tensorEuclideanEquiv d n (X - ttTruncRanks s X)⟫_ℝ ≤
      Real.sqrt (c_high / c_low) * Real.sqrt (d - 1 : ℝ) *
        Real.sqrt ⟪A (tensorEuclideanEquiv d n (X - Y)),
          tensorEuclideanEquiv d n (X - Y)⟫_ℝ :=
  sqrt_inner_sub_sectorTTTruncRanks_le hd (inQuantumSector_zero_weights X) hY hclow hchigh
    hlow hhigh
end RankPrescribed

/-! ### 4. Tolerance-Prescribed Adaptive TT-SVD Truncation (`ttTruncTolTT`, `ttTruncTol`) -/
section TolerancePrescribed
variable {d n : ℕ}
/-- Bond-rank profile produced by `TensorTrain.ttTruncTolTT`. -/
noncomputable abbrev ttTruncTolRank (ε : ℝ) (X : (Fin d → Fin n) → ℝ) : Fin (d + 1) → ℕ :=
  sectorTTTruncTolRank 0 ε X
/-- **Tolerance-prescribed adaptive TT-SVD tensor train** `ttTruncTolTT ε X`. -/
noncomputable def ttTruncTolTT (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    TTDecomposition d (fun _ ↦ n) (ttTruncTolRank ε X) ℝ := sectorTTTruncTolTT 0 ε X
/-- Definitional expansion of `TensorTrain.ttTruncTolTT`. -/
theorem ttTruncTolTT_def (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    ttTruncTolTT ε X = sectorTTTruncTolTT 0 ε X := by rfl
/-- **Tolerance-prescribed adaptive TT-SVD truncation** `(ttTruncTolTT ε X).eval`. -/
noncomputable def ttTruncTol (ε : ℝ) (X : (Fin d → Fin n) → ℝ) : (Fin d → Fin n) → ℝ :=
  (ttTruncTolTT ε X).eval
/-- Definitional expansion of `TensorTrain.ttTruncTol`. -/
theorem ttTruncTol_def (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    ttTruncTol ε X = (ttTruncTolTT ε X).eval := by rfl
@[simp, grind =] theorem ttTruncTol_apply (ε : ℝ) (X : (Fin d → Fin n) → ℝ) (α : Fin d → Fin n) :
    ttTruncTol ε X α = (ttTruncTolTT ε X).eval α := by rfl
/-- `ttTruncTolTT ε X` is unconditionally left-orthogonal. -/
theorem isLeftOrthogonal_ttTruncTolTT (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    (ttTruncTolTT ε X).IsLeftOrthogonal := isLeftOrthogonal_sectorTTTruncTolTT 0 ε X
/-- **Prescribed Euclidean accuracy**: `‖tensorEuclideanEquiv d n (X - ttTruncTol ε X)‖ ≤ ε`. -/
theorem norm_sub_ttTruncTol_le (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n (X - ttTruncTol ε X)‖ ≤ ε :=
  norm_sub_sectorTTTruncTol_le hd hε (inQuantumSector_zero_weights X)
/-- **Simultaneous bond-rank optimality of adaptive TT-SVD**. -/
theorem ttTruncTolRank_le_of_dist_le {ε : ℝ} {s : Fin (d - 1) → ℕ}
    {X Y : (Fin d → Fin n) → ℝ} (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) (k : Fin (d - 1)) :
    ttTruncTolRank ε X ⟨k.val + 1, by omega⟩ ≤ s k :=
  sectorTTTruncTolRank_le_of_dist_le 0 hY hdist k
/-- **Simultaneous unfolding-rank optimality of adaptive TT-SVD**. -/
theorem ttRankVec_ttTruncTol_le_of_dist_le {ε : ℝ} {s : Fin (d - 1) → ℕ}
    {X Y : (Fin d → Fin n) → ℝ} (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) (k : Fin (d - 1)) :
    ttRankVec (ttTruncTol ε X) k ≤ s k := ttRankVec_sectorTTTruncTol_le_of_dist_le 0 hY hdist k
/-- **Maximum TT-rank optimality of adaptive TT-SVD**. -/
theorem maxTTRank_ttTruncTol_le_of_dist_le {ε : ℝ} {X Y : (Fin d → Fin n) → ℝ}
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) :
    maxTTRank (ttTruncTol ε X) ≤ maxTTRank Y := maxTTRank_sectorTTTruncTol_le_of_dist_le 0 hdist
end TolerancePrescribed

/-! ### 5. Concrete `d = 3, n = 2` Compression and Single-Particle W-State Witnesses -/
section Witnesses
private lemma rank_eq_two_of_submatrix {m q : Type*} [Finite q] {A : Matrix m q ℝ}
    (hle : A.rank ≤ 2) (rIdx : Fin 2 → m) (cIdx : Fin 2 → q)
    (hdet : (A.submatrix rIdx cIdx).det ≠ 0) : A.rank = 2 :=
  le_antisymm hle <| calc
    2 = Fintype.card (Fin 2) := rfl
    _ = (A.submatrix rIdx cIdx).rank := (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ A.rank := Matrix.rank_submatrix_le _ _ _
private lemma finSplit3_1 (r : Fin 1 → Fin 2) (c : Fin 2 → Fin 2) :
    (finSplitEquiv 3 1 (by decide)).symm (r, c) = ![r 0, c 0, c 1] := by
  funext q; fin_cases q <;> rfl
private lemma finSplit3_2 (r : Fin 2 → Fin 2) (c : Fin 1 → Fin 2) :
    (finSplitEquiv 3 2 (by decide)).symm (r, c) = ![r 0, r 1, c 0] := by
  funext q; fin_cases q <;> rfl
private lemma sum_finThree_finTwo (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ α : Fin 3 → Fin 2, f α) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
  let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    { toFun := fun ⟨a, b, c⟩ ↦ ![a, b, c], invFun := fun α ↦ (α 0, α 1, α 2),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun α ↦ funext fun q ↦ by fin_cases q <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun a _ ↦
    Fintype.sum_prod_type (fun bc : Fin 2 × Fin 2 ↦ f ![a, bc.1, bc.2])
/-- Weighted three-qubit GHZ tensor `4 • |000⟩ + 3 • |111⟩` on `(Fin 3 → Fin 2) → ℝ`. -/
@[expose] def ghzWeighted3 (α : Fin 3 → Fin 2) : ℝ :=
  if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then 4
  else if α 0 = 1 ∧ α 1 = 1 ∧ α 2 = 1 then 3 else 0
/-- Exact interior TT unfolding rank vector `![2, 2]` of `ghzWeighted3`. -/
theorem ttRankVec_ghzWeighted3 : ttRankVec ghzWeighted3 = ![2, 2] := by
  ext k; rw [ttRankVec_apply_eq_rank_unfolding]; fin_cases k
  · refine rank_eq_two_of_submatrix ((Matrix.rank_le_card_height _).trans (by simp))
      (fun i _ ↦ i) (fun j _ ↦ j) ?_
    have hsub : (unfolding 1 (by decide) ghzWeighted3).submatrix (fun i _ ↦ i) (fun j _ ↦ j) =
        Matrix.diagonal ![4, 3] := by
      ext i j; simp only [Matrix.submatrix_apply, unfolding_apply, finSplit3_1]
      fin_cases i <;> fin_cases j <;> simp [ghzWeighted3]
    rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  · refine rank_eq_two_of_submatrix ((Matrix.rank_le_card_width _).trans (by simp))
      (fun i _ ↦ i) (fun j _ ↦ j) ?_
    have hsub : (unfolding 2 (by decide) ghzWeighted3).submatrix (fun i _ ↦ i) (fun j _ ↦ j) =
        Matrix.diagonal ![4, 3] := by
      ext i j; simp only [Matrix.submatrix_apply, unfolding_apply, finSplit3_2]
      fin_cases i <;> fin_cases j <;> simp [ghzWeighted3]
    rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
/-- `ghzWeighted3` has maximum TT rank `2`. -/
theorem maxTTRank_ghzWeighted3 : maxTTRank ghzWeighted3 = 2 := by
  rw [maxTTRank_def, ttRankVec_ghzWeighted3]; decide
/-- Truncating `ghzWeighted3` to bond ranks `(1, 1)` yields a tensor of `maxTTRank ≤ 1`. -/
theorem maxTTRank_ttTruncRanks_one_ghzWeighted3_le :
    maxTTRank (ttTruncRanks (fun _ ↦ 1) ghzWeighted3) ≤ 1 :=
  maxTTRank_le_iff.mpr (ttRankVec_ttTruncRanks_le (fun _ ↦ 1) ghzWeighted3)
/-- Truncating `ghzWeighted3` to bond ranks `(1, 1)` gives nontrivial error in `[3, 3 * √2]`. -/
theorem norm_sub_ttTruncRanks_one_ghzWeighted3_bounds :
    3 ≤ ‖tensorEuclideanEquiv 3 2 (ghzWeighted3 - ttTruncRanks (fun _ ↦ 1) ghzWeighted3)‖ ∧
      ‖tensorEuclideanEquiv 3 2 (ghzWeighted3 - ttTruncRanks (fun _ ↦ 1) ghzWeighted3)‖ ≤
        3 * Real.sqrt 2 := by
  let Ystar := ttTruncRanks (fun _ ↦ 1) ghzWeighted3
  refine ⟨?_, ?_⟩
  · let B : Matrix (Fin 2) (Fin 2) ℝ :=
      (unfolding 1 (by decide) Ystar).submatrix (fun i _ ↦ i) (fun j _ ↦ j)
    have hYstar0 : (unfolding 1 (by decide) Ystar).rank ≤ 1 :=
      (ttRankVec_apply_eq_rank_unfolding Ystar 0).symm ▸ ttRankVec_ttTruncRanks_le _ _ 0
    have hB_rank : B.rank ≤ 1 := (Matrix.rank_submatrix_le _ _ _).trans hYstar0
    have hdet : B.det = 0 := by
      by_contra hne; have hr := Matrix.rank_of_det_ne_zero hne; simp at hr; omega
    rw [Matrix.det_fin_two] at hdet
    simp only [B, Matrix.submatrix_apply, unfolding_apply, finSplit3_1] at hdet
    have hsq : (3 : ℝ) ^ 2 ≤ ‖tensorEuclideanEquiv 3 2 (ghzWeighted3 - Ystar)‖ ^ 2 := by
      rw [norm_tensorEuclideanEquiv, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
        sum_finThree_finTwo]; simp only [Fin.sum_univ_two, Pi.sub_apply, ghzWeighted3]; norm_num
      rcases le_or_gt (Ystar ![1, 1, 1]) 0 with hy | hy
      · nlinarith [sq_nonneg (4 - Ystar ![0, 0, 0]), sq_nonneg (Ystar ![0, 0, 1]),
          sq_nonneg (Ystar ![0, 1, 0]), sq_nonneg (Ystar ![0, 1, 1]), sq_nonneg (Ystar ![1, 0, 0]),
          sq_nonneg (Ystar ![1, 0, 1]), sq_nonneg (Ystar ![1, 1, 0])]
      · nlinarith [sq_nonneg (Ystar ![0, 0, 0] + Ystar ![1, 1, 1] - 4),
          sq_nonneg (Ystar ![0, 1, 1] - Ystar ![1, 0, 0]), hdet, sq_nonneg (Ystar ![0, 0, 1]),
          sq_nonneg (Ystar ![0, 1, 0]), sq_nonneg (Ystar ![1, 0, 1]), sq_nonneg (Ystar ![1, 1, 0])]
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
  · let u : Fin 3 → Fin 2 → ℝ := fun q x ↦
      if q = 0 then (if x = 0 then 4 else 0) else (if x = 0 then 1 else 0)
    let Y₀ : (Fin 3 → Fin 2) → ℝ := Matrix.outerProd u
    have hY₀_rank : ∀ k : Fin 2, ttRankVec Y₀ k ≤ 1 := fun k ↦ by
      rw [ttRankVec_apply_eq_rank_unfolding]; dsimp [Y₀]; rw [unfolding_outerProd]
      exact Matrix.rank_vecMulVec_le _ _
    have hnorm_Y₀ : ‖tensorEuclideanEquiv 3 2 (ghzWeighted3 - Y₀)‖ = 3 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [norm_tensorEuclideanEquiv, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
        sum_finThree_finTwo]
      simp [Fin.sum_univ_two, Fin.prod_univ_three, ghzWeighted3, Y₀, u, Matrix.outerProd_apply]
      norm_num
    have hq := norm_sub_ttTruncRanks_le (by decide : 1 ≤ 3) hY₀_rank (X := ghzWeighted3)
    rw [hnorm_Y₀] at hq; exact hq.trans_eq (by norm_num; ring)
/-- Three-qubit single-excitation **W-state** `|100⟩ + |010⟩ + |001⟩` on `(Fin 3 → Fin 2) → ℝ`. -/
@[expose] def wState3 (α : Fin 3 → Fin 2) : ℝ := if (∑ q : Fin 3, (α q).val) = 1 then 1 else 0
/-- `wState3` belongs to the `N = 1` single-particle sector under `w x = x.1`. -/
theorem inQuantumSector_wState3 : InQuantumSector (fun x : Fin 2 ↦ x.val) 1 wState3 :=
  fun α hne ↦ by simp [wState3, hne]
/-- `wState3` has Euclidean norm `√3`. -/
theorem norm_wState3 : ‖tensorEuclideanEquiv 3 2 wState3‖ = Real.sqrt 3 := by
  rw [norm_tensorEuclideanEquiv, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def,
    sum_finThree_finTwo]; congr 1; simp [Fin.sum_univ_two, Fin.sum_univ_three, wState3]; norm_num
/-- Exact interior TT unfolding rank vector `![2, 2]` of `wState3`. -/
theorem ttRankVec_wState3 : ttRankVec wState3 = ![2, 2] := by
  ext k; rw [ttRankVec_apply_eq_rank_unfolding]; fin_cases k
  · let rIdx : Fin 2 → (Fin 1 → Fin 2) := fun i _ ↦ if i = 0 then 1 else 0
    let cIdx : Fin 2 → (Fin 2 → Fin 2) := fun j q ↦ if j = 0 then 0 else if q = 0 then 1 else 0
    refine rank_eq_two_of_submatrix ((Matrix.rank_le_card_height _).trans (by simp)) rIdx cIdx ?_
    have hsub : (unfolding 1 (by decide) wState3).submatrix rIdx cIdx = 1 := by
      ext i j; simp only [Matrix.submatrix_apply, unfolding_apply, finSplit3_1]
      fin_cases i <;> fin_cases j <;> simp [rIdx, cIdx, wState3, Fin.sum_univ_three]
    rw [hsub, Matrix.det_one]; exact one_ne_zero
  · let rIdx : Fin 2 → (Fin 2 → Fin 2) := fun i q ↦ if i = 0 then 0 else if q = 0 then 1 else 0
    let cIdx : Fin 2 → (Fin 1 → Fin 2) := fun j _ ↦ if j = 0 then 1 else 0
    refine rank_eq_two_of_submatrix ((Matrix.rank_le_card_width _).trans (by simp)) rIdx cIdx ?_
    have hsub : (unfolding 2 (by decide) wState3).submatrix rIdx cIdx = 1 := by
      ext i j; simp only [Matrix.submatrix_apply, unfolding_apply, finSplit3_2]
      fin_cases i <;> fin_cases j <;> simp [rIdx, cIdx, wState3, Fin.sum_univ_three]
    rw [hsub, Matrix.det_one]; exact one_ne_zero
/-- Sharpness witness: `wState3` lies in the `N = 1` sector yet has `maxTTRank wState3 = 2 > 1`. -/
theorem maxTTRank_wState3 : maxTTRank wState3 = 2 := by
  rw [maxTTRank_def, ttRankVec_wState3]; decide
/-- Sector-preserving rank-`(1, 1)` truncation of `wState3` stays inside the `N = 1` sector, has
`maxTTRank ≤ 1`, and achieves strictly positive error bounded above by `2`. -/
theorem sectorTTTruncRanks_one_wState3_spec :
    let Z := sectorTTTruncRanks (fun x : Fin 2 ↦ x.val) (fun _ ↦ 1) wState3
    InQuantumSector (fun x : Fin 2 ↦ x.val) 1 Z ∧ maxTTRank Z ≤ 1 ∧
      0 < ‖tensorEuclideanEquiv 3 2 (wState3 - Z)‖ ∧
      ‖tensorEuclideanEquiv 3 2 (wState3 - Z)‖ ≤ 2 := by
  intro Z
  have hsec :=
    inQuantumSector_sectorTTTruncRanks (by decide : 1 ≤ 3) (fun _ ↦ 1) inQuantumSector_wState3
  have hrank : maxTTRank Z ≤ 1 := maxTTRank_le_iff.mpr
    (ttRankVec_sectorTTTruncRanks_le (fun x : Fin 2 ↦ x.val) (fun _ ↦ 1) wState3)
  have hpos : 0 < ‖tensorEuclideanEquiv 3 2 (wState3 - Z)‖ := norm_pos_iff.mpr fun hzero ↦ by
    have heq : wState3 = Z := sub_eq_zero.mp ((tensorEuclideanEquiv 3 2).map_eq_zero_iff.mp hzero)
    rw [← heq, maxTTRank_wState3] at hrank; omega
  let u : Fin 3 → Fin 2 → ℝ := fun q x ↦
    if q = 0 then (if x = 1 then 1 else 0) else (if x = 0 then 1 else 0)
  let Y₁ : (Fin 3 → Fin 2) → ℝ := Matrix.outerProd u
  have hY₁_rank : ∀ k : Fin 2, ttRankVec Y₁ k ≤ 1 := fun k ↦ by
    rw [ttRankVec_apply_eq_rank_unfolding]; dsimp [Y₁]; rw [unfolding_outerProd]
    exact Matrix.rank_vecMulVec_le _ _
  have hnorm_Y₁ : ‖tensorEuclideanEquiv 3 2 (wState3 - Y₁)‖ = Real.sqrt 2 := by
    rw [norm_tensorEuclideanEquiv, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def,
      sum_finThree_finTwo]
    congr 1; simp [Fin.sum_univ_two, Fin.sum_univ_three, Fin.prod_univ_three, wState3, Y₁, u,
      Matrix.outerProd_apply]; norm_num
  have hle : ‖tensorEuclideanEquiv 3 2 (wState3 - Z)‖ ≤ 2 := by
    have hq := norm_sub_sectorTTTruncRanks_le (by decide : 1 ≤ 3) inQuantumSector_wState3 hY₁_rank
    rw [hnorm_Y₁, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] at hq
    exact hq.trans_eq (Real.mul_self_sqrt (by norm_num))
  exact ⟨hsec, hrank, hpos, hle⟩
end Witnesses
end TensorTrain
