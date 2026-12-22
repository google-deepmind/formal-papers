module

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Real Euclidean Tensors, Multilinear Contractions, and Sequential/Mode Matricizations

Canonical real-tensor API on
`PaperLib.RealTensor d n := EuclideanSpace ℝ ((j : Fin d) → Fin (n j))` for arbitrary order
`d : ℕ` and mode dimensions `n : Fin d → ℕ`: rank-1 outer products (backed by `Matrix.outerProd`
and `Matrix.tensorEuclideanEquiv`), multilinear contraction, sequential suffix unfoldings and
recursive prefix contractions, penultimate contractions, and mode-`r` matricizations with
spectral-norm upper bounds.

## Main declarations

* `PaperLib.RealTensor`: `abbrev` for `EuclideanSpace ℝ ((j : Fin d) → Fin (n j))`.
* `PaperLib.RealTensor.outerProd`, `PaperLib.RealTensor.eval`: rank-1 outer product and
  multilinear contraction, with norm, inner-product, multilinearity, continuity,
  residual-expansion, and scaling laws.
* `PaperLib.RealTensor.SuffixIdx`, `PaperLib.RealTensor.suffixEquivSplit`,
  `PaperLib.RealTensor.fullEquivSuffixZero`, `PaperLib.RealTensor.suffixLastEquiv`,
  `PaperLib.RealTensor.suffixPenultimateColEquiv`: suffix multi-indices and canonical reindexing
  equivalences.
* `PaperLib.RealTensor.unfoldSuffixVec`, `PaperLib.RealTensor.unfoldFirst`,
  `PaperLib.RealTensor.suffixKron`, `PaperLib.RealTensor.contractPrefixVec`,
  `PaperLib.RealTensor.contractPrefixMat`, `PaperLib.RealTensor.unfoldPenultimate`,
  `PaperLib.RealTensor.lastContractVec`: sequential matricizations, recursive prefix contractions,
  and first-mode spectral bound `PaperLib.RealTensor.abs_eval_le_singularValues_unfoldFirst`.
* `PaperLib.RealTensor.ModeRestIdx`, `PaperLib.RealTensor.modeEquivSplit`,
  `PaperLib.RealTensor.modeUnfold`, `PaperLib.RealTensor.modeRestKron`: mode-`r` matricization
  and spectral bound `PaperLib.RealTensor.abs_eval_le_singularValues_modeUnfold`.
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib

/-- A real order-`d` tensor with mode dimensions `n : Fin d → ℕ`, modeled canonically as
`EuclideanSpace ℝ ((j : Fin d) → Fin (n j))`. -/
abbrev RealTensor (d : ℕ) (n : Fin d → ℕ) :=
  EuclideanSpace ℝ ((j : Fin d) → Fin (n j))

namespace RealTensor

private theorem fin_val_eq_of_idx_eq {α : Type*} {m : α → ℕ} {a b : α}
    (f : (x : α) → Fin (m x)) (h : a = b) : (f a : ℕ) = f b := by subst h; rfl

private theorem vec_apply_eq_of_idx_val {d : ℕ} {n : Fin d → ℕ}
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) {a b : Fin d} {ia : Fin (n a)}
    {ib : Fin (n b)} (hab : a = b) (hi : (ia : ℕ) = ib) : x a ia = x b ib := by
  subst hab; exact congrArg (x a) (Fin.ext hi)

/-- Shared Euclidean norm formula for any Pi-indexed Kronecker product of Euclidean vectors. -/
private theorem norm_piKron_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (v : (j : ι) → EuclideanSpace ℝ (Fin (m j))) :
    ‖(WithLp.toLp 2 (fun I : (j : ι) → Fin (m j) ↦ ∏ j, v j (I j)) :
      EuclideanSpace ℝ ((j : ι) → Fin (m j)))‖ = ∏ j, ‖v j‖ := by
  change ‖_root_.Matrix.tensorEuclideanEquiv (_root_.Matrix.outerProd fun j ↦ (v j).ofLp)‖ = _
  rw [_root_.Matrix.norm_tensorEuclideanEquiv, _root_.Matrix.frobeniusNorm_outerProd]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]

/-- Shared spectral-norm upper bound for a unit-vector bilinear contraction `⟪u, M v⟫_ℝ`. -/
private theorem abs_inner_le_singularValues_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix α β ℝ) {u : EuclideanSpace ℝ α} {v : EuclideanSpace ℝ β}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪u, M.toEuclideanLin v⟫_ℝ| ≤ M.toEuclideanLin.singularValues 0 := by
  rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  calc |⟪u, M.toEuclideanLin v⟫_ℝ| ≤ ‖u‖ * ‖M.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖ * ‖v‖) := by
        gcongr; exact (LinearMap.toContinuousLinearMap M.toEuclideanLin).le_opNorm _
    _ = ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖ := by rw [hu, hv, one_mul, mul_one]

section OuterAndEval
variable {d : ℕ} {n : Fin d → ℕ}

/-- The rank-1 outer product `x₀ ⊗ ⋯ ⊗ x_{d-1}` in `RealTensor d n`, backed by
`Matrix.tensorEuclideanEquiv` and `Matrix.outerProd`. -/
@[expose] def outerProd (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) : RealTensor d n :=
  _root_.Matrix.tensorEuclideanEquiv (_root_.Matrix.outerProd fun j ↦ (x j).ofLp)

/-- Evaluates the `I`-th entry of `outerProd x`. -/
@[simp, grind =]
theorem outerProd_apply (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)))
    (I : (j : Fin d) → Fin (n j)) : outerProd x I = ∏ j : Fin d, x j (I j) := rfl

/-- The inner product of two rank-1 outer products factors as `∏ j, ⟪x j, y j⟫_ℝ`. -/
theorem inner_outerProd (x y : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    ⟪outerProd x, outerProd y⟫_ℝ = ∏ j : Fin d, ⟪x j, y j⟫_ℝ := by
  rw [outerProd, outerProd, _root_.Matrix.inner_tensorEuclideanEquiv,
    _root_.Matrix.frobeniusInner_outerProd]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- The Euclidean norm of `outerProd x` equals `∏ j, ‖x j‖`. -/
theorem norm_outerProd (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    ‖outerProd x‖ = ∏ j : Fin d, ‖x j‖ := norm_piKron_aux x

/-- The outer product of unit vectors has unit Euclidean norm. -/
theorem norm_outerProd_eq_one {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))}
    (hx : ∀ j, ‖x j‖ = 1) : ‖outerProd x‖ = 1 := by
  rw [norm_outerProd]; exact Finset.prod_eq_one fun j _ ↦ hx j

/-- Continuity of the rank-1 outer product map. -/
@[fun_prop]
theorem continuous_outerProd : Continuous (outerProd (d := d) (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun I ↦
    continuous_finsetProd Finset.univ fun j _ ↦
      (PiLp.continuous_apply 2 _ (I j)).comp (continuous_apply j)

/-- Multilinear evaluation `⟪𝒜, x₀ ⊗ ⋯ ⊗ x_{d-1}⟫_ℝ` of `𝒜 : RealTensor d n` at `x`. -/
@[expose] noncomputable def eval (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) : ℝ := ⟪𝒜, outerProd x⟫_ℝ

/-- Definitional formula for `PaperLib.RealTensor.eval`. -/
theorem eval_def (𝒜 : RealTensor d n) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval 𝒜 x = ⟪𝒜, outerProd x⟫_ℝ := rfl

/-- Explicit coordinate sum formula for multilinear evaluation. -/
theorem eval_eq_sum (𝒜 : RealTensor d n) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval 𝒜 x = ∑ I : (j : Fin d) → Fin (n j), 𝒜 I * ∏ j : Fin d, x j (I j) := by
  rw [eval_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun I _ ↦ by simp [outerProd_apply, mul_comm]

/-- Evaluating the zero tensor yields zero. -/
@[simp] theorem eval_zero_left (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval (0 : RealTensor d n) x = 0 := by simp [eval_def]

/-- Multilinear evaluation is additive in the tensor argument. -/
theorem eval_add_left (𝒜 ℬ : RealTensor d n) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval (𝒜 + ℬ) x = eval 𝒜 x + eval ℬ x := by simp [eval_def, inner_add_left]

/-- Multilinear evaluation is homogeneous in the tensor argument. -/
theorem eval_smul_left (c : ℝ) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval (c • 𝒜) x = c * eval 𝒜 x := by simp [eval_def, inner_smul_left]

/-- Evaluating a rank-1 tensor `outerProd y` at `x` yields `∏ j, ⟪y j, x j⟫_ℝ`. -/
theorem eval_outerProd (y x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval (outerProd y) x = ∏ j : Fin d, ⟪y j, x j⟫_ℝ := inner_outerProd y x

/-- Cauchy–Schwarz bound `|eval 𝒜 x| ≤ ‖𝒜‖ * ∏ j, ‖x j‖`. -/
theorem abs_eval_le_norm_mul_prod_norm (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    |eval 𝒜 x| ≤ ‖𝒜‖ * ∏ j : Fin d, ‖x j‖ := by
  rw [eval_def, ← norm_outerProd x]; exact abs_real_inner_le_norm 𝒜 (outerProd x)

/-- On tuples of unit vectors, `|eval 𝒜 x| ≤ ‖𝒜‖`. -/
theorem abs_eval_le_norm (𝒜 : RealTensor d n)
    {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (hx : ∀ j, ‖x j‖ = 1) :
    |eval 𝒜 x| ≤ ‖𝒜‖ := by
  simpa [Finset.prod_eq_one fun j _ ↦ hx j] using abs_eval_le_norm_mul_prod_norm 𝒜 x

private theorem ofLp_update (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (r : Fin d)
    (w : EuclideanSpace ℝ (Fin (n r))) :
    (fun j ↦ (Function.update x r w j).ofLp) =
      Function.update (fun j ↦ (x j).ofLp) r w.ofLp := by
  funext j
  by_cases h : j = r
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Additivity of `outerProd` in a single updated mode `r`. -/
theorem outerProd_update_add (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (r : Fin d)
    (u v : EuclideanSpace ℝ (Fin (n r))) :
    outerProd (Function.update x r (u + v)) =
      outerProd (Function.update x r u) + outerProd (Function.update x r v) := by
  simp only [outerProd, ofLp_update]
  have huv : (u + v).ofLp = u.ofLp + v.ofLp := rfl
  rw [huv, _root_.Matrix.outerProd_update_add, map_add]

/-- Scalar homogeneity of `outerProd` in a single updated mode `r`. -/
theorem outerProd_update_smul (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (r : Fin d)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin (n r))) :
    outerProd (Function.update x r (c • u)) = c • outerProd (Function.update x r u) := by
  simp only [outerProd, ofLp_update]
  have hcu : (c • u).ofLp = c • u.ofLp := rfl
  rw [hcu, _root_.Matrix.outerProd_update_smul, map_smul]

/-- Additivity of `eval 𝒜` in a single updated mode `r`. -/
theorem eval_update_add (𝒜 : RealTensor d n) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)))
    (r : Fin d) (u v : EuclideanSpace ℝ (Fin (n r))) :
    eval 𝒜 (Function.update x r (u + v)) =
      eval 𝒜 (Function.update x r u) + eval 𝒜 (Function.update x r v) := by
  rw [eval_def, outerProd_update_add, inner_add_right, eval_def, eval_def]

/-- Scalar homogeneity of `eval 𝒜` in a single updated mode `r`. -/
theorem eval_update_smul (𝒜 : RealTensor d n) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)))
    (r : Fin d) (c : ℝ) (u : EuclideanSpace ℝ (Fin (n r))) :
    eval 𝒜 (Function.update x r (c • u)) = c * eval 𝒜 (Function.update x r u) := by
  rw [eval_def, outerProd_update_smul, inner_smul_right, eval_def]

/-- Negation in a single updated mode `r` negates `eval 𝒜`. -/
theorem eval_update_neg (𝒜 : RealTensor d n) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)))
    (r : Fin d) (u : EuclideanSpace ℝ (Fin (n r))) :
    eval 𝒜 (Function.update x r (-u)) = -eval 𝒜 (Function.update x r u) := by
  simpa using eval_update_smul 𝒜 x r (-1) u

/-- Joint continuity of multilinear evaluation `(𝒜, x) ↦ eval 𝒜 x`. -/
@[fun_prop]
theorem continuous_eval :
    Continuous (fun p : RealTensor d n × ((j : Fin d) → EuclideanSpace ℝ (Fin (n j))) ↦
      eval p.1 p.2) :=
  Continuous.inner continuous_fst (continuous_outerProd.comp continuous_snd)

/-- Squared residual expansion for rank-1 approximation on unit factors:
`‖lam • outerProd x - 𝒜‖ ^ 2 = lam ^ 2 - 2 * lam * eval 𝒜 x + ‖𝒜‖ ^ 2`. -/
theorem norm_sub_smul_outerProd_sq (𝒜 : RealTensor d n)
    {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (hx : ∀ j, ‖x j‖ = 1) (lam : ℝ) :
    ‖lam • outerProd x - 𝒜‖ ^ 2 = lam ^ 2 - 2 * lam * eval 𝒜 x + ‖𝒜‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_outerProd_eq_one hx, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_comm, ← eval_def]
  ring

/-- Rescaling a tensor by `‖WithLp.ofLp 𝒜‖⁻¹` scales `eval` by the same factor. -/
theorem eval_smul_inv_pi_norm (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval ((‖WithLp.ofLp 𝒜‖⁻¹ : ℝ) • 𝒜) x = ‖WithLp.ofLp 𝒜‖⁻¹ * eval 𝒜 x :=
  eval_smul_left ‖WithLp.ofLp 𝒜‖⁻¹ 𝒜 x

end OuterAndEval

section SuffixUnfolding
variable {d : ℕ} {n : Fin d → ℕ}

/-- Multi-index type for suffix modes `k, k + 1, …, d - 1`. -/
abbrev SuffixIdx (n : Fin d → ℕ) (k : ℕ) :=
  (j : Fin (d - k)) → Fin (n ⟨k + j.val, by omega⟩)

/-- Canonical equivalence splitting `SuffixIdx n k` (`k < d`) into head `Fin (n ⟨k, hk⟩)` and
tail `SuffixIdx n (k + 1)`. -/
@[expose] def suffixEquivSplit (n : Fin d → ℕ) (k : ℕ) (hk : k < d) :
    SuffixIdx n k ≃ Fin (n ⟨k, hk⟩) × SuffixIdx n (k + 1) where
  toFun I :=
    (I ⟨0, by omega⟩, fun j ↦ Fin.cast (by congr 1; ext; dsimp; omega) (I ⟨j.val + 1, by omega⟩))
  invFun p j :=
    if h0 : j.val = 0 then Fin.cast (by congr 1; ext; dsimp; omega) p.1
    else Fin.cast (by congr 1; ext; dsimp; omega) (p.2 ⟨j.val - 1, by omega⟩)
  left_inv I := by
    funext j; by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast]
      exact fin_val_eq_of_idx_eq I (Fin.ext h0.symm)
    · simp only [h0, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
      exact fin_val_eq_of_idx_eq I (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨i, J⟩; apply Prod.ext
    · apply Fin.ext; simp only [↓reduceDIte, Fin.val_cast]
    · funext j; apply Fin.ext
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Fin.val_cast]
      exact fin_val_eq_of_idx_eq J (Fin.ext (Nat.add_sub_cancel j.val 1))

/-- Forward first-component formula for `suffixEquivSplit`. -/
@[simp] theorem suffixEquivSplit_fst (k : ℕ) (hk : k < d) (I : SuffixIdx n k) :
    (suffixEquivSplit n k hk I).1 = I ⟨0, by omega⟩ := rfl

/-- Inverse head-index formula for `suffixEquivSplit`. -/
@[simp] theorem suffixEquivSplit_symm_zero (k : ℕ) (hk : k < d) (i : Fin (n ⟨k, hk⟩))
    (J : SuffixIdx n (k + 1)) : (suffixEquivSplit n k hk).symm (i, J) ⟨0, by omega⟩ = i := by
  apply Fin.ext; simp [suffixEquivSplit]

/-- Inverse tail-index formula for `suffixEquivSplit`. -/
@[simp] theorem suffixEquivSplit_symm_succ (k : ℕ) (hk : k < d) (i : Fin (n ⟨k, hk⟩))
    (J : SuffixIdx n (k + 1)) (j : Fin (d - (k + 1))) :
    ((suffixEquivSplit n k hk).symm (i, J) ⟨j.val + 1, by omega⟩ : ℕ) = J j := by
  simp [suffixEquivSplit]

/-- Canonical equivalence identifying full multi-indices `(j : Fin d) → Fin (n j)` with
`SuffixIdx n 0`. -/
@[expose] def fullEquivSuffixZero (n : Fin d → ℕ) :
    ((j : Fin d) → Fin (n j)) ≃ SuffixIdx n 0 where
  toFun I j := Fin.cast (by congr 1; ext; dsimp; omega) (I ⟨j.val, by omega⟩)
  invFun I j := Fin.cast (by congr 1; ext; dsimp; omega) (I ⟨j.val, by omega⟩)
  left_inv I := by funext j; apply Fin.ext; simp
  right_inv I := by funext j; apply Fin.ext; simp

/-- Forward coordinate formula for `fullEquivSuffixZero`. -/
@[simp] theorem fullEquivSuffixZero_apply_val (I : (j : Fin d) → Fin (n j)) (j : Fin (d - 0)) :
    ((fullEquivSuffixZero n I j) : ℕ) = I ⟨j.val, by omega⟩ := rfl

/-- Inverse coordinate formula for `fullEquivSuffixZero`. -/
@[simp] theorem fullEquivSuffixZero_symm_apply_val (I : SuffixIdx n 0) (j : Fin d) :
    (((fullEquivSuffixZero n).symm I j) : ℕ) = I ⟨j.val, by omega⟩ := rfl

/-- Canonical equivalence identifying `SuffixIdx n (d - 1)` with `Fin (n ⟨d - 1, hd⟩)`. -/
def suffixLastEquiv (n : Fin d → ℕ) (hd : 0 < d) :
    SuffixIdx n (d - 1) ≃ Fin (n ⟨d - 1, by omega⟩) where
  toFun I := I ⟨0, by omega⟩
  invFun i j := Fin.cast (by congr 1; ext; dsimp; omega) i
  left_inv I := by
    funext j; apply Fin.ext; rw [Fin.val_cast]
    exact fin_val_eq_of_idx_eq I (Fin.ext (by dsimp; omega))
  right_inv i := by apply Fin.ext; simp

/-- Forward coordinate formula for `suffixLastEquiv`. -/
@[simp] theorem suffixLastEquiv_apply_val (hd : 0 < d) (I : SuffixIdx n (d - 1)) :
    ((suffixLastEquiv n hd I) : ℕ) = I ⟨0, by omega⟩ := by simp [suffixLastEquiv]

/-- Inverse coordinate formula for `suffixLastEquiv`. -/
@[simp] theorem suffixLastEquiv_symm_apply_val (hd : 0 < d) (i : Fin (n ⟨d - 1, by omega⟩))
    (j : Fin (d - (d - 1))) : (((suffixLastEquiv n hd).symm i j) : ℕ) = i := by
  simp [suffixLastEquiv]

/-- Matricization of a suffix vector `v : EuclideanSpace ℝ (SuffixIdx n k)`. -/
@[expose] def unfoldSuffixVec (k : ℕ) (hk : k < d) (v : EuclideanSpace ℝ (SuffixIdx n k)) :
    Matrix (Fin (n ⟨k, hk⟩)) (SuffixIdx n (k + 1)) ℝ :=
  Matrix.of fun i J ↦ v ((suffixEquivSplit n k hk).symm (i, J))

/-- Evaluates entry `(i, J)` of `unfoldSuffixVec k hk v`. -/
@[simp, grind =]
theorem unfoldSuffixVec_apply (k : ℕ) (hk : k < d) (v : EuclideanSpace ℝ (SuffixIdx n k))
    (i : Fin (n ⟨k, hk⟩)) (J : SuffixIdx n (k + 1)) :
    unfoldSuffixVec k hk v i J = v ((suffixEquivSplit n k hk).symm (i, J)) := rfl

/-- The squared Frobenius sum of `unfoldSuffixVec k hk v` equals `‖v‖ ^ 2`. -/
theorem sum_sq_unfoldSuffixVec (k : ℕ) (hk : k < d) (v : EuclideanSpace ℝ (SuffixIdx n k)) :
    ∑ i : Fin (n ⟨k, hk⟩), ∑ J : SuffixIdx n (k + 1), (unfoldSuffixVec k hk v i J) ^ 2 =
      ‖v‖ ^ 2 := by
  rw [← Fintype.sum_prod_type', EuclideanSpace.norm_sq_eq]
  simpa [unfoldSuffixVec_apply, Real.norm_eq_abs, sq_abs] using
    (Fintype.sum_equiv (suffixEquivSplit n k hk).symm
      (fun p : Fin (n ⟨k, hk⟩) × SuffixIdx n (k + 1) ↦ (v ((suffixEquivSplit n k hk).symm p)) ^ 2)
      (fun I : SuffixIdx n k ↦ (v I) ^ 2) fun _ ↦ rfl)

/-- `unfoldSuffixVec k hk v` vanishes if and only if `v = 0`. -/
@[simp] theorem unfoldSuffixVec_eq_zero_iff (k : ℕ) (hk : k < d)
    (v : EuclideanSpace ℝ (SuffixIdx n k)) : unfoldSuffixVec k hk v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext _ _; simp [unfoldSuffixVec_apply]⟩
  ext I
  have hp := congr_fun (congr_fun h (suffixEquivSplit n k hk I).1) (suffixEquivSplit n k hk I).2
  rwa [unfoldSuffixVec_apply, Prod.mk.eta, Equiv.symm_apply_apply] at hp

/-- First-mode sequential unfolding `𝒜_{(0)}` of `𝒜 : RealTensor d n` (`0 < d`). -/
@[expose] def unfoldFirst (hd : 0 < d) (𝒜 : RealTensor d n) :
    Matrix (Fin (n ⟨0, hd⟩)) (SuffixIdx n 1) ℝ :=
  unfoldSuffixVec 0 hd (WithLp.toLp 2 (fun I : SuffixIdx n 0 ↦ 𝒜 ((fullEquivSuffixZero n).symm I)))

/-- Evaluates entry `(i, J)` of `unfoldFirst hd 𝒜`. -/
@[simp, grind =]
theorem unfoldFirst_apply (hd : 0 < d) (𝒜 : RealTensor d n) (i : Fin (n ⟨0, hd⟩))
    (J : SuffixIdx n 1) :
    unfoldFirst hd 𝒜 i J =
      𝒜 ((fullEquivSuffixZero n).symm ((suffixEquivSplit n 0 hd).symm (i, J))) := rfl

/-- The squared Frobenius sum of `unfoldFirst hd 𝒜` equals `‖𝒜‖ ^ 2`. -/
theorem sum_sq_unfoldFirst (hd : 0 < d) (𝒜 : RealTensor d n) :
    ∑ i : Fin (n ⟨0, hd⟩), ∑ J : SuffixIdx n 1, (unfoldFirst hd 𝒜 i J) ^ 2 = ‖𝒜‖ ^ 2 := by
  let v₀ : EuclideanSpace ℝ (SuffixIdx n 0) :=
    WithLp.toLp 2 (fun I : SuffixIdx n 0 ↦ 𝒜 ((fullEquivSuffixZero n).symm I))
  have hv₀ : ‖v₀‖ ^ 2 = ‖𝒜‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [v₀, Real.norm_eq_abs, sq_abs] using
      (Fintype.sum_equiv (fullEquivSuffixZero n).symm
        (fun I : SuffixIdx n 0 ↦ (𝒜 ((fullEquivSuffixZero n).symm I)) ^ 2)
        (fun I : (j : Fin d) → Fin (n j) ↦ (𝒜 I) ^ 2) fun _ ↦ rfl)
  exact (sum_sq_unfoldSuffixVec 0 hd v₀).trans hv₀

/-- `unfoldFirst hd 𝒜` vanishes if and only if `𝒜 = 0`. -/
@[simp] theorem unfoldFirst_eq_zero_iff (hd : 0 < d) (𝒜 : RealTensor d n) :
    unfoldFirst hd 𝒜 = 0 ↔ 𝒜 = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext _ _; simp [unfoldFirst_apply]⟩
  have hv : (WithLp.toLp 2 (fun I : SuffixIdx n 0 ↦ 𝒜 ((fullEquivSuffixZero n).symm I)) :
      EuclideanSpace ℝ (SuffixIdx n 0)) = 0 := (unfoldSuffixVec_eq_zero_iff 0 hd _).mp h
  ext I; simpa using congr_fun (congr_arg WithLp.ofLp hv) (fullEquivSuffixZero n I)

/-- The suffix Kronecker product `x_k ⊗ ⋯ ⊗ x_{d-1}` in `EuclideanSpace ℝ (SuffixIdx n k)`. -/
@[expose] def suffixKron (k : ℕ) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    EuclideanSpace ℝ (SuffixIdx n k) :=
  WithLp.toLp 2 (fun I : SuffixIdx n k ↦ ∏ j : Fin (d - k), x ⟨k + j.val, by omega⟩ (I j))

/-- Evaluates the `I`-th coordinate of `suffixKron k x`. -/
@[simp, grind =]
theorem suffixKron_apply (k : ℕ) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)))
    (I : SuffixIdx n k) :
    suffixKron k x I = ∏ j : Fin (d - k), x ⟨k + j.val, by omega⟩ (I j) := rfl

/-- Product splitting of `suffixKron k x` across `suffixEquivSplit n k hk`. -/
theorem suffixKron_split (k : ℕ) (hk : k < d) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)))
    (i : Fin (n ⟨k, hk⟩)) (J : SuffixIdx n (k + 1)) :
    suffixKron k x ((suffixEquivSplit n k hk).symm (i, J)) =
      x ⟨k, hk⟩ i * suffixKron (k + 1) x J := by
  rw [suffixKron_apply, suffixKron_apply]
  let e : Fin (d - (k + 1) + 1) ≃ Fin (d - k) := finCongr (by omega)
  rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine vec_apply_eq_of_idx_val x (Fin.ext (by simp [e])) ?_
    rw [fin_val_eq_of_idx_eq _ (show e 0 = ⟨0, by omega⟩ from Fin.ext (by simp [e])),
      suffixEquivSplit_symm_zero]
  · refine Finset.prod_congr rfl fun j _ ↦ vec_apply_eq_of_idx_val x (Fin.ext (by simp [e]; omega))
      ?_
    rw [fin_val_eq_of_idx_eq _ (show e j.succ = ⟨j.val + 1, by omega⟩ from Fin.ext (by simp [e])),
      suffixEquivSplit_symm_succ]

/-- The Euclidean norm of `suffixKron k x` equals `∏ j : Fin (d - k), ‖x ⟨k + j.1, _⟩‖`. -/
theorem norm_suffixKron (k : ℕ) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    ‖suffixKron k x‖ = ∏ j : Fin (d - k), ‖x ⟨k + j.val, by omega⟩‖ :=
  norm_piKron_aux (fun j : Fin (d - k) ↦ x ⟨k + j.val, by omega⟩)

/-- Transpose contraction identity for `unfoldSuffixVec`. -/
theorem inner_unfoldSuffixVec_transpose (k : ℕ) (hk : k < d)
    (v : EuclideanSpace ℝ (SuffixIdx n k)) (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    ⟪(unfoldSuffixVec k hk v)ᵀ.toEuclideanLin (x ⟨k, hk⟩), suffixKron (k + 1) x⟫_ℝ =
      ⟪v, suffixKron k x⟫_ℝ := by
  have hsum :
      ⟪(unfoldSuffixVec k hk v)ᵀ.toEuclideanLin (x ⟨k, hk⟩), suffixKron (k + 1) x⟫_ℝ =
        ∑ i : Fin (n ⟨k, hk⟩), ∑ J : SuffixIdx n (k + 1),
          v ((suffixEquivSplit n k hk).symm (i, J)) * (x ⟨k, hk⟩ i * suffixKron (k + 1) x J) := by
    rw [PiLp.inner_apply]
    have hcoord (J : SuffixIdx n (k + 1)) :
        ((unfoldSuffixVec k hk v)ᵀ.toEuclideanLin (x ⟨k, hk⟩)) J =
          ∑ i : Fin (n ⟨k, hk⟩), v ((suffixEquivSplit n k hk).symm (i, J)) * x ⟨k, hk⟩ i := by
      change ((unfoldSuffixVec k hk v)ᵀ *ᵥ WithLp.ofLp (x ⟨k, hk⟩)) J = _
      simp [Matrix.mulVec, dotProduct, unfoldSuffixVec_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, hcoord, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
  rw [hsum, ← Fintype.sum_prod_type', PiLp.inner_apply]
  simpa [RCLike.inner_apply, conj_trivial] using Fintype.sum_equiv (suffixEquivSplit n k hk).symm
    (fun p : Fin (n ⟨k, hk⟩) × SuffixIdx n (k + 1) ↦
      v ((suffixEquivSplit n k hk).symm p) * (x ⟨k, hk⟩ p.1 * suffixKron (k + 1) x p.2))
    (fun I : SuffixIdx n k ↦ suffixKron k x I * v I)
    fun p ↦ by rw [← suffixKron_split k hk x p.1 p.2, mul_comm]

/-- Direct contraction identity for `unfoldSuffixVec`. -/
theorem inner_unfoldSuffixVec (k : ℕ) (hk : k < d) (v : EuclideanSpace ℝ (SuffixIdx n k))
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    ⟪x ⟨k, hk⟩, (unfoldSuffixVec k hk v).toEuclideanLin (suffixKron (k + 1) x)⟫_ℝ =
      ⟪v, suffixKron k x⟫_ℝ := by
  have hconj : (unfoldSuffixVec k hk v)ᵀ = (unfoldSuffixVec k hk v)ᴴ := by
    ext J i; simp [Matrix.conjTranspose_apply]
  have hadj : ⟪x ⟨k, hk⟩, (unfoldSuffixVec k hk v).toEuclideanLin (suffixKron (k + 1) x)⟫_ℝ =
      ⟪(unfoldSuffixVec k hk v)ᵀ.toEuclideanLin (x ⟨k, hk⟩), suffixKron (k + 1) x⟫_ℝ := by
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  exact hadj.trans (inner_unfoldSuffixVec_transpose k hk v x)

/-- Recursive prefix contraction of `𝒜 : RealTensor d n` along `x₀, …, x_{k-1}`. -/
@[expose] noncomputable def contractPrefixVec (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    (k : ℕ) → k ≤ d → EuclideanSpace ℝ (SuffixIdx n k)
  | 0, _ => WithLp.toLp 2 (fun I : SuffixIdx n 0 ↦ 𝒜 ((fullEquivSuffixZero n).symm I))
  | k + 1, hk =>
      (unfoldSuffixVec k (Nat.lt_of_succ_le hk)
        (contractPrefixVec 𝒜 x k (Nat.le_of_succ_le hk)))ᵀ.toEuclideanLin
          (x ⟨k, Nat.lt_of_succ_le hk⟩)

/-- Base case (`k = 0`) of `contractPrefixVec`. -/
@[simp] theorem contractPrefixVec_zero (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    contractPrefixVec 𝒜 x 0 (Nat.zero_le d) =
      WithLp.toLp 2 (fun I : SuffixIdx n 0 ↦ 𝒜 ((fullEquivSuffixZero n).symm I)) := rfl

/-- Step formula (`k + 1`) of `contractPrefixVec`. -/
@[simp] theorem contractPrefixVec_succ (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (k : ℕ) (hk : k + 1 ≤ d) :
    contractPrefixVec 𝒜 x (k + 1) hk =
      (unfoldSuffixVec k (Nat.lt_of_succ_le hk)
        (contractPrefixVec 𝒜 x k (Nat.le_of_succ_le hk)))ᵀ.toEuclideanLin
          (x ⟨k, Nat.lt_of_succ_le hk⟩) := rfl

/-- Sequential unfolding matrix after contracting the first `k < d` modes of `𝒜` with `x`. -/
@[expose] noncomputable def contractPrefixMat (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (k : ℕ) (hk : k < d) :
    Matrix (Fin (n ⟨k, hk⟩)) (SuffixIdx n (k + 1)) ℝ :=
  unfoldSuffixVec k hk (contractPrefixVec 𝒜 x k hk.le)

/-- Definitional formula for `contractPrefixMat`. -/
theorem contractPrefixMat_def (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (k : ℕ) (hk : k < d) :
    contractPrefixMat 𝒜 x k hk = unfoldSuffixVec k hk (contractPrefixVec 𝒜 x k hk.le) := rfl

/-- At `k = 0`, `contractPrefixMat` coincides with `unfoldFirst`. -/
@[simp] theorem contractPrefixMat_zero (hd : 0 < d) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    contractPrefixMat 𝒜 x 0 hd = unfoldFirst hd 𝒜 := rfl

/-- For every `k ≤ d`, `eval 𝒜 x = ⟪contractPrefixVec 𝒜 x k hk, suffixKron k x⟫_ℝ`. -/
theorem eval_eq_inner_contractPrefixVec (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    ∀ (k : ℕ) (hk : k ≤ d), eval 𝒜 x = ⟪contractPrefixVec 𝒜 x k hk, suffixKron k x⟫_ℝ
  | 0, _ => by
      rw [eval_def, contractPrefixVec_zero, PiLp.inner_apply, PiLp.inner_apply]; symm
      simpa [RCLike.inner_apply, conj_trivial] using
        Fintype.sum_equiv (fullEquivSuffixZero n).symm
          (fun I : SuffixIdx n 0 ↦ suffixKron 0 x I * 𝒜 ((fullEquivSuffixZero n).symm I))
          (fun I : (j : Fin d) → Fin (n j) ↦ outerProd x I * 𝒜 I) fun I ↦ by
            congr 1; rw [suffixKron_apply, outerProd_apply]
            let e : Fin d ≃ Fin (d - 0) := finCongr (Nat.sub_zero d).symm
            rw [← Equiv.prod_comp e.symm]
            refine Finset.prod_congr rfl fun j _ ↦
              vec_apply_eq_of_idx_val x (Fin.ext (by simp [e])) ?_
            rw [fullEquivSuffixZero_symm_apply_val]
            exact fin_val_eq_of_idx_eq I (Fin.ext (by simp [e]))
  | k + 1, hk => by
      rw [contractPrefixVec_succ, inner_unfoldSuffixVec_transpose k (Nat.lt_of_succ_le hk)
        (contractPrefixVec 𝒜 x k (Nat.le_of_succ_le hk)) x]
      exact eval_eq_inner_contractPrefixVec 𝒜 x k (Nat.le_of_succ_le hk)

/-- Equivalence identifying `SuffixIdx n (d - 2 + 1)` with `Fin (n ⟨d - 1, _⟩)` for `2 ≤ d`. -/
def suffixPenultimateColEquiv (n : Fin d → ℕ) (hd : 2 ≤ d) :
    SuffixIdx n (d - 2 + 1) ≃ Fin (n ⟨d - 1, by omega⟩) where
  toFun I := Fin.cast (by congr 1; ext; dsimp; omega) (I ⟨0, by omega⟩)
  invFun i _ := Fin.cast (by congr 1; ext; dsimp; omega) i
  left_inv I := by
    funext j; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
    exact fin_val_eq_of_idx_eq I (Fin.ext (by dsimp; omega))
  right_inv i := by apply Fin.ext; simp

/-- Forward coordinate formula for `suffixPenultimateColEquiv`. -/
@[simp] theorem suffixPenultimateColEquiv_apply_val (hd : 2 ≤ d) (I : SuffixIdx n (d - 2 + 1)) :
    ((suffixPenultimateColEquiv n hd I) : ℕ) = I ⟨0, by omega⟩ := by
  simp [suffixPenultimateColEquiv]

/-- Penultimate contraction identity for `2 ≤ d` in terms of `contractPrefixMat` at `d - 2`. -/
theorem eval_eq_inner_last_contractPrefixMat (hd : 2 ≤ d) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval 𝒜 x =
      ⟪(contractPrefixMat 𝒜 x (d - 2) (by omega))ᵀ.toEuclideanLin (x ⟨d - 2, by omega⟩),
        WithLp.toLp 2 (fun J : SuffixIdx n (d - 2 + 1) ↦
          x ⟨d - 1, by omega⟩ (suffixPenultimateColEquiv n hd J))⟫_ℝ := by
  have hkron : suffixKron (d - 2 + 1) x = WithLp.toLp 2 (fun J : SuffixIdx n (d - 2 + 1) ↦
      x ⟨d - 1, by omega⟩ (suffixPenultimateColEquiv n hd J)) := by
    ext J; rw [suffixKron_apply]
    let e : Fin 1 ≃ Fin (d - (d - 2 + 1)) := finCongr (by omega)
    rw [← Equiv.prod_comp e, Fin.prod_univ_one]
    refine vec_apply_eq_of_idx_val x (Fin.ext (by simp [e]; omega)) ?_
    rw [fin_val_eq_of_idx_eq J (show e 0 = ⟨0, by omega⟩ from Fin.ext (by simp [e])),
      suffixPenultimateColEquiv_apply_val]
  rw [eval_eq_inner_contractPrefixVec 𝒜 x (d - 2 + 1) (by omega), hkron, contractPrefixVec_succ]
  rfl

/-- Penultimate unfolding matrix of shape `Fin (n ⟨d - 2, _⟩) × Fin (n ⟨d - 1, _⟩)`. -/
@[expose] noncomputable def unfoldPenultimate (hd : 2 ≤ d) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    Matrix (Fin (n ⟨d - 2, by omega⟩)) (Fin (n ⟨d - 1, by omega⟩)) ℝ :=
  Matrix.of fun i j ↦
    contractPrefixMat 𝒜 x (d - 2) (by omega) i ((suffixPenultimateColEquiv n hd).symm j)

/-- Evaluates entry `(i, j)` of `unfoldPenultimate hd 𝒜 x`. -/
@[simp, grind =]
theorem unfoldPenultimate_apply (hd : 2 ≤ d) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (i : Fin (n ⟨d - 2, by omega⟩))
    (j : Fin (n ⟨d - 1, by omega⟩)) :
    unfoldPenultimate hd 𝒜 x i j =
      contractPrefixMat 𝒜 x (d - 2) (by omega) i ((suffixPenultimateColEquiv n hd).symm j) := rfl

/-- The `(d - 1)`-fold prefix contraction in `EuclideanSpace ℝ (Fin (n ⟨d - 1, _⟩))`. -/
noncomputable def lastContractVec (hd : 2 ≤ d) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    EuclideanSpace ℝ (Fin (n ⟨d - 1, by omega⟩)) :=
  (unfoldPenultimate hd 𝒜 x)ᵀ.toEuclideanLin (x ⟨d - 2, by omega⟩)

/-- Evaluates coordinate `j` of `lastContractVec hd 𝒜 x`. -/
theorem lastContractVec_apply (hd : 2 ≤ d) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (j : Fin (n ⟨d - 1, by omega⟩)) :
    lastContractVec hd 𝒜 x j =
      ((contractPrefixMat 𝒜 x (d - 2) (by omega))ᵀ.toEuclideanLin (x ⟨d - 2, by omega⟩))
        ((suffixPenultimateColEquiv n hd).symm j) := by
  change ((unfoldPenultimate hd 𝒜 x)ᵀ *ᵥ WithLp.ofLp (x ⟨d - 2, by omega⟩)) j =
    ((contractPrefixMat 𝒜 x (d - 2) (by omega))ᵀ *ᵥ WithLp.ofLp (x ⟨d - 2, by omega⟩))
      ((suffixPenultimateColEquiv n hd).symm j)
  simp [Matrix.mulVec, dotProduct, unfoldPenultimate_apply]

/-- For `2 ≤ d`, `eval 𝒜 x = ⟪lastContractVec hd 𝒜 x, x ⟨d - 1, _⟩⟫_ℝ`. -/
theorem eval_eq_inner_lastContractVec (hd : 2 ≤ d) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    eval 𝒜 x = ⟪lastContractVec hd 𝒜 x, x ⟨d - 1, by omega⟩⟫_ℝ := by
  rw [eval_eq_inner_last_contractPrefixMat hd 𝒜 x, PiLp.inner_apply, PiLp.inner_apply]
  simpa [RCLike.inner_apply, conj_trivial] using
    Fintype.sum_equiv (suffixPenultimateColEquiv n hd)
      (fun J : SuffixIdx n (d - 2 + 1) ↦ x ⟨d - 1, by omega⟩ (suffixPenultimateColEquiv n hd J) *
        ((contractPrefixMat 𝒜 x (d - 2) (by omega))ᵀ.toEuclideanLin (x ⟨d - 2, by omega⟩)) J)
      (fun j : Fin (n ⟨d - 1, by omega⟩) ↦ x ⟨d - 1, by omega⟩ j * lastContractVec hd 𝒜 x j)
      fun J ↦ by rw [lastContractVec_apply, Equiv.symm_apply_apply]

/-- `lastContractVec hd 𝒜 x` has the same norm as
`(contractPrefixMat 𝒜 x (d - 2) _)ᵀ.toEuclideanLin (x ⟨d - 2, _⟩)`. -/
theorem norm_lastContractVec (hd : 2 ≤ d) (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    ‖lastContractVec hd 𝒜 x‖ =
      ‖(contractPrefixMat 𝒜 x (d - 2) (by omega))ᵀ.toEuclideanLin (x ⟨d - 2, by omega⟩)‖ := by
  have hsq : ‖lastContractVec hd 𝒜 x‖ ^ 2 =
      ‖(contractPrefixMat 𝒜 x (d - 2) (by omega))ᵀ.toEuclideanLin (x ⟨d - 2, by omega⟩)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [lastContractVec_apply, Real.norm_eq_abs, sq_abs] using
      Fintype.sum_equiv (suffixPenultimateColEquiv n hd).symm
        (fun j : Fin (n ⟨d - 1, by omega⟩) ↦
          (((contractPrefixMat 𝒜 x (d - 2) (by omega))ᵀ.toEuclideanLin (x ⟨d - 2, by omega⟩))
            ((suffixPenultimateColEquiv n hd).symm j)) ^ 2)
        (fun J : SuffixIdx n (d - 2 + 1) ↦
          (((contractPrefixMat 𝒜 x (d - 2) (by omega))ᵀ.toEuclideanLin (x ⟨d - 2, by omega⟩)) J) ^
            2) fun _ ↦ rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For unit vectors `x` and `0 < d`, `|eval 𝒜 x|` is at most `σ₀(unfoldFirst hd 𝒜)`. -/
theorem abs_eval_le_singularValues_unfoldFirst (hd : 0 < d) (𝒜 : RealTensor d n)
    {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (hx : ∀ j, ‖x j‖ = 1) :
    |eval 𝒜 x| ≤ (unfoldFirst hd 𝒜).toEuclideanLin.singularValues 0 := by
  have heval : eval 𝒜 x = ⟪x ⟨0, hd⟩, (unfoldFirst hd 𝒜).toEuclideanLin (suffixKron 1 x)⟫_ℝ := by
    rw [eval_eq_inner_contractPrefixVec 𝒜 x 0 (Nat.zero_le d),
      ← inner_unfoldSuffixVec 0 hd (contractPrefixVec 𝒜 x 0 (Nat.zero_le d)) x]; rfl
  rw [heval]
  exact abs_inner_le_singularValues_zero (unfoldFirst hd 𝒜) (hx ⟨0, hd⟩)
    (by rw [norm_suffixKron]; exact Finset.prod_eq_one fun j _ ↦ hx _)

end SuffixUnfolding

section ModeUnfolding
variable {d : ℕ} {n : Fin d → ℕ}

/-- Complementary multi-index type indexing all modes `j ≠ r`. -/
abbrev ModeRestIdx (n : Fin d → ℕ) (r : Fin d) :=
  (j : {j : Fin d // j ≠ r}) → Fin (n j.val)

/-- Canonical equivalence splitting a full multi-index into mode `r` and `ModeRestIdx n r`. -/
@[expose] def modeEquivSplit (n : Fin d → ℕ) (r : Fin d) :
    ((j : Fin d) → Fin (n j)) ≃ Fin (n r) × ModeRestIdx n r where
  toFun I := (I r, fun j ↦ I j.val)
  invFun p j := if h : j = r then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv I := by
    funext j; by_cases h : j = r
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨i, J⟩; apply Prod.ext
    · simp
    · funext j; simp [j.property]

/-- Mode-`r` matricization `𝒜_{(r)}` of `𝒜 : RealTensor d n`. -/
@[expose] def modeUnfold (𝒜 : RealTensor d n) (r : Fin d) :
    Matrix (Fin (n r)) (ModeRestIdx n r) ℝ :=
  Matrix.of fun i J ↦ 𝒜 ((modeEquivSplit n r).symm (i, J))

/-- Evaluates entry `(i, J)` of `modeUnfold 𝒜 r`. -/
@[simp, grind =]
theorem modeUnfold_apply (𝒜 : RealTensor d n) (r : Fin d) (i : Fin (n r)) (J : ModeRestIdx n r) :
    modeUnfold 𝒜 r i J = 𝒜 ((modeEquivSplit n r).symm (i, J)) := rfl

/-- Complementary-mode Kronecker product `⨂_{j ≠ r} x_j`. -/
@[expose] def modeRestKron (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (r : Fin d) :
    EuclideanSpace ℝ (ModeRestIdx n r) :=
  WithLp.toLp 2 (fun J : ModeRestIdx n r ↦ ∏ j : {j : Fin d // j ≠ r}, x j.val (J j))

/-- Evaluates coordinate `J` of `modeRestKron x r`. -/
@[simp, grind =]
theorem modeRestKron_apply (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (r : Fin d)
    (J : ModeRestIdx n r) :
    modeRestKron x r J = ∏ j : {j : Fin d // j ≠ r}, x j.val (J j) := rfl

/-- The squared Frobenius sum of `modeUnfold 𝒜 r` equals `‖𝒜‖ ^ 2`. -/
theorem sum_sq_modeUnfold (𝒜 : RealTensor d n) (r : Fin d) :
    ∑ i : Fin (n r), ∑ J : ModeRestIdx n r, (modeUnfold 𝒜 r i J) ^ 2 = ‖𝒜‖ ^ 2 := by
  rw [← Fintype.sum_prod_type', EuclideanSpace.norm_sq_eq]
  simpa [modeUnfold_apply, Real.norm_eq_abs, sq_abs] using
    Fintype.sum_equiv (modeEquivSplit n r).symm
      (fun p : Fin (n r) × ModeRestIdx n r ↦ (𝒜 ((modeEquivSplit n r).symm p)) ^ 2)
      (fun I : (j : Fin d) → Fin (n j) ↦ (𝒜 I) ^ 2) fun _ ↦ rfl

/-- The Euclidean norm of `modeRestKron x r` equals `∏ j : {j : Fin d // j ≠ r}, ‖x j.1‖`. -/
theorem norm_modeRestKron (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (r : Fin d) :
    ‖modeRestKron x r‖ = ∏ j : {j : Fin d // j ≠ r}, ‖x j.val‖ :=
  norm_piKron_aux (fun j : {j : Fin d // j ≠ r} ↦ x j.val)

/-- Product splitting of `outerProd x` across `modeEquivSplit n r`. -/
theorem outerProd_modeSplit (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (r : Fin d)
    (i : Fin (n r)) (J : ModeRestIdx n r) :
    outerProd x ((modeEquivSplit n r).symm (i, J)) = x r i * modeRestKron x r J := by
  rw [outerProd_apply, modeRestKron_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  refine congrArg₂ (· * ·) (by simp [modeEquivSplit]) ?_
  rw [← Finset.prod_attach (Finset.univ.erase r)]
  exact Finset.prod_equiv
    { toFun := fun j ↦ ⟨j.val, Finset.ne_of_mem_erase j.property⟩
      invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ by simp) fun j _ ↦ by simp [modeEquivSplit, Finset.ne_of_mem_erase j.property]

/-- Multilinear evaluation factors through mode-`r` matricization:
`eval 𝒜 x = ⟪x r, (modeUnfold 𝒜 r).toEuclideanLin (modeRestKron x r)⟫_ℝ`. -/
theorem eval_eq_inner_modeUnfold (𝒜 : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) (r : Fin d) :
    eval 𝒜 x = ⟪x r, (modeUnfold 𝒜 r).toEuclideanLin (modeRestKron x r)⟫_ℝ := by
  have hsum : ⟪x r, (modeUnfold 𝒜 r).toEuclideanLin (modeRestKron x r)⟫_ℝ =
      ∑ i : Fin (n r), ∑ J : ModeRestIdx n r,
        𝒜 ((modeEquivSplit n r).symm (i, J)) * (x r i * modeRestKron x r J) := by
    rw [PiLp.inner_apply]
    have hcoord (i : Fin (n r)) : ((modeUnfold 𝒜 r).toEuclideanLin (modeRestKron x r)) i =
        ∑ J : ModeRestIdx n r, 𝒜 ((modeEquivSplit n r).symm (i, J)) * modeRestKron x r J := by
      change (modeUnfold 𝒜 r *ᵥ WithLp.ofLp (modeRestKron x r)) i = _
      simp [Matrix.mulVec, dotProduct, modeUnfold_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, hcoord, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
  rw [hsum, ← Fintype.sum_prod_type', eval_def, PiLp.inner_apply]; symm
  simpa [RCLike.inner_apply, conj_trivial] using Fintype.sum_equiv (modeEquivSplit n r).symm
    (fun p : Fin (n r) × ModeRestIdx n r ↦
      𝒜 ((modeEquivSplit n r).symm p) * (x r p.1 * modeRestKron x r p.2))
    (fun I : (j : Fin d) → Fin (n j) ↦ outerProd x I * 𝒜 I)
    fun p ↦ by rw [← outerProd_modeSplit x r p.1 p.2, mul_comm]

/-- For unit vectors `x` and any mode `r : Fin d`, `|eval 𝒜 x|` is at most `σ₀(modeUnfold 𝒜 r)`. -/
theorem abs_eval_le_singularValues_modeUnfold (𝒜 : RealTensor d n)
    {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (hx : ∀ j, ‖x j‖ = 1) (r : Fin d) :
    |eval 𝒜 x| ≤ (modeUnfold 𝒜 r).toEuclideanLin.singularValues 0 := by
  rw [eval_eq_inner_modeUnfold 𝒜 x r]
  exact abs_inner_le_singularValues_zero (modeUnfold 𝒜 r) (hx r)
    (by rw [norm_modeRestKron]; exact Finset.prod_eq_one fun j _ ↦ hx j.val)

end ModeUnfolding

section Witnesses

/-- Concrete `2 × 2 × 2` rank-1 tensor `(e₀ + 2 e₁) ⊗ e₁ ⊗ e₀` used as a non-vacuity witness. -/
private noncomputable def orderThreeWitness : RealTensor 3 (fun _ : Fin 3 ↦ 2) :=
  outerProd (d := 3) (n := fun _ ↦ 2) fun j ↦ match j with
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 2]
    | ⟨1, _⟩ => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    | ⟨2, _⟩ => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Entry `(1, 1, 0)` of `orderThreeWitness` equals `2`. -/
private theorem outerProd_orderThreeWitness :
    orderThreeWitness (fun j ↦ match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0) = 2 := by
  simp [orderThreeWitness, outerProd_apply, Fin.prod_univ_three]

/-- Evaluating `orderThreeWitness` on `(e₁, e₁, e₀)` gives `2`. -/
private theorem eval_orderThreeWitness :
    eval orderThreeWitness (fun j ↦ match j with
      | ⟨0, _⟩ => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      | ⟨1, _⟩ => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      | ⟨2, _⟩ => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 2 := by
  rw [orderThreeWitness, eval_outerProd, Fin.prod_univ_three]; simp [PiLp.inner_apply]

/-- Entry `(1, (1, 0))` of `unfoldFirst` on `orderThreeWitness` equals `2`. -/
private theorem unfoldFirst_orderThreeWitness_apply :
    unfoldFirst (by omega : 0 < 3) orderThreeWitness 1
      (fun j ↦ match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0) = 2 := by
  simp [unfoldFirst_apply, orderThreeWitness, outerProd_apply, Fin.prod_univ_three,
    fullEquivSuffixZero, suffixEquivSplit]

/-- Entry `(1, (1, 0))` of `modeUnfold orderThreeWitness 1` equals `2`. -/
private theorem modeUnfold_orderThreeWitness_apply :
    modeUnfold orderThreeWitness (1 : Fin 3) (1 : Fin 2)
      (fun j ↦ if j.val = 0 then (1 : Fin 2) else (0 : Fin 2)) = 2 := by
  simp [modeUnfold_apply, orderThreeWitness, outerProd_apply, Fin.prod_univ_three, modeEquivSplit]

end Witnesses

end RealTensor

end PaperLib
