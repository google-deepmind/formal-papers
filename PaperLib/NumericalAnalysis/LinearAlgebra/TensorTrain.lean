module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct

/-!
# Tensor-Train Decompositions, Core Matricizations, and Matrix CUR Interpolation

Finite tensor-train (TT) decompositions on multiway arrays `((p : Fin d) → Fin (n p)) → R`,
bounded-rank TT representations (`AdmitsTTWithRanks`) and storage counts (`storageCount`),
three-way core matricizations with Kronecker bridges, and matrix CUR (cross-interpolation)
approximations with one-sided cancellation laws. The exact fixed-rank TT unfolding rank predicate
(`HasTTRank`) and fixed-rank TT manifold (`lowRankTTManifold`) live in
`PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank`.

## Main declarations

* `TensorTrain.TTDecomposition`, `TensorTrain.TTDecomposition.slice`,
  `TensorTrain.TTDecomposition.prefixMat`, `TensorTrain.TTDecomposition.suffixMat`,
  `TensorTrain.TTDecomposition.prefixMat_mul_suffixMat`,
  `TensorTrain.TTDecomposition.prefixMat_mul_slice_mul_suffixMat`,
  `TensorTrain.TTDecomposition.eval`, `TensorTrain.TTDecomposition.eval_eq_sum_prefix_slice_suffix`.
* `TensorTrain.TTDecomposition.mapCore`, `TensorTrain.TTDecomposition.eval_mapCore`,
  `TensorTrain.TTDecomposition.ofOuterProd`, `TensorTrain.TTDecomposition.eval_ofOuterProd`,
  `TensorTrain.TTDecomposition.smul`, `TensorTrain.TTDecomposition.eval_smul`,
  `TensorTrain.sumRank`, `TensorTrain.TTDecomposition.add`, `TensorTrain.TTDecomposition.eval_add`,
  `TensorTrain.TTDecomposition.reverse`, `TensorTrain.TTDecomposition.eval_reverse`,
  `TensorTrain.TTDecomposition.reverse_reverse`, `TensorTrain.AdmitsTTWithRanks`,
  `TensorTrain.storageCount`, `TensorTrain.storageCount_le_mul_sq`.
* `TensorTrain.coreLeftMat`, `TensorTrain.coreRightMat`, `TensorTrain.coreLeftMatEquiv`,
  `TensorTrain.coreRightMatEquiv`, `TensorTrain.kronecker_mul_coreLeftMat`,
  `TensorTrain.kronecker_one_mul_coreLeftMat`, `TensorTrain.one_kronecker_mul_coreLeftMat`,
  `TensorTrain.coreLeftMat_mul_transpose_right`, `TensorTrain.coreLeftMat_mul_transpose`,
  `TensorTrain.transpose_coreLeftMat_mul`.
* `Matrix.curCore`, `Matrix.curApprox`, `Matrix.curApprox_submatrix_rows_eq`,
  `Matrix.curApprox_submatrix_cols_eq`, `Matrix.curApprox_submatrix_eq`,
  `Matrix.curApprox_eq_of_factor`, `Matrix.eq_of_mul_eq_mul_of_exists_right_inv`,
  `Matrix.eq_of_mul_eq_mul_of_exists_left_inv`.
* `TensorTrain.exists_admitsTTWithRanks_one_fin_two`,
  `TensorTrain.not_admitsTTWithRanks_one_identity_fin_two`,
  `Matrix.exists_curApprox_eq_fin_two`, `Matrix.exists_curApprox_ne_fin_two`.

## References

* Behzad Ghahremani, Hessam Babaee, *Implicit Tensor-Train Cross Integration of High-Dimensional
  Nonlinear PDEs via Fiber-Dependency Elimination*, arXiv:2607.23814 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace TensorTrain

/-! ### 1. Tensor-train decompositions, slices, and matrix-chain contractions -/

/-- A `d`-mode tensor-train (TT) decomposition with mode dimensions `n : Fin d → ℕ`, bond-rank
profile `r : Fin (d + 1) → ℕ`, and scalar entries in `R`. -/
@[ext]
structure TTDecomposition (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (R : Type*) where
  /-- The `d` three-way tensor-train cores `G_p` of shape `r_p × n_p × r_{p + 1}`. -/
  cores : (p : Fin d) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R

private lemma suffix_induction {d : ℕ} (P : (k : ℕ) → k ≤ d → Prop) (hd : P d le_rfl)
    (hstep : ∀ k (hk : k < d), P (k + 1) hk → P k hk.le) (k : ℕ) (hk : k ≤ d) : P k hk := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd; exact hd
  | succ m ih =>
    have hlt : k < d := by omega
    exact hstep k hlt (ih (k + 1) hlt (by omega))

private lemma cores_congr {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    (T : TTDecomposition d n r R) {q₁ q₂ : Fin d} (hq : q₁ = q₂)
    {a₁ : Fin (r q₁.castSucc)} {a₂ : Fin (r q₂.castSucc)} (ha : a₁.val = a₂.val)
    {s₁ : Fin (n q₁)} {s₂ : Fin (n q₂)} (hs : s₁.val = s₂.val)
    {b₁ : Fin (r q₁.succ)} {b₂ : Fin (r q₂.succ)} (hb : b₁.val = b₂.val) :
    T.cores q₁ a₁ s₁ b₁ = T.cores q₂ a₂ s₂ b₂ := by
  subst hq; rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]

namespace TTDecomposition

section Slice
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

/-- The `r_p × r_{p + 1}` lateral matrix slice `G_p[:, idx, :]` of core `p` at mode index `idx`. -/
def slice (T : TTDecomposition d n r R) (p : Fin d) (idx : Fin (n p)) :
    Matrix (Fin (r ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩)) (Fin (r ⟨p.val +
        1, Nat.succ_lt_succ p.isLt⟩)) R :=
  Matrix.of fun α β ↦ T.cores p α idx β

/-- Definitional expansion of `TensorTrain.TTDecomposition.slice`. -/
theorem slice_def (T : TTDecomposition d n r R) (p : Fin d) (idx : Fin (n p)) :
    T.slice p idx = Matrix.of fun α β ↦ T.cores p α idx β := by rfl

/-- Entrywise evaluation of a tensor-train core slice `T.slice p idx`. -/
@[simp, grind =] theorem slice_apply (T : TTDecomposition d n r R) (p : Fin d) (idx : Fin (n p))
    (α : Fin (r ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩)) (β : Fin (r ⟨p.val +
        1, Nat.succ_lt_succ p.isLt⟩)) :
    T.slice p idx α β = T.cores p α idx β := by rfl

end Slice

section Contractions
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]

/-- Left-prefix matrix chain `G_0[:, i_0, :] * ⋯ * G_{k - 1}[:, i_{k - 1}, :]` for `k ≤ d`. -/
def prefixMat (T : TTDecomposition d n r R) :
    (k : ℕ) → (hk : k ≤ d) → ((p : Fin d) → Fin (n p)) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _ => 1
  | k + 1, hk, i => T.prefixMat k (Nat.le_of_succ_le hk) i * T.slice ⟨k, hk⟩ (i ⟨k, hk⟩)

/-- Base case `k = 0` of `TensorTrain.TTDecomposition.prefixMat`. -/
@[simp, grind =] theorem prefixMat_zero (T : TTDecomposition d n r R) (h₀ : 0 ≤ d)
    (i : (p : Fin d) → Fin (n p)) : T.prefixMat 0 h₀ i = 1 := by rfl

/-- Step equation `k + 1` of `TensorTrain.TTDecomposition.prefixMat`. -/
@[simp, grind =] theorem prefixMat_succ (T : TTDecomposition d n r R) (k : ℕ) (hk : k + 1 ≤ d)
    (i : (p : Fin d) → Fin (n p)) :
    T.prefixMat (k + 1) hk i =
      T.prefixMat k (Nat.le_of_succ_le hk) i * T.slice ⟨k, hk⟩ (i ⟨k, hk⟩) := by rfl

/-- Right-suffix matrix chain `G_k[:, i_k, :] * ⋯ * G_{d - 1}[:, i_{d - 1}, :]` for `k ≤ d`. -/
def suffixMat (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (n p)) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨d, Nat.lt_succ_self d⟩)) R :=
  if hlt : k < d then T.slice ⟨k, hlt⟩ (i ⟨k, hlt⟩) * T.suffixMat (k + 1) hlt i
  else Matrix.of fun α β ↦ if α.val = β.val then 1 else 0
termination_by d - k
decreasing_by omega

/-- Base case `k = d` of `TensorTrain.TTDecomposition.suffixMat`. -/
@[simp, grind =] theorem suffixMat_last (T : TTDecomposition d n r R)
    (i : (p : Fin d) → Fin (n p)) : T.suffixMat d le_rfl i = 1 := by
  rw [suffixMat]; ext α β; simp [Matrix.one_apply, Fin.ext_iff]

/-- Step equation of `TensorTrain.TTDecomposition.suffixMat` for `k < d`. -/
theorem suffixMat_eq_slice_mul (T : TTDecomposition d n r R) (k : ℕ) (hk : k < d)
    (i : (p : Fin d) → Fin (n p)) :
    T.suffixMat k hk.le i = T.slice ⟨k, hk⟩ (i ⟨k, hk⟩) * T.suffixMat (k + 1) hk i := by
  rw [suffixMat]; simp [hk]

/-- Split contraction factorization: `prefixMat k * suffixMat k = prefixMat d`. -/
theorem prefixMat_mul_suffixMat (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (n p)) :
    T.prefixMat k hk i * T.suffixMat k hk i = T.prefixMat d le_rfl i := by
  refine suffix_induction (fun k hk ↦ T.prefixMat k hk i * T.suffixMat k hk i =
      T.prefixMat d le_rfl i) (by rw [suffixMat_last, Matrix.mul_one]) (fun k hlt ih ↦ ?_) k hk
  rw [T.suffixMat_eq_slice_mul k hlt i, ← Matrix.mul_assoc, ← T.prefixMat_succ k hlt i]; exact ih

/-- Single-core split contraction factorization isolating core `p` between prefix and suffix. -/
theorem prefixMat_mul_slice_mul_suffixMat (T : TTDecomposition d n r R) (p : Fin d)
    (i : (q : Fin d) → Fin (n q)) :
    T.prefixMat p.val p.isLt.le i * T.slice p (i p) * T.suffixMat (p.val + 1) p.isLt i =
      T.prefixMat d le_rfl i := by
  rw [← T.prefixMat_succ p.val p.isLt i]; exact T.prefixMat_mul_suffixMat (p.val + 1) p.isLt i

/-- The `k`-th prefix matrix chain depends only on coordinates `q < k`. -/
theorem prefixMat_eq_of_eq_lt (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    {i j : (p : Fin d) → Fin (n p)} (h : ∀ q : Fin d, q.val < k → i q = j q) :
    T.prefixMat k hk i = T.prefixMat k hk j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixMat_succ, prefixMat_succ,
      ih (Nat.le_of_succ_le hk) (fun q hq ↦ h q (Nat.lt_succ_of_lt hq)),
      h ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- The `k`-th suffix matrix chain depends only on coordinates `q ≥ k`. -/
theorem suffixMat_eq_of_eq_ge (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    {i j : (p : Fin d) → Fin (n p)} (h : ∀ q : Fin d, k ≤ q.val → i q = j q) :
    T.suffixMat k hk i = T.suffixMat k hk j := by
  refine suffix_induction (fun k hk ↦ (∀ q : Fin d, k ≤ q.val → i q = j q) →
      T.suffixMat k hk i = T.suffixMat k hk j) (fun _ ↦ by simp) (fun k hlt ih h' ↦ ?_) k hk h
  rw [T.suffixMat_eq_slice_mul k hlt i, T.suffixMat_eq_slice_mul k hlt j, h' ⟨k, hlt⟩ le_rfl,
    ih (fun q hq ↦ h' q (Nat.le_of_succ_le hq))]

/-- Updating a coordinate `p ≥ k` does not change the `k`-th prefix matrix chain. -/
theorem prefixMat_update_of_ge (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    {p : Fin d} (hkp : k ≤ p.val) (i : (q : Fin d) → Fin (n q)) (s : Fin (n p)) :
    T.prefixMat k hk (Function.update i p s) = T.prefixMat k hk i :=
  T.prefixMat_eq_of_eq_lt k hk fun q hq ↦ by
    simp [Function.update, show q ≠ p from fun h ↦ by subst h; omega]

/-- Updating a coordinate `p < k` does not change the `k`-th suffix matrix chain. -/
theorem suffixMat_update_of_lt (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    {p : Fin d} (hpk : p.val < k) (i : (q : Fin d) → Fin (n q)) (s : Fin (n p)) :
    T.suffixMat k hk (Function.update i p s) = T.suffixMat k hk i :=
  T.suffixMat_eq_of_eq_ge k hk fun q hq ↦ by
    simp [Function.update, show q ≠ p from fun h ↦ by subst h; omega]

/-- Canonical evaluation of a tensor-train decomposition `T` at multi-index `i`, extracting the
`(0, 0)` entry of the full prefix matrix chain `T.prefixMat d le_rfl i`. -/
def eval [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
    (i : (p : Fin d) → Fin (n p)) : R :=
  T.prefixMat d le_rfl i ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩

/-- Definitional expansion of `TensorTrain.TTDecomposition.eval`. -/
theorem eval_def [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
    (i : (p : Fin d) → Fin (n p)) :
    T.eval i =
      T.prefixMat d le_rfl i ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Evaluating a tensor-train decomposition via any split `k ≤ d` into prefix and suffix chains. -/
theorem eval_eq_prefixMat_mul_suffixMat [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p)) :
    T.eval i = (T.prefixMat k hk i * T.suffixMat k hk i)
      ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [eval_def, T.prefixMat_mul_suffixMat k hk i]

/-- Double-sum expansion of `T.eval i` isolating core `p` between prefix and suffix vectors. -/
theorem eval_eq_sum_prefix_slice_suffix [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (p : Fin d) (i : (q : Fin d) → Fin (n q)) :
    T.eval i = ∑ α : Fin (r ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩),
      ∑ β : Fin (r ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩),
        T.prefixMat p.val p.isLt.le i ⟨0, NeZero.pos (r 0)⟩ α * T.cores p α (i p) β *
          T.suffixMat (p.val + 1) p.isLt i β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [eval_def, ← T.prefixMat_mul_slice_mul_suffixMat p i]
  simp only [Matrix.mul_apply, slice_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-- First-core expansion of `T.eval i` on `d + 1` modes. -/
theorem eval_eq_first_core {d : ℕ} {n : Fin (d + 1) → ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TTDecomposition (d + 1) n r R) (i : (q : Fin (d + 1)) → Fin (n q)) :
    T.eval i = ∑ β : Fin (r ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩),
      T.cores 0 ⟨0, NeZero.pos (r 0)⟩ (i 0) β *
        T.suffixMat 1 (Nat.succ_le_succ (Nat.zero_le d)) i β
          ⟨0, NeZero.pos (r (Fin.last (d + 1)))⟩ := by
  rw [eval_def, ← T.prefixMat_mul_slice_mul_suffixMat ⟨0, Nat.zero_lt_succ d⟩ i,
    prefixMat_zero, Matrix.one_mul, Matrix.mul_apply]; rfl

/-- Last-core expansion of `T.eval i` on `d + 1` modes. -/
theorem eval_eq_last_core {d : ℕ} {n : Fin (d + 1) → ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TTDecomposition (d + 1) n r R) (i : (q : Fin (d + 1)) → Fin (n q)) :
    T.eval i = ∑ α : Fin (r ⟨d, Nat.lt_succ_of_le (Nat.le_succ d)⟩),
      T.prefixMat d (Nat.le_succ d) i ⟨0, NeZero.pos (r 0)⟩ α *
        T.cores (Fin.last d) α (i (Fin.last d)) ⟨0, NeZero.pos (r (Fin.last (d + 1)))⟩ := by
  rw [eval_def, ← T.prefixMat_mul_slice_mul_suffixMat ⟨d, Nat.lt_succ_self d⟩ i,
    suffixMat_last, Matrix.mul_one, Matrix.mul_apply]; rfl

end Contractions

/-! ### 2. Mode actions, outer products, scaling, direct sums, and reversal -/

section MapCore
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]

/-- Single-mode linear operator action on a tensor-train decomposition, replacing core `p` by the
mode-`p` linear combination `∑ t, A s t * T.cores p α t β`. -/
def mapCore (T : TTDecomposition d n r R) (p : Fin d)
    (A : Matrix (Fin (n p)) (Fin (n p)) R) : TTDecomposition d n r R where
  cores q α s β :=
    if h : q = p then ∑ t : Fin (n p), A (h ▸ s) t * T.cores p (h ▸ α) t (h ▸ β)
    else T.cores q α s β

/-- Slice expansion of `T.mapCore p A` at the active mode `p`. -/
@[simp, grind =] theorem slice_mapCore_same (T : TTDecomposition d n r R) (p : Fin d)
    (A : Matrix (Fin (n p)) (Fin (n p)) R) (s : Fin (n p)) :
    (T.mapCore p A).slice p s = ∑ t : Fin (n p), A s t • T.slice p t := by
  ext α β; simp [mapCore, Matrix.sum_apply]

/-- Slice invariance of `T.mapCore p A` at any inactive mode `q ≠ p`. -/
@[simp, grind =] theorem slice_mapCore_ne (T : TTDecomposition d n r R) {p q : Fin d} (hq : q ≠ p)
    (A : Matrix (Fin (n p)) (Fin (n p)) R) (s : Fin (n q)) :
    (T.mapCore p A).slice q s = T.slice q s := by ext α β; simp [mapCore, hq]

/-- Prefix matrix chains up to `k ≤ p` are invariant under `T.mapCore p A`. -/
theorem prefixMat_mapCore_of_le (T : TTDecomposition d n r R) (p : Fin d)
    (A : Matrix (Fin (n p)) (Fin (n p)) R) (k : ℕ) (hk : k ≤ d) (hkp : k ≤ p.val)
    (i : (q : Fin d) → Fin (n q)) : (T.mapCore p A).prefixMat k hk i = T.prefixMat k hk i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : (⟨k, hk⟩ : Fin d) ≠ p := fun h ↦ by have hv : k = p.val := congr_arg Fin.val h; omega
    rw [prefixMat_succ, prefixMat_succ, ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkp),
      slice_mapCore_ne T hne]

/-- Suffix matrix chains strictly past `p` (`p < k`) are invariant under `T.mapCore p A`. -/
theorem suffixMat_mapCore_of_gt (T : TTDecomposition d n r R) (p : Fin d)
    (A : Matrix (Fin (n p)) (Fin (n p)) R) (k : ℕ) (hk : k ≤ d) (hpk : p.val < k)
    (i : (q : Fin d) → Fin (n q)) : (T.mapCore p A).suffixMat k hk i = T.suffixMat k hk i := by
  refine suffix_induction (fun k hk ↦ p.val < k →
      (T.mapCore p A).suffixMat k hk i = T.suffixMat k hk i)
    (fun _ ↦ by simp) (fun k hlt ih hpk' ↦ ?_) k hk hpk
  have hne : (⟨k, hlt⟩ : Fin d) ≠ p := fun h ↦ by have hv : k = p.val := congr_arg Fin.val h; omega
  rw [suffixMat_eq_slice_mul _ k hlt, suffixMat_eq_slice_mul _ k hlt, slice_mapCore_ne T hne,
    ih (Nat.lt_succ_of_lt hpk')]

/-- Applying `T.mapCore p A` realizes `Matrix.modeEndo p A` on `T.eval`. -/
theorem eval_mapCore [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
    (p : Fin d) (A : Matrix (Fin (n p)) (Fin (n p)) R) :
    (T.mapCore p A).eval = Matrix.modeEndo p A T.eval := by
  ext i
  rw [eval_def, ← (T.mapCore p A).prefixMat_mul_slice_mul_suffixMat p i,
    T.prefixMat_mapCore_of_le p A p.val p.isLt.le le_rfl i,
    T.suffixMat_mapCore_of_gt p A (p.val + 1) p.isLt (Nat.lt_succ_self p.val) i,
    T.slice_mapCore_same p A (i p), Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply,
    Matrix.modeEndo_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; congr 1
  rw [eval_def, ← T.prefixMat_mul_slice_mul_suffixMat p (Function.update i p s),
    T.prefixMat_update_of_ge p.val p.isLt.le le_rfl i s,
    T.suffixMat_update_of_lt (p.val + 1) p.isLt (Nat.lt_succ_self p.val) i s, Function.update_self]

end MapCore

/-- Rank-one tensor-train representation of the outer product of mode vectors `u`. -/
def ofOuterProd {d : ℕ} {n : Fin d → ℕ} {R : Type*} (u : (p : Fin d) → Fin (n p) → R) :
    TTDecomposition d n (fun _ ↦ 1) R where
  cores p _ s _ := u p s

/-- Entrywise evaluation of the cores of `TTDecomposition.ofOuterProd`. -/
@[simp, grind =] theorem cores_ofOuterProd {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (u : (p : Fin d) → Fin (n p) → R) (p : Fin d) (α : Fin 1) (s : Fin (n p)) (β : Fin 1) :
    (ofOuterProd u).cores p α s β = u p s := by rfl

/-- Evaluating `TTDecomposition.ofOuterProd u` recovers `Matrix.outerProd u`. -/
theorem eval_ofOuterProd {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (p : Fin d) → Fin (n p) → R) : (ofOuterProd u).eval = Matrix.outerProd u := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p)),
      (ofOuterProd u).prefixMat k hk i 0 0 =
        ∏ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.val < k), u p (i p) := by
    intro k hk i; induction k with
    | zero => simp
    | succ k ih =>
      have hfilt : Finset.univ.filter (fun p : Fin d ↦ p.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun p : Fin d ↦ p.val < k)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin d) ∉ Finset.univ.filter (fun p : Fin d ↦ p.val < k) := by simp
      rw [prefixMat_succ, Matrix.mul_apply, Fin.sum_univ_one, slice_apply, cores_ofOuterProd,
        ih (Nat.le_of_succ_le hk), hfilt, Finset.prod_insert hnot, mul_comm]
  ext i
  rw [eval_def, show (⟨0, NeZero.pos 1⟩ : Fin 1) = 0 from rfl, hpref d le_rfl i,
    Matrix.outerProd_apply, show Finset.univ.filter (fun p : Fin d ↦ p.val < d) = Finset.univ by
      ext p; simp]

/-- Scalar multiplication of a tensor-train decomposition by scaling core `0`. -/
def smul {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Mul R]
    (c : R) (T : TTDecomposition d n r R) : TTDecomposition d n r R where
  cores p α s β := if p.val = 0 then c * T.cores p α s β else T.cores p α s β

/-- Scaling core `0` via `TTDecomposition.smul` scales `T.eval` by `c` when `d > 0`. -/
theorem eval_smul {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (c : R) (T : TTDecomposition d n r R) (hd : 0 < d) :
    (T.smul c).eval = c • T.eval := by
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p)),
      (T.smul c).prefixMat k hk i = c • T.prefixMat k hk i := by
    intro k hk1 hk i; induction k with
    | zero => omega
    | succ k ih =>
      rw [prefixMat_succ, prefixMat_succ]; by_cases hk0 : k = 0
      · subst hk0
        have hs : (T.smul c).slice ⟨0, hk⟩ (i ⟨0, hk⟩) = c • T.slice ⟨0, hk⟩ (i ⟨0, hk⟩) := by
          ext α β; simp only [slice_apply, smul, ↓reduceIte]; rfl
        rw [prefixMat_zero, prefixMat_zero, hs, Matrix.mul_smul]
      · have hs : (T.smul c).slice ⟨k, hk⟩ (i ⟨k, hk⟩) = T.slice ⟨k, hk⟩ (i ⟨k, hk⟩) := by
          ext α β; simp [smul, hk0]
        rw [ih (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hk), hs, Matrix.smul_mul]
  ext i; rw [eval_def, hpref d hd le_rfl i, Matrix.smul_apply, Pi.smul_apply, eval_def]

end TTDecomposition

section SumRank
variable {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ)

/-- Bond-rank profile for the direct sum of two tensor-train decompositions with unit boundary
ranks: `1` at boundaries `k = 0` and `k = d`, and `r₁ k + r₂ k` at interior bonds `0 < k < d`. -/
def sumRank (k : Fin (d + 1)) : ℕ := if k.val = 0 ∨ k.val = d then 1 else r₁ k + r₂ k

/-- Definitional expansion of `TensorTrain.sumRank`. -/
theorem sumRank_def (k : Fin (d + 1)) :
    sumRank r₁ r₂ k = if k.val = 0 ∨ k.val = d then 1 else r₁ k + r₂ k := by rfl

/-- Left boundary value of `TensorTrain.sumRank` is `1`. -/
@[simp, grind =] theorem sumRank_zero : sumRank r₁ r₂ 0 = 1 := by simp [sumRank]

/-- Right boundary value of `TensorTrain.sumRank` is `1`. -/
@[simp, grind =] theorem sumRank_last : sumRank r₁ r₂ (Fin.last d) = 1 := by simp [sumRank]

/-- Interior value of `TensorTrain.sumRank` for `0 < k < d`. -/
theorem sumRank_interior {k : Fin (d + 1)} (hk0 : k.val ≠ 0) (hkd : k.val ≠ d) :
    sumRank r₁ r₂ k = r₁ k + r₂ k := by simp [sumRank, hk0, hkd]

/-- Left boundary rank of `TensorTrain.sumRank` is nonzero. -/
instance instNeZeroSumRankZero : NeZero (sumRank r₁ r₂ 0) := ⟨by simp⟩

/-- Right boundary rank of `TensorTrain.sumRank` is nonzero. -/
instance instNeZeroSumRankLast : NeZero (sumRank r₁ r₂ (Fin.last d)) := ⟨by simp⟩

private def bond1 (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1) (k : Fin (d + 1))
    (x : Fin (sumRank r₁ r₂ k)) : Option (Fin (r₁ k)) :=
  if h0 : k.val = 0 then some ⟨0, by have hk : k = 0 := Fin.ext h0; rw [hk, hr10]; omega⟩
  else if hd : k.val = d then
    some ⟨0, by have hk : k = Fin.last d := Fin.ext hd; rw [hk, hr1d]; omega⟩
  else if hx : x.val < r₁ k then some ⟨x.val, hx⟩ else none

private def bond2 (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) (k : Fin (d + 1))
    (x : Fin (sumRank r₁ r₂ k)) : Option (Fin (r₂ k)) :=
  if h0 : k.val = 0 then some ⟨0, by have hk : k = 0 := Fin.ext h0; rw [hk, hr20]; omega⟩
  else if hd : k.val = d then
    some ⟨0, by have hk : k = Fin.last d := Fin.ext hd; rw [hk, hr2d]; omega⟩
  else if hx : x.val < r₁ k then none
  else some ⟨x.val - r₁ k, by have h := sumRank_interior r₁ r₂ h0 hd; have := x.isLt; omega⟩

end SumRank

/-- Direct sum of two tensor-train decompositions with unit boundary ranks `r_1(0) = r_1(d) = 1`
and `r_2(0) = r_2(d) = 1`, producing bond ranks `TensorTrain.sumRank r₁ r₂`. -/
def TTDecomposition.add {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [AddZeroClass R] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) :
    TTDecomposition d n (sumRank r₁ r₂) R where
  cores p α s β :=
    (match bond1 r₁ r₂ hr10 hr1d p.castSucc α, bond1 r₁ r₂ hr10 hr1d p.succ β with
      | some α₁, some β₁ => T₁.cores p α₁ s β₁ | _, _ => 0) +
    (match bond2 r₁ r₂ hr20 hr2d p.castSucc α, bond2 r₁ r₂ hr20 hr2d p.succ β with
      | some α₂, some β₂ => T₂.cores p α₂ s β₂ | _, _ => 0)

/-- Evaluating the TT direct sum `T₁.add T₂` yields `T₁.eval + T₂.eval` when `d > 0`. -/
theorem TTDecomposition.eval_add {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) (hd : 0 < d) :
    (T₁.add T₂ hr10 hr1d hr20 hr2d).eval = T₁.eval + T₂.eval := by
  let T := T₁.add T₂ hr10 hr1d hr20 hr2d
  have h0s : 0 < sumRank r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (sumRank r₁ r₂ 0)
  have h01 : 0 < r₁ ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (r₁ 0)
  have h02 : 0 < r₂ ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (r₂ 0)
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p))
      (β : Fin (sumRank r₁ r₂ ⟨k, Nat.lt_succ_of_le hk⟩)),
      T.prefixMat k hk i ⟨0, h0s⟩ β =
        (match bond1 r₁ r₂ hr10 hr1d ⟨k, Nat.lt_succ_of_le hk⟩ β with
          | some β₁ => T₁.prefixMat k hk i ⟨0, h01⟩ β₁ | none => 0) +
        (match bond2 r₁ r₂ hr20 hr2d ⟨k, Nat.lt_succ_of_le hk⟩ β with
          | some β₂ => T₂.prefixMat k hk i ⟨0, h02⟩ β₂ | none => 0) := by
    intro k hk1 hk i; induction k with
    | zero => omega
    | succ k ih =>
      intro β; by_cases hk0 : k = 0
      · subst hk0; rw [prefixMat_succ, prefixMat_zero, Matrix.one_mul, slice_apply]
        have hb01 : bond1 r₁ r₂ hr10 hr1d (⟨0, hk⟩ : Fin d).castSucc ⟨0, h0s⟩ = some ⟨0, h01⟩ := by
          simp [bond1]
        have hb02 : bond2 r₁ r₂ hr20 hr2d (⟨0, hk⟩ : Fin d).castSucc ⟨0, h0s⟩ = some ⟨0, h02⟩ := by
          simp [bond2]
        simp only [T, TTDecomposition.add, hb01, hb02]; congr 1
        · cases h1 : bond1 r₁ r₂ hr10 hr1d (⟨0, hk⟩ : Fin d).succ β with
          | none => rw [show bond1 r₁ r₂ hr10 hr1d ⟨1, Nat.lt_succ_of_le hk⟩ β = none from h1]
          | some β₁ =>
            rw [show bond1 r₁ r₂ hr10 hr1d ⟨1, Nat.lt_succ_of_le hk⟩ β = some β₁ from h1]
            dsimp only; rw [prefixMat_succ, prefixMat_zero, Matrix.one_mul]; rfl
        · cases h2 : bond2 r₁ r₂ hr20 hr2d (⟨0, hk⟩ : Fin d).succ β with
          | none => rw [show bond2 r₁ r₂ hr20 hr2d ⟨1, Nat.lt_succ_of_le hk⟩ β = none from h2]
          | some β₂ =>
            rw [show bond2 r₁ r₂ hr20 hr2d ⟨1, Nat.lt_succ_of_le hk⟩ β = some β₂ from h2]
            dsimp only; rw [prefixMat_succ, prefixMat_zero, Matrix.one_mul]; rfl
      · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0; have hklt : k < d := hk
        have hrsum : sumRank r₁ r₂ ⟨k, Nat.lt_succ_of_le hklt.le⟩ =
            r₁ ⟨k, Nat.lt_succ_of_le hklt.le⟩ + r₂ ⟨k, Nat.lt_succ_of_le hklt.le⟩ :=
          sumRank_interior r₁ r₂ hk0 (Nat.ne_of_lt hklt)
        have hleft : ∀ x : Fin (r₁ ⟨k, Nat.lt_succ_of_le hklt.le⟩),
            bond1 r₁ r₂ hr10 hr1d (⟨k, hk⟩ : Fin d).castSucc
              ((finCongr hrsum).symm (Fin.castAdd _ x)) = some x ∧
            bond2 r₁ r₂ hr20 hr2d (⟨k, hk⟩ : Fin d).castSucc
              ((finCongr hrsum).symm (Fin.castAdd _ x)) = none := fun x ↦
          ⟨by simp [bond1, hk0, Nat.ne_of_lt hklt, x.isLt],
           by simp [bond2, hk0, Nat.ne_of_lt hklt, x.isLt]⟩
        have hright : ∀ y : Fin (r₂ ⟨k, Nat.lt_succ_of_le hklt.le⟩),
            bond1 r₁ r₂ hr10 hr1d (⟨k, hk⟩ : Fin d).castSucc
              ((finCongr hrsum).symm (Fin.natAdd _ y)) = none ∧
            bond2 r₁ r₂ hr20 hr2d (⟨k, hk⟩ : Fin d).castSucc
              ((finCongr hrsum).symm (Fin.natAdd _ y)) = some y := fun y ↦ by
          have hnot : ¬ (r₁ ⟨k, Nat.lt_succ_of_le hklt.le⟩ + y.val <
              r₁ ⟨k, Nat.lt_succ_of_le hklt.le⟩) := by omega
          exact ⟨by simp [bond1, hk0, Nat.ne_of_lt hklt, hnot],
            by simp [bond2, hk0, Nat.ne_of_lt hklt, hnot]⟩
        rw [prefixMat_succ, Matrix.mul_apply, ← (finCongr hrsum).symm.sum_comp, Fin.sum_univ_add]
        congr 1
        · cases h1 : bond1 r₁ r₂ hr10 hr1d (⟨k, hk⟩ : Fin d).succ β with
          | none =>
            rw [show bond1 r₁ r₂ hr10 hr1d ⟨k + 1, Nat.lt_succ_of_le hk⟩ β = none from h1]
            refine Finset.sum_eq_zero fun x _ ↦ ?_; obtain ⟨hγ1, hγ2⟩ := hleft x
            rw [slice_apply]; simp only [T, TTDecomposition.add, hγ1, hγ2, h1, add_zero, mul_zero]
          | some β₁ =>
            rw [show bond1 r₁ r₂ hr10 hr1d ⟨k + 1, Nat.lt_succ_of_le hk⟩ β = some β₁ from h1]
            dsimp only; rw [prefixMat_succ, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; obtain ⟨hγ1, hγ2⟩ := hleft x
            rw [ih hkpos hklt.le _,
              show bond1 r₁ r₂ hr10 hr1d ⟨k, Nat.lt_succ_of_le hklt.le⟩ _ = some x from hγ1,
              show bond2 r₁ r₂ hr20 hr2d ⟨k, Nat.lt_succ_of_le hklt.le⟩ _ = none from hγ2,
              add_zero, slice_apply]
            simp only [T, TTDecomposition.add, hγ1, hγ2, h1, add_zero]; rfl
        · cases h2 : bond2 r₁ r₂ hr20 hr2d (⟨k, hk⟩ : Fin d).succ β with
          | none =>
            rw [show bond2 r₁ r₂ hr20 hr2d ⟨k + 1, Nat.lt_succ_of_le hk⟩ β = none from h2]
            refine Finset.sum_eq_zero fun y _ ↦ ?_; obtain ⟨hγ1, hγ2⟩ := hright y
            rw [slice_apply]; simp only [T, TTDecomposition.add, hγ1, hγ2, h2, zero_add, mul_zero]
          | some β₂ =>
            rw [show bond2 r₁ r₂ hr20 hr2d ⟨k + 1, Nat.lt_succ_of_le hk⟩ β = some β₂ from h2]
            dsimp only; rw [prefixMat_succ, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun y _ ↦ ?_; obtain ⟨hγ1, hγ2⟩ := hright y
            rw [ih hkpos hklt.le _,
              show bond1 r₁ r₂ hr10 hr1d ⟨k, Nat.lt_succ_of_le hklt.le⟩ _ = none from hγ1,
              show bond2 r₁ r₂ hr20 hr2d ⟨k, Nat.lt_succ_of_le hklt.le⟩ _ = some y from hγ2,
              zero_add, slice_apply]
            simp only [T, TTDecomposition.add, hγ1, hγ2, h2, zero_add]; rfl
  ext i
  rw [Pi.add_apply, eval_def, eval_def, eval_def,
    hpref d hd le_rfl i ⟨0, NeZero.pos (sumRank r₁ r₂ (Fin.last d))⟩]
  have hb1 : bond1 r₁ r₂ hr10 hr1d ⟨d, Nat.lt_succ_self d⟩
      ⟨0, NeZero.pos (sumRank r₁ r₂ (Fin.last d))⟩ = some ⟨0, NeZero.pos (r₁ (Fin.last d))⟩ := by
    simp [bond1, Nat.ne_of_gt hd]
  have hb2 : bond2 r₁ r₂ hr20 hr2d ⟨d, Nat.lt_succ_self d⟩
      ⟨0, NeZero.pos (sumRank r₁ r₂ (Fin.last d))⟩ = some ⟨0, NeZero.pos (r₂ (Fin.last d))⟩ := by
    simp [bond2, Nat.ne_of_gt hd]
  rw [hb1, hb2]

section Reverse
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

/-- Reversing mode order (`Fin.rev`) and transposing every core slice (`α ↔ β`). -/
def TTDecomposition.reverse (T : TTDecomposition d n r R) :
    TTDecomposition d (n ∘ Fin.rev) (r ∘ Fin.rev) R where
  cores p α s β := T.cores p.rev (Fin.cast (congr_arg r (Fin.rev_succ p)) β) s
    (Fin.cast (congr_arg r (Fin.rev_castSucc p)) α)

/-- Core entry formula for `TensorTrain.TTDecomposition.reverse`. -/
@[simp, grind =] theorem TTDecomposition.cores_reverse (T : TTDecomposition d n r R) (p : Fin d)
    (α : Fin ((r ∘ Fin.rev) p.castSucc)) (s : Fin ((n ∘ Fin.rev) p))
    (β : Fin ((r ∘ Fin.rev) p.succ)) :
    T.reverse.cores p α s β = T.cores p.rev (Fin.cast (congr_arg r (Fin.rev_succ p)) β) s
      (Fin.cast (congr_arg r (Fin.rev_castSucc p)) α) := by rfl

/-- Applying `TTDecomposition.reverse` twice recovers the original cores up to `Fin.rev_rev`. -/
theorem TTDecomposition.reverse_reverse (T : TTDecomposition d n r R) (p : Fin d)
    (α : Fin ((r ∘ Fin.rev ∘ Fin.rev) p.castSucc)) (s : Fin ((n ∘ Fin.rev ∘ Fin.rev) p))
    (β : Fin ((r ∘ Fin.rev ∘ Fin.rev) p.succ)) :
    T.reverse.reverse.cores p α s β =
      T.cores p (Fin.cast (congr_arg r (Fin.rev_rev p.castSucc)) α)
        (Fin.cast (congr_arg n (Fin.rev_rev p)) s)
        (Fin.cast (congr_arg r (Fin.rev_rev p.succ)) β) :=
  cores_congr T (Fin.rev_rev p) rfl rfl rfl

/-- Evaluating `T.reverse` at the reversed multi-index `fun p ↦ i p.rev` recovers `T.eval i`. -/
theorem TTDecomposition.eval_reverse [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    [NeZero ((r ∘ Fin.rev) 0)] [NeZero ((r ∘ Fin.rev) (Fin.last d))]
    (T : TTDecomposition d n r R) (i : (p : Fin d) → Fin (n p)) :
    T.reverse.eval (fun p ↦ i p.rev) = T.eval i := by
  have hsuf_congr : ∀ {a b : ℕ} {ha : a ≤ d} {hb : b ≤ d} (_hab : a = b)
      {x : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)} {y : Fin (r ⟨b, Nat.lt_succ_of_le hb⟩)}
      (_hxy : x.val = y.val) {z₁ z₂ : Fin (r ⟨d, Nat.lt_succ_self d⟩)} (_hz : z₁.val = z₂.val),
      T.suffixMat a ha i x z₁ = T.suffixMat b hb i y z₂ := by
    rintro a _ ha _ rfl x y hxy z₁ z₂ hz; rw [Fin.ext hxy, Fin.ext hz]
  have hpref : ∀ (k : ℕ) (hk : k ≤ d)
      (α : Fin ((r ∘ Fin.rev) ⟨0, Nat.zero_lt_succ d⟩))
      (β : Fin ((r ∘ Fin.rev) ⟨k, Nat.lt_succ_of_le hk⟩)),
      T.reverse.prefixMat k hk (fun p ↦ i p.rev) α β =
        T.suffixMat (d - k) (Nat.sub_le d k) i
          (Fin.cast (congr_arg r (Fin.ext (by simp [Fin.val_rev]))) β)
          (Fin.cast (congr_arg r (Fin.ext (by simp))) α) := by
    intro k hk; induction k with
    | zero =>
      intro α β
      simp only [TTDecomposition.prefixMat_zero, Nat.sub_zero, TTDecomposition.suffixMat_last,
        Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
      exact if_congr eq_comm rfl rfl
    | succ k ih =>
      intro α β
      have hdk : d - (k + 1) < d := Nat.sub_lt_self (Nat.succ_pos k) hk
      have hrev_eq : (⟨k, hk⟩ : Fin d).rev = ⟨d - (k + 1), hdk⟩ := Fin.ext (by simp [Fin.val_rev])
      have hcast_eq : (r ∘ Fin.rev) ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ =
          r ⟨d - (k + 1) + 1, Nat.lt_succ_of_le hdk⟩ :=
        congr_arg r (Fin.ext (by simp [Fin.val_rev]; omega))
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        T.suffixMat_eq_slice_mul (d - (k + 1)) hdk i, Matrix.mul_apply]
      refine Fintype.sum_equiv (finCongr hcast_eq) _ _ fun γ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) α γ, TTDecomposition.slice_apply, TTDecomposition.cores_reverse,
        TTDecomposition.slice_apply, mul_comm]
      have hs_eq : (i (⟨k, hk⟩ : Fin d).rev).val = (i ⟨d - (k + 1), hdk⟩).val := by rw [hrev_eq]
      exact congr_arg₂ (· * ·) (cores_congr T hrev_eq rfl hs_eq rfl)
        (hsuf_congr (show d - k = d - (k + 1) + 1 by omega) rfl rfl)
  rw [TTDecomposition.eval_def,
    hpref d le_rfl ⟨0, NeZero.pos ((r ∘ Fin.rev) 0)⟩ ⟨0, NeZero.pos ((r ∘ Fin.rev) (Fin.last d))⟩,
    TTDecomposition.eval_def, ← T.prefixMat_mul_suffixMat 0 (Nat.zero_le d) i,
    TTDecomposition.prefixMat_zero, Matrix.one_mul]
  exact hsuf_congr (Nat.sub_self d) rfl rfl

end Reverse

/-! ### 3. Bounded-rank TT representations and storage complexity -/

section Manifold
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Predicate asserting that `X` admits a TT decomposition with bond ranks `r` and unit boundary
ranks `r 0 = 1`, `r (Fin.last d) = 1`. -/
def AdmitsTTWithRanks [Semiring R] (r : Fin (d + 1) → ℕ)
    (X : ((p : Fin d) → Fin (n p)) → R) : Prop :=
  ∃ (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r R),
    ∀ i, T.prefixMat d le_rfl i ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ =
      X i

/-- Definitional expansion of `TensorTrain.AdmitsTTWithRanks`. -/
theorem admitsTTWithRanks_def [Semiring R] (r : Fin (d + 1) → ℕ)
    (X : ((p : Fin d) → Fin (n p)) → R) :
    AdmitsTTWithRanks r X ↔
      ∃ (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r R),
        ∀ i, T.prefixMat d le_rfl i
          ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ = X i := Iff.rfl

/-- Equivalence between `TensorTrain.AdmitsTTWithRanks` and `TTDecomposition.eval`. -/
theorem admitsTTWithRanks_iff_eval [Semiring R] (r : Fin (d + 1) → ℕ) [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (X : ((p : Fin d) → Fin (n p)) → R) :
    AdmitsTTWithRanks r X ↔
      r 0 = 1 ∧ r (Fin.last d) = 1 ∧ ∃ T : TTDecomposition d n r R, T.eval = X :=
  ⟨fun ⟨hr0, hrd, T, hT⟩ ↦ ⟨hr0, hrd, T, funext hT⟩,
   fun ⟨hr0, hrd, T, hT⟩ ↦ ⟨hr0, hrd, T, fun i ↦ congr_fun hT i⟩⟩

/-- Every rank-one outer product admits a TT decomposition of bond rank `1`. -/
theorem admitsTTWithRanks_outerProd [CommSemiring R] (u : (p : Fin d) → Fin (n p) → R) :
    AdmitsTTWithRanks (fun _ ↦ 1) (Matrix.outerProd u) :=
  ⟨rfl, rfl, TTDecomposition.ofOuterProd u,
    fun i ↦ congr_fun (TTDecomposition.eval_ofOuterProd u) i⟩

/-- Single-mode endomorphisms `Matrix.modeEndo p A` preserve `TensorTrain.AdmitsTTWithRanks r`. -/
theorem admitsTTWithRanks_modeEndo [CommSemiring R] {r : Fin (d + 1) → ℕ}
    {X : ((p : Fin d) → Fin (n p)) → R} (hX : AdmitsTTWithRanks r X) (p : Fin d)
    (A : Matrix (Fin (n p)) (Fin (n p)) R) : AdmitsTTWithRanks r (Matrix.modeEndo p A X) := by
  obtain ⟨hr0, hrd, T, hT⟩ := hX
  have : NeZero (r 0) := ⟨by omega⟩; have : NeZero (r (Fin.last d)) := ⟨by omega⟩
  have hTe : T.eval = X := funext hT
  exact ⟨hr0, hrd, T.mapCore p A, fun i ↦ by rw [← hTe]; exact congr_fun (T.eval_mapCore p A) i⟩

/-- Scalar multiplication preserves `TensorTrain.AdmitsTTWithRanks r` for `d > 0`. -/
theorem admitsTTWithRanks_smul [CommSemiring R] {r : Fin (d + 1) → ℕ}
    {X : ((p : Fin d) → Fin (n p)) → R} (hd : 0 < d) (c : R) (hX : AdmitsTTWithRanks r X) :
    AdmitsTTWithRanks r (c • X) := by
  obtain ⟨hr0, hrd, T, hT⟩ := hX
  have : NeZero (r 0) := ⟨by omega⟩; have : NeZero (r (Fin.last d)) := ⟨by omega⟩
  have hTe : T.eval = X := funext hT
  exact ⟨hr0, hrd, T.smul c, fun i ↦ by rw [← hTe]; exact congr_fun (T.eval_smul c hd) i⟩

/-- Addition of tensors with TT ranks `r₁` and `r₂` admits TT rank `sumRank r₁ r₂` for `d > 0`. -/
theorem admitsTTWithRanks_add [Semiring R] {r₁ r₂ : Fin (d + 1) → ℕ}
    {X₁ X₂ : ((p : Fin d) → Fin (n p)) → R} (hd : 0 < d) (hX₁ : AdmitsTTWithRanks r₁ X₁)
    (hX₂ : AdmitsTTWithRanks r₂ X₂) : AdmitsTTWithRanks (sumRank r₁ r₂) (X₁ + X₂) := by
  obtain ⟨hr10, hr1d, T₁, hT₁⟩ := hX₁; obtain ⟨hr20, hr2d, T₂, hT₂⟩ := hX₂
  have : NeZero (r₁ 0) := ⟨by omega⟩; have : NeZero (r₁ (Fin.last d)) := ⟨by omega⟩
  have : NeZero (r₂ 0) := ⟨by omega⟩; have : NeZero (r₂ (Fin.last d)) := ⟨by omega⟩
  have hTe₁ : T₁.eval = X₁ := funext hT₁; have hTe₂ : T₂.eval = X₂ := funext hT₂
  exact ⟨sumRank_zero r₁ r₂, sumRank_last r₁ r₂, T₁.add T₂ hr10 hr1d hr20 hr2d, fun i ↦ by
    rw [← hTe₁, ← hTe₂]; exact congr_fun (T₁.eval_add T₂ hr10 hr1d hr20 hr2d hd) i⟩

end Manifold

/-- Total scalar parameter count `∑ p, r_p * n_p * r_{p + 1}` of a tensor-train decomposition. -/
def storageCount (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) : ℕ :=
  ∑ p : Fin d, r p.castSucc * n p * r p.succ

/-- Definitional expansion of `TensorTrain.storageCount`. -/
theorem storageCount_def (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) :
    storageCount d n r = ∑ p : Fin d, r p.castSucc * n p * r p.succ := by rfl

/-- Upper bound `storageCount d n r ≤ d * N * Rmax ^ 2` when `n p ≤ N` and `r k ≤ Rmax`. -/
theorem storageCount_le_mul_sq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {N Rmax : ℕ}
    (hn : ∀ p : Fin d, n p ≤ N) (hr : ∀ k : Fin (d + 1), r k ≤ Rmax) :
    storageCount d n r ≤ d * N * Rmax ^ 2 := by
  calc storageCount d n r = ∑ p : Fin d, r p.castSucc * n p * r p.succ := rfl
    _ ≤ ∑ _p : Fin d, Rmax * N * Rmax := Finset.sum_le_sum fun p _ ↦
        Nat.mul_le_mul (Nat.mul_le_mul (hr p.castSucc) (hn p)) (hr p.succ)
    _ = d * (Rmax * N * Rmax) := by simp
    _ = d * N * Rmax ^ 2 := by ring

/-! ### 4. Three-way core matricizations, Kronecker bridges, and TT witnesses -/

section CoreMatricization
open scoped Kronecker Matrix
variable {rL m rR : ℕ} {R : Type*}

/-- Left unfolding of a three-way core `G : Fin rL → Fin m → Fin rR → R`. -/
def coreLeftMat (G : Fin rL → Fin m → Fin rR → R) : Matrix (Fin rL × Fin m) (Fin rR) R :=
  Matrix.of fun ⟨α, i⟩ β ↦ G α i β

/-- Definitional expansion of `TensorTrain.coreLeftMat`. -/
theorem coreLeftMat_def (G : Fin rL → Fin m → Fin rR → R) :
    coreLeftMat G = Matrix.of fun ⟨α, i⟩ β ↦ G α i β := by rfl

/-- Entrywise evaluation of `TensorTrain.coreLeftMat`. -/
@[simp, grind =] theorem coreLeftMat_apply (G : Fin rL → Fin m → Fin rR → R)
    (α : Fin rL) (i : Fin m) (β : Fin rR) : coreLeftMat G (α, i) β = G α i β := by rfl

/-- Right unfolding of a three-way core `G : Fin rL → Fin m → Fin rR → R`. -/
def coreRightMat (G : Fin rL → Fin m → Fin rR → R) : Matrix (Fin rL) (Fin m × Fin rR) R :=
  Matrix.of fun α ⟨i, β⟩ ↦ G α i β

/-- Definitional expansion of `TensorTrain.coreRightMat`. -/
theorem coreRightMat_def (G : Fin rL → Fin m → Fin rR → R) :
    coreRightMat G = Matrix.of fun α ⟨i, β⟩ ↦ G α i β := by rfl

/-- Entrywise evaluation of `TensorTrain.coreRightMat`. -/
@[simp, grind =] theorem coreRightMat_apply (G : Fin rL → Fin m → Fin rR → R)
    (α : Fin rL) (i : Fin m) (β : Fin rR) : coreRightMat G α (i, β) = G α i β := by rfl

/-- Bundled `R`-linear equivalence identifying three-way cores with their left unfoldings. -/
def coreLeftMatEquiv (rL m rR : ℕ) (R : Type*) [Semiring R] :
    (Fin rL → Fin m → Fin rR → R) ≃ₗ[R] Matrix (Fin rL × Fin m) (Fin rR) R where
  toFun := coreLeftMat; invFun M α i β := M (α, i) β
  map_add' _ _ := by ext ⟨α, i⟩ β; simp
  map_smul' _ _ := by ext ⟨α, i⟩ β; simp
  left_inv _ := by funext α i β; simp
  right_inv _ := by ext ⟨α, i⟩ β; simp

/-- Forward application of `TensorTrain.coreLeftMatEquiv`. -/
@[simp, grind =] theorem coreLeftMatEquiv_apply [Semiring R] (G : Fin rL → Fin m → Fin rR → R) :
    coreLeftMatEquiv rL m rR R G = coreLeftMat G := by rfl

/-- Inverse application of `TensorTrain.coreLeftMatEquiv`. -/
@[simp, grind =] theorem coreLeftMatEquiv_symm_apply [Semiring R]
    (M : Matrix (Fin rL × Fin m) (Fin rR) R) (α : Fin rL) (i : Fin m) (β : Fin rR) :
    (coreLeftMatEquiv rL m rR R).symm M α i β = M (α, i) β := by rfl

/-- Bundled `R`-linear equivalence identifying three-way cores with their right unfoldings. -/
def coreRightMatEquiv (rL m rR : ℕ) (R : Type*) [Semiring R] :
    (Fin rL → Fin m → Fin rR → R) ≃ₗ[R] Matrix (Fin rL) (Fin m × Fin rR) R where
  toFun := coreRightMat; invFun M α i β := M α (i, β)
  map_add' _ _ := by ext α ⟨i, β⟩; simp
  map_smul' _ _ := by ext α ⟨i, β⟩; simp
  left_inv _ := by funext α i β; simp
  right_inv _ := by ext α ⟨i, β⟩; simp

/-- Forward application of `TensorTrain.coreRightMatEquiv`. -/
@[simp, grind =] theorem coreRightMatEquiv_apply [Semiring R] (G : Fin rL → Fin m → Fin rR → R) :
    coreRightMatEquiv rL m rR R G = coreRightMat G := by rfl

/-- Inverse application of `TensorTrain.coreRightMatEquiv`. -/
@[simp, grind =] theorem coreRightMatEquiv_symm_apply [Semiring R]
    (M : Matrix (Fin rL) (Fin m × Fin rR) R) (α : Fin rL) (i : Fin m) (β : Fin rR) :
    (coreRightMatEquiv rL m rR R).symm M α i β = M α (i, β) := by rfl

/-- Left multiplication of `coreLeftMat G` by `A ⊗ₖ B` contracts left bond and mode indices. -/
theorem kronecker_mul_coreLeftMat {rL' m' : ℕ} [Semiring R] (A : Matrix (Fin rL') (Fin rL) R)
    (B : Matrix (Fin m') (Fin m) R) (G : Fin rL → Fin m → Fin rR → R) :
    (A ⊗ₖ B) * coreLeftMat G =
      coreLeftMat (fun α' i' β ↦ ∑ α : Fin rL, ∑ i : Fin m, A α' α * B i' i * G α i β) := by
  ext ⟨α', i'⟩ β; simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- Left multiplication of `coreLeftMat G` by `A ⊗ₖ 1` contracts the left bond index with `A`. -/
theorem kronecker_one_mul_coreLeftMat {rL' : ℕ} [Semiring R] (A : Matrix (Fin rL') (Fin rL) R)
    (G : Fin rL → Fin m → Fin rR → R) :
    (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) * coreLeftMat G =
      coreLeftMat (fun α' i β ↦ ∑ α : Fin rL, A α' α * G α i β) := by
  rw [kronecker_mul_coreLeftMat]; ext ⟨α', i⟩ β; simp only [coreLeftMat_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun h ↦ False.elim (h (Finset.mem_univ i)))]; simp

/-- Left multiplication of `coreLeftMat G` by `1 ⊗ₖ B` contracts the physical mode index. -/
theorem one_kronecker_mul_coreLeftMat {m' : ℕ} [Semiring R] (B : Matrix (Fin m') (Fin m) R)
    (G : Fin rL → Fin m → Fin rR → R) :
    ((1 : Matrix (Fin rL) (Fin rL) R) ⊗ₖ B) * coreLeftMat G =
      coreLeftMat (fun α i' β ↦ ∑ i : Fin m, B i' i * G α i β) := by
  rw [kronecker_mul_coreLeftMat]; ext ⟨α, i'⟩ β; simp only [coreLeftMat_apply]
  rw [Finset.sum_eq_single α
    (fun γ _ hγ ↦ Finset.sum_eq_zero fun i _ ↦ by simp [Ne.symm hγ])
    (fun h ↦ False.elim (h (Finset.mem_univ α)))]; simp

/-- Right multiplication of `coreLeftMat G` by `Cᵀ` contracts the right bond index with `C`. -/
theorem coreLeftMat_mul_transpose_right {rR' : ℕ} [Semiring R]
    (G : Fin rL → Fin m → Fin rR → R) (C : Matrix (Fin rR') (Fin rR) R) :
    coreLeftMat G * Cᵀ =
      coreLeftMat (fun α i β' ↦ ∑ β : Fin rR, G α i β * C β' β) := by
  ext ⟨α, i⟩ β'; simp [Matrix.mul_apply]

/-- Outer product `coreLeftMat G * (coreLeftMat H)ᵀ` contracts over the right bond index. -/
theorem coreLeftMat_mul_transpose [Semiring R] (G H : Fin rL → Fin m → Fin rR → R)
    (α₁ α₂ : Fin rL) (i₁ i₂ : Fin m) :
    (coreLeftMat G * (coreLeftMat H)ᵀ) (α₁, i₁) (α₂, i₂) =
      ∑ β : Fin rR, G α₁ i₁ β * H α₂ i₂ β := by simp [Matrix.mul_apply]

/-- Gram matrix `(coreLeftMat G)ᵀ * coreLeftMat H` equals the sum of slice Gram products. -/
theorem transpose_coreLeftMat_mul {rR₁ rR₂ : ℕ} [Semiring R] (G : Fin rL → Fin m → Fin rR₁ → R)
    (H : Fin rL → Fin m → Fin rR₂ → R) :
    (coreLeftMat G)ᵀ * coreLeftMat H =
      ∑ i : Fin m, (Matrix.of fun α β ↦ G α i β)ᵀ * (Matrix.of fun α β ↦ H α i β) := by
  ext β₁ β₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coreLeftMat_apply, Matrix.sum_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

end CoreMatricization

/-- Positive non-vacuity witness: a nonzero tensor on `(Fin 2 → Fin 2) → ℝ` with TT rank `1`. -/
theorem exists_admitsTTWithRanks_one_fin_two :
    ∃ X : (Fin 2 → Fin 2) → ℝ, X ≠ 0 ∧ AdmitsTTWithRanks (fun _ ↦ 1) X := by
  refine ⟨Matrix.outerProd (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)), ?_,
    admitsTTWithRanks_outerProd _⟩
  intro h; have h0 := congr_fun h (fun _ ↦ 0); simp at h0

/-- Negative non-tautology witness: the `2 × 2` identity tensor does not admit TT rank `1`. -/
theorem not_admitsTTWithRanks_one_identity_fin_two :
    ¬ AdmitsTTWithRanks (fun _ ↦ 1) (fun i : Fin 2 → Fin 2 ↦ if i 0 = i 1 then (1 : ℝ) else 0) := by
  rintro ⟨_, _, T, hT⟩
  have hval : ∀ (a b : Fin 2),
      T.cores 0 0 a 0 * T.cores 1 0 b 0 = if a = b then (1 : ℝ) else 0 := fun a b ↦ by
    let i : Fin 2 → Fin 2 := Fin.cons a (Fin.cons b finZeroElim)
    have hi := hT i
    simp only [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
      Matrix.mul_apply, Fin.sum_univ_one, TTDecomposition.slice_apply, i, Fin.cons_zero,
      Fin.cons_one] at hi
    exact hi
  have h00 : T.cores 0 0 0 0 * T.cores 1 0 0 0 = 1 := by simpa using hval 0 0
  have h11 : T.cores 0 0 1 0 * T.cores 1 0 1 0 = 1 := by simpa using hval 1 1
  have h01 : T.cores 0 0 0 0 * T.cores 1 0 1 0 = 0 := by simpa using hval 0 1
  have h10 : T.cores 0 0 1 0 * T.cores 1 0 0 0 = 0 := by simpa using hval 1 0
  have hcontra : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = (T.cores 0 0 0 0 * T.cores 1 0 0 0) * (T.cores 0 0 1 0 * T.cores 1 0 1 0) := by
          rw [h00, h11, mul_one]
      _ = (T.cores 0 0 0 0 * T.cores 1 0 1 0) * (T.cores 0 0 1 0 * T.cores 1 0 0 0) := by ring
      _ = 0 := by rw [h01, h10, mul_zero]
  exact one_ne_zero hcontra

/-- Existential negative witness on `(Fin 2 → Fin 2) → ℝ` failing TT rank `1`. -/
theorem exists_not_admitsTTWithRanks_one_fin_two :
    ∃ X : (Fin 2 → Fin 2) → ℝ, ¬ AdmitsTTWithRanks (fun _ ↦ 1) X :=
  ⟨_, not_admitsTTWithRanks_one_identity_fin_two⟩

end TensorTrain

/-! ### 5. Matrix CUR / cross-interpolation, cancellation laws, and witnesses -/

namespace Matrix

section CUR
variable {m n r R : Type*} [CommRing R] [Fintype r] [DecidableEq r]

/-- Inverted intersection core `(A.submatrix I J)⁻¹` of a matrix CUR approximation. -/
noncomputable def curCore (A : Matrix m n R) (I : r → m) (J : r → n) : Matrix r r R :=
  (A.submatrix I J)⁻¹

/-- Definitional expansion of `Matrix.curCore`. -/
theorem curCore_def (A : Matrix m n R) (I : r → m) (J : r → n) :
    curCore A I J = (A.submatrix I J)⁻¹ := by rfl

/-- Matrix CUR approximation `A.submatrix id J * curCore A I J * A.submatrix I id`. -/
noncomputable def curApprox (A : Matrix m n R) (I : r → m) (J : r → n) : Matrix m n R :=
  A.submatrix id J * curCore A I J * A.submatrix I id

/-- Definitional expansion of `Matrix.curApprox`. -/
theorem curApprox_def (A : Matrix m n R) (I : r → m) (J : r → n) :
    curApprox A I J = A.submatrix id J * curCore A I J * A.submatrix I id := by rfl

/-- When `A.submatrix I J` has unit determinant, `curApprox A I J` interpolates rows `I`. -/
theorem curApprox_submatrix_rows_eq (A : Matrix m n R) (I : r → m) (J : r → n)
    (h : IsUnit (A.submatrix I J).det) : (curApprox A I J).submatrix I id = A.submatrix I id := by
  have h1 : (curApprox A I J).submatrix I id =
      A.submatrix I J * curCore A I J * A.submatrix I id := by
    ext x y; simp [curApprox_def, Matrix.mul_apply]
  rw [h1, curCore_def, Matrix.mul_nonsing_inv (A.submatrix I J) h, Matrix.one_mul]

/-- When `A.submatrix I J` has unit determinant, `curApprox A I J` interpolates columns `J`. -/
theorem curApprox_submatrix_cols_eq (A : Matrix m n R) (I : r → m) (J : r → n)
    (h : IsUnit (A.submatrix I J).det) : (curApprox A I J).submatrix id J = A.submatrix id J := by
  have h1 : (curApprox A I J).submatrix id J =
      A.submatrix id J * (curCore A I J * A.submatrix I J) := by
    ext x y
    simp only [curApprox_def, Matrix.submatrix_apply, id_eq, Matrix.mul_assoc, Matrix.mul_apply]
  rw [h1, curCore_def, Matrix.nonsing_inv_mul (A.submatrix I J) h, Matrix.mul_one]

/-- When `A.submatrix I J` has unit determinant, `curApprox A I J` interpolates on `(I, J)`. -/
theorem curApprox_submatrix_eq (A : Matrix m n R) (I : r → m) (J : r → n)
    (h : IsUnit (A.submatrix I J).det) : (curApprox A I J).submatrix I J = A.submatrix I J := by
  change ((curApprox A I J).submatrix I id).submatrix id J = _
  rw [curApprox_submatrix_rows_eq A I J h]; rfl

/-- Exact low-rank CUR recovery: if `A = U * V` factors through `r` and `A.submatrix I J` has unit
determinant, then `curApprox A I J = A`. -/
theorem curApprox_eq_of_factor {A : Matrix m n R} {U : Matrix m r R} {V : Matrix r n R}
    (hUV : A = U * V) (I : r → m) (J : r → n) (h : IsUnit (A.submatrix I J).det) :
    curApprox A I J = A := by
  let U_I : Matrix r r R := U.submatrix I id; let V_J : Matrix r r R := V.submatrix id J
  have hIJ : A.submatrix I J = U_I * V_J := by ext a b; simp [hUV, U_I, V_J, Matrix.mul_apply]
  have hcols : A.submatrix id J = U * V_J := by ext a b; simp [hUV, V_J, Matrix.mul_apply]
  have hrows : A.submatrix I id = U_I * V := by ext a b; simp [hUV, U_I, Matrix.mul_apply]
  have hdet : IsUnit (U_I.det * V_J.det) := by rwa [← Matrix.det_mul, ← hIJ]
  have hU : IsUnit U_I.det := isUnit_of_mul_isUnit_left hdet
  have hV : IsUnit V_J.det := isUnit_of_mul_isUnit_right hdet
  have hcore : curCore A I J = V_J⁻¹ * U_I⁻¹ := by
    calc curCore A I J = curCore A I J * ((U_I * V_J) * (V_J⁻¹ * U_I⁻¹)) := by
          rw [Matrix.mul_assoc U_I V_J, ← Matrix.mul_assoc V_J V_J⁻¹,
            Matrix.mul_nonsing_inv V_J hV, Matrix.one_mul, Matrix.mul_nonsing_inv U_I hU,
            Matrix.mul_one]
      _ = (curCore A I J * A.submatrix I J) * (V_J⁻¹ * U_I⁻¹) := by rw [← Matrix.mul_assoc, hIJ]
      _ = V_J⁻¹ * U_I⁻¹ := by
          rw [curCore_def, Matrix.nonsing_inv_mul (A.submatrix I J) h, Matrix.one_mul]
  calc curApprox A I J = (U * V_J) * (V_J⁻¹ * U_I⁻¹) * (U_I * V) := by
        rw [curApprox_def, hcols, hcore, hrows]
    _ = U * (V_J * V_J⁻¹) * ((U_I⁻¹ * U_I) * V) := by simp only [Matrix.mul_assoc]
    _ = A := by
        rw [Matrix.mul_nonsing_inv V_J hV, Matrix.nonsing_inv_mul U_I hU, Matrix.mul_one,
          Matrix.one_mul, ← hUV]

end CUR

/-- Right cancellation for matrix multiplication when the right factor admits a right inverse. -/
theorem eq_of_mul_eq_mul_of_exists_right_inv {m n p R : Type*} [Semiring R] [Fintype n] [Fintype p]
    [DecidableEq n] {A B : Matrix m n R} {C : Matrix n p R}
    (h : A * C = B * C) (hC : ∃ D : Matrix p n R, C * D = 1) : A = B := by
  obtain ⟨D, hD⟩ := hC
  calc A = (A * C) * D := by rw [Matrix.mul_assoc, hD, Matrix.mul_one]
    _ = (B * C) * D := by rw [h]
    _ = B := by rw [Matrix.mul_assoc, hD, Matrix.mul_one]

/-- Left cancellation for matrix multiplication when the left factor admits a left inverse. -/
theorem eq_of_mul_eq_mul_of_exists_left_inv {m n p R : Type*} [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n R} {B C : Matrix n p R}
    (h : A * B = A * C) (hA : ∃ D : Matrix n m R, D * A = 1) : B = C := by
  obtain ⟨D, hD⟩ := hA
  calc B = D * (A * B) := by rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
    _ = D * (A * C) := by rw [h]
    _ = C := by rw [← Matrix.mul_assoc, hD, Matrix.one_mul]

/-- Positive CUR exact-recovery witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_curApprox_eq_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (I J : Fin 1 → Fin 2),
      A 1 1 ≠ 0 ∧ IsUnit (A.submatrix I J).det ∧ curApprox A I J = A := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (i.val + 1 : ℝ)
  let V : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ (j.val + 1 : ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℝ := U * V
  let I : Fin 1 → Fin 2 := fun _ ↦ 0; let J : Fin 1 → Fin 2 := fun _ ↦ 0
  have hdet : IsUnit (A.submatrix I J).det := by
    have hsub : A.submatrix I J = 1 := by
      ext a b; fin_cases a; fin_cases b; simp [A, U, V, I, J, Matrix.mul_apply]
    rw [hsub, Matrix.det_one]; exact isUnit_one
  exact ⟨A, I, J, by simp [A, U, V, Matrix.mul_apply], hdet, curApprox_eq_of_factor rfl I J hdet⟩

/-- Negative CUR witness: a `1 × 1` cross-interpolation of `1 : Matrix (Fin 2) (Fin 2) ℝ` is
inexact. -/
theorem exists_curApprox_ne_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (I J : Fin 1 → Fin 2),
      IsUnit (A.submatrix I J).det ∧ curApprox A I J ≠ A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let I : Fin 1 → Fin 2 := fun _ ↦ 0; let J : Fin 1 → Fin 2 := fun _ ↦ 0
  have hsub : A.submatrix I J = 1 := by ext a b; fin_cases a; fin_cases b; simp [A, I, J]
  refine ⟨A, I, J, by rw [hsub, Matrix.det_one]; exact isUnit_one, fun h ↦ ?_⟩
  have h11 := congr_fun (congr_fun h 1) 1
  simp [curApprox_def, curCore_def, hsub, A, I, J, Matrix.mul_apply] at h11

end Matrix
