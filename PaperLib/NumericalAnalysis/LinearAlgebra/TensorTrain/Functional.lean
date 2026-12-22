module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Functional Tensor-Train Representations, Three-Way Kronecker Pencils, and `maxvol` Normalization

General Layer 3 infrastructure for functional tensor-train (FTT) function representations
(`fttCoreSlice`, `fttPrefixMat`, `fttSuffixMat`, `fttEval`, unconditional Cartesian expansion,
Vandermonde/Lagrange collocation, tensor-product quadrature factorization, exact univariate partial
derivatives, and recursive prefix updates), three-way Kronecker generalized-diagonalization normal
equations over commutative rings, and maximum-volume (`maxvol`) submatrix row-swap calculus.

## Main declarations

* `TensorTrain.fttCoreSlice`, `TensorTrain.fttPrefixMat`, `TensorTrain.fttSuffixMat`,
  `TensorTrain.fttEval`, `TensorTrain.fttQuadPrefixMat`,
  `TensorTrain.fttEval_eq_sum_eval_mul_prod`, `TensorTrain.fttCoreSlice_eq_slice_mapCore`,
  `TensorTrain.fttCoreSlice_pts_of_lagrange`, `TensorTrain.fttEval_pts_of_lagrange`,
  `TensorTrain.sum_prod_mul_fttEval_eq_fttQuadPrefixMat`.
* `TensorTrain.fttPrefixMat_succ_eq_of_eq_lt`, `TensorTrain.hasDerivAt_fttCoreSlice_apply`,
  `TensorTrain.deriv_fttCoreSlice_apply`, `TensorTrain.hasDerivAt_fttEval_update`,
  `TensorTrain.deriv_fttEval_update`, `TensorTrain.hasDerivAt_fttPrefixMat_succ_of_lt`,
  `TensorTrain.deriv_fttPrefixMat_succ_of_lt`, `TensorTrain.hasDerivAt_fttPrefixMat_succ_self`,
  `TensorTrain.deriv_fttPrefixMat_succ_self`.
* `Matrix.transpose_kronecker3`, `Matrix.mul_kronecker3_mul`, `Matrix.kronecker3_mulVec_mul`,
  `Matrix.kronecker3_sum_diagonal`, `Matrix.kronecker3_generalized_diag_eq`,
  `Matrix.kronecker3_generalized_diag_eq'`, `Matrix.kronecker3_normal_eq_iff`,
  `Matrix.existsUnique_kronecker3_normal_eq`.
* `Matrix.maxvolCoeff`, `Matrix.maxvolCoeff_submatrix_eq_one`, `Matrix.maxvolCoeff_mul_submatrix`,
  `Matrix.maxvolCoeff_mul_right`, `Matrix.det_submatrix_update_eq_maxvolCoeff_mul`,
  `Matrix.abs_det_submatrix_update_eq`, `Matrix.forall_abs_det_submatrix_update_le_iff`,
  `Matrix.forall_abs_det_submatrix_update_le_mul_iff`.
* `Matrix.exists_kronecker3_generalized_diag_fin_two`,
  `Matrix.exists_kronecker3_generalized_diag_ne_of_not_congr_one_fin_two`,
  `Matrix.exists_maxvolCoeff_abs_le_one_fin_two`, `Matrix.exists_maxvolCoeff_abs_gt_one_fin_two`,
  `TensorTrain.exists_fttEval_and_hasDerivAt_fin_two`.

## References

* Sergey Dolgov, Dante Kalise, Luca Saluzzi, *Data-driven Tensor Train Gradient Cross
  Approximation for Hamilton-Jacobi-Bellman Equations*, arXiv:2205.05109 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace TensorTrain

private lemma suffix_induction {d : ℕ} (P : (k : ℕ) → k ≤ d → Prop) (hd : P d le_rfl)
    (hstep : ∀ k (hk : k < d), P (k + 1) hk → P k hk.le) (k : ℕ) (hk : k ≤ d) : P k hk := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero => have hkd : k = d := by omega
            subst hkd; exact hd
  | succ m ih => have hlt : k < d := by omega
                 exact hstep k hlt (ih (k + 1) hlt (by omega))

/-! ### 1. Functional tensor-train cores, matrix-chain contractions, and Cartesian bridge -/

section FTTContractions
variable {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]

/-- The `p`-th functional tensor-train core matrix `∑ s, Φ p s x_p • H.slice p s`. -/
def fttCoreSlice (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (p : Fin d) (x_p : X p) :
    Matrix (Fin (r ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩)) (Fin (r ⟨p.val +
        1, Nat.succ_lt_succ p.isLt⟩)) R :=
  ∑ s : Fin (n p), Φ p s x_p • H.slice p s

/-- Definitional expansion of `TensorTrain.fttCoreSlice`. -/
theorem fttCoreSlice_def (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (p : Fin d) (x_p : X p) :
    fttCoreSlice Φ H p x_p = ∑ s : Fin (n p), Φ p s x_p • H.slice p s := by rfl

/-- Entrywise evaluation of `TensorTrain.fttCoreSlice`. -/
@[simp, grind =] theorem fttCoreSlice_apply (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (p : Fin d) (x_p : X p)
    (α : Fin (r ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩)) (β : Fin (r ⟨p.val +
        1, Nat.succ_lt_succ p.isLt⟩)) :
    fttCoreSlice Φ H p x_p α β = ∑ s : Fin (n p), Φ p s x_p * H.cores p α s β := by
  simp [fttCoreSlice, Matrix.sum_apply]

/-- Left-prefix functional matrix chain `G_0(x_0) * ⋯ * G_{k - 1}(x_{k - 1})` for `k ≤ d`. -/
def fttPrefixMat (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R) :
    (k : ℕ) → (hk : k ≤ d) → ((p : Fin d) → X p) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _ => 1
  | k + 1, hk, x =>
      fttPrefixMat Φ H k (Nat.le_of_succ_le hk) x * fttCoreSlice Φ H ⟨k, hk⟩ (x ⟨k, hk⟩)

/-- Base case `k = 0` of `TensorTrain.fttPrefixMat`. -/
@[simp, grind =] theorem fttPrefixMat_zero (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (h₀ : 0 ≤ d) (x : (p : Fin d) → X p) :
    fttPrefixMat Φ H 0 h₀ x = 1 := by rfl

/-- Step equation `k + 1` of `TensorTrain.fttPrefixMat`. -/
@[simp, grind =] theorem fttPrefixMat_succ (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k + 1 ≤ d) (x : (p : Fin d) → X p) :
    fttPrefixMat Φ H (k + 1) hk x =
      fttPrefixMat Φ H k (Nat.le_of_succ_le hk) x * fttCoreSlice Φ H ⟨k, hk⟩ (x ⟨k, hk⟩) := by rfl

/-- Right-suffix functional matrix chain `G_k(x_k) * ⋯ * G_{d - 1}(x_{d - 1})` for `k ≤ d`. -/
def fttSuffixMat (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨d, Nat.lt_succ_self d⟩)) R :=
  if hlt : k < d then fttCoreSlice Φ H ⟨k, hlt⟩ (x ⟨k, hlt⟩) * fttSuffixMat Φ H (k + 1) hlt x
  else Matrix.of fun α β ↦ if α.val = β.val then 1 else 0
termination_by d - k
decreasing_by omega

/-- Base case `k = d` of `TensorTrain.fttSuffixMat`. -/
@[simp, grind =] theorem fttSuffixMat_last (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (x : (p : Fin d) → X p) : fttSuffixMat Φ H d le_rfl x = 1 := by
  rw [fttSuffixMat]; ext α β; simp [Matrix.one_apply, Fin.ext_iff]

/-- Step equation of `TensorTrain.fttSuffixMat` for `k < d`. -/
@[simp, grind =] theorem fttSuffixMat_of_lt (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k < d) (x : (p : Fin d) → X p) :
    fttSuffixMat Φ H k hk.le x =
      fttCoreSlice Φ H ⟨k, hk⟩ (x ⟨k, hk⟩) * fttSuffixMat Φ H (k + 1) hk x := by
  rw [fttSuffixMat]; simp [hk]

/-- Split contraction identity: `fttPrefixMat k * fttSuffixMat k = fttPrefixMat d`. -/
theorem fttPrefixMat_mul_fttSuffixMat (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) :
    fttPrefixMat Φ H k hk x * fttSuffixMat Φ H k hk x = fttPrefixMat Φ H d le_rfl x := by
  refine suffix_induction (fun k hk ↦
      fttPrefixMat Φ H k hk x * fttSuffixMat Φ H k hk x = fttPrefixMat Φ H d le_rfl x)
    (by rw [fttSuffixMat_last, Matrix.mul_one]) (fun k hlt ih ↦ ?_) k hk
  rwa [fttSuffixMat_of_lt Φ H k hlt x, ← Matrix.mul_assoc, ← fttPrefixMat_succ Φ H k hlt x]

/-- Single-core split contraction isolating functional core `p` between prefix and suffix chains. -/
theorem fttPrefixMat_mul_fttCoreSlice_mul_fttSuffixMat (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (p : Fin d) (x : (q : Fin d) → X q) :
    fttPrefixMat Φ H p.val p.isLt.le x * fttCoreSlice Φ H p (x p) *
      fttSuffixMat Φ H (p.val + 1) p.isLt x = fttPrefixMat Φ H d le_rfl x := by
  rw [← fttPrefixMat_succ Φ H p.val p.isLt x]; exact fttPrefixMat_mul_fttSuffixMat Φ H (p.val +
      1) p.isLt x

/-- The `k`-th functional prefix matrix chain depends only on coordinates `q < k`. -/
theorem fttPrefixMat_eq_of_eq_lt (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) {x y : (p : Fin d) → X p}
    (h : ∀ q : Fin d, q.val < k → x q = y q) :
    fttPrefixMat Φ H k hk x = fttPrefixMat Φ H k hk y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fttPrefixMat_succ, fttPrefixMat_succ,
      ih (Nat.le_of_succ_le hk) (fun q hq ↦ h q (Nat.lt_succ_of_lt hq)),
      h ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- The `k`-th functional suffix matrix chain depends only on coordinates `q ≥ k`. -/
theorem fttSuffixMat_eq_of_eq_ge (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) {x y : (p : Fin d) → X p}
    (h : ∀ q : Fin d, k ≤ q.val → x q = y q) :
    fttSuffixMat Φ H k hk x = fttSuffixMat Φ H k hk y := by
  refine suffix_induction (fun k hk ↦ (∀ q : Fin d, k ≤ q.val → x q = y q) →
      fttSuffixMat Φ H k hk x = fttSuffixMat Φ H k hk y)
    (fun _ ↦ by simp) (fun k hlt ih h' ↦ ?_) k hk h
  rw [fttSuffixMat_of_lt Φ H k hlt x, fttSuffixMat_of_lt Φ H k hlt y, h' ⟨k, hlt⟩ le_rfl,
    ih (fun q hq ↦ h' q (Nat.le_of_succ_le hq))]

/-- Updating a coordinate `p ≥ k` leaves the `k`-th functional prefix matrix chain unchanged. -/
theorem fttPrefixMat_update_of_ge (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) {p : Fin d} (hkp : k ≤ p.val)
    (x : (q : Fin d) → X q) (v : X p) :
    fttPrefixMat Φ H k hk (Function.update x p v) = fttPrefixMat Φ H k hk x :=
  fttPrefixMat_eq_of_eq_lt Φ H k hk fun q hq ↦ by
    simp [Function.update, show q ≠ p from fun h ↦ by subst h; omega]

/-- Updating a coordinate `p < k` leaves the `k`-th functional suffix matrix chain unchanged. -/
theorem fttSuffixMat_update_of_lt (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) {p : Fin d} (hpk : p.val < k)
    (x : (q : Fin d) → X q) (v : X p) :
    fttSuffixMat Φ H k hk (Function.update x p v) = fttSuffixMat Φ H k hk x :=
  fttSuffixMat_eq_of_eq_ge Φ H k hk fun q hq ↦ by
    simp [Function.update, show q ≠ p from fun h ↦ by subst h; omega]

/-- Scalar evaluation of a functional tensor train extracting `(fttPrefixMat Φ H d le_rfl x) 0 0`.
-/
def fttEval [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (x : (p : Fin d) → X p) : R :=
  fttPrefixMat Φ H d le_rfl x ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩

/-- Definitional expansion of `TensorTrain.fttEval`. -/
theorem fttEval_def [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (x : (p : Fin d) → X p) :
    fttEval Φ H x =
      fttPrefixMat Φ H d le_rfl x ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Evaluating a functional tensor train via any split `k ≤ d` into prefix and suffix chains. -/
theorem fttEval_eq_fttPrefixMat_mul_fttSuffixMat [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (x : (p : Fin d) → X p) :
    fttEval Φ H x = (fttPrefixMat Φ H k hk x * fttSuffixMat Φ H k hk x)
      ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [fttEval_def, fttPrefixMat_mul_fttSuffixMat Φ H k hk x]

/-- Evaluating a functional tensor train by isolating functional core `p` between prefix/suffix. -/
theorem fttEval_eq_prefix_core_suffix [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R) (p : Fin d)
    (x : (q : Fin d) → X q) :
    fttEval Φ H x =
      (fttPrefixMat Φ H p.val p.isLt.le x * fttCoreSlice Φ H p (x p) * fttSuffixMat Φ H (p.val +
          1) p.isLt x)
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [fttEval_def, fttPrefixMat_mul_fttCoreSlice_mul_fttSuffixMat Φ H p x]

end FTTContractions

section CartesianAndQuadrature
variable {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
  [CommSemiring R]

private def finSnocEquiv {m : ℕ} (α : Fin (m + 1) → Type*) :
    (((p : Fin m) → α p.castSucc) × α (Fin.last m)) ≃ ((p : Fin (m + 1)) → α p) where
  toFun us := Fin.snoc us.1 us.2
  invFun i := (Fin.init i, i (Fin.last m))
  left_inv := fun ⟨u, s⟩ ↦ Prod.ext (funext fun p ↦ Fin.snoc_castSucc s u p) (Fin.snoc_last s u)
  right_inv i := Fin.snoc_init_self i

@[simp] private lemma finSnocEquiv_apply {m : ℕ} {α : Fin (m + 1) → Type*}
    (u : (p : Fin m) → α p.castSucc) (s : α (Fin.last m)) :
    finSnocEquiv α (u, s) = Fin.snoc u s := rfl

private def initTT {m : ℕ} {n : Fin (m + 1) → ℕ} {r : Fin (m + 2) → ℕ}
    (H : TTDecomposition (m + 1) n r R) :
    TTDecomposition m (fun p ↦ n p.castSucc) (fun k ↦ r k.castSucc) R where
  cores p α s β := H.cores p.castSucc α s β

private lemma prefixMat_initTT {m : ℕ} {n : Fin (m + 1) → ℕ} {r : Fin (m + 2) → ℕ}
    (H : TTDecomposition (m + 1) n r R) (k : ℕ) (hk : k ≤ m)
    (i : (p : Fin (m + 1)) → Fin (n p)) :
    (initTT H).prefixMat k hk (fun p ↦ i p.castSucc) = H.prefixMat k (Nat.le_succ_of_le hk) i := by
  induction k with
  | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
  | succ k ih =>
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk)]
    congr 1; ext α β; simp [initTT]

private lemma fttPrefixMat_initTT {m : ℕ} {X : Fin (m + 1) → Type*} {n : Fin (m + 1) → ℕ}
    {r : Fin (m + 2) → ℕ} (Φ : (p : Fin (m + 1)) → Fin (n p) → X p → R)
    (H : TTDecomposition (m + 1) n r R) (k : ℕ) (hk : k ≤ m) (x : (p : Fin (m + 1)) → X p) :
    fttPrefixMat (fun p ↦ Φ p.castSucc) (initTT H) k hk (fun p ↦ x p.castSucc) =
      fttPrefixMat Φ H k (Nat.le_succ_of_le hk) x := by
  induction k with
  | zero => rw [fttPrefixMat_zero, fttPrefixMat_zero]
  | succ k ih =>
    rw [fttPrefixMat_succ, fttPrefixMat_succ, ih (Nat.le_of_succ_le hk)]
    congr 1; ext α β; simp [initTT]

private lemma fttPrefixMat_full_eq_sum :
    ∀ {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
      (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
      (x : (p : Fin d) → X p),
      fttPrefixMat Φ H d le_rfl x =
        ∑ i : (p : Fin d) → Fin (n p), (∏ p : Fin d, Φ p (i p) (x p)) • H.prefixMat d le_rfl i
  | 0, _, _, _, Φ, H, x => by rw [fttPrefixMat_zero, Fintype.sum_unique]; simp
  | m + 1, _, n, _, Φ, H, x => by
    rw [fttPrefixMat_succ, ← fttPrefixMat_initTT Φ H m le_rfl x, fttPrefixMat_full_eq_sum,
      fttCoreSlice_def, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Finset.sum_product', ← (finSnocEquiv (fun p ↦ Fin (n p))).sum_comp]
    refine Finset.sum_congr rfl fun ⟨u, s⟩ _ ↦ ?_
    simp only [finSnocEquiv_apply]; congr 1
    · rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rfl
    · rw [TTDecomposition.prefixMat_succ,
        ← prefixMat_initTT H m le_rfl (Fin.snoc (α := fun p ↦ Fin (n p)) u s)]
      exact congr_arg₂ (· * ·)
        ((initTT H).prefixMat_eq_of_eq_lt m le_rfl fun p _ ↦
          (Fin.snoc_castSucc (α := fun p ↦ Fin (n p)) s u p).symm)
        (congr_arg (H.slice ⟨m, Nat.lt_succ_self m⟩)
          (Fin.snoc_last (α := fun p ↦ Fin (n p)) s u).symm)

/-- **Cartesian / discrete TT expansion bridge**: over any commutative semiring `R`, `fttEval Φ H x`
equals the multivariate tensor-product basis expansion with coefficients `H.eval i`. -/
theorem fttEval_eq_sum_eval_mul_prod [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (x : (p : Fin d) → X p) :
    fttEval Φ H x = ∑ i : (p : Fin d) → Fin (n p), H.eval i * ∏ p : Fin d, Φ p (i p) (x p) := by
  rw [fttEval_def, fttPrefixMat_full_eq_sum Φ H x, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm, TTDecomposition.eval_def]

/-- **Vandermonde mode-map bridge**: for collocation nodes `pts : Fin (n p) → X p` with univariate
Vandermonde matrix `V j s = Φ p s (pts j)`, `fttCoreSlice Φ H p (pts j)` equals
`(H.mapCore p V).slice p j`. -/
theorem fttCoreSlice_eq_slice_mapCore (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (p : Fin d) (pts : Fin (n p) → X p) (j : Fin (n p)) :
    fttCoreSlice Φ H p (pts j) =
      (H.mapCore p (Matrix.of fun j' s ↦ Φ p s (pts j'))).slice p j := by
  rw [H.slice_mapCore_same, fttCoreSlice_def]; rfl

/-- **Lagrange collocation core identity**: if `Φ p s (pts j) = if j = s then 1 else 0`, evaluating
the `p`-th functional core at `pts j` recovers the discrete slice `H.slice p j`. -/
theorem fttCoreSlice_pts_of_lagrange (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (p : Fin d) {pts : Fin (n p) → X p}
    (hlag : ∀ j s : Fin (n p), Φ p s (pts j) = if j = s then 1 else 0) (j : Fin (n p)) :
    fttCoreSlice Φ H p (pts j) = H.slice p j := by rw [fttCoreSlice_def]; simp [hlag]

/-- **Lagrange collocation tensor evaluation identity**: if each univariate basis `Φ p` is
Lagrangian on `pts p`, then `fttEval Φ H (fun p ↦ pts p (i p)) = H.eval i`. -/
theorem fttEval_pts_of_lagrange [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    {pts : (p : Fin d) → Fin (n p) → X p}
    (hlag : ∀ (p : Fin d) (j s : Fin (n p)), Φ p s (pts p j) = if j = s then 1 else 0)
    (i : (p : Fin d) → Fin (n p)) :
    fttEval Φ H (fun p ↦ pts p (i p)) = H.eval i := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d),
      fttPrefixMat Φ H k hk (fun p ↦ pts p (i p)) = H.prefixMat k hk i := fun k hk ↦ by
    induction k with
    | zero => rw [fttPrefixMat_zero, TTDecomposition.prefixMat_zero]
    | succ k ih =>
      rw [fttPrefixMat_succ, TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk),
        fttCoreSlice_pts_of_lagrange Φ H ⟨k, hk⟩ (hlag ⟨k, hk⟩) (i ⟨k, hk⟩)]
  rw [fttEval_def, TTDecomposition.eval_def, hpref d le_rfl]

/-- Prefix matrix-chain product of integrated univariate functional cores for `k ≤ d`. -/
def fttQuadPrefixMat {q : Fin d → ℕ} (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (pts : (p : Fin d) → Fin (q p) → X p)
    (w : (p : Fin d) → Fin (q p) → R) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _ => 1
  | k + 1, hk => fttQuadPrefixMat Φ H pts w k (Nat.le_of_succ_le hk) *
      ∑ m : Fin (q ⟨k, hk⟩), w ⟨k, hk⟩ m • fttCoreSlice Φ H ⟨k, hk⟩ (pts ⟨k, hk⟩ m)

/-- Base case `k = 0` of `TensorTrain.fttQuadPrefixMat`. -/
@[simp, grind =] theorem fttQuadPrefixMat_zero {q : Fin d → ℕ}
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (pts : (p : Fin d) → Fin (q p) → X p) (w : (p : Fin d) → Fin (q p) → R) (h₀ : 0 ≤ d) :
    fttQuadPrefixMat Φ H pts w 0 h₀ = 1 := by rfl

/-- Step equation `k + 1` of `TensorTrain.fttQuadPrefixMat`. -/
@[simp, grind =] theorem fttQuadPrefixMat_succ {q : Fin d → ℕ}
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (pts : (p : Fin d) → Fin (q p) → X p) (w : (p : Fin d) → Fin (q p) → R)
    (k : ℕ) (hk : k + 1 ≤ d) :
    fttQuadPrefixMat Φ H pts w (k + 1) hk = fttQuadPrefixMat Φ H pts w k (Nat.le_of_succ_le hk) *
      ∑ m : Fin (q ⟨k, hk⟩), w ⟨k, hk⟩ m • fttCoreSlice Φ H ⟨k, hk⟩ (pts ⟨k, hk⟩ m) := by rfl

private lemma fttQuadPrefixMat_initTT {m : ℕ} {X : Fin (m + 1) → Type*} {n q : Fin (m + 1) → ℕ}
    {r : Fin (m + 2) → ℕ} (Φ : (p : Fin (m + 1)) → Fin (n p) → X p → R)
    (H : TTDecomposition (m + 1) n r R) (pts : (p : Fin (m + 1)) → Fin (q p) → X p)
    (w : (p : Fin (m + 1)) → Fin (q p) → R) (k : ℕ) (hk : k ≤ m) :
    fttQuadPrefixMat (fun p ↦ Φ p.castSucc) (initTT H) (fun p ↦ pts p.castSucc)
        (fun p ↦ w p.castSucc) k hk = fttQuadPrefixMat Φ H pts w k (Nat.le_succ_of_le hk) := by
  induction k with
  | zero => rw [fttQuadPrefixMat_zero, fttQuadPrefixMat_zero]
  | succ k ih =>
    rw [fttQuadPrefixMat_succ, fttQuadPrefixMat_succ, ih (Nat.le_of_succ_le hk)]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1; ext α β; simp [initTT]

private lemma fttQuadPrefixMat_full_eq_sum :
    ∀ {d : ℕ} {X : Fin d → Type*} {n q : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
      (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
      (pts : (p : Fin d) → Fin (q p) → X p) (w : (p : Fin d) → Fin (q p) → R),
      fttQuadPrefixMat Φ H pts w d le_rfl = ∑ idx : (p : Fin d) → Fin (q p),
        (∏ p : Fin d, w p (idx p)) • fttPrefixMat Φ H d le_rfl (fun p ↦ pts p (idx p))
  | 0, _, _, _, _, Φ, H, pts, w => by rw [fttQuadPrefixMat_zero, Fintype.sum_unique]; simp
  | m + 1, _, _, q, _, Φ, H, pts, w => by
    rw [fttQuadPrefixMat_succ, ← fttQuadPrefixMat_initTT Φ H pts w m le_rfl,
      fttQuadPrefixMat_full_eq_sum, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Finset.sum_product', ← (finSnocEquiv (fun p ↦ Fin (q p))).sum_comp]
    refine Finset.sum_congr rfl fun ⟨u, s⟩ _ ↦ ?_
    simp only [finSnocEquiv_apply]; congr 1
    · rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rfl
    · rw [fttPrefixMat_succ, ← fttPrefixMat_initTT Φ H m le_rfl]
      exact congr_arg₂ (· * ·)
        (fttPrefixMat_eq_of_eq_lt _ _ m le_rfl fun p _ ↦
          congr_arg (pts p.castSucc) (Fin.snoc_castSucc (α := fun p ↦ Fin (q p)) s u p).symm)
        (congr_arg (fttCoreSlice Φ H ⟨m, Nat.lt_succ_self m⟩ ∘ pts ⟨m, Nat.lt_succ_self m⟩)
          (Fin.snoc_last (α := fun p ↦ Fin (q p)) s u).symm)

/-- **Tensor-product quadrature factorization**: the `d`-dimensional tensor-product quadrature sum
of `fttEval Φ H` equals the `(0, 0)` entry of `fttQuadPrefixMat Φ H pts w d le_rfl`. -/
theorem sum_prod_mul_fttEval_eq_fttQuadPrefixMat {q : Fin d → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TTDecomposition d n r R)
    (pts : (p : Fin d) → Fin (q p) → X p) (w : (p : Fin d) → Fin (q p) → R) :
    (∑ idx : (p : Fin d) → Fin (q p),
      (∏ p : Fin d, w p (idx p)) * fttEval Φ H (fun p ↦ pts p (idx p))) =
      fttQuadPrefixMat Φ H pts w d le_rfl
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [fttQuadPrefixMat_full_eq_sum Φ H pts w, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, fttEval_def]

end CartesianAndQuadrature

/-! ### 2. Exact univariate partial derivatives and recursive prefix updates -/

section FTTDerivatives

/-- **Recursive prefix core evaluation update**: if `y` agrees with `x` on coordinates `< k` and
`y ⟨k, hk⟩ = z`, then `fttPrefixMat Φ H (k + 1) hk y` factors as
`fttPrefixMat Φ H k _ x * fttCoreSlice Φ H ⟨k, hk⟩ z`. -/
theorem fttPrefixMat_succ_eq_of_eq_lt {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R] (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (H : TTDecomposition d n r R) (k : ℕ) (hk : k + 1 ≤ d) {x y : (p : Fin d) → X p}
    {z : X ⟨k, hk⟩} (hx : ∀ q : Fin d, q.val < k → y q = x q) (hz : y ⟨k, hk⟩ = z) :
    fttPrefixMat Φ H (k + 1) hk y =
      fttPrefixMat Φ H k (Nat.le_of_succ_le hk) x * fttCoreSlice Φ H ⟨k, hk⟩ z := by
  rw [fttPrefixMat_succ, fttPrefixMat_eq_of_eq_lt Φ H k (Nat.le_of_succ_le hk) hx, hz]

section NormedField
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **Univariate derivative of a functional TT core slice**: if each `Φ k s` has derivative `Φ' s`
at `x_k`, then `t ↦ fttCoreSlice Φ H k t α β` has derivative `(∑ s, Φ' s • H.slice k s) α β`. -/
theorem hasDerivAt_fttCoreSlice_apply (Φ : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜)
    (H : TTDecomposition d n r 𝕜) (k : Fin d) {Φ' : Fin (n k) → 𝕜} {x_k : 𝕜}
    (hΦ : ∀ s : Fin (n k), HasDerivAt (Φ k s) (Φ' s) x_k)
    (α : Fin (r ⟨k.val, Nat.lt_succ_of_le k.isLt.le⟩)) (β : Fin (r ⟨k.val +
        1, Nat.succ_lt_succ k.isLt⟩)) :
    HasDerivAt (fun t ↦ fttCoreSlice Φ H k t α β) ((∑ s, Φ' s • H.slice k s) α β) x_k := by
  simp only [fttCoreSlice_apply, Matrix.sum_apply, Matrix.smul_apply, TTDecomposition.slice_apply,
    smul_eq_mul]
  exact HasDerivAt.fun_sum fun s _ ↦ (hΦ s).mul_const (H.cores k α s β)

/-- `deriv` form of `TensorTrain.hasDerivAt_fttCoreSlice_apply`. -/
theorem deriv_fttCoreSlice_apply (Φ : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜)
    (H : TTDecomposition d n r 𝕜) (k : Fin d) {Φ' : Fin (n k) → 𝕜} {x_k : 𝕜}
    (hΦ : ∀ s : Fin (n k), HasDerivAt (Φ k s) (Φ' s) x_k)
    (α : Fin (r ⟨k.val, Nat.lt_succ_of_le k.isLt.le⟩)) (β : Fin (r ⟨k.val +
        1, Nat.succ_lt_succ k.isLt⟩)) :
    deriv (fun t ↦ fttCoreSlice Φ H k t α β) x_k = (∑ s : Fin (n k), Φ' s • H.slice k s) α β :=
  (hasDerivAt_fttCoreSlice_apply Φ H k hΦ α β).deriv

/-- **Exact univariate partial derivative of `fttEval`**: varying coordinate `k` around `x`
differentiates only the `k`-th functional core inside the prefix–core–suffix matrix chain. -/
theorem hasDerivAt_fttEval_update [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜) (H : TTDecomposition d n r 𝕜) (k : Fin d)
    (x : Fin d → 𝕜) {Φ' : Fin (n k) → 𝕜} (hΦ : ∀ s : Fin (n k), HasDerivAt (Φ k s) (Φ' s) (x k)) :
    HasDerivAt (fun t ↦ fttEval Φ H (Function.update x k t))
      ((fttPrefixMat Φ H k.val k.isLt.le x * (∑ s : Fin (n k), Φ' s • H.slice k s) *
          fttSuffixMat Φ H (k.val + 1) k.isLt x)
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩) (x k) := by
  let z0 : Fin (r ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, NeZero.pos (r 0)⟩
  let zd : Fin (r ⟨d, Nat.lt_succ_self d⟩) := ⟨0, NeZero.pos (r (Fin.last d))⟩
  have hfun : (fun t ↦ fttEval Φ H (Function.update x k t)) = fun t ↦ ∑ α, ∑ β,
      fttPrefixMat Φ H k.val k.isLt.le x z0 α * fttCoreSlice Φ H k t α β *
        fttSuffixMat Φ H (k.val + 1) k.isLt x β zd := by
    ext t; rw [fttEval_eq_prefix_core_suffix Φ H k (Function.update x k t),
      fttPrefixMat_update_of_ge Φ H k.val k.isLt.le le_rfl x t,
      fttSuffixMat_update_of_lt Φ H (k.val +
          1) k.isLt (Nat.lt_succ_self k.val) x t, Function.update_self]
    simp only [Matrix.mul_apply, Finset.sum_mul, z0, zd]; rw [Finset.sum_comm]
  have htarget : ((fttPrefixMat Φ H k.val k.isLt.le x * (∑ s : Fin (n k), Φ' s • H.slice k s) *
      fttSuffixMat Φ H (k.val + 1) k.isLt x) z0 zd) =
          ∑ α, ∑ β, fttPrefixMat Φ H k.val k.isLt.le x z0 α *
        ((∑ s : Fin (n k), Φ' s • H.slice k s) α β) * fttSuffixMat Φ H (k.val +
            1) k.isLt x β zd := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hfun, htarget]
  exact HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun β _ ↦
    ((hasDerivAt_fttCoreSlice_apply Φ H k hΦ α β).const_mul _).mul_const _

/-- `deriv` form of `TensorTrain.hasDerivAt_fttEval_update`. -/
theorem deriv_fttEval_update [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜) (H : TTDecomposition d n r 𝕜) (k : Fin d)
    (x : Fin d → 𝕜) {Φ' : Fin (n k) → 𝕜} (hΦ : ∀ s : Fin (n k), HasDerivAt (Φ k s) (Φ' s) (x k)) :
    deriv (fun t ↦ fttEval Φ H (Function.update x k t)) (x k) =
      (fttPrefixMat Φ H k.val k.isLt.le x * (∑ s : Fin (n k), Φ' s • H.slice k s) *
          fttSuffixMat Φ H (k.val + 1) k.isLt x)
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ :=
  (hasDerivAt_fttEval_update Φ H k x hΦ).deriv

/-- **Recursive prefix derivative update for `i < k`**: if every entry `(α, γ)` of
`t ↦ fttPrefixMat Φ H k _ (Function.update x i t)` has derivative `P' α γ` at `x i`, and `y` agrees
with `x` on `< k` with `y ⟨k, hk⟩ = z`, then `t ↦ fttPrefixMat Φ H (k + 1) hk (update y i t) α β`
has derivative `(P' * fttCoreSlice Φ H ⟨k, hk⟩ z) α β` at `x i`. -/
theorem hasDerivAt_fttPrefixMat_succ_of_lt (Φ : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜)
    (H : TTDecomposition d n r 𝕜) (k : ℕ) (hk : k + 1 ≤ d) {i : Fin d} (hik : i.val < k)
    {x y : Fin d → 𝕜} {z : 𝕜} (hx : ∀ q : Fin d, q.val < k → y q = x q) (hz : y ⟨k, hk⟩ = z)
    {P' : Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩))
      (Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)) 𝕜}
    (hP : ∀ α γ, HasDerivAt
      (fun t ↦ fttPrefixMat Φ H k (Nat.le_of_succ_le hk) (Function.update x i t) α γ)
      (P' α γ) (x i))
    (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    HasDerivAt (fun t ↦ fttPrefixMat Φ H (k + 1) hk (Function.update y i t) α β)
      ((P' * fttCoreSlice Φ H ⟨k, hk⟩ z) α β) (x i) := by
  have hik_ne : (⟨k, hk⟩ : Fin d) ≠ i := fun h ↦ by
    have hv : k = i.val := congr_arg Fin.val h
    omega
  have hfun : (fun t ↦ fttPrefixMat Φ H (k + 1) hk (Function.update y i t) α β) = fun t ↦ ∑ γ,
      fttPrefixMat Φ H k (Nat.le_of_succ_le hk) (Function.update x i t) α γ *
        fttCoreSlice Φ H ⟨k, hk⟩ z γ β := by
    ext t
    have heq_lt : ∀ q : Fin d, q.val < k → Function.update y i t q = Function.update x i t q := by
      intro q hq; by_cases hqi : q = i
      · subst hqi; simp
      · simp [Function.update, hqi, hx q hq]
    rw [fttPrefixMat_succ_eq_of_eq_lt Φ H k hk heq_lt
      (by rw [Function.update_of_ne hik_ne, hz]), Matrix.mul_apply]
  rw [hfun, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun γ _ ↦ (hP α γ).mul_const (fttCoreSlice Φ H ⟨k, hk⟩ z γ β)

/-- `deriv` form of `TensorTrain.hasDerivAt_fttPrefixMat_succ_of_lt`. -/
theorem deriv_fttPrefixMat_succ_of_lt (Φ : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜)
    (H : TTDecomposition d n r 𝕜) (k : ℕ) (hk : k + 1 ≤ d) {i : Fin d} (hik : i.val < k)
    {x y : Fin d → 𝕜} {z : 𝕜} (hx : ∀ q : Fin d, q.val < k → y q = x q) (hz : y ⟨k, hk⟩ = z)
    {P' : Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩))
      (Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)) 𝕜}
    (hP : ∀ α γ, HasDerivAt
      (fun t ↦ fttPrefixMat Φ H k (Nat.le_of_succ_le hk) (Function.update x i t) α γ)
      (P' α γ) (x i))
    (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    deriv (fun t ↦ fttPrefixMat Φ H (k + 1) hk (Function.update y i t) α β) (x i) =
      (P' * fttCoreSlice Φ H ⟨k, hk⟩ z) α β :=
  (hasDerivAt_fttPrefixMat_succ_of_lt Φ H k hk hik hx hz hP α β).deriv

/-- **Recursive prefix derivative update at `i = k`**: if `y` agrees with `x` on `< k` and each
`Φ ⟨k, hk⟩ s` has derivative `Φ' s` at `z`, then
`t ↦ fttPrefixMat Φ H (k + 1) hk (Function.update y ⟨k, hk⟩ t) α β` has derivative
`(fttPrefixMat Φ H k _ x * ∑ s, Φ' s • H.slice ⟨k, hk⟩ s) α β` at `z`. -/
theorem hasDerivAt_fttPrefixMat_succ_self (Φ : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜)
    (H : TTDecomposition d n r 𝕜) (k : ℕ) (hk : k + 1 ≤ d) {x y : Fin d → 𝕜} {z : 𝕜}
    (hx : ∀ q : Fin d, q.val < k → y q = x q) {Φ' : Fin (n ⟨k, hk⟩) → 𝕜}
    (hΦ : ∀ s : Fin (n ⟨k, hk⟩), HasDerivAt (Φ ⟨k, hk⟩ s) (Φ' s) z)
    (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    HasDerivAt (fun t ↦ fttPrefixMat Φ H (k + 1) hk (Function.update y ⟨k, hk⟩ t) α β)
      ((fttPrefixMat Φ H k (Nat.le_of_succ_le hk) x *
        ∑ s : Fin (n ⟨k, hk⟩), Φ' s • H.slice ⟨k, hk⟩ s) α β) z := by
  have hfun : (fun t ↦ fttPrefixMat Φ H (k + 1) hk (Function.update y ⟨k, hk⟩ t) α β) = fun t ↦
      ∑ γ, fttPrefixMat Φ H k (Nat.le_of_succ_le hk) x α γ * fttCoreSlice Φ H ⟨k, hk⟩ t γ β := by
    ext t
    have heq_lt : ∀ q : Fin d, q.val < k → Function.update y ⟨k, hk⟩ t q = x q := fun q hq ↦ by
      rw [Function.update_of_ne (fun h ↦ by have hv : q.val = k := congr_arg Fin.val h; omega),
        hx q hq]
    rw [fttPrefixMat_succ_eq_of_eq_lt Φ H k hk heq_lt (Function.update_self ⟨k, hk⟩ t y),
      Matrix.mul_apply]
  rw [hfun, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun γ _ ↦ (hasDerivAt_fttCoreSlice_apply Φ H ⟨k, hk⟩ hΦ γ β).const_mul _

/-- `deriv` form of `TensorTrain.hasDerivAt_fttPrefixMat_succ_self`. -/
theorem deriv_fttPrefixMat_succ_self (Φ : (p : Fin d) → Fin (n p) → 𝕜 → 𝕜)
    (H : TTDecomposition d n r 𝕜) (k : ℕ) (hk : k + 1 ≤ d) {x y : Fin d → 𝕜} {z : 𝕜}
    (hx : ∀ q : Fin d, q.val < k → y q = x q) {Φ' : Fin (n ⟨k, hk⟩) → 𝕜}
    (hΦ : ∀ s : Fin (n ⟨k, hk⟩), HasDerivAt (Φ ⟨k, hk⟩ s) (Φ' s) z)
    (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    deriv (fun t ↦ fttPrefixMat Φ H (k + 1) hk (Function.update y ⟨k, hk⟩ t) α β) z =
      (fttPrefixMat Φ H k (Nat.le_of_succ_le hk) x *
        ∑ s : Fin (n ⟨k, hk⟩), Φ' s • H.slice ⟨k, hk⟩ s) α β :=
  (hasDerivAt_fttPrefixMat_succ_self Φ H k hk hx hΦ α β).deriv

end NormedField

end FTTDerivatives

end TensorTrain

namespace Matrix

open scoped Kronecker Ring

/-! ### 3. Three-way Kronecker products and generalized-diagonalization normal equations -/

section Kronecker3

/-- Transpose of a three-factor Kronecker product `(A₁ ⊗ₖ A₂) ⊗ₖ A₃`. -/
theorem transpose_kronecker3 {R l₁ m₁ l₂ m₂ l₃ m₃ : Type*} [Mul R]
    (A₁ : Matrix l₁ m₁ R) (A₂ : Matrix l₂ m₂ R) (A₃ : Matrix l₃ m₃ R) :
    ((A₁ ⊗ₖ A₂) ⊗ₖ A₃)ᵀ = (A₁ᵀ ⊗ₖ A₂ᵀ) ⊗ₖ A₃ᵀ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩; rfl

/-- Mixed-product law for three-factor Kronecker products over a commutative semiring. -/
theorem mul_kronecker3_mul {R l₁ m₁ n₁ l₂ m₂ n₂ l₃ m₃ n₃ : Type*} [CommSemiring R]
    [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (A₁ : Matrix l₁ m₁ R) (A₂ : Matrix l₂ m₂ R) (A₃ : Matrix l₃ m₃ R)
    (B₁ : Matrix m₁ n₁ R) (B₂ : Matrix m₂ n₂ R) (B₃ : Matrix m₃ n₃ R) :
    ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) * ((B₁ ⊗ₖ B₂) ⊗ₖ B₃) = ((A₁ * B₁) ⊗ₖ (A₂ * B₂)) ⊗ₖ (A₃ * B₃) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]

/-- Action of `(A₁ ⊗ₖ A₂) ⊗ₖ A₃` on a three-way decomposable vector over a commutative semiring. -/
theorem kronecker3_mulVec_mul {R l₁ m₁ l₂ m₂ l₃ m₃ : Type*} [CommSemiring R]
    [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (A₁ : Matrix l₁ m₁ R) (A₂ : Matrix l₂ m₂ R) (A₃ : Matrix l₃ m₃ R)
    (u₁ : m₁ → R) (u₂ : m₂ → R) (u₃ : m₃ → R) :
    ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) *ᵥ (fun ijk ↦ u₁ ijk.1.1 * u₂ ijk.1.2 * u₃ ijk.2) =
      fun ijk ↦ (A₁ *ᵥ u₁) ijk.1.1 * (A₂ *ᵥ u₂) ijk.1.2 * (A₃ *ᵥ u₃) ijk.2 := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  calc ∑ j₁, ∑ j₂, ∑ j₃, A₁ i₁ j₁ * A₂ i₂ j₂ * A₃ i₃ j₃ * (u₁ j₁ * u₂ j₂ * u₃ j₃)
      = ∑ j₁, A₁ i₁ j₁ * u₁ j₁ * (∑ j₂, A₂ i₂ j₂ * u₂ j₂ * (∑ j₃, A₃ i₃ j₃ * u₃ j₃)) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j₃ _ ↦ by ring
    _ = ((∑ j₁, A₁ i₁ j₁ * u₁ j₁) * ∑ j₂, A₂ i₂ j₂ * u₂ j₂) * ∑ j₃, A₃ i₃ j₃ * u₃ j₃ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]

section GeneralizedDiag
variable {R m₁ m₂ m₃ : Type*}

/-- Diagonal representation of `(L₁ ⊗ₖ L₂) ⊗ₖ 1 + (L₁ ⊗ₖ 1) ⊗ₖ L₃ + (1 ⊗ₖ L₂) ⊗ₖ L₃` for
`L_* = diagonal d_*`. -/
theorem kronecker3_sum_diagonal [CommSemiring R]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃] (d₁ : m₁ → R) (d₂ : m₂ → R) (d₃ : m₃ → R) :
    ((diagonal d₁ ⊗ₖ diagonal d₂) ⊗ₖ (1 : Matrix m₃ m₃ R) +
      (diagonal d₁ ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ diagonal d₃ +
      ((1 : Matrix m₁ m₁ R) ⊗ₖ diagonal d₂) ⊗ₖ diagonal d₃) =
      diagonal (fun ijk : (m₁ × m₂) × m₃ ↦
        d₁ ijk.1.1 * d₂ ijk.1.2 + d₁ ijk.1.1 * d₃ ijk.2 + d₂ ijk.1.2 * d₃ ijk.2) := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;> simp [hi, hj, hk]

private lemma gram_congr_one [CommRing R] [Fintype m₁] [DecidableEq m₁]
    {A V : Matrix m₁ m₁ R} (hV : Vᵀ * A * V = 1) : A * V * Vᵀ * A = A := by
  calc A * V * Vᵀ * A = A * (V * (Vᵀ * A)) := by simp only [Matrix.mul_assoc]
    _ = A * 1 := by rw [mul_eq_one_comm.mp hV]
    _ = A := Matrix.mul_one A

private lemma gram_congr_pencil [CommRing R] [Fintype m₁] [DecidableEq m₁]
    {A M V L : Matrix m₁ m₁ R} (hV : Vᵀ * A * V = 1) (hMV : M * V = A * V * L) :
    A * V * L * Vᵀ * A = M := by
  calc A * V * L * Vᵀ * A = (M * V) * (Vᵀ * A) := by rw [← hMV, Matrix.mul_assoc]
    _ = M * (V * (Vᵀ * A)) := by rw [Matrix.mul_assoc]
    _ = M * 1 := by rw [mul_eq_one_comm.mp hV]
    _ = M := Matrix.mul_one M

/-- **Generalized diagonalization of three-mode Kronecker normal-equation pencils** over any
commutative ring `R` under `V_*ᵀ * A_* * V_* = 1` and `M_* * V_* = A_* * V_* * L_*`. -/
theorem kronecker3_generalized_diag_eq [CommRing R]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
    {A₁ M₁ V₁ L₁ : Matrix m₁ m₁ R} {A₂ M₂ V₂ L₂ : Matrix m₂ m₂ R} {A₃ M₃ V₃ L₃ : Matrix m₃ m₃ R}
    (hV₁ : V₁ᵀ * A₁ * V₁ = 1) (hM₁ : M₁ * V₁ = A₁ * V₁ * L₁)
    (hV₂ : V₂ᵀ * A₂ * V₂ = 1) (hM₂ : M₂ * V₂ = A₂ * V₂ * L₂)
    (hV₃ : V₃ᵀ * A₃ * V₃ = 1) (hM₃ : M₃ * V₃ = A₃ * V₃ * L₃) :
    ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) * ((V₁ ⊗ₖ V₂) ⊗ₖ V₃) *
        ((L₁ ⊗ₖ L₂) ⊗ₖ (1 : Matrix m₃ m₃ R) + (L₁ ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ L₃ +
          ((1 : Matrix m₁ m₁ R) ⊗ₖ L₂) ⊗ₖ L₃) *
        ((V₁ᵀ ⊗ₖ V₂ᵀ) ⊗ₖ V₃ᵀ) * ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) =
      (M₁ ⊗ₖ M₂) ⊗ₖ A₃ + (M₁ ⊗ₖ A₂) ⊗ₖ M₃ + (A₁ ⊗ₖ M₂) ⊗ₖ M₃ := by
  have hterm (X₁ : Matrix m₁ m₁ R) (X₂ : Matrix m₂ m₂ R) (X₃ : Matrix m₃ m₃ R) :
      ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) * ((V₁ ⊗ₖ V₂) ⊗ₖ V₃) * ((X₁ ⊗ₖ X₂) ⊗ₖ X₃) *
          ((V₁ᵀ ⊗ₖ V₂ᵀ) ⊗ₖ V₃ᵀ) * ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) =
        ((A₁ * V₁ * X₁ * V₁ᵀ * A₁) ⊗ₖ (A₂ * V₂ * X₂ * V₂ᵀ * A₂)) ⊗ₖ
          (A₃ * V₃ * X₃ * V₃ᵀ * A₃) := by simp only [mul_kronecker3_mul]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.add_mul, hterm L₁ L₂ 1, hterm L₁ 1 L₃, hterm 1 L₂ L₃]
  simp only [Matrix.mul_one, gram_congr_one hV₁, gram_congr_one hV₂, gram_congr_one hV₃,
    gram_congr_pencil hV₁ hM₁, gram_congr_pencil hV₂ hM₂, gram_congr_pencil hV₃ hM₃]

/-- Reordered summand form `(A₁ ⊗ₖ M₂) ⊗ₖ M₃ + (M₁ ⊗ₖ A₂) ⊗ₖ M₃ + (M₁ ⊗ₖ M₂) ⊗ₖ A₃` of
`Matrix.kronecker3_generalized_diag_eq`. -/
theorem kronecker3_generalized_diag_eq' [CommRing R]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
    {A₁ M₁ V₁ L₁ : Matrix m₁ m₁ R} {A₂ M₂ V₂ L₂ : Matrix m₂ m₂ R} {A₃ M₃ V₃ L₃ : Matrix m₃ m₃ R}
    (hV₁ : V₁ᵀ * A₁ * V₁ = 1) (hM₁ : M₁ * V₁ = A₁ * V₁ * L₁)
    (hV₂ : V₂ᵀ * A₂ * V₂ = 1) (hM₂ : M₂ * V₂ = A₂ * V₂ * L₂)
    (hV₃ : V₃ᵀ * A₃ * V₃ = 1) (hM₃ : M₃ * V₃ = A₃ * V₃ * L₃) :
    ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) * ((V₁ ⊗ₖ V₂) ⊗ₖ V₃) *
        (((1 : Matrix m₁ m₁ R) ⊗ₖ L₂) ⊗ₖ L₃ + (L₁ ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ L₃ +
          (L₁ ⊗ₖ L₂) ⊗ₖ (1 : Matrix m₃ m₃ R)) *
        ((V₁ᵀ ⊗ₖ V₂ᵀ) ⊗ₖ V₃ᵀ) * ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) =
      (A₁ ⊗ₖ M₂) ⊗ₖ M₃ + (M₁ ⊗ₖ A₂) ⊗ₖ M₃ + (M₁ ⊗ₖ M₂) ⊗ₖ A₃ := by
  rw [show (((1 : Matrix m₁ m₁ R) ⊗ₖ L₂) ⊗ₖ L₃ + (L₁ ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ L₃ +
      (L₁ ⊗ₖ L₂) ⊗ₖ (1 : Matrix m₃ m₃ R)) =
      ((L₁ ⊗ₖ L₂) ⊗ₖ (1 : Matrix m₃ m₃ R) + (L₁ ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ L₃ +
      ((1 : Matrix m₁ m₁ R) ⊗ₖ L₂) ⊗ₖ L₃) by abel,
    show (A₁ ⊗ₖ M₂) ⊗ₖ M₃ + (M₁ ⊗ₖ A₂) ⊗ₖ M₃ + (M₁ ⊗ₖ M₂) ⊗ₖ A₃ =
      (M₁ ⊗ₖ M₂) ⊗ₖ A₃ + (M₁ ⊗ₖ A₂) ⊗ₖ M₃ + (A₁ ⊗ₖ M₂) ⊗ₖ M₃ by abel]
  exact kronecker3_generalized_diag_eq hV₁ hM₁ hV₂ hM₂ hV₃ hM₃

private lemma left_right_inv_of_congr_one [CommRing R] [Fintype m₁] [DecidableEq m₁]
    {A V : Matrix m₁ m₁ R} (hV : Vᵀ * A * V = 1) :
    Vᵀ * (A * V) = 1 ∧ (A * V) * Vᵀ = 1 ∧ (Vᵀ * A) * V = 1 ∧ V * (Vᵀ * A) = 1 := by
  have h1 : Vᵀ * (A * V) = 1 := by rwa [Matrix.mul_assoc] at hV
  exact ⟨h1, mul_eq_one_comm.mp h1, hV, mul_eq_one_comm.mp hV⟩

/-- **Explicit closed-form solution and uniqueness for three-way Kronecker normal equations** over
any commutative ring `R` under `V_*ᵀ * A_* * V_* = 1`, `M_* * V_* = A_* * V_* * diagonal d_*`, and
unit pairwise-product sums `d₁ i * d₂ j + d₁ i * d₃ k + d₂ j * d₃ k`. -/
theorem kronecker3_normal_eq_iff [CommRing R]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
    {A₁ M₁ V₁ : Matrix m₁ m₁ R} {A₂ M₂ V₂ : Matrix m₂ m₂ R} {A₃ M₃ V₃ : Matrix m₃ m₃ R}
    {d₁ : m₁ → R} {d₂ : m₂ → R} {d₃ : m₃ → R}
    (hV₁ : V₁ᵀ * A₁ * V₁ = 1) (hM₁ : M₁ * V₁ = A₁ * V₁ * diagonal d₁)
    (hV₂ : V₂ᵀ * A₂ * V₂ = 1) (hM₂ : M₂ * V₂ = A₂ * V₂ * diagonal d₂)
    (hV₃ : V₃ᵀ * A₃ * V₃ = 1) (hM₃ : M₃ * V₃ = A₃ * V₃ * diagonal d₃)
    (hd : ∀ i j k, IsUnit (d₁ i * d₂ j + d₁ i * d₃ k + d₂ j * d₃ k)) (h F : ((m₁ × m₂) × m₃) → R) :
    (((A₁ ⊗ₖ M₂) ⊗ₖ M₃ + (M₁ ⊗ₖ A₂) ⊗ₖ M₃ + (M₁ ⊗ₖ M₂) ⊗ₖ A₃) *ᵥ h = F) ↔
      h = ((V₁ ⊗ₖ V₂) ⊗ₖ V₃) *ᵥ (diagonal (fun ijk : (m₁ × m₂) × m₃ ↦
        (d₁ ijk.1.1 * d₂ ijk.1.2 + d₁ ijk.1.1 * d₃ ijk.2 + d₂ ijk.1.2 * d₃ ijk.2)⁻¹ʳ) *ᵥ
        (((V₁ᵀ ⊗ₖ V₂ᵀ) ⊗ₖ V₃ᵀ) *ᵥ F)) := by
  obtain ⟨hL1, hR1, hLA1, hRA1⟩ := left_right_inv_of_congr_one hV₁
  obtain ⟨hL2, hR2, hLA2, hRA2⟩ := left_right_inv_of_congr_one hV₂
  obtain ⟨hL3, hR3, hLA3, hRA3⟩ := left_right_inv_of_congr_one hV₃
  let dSum : ((m₁ × m₂) × m₃) → R := fun ijk ↦
    d₁ ijk.1.1 * d₂ ijk.1.2 + d₁ ijk.1.1 * d₃ ijk.2 + d₂ ijk.1.2 * d₃ ijk.2
  let dInv : ((m₁ × m₂) × m₃) → R := fun ijk ↦ (dSum ijk)⁻¹ʳ
  have hd_mul : diagonal dSum * diagonal dInv = 1 ∧ diagonal dInv * diagonal dSum = 1 := by
    constructor <;> · rw [diagonal_mul_diagonal]; ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
                      by_cases heq : (⟨⟨i, j⟩, k⟩ : (m₁ × m₂) × m₃) = ⟨⟨i', j'⟩, k'⟩
                      · cases heq; simp only [diagonal_apply_eq, Matrix.one_apply_eq, dInv]
                        first
                          | exact Ring.mul_inverse_cancel _ (hd i j k)
                          | exact Ring.inverse_mul_cancel _ (hd i j k)
                      · simp [diagonal_apply_ne _ heq, Matrix.one_apply_ne heq]
  let P := ((A₁ * V₁) ⊗ₖ (A₂ * V₂)) ⊗ₖ (A₃ * V₃)
  let Pinv := (V₁ᵀ ⊗ₖ V₂ᵀ) ⊗ₖ V₃ᵀ
  let Q := ((V₁ᵀ * A₁) ⊗ₖ (V₂ᵀ * A₂)) ⊗ₖ (V₃ᵀ * A₃)
  let Qinv := (V₁ ⊗ₖ V₂) ⊗ₖ V₃
  have hPP : Pinv * P = 1 ∧ P * Pinv = 1 :=
    ⟨by rw [mul_kronecker3_mul, hL1, hL2, hL3, one_kronecker_one, one_kronecker_one],
     by rw [mul_kronecker3_mul, hR1, hR2, hR3, one_kronecker_one, one_kronecker_one]⟩
  have hQQ : Q * Qinv = 1 ∧ Qinv * Q = 1 :=
    ⟨by rw [mul_kronecker3_mul, hLA1, hLA2, hLA3, one_kronecker_one, one_kronecker_one],
     by rw [mul_kronecker3_mul, hRA1, hRA2, hRA3, one_kronecker_one, one_kronecker_one]⟩
  have hSys : ((A₁ ⊗ₖ M₂) ⊗ₖ M₃ + (M₁ ⊗ₖ A₂) ⊗ₖ M₃ + (M₁ ⊗ₖ M₂) ⊗ₖ A₃) =
      P * diagonal dSum * Q := by
    rw [← kronecker3_generalized_diag_eq' hV₁ hM₁ hV₂ hM₂ hV₃ hM₃,
      show (((1 : Matrix m₁ m₁ R) ⊗ₖ diagonal d₂) ⊗ₖ diagonal d₃ +
        (diagonal d₁ ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ diagonal d₃ +
        (diagonal d₁ ⊗ₖ diagonal d₂) ⊗ₖ (1 : Matrix m₃ m₃ R)) = diagonal dSum by
        rw [← kronecker3_sum_diagonal]; abel,
      show ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) * ((V₁ ⊗ₖ V₂) ⊗ₖ V₃) = P from mul_kronecker3_mul _ _ _ _ _ _,
      Matrix.mul_assoc (P * diagonal dSum),
      show ((V₁ᵀ ⊗ₖ V₂ᵀ) ⊗ₖ V₃ᵀ) * ((A₁ ⊗ₖ A₂) ⊗ₖ A₃) = Q from mul_kronecker3_mul _ _ _ _ _ _]
  rw [hSys]; refine ⟨fun heq ↦ ?_, ?_⟩
  · have h1 := congr_arg (Pinv *ᵥ ·) heq
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP.1, Matrix.one_mul] at h1
    have h2 := congr_arg (diagonal dInv *ᵥ ·) h1
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hd_mul.2, Matrix.one_mul] at h2
    have h3 := congr_arg (Qinv *ᵥ ·) h2
    rwa [mulVec_mulVec, hQQ.2, one_mulVec] at h3
  · rintro rfl; change (P * diagonal dSum * Q) *ᵥ (Qinv *ᵥ (diagonal dInv *ᵥ (Pinv *ᵥ F))) = F
    rw [mulVec_mulVec, Matrix.mul_assoc (P * diagonal dSum) Q Qinv, hQQ.1, Matrix.mul_one,
      mulVec_mulVec, Matrix.mul_assoc P (diagonal dSum) (diagonal dInv), hd_mul.1,
      Matrix.mul_one, mulVec_mulVec, hPP.2, one_mulVec]

/-- Unique solvability (`∃! h`) of the three-way Kronecker normal-equation system under
generalized diagonalization. -/
theorem existsUnique_kronecker3_normal_eq [CommRing R]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
    {A₁ M₁ V₁ : Matrix m₁ m₁ R} {A₂ M₂ V₂ : Matrix m₂ m₂ R} {A₃ M₃ V₃ : Matrix m₃ m₃ R}
    {d₁ : m₁ → R} {d₂ : m₂ → R} {d₃ : m₃ → R}
    (hV₁ : V₁ᵀ * A₁ * V₁ = 1) (hM₁ : M₁ * V₁ = A₁ * V₁ * diagonal d₁)
    (hV₂ : V₂ᵀ * A₂ * V₂ = 1) (hM₂ : M₂ * V₂ = A₂ * V₂ * diagonal d₂)
    (hV₃ : V₃ᵀ * A₃ * V₃ = 1) (hM₃ : M₃ * V₃ = A₃ * V₃ * diagonal d₃)
    (hd : ∀ i j k, IsUnit (d₁ i * d₂ j + d₁ i * d₃ k + d₂ j * d₃ k)) (F : ((m₁ × m₂) × m₃) → R) :
    ∃! h : ((m₁ × m₂) × m₃) → R,
      ((A₁ ⊗ₖ M₂) ⊗ₖ M₃ + (M₁ ⊗ₖ A₂) ⊗ₖ M₃ + (M₁ ⊗ₖ M₂) ⊗ₖ A₃) *ᵥ h = F := by
  simp_rw [kronecker3_normal_eq_iff hV₁ hM₁ hV₂ hM₂ hV₃ hM₃ hd _ F]; exact ⟨_, rfl, fun _ h ↦ h⟩

end GeneralizedDiag

end Kronecker3

/-! ### 4. Maximum-volume (`maxvol`) submatrix normalization and row-swap determinant identity -/

section Maxvol

section CommRing
variable {m r R : Type*} [CommRing R] [Fintype r] [DecidableEq r]

/-- Maximum-volume (`maxvol`) interpolation coefficient matrix `H * (H.submatrix I id)⁻¹`. -/
noncomputable def maxvolCoeff (H : Matrix m r R) (I : r → m) : Matrix m r R :=
  H * (H.submatrix I id)⁻¹

/-- Definitional expansion of `Matrix.maxvolCoeff`. -/
theorem maxvolCoeff_def (H : Matrix m r R) (I : r → m) :
    maxvolCoeff H I = H * (H.submatrix I id)⁻¹ := by rfl

/-- When `H.submatrix I id` has unit determinant, `maxvolCoeff H I` restricts to `1` on rows `I`. -/
theorem maxvolCoeff_submatrix_eq_one (H : Matrix m r R) (I : r → m)
    (h : IsUnit (H.submatrix I id).det) : (maxvolCoeff H I).submatrix I id = 1 := by
  have hsub : (maxvolCoeff H I).submatrix I id = H.submatrix I id * (H.submatrix I id)⁻¹ := by
    ext p q; simp [maxvolCoeff_def, Matrix.mul_apply]
  rw [hsub, mul_nonsing_inv _ h]

/-- Exact reconstruction `maxvolCoeff H I * H.submatrix I id = H` when `det (H.submatrix I id)` is
a unit. -/
theorem maxvolCoeff_mul_submatrix (H : Matrix m r R) (I : r → m)
    (h : IsUnit (H.submatrix I id).det) : maxvolCoeff H I * H.submatrix I id = H := by
  rw [maxvolCoeff_def, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one]

/-- **Right-factor invariance of `maxvolCoeff`**: multiplying `H` on the right by any invertible
`r × r` matrix `R₁` leaves `maxvolCoeff` unchanged. -/
theorem maxvolCoeff_mul_right (H : Matrix m r R) (I : r → m) {R₁ : Matrix r r R}
    (hH : IsUnit (H.submatrix I id).det) (hR₁ : IsUnit R₁.det) :
    maxvolCoeff (H * R₁) I = maxvolCoeff H I := by
  have hsub : (H * R₁).submatrix I id = H.submatrix I id * R₁ := by ext p q; simp [Matrix.mul_apply]
  have hinv : ((H * R₁).submatrix I id)⁻¹ = R₁⁻¹ * (H.submatrix I id)⁻¹ :=
    inv_eq_right_inv (by rw [hsub, Matrix.mul_assoc, ← Matrix.mul_assoc R₁ R₁⁻¹,
      mul_nonsing_inv _ hR₁, Matrix.one_mul, mul_nonsing_inv _ hH])
  rw [maxvolCoeff_def, hinv, ← Matrix.mul_assoc, Matrix.mul_assoc H R₁ R₁⁻¹,
    mul_nonsing_inv _ hR₁, Matrix.mul_one, ← maxvolCoeff_def]

private lemma det_updateRow_one (v : r → R) (p : r) :
    ((1 : Matrix r r R).updateRow p v).det = v p := by
  rw [det_apply', Finset.sum_eq_single (1 : Equiv.Perm r)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single p (fun q _ hqp ↦ by simp [updateRow_ne hqp])
      (fun hp ↦ False.elim (hp (Finset.mem_univ p)))]; simp
  · intro σ _ hσ1
    have hex : ∃ q : r, σ q ≠ p ∧ σ q ≠ q := by
      by_contra hall; push Not at hall; apply hσ1; ext q; by_cases hσqp : σ q = p
      · by_contra hne
        have h1 : σ (σ⁻¹ q) = q := σ.apply_symm_apply q
        have h3 : σ (σ⁻¹ q) = σ⁻¹ q :=
          hall (σ⁻¹ q) (by rw [h1]; exact fun h ↦ hne (hσqp.trans h.symm))
        rw [h1] at h3; exact hne (by simpa using congr_arg σ h3)
      · exact hall q hσqp
    obtain ⟨q, hσqp, hσq⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ q)
      (by rw [updateRow_ne hσqp, Matrix.one_apply_ne hσq]), mul_zero]
  · intro h1; exact False.elim (h1 (Finset.mem_univ 1))

/-- **Single-row swap determinant identity for `maxvol`**: replacing row `I p` by `i'` multiplies
`(H.submatrix I id).det` by `maxvolCoeff H I i' p`. -/
theorem det_submatrix_update_eq_maxvolCoeff_mul (H : Matrix m r R) (I : r → m)
    (h : IsUnit (H.submatrix I id).det) (p : r) (i' : m) :
    (H.submatrix (Function.update I p i') id).det =
      maxvolCoeff H I i' p * (H.submatrix I id).det := by
  let I' : r → m := Function.update I p i'
  have hfac : H.submatrix I' id = (maxvolCoeff H I).submatrix I' id * H.submatrix I id := by
    conv_lhs => rw [← maxvolCoeff_mul_submatrix H I h]
    ext a b; simp [Matrix.mul_apply]
  have hupd : (maxvolCoeff H I).submatrix I' id =
      (1 : Matrix r r R).updateRow p (maxvolCoeff H I i') := by
    ext q k; by_cases hqp : q = p
    · subst hqp; simp [I']
    · simpa [I', Function.update_of_ne hqp, updateRow_ne hqp] using
        congr_fun (congr_fun (maxvolCoeff_submatrix_eq_one H I h) q) k
  rw [hfac, det_mul, hupd, det_updateRow_one]

end CommRing

/-- Absolute-value form of `Matrix.det_submatrix_update_eq_maxvolCoeff_mul` over a linearly ordered
commutative ring. -/
theorem abs_det_submatrix_update_eq {m r R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype r] [DecidableEq r] (H : Matrix m r R) (I : r → m)
    (h : IsUnit (H.submatrix I id).det) (p : r) (i' : m) :
    |(H.submatrix (Function.update I p i') id).det| =
      |maxvolCoeff H I i' p| * |(H.submatrix I id).det| := by
  rw [det_submatrix_update_eq_maxvolCoeff_mul H I h p i', abs_mul]

/-- **Maximum-volume local optimality equivalence**: over a linearly ordered field `K`, for
`(H.submatrix I id).det ≠ 0`, no single-row swap strictly increases `|det|` iff
`∀ i' p, |maxvolCoeff H I i' p| ≤ 1`. -/
theorem forall_abs_det_submatrix_update_le_iff {m r K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype r] [DecidableEq r] (H : Matrix m r K) (I : r → m)
    (hdet : (H.submatrix I id).det ≠ 0) :
    (∀ i' p, |(H.submatrix (Function.update I p i') id).det| ≤ |(H.submatrix I id).det|) ↔
      ∀ i' p, |maxvolCoeff H I i' p| ≤ 1 := by
  refine forall_congr' fun i' ↦ forall_congr' fun p ↦ ?_
  rw [abs_det_submatrix_update_eq H I hdet.isUnit p i', mul_le_iff_le_one_left (abs_pos.mpr hdet)]

/-- Quasi-maximum-volume bound equivalence: for any threshold `B : K` over a linearly ordered field
`K`, single-row swaps increase `|det|` by at most a factor `B` iff `|maxvolCoeff H I i' p| ≤ B`. -/
theorem forall_abs_det_submatrix_update_le_mul_iff {m r K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype r] [DecidableEq r] (H : Matrix m r K) (I : r → m)
    (hdet : (H.submatrix I id).det ≠ 0) (B : K) :
    (∀ i' p, |(H.submatrix (Function.update I p i') id).det| ≤ B * |(H.submatrix I id).det|) ↔
      ∀ i' p, |maxvolCoeff H I i' p| ≤ B := by
  refine forall_congr' fun i' ↦ forall_congr' fun p ↦ ?_
  rw [abs_det_submatrix_update_eq H I hdet.isUnit p i', mul_le_mul_iff_left₀ (abs_pos.mpr hdet)]

end Maxvol

/-! ### 5. Concrete `[Nontrivial]` positive and negative witnesses on `Fin 2` -/

section Witnesses

/-- Positive `Fin 2` witness for `Matrix.kronecker3_generalized_diag_eq'` on `Matrix (Fin 2) (Fin 2)
ℝ` with `A = diag(4, 1) ≠ 1`, `V = diag(1/2, 1)`, `L = diag(2, 3)`, and `M = diag(8, 3)`. -/
theorem exists_kronecker3_generalized_diag_fin_two :
    ∃ (A M V L : Matrix (Fin 2) (Fin 2) ℝ), A ≠ 1 ∧ Vᵀ * A * V = 1 ∧ M * V = A * V * L ∧
      ((A ⊗ₖ A) ⊗ₖ A) * ((V ⊗ₖ V) ⊗ₖ V) * (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ L) ⊗ₖ L +
        (L ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ L + (L ⊗ₖ L) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((Vᵀ ⊗ₖ Vᵀ) ⊗ₖ Vᵀ) * ((A ⊗ₖ A) ⊗ₖ A) =
        (A ⊗ₖ M) ⊗ₖ M + (M ⊗ₖ A) ⊗ₖ M + (M ⊗ₖ M) ⊗ₖ A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
  let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![8, 3]
  have hAne : A ≠ 1 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; norm_num [A] at h00
  have hVA : Vᵀ * A * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hMV : M * V = A * V * L := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, V, L, M, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨A, M, V, L, hAne, hVA, hMV, kronecker3_generalized_diag_eq' hVA hMV hVA hMV hVA hMV⟩

/-- Sharpness witness for `Matrix.kronecker3_generalized_diag_eq'`: when `Vᵀ * A * V = 1` fails
(`V = 0`, while `M * V = A * V * L` holds), the factored normal-equation identity fails. -/
theorem exists_kronecker3_generalized_diag_ne_of_not_congr_one_fin_two :
    ∃ (A M V L : Matrix (Fin 2) (Fin 2) ℝ), M * V = A * V * L ∧ Vᵀ * A * V ≠ 1 ∧
      ((A ⊗ₖ A) ⊗ₖ A) * ((V ⊗ₖ V) ⊗ₖ V) * (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ L) ⊗ₖ L +
        (L ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ L + (L ⊗ₖ L) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((Vᵀ ⊗ₖ Vᵀ) ⊗ₖ Vᵀ) * ((A ⊗ₖ A) ⊗ₖ A) ≠
        (A ⊗ₖ M) ⊗ₖ M + (M ⊗ₖ A) ⊗ₖ M + (M ⊗ₖ M) ⊗ₖ A := by
  refine ⟨1, 1, 0, 1, by simp,
    fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; norm_num at h00, fun h ↦ ?_⟩
  have h0 := congr_fun (congr_fun h ((0, 0), 0)) ((0, 0), 0); simp at h0; norm_num at h0

/-- Positive `maxvol` witness on `Matrix (Fin 3) (Fin 2) ℝ` achieving `|maxvolCoeff H I i' p| ≤ 1`
everywhere and local determinant optimality under all single-row swaps. -/
theorem exists_maxvolCoeff_abs_le_one_fin_two :
    ∃ (H : Matrix (Fin 3) (Fin 2) ℝ) (I : Fin 2 → Fin 3),
      (H.submatrix I id).det = 1 ∧ (∀ i' p, |maxvolCoeff H I i' p| ≤ 1) ∧
      (∀ i' p, |(H.submatrix (Function.update I p i') id).det| ≤ |(H.submatrix I id).det|) := by
  let H : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then 1 else 0) else if j = 0 then 1 else -1
  let I : Fin 2 → Fin 3 := ![0, 1]
  have hsub : H.submatrix I id = 1 := by ext p q; fin_cases p <;> fin_cases q <;> simp [H, I]
  have hdet : (H.submatrix I id).det = 1 := by rw [hsub, det_one]
  have hcoeff : maxvolCoeff H I = H := by rw [maxvolCoeff_def, hsub, inv_one, Matrix.mul_one]
  have hle : ∀ i' p, |maxvolCoeff H I i' p| ≤ 1 := fun i' p ↦ by
    rw [hcoeff]; fin_cases i' <;> fin_cases p <;> norm_num [H]
  exact ⟨H, I, hdet, hle,
    (forall_abs_det_submatrix_update_le_iff H I (by rw [hdet]; exact one_ne_zero)).mpr hle⟩

/-- Negative `maxvol` witness on `Matrix (Fin 3) (Fin 2) ℝ` with `|maxvolCoeff H I 2 0| = 2 > 1`
and a single-row swap strictly increasing `|det|` from `1` to `2`. -/
theorem exists_maxvolCoeff_abs_gt_one_fin_two :
    ∃ (H : Matrix (Fin 3) (Fin 2) ℝ) (I : Fin 2 → Fin 3),
      (H.submatrix I id).det = 1 ∧ 1 < |maxvolCoeff H I 2 0| ∧
      |(H.submatrix I id).det| < |(H.submatrix (Function.update I 0 2) id).det| := by
  let H : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then 1 else 0) else if j = 0 then 2 else 0
  let I : Fin 2 → Fin 3 := ![0, 1]
  have hsub : H.submatrix I id = 1 := by ext p q; fin_cases p <;> fin_cases q <;> simp [H, I]
  have hdet : (H.submatrix I id).det = 1 := by rw [hsub, det_one]
  have hcoeff : maxvolCoeff H I = H := by rw [maxvolCoeff_def, hsub, inv_one, Matrix.mul_one]
  have hswap : |(H.submatrix (Function.update I 0 2) id).det| = 2 := by
    rw [abs_det_submatrix_update_eq H I (by rw [hdet]; exact isUnit_one) 0 2, hcoeff, hdet]
    norm_num [H]
  refine ⟨H, I, hdet, by rw [hcoeff]; norm_num [H], ?_⟩; rw [hdet, hswap]; norm_num

end Witnesses

end Matrix

namespace TensorTrain

/-- Concrete rank-`2` functional tensor-train witness on `Fin 2 → ℝ` representing
`f(x_0, x_1) = 1 + x_0 * x_1` and verifying both `fttEval` and its partial derivative at `(2, 3)`.
-/
theorem exists_fttEval_and_hasDerivAt_fin_two :
    ∃ (Φ : (p : Fin 2) → Fin 2 → ℝ → ℝ)
      (H : TTDecomposition 2 (fun _ ↦ 2) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) ℝ),
      (∀ x : Fin 2 → ℝ, fttEval Φ H x = 1 + x 0 * x 1) ∧
      HasDerivAt (fun t ↦ fttEval Φ H (Function.update (![2, 3] : Fin 2 → ℝ) 0 t)) 3 2 := by
  let Φ : (p : Fin 2) → Fin 2 → ℝ → ℝ := fun _ s t ↦ if s = 0 then 1 else t
  let H : TTDecomposition 2 (fun _ ↦ 2) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) ℝ :=
    (TTDecomposition.ofOuterProd fun _ s ↦ if s = (0 : Fin 2) then (1 : ℝ) else 0).add
      (TTDecomposition.ofOuterProd fun _ s ↦ if s = (1 : Fin 2) then (1 : ℝ) else 0)
      rfl rfl rfl rfl
  have heval : ∀ x : Fin 2 → ℝ, fttEval Φ H x = 1 + x 0 * x 1 := fun x ↦ by
    rw [fttEval_eq_sum_eval_mul_prod, TTDecomposition.eval_add _ _ rfl rfl rfl rfl (by decide),
      TTDecomposition.eval_ofOuterProd, TTDecomposition.eval_ofOuterProd]
    let ePair : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun ab p ↦ if p = 0 then ab.1 else ab.2, invFun := fun i ↦ (i 0, i 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun i ↦ funext fun p ↦ by fin_cases p <;> rfl }
    rw [← ePair.sum_comp, Fintype.sum_prod_type]
    simp [ePair, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.outerProd_apply, Φ]
  refine ⟨Φ, H, heval, ?_⟩
  have hfun : (fun t ↦ fttEval Φ H (Function.update (![2, 3] : Fin 2 → ℝ) 0 t)) =
      fun t ↦ 1 + t * 3 := by ext t; rw [heval]; simp
  have hd1 := hasDerivAt_fttEval_update Φ H 0 (![2, 3] : Fin 2 → ℝ) (Φ' := ![0, 1]) (fun s ↦ by
    fin_cases s
    · simpa [Φ] using hasDerivAt_const (2 : ℝ) (1 : ℝ)
    · simpa [Φ] using hasDerivAt_id' (2 : ℝ))
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + t * 3) 3 2 := by
    simpa using ((hasDerivAt_id' (2 : ℝ)).mul_const (3 : ℝ)).const_add (1 : ℝ)
  rwa [hd1.unique (hfun ▸ hd2)] at hd1

end TensorTrain
