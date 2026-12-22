module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.FastGradient

/-!
# Single-Core Linearization and Regularized Alternating Least Squares for Tensor Trains

Single-core replacement (`updateCore`), environment-contracted core feature tensors
(`fttCoreFeature`), core-Frobenius regularized empirical least-squares risk (`fttEmpiricalRisk`),
coercive single-core ridge subproblem solvability, and multi-core alternating least squares (ALS)
sweep monotonicity (`alsStep`, `alsSweep`) for functional tensor trains under standard Lean axioms.

## Main declarations

* `TensorTrain.updateCore`, `TensorTrain.fttCoreFeature`,
  `TensorTrain.fttCoreFeature_updateCore_self`,
  `TensorTrain.fttEval_eq_sum_cores_mul_fttCoreFeature`, `TensorTrain.fttEval_updateCore`.
* `TensorTrain.fttEmpiricalRisk`, `TensorTrain.fttEmpiricalRisk_nonneg`,
  `TensorTrain.fttCoreObjective`, `TensorTrain.fttEmpiricalRisk_updateCore_eq`,
  `TensorTrain.fttEmpiricalRisk_updateCore_sub_self`, `TensorTrain.fttEmpiricalRisk_updateCore_le`,
  `TensorTrain.exists_minimizer_fttCoreObjective`, `TensorTrain.alsOptimalCore`,
  `TensorTrain.alsStep`, `TensorTrain.alsSweep`, `TensorTrain.fttEmpiricalRisk_alsSweep_le`,
  `TensorTrain.antitone_fttEmpiricalRisk_iterate_alsSweep`,
  `TensorTrain.exists_strict_descent_fttEmpiricalRisk_fin_two`.

## References

* Mathias Oster, Leon Sallandt, Reinhold Schneider, *Approximating Optimal feedback Controllers
  of Finite Horizon Control Problems Using Hierarchical Tensor Formats*, arXiv:2104.06108 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace TensorTrain

/-! ### 1. Single-core replacement and environment linearization -/

section CoreUpdate
variable {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

/-- Replaces core `p` of `H` by a candidate core `C`, leaving inactive cores `q ≠ p` unchanged. -/
def updateCore {R : Type*} (H : TTDecomposition d n r R) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) : TTDecomposition d n r R where
  cores q α s β := if h : q = p then C (h ▸ α) (h ▸ s) (h ▸ β) else H.cores q α s β

/-- Definitional expansion of `TensorTrain.updateCore`. -/
theorem updateCore_def {R : Type*} (H : TTDecomposition d n r R) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) : updateCore H p C =
      ⟨fun q α s β ↦ if h : q = p then C (h ▸ α) (h ▸ s) (h ▸ β) else H.cores q α s β⟩ := by rfl

/-- Core accessor formula for `TensorTrain.updateCore` at an arbitrary mode `q`. -/
theorem updateCore_cores {R : Type*} (H : TTDecomposition d n r R) (p q : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (α : Fin (r q.castSucc)) (s : Fin (n q)) (β : Fin (r q.succ)) :
    (updateCore H p C).cores q α s β =
      if h : q = p then C (h ▸ α) (h ▸ s) (h ▸ β) else H.cores q α s β := by rfl

/-- Active-mode core evaluation of `TensorTrain.updateCore`. -/
@[simp, grind =] theorem updateCore_cores_self {R : Type*} (H : TTDecomposition d n r R) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    (updateCore H p C).cores p α s β = C α s β := by simp [updateCore]

/-- Inactive-mode core evaluation of `TensorTrain.updateCore` for `q ≠ p`. -/
@[simp, grind =] theorem updateCore_cores_of_ne {R : Type*} (H : TTDecomposition d n r R)
    {p q : Fin d} (hq : q ≠ p) (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (α : Fin (r q.castSucc)) (s : Fin (n q)) (β : Fin (r q.succ)) :
    (updateCore H p C).cores q α s β = H.cores q α s β := by simp [updateCore, hq]

/-- Updating core `p` with `H.cores p` leaves `H` unchanged. -/
@[simp] theorem updateCore_self {R : Type*} (H : TTDecomposition d n r R) (p : Fin d) :
    updateCore H p (H.cores p) = H := by
  ext q α s β; by_cases hq : q = p <;> [subst hq; skip] <;> simp [*]

/-- Two consecutive core updates at the same mode `p` collapse to the second update. -/
@[simp] theorem updateCore_updateCore_self {R : Type*} (H : TTDecomposition d n r R) (p : Fin d)
    (C₁ C₂ : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) :
    updateCore (updateCore H p C₁) p C₂ = updateCore H p C₂ := by
  ext q α s β; by_cases hq : q = p <;> [subst hq; skip] <;> simp [*]

private lemma fttCoreSlice_updateCore_of_ne {R : Type*} [Semiring R]
    (Φ : (q : Fin d) → Fin (n q) → X q → R) (H : TTDecomposition d n r R) {p q : Fin d} (hq : q ≠ p)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) (x_q : X q) :
    fttCoreSlice Φ (updateCore H p C) q x_q = fttCoreSlice Φ H q x_q := by ext α β; simp [hq]

private lemma fttPrefixMat_updateCore_of_le {R : Type*} [Semiring R]
    (Φ : (q : Fin d) → Fin (n q) → X q → R) (H : TTDecomposition d n r R) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) (k : ℕ) (hk : k ≤ d)
    (hkp : k ≤ p.val) (x : (q : Fin d) → X q) :
    fttPrefixMat Φ (updateCore H p C) k hk x = fttPrefixMat Φ H k hk x := by
  induction k with
  | zero => rw [fttPrefixMat_zero, fttPrefixMat_zero]
  | succ k ih =>
    have hne : (⟨k, hk⟩ : Fin d) ≠ p := fun h ↦ by
      have hv : k = p.val := congr_arg Fin.val h
      omega
    rw [fttPrefixMat_succ, fttPrefixMat_succ, ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkp),
      fttCoreSlice_updateCore_of_ne Φ H hne C]

private lemma fttSuffixMat_updateCore_of_gt {R : Type*} [Semiring R]
    (Φ : (q : Fin d) → Fin (n q) → X q → R) (H : TTDecomposition d n r R) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) (k : ℕ) (hk : k ≤ d)
    (hpk : p.val < k) (x : (q : Fin d) → X q) :
    fttSuffixMat Φ (updateCore H p C) k hk x = fttSuffixMat Φ H k hk x := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero => have hkd : k = d := by omega
            subst hkd; rw [fttSuffixMat_last, fttSuffixMat_last]
  | succ m ih =>
    have hlt : k < d := by omega
    have hne : (⟨k, hlt⟩ : Fin d) ≠ p := fun h ↦ by
      have hv : k = p.val := congr_arg Fin.val h
      omega
    rw [fttSuffixMat_of_lt _ _ k hlt x, fttSuffixMat_of_lt _ _ k hlt x,
      fttCoreSlice_updateCore_of_ne Φ H hne C, ih (k + 1) hlt (Nat.lt_succ_of_lt hpk) (by omega)]

/-- Contracted environment feature tensor `ψ_p⁻(x)_α * Φ_{p, s}(x_p) * ψ_{p+1}⁺(x)_β`. -/
def fttCoreFeature {R : Type*} [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (q : Fin d) → Fin (n q) → X q → R) (H : TTDecomposition d n r R) (p : Fin d)
    (x : (q : Fin d) → X q) (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) : R :=
  fttPrefixVec Φ H p.val p.isLt.le x α * Φ p s (x p) * fttSuffixVec Φ H (p.val + 1) p.isLt x β

/-- Definitional expansion of `TensorTrain.fttCoreFeature`. -/
theorem fttCoreFeature_def {R : Type*} [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (q : Fin d) → Fin (n q) → X q → R) (H : TTDecomposition d n r R) (p : Fin d)
    (x : (q : Fin d) → X q) : fttCoreFeature Φ H p x = fun α s β ↦
      fttPrefixVec Φ H p.val p.isLt.le x α * Φ p s (x p) *
        fttSuffixVec Φ H (p.val + 1) p.isLt x β := by rfl

/-- Entrywise evaluation of `TensorTrain.fttCoreFeature`. -/
@[simp, grind =] theorem fttCoreFeature_apply {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : (q : Fin d) → Fin (n q) → X q → R)
    (H : TTDecomposition d n r R) (p : Fin d) (x : (q : Fin d) → X q)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    fttCoreFeature Φ H p x α s β =
      fttPrefixVec Φ H p.val p.isLt.le x α * Φ p s (x p) *
        fttSuffixVec Φ H (p.val + 1) p.isLt x β := by rfl

/-- Active-core independence of `fttCoreFeature` under replacing core `p` by `C`. -/
@[simp] theorem fttCoreFeature_updateCore_self {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : (q : Fin d) → Fin (n q) → X q → R)
    (H : TTDecomposition d n r R) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) (x : (q : Fin d) → X q) :
    fttCoreFeature Φ (updateCore H p C) p x = fttCoreFeature Φ H p x := by
  ext α s β; simp [fttPrefixMat_updateCore_of_le Φ H p C p.val p.isLt.le le_rfl x,
    fttSuffixMat_updateCore_of_gt Φ H p C (p.val + 1) p.isLt (Nat.lt_succ_self p.val) x]

/-- **Single-core linearization identity**: over any commutative semiring `R`, `fttEval Φ H x` is
the Frobenius inner product of core `H.cores p` against `fttCoreFeature Φ H p x`. -/
theorem fttEval_eq_sum_cores_mul_fttCoreFeature {R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : (q : Fin d) → Fin (n q) → X q → R)
    (H : TTDecomposition d n r R) (p : Fin d) (x : (q : Fin d) → X q) :
    fttEval Φ H x = ∑ α : Fin (r p.castSucc), ∑ s : Fin (n p), ∑ β : Fin (r p.succ),
      H.cores p α s β * fttCoreFeature Φ H p x α s β := by
  let u : Fin (r p.castSucc) → R := fttPrefixVec Φ H p.val p.isLt.le x
  let v : Fin (r p.succ) → R := fttSuffixVec Φ H (p.val + 1) p.isLt x
  have hbase : fttEval Φ H x = ∑ β : Fin (r p.succ),
      (∑ α : Fin (r p.castSucc), u α * ∑ s : Fin (n p), Φ p s (x p) * H.cores p α s β) * v β := by
    rw [fttEval_eq_prefix_core_suffix Φ H p x]
    simp only [Matrix.mul_apply, fttCoreSlice_apply, fttPrefixVec_apply, fttSuffixVec_apply, u, v]
    rfl
  rw [hbase]
  calc ∑ β, (∑ α, u α * ∑ s, Φ p s (x p) * H.cores p α s β) * v β
      = ∑ β, ∑ α, ∑ s, H.cores p α s β * (u α * Φ p s (x p) * v β) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ α, ∑ β, ∑ s, H.cores p α s β * (u α * Φ p s (x p) * v β) := Finset.sum_comm
    _ = ∑ α, ∑ s, ∑ β, H.cores p α s β * (u α * Φ p s (x p) * v β) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ α, ∑ s, ∑ β, H.cores p α s β * fttCoreFeature Φ H p x α s β := by rfl

/-- Evaluating `updateCore H p C` is strictly linear in the candidate core `C`. -/
theorem fttEval_updateCore {R : Type*} [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (q : Fin d) → Fin (n q) → X q → R) (H : TTDecomposition d n r R) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) (x : (q : Fin d) → X q) :
    fttEval Φ (updateCore H p C) x = ∑ α : Fin (r p.castSucc), ∑ s : Fin (n p),
      ∑ β : Fin (r p.succ), C α s β * fttCoreFeature Φ H p x α s β := by
  rw [fttEval_eq_sum_cores_mul_fttCoreFeature Φ (updateCore H p C) p x,
    fttCoreFeature_updateCore_self]; simp

end CoreUpdate

/-! ### 2. Regularized empirical risk, ridge subproblem solvability, and ALS monotonicity -/

section EmpiricalRiskAndALS
variable {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  [NeZero (r 0)] [NeZero (r (Fin.last d))]

/-- Core-Frobenius regularized empirical least-squares risk of `H` with weight `η : ℝ`. -/
def fttEmpiricalRisk {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) : ℝ :=
  (∑ j : Fin J, (fttEval Φ H (samples j) - targets j) ^ 2) +
    η * ∑ q : Fin d, ∑ α, ∑ s, ∑ β, (H.cores q α s β) ^ 2

/-- Definitional expansion of `TensorTrain.fttEmpiricalRisk`. -/
theorem fttEmpiricalRisk_def {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ) :
    fttEmpiricalRisk (r := r) Φ samples targets η = fun H ↦
      (∑ j : Fin J, (fttEval Φ H (samples j) - targets j) ^ 2) +
        η * ∑ q : Fin d, ∑ α, ∑ s, ∑ β, (H.cores q α s β) ^ 2 := by rfl

/-- Evaluation of `TensorTrain.fttEmpiricalRisk` at `H`. -/
@[simp, grind =] theorem fttEmpiricalRisk_apply {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) : fttEmpiricalRisk Φ samples targets η H =
      (∑ j : Fin J, (fttEval Φ H (samples j) - targets j) ^ 2) +
        η * ∑ q : Fin d, ∑ α, ∑ s, ∑ β, (H.cores q α s β) ^ 2 := by rfl

/-- Nonnegativity of `fttEmpiricalRisk` whenever `0 ≤ η`. -/
theorem fttEmpiricalRisk_nonneg {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (H : TTDecomposition d n r ℝ) : 0 ≤ fttEmpiricalRisk Φ samples targets η H := by
  rw [fttEmpiricalRisk_apply]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hη (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Single-core regularized quadratic least-squares subproblem objective at active mode `p`. -/
def fttCoreObjective {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ) : ℝ :=
  (∑ j : Fin J,
    ((∑ α, ∑ s, ∑ β, C α s β * fttCoreFeature Φ H p (samples j) α s β) - targets j) ^ 2) +
    η * ∑ α, ∑ s, ∑ β, (C α s β) ^ 2

/-- Definitional expansion of `TensorTrain.fttCoreObjective`. -/
theorem fttCoreObjective_def {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) (p : Fin d) : fttCoreObjective Φ samples targets η H p = fun C ↦
      (∑ j : Fin J,
        ((∑ α, ∑ s, ∑ β, C α s β * fttCoreFeature Φ H p (samples j) α s β) - targets j) ^ 2) +
        η * ∑ α, ∑ s, ∑ β, (C α s β) ^ 2 := by rfl

/-- Evaluation of `TensorTrain.fttCoreObjective` at a candidate core `C`. -/
@[simp, grind =] theorem fttCoreObjective_apply {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ) :
    fttCoreObjective Φ samples targets η H p C =
      (∑ j : Fin J,
        ((∑ α, ∑ s, ∑ β, C α s β * fttCoreFeature Φ H p (samples j) α s β) - targets j) ^ 2) +
        η * ∑ α, ∑ s, ∑ β, (C α s β) ^ 2 := by rfl

/-- Exact single-core decomposition of `fttEmpiricalRisk` at `updateCore H p C` into
`fttCoreObjective` plus the inactive-core Frobenius penalty. -/
theorem fttEmpiricalRisk_updateCore_eq {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ) :
    fttEmpiricalRisk Φ samples targets η (updateCore H p C) =
      fttCoreObjective Φ samples targets η H p C +
        η * ∑ q ∈ Finset.univ.erase p, ∑ α, ∑ s, ∑ β, (H.cores q α s β) ^ 2 := by
  rw [fttEmpiricalRisk_apply, fttCoreObjective_apply]
  have hres : (∑ j : Fin J, (fttEval Φ (updateCore H p C) (samples j) - targets j) ^ 2) =
      ∑ j : Fin J,
        ((∑ α, ∑ s, ∑ β, C α s β * fttCoreFeature Φ H p (samples j) α s β) - targets j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [fttEval_updateCore]
  have hpen : (∑ q : Fin d, ∑ α, ∑ s, ∑ β, ((updateCore H p C).cores q α s β) ^ 2) =
      (∑ α, ∑ s, ∑ β, (C α s β) ^ 2) +
        ∑ q ∈ Finset.univ.erase p, ∑ α, ∑ s, ∑ β, (H.cores q α s β) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]; congr 1
    · simp
    · exact Finset.sum_congr rfl fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]
  rw [hres, hpen]; ring

/-- Difference identity relating changes in `fttEmpiricalRisk` and `fttCoreObjective`. -/
theorem fttEmpiricalRisk_updateCore_sub_self {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ) :
    fttEmpiricalRisk Φ samples targets η (updateCore H p C) -
      fttEmpiricalRisk Φ samples targets η H =
      fttCoreObjective Φ samples targets η H p C -
        fttCoreObjective Φ samples targets η H p (H.cores p) := by
  conv_lhs => rhs; rw [← updateCore_self H p]
  rw [fttEmpiricalRisk_updateCore_eq, fttEmpiricalRisk_updateCore_eq]; ring

/-- Non-strict single-core objective improvement implies empirical-risk non-increase. -/
theorem fttEmpiricalRisk_updateCore_le_of_le {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    {C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ}
    (hC : fttCoreObjective Φ samples targets η H p C ≤
      fttCoreObjective Φ samples targets η H p (H.cores p)) :
    fttEmpiricalRisk Φ samples targets η (updateCore H p C) ≤
      fttEmpiricalRisk Φ samples targets η H := by
  have hdiff := fttEmpiricalRisk_updateCore_sub_self Φ samples targets η H p C; linarith

/-- Strict single-core objective improvement implies strict empirical-risk descent. -/
theorem fttEmpiricalRisk_updateCore_lt_of_lt {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    {C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ}
    (hC : fttCoreObjective Φ samples targets η H p C <
      fttCoreObjective Φ samples targets η H p (H.cores p)) :
    fttEmpiricalRisk Φ samples targets η (updateCore H p C) <
      fttEmpiricalRisk Φ samples targets η H := by
  have hdiff := fttEmpiricalRisk_updateCore_sub_self Φ samples targets η H p C; linarith

/-- **Single-core ALS descent**: any global minimizer `C` of the mode-`p` subproblem does not
increase `fttEmpiricalRisk`. -/
theorem fttEmpiricalRisk_updateCore_le {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    {C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ}
    (hC : ∀ C' : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ,
      (∑ j : Fin J,
        ((∑ α, ∑ s, ∑ β, C α s β * fttCoreFeature Φ H p (samples j) α s β) - targets j) ^ 2) +
        η * ∑ α, ∑ s, ∑ β, (C α s β) ^ 2 ≤
      (∑ j : Fin J,
        ((∑ α, ∑ s, ∑ β, C' α s β * fttCoreFeature Φ H p (samples j) α s β) - targets j) ^ 2) +
        η * ∑ α, ∑ s, ∑ β, (C' α s β) ^ 2) :
    fttEmpiricalRisk Φ samples targets η (updateCore H p C) ≤
      fttEmpiricalRisk Φ samples targets η H :=
  fttEmpiricalRisk_updateCore_le_of_le Φ samples targets η H p (hC (H.cores p))

private lemma continuous_sum_univ {m : ℕ} {α : Type*} [TopologicalSpace α] {f : Fin m → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i, f i x) := by
  classical
  refine Finset.induction_on Finset.univ ?_ fun i s hi ih ↦ ?_
  · rw [show (fun x : α ↦ ∑ j ∈ (∅ : Finset (Fin m)), f j x) = fun _ ↦ 0 by ext; simp]
    exact continuous_const
  · rw [show (fun x : α ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x by
      ext x; exact Finset.sum_insert hi]
    exact (hf i).add ih

/-- **Existence of a global minimizer of the single-core ALS subproblem** for `0 < η`. -/
theorem exists_minimizer_fttCoreObjective {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) (p : Fin d) :
    ∃ C : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ,
      ∀ C', fttCoreObjective Φ samples targets η H p C ≤
        fttCoreObjective Φ samples targets η H p C' := by
  let E := Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ
  let g : E → ℝ := fttCoreObjective Φ samples targets η H p
  have hcont_coord : ∀ α s β, Continuous (fun C : E ↦ C α s β) := fun α s β ↦
    (continuous_apply β).comp ((continuous_apply s).comp (continuous_apply α))
  have hcont : Continuous g := by
    refine (continuous_sum_univ fun j ↦ ((continuous_sum_univ fun α ↦ continuous_sum_univ fun s ↦
      continuous_sum_univ fun β ↦ (hcont_coord α s β).mul continuous_const).sub
        continuous_const).pow 2).add (continuous_const.mul ?_)
    exact continuous_sum_univ fun α ↦ continuous_sum_univ fun s ↦
      continuous_sum_univ fun β ↦ (hcont_coord α s β).pow 2
  let M : ℝ := g 0
  let R₀ : ℝ := max 1 (M / η)
  have hR1 : 1 ≤ R₀ := le_max_left 1 (M / η)
  have hR0 : 0 ≤ R₀ := by linarith
  have hMR : M ≤ η * R₀ ^ 2 := by
    have hmul : M ≤ η * R₀ := (div_le_iff₀' hη).mp (le_max_right 1 (M / η))
    have hsq : R₀ ≤ R₀ ^ 2 := by nlinarith
    nlinarith
  obtain ⟨C₀, _, hC₀_min⟩ := (isCompact_closedBall (0 : E) R₀).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR0⟩ hcont.continuousOn
  have hgC₀ : g C₀ ≤ M := hC₀_min (Metric.mem_closedBall_self hR0)
  refine ⟨C₀, fun C' ↦ ?_⟩
  by_cases hmem : C' ∈ Metric.closedBall (0 : E) R₀
  · exact hC₀_min hmem
  · have hnorm : ¬ ‖C'‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hex : ∃ α s β, R₀ < |C' α s β| := by
      by_contra hall; push Not at hall; apply hnorm
      exact (pi_norm_le_iff_of_nonneg hR0).mpr fun α ↦ (pi_norm_le_iff_of_nonneg hR0).mpr fun s ↦
        (pi_norm_le_iff_of_nonneg hR0).mpr fun β ↦ by simpa [Real.norm_eq_abs] using hall α s β
    obtain ⟨α₀, s₀, β₀, hgt⟩ := hex
    have hsq_lt : R₀ ^ 2 < (C' α₀ s₀ β₀) ^ 2 := by
      have habs : R₀ ^ 2 < |C' α₀ s₀ β₀| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hR0, abs_abs])
      rwa [sq_abs] at habs
    have hle_sum : (C' α₀ s₀ β₀) ^ 2 ≤ ∑ α, ∑ s, ∑ β, (C' α s β) ^ 2 :=
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β₀)).trans
        ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ s₀)).trans (Finset.single_le_sum (fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ α₀)))
    have hres_nn : 0 ≤ ∑ j : Fin J,
        ((∑ α, ∑ s, ∑ β, C' α s β * fttCoreFeature Φ H p (samples j) α s β) - targets j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgC' : M < g C' := by
      change M < (∑ j : Fin J, _) + η * ∑ α, ∑ s, ∑ β, (C' α s β) ^ 2; nlinarith
    linarith

/-- Canonical global minimizer of the single-core ALS subproblem at mode `p` (`0 < η`). -/
noncomputable def alsOptimalCore {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) (p : Fin d) :
    Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ :=
  Classical.choose (exists_minimizer_fttCoreObjective Φ samples targets hη H p)

/-- Definitional expansion of `TensorTrain.alsOptimalCore`. -/
theorem alsOptimalCore_def {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) (p : Fin d) : alsOptimalCore Φ samples targets hη H p =
      Classical.choose (exists_minimizer_fttCoreObjective Φ samples targets hη H p) := by rfl

/-- Entrywise evaluation of `TensorTrain.alsOptimalCore` via `Classical.choose`. -/
@[grind =] theorem alsOptimalCore_apply {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    alsOptimalCore Φ samples targets hη H p α s β =
      Classical.choose (exists_minimizer_fttCoreObjective Φ samples targets hη H p) α s β := by rfl

/-- Optimality specification of `TensorTrain.alsOptimalCore`. -/
theorem alsOptimalCore_le {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) (p : Fin d)
    (C' : Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → ℝ) :
    fttCoreObjective Φ samples targets η H p (alsOptimalCore Φ samples targets hη H p) ≤
      fttCoreObjective Φ samples targets η H p C' :=
  Classical.choose_spec (exists_minimizer_fttCoreObjective Φ samples targets hη H p) C'

/-- Single-core ALS step operator replacing core `p` of `H` by `alsOptimalCore`. -/
noncomputable def alsStep {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) (p : Fin d) : TTDecomposition d n r ℝ :=
  updateCore H p (alsOptimalCore Φ samples targets hη H p)

/-- Definitional expansion of `TensorTrain.alsStep`. -/
theorem alsStep_def {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η) :
    alsStep (r := r) Φ samples targets hη =
      fun H p ↦ updateCore H p (alsOptimalCore Φ samples targets hη H p) := by rfl

/-- Evaluation of `TensorTrain.alsStep` at `(H, p)`. -/
@[simp, grind =] theorem alsStep_apply {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) (p : Fin d) : alsStep Φ samples targets hη H p =
      updateCore H p (alsOptimalCore Φ samples targets hη H p) := by rfl

/-- Every single-core ALS step `alsStep` monotonically decreases `fttEmpiricalRisk`. -/
theorem fttEmpiricalRisk_alsStep_le {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) (p : Fin d) :
    fttEmpiricalRisk Φ samples targets η (alsStep Φ samples targets hη H p) ≤
      fttEmpiricalRisk Φ samples targets η H :=
  fttEmpiricalRisk_updateCore_le Φ samples targets η H p
    (alsOptimalCore_le Φ samples targets hη H p)

/-- Multi-core ALS sweep operator folding `alsStep` along any schedule `sched : List (Fin d)`. -/
noncomputable def alsSweep {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (sched : List (Fin d)) (H : TTDecomposition d n r ℝ) : TTDecomposition d n r ℝ :=
  sched.foldl (alsStep Φ samples targets hη) H

/-- Definitional expansion of `TensorTrain.alsSweep`. -/
theorem alsSweep_def {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (sched : List (Fin d)) (H : TTDecomposition d n r ℝ) :
    alsSweep Φ samples targets hη sched H = sched.foldl (alsStep Φ samples targets hη) H := by rfl

/-- Base case of `TensorTrain.alsSweep` on the empty schedule `[]`. -/
@[simp, grind =] theorem alsSweep_nil {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (H : TTDecomposition d n r ℝ) : alsSweep Φ samples targets hη [] H = H := by rfl

/-- Cons recurrence of `TensorTrain.alsSweep` on `p :: sched`. -/
@[simp, grind =] theorem alsSweep_cons {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (p : Fin d) (sched : List (Fin d)) (H : TTDecomposition d n r ℝ) :
    alsSweep Φ samples targets hη (p :: sched) H =
      alsSweep Φ samples targets hη sched (alsStep Φ samples targets hη H p) := by rfl

/-- **Multi-core ALS sweep monotonicity**: folding `alsStep` along `sched` never increases risk. -/
theorem fttEmpiricalRisk_alsSweep_le {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η)
    (sched : List (Fin d)) (H : TTDecomposition d n r ℝ) :
    fttEmpiricalRisk Φ samples targets η (alsSweep Φ samples targets hη sched H) ≤
      fttEmpiricalRisk Φ samples targets η H := by
  induction sched generalizing H with
  | nil => exact le_rfl
  | cons p sched ih =>
    exact (ih (alsStep Φ samples targets hη H p)).trans
      (fttEmpiricalRisk_alsStep_le Φ samples targets hη H p)

/-- **Iterated ALS sweep monotonicity**: iterating `alsSweep` yields an `Antitone` risk sequence. -/
theorem antitone_fttEmpiricalRisk_iterate_alsSweep {J : ℕ}
    (Φ : (q : Fin d) → Fin (n q) → X q → ℝ) (samples : Fin J → (q : Fin d) → X q)
    (targets : Fin J → ℝ) {η : ℝ} (hη : 0 < η) (sched : List (Fin d))
    (H : TTDecomposition d n r ℝ) : Antitone (fun t : ℕ ↦
      fttEmpiricalRisk Φ samples targets η ((alsSweep Φ samples targets hη sched)^[t] H)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact fttEmpiricalRisk_alsSweep_le Φ samples targets hη sched _

/-- Choice-free ALS trajectory monotonicity for any sequence of objective-nonincreasing updates. -/
theorem antitone_fttEmpiricalRisk_of_step_le {J : ℕ} (Φ : (q : Fin d) → Fin (n q) → X q → ℝ)
    (samples : Fin J → (q : Fin d) → X q) (targets : Fin J → ℝ) (η : ℝ)
    (H : ℕ → TTDecomposition d n r ℝ) (sched : ℕ → Fin d)
    (C : ∀ t : ℕ, Fin (r (sched t).castSucc) → Fin (n (sched t)) → Fin (r (sched t).succ) → ℝ)
    (hstep : ∀ t : ℕ, H (t + 1) = updateCore (H t) (sched t) (C t))
    (hobj : ∀ t : ℕ, fttCoreObjective Φ samples targets η (H t) (sched t) (C t) ≤
      fttCoreObjective Φ samples targets η (H t) (sched t) ((H t).cores (sched t))) :
    Antitone (fun t : ℕ ↦ fttEmpiricalRisk Φ samples targets η (H t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [hstep t]; exact fttEmpiricalRisk_updateCore_le_of_le Φ samples targets η (H t) _ (hobj t)

end EmpiricalRiskAndALS

/-! ### 3. Concrete `Fin 2` strict ALS descent witness -/

section Witnesses

/-- Concrete `Fin 2` witness verifying strict descent (`3 < 5`) of `fttEmpiricalRisk` under both
an explicit single-core ridge-subproblem minimizer `C` and `alsStep`. -/
theorem exists_strict_descent_fttEmpiricalRisk_fin_two :
    ∃ (Φ : (q : Fin 2) → Fin 2 → ℝ → ℝ) (samples : Fin 1 → Fin 2 → ℝ) (targets : Fin 1 → ℝ)
      (H : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ) (C : Fin 1 → Fin 2 → Fin 1 → ℝ),
      (∀ C', fttCoreObjective Φ samples targets 1 H 0 C ≤
        fttCoreObjective Φ samples targets 1 H 0 C') ∧
      fttEmpiricalRisk Φ samples targets 1 (updateCore H 0 C) <
        fttEmpiricalRisk Φ samples targets 1 H ∧
      fttEmpiricalRisk Φ samples targets 1 (alsStep Φ samples targets zero_lt_one H 0) <
        fttEmpiricalRisk Φ samples targets 1 H := by
  let Φ : (q : Fin 2) → Fin 2 → ℝ → ℝ := fun _ s t ↦ if s = 0 then 1 else t
  let samples : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
  let targets : Fin 1 → ℝ := fun _ ↦ 2
  let H : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ :=
    TTDecomposition.ofOuterProd fun p s ↦ if p = 0 then 0 else if s = 0 then 1 else 0
  let C : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ s _ ↦ if s = 0 then 1 else 0
  have hfeat : ∀ s : Fin 2, fttCoreFeature Φ H 0 (samples 0) 0 s 0 = if s = 0 then 1 else 0 := by
    intro s; rw [fttCoreFeature_apply]
    change fttPrefixVec Φ H 0 (Nat.zero_le 2) (samples 0) 0 * Φ 0 s (samples 0 0) *
      fttSuffixVec Φ H 1 (by decide) (samples 0) 0 = if s = 0 then 1 else 0
    rw [fttPrefixVec_zero, fttSuffixVec_of_lt Φ H 1 (by decide), fttSuffixVec_last]
    fin_cases s <;> simp [Φ, samples, H, Matrix.mulVec, dotProduct]
  have hobj_eq : ∀ C' : Fin 1 → Fin 2 → Fin 1 → ℝ, fttCoreObjective Φ samples targets 1 H 0 C' =
      (C' 0 0 0 - 2) ^ 2 + ((C' 0 0 0) ^ 2 + (C' 0 1 0) ^ 2) := fun C' ↦ by
    rw [fttCoreObjective_apply, Fin.sum_univ_one]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, hfeat, targets, ↓reduceIte, Fin.isValue,
      one_ne_zero, mul_one, mul_zero, add_zero, one_mul]
  have hmin : ∀ C', fttCoreObjective Φ samples targets 1 H 0 C ≤
      fttCoreObjective Φ samples targets 1 H 0 C' := fun C' ↦ by
    rw [hobj_eq C, hobj_eq C']
    have hCval : (C 0 0 0 - 2) ^ 2 + ((C 0 0 0) ^ 2 + (C 0 1 0) ^ 2) = 2 := by norm_num [C]
    rw [hCval]
    have hsq1 : 0 ≤ (C' 0 0 0 - 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (C' 0 1 0) ^ 2 := sq_nonneg _
    nlinarith
  have hlt_obj : fttCoreObjective Φ samples targets 1 H 0 C <
      fttCoreObjective Φ samples targets 1 H 0 (H.cores 0) := by
    rw [hobj_eq C, hobj_eq (H.cores 0)]; norm_num [C, H]
  have hlt_risk : fttEmpiricalRisk Φ samples targets 1 (updateCore H 0 C) <
      fttEmpiricalRisk Φ samples targets 1 H :=
    fttEmpiricalRisk_updateCore_lt_of_lt Φ samples targets 1 H 0 hlt_obj
  have hals_le : fttEmpiricalRisk Φ samples targets 1 (alsStep Φ samples targets zero_lt_one H 0) ≤
      fttEmpiricalRisk Φ samples targets 1 (updateCore H 0 C) := by
    rw [alsStep_apply]
    have hdiff := fttEmpiricalRisk_updateCore_sub_self Φ samples targets 1 H 0
      (alsOptimalCore Φ samples targets zero_lt_one H 0)
    have hdiff2 := fttEmpiricalRisk_updateCore_sub_self Φ samples targets 1 H 0 C
    have hopt := alsOptimalCore_le Φ samples targets zero_lt_one H 0 C
    linarith
  exact ⟨Φ, samples, targets, H, C, hmin, hlt_risk, hals_le.trans_lt hlt_risk⟩

end Witnesses

end TensorTrain
