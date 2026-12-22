module

public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Backward Matrix Products, Binary Row-Stochastic Matrices, and Stochastic Order Laws

Algebraic, stochastic, order-theoretic, and $\ell^\infty$-contraction foundations for discrete-time
inhomogeneous matrix evolutions $x(t + 1) = Q(t) x(t)$ and backward adjoint evolutions
$z(t)^\top = z(t + 1)^\top Q(t)$:

1. **Backward matrix products (`PaperLib.Matrix.backwardProd`)**: reverse-chronological products
   $\Phi(t_2, t_1) = Q(t_2 - 1) \cdots Q(t_1)$ over any semiring, cocycle/semigroup factorization
   $\Phi(t_3, t_2) \Phi(t_2, t_1) = \Phi(t_3, t_1)$, constant-chain specialization to matrix powers,
   time-shift invariance, and forward (`mulVec`) / backward (`vecMul`) evolution formulas.
2. **Row-stochastic closure & binary row-stochastic matrices
   (`PaperLib.Matrix.IsBinaryRowStochastic`)**: preservation of `Matrix.rowStochastic` under
   backward products, row-selector characterization of $\{0, 1\}$-valued row-stochastic matrices,
   closure under multiplication and backward products, and rank-one consensus characterization
   $M = \mathbf{1} e_\ell^\top \iff \forall i,\, M_{i\ell} = 1$.
3. **Stochastic $\ell^\infty$-contraction, entrywise monotonicity & block-zero propagation**:
   nonexpansiveness $\|M x\|_\infty \le \|x\|_\infty$ for `M ∈ rowStochastic ℝ ι`, entrywise
   nonnegativity and monotonicity of `backwardProd`, and propagation of off-diagonal zero blocks
   across closed subsets (`Set ι` and `Finset ι`).

## Main declarations

* `PaperLib.Matrix.backwardProd`, `PaperLib.Matrix.backwardProd_def`,
  `PaperLib.Matrix.backwardProd_self`, `PaperLib.Matrix.backwardProd_of_le`,
  `PaperLib.Matrix.backwardProd_succ_left`, `PaperLib.Matrix.backwardProd_add_one`,
  `PaperLib.Matrix.backwardProd_step_right`, `PaperLib.Matrix.backwardProd_mul_backwardProd`,
  `PaperLib.Matrix.backwardProd_const`, `PaperLib.Matrix.backwardProd_shift`.
* `PaperLib.Matrix.eq_backwardProd_mulVec_of_succ`,
  `PaperLib.Matrix.eq_vecMul_backwardProd_of_pred`.
* `PaperLib.Matrix.backwardProd_mem_rowStochastic_of_Ico`,
  `PaperLib.Matrix.backwardProd_mem_rowStochastic`,
  `PaperLib.Matrix.backwardProd_mulVec_one_of_mem_rowStochastic`,
  `PaperLib.Matrix.sum_row_backwardProd_of_mem_rowStochastic`.
* `PaperLib.Matrix.IsBinaryRowStochastic`,
  `PaperLib.Matrix.isBinaryRowStochastic_iff_exists_rowSelector`,
  `PaperLib.Matrix.IsBinaryRowStochastic.rowSelector`,
  `PaperLib.Matrix.IsBinaryRowStochastic.apply_eq_ite`,
  `PaperLib.Matrix.IsBinaryRowStochastic.apply_rowSelector_self`,
  `PaperLib.Matrix.IsBinaryRowStochastic.mulVec_apply`,
  `PaperLib.Matrix.IsBinaryRowStochastic.mul_apply`,
  `PaperLib.Matrix.isBinaryRowStochastic_one`,
  `PaperLib.Matrix.IsBinaryRowStochastic.rowSelector_one`,
  `PaperLib.Matrix.IsBinaryRowStochastic.mul`, `PaperLib.Matrix.IsBinaryRowStochastic.backwardProd`,
  `PaperLib.Matrix.IsBinaryRowStochastic.eq_vecMulVec_single_iff`.
* `PaperLib.Matrix.norm_mulVec_le_of_mem_rowStochastic`,
  `PaperLib.Matrix.norm_backwardProd_mulVec_le_of_mem_rowStochastic`,
  `PaperLib.Matrix.backwardProd_nonneg_of_Ico`, `PaperLib.Matrix.backwardProd_nonneg`,
  `PaperLib.Matrix.backwardProd_mono_of_Ico`, `PaperLib.Matrix.backwardProd_mono`,
  `PaperLib.Matrix.backwardProd_eq_zero_of_mem_of_not_mem`,
  `PaperLib.Matrix.backwardProd_eq_zero_of_mem_finset_of_not_mem`.

## References

* Rohit Parasnis, Ashwin Verma, Massimo Franceschetti, Behrouz Touri, *A Random Adaptation
  Perspective on Distributed Averaging*, arXiv:2206.12709 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Backward matrix products and cocycle identities -/

section BackwardProd

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- Reverse-chronological backward product `Q (t₂ - 1) * ⋯ * Q t₁` of a discrete-time matrix
sequence `Q : ℕ → Matrix ι ι R` over `[t₁, t₂)`, equal to `1` whenever `t₂ ≤ t₁`. -/
@[expose] def backwardProd (Q : ℕ → Matrix ι ι R) (t₂ t₁ : ℕ) : Matrix ι ι R :=
  ((List.range (t₂ - t₁)).reverse.map fun k ↦ Q (t₁ + k)).prod

/-- Unfolding identity for `PaperLib.Matrix.backwardProd`. -/
theorem backwardProd_def (Q : ℕ → Matrix ι ι R) (t₂ t₁ : ℕ) :
    backwardProd Q t₂ t₁ = ((List.range (t₂ - t₁)).reverse.map fun k ↦ Q (t₁ + k)).prod := rfl

/-- The empty-horizon backward product `backwardProd Q t t` equals the identity matrix `1`. -/
@[simp, grind =]
theorem backwardProd_self (Q : ℕ → Matrix ι ι R) (t : ℕ) :
    backwardProd Q t t = 1 := by
  simp [backwardProd]

/-- Whenever `t₂ ≤ t₁`, the backward product `backwardProd Q t₂ t₁` equals `1`. -/
theorem backwardProd_of_le {Q : ℕ → Matrix ι ι R} {t₂ t₁ : ℕ} (h : t₂ ≤ t₁) :
    backwardProd Q t₂ t₁ = 1 := by
  simp [backwardProd, Nat.sub_eq_zero_of_le h]

/-- Left one-step recursion `backwardProd Q (t₂ + 1) t₁ = Q t₂ * backwardProd Q t₂ t₁` for
`t₁ ≤ t₂`. -/
theorem backwardProd_succ_left {Q : ℕ → Matrix ι ι R} {t₂ t₁ : ℕ} (h : t₁ ≤ t₂) :
    backwardProd Q (t₂ + 1) t₁ = Q t₂ * backwardProd Q t₂ t₁ := by
  rw [backwardProd_def, backwardProd_def, Nat.succ_sub h, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons,
    Nat.add_sub_of_le h]

/-- Single-step backward product `backwardProd Q (t + 1) t = Q t`. -/
@[simp, grind =]
theorem backwardProd_add_one (Q : ℕ → Matrix ι ι R) (t : ℕ) :
    backwardProd Q (t + 1) t = Q t := by
  rw [backwardProd_succ_left le_rfl, backwardProd_self, Matrix.mul_one]

/-- Right one-step recursion `backwardProd Q t₂ t₁ = backwardProd Q t₂ (t₁ + 1) * Q t₁` for
`t₁ < t₂`. -/
theorem backwardProd_step_right {Q : ℕ → Matrix ι ι R} {t₂ t₁ : ℕ} (h : t₁ < t₂) :
    backwardProd Q t₂ t₁ = backwardProd Q t₂ (t₁ + 1) * Q t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  clear h
  induction k with
  | zero =>
    rw [Nat.add_zero, backwardProd_add_one, backwardProd_self, Matrix.one_mul]
  | succ k ih =>
    have hle1 : t₁ ≤ t₁ + k + 1 := by omega
    have hle2 : t₁ + 1 ≤ t₁ + k + 1 := by omega
    rw [show t₁ + (k + 1) + 1 = (t₁ + k + 1) + 1 by omega,
      backwardProd_succ_left hle1, backwardProd_succ_left hle2, ih, Matrix.mul_assoc]

/-- Semigroup/cocycle identity `backwardProd Q t₃ t₂ * backwardProd Q t₂ t₁ = backwardProd Q t₃ t₁`
for `t₁ ≤ t₂ ≤ t₃`. -/
theorem backwardProd_mul_backwardProd {Q : ℕ → Matrix ι ι R} {t₃ t₂ t₁ : ℕ}
    (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    backwardProd Q t₃ t₂ * backwardProd Q t₂ t₁ = backwardProd Q t₃ t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h₂₃
  clear h₂₃
  induction k with
  | zero =>
    rw [Nat.add_zero, backwardProd_self, Matrix.one_mul]
  | succ k ih =>
    have hle1 : t₂ ≤ t₂ + k := Nat.le_add_right t₂ k
    have hle2 : t₁ ≤ t₂ + k := h₁₂.trans hle1
    rw [← Nat.add_assoc, backwardProd_succ_left hle1, backwardProd_succ_left hle2,
      Matrix.mul_assoc, ih]

/-- For a constant matrix sequence `fun _ ↦ M` and `t₁ ≤ t₂`, `backwardProd` reduces to the
matrix power `M ^ (t₂ - t₁)`. -/
@[simp]
theorem backwardProd_const (M : Matrix ι ι R) {t₂ t₁ : ℕ} (h : t₁ ≤ t₂) :
    backwardProd (fun _ ↦ M) t₂ t₁ = M ^ (t₂ - t₁) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, backwardProd_succ_left (Nat.le_add_right t₁ k), ih, pow_succ']

/-- Time-shift invariance of `PaperLib.Matrix.backwardProd`. -/
theorem backwardProd_shift (Q : ℕ → Matrix ι ι R) (d t₂ t₁ : ℕ) :
    backwardProd (fun t ↦ Q (t + d)) t₂ t₁ = backwardProd Q (t₂ + d) (t₁ + d) := by
  simp only [backwardProd_def, Nat.add_sub_add_right]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  rw [Nat.add_right_comm]

/-- Forward column-vector evolution: if `x (t + 1) = Q t *ᵥ x t` for all `t ≥ t₀`, then
`x t = backwardProd Q t t₀ *ᵥ x t₀` for all `t ≥ t₀`. -/
theorem eq_backwardProd_mulVec_of_succ {Q : ℕ → Matrix ι ι R} {x : ℕ → ι → R} {t₀ : ℕ}
    (hx : ∀ t, t₀ ≤ t → x (t + 1) = Q t *ᵥ x t) {t : ℕ} (ht : t₀ ≤ t) :
    x t = backwardProd Q t t₀ *ᵥ x t₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero =>
    rw [Nat.add_zero, backwardProd_self, one_mulVec]
  | succ k ih =>
    have hle : t₀ ≤ t₀ + k := Nat.le_add_right t₀ k
    rw [← Nat.add_assoc, hx (t₀ + k) hle, ih, mulVec_mulVec, backwardProd_succ_left hle]

/-- Backward row-vector adjoint evolution: if `z t = z (t + 1) ᵥ* Q t` for all `t < t_inf`, then
`z t = z t_inf ᵥ* backwardProd Q t_inf t` for all `t ≤ t_inf`. -/
theorem eq_vecMul_backwardProd_of_pred {Q : ℕ → Matrix ι ι R} {z : ℕ → ι → R} {t_inf : ℕ}
    (hz : ∀ t, t < t_inf → z t = z (t + 1) ᵥ* Q t) {t : ℕ} (ht : t ≤ t_inf) :
    z t = z t_inf ᵥ* backwardProd Q t_inf t := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  induction k generalizing t with
  | zero =>
    have hteq : t = t_inf := by omega
    subst hteq
    rw [backwardProd_self, vecMul_one]
  | succ k ih =>
    have hlt : t < t_inf := by omega
    have hle : t + 1 ≤ t_inf := by omega
    have hk' : t_inf = (t + 1) + k := by omega
    rw [hz t hlt, ih hle hk', vecMul_vecMul, ← backwardProd_step_right hlt]

/-- Block-zero propagation across `Set ι`: if `S` has no outgoing positive entries (`Q t i j = 0`
for all `i ∈ S`, `j ∉ S`, and `t ≥ t₁`), then `backwardProd Q t₂ t₁ i j = 0` for all `i ∈ S` and
`j ∉ S`. -/
theorem backwardProd_eq_zero_of_mem_of_not_mem {Q : ℕ → Matrix ι ι R} {S : Set ι} {t₂ t₁ : ℕ}
    (hQ : ∀ t, t₁ ≤ t → ∀ i ∈ S, ∀ j ∉ S, Q t i j = 0)
    {i : ι} (hi : i ∈ S) {j : ι} (hj : j ∉ S) :
    backwardProd Q t₂ t₁ i j = 0 := by
  classical
  rcases le_or_gt t₂ t₁ with hle | hlt
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    rw [backwardProd_of_le hle, Matrix.one_apply_ne hij]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    clear hlt
    induction k generalizing i j with
    | zero =>
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [Nat.add_zero, backwardProd_self, Matrix.one_apply_ne hij]
    | succ k ih =>
      have hle : t₁ ≤ t₁ + k := Nat.le_add_right t₁ k
      rw [← Nat.add_assoc, backwardProd_succ_left hle, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m ∈ S
      · exact mul_eq_zero_of_right _ (ih hm hj)
      · rw [hQ (t₁ + k) hle i hi m hm, zero_mul]

/-- Block-zero propagation across `Finset ι`: if `Q t i j = 0` for all `i ∈ S`, `j ∉ S`, and
`t ≥ t₁`, then `backwardProd Q t₂ t₁ i j = 0` for all `i ∈ S` and `j ∉ S`. -/
theorem backwardProd_eq_zero_of_mem_finset_of_not_mem {Q : ℕ → Matrix ι ι R} {S : Finset ι}
    {t₂ t₁ : ℕ} (hQ : ∀ t, t₁ ≤ t → ∀ i ∈ S, ∀ j ∉ S, Q t i j = 0)
    {i : ι} (hi : i ∈ S) {j : ι} (hj : j ∉ S) :
    backwardProd Q t₂ t₁ i j = 0 :=
  backwardProd_eq_zero_of_mem_of_not_mem (S := (S : Set ι)) hQ hi hj

end BackwardProd

/-! ### 2. Ordered semiring monotonicity and row-stochastic preservation -/

section OrderedSemiring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
variable [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- Entrywise nonnegativity of `backwardProd P t₂ t₁` when `P t` is entrywise nonnegative for
`t ∈ [t₁, t₂)`. -/
theorem backwardProd_nonneg_of_Ico {P : ℕ → Matrix ι ι R} {t₂ t₁ : ℕ}
    (hP : ∀ t, t₁ ≤ t → t < t₂ → ∀ i j, 0 ≤ P t i j) (i j : ι) :
    0 ≤ backwardProd P t₂ t₁ i j := by
  rcases le_or_gt t₂ t₁ with hle | hlt
  · rw [backwardProd_of_le hle]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    clear hlt
    induction k generalizing i j with
    | zero =>
      rw [Nat.add_zero, backwardProd_self]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    | succ k ih =>
      have hle : t₁ ≤ t₁ + k := Nat.le_add_right t₁ k
      have hlt' : t₁ + k < t₁ + (k + 1) := by omega
      rw [← Nat.add_assoc, backwardProd_succ_left hle, Matrix.mul_apply]
      refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (hP (t₁ + k) hle hlt' i m) ?_
      exact ih m j (fun t ht₁ ht₂ ↦ hP t ht₁ (by omega))

/-- Entrywise nonnegativity of `backwardProd P t₂ t₁` when every `P t` is entrywise nonnegative. -/
theorem backwardProd_nonneg {P : ℕ → Matrix ι ι R} (hP : ∀ t i j, 0 ≤ P t i j)
    (t₂ t₁ : ℕ) (i j : ι) : 0 ≤ backwardProd P t₂ t₁ i j :=
  backwardProd_nonneg_of_Ico (fun t _ _ i j ↦ hP t i j) i j

/-- Entrywise monotonicity of `backwardProd` on `[t₁, t₂)` when `0 ≤ P t ≤ Q t` entrywise for
`t ∈ [t₁, t₂)`. -/
theorem backwardProd_mono_of_Ico {P Q : ℕ → Matrix ι ι R} {t₂ t₁ : ℕ}
    (hP : ∀ t, t₁ ≤ t → t < t₂ → ∀ i j, 0 ≤ P t i j)
    (hPQ : ∀ t, t₁ ≤ t → t < t₂ → ∀ i j, P t i j ≤ Q t i j) (i j : ι) :
    backwardProd P t₂ t₁ i j ≤ backwardProd Q t₂ t₁ i j := by
  rcases le_or_gt t₂ t₁ with hle | hlt
  · rw [backwardProd_of_le hle, backwardProd_of_le hle]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    clear hlt
    induction k generalizing i j with
    | zero =>
      rw [Nat.add_zero, backwardProd_self, backwardProd_self]
    | succ k ih =>
      have hle : t₁ ≤ t₁ + k := Nat.le_add_right t₁ k
      have hlt' : t₁ + k < t₁ + (k + 1) := by omega
      have hP' : ∀ t, t₁ ≤ t → t < t₁ + k → ∀ u v, 0 ≤ P t u v :=
        fun t ht₁ ht₂ ↦ hP t ht₁ (by omega)
      have hPQ' : ∀ t, t₁ ≤ t → t < t₁ + k → ∀ u v, P t u v ≤ Q t u v :=
        fun t ht₁ ht₂ ↦ hPQ t ht₁ (by omega)
      rw [← Nat.add_assoc, backwardProd_succ_left hle, backwardProd_succ_left hle,
        Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul (hPQ (t₁ + k) hle hlt' i m)
        (ih m j hP' hPQ') (backwardProd_nonneg_of_Ico hP' m j) ?_
      exact (hP (t₁ + k) hle hlt' i m).trans (hPQ (t₁ + k) hle hlt' i m)

/-- Entrywise monotonicity of `backwardProd` when `0 ≤ P t ≤ Q t` entrywise at all times `t`. -/
theorem backwardProd_mono {P Q : ℕ → Matrix ι ι R} (hP : ∀ t i j, 0 ≤ P t i j)
    (hPQ : ∀ t i j, P t i j ≤ Q t i j) (t₂ t₁ : ℕ) (i j : ι) :
    backwardProd P t₂ t₁ i j ≤ backwardProd Q t₂ t₁ i j :=
  backwardProd_mono_of_Ico (fun t _ _ i j ↦ hP t i j) (fun t _ _ i j ↦ hPQ t i j) i j

/-- `backwardProd Q t₂ t₁` is row-stochastic whenever `Q t` is row-stochastic for all
`t ∈ [t₁, t₂)`. -/
theorem backwardProd_mem_rowStochastic_of_Ico {Q : ℕ → Matrix ι ι R} {t₂ t₁ : ℕ}
    (hQ : ∀ t, t₁ ≤ t → t < t₂ → Q t ∈ rowStochastic R ι) :
    backwardProd Q t₂ t₁ ∈ rowStochastic R ι := by
  rw [backwardProd_def]
  refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
  obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hM
  have hk_lt : k < t₂ - t₁ := List.mem_range.mp (List.mem_reverse.mp hk_mem)
  exact hQ (t₁ + k) (Nat.le_add_right t₁ k) (by omega)

/-- `backwardProd Q t₂ t₁` is row-stochastic whenever every `Q t` is row-stochastic. -/
theorem backwardProd_mem_rowStochastic {Q : ℕ → Matrix ι ι R}
    (hQ : ∀ t, Q t ∈ rowStochastic R ι) (t₂ t₁ : ℕ) :
    backwardProd Q t₂ t₁ ∈ rowStochastic R ι :=
  backwardProd_mem_rowStochastic_of_Ico fun t _ _ ↦ hQ t

/-- Multiplying the all-ones vector by `backwardProd Q t₂ t₁` yields `1` for row-stochastic
chains. -/
@[simp]
theorem backwardProd_mulVec_one_of_mem_rowStochastic {Q : ℕ → Matrix ι ι R}
    (hQ : ∀ t, Q t ∈ rowStochastic R ι) (t₂ t₁ : ℕ) :
    backwardProd Q t₂ t₁ *ᵥ 1 = 1 :=
  one_vecMul_of_mem_rowStochastic (backwardProd_mem_rowStochastic hQ t₂ t₁)

/-- Every row of `backwardProd Q t₂ t₁` sums to `1` for row-stochastic chains. -/
theorem sum_row_backwardProd_of_mem_rowStochastic {Q : ℕ → Matrix ι ι R}
    (hQ : ∀ t, Q t ∈ rowStochastic R ι) (t₂ t₁ : ℕ) (i : ι) :
    ∑ j, backwardProd Q t₂ t₁ i j = 1 :=
  sum_row_of_mem_rowStochastic (backwardProd_mem_rowStochastic hQ t₂ t₁) i

end OrderedSemiring

/-! ### 3. Binary row-stochastic matrices and row-selector dynamics -/

section BinaryRowStochastic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M` is binary row-stochastic if it is row-stochastic and every entry
belongs to `{0, 1}`. -/
@[expose] def IsBinaryRowStochastic (M : Matrix ι ι ℝ) : Prop :=
  M ∈ rowStochastic ℝ ι ∧ ∀ i j, M i j = 0 ∨ M i j = 1

/-- Unfolding identity for `PaperLib.Matrix.IsBinaryRowStochastic`. -/
theorem isBinaryRowStochastic_def (M : Matrix ι ι ℝ) :
    IsBinaryRowStochastic M ↔ M ∈ rowStochastic ℝ ι ∧ ∀ i j, M i j = 0 ∨ M i j = 1 := Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsBinaryRowStochastic` by membership in
`rowStochastic` and `{0, 1}`-valued entries. -/
@[grind =]
theorem isBinaryRowStochastic_iff {M : Matrix ι ι ℝ} :
    IsBinaryRowStochastic M ↔ M ∈ rowStochastic ℝ ι ∧ ∀ i j, M i j = 0 ∨ M i j = 1 := Iff.rfl

/-- Every binary row-stochastic matrix belongs to `rowStochastic ℝ ι`. -/
theorem IsBinaryRowStochastic.mem_rowStochastic {M : Matrix ι ι ℝ}
    (hM : IsBinaryRowStochastic M) : M ∈ rowStochastic ℝ ι := hM.1

/-- Every entry of a binary row-stochastic matrix is `0` or `1`. -/
theorem IsBinaryRowStochastic.eq_zero_or_eq_one {M : Matrix ι ι ℝ}
    (hM : IsBinaryRowStochastic M) (i j : ι) : M i j = 0 ∨ M i j = 1 := hM.2 i j

/-- Row-selector characterization: `M` is binary row-stochastic if and only if there exists a
row-selector map `σ : ι → ι` such that `M i j = if j = σ i then 1 else 0` for all `i, j`. -/
theorem isBinaryRowStochastic_iff_exists_rowSelector {M : Matrix ι ι ℝ} :
    IsBinaryRowStochastic M ↔ ∃ σ : ι → ι, ∀ i j, M i j = if j = σ i then 1 else 0 := by
  constructor
  · intro hM
    have hex : ∀ i : ι, ∃ k : ι, M i k = 1 := fun i ↦ by
      by_contra! hne
      have hzero : ∀ k : ι, M i k = 0 := fun k ↦ (hM.2 i k).resolve_right (hne k)
      have hsum : ∑ k : ι, M i k = 0 := Finset.sum_eq_zero fun k _ ↦ hzero k
      linarith [sum_row_of_mem_rowStochastic hM.1 i]
    choose σ hσ using hex
    refine ⟨σ, fun i j ↦ ?_⟩
    by_cases hj : j = σ i
    · subst hj; simp [hσ i]
    · simp only [hj, ↓reduceIte]
      have hpair : M i j + M i (σ i) ≤ ∑ k : ι, M i k := by
        rw [← Finset.sum_pair hj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ ↦ nonneg_of_mem_rowStochastic hM.1
      have hnn : 0 ≤ M i j := nonneg_of_mem_rowStochastic hM.1
      linarith [hσ i, sum_row_of_mem_rowStochastic hM.1 i]
  · rintro ⟨σ, hσ⟩
    refine ⟨mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
    · rw [hσ i j]; split_ifs <;> norm_num
    · simp [hσ i]
    · rw [hσ i j]; by_cases h : j = σ i <;> simp [h]

/-- Row-selector function `σ : ι → ι` associated with a binary row-stochastic matrix `M`, picking
for each row `i` the unique column `j` with `M i j = 1`. -/
@[expose] noncomputable def IsBinaryRowStochastic.rowSelector {M : Matrix ι ι ℝ}
    (hM : IsBinaryRowStochastic M) : ι → ι :=
  (isBinaryRowStochastic_iff_exists_rowSelector.mp hM).choose

/-- Entrywise indicator formula for a binary row-stochastic matrix in terms of `hM.rowSelector`. -/
theorem IsBinaryRowStochastic.apply_eq_ite {M : Matrix ι ι ℝ}
    (hM : IsBinaryRowStochastic M) (i j : ι) :
    M i j = if j = hM.rowSelector i then 1 else 0 :=
  (isBinaryRowStochastic_iff_exists_rowSelector.mp hM).choose_spec i j

/-- Each row `i` of a binary row-stochastic matrix has `1` at column `hM.rowSelector i`. -/
theorem IsBinaryRowStochastic.apply_rowSelector_self {M : Matrix ι ι ℝ}
    (hM : IsBinaryRowStochastic M) (i : ι) :
    M i (hM.rowSelector i) = 1 := by
  simp [hM.apply_eq_ite]

/-- Applying a binary row-stochastic matrix `M` to a vector `x` selects coordinate
`hM.rowSelector i` in row `i`. -/
@[simp]
theorem IsBinaryRowStochastic.mulVec_apply {M : Matrix ι ι ℝ}
    (hM : IsBinaryRowStochastic M) (x : ι → ℝ) (i : ι) :
    (M *ᵥ x) i = x (hM.rowSelector i) := by
  simp [mulVec, dotProduct, hM.apply_eq_ite]

/-- Left-multiplying any matrix `N` by a binary row-stochastic matrix `A` selects row
`hA.rowSelector i` of `N` in row `i`. -/
theorem IsBinaryRowStochastic.mul_apply {A : Matrix ι ι ℝ}
    (hA : IsBinaryRowStochastic A) (N : Matrix ι ι ℝ) (i j : ι) :
    (A * N) i j = N (hA.rowSelector i) j := by
  simp [Matrix.mul_apply, hA.apply_eq_ite]

/-- The identity matrix is binary row-stochastic. -/
theorem isBinaryRowStochastic_one : IsBinaryRowStochastic (1 : Matrix ι ι ℝ) := by
  refine ⟨Submonoid.one_mem _, fun i j ↦ ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Any binary-row-stochastic witness on the identity matrix has the identity row selector. -/
@[simp]
theorem IsBinaryRowStochastic.rowSelector_one
    (h1 : IsBinaryRowStochastic (1 : Matrix ι ι ℝ)) (i : ι) :
    h1.rowSelector i = i := by
  have h := h1.apply_rowSelector_self i
  by_contra hne
  rw [Matrix.one_apply_ne (Ne.symm hne)] at h
  exact zero_ne_one h

/-- The product of two binary row-stochastic matrices is binary row-stochastic. -/
theorem IsBinaryRowStochastic.mul {A B : Matrix ι ι ℝ}
    (hA : IsBinaryRowStochastic A) (hB : IsBinaryRowStochastic B) :
    IsBinaryRowStochastic (A * B) := by
  refine ⟨Submonoid.mul_mem _ hA.mem_rowStochastic hB.mem_rowStochastic, fun i j ↦ ?_⟩
  rw [hA.mul_apply]
  exact hB.eq_zero_or_eq_one (hA.rowSelector i) j

/-- Any backward product of binary row-stochastic matrices is binary row-stochastic. -/
theorem IsBinaryRowStochastic.backwardProd {Q : ℕ → Matrix ι ι ℝ}
    (hQ : ∀ t, IsBinaryRowStochastic (Q t)) (t₂ t₁ : ℕ) :
    IsBinaryRowStochastic (PaperLib.Matrix.backwardProd Q t₂ t₁) := by
  rcases le_or_gt t₂ t₁ with hle | hlt
  · rw [backwardProd_of_le hle]
    exact isBinaryRowStochastic_one
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    clear hlt
    induction k with
    | zero =>
      rw [Nat.add_zero, backwardProd_self]
      exact isBinaryRowStochastic_one
    | succ k ih =>
      rw [← Nat.add_assoc, backwardProd_succ_left (Nat.le_add_right t₁ k)]
      exact (hQ (t₁ + k)).mul ih

/-- Rank-one consensus characterization for binary row-stochastic matrices:
`M = vecMulVec 1 (Pi.single ℓ 1)` if and only if column `ℓ` consists entirely of `1`s. -/
theorem IsBinaryRowStochastic.eq_vecMulVec_single_iff {M : Matrix ι ι ℝ} {ℓ : ι}
    (hM : IsBinaryRowStochastic M) :
    M = vecMulVec 1 (Pi.single ℓ (1 : ℝ)) ↔ ∀ i : ι, M i ℓ = 1 := by
  constructor
  · intro hEq i
    rw [hEq, vecMulVec_apply, Pi.one_apply, one_mul, Pi.single_eq_same]
  · intro hcol
    ext i j
    rw [vecMulVec_apply, Pi.one_apply, one_mul]
    by_cases hj : j = ℓ
    · subst hj; rw [hcol i, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj]
      have hpair : M i j + M i ℓ ≤ ∑ k : ι, M i k := by
        rw [← Finset.sum_pair hj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ ↦ nonneg_of_mem_rowStochastic hM.1
      have hnn : 0 ≤ M i j := nonneg_of_mem_rowStochastic hM.1
      linarith [hcol i, sum_row_of_mem_rowStochastic hM.1 i]

end BinaryRowStochastic

/-! ### 4. Supremum-norm nonexpansiveness of row-stochastic matrices -/

section NormContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every real row-stochastic matrix is nonexpansive in the `ℓ^∞` (`Pi` supremum) norm:
`‖M *ᵥ x‖ ≤ ‖x‖`. -/
theorem norm_mulVec_le_of_mem_rowStochastic {M : Matrix ι ι ℝ}
    (hM : M ∈ rowStochastic ℝ ι) (x : ι → ℝ) :
    ‖M *ᵥ x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
  calc
    ‖(M *ᵥ x) i‖ = ‖∑ j : ι, M i j * x j‖ := rfl
    _ ≤ ∑ j : ι, ‖M i j * x j‖ := norm_sum_le _ _
    _ = ∑ j : ι, M i j * ‖x j‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (nonneg_of_mem_rowStochastic hM)]
    _ ≤ ∑ j : ι, M i j * ‖x‖ :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (nonneg_of_mem_rowStochastic hM)
    _ = (∑ j : ι, M i j) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖x‖ := by rw [sum_row_of_mem_rowStochastic hM i, one_mul]

/-- Backward products of row-stochastic chains are nonexpansive in the `ℓ^∞` norm. -/
theorem norm_backwardProd_mulVec_le_of_mem_rowStochastic {Q : ℕ → Matrix ι ι ℝ}
    (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι) (t₂ t₁ : ℕ) (x : ι → ℝ) :
    ‖backwardProd Q t₂ t₁ *ᵥ x‖ ≤ ‖x‖ :=
  norm_mulVec_le_of_mem_rowStochastic (backwardProd_mem_rowStochastic hQ t₂ t₁) x

end NormContraction

end PaperLib.Matrix
