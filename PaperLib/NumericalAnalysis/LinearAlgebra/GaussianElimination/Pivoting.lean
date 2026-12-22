module

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Elimination Pivoting Classes, Partial-Pivoting Sharpness, and Compact Attainment

Pivoted Gaussian elimination over normed fields and `RCLike` fields (`ℝ`, `ℂ`): pivoting
matrix classes (`PP`, `CP`, `RP`, `CP^ε`, `RP^ε`), inclusions, Schur determinant factorization,
threshold rook growth bounds, `2 ^ (n - 1)` partial-pivoting sharpness, `CP` attainment, and
`Fin 2`/`Fin 3` witnesses over `ℝ`.

## Main declarations

* `Matrix.partialPivotedSet`, `Matrix.completePivotedSet`, `Matrix.rookPivotedSet`,
  `Matrix.thresholdCompletePivotedSet`, `Matrix.thresholdRookPivotedSet`.
* `Matrix.geMaxNorm_geIter_eq_pivot`, `Matrix.geTraceMaxNorm_eq_sup_pivots`,
  `Matrix.growthFactor_eq_sup_pivots_div`,
  `Matrix.growthFactorSup_completePivotedSet_complexOfReal`.
* `Matrix.det_eq_mul_det_schurComplement0`, `Matrix.hasNonzeroPivots_of_col_bound`,
  `Matrix.growthFactor_le_prod_of_mem_thresholdRookPivotedSet`, `Matrix.wilkinsonPivotMatrix`,
  `Matrix.det_wilkinsonPivotMatrix`, `Matrix.growthFactorSup_partialPivotedSet_eq_two_pow`.
* `Matrix.exists_optimal_mem_completePivotedSet`,
  `Matrix.isGreatest_growthFactor_completePivotedSet`,
  `Matrix.one_le_growthFactorSup_completePivotedSet`,
  `Matrix.two_le_growthFactorSup_completePivotedSet`.

## References

* Alan Edelman, John Urschel, *Some New Results on the Maximum Growth Factor in Gaussian
  Elimination*, arXiv:2303.04892 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

private lemma le_ciSup_of_le_finite {α : Sort*} [Finite α] {f : α → ℝ} {c : ℝ} (i : α)
    (h : c ≤ f i) : c ≤ ⨆ j, f j := le_trans h (le_ciSup (Set.finite_range f).bddAbove i)

private lemma exists_ciSup_eq_of_finite {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ i₀ : α, (⨆ i : α, f i) = f i₀ := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i₀, le_antisymm (ciSup_le fun i ↦ hi₀ ▸ Finset.le_sup' f (Finset.mem_univ i))
    (le_ciSup (Set.finite_range f).bddAbove i₀)⟩

private lemma tendsto_ciSup_of_finite {α : Type*} [Finite α] [Nonempty α] {f : ℕ → α → ℝ}
    {c : α → ℝ} (hf : ∀ i : α, Filter.Tendsto (fun m ↦ f m i) Filter.atTop (nhds (c i))) :
    Filter.Tendsto (fun m ↦ ⨆ i : α, f m i) Filter.atTop (nhds (⨆ i : α, c i)) := by
  have : Fintype α := Fintype.ofFinite α
  have hsup : ∀ g : α → ℝ, (⨆ i : α, g i) = Finset.univ.sup' Finset.univ_nonempty g := fun g ↦
    le_antisymm (ciSup_le fun i ↦ Finset.le_sup' g (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Set.finite_range g).bddAbove i)
  simpa only [hsup] using Filter.Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ ↦ hf i

/-! ### Section 1: Pivoting Matrix Classes and Basic Closure Properties -/
section PivotingSets

variable {n : ℕ} {K : Type*} [NormedField K]

/-- Partial pivoting class `PP_n(S)`: nonsingular `n × n` matrices with entries in `S` whose
active column entries at every step `k` have norm at most `‖geIter A k k k‖`. -/
def partialPivotedSet (n : ℕ) (S : Set K) : Set (Matrix (Fin n) (Fin n) K) :=
  {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧
    ∀ k i : Fin n, k ≤ i → ‖geIter A k.val i k‖ ≤ ‖geIter A k.val k k‖}

/-- Complete pivoting class `CP_n(S)`: nonsingular `n × n` matrices with entries in `S` whose
active trailing submatrix at every step `k` has entry norms at most `‖geIter A k k k‖`. -/
def completePivotedSet (n : ℕ) (S : Set K) : Set (Matrix (Fin n) (Fin n) K) :=
  {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧
    ∀ k i j : Fin n, k ≤ i → k ≤ j → ‖geIter A k.val i j‖ ≤ ‖geIter A k.val k k‖}

/-- Rook pivoting class `RP_n(S)`: nonsingular `n × n` matrices with entries in `S` whose active
pivot column and row at every step `k` have entry norms at most `‖geIter A k k k‖`. -/
def rookPivotedSet (n : ℕ) (S : Set K) : Set (Matrix (Fin n) (Fin n) K) :=
  {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧ ∀ k : Fin n,
    (∀ i : Fin n, k ≤ i → ‖geIter A k.val i k‖ ≤ ‖geIter A k.val k k‖) ∧
    (∀ j : Fin n, k ≤ j → ‖geIter A k.val k j‖ ≤ ‖geIter A k.val k k‖)}

/-- Threshold complete pivoting class `CP^ε_n(S)`: nonsingular `n × n` matrices with entries in `S`
whose off-pivot active entries at step `k` satisfy `‖·‖ ≤ (1 + ε k) * ‖geIter A k k k‖`. -/
def thresholdCompletePivotedSet (S : Set K) (ε : Fin (n - 1) → ℝ) :
    Set (Matrix (Fin n) (Fin n) K) :=
  {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧ ∀ (k : Fin (n - 1)) (i j : Fin n),
    Fin.castLE (Nat.sub_le n 1) k ≤ i → Fin.castLE (Nat.sub_le n 1) k ≤ j →
      (i, j) ≠ (Fin.castLE (Nat.sub_le n 1) k, Fin.castLE (Nat.sub_le n 1) k) →
      ‖geIter A k.val i j‖ ≤ (1 + ε k) *
        ‖geIter A k.val (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖}

/-- Threshold rook pivoting class `RP^ε_n(S)`: nonsingular `n × n` matrices with entries in `S`
whose strictly trailing pivot-column and pivot-row entries at step `k` satisfy
`‖·‖ ≤ (1 + ε k) * ‖geIter A k k k‖`. -/
def thresholdRookPivotedSet (S : Set K) (ε : Fin (n - 1) → ℝ) :
    Set (Matrix (Fin n) (Fin n) K) :=
  {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧ ∀ k : Fin (n - 1),
    (∀ i : Fin n, Fin.castLE (Nat.sub_le n 1) k < i →
      ‖geIter A k.val i (Fin.castLE (Nat.sub_le n 1) k)‖ ≤ (1 + ε k) *
        ‖geIter A k.val (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖) ∧
    (∀ j : Fin n, Fin.castLE (Nat.sub_le n 1) k < j →
      ‖geIter A k.val (Fin.castLE (Nat.sub_le n 1) k) j‖ ≤ (1 + ε k) *
        ‖geIter A k.val (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖)}

theorem partialPivotedSet_def (n : ℕ) (S : Set K) : partialPivotedSet n S =
    {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧
      ∀ k i : Fin n, k ≤ i → ‖geIter A k.val i k‖ ≤ ‖geIter A k.val k k‖} := rfl

theorem mem_partialPivotedSet_iff (n : ℕ) (S : Set K) (A : Matrix (Fin n) (Fin n) K) :
    A ∈ partialPivotedSet n S ↔ A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧
      ∀ k i : Fin n, k ≤ i → ‖geIter A k.val i k‖ ≤ ‖geIter A k.val k k‖ := Iff.rfl

theorem completePivotedSet_def (n : ℕ) (S : Set K) : completePivotedSet n S =
    {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧
      ∀ k i j : Fin n, k ≤ i → k ≤ j → ‖geIter A k.val i j‖ ≤ ‖geIter A k.val k k‖} := rfl

theorem mem_completePivotedSet_iff (n : ℕ) (S : Set K) (A : Matrix (Fin n) (Fin n) K) :
    A ∈ completePivotedSet n S ↔ A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧
      ∀ k i j : Fin n, k ≤ i → k ≤ j → ‖geIter A k.val i j‖ ≤ ‖geIter A k.val k k‖ := Iff.rfl

theorem rookPivotedSet_def (n : ℕ) (S : Set K) : rookPivotedSet n S =
    {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧ ∀ k : Fin n,
      (∀ i : Fin n, k ≤ i → ‖geIter A k.val i k‖ ≤ ‖geIter A k.val k k‖) ∧
      (∀ j : Fin n, k ≤ j → ‖geIter A k.val k j‖ ≤ ‖geIter A k.val k k‖)} := rfl

theorem mem_rookPivotedSet_iff (n : ℕ) (S : Set K) (A : Matrix (Fin n) (Fin n) K) :
    A ∈ rookPivotedSet n S ↔ A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧ ∀ k : Fin n,
      (∀ i : Fin n, k ≤ i → ‖geIter A k.val i k‖ ≤ ‖geIter A k.val k k‖) ∧
      (∀ j : Fin n, k ≤ j → ‖geIter A k.val k j‖ ≤ ‖geIter A k.val k k‖) := Iff.rfl

theorem thresholdCompletePivotedSet_def (S : Set K) (ε : Fin (n - 1) → ℝ) :
    thresholdCompletePivotedSet S ε = {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧
      ∀ (k : Fin (n - 1)) (i j : Fin n),
        Fin.castLE (Nat.sub_le n 1) k ≤ i → Fin.castLE (Nat.sub_le n 1) k ≤ j →
          (i, j) ≠ (Fin.castLE (Nat.sub_le n 1) k, Fin.castLE (Nat.sub_le n 1) k) →
          ‖geIter A k.val i j‖ ≤ (1 + ε k) * ‖geIter A k.val
            (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖} := rfl

theorem mem_thresholdCompletePivotedSet_iff (S : Set K) (ε : Fin (n - 1) → ℝ)
    (A : Matrix (Fin n) (Fin n) K) : A ∈ thresholdCompletePivotedSet S ε ↔
      A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧ ∀ (k : Fin (n - 1)) (i j : Fin n),
        Fin.castLE (Nat.sub_le n 1) k ≤ i → Fin.castLE (Nat.sub_le n 1) k ≤ j →
          (i, j) ≠ (Fin.castLE (Nat.sub_le n 1) k, Fin.castLE (Nat.sub_le n 1) k) →
          ‖geIter A k.val i j‖ ≤ (1 + ε k) * ‖geIter A k.val
            (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖ := Iff.rfl

theorem thresholdRookPivotedSet_def (S : Set K) (ε : Fin (n - 1) → ℝ) :
    thresholdRookPivotedSet S ε = {A | A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧ ∀ k : Fin (n - 1),
      (∀ i : Fin n, Fin.castLE (Nat.sub_le n 1) k < i →
        ‖geIter A k.val i (Fin.castLE (Nat.sub_le n 1) k)‖ ≤ (1 + ε k) * ‖geIter A k.val
          (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖) ∧
      (∀ j : Fin n, Fin.castLE (Nat.sub_le n 1) k < j →
        ‖geIter A k.val (Fin.castLE (Nat.sub_le n 1) k) j‖ ≤ (1 + ε k) * ‖geIter A k.val
          (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖)} := rfl

theorem mem_thresholdRookPivotedSet_iff (S : Set K) (ε : Fin (n - 1) → ℝ)
    (A : Matrix (Fin n) (Fin n) K) : A ∈ thresholdRookPivotedSet S ε ↔
      A.det ≠ 0 ∧ (∀ i j, A i j ∈ S) ∧ ∀ k : Fin (n - 1),
        (∀ i : Fin n, Fin.castLE (Nat.sub_le n 1) k < i →
          ‖geIter A k.val i (Fin.castLE (Nat.sub_le n 1) k)‖ ≤ (1 + ε k) * ‖geIter A k.val
            (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖) ∧
        (∀ j : Fin n, Fin.castLE (Nat.sub_le n 1) k < j →
          ‖geIter A k.val (Fin.castLE (Nat.sub_le n 1) k) j‖ ≤ (1 + ε k) * ‖geIter A k.val
            (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖) := Iff.rfl

theorem partialPivotedSet_subset_of_subset {S T : Set K} (hST : S ⊆ T) : partialPivotedSet n S ⊆
    partialPivotedSet n T := fun _ ⟨hd, hS, hP⟩ ↦ ⟨hd, fun i j ↦ hST (hS i j), hP⟩

theorem completePivotedSet_subset_of_subset {S T : Set K} (hST : S ⊆ T) : completePivotedSet n S ⊆
    completePivotedSet n T := fun _ ⟨hd, hS, hP⟩ ↦ ⟨hd, fun i j ↦ hST (hS i j), hP⟩

theorem rookPivotedSet_subset_of_subset {S T : Set K} (hST : S ⊆ T) : rookPivotedSet n S ⊆
    rookPivotedSet n T := fun _ ⟨hd, hS, hP⟩ ↦ ⟨hd, fun i j ↦ hST (hS i j), hP⟩

theorem thresholdCompletePivotedSet_subset_of_subset {S T : Set K} (hST : S ⊆ T)
    (ε : Fin (n - 1) → ℝ) : thresholdCompletePivotedSet S ε ⊆ thresholdCompletePivotedSet T ε :=
  fun _ ⟨hd, hS, hP⟩ ↦ ⟨hd, fun i j ↦ hST (hS i j), hP⟩

theorem thresholdRookPivotedSet_subset_of_subset {S T : Set K} (hST : S ⊆ T)
    (ε : Fin (n - 1) → ℝ) : thresholdRookPivotedSet S ε ⊆ thresholdRookPivotedSet T ε :=
  fun _ ⟨hd, hS, hP⟩ ↦ ⟨hd, fun i j ↦ hST (hS i j), hP⟩

/-- The identity matrix belongs to `completePivotedSet n S` whenever `0, 1 ∈ S`. -/
theorem one_mem_completePivotedSet {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S) :
    (1 : Matrix (Fin n) (Fin n) K) ∈ completePivotedSet n S :=
  ⟨by simp, fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij, h0, h1],
    fun k i j _ _ ↦ by
      rw [geIter_one, Matrix.one_apply_eq]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩

/-- The identity matrix belongs to `rookPivotedSet n S` whenever `0, 1 ∈ S`. -/
theorem one_mem_rookPivotedSet {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S) :
    (1 : Matrix (Fin n) (Fin n) K) ∈ rookPivotedSet n S :=
  have h := one_mem_completePivotedSet (n := n) h0 h1
  ⟨h.1, h.2.1, fun k ↦ ⟨fun i hik ↦ h.2.2 k i k hik le_rfl, fun j hkj ↦ h.2.2 k k j le_rfl hkj⟩⟩

/-- The identity matrix belongs to `partialPivotedSet n S` whenever `0, 1 ∈ S`. -/
theorem one_mem_partialPivotedSet {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S) :
    (1 : Matrix (Fin n) (Fin n) K) ∈ partialPivotedSet n S :=
  have h := one_mem_completePivotedSet (n := n) h0 h1
  ⟨h.1, h.2.1, fun k i hik ↦ h.2.2 k i k hik le_rfl⟩

/-- The identity matrix belongs to `thresholdCompletePivotedSet S ε` when `0, 1 ∈ S` and `ε ≥ 0`. -/
theorem one_mem_thresholdCompletePivotedSet {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S)
    {ε : Fin (n - 1) → ℝ} (hε : ∀ k, 0 ≤ ε k) :
    (1 : Matrix (Fin n) (Fin n) K) ∈ thresholdCompletePivotedSet S ε := by
  refine ⟨by simp, fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij, h0, h1],
    fun k i j _ _ _ ↦ ?_⟩
  rw [geIter_one, Matrix.one_apply_eq, norm_one, mul_one]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> linarith [hε k]

/-- The identity matrix belongs to `thresholdRookPivotedSet S ε` when `0, 1 ∈ S` and `ε ≥ -1`. -/
theorem one_mem_thresholdRookPivotedSet {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S)
    {ε : Fin (n - 1) → ℝ} (hε : ∀ k, -1 ≤ ε k) :
    (1 : Matrix (Fin n) (Fin n) K) ∈ thresholdRookPivotedSet S ε := by
  refine ⟨by simp, fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij, h0, h1],
    fun k ↦ ⟨fun i hik ↦ by rw [geIter_one, Matrix.one_apply_eq, Matrix.one_apply_ne hik.ne',
        norm_zero, norm_one, mul_one]; linarith [hε k],
      fun j hkj ↦ by rw [geIter_one, Matrix.one_apply_eq, Matrix.one_apply_ne hkj.ne,
        norm_zero, norm_one, mul_one]; linarith [hε k]⟩⟩

private lemma det_smul_ne_zero {c : K} (hc : c ≠ 0) {A : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0) : (c • A).det ≠ 0 :=
  by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero n hc) hA

theorem smul_mem_partialPivotedSet {c : K} (hc : c ≠ 0) {S : Set K} (hS : ∀ x ∈ S, c * x ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ partialPivotedSet n S) :
    c • A ∈ partialPivotedSet n S :=
  ⟨det_smul_ne_zero hc hA.1, fun i j ↦ hS _ (hA.2.1 i j), fun k i hik ↦ by
    simpa [geIter_smul] using mul_le_mul_of_nonneg_left (hA.2.2 k i hik) (norm_nonneg c)⟩

theorem smul_mem_completePivotedSet {c : K} (hc : c ≠ 0) {S : Set K} (hS : ∀ x ∈ S, c * x ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ completePivotedSet n S) :
    c • A ∈ completePivotedSet n S :=
  ⟨det_smul_ne_zero hc hA.1, fun i j ↦ hS _ (hA.2.1 i j), fun k i j hik hjk ↦ by
    simpa [geIter_smul] using mul_le_mul_of_nonneg_left (hA.2.2 k i j hik hjk) (norm_nonneg c)⟩

theorem smul_mem_rookPivotedSet {c : K} (hc : c ≠ 0) {S : Set K} (hS : ∀ x ∈ S, c * x ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ rookPivotedSet n S) : c • A ∈ rookPivotedSet n S :=
  ⟨det_smul_ne_zero hc hA.1, fun i j ↦ hS _ (hA.2.1 i j), fun k ↦
    ⟨fun i hik ↦ by simpa [geIter_smul] using
      mul_le_mul_of_nonneg_left ((hA.2.2 k).1 i hik) (norm_nonneg c),
     fun j hkj ↦ by simpa [geIter_smul] using
      mul_le_mul_of_nonneg_left ((hA.2.2 k).2 j hkj) (norm_nonneg c)⟩⟩

theorem smul_mem_thresholdCompletePivotedSet {c : K} (hc : c ≠ 0) {S : Set K}
    (hS : ∀ x ∈ S, c * x ∈ S) {ε : Fin (n - 1) → ℝ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ thresholdCompletePivotedSet S ε) : c • A ∈ thresholdCompletePivotedSet S ε :=
  ⟨det_smul_ne_zero hc hA.1, fun i j ↦ hS _ (hA.2.1 i j), fun k i j hik hjk hij ↦ by
    simp only [geIter_smul, Matrix.smul_apply, smul_eq_mul, norm_mul]; rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA.2.2 k i j hik hjk hij) (norm_nonneg c)⟩

theorem smul_mem_thresholdRookPivotedSet {c : K} (hc : c ≠ 0) {S : Set K}
    (hS : ∀ x ∈ S, c * x ∈ S) {ε : Fin (n - 1) → ℝ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ thresholdRookPivotedSet S ε) : c • A ∈ thresholdRookPivotedSet S ε :=
  ⟨det_smul_ne_zero hc hA.1, fun i j ↦ hS _ (hA.2.1 i j), fun k ↦
    ⟨fun i hik ↦ by simpa [geIter_smul, mul_left_comm] using
      mul_le_mul_of_nonneg_left ((hA.2.2 k).1 i hik) (norm_nonneg c),
     fun j hkj ↦ by simpa [geIter_smul, mul_left_comm] using
      mul_le_mul_of_nonneg_left ((hA.2.2 k).2 j hkj) (norm_nonneg c)⟩⟩

theorem transpose_mem_completePivotedSet_iff {S : Set K} {A : Matrix (Fin n) (Fin n) K} :
    Aᵀ ∈ completePivotedSet n S ↔ A ∈ completePivotedSet n S := by
  have h : ∀ M : Matrix (Fin n) (Fin n) K,
      M ∈ completePivotedSet n S → Mᵀ ∈ completePivotedSet n S :=
    fun _ ⟨hd, hS, hP⟩ ↦ ⟨by simpa using hd, fun i j ↦ hS j i,
      fun k i j hik hjk ↦ by simpa [← geIter_transpose] using hP k j i hjk hik⟩
  exact ⟨fun hm ↦ Matrix.transpose_transpose A ▸ h Aᵀ hm, h A⟩

theorem transpose_mem_rookPivotedSet_iff {S : Set K} {A : Matrix (Fin n) (Fin n) K} :
    Aᵀ ∈ rookPivotedSet n S ↔ A ∈ rookPivotedSet n S := by
  have h : ∀ M : Matrix (Fin n) (Fin n) K,
      M ∈ rookPivotedSet n S → Mᵀ ∈ rookPivotedSet n S :=
    fun _ ⟨hd, hS, hP⟩ ↦ ⟨by simpa using hd, fun i j ↦ hS j i,
      fun k ↦ ⟨fun i hik ↦ by simpa [← geIter_transpose] using (hP k).2 i hik,
        fun j hkj ↦ by simpa [← geIter_transpose] using (hP k).1 j hkj⟩⟩
  exact ⟨fun hm ↦ Matrix.transpose_transpose A ▸ h Aᵀ hm, h A⟩

theorem transpose_mem_thresholdCompletePivotedSet_iff {S : Set K} {ε : Fin (n - 1) → ℝ}
    {A : Matrix (Fin n) (Fin n) K} :
    Aᵀ ∈ thresholdCompletePivotedSet S ε ↔ A ∈ thresholdCompletePivotedSet S ε := by
  have h : ∀ M : Matrix (Fin n) (Fin n) K,
      M ∈ thresholdCompletePivotedSet S ε → Mᵀ ∈ thresholdCompletePivotedSet S ε :=
    fun _ ⟨hd, hS, hP⟩ ↦ ⟨by simpa using hd, fun i j ↦ hS j i,
      fun k i j hik hjk hij ↦ by
        simpa [← geIter_transpose] using hP k j i hjk hik fun e ↦
          hij (Prod.ext (Prod.ext_iff.mp e).2 (Prod.ext_iff.mp e).1)⟩
  exact ⟨fun hm ↦ Matrix.transpose_transpose A ▸ h Aᵀ hm, h A⟩

theorem transpose_mem_thresholdRookPivotedSet_iff {S : Set K} {ε : Fin (n - 1) → ℝ}
    {A : Matrix (Fin n) (Fin n) K} :
    Aᵀ ∈ thresholdRookPivotedSet S ε ↔ A ∈ thresholdRookPivotedSet S ε := by
  have h : ∀ M : Matrix (Fin n) (Fin n) K,
      M ∈ thresholdRookPivotedSet S ε → Mᵀ ∈ thresholdRookPivotedSet S ε :=
    fun _ ⟨hd, hS, hP⟩ ↦ ⟨by simpa using hd, fun i j ↦ hS j i,
      fun k ↦ ⟨fun i hik ↦ by simpa [← geIter_transpose] using (hP k).2 i hik,
        fun j hkj ↦ by simpa [← geIter_transpose] using (hP k).1 j hkj⟩⟩
  exact ⟨fun hm ↦ Matrix.transpose_transpose A ▸ h Aᵀ hm, h A⟩

section ConjTranspose

variable [StarRing K] [NormedStarGroup K]

theorem conjTranspose_mem_completePivotedSet {S : Set K} (hS : ∀ x ∈ S, star x ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ completePivotedSet n S) : Aᴴ ∈
      completePivotedSet n S :=
  ⟨by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hA.1, fun i j ↦ hS _ (hA.2.1 j i),
    fun k i j hik hjk ↦ by simpa [← geIter_conjTranspose] using hA.2.2 k j i hjk hik⟩

theorem conjTranspose_mem_rookPivotedSet {S : Set K} (hS : ∀ x ∈ S, star x ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ rookPivotedSet n S) : Aᴴ ∈ rookPivotedSet n S :=
  ⟨by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hA.1, fun i j ↦ hS _ (hA.2.1 j i),
    fun k ↦ ⟨fun i hik ↦ by simpa [← geIter_conjTranspose] using (hA.2.2 k).2 i hik,
      fun j hkj ↦ by simpa [← geIter_conjTranspose] using (hA.2.2 k).1 j hkj⟩⟩

theorem conjTranspose_mem_thresholdCompletePivotedSet {S : Set K} (hS : ∀ x ∈ S, star x ∈ S)
    {ε : Fin (n - 1) → ℝ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ thresholdCompletePivotedSet S ε) : Aᴴ ∈ thresholdCompletePivotedSet S ε :=
  ⟨by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hA.1, fun i j ↦ hS _ (hA.2.1 j i),
    fun k i j hik hjk hij ↦ by
      simpa [← geIter_conjTranspose] using hA.2.2 k j i hjk hik (fun h ↦ hij (by simp_all))⟩

theorem conjTranspose_mem_thresholdRookPivotedSet {S : Set K} (hS : ∀ x ∈ S, star x ∈ S)
    {ε : Fin (n - 1) → ℝ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ thresholdRookPivotedSet S ε) : Aᴴ ∈ thresholdRookPivotedSet S ε :=
  ⟨by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hA.1, fun i j ↦ hS _ (hA.2.1 j i),
    fun k ↦ ⟨fun i hik ↦ by simpa [← geIter_conjTranspose] using (hA.2.2 k).2 i hik,
      fun j hkj ↦ by simpa [← geIter_conjTranspose] using (hA.2.2 k).1 j hkj⟩⟩

end ConjTranspose

private lemma geBlockDiagOne_mem_entries {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hS : ∀ i j, A i j ∈ S) : ∀ i j, geBlockDiagOne A i j ∈ S :=
  fun i j ↦ by cases i using Fin.cases <;> cases j using Fin.cases <;> simp [h0, h1, hS]

theorem geBlockDiagOne_mem_partialPivotedSet {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ partialPivotedSet n S) :
    geBlockDiagOne A ∈ partialPivotedSet (n + 1) S := by
  refine ⟨by rw [det_geBlockDiagOne]; exact hA.1, geBlockDiagOne_mem_entries h0 h1 hA.2.1, ?_⟩
  intro k i hik; cases k using Fin.cases <;> [cases i using Fin.cases <;> simp;
    cases i using Fin.cases <;> [simp at hik;
      simpa [geIter_geBlockDiagOne_succ] using hA.2.2 _ _ (Fin.succ_le_succ_iff.mp hik)]]

theorem geBlockDiagOne_mem_rookPivotedSet {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ rookPivotedSet n S) :
    geBlockDiagOne A ∈ rookPivotedSet (n + 1) S := by
  refine ⟨by rw [det_geBlockDiagOne]; exact hA.1, geBlockDiagOne_mem_entries h0 h1 hA.2.1, ?_⟩
  intro k; cases k using Fin.cases
  · exact ⟨fun i _ ↦ by cases i using Fin.cases <;> simp,
      fun j _ ↦ by cases j using Fin.cases <;> simp⟩
  · refine ⟨fun i hik ↦ ?_, fun j hkj ↦ ?_⟩
    · cases i using Fin.cases <;> [simp at hik;
        simpa [geIter_geBlockDiagOne_succ] using (hA.2.2 _).1 _ (Fin.succ_le_succ_iff.mp hik)]
    · cases j using Fin.cases <;> [simp at hkj;
        simpa [geIter_geBlockDiagOne_succ] using (hA.2.2 _).2 _ (Fin.succ_le_succ_iff.mp hkj)]

theorem geBlockDiagOne_mem_completePivotedSet {S : Set K} (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ completePivotedSet n S) (hmax : geMaxNorm A ≤ 1) :
    geBlockDiagOne A ∈ completePivotedSet (n + 1) S := by
  refine ⟨by rw [det_geBlockDiagOne]; exact hA.1, geBlockDiagOne_mem_entries h0 h1 hA.2.1, ?_⟩
  intro k i j hik hjk; cases k using Fin.cases
  · cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [le_trans (norm_apply_le_geMaxNorm A _ _) hmax]
  · cases i using Fin.cases <;> [simp at hik; cases j using Fin.cases <;> [simp at hjk;
      simpa [geIter_geBlockDiagOne_succ] using hA.2.2 _ _ _
        (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk)]]

theorem geBlockDiagOne_mem_thresholdCompletePivotedSet {S : Set K} (h0 : (0 : K) ∈ S)
    (h1 : (1 : K) ∈ S) {ε : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ thresholdCompletePivotedSet S
      (fun k : Fin (n - 1) ↦ ε ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩))
    (hmax : ∀ hn : 0 < n, geMaxNorm A ≤ 1 + ε ⟨0, hn⟩) :
    geBlockDiagOne A ∈ thresholdCompletePivotedSet (n := n + 1) S ε := by
  refine ⟨by rw [det_geBlockDiagOne]; exact hA.1, geBlockDiagOne_mem_entries h0 h1 hA.2.1, ?_⟩
  rcases n with _ | m
  · exact fun k ↦ k.elim0
  · intro k i j hik hjk hij; cases k using Fin.cases with
    | zero =>
        have h1ε : 0 ≤ 1 + ε 0 := le_trans (geMaxNorm_nonneg A) (hmax (Nat.zero_lt_succ m))
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · simpa using h1ε
        · simpa using h1ε
        · simpa using le_trans (norm_apply_le_geMaxNorm A _ _) (hmax (Nat.zero_lt_succ m))
    | succ k => cases i using Fin.cases <;> [simp at hik; cases j using Fin.cases <;> [simp at hjk;
        (have hε : ε ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = ε k.succ := rfl
         simpa [geIter_geBlockDiagOne_succ, ← hε] using hA.2.2 k _ _
           (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk) fun h ↦
           hij (Prod.ext (congrArg Fin.succ (Prod.ext_iff.mp h).1)
             (congrArg Fin.succ (Prod.ext_iff.mp h).2)))]]

theorem geBlockDiagOne_mem_thresholdRookPivotedSet {S : Set K} (h0 : (0 : K) ∈ S)
    (h1 : (1 : K) ∈ S) {ε : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ thresholdRookPivotedSet S
      (fun k : Fin (n - 1) ↦ ε ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩))
    (hε0 : ∀ hn : 0 < n, -1 ≤ ε ⟨0, hn⟩) :
    geBlockDiagOne A ∈ thresholdRookPivotedSet (n := n + 1) S ε := by
  refine ⟨by rw [det_geBlockDiagOne]; exact hA.1, geBlockDiagOne_mem_entries h0 h1 hA.2.1, ?_⟩
  rcases n with _ | m
  · exact fun k ↦ k.elim0
  · intro k; cases k using Fin.cases with
    | zero =>
        have h0 : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
        have h1ε : 0 ≤ 1 + ε 0 := by linarith [h0 ▸ hε0 (Nat.zero_lt_succ m)]
        exact ⟨fun i hi ↦ by
            cases i using Fin.cases <;> [exact (lt_irrefl _ hi).elim; simpa using h1ε],
          fun j hj ↦ by
            cases j using Fin.cases <;> [exact (lt_irrefl _ hj).elim; simpa using h1ε]⟩
    | succ k =>
        have hε : ε ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = ε k.succ := rfl
        refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · cases i using Fin.cases <;> [simp at hi;
            simpa [geIter_geBlockDiagOne_succ, ← hε] using
              (hA.2.2 k).1 _ (Fin.succ_lt_succ_iff.mp hi)]
        · cases j using Fin.cases <;> [simp at hj;
            simpa [geIter_geBlockDiagOne_succ, ← hε] using
              (hA.2.2 k).2 _ (Fin.succ_lt_succ_iff.mp hj)]

end PivotingSets

/-! ### Section 2: Class Relations, Complete-Pivoting Norm Formulas, and Transfer -/

section RelationsAndTransfer

variable {n : ℕ} {K : Type*} [NormedField K]

/-- Complete pivoting implies rook pivoting: `CP_n(S) ⊆ RP_n(S)`. -/
theorem completePivotedSet_subset_rookPivotedSet (n : ℕ) (S : Set K) :
    completePivotedSet n S ⊆ rookPivotedSet n S := fun _ ⟨hd, hS, hP⟩ ↦
  ⟨hd, hS, fun k ↦ ⟨fun i hik ↦ hP k i k hik le_rfl, fun j hkj ↦ hP k k j le_rfl hkj⟩⟩

/-- Rook pivoting implies partial pivoting: `RP_n(S) ⊆ PP_n(S)`. -/
theorem rookPivotedSet_subset_partialPivotedSet (n : ℕ) (S : Set K) :
    rookPivotedSet n S ⊆ partialPivotedSet n S := fun _ ⟨hd, hS, hP⟩ ↦
  ⟨hd, hS, fun k i hik ↦ (hP k).1 i hik⟩

/-- Complete pivoting implies partial pivoting: `CP_n(S) ⊆ PP_n(S)`. -/
theorem completePivotedSet_subset_partialPivotedSet (n : ℕ) (S : Set K) :
    completePivotedSet n S ⊆ partialPivotedSet n S :=
  Set.Subset.trans (completePivotedSet_subset_rookPivotedSet n S)
    (rookPivotedSet_subset_partialPivotedSet n S)

/-- Threshold complete pivoting implies threshold rook pivoting: `CP^ε_n(S) ⊆ RP^ε_n(S)`. -/
theorem thresholdCompletePivotedSet_subset_thresholdRookPivotedSet (S : Set K)
    (ε : Fin (n - 1) → ℝ) : thresholdCompletePivotedSet S ε ⊆ thresholdRookPivotedSet S ε :=
  fun _ ⟨hd, hS, hP⟩ ↦ ⟨hd, hS, fun k ↦
    ⟨fun i hik ↦ hP k i _ hik.le le_rfl fun h ↦ hik.ne' (Prod.ext_iff.mp h).1,
     fun j hkj ↦ hP k _ j le_rfl hkj.le fun h ↦ hkj.ne (Prod.ext_iff.mp h).2.symm⟩⟩

/-- Zero-threshold specialization of `thresholdCompletePivotedSet`: `CP^0_n(S) = CP_n(S)`. -/
@[simp]
theorem thresholdCompletePivotedSet_zero (S : Set K) :
    thresholdCompletePivotedSet S (0 : Fin (n - 1) → ℝ) = completePivotedSet n S := by
  ext A; simp only [mem_thresholdCompletePivotedSet_iff, mem_completePivotedSet_iff, Pi.zero_apply,
    add_zero, one_mul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h k i j hik hjk ↦ ?_, fun h k _ _ hik hjk _ ↦ h _ _ _ hik hjk⟩
  by_cases hk : k.val < n - 1
  · let k' : Fin (n - 1) := ⟨k.val, hk⟩; have hk_eq : Fin.castLE (Nat.sub_le n 1) k' = k := rfl
    by_cases hij : (i, j) = (k, k) <;> [rcases Prod.mk.inj hij with ⟨rfl, rfl⟩;
      simpa [hk_eq] using h k' i j (hk_eq ▸ hik) (hk_eq ▸ hjk) (hk_eq ▸ hij)]
    exact le_rfl
  · have hi : i = k := Fin.ext (by have := Fin.le_iff_val_le_val.mp hik; omega)
    have hj : j = k := Fin.ext (by have := Fin.le_iff_val_le_val.mp hjk; omega)
    subst hi; subst hj; exact le_rfl

/-- Zero-threshold specialization of `thresholdRookPivotedSet`: `RP^0_n(S) = RP_n(S)`. -/
@[simp]
theorem thresholdRookPivotedSet_zero (S : Set K) :
    thresholdRookPivotedSet S (0 : Fin (n - 1) → ℝ) = rookPivotedSet n S := by
  ext A; simp only [mem_thresholdRookPivotedSet_iff, mem_rookPivotedSet_iff, Pi.zero_apply,
    add_zero, one_mul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h k ↦ ?_, fun h k ↦ ⟨fun _ hi ↦ (h _).1 _ hi.le, fun _ hj ↦ (h _).2 _ hj.le⟩⟩
  by_cases hk : k.val < n - 1
  · let k' : Fin (n - 1) := ⟨k.val, hk⟩; have hk_eq : Fin.castLE (Nat.sub_le n 1) k' = k := rfl
    exact ⟨fun i hik ↦ by rcases eq_or_lt_of_le hik with rfl | hlt <;>
        [exact le_rfl; simpa [hk_eq] using (h k').1 i (hk_eq ▸ hlt)],
      fun j hkj ↦ by rcases eq_or_lt_of_le hkj with rfl | hlt <;>
        [exact le_rfl; simpa [hk_eq] using (h k').2 j (hk_eq ▸ hlt)]⟩
  · refine ⟨fun i hik ↦ ?_, fun j hkj ↦ ?_⟩
    · have hi : i = k := Fin.ext (by have := Fin.le_iff_val_le_val.mp hik; omega); subst hi; rfl
    · have hj : j = k := Fin.ext (by have := Fin.le_iff_val_le_val.mp hkj; omega); subst hj; rfl

/-- Monotonicity of `thresholdCompletePivotedSet` in the threshold vector `ε`. -/
theorem thresholdCompletePivotedSet_mono {S : Set K} {ε η : Fin (n - 1) → ℝ}
    (hεη : ∀ k, ε k ≤ η k) :
    thresholdCompletePivotedSet S ε ⊆ thresholdCompletePivotedSet S η :=
  fun _ ⟨hd, hS, hP⟩ ↦ ⟨hd, hS, fun k i j hik hjk hij ↦ le_trans (hP k i j hik hjk hij)
    (mul_le_mul_of_nonneg_right (by linarith [hεη k]) (norm_nonneg _))⟩

/-- Monotonicity of `thresholdRookPivotedSet` in the threshold vector `ε`. -/
theorem thresholdRookPivotedSet_mono {S : Set K} {ε η : Fin (n - 1) → ℝ} (hεη : ∀ k, ε k ≤ η k) :
    thresholdRookPivotedSet S ε ⊆ thresholdRookPivotedSet S η :=
  fun _ ⟨hd, hS, hP⟩ ↦ ⟨hd, hS, fun k ↦
    ⟨fun i hik ↦ le_trans ((hP k).1 i hik)
        (mul_le_mul_of_nonneg_right (by linarith [hεη k]) (norm_nonneg _)),
     fun j hkj ↦ le_trans ((hP k).2 j hkj)
        (mul_le_mul_of_nonneg_right (by linarith [hεη k]) (norm_nonneg _))⟩⟩

/-- Under complete pivoting, the active trailing max norm at step `k` equals `‖geIter A k k k‖`. -/
theorem geMaxNorm_geIter_eq_pivot {A : Matrix (Fin n) (Fin n) K} {S : Set K}
    (hA : A ∈ completePivotedSet n S) (k : Fin n) :
    (⨆ i ≥ k, ⨆ j ≥ k, ‖geIter A k.val i j‖) = ‖geIter A k.val k k‖ :=
  le_antisymm (Real.iSup_le (fun _ ↦ Real.iSup_le (fun hik ↦ Real.iSup_le (fun _ ↦
    Real.iSup_le (fun hjk ↦ hA.2.2 k _ _ hik hjk) (norm_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)) (norm_nonneg _)) (le_ciSup_of_le_finite k <| le_ciSup_of_le_finite
      (le_refl k) <| le_ciSup_of_le_finite k <| le_ciSup_of_le_finite (le_refl k) le_rfl)

/-- Under complete pivoting (`0 < n`), `geMaxNorm A = ‖A 0 0‖`. -/
theorem geMaxNorm_eq_norm_zero_zero (hn : 0 < n) {A : Matrix (Fin n) (Fin n) K} {S : Set K}
    (hA : A ∈ completePivotedSet n S) : geMaxNorm A = ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ :=
  le_antisymm ((geMaxNorm_le_iff (norm_nonneg _)).mpr fun i j ↦ by
    simpa using hA.2.2 ⟨0, hn⟩ i j (Nat.zero_le _) (Nat.zero_le _))
    (norm_apply_le_geMaxNorm A ⟨0, hn⟩ ⟨0, hn⟩)

/-- Under complete pivoting, `geTraceMaxNorm A = ⨆ k : Fin n, ‖geIter A k k k‖`. -/
theorem geTraceMaxNorm_eq_sup_pivots {A : Matrix (Fin n) (Fin n) K} {S : Set K}
    (hA : A ∈ completePivotedSet n S) : geTraceMaxNorm A = ⨆ k : Fin n, ‖geIter A k k k‖ := by
  rw [geTraceMaxNorm_def, growthFactor_num_eq_sup_ge]; exact iSup_congr fun k ↦
    geMaxNorm_geIter_eq_pivot hA k

/-- Under complete pivoting (`0 < n`), `growthFactor A = (⨆ k, ‖geIter A k k k‖) / ‖A 0 0‖`. -/
theorem growthFactor_eq_sup_pivots_div (hn : 0 < n) {A : Matrix (Fin n) (Fin n) K} {S : Set K}
    (hA : A ∈ completePivotedSet n S) :
    growthFactor A = (⨆ k : Fin n, ‖geIter A k k k‖) / ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ := by
  rw [growthFactor_eq_div, geTraceMaxNorm_eq_sup_pivots hA, geMaxNorm_eq_norm_zero_zero hn hA]

section Transfer

variable {L : Type*} [NormedField L] (f : K →+* L)

private lemma det_map_ne_zero (A : Matrix (Fin n) (Fin n) K) : (A.map f).det ≠ 0 ↔ A.det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← f.map_det, map_ne_zero_iff f (RingHom.injective f)]

theorem map_mem_partialPivotedSet_iff (hf : ∀ x : K, ‖f x‖ = ‖x‖) (S : Set K)
    (A : Matrix (Fin n) (Fin n) K) :
    A.map f ∈ partialPivotedSet n (f '' S) ↔ A ∈ partialPivotedSet n S := by
  simp only [mem_partialPivotedSet_iff, det_map_ne_zero, Matrix.map_apply,
    (RingHom.injective f).mem_set_image, geIter_map, hf]

theorem map_mem_completePivotedSet_iff (hf : ∀ x : K, ‖f x‖ = ‖x‖) (S : Set K)
    (A : Matrix (Fin n) (Fin n) K) :
    A.map f ∈ completePivotedSet n (f '' S) ↔ A ∈ completePivotedSet n S := by
  simp only [mem_completePivotedSet_iff, det_map_ne_zero, Matrix.map_apply,
    (RingHom.injective f).mem_set_image, geIter_map, hf]

theorem map_mem_rookPivotedSet_iff (hf : ∀ x : K, ‖f x‖ = ‖x‖) (S : Set K)
    (A : Matrix (Fin n) (Fin n) K) :
    A.map f ∈ rookPivotedSet n (f '' S) ↔ A ∈ rookPivotedSet n S := by
  simp only [mem_rookPivotedSet_iff, det_map_ne_zero, Matrix.map_apply,
    (RingHom.injective f).mem_set_image, geIter_map, hf]

theorem map_mem_thresholdCompletePivotedSet_iff (hf : ∀ x : K, ‖f x‖ = ‖x‖) (S : Set K)
    (ε : Fin (n - 1) → ℝ) (A : Matrix (Fin n) (Fin n) K) :
    A.map f ∈ thresholdCompletePivotedSet (f '' S) ε ↔ A ∈ thresholdCompletePivotedSet S ε := by
  simp only [mem_thresholdCompletePivotedSet_iff, det_map_ne_zero, Matrix.map_apply,
    (RingHom.injective f).mem_set_image, geIter_map, hf]

theorem map_mem_thresholdRookPivotedSet_iff (hf : ∀ x : K, ‖f x‖ = ‖x‖) (S : Set K)
    (ε : Fin (n - 1) → ℝ) (A : Matrix (Fin n) (Fin n) K) :
    A.map f ∈ thresholdRookPivotedSet (f '' S) ε ↔ A ∈ thresholdRookPivotedSet S ε := by
  simp only [mem_thresholdRookPivotedSet_iff, det_map_ne_zero, Matrix.map_apply,
    (RingHom.injective f).mem_set_image, geIter_map, hf]

private lemma growthFactorSup_image_eq (hf : ∀ x : K, ‖f x‖ = ‖x‖)
    {X : Set (Matrix (Fin n) (Fin n) K)} {Y : Set (Matrix (Fin n) (Fin n) L)}
    (hmem : ∀ A, A.map f ∈ Y ↔ A ∈ X) (hent : ∀ B ∈ Y, ∀ i j, B i j ∈ Set.range f) :
    growthFactorSup Y = growthFactorSup X := by
  rw [growthFactorSup_def, growthFactorSup_def]; congr 1; ext r; constructor
  · rintro ⟨B, hB, rfl⟩; choose a ha using hent B hB
    have hAB : (Matrix.of a).map f = B := Matrix.ext ha
    exact ⟨Matrix.of a, (hmem _).mp (hAB ▸ hB), by rw [← growthFactor_map_of_norm_eq f hf, hAB]⟩
  · rintro ⟨A, hA, rfl⟩; exact ⟨A.map f, (hmem A).mpr hA, growthFactor_map_of_norm_eq f hf A⟩

theorem growthFactorSup_partialPivotedSet_image (hf : ∀ x : K, ‖f x‖ = ‖x‖) (n : ℕ) (S : Set K) :
    growthFactorSup (partialPivotedSet n (f '' S)) = growthFactorSup (partialPivotedSet n S) :=
  growthFactorSup_image_eq f hf (map_mem_partialPivotedSet_iff f hf S)
    fun _ hB i j ↦ Set.image_subset_range f S (hB.2.1 i j)

theorem growthFactorSup_completePivotedSet_image (hf : ∀ x : K, ‖f x‖ = ‖x‖) (n : ℕ) (S : Set K) :
    growthFactorSup (completePivotedSet n (f '' S)) = growthFactorSup (completePivotedSet n S) :=
  growthFactorSup_image_eq f hf (map_mem_completePivotedSet_iff f hf S)
    fun _ hB i j ↦ Set.image_subset_range f S (hB.2.1 i j)

theorem growthFactorSup_rookPivotedSet_image (hf : ∀ x : K, ‖f x‖ = ‖x‖) (n : ℕ) (S : Set K) :
    growthFactorSup (rookPivotedSet n (f '' S)) = growthFactorSup (rookPivotedSet n S) :=
  growthFactorSup_image_eq f hf (map_mem_rookPivotedSet_iff f hf S)
    fun _ hB i j ↦ Set.image_subset_range f S (hB.2.1 i j)

end Transfer

theorem growthFactorSup_partialPivotedSet_image_ofReal (n : ℕ) (S : Set ℝ) :
    growthFactorSup (partialPivotedSet n (Complex.ofReal '' S)) =
      growthFactorSup (partialPivotedSet n S) :=
  growthFactorSup_partialPivotedSet_image Complex.ofRealHom Complex.norm_real n S

theorem growthFactorSup_completePivotedSet_image_ofReal (n : ℕ) (S : Set ℝ) :
    growthFactorSup (completePivotedSet n (Complex.ofReal '' S)) =
      growthFactorSup (completePivotedSet n S) :=
  growthFactorSup_completePivotedSet_image Complex.ofRealHom Complex.norm_real n S

theorem growthFactorSup_rookPivotedSet_image_ofReal (n : ℕ) (S : Set ℝ) :
    growthFactorSup (rookPivotedSet n (Complex.ofReal '' S)) =
      growthFactorSup (rookPivotedSet n S) :=
  growthFactorSup_rookPivotedSet_image Complex.ofRealHom Complex.norm_real n S

/-- Complex matrices with real entries in `completePivotedSet` have the same `growthFactorSup`
as real matrices in `completePivotedSet`. -/
theorem growthFactorSup_completePivotedSet_complexOfReal (n : ℕ) :
    growthFactorSup (completePivotedSet n (Set.range (Complex.ofReal : ℝ → ℂ))) =
      growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) := by
  rw [← Set.image_univ]; exact growthFactorSup_completePivotedSet_image_ofReal n Set.univ

end RelationsAndTransfer

/-! ### Section 3: Automatic Nonzero Pivots, Growth Bounds, and Wilkinson's Matrix -/

section BoundsAndWilkinson

section FieldDet

variable {n : ℕ} {K : Type*} [Field K]

theorem geLift_schurComplement0 (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    geLift (A 0 0) (fun i ↦ A i.succ 0) (fun j ↦ A 0 j.succ) (schurComplement0 A) = A := by
  ext i j; cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> simp
  | succ i => cases j using Fin.cases <;>
      [simp; (simp only [geLift_apply_succ_succ, schurComplement0_apply]; ring)]

/-- One-step Schur determinant identity: if `A 0 0 ≠ 0`, then
`A.det = A 0 0 * (schurComplement0 A).det`. -/
theorem det_eq_mul_det_schurComplement0 {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (h0 : A 0 0 ≠ 0) : A.det = A 0 0 * (schurComplement0 A).det := by
  conv_lhs => rw [← geLift_schurComplement0 A]; exact det_geLift h0 _ _ _

/-- Determinant equals the product of all `n` pivots whenever the first `n - 1` pivots are
nonzero. -/
theorem det_eq_prod_pivots_of_lt : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K},
    (∀ k : Fin (n - 1),
      geIter A k.val (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k) ≠ 0) →
    A.det = ∏ k : Fin n, geIter A k.val k k
  | 0, _, _ => by simp
  | 1, A, _ => by simp [Matrix.det_unique]
  | n + 2, A, h => by
      have h0 : A 0 0 ≠ 0 := by simpa using h ⟨0, Nat.zero_lt_succ n⟩
      have hdet := det_eq_prod_pivots_of_lt (A := schurComplement0 A) fun k ↦ by
        rw [geIter_submatrix_succ]; simpa using h k.succ
      rw [det_eq_mul_det_schurComplement0 h0, hdet,
        Finset.prod_congr rfl fun k _ ↦ show geIter (schurComplement0 A) k.val k k =
          geIter A k.succ.val k.succ k.succ from by rw [geIter_submatrix_succ]; rfl]
      exact (Fin.prod_univ_succ fun k : Fin (n + 2) ↦ geIter A k.val k k).symm

end FieldDet

section NormedBounds

variable {n : ℕ} {K : Type*} [NormedField K]

/-- Automatic nonzero pivots under invertibility and active column bounds: if `A.det ≠ 0` and
every active subdiagonal column entry satisfies `‖geIter A k i k‖ ≤ C k * ‖geIter A k k k‖`, then
`HasNonzeroPivots A`. -/
theorem hasNonzeroPivots_of_col_bound :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K}, A.det ≠ 0 → ∀ C : Fin (n - 1) → ℝ,
      (∀ (k : Fin (n - 1)) (i : Fin n), Fin.castLE (Nat.sub_le n 1) k < i →
        ‖geIter A k.val i (Fin.castLE (Nat.sub_le n 1) k)‖ ≤ C k * ‖geIter A k.val
          (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖) →
      HasNonzeroPivots A
  | 0, A, _, _, _ => hasNonzeroPivots_zero A
  | 1, A, hdet, _, _ =>
      (hasNonzeroPivots_succ_iff A).mpr ⟨by simpa [Matrix.det_unique] using hdet,
        hasNonzeroPivots_zero _⟩
  | n + 2, A, hdet, C, hC => by
      have h0 : A 0 0 ≠ 0 := fun h00 ↦ hdet <| Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ by
        cases i using Fin.cases <;> [exact h00;
          simpa [h00] using hC ⟨0, Nat.zero_lt_succ n⟩ _ (Fin.succ_pos _)]
      refine (hasNonzeroPivots_succ_iff A).mpr ⟨h0, hasNonzeroPivots_of_col_bound
        (fun h0S ↦ hdet (by rw [det_eq_mul_det_schurComplement0 h0, h0S, mul_zero]))
        (Fin.tail C) fun k i hki ↦ by
          rw [geIter_submatrix_succ]
          simpa [Fin.tail] using hC k.succ i.succ (Fin.succ_lt_succ_iff.mpr hki)⟩

theorem hasNonzeroPivots_of_mem_thresholdRookPivotedSet {S : Set K} {ε : Fin (n - 1) → ℝ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ thresholdRookPivotedSet S ε) : HasNonzeroPivots A :=
  hasNonzeroPivots_of_col_bound hA.1 (fun k ↦ 1 + ε k) fun k i hki ↦ (hA.2.2 k).1 i hki

theorem hasNonzeroPivots_of_mem_thresholdCompletePivotedSet {S : Set K} {ε : Fin (n - 1) → ℝ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ thresholdCompletePivotedSet S ε) :
    HasNonzeroPivots A :=
  hasNonzeroPivots_of_mem_thresholdRookPivotedSet
    (thresholdCompletePivotedSet_subset_thresholdRookPivotedSet S ε hA)

theorem hasNonzeroPivots_of_mem_partialPivotedSet {S : Set K} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ partialPivotedSet n S) : HasNonzeroPivots A :=
  hasNonzeroPivots_of_col_bound hA.1 (fun _ ↦ 1) fun k i hki ↦ by
    simpa using hA.2.2 (Fin.castLE (Nat.sub_le n 1) k) i hki.le

theorem hasNonzeroPivots_of_mem_rookPivotedSet {S : Set K} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ rookPivotedSet n S) : HasNonzeroPivots A :=
  hasNonzeroPivots_of_mem_partialPivotedSet (rookPivotedSet_subset_partialPivotedSet n S hA)

theorem hasNonzeroPivots_of_mem_completePivotedSet {S : Set K} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ completePivotedSet n S) : HasNonzeroPivots A :=
  hasNonzeroPivots_of_mem_partialPivotedSet (completePivotedSet_subset_partialPivotedSet n S hA)

private lemma det_schurComplement0_ne_zero {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hdet : A.det ≠ 0) (hpiv : HasNonzeroPivots A) : (schurComplement0 A).det ≠ 0 := fun h0S ↦
  hdet (by rw [det_eq_mul_det_schurComplement0 (by simpa using hpiv 0), h0S, mul_zero])

private lemma det_submatrix_castLE_ne_zero {m n : ℕ} (hm : m ≤ n) {A : Matrix (Fin n) (Fin n) K}
    (hpiv : HasNonzeroPivots A) : (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0 :=
  (isUnit_det_of_hasNonzeroPivots (hasNonzeroPivots_submatrix_castLE hm hpiv)).ne_zero

theorem schurComplement0_mem_partialPivotedSet {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hA : A ∈ partialPivotedSet (n + 1) Set.univ) : schurComplement0 A ∈ partialPivotedSet n
      Set.univ := ⟨det_schurComplement0_ne_zero hA.1 (hasNonzeroPivots_of_mem_partialPivotedSet hA),
  fun _ _ ↦ Set.mem_univ _, fun k i hik ↦ by
    simpa [geIter_submatrix_succ] using hA.2.2 k.succ i.succ (Fin.succ_le_succ_iff.mpr hik)⟩

theorem schurComplement0_mem_rookPivotedSet {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hA : A ∈ rookPivotedSet (n + 1) Set.univ) : schurComplement0 A ∈ rookPivotedSet n Set.univ :=
  ⟨det_schurComplement0_ne_zero hA.1 (hasNonzeroPivots_of_mem_rookPivotedSet hA),
    fun _ _ ↦ Set.mem_univ _, fun k ↦
      ⟨fun i hik ↦ by simpa [geIter_submatrix_succ] using
        (hA.2.2 k.succ).1 i.succ (Fin.succ_le_succ_iff.mpr hik),
       fun j hkj ↦ by simpa [geIter_submatrix_succ] using
        (hA.2.2 k.succ).2 j.succ (Fin.succ_le_succ_iff.mpr hkj)⟩⟩

theorem schurComplement0_mem_completePivotedSet {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hA : A ∈ completePivotedSet (n + 1) Set.univ) : schurComplement0 A ∈
      completePivotedSet n Set.univ :=
  ⟨det_schurComplement0_ne_zero hA.1 (hasNonzeroPivots_of_mem_completePivotedSet hA),
    fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk ↦ by
      simpa [geIter_submatrix_succ] using hA.2.2 k.succ i.succ j.succ
        (Fin.succ_le_succ_iff.mpr hik) (Fin.succ_le_succ_iff.mpr hjk)⟩

theorem schurComplement0_mem_thresholdRookPivotedSet {m : ℕ} {ε : Fin (m + 1) → ℝ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) K} (hA : A ∈ thresholdRookPivotedSet Set.univ ε) :
    schurComplement0 A ∈ thresholdRookPivotedSet (n := m + 1) Set.univ (Fin.tail ε) :=
  ⟨det_schurComplement0_ne_zero hA.1 (hasNonzeroPivots_of_mem_thresholdRookPivotedSet hA),
    fun _ _ ↦ Set.mem_univ _, fun k ↦
      ⟨fun i hik ↦ by change _ ≤ (1 + ε k.succ) * _; simpa [geIter_submatrix_succ] using
          (hA.2.2 k.succ).1 i.succ (Fin.succ_lt_succ_iff.mpr hik),
       fun j hkj ↦ by change _ ≤ (1 + ε k.succ) * _; simpa [geIter_submatrix_succ] using
          (hA.2.2 k.succ).2 j.succ (Fin.succ_lt_succ_iff.mpr hkj)⟩⟩

theorem schurComplement0_mem_thresholdCompletePivotedSet {m : ℕ} {ε : Fin (m + 1) → ℝ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) K} (hA : A ∈ thresholdCompletePivotedSet Set.univ ε) :
    schurComplement0 A ∈ thresholdCompletePivotedSet (n := m + 1) Set.univ (Fin.tail ε) :=
  ⟨det_schurComplement0_ne_zero hA.1 (hasNonzeroPivots_of_mem_thresholdCompletePivotedSet hA),
    fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk hij ↦ by
      simp only [geIter_submatrix_succ]
      exact hA.2.2 k.succ i.succ j.succ (Fin.succ_le_succ_iff.mpr hik)
        (Fin.succ_le_succ_iff.mpr hjk) fun h ↦ hij (Prod.ext
          (Fin.succ_injective _ (Prod.ext_iff.mp h).1)
          (Fin.succ_injective _ (Prod.ext_iff.mp h).2))⟩

theorem submatrix_castLE_mem_partialPivotedSet {m n : ℕ} (hm : m ≤ n) {S : Set K}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ partialPivotedSet n S) :
    A.submatrix (Fin.castLE hm) (Fin.castLE hm) ∈ partialPivotedSet m S :=
  ⟨det_submatrix_castLE_ne_zero hm (hasNonzeroPivots_of_mem_partialPivotedSet hA),
    fun _ _ ↦ hA.2.1 _ _, fun k i hik ↦ by
      rw [geIter_submatrix_castLE]; exact hA.2.2 (Fin.castLE hm k) _ hik⟩

theorem submatrix_castLE_mem_rookPivotedSet {m n : ℕ} (hm : m ≤ n) {S : Set K}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ rookPivotedSet n S) :
    A.submatrix (Fin.castLE hm) (Fin.castLE hm) ∈ rookPivotedSet m S :=
  ⟨det_submatrix_castLE_ne_zero hm (hasNonzeroPivots_of_mem_rookPivotedSet hA),
    fun _ _ ↦ hA.2.1 _ _, fun k ↦
      ⟨fun i hik ↦ by rw [geIter_submatrix_castLE]; exact (hA.2.2 (Fin.castLE hm k)).1 _ hik,
       fun j hkj ↦ by rw [geIter_submatrix_castLE]; exact (hA.2.2 (Fin.castLE hm k)).2 _ hkj⟩⟩

theorem submatrix_castLE_mem_completePivotedSet {m n : ℕ} (hm : m ≤ n) {S : Set K}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ completePivotedSet n S) :
    A.submatrix (Fin.castLE hm) (Fin.castLE hm) ∈ completePivotedSet m S :=
  ⟨det_submatrix_castLE_ne_zero hm (hasNonzeroPivots_of_mem_completePivotedSet hA),
    fun _ _ ↦ hA.2.1 _ _, fun k i j hik hjk ↦ by
      rw [geIter_submatrix_castLE]; exact hA.2.2 (Fin.castLE hm k) _ _ hik hjk⟩

theorem submatrix_castLE_mem_thresholdRookPivotedSet {m n : ℕ} (hm : m ≤ n) {S : Set K}
    {ε : Fin (n - 1) → ℝ} {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ thresholdRookPivotedSet S ε) :
    A.submatrix (Fin.castLE hm) (Fin.castLE hm) ∈
      thresholdRookPivotedSet S (ε ∘ Fin.castLE (Nat.sub_le_sub_right hm 1)) :=
  ⟨det_submatrix_castLE_ne_zero hm (hasNonzeroPivots_of_mem_thresholdRookPivotedSet hA),
    fun _ _ ↦ hA.2.1 _ _, fun k ↦ let k' := Fin.castLE (Nat.sub_le_sub_right hm 1) k
      ⟨fun i hik ↦ by rw [geIter_submatrix_castLE]; exact (hA.2.2 k').1 _ hik,
       fun j hkj ↦ by rw [geIter_submatrix_castLE]; exact (hA.2.2 k').2 _ hkj⟩⟩

theorem submatrix_castLE_mem_thresholdCompletePivotedSet {m n : ℕ} (hm : m ≤ n) {S : Set K}
    {ε : Fin (n - 1) → ℝ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ thresholdCompletePivotedSet S ε) :
    A.submatrix (Fin.castLE hm) (Fin.castLE hm) ∈
      thresholdCompletePivotedSet S (ε ∘ Fin.castLE (Nat.sub_le_sub_right hm 1)) :=
  ⟨det_submatrix_castLE_ne_zero hm (hasNonzeroPivots_of_mem_thresholdCompletePivotedSet hA),
    fun _ _ ↦ hA.2.1 _ _, fun k i j hik hjk hij ↦ by
      rw [geIter_submatrix_castLE]
      exact hA.2.2 (Fin.castLE (Nat.sub_le_sub_right hm 1) k) (Fin.castLE hm i) (Fin.castLE hm j)
        hik hjk fun h ↦ hij (Prod.ext (Fin.ext (by simpa [Fin.ext_iff] using (Prod.ext_iff.mp h).1))
          (Fin.ext (by simpa [Fin.ext_iff] using (Prod.ext_iff.mp h).2)))⟩

private lemma growthFactor_le_prod_of_col_bound {ε : Fin (n - 1) → ℝ}
    {A : Matrix (Fin n) (Fin n) K} (hdet : A.det ≠ 0)
    (hcol : ∀ (k : Fin (n - 1)) (i : Fin n), Fin.castLE (Nat.sub_le n 1) k < i →
      ‖geIter A k.val i (Fin.castLE (Nat.sub_le n 1) k)‖ ≤ (1 + ε k) *
        ‖geIter A k.val (Fin.castLE (Nat.sub_le n 1) k) (Fin.castLE (Nat.sub_le n 1) k)‖) :
    growthFactor A ≤ ∏ k : Fin (n - 1), (2 + max (ε k) 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hA0 : A = 0 := Subsingleton.elim _ _; subst hA0; simp [growthFactor_eq_div]
  have hmax_pos : 0 < geMaxNorm A := (geMaxNorm_pos_iff A).mpr fun h0 ↦
    hdet (h0 ▸ Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn_pos⟩ fun _ ↦ rfl)
  have hpiv : HasNonzeroPivots A := hasNonzeroPivots_of_col_bound hdet (fun k ↦ 1 + ε k) hcol
  have hstep : ∀ (m : ℕ) (hm : m < n) (i j : Fin n), m ≤ i.val → m ≤ j.val → ‖geIter A m i j‖ ≤
      (∏ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ r.val < m), (2 + max (ε r) 0)) *
        geMaxNorm A := by
    intro m; induction m with
    | zero => intro _ i j _ _; simp [norm_apply_le_geMaxNorm A i j]
    | succ m ih =>
        intro hm i j hi hj; have hm' : m < n := Nat.lt_of_succ_lt hm
        let r₀ : Fin (n - 1) := ⟨m, Nat.lt_sub_of_add_lt hm⟩
        let k₀ : Fin n := Fin.castLE (Nat.sub_le n 1) r₀
        have hp_pos : 0 < ‖geIter A m k₀ k₀‖ := norm_pos_iff.mpr (by simpa [k₀] using hpiv k₀)
        have hdiv : ‖geIter A m i k₀‖ / ‖geIter A m k₀ k₀‖ ≤ 1 + max (ε r₀) 0 :=
          (div_le_iff₀ hp_pos).mpr <| le_trans (hcol r₀ i (by simpa [Fin.lt_def, k₀] using hi))
            (mul_le_mul_of_nonneg_right (by linarith [le_max_left (ε r₀) 0]) (norm_nonneg _))
        have ih_ij := ih hm' i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
        have ih_kj := ih hm' k₀ j le_rfl (Nat.le_of_succ_le hj)
        have hfilt : Finset.univ.filter (fun r : Fin (n - 1) ↦ r.val < m + 1) =
            insert r₀ (Finset.univ.filter (fun r : Fin (n - 1) ↦ r.val < m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r₀]; omega
        rw [hfilt, Finset.prod_insert (by simp [r₀])]
        have htri : ‖geIter A (m + 1) i j‖ ≤
            ‖geIter A m i j‖ + (1 + max (ε r₀) 0) * ‖geIter A m k₀ j‖ := by
          rw [geIter_succ, geStep_apply_of_lt (hk := hm') _ (by simpa [k₀] using hi)
            (by simpa [k₀] using hj)]
          change ‖geIter A m i j - geIter A m i k₀ * geIter A m k₀ j / geIter A m k₀ k₀‖ ≤ _
          calc ‖geIter A m i j - geIter A m i k₀ * geIter A m k₀ j / geIter A m k₀ k₀‖
              ≤ ‖geIter A m i j‖ +
                  (‖geIter A m i k₀‖ / ‖geIter A m k₀ k₀‖) * ‖geIter A m k₀ j‖ := by
                simpa [norm_div, norm_mul, div_mul_eq_mul_div] using norm_sub_le (geIter A m i j)
                  (geIter A m i k₀ * geIter A m k₀ j / geIter A m k₀ k₀)
            _ ≤ ‖geIter A m i j‖ + (1 + max (ε r₀) 0) * ‖geIter A m k₀ j‖ := by gcongr
        let P := ∏ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ r.val < m), (2 + max (ε r) 0)
        calc ‖geIter A (m + 1) i j‖
              ≤ ‖geIter A m i j‖ + (1 + max (ε r₀) 0) * ‖geIter A m k₀ j‖ := htri
          _ ≤ P * geMaxNorm A + (1 + max (ε r₀) 0) * (P * geMaxNorm A) := add_le_add ih_ij
              (mul_le_mul_of_nonneg_left ih_kj (by linarith [le_max_right (ε r₀) 0]))
          _ = (2 + max (ε r₀) 0) * P * geMaxNorm A := by ring
  have hB : 0 ≤ (∏ k : Fin (n - 1), (2 + max (ε k) 0)) * geMaxNorm A := mul_nonneg
    (Finset.prod_nonneg fun k _ ↦ by linarith [le_max_right (ε k) 0]) (geMaxNorm_nonneg A)
  rw [growthFactor_eq_div, div_le_iff₀ hmax_pos, geTraceMaxNorm_def, growthFactor_num_eq_sup_ge]
  refine Real.iSup_le (fun k ↦ Real.iSup_le (fun i ↦ Real.iSup_le (fun hik ↦ Real.iSup_le
    (fun j ↦ Real.iSup_le (fun hjk ↦ le_trans (hstep k.val k.isLt i j hik hjk)
      (mul_le_mul_of_nonneg_right (Finset.prod_le_prod_of_subset_of_one_le₀
        (Finset.filter_subset _ _) (fun r _ ↦ by linarith [le_max_right (ε r) 0])
        (fun r _ _ ↦ by linarith [le_max_right (ε r) 0])) (geMaxNorm_nonneg A))) hB) hB) hB) hB) hB

private lemma prod_two_add_max_le_pow (ε : Fin (n - 1) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hε : ∀ k, ε k ≤ c) : (∏ k : Fin (n - 1), (2 + max (ε k) 0)) ≤ (2 + c) ^ (n - 1) :=
  calc (∏ k : Fin (n - 1), (2 + max (ε k) 0)) ≤ ∏ _k : Fin (n - 1), (2 + c) :=
        Finset.prod_le_prod₀ (fun k _ ↦ by linarith [le_max_right (ε k) 0])
          fun k _ ↦ by linarith [max_le (hε k) hc]
    _ = (2 + c) ^ (n - 1) := by rw [Finset.prod_const, Finset.card_fin]

/-- Threshold rook pivoting growth bound: `growthFactor A ≤ ∏ k, (2 + max (ε k) 0)`. -/
theorem growthFactor_le_prod_of_mem_thresholdRookPivotedSet {S : Set K} {ε : Fin (n - 1) → ℝ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ thresholdRookPivotedSet S ε) :
    growthFactor A ≤ ∏ k : Fin (n - 1), (2 + max (ε k) 0) :=
  growthFactor_le_prod_of_col_bound hA.1 fun k i hki ↦ (hA.2.2 k).1 i hki

/-- Uniform-exponent threshold rook pivoting growth bound:
`growthFactor A ≤ (2 + ⨆ k, max (ε k) 0) ^ (n - 1)`. -/
theorem growthFactor_le_pow_of_mem_thresholdRookPivotedSet {S : Set K} {ε : Fin (n - 1) → ℝ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ thresholdRookPivotedSet S ε) :
    growthFactor A ≤ (2 + ⨆ k : Fin (n - 1), max (ε k) 0) ^ (n - 1) :=
  le_trans (growthFactor_le_prod_of_mem_thresholdRookPivotedSet hA)
    (prod_two_add_max_le_pow ε (Real.iSup_nonneg fun k ↦ le_max_right (ε k) 0) fun k ↦
      le_trans (le_max_left _ _) (le_ciSup (Set.finite_range (fun j ↦ max (ε j) 0)).bddAbove k))

/-- Partial pivoting growth bound: `growthFactor A ≤ 2 ^ (n - 1)` for
`A ∈ partialPivotedSet n S`. -/
theorem growthFactor_le_two_pow_of_mem_partialPivotedSet {S : Set K}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ partialPivotedSet n S) :
    growthFactor A ≤ (2 : ℝ) ^ (n - 1) := by
  simpa using growthFactor_le_prod_of_col_bound (ε := (0 : Fin (n - 1) → ℝ)) hA.1
    fun k i hki ↦ by simpa using hA.2.2 (Fin.castLE (Nat.sub_le n 1) k) i hki.le

theorem growthFactorSup_partialPivotedSet_le (n : ℕ) (S : Set K) :
    growthFactorSup (partialPivotedSet n S) ≤ (2 : ℝ) ^ (n - 1) :=
  growthFactorSup_le (by positivity) fun _ hA ↦ growthFactor_le_two_pow_of_mem_partialPivotedSet hA

theorem growthFactorSup_rookPivotedSet_le (n : ℕ) (S : Set K) :
    growthFactorSup (rookPivotedSet n S) ≤ (2 : ℝ) ^ (n - 1) :=
  growthFactorSup_le (by positivity) fun _ hA ↦ growthFactor_le_two_pow_of_mem_partialPivotedSet
    (rookPivotedSet_subset_partialPivotedSet n S hA)

theorem growthFactorSup_completePivotedSet_le (n : ℕ) (S : Set K) :
    growthFactorSup (completePivotedSet n S) ≤ (2 : ℝ) ^ (n - 1) :=
  growthFactorSup_le (by positivity) fun _ hA ↦ growthFactor_le_two_pow_of_mem_partialPivotedSet
    (completePivotedSet_subset_partialPivotedSet n S hA)

theorem growthFactorSup_thresholdRookPivotedSet_le (S : Set K) (ε : Fin (n - 1) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hε : ∀ k, ε k ≤ c) :
    growthFactorSup (thresholdRookPivotedSet S ε) ≤ (2 + c) ^ (n - 1) :=
  growthFactorSup_le (by positivity) fun _ hA ↦ le_trans
    (growthFactor_le_prod_of_mem_thresholdRookPivotedSet hA) (prod_two_add_max_le_pow ε hc hε)

theorem growthFactorSup_thresholdCompletePivotedSet_le (S : Set K) (ε : Fin (n - 1) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hε : ∀ k, ε k ≤ c) :
    growthFactorSup (thresholdCompletePivotedSet S ε) ≤ (2 + c) ^ (n - 1) :=
  growthFactorSup_le (by positivity) fun _ hA ↦ le_trans
    (growthFactor_le_prod_of_mem_thresholdRookPivotedSet
      (thresholdCompletePivotedSet_subset_thresholdRookPivotedSet S ε hA))
    (prod_two_add_max_le_pow ε hc hε)

end NormedBounds

/-- Wilkinson's `n × n` partial-pivoting test matrix over `K`: `1` on the diagonal and last
column, `-1` strictly below the diagonal outside the last column, and `0` elsewhere. -/
def wilkinsonPivotMatrix (n : ℕ) (K : Type*) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if i = j ∨ j.val + 1 = n then 1 else if j < i then -1 else 0

theorem wilkinsonPivotMatrix_def (n : ℕ) (K : Type*) [Field K] : wilkinsonPivotMatrix n K =
    Matrix.of fun (i j : Fin n) ↦ if i = j ∨ j.val + 1 = n then 1 else if j < i then -1 else 0 :=
  rfl

@[simp, grind =]
theorem wilkinsonPivotMatrix_apply (n : ℕ) (K : Type*) [Field K] (i j : Fin n) :
    wilkinsonPivotMatrix n K i j =
      if i = j ∨ j.val + 1 = n then 1 else if j < i then -1 else 0 := rfl

/-- Explicit entries of `geIter (wilkinsonPivotMatrix n K) k` on `k ≤ i, k ≤ j`. -/
theorem wilkinsonPivotMatrix_geIter {n : ℕ} {K : Type*} [Field K] {k : Fin n} {i j : Fin n}
    (hi : k ≤ i) (hj : k ≤ j) :
    geIter (wilkinsonPivotMatrix n K) k.val i j =
      if j.val + 1 = n then (2 : K) ^ k.val else if i = j then 1 else if j < i then -1 else 0 := by
  suffices h : ∀ (m : ℕ) (hm : m < n) (i j : Fin n), m ≤ i.val → m ≤ j.val →
      geIter (wilkinsonPivotMatrix n K) m i j =
        if j.val + 1 = n then (2 : K) ^ m else if i = j then 1 else if j < i then -1 else 0 from
    h k.val k.isLt i j hi hj
  intro m; induction m with
  | zero =>
      intro _ i j _ _; simp only [geIter_zero, wilkinsonPivotMatrix_apply, pow_zero]
      split_ifs <;> simp_all
  | succ m ih =>
      intro hm i j hi hj; have hm_lt : m < n := Nat.lt_of_succ_lt hm; let km : Fin n := ⟨m, hm_lt⟩
      have hkm_last : km.val + 1 ≠ n := by simpa [km] using hm.ne
      have hpiv : geIter (wilkinsonPivotMatrix n K) m km km = 1 := by
        rw [ih hm_lt km km le_rfl le_rfl]; simp [hkm_last]
      have hcol : geIter (wilkinsonPivotMatrix n K) m i km = -1 := by
        rw [ih hm_lt i km (Nat.le_of_succ_le hi) le_rfl]
        simp [hkm_last, show i ≠ km from fun h ↦ by subst h; simp [km] at hi, show km < i from hi]
      rw [geIter_succ, geStep_apply_of_lt _ hi hj]
      change geIter (wilkinsonPivotMatrix n K) m i j - geIter (wilkinsonPivotMatrix n K) m i km *
        geIter (wilkinsonPivotMatrix n K) m km j /
          geIter (wilkinsonPivotMatrix n K) m km km = _
      rw [hpiv, hcol, div_one, ih hm_lt i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj),
        ih hm_lt km j le_rfl (Nat.le_of_succ_le hj)]
      by_cases hjn : j.val + 1 = n
      · simp [hjn, pow_succ]; ring
      · simp [hjn, show km ≠ j from fun h ↦ by subst h; simp [km] at hj,
          show ¬ j < km from fun h ↦ by have : j.val < km.val := h; simp [km] at this; omega]

/-- Determinant of Wilkinson's matrix over any field:
`(wilkinsonPivotMatrix n K).det = 2 ^ (n - 1)`. -/
theorem det_wilkinsonPivotMatrix (n : ℕ) (K : Type*) [Field K] :
    (wilkinsonPivotMatrix n K).det = (2 : K) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpiv : ∀ k : Fin (n - 1),
        geIter (wilkinsonPivotMatrix n K) k.val (Fin.castLE (Nat.sub_le n 1) k)
          (Fin.castLE (Nat.sub_le n 1) k) ≠ 0 := fun k ↦ by
      change geIter (wilkinsonPivotMatrix n K) (Fin.castLE (Nat.sub_le n 1) k).val _ _ ≠ 0
      rw [wilkinsonPivotMatrix_geIter le_rfl le_rfl]
      simp [show k.val + 1 ≠ n by have := k.isLt; omega]
    rw [det_eq_prod_pivots_of_lt hpiv]
    have hprod : (∏ k : Fin n, geIter (wilkinsonPivotMatrix n K) k.val k k) =
        ∏ k : Fin n, if k.val + 1 = n then (2 : K) ^ (n - 1) else 1 :=
      Finset.prod_congr rfl fun k _ ↦ by
        rw [wilkinsonPivotMatrix_geIter le_rfl le_rfl]
        by_cases hk : k.val + 1 = n
        · rw [show k.val = n - 1 by omega]; simp
        · simp [hk]
    let klast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    rw [hprod, Finset.prod_eq_single klast]
    · simp [show klast.val + 1 = n from Nat.sub_add_cancel hn]
    · intro k _ hkne; simp [show k.val + 1 ≠ n from fun h ↦ hkne (Fin.ext (by simp [klast]; omega))]
    · intro h; exact (h (Finset.mem_univ klast)).elim

section RCLikeWilkinson

variable {K : Type*} [RCLike K]

/-- Over `ℝ` or `ℂ`, Wilkinson's matrix belongs to `partialPivotedSet n Set.univ`. -/
theorem wilkinsonPivotMatrix_mem_partialPivotedSet (n : ℕ) :
    wilkinsonPivotMatrix n K ∈ partialPivotedSet n (Set.univ : Set K) := by
  refine ⟨by rw [det_wilkinsonPivotMatrix]; exact pow_ne_zero _ (OfNat.ofNat_ne_zero 2),
    fun _ _ ↦ Set.mem_univ _, fun k i hik ↦ ?_⟩
  rw [wilkinsonPivotMatrix_geIter hik le_rfl, wilkinsonPivotMatrix_geIter le_rfl le_rfl]
  by_cases hkn : k.val + 1 = n
  · simp [hkn]
  · rcases eq_or_lt_of_le hik with rfl | hlt
    · simp [hkn]
    · simp [hkn, hlt.ne', hlt]

/-- Over `ℝ` or `ℂ` (`0 < n`), Wilkinson's matrix attains growth factor `2 ^ (n - 1)`. -/
theorem growthFactor_wilkinsonPivotMatrix {n : ℕ} (hn : 0 < n) :
    growthFactor (wilkinsonPivotMatrix n K) = (2 : ℝ) ^ (n - 1) := by
  have hmax : geMaxNorm (wilkinsonPivotMatrix n K) = 1 :=
    le_antisymm ((geMaxNorm_le_iff zero_le_one).mpr
      fun i j ↦ by simp only [wilkinsonPivotMatrix_apply]; split_ifs <;> simp)
      (by simpa using norm_apply_le_geMaxNorm (wilkinsonPivotMatrix n K) ⟨0, hn⟩ ⟨0, hn⟩)
  have htrace : geTraceMaxNorm (wilkinsonPivotMatrix n K) = (2 : ℝ) ^ (n - 1) := le_antisymm (by
    rw [geTraceMaxNorm_def, growthFactor_num_eq_sup_ge]
    refine Real.iSup_le (fun k ↦ Real.iSup_le (fun i ↦ Real.iSup_le (fun hik ↦
      Real.iSup_le (fun j ↦ Real.iSup_le (fun hjk ↦ ?_) (by positivity))
        (by positivity)) (by positivity)) (by positivity)) (by positivity)
    rw [wilkinsonPivotMatrix_geIter hik hjk]; split_ifs
    · rw [norm_pow, RCLike.norm_two]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt k.isLt)
    · simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · simp) (by
      let klast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      have hle := norm_geIter_le_geTraceMaxNorm (wilkinsonPivotMatrix n K) klast klast klast
      rw [wilkinsonPivotMatrix_geIter le_rfl le_rfl] at hle
      simpa [show klast.val + 1 = n from Nat.sub_add_cancel hn, klast, norm_pow,
        RCLike.norm_two] using hle)
  rw [growthFactor_eq_div, htrace, hmax, div_one]

/-- Attainment of the partial-pivoting growth bound `2 ^ (n - 1)` for `0 < n`. -/
theorem isGreatest_growthFactor_partialPivotedSet {n : ℕ} (hn : 0 < n) :
    IsGreatest (growthFactor '' partialPivotedSet n (Set.univ : Set K)) ((2 : ℝ) ^ (n - 1)) :=
  ⟨⟨wilkinsonPivotMatrix n K, wilkinsonPivotMatrix_mem_partialPivotedSet n,
      growthFactor_wilkinsonPivotMatrix hn⟩,
    fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸ growthFactor_le_two_pow_of_mem_partialPivotedSet hA⟩

/-- Exact partial-pivoting worst-case growth factor over `ℝ` or `ℂ`. -/
theorem growthFactorSup_partialPivotedSet_eq_two_pow {n : ℕ} (hn : 0 < n) :
    growthFactorSup (partialPivotedSet n (Set.univ : Set K)) = (2 : ℝ) ^ (n - 1) := by
  rw [growthFactorSup_def, (isGreatest_growthFactor_partialPivotedSet (K := K) hn).csSup_eq]

end RCLikeWilkinson

end BoundsAndWilkinson

/-! ### Section 4: Compactness Attainment for Complete Pivoting -/

section CompactAttainment

private lemma norm_geIter_le_two_pow_mul_pivot {n : ℕ} {K : Type*} [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} {S : Set K} (hA : A ∈ completePivotedSet n S)
    {k r : Fin n} (hkr : k ≤ r) :
    ‖geIter A r.val r r‖ ≤ (2 : ℝ) ^ (r.val - k.val) * ‖geIter A k.val k k‖ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkr
  have hmem : ∀ s ≤ d, ∃ hrs : k.val + s < n,
      ‖geIter A (k.val + s) ⟨k.val + s, hrs⟩ ⟨k.val + s, hrs⟩‖ ≤
        (2 : ℝ) ^ s * ‖geIter A k.val k k‖ := by
    intro s; induction s with
    | zero => intro _; exact ⟨k.isLt, by simp⟩
    | succ s ih =>
        intro hs; obtain ⟨hrs_s, ih_s⟩ := ih (Nat.le_of_succ_le hs)
        have hrs1 : k.val + (s + 1) < n := lt_of_le_of_lt (by omega) r.isLt
        let ks : Fin n := ⟨k.val + s, hrs_s⟩; let ks1 : Fin n := ⟨k.val + (s + 1), hrs1⟩
        have hlt : ks < ks1 := by simp [ks, ks1]
        have hp : 0 < ‖geIter A ks.val ks ks‖ :=
          norm_pos_iff.mpr (hasNonzeroPivots_of_mem_completePivotedSet hA ks)
        have hprod := mul_le_mul ((div_le_one hp).mpr (hA.2.2 ks ks1 ks hlt.le le_rfl))
          (hA.2.2 ks ks ks1 le_rfl hlt.le) (norm_nonneg _) zero_le_one
        have hsub : ‖geIter A (ks.val + 1) ks1 ks1‖ ≤ 2 * ‖geIter A ks.val ks ks‖ := by
          rw [geIter_succ, geStep_apply_of_lt (hk := hrs_s) _ hlt hlt]
          change ‖geIter A ks.val ks1 ks1 -
            geIter A ks.val ks1 ks * geIter A ks.val ks ks1 / geIter A ks.val ks ks‖ ≤ _
          have htri := le_trans (norm_sub_le (geIter A ks.val ks1 ks1)
            (geIter A ks.val ks1 ks * geIter A ks.val ks ks1 / geIter A ks.val ks ks)) (by
            simpa [norm_div, norm_mul, div_mul_eq_mul_div] using add_le_add
              (hA.2.2 ks ks1 ks1 hlt.le hlt.le) hprod)
          linarith
        refine ⟨hrs1, le_trans hsub ?_⟩
        rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih_s zero_le_two
  obtain ⟨hrs, hle⟩ := hmem d le_rfl; rw [show r.val - k.val = d by omega]
  simpa [show r = ⟨k.val + d, hrs⟩ from Fin.ext hd, hd] using hle

private def geTrailing {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (k m : ℕ) (hkm : k + m = n) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ geIter A k ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩

private lemma geIter_geTrailing {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (k m : ℕ) (hkm : k + m = n) : ∀ (t : ℕ) (i j : Fin m), geIter (geTrailing A k m hkm) t i j =
      geIter A (k + t) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩
  | 0, _, _ => rfl
  | t + 1, i, j => by
      have ih := geIter_geTrailing A k m hkm t; by_cases ht : t < m
      · have hkt : k + t < n := by omega
        by_cases hij : t < i.val ∧ t < j.val
        · rw [geIter_succ, geStep_apply_of_lt (hk := ht) _ hij.1 hij.2, ← add_assoc, geIter_succ,
            geStep_apply_of_lt (hk := hkt) _ (Nat.add_lt_add_left hij.1 k)
              (Nat.add_lt_add_left hij.2 k), ih i j, ih i ⟨t, ht⟩, ih ⟨t, ht⟩ j, ih ⟨t, ht⟩ ⟨t, ht⟩]
        · rcases not_and_or.mp hij with hi | hj
          · rw [geIter_succ, geStep_apply_of_le_left _ _ (not_lt.mp hi), ← add_assoc, geIter_succ,
              geStep_apply_of_le_left _ _ (Nat.add_le_add_left (not_lt.mp hi) k), ih i j]
          · rw [geIter_succ, geStep_apply_of_le_right _ _ (not_lt.mp hj), ← add_assoc, geIter_succ,
              geStep_apply_of_le_right _ _ (Nat.add_le_add_left (not_lt.mp hj) k), ih i j]
      · rw [geIter_succ, geStep_of_le _ (not_lt.mp ht), ← add_assoc, geIter_succ,
          geStep_of_le _ (by omega), ih i j]

private lemma exists_pad_geBlockDiagOne {K : Type*} [NormedField K] :
    ∀ (d : ℕ) {m : ℕ} (hm : 0 < m) (E : Matrix (Fin m) (Fin m) K),
      E ∈ completePivotedSet m Set.univ → geMaxNorm E = 1 → E ⟨0, hm⟩ ⟨0, hm⟩ = 1 →
      ∃ A ∈ completePivotedSet (m + d) (Set.univ : Set K), growthFactor A = growthFactor E ∧
        A ⟨0, Nat.add_pos_left hm d⟩ ⟨0, Nat.add_pos_left hm d⟩ = 1 ∧ geMaxNorm A = 1 ∧
        ((∀ k : Fin m, 1 ≤ ‖geIter E k.val k k‖) → ∀ k : Fin (m + d), 1 ≤ ‖geIter A k.val k k‖)
  | 0, _, _, E, hE, hmax, h00 => ⟨E, hE, rfl, h00, hmax, fun h ↦ h⟩
  | d + 1, m, hm, E, hE, hmax, h00 => by
      obtain ⟨A', hA', hgf', _, hmax', hpiv'⟩ := exists_pad_geBlockDiagOne d hm E hE hmax h00
      refine ⟨geBlockDiagOne A', geBlockDiagOne_mem_completePivotedSet (Set.mem_univ _)
        (Set.mem_univ _) hA' hmax'.le, by rw [growthFactor_geBlockDiagOne hmax'.ge, hgf'], rfl,
        by rw [geMaxNorm_geBlockDiagOne, hmax', max_self], fun hE_piv k ↦ ?_⟩
      cases k using Fin.cases <;> [simp; simpa [geIter_geBlockDiagOne_succ] using hpiv' hE_piv _]

private lemma exists_pad_geBlockDiagOne_le {K : Type*} [NormedField K] {m n : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (E : Matrix (Fin m) (Fin m) K) (hE : E ∈ completePivotedSet m Set.univ)
    (hmax : geMaxNorm E = 1) (h00 : E ⟨0, hm⟩ ⟨0, hm⟩ = 1) :
    ∃ A ∈ completePivotedSet n (Set.univ : Set K), growthFactor A = growthFactor E ∧
      A ⟨0, lt_of_lt_of_le hm hmn⟩ ⟨0, lt_of_lt_of_le hm hmn⟩ = 1 ∧ geMaxNorm A = 1 ∧
      ((∀ k : Fin m, 1 ≤ ‖geIter E k.val k k‖) → ∀ k : Fin n, 1 ≤ ‖geIter A k.val k k‖) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; exact exists_pad_geBlockDiagOne d hm E hE hmax h00

private lemma limit_complete_truncate_zero {n : ℕ} {K : Type*} [NormedField K] (hn : 0 < n)
    {B : ℕ → Matrix (Fin n) (Fin n) K} (hB : ∀ m, B m ∈ completePivotedSet n (Set.univ : Set K))
    {C : Fin n × Fin n × Fin n → K}
    (hC_lim : ∀ k i j : Fin n,
      Filter.Tendsto (fun m ↦ geIter (B m) k.val i j) Filter.atTop (nhds (C (k, i, j))))
    (hC00 : C (⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩) = 1)
    (hC_cp : ∀ k i j : Fin n, k ≤ i → k ≤ j → ‖C (k, i, j)‖ ≤ ‖C (k, k, k)‖) :
    ∃ m₀ : ℕ, ∃ hm₀_pos : 0 < m₀, ∃ _ : m₀ ≤ n,
      ∃ D ∈ completePivotedSet m₀ (Set.univ : Set K), D ⟨0, hm₀_pos⟩ ⟨0, hm₀_pos⟩ = 1 ∧
        geMaxNorm D = 1 ∧ growthFactor D = ⨆ k : Fin n, ‖C (k, k, k)‖ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let zeroSet : Finset (Fin n) := Finset.univ.filter fun k ↦ C (k, k, k) = 0
  obtain ⟨m₀, hm₀_pos, hm₀_le, hm₀_ne, hm₀_zero⟩ : ∃ m₀ : ℕ, ∃ _ : 0 < m₀, ∃ hm₀_le : m₀ ≤ n,
      (∀ k : Fin m₀, C (Fin.castLE hm₀_le k, Fin.castLE hm₀_le k, Fin.castLE hm₀_le k) ≠ 0) ∧
      (∀ k : Fin n, m₀ ≤ k.val → C (k, k, k) = 0) := by
    by_cases hzs : zeroSet.Nonempty
    · let k₀ := zeroSet.min' hzs
      have hk₀0 : C (k₀, k₀, k₀) = 0 := (Finset.mem_filter.mp (Finset.min'_mem zeroSet hzs)).2
      have hk₀_pos : 0 < k₀.val := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [show k₀ = ⟨0, hn⟩ from Fin.ext h0, hC00] at hk₀0; exact one_ne_zero hk₀0
      refine ⟨k₀.val, hk₀_pos, k₀.isLt.le, fun k hk ↦ (not_lt.mpr (Finset.min'_le zeroSet
          (Fin.castLE k₀.isLt.le k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))) k.isLt,
        fun k hkm ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
      simpa [hk₀0] using le_of_tendsto_of_tendsto' (hC_lim k k k).norm
        ((hC_lim k₀ k₀ k₀).norm.const_mul ((2 : ℝ) ^ (k.val - k₀.val)))
        fun m ↦ norm_geIter_le_two_pow_mul_pivot (hB m) hkm
    · rw [Finset.not_nonempty_iff_eq_empty] at hzs
      refine ⟨n, hn, le_rfl, fun k hk ↦ ?_, fun k hnk ↦ absurd hnk (not_le.mpr k.isLt)⟩
      have hm : k ∈ zeroSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [hzs] at hm; simp at hm
  let D : Matrix (Fin m₀) (Fin m₀) K :=
    Matrix.of fun i j ↦ C (⟨0, hn⟩, Fin.castLE hm₀_le i, Fin.castLE hm₀_le j)
  have hD_iter : ∀ (k : ℕ) (hk : k < m₀) (i j : Fin m₀), k ≤ i.val → k ≤ j.val → geIter D k i j =
      C (Fin.castLE hm₀_le ⟨k, hk⟩, Fin.castLE hm₀_le i, Fin.castLE hm₀_le j) := by
    intro k; induction k with
    | zero => intro _ i j _ _; rfl
    | succ k ih =>
        intro hk1 i j hi hj
        let km : Fin m₀ := ⟨k, Nat.lt_of_succ_lt hk1⟩; let kn : Fin n := Fin.castLE hm₀_le km
        rw [geIter_succ, geStep_apply_of_lt _ hi hj]
        change geIter D k i j - geIter D k i km * geIter D k km j / geIter D k km km = _
        rw [ih km.isLt i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj), ih km.isLt i km
          (Nat.le_of_succ_le hi) le_rfl, ih km.isLt km j le_rfl (Nat.le_of_succ_le hj),
          ih km.isLt km km le_rfl le_rfl]
        have heq : (fun m ↦ geIter (B m) (k + 1) (Fin.castLE hm₀_le i) (Fin.castLE hm₀_le j)) =
            fun m ↦ geIter (B m) k (Fin.castLE hm₀_le i) (Fin.castLE hm₀_le j) -
              geIter (B m) k (Fin.castLE hm₀_le i) kn *
                geIter (B m) k kn (Fin.castLE hm₀_le j) / geIter (B m) k kn kn := by
          ext m; rw [geIter_succ, geStep_apply_of_lt _ (by simpa using hi) (by simpa using hj)]; rfl
        exact tendsto_nhds_unique (heq ▸ (hC_lim kn (Fin.castLE hm₀_le i) (Fin.castLE hm₀_le j)).sub
            (((hC_lim kn (Fin.castLE hm₀_le i) kn).mul (hC_lim kn kn (Fin.castLE hm₀_le j))).div
              (hC_lim kn kn kn) (hm₀_ne km)))
          (hC_lim (Fin.castLE hm₀_le ⟨k + 1, hk1⟩) (Fin.castLE hm₀_le i) (Fin.castLE hm₀_le j))
  have hD_mem : D ∈ completePivotedSet m₀ (Set.univ : Set K) :=
    ⟨(isUnit_det_of_hasNonzeroPivots fun k ↦ by
        rw [hD_iter k.val k.isLt k k le_rfl le_rfl]; exact hm₀_ne k).ne_zero,
      fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk ↦ by
        rw [hD_iter k.val k.isLt i j hik hjk, hD_iter k.val k.isLt k k le_rfl le_rfl]
        exact hC_cp (Fin.castLE hm₀_le k) (Fin.castLE hm₀_le i) (Fin.castLE hm₀_le j) hik hjk⟩
  have : Nonempty (Fin m₀) := ⟨⟨0, hm₀_pos⟩⟩
  refine ⟨m₀, hm₀_pos, hm₀_le, D, hD_mem, hC00, by rw [geMaxNorm_eq_norm_zero_zero hm₀_pos hD_mem,
    show D ⟨0, hm₀_pos⟩ ⟨0, hm₀_pos⟩ = 1 from hC00, norm_one], ?_⟩
  rw [growthFactor_eq_sup_pivots_div hm₀_pos hD_mem,
    show D ⟨0, hm₀_pos⟩ ⟨0, hm₀_pos⟩ = 1 from hC00, norm_one, div_one]
  refine le_antisymm (ciSup_le fun k ↦ by
      rw [hD_iter k.val k.isLt k k le_rfl le_rfl]
      exact le_ciSup_of_le_finite (Fin.castLE hm₀_le k) le_rfl) (ciSup_le fun k ↦ ?_)
  by_cases hk : k.val < m₀
  · let km : Fin m₀ := ⟨k.val, hk⟩
    rw [show ‖C (k, k, k)‖ = ‖geIter D km.val km km‖ from by
      rw [hD_iter km.val hk km km le_rfl le_rfl]; rfl]; exact le_ciSup_of_le_finite km le_rfl
  · rw [hm₀_zero k (not_lt.mp hk), norm_zero]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _

private lemma truncate_subone_pivots {m₀ n : ℕ} {K : Type*} [NormedField K] (hm₀_pos : 0 < m₀)
    (hm₀_le : m₀ ≤ n) {D : Matrix (Fin m₀) (Fin m₀) K}
    (hD_mem : D ∈ completePivotedSet m₀ (Set.univ : Set K))
    (hD00 : D ⟨0, hm₀_pos⟩ ⟨0, hm₀_pos⟩ = 1) {gstar : ℝ} (hgstar_ge1 : 1 ≤ gstar)
    (hDgf : growthFactor D = gstar)
    (hub : ∀ M ∈ completePivotedSet n (Set.univ : Set K), growthFactor M ≤ gstar) :
    ∃ r₀ : ℕ, ∃ hr₀_pos : 0 < r₀, ∃ hr₀_le : r₀ ≤ m₀,
      let D₀ := D.submatrix (Fin.castLE hr₀_le) (Fin.castLE hr₀_le)
      D₀ ∈ completePivotedSet r₀ (Set.univ : Set K) ∧ D₀ ⟨0, hr₀_pos⟩ ⟨0, hr₀_pos⟩ = 1 ∧
        geMaxNorm D₀ = 1 ∧ growthFactor D₀ = gstar ∧ ∀ k : Fin r₀, 1 ≤ ‖geIter D₀ k.val k k‖ := by
  classical
  let smallSet : Finset (Fin m₀) := Finset.univ.filter fun r ↦ ‖geIter D r.val r r‖ < 1
  by_cases hss : smallSet.Nonempty
  · let r₀ := smallSet.min' hss; have hr₀_le : r₀.val ≤ m₀ := r₀.isLt.le
    have hr₀_lt : ‖geIter D r₀.val r₀ r₀‖ < 1 :=
      (Finset.mem_filter.mp (Finset.min'_mem smallSet hss)).2
    have hr₀_pos : 0 < r₀.val := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [show r₀ = ⟨0, hm₀_pos⟩ from Fin.ext h0] at hr₀_lt; simp [hD00] at hr₀_lt
    have : Nonempty (Fin m₀) := ⟨⟨0, hm₀_pos⟩⟩
    have hD_sup : (⨆ k : Fin m₀, ‖geIter D k.val k k‖) = gstar := by
      simpa [growthFactor_eq_sup_pivots_div hm₀_pos hD_mem, hD00] using hDgf
    obtain ⟨kmax, hk⟩ := exists_ciSup_eq_of_finite (fun k : Fin m₀ ↦ ‖geIter D k.val k k‖)
    have hkmax : ‖geIter D kmax.val kmax kmax‖ = gstar := hD_sup ▸ hk.symm
    obtain ⟨kmax, hkmax_lt, hkmax_eq⟩ : ∃ k : Fin m₀, k < r₀ ∧ ‖geIter D k.val k k‖ = gstar := by
      by_contra hnone; push Not at hnone
      have hr₀_km : r₀ ≤ kmax := by by_contra hlt; exact hnone kmax (not_le.mp hlt) hkmax
      let Ct := geTrailing D r₀.val (m₀ - r₀.val) (Nat.add_sub_of_le hr₀_le)
      have hm₀_sub : 0 < m₀ - r₀.val := Nat.sub_pos_of_lt r₀.isLt
      have hD_piv := hasNonzeroPivots_of_mem_completePivotedSet hD_mem
      have hC : Ct ∈ completePivotedSet (m₀ - r₀.val) (Set.univ : Set K) :=
        ⟨(isUnit_det_of_hasNonzeroPivots fun k ↦ by
            rw [geIter_geTrailing]; exact hD_piv ⟨r₀.val + k.val, by omega⟩).ne_zero,
          fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk ↦ by
            rw [geIter_geTrailing, geIter_geTrailing]
            exact hD_mem.2.2 ⟨r₀.val + k.val, by omega⟩ ⟨r₀.val + i.val, by omega⟩
              ⟨r₀.val + j.val, by omega⟩ (Nat.add_le_add_left hik _) (Nat.add_le_add_left hjk _)⟩
      let p : K := Ct ⟨0, hm₀_sub⟩ ⟨0, hm₀_sub⟩; have hp_eq : p = geIter D r₀.val r₀ r₀ := rfl
      have hp_ne : p ≠ 0 := hp_eq ▸ hD_piv r₀; have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
      let tmax : Fin (m₀ - r₀.val) := ⟨kmax.val - r₀.val, by omega⟩
      have hgt : gstar < growthFactor Ct := lt_of_lt_of_le ((lt_div_iff₀ hp_pos).mpr
        (mul_lt_of_lt_one_right (lt_of_lt_of_le zero_lt_one hgstar_ge1) (hp_eq ▸ hr₀_lt))) (by
          rw [growthFactor_eq_sup_pivots_div hm₀_sub hC]
          refine div_le_div_of_nonneg_right ?_ hp_pos.le
          have hval : ‖geIter Ct tmax.val tmax tmax‖ = gstar := by
            rw [geIter_geTrailing, show (⟨r₀.val + tmax.val, by omega⟩ : Fin m₀) = kmax from
              Fin.ext (Nat.add_sub_of_le hr₀_km),
              show r₀.val + tmax.val = kmax.val from Nat.add_sub_of_le hr₀_km]; exact hkmax
          rw [← hval]; exact le_ciSup_of_le_finite tmax le_rfl)
      let C₁ := p⁻¹ • Ct
      have hC₁ : C₁ ∈ completePivotedSet (m₀ - r₀.val) (Set.univ : Set K) :=
        smul_mem_completePivotedSet (inv_ne_zero hp_ne) (fun _ _ ↦ Set.mem_univ _) hC
      obtain ⟨C₂, hC₂, hC₂_gf, _⟩ := exists_pad_geBlockDiagOne_le hm₀_sub
        (le_trans (Nat.sub_le m₀ r₀.val) hm₀_le) C₁ hC₁
        (by rw [geMaxNorm_eq_norm_zero_zero hm₀_sub hC₁]; change ‖p⁻¹ * p‖ = 1
            rw [inv_mul_cancel₀ hp_ne, norm_one])
        (show C₁ ⟨0, hm₀_sub⟩ ⟨0, hm₀_sub⟩ = 1 by simp [C₁, p, hp_ne])
      linarith [hgt, hC₂_gf, growthFactor_smul (inv_ne_zero hp_ne) Ct, hub C₂ hC₂]
    let D₀ := D.submatrix (Fin.castLE hr₀_le) (Fin.castLE hr₀_le)
    have hD₀ : D₀ ∈ completePivotedSet r₀.val (Set.univ : Set K) :=
      submatrix_castLE_mem_completePivotedSet hr₀_le hD_mem
    have : Nonempty (Fin r₀.val) := ⟨⟨0, hr₀_pos⟩⟩
    refine ⟨r₀.val, hr₀_pos, hr₀_le, hD₀, hD00, by rw [geMaxNorm_eq_norm_zero_zero hr₀_pos hD₀,
      show D₀ ⟨0, hr₀_pos⟩ ⟨0, hr₀_pos⟩ = 1 from hD00, norm_one], ?_, fun k ↦ ?_⟩
    · rw [growthFactor_eq_sup_pivots_div hr₀_pos hD₀,
        show D₀ ⟨0, hr₀_pos⟩ ⟨0, hr₀_pos⟩ = 1 from hD00, norm_one, div_one]
      refine le_antisymm (ciSup_le fun k ↦ by
        rw [geIter_submatrix_castLE, ← hD_sup]; exact le_ciSup_of_le_finite (Fin.castLE hr₀_le k)
          le_rfl)
        (by let km₀ : Fin r₀.val := ⟨kmax.val, hkmax_lt⟩
            calc gstar = ‖geIter D kmax.val kmax kmax‖ := hkmax_eq.symm
              _ = ‖geIter D₀ km₀.val km₀ km₀‖ := by rw [geIter_submatrix_castLE]; rfl
              _ ≤ ⨆ k : Fin r₀.val, ‖geIter D₀ k.val k k‖ := le_ciSup_of_le_finite km₀ le_rfl)
    · rw [geIter_submatrix_castLE]; by_contra hlt
      exact (not_lt.mpr (Finset.min'_le smallSet (Fin.castLE hr₀_le k)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩))) k.isLt
  · rw [Finset.not_nonempty_iff_eq_empty] at hss
    refine ⟨m₀, hm₀_pos, le_rfl, by simpa [submatrix_id_id] using hD_mem, hD00,
      by simpa [submatrix_id_id, hD00] using geMaxNorm_eq_norm_zero_zero hm₀_pos hD_mem,
      by simpa [submatrix_id_id] using hDgf, fun k ↦ ?_⟩
    by_contra hlt
    have hm : k ∈ smallSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
    rw [hss] at hm; simp at hm

section RCLikeAttainment

variable {K : Type*} [RCLike K]

/-- For `0 < n`, `1 ≤ growthFactorSup (completePivotedSet n Set.univ)`. -/
theorem one_le_growthFactorSup_completePivotedSet {n : ℕ} (hn : 0 < n) :
    1 ≤ growthFactorSup (completePivotedSet n (Set.univ : Set K)) := by
  have hbdd : BddAbove (growthFactor '' completePivotedSet n (Set.univ : Set K)) :=
    ⟨(2 : ℝ) ^ (n - 1), fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸ growthFactor_le_two_pow_of_mem_partialPivotedSet
      (completePivotedSet_subset_partialPivotedSet n Set.univ hA)⟩
  simpa [growthFactor_one hn] using le_growthFactorSup hbdd
    (one_mem_completePivotedSet (Set.mem_univ _) (Set.mem_univ _))

/-- For `2 ≤ n`, `2 ≤ growthFactorSup (completePivotedSet n Set.univ)` via the `2 × 2` Hadamard
block `!![1, 1; 1, -1]` padded with `geBlockDiagOne`. -/
theorem two_le_growthFactorSup_completePivotedSet {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ growthFactorSup (completePivotedSet n (Set.univ : Set K)) := by
  let H : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]
  have hH1 : geIter H 1 = !![1, 1; 1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, geIter_succ, geStep_apply]; norm_num
  have hH_mem : H ∈ completePivotedSet 2 (Set.univ : Set K) := by
    refine ⟨by simp [H, Matrix.det_fin_two]; norm_num, fun _ _ ↦ Set.mem_univ _,
      fun k i j hik hjk ↦ ?_⟩
    fin_cases k <;> [fin_cases i <;> fin_cases j <;> simp [H];
      (have hi : i = 1 := by fin_cases i <;> [exact absurd hik (by decide); rfl]
       have hj : j = 1 := by fin_cases j <;> [exact absurd hjk (by decide); rfl]
       subst hi; subst hj; exact le_rfl)]
  have hsup : (⨆ k : Fin 2, ‖geIter H k k k‖) = 2 := le_antisymm
    (ciSup_le fun k ↦ by fin_cases k <;> simp [H, hH1])
    (le_trans (by simp [hH1]) (le_ciSup_of_le_finite (1 : Fin 2) le_rfl))
  have hH_gf : growthFactor H = 2 := by
    rw [growthFactor_eq_sup_pivots_div (by decide : 0 < 2) hH_mem, hsup]; simp [H]
  obtain ⟨A, hA, hgf, _⟩ := exists_pad_geBlockDiagOne_le (by decide : 0 < 2) hn H hH_mem
    (by rw [geMaxNorm_eq_norm_zero_zero (by decide : 0 < 2) hH_mem]; simp [H]) (by simp [H])
  exact hH_gf.symm.trans_le (hgf ▸ le_growthFactorSup ⟨(2 : ℝ) ^ (n - 1), fun _ ⟨_, hM, heq⟩ ↦
    heq ▸ growthFactor_le_two_pow_of_mem_partialPivotedSet
      (completePivotedSet_subset_partialPivotedSet n Set.univ hM)⟩ hA)

/-- Compactness attainment of the complete-pivoting growth factor supremum: for `0 < n` and
`K ∈ {ℝ, ℂ}`, there exists `A ∈ completePivotedSet n Set.univ` attaining `growthFactorSup` with
`A 0 0 = 1`, `geMaxNorm A = 1`, and `1 ≤ ‖geIter A k k k‖` for every `k : Fin n`. -/
theorem exists_optimal_mem_completePivotedSet {n : ℕ} (hn : 0 < n) :
    ∃ A ∈ completePivotedSet n (Set.univ : Set K),
      IsGreatest (growthFactor '' completePivotedSet n (Set.univ : Set K)) (growthFactor A) ∧
        A ⟨0, hn⟩ ⟨0, hn⟩ = 1 ∧ geMaxNorm A = 1 ∧ ∀ k : Fin n, 1 ≤ ‖geIter A k k k‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let gstar : ℝ := growthFactorSup (completePivotedSet n (Set.univ : Set K))
  have hgstar_ge1 : 1 ≤ gstar := one_le_growthFactorSup_completePivotedSet (K := K) hn
  have hbdd : BddAbove (growthFactor '' completePivotedSet n (Set.univ : Set K)) :=
    ⟨(2 : ℝ) ^ (n - 1), fun _ ⟨_, hM, hgf⟩ ↦ hgf ▸ growthFactor_le_two_pow_of_mem_partialPivotedSet
      (completePivotedSet_subset_partialPivotedSet n Set.univ hM)⟩
  have hne : (growthFactor '' completePivotedSet n (Set.univ : Set K)).Nonempty :=
    ⟨_, ⟨1, one_mem_completePivotedSet (Set.mem_univ _) (Set.mem_univ _), rfl⟩⟩
  have hseq : ∀ m : ℕ, ∃ B ∈ completePivotedSet n (Set.univ : Set K),
      B ⟨0, hn⟩ ⟨0, hn⟩ = 1 ∧ geMaxNorm B = 1 ∧ gstar - 1 / ((m : ℝ) + 1) < growthFactor B := by
    intro m
    obtain ⟨_, ⟨A, hA, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne
      (sub_lt_self gstar (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
    have hp0 : A ⟨0, hn⟩ ⟨0, hn⟩ ≠ 0 := hasNonzeroPivots_of_mem_completePivotedSet hA ⟨0, hn⟩
    let B := (A ⟨0, hn⟩ ⟨0, hn⟩)⁻¹ • A
    have hB : B ∈ completePivotedSet n (Set.univ : Set K) :=
      smul_mem_completePivotedSet (inv_ne_zero hp0) (fun _ _ ↦ Set.mem_univ _) hA
    exact ⟨B, hB, by simp [B, hp0], by rw [geMaxNorm_eq_norm_zero_zero hn hB]; simp [B, hp0],
      (growthFactor_smul (inv_ne_zero hp0) A).symm ▸ hr⟩
  choose B hB hB00 hBmax hBgf using hseq
  have hball : ∀ m : ℕ, (fun p : Fin n × Fin n × Fin n ↦ geIter (B m) p.1.val p.2.1 p.2.2) ∈
      Metric.closedBall 0 ((2 : ℝ) ^ (n - 1)) := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro ⟨k, i, j⟩
    exact le_trans ((by rw [growthFactor_eq_div, hBmax m, div_one] :
        geTraceMaxNorm (B m) = growthFactor (B m)) ▸ norm_geIter_le_geTraceMaxNorm (B m) k i j)
      (growthFactor_le_two_pow_of_mem_partialPivotedSet
        (completePivotedSet_subset_partialPivotedSet n Set.univ (hB m)))
  have : ProperSpace (Fin n × Fin n × Fin n → K) :=
    FiniteDimensional.proper_rclike K (Fin n × Fin n × Fin n → K)
  obtain ⟨C, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Fin n × Fin n × Fin n → K) ((2 : ℝ) ^ (n - 1))).tendsto_subseq hball
  have hC_lim : ∀ k i j : Fin n,
      Filter.Tendsto (fun m ↦ geIter (B (φ m)) k.val i j) Filter.atTop (nhds (C (k, i, j))) :=
    fun k i j ↦ (continuous_apply (k, i, j)).continuousAt.tendsto.comp hφ_lim
  have hgf_lim : Filter.Tendsto (fun m ↦ growthFactor (B (φ m))) Filter.atTop (nhds gstar) := by
    have ht : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub ht)
      tendsto_const_nhds (Filter.Eventually.of_forall fun m ↦ (hBgf (φ m)).le)
      (Filter.Eventually.of_forall fun m ↦ le_growthFactorSup hbdd (hB (φ m)))
  have hC_sup : (⨆ k : Fin n, ‖C (k, k, k)‖) = gstar := by
    have hgf_eq : (fun m ↦ growthFactor (B (φ m))) =
        (fun m ↦ ⨆ k : Fin n, ‖geIter (B (φ m)) k.val k k‖) := by
      ext m; rw [growthFactor_eq_sup_pivots_div hn (hB (φ m)), hB00 (φ m), norm_one, div_one]
    exact tendsto_nhds_unique (tendsto_ciSup_of_finite fun k ↦ (hC_lim k k k).norm)
      (hgf_eq ▸ hgf_lim)
  obtain ⟨m₀, hm₀_pos, hm₀_le, D, hD_mem, hD00, _, hDgf⟩ := limit_complete_truncate_zero hn
    (fun m ↦ hB (φ m)) hC_lim (tendsto_nhds_unique (hC_lim ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩) (by
      simp [hB00])) fun k i j hik hjk ↦ le_of_tendsto_of_tendsto' (hC_lim k i j).norm
      (hC_lim k k k).norm fun m ↦ (hB (φ m)).2.2 k i j hik hjk
  obtain ⟨r₀, hr₀_pos, hr₀_le, hD₀_mem, hD₀_00, hD₀_max, hD₀_gf, hr₀_piv⟩ :=
    truncate_subone_pivots hm₀_pos hm₀_le hD_mem hD00 hgstar_ge1 (hC_sup ▸ hDgf)
      fun _ hM ↦ le_growthFactorSup hbdd hM
  obtain ⟨Aopt, hAopt_mem, hAopt_gf, hAopt_00, hAopt_max, hAopt_piv⟩ :=
    exists_pad_geBlockDiagOne_le hr₀_pos (le_trans hr₀_le hm₀_le) _ hD₀_mem hD₀_max hD₀_00
  exact ⟨Aopt, hAopt_mem, ⟨⟨Aopt, hAopt_mem, rfl⟩, fun _ ⟨M, hM, hMr⟩ ↦
    by rw [hAopt_gf, hD₀_gf, ← hMr]; exact le_growthFactorSup hbdd hM⟩,
    hAopt_00, hAopt_max, hAopt_piv hr₀_piv⟩

/-- Over `ℝ` or `ℂ` (`0 < n`), `growthFactorSup (completePivotedSet n Set.univ)` is attained. -/
theorem isGreatest_growthFactor_completePivotedSet {n : ℕ} (hn : 0 < n) :
    IsGreatest (growthFactor '' completePivotedSet n (Set.univ : Set K))
      (growthFactorSup (completePivotedSet n (Set.univ : Set K))) := by
  obtain ⟨A, _, hgreatest, _⟩ := exists_optimal_mem_completePivotedSet (K := K) hn
  rwa [growthFactorSup_def, hgreatest.csSup_eq]

end RCLikeAttainment

end CompactAttainment

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses on `Fin 2` and `Fin 3` over `ℝ` -/
section Witnesses

/-- Positive `[Nontrivial]` witness on `Fin 3` over `ℝ`: Wilkinson's `3 × 3` matrix lies in
`partialPivotedSet 3 Set.univ`, has determinant `4`, and attains `growthFactor = 4`. -/
theorem wilkinson_fin_three_witness :
    let W := wilkinsonPivotMatrix 3 ℝ
    W = !![1, 0, 1; -1, 1, 1; -1, -1, 1] ∧ W ∈ partialPivotedSet 3 (Set.univ : Set ℝ) ∧
      W.det = 4 ∧ growthFactor W = 4 := by
  intro W; refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [W, wilkinsonPivotMatrix_apply],
    wilkinsonPivotMatrix_mem_partialPivotedSet 3, by rw [det_wilkinsonPivotMatrix]; norm_num,
    by rw [growthFactor_wilkinsonPivotMatrix (by decide : 0 < 3)]; norm_num⟩

/-- Sharpness witness for threshold rook pivoting on `Fin 2` over `ℝ`:
`A = !![1, 3 / 2; -(3 / 2), 1]` belongs to `thresholdRookPivotedSet Set.univ ![1 / 2]` and
achieves growth factor `13 / 6 > 2` (and `≤ 5 / 2`). -/
theorem thresholdRook_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 2; -(3 / 2), 1]
    A ∈ thresholdRookPivotedSet (Set.univ : Set ℝ) ![1 / 2] ∧
      growthFactor A = 13 / 6 ∧ 2 < growthFactor A ∧ growthFactor A ≤ 5 / 2 := by
  intro A
  have h1 : geIter A 1 = !![1, 3 / 2; -(3 / 2), 13 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, geIter_succ, geStep_apply]; norm_num
  have hmem : A ∈ thresholdRookPivotedSet (Set.univ : Set ℝ) ![1 / 2] := by
    refine ⟨by simp [A, Matrix.det_fin_two]; norm_num, fun _ _ ↦ Set.mem_univ _, fun k ↦ ?_⟩
    fin_cases k; refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> [exact absurd hi (by decide); (simp [A]; norm_num)]
    · fin_cases j <;> [exact absurd hj (by decide); (simp [A]; norm_num)]
  have hmax : geMaxNorm A = 3 / 2 := le_antisymm ((geMaxNorm_le_iff (by norm_num)).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num)
    (by simpa [A] using norm_apply_le_geMaxNorm A 0 1)
  have htrace : geTraceMaxNorm A = 13 / 4 := le_antisymm ((geTraceMaxNorm_le_iff (by norm_num)).mpr
      fun k i j ↦ by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [A, h1] <;> norm_num)
    (by simpa [h1] using norm_geIter_le_geTraceMaxNorm A 1 1 1)
  have hgf : growthFactor A = 13 / 6 := by rw [growthFactor_eq_div, htrace, hmax]; norm_num
  exact ⟨hmem, hgf, by linarith, by linarith⟩

/-- Strict inclusion `CP_3(ℝ) ⊊ RP_3(ℝ)`: `!![1, 0, 0; 0, 2, 1; 0, 1, 2]` lies in
`rookPivotedSet 3 Set.univ` but not in `completePivotedSet 3 Set.univ`. -/
theorem rook_not_complete_fin_three_witness :
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 1; 0, 1, 2]
    B ∈ rookPivotedSet 3 (Set.univ : Set ℝ) ∧ B ∉ completePivotedSet 3 (Set.univ : Set ℝ) ∧
      completePivotedSet 3 (Set.univ : Set ℝ) ⊂ rookPivotedSet 3 (Set.univ : Set ℝ) := by
  intro B; let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hB : B = geBlockDiagOne S := by
    ext i j; cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => simp [B] | succ j => rw [geBlockDiagOne_apply_zero_succ]; fin_cases j <;> simp [B]
    | succ i => cases j using Fin.cases with
      | zero => rw [geBlockDiagOne_apply_succ_zero]; fin_cases i <;> simp [B]
      | succ j => rw [geBlockDiagOne_apply_succ_succ]; fin_cases i <;> fin_cases j <;> simp [B, S]
  have hS : S ∈ rookPivotedSet 2 (Set.univ : Set ℝ) := by
    refine ⟨by simp [S, Matrix.det_fin_two]; norm_num, fun _ _ ↦ Set.mem_univ _, fun k ↦ ?_⟩
    fin_cases k
    · exact ⟨fun i _ ↦ by fin_cases i <;> simp [S], fun j _ ↦ by fin_cases j <;> simp [S]⟩
    · exact ⟨fun i hi ↦ by fin_cases i <;> [exact absurd hi (by decide); exact le_rfl],
        fun j hj ↦ by fin_cases j <;> [exact absurd hj (by decide); exact le_rfl]⟩
  have hB_mem := hB ▸ geBlockDiagOne_mem_rookPivotedSet (Set.mem_univ _) (Set.mem_univ _) hS
  have hB_nmem : B ∉ completePivotedSet 3 (Set.univ : Set ℝ) := fun hcp ↦ by
    have h11 := hcp.2.2 0 1 1 (Fin.zero_le 1) (Fin.zero_le 1); simp [B] at h11
  exact ⟨hB_mem, hB_nmem, Set.ssubset_iff_subset_ne.mpr
    ⟨completePivotedSet_subset_rookPivotedSet 3 Set.univ, fun heq ↦ hB_nmem (heq ▸ hB_mem)⟩⟩

/-- Strict inclusion `RP_2(ℝ) ⊊ PP_2(ℝ)`: `!![1, 2; 0, 1]` lies in `partialPivotedSet 2 Set.univ`
but not in `rookPivotedSet 2 Set.univ`. -/
theorem partial_not_rook_fin_two_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
    C ∈ partialPivotedSet 2 (Set.univ : Set ℝ) ∧ C ∉ rookPivotedSet 2 (Set.univ : Set ℝ) ∧
      rookPivotedSet 2 (Set.univ : Set ℝ) ⊂ partialPivotedSet 2 (Set.univ : Set ℝ) := by
  intro C
  have hC_mem : C ∈ partialPivotedSet 2 (Set.univ : Set ℝ) := by
    refine ⟨by simp [C, Matrix.det_fin_two], fun _ _ ↦ Set.mem_univ _, fun k i hik ↦ ?_⟩
    fin_cases k <;> [fin_cases i <;> simp [C];
      fin_cases i <;> [exact absurd hik (by decide); exact le_rfl]]
  have hC_nmem : C ∉ rookPivotedSet 2 (Set.univ : Set ℝ) := fun hrp ↦ by
    have h01 := (hrp.2.2 0).2 1 (Fin.zero_le 1); simp [C] at h01
  exact ⟨hC_mem, hC_nmem, Set.ssubset_iff_subset_ne.mpr
    ⟨rookPivotedSet_subset_partialPivotedSet 2 Set.univ, fun heq ↦ hC_nmem (heq ▸ hC_mem)⟩⟩

end Witnesses
end Matrix
