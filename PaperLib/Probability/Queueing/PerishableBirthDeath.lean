module

public import PaperLib.Probability.MarkovProcess.Lumpability
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import PaperLib.Probability.Queueing.DoubleEndedPerishable

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic

/-!
# Fast-Reset Birth–Death Reduction of Double-Ended Perishable Matching Queues

This module formalizes the one-dimensional fast-reset birth–death specialization of the
finite-capacity double-ended perishable matching queue (`DoubleEndedQueueState`,
`doubleEndedQueueGenerator`):

1. **Reduced state space, generator, and fast-reset aggregation (`DoubleEndedBDPState`,
   `doubleEndedBDPGenerator`, `doubleEndedQueueOfBDP`)**: state space `{-K₀, ..., K₁}`,
   conservative birth–death Markov generator (`isMarkovGenerator_doubleEndedBDPGenerator`),
   zero-pool embedding `(n, 0, 0, 0)`, and exact fiber-sum rate aggregation from the
   four-dimensional queue generator (`doubleEndedBDPGenerator_eq_fastReset_sum`).
2. **Closed-form stationary law, reversibility, irreducibility, and matching rate
   (`doubleEndedBDPWeight`, `doubleEndedBDPStationary`)**: branch masses `E₀` and `E₁`
   (`doubleEndedBDPNegMass`, `doubleEndedBDPPosMass`), normalizing constant `1 + E₀ + E₁`
   (`doubleEndedBDPNormConst`), detailed balance (`isReversibleMeasure_doubleEndedBDPWeight`),
   global balance (`doubleEndedBDPStationary_vecMul_eq_zero`,
   `isCTMCGlobalBalance_doubleEndedBDPStationary`), off-diagonal irreducibility for
   `0 < K₀ + K₁` (`isIrreducible_offDiagPart_doubleEndedBDPGenerator`), and exact stationary
   matching rate `(lam₁ 0 * E₀ + lam₀ 0 * E₁) / (1 + E₀ + E₁)` (`doubleEndedBDPMatchRate_eq`).
3. **Non-vacuity and sharpness witnesses (`exists_doubleEndedBDP_witnesses`)**.

## Main declarations

- `ProbabilityTheory.DoubleEndedBDPState`, `ProbabilityTheory.doubleEndedBDPStateIccEquiv`,
  `ProbabilityTheory.doubleEndedBDPOffDiagRate`, `ProbabilityTheory.doubleEndedBDPGenerator`,
  `ProbabilityTheory.isMarkovGenerator_doubleEndedBDPGenerator`,
  `ProbabilityTheory.doubleEndedQueueOfBDP`,
  `ProbabilityTheory.doubleEndedBDPGenerator_eq_fastReset_sum`.
- `ProbabilityTheory.doubleEndedBDPNegMass`, `ProbabilityTheory.doubleEndedBDPPosMass`,
  `ProbabilityTheory.doubleEndedBDPNormConst`, `ProbabilityTheory.doubleEndedBDPWeight`,
  `ProbabilityTheory.doubleEndedBDPStationary`, `ProbabilityTheory.sum_doubleEndedBDPWeight_eq`,
  `ProbabilityTheory.isProbDist_doubleEndedBDPStationary`,
  `ProbabilityTheory.isReversibleMeasure_doubleEndedBDPWeight`,
  `ProbabilityTheory.doubleEndedBDPStationary_vecMul_eq_zero`,
  `ProbabilityTheory.isCTMCGlobalBalance_doubleEndedBDPStationary`,
  `ProbabilityTheory.isIrreducible_offDiagPart_doubleEndedBDPGenerator`,
  `ProbabilityTheory.doubleEndedBDPMatchRate_eq`.
- `ProbabilityTheory.exists_doubleEndedBDP_witnesses`.

## References

* Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, Cory Nunn, *On the Swapping
  Capacity of a Quantum Repeater*, arXiv:2608.11429 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### 1. State space, generator, and fast-reset aggregation -/

section BirthDeathGenerator

private lemma bdp_natAbs_min_zero_of_nonpos {n : ℤ} (hn : n ≤ 0) :
    Int.natAbs (min n 0) = Int.natAbs n := by rw [min_eq_left hn]

private lemma bdp_natAbs_min_zero_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    Int.natAbs (min n 0) = 0 := by rw [min_eq_right hn, Int.natAbs_zero]

private lemma bdp_natAbs_max_zero_of_nonpos {n : ℤ} (hn : n ≤ 0) :
    Int.natAbs (max n 0) = 0 := by rw [max_eq_right hn, Int.natAbs_zero]

private lemma bdp_natAbs_max_zero_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    Int.natAbs (max n 0) = Int.natAbs n := by rw [max_eq_left hn]

/-- Reduced one-dimensional state space `{ n : ℤ // -(K₀ : ℤ) ≤ n ∧ n ≤ (K₁ : ℤ) }` for the
fast-reset birth–death specialization. -/
def DoubleEndedBDPState (K₀ K₁ : ℕ) : Type :=
  { n : ℤ // -(K₀ : ℤ) ≤ n ∧ n ≤ (K₁ : ℤ) }

/-- Extensionality for `ProbabilityTheory.DoubleEndedBDPState`. -/
@[ext] theorem DoubleEndedBDPState.ext {K₀ K₁ : ℕ} {s t : DoubleEndedBDPState K₀ K₁}
    (h : s.val = t.val) : s = t := Subtype.ext h

instance (K₀ K₁ : ℕ) : DecidableEq (DoubleEndedBDPState K₀ K₁) :=
  inferInstanceAs (DecidableEq { n : ℤ // -(K₀ : ℤ) ≤ n ∧ n ≤ (K₁ : ℤ) })

/-- Equivalence between `Finset.Icc (-(K₀ : ℤ)) (K₁ : ℤ)` and `DoubleEndedBDPState K₀ K₁`. -/
def doubleEndedBDPStateIccEquiv (K₀ K₁ : ℕ) :
    Finset.Icc (-(K₀ : ℤ)) (K₁ : ℤ) ≃ DoubleEndedBDPState K₀ K₁ where
  toFun n := ⟨n.val, Finset.mem_Icc.mp n.property⟩
  invFun s := ⟨s.val, Finset.mem_Icc.mpr s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (K₀ K₁ : ℕ) : Fintype (DoubleEndedBDPState K₀ K₁) :=
  Fintype.ofEquiv _ (doubleEndedBDPStateIccEquiv K₀ K₁)

instance (K₀ K₁ : ℕ) : Inhabited (DoubleEndedBDPState K₀ K₁) where
  default := ⟨0, by simp⟩

instance (K₀ K₁ : ℕ) : Nonempty (DoubleEndedBDPState K₀ K₁) := ⟨default⟩

@[simp] private lemma bdpState_mk_val {K₀ K₁ : ℕ} (n : ℤ) (h) :
    (⟨n, h⟩ : DoubleEndedBDPState K₀ K₁).val = n := rfl

@[simp] private lemma bdpState_default_val {K₀ K₁ : ℕ} :
    (default : DoubleEndedBDPState K₀ K₁).val = 0 := rfl

private lemma bdpState_bounds {K₀ K₁ : ℕ} (s : DoubleEndedBDPState K₀ K₁) :
    -(K₀ : ℤ) ≤ s.val ∧ s.val ≤ (K₁ : ℤ) := s.property

/-- Off-diagonal transition rate kernel of the one-dimensional fast-reset birth–death process on
`DoubleEndedBDPState K₀ K₁`. -/
def doubleEndedBDPOffDiagRate (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    (s t : DoubleEndedBDPState K₀ K₁) : ℝ :=
  if t.val = s.val - 1 then
    if s.val ≤ 0 then lam₀ (Int.natAbs s.val) else lam₀ 0 + (s.val : ℝ) * θ₁
  else if t.val = s.val + 1 then
    if 0 ≤ s.val then lam₁ (Int.natAbs s.val) else lam₁ 0 + (Int.natAbs s.val : ℝ) * θ₀
  else 0

/-- Definitional expansion of `ProbabilityTheory.doubleEndedBDPOffDiagRate`. -/
theorem doubleEndedBDPOffDiagRate_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    (s t : DoubleEndedBDPState K₀ K₁) :
    doubleEndedBDPOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t =
      if t.val = s.val - 1 then
        if s.val ≤ 0 then lam₀ (Int.natAbs s.val) else lam₀ 0 + (s.val : ℝ) * θ₁
      else if t.val = s.val + 1 then
        if 0 ≤ s.val then lam₁ (Int.natAbs s.val) else lam₁ 0 + (Int.natAbs s.val : ℝ) * θ₀
      else 0 := rfl

/-- Continuous-time Markov generator matrix of the one-dimensional fast-reset birth–death
specialization on `DoubleEndedBDPState K₀ K₁`. -/
def doubleEndedBDPGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) :
    Matrix (DoubleEndedBDPState K₀ K₁) (DoubleEndedBDPState K₀ K₁) ℝ :=
  stdRateMatrix (doubleEndedBDPOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁)

/-- Definitional expansion of `ProbabilityTheory.doubleEndedBDPGenerator`. -/
theorem doubleEndedBDPGenerator_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ =
      stdRateMatrix (doubleEndedBDPOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁) := rfl

/-- Off-diagonal evaluation of `ProbabilityTheory.doubleEndedBDPGenerator`. -/
theorem doubleEndedBDPGenerator_apply_of_ne (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s t : DoubleEndedBDPState K₀ K₁} (hst : s ≠ t) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t =
      doubleEndedBDPOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t :=
  stdRateMatrix_of_ne _ hst

/-- Diagonal evaluation of `ProbabilityTheory.doubleEndedBDPGenerator`. -/
theorem doubleEndedBDPGenerator_apply_diag (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    (s : DoubleEndedBDPState K₀ K₁) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s s =
      -∑ t ∈ Finset.univ.erase s, doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t := by
  rw [doubleEndedBDPGenerator_def, stdRateMatrix_diag]; congr 1
  exact Finset.sum_congr rfl fun t ht ↦
    (doubleEndedBDPGenerator_apply_of_ne K₀ K₁ lam₀ lam₁ θ₀ θ₁
      (Finset.ne_of_mem_erase ht).symm).symm

/-- Every row of `ProbabilityTheory.doubleEndedBDPGenerator` sums to `0`. -/
theorem sum_doubleEndedBDPGenerator_row (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    (s : DoubleEndedBDPState K₀ K₁) :
    ∑ t : DoubleEndedBDPState K₀ K₁, doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t = 0 :=
  sum_stdRateMatrix_row _ s

/-- Downward jump rate `s → s - 1` when `s.1 ≤ 0`. -/
theorem doubleEndedBDPGenerator_down_nonpos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s t : DoubleEndedBDPState K₀ K₁} (hs : s.val ≤ 0) (ht : t.val = s.val - 1) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t = lam₀ (Int.natAbs s.val) := by
  have hne : s ≠ t := fun h ↦ by subst h; omega
  rw [doubleEndedBDPGenerator_apply_of_ne _ _ _ _ _ _ hne, doubleEndedBDPOffDiagRate_def]
  simp [ht, hs]

/-- Downward jump rate `s → s - 1` when `0 < s.1`. -/
theorem doubleEndedBDPGenerator_down_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s t : DoubleEndedBDPState K₀ K₁} (hs : 0 < s.val) (ht : t.val = s.val - 1) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t = lam₀ 0 + (s.val : ℝ) * θ₁ := by
  have hne : s ≠ t := fun h ↦ by subst h; omega
  rw [doubleEndedBDPGenerator_apply_of_ne _ _ _ _ _ _ hne, doubleEndedBDPOffDiagRate_def]
  simp [ht, not_le.mpr hs]

/-- Upward jump rate `s → s + 1` when `0 ≤ s.1`. -/
theorem doubleEndedBDPGenerator_up_nonneg {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s t : DoubleEndedBDPState K₀ K₁} (hs : 0 ≤ s.val) (ht : t.val = s.val + 1) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t = lam₁ (Int.natAbs s.val) := by
  have hne : s ≠ t := fun h ↦ by subst h; omega
  rw [doubleEndedBDPGenerator_apply_of_ne _ _ _ _ _ _ hne, doubleEndedBDPOffDiagRate_def]
  simp [ht, hs, show s.val + 1 ≠ s.val - 1 by omega]

/-- Upward jump rate `s → s + 1` when `s.1 < 0`. -/
theorem doubleEndedBDPGenerator_up_neg {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s t : DoubleEndedBDPState K₀ K₁} (hs : s.val < 0) (ht : t.val = s.val + 1) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t =
      lam₁ 0 + (Int.natAbs s.val : ℝ) * θ₀ := by
  have hne : s ≠ t := fun h ↦ by subst h; omega
  rw [doubleEndedBDPGenerator_apply_of_ne _ _ _ _ _ _ hne, doubleEndedBDPOffDiagRate_def]
  simp [ht, not_le.mpr hs, show s.val + 1 ≠ s.val - 1 by omega]

/-- Off-diagonal entries between non-adjacent states vanish. -/
theorem doubleEndedBDPGenerator_apply_of_not_adj {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s t : DoubleEndedBDPState K₀ K₁} (hst : s ≠ t) (h1 : t.val ≠ s.val - 1)
    (h2 : t.val ≠ s.val + 1) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t = 0 := by
  rw [doubleEndedBDPGenerator_apply_of_ne _ _ _ _ _ _ hst, doubleEndedBDPOffDiagRate_def]
  simp [h1, h2]

/-- The one-dimensional fast-reset generator `doubleEndedBDPGenerator` is a conservative Markov
generator whenever all active birth, death, and expiration rates are nonnegative. -/
theorem isMarkovGenerator_doubleEndedBDPGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ : ℝ) (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) :
    (doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁).IsMarkovGenerator := by
  rw [doubleEndedBDPGenerator_def, isMarkovGenerator_stdRateMatrix_iff, isNonnegOffDiag_iff]
  intro s t _
  obtain ⟨hs0, hs1⟩ := bdpState_bounds s
  obtain ⟨ht0, ht1⟩ := bdpState_bounds t
  rw [doubleEndedBDPOffDiagRate_def]
  split_ifs with hdown hs hup hs2
  · have : (Int.natAbs s.val : ℤ) = -s.val :=
      Int.ofNat_natAbs_of_nonpos hs; exact hlam₀ _ (by omega)
  · exact add_nonneg hlam₀0 (mul_nonneg (Int.cast_nonneg (by omega)) hθ₁)
  · have : (Int.natAbs s.val : ℤ) = s.val := Int.natAbs_of_nonneg hs2; exact hlam₁ _ (by omega)
  · exact add_nonneg hlam₁0 (mul_nonneg (Nat.cast_nonneg _) hθ₀)
  · exact le_rfl

/-- Canonical embedding of the 1D birth–death state space into the zero-pool slice `(n, 0, 0, 0)`
of `DoubleEndedQueueState K₀ K₁`. -/
def doubleEndedQueueOfBDP (K₀ K₁ : ℕ) (s : DoubleEndedBDPState K₀ K₁) :
    DoubleEndedQueueState K₀ K₁ :=
  ⟨(s.val, 0, 0, 0), by
    obtain ⟨hs0, hs1⟩ := bdpState_bounds s
    dsimp only
    rcases le_total s.val 0 with hn | hn
    · rw [bdp_natAbs_min_zero_of_nonpos hn, bdp_natAbs_max_zero_of_nonpos hn]; omega
    · rw [bdp_natAbs_min_zero_of_nonneg hn, bdp_natAbs_max_zero_of_nonneg hn]; omega⟩

/-- Definitional expansion of `ProbabilityTheory.doubleEndedQueueOfBDP`. -/
theorem doubleEndedQueueOfBDP_def (K₀ K₁ : ℕ) (s : DoubleEndedBDPState K₀ K₁) :
    (doubleEndedQueueOfBDP K₀ K₁ s).val = (s.val, 0, 0, 0) := rfl

/-- Injectivity of `ProbabilityTheory.doubleEndedQueueOfBDP`. -/
theorem doubleEndedQueueOfBDP_injective (K₀ K₁ : ℕ) :
    Function.Injective (doubleEndedQueueOfBDP K₀ K₁) := by
  intro s t h
  exact DoubleEndedBDPState.ext (congrArg (fun x : DoubleEndedQueueState K₀ K₁ ↦ x.val.1) h)

private lemma ite_triple_congr {A B C : Prop} [Decidable A] [Decidable B] [Decidable C]
    {x y : ℝ} (hxy : A → B → C → x = y) :
    (if A ∧ B ∧ C then x else 0) = if (A ∧ B) ∧ C then y else 0 := by
  by_cases hA : A
  · by_cases hB : B
    · by_cases hC : C
      · simp [hA, hB, hC, hxy hA hB hC]
      · simp [hA, hB, hC]
    · simp [hA, hB]
  · simp [hA]

private lemma queueOffDiag_from_zeroPool_eq {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s : DoubleEndedBDPState K₀ K₁}
    {u : DoubleEndedQueueState K₀ K₁} (hne : doubleEndedQueueOfBDP K₀ K₁ s ≠ u) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
      (doubleEndedQueueOfBDP K₀ K₁ s) u =
      (if (s.val ≤ 0 ∧ occ0 (doubleEndedQueueOfBDP K₀ K₁ s) < K₀) ∧
          u.val = (s.val - 1, 0, 0, 0) then lam₀ (Int.natAbs s.val) else 0) +
      (if (0 < s.val ∧ occ0 (doubleEndedQueueOfBDP K₀ K₁ s) < K₀) ∧
          u.val = (s.val - 1, 1, 0, 0) then lam₀ 0 else 0) +
      (if (0 ≤ s.val ∧ occ1 (doubleEndedQueueOfBDP K₀ K₁ s) < K₁) ∧
          u.val = (s.val + 1, 0, 0, 0) then lam₁ (Int.natAbs s.val) else 0) +
      (if (s.val < 0 ∧ occ1 (doubleEndedQueueOfBDP K₀ K₁ s) < K₁) ∧
          u.val = (s.val + 1, 1, 0, 0) then lam₁ 0 else 0) +
      (if s.val < 0 ∧ u.val = (s.val + 1, 0, 1, 0) then (Int.natAbs s.val : ℝ) * θ₀ else 0) +
      (if 0 < s.val ∧ u.val = (s.val - 1, 0, 0, 1) then (s.val : ℝ) * θ₁ else 0) := by
  rw [doubleEndedQueueGenerator_apply_of_ne _ _ _ _ _ _ _ _ _ hne,
    doubleEndedQueueOffDiagRate_def, doubleEndedQueueOfBDP_def]
  simp only [Nat.not_lt_zero, false_and, ↓reduceIte, add_zero]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) rfl) rfl
  · exact ite_triple_congr fun h _ _ ↦ by
      congr 1; rw [occ0_def, doubleEndedQueueOfBDP_def, bdp_natAbs_min_zero_of_nonpos h]; simp
  · exact ite_triple_congr fun h _ _ ↦ by
      congr 1; rw [occ0_def, doubleEndedQueueOfBDP_def, bdp_natAbs_min_zero_of_nonneg h.le]; simp
  · exact ite_triple_congr fun h _ _ ↦ by
      congr 1; rw [occ1_def, doubleEndedQueueOfBDP_def, bdp_natAbs_max_zero_of_nonneg h]; simp
  · exact ite_triple_congr fun h _ _ ↦ by
      congr 1; rw [occ1_def, doubleEndedQueueOfBDP_def, bdp_natAbs_max_zero_of_nonpos h.le]; simp

private lemma sum_fiber_ite_eq {K₀ K₁ : ℕ} (t : ℤ) (P : Prop) [Decidable P]
    (target : ℤ × ℕ × ℕ × ℕ) (r : ℝ)
    (hmem : P → target.1 = t →
      Int.natAbs (min target.1 0) + target.2.1 + target.2.2.1 ≤ K₀ ∧
      Int.natAbs (max target.1 0) + target.2.1 + target.2.2.2 ≤ K₁) :
    (∑ u ∈ Finset.univ.filter (fun u : DoubleEndedQueueState K₀ K₁ ↦ u.val.1 = t),
      if P ∧ u.val = target then r else 0) =
      if P ∧ target.1 = t then r else 0 := by
  split_ifs with h
  · let u₀ : DoubleEndedQueueState K₀ K₁ := ⟨target, hmem h.1 h.2⟩
    rw [Finset.sum_eq_single u₀]
    · simp [u₀, h.1]
    · intro u _ hne
      exact ite_eq_right_iff.mpr fun hu ↦ (hne (Subtype.ext hu.2)).elim
    · intro hmem'
      exact (hmem' (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, h.2⟩)).elim
  · exact Finset.sum_eq_zero fun u hu ↦
      ite_eq_right_iff.mpr fun hu1 ↦ (h ⟨hu1.1, by rw [← hu1.2, (Finset.mem_filter.mp hu).2]⟩).elim

private lemma bdp_down_pos_pair_mem {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀) {s t : DoubleEndedBDPState K₀ K₁}
    (hs : 0 < s.val) (ht : t.val = s.val - 1) :
    Int.natAbs (min t.val 0) + 1 + 0 ≤ K₀ ∧ Int.natAbs (max t.val 0) + 1 + 0 ≤ K₁ := by
  obtain ⟨_, hs1⟩ := bdpState_bounds s
  rw [bdp_natAbs_min_zero_of_nonneg (by omega), bdp_natAbs_max_zero_of_nonneg (by omega)]
  omega

private lemma bdp_down_pos_exp_mem {K₀ K₁ : ℕ} {s t : DoubleEndedBDPState K₀ K₁}
    (hs : 0 < s.val) (ht : t.val = s.val - 1) :
    Int.natAbs (min t.val 0) + 0 + 0 ≤ K₀ ∧ Int.natAbs (max t.val 0) + 0 + 1 ≤ K₁ := by
  obtain ⟨_, hs1⟩ := bdpState_bounds s
  rw [bdp_natAbs_min_zero_of_nonneg (by omega), bdp_natAbs_max_zero_of_nonneg (by omega)]
  omega

private lemma bdp_up_neg_pair_mem {K₀ K₁ : ℕ} (hK₁ : 1 ≤ K₁) {s t : DoubleEndedBDPState K₀ K₁}
    (hs : s.val < 0) (ht : t.val = s.val + 1) :
    Int.natAbs (min t.val 0) + 1 + 0 ≤ K₀ ∧ Int.natAbs (max t.val 0) + 1 + 0 ≤ K₁ := by
  obtain ⟨hs0, _⟩ := bdpState_bounds s
  rw [bdp_natAbs_min_zero_of_nonpos (by omega), bdp_natAbs_max_zero_of_nonpos (by omega)]
  omega

private lemma bdp_up_neg_exp_mem {K₀ K₁ : ℕ} {s t : DoubleEndedBDPState K₀ K₁}
    (hs : s.val < 0) (ht : t.val = s.val + 1) :
    Int.natAbs (min t.val 0) + 0 + 1 ≤ K₀ ∧ Int.natAbs (max t.val 0) + 0 + 0 ≤ K₁ := by
  obtain ⟨hs0, _⟩ := bdpState_bounds s
  rw [bdp_natAbs_min_zero_of_nonpos (by omega), bdp_natAbs_max_zero_of_nonpos (by omega)]
  omega

/-- Rate-aggregation bridge between the four-dimensional queue generator at `(s.1, 0, 0, 0)` and
the one-dimensional fast-reset birth–death generator when `1 ≤ K₀` and `1 ≤ K₁`. -/
theorem doubleEndedBDPGenerator_eq_fastReset_sum {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀) (hK₁ : 1 ≤ K₁)
    (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedBDPState K₀ K₁} (hst : s ≠ t) :
    doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t =
      ∑ u ∈ Finset.univ.filter (fun u : DoubleEndedQueueState K₀ K₁ ↦ u.val.1 = t.val),
        doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (doubleEndedQueueOfBDP K₀ K₁ s) u := by
  classical
  obtain ⟨hs0, hs1⟩ := bdpState_bounds s; obtain ⟨ht0, ht1⟩ := bdpState_bounds t
  let F := Finset.univ.filter (fun u : DoubleEndedQueueState K₀ K₁ ↦ u.val.1 = t.val)
  have hcongr : (∑ u ∈ F, doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        (doubleEndedQueueOfBDP K₀ K₁ s) u) =
      (∑ u ∈ F, if (s.val ≤ 0 ∧ occ0 (doubleEndedQueueOfBDP K₀ K₁ s) < K₀) ∧
          u.val = (s.val - 1, 0, 0, 0) then lam₀ (Int.natAbs s.val) else 0) +
      (∑ u ∈ F, if (0 < s.val ∧ occ0 (doubleEndedQueueOfBDP K₀ K₁ s) < K₀) ∧
          u.val = (s.val - 1, 1, 0, 0) then lam₀ 0 else 0) +
      (∑ u ∈ F, if (0 ≤ s.val ∧ occ1 (doubleEndedQueueOfBDP K₀ K₁ s) < K₁) ∧
          u.val = (s.val + 1, 0, 0, 0) then lam₁ (Int.natAbs s.val) else 0) +
      (∑ u ∈ F, if (s.val < 0 ∧ occ1 (doubleEndedQueueOfBDP K₀ K₁ s) < K₁) ∧
          u.val = (s.val + 1, 1, 0, 0) then lam₁ 0 else 0) +
      (∑ u ∈ F, if s.val < 0 ∧
          u.val = (s.val + 1, 0, 1, 0) then (Int.natAbs s.val : ℝ) * θ₀ else 0) +
      (∑ u ∈ F, if 0 < s.val ∧ u.val = (s.val - 1, 0, 0, 1) then (s.val : ℝ) * θ₁ else 0) := by
    rw [Finset.sum_congr rfl fun u hu ↦ queueOffDiag_from_zeroPool_eq lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
      fun h ↦ hst (DoubleEndedBDPState.ext (by
        have h1 := congrArg (fun x : DoubleEndedQueueState K₀ K₁ ↦ x.val.1) h
        rw [doubleEndedQueueOfBDP_def] at h1; exact h1.trans (Finset.mem_filter.mp hu).2))]
    simp only [Finset.sum_add_distrib]
  dsimp only [F] at hcongr ⊢
  rw [hcongr,
    sum_fiber_ite_eq t.val _ (s.val - 1, 0, 0, 0) _ (fun _ ht ↦ by
      have h := (doubleEndedQueueOfBDP K₀ K₁ t).property
      rw [doubleEndedQueueOfBDP_def] at h; rw [show (s.val - 1 : ℤ) = t.val from ht]; exact h),
    sum_fiber_ite_eq t.val _ (s.val - 1, 1, 0, 0) _ (fun hP ht ↦ by
      have h := bdp_down_pos_pair_mem hK₀ hP.1 ht.symm
      rw [show (s.val - 1 : ℤ) = t.val from ht]; exact h),
    sum_fiber_ite_eq t.val _ (s.val + 1, 0, 0, 0) _ (fun _ ht ↦ by
      have h := (doubleEndedQueueOfBDP K₀ K₁ t).property
      rw [doubleEndedQueueOfBDP_def] at h; rw [show (s.val + 1 : ℤ) = t.val from ht]; exact h),
    sum_fiber_ite_eq t.val _ (s.val + 1, 1, 0, 0) _ (fun hP ht ↦ by
      have h := bdp_up_neg_pair_mem hK₁ hP.1 ht.symm
      rw [show (s.val + 1 : ℤ) = t.val from ht]; exact h),
    sum_fiber_ite_eq t.val _ (s.val + 1, 0, 1, 0) _ (fun hP ht ↦ by
      have h := bdp_up_neg_exp_mem hP ht.symm
      rw [show (s.val + 1 : ℤ) = t.val from ht]; exact h),
    sum_fiber_ite_eq t.val _ (s.val - 1, 0, 0, 1) _ (fun hP ht ↦ by
      have h := bdp_down_pos_exp_mem hP ht.symm
      rw [show (s.val - 1 : ℤ) = t.val from ht]; exact h)]
  by_cases hdown : t.val = s.val - 1
  · by_cases hs : s.val ≤ 0
    · have habs : (Int.natAbs s.val : ℤ) = -s.val := Int.ofNat_natAbs_of_nonpos hs
      have hocc : occ0 (doubleEndedQueueOfBDP K₀ K₁ s) < K₀ := by
        rw [occ0_def, doubleEndedQueueOfBDP_def, bdp_natAbs_min_zero_of_nonpos hs]; simp; omega
      rw [doubleEndedBDPGenerator_down_nonpos lam₀ lam₁ θ₀ θ₁ hs hdown]
      simp [hs, hdown, hocc, show ¬ (0 < s.val) by omega, show s.val + 1 ≠ s.val - 1 by omega]
    · have hs_pos : 0 < s.val := not_le.mp hs
      have hocc : occ0 (doubleEndedQueueOfBDP K₀ K₁ s) < K₀ := by
        rw [occ0_def, doubleEndedQueueOfBDP_def, bdp_natAbs_min_zero_of_nonneg hs_pos.le]
        simp; omega
      rw [doubleEndedBDPGenerator_down_pos lam₀ lam₁ θ₀ θ₁ hs_pos hdown]
      simp [hs, hs_pos, hdown, hocc, show s.val + 1 ≠ s.val - 1 by omega]
  · by_cases hup : t.val = s.val + 1
    · by_cases hs : 0 ≤ s.val
      · have habs : (Int.natAbs s.val : ℤ) = s.val := Int.natAbs_of_nonneg hs
        have hocc : occ1 (doubleEndedQueueOfBDP K₀ K₁ s) < K₁ := by
          rw [occ1_def, doubleEndedQueueOfBDP_def, bdp_natAbs_max_zero_of_nonneg hs]; simp; omega
        rw [doubleEndedBDPGenerator_up_nonneg lam₀ lam₁ θ₀ θ₁ hs hup]
        simp [hs, hup, hocc, show ¬ (s.val < 0) by omega, show s.val - 1 ≠ s.val + 1 by omega]
      · have hs_neg : s.val < 0 := not_le.mp hs
        have hocc : occ1 (doubleEndedQueueOfBDP K₀ K₁ s) < K₁ := by
          rw [occ1_def, doubleEndedQueueOfBDP_def, bdp_natAbs_max_zero_of_nonpos hs_neg.le]
          simp; omega
        rw [doubleEndedBDPGenerator_up_neg lam₀ lam₁ θ₀ θ₁ hs_neg hup]
        simp [hs, hs_neg, hup, hocc, show s.val - 1 ≠ s.val + 1 by omega]
    · rw [doubleEndedBDPGenerator_apply_of_not_adj lam₀ lam₁ θ₀ θ₁ hst hdown hup]
      simp [Ne.symm hdown, Ne.symm hup]

end BirthDeathGenerator

/-! ### 2. Stationary distribution, reversibility, irreducibility, and exact matching rate -/

section BirthDeathStationary

/-- Unnormalized stationary mass `E₀` accumulated over negative net-queue states. -/
noncomputable def doubleEndedBDPNegMass (K₀ : ℕ) (lam₀ : ℕ → ℝ) (lam₁0 θ₀ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K₀, ∏ k ∈ Finset.Icc 1 n, lam₀ (k - 1) / (lam₁0 + (k : ℝ) * θ₀)

/-- Definitional expansion of `ProbabilityTheory.doubleEndedBDPNegMass`. -/
theorem doubleEndedBDPNegMass_def (K₀ : ℕ) (lam₀ : ℕ → ℝ) (lam₁0 θ₀ : ℝ) :
    doubleEndedBDPNegMass K₀ lam₀ lam₁0 θ₀ =
      ∑ n ∈ Finset.Icc 1 K₀, ∏ k ∈ Finset.Icc 1 n, lam₀ (k - 1) / (lam₁0 + (k : ℝ) * θ₀) := rfl

/-- Unnormalized stationary mass `E₁` accumulated over positive net-queue states. -/
noncomputable def doubleEndedBDPPosMass (K₁ : ℕ) (lam₁ : ℕ → ℝ) (lam₀0 θ₁ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 K₁, ∏ k ∈ Finset.Icc 1 m, lam₁ (k - 1) / (lam₀0 + (k : ℝ) * θ₁)

/-- Definitional expansion of `ProbabilityTheory.doubleEndedBDPPosMass`. -/
theorem doubleEndedBDPPosMass_def (K₁ : ℕ) (lam₁ : ℕ → ℝ) (lam₀0 θ₁ : ℝ) :
    doubleEndedBDPPosMass K₁ lam₁ lam₀0 θ₁ =
      ∑ m ∈ Finset.Icc 1 K₁, ∏ k ∈ Finset.Icc 1 m, lam₁ (k - 1) / (lam₀0 + (k : ℝ) * θ₁) := rfl

/-- Normalization constant `1 + E₀ + E₁` of the 1D fast-reset birth–death stationary law. -/
noncomputable def doubleEndedBDPNormConst (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) : ℝ :=
  1 + doubleEndedBDPNegMass K₀ lam₀ (lam₁ 0) θ₀ + doubleEndedBDPPosMass K₁ lam₁ (lam₀ 0) θ₁

/-- Definitional expansion of `ProbabilityTheory.doubleEndedBDPNormConst`. -/
theorem doubleEndedBDPNormConst_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) :
    doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁ =
      1 + doubleEndedBDPNegMass K₀ lam₀ (lam₁ 0) θ₀ +
        doubleEndedBDPPosMass K₁ lam₁ (lam₀ 0) θ₁ := rfl

/-- Explicit unnormalized stationary weights on `DoubleEndedBDPState K₀ K₁` normalized so that
state `0` has weight `1`. -/
noncomputable def doubleEndedBDPWeight (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    (s : DoubleEndedBDPState K₀ K₁) : ℝ :=
  if s.val < 0 then
    ∏ k ∈ Finset.Icc 1 (Int.natAbs s.val), lam₀ (k - 1) / (lam₁ 0 + (k : ℝ) * θ₀)
  else if 0 < s.val then
    ∏ k ∈ Finset.Icc 1 (Int.natAbs s.val), lam₁ (k - 1) / (lam₀ 0 + (k : ℝ) * θ₁)
  else 1

/-- Definitional expansion of `ProbabilityTheory.doubleEndedBDPWeight`. -/
theorem doubleEndedBDPWeight_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    (s : DoubleEndedBDPState K₀ K₁) :
    doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s =
      if s.val < 0 then
        ∏ k ∈ Finset.Icc 1 (Int.natAbs s.val), lam₀ (k - 1) / (lam₁ 0 + (k : ℝ) * θ₀)
      else if 0 < s.val then
        ∏ k ∈ Finset.Icc 1 (Int.natAbs s.val), lam₁ (k - 1) / (lam₀ 0 + (k : ℝ) * θ₁)
      else 1 := rfl

/-- Evaluation of `doubleEndedBDPWeight` at the origin `s.1 = 0`. -/
@[simp, grind =] theorem doubleEndedBDPWeight_zero {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s : DoubleEndedBDPState K₀ K₁} (hs : s.val = 0) :
    doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s = 1 := by
  rw [doubleEndedBDPWeight_def]; simp [hs]

/-- Evaluation of `doubleEndedBDPWeight` on strictly negative states `s.1 < 0`. -/
theorem doubleEndedBDPWeight_of_neg {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s : DoubleEndedBDPState K₀ K₁} (hs : s.val < 0) :
    doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s =
      ∏ k ∈ Finset.Icc 1 (Int.natAbs s.val), lam₀ (k - 1) / (lam₁ 0 + (k : ℝ) * θ₀) := by
  rw [doubleEndedBDPWeight_def]; simp [hs]

/-- Evaluation of `doubleEndedBDPWeight` on strictly positive states `0 < s.1`. -/
theorem doubleEndedBDPWeight_of_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s : DoubleEndedBDPState K₀ K₁} (hs : 0 < s.val) :
    doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s =
      ∏ k ∈ Finset.Icc 1 (Int.natAbs s.val), lam₁ (k - 1) / (lam₀ 0 + (k : ℝ) * θ₁) := by
  rw [doubleEndedBDPWeight_def]; simp [hs, show ¬ (s.val < 0) by omega]

/-- Evaluation of `doubleEndedBDPWeight` on nonpositive states `s.1 ≤ 0`. -/
theorem doubleEndedBDPWeight_of_nonpos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s : DoubleEndedBDPState K₀ K₁} (hs : s.val ≤ 0) :
    doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s =
      ∏ k ∈ Finset.Icc 1 (Int.natAbs s.val), lam₀ (k - 1) / (lam₁ 0 + (k : ℝ) * θ₀) := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact doubleEndedBDPWeight_of_neg lam₀ lam₁ θ₀ θ₁ hlt
  · rw [doubleEndedBDPWeight_zero lam₀ lam₁ θ₀ θ₁ heq, heq]; simp

/-- Evaluation of `doubleEndedBDPWeight` on nonnegative states `0 ≤ s.1`. -/
theorem doubleEndedBDPWeight_of_nonneg {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    {s : DoubleEndedBDPState K₀ K₁} (hs : 0 ≤ s.val) :
    doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s =
      ∏ k ∈ Finset.Icc 1 (Int.natAbs s.val), lam₁ (k - 1) / (lam₀ 0 + (k : ℝ) * θ₁) := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact doubleEndedBDPWeight_of_pos lam₀ lam₁ θ₀ θ₁ hlt
  · rw [doubleEndedBDPWeight_zero lam₀ lam₁ θ₀ θ₁ heq.symm, ← heq]; simp

/-- Closed-form stationary probability distribution of the 1D fast-reset birth–death CTMC on
`DoubleEndedBDPState K₀ K₁`. -/
noncomputable def doubleEndedBDPStationary (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    (s : DoubleEndedBDPState K₀ K₁) : ℝ :=
  doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s / doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁

/-- Definitional expansion of `ProbabilityTheory.doubleEndedBDPStationary`. -/
theorem doubleEndedBDPStationary_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ)
    (s : DoubleEndedBDPState K₀ K₁) :
    doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s =
      doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s /
        doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁ := rfl

private lemma sum_filter_neg_doubleEndedBDPWeight (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ s.val < 0),
      doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s) =
      doubleEndedBDPNegMass K₀ lam₀ (lam₁ 0) θ₀ := by
  rw [doubleEndedBDPNegMass_def]
  refine Finset.sum_bij' (fun s _ ↦ Int.natAbs s.val)
    (fun n hn ↦ ⟨-(n : ℤ), ⟨by have := (Finset.mem_Icc.mp hn).2; omega,
      by have := (Finset.mem_Icc.mp hn).1; omega⟩⟩)
    (fun s hs ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hs).2; omega,
      by have h1 := (Finset.mem_filter.mp hs).2; obtain ⟨h2, _⟩ := bdpState_bounds s
         have : (Int.natAbs s.val : ℤ) = -s.val := Int.ofNat_natAbs_of_nonpos h1.le; omega⟩)
    (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := (Finset.mem_Icc.mp hn).1; simp; omega⟩)
    (fun s hs ↦ DoubleEndedBDPState.ext (by
      have h1 := (Finset.mem_filter.mp hs).2
      have : (Int.natAbs s.val : ℤ) = -s.val := Int.ofNat_natAbs_of_nonpos h1.le
      dsimp only; omega))
    (fun n _ ↦ by simp)
    (fun s hs ↦ doubleEndedBDPWeight_of_neg lam₀ lam₁ θ₀ θ₁ (Finset.mem_filter.mp hs).2)

private lemma sum_filter_pos_doubleEndedBDPWeight (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ 0 < s.val),
      doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s) =
      doubleEndedBDPPosMass K₁ lam₁ (lam₀ 0) θ₁ := by
  rw [doubleEndedBDPPosMass_def]
  refine Finset.sum_bij' (fun s _ ↦ Int.natAbs s.val)
    (fun m hm ↦ ⟨(m : ℤ), ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
      by have := (Finset.mem_Icc.mp hm).2; omega⟩⟩)
    (fun s hs ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hs).2; omega,
      by have h1 := (Finset.mem_filter.mp hs).2; obtain ⟨_, h2⟩ := bdpState_bounds s
         have : (Int.natAbs s.val : ℤ) = s.val := Int.natAbs_of_nonneg h1.le; omega⟩)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := (Finset.mem_Icc.mp hm).1; simp; omega⟩)
    (fun s hs ↦ DoubleEndedBDPState.ext (by
      have h1 := (Finset.mem_filter.mp hs).2
      have : (Int.natAbs s.val : ℤ) = s.val := Int.natAbs_of_nonneg h1.le
      dsimp only; exact this))
    (fun m _ ↦ by simp)
    (fun s hs ↦ doubleEndedBDPWeight_of_pos lam₀ lam₁ θ₀ θ₁ (Finset.mem_filter.mp hs).2)

/-- Total unnormalized mass of `doubleEndedBDPWeight` equals `1 + E₀ + E₁`. -/
theorem sum_doubleEndedBDPWeight_eq (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) :
    ∑ s : DoubleEndedBDPState K₀ K₁, doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s =
      doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : DoubleEndedBDPState K₀ K₁ ↦ s.val < 0)]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ ¬ s.val < 0))
    (fun s : DoubleEndedBDPState K₀ K₁ ↦ 0 < s.val)]
  have hneg := sum_filter_neg_doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁
  have hpos : (∑ s ∈ (Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦
      ¬ s.val < 0)).filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ 0 < s.val),
      doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s) =
      doubleEndedBDPPosMass K₁ lam₁ (lam₀ 0) θ₁ := by
    rw [← sum_filter_pos_doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁]
    refine Finset.sum_congr (by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩) fun _ _ ↦ rfl
  have hzero : (∑ s ∈ (Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦
      ¬ s.val < 0)).filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ ¬ 0 < s.val),
      doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s) = 1 := by
    refine Finset.sum_eq_single (default : DoubleEndedBDPState K₀ K₁) (fun s hs hne ↦ ?_) ?_
    · have hmem := Finset.mem_filter.mp hs
      have h1 : ¬ s.val < 0 := (Finset.mem_filter.mp hmem.1).2
      have h2 : ¬ 0 < s.val := hmem.2
      have hs0 : s.val = 0 := by omega
      exact (hne (DoubleEndedBDPState.ext hs0)).elim
    · simp
  rw [hneg, hpos, hzero, doubleEndedBDPNormConst_def]; ring

/-- Nonnegativity of `doubleEndedBDPWeight` under nonnegative rate parameters. -/
theorem doubleEndedBDPWeight_nonneg {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁)
    (s : DoubleEndedBDPState K₀ K₁) :
    0 ≤ doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s := by
  obtain ⟨hs0, hs1⟩ := bdpState_bounds s; rw [doubleEndedBDPWeight_def]
  split_ifs with hneg hpos
  · refine Finset.prod_nonneg fun k hk ↦ div_nonneg
      (hlam₀ (k - 1) (by have := Finset.mem_Icc.mp hk; omega))
      (add_nonneg hlam₁0 (mul_nonneg (Nat.cast_nonneg k) hθ₀))
  · refine Finset.prod_nonneg fun k hk ↦ div_nonneg
      (hlam₁ (k - 1) (by have := Finset.mem_Icc.mp hk; omega))
      (add_nonneg hlam₀0 (mul_nonneg (Nat.cast_nonneg k) hθ₁))
  · exact zero_le_one

/-- Positivity of the normalizing constant `1 + E₀ + E₁` under nonnegative rate parameters. -/
theorem doubleEndedBDPNormConst_pos {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) :
    0 < doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁ := by
  rw [← sum_doubleEndedBDPWeight_eq]
  have hle : doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ default ≤
      ∑ s : DoubleEndedBDPState K₀ K₁, doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s :=
    Finset.single_le_sum (fun s _ ↦ doubleEndedBDPWeight_nonneg hlam₀ hlam₁ hlam₀0 hlam₁0 hθ₀ hθ₁ s)
      (Finset.mem_univ default)
  have hdef : doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ default = 1 :=
    doubleEndedBDPWeight_zero lam₀ lam₁ θ₀ θ₁ rfl
  linarith

/-- Normalization of `doubleEndedBDPStationary`: its entries sum to `1`. -/
theorem sum_doubleEndedBDPStationary_eq_one {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ : ℝ}
    (hnorm : doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁ ≠ 0) :
    ∑ s : DoubleEndedBDPState K₀ K₁, doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s = 1 := by
  simp only [doubleEndedBDPStationary_def, ← Finset.sum_div, sum_doubleEndedBDPWeight_eq]
  exact div_self hnorm

/-- `doubleEndedBDPStationary` is a probability distribution under nonnegative rate parameters. -/
theorem isProbDist_doubleEndedBDPStationary {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) :
    IsProbDist (doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁) := by
  have hnorm := doubleEndedBDPNormConst_pos hlam₀ hlam₁ hlam₀0 hlam₁0 hθ₀ hθ₁
  exact ⟨fun s ↦
    div_nonneg (doubleEndedBDPWeight_nonneg hlam₀ hlam₁ hlam₀0 hlam₁0 hθ₀ hθ₁ s) hnorm.le,
    sum_doubleEndedBDPStationary_eq_one hnorm.ne'⟩

/-- Detailed balance (reversibility) of `doubleEndedBDPWeight` with respect to
`doubleEndedBDPGenerator` whenever all denominators in `E₀` and `E₁` are nonzero. -/
theorem isReversibleMeasure_doubleEndedBDPWeight {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ : ℝ}
    (hden₀ : ∀ k ∈ Finset.Icc 1 K₀, lam₁ 0 + (k : ℝ) * θ₀ ≠ 0)
    (hden₁ : ∀ k ∈ Finset.Icc 1 K₁, lam₀ 0 + (k : ℝ) * θ₁ ≠ 0) :
    IsReversibleMeasure (doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁)
      (doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁) := by
  let Q := doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁
  let w := doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁
  have hadj : ∀ s t : DoubleEndedBDPState K₀ K₁, t.val = s.val + 1 → w s * Q s t = w t * Q t s := by
    intro s t hst; obtain ⟨hs0, _⟩ := bdpState_bounds s; obtain ⟨_, ht1⟩ := bdpState_bounds t
    by_cases hs : s.val < 0
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, Int.natAbs s.val = m := ⟨_, rfl⟩
      have hm1 : 1 ≤ m := by omega
      have hmK : m ≤ K₀ := by omega
      have ht_nonpos : t.val ≤ 0 := by omega
      have ht_abs : Int.natAbs t.val = m - 1 := by omega
      have hws : w s = w t * (lam₀ (m - 1) / (lam₁ 0 + (m : ℝ) * θ₀)) := by
        dsimp only [w]
        rw [doubleEndedBDPWeight_of_neg lam₀ lam₁ θ₀ θ₁ hs,
          doubleEndedBDPWeight_of_nonpos lam₀ lam₁ θ₀ θ₁ ht_nonpos, hm, ht_abs]
        have hm_succ : m - 1 + 1 = m := Nat.sub_add_cancel hm1
        rw [← hm_succ, Finset.prod_Icc_succ_top (by omega)]; simp
      have hqst : Q s t = lam₁ 0 + (m : ℝ) * θ₀ := by
        dsimp only [Q]; rw [doubleEndedBDPGenerator_up_neg lam₀ lam₁ θ₀ θ₁ hs hst, hm]
      have hqts : Q t s = lam₀ (m - 1) := by
        dsimp only [Q]
        rw [doubleEndedBDPGenerator_down_nonpos lam₀ lam₁ θ₀ θ₁ ht_nonpos (by omega), ht_abs]
      rw [hws, hqst, hqts, mul_assoc,
        div_mul_cancel₀ _ (hden₀ m (Finset.mem_Icc.mpr ⟨hm1, hmK⟩))]
    · have hs_nonneg : 0 ≤ s.val := not_lt.mp hs
      obtain ⟨m, hm⟩ : ∃ m : ℕ, Int.natAbs s.val = m := ⟨_, rfl⟩
      have hs_abs : (m : ℤ) = s.val := hm ▸ Int.natAbs_of_nonneg hs_nonneg
      have hmK : m + 1 ≤ K₁ := by omega
      have ht_eq : t.val = ((m + 1 : ℕ) : ℤ) := by omega
      have ht_pos : 0 < t.val := by omega
      have ht_abs : Int.natAbs t.val = m + 1 := by rw [ht_eq, Int.natAbs_natCast]
      have hwt : w t = w s * (lam₁ m / (lam₀ 0 + ((m + 1 : ℕ) : ℝ) * θ₁)) := by
        dsimp only [w]
        rw [doubleEndedBDPWeight_of_pos lam₀ lam₁ θ₀ θ₁ ht_pos,
          doubleEndedBDPWeight_of_nonneg lam₀ lam₁ θ₀ θ₁ hs_nonneg, hm, ht_abs,
          Finset.prod_Icc_succ_top (by omega)]; simp
      have hqst : Q s t = lam₁ m := by
        dsimp only [Q]; rw [doubleEndedBDPGenerator_up_nonneg lam₀ lam₁ θ₀ θ₁ hs_nonneg hst, hm]
      have hqts : Q t s = lam₀ 0 + ((m + 1 : ℕ) : ℝ) * θ₁ := by
        dsimp only [Q]
        rw [doubleEndedBDPGenerator_down_pos lam₀ lam₁ θ₀ θ₁ ht_pos (by omega)]; simp [ht_eq]
      rw [hwt, hqst, hqts, mul_assoc,
        div_mul_cancel₀ _ (hden₁ (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmK⟩))]
  intro s t; rcases eq_or_ne s t with rfl | hne
  · rfl
  · by_cases hup : t.val = s.val + 1
    · exact hadj s t hup
    · by_cases hdown : t.val = s.val - 1
      · exact (hadj t s (by omega)).symm
      · rw [doubleEndedBDPGenerator_apply_of_not_adj lam₀ lam₁ θ₀ θ₁ hne hdown hup,
          doubleEndedBDPGenerator_apply_of_not_adj lam₀ lam₁ θ₀ θ₁ hne.symm (by omega) (by omega),
          mul_zero, mul_zero]

/-- Global balance `π ᵥ* Q = 0` for `doubleEndedBDPStationary` with respect to
`doubleEndedBDPGenerator`. -/
theorem doubleEndedBDPStationary_vecMul_eq_zero {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) :
    doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ ᵥ*
      doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ = 0 := by
  have hQ := isMarkovGenerator_doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁
    hlam₀ hlam₁ hlam₀0 hlam₁0 hθ₀.le hθ₁.le
  have hden₀ : ∀ k ∈ Finset.Icc 1 K₀, lam₁ 0 + (k : ℝ) * θ₀ ≠ 0 := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1; nlinarith
  have hden₁ : ∀ k ∈ Finset.Icc 1 K₁, lam₀ 0 + (k : ℝ) * θ₁ ≠ 0 := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1; nlinarith
  have hrev_w := isReversibleMeasure_doubleEndedBDPWeight hden₀ hden₁
  have hrev_π : IsReversibleMeasure (doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁)
      (doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁) := fun s t ↦ by
    simp only [doubleEndedBDPStationary_def, div_eq_mul_inv]
    calc (doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s *
            (doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁)⁻¹) *
            doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t
        = (doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ s *
            doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ s t) *
            (doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁)⁻¹ := by ring
      _ = (doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ t *
            doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ t s) *
            (doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁)⁻¹ := by rw [hrev_w s t]
      _ = (doubleEndedBDPWeight K₀ K₁ lam₀ lam₁ θ₀ θ₁ t *
            (doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁)⁻¹) *
            doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ t s := by ring
  exact hrev_π.vecMul_eq_zero hQ

/-- CTMC global balance (`IsCTMCGlobalBalance`) of `doubleEndedBDPStationary` for
`doubleEndedBDPGenerator`. -/
theorem isCTMCGlobalBalance_doubleEndedBDPStationary {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) :
    IsCTMCGlobalBalance (doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁)
      (doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁) := by
  have hQ := isMarkovGenerator_doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁
    hlam₀ hlam₁ hlam₀0 hlam₁0 hθ₀.le hθ₁.le
  have hprob := isProbDist_doubleEndedBDPStationary hlam₀ hlam₁ hlam₀0 hlam₁0 hθ₀.le hθ₁.le
  have hstat := doubleEndedBDPStationary_vecMul_eq_zero hlam₀ hlam₁ hlam₀0 hlam₁0 hθ₀ hθ₁
  exact (isCTMCGlobalBalance_iff_vecMul_eq_zero hQ.row_sum _).mpr ⟨⟨hprob.1, hprob.2⟩, hstat⟩

private def BDPHasPathZero {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (s t : S) : Prop := s = t ∨ Matrix.HasAccess A s t

private lemma bdpHasPathZero_refl {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (s : S) : BDPHasPathZero A s s := Or.inl rfl

private lemma bdpHasPathZero_of_pos {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} {s t : S} (h : 0 < A s t) : BDPHasPathZero A s t :=
  Or.inr (Matrix.hasAccess_of_pos h)

private lemma bdpHasPathZero_trans {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) {s u t : S}
    (h1 : BDPHasPathZero A s u) (h2 : BDPHasPathZero A u t) : BDPHasPathZero A s t := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (h1.trans hA h2)

private lemma bdpHasPathZero_trans_hasAccess {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) {s u t : S}
    (h1 : BDPHasPathZero A s u) (h2 : Matrix.HasAccess A u t) : Matrix.HasAccess A s t := by
  rcases h1 with rfl | h1
  · exact h2
  · exact h1.trans hA h2

private lemma bdpHasAccess_trans_hasPathZero {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) {s u t : S}
    (h1 : Matrix.HasAccess A s u) (h2 : BDPHasPathZero A u t) : Matrix.HasAccess A s t := by
  rcases h2 with rfl | h2
  · exact h1
  · exact h1.trans hA h2

private lemma bdp_offDiagPart_pos_of_ne {S : Type*} [DecidableEq S] {Q : Matrix S S ℝ}
    {s t : S} (hst : s ≠ t) (h : 0 < Q s t) : 0 < Q.offDiagPart s t := by
  rwa [Matrix.offDiagPart_apply_of_ne Q hst]

private lemma bdp_nat_chain {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (N : ℕ) (f : ∀ k ≤ N, S)
    (hstep : ∀ (k : ℕ) (hk : k < N), 0 < A (f k (by omega)) (f (k + 1) hk)) :
    ∀ (k : ℕ) (hk : k ≤ N), BDPHasPathZero A (f 0 (Nat.zero_le N)) (f k hk) := by
  intro k hk; induction k with
  | zero => exact bdpHasPathZero_refl A (f 0 (Nat.zero_le N))
  | succ k ih =>
    exact bdpHasPathZero_trans hA (ih (by omega)) (bdpHasPathZero_of_pos (hstep k (by omega)))

private def bdpNegState (K₀ K₁ : ℕ) (k : ℕ) (hk : k ≤ K₀) : DoubleEndedBDPState K₀ K₁ :=
  ⟨-(k : ℤ), ⟨by omega, by omega⟩⟩

private def bdpPosState (K₀ K₁ : ℕ) (k : ℕ) (hk : k ≤ K₁) : DoubleEndedBDPState K₀ K₁ :=
  ⟨(k : ℤ), ⟨by omega, by omega⟩⟩

/-- When `0 < K₀ + K₁` and all active arrival and expiration rates are strictly positive, the
off-diagonal part of `doubleEndedBDPGenerator` is irreducible. -/
theorem isIrreducible_offDiagPart_doubleEndedBDPGenerator {K₀ K₁ : ℕ} (hK : 0 < K₀ + K₁)
    (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) (hlam₀ : ∀ k < K₀, 0 < lam₀ k)
    (hlam₁ : ∀ k < K₁, 0 < lam₁ k) (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0)
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) :
    (doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁).offDiagPart.IsIrreducible := by
  let Q := doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁
  let A := Q.offDiagPart
  have hQ := isMarkovGenerator_doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁
    (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le) hlam₀0 hlam₁0 hθ₀.le hθ₁.le
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [A]
    · dsimp only [A]; rw [Matrix.offDiagPart_apply_of_ne Q hij]; exact hQ.offDiag hij
  have hto : ∀ s : DoubleEndedBDPState K₀ K₁, BDPHasPathZero A s default := by
    have hstep : ∀ (m : ℕ) (s : DoubleEndedBDPState K₀ K₁),
        Int.natAbs s.val ≤ m → BDPHasPathZero A s default := by
      intro m; induction m with
      | zero =>
        intro s hm
        exact (DoubleEndedBDPState.ext (by simp; omega) : s = default) ▸
          bdpHasPathZero_refl A default
      | succ m ih =>
        intro s hm; obtain ⟨hs0, hs1⟩ := bdpState_bounds s
        by_cases hneg : s.val < 0
        · let t : DoubleEndedBDPState K₀ K₁ := ⟨s.val + 1, ⟨by omega, by omega⟩⟩
          have hpos : 0 < A s t := bdp_offDiagPart_pos_of_ne
            (fun h ↦ by
              have := congrArg (fun x : DoubleEndedBDPState K₀ K₁ ↦ x.val) h
              simp [t] at this)
            (by dsimp only [Q]; rw [doubleEndedBDPGenerator_up_neg lam₀ lam₁ θ₀ θ₁ hneg rfl]
                have habs : (0 : ℝ) < (Int.natAbs s.val : ℝ) :=
                  Nat.cast_pos.mpr (Int.natAbs_pos.mpr hneg.ne)
                nlinarith)
          exact bdpHasPathZero_trans hA (bdpHasPathZero_of_pos hpos) (ih t (by simp [t]; omega))
        · by_cases hpos_s : 0 < s.val
          · let t : DoubleEndedBDPState K₀ K₁ := ⟨s.val - 1, ⟨by omega, by omega⟩⟩
            have hpos : 0 < A s t := bdp_offDiagPart_pos_of_ne
              (fun h ↦ by
                have := congrArg (fun x : DoubleEndedBDPState K₀ K₁ ↦ x.val) h
                simp [t] at this; omega)
              (by dsimp only [Q]; rw [doubleEndedBDPGenerator_down_pos lam₀ lam₁ θ₀ θ₁ hpos_s rfl]
                  have hs_real : (0 : ℝ) < (s.val : ℝ) := Int.cast_pos.mpr hpos_s
                  nlinarith)
            exact bdpHasPathZero_trans hA (bdpHasPathZero_of_pos hpos) (ih t (by simp [t]; omega))
          · exact (DoubleEndedBDPState.ext (by simp; omega) : s = default) ▸
              bdpHasPathZero_refl A default
    exact fun s ↦ hstep (Int.natAbs s.val) s le_rfl
  have hfrom : ∀ s : DoubleEndedBDPState K₀ K₁, BDPHasPathZero A default s := by
    have hneg_br : ∀ k : ℕ, (hk : k ≤ K₀) →
        BDPHasPathZero A default (bdpNegState K₀ K₁ k hk) := fun k hk ↦ by
      have h0 : bdpNegState K₀ K₁ 0 (Nat.zero_le K₀) = default :=
        DoubleEndedBDPState.ext (by simp [bdpNegState])
      rw [← h0]
      exact bdp_nat_chain A hA K₀ (bdpNegState K₀ K₁) (fun r hr ↦
        bdp_offDiagPart_pos_of_ne
          (fun h ↦ by
            have := congrArg (fun x : DoubleEndedBDPState K₀ K₁ ↦ x.val) h
            simp [bdpNegState] at this)
          (by dsimp only [A, Q]
              rw [doubleEndedBDPGenerator_down_nonpos lam₀ lam₁ θ₀ θ₁
                (by simp [bdpNegState]) (by simp [bdpNegState]; omega)]
              simpa [bdpNegState, show Int.natAbs (-(r : ℤ)) = r by omega] using hlam₀ r hr))
        k hk
    have hpos_br : ∀ k : ℕ, (hk : k ≤ K₁) →
        BDPHasPathZero A default (bdpPosState K₀ K₁ k hk) := fun k hk ↦ by
      have h0 : bdpPosState K₀ K₁ 0 (Nat.zero_le K₁) = default :=
        DoubleEndedBDPState.ext (by simp [bdpPosState])
      rw [← h0]
      exact bdp_nat_chain A hA K₁ (bdpPosState K₀ K₁) (fun r hr ↦
        bdp_offDiagPart_pos_of_ne
          (fun h ↦ by
            have := congrArg (fun x : DoubleEndedBDPState K₀ K₁ ↦ x.val) h
            simp [bdpPosState] at this)
          (by dsimp only [A, Q]
              rw [doubleEndedBDPGenerator_up_nonneg lam₀ lam₁ θ₀ θ₁
                (by simp [bdpPosState]) (by simp [bdpPosState])]
              simpa [bdpPosState] using hlam₁ r hr))
        k hk
    rintro ⟨n, hn0, hn1⟩
    by_cases hn : n ≤ 0
    · have habs : (Int.natAbs n : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn
      have h_eq : (⟨n, ⟨hn0, hn1⟩⟩ : DoubleEndedBDPState K₀ K₁) =
          bdpNegState K₀ K₁ (Int.natAbs n) (by omega) := by
        apply DoubleEndedBDPState.ext; dsimp [bdpNegState]; omega
      exact h_eq ▸ hneg_br (Int.natAbs n) (by omega)
    · have habs : (Int.natAbs n : ℤ) = n := Int.natAbs_of_nonneg (by omega)
      have h_eq : (⟨n, ⟨hn0, hn1⟩⟩ : DoubleEndedBDPState K₀ K₁) =
          bdpPosState K₀ K₁ (Int.natAbs n) (by omega) := by
        apply DoubleEndedBDPState.ext; dsimp [bdpPosState]; omega
      exact h_eq ▸ hpos_br (Int.natAbs n) (by omega)
  have hloop : Matrix.HasAccess A default default := by
    by_cases hK₀ : 0 < K₀
    · let s1 : DoubleEndedBDPState K₀ K₁ := ⟨-1, ⟨by omega, by omega⟩⟩
      have h01 : 0 < A default s1 := bdp_offDiagPart_pos_of_ne
        (fun h ↦ by
          have := congrArg (fun x : DoubleEndedBDPState K₀ K₁ ↦ x.val) h
          simp [s1] at this)
        (by dsimp only [A, Q]
            rw [doubleEndedBDPGenerator_down_nonpos lam₀ lam₁ θ₀ θ₁ (by simp) (by simp [s1])]
            simpa using hlam₀ 0 hK₀)
      have h10 : 0 < A s1 default := bdp_offDiagPart_pos_of_ne
        (fun h ↦ by
          have := congrArg (fun x : DoubleEndedBDPState K₀ K₁ ↦ x.val) h
          simp [s1] at this)
        (by dsimp only [A, Q]
            rw [doubleEndedBDPGenerator_up_neg lam₀ lam₁ θ₀ θ₁ (by simp [s1]) (by simp [s1])]
            simp [s1]; linarith)
      exact (Matrix.hasAccess_of_pos h01).trans hA (Matrix.hasAccess_of_pos h10)
    · have hK₁ : 0 < K₁ := by omega
      let s1 : DoubleEndedBDPState K₀ K₁ := ⟨1, ⟨by omega, by omega⟩⟩
      have h01 : 0 < A default s1 := bdp_offDiagPart_pos_of_ne
        (fun h ↦ by
          have := congrArg (fun x : DoubleEndedBDPState K₀ K₁ ↦ x.val) h
          simp [s1] at this)
        (by dsimp only [A, Q]
            rw [doubleEndedBDPGenerator_up_nonneg lam₀ lam₁ θ₀ θ₁ (by simp) (by simp [s1])]
            simpa using hlam₁ 0 hK₁)
      have h10 : 0 < A s1 default := bdp_offDiagPart_pos_of_ne
        (fun h ↦ by
          have := congrArg (fun x : DoubleEndedBDPState K₀ K₁ ↦ x.val) h
          simp [s1] at this)
        (by dsimp only [A, Q]
            rw [doubleEndedBDPGenerator_down_pos lam₀ lam₁ θ₀ θ₁ (by simp [s1]) (by simp [s1])]
            simp [s1]; linarith)
      exact (Matrix.hasAccess_of_pos h01).trans hA (Matrix.hasAccess_of_pos h10)
  rw [Matrix.isIrreducible_iff_forall_hasAccess hA]
  intro s t
  exact bdpHasPathZero_trans_hasAccess hA (hto s)
    (bdpHasAccess_trans_hasPathZero hA hloop (hfrom t))

/-- Exact stationary matching-rate formula for the 1D fast-reset birth–death queue:
`(∑ s with s.1 < 0, π s * lam₁ 0) + (∑ s with 0 < s.1, π s * lam₀ 0) =
(lam₁ 0 * E₀ + lam₀ 0 * E₁) / (1 + E₀ + E₁)`. -/
theorem doubleEndedBDPMatchRate_eq (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ s.val < 0),
        doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s * lam₁ 0) +
      (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ 0 < s.val),
        doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s * lam₀ 0) =
      (lam₁ 0 * doubleEndedBDPNegMass K₀ lam₀ (lam₁ 0) θ₀ +
        lam₀ 0 * doubleEndedBDPPosMass K₁ lam₁ (lam₀ 0) θ₁) /
        (1 + doubleEndedBDPNegMass K₀ lam₀ (lam₁ 0) θ₀ +
          doubleEndedBDPPosMass K₁ lam₁ (lam₀ 0) θ₁) := by
  let Z := doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ θ₀ θ₁
  have hneg : (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ s.val < 0),
      doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s * lam₁ 0) =
      (lam₁ 0 * doubleEndedBDPNegMass K₀ lam₀ (lam₁ 0) θ₀) / Z := by
    simp only [doubleEndedBDPStationary_def, ← Finset.sum_mul, ← Finset.sum_div,
      sum_filter_neg_doubleEndedBDPWeight]; ring
  have hpos : (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ 0 < s.val),
      doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s * lam₀ 0) =
      (lam₀ 0 * doubleEndedBDPPosMass K₁ lam₁ (lam₀ 0) θ₁) / Z := by
    simp only [doubleEndedBDPStationary_def, ← Finset.sum_mul, ← Finset.sum_div,
      sum_filter_pos_doubleEndedBDPWeight]; ring
  rw [hneg, hpos, ← add_div]; dsimp only [Z]; rw [doubleEndedBDPNormConst_def]

end BirthDeathStationary

/-! ### 3. Positive and sharpness witnesses -/

section Witnesses

private lemma doubleEndedBDPMatchRate_two_two_witness :
    let lam₀ : ℕ → ℝ := fun _ ↦ 2
    let lam₁ : ℕ → ℝ := fun _ ↦ 1
    let π := doubleEndedBDPStationary 2 2 lam₀ lam₁ 1 1
    (∑ s : DoubleEndedBDPState 2 2, π s = 1) ∧
    (π ᵥ* doubleEndedBDPGenerator 2 2 lam₀ lam₁ 1 1 = 0) ∧
    (doubleEndedBDPGenerator 2 2 lam₀ lam₁ 1 1).offDiagPart.IsIrreducible ∧
    ((∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState 2 2 ↦ s.val < 0), π s * lam₁ 0) +
      (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState 2 2 ↦ 0 < s.val), π s * lam₀ 0) =
      30 / 37) := by
  intro lam₀ lam₁ π
  have hsum : ∑ s : DoubleEndedBDPState 2 2, π s = 1 :=
    sum_doubleEndedBDPStationary_eq_one (doubleEndedBDPNormConst_pos
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne'
  have hbal : π ᵥ* doubleEndedBDPGenerator 2 2 lam₀ lam₁ 1 1 = 0 :=
    doubleEndedBDPStationary_vecMul_eq_zero
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hirr : (doubleEndedBDPGenerator 2 2 lam₀ lam₁ 1 1).offDiagPart.IsIrreducible :=
    isIrreducible_offDiagPart_doubleEndedBDPGenerator (by decide) lam₀ lam₁ 1 1
      (fun _ _ ↦ by norm_num [lam₀]) (fun _ _ ↦ by norm_num [lam₁])
      (by norm_num [lam₀]) (by norm_num [lam₁]) (by norm_num) (by norm_num)
  have hsum2 : ∀ f : ℕ → ℝ, (∑ n ∈ Finset.Icc 1 2, f n) = f 1 + f 2 := fun f ↦ by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
  have hprod2 : ∀ f : ℕ → ℝ, (∏ k ∈ Finset.Icc 1 2, f k) = f 1 * f 2 := fun f ↦ by
    rw [Finset.prod_Icc_succ_top (by decide), Finset.Icc_self, Finset.prod_singleton]
  have hprod1 : ∀ f : ℕ → ℝ, (∏ k ∈ Finset.Icc 1 1, f k) = f 1 := fun f ↦ by
    rw [Finset.Icc_self, Finset.prod_singleton]
  have hE0 : doubleEndedBDPNegMass 2 lam₀ (lam₁ 0) 1 = 5 / 3 := by
    rw [doubleEndedBDPNegMass_def, hsum2, hprod1, hprod2]; norm_num [lam₀, lam₁]
  have hE1 : doubleEndedBDPPosMass 2 lam₁ (lam₀ 0) 1 = 5 / 12 := by
    rw [doubleEndedBDPPosMass_def, hsum2, hprod1, hprod2]; norm_num [lam₀, lam₁]
  have hmatch := doubleEndedBDPMatchRate_eq 2 2 lam₀ lam₁ 1 1
  rw [hE0, hE1] at hmatch
  refine ⟨hsum, hbal, hirr, ?_⟩
  exact (hmatch : (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState 2 2 ↦ s.val < 0),
      π s * lam₁ 0) +
    (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState 2 2 ↦ 0 < s.val),
      π s * lam₀ 0) = _).trans (by norm_num [lam₀, lam₁])

private lemma not_isIrreducible_doubleEndedBDPGenerator_zero_zero :
    ¬ (doubleEndedBDPGenerator 0 0 (fun _ ↦ 1) (fun _ ↦ 1) 1 1).offDiagPart.IsIrreducible := by
  intro hIrr
  obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr
    (default : DoubleEndedBDPState 0 0) default
  have hsub : ∀ s : DoubleEndedBDPState 0 0, s = default := fun s ↦
    DoubleEndedBDPState.ext (by have := s.property; simp; omega)
  have hoff : (doubleEndedBDPGenerator 0 0 (fun _ ↦ 1) (fun _ ↦ 1) 1 1).offDiagPart = 0 := by
    ext s t
    rw [hsub s, hsub t]
    simp
  rw [hoff, zero_pow hk.ne'] at hpos; simp at hpos

private lemma not_isMarkovGenerator_doubleEndedBDPGenerator_neg :
    ¬ (doubleEndedBDPGenerator 1 1 (fun _ ↦ -1) (fun _ ↦ 1) 1 1).IsMarkovGenerator := by
  intro hQ
  let s1 : DoubleEndedBDPState 1 1 := ⟨-1, ⟨by decide, by decide⟩⟩
  have hne : (default : DoubleEndedBDPState 1 1) ≠ s1 :=
    fun h ↦ by have := congrArg (fun x : DoubleEndedBDPState 1 1 ↦ x.val) h; simp [s1] at this
  have hrate : doubleEndedBDPGenerator 1 1 (fun _ ↦ -1) (fun _ ↦ 1) 1 1 default s1 = -1 :=
    doubleEndedBDPGenerator_down_nonpos (fun _ ↦ -1) (fun _ ↦ 1) 1 1 (by simp) (by simp [s1])
  linarith [hQ.offDiag hne]

/-- Positive non-vacuity and boundary sharpness witnesses for the 1D fast-reset birth–death
specialization. -/
theorem exists_doubleEndedBDP_witnesses :
    (∃ (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ),
      1 ≤ K₀ ∧ 1 ≤ K₁ ∧
      ∑ s : DoubleEndedBDPState K₀ K₁,
        doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s = 1 ∧
      doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ ᵥ*
        doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ = 0 ∧
      (doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁).offDiagPart.IsIrreducible ∧
      (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ s.val < 0),
          doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s * lam₁ 0) +
        (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ 0 < s.val),
          doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ θ₀ θ₁ s * lam₀ 0) = 30 / 37) ∧
    (¬ (doubleEndedBDPGenerator 0 0 (fun _ ↦ 1) (fun _ ↦ 1) 1 1).offDiagPart.IsIrreducible ∧
     ¬ (doubleEndedBDPGenerator 1 1 (fun _ ↦ -1) (fun _ ↦ 1) 1 1).IsMarkovGenerator) :=
  ⟨⟨2, 2, fun _ ↦ 2, fun _ ↦ 1, 1, 1, by decide, by decide,
    doubleEndedBDPMatchRate_two_two_witness⟩,
   ⟨not_isIrreducible_doubleEndedBDPGenerator_zero_zero,
    not_isMarkovGenerator_doubleEndedBDPGenerator_neg⟩⟩

end Witnesses

end ProbabilityTheory
