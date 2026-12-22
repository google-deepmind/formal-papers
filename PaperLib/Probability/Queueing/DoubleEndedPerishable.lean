module

public import PaperLib.Probability.MarkovProcess.Lumpability
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.ReverseDuality

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic

/-!
# Finite-Capacity Double-Ended Perishable Matching Queues with Pairing and Reset Pools

This module formalizes finite-capacity continuous-time double-ended perishable matching queues with
explicit pairing and reset pools:

1. **Finite-capacity double-ended perishable matching queue (`DoubleEndedQueueState`,
   `doubleEndedQueueGenerator`)**: states $(n, m_p, m_0, m_1) \in \mathbb{Z} \times \mathbb{N}^3$
   with $\lvert \min(n, 0)\rvert + m_p + m_0 \le K_0$ and $\max(n, 0) + m_p + m_1 \le K_1$,
   conservative nine-transition generator $Q$ (`isMarkovGenerator_doubleEndedQueueGenerator`),
   off-diagonal irreducibility for $K_0 + K_1 > 0$
   (`isIrreducible_offDiagPart_doubleEndedQueueGenerator`), and existence, uniqueness, strict
   positivity, global balance, and ergodic semigroup convergence
   (`existsUnique_stationary_doubleEndedQueueGenerator`,
   `existsUnique_isCTMCGlobalBalance_doubleEndedQueueGenerator`,
   `pos_of_stationary_doubleEndedQueueGenerator`,
   `tendsto_vecMul_exp_smul_doubleEndedQueueGenerator`,
   `existsUnique_stationary_ergodic_doubleEndedQueueGenerator`).
2. **Non-vacuity and sharpness witnesses (`exists_doubleEndedQueue_witnesses`)**.

## Main declarations

- `ProbabilityTheory.DoubleEndedQueueState`, `ProbabilityTheory.doubleEndedQueueBoxEquiv`,
  `ProbabilityTheory.netQueue`, `ProbabilityTheory.pairingCount`,
  `ProbabilityTheory.resetCount0`, `ProbabilityTheory.resetCount1`,
  `ProbabilityTheory.occ0`, `ProbabilityTheory.occ1`,
  `ProbabilityTheory.doubleEndedQueueOffDiagRate`, `ProbabilityTheory.doubleEndedQueueGenerator`.
- `ProbabilityTheory.isMarkovGenerator_doubleEndedQueueGenerator`,
  `ProbabilityTheory.isIrreducible_offDiagPart_doubleEndedQueueGenerator`,
  `ProbabilityTheory.existsUnique_stationary_doubleEndedQueueGenerator`,
  `ProbabilityTheory.existsUnique_isCTMCGlobalBalance_doubleEndedQueueGenerator`,
  `ProbabilityTheory.pos_of_stationary_doubleEndedQueueGenerator`,
  `ProbabilityTheory.tendsto_vecMul_exp_smul_doubleEndedQueueGenerator`,
  `ProbabilityTheory.existsUnique_stationary_ergodic_doubleEndedQueueGenerator`.
- `ProbabilityTheory.exists_doubleEndedQueue_witnesses`.

## References

* Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, Cory Nunn, *On the Swapping
  Capacity of a Quantum Repeater*, arXiv:2608.11429 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### 1. State space of the finite-capacity double-ended perishable matching queue -/

section QueueStateSpace

private lemma natAbs_min_zero_of_nonpos {n : ℤ} (hn : n ≤ 0) :
    Int.natAbs (min n 0) = Int.natAbs n := by rw [min_eq_left hn]

private lemma natAbs_min_zero_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    Int.natAbs (min n 0) = 0 := by rw [min_eq_right hn, Int.natAbs_zero]

private lemma natAbs_max_zero_of_nonpos {n : ℤ} (hn : n ≤ 0) :
    Int.natAbs (max n 0) = 0 := by rw [max_eq_right hn, Int.natAbs_zero]

private lemma natAbs_max_zero_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    Int.natAbs (max n 0) = Int.natAbs n := by rw [max_eq_left hn]

/-- State space of a finite-capacity double-ended perishable matching queue with capacities
`K₀` and `K₁`. A tuple `(n, mₚ, m₀, m₁)` records net queue imbalance `n : ℤ`, active pairing
count `mₚ`, queue-`0` reset pool count `m₀`, and queue-`1` reset pool count `m₁`. -/
def DoubleEndedQueueState (K₀ K₁ : ℕ) : Type :=
  { s : ℤ × ℕ × ℕ × ℕ //
    Int.natAbs (min s.1 0) + s.2.1 + s.2.2.1 ≤ K₀ ∧
    Int.natAbs (max s.1 0) + s.2.1 + s.2.2.2 ≤ K₁ }

/-- Extensionality for `ProbabilityTheory.DoubleEndedQueueState`. -/
@[ext] theorem DoubleEndedQueueState.ext {K₀ K₁ : ℕ} {s t : DoubleEndedQueueState K₀ K₁}
    (h1 : s.val.1 = t.val.1) (h2 : s.val.2.1 = t.val.2.1)
    (h3 : s.val.2.2.1 = t.val.2.2.1) (h4 : s.val.2.2.2 = t.val.2.2.2) : s = t := by
  rcases s with ⟨⟨a, b, c, d⟩, _⟩; rcases t with ⟨⟨a', b', c', d'⟩, _⟩
  simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

instance (K₀ K₁ : ℕ) : DecidableEq (DoubleEndedQueueState K₀ K₁) :=
  inferInstanceAs (DecidableEq { s : ℤ × ℕ × ℕ × ℕ //
    Int.natAbs (min s.1 0) + s.2.1 + s.2.2.1 ≤ K₀ ∧
    Int.natAbs (max s.1 0) + s.2.1 + s.2.2.2 ≤ K₁ })

/-- Coordinate bounds for any state in `ProbabilityTheory.DoubleEndedQueueState`. -/
theorem queueState_bounds {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    -(K₀ : ℤ) ≤ s.val.1 ∧ s.val.1 ≤ (K₁ : ℤ) ∧
    s.val.2.1 ≤ K₀ ∧ s.val.2.1 ≤ K₁ ∧ s.val.2.2.1 ≤ K₀ ∧ s.val.2.2.2 ≤ K₁ := by
  have h1 := s.property.1; have h2 := s.property.2
  rcases le_total s.val.1 0 with hn | hn
  · rw [natAbs_min_zero_of_nonpos hn] at h1; rw [natAbs_max_zero_of_nonpos hn] at h2; omega
  · rw [natAbs_min_zero_of_nonneg hn] at h1; rw [natAbs_max_zero_of_nonneg hn] at h2; omega

/-- Equivalence between `DoubleEndedQueueState K₀ K₁` and a decidable subtype of the finite box
`Icc (-K₀) K₁ × Fin (K₀ + 1) × Fin (K₀ + 1) × Fin (K₁ + 1)`. -/
def doubleEndedQueueBoxEquiv (K₀ K₁ : ℕ) :
    { x : Finset.Icc (-(K₀ : ℤ)) (K₁ : ℤ) × Fin (K₀ + 1) × Fin (K₀ + 1) × Fin (K₁ + 1) //
      Int.natAbs (min x.1.val 0) + x.2.1.val + x.2.2.1.val ≤ K₀ ∧
      Int.natAbs (max x.1.val 0) + x.2.1.val + x.2.2.2.val ≤ K₁ } ≃
    DoubleEndedQueueState K₀ K₁ where
  toFun x := ⟨(x.val.1.val, x.val.2.1.val, x.val.2.2.1.val, x.val.2.2.2.val), x.property⟩
  invFun s :=
    have hb := queueState_bounds s
    ⟨(⟨s.val.1, Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩⟩, ⟨s.val.2.1, Nat.lt_succ_of_le hb.2.2.1⟩,
      ⟨s.val.2.2.1, Nat.lt_succ_of_le hb.2.2.2.2.1⟩,
      ⟨s.val.2.2.2, Nat.lt_succ_of_le hb.2.2.2.2.2⟩), s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (K₀ K₁ : ℕ) : Fintype (DoubleEndedQueueState K₀ K₁) :=
  Fintype.ofEquiv _ (doubleEndedQueueBoxEquiv K₀ K₁)

instance (K₀ K₁ : ℕ) : Inhabited (DoubleEndedQueueState K₀ K₁) where
  default := ⟨(0, 0, 0, 0), by simp⟩

instance (K₀ K₁ : ℕ) : Nonempty (DoubleEndedQueueState K₀ K₁) := ⟨default⟩

@[simp] private lemma queueState_mk_val {K₀ K₁ : ℕ} (x : ℤ × ℕ × ℕ × ℕ) (h) :
    (⟨x, h⟩ : DoubleEndedQueueState K₀ K₁).val = x := rfl

@[simp] private lemma queueState_default_val {K₀ K₁ : ℕ} :
    (default : DoubleEndedQueueState K₀ K₁).val = (0, 0, 0, 0) := rfl

/-- Net queue imbalance `n : ℤ` (`n < 0` for queue `0`, `n > 0` for queue `1`). -/
def netQueue {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : ℤ := s.val.1

/-- Definitional expansion of `ProbabilityTheory.netQueue`. -/
theorem netQueue_def {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : netQueue s = s.val.1 := rfl

/-- Evaluation of `ProbabilityTheory.netQueue` on a subtype constructor. -/
@[simp, grind =] theorem netQueue_mk {K₀ K₁ : ℕ} (n : ℤ) (mₚ m₀ m₁ : ℕ)
    (h : Int.natAbs (min n 0) + mₚ + m₀ ≤ K₀ ∧ Int.natAbs (max n 0) + mₚ + m₁ ≤ K₁) :
    netQueue (⟨(n, mₚ, m₀, m₁), h⟩ : DoubleEndedQueueState K₀ K₁) = n := rfl

/-- Evaluation of `ProbabilityTheory.netQueue` at `default`. -/
@[simp, grind =] theorem netQueue_default {K₀ K₁ : ℕ} :
    netQueue (default : DoubleEndedQueueState K₀ K₁) = 0 := rfl

/-- Number `mₚ` of matched item pairs undergoing pairing completion. -/
def pairingCount {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : ℕ := s.val.2.1

/-- Definitional expansion of `ProbabilityTheory.pairingCount`. -/
theorem pairingCount_def {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    pairingCount s = s.val.2.1 := rfl

/-- Evaluation of `ProbabilityTheory.pairingCount` on a subtype constructor. -/
@[simp, grind =] theorem pairingCount_mk {K₀ K₁ : ℕ} (n : ℤ) (mₚ m₀ m₁ : ℕ)
    (h : Int.natAbs (min n 0) + mₚ + m₀ ≤ K₀ ∧ Int.natAbs (max n 0) + mₚ + m₁ ≤ K₁) :
    pairingCount (⟨(n, mₚ, m₀, m₁), h⟩ : DoubleEndedQueueState K₀ K₁) = mₚ := rfl

/-- Evaluation of `ProbabilityTheory.pairingCount` at `default`. -/
@[simp, grind =] theorem pairingCount_default {K₀ K₁ : ℕ} :
    pairingCount (default : DoubleEndedQueueState K₀ K₁) = 0 := rfl

/-- Number `m₀` of queue-`0` slots undergoing reset completion. -/
def resetCount0 {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : ℕ := s.val.2.2.1

/-- Definitional expansion of `ProbabilityTheory.resetCount0`. -/
theorem resetCount0_def {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    resetCount0 s = s.val.2.2.1 := rfl

/-- Evaluation of `ProbabilityTheory.resetCount0` on a subtype constructor. -/
@[simp, grind =] theorem resetCount0_mk {K₀ K₁ : ℕ} (n : ℤ) (mₚ m₀ m₁ : ℕ)
    (h : Int.natAbs (min n 0) + mₚ + m₀ ≤ K₀ ∧ Int.natAbs (max n 0) + mₚ + m₁ ≤ K₁) :
    resetCount0 (⟨(n, mₚ, m₀, m₁), h⟩ : DoubleEndedQueueState K₀ K₁) = m₀ := rfl

/-- Evaluation of `ProbabilityTheory.resetCount0` at `default`. -/
@[simp, grind =] theorem resetCount0_default {K₀ K₁ : ℕ} :
    resetCount0 (default : DoubleEndedQueueState K₀ K₁) = 0 := rfl

/-- Number `m₁` of queue-`1` slots undergoing reset completion. -/
def resetCount1 {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : ℕ := s.val.2.2.2

/-- Definitional expansion of `ProbabilityTheory.resetCount1`. -/
theorem resetCount1_def {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    resetCount1 s = s.val.2.2.2 := rfl

/-- Evaluation of `ProbabilityTheory.resetCount1` on a subtype constructor. -/
@[simp, grind =] theorem resetCount1_mk {K₀ K₁ : ℕ} (n : ℤ) (mₚ m₀ m₁ : ℕ)
    (h : Int.natAbs (min n 0) + mₚ + m₀ ≤ K₀ ∧ Int.natAbs (max n 0) + mₚ + m₁ ≤ K₁) :
    resetCount1 (⟨(n, mₚ, m₀, m₁), h⟩ : DoubleEndedQueueState K₀ K₁) = m₁ := rfl

/-- Evaluation of `ProbabilityTheory.resetCount1` at `default`. -/
@[simp, grind =] theorem resetCount1_default {K₀ K₁ : ℕ} :
    resetCount1 (default : DoubleEndedQueueState K₀ K₁) = 0 := rfl

/-- Total queue-`0` occupancy `max 0 (-n) + mₚ + m₀` in `ℕ`. -/
def occ0 {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : ℕ :=
  Int.natAbs (min s.val.1 0) + s.val.2.1 + s.val.2.2.1

/-- Definitional expansion of `ProbabilityTheory.occ0`. -/
theorem occ0_def {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    occ0 s = Int.natAbs (min s.val.1 0) + s.val.2.1 + s.val.2.2.1 := rfl

/-- Evaluation of `ProbabilityTheory.occ0` on a subtype constructor. -/
@[simp, grind =] theorem occ0_mk {K₀ K₁ : ℕ} (n : ℤ) (mₚ m₀ m₁ : ℕ)
    (h : Int.natAbs (min n 0) + mₚ + m₀ ≤ K₀ ∧ Int.natAbs (max n 0) + mₚ + m₁ ≤ K₁) :
    occ0 (⟨(n, mₚ, m₀, m₁), h⟩ : DoubleEndedQueueState K₀ K₁) =
      Int.natAbs (min n 0) + mₚ + m₀ := rfl

/-- Evaluation of `ProbabilityTheory.occ0` at `default`. -/
@[simp, grind =] theorem occ0_default {K₀ K₁ : ℕ} :
    occ0 (default : DoubleEndedQueueState K₀ K₁) = 0 := rfl

/-- Queue-`0` occupancy never exceeds capacity `K₀`. -/
theorem occ0_le {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : occ0 s ≤ K₀ := s.property.1

/-- Integer identity `(occ0 s : ℤ) = max 0 (-netQueue s) + pairingCount s + resetCount0 s`. -/
theorem occ0_eq_max {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    (occ0 s : ℤ) = max 0 (-netQueue s) + pairingCount s + resetCount0 s := by
  rw [occ0_def, netQueue_def, pairingCount_def, resetCount0_def]
  rcases le_total s.val.1 0 with hn | hn
  · rw [natAbs_min_zero_of_nonpos hn]; omega
  · rw [natAbs_min_zero_of_nonneg hn]; omega

/-- Total queue-`1` occupancy `max 0 n + mₚ + m₁` in `ℕ`. -/
def occ1 {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : ℕ :=
  Int.natAbs (max s.val.1 0) + s.val.2.1 + s.val.2.2.2

/-- Definitional expansion of `ProbabilityTheory.occ1`. -/
theorem occ1_def {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    occ1 s = Int.natAbs (max s.val.1 0) + s.val.2.1 + s.val.2.2.2 := rfl

/-- Evaluation of `ProbabilityTheory.occ1` on a subtype constructor. -/
@[simp, grind =] theorem occ1_mk {K₀ K₁ : ℕ} (n : ℤ) (mₚ m₀ m₁ : ℕ)
    (h : Int.natAbs (min n 0) + mₚ + m₀ ≤ K₀ ∧ Int.natAbs (max n 0) + mₚ + m₁ ≤ K₁) :
    occ1 (⟨(n, mₚ, m₀, m₁), h⟩ : DoubleEndedQueueState K₀ K₁) =
      Int.natAbs (max n 0) + mₚ + m₁ := rfl

/-- Evaluation of `ProbabilityTheory.occ1` at `default`. -/
@[simp, grind =] theorem occ1_default {K₀ K₁ : ℕ} :
    occ1 (default : DoubleEndedQueueState K₀ K₁) = 0 := rfl

/-- Queue-`1` occupancy never exceeds capacity `K₁`. -/
theorem occ1_le {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : occ1 s ≤ K₁ := s.property.2

/-- Integer identity `(occ1 s : ℤ) = max 0 (netQueue s) + pairingCount s + resetCount1 s`. -/
theorem occ1_eq_max {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    (occ1 s : ℤ) = max 0 (netQueue s) + pairingCount s + resetCount1 s := by
  rw [occ1_def, netQueue_def, pairingCount_def, resetCount1_def]
  rcases le_total s.val.1 0 with hn | hn
  · rw [natAbs_max_zero_of_nonpos hn]; omega
  · rw [natAbs_max_zero_of_nonneg hn]; omega

/-- When `K₀ = 0` and `K₁ = 0`, `DoubleEndedQueueState 0 0` is a singleton. -/
theorem subsingleton_doubleEndedQueueState_zero_zero :
    Subsingleton (DoubleEndedQueueState 0 0) :=
  ⟨fun s t ↦ by
    have hs1 := s.property.1; have hs2 := s.property.2; have ht1 := t.property.1; have ht2 :=
        t.property.2
    exact DoubleEndedQueueState.ext (by omega) (by omega) (by omega) (by omega)⟩

end QueueStateSpace

/-! ### 2. Nine-transition CTMC generator, irreducibility, and ergodicity -/

section QueueGenerator

/-- Off-diagonal transition rate kernel of the nine-transition double-ended perishable matching
queue CTMC on `DoubleEndedQueueState K₀ K₁`. -/
def doubleEndedQueueOffDiagRate (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    (s t : DoubleEndedQueueState K₀ K₁) : ℝ :=
  (if s.val.1 ≤ 0 ∧ occ0 s < K₀ ∧ t.val = (s.val.1 - 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2)
    then lam₀ (occ0 s) else 0) +
  (if 0 < s.val.1 ∧ occ0 s < K₀ ∧ t.val = (s.val.1 - 1, s.val.2.1 + 1, s.val.2.2.1, s.val.2.2.2)
    then lam₀ (occ0 s) else 0) +
  (if 0 ≤ s.val.1 ∧ occ1 s < K₁ ∧ t.val = (s.val.1 + 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2)
    then lam₁ (occ1 s) else 0) +
  (if s.val.1 < 0 ∧ occ1 s < K₁ ∧ t.val = (s.val.1 + 1, s.val.2.1 + 1, s.val.2.2.1, s.val.2.2.2)
    then lam₁ (occ1 s) else 0) +
  (if s.val.1 < 0 ∧ t.val = (s.val.1 + 1, s.val.2.1, s.val.2.2.1 + 1, s.val.2.2.2)
    then (Int.natAbs s.val.1 : ℝ) * θ₀ else 0) +
  (if 0 < s.val.1 ∧ t.val = (s.val.1 - 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2 + 1)
    then (s.val.1 : ℝ) * θ₁ else 0) +
  (if 0 < s.val.2.2.1 ∧ t.val = (s.val.1, s.val.2.1, s.val.2.2.1 - 1, s.val.2.2.2)
    then (s.val.2.2.1 : ℝ) * μ₀ else 0) +
  (if 0 < s.val.2.2.2 ∧ t.val = (s.val.1, s.val.2.1, s.val.2.2.1, s.val.2.2.2 - 1)
    then (s.val.2.2.2 : ℝ) * μ₁ else 0) +
  (if 0 < s.val.2.1 ∧ t.val = (s.val.1, s.val.2.1 - 1, s.val.2.2.1 + 1, s.val.2.2.2 + 1)
    then (s.val.2.1 : ℝ) * μₚ else 0)

/-- Definitional expansion of `ProbabilityTheory.doubleEndedQueueOffDiagRate`. -/
theorem doubleEndedQueueOffDiagRate_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    (s t : DoubleEndedQueueState K₀ K₁) :
    doubleEndedQueueOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t =
      (if s.val.1 ≤ 0 ∧ occ0 s < K₀ ∧ t.val = (s.val.1 - 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2)
        then lam₀ (occ0 s) else 0) +
      (if 0 < s.val.1 ∧ occ0 s < K₀ ∧ t.val = (s.val.1 - 1, s.val.2.1 + 1, s.val.2.2.1, s.val.2.2.2)
        then lam₀ (occ0 s) else 0) +
      (if 0 ≤ s.val.1 ∧ occ1 s < K₁ ∧ t.val = (s.val.1 + 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2)
        then lam₁ (occ1 s) else 0) +
      (if s.val.1 < 0 ∧ occ1 s < K₁ ∧ t.val = (s.val.1 + 1, s.val.2.1 + 1, s.val.2.2.1, s.val.2.2.2)
        then lam₁ (occ1 s) else 0) +
      (if s.val.1 < 0 ∧ t.val = (s.val.1 + 1, s.val.2.1, s.val.2.2.1 + 1, s.val.2.2.2)
        then (Int.natAbs s.val.1 : ℝ) * θ₀ else 0) +
      (if 0 < s.val.1 ∧ t.val = (s.val.1 - 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2 + 1)
        then (s.val.1 : ℝ) * θ₁ else 0) +
      (if 0 < s.val.2.2.1 ∧ t.val = (s.val.1, s.val.2.1, s.val.2.2.1 - 1, s.val.2.2.2)
        then (s.val.2.2.1 : ℝ) * μ₀ else 0) +
      (if 0 < s.val.2.2.2 ∧ t.val = (s.val.1, s.val.2.1, s.val.2.2.1, s.val.2.2.2 - 1)
        then (s.val.2.2.2 : ℝ) * μ₁ else 0) +
      (if 0 < s.val.2.1 ∧ t.val = (s.val.1, s.val.2.1 - 1, s.val.2.2.1 + 1, s.val.2.2.2 + 1)
        then (s.val.2.1 : ℝ) * μₚ else 0) := rfl

/-- Continuous-time Markov generator matrix of the finite-capacity double-ended perishable matching
queue with pairing and reset pools. -/
def doubleEndedQueueGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) :
    Matrix (DoubleEndedQueueState K₀ K₁) (DoubleEndedQueueState K₀ K₁) ℝ :=
  stdRateMatrix (doubleEndedQueueOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ)

/-- Definitional expansion of `ProbabilityTheory.doubleEndedQueueGenerator`. -/
theorem doubleEndedQueueGenerator_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ =
      stdRateMatrix (doubleEndedQueueOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ) := rfl

/-- Off-diagonal evaluation of `ProbabilityTheory.doubleEndedQueueGenerator`. -/
theorem doubleEndedQueueGenerator_apply_of_ne (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hst : s ≠ t) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t =
      doubleEndedQueueOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t :=
  stdRateMatrix_of_ne _ hst

/-- Diagonal evaluation of `ProbabilityTheory.doubleEndedQueueGenerator`. -/
theorem doubleEndedQueueGenerator_apply_diag (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) (s : DoubleEndedQueueState K₀ K₁) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s s =
      -∑ t ∈ Finset.univ.erase s,
        doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t := by
  rw [doubleEndedQueueGenerator_def, stdRateMatrix_diag]; congr 1
  exact Finset.sum_congr rfl fun t ht ↦
    (doubleEndedQueueGenerator_apply_of_ne K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
      (Finset.ne_of_mem_erase ht).symm).symm

/-- Every row of `ProbabilityTheory.doubleEndedQueueGenerator` sums to `0`. -/
theorem sum_doubleEndedQueueGenerator_row (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) (s : DoubleEndedQueueState K₀ K₁) :
    ∑ t : DoubleEndedQueueState K₀ K₁,
      doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = 0 :=
  sum_stdRateMatrix_row _ s

private lemma queueGenerator_eq_of_offDiag_single {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hne : s ≠ t) {r : ℝ}
    (hr : doubleEndedQueueOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = r) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = r := by
  rw [doubleEndedQueueGenerator_apply_of_ne _ _ _ _ _ _ _ _ _ hne, hr]

/-- Transition 1 rate: queue-`0` arrival without match when `n ≤ 0` and `occ0 s < K₀`. -/
theorem doubleEndedQueueGenerator_arr0_noMatch {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hn : s.val.1 ≤ 0)
    (hocc : occ0 s < K₀) (ht : t.val = (s.val.1 - 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = lam₀ (occ0 s) :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hn, hocc, show ¬ (0 < s.val.1) by omega, show s.val.1 - 1 ≠ s.val.1 + 1 by omega])

/-- Transition 2 rate: queue-`0` arrival with match when `0 < n` and `occ0 s < K₀`. -/
theorem doubleEndedQueueGenerator_arr0_match {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hn : 0 < s.val.1)
    (hocc : occ0 s < K₀) (ht : t.val = (s.val.1 - 1, s.val.2.1 + 1, s.val.2.2.1, s.val.2.2.2)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = lam₀ (occ0 s) :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hn, hocc, show ¬ (s.val.1 ≤ 0) by omega, show s.val.1 - 1 ≠ s.val.1 + 1 by omega])

/-- Transition 3 rate: queue-`1` arrival without match when `0 ≤ n` and `occ1 s < K₁`. -/
theorem doubleEndedQueueGenerator_arr1_noMatch {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hn : 0 ≤ s.val.1)
    (hocc : occ1 s < K₁) (ht : t.val = (s.val.1 + 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = lam₁ (occ1 s) :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hn, hocc, show ¬ (s.val.1 < 0) by omega, show s.val.1 + 1 ≠ s.val.1 - 1 by omega])

/-- Transition 4 rate: queue-`1` arrival with match when `n < 0` and `occ1 s < K₁`. -/
theorem doubleEndedQueueGenerator_arr1_match {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hn : s.val.1 < 0)
    (hocc : occ1 s < K₁) (ht : t.val = (s.val.1 + 1, s.val.2.1 + 1, s.val.2.2.1, s.val.2.2.2)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = lam₁ (occ1 s) :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hn, hocc, show ¬ (0 ≤ s.val.1) by omega, show s.val.1 + 1 ≠ s.val.1 - 1 by omega])

/-- Transition 5 rate: queue-`0` item expiration when `n < 0`. -/
theorem doubleEndedQueueGenerator_exp0 {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hn : s.val.1 < 0)
    (ht : t.val = (s.val.1 + 1, s.val.2.1, s.val.2.2.1 + 1, s.val.2.2.2)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t =
      (Int.natAbs s.val.1 : ℝ) * θ₀ :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hn, show ¬ (0 ≤ s.val.1) by omega, show s.val.1 + 1 ≠ s.val.1 - 1 by omega])

/-- Transition 6 rate: queue-`1` item expiration when `0 < n`. -/
theorem doubleEndedQueueGenerator_exp1 {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hn : 0 < s.val.1)
    (ht : t.val = (s.val.1 - 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2 + 1)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = (s.val.1 : ℝ) * θ₁ :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hn, show ¬ (s.val.1 ≤ 0) by omega, show s.val.1 - 1 ≠ s.val.1 + 1 by omega])

/-- Transition 7 rate: queue-`0` reset completion when `0 < m₀`. -/
theorem doubleEndedQueueGenerator_reset0 {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hm : 0 < s.val.2.2.1)
    (ht : t.val = (s.val.1, s.val.2.1, s.val.2.2.1 - 1, s.val.2.2.2)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = (s.val.2.2.1 : ℝ) * μ₀ :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hm, show s.val.1 ≠ s.val.1 - 1 by omega, show s.val.1 ≠ s.val.1 + 1 by omega,
        show s.val.2.2.1 - 1 ≠ s.val.2.2.1 by omega, show s.val.2.2.1 - 1 ≠ s.val.2.2.1 +
            1 by omega])

/-- Transition 8 rate: queue-`1` reset completion when `0 < m₁`. -/
theorem doubleEndedQueueGenerator_reset1 {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hm : 0 < s.val.2.2.2)
    (ht : t.val = (s.val.1, s.val.2.1, s.val.2.2.1, s.val.2.2.2 - 1)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = (s.val.2.2.2 : ℝ) * μ₁ :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hm, show s.val.1 ≠ s.val.1 - 1 by omega, show s.val.1 ≠ s.val.1 + 1 by omega,
        show s.val.2.2.2 - 1 ≠ s.val.2.2.2 by omega, show s.val.2.2.2 - 1 ≠ s.val.2.2.2 +
            1 by omega])

/-- Transition 9 rate: pairing completion when `0 < mₚ`. -/
theorem doubleEndedQueueGenerator_pair {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) {s t : DoubleEndedQueueState K₀ K₁} (hm : 0 < s.val.2.1)
    (ht : t.val = (s.val.1, s.val.2.1 - 1, s.val.2.2.1 + 1, s.val.2.2.2 + 1)) :
    doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t = (s.val.2.1 : ℝ) * μₚ :=
  queueGenerator_eq_of_offDiag_single _ _ _ _ _ _ _
    (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega) (by
      rw [doubleEndedQueueOffDiagRate_def, ht]
      simp [hm, show s.val.1 ≠ s.val.1 - 1 by omega, show s.val.1 ≠ s.val.1 + 1 by omega,
        show s.val.2.1 - 1 ≠ s.val.2.1 by omega])

/-- The nine-transition generator `doubleEndedQueueGenerator` is a conservative Markov generator
whenever all active arrival, expiration, reset, and pairing rates are nonnegative. -/
theorem isMarkovGenerator_doubleEndedQueueGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁) (hμₚ : 0 ≤ μₚ) :
    (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).IsMarkovGenerator := by
  rw [doubleEndedQueueGenerator_def, isMarkovGenerator_stdRateMatrix_iff, isNonnegOffDiag_iff]
  intro s t _; rw [doubleEndedQueueOffDiagRate_def]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · split_ifs with h
    · exact hlam₀ _ h.2.1
    · exact le_rfl
  · split_ifs with h
    · exact hlam₀ _ h.2.1
    · exact le_rfl
  · split_ifs with h
    · exact hlam₁ _ h.2.1
    · exact le_rfl
  · split_ifs with h
    · exact hlam₁ _ h.2.1
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) hθ₀
    · exact le_rfl
  · split_ifs with h
    · exact mul_nonneg (Int.cast_nonneg h.1.le) hθ₁
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) hμ₀
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) hμ₁
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) hμₚ
    · exact le_rfl

private def HasPathZero {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (s t : S) : Prop := s = t ∨ Matrix.HasAccess A s t

private lemma hasPathZero_refl {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (s : S) : HasPathZero A s s := Or.inl rfl

private lemma hasPathZero_of_pos {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} {s t : S} (h : 0 < A s t) : HasPathZero A s t :=
  Or.inr (Matrix.hasAccess_of_pos h)

private lemma hasPathZero_trans {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) {s u t : S}
    (h1 : HasPathZero A s u) (h2 : HasPathZero A u t) : HasPathZero A s t := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (h1.trans hA h2)

private lemma hasPathZero_trans_hasAccess {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) {s u t : S}
    (h1 : HasPathZero A s u) (h2 : Matrix.HasAccess A u t) : Matrix.HasAccess A s t := by
  rcases h1 with rfl | h1
  · exact h2
  · exact h1.trans hA h2

private lemma hasAccess_trans_hasPathZero {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) {s u t : S}
    (h1 : Matrix.HasAccess A s u) (h2 : HasPathZero A u t) : Matrix.HasAccess A s t := by
  rcases h2 with rfl | h2
  · exact h1
  · exact h1.trans hA h2

private lemma offDiagPart_pos_of_ne {S : Type*} [DecidableEq S] {Q : Matrix S S ℝ}
    {s t : S} (hst : s ≠ t) (h : 0 < Q s t) : 0 < Q.offDiagPart s t := by
  rwa [Matrix.offDiagPart_apply_of_ne Q hst]

private lemma nat_chain {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (N : ℕ) (f : ∀ k ≤ N, S)
    (hstep : ∀ (k : ℕ) (hk : k < N), 0 < A (f k (by omega)) (f (k + 1) hk)) :
    ∀ (k : ℕ) (hk : k ≤ N), HasPathZero A (f 0 (Nat.zero_le N)) (f k hk) := by
  intro k hk; induction k with
  | zero => exact hasPathZero_refl A (f 0 (Nat.zero_le N))
  | succ k ih =>
    exact hasPathZero_trans hA (ih (by omega)) (hasPathZero_of_pos (hstep k (by omega)))

private lemma nat_access_chain {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (N : ℕ) (f : ∀ k ≤ N, S)
    (hstep : ∀ (k : ℕ) (hk : k < N), Matrix.HasAccess A (f k (by omega)) (f (k + 1) hk)) :
    ∀ (k : ℕ) (hk : k ≤ N), HasPathZero A (f 0 (Nat.zero_le N)) (f k hk) := by
  intro k hk; induction k with
  | zero => exact hasPathZero_refl A (f 0 (Nat.zero_le N))
  | succ k ih =>
    exact hasPathZero_trans hA (ih (by omega)) (Or.inr (hstep k (by omega)))

private def mkQState {K₀ K₁ : ℕ} (n : ℤ) (mₚ m₀ m₁ : ℕ)
    (h0 : Int.natAbs (min n 0) + mₚ + m₀ ≤ K₀)
    (h1 : Int.natAbs (max n 0) + mₚ + m₁ ≤ K₁) : DoubleEndedQueueState K₀ K₁ :=
  ⟨(n, mₚ, m₀, m₁), ⟨h0, h1⟩⟩

private lemma mkQState_val {K₀ K₁ : ℕ} (n : ℤ) (mₚ m₀ m₁ : ℕ) (h0 h1) :
    (mkQState (K₀ := K₀) (K₁ := K₁) n mₚ m₀ m₁ h0 h1).val = (n, mₚ, m₀, m₁) := rfl

private lemma queue_arr0_noMatch_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    {s t : DoubleEndedQueueState K₀ K₁} (hn : s.val.1 ≤ 0) (hocc : occ0 s < K₀)
    (ht : t.val = (s.val.1 - 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2)) (hpos : 0 < lam₀ (occ0 s)) :
    0 < (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart s t :=
  offDiagPart_pos_of_ne (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega)
    (by rw [doubleEndedQueueGenerator_arr0_noMatch lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ hn hocc ht]; exact hpos)

private lemma queue_arr1_noMatch_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    {s t : DoubleEndedQueueState K₀ K₁} (hn : 0 ≤ s.val.1) (hocc : occ1 s < K₁)
    (ht : t.val = (s.val.1 + 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2)) (hpos : 0 < lam₁ (occ1 s)) :
    0 < (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart s t :=
  offDiagPart_pos_of_ne (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega)
    (by rw [doubleEndedQueueGenerator_arr1_noMatch lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ hn hocc ht]; exact hpos)

private lemma queue_arr1_match_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    {s t : DoubleEndedQueueState K₀ K₁} (hn : s.val.1 < 0) (hocc : occ1 s < K₁)
    (ht : t.val = (s.val.1 + 1, s.val.2.1 +
        1, s.val.2.2.1, s.val.2.2.2)) (hpos : 0 < lam₁ (occ1 s)) :
    0 < (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart s t :=
  offDiagPart_pos_of_ne (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega)
    (by rw [doubleEndedQueueGenerator_arr1_match lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ hn hocc ht]; exact hpos)

private lemma queue_exp0_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    {s t : DoubleEndedQueueState K₀ K₁} (hn : s.val.1 < 0)
    (ht : t.val = (s.val.1 + 1, s.val.2.1, s.val.2.2.1 + 1, s.val.2.2.2)) (hθ₀ : 0 < θ₀) :
    0 < (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart s t :=
  offDiagPart_pos_of_ne (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega)
    (by rw [doubleEndedQueueGenerator_exp0 lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ hn ht]
        exact mul_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hn.ne)) hθ₀)

private lemma queue_exp1_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    {s t : DoubleEndedQueueState K₀ K₁} (hn : 0 < s.val.1)
    (ht : t.val = (s.val.1 - 1, s.val.2.1, s.val.2.2.1, s.val.2.2.2 + 1)) (hθ₁ : 0 < θ₁) :
    0 < (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart s t :=
  offDiagPart_pos_of_ne (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega)
    (by rw [doubleEndedQueueGenerator_exp1 lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ hn ht]
        exact mul_pos (Int.cast_pos.mpr hn) hθ₁)

private lemma queue_reset0_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    {s t : DoubleEndedQueueState K₀ K₁} (hm : 0 < s.val.2.2.1)
    (ht : t.val = (s.val.1, s.val.2.1, s.val.2.2.1 - 1, s.val.2.2.2)) (hμ₀ : 0 < μ₀) :
    0 < (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart s t :=
  offDiagPart_pos_of_ne (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega)
    (by rw [doubleEndedQueueGenerator_reset0 lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ hm ht]
        exact mul_pos (Nat.cast_pos.mpr hm) hμ₀)

private lemma queue_reset1_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    {s t : DoubleEndedQueueState K₀ K₁} (hm : 0 < s.val.2.2.2)
    (ht : t.val = (s.val.1, s.val.2.1, s.val.2.2.1, s.val.2.2.2 - 1)) (hμ₁ : 0 < μ₁) :
    0 < (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart s t :=
  offDiagPart_pos_of_ne (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega)
    (by rw [doubleEndedQueueGenerator_reset1 lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ hm ht]
        exact mul_pos (Nat.cast_pos.mpr hm) hμ₁)

private lemma queue_pair_pos {K₀ K₁ : ℕ} (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    {s t : DoubleEndedQueueState K₀ K₁} (hm : 0 < s.val.2.1)
    (ht : t.val = (s.val.1, s.val.2.1 - 1, s.val.2.2.1 + 1, s.val.2.2.2 + 1)) (hμₚ : 0 < μₚ) :
    0 < (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart s t :=
  offDiagPart_pos_of_ne (fun h ↦ by subst h; simp only [Prod.ext_iff] at ht; omega)
    (by rw [doubleEndedQueueGenerator_pair lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ hm ht]
        exact mul_pos (Nat.cast_pos.mpr hm) hμₚ)

private def queueDrainPotential {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) : ℕ :=
  3 * s.val.2.1 + 2 * Int.natAbs s.val.1 + s.val.2.2.1 + s.val.2.2.2

private lemma queueHasPathZero_to_default {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {θ₀ θ₁ μ₀ μ₁ μₚ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hμₚ : 0 < μₚ)
    (hA : ∀ i j, 0 ≤ (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart i j) :
    ∀ s : DoubleEndedQueueState K₀ K₁,
      HasPathZero (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart
        s default := by
  let A := (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart
  have hstep : ∀ (w : ℕ) (s : DoubleEndedQueueState K₀ K₁),
      queueDrainPotential s ≤ w → HasPathZero A s default := by
    intro w; induction w with
    | zero =>
      intro s hw
      have h0 : s = default := DoubleEndedQueueState.ext
        (by dsimp [queueDrainPotential, default] at hw ⊢; omega)
        (by dsimp [queueDrainPotential, default] at hw ⊢; omega)
        (by dsimp [queueDrainPotential, default] at hw ⊢; omega)
        (by dsimp [queueDrainPotential, default] at hw ⊢; omega)
      exact h0 ▸ hasPathZero_refl A default
    | succ w ih =>
      intro s hw; rcases s with ⟨⟨n, mₚ, m₀, m₁⟩, hs⟩
      obtain ⟨hs0, hs1⟩ := hs
      dsimp only at hs0 hs1
      by_cases hmₚ : 0 < mₚ
      · let t : DoubleEndedQueueState K₀ K₁ :=
          mkQState n (mₚ - 1) (m₀ + 1) (m₁ + 1) (by omega) (by omega)
        exact hasPathZero_trans hA
          (hasPathZero_of_pos (queue_pair_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ (t := t) hmₚ rfl hμₚ))
          (ih t (by dsimp [queueDrainPotential, t, mkQState] at hw ⊢; omega))
      · have hmₚ0 : mₚ = 0 := by omega
        subst hmₚ0
        by_cases hn_neg : n < 0
        · let t : DoubleEndedQueueState K₀ K₁ :=
            mkQState (n + 1) 0 (m₀ + 1) m₁
              (by rw [natAbs_min_zero_of_nonpos (by omega)]
                  rw [natAbs_min_zero_of_nonpos hn_neg.le] at hs0; omega)
              (by rw [natAbs_max_zero_of_nonpos (by omega)]
                  rw [natAbs_max_zero_of_nonpos hn_neg.le] at hs1; omega)
          exact hasPathZero_trans hA
            (hasPathZero_of_pos (queue_exp0_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ (t := t) hn_neg rfl hθ₀))
            (ih t (by dsimp [queueDrainPotential, t, mkQState] at hw ⊢; omega))
        · by_cases hn_pos : 0 < n
          · let t : DoubleEndedQueueState K₀ K₁ :=
              mkQState (n - 1) 0 m₀ (m₁ + 1)
                (by rw [natAbs_min_zero_of_nonneg (by omega)]
                    rw [natAbs_min_zero_of_nonneg hn_pos.le] at hs0; omega)
                (by rw [natAbs_max_zero_of_nonneg (by omega)]
                    rw [natAbs_max_zero_of_nonneg hn_pos.le] at hs1; omega)
            exact hasPathZero_trans hA
              (hasPathZero_of_pos (queue_exp1_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ (t := t) hn_pos rfl hθ₁))
              (ih t (by dsimp [queueDrainPotential, t, mkQState] at hw ⊢; omega))
          · have hn0 : n = 0 := by omega
            subst hn0
            by_cases hm₀ : 0 < m₀
            · let t : DoubleEndedQueueState K₀ K₁ :=
                mkQState 0 0 (m₀ - 1) m₁ (by simp at hs0; simp; omega) (by simp at hs1; simp; omega)
              exact hasPathZero_trans hA
                (hasPathZero_of_pos
                  (queue_reset0_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ (t := t) hm₀ rfl hμ₀))
                (ih t (by dsimp [queueDrainPotential, t, mkQState] at hw ⊢; omega))
            · have hm₀0 : m₀ = 0 := by omega
              subst hm₀0
              by_cases hm₁ : 0 < m₁
              · let t : DoubleEndedQueueState K₀ K₁ :=
                  mkQState 0 0 0 (m₁ - 1) (by simp) (by simp at hs1; simp; omega)
                exact hasPathZero_trans hA
                  (hasPathZero_of_pos
                    (queue_reset1_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ (t := t) hm₁ rfl hμ₁))
                  (ih t (by dsimp [queueDrainPotential, t, mkQState] at hw ⊢; omega))
              · have hm₁0 : m₁ = 0 := by omega
                subst hm₁0
                have h0 : (⟨(0, 0, 0, 0), ⟨hs0, hs1⟩⟩ : DoubleEndedQueueState K₀ K₁) =
                    (default : DoubleEndedQueueState K₀ K₁) :=
                  DoubleEndedQueueState.ext rfl rfl rfl rfl
                exact h0 ▸ hasPathZero_refl A (default : DoubleEndedQueueState K₀ K₁)
  exact fun s ↦ hstep (queueDrainPotential s) s le_rfl

private lemma queueHasPathZero_from_default {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {θ₀ θ₁ μ₀ μ₁ μₚ : ℝ} (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (hA : ∀ i j, 0 ≤ (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart i j) :
    ∀ s : DoubleEndedQueueState K₀ K₁,
      HasPathZero (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart
        default s := by
  let A := (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart
  have hpair : ∀ k (hk0 : k ≤ K₀) (hk1 : k ≤ K₁),
      HasPathZero A default (mkQState 0 k 0 0 (by simp; omega) (by simp; omega)) := fun k hk0 hk1 ↦
    nat_access_chain A hA (min K₀ K₁)
      (fun j hj ↦ mkQState 0 j 0 0 (by simp; omega) (by simp; omega))
      (fun j hj ↦ by
        let s0 : DoubleEndedQueueState K₀ K₁ := mkQState 0 j 0 0 (by simp; omega) (by simp; omega)
        let s1 : DoubleEndedQueueState K₀ K₁ :=
          mkQState (-1) j 0 0 (by simp; omega) (by simp; omega)
        let s2 : DoubleEndedQueueState K₀ K₁ :=
          mkQState 0 (j + 1) 0 0 (by simp; omega) (by simp; omega)
        have hocc0 : occ0 s0 = j := by simp [s0, mkQState]
        have hocc1 : occ1 s1 = j := by simp [s1, mkQState]
        have h01 : 0 < A s0 s1 := queue_arr0_noMatch_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (by simp [s0, mkQState]) (by rw [hocc0]; omega) (by simp [s0, s1, mkQState])
          (by rw [hocc0]; exact hlam₀ j (by omega))
        have h12 : 0 < A s1 s2 := queue_arr1_match_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (by simp [s1, mkQState]) (by rw [hocc1]; omega) (by simp [s1, s2, mkQState])
          (by rw [hocc1]; exact hlam₁ j (by omega))
        exact (Matrix.hasAccess_of_pos h01).trans hA (Matrix.hasAccess_of_pos h12))
      k (le_min hk0 hk1)
  have hr0 : ∀ mₚ j (hj0 : mₚ + j ≤ K₀) (hm1 : mₚ ≤ K₁),
      HasPathZero A (mkQState 0 mₚ 0 0 (by simp; omega) (by simp; omega))
        (mkQState 0 mₚ j 0 (by simp; omega) (by simp; omega)) := fun mₚ j hj0 hm1 ↦
    nat_access_chain A hA (K₀ - mₚ)
      (fun l hl ↦ mkQState 0 mₚ l 0 (by simp; omega) (by simp; omega))
      (fun l hl ↦ by
        let s0 : DoubleEndedQueueState K₀ K₁ :=
          mkQState 0 mₚ l 0 (by simp; omega) (by simp; omega)
        let s1 : DoubleEndedQueueState K₀ K₁ :=
          mkQState (-1) mₚ l 0 (by simp; omega) (by simp; omega)
        let s2 : DoubleEndedQueueState K₀ K₁ :=
          mkQState 0 mₚ (l + 1) 0 (by simp; omega) (by simp; omega)
        have hocc0 : occ0 s0 = mₚ + l := by simp [s0, mkQState]
        have h01 : 0 < A s0 s1 := queue_arr0_noMatch_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (by simp [s0, mkQState]) (by rw [hocc0]; omega) (by simp [s0, s1, mkQState])
          (by rw [hocc0]; exact hlam₀ (mₚ + l) (by omega))
        have h12 : 0 < A s1 s2 := queue_exp0_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (by simp [s1, mkQState]) (by simp [s1, s2, mkQState]) hθ₀
        exact (Matrix.hasAccess_of_pos h01).trans hA (Matrix.hasAccess_of_pos h12))
      j (by omega)
  have hr1 : ∀ mₚ m₀ l (hm0 : mₚ + m₀ ≤ K₀) (hl1 : mₚ + l ≤ K₁),
      HasPathZero A (mkQState 0 mₚ m₀ 0 (by simp; omega) (by simp; omega))
        (mkQState 0 mₚ m₀ l (by simp; omega) (by simp; omega)) := fun mₚ m₀ l hm0 hl1 ↦
    nat_access_chain A hA (K₁ - mₚ)
      (fun r hr ↦ mkQState 0 mₚ m₀ r (by simp; omega) (by simp; omega))
      (fun r hr ↦ by
        let s0 : DoubleEndedQueueState K₀ K₁ :=
          mkQState 0 mₚ m₀ r (by simp; omega) (by simp; omega)
        let s1 : DoubleEndedQueueState K₀ K₁ :=
          mkQState 1 mₚ m₀ r (by simp; omega) (by simp; omega)
        let s2 : DoubleEndedQueueState K₀ K₁ :=
          mkQState 0 mₚ m₀ (r + 1) (by simp; omega) (by simp; omega)
        have hocc1 : occ1 s0 = mₚ + r := by simp [s0, mkQState]
        have h01 : 0 < A s0 s1 := queue_arr1_noMatch_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (by simp [s0, mkQState]) (by rw [hocc1]; omega) (by simp [s0, s1, mkQState])
          (by rw [hocc1]; exact hlam₁ (mₚ + r) (by omega))
        have h12 : 0 < A s1 s2 := queue_exp1_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (by simp [s1, mkQState]) (by simp [s1, s2, mkQState]) hθ₁
        exact (Matrix.hasAccess_of_pos h01).trans hA (Matrix.hasAccess_of_pos h12))
      l (by omega)
  have hneg : ∀ k mₚ m₀ m₁ (hk0 : k + mₚ + m₀ ≤ K₀) (hm1 : mₚ + m₁ ≤ K₁),
      HasPathZero A (mkQState 0 mₚ m₀ m₁ (by simp; omega) (by simp; omega))
        (mkQState (-(k : ℤ)) mₚ m₀ m₁
          (by rw [natAbs_min_zero_of_nonpos (by omega)]; simp; omega)
          (by rw [natAbs_max_zero_of_nonpos (by omega)]; simp; omega)) := fun k mₚ m₀ m₁ hk0 hm1 ↦
    nat_chain A hA (K₀ - mₚ - m₀)
      (fun r hr ↦ mkQState (-(r : ℤ)) mₚ m₀ m₁
        (by rw [natAbs_min_zero_of_nonpos (by omega)]; simp; omega)
        (by rw [natAbs_max_zero_of_nonpos (by omega)]; simp; omega))
      (fun r hr ↦ by
        let s0 : DoubleEndedQueueState K₀ K₁ := mkQState (-(r : ℤ)) mₚ m₀ m₁
          (by rw [natAbs_min_zero_of_nonpos (by omega)]; simp; omega)
          (by rw [natAbs_max_zero_of_nonpos (by omega)]; simp; omega)
        let s1 : DoubleEndedQueueState K₀ K₁ := mkQState (-((r + 1 : ℕ) : ℤ)) mₚ m₀ m₁
          (by rw [natAbs_min_zero_of_nonpos (by omega)]; simp; omega)
          (by rw [natAbs_max_zero_of_nonpos (by omega)]; simp; omega)
        have hocc0 : occ0 s0 = r + mₚ + m₀ := by
          simp [s0, mkQState]
        exact queue_arr0_noMatch_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (by simp [mkQState]) (by rw [hocc0]; omega)
          (by simp [mkQState]; omega)
          (by rw [hocc0]; exact hlam₀ (r + mₚ + m₀) (by omega)))
      k (by omega)
  have hpos_br : ∀ k mₚ m₀ m₁ (hm0 : mₚ + m₀ ≤ K₀) (hk1 : k + mₚ + m₁ ≤ K₁),
      HasPathZero A (mkQState 0 mₚ m₀ m₁ (by simp; omega) (by simp; omega))
        (mkQState (k : ℤ) mₚ m₀ m₁
          (by rw [natAbs_min_zero_of_nonneg (by omega)]; simp; omega)
          (by rw [natAbs_max_zero_of_nonneg (by omega)]; simp; omega)) := fun k mₚ m₀ m₁ hm0 hk1 ↦
    nat_chain A hA (K₁ - mₚ - m₁)
      (fun r hr ↦ mkQState (r : ℤ) mₚ m₀ m₁
        (by rw [natAbs_min_zero_of_nonneg (by omega)]; simp; omega)
        (by rw [natAbs_max_zero_of_nonneg (by omega)]; simp; omega))
      (fun r hr ↦ by
        let s0 : DoubleEndedQueueState K₀ K₁ := mkQState (r : ℤ) mₚ m₀ m₁
          (by rw [natAbs_min_zero_of_nonneg (by omega)]; simp; omega)
          (by rw [natAbs_max_zero_of_nonneg (by omega)]; simp; omega)
        let s1 : DoubleEndedQueueState K₀ K₁ := mkQState ((r + 1 : ℕ) : ℤ) mₚ m₀ m₁
          (by rw [natAbs_min_zero_of_nonneg (by omega)]; simp; omega)
          (by rw [natAbs_max_zero_of_nonneg (by omega)]; simp; omega)
        have hocc1 : occ1 s0 = r + mₚ + m₁ := by
          simp [s0, mkQState]
        exact queue_arr1_noMatch_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
          (by simp [mkQState]) (by rw [hocc1]; omega)
          (by simp [mkQState])
          (by rw [hocc1]; exact hlam₁ (r + mₚ + m₁) (by omega)))
      k (by omega)
  rintro ⟨⟨n, mₚ, m₀, m₁⟩, hs⟩
  obtain ⟨hs0, hs1⟩ := hs
  dsimp only at hs0 hs1
  have hm0 : mₚ + m₀ ≤ K₀ := by omega
  have hm1 : mₚ + m₁ ≤ K₁ := by omega
  have h0_to_m : HasPathZero A default
      (mkQState 0 mₚ m₀ m₁ (by simp; omega) (by simp; omega)) :=
    hasPathZero_trans hA (hpair mₚ (by omega) (by omega))
      (hasPathZero_trans hA (hr0 mₚ m₀ hm0 (by omega)) (hr1 mₚ m₀ m₁ hm0 hm1))
  by_cases hn : n ≤ 0
  · rw [natAbs_min_zero_of_nonpos hn] at hs0
    have h_eq : (⟨(n, mₚ, m₀, m₁), ⟨by rw [natAbs_min_zero_of_nonpos hn]; exact hs0, hs1⟩⟩ :
        DoubleEndedQueueState K₀ K₁) =
        mkQState (-(Int.natAbs n : ℤ)) mₚ m₀ m₁
          (by
            rw [natAbs_min_zero_of_nonpos (by omega)]
            simp only [Int.natAbs_neg, Int.natAbs_natCast]; exact hs0)
          (by rw [natAbs_max_zero_of_nonpos (by omega)]; simp; omega) :=
      DoubleEndedQueueState.ext (by dsimp [mkQState]; omega) rfl rfl rfl
    rw [h_eq]
    exact hasPathZero_trans hA h0_to_m (hneg (Int.natAbs n) mₚ m₀ m₁ hs0 hm1)
  · have hn_pos : 0 ≤ n := by omega
    rw [natAbs_max_zero_of_nonneg hn_pos] at hs1
    have h_eq : (⟨(n, mₚ, m₀, m₁), ⟨hs0, by rw [natAbs_max_zero_of_nonneg hn_pos]; exact hs1⟩⟩ :
        DoubleEndedQueueState K₀ K₁) =
        mkQState (Int.natAbs n : ℤ) mₚ m₀ m₁
          (by rw [natAbs_min_zero_of_nonneg (by omega)]; simp; omega)
          (by
            rw [natAbs_max_zero_of_nonneg (by omega)]
            simp only [Int.natAbs_natCast]; exact hs1) :=
      DoubleEndedQueueState.ext (by dsimp [mkQState]; omega) rfl rfl rfl
    rw [h_eq]
    exact hasPathZero_trans hA h0_to_m (hpos_br (Int.natAbs n) mₚ m₀ m₁ hm0 hs1)

private lemma queueHasAccess_default_default {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {θ₀ θ₁ μ₀ μ₁ μₚ : ℝ} (hK : 0 < K₀ + K₁) (hlam₀ : ∀ k < K₀, 0 < lam₀ k)
    (hlam₁ : ∀ k < K₁, 0 < lam₁ k) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hA : ∀ i j, 0 ≤ (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart i j) :
    Matrix.HasAccess (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart
      default default := by
  by_cases hK₀ : 0 < K₀
  · let s1 : DoubleEndedQueueState K₀ K₁ := mkQState (-1) 0 0 0 (by simp; omega) (by simp)
    let s2 : DoubleEndedQueueState K₀ K₁ := mkQState 0 0 1 0 (by simp; omega) (by simp)
    exact (Matrix.hasAccess_of_pos (queue_arr0_noMatch_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        (s := default) (t := s1)
        (by simp) (by simp; omega) (by simp [s1, mkQState]) (by simpa using hlam₀ 0 hK₀))).trans hA
      ((Matrix.hasAccess_of_pos (queue_exp0_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        (s := s1) (t := s2)
        (by simp [s1, mkQState]) (by simp [s1, s2, mkQState]) hθ₀)).trans hA
      (Matrix.hasAccess_of_pos (queue_reset0_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        (s := s2) (t := default)
        (by simp [s2, mkQState]) (by simp [s2, mkQState]) hμ₀)))
  · have hK₁ : 0 < K₁ := by omega
    let s1 : DoubleEndedQueueState K₀ K₁ := mkQState 1 0 0 0 (by simp) (by simp; omega)
    let s2 : DoubleEndedQueueState K₀ K₁ := mkQState 0 0 0 1 (by simp) (by simp; omega)
    exact (Matrix.hasAccess_of_pos (queue_arr1_noMatch_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        (s := default) (t := s1)
        (by simp) (by simp; omega) (by simp [s1, mkQState]) (by simpa using hlam₁ 0 hK₁))).trans hA
      ((Matrix.hasAccess_of_pos (queue_exp1_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        (s := s1) (t := s2)
        (by simp [s1, mkQState]) (by simp [s1, s2, mkQState]) hθ₁)).trans hA
      (Matrix.hasAccess_of_pos (queue_reset1_pos lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        (s := s2) (t := default)
        (by simp [s2, mkQState]) (by simp [s2, mkQState]) hμ₁)))

private lemma isMarkovGenerator_queue_of_pos {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {θ₀ θ₁ μ₀ μ₁ μₚ : ℝ} (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμₚ : 0 < μₚ) :
    (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).IsMarkovGenerator :=
  isMarkovGenerator_doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
    (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le)
    hθ₀.le hθ₁.le hμ₀.le hμ₁.le hμₚ.le

/-- When total buffer capacity `K₀ + K₁` is positive and all active arrival, expiration, reset,
and pairing rates are strictly positive, the off-diagonal matrix of `doubleEndedQueueGenerator`
is irreducible. -/
theorem isIrreducible_offDiagPart_doubleEndedQueueGenerator {K₀ K₁ : ℕ} (hK : 0 < K₀ + K₁)
    (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) (hlam₀ : ∀ k < K₀, 0 < lam₀ k)
    (hlam₁ : ∀ k < K₁, 0 < lam₁ k) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀)
    (hμ₁ : 0 < μ₁) (hμₚ : 0 < μₚ) :
    (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart.IsIrreducible := by
  let Q := doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
  have hQ := isMarkovGenerator_queue_of_pos hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ
  have hA : ∀ i j, 0 ≤ Q.offDiagPart i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.offDiagPart_apply_of_ne Q hij]; exact hQ.offDiag hij
  rw [Matrix.isIrreducible_iff_forall_hasAccess hA]
  intro s t
  exact hasPathZero_trans_hasAccess hA (queueHasPathZero_to_default hθ₀ hθ₁ hμ₀ hμ₁ hμₚ hA s)
    (hasAccess_trans_hasPathZero hA
      (queueHasAccess_default_default hK hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hA)
      (queueHasPathZero_from_default hlam₀ hlam₁ hθ₀ hθ₁ hA t))

private lemma doubleEndedQueueGenerator_zero_zero_eq_zero (lam₀ lam₁ : ℕ → ℝ)
    (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ) :
    doubleEndedQueueGenerator 0 0 lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ = 0 := by
  have : Subsingleton (DoubleEndedQueueState 0 0) :=
    subsingleton_doubleEndedQueueState_zero_zero
  ext s t; have hst : s = t := Subsingleton.elim s t; subst hst
  rw [doubleEndedQueueGenerator_apply_diag]
  have hzero : ∀ u ∈ Finset.univ.erase s,
      doubleEndedQueueGenerator 0 0 lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s u = 0 := fun u hu ↦
    ((Finset.ne_of_mem_erase hu) (Subsingleton.elim u s)).elim
  rw [Finset.sum_eq_zero hzero, neg_zero, Matrix.zero_apply]

private lemma isProbDist_iff_eq_const_one_of_subsingleton {S : Type*} [Fintype S]
    [Subsingleton S] [Nonempty S] (π : S → ℝ) :
    IsProbDist π ↔ π = fun _ ↦ 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  constructor
  · intro hπ; ext s; have hsum := hπ.sum_eq_one
    rw [Finset.sum_eq_single s₀
      (fun t _ hts ↦ (hts (Subsingleton.elim t s₀)).elim) (by simp)] at hsum
    rw [Subsingleton.elim s s₀, hsum]
  · rintro rfl; refine ⟨fun _ ↦ zero_le_one, ?_⟩
    rw [Finset.sum_eq_single s₀ (fun t _ hts ↦ (hts (Subsingleton.elim t s₀)).elim) (by simp)]

/-- Existence and uniqueness of the stationary probability distribution for
`doubleEndedQueueGenerator` under strictly positive rates for all capacities `K₀, K₁`. -/
theorem existsUnique_stationary_doubleEndedQueueGenerator (K₀ K₁ : ℕ)
    (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμₚ : 0 < μₚ) :
    ∃! π : DoubleEndedQueueState K₀ K₁ → ℝ,
      IsProbDist π ∧ π ᵥ* doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ = 0 := by
  by_cases hK : 0 < K₀ + K₁
  · exact (isMarkovGenerator_queue_of_pos hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁
      hμₚ).existsUnique_stationary_isProbDist_of_isIrreducible
      (isIrreducible_offDiagPart_doubleEndedQueueGenerator hK lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ)
  · have hK0 : K₀ = 0 := by omega
    have hK1 : K₁ = 0 := by omega
    subst hK0 hK1
    have : Subsingleton (DoubleEndedQueueState 0 0) :=
      subsingleton_doubleEndedQueueState_zero_zero
    rw [doubleEndedQueueGenerator_zero_zero_eq_zero]
    refine ⟨fun _ ↦ 1, ⟨(isProbDist_iff_eq_const_one_of_subsingleton _).mpr rfl, by simp⟩,
      fun π ⟨hπ, _⟩ ↦ (isProbDist_iff_eq_const_one_of_subsingleton π).mp hπ⟩

/-- Existence and uniqueness of the CTMC globally balanced distribution for
`doubleEndedQueueGenerator` under strictly positive rates. -/
theorem existsUnique_isCTMCGlobalBalance_doubleEndedQueueGenerator (K₀ K₁ : ℕ)
    (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμₚ : 0 < μₚ) :
    ∃! π : DoubleEndedQueueState K₀ K₁ → ℝ,
      IsCTMCGlobalBalance (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ) π := by
  have hQ := isMarkovGenerator_queue_of_pos hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ
  obtain ⟨π, ⟨hprob, hstat⟩, huniq⟩ :=
    existsUnique_stationary_doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
      hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ
  refine ⟨π, (isCTMCGlobalBalance_iff_vecMul_eq_zero hQ.row_sum π).mpr
    ⟨⟨hprob.1, hprob.2⟩, hstat⟩, fun π' hbal ↦ ?_⟩
  dsimp only at hbal
  rw [isCTMCGlobalBalance_iff_vecMul_eq_zero hQ.row_sum] at hbal
  exact huniq π' ⟨⟨hbal.1.1, hbal.1.2⟩, hbal.2⟩

/-- Every stationary probability distribution of `doubleEndedQueueGenerator` under strictly
positive rates is strictly positive at every state. -/
theorem pos_of_stationary_doubleEndedQueueGenerator {K₀ K₁ : ℕ}
    {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ μ₀ μ₁ μₚ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμₚ : 0 < μₚ)
    {π : DoubleEndedQueueState K₀ K₁ → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : π ᵥ* doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ = 0)
    (s : DoubleEndedQueueState K₀ K₁) : 0 < π s := by
  by_cases hK : 0 < K₀ + K₁
  · exact (isMarkovGenerator_queue_of_pos hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁
      hμₚ).pos_of_isStationary_isProbDist_of_isIrreducible
      (isIrreducible_offDiagPart_doubleEndedQueueGenerator hK lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ) hπ_prob hπ_stat s
  · have hK0 : K₀ = 0 := by omega
    have hK1 : K₁ = 0 := by omega
    subst hK0 hK1
    have : Subsingleton (DoubleEndedQueueState 0 0) :=
      subsingleton_doubleEndedQueueState_zero_zero
    rw [(isProbDist_iff_eq_const_one_of_subsingleton π).mp hπ_prob]; exact zero_lt_one

/-- Ergodic convergence of the transition semigroup `(μ ᵥ* exp (t • Q)) s → π s` as `t → ∞` for
any initial probability distribution `μ` under `doubleEndedQueueGenerator`. -/
theorem tendsto_vecMul_exp_smul_doubleEndedQueueGenerator {K₀ K₁ : ℕ}
    {lam₀ lam₁ : ℕ → ℝ} {θ₀ θ₁ μ₀ μ₁ μₚ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμₚ : 0 < μₚ)
    {π : DoubleEndedQueueState K₀ K₁ → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : π ᵥ* doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ = 0)
    {μ : DoubleEndedQueueState K₀ K₁ → ℝ} (hμ : IsProbDist μ)
    (s : DoubleEndedQueueState K₀ K₁) :
    Tendsto (fun t : ℝ ↦
      (μ ᵥ* NormedSpace.exp (t • doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ)) s)
      atTop (𝓝 (π s)) := by
  by_cases hK : 0 < K₀ + K₁
  · exact (isMarkovGenerator_queue_of_pos hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁
      hμₚ).tendsto_vecMul_exp_smul_apply_of_isIrreducible
      (isIrreducible_offDiagPart_doubleEndedQueueGenerator hK lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
        hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ) hπ_stat hπ_prob hμ s
  · have hK0 : K₀ = 0 := by omega
    have hK1 : K₁ = 0 := by omega
    subst hK0 hK1
    have : Subsingleton (DoubleEndedQueueState 0 0) :=
      subsingleton_doubleEndedQueueState_zero_zero
    rw [doubleEndedQueueGenerator_zero_zero_eq_zero,
      (isProbDist_iff_eq_const_one_of_subsingleton π).mp hπ_prob,
      (isProbDist_iff_eq_const_one_of_subsingleton μ).mp hμ]; simp

/-- Packaged stationarity, global balance, strict positivity, and ergodic convergence theorem for
`doubleEndedQueueGenerator` under strictly positive rates. -/
theorem existsUnique_stationary_ergodic_doubleEndedQueueGenerator (K₀ K₁ : ℕ)
    (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμₚ : 0 < μₚ) :
    ∃! π : DoubleEndedQueueState K₀ K₁ → ℝ,
      IsProbDist π ∧
      π ᵥ* doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ = 0 ∧
      IsCTMCGlobalBalance (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ) π ∧
      (∀ s, 0 < π s) ∧
      (∀ μ : DoubleEndedQueueState K₀ K₁ → ℝ, IsProbDist μ → ∀ s,
        Tendsto (fun t : ℝ ↦
          (μ ᵥ* NormedSpace.exp (t • doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ)) s)
          atTop (𝓝 (π s))) := by
  have hQ := isMarkovGenerator_queue_of_pos hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ
  obtain ⟨π, ⟨hprob, hstat⟩, huniq⟩ :=
    existsUnique_stationary_doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ
      hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ
  refine ⟨π, ⟨hprob, hstat,
    (isCTMCGlobalBalance_iff_vecMul_eq_zero hQ.row_sum π).mpr ⟨⟨hprob.1, hprob.2⟩, hstat⟩,
    pos_of_stationary_doubleEndedQueueGenerator hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ hprob hstat,
    fun μ hμ s ↦ tendsto_vecMul_exp_smul_doubleEndedQueueGenerator
      hlam₀ hlam₁ hθ₀ hθ₁ hμ₀ hμ₁ hμₚ hprob hstat hμ s⟩,
    fun π' ⟨hprob', hstat', _⟩ ↦ huniq π' ⟨hprob', hstat'⟩⟩

end QueueGenerator

/-! ### 3. Positive and sharpness witnesses -/

section Witnesses

private lemma doubleEndedQueueGenerator_two_two_isMarkovGenerator :
    (doubleEndedQueueGenerator 2 2 (fun _ ↦ 2) (fun _ ↦ 1) 1 1 3 3 4).IsMarkovGenerator :=
  isMarkovGenerator_doubleEndedQueueGenerator 2 2 (fun _ ↦ 2) (fun _ ↦ 1) 1 1 3 3 4
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma doubleEndedQueueGenerator_two_two_isIrreducible :
    (doubleEndedQueueGenerator 2 2 (fun _ ↦ 2) (fun _ ↦ 1) 1 1 3 3 4).offDiagPart.IsIrreducible :=
  isIrreducible_offDiagPart_doubleEndedQueueGenerator (by norm_num)
    (fun _ ↦ 2) (fun _ ↦ 1) 1 1 3 3 4
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma not_isIrreducible_doubleEndedQueueGenerator_zero_zero :
    ¬ (doubleEndedQueueGenerator 0 0 (fun _ ↦ 1) (fun _ ↦ 1)
        1 1 1 1 1).offDiagPart.IsIrreducible := by
  intro hIrr
  obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr
    (default : DoubleEndedQueueState 0 0) default
  have hoff : (doubleEndedQueueGenerator 0 0 (fun _ ↦ 1) (fun _ ↦ 1)
      1 1 1 1 1).offDiagPart = 0 := by
    rw [doubleEndedQueueGenerator_zero_zero_eq_zero]
    ext s t; by_cases hst : s = t <;> simp [hst]
  rw [hoff, zero_pow hk.ne'] at hpos; simp at hpos

private lemma not_isIrreducible_doubleEndedQueueGenerator_muP_zero :
    ¬ (doubleEndedQueueGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1)
        1 1 1 1 0).offDiagPart.IsIrreducible := by
  intro hIrr
  let Q := doubleEndedQueueGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 0
  let sPair : DoubleEndedQueueState 1 1 := ⟨(0, 1, 0, 0), ⟨by decide, by decide⟩⟩
  have hrow0 : ∀ t : DoubleEndedQueueState 1 1, Q.offDiagPart sPair t = 0 := by
    intro t; by_cases hst : sPair = t
    · subst hst; simp
    · dsimp only [Q]
      rw [Matrix.offDiagPart_apply_of_ne _ hst,
        doubleEndedQueueGenerator_apply_of_ne _ _ _ _ _ _ _ _ _ hst,
        doubleEndedQueueOffDiagRate_def]
      simp [sPair]
  have hpow0 : ∀ k : ℕ, 1 ≤ k → ∀ t : DoubleEndedQueueState 1 1,
      (Q.offDiagPart ^ k) sPair t = 0 := by
    intro k hk; induction k with
    | zero => omega
    | succ k _ =>
      intro t; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_eq_zero fun u _ ↦ by rw [hrow0 u, zero_mul]
  obtain ⟨k, hk, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr sPair default
  linarith [hpow0 k hk default]

private lemma not_isMarkovGenerator_doubleEndedQueueGenerator_neg :
    ¬ (doubleEndedQueueGenerator 1 1 (fun _ ↦ -1) (fun _ ↦ 1) 1 1 1 1 1).IsMarkovGenerator := by
  intro hQ
  let s1 : DoubleEndedQueueState 1 1 := ⟨(-1, 0, 0, 0), ⟨by decide, by decide⟩⟩
  have hne : (default : DoubleEndedQueueState 1 1) ≠ s1 :=
    fun h ↦ by have := congrArg netQueue h; simp [s1] at this
  have hrate :
      doubleEndedQueueGenerator 1 1 (fun _ ↦ -1) (fun _ ↦ 1) 1 1 1 1 1 default s1 = -1 :=
    doubleEndedQueueGenerator_arr0_noMatch (fun _ ↦ -1) (fun _ ↦ 1) 1 1 1 1 1
      (by simp) (by simp) (by simp [s1])
  linarith [hQ.offDiag hne]

/-- Positive non-vacuity and boundary sharpness witnesses for the finite-capacity double-ended
perishable matching queue CTMC. -/
theorem exists_doubleEndedQueue_witnesses :
    (∃ (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ),
      0 < K₀ ∧ 0 < K₁ ∧
      (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).IsMarkovGenerator ∧
      (doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ).offDiagPart.IsIrreducible ∧
      (∃! π : DoubleEndedQueueState K₀ K₁ → ℝ,
        IsProbDist π ∧
        π ᵥ* doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ = 0)) ∧
    (¬ (doubleEndedQueueGenerator 0 0 (fun _ ↦ 1) (fun _ ↦ 1)
          1 1 1 1 1).offDiagPart.IsIrreducible ∧
     ¬ (doubleEndedQueueGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1)
          1 1 1 1 0).offDiagPart.IsIrreducible ∧
     ¬ (doubleEndedQueueGenerator 1 1 (fun _ ↦ -1) (fun _ ↦ 1)
          1 1 1 1 1).IsMarkovGenerator) :=
  ⟨⟨2, 2, fun _ ↦ 2, fun _ ↦ 1, 1, 1, 3, 3, 4, by decide, by decide,
    doubleEndedQueueGenerator_two_two_isMarkovGenerator,
    doubleEndedQueueGenerator_two_two_isIrreducible,
    existsUnique_stationary_doubleEndedQueueGenerator 2 2 (fun _ ↦ 2) (fun _ ↦ 1) 1 1 3 3 4
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
   ⟨not_isIrreducible_doubleEndedQueueGenerator_zero_zero,
    not_isIrreducible_doubleEndedQueueGenerator_muP_zero,
    not_isMarkovGenerator_doubleEndedQueueGenerator_neg⟩⟩

end Witnesses

end ProbabilityTheory
