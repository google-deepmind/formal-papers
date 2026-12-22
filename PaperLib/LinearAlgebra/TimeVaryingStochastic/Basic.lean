module

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Time-Varying Doubly Stochastic Matrix Products and Consensus Convergence

Finite-dimensional theory of time-varying doubly stochastic matrix transition products
$\Phi(k, s) = W_k W_{k-1} \cdots W_s$, periodic strong connectivity over sliding $B$-step windows,
quadratic consensus variance contraction, and Nedić–Ozdaglar (2009) Proposition 1 geometric
convergence in both scalar entrywise form and `PiLp 2` Kronecker-lifted operator form over an
arbitrary real inner product space `E`:

1. **Transition matrix products** (`Matrix.transitionProd`, `Matrix.timeVaryingTransition`):
   backward-indexed products $\Phi(k, s) = W_k \cdots W_s$ for $s \le k$ and $\Phi(k, s) = I$ for
   $k < s$, splitting laws (`Matrix.transitionProd_add`, `Matrix.timeVaryingTransition_mul`),
   closure under `doublyStochastic ℝ ι`, row/column sums `1`, mean and `completeConsensus`
   invariance, and Duhamel telescoping expansions for forced linear iterations
   `x (k + 1) = W k *ᵥ x k + u k` and `y (k + 1) = kronIdMap (W k) (y k) + u k`.
2. **Periodic strong connectivity** (`Matrix.IsPeriodicStronglyConnected`):
   directed arc-set connectivity over every $B$-step window $\{k + 1, \dots, k + B\}$, with cut
   crossing and monotonicity properties.
3. **One-$B$-block quadratic variance contraction & Nedić–Ozdaglar Proposition 1**:
   variance identity for doubly stochastic matrices, single-row variance lower bound, cut-balance
   preservation, cut-tracking over $B$ steps, elementary path Cauchy–Schwarz inequality, one-block
   quadratic variance contraction, entrywise convergence
   `Matrix.abs_timeVaryingTransition_sub_inv_card_le`, and lifted Hilbert-space convergence
   `Matrix.norm_kronIdMap_timeVaryingTransition_sub_le` (covering $N = 1$ seamlessly).
4. **Concrete witnesses**:
   a genuinely time-varying periodic `Fin 3` lazy symmetric witness (`B = 2`, `η = 1 / 2`), and a
   `Fin 2` swap counterexample without self-loops (`B = 1`, `η = 1 / 2`) witnessing sharpness of
   positive self-loops.

## Main declarations

* `Matrix.transitionProd`, `Matrix.timeVaryingTransition`, `Matrix.transitionProd_add`,
  `Matrix.timeVaryingTransition_mul`, `Matrix.transitionProd_mem_doublyStochastic`,
  `Matrix.timeVaryingTransition_mem_doublyStochastic`,
  `Matrix.mulVec_recurrence_eq_timeVaryingTransition`,
  `Matrix.kronIdMap_recurrence_eq_timeVaryingTransition`.
* `Matrix.IsPeriodicStronglyConnected`, `Matrix.isPeriodicStronglyConnected_iff`.
* `Matrix.sum_sub_mean_sq_sub_mulVec_eq`, `Matrix.single_row_variance_lower_bound`,
  `Matrix.sum_cut_doublyStochastic_eq`, `Matrix.sum_fin_succ_sub_sq_ge`,
  `Matrix.variance_transitionProd_le_of_isPeriodicStronglyConnected`,
  `Matrix.abs_timeVaryingTransition_sub_inv_card_le`,
  `Matrix.norm_kronIdMap_timeVaryingTransition_sub_le`.
* `Matrix.lazyPeriodicFinThree`, `Matrix.lazyPeriodicFinThree_properties`,
  `Matrix.swapFinTwo`, `Matrix.swapFinTwo_sharpness`.

## References

* Tongyu Wang, Peng Yi, *Distributed Projection-free Algorithm for Constrained Aggregative
  Optimization*, arXiv:2207.11885 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Transition Matrix Products and Duhamel Expansions -/

section TransitionProd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward-length matrix product `W (s + d - 1) * ... * W s` starting at time `s` for `d`
steps (`1` when `d = 0`). -/
def transitionProd (W : ℕ → Matrix ι ι ℝ) (s : ℕ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | d + 1 => W (s + d) * transitionProd W s d

/-- Definitional characterization of `Matrix.transitionProd`. -/
theorem transitionProd_def (W : ℕ → Matrix ι ι ℝ) (s : ℕ) :
    transitionProd W s = Nat.rec 1 (fun d acc ↦ W (s + d) * acc) := by
  funext d; induction d with | zero => rfl | succ d ih => simp [transitionProd, ih]

@[simp, grind =] theorem transitionProd_zero (W : ℕ → Matrix ι ι ℝ) (s : ℕ) :
    transitionProd W s 0 = 1 := rfl

@[simp, grind =] theorem transitionProd_succ (W : ℕ → Matrix ι ι ℝ) (s d : ℕ) :
    transitionProd W s (d + 1) = W (s + d) * transitionProd W s d := rfl

/-- Single-step evaluation of `Matrix.transitionProd`. -/
theorem transitionProd_one (W : ℕ → Matrix ι ι ℝ) (s : ℕ) :
    transitionProd W s 1 = W s := by simp

/-- Splitting / associativity of `Matrix.transitionProd` across consecutive intervals. -/
theorem transitionProd_add (W : ℕ → Matrix ι ι ℝ) (s d₁ d₂ : ℕ) :
    transitionProd W s (d₁ + d₂) = transitionProd W (s + d₂) d₁ * transitionProd W s d₂ := by
  induction d₁ with
  | zero => simp
  | succ d₁ ih =>
    rw [Nat.succ_add, transitionProd_succ, ih, transitionProd_succ, ← Matrix.mul_assoc,
      Nat.add_assoc, Nat.add_comm d₂ d₁]

/-- Peeling the initial factor `W s` on the right of `Matrix.transitionProd`. -/
theorem transitionProd_succ_right (W : ℕ → Matrix ι ι ℝ) (s d : ℕ) :
    transitionProd W s (d + 1) = transitionProd W (s + 1) d * W s := by
  rw [transitionProd_add W s d 1, transitionProd_one]

/-- Time-varying transition matrix `Φ(k, s) = W_k W_{k-1} ⋯ W_s` for `s ≤ k`, and `1` for
`k < s` (in particular `Φ(k, k + 1) = 1`). -/
def timeVaryingTransition (W : ℕ → Matrix ι ι ℝ) (k s : ℕ) : Matrix ι ι ℝ :=
  if s ≤ k then transitionProd W s (k + 1 - s) else 1

/-- Definitional expansion of `Matrix.timeVaryingTransition`. -/
theorem timeVaryingTransition_def (W : ℕ → Matrix ι ι ℝ) (k s : ℕ) :
    timeVaryingTransition W k s = if s ≤ k then transitionProd W s (k + 1 - s) else 1 := rfl

@[simp, grind =] theorem timeVaryingTransition_self (W : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    timeVaryingTransition W k k = W k := by simp [timeVaryingTransition_def]

@[simp, grind =] theorem timeVaryingTransition_succ_right (W : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    timeVaryingTransition W k (k + 1) = 1 := by simp [timeVaryingTransition_def]

@[simp] theorem timeVaryingTransition_of_lt (W : ℕ → Matrix ι ι ℝ) {k s : ℕ} (h : k < s) :
    timeVaryingTransition W k s = 1 := by simp [timeVaryingTransition_def, Nat.not_le_of_gt h]

/-- Unfolding `Matrix.timeVaryingTransition` when `s ≤ k`. -/
theorem timeVaryingTransition_of_le (W : ℕ → Matrix ι ι ℝ) {k s : ℕ} (h : s ≤ k) :
    timeVaryingTransition W k s = transitionProd W s (k + 1 - s) := by
  simp [timeVaryingTransition_def, h]

/-- Semigroup splitting law `Φ(k, r + 1) * Φ(r, s) = Φ(k, s)` for `s ≤ r + 1` and `r ≤ k`. -/
theorem timeVaryingTransition_mul (W : ℕ → Matrix ι ι ℝ) {k r s : ℕ}
    (hsr : s ≤ r + 1) (hrk : r ≤ k) :
    timeVaryingTransition W k (r + 1) * timeVaryingTransition W r s =
      timeVaryingTransition W k s := by
  rcases eq_or_lt_of_le hrk with rfl | hrk_lt
  · simp
  · rcases eq_or_lt_of_le hsr with rfl | hsr_lt
    · simp
    · have hsr' : s ≤ r := Nat.lt_succ_iff.mp hsr_lt
      rw [timeVaryingTransition_of_le W hrk_lt, timeVaryingTransition_of_le W hsr',
        timeVaryingTransition_of_le W (hsr'.trans hrk)]
      rw [show k + 1 - s = (k + 1 - (r + 1)) + (r + 1 - s) by omega, transitionProd_add,
        show s + (r + 1 - s) = r + 1 by omega]

/-- Left-step recurrence `Φ(k + 1, s) = W (k + 1) * Φ(k, s)` for `s ≤ k + 1`. -/
theorem timeVaryingTransition_succ_left (W : ℕ → Matrix ι ι ℝ) {k s : ℕ} (hs : s ≤ k + 1) :
    timeVaryingTransition W (k + 1) s = W (k + 1) * timeVaryingTransition W k s := by
  simpa using (timeVaryingTransition_mul W (k := k + 1) (r := k) (s := s) hs (Nat.le_succ k)).symm

/-- Right-step peeling `Φ(k, s + 1) * W s = Φ(k, s)` for `s ≤ k`. -/
theorem timeVaryingTransition_mul_right (W : ℕ → Matrix ι ι ℝ) {k s : ℕ} (hs : s ≤ k) :
    timeVaryingTransition W k (s + 1) * W s = timeVaryingTransition W k s := by
  simpa using timeVaryingTransition_mul W (k := k) (r := s) (s := s) (Nat.le_succ s) hs

/-- `Matrix.transitionProd` preserves membership in `doublyStochastic ℝ ι`. -/
theorem transitionProd_mem_doublyStochastic {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (s d : ℕ) :
    transitionProd W s d ∈ doublyStochastic ℝ ι := by
  induction d with
  | zero => simp
  | succ d ih => rw [transitionProd_succ]; exact Submonoid.mul_mem _ (hW (s + d)) ih

/-- `Matrix.timeVaryingTransition` preserves membership in `doublyStochastic ℝ ι`. -/
theorem timeVaryingTransition_mem_doublyStochastic {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (k s : ℕ) :
    timeVaryingTransition W k s ∈ doublyStochastic ℝ ι := by
  by_cases h : s ≤ k
  · rw [timeVaryingTransition_of_le W h]
    exact transitionProd_mem_doublyStochastic hW s (k + 1 - s)
  · simp [timeVaryingTransition_def, h]

/-- Every entry of `transitionProd W s d` is nonnegative when all `W k` are doubly stochastic. -/
theorem transitionProd_nonneg {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (s d : ℕ) (i j : ι) :
    0 ≤ transitionProd W s d i j :=
  nonneg_of_mem_doublyStochastic (transitionProd_mem_doublyStochastic hW s d)

/-- Every entry of `timeVaryingTransition W k s` is nonnegative when all `W k` are doubly
stochastic. -/
theorem timeVaryingTransition_nonneg {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (k s : ℕ) (i j : ι) :
    0 ≤ timeVaryingTransition W k s i j :=
  nonneg_of_mem_doublyStochastic (timeVaryingTransition_mem_doublyStochastic hW k s)

/-- Every row of `transitionProd W s d` sums to `1` when all `W k` are doubly stochastic. -/
theorem sum_row_transitionProd {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (s d : ℕ) (i : ι) :
    ∑ j, transitionProd W s d i j = 1 :=
  sum_row_of_mem_doublyStochastic (transitionProd_mem_doublyStochastic hW s d) i

/-- Every column of `transitionProd W s d` sums to `1` when all `W k` are doubly stochastic. -/
theorem sum_col_transitionProd {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (s d : ℕ) (j : ι) :
    ∑ i, transitionProd W s d i j = 1 :=
  sum_col_of_mem_doublyStochastic (transitionProd_mem_doublyStochastic hW s d) j

/-- Every row of `timeVaryingTransition W k s` sums to `1` when all `W k` are doubly stochastic. -/
theorem sum_row_timeVaryingTransition {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (k s : ℕ) (i : ι) :
    ∑ j, timeVaryingTransition W k s i j = 1 :=
  sum_row_of_mem_doublyStochastic (timeVaryingTransition_mem_doublyStochastic hW k s) i

/-- Every column of `timeVaryingTransition W k s` sums to `1` when all `W k` are doubly
stochastic. -/
theorem sum_col_timeVaryingTransition {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (k s : ℕ) (j : ι) :
    ∑ i, timeVaryingTransition W k s i j = 1 :=
  sum_col_of_mem_doublyStochastic (timeVaryingTransition_mem_doublyStochastic hW k s) j

/-- Coordinate sum invariance under `transitionProd W s d` when all `W k` are doubly stochastic. -/
theorem sum_mulVec_transitionProd {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (s d : ℕ) (x : ι → ℝ) :
    ∑ i, (transitionProd W s d *ᵥ x) i = ∑ i, x i :=
  sum_mulVec_of_mem_doublyStochastic (transitionProd_mem_doublyStochastic hW s d)

/-- Coordinate mean invariance under `transitionProd W s d` when all `W k` are doubly
stochastic. -/
theorem mean_mulVec_transitionProd {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (s d : ℕ) (x : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (transitionProd W s d *ᵥ x) i =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i := by rw [sum_mulVec_transitionProd hW]

/-- Coordinate sum invariance under `timeVaryingTransition W k s` when all `W k` are doubly
stochastic. -/
theorem sum_mulVec_timeVaryingTransition {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (k s : ℕ) (x : ι → ℝ) :
    ∑ i, (timeVaryingTransition W k s *ᵥ x) i = ∑ i, x i :=
  sum_mulVec_of_mem_doublyStochastic (timeVaryingTransition_mem_doublyStochastic hW k s)

/-- Coordinate mean invariance under `timeVaryingTransition W k s` when all `W k` are doubly
stochastic. -/
theorem mean_mulVec_timeVaryingTransition {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (k s : ℕ) (x : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (timeVaryingTransition W k s *ᵥ x) i =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i := by rw [sum_mulVec_timeVaryingTransition hW]

/-- Left multiplication by a doubly stochastic matrix leaves `completeConsensus ι` invariant. -/
theorem completeConsensus_mul_of_mem_doublyStochastic {M : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) : completeConsensus ι * M = completeConsensus ι := by
  ext i j
  simp only [Matrix.mul_apply, completeConsensus_apply, ← Finset.mul_sum,
    sum_col_of_mem_doublyStochastic hM j, mul_one]

/-- Right multiplication by a doubly stochastic matrix leaves `completeConsensus ι` invariant. -/
theorem mul_completeConsensus_of_mem_doublyStochastic {M : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) : M * completeConsensus ι = completeConsensus ι := by
  ext i j
  simp only [Matrix.mul_apply, completeConsensus_apply, ← Finset.sum_mul,
    sum_row_of_mem_doublyStochastic hM i, one_mul]

/-- Vector-sum invariance of `kronIdMap M` on `PiLp 2 (fun _ : ι ↦ E)` for doubly stochastic
`M`. -/
theorem sum_kronIdMap_of_mem_doublyStochastic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    (y : PiLp 2 fun _ : ι ↦ E) : ∑ i, kronIdMap M y i = ∑ i, y i := by
  simp only [kronIdMap_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hM j, one_smul]

/-- Duhamel telescoping expansion for a scalar linear iteration `x (t + 1) = W t *ᵥ x t + u t`
from `s ≤ k + 1`. -/
theorem mulVec_recurrence_eq_timeVaryingTransition (W : ℕ → Matrix ι ι ℝ) (x u : ℕ → ι → ℝ)
    (hx : ∀ t, x (t + 1) = W t *ᵥ x t + u t) {k s : ℕ} (hsk : s ≤ k + 1) :
    x (k + 1) = timeVaryingTransition W k s *ᵥ x s +
      ∑ r ∈ Finset.Ico s (k + 1), timeVaryingTransition W k (r + 1) *ᵥ u r := by
  induction k with
  | zero => rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsk with rfl | rfl <;> simp [hx 0]
  | succ k ih =>
    rcases eq_or_lt_of_le hsk with rfl | hsk_lt
    · simp
    · have hsk' : s ≤ k + 1 := Nat.lt_succ_iff.mp hsk_lt
      rw [hx (k + 1), ih hsk', mulVec_add, mulVec_mulVec,
        ← timeVaryingTransition_succ_left W hsk', mulVec_sum]
      have hsum : ∑ r ∈ Finset.Ico s (k + 1),
            W (k + 1) *ᵥ (timeVaryingTransition W k (r + 1) *ᵥ u r) =
          ∑ r ∈ Finset.Ico s (k + 1), timeVaryingTransition W (k + 1) (r + 1) *ᵥ u r :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [mulVec_mulVec, ← timeVaryingTransition_succ_left W (Finset.mem_Ico.mp hr).2]
      rw [hsum, Finset.sum_Ico_succ_top hsk', timeVaryingTransition_succ_right, one_mulVec,
        add_assoc]

/-- Duhamel telescoping expansion at index `k ≥ 1` for `x (t + 1) = W t *ᵥ x t + u t` with
`s ≤ k`. -/
theorem mulVec_recurrence_eq_timeVaryingTransition_of_pos (W : ℕ → Matrix ι ι ℝ)
    (x u : ℕ → ι → ℝ) (hx : ∀ t, x (t + 1) = W t *ᵥ x t + u t) {k s : ℕ} (hk : 1 ≤ k)
    (hsk : s ≤ k) :
    x k = timeVaryingTransition W (k - 1) s *ᵥ x s +
      ∑ r ∈ Finset.Ico s k, timeVaryingTransition W (k - 1) (r + 1) *ᵥ u r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using mulVec_recurrence_eq_timeVaryingTransition W x u hx hsk

/-- Duhamel telescoping expansion for a Kronecker-lifted Hilbert-space iteration
`y (t + 1) = kronIdMap (W t) (y t) + u t` from `s ≤ k + 1`. -/
theorem kronIdMap_recurrence_eq_timeVaryingTransition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : ℕ → Matrix ι ι ℝ) (y u : ℕ → PiLp 2 fun _ : ι ↦ E)
    (hy : ∀ t, y (t + 1) = kronIdMap (W t) (y t) + u t) {k s : ℕ} (hsk : s ≤ k + 1) :
    y (k + 1) = kronIdMap (timeVaryingTransition W k s) (y s) +
      ∑ r ∈ Finset.Ico s (k + 1), kronIdMap (timeVaryingTransition W k (r + 1)) (u r) := by
  induction k with
  | zero => rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsk with rfl | rfl <;> simp [hy 0]
  | succ k ih =>
    rcases eq_or_lt_of_le hsk with rfl | hsk_lt
    · simp
    · have hsk' : s ≤ k + 1 := Nat.lt_succ_iff.mp hsk_lt
      rw [hy (k + 1), ih hsk', map_add, ← LinearMap.comp_apply, ← kronIdMap_mul,
        ← timeVaryingTransition_succ_left W hsk', map_sum]
      have hsum :
          ∑ r ∈ Finset.Ico s (k + 1),
              kronIdMap (W (k + 1)) (kronIdMap (timeVaryingTransition W k (r + 1)) (u r)) =
            ∑ r ∈ Finset.Ico s (k + 1),
              kronIdMap (timeVaryingTransition W (k + 1) (r + 1)) (u r) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [← LinearMap.comp_apply, ← kronIdMap_mul,
            ← timeVaryingTransition_succ_left W (Finset.mem_Ico.mp hr).2]
      rw [hsum, Finset.sum_Ico_succ_top hsk', timeVaryingTransition_succ_right, kronIdMap_id,
        LinearMap.id_apply, add_assoc]

/-- Duhamel telescoping expansion at index `k ≥ 1` for
`y (t + 1) = kronIdMap (W t) (y t) + u t` with `s ≤ k`. -/
theorem kronIdMap_recurrence_eq_timeVaryingTransition_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : ℕ → Matrix ι ι ℝ) (y u : ℕ → PiLp 2 fun _ : ι ↦ E)
    (hy : ∀ t, y (t + 1) = kronIdMap (W t) (y t) + u t) {k s : ℕ} (hk : 1 ≤ k) (hsk : s ≤ k) :
    y k = kronIdMap (timeVaryingTransition W (k - 1) s) (y s) +
      ∑ r ∈ Finset.Ico s k, kronIdMap (timeVaryingTransition W (k - 1) (r + 1)) (u r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using kronIdMap_recurrence_eq_timeVaryingTransition W y u hy hsk

end TransitionProd

/-! ### 2. Periodic Strong Connectivity -/

section PeriodicStrongConnectivity

/-- A time-varying matrix sequence `W` is `B`-periodically strongly connected if `1 ≤ B` and for
every start time `k`, the union of positive arcs `(j, i)` (meaning `0 < W (k + l) i j`) over
`l ∈ {1, ..., B}` forms a strongly connected digraph. -/
def IsPeriodicStronglyConnected {ι : Type*} (W : ℕ → Matrix ι ι ℝ) (B : ℕ) : Prop :=
  1 ≤ B ∧
    ∀ k : ℕ,
      (Digraph.ofArcSet {(j, i) | ∃ l ∈ Finset.Icc 1 B, 0 < W (k + l) i j}).IsStronglyConnected

/-- Definitional unfolding of `Matrix.IsPeriodicStronglyConnected`. -/
theorem isPeriodicStronglyConnected_def {ι : Type*} (W : ℕ → Matrix ι ι ℝ) (B : ℕ) :
    IsPeriodicStronglyConnected W B ↔
      1 ≤ B ∧ ∀ k : ℕ,
        (Digraph.ofArcSet
          {(j, i) | ∃ l ∈ Finset.Icc 1 B, 0 < W (k + l) i j}).IsStronglyConnected :=
  Iff.rfl

/-- Characterization of `Matrix.IsPeriodicStronglyConnected`. -/
@[simp, grind =] theorem isPeriodicStronglyConnected_iff {ι : Type*}
    (W : ℕ → Matrix ι ι ℝ) (B : ℕ) :
    IsPeriodicStronglyConnected W B ↔
      1 ≤ B ∧ ∀ k : ℕ,
        (Digraph.ofArcSet
          {(j, i) | ∃ l ∈ Finset.Icc 1 B, 0 < W (k + l) i j}).IsStronglyConnected :=
  Iff.rfl

theorem IsPeriodicStronglyConnected.one_le {ι : Type*} {W : ℕ → Matrix ι ι ℝ} {B : ℕ}
    (h : IsPeriodicStronglyConnected W B) : 1 ≤ B := h.1

theorem IsPeriodicStronglyConnected.isStronglyConnected {ι : Type*} {W : ℕ → Matrix ι ι ℝ}
    {B : ℕ} (h : IsPeriodicStronglyConnected W B) (k : ℕ) :
    (Digraph.ofArcSet {(j, i) | ∃ l ∈ Finset.Icc 1 B, 0 < W (k + l) i j}).IsStronglyConnected :=
  h.2 k

/-- Periodic strong connectivity is monotone in the period bound `B`. -/
theorem IsPeriodicStronglyConnected.mono {ι : Type*} {W : ℕ → Matrix ι ι ℝ} {B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) (h : IsPeriodicStronglyConnected W B₁) :
    IsPeriodicStronglyConnected W B₂ := by
  refine ⟨h.one_le.trans hB, fun k ↦ (h.isStronglyConnected k).mono fun u v huv ↦ ?_⟩
  simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc] at huv ⊢
  obtain ⟨l, ⟨hl1, hlB⟩, hlpos⟩ := huv
  exact ⟨l, ⟨hl1, hlB.trans hB⟩, hlpos⟩

/-- In a `B`-periodically strongly connected sequence, every proper nonempty subset `S` is crossed
by some arc `0 < W (k + 1 + t) i j` with `j ∈ S`, `i ∉ S`, and `t < B`. -/
theorem IsPeriodicStronglyConnected.exists_pos_mem_notMem {ι : Type*} {W : ℕ → Matrix ι ι ℝ}
    {B : ℕ} (h : IsPeriodicStronglyConnected W B) (k : ℕ) {S : Set ι}
    (hne : S.Nonempty) (hnu : S ≠ Set.univ) :
    ∃ t < B, ∃ j ∈ S, ∃ i ∉ S, 0 < W (k + 1 + t) i j := by
  obtain ⟨j, hj, i, hi, hadj⟩ := (h.isStronglyConnected k).exists_adj_mem_notMem hne hnu
  simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc] at hadj
  obtain ⟨l, ⟨hl1, hlB⟩, hlpos⟩ := hadj
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hl1
  exact ⟨t, by omega, j, hj, i, hi, by simpa only [Nat.add_assoc, Nat.add_comm 1 t] using hlpos⟩

end PeriodicStrongConnectivity

/-! ### 3. Variance Identity, Single-Row Lower Bound, and Cut Balance -/

section VarianceAndCutBalance

variable {ι : Type*} [Fintype ι]

/-- Sum of squared deviations from the mean is at most the squared Euclidean norm `x ⬝ᵥ x`. -/
theorem sum_sub_mean_sq_le_dotProduct (x : ι → ℝ) :
    ∑ i, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2 ≤ x ⬝ᵥ x := by
  classical
  have hcp := dotProduct_consensusProjMatrix_mulVec x
  have hsub := dotProduct_consensusProjMatrix_mulVec_eq_sub x
  simp_rw [div_eq_inv_mul] at hcp
  linarith [sq_nonneg (consensusUnitVec ι ⬝ᵥ x)]

private lemma half_double_sum_sq_eq_sub_sq (w z : ι → ℝ) (hw_sum : ∑ a, w a = 1) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, w a * w b * (z a - z b) ^ 2 =
      (∑ a, w a * z a ^ 2) - (∑ b, w b * z b) ^ 2 := by
  have hsplit : ∑ a, ∑ b, w a * w b * (z a - z b) ^ 2 =
      ∑ a, ∑ b, (w a * w b * z a ^ 2 - 2 * (w a * z a) * (w b * z b) + w a * w b * z b ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : ∑ a, ∑ b, w a * w b * z a ^ 2 = ∑ a, w a * z a ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by
      calc ∑ b, w a * w b * z a ^ 2 = w a * z a ^ 2 * ∑ b, w b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = w a * z a ^ 2 := by rw [hw_sum, mul_one]
  have h2 : ∑ a, ∑ b, 2 * (w a * z a) * (w b * z b) = 2 * (∑ b, w b * z b) ^ 2 := by
    calc ∑ a, ∑ b, 2 * (w a * z a) * (w b * z b)
        = ∑ a, (2 * (w a * z a)) * ∑ b, w b * z b :=
          Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
      _ = 2 * (∑ b, w b * z b) ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
  have h3 : ∑ a, ∑ b, w a * w b * z b ^ 2 = ∑ b, w b * z b ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hw_sum, one_mul]
  rw [hsplit]; simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]; ring

private lemma half_double_sum_sq_eq_weighted_var (w z : ι → ℝ) (hw_sum : ∑ a, w a = 1) :
    let zbar := ∑ b, w b * z b
    (1 / 2 : ℝ) * ∑ a, ∑ b, w a * w b * (z a - z b) ^ 2 = ∑ a, w a * (z a - zbar) ^ 2 := by
  intro zbar
  rw [half_double_sum_sq_eq_sub_sq w z hw_sum]
  have hexp : ∑ a, w a * (z a - zbar) ^ 2 =
      ∑ a, (w a * z a ^ 2 - 2 * zbar * (w a * z a) + zbar ^ 2 * w a) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]; simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hw_sum]
  change (∑ a, w a * z a ^ 2) - zbar ^ 2 = (∑ a, w a * z a ^ 2) - 2 * zbar * zbar + zbar ^ 2 * 1
  ring

variable [DecidableEq ι]

/-- Sum of squared deviations from the mean equals the quadratic form of
`consensusProjMatrix ι`. -/
theorem sum_sub_mean_sq_eq_dotProduct_consensusProjMatrix (x : ι → ℝ) :
    ∑ i, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2 =
      x ⬝ᵥ (consensusProjMatrix ι *ᵥ x) := by
  simp_rw [← div_eq_inv_mul, dotProduct_consensusProjMatrix_mulVec]

/-- **Variance identity for doubly stochastic matrices**:
`∑ i, (x i - x̄)^2 - ∑ i, ((M *ᵥ x) i - x̄)^2 = (1 / 2) * ∑ i a b, M i a * M i b * (x a - x b)^2`.
-/
theorem sum_sub_mean_sq_sub_mulVec_eq {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) :
    let xbar := (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i
    ∑ i, (x i - xbar) ^ 2 - ∑ i, ((M *ᵥ x) i - xbar) ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ a, ∑ b, M i a * M i b * (x a - x b) ^ 2 := by
  intro xbar
  have hexpand : ∀ z : ι → ℝ, ∑ i, z i = ∑ i, x i →
      ∑ i, (z i - xbar) ^ 2 =
        (∑ i, z i ^ 2) - 2 * xbar * ∑ i, x i + (Fintype.card ι : ℝ) * xbar ^ 2 := fun z hz ↦ by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [show ∑ i, 2 * z i * xbar = 2 * xbar * ∑ i, x i by
      rw [← hz, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hrow_id : ∀ i : ι,
      (1 / 2 : ℝ) * ∑ a, ∑ b, M i a * M i b * (x a - x b) ^ 2 =
        (∑ a, M i a * x a ^ 2) - ((M *ᵥ x) i) ^ 2 := fun i ↦ by
    simpa only [mulVec, dotProduct] using
      half_double_sum_sq_eq_sub_sq (M i) x (sum_row_of_mem_doublyStochastic hM i)
  have hcol_sum : ∑ i, ∑ a, M i a * x a ^ 2 = ∑ a, x a ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hM a, one_mul]
  calc ∑ i, (x i - xbar) ^ 2 - ∑ i, ((M *ᵥ x) i - xbar) ^ 2
      = (∑ i, x i ^ 2) - ∑ i, ((M *ᵥ x) i) ^ 2 := by
        rw [hexpand x rfl, hexpand (M *ᵥ x) (sum_mulVec_of_mem_doublyStochastic hM)]; ring
    _ = ∑ i, ((∑ a, M i a * x a ^ 2) - ((M *ᵥ x) i) ^ 2) := by
        rw [Finset.sum_sub_distrib, hcol_sum]
    _ = (1 / 2 : ℝ) * ∑ i, ∑ a, ∑ b, M i a * M i b * (x a - x b) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hrow_id i).symm

/-- Doubly stochastic matrices never increase quadratic consensus variance. -/
theorem sum_sub_mean_sq_mulVec_le {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) :
    let xbar := (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i
    ∑ i, ((M *ᵥ x) i - xbar) ^ 2 ≤ ∑ i, (x i - xbar) ^ 2 := by
  intro xbar
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ a, ∑ b, M i a * M i b * (x a - x b) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hM)
        (nonneg_of_mem_doublyStochastic hM)) (sq_nonneg _))
  linarith [sum_sub_mean_sq_sub_mulVec_eq hM x]

/-- `transitionProd W s d` never increases quadratic consensus variance when all `W k` are doubly
stochastic. -/
theorem sum_sub_mean_sq_transitionProd_le {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (s d : ℕ) (x : ι → ℝ) :
    let xbar := (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i
    ∑ i, ((transitionProd W s d *ᵥ x) i - xbar) ^ 2 ≤ ∑ i, (x i - xbar) ^ 2 :=
  sum_sub_mean_sq_mulVec_le (transitionProd_mem_doublyStochastic hW s d) x

/-- **Single-row variance lower bound**: for probability weights `w` (`w ≥ 0`, `∑ w = 1`),
disjoint finsets `S₁ ⊆ S₂` (i.e. `S₁` and `S₂ᶜ`) each carrying mass at least `η` on which
`M ≤ z u` (`u ∈ S₁`) and `z v ≤ m` (`v ∈ S₂ᶜ`) with `m ≤ M`, the pairwise weighted variance is
at least `(η / 2) * (M - m) ^ 2`. -/
theorem single_row_variance_lower_bound {w z : ι → ℝ} (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a, w a = 1) {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂) {η M m : ℝ}
    (hw₁ : η ≤ ∑ u ∈ S₁, w u) (hw₂ : η ≤ ∑ v ∈ S₂ᶜ, w v)
    (hz₁ : ∀ u ∈ S₁, M ≤ z u) (hz₂ : ∀ v ∈ S₂ᶜ, z v ≤ m) (hmM : m ≤ M) :
    (η / 2) * (M - m) ^ 2 ≤ (1 / 2 : ℝ) * ∑ a, ∑ b, w a * w b * (z a - z b) ^ 2 := by
  rw [half_double_sum_sq_eq_weighted_var w z hw_sum]
  set zbar := ∑ b, w b * z b
  have hsplit : ∑ u ∈ S₁, w u * (z u - zbar) ^ 2 + ∑ v ∈ S₂ᶜ, w v * (z v - zbar) ^ 2 ≤
      ∑ a, w a * (z a - zbar) ^ 2 := by
    rw [← Finset.sum_union (Disjoint.mono_left hsub disjoint_compl_right)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦
      mul_nonneg (hw_nn a) (sq_nonneg _)
  have hnn : ∀ T : Finset ι, 0 ≤ ∑ a ∈ T, w a * (z a - zbar) ^ 2 := fun T ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw_nn a) (sq_nonneg _)
  have hsum_lb : ∀ (T : Finset ι) (_hw : η ≤ ∑ a ∈ T, w a) {d : ℝ}
      (hzd : ∀ a ∈ T, d ^ 2 ≤ (z a - zbar) ^ 2), η * d ^ 2 ≤ ∑ a ∈ T, w a * (z a - zbar) ^ 2 :=
    fun T hw d hzd ↦
      calc η * d ^ 2 ≤ (∑ a ∈ T, w a) * d ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = ∑ a ∈ T, w a * d ^ 2 := Finset.sum_mul _ _ _
        _ ≤ ∑ a ∈ T, w a * (z a - zbar) ^ 2 :=
            Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hzd a ha) (hw_nn a)
  rcases le_or_gt η 0 with hη0 | hη0
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hη0 zero_le_two)
      (sq_nonneg _)).trans (hnn Finset.univ)
  · rcases lt_or_ge zbar m with hlt_m | hm_le
    · have h1 := hsum_lb S₁ hw₁ fun u hu ↦
        pow_le_pow_left₀ (sub_nonneg.mpr hmM) (by linarith [hz₁ u hu]) 2
      have hhalf : (η / 2) * (M - m) ^ 2 ≤ η * (M - m) ^ 2 := by nlinarith [sq_nonneg (M - m)]
      linarith [hnn S₂ᶜ]
    · rcases lt_or_ge M zbar with hM_lt | hle_M
      · have h2 := hsum_lb S₂ᶜ hw₂ fun v hv ↦ by
          rw [show (z v - zbar) ^ 2 = (zbar - z v) ^ 2 by ring]
          exact pow_le_pow_left₀ (sub_nonneg.mpr hmM) (by linarith [hz₂ v hv]) 2
        have hhalf : (η / 2) * (M - m) ^ 2 ≤ η * (M - m) ^ 2 := by nlinarith [sq_nonneg (M - m)]
        linarith [hnn S₁]
      · have h1 := hsum_lb S₁ hw₁ fun u hu ↦
          pow_le_pow_left₀ (sub_nonneg.mpr hle_M) (by linarith [hz₁ u hu]) 2
        have h2 := hsum_lb S₂ᶜ hw₂ fun v hv ↦ by
          rw [show (z v - zbar) ^ 2 = (zbar - z v) ^ 2 by ring]
          exact pow_le_pow_left₀ (sub_nonneg.mpr hm_le) (by linarith [hz₂ v hv]) 2
        have hmid : (1 / 2 : ℝ) * (M - m) ^ 2 ≤ (M - zbar) ^ 2 + (zbar - m) ^ 2 := by
          linarith [sq_nonneg ((M - zbar) - (zbar - m))]
        have hη_mul := mul_le_mul_of_nonneg_left hmid hη0.le
        linarith

/-- **Cut-balance of doubly stochastic matrices**: for any `S : Finset ι`, total weight leaving
`S` equals total weight entering `S`. -/
theorem sum_cut_doublyStochastic_eq {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    (S : Finset ι) :
    ∑ j ∈ S, ∑ k ∈ Sᶜ, M k j = ∑ j ∈ S, ∑ k ∈ Sᶜ, M j k := by
  have hcol : ∑ j ∈ S, (∑ k ∈ S, M k j + ∑ k ∈ Sᶜ, M k j) = (S.card : ℝ) := by
    calc ∑ j ∈ S, (∑ k ∈ S, M k j + ∑ k ∈ Sᶜ, M k j)
        = ∑ j ∈ S, ∑ k : ι, M k j := Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_sum_compl S _
      _ = ∑ j ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ sum_col_of_mem_doublyStochastic hM j
      _ = (S.card : ℝ) := by simp
  have hrow : ∑ j ∈ S, (∑ k ∈ S, M j k + ∑ k ∈ Sᶜ, M j k) = (S.card : ℝ) := by
    calc ∑ j ∈ S, (∑ k ∈ S, M j k + ∑ k ∈ Sᶜ, M j k)
        = ∑ j ∈ S, ∑ k : ι, M j k := Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_sum_compl S _
      _ = ∑ j ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ sum_row_of_mem_doublyStochastic hM j
      _ = (S.card : ℝ) := by simp
  have hdiag : ∑ j ∈ S, ∑ k ∈ S, M k j = ∑ j ∈ S, ∑ k ∈ S, M j k := Finset.sum_comm
  rw [Finset.sum_add_distrib] at hcol hrow
  linarith

/-- If a doubly stochastic matrix `M` has no positive entry `M k j` from `j ∈ S` to `k ∉ S`,
then it also has no positive entry `M j k` from `k ∉ S` to `j ∈ S`. -/
theorem eq_zero_of_forall_cut_eq_zero {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    {S : Finset ι} (hcut : ∀ j ∈ S, ∀ k ∉ S, M k j = 0) :
    ∀ j ∈ S, ∀ k ∉ S, M j k = 0 := by
  have hzero : ∑ j ∈ S, ∑ k ∈ Sᶜ, M j k = 0 := by
    rw [← sum_cut_doublyStochastic_eq hM S]
    exact Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦
      hcut j hj k (Finset.mem_compl.mp hk)
  intro j hj k hk
  have hj_sum : ∑ k' ∈ Sᶜ, M j k' = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hM).mp hzero j hj
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hM).mp
    hj_sum k (Finset.mem_compl.mpr hk)

private lemma mulVec_eq_sum_sub_of_cut_zero {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    {T : Finset ι} {i : ι} (hzero : ∀ a ∉ T, M i a = 0) (z : ι → ℝ) :
    ∑ a ∈ T, M i a = 1 ∧ (M *ᵥ z) i = ∑ a ∈ T, M i a * z a := by
  have hcomp : ∑ a ∈ Tᶜ, M i a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ hzero a (Finset.mem_compl.mp ha)
  have htot := Finset.sum_add_sum_compl T (fun a ↦ M i a)
  rw [sum_row_of_mem_doublyStochastic hM i, hcomp, add_zero] at htot
  refine ⟨htot, ?_⟩
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_add_sum_compl T (fun a ↦ M i a * z a)]
  have hcompz : ∑ a ∈ Tᶜ, M i a * z a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by rw [hzero a (Finset.mem_compl.mp ha), zero_mul]
  rw [hcompz, add_zero]

/-- Preservation of lower bounds on `S` under a doubly stochastic step with no cut crossing
`j ∈ S, k ∉ S`. -/
theorem le_mulVec_of_no_cut_cross {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    {S : Finset ι} (hno : ¬ ∃ j ∈ S, ∃ k ∉ S, 0 < M k j) {z : ι → ℝ} {c : ℝ}
    (hz : ∀ u ∈ S, c ≤ z u) : ∀ u ∈ S, c ≤ (M *ᵥ z) u := by
  push Not at hno
  have hcut2 := eq_zero_of_forall_cut_eq_zero hM fun j hj k hk ↦
    le_antisymm (hno j hj k hk) (nonneg_of_mem_doublyStochastic hM)
  intro u hu
  obtain ⟨hsum, hmul⟩ := mulVec_eq_sum_sub_of_cut_zero hM (fun a ha ↦ hcut2 u hu a ha) z
  rw [hmul]
  calc c = ∑ a ∈ S, M u a * c := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ a ∈ S, M u a * z a := Finset.sum_le_sum fun a ha ↦
        mul_le_mul_of_nonneg_left (hz a ha) (nonneg_of_mem_doublyStochastic hM)

/-- Preservation of upper bounds on `Sᶜ` under a doubly stochastic step with no cut crossing
`j ∈ S, k ∉ S`. -/
theorem mulVec_le_of_no_cut_cross {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    {S : Finset ι} (hno : ¬ ∃ j ∈ S, ∃ k ∉ S, 0 < M k j) {z : ι → ℝ} {d : ℝ}
    (hz : ∀ v ∉ S, z v ≤ d) : ∀ v ∉ S, (M *ᵥ z) v ≤ d := by
  push Not at hno
  have hcut1 : ∀ j ∈ S, ∀ k ∉ S, M k j = 0 := fun j hj k hk ↦
    le_antisymm (hno j hj k hk) (nonneg_of_mem_doublyStochastic hM)
  intro v hv
  obtain ⟨hsum, hmul⟩ :=
    mulVec_eq_sum_sub_of_cut_zero hM (T := Sᶜ) (fun a ha ↦ hcut1 a (by simpa using ha) v hv) z
  rw [hmul]
  calc ∑ a ∈ Sᶜ, M v a * z a ≤ ∑ a ∈ Sᶜ, M v a * d := Finset.sum_le_sum fun a ha ↦
        mul_le_mul_of_nonneg_left (hz a (Finset.mem_compl.mp ha))
          (nonneg_of_mem_doublyStochastic hM)
    _ = d := by rw [← Finset.sum_mul, hsum, one_mul]

end VarianceAndCutBalance

/-! ### 4. Path Cauchy–Schwarz and One-Block Variance Contraction -/

section PathCauchySchwarz

private lemma sum_fin_telescope {n : ℕ} (y : Fin (n + 1) → ℝ) {a b : Fin (n + 1)} (hab : a < b) :
    y a - y b = ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ a.val ≤ r.val ∧ r.val < b.val),
      (y r.castSucc - y r.succ) := by
  let g : ℕ → ℝ := fun q ↦ if h : q < n + 1 then y ⟨q, h⟩ else 0
  have hIco : ∀ {p q : ℕ}, p ≤ q → ∑ k ∈ Finset.Ico p q, (g k - g (k + 1)) = g p - g q := by
    intro p q hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [Finset.sum_Ico_succ_top hq, ih]; ring
  have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ a.val ≤ r.val ∧ r.val < b.val),
      (y r.castSucc - y r.succ) = ∑ k ∈ Finset.Ico a.val b.val, (g k - g (k + 1)) :=
    Finset.sum_bij (fun r _ ↦ r.val)
      (fun _ hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ let ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk
        ⟨⟨k, by omega⟩, by simp [hak, hkb], rfl⟩)
      (fun r _ ↦ by
        have h1 : r.val < n + 1 := by omega
        have h2 : r.val + 1 < n + 1 := by omega
        simp only [g, h1, h2, ↓reduceDIte]; rfl)
  rw [hbij, hIco hab.le]
  simp only [g, a.isLt, b.isLt, ↓reduceDIte, Fin.eta]

private lemma card_fin_cut_range {n : ℕ} (a b : Fin (n + 1)) :
    (Finset.univ.filter (fun r : Fin n ↦ a.val ≤ r.val ∧ r.val < b.val)).card = b.val - a.val := by
  rw [← Nat.card_Ico a.val b.val]
  exact Finset.card_bij (fun r _ ↦ r.val)
    (fun _ hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ let ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk
      ⟨⟨k, by omega⟩, by simp [hak, hkb], rfl⟩)

private lemma sum_Ico_sub_range_real (k N : ℕ) (hk : k ≤ N) :
    ∑ a ∈ Finset.range k, ∑ b ∈ Finset.Ico k N, ((b : ℝ) - (a : ℝ)) =
      (k : ℝ) * ((N : ℝ) - k) * N / 2 := by
  have hsum_range : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hcast := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two m)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one, Nat.cast_sum,
        Nat.cast_ofNat] at hcast
      linarith
  have hsum_Ico : ∑ b ∈ Finset.Ico k N, (b : ℝ) =
      ((N : ℝ) * ((N : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1)) / 2 := by
    rw [Finset.sum_Ico_eq_sub _ hk, hsum_range N, hsum_range k]; ring
  calc ∑ a ∈ Finset.range k, ∑ b ∈ Finset.Ico k N, ((b : ℝ) - (a : ℝ))
      = ∑ a ∈ Finset.range k, ((∑ b ∈ Finset.Ico k N, (b : ℝ)) - ((N - k : ℕ) : ℝ) * a) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ = (k : ℝ) * (∑ b ∈ Finset.Ico k N, (b : ℝ)) -
          ((N - k : ℕ) : ℝ) * (∑ a ∈ Finset.range k, (a : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ = (k : ℝ) * ((N : ℝ) - k) * N / 2 := by
        rw [hsum_Ico, hsum_range k, Nat.cast_sub hk]; ring

private lemma sum_fin_pair_sq_eq {N : ℕ} (y : Fin N → ℝ) (hy : ∑ j, y j = 0) :
    (N : ℝ) * ∑ j : Fin N, y j ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (y p.1 - y p.2) ^ 2 := by
  let U : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  let L : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdouble : (2 : ℝ) * (N : ℝ) * ∑ j : Fin N, y j ^ 2 =
      ∑ a : Fin N, ∑ b : Fin N, (y a - y b) ^ 2 := by
    have hexp : ∑ a : Fin N, ∑ b : Fin N, (y a - y b) ^ 2 =
        ∑ a : Fin N, ∑ b : Fin N, (y a ^ 2 - 2 * y a * y b + y b ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : ∑ a : Fin N, ∑ _b : Fin N, y a ^ 2 = (N : ℝ) * ∑ a : Fin N, y a ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ a : Fin N, ∑ b : Fin N, 2 * y a * y b = 0 := by
      calc ∑ a : Fin N, ∑ b : Fin N, 2 * y a * y b
          = ∑ a : Fin N, (2 * y a) * ∑ b : Fin N, y b :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
        _ = 0 := by simp [hy]
    have h3 : ∑ _a : Fin N, ∑ b : Fin N, y b ^ 2 = (N : ℝ) * ∑ b : Fin N, y b ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp]; simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2, h3]; ring
  have hL : ∑ p ∈ L, (y p.1 - y p.2) ^ 2 = ∑ p ∈ U, (y p.1 - y p.2) ^ 2 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun _ _ ↦ by dsimp; ring)
  have hpart : ∑ p : Fin N × Fin N, (y p.1 - y p.2) ^ 2 =
      ∑ p ∈ U ∪ L, (y p.1 - y p.2) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (U ∪ L))]
    intro p _ hpUL
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hpUL
    rw [Fin.ext (le_antisymm hpUL.2 hpUL.1), sub_self, sq, mul_zero]
  have hsymm : ∑ a : Fin N, ∑ b : Fin N, (y a - y b) ^ 2 = 2 * ∑ p ∈ U, (y p.1 - y p.2) ^ 2 := by
    rw [← Fintype.sum_prod_type', hpart,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), hL, two_mul]
  linarith

private lemma sum_fin_cut_weight_le {n : ℕ} (r : Fin n) :
    ∑ p ∈ Finset.univ.filter
        (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.val ≤ r.val ∧ r.val < p.2.val),
      ((p.2.val : ℝ) - (p.1.val : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 / 8 := by
  let N := n + 1
  let k := r.val + 1
  have hbij :
      ∑ p ∈ Finset.univ.filter
          (fun p : Fin N × Fin N ↦ p.1.val ≤ r.val ∧ r.val < p.2.val),
        ((p.2.val : ℝ) - (p.1.val : ℝ)) =
        ∑ ab ∈ (Finset.range k) ×ˢ (Finset.Ico k N), ((ab.2 : ℝ) - (ab.1 : ℝ)) :=
    Finset.sum_bij (fun p _ ↦ (p.1.val, p.2.val))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_Ico.mpr ⟨by omega, p.2.isLt⟩⟩)
      (fun _ _ _ _ hpq ↦ Prod.ext (Fin.ext (congrArg Prod.fst hpq))
        (Fin.ext (congrArg Prod.snd hpq)))
      (fun ab hab ↦ by
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        have ha' := Finset.mem_range.mp ha
        obtain ⟨hkb, hbN⟩ := Finset.mem_Ico.mp hb
        exact ⟨(⟨ab.1, by omega⟩, ⟨ab.2, hbN⟩), by simp; omega, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_product, sum_Ico_sub_range_real k N (by omega)]
  have hsq : 4 * (k : ℝ) * ((N : ℝ) - k) ≤ (N : ℝ) ^ 2 := by
    linarith [sq_nonneg (2 * (k : ℝ) - N)]
  nlinarith

/-- **Elementary path Cauchy–Schwarz inequality**: for `y : Fin (n + 1) → ℝ` with zero sum,
`∑ r : Fin n, (y r.castSucc - y r.succ) ^ 2 ≥ (8 / ((n + 1 : ℕ) : ℝ) ^ 2) * ∑ j, y j ^ 2`. -/
theorem sum_fin_succ_sub_sq_ge {n : ℕ} (y : Fin (n + 1) → ℝ) (hy : ∑ j, y j = 0) :
    (8 / ((n + 1 : ℕ) : ℝ) ^ 2) * ∑ j, y j ^ 2 ≤ ∑ r : Fin n, (y r.castSucc - y r.succ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hy0 : y 0 = 0 := by simpa using hy
    simp [hy0]
  · let N := n + 1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
    let U : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
    have hsum_U : (N : ℝ) * ∑ j : Fin N, y j ^ 2 ≤
        ∑ p ∈ U, ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ p.1.val ≤ r.val ∧ r.val < p.2.val),
          ((p.2.val : ℝ) - (p.1.val : ℝ)) * (y r.castSucc - y r.succ) ^ 2 := by
      calc (N : ℝ) * ∑ j : Fin N, y j ^ 2 = ∑ p ∈ U, (y p.1 - y p.2) ^ 2 := sum_fin_pair_sq_eq y hy
        _ ≤ ∑ p ∈ U, ((p.2.val - p.1.val : ℕ) : ℝ) *
              ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ p.1.val ≤ r.val ∧ r.val < p.2.val),
                (y r.castSucc - y r.succ) ^ 2 := Finset.sum_le_sum fun p hp ↦ by
            have hab : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            rw [sum_fin_telescope y hab]
            simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_fin_cut_range p.1 p.2] using Finset.sum_mul_sq_le_sq_mul_sq
              (Finset.univ.filter (fun r : Fin n ↦ p.1.val ≤ r.val ∧ r.val < p.2.val))
              (fun _ ↦ (1 : ℝ)) (fun r ↦ y r.castSucc - y r.succ)
        _ = ∑ p ∈ U, ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ p.1.val ≤ r.val ∧ r.val < p.2.val),
              ((p.2.val : ℝ) - (p.1.val : ℝ)) * (y r.castSucc - y r.succ) ^ 2 :=
            Finset.sum_congr rfl fun p hp ↦ by
              rw [Nat.cast_sub ((Finset.mem_filter.mp hp).2).le, Finset.mul_sum]
    have hswap :
        ∑ p ∈ U, ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ p.1.val ≤ r.val ∧ r.val < p.2.val),
            ((p.2.val : ℝ) - (p.1.val : ℝ)) * (y r.castSucc - y r.succ) ^ 2 =
          ∑ r : Fin n, (y r.castSucc - y r.succ) ^ 2 *
            ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1.val ≤ r.val ∧ r.val < p.2.val),
              ((p.2.val : ℝ) - (p.1.val : ℝ)) := by
      have hL :
          ∑ p ∈ U, ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ p.1.val ≤ r.val ∧ r.val < p.2.val),
              ((p.2.val : ℝ) - (p.1.val : ℝ)) * (y r.castSucc - y r.succ) ^ 2 =
            ∑ p : Fin N × Fin N, ∑ r : Fin n,
              if p.1.val ≤ r.val ∧ r.val < p.2.val then
                ((p.2.val : ℝ) - (p.1.val : ℝ)) * (y r.castSucc - y r.succ) ^ 2 else 0 := by
        simp only [Finset.sum_filter, U]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p.1 < p.2
        · simp [hp]
        · simp only [hp, ↓reduceIte]; symm
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp only [ite_eq_right_iff, and_imp]
          intro h1 h2; exact absurd (Fin.lt_def.mpr (h1.trans_lt h2)) hp
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    have hfinal : (N : ℝ) * ∑ j : Fin N, y j ^ 2 ≤
        ((N : ℝ) ^ 3 / 8) * ∑ r : Fin n, (y r.castSucc - y r.succ) ^ 2 := by
      calc (N : ℝ) * ∑ j : Fin N, y j ^ 2
          ≤ ∑ r : Fin n, (y r.castSucc - y r.succ) ^ 2 * ((N : ℝ) ^ 3 / 8) := by
            refine hsum_U.trans ?_; rw [hswap]
            exact Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (sum_fin_cut_weight_le r) (sq_nonneg _)
        _ = ((N : ℝ) ^ 3 / 8) * ∑ r : Fin n, (y r.castSucc - y r.succ) ^ 2 := by
            rw [← Finset.sum_mul, mul_comm]
    have hmul8 : (N : ℝ) * (8 * ∑ j : Fin N, y j ^ 2) ≤
        (N : ℝ) * ((∑ r : Fin n, (y r.castSucc - y r.succ) ^ 2) * (N : ℝ) ^ 2) := by
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hN_pos 2)]
    exact le_of_mul_le_mul_left hmul8 hN_pos

end PathCauchySchwarz

section BlockContraction

private lemma one_sub_four_div_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - 4 * a / b ≤ (1 - a / (4 * b)) ^ 2 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · have hpos : 0 ≤ a / b := div_nonneg ha hb_pos.le
    have hdiff : (1 - a / (4 * b)) ^ 2 - (1 - 4 * a / b) =
        (7 / 2 : ℝ) * (a / b) + (a / (4 * b)) ^ 2 := by field_simp [hb_pos.ne']; ring
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2) hpos, sq_nonneg (a / (4 * b))]

private lemma sum_range_sub_eq (f : ℕ → ℝ) (B : ℕ) :
    f 0 - f B = ∑ t ∈ Finset.range B, (f t - f (t + 1)) := by
  induction B with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma sum_Icc_fin_sub_sq_le {n : ℕ} (y₀ : Fin (n + 2) → ℝ) (hy₀ : Antitone y₀)
    {C : Finset (Fin (n + 1))} {rmin rmax : Fin (n + 1)} (hsub : C ⊆ Finset.Icc rmin rmax)
    (hminmax : rmin ≤ rmax) :
    ∑ r ∈ C, (y₀ r.castSucc - y₀ r.succ) ^ 2 ≤ (y₀ rmin.castSucc - y₀ rmax.succ) ^ 2 := by
  let f : ℕ → ℝ := fun q ↦ if h : q < n + 2 then y₀ ⟨q, h⟩ else 0
  have hIco : ∀ {a b : ℕ}, a ≤ b → ∑ q ∈ Finset.Ico a b, (f q - f (q + 1)) = f a - f b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hb ih => rw [Finset.sum_Ico_succ_top hb, ih]; ring
  have htel : y₀ rmin.castSucc - y₀ rmax.succ =
      ∑ r ∈ Finset.Icc rmin rmax, (y₀ r.castSucc - y₀ r.succ) := by
    have hbij : ∑ r ∈ Finset.Icc rmin rmax, (y₀ r.castSucc - y₀ r.succ) =
        ∑ q ∈ Finset.Ico rmin.val (rmax.val + 1), (f q - f (q + 1)) :=
      Finset.sum_bij (fun r _ ↦ r.val)
        (fun _ hr ↦ let ⟨h1, h2⟩ := Finset.mem_Icc.mp hr; Finset.mem_Ico.mpr ⟨h1, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun q hq ↦ let ⟨h1, h2⟩ := Finset.mem_Ico.mp hq
          ⟨⟨q, by omega⟩, Finset.mem_Icc.mpr ⟨h1, Nat.lt_succ_iff.mp h2⟩, rfl⟩)
        (fun r _ ↦ by
          have hr1 : r.val < n + 2 := by omega
          have hr2 : r.val + 1 < n + 2 := by omega
          simp only [f, hr1, hr2, ↓reduceDIte]; rfl)
    rw [hbij, hIco (by omega)]
    have hr1 : rmin.val < n + 2 := by omega
    have hr2 : rmax.val + 1 < n + 2 := by omega
    simp only [f, hr1, hr2, ↓reduceDIte]; rfl
  have hsum_sq : ∀ s : Finset (Fin (n + 1)),
      ∑ r ∈ s, (y₀ r.castSucc - y₀ r.succ) ^ 2 ≤
        (∑ r ∈ s, (y₀ r.castSucc - y₀ r.succ)) ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hrs ih =>
      rw [Finset.sum_insert hrs, Finset.sum_insert hrs]
      have hr0 : 0 ≤ y₀ r.castSucc - y₀ r.succ := sub_nonneg.mpr (hy₀ (Fin.castSucc_le_succ r))
      have hs0 : 0 ≤ ∑ r' ∈ s, (y₀ r'.castSucc - y₀ r'.succ) :=
        Finset.sum_nonneg fun r' _ ↦ sub_nonneg.mpr (hy₀ (Fin.castSucc_le_succ r'))
      nlinarith
  calc ∑ r ∈ C, (y₀ r.castSucc - y₀ r.succ) ^ 2
      ≤ ∑ r ∈ Finset.Icc rmin rmax, (y₀ r.castSucc - y₀ r.succ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ ≤ (∑ r ∈ Finset.Icc rmin rmax, (y₀ r.castSucc - y₀ r.succ)) ^ 2 := hsum_sq _
    _ = (y₀ rmin.castSucc - y₀ rmax.succ) ^ 2 := by rw [← htel]

private lemma variance_eq_zero_of_card_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : Fintype.card ι ≤ 1) {z x : ι → ℝ} (hz : ∑ i, z i = ∑ i, x i) :
    ∑ i, (z i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2 = 0 := by
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hcard1 : (Fintype.card ι : ℝ) = 1 := by exact_mod_cast le_antisymm hcard Fintype.card_pos
  refine Finset.sum_eq_zero fun i₀ _ ↦ ?_
  have hsumz : ∑ j, z j = (Fintype.card ι : ℝ) * z i₀ := by
    have hsing : ∀ j : ι, z j = z i₀ := fun j ↦ congrArg z (Subsingleton.elim j i₀)
    simp [hsing, Finset.sum_const, nsmul_eq_mul]
  rw [hcard1, one_mul] at hsumz
  rw [hcard1, inv_one, one_mul, ← hz, hsumz, sub_self, sq, mul_zero]

private lemma block_cut_fiber_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) {η : ℝ} (hη₀ : 0 < η)
    (hdiag : ∀ i, η ≤ M i i) (hpos : ∀ i j, 0 < M i j → η ≤ M i j)
    {y₀ : Fin (n + 2) → ℝ} (hy₀ : Antitone y₀) {S : Fin (n + 1) → Finset ι} (hS : Monotone S)
    {z : ι → ℝ} {tr : Fin (n + 1) → ℕ} {jr kr : Fin (n + 1) → ι}
    (hjr : ∀ r, jr r ∈ S r) (hkr : ∀ r, kr r ∉ S r)
    {t : ℕ} (hpos_t : ∀ r, tr r = t → 0 < M (kr r) (jr r))
    (hbound_t : ∀ r, tr r = t → (∀ u ∈ S r, y₀ r.castSucc ≤ z u) ∧ ∀ v ∉ S r, z v ≤ y₀ r.succ)
    (k : ι) :
    (η / 2) * ∑ r ∈ Finset.univ.filter (fun r ↦ tr r = t ∧ kr r = k),
        (y₀ r.castSucc - y₀ r.succ) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ a, ∑ b, M k a * M k b * (z a - z b) ^ 2 := by
  let C := Finset.univ.filter (fun r : Fin (n + 1) ↦ tr r = t ∧ kr r = k)
  change (η / 2) * ∑ r ∈ C, (y₀ r.castSucc - y₀ r.succ) ^ 2 ≤ _
  by_cases hne : C.Nonempty
  · let rmin := C.min' hne
    let rmax := C.max' hne
    have hmin_le_max : rmin ≤ rmax := Finset.min'_le _ rmax (Finset.max'_mem _ hne)
    obtain ⟨ht_min, hk_min⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    obtain ⟨ht_max, hk_max⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hw₁ : η ≤ ∑ u ∈ S rmin, M k u := by
      have hp := hpos_t rmin ht_min; rw [hk_min] at hp
      exact (hpos _ _ hp).trans (Finset.single_le_sum (f := fun u ↦ M k u)
        (fun u _ ↦ nonneg_of_mem_doublyStochastic hM) (hjr rmin))
    have hw₂ : η ≤ ∑ v ∈ (S rmax)ᶜ, M k v := by
      have hk_notin : k ∉ S rmax := hk_max ▸ hkr rmax
      exact (hdiag k).trans (Finset.single_le_sum (f := fun v ↦ M k v)
        (fun v _ ↦ nonneg_of_mem_doublyStochastic hM) (Finset.mem_compl.mpr hk_notin))
    have hrow_var := single_row_variance_lower_bound (w := M k) (z := z)
      (fun a ↦ nonneg_of_mem_doublyStochastic hM) (sum_row_of_mem_doublyStochastic hM k)
      (hS hmin_le_max) hw₁ hw₂ (hbound_t rmin ht_min).1
      (fun v hv ↦ (hbound_t rmax ht_max).2 v (Finset.mem_compl.mp hv))
      (hy₀ (Fin.le_def.mpr (by change rmin.val ≤ rmax.val + 1; omega)))
    have hC_le := sum_Icc_fin_sub_sq_le y₀ hy₀
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ r hr, Finset.le_max' _ r hr⟩) hmin_le_max
    exact (mul_le_mul_of_nonneg_left hC_le (div_nonneg hη₀.le zero_le_two)).trans hrow_var
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hM)
        (nonneg_of_mem_doublyStochastic hM)) (sq_nonneg _))

/-- **One-$B$-block quadratic variance contraction** (Nedić–Ozdaglar 2009):
under double stochasticity, positive self-loops `≥ η`, positive off-diagonal lower bound `η`, and
`B`-periodic strong connectivity, every `B`-step transition product `transitionProd W (m + 1) B`
contracts quadratic consensus variance by at least `1 - 4 * η / N^2 ≤ (1 - η / (4 * N^2))^2`. -/
theorem variance_transitionProd_le_of_isPeriodicStronglyConnected
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (hdiag : ∀ k i, η ≤ W k i i)
    (hpos : ∀ k i j, 0 < W k i j → η ≤ W k i j) (hconn : IsPeriodicStronglyConnected W B)
    (m : ℕ) (x : ι → ℝ) :
    let xbar := (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i
    ∑ i, ((transitionProd W (m + 1) B *ᵥ x) i - xbar) ^ 2 ≤
        (1 - 4 * η / (Fintype.card ι : ℝ) ^ 2) * ∑ i, (x i - xbar) ^ 2 ∧
      ∑ i, ((transitionProd W (m + 1) B *ᵥ x) i - xbar) ^ 2 ≤
        (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)) ^ 2 * ∑ i, (x i - xbar) ^ 2 := by
  classical
  intro xbar
  have hvar_sq_ge : ∀ x_var : ℝ, 0 ≤ x_var →
      (1 - 4 * η / (Fintype.card ι : ℝ) ^ 2) * x_var ≤
        (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)) ^ 2 * x_var := fun _ hx ↦
    mul_le_mul_of_nonneg_right (one_sub_four_div_le_sq hη₀.le (sq_nonneg _)) hx
  by_cases hcard : Fintype.card ι ≤ 1
  · rw [variance_eq_zero_of_card_le_one hcard (sum_mulVec_transitionProd hW (m + 1) B x),
      variance_eq_zero_of_card_le_one hcard rfl]
    simp
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ Fintype.card ι by omega)
    have hcard_eq : Fintype.card ι = n + 2 := by omega
    let e : ι ≃ Fin (n + 2) := Fintype.equivOfCardEq (by rw [hcard_eq, Fintype.card_fin])
    let σ : Fin (n + 2) ≃ ι := (Tuple.sortDesc (x ∘ e.symm)).trans e.symm
    let y₀ : Fin (n + 2) → ℝ := x ∘ σ
    have hy₀_anti : Antitone y₀ := by
      simpa [y₀, σ, Function.comp_assoc] using Tuple.antitone_sortDesc (x ∘ e.symm)
    let xs : ℕ → ι → ℝ := fun t ↦ transitionProd W (m + 1) t *ᵥ x
    have hxs_step : ∀ t, xs (t + 1) = W (m + 1 + t) *ᵥ xs t := fun t ↦ by
      simp [xs, transitionProd_succ, mulVec_mulVec]
    let S : Fin (n + 1) → Finset ι := fun r ↦ Finset.univ.filter fun i ↦ (σ.symm i).val ≤ r.val
    have hS_mono : Monotone S := fun r₁ r₂ hr i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans hr
    have hS_cross : ∀ r : Fin (n + 1),
        ∃ t < B, ∃ j ∈ S r, ∃ i ∉ S r, 0 < W (m + 1 + t) i j := fun r ↦ by
      have hne : (S r : Set ι).Nonempty := ⟨σ 0, by simp [S]⟩
      have hnu : (S r : Set ι) ≠ Set.univ := fun h ↦ by
        have hmem : σ (Fin.last (n + 1)) ∈ S r := by
          change σ (Fin.last (n + 1)) ∈ (S r : Set ι); rw [h]; exact Set.mem_univ _
        simp only [S, Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply,
          Fin.val_last, true_and] at hmem
        omega
      exact hconn.exists_pos_mem_notMem m hne hnu
    let tr : Fin (n + 1) → ℕ := fun r ↦ Nat.find (hS_cross r)
    have htr_lt : ∀ r, tr r < B := fun r ↦ (Nat.find_spec (hS_cross r)).1
    have htr_before : ∀ r (s : ℕ), s < tr r →
        ¬ ∃ j ∈ S r, ∃ i ∉ S r, 0 < W (m + 1 + s) i j := fun r s hs ⟨j, hj, i, hi, hw⟩ ↦
      Nat.find_min (hS_cross r) hs ⟨hs.trans (htr_lt r), j, hj, i, hi, hw⟩
    choose jr hjr kr hkr hpos_rk using fun r ↦ (Nat.find_spec (hS_cross r)).2
    have hpos_rk' : ∀ r, 0 < W (m + 1 + tr r) (kr r) (jr r) := hpos_rk
    have hbound_at_tr : ∀ r : Fin (n + 1),
        (∀ u ∈ S r, y₀ r.castSucc ≤ xs (tr r) u) ∧
          (∀ v ∉ S r, xs (tr r) v ≤ y₀ r.succ) := fun r ↦ by
      suffices h : ∀ s ≤ tr r,
          (∀ u ∈ S r, y₀ r.castSucc ≤ xs s u) ∧ (∀ v ∉ S r, xs s v ≤ y₀ r.succ) from
        h (tr r) le_rfl
      intro s hs
      induction s with
      | zero =>
        dsimp only [xs]; rw [transitionProd_zero, one_mulVec]
        refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simpa only [y₀, Function.comp_apply, Equiv.apply_symm_apply] using
            hy₀_anti (Fin.le_def.mpr (show (σ.symm u).val ≤ r.castSucc.val from hu))
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
          simpa only [y₀, Function.comp_apply, Equiv.apply_symm_apply] using
            hy₀_anti (Fin.le_def.mpr (show r.succ.val ≤ (σ.symm v).val from hv))
      | succ s ih =>
        have hs' : s < tr r := Nat.lt_of_succ_le hs
        obtain ⟨ih₁, ih₂⟩ := ih hs'.le
        rw [hxs_step s]
        exact ⟨le_mulVec_of_no_cut_cross (hW (m + 1 + s)) (htr_before r s hs') ih₁,
          mulVec_le_of_no_cut_cross (hW (m + 1 + s)) (htr_before r s hs') ih₂⟩
    let C : ℕ → ι → Finset (Fin (n + 1)) := fun t k ↦
      Finset.univ.filter fun r ↦ tr r = t ∧ kr r = k
    have hV_diff : ∑ i, (x i - xbar) ^ 2 - ∑ i, (xs B i - xbar) ^ 2 =
        ∑ t ∈ Finset.range B, ∑ k : ι,
          (1 / 2 : ℝ) * ∑ a, ∑ b, W (m + 1 + t) k a * W (m + 1 + t) k b *
            (xs t a - xs t b) ^ 2 := by
      have htel_B := sum_range_sub_eq (fun t ↦ ∑ i, (xs t i - xbar) ^ 2) B
      simp only [xs, transitionProd_zero, one_mulVec] at htel_B
      rw [htel_B]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hdiff_t := sum_sub_mean_sq_sub_mulVec_eq (hW (m + 1 + t)) (xs t)
      rw [mean_mulVec_transitionProd hW (m + 1) t x, ← hxs_step t] at hdiff_t
      rw [hdiff_t, Finset.mul_sum]
    have hpart_r : ∑ r : Fin (n + 1), (y₀ r.castSucc - y₀ r.succ) ^ 2 =
        ∑ t ∈ Finset.range B, ∑ k : ι, ∑ r ∈ C t k, (y₀ r.castSucc - y₀ r.succ) ^ 2 := by
      have hbi : ∑ r : Fin (n + 1), (y₀ r.castSucc - y₀ r.succ) ^ 2 =
          ∑ tk ∈ Finset.range B ×ˢ (Finset.univ : Finset ι),
            ∑ r ∈ Finset.univ.filter (fun r ↦ (tr r, kr r) = tk),
              (y₀ r.castSucc - y₀ r.succ) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun r _ ↦ Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (htr_lt r), Finset.mem_univ (kr r)⟩) _).symm
      rw [hbi, Finset.sum_product]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr (by ext r; simp [C, Prod.ext_iff]) fun _ _ ↦ rfl
    have hV_drop : (η / 2) * ∑ r : Fin (n + 1), (y₀ r.castSucc - y₀ r.succ) ^ 2 ≤
        ∑ i, (x i - xbar) ^ 2 - ∑ i, (xs B i - xbar) ^ 2 := by
      rw [hV_diff, hpart_r, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        block_cut_fiber_lower_bound (hW (m + 1 + t)) hη₀ (hdiag (m + 1 + t)) (hpos (m + 1 + t))
          hy₀_anti hS_mono hjr hkr (fun r ht ↦ by rw [← ht]; exact hpos_rk' r)
          (fun r ht ↦ by rw [← ht]; exact hbound_at_tr r) k
    let y : Fin (n + 2) → ℝ := fun r ↦ y₀ r - xbar
    have hy_sum : ∑ r : Fin (n + 2), y r = 0 := by
      have hsum_y₀ : ∑ r : Fin (n + 2), y₀ r = ∑ i : ι, x i := Equiv.sum_comp σ x
      have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fin, ← hcard_eq, hsum_y₀, xbar]
      rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, sub_self]
    have hy_var : ∑ r : Fin (n + 2), y r ^ 2 = ∑ i : ι, (x i - xbar) ^ 2 := by
      simpa only [y, y₀, Function.comp_apply] using Equiv.sum_comp σ (fun i ↦ (x i - xbar) ^ 2)
    have hcs := sum_fin_succ_sub_sq_ge y hy_sum
    simp only [show ∀ r : Fin (n + 1), y r.castSucc - y r.succ = y₀ r.castSucc - y₀ r.succ from
      fun r ↦ by simp only [y]; ring, hy_var] at hcs
    have hV_step : ∑ i, (xs B i - xbar) ^ 2 ≤
        (1 - 4 * η / (Fintype.card ι : ℝ) ^ 2) * ∑ i, (x i - xbar) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcs (div_nonneg hη₀.le zero_le_two)
      have hcard_cast : ((n + 2 : ℕ) : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast hcard_eq.symm
      have hconst : (η / 2) * (8 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2) =
          4 * η / (Fintype.card ι : ℝ) ^ 2 := by
        rw [show n + 1 + 1 = n + 2 by omega, hcard_cast]; ring
      rw [← mul_assoc, hconst] at hmul
      linarith
    exact ⟨hV_step, hV_step.trans (hvar_sq_ge _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩

private lemma prod_block_variance_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (hdiag : ∀ k i, η ≤ W k i i)
    (hpos : ∀ k i j, 0 < W k i j → η ≤ W k i j) (hconn : IsPeriodicStronglyConnected W B)
    (s Q : ℕ) (x : ι → ℝ) :
    let xbar := (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i
    let q := 1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)
    ∑ i, ((transitionProd W (s + 1) (Q * B) *ᵥ x) i - xbar) ^ 2 ≤
      (q ^ Q) ^ 2 * ∑ i, (x i - xbar) ^ 2 := by
  intro xbar q
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, Nat.add_comm (Q * B) B, transitionProd_add, ← mulVec_mulVec]
    have h1 := (variance_transitionProd_le_of_isPeriodicStronglyConnected hη₀ hW hdiag hpos hconn
      (s + Q * B) (transitionProd W (s + 1) (Q * B) *ᵥ x)).2
    rw [mean_mulVec_transitionProd hW (s + 1) (Q * B) x,
      show s + (Q * B) + 1 = s + 1 + Q * B by omega] at h1
    calc ∑ i, ((transitionProd W (s + 1 + Q * B) B *ᵥ
            (transitionProd W (s + 1) (Q * B) *ᵥ x)) i - xbar) ^ 2
        ≤ q ^ 2 * ∑ i, ((transitionProd W (s + 1) (Q * B) *ᵥ x) i - xbar) ^ 2 := h1
      _ ≤ q ^ 2 * ((q ^ Q) ^ 2 * ∑ i, (x i - xbar) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg q)
      _ = (q ^ (Q + 1)) ^ 2 * ∑ i, (x i - xbar) ^ 2 := by ring

private lemma q_mem_Ioo {ι : Type*} [Fintype ι] [Nonempty ι] {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    let q := 1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)
    0 < q ∧ q < 1 := by
  intro q
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hden : 4 ≤ 4 * (Fintype.card ι : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < η / (4 * (Fintype.card ι : ℝ) ^ 2) := by positivity
  have hlt : η / (4 * (Fintype.card ι : ℝ) ^ 2) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma rpow_block_bound {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {B d : ℕ} (hB : 1 ≤ B) :
    q ^ (d / B) ≤ q⁻¹ ^ 2 * (q ^ ((B : ℝ)⁻¹)) ^ d := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hexp : (d : ℝ) / B - 1 ≤ ((d / B : ℕ) : ℝ) := by
    have hmod_lt : ((d % B : ℕ) : ℝ) < (B : ℝ) := by exact_mod_cast Nat.mod_lt d hB
    have hdiv : (d : ℝ) = ((d / B : ℕ) : ℝ) * B + ((d % B : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod d B).symm.trans (by rw [mul_comm])
    rw [sub_le_iff_le_add, div_le_iff₀ hB_pos]; linarith
  have hrpow_cmp : q ^ (d / B) ≤ q ^ ((d : ℝ) / B - 1) := by
    rw [← Real.rpow_natCast q (d / B)]
    exact Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁.le hexp
  have hrpow_id : q ^ ((d : ℝ) / B - 1) = q⁻¹ * (q ^ ((B : ℝ)⁻¹)) ^ d := by
    rw [Real.rpow_sub hq₀, Real.rpow_one, ← Real.rpow_natCast (q ^ ((B : ℝ)⁻¹)) d,
      ← Real.rpow_mul hq₀.le, div_eq_inv_mul, mul_comm (B : ℝ)⁻¹ d, ← div_eq_mul_inv]
  have hinv_le : q⁻¹ ≤ q⁻¹ ^ 2 := by
    have h1 : 1 ≤ q⁻¹ := (one_le_inv₀ hq₀).mpr hq₁.le
    nlinarith
  exact (hrpow_cmp.trans_eq hrpow_id).trans (mul_le_mul_of_nonneg_right hinv_le
    (pow_nonneg (Real.rpow_nonneg hq₀.le _) d))

/-- **Multi-step variance contraction** for `timeVaryingTransition W k s` (`s ≤ k`). -/
theorem variance_timeVaryingTransition_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (hdiag : ∀ k i, η ≤ W k i i)
    (hpos : ∀ k i j, 0 < W k i j → η ≤ W k i j) (hconn : IsPeriodicStronglyConnected W B)
    {k s : ℕ} (hsk : s ≤ k) (x : ι → ℝ) :
    let xbar := (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i
    let q := 1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)
    ∑ i, ((timeVaryingTransition W k s *ᵥ x) i - xbar) ^ 2 ≤
      (q⁻¹ ^ 2 * (q ^ ((B : ℝ)⁻¹)) ^ (k - s)) ^ 2 * ∑ i, (x i - xbar) ^ 2 := by
  intro xbar q
  let Q := (k - s) / B
  let rem := (k - s) % B
  have hsplit_nat : k + 1 - s = rem + (Q * B + 1) := by
    have hdm : Q * B + rem = k - s := by
      simpa only [Q, rem, mul_comm] using Nat.div_add_mod (k - s) B
    omega
  rw [timeVaryingTransition_of_le W hsk, hsplit_nat, transitionProd_add, transitionProd_add,
    transitionProd_one, ← mulVec_mulVec, ← mulVec_mulVec]
  have hmean_s : (Fintype.card ι : ℝ)⁻¹ * ∑ i, (W s *ᵥ x) i = xbar := by
    rw [sum_mulVec_of_mem_doublyStochastic (hW s)]
  have hmean_Q : (Fintype.card ι : ℝ)⁻¹ * ∑ i, (transitionProd W (s + 1) (Q * B) *ᵥ (W s *ᵥ x)) i =
      xbar := by
    rw [mean_mulVec_transitionProd hW (s + 1) (Q * B) (W s *ᵥ x), hmean_s]
  have hrem := sum_sub_mean_sq_transitionProd_le hW (s + (Q * B + 1)) rem
    (transitionProd W (s + 1) (Q * B) *ᵥ (W s *ᵥ x))
  rw [hmean_Q] at hrem
  have hQ := prod_block_variance_le hη₀ hW hdiag hpos hconn s Q (W s *ᵥ x)
  rw [hmean_s] at hQ
  obtain ⟨hq₀, hq₁⟩ := q_mem_Ioo (ι := ι) hη₀ hη₁
  have hrate : (q ^ Q) ^ 2 ≤ (q⁻¹ ^ 2 * (q ^ ((B : ℝ)⁻¹)) ^ (k - s)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hq₀.le Q) (rpow_block_bound hq₀ hq₁ hconn.one_le) 2
  calc ∑ i, ((transitionProd W (s + (Q * B + 1)) rem *ᵥ
          (transitionProd W (s + 1) (Q * B) *ᵥ (W s *ᵥ x))) i - xbar) ^ 2
      ≤ ∑ i, ((transitionProd W (s + 1) (Q * B) *ᵥ (W s *ᵥ x)) i - xbar) ^ 2 := hrem
    _ ≤ (q ^ Q) ^ 2 * ∑ i, ((W s *ᵥ x) i - xbar) ^ 2 := hQ
    _ ≤ (q ^ Q) ^ 2 * ∑ i, (x i - xbar) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_sub_mean_sq_mulVec_le (hW s) x) (sq_nonneg _)
    _ ≤ (q⁻¹ ^ 2 * (q ^ ((B : ℝ)⁻¹)) ^ (k - s)) ^ 2 * ∑ i, (x i - xbar) ^ 2 :=
        mul_le_mul_of_nonneg_right hrate (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Nedić–Ozdaglar (2009) Proposition 1 (entrywise form)**:
for `s ≤ k`, every entry of `timeVaryingTransition W k s` converges geometrically to
`(Fintype.card ι : ℝ)⁻¹`. -/
theorem abs_timeVaryingTransition_sub_inv_card_le
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (hdiag : ∀ k i, η ≤ W k i i)
    (hpos : ∀ k i j, 0 < W k i j → η ≤ W k i j) (hconn : IsPeriodicStronglyConnected W B)
    {k s : ℕ} (hsk : s ≤ k) (i j : ι) :
    |(timeVaryingTransition W k s) i j - (Fintype.card ι : ℝ)⁻¹| ≤
      (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2))⁻¹ ^ 2 *
        ((1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)) ^ ((B : ℝ)⁻¹)) ^ (k - s) := by
  let x : ι → ℝ := Pi.single j (1 : ℝ)
  have hx_mean : (Fintype.card ι : ℝ)⁻¹ * ∑ a, x a = (Fintype.card ι : ℝ)⁻¹ := by simp [x]
  have hx_var : ∑ a, (x a - (Fintype.card ι : ℝ)⁻¹ * ∑ b, x b) ^ 2 ≤ 1 := by
    refine (sum_sub_mean_sq_le_dotProduct x).trans_eq ?_
    dsimp only [x]; rw [dotProduct_single, Pi.single_eq_same, mul_one]
  have hsingle : ((timeVaryingTransition W k s) i j - (Fintype.card ι : ℝ)⁻¹) ^ 2 ≤
      ∑ a, ((timeVaryingTransition W k s *ᵥ x) a - (Fintype.card ι : ℝ)⁻¹ * ∑ b, x b) ^ 2 := by
    rw [hx_mean, show (timeVaryingTransition W k s) i j = (timeVaryingTransition W k s *ᵥ x) i by
      simp [x, mulVec_single]]
    exact Finset.single_le_sum
      (f := fun a ↦ ((timeVaryingTransition W k s *ᵥ x) a - (Fintype.card ι : ℝ)⁻¹) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hvar := variance_timeVaryingTransition_le hη₀ hη₁ hW hdiag hpos hconn hsk x
  set C := (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2))⁻¹ ^ 2 *
    ((1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)) ^ ((B : ℝ)⁻¹)) ^ (k - s)
  obtain ⟨hq₀, _⟩ := q_mem_Ioo (ι := ι) hη₀ hη₁
  have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) (pow_nonneg (Real.rpow_nonneg hq₀.le _) _)
  have hsq : |(timeVaryingTransition W k s) i j - (Fintype.card ι : ℝ)⁻¹| ^ 2 ≤ C ^ 2 := by
    rw [sq_abs]
    calc ((timeVaryingTransition W k s) i j - (Fintype.card ι : ℝ)⁻¹) ^ 2
        ≤ ∑ a, ((timeVaryingTransition W k s *ᵥ x) a - (Fintype.card ι : ℝ)⁻¹ * ∑ b, x b) ^ 2 :=
          hsingle
      _ ≤ C ^ 2 * ∑ a, (x a - (Fintype.card ι : ℝ)⁻¹ * ∑ b, x b) ^ 2 := hvar
      _ ≤ C ^ 2 * 1 := mul_le_mul_of_nonneg_left hx_var (sq_nonneg C)
      _ = C ^ 2 := mul_one _
  exact le_of_sq_le_sq hsq hC_nn

/-- **Nedić–Ozdaglar (2009) Proposition 1 (lifted `PiLp 2` Kronecker form)**:
for any real inner product space `E`, `y : PiLp 2 fun _ : ι ↦ E`, and `s ≤ k`,
`‖kronIdMap (timeVaryingTransition W k s - completeConsensus ι) y‖ ≤ C(k - s) * ‖y‖`. -/
theorem norm_kronIdMap_timeVaryingTransition_sub_le
    {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hW : ∀ k, W k ∈ doublyStochastic ℝ ι) (hdiag : ∀ k i, η ≤ W k i i)
    (hpos : ∀ k i j, 0 < W k i j → η ≤ W k i j) (hconn : IsPeriodicStronglyConnected W B)
    {k s : ℕ} (hsk : s ≤ k) (y : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap (timeVaryingTransition W k s - completeConsensus ι) y‖ ≤
      (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2))⁻¹ ^ 2 *
        ((1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)) ^ ((B : ℝ)⁻¹)) ^ (k - s) * ‖y‖ := by
  let Φ := timeVaryingTransition W k s
  let M := Φ - completeConsensus ι
  set C := (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2))⁻¹ ^ 2 *
    ((1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)) ^ ((B : ℝ)⁻¹)) ^ (k - s)
  obtain ⟨hq₀, _⟩ := q_mem_Ioo (ι := ι) hη₀ hη₁
  have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) (pow_nonneg (Real.rpow_nonneg hq₀.le _) _)
  have hHerm : (C ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_sub, transpose_smul, transpose_one,
      transpose_mul, transpose_transpose]
  have hPSD : (C ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      sub_nonneg]
    have hMx : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) =
        ∑ i, ((Φ *ᵥ x) i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2 := by
      simp only [M, sub_mulVec, completeConsensus_mulVec_apply, dotProduct, Pi.sub_apply, sq]
    rw [hMx]
    have hvar : ∑ i, ((Φ *ᵥ x) i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2 ≤
        C ^ 2 * ∑ i, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2 :=
      variance_timeVaryingTransition_le hη₀ hη₁ hW hdiag hpos hconn hsk x
    exact hvar.trans (mul_le_mul_of_nonneg_left (sum_sub_mean_sq_le_dotProduct x) (sq_nonneg C))
  exact norm_kronIdMap_le_of_mul_transpose hC_nn hPSD y

end BlockContraction

/-! ### 5. Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Time-varying periodic lazy symmetric doubly stochastic sequence on `Fin 3` with period `B = 2`
and uniform positive lower bound `η = 1 / 2`: even steps average `{0, 1}` while keeping `2` fixed,
and odd steps average `{1, 2}` while keeping `0` fixed. -/
noncomputable def lazyPeriodicFinThree (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if Even k then
    Matrix.of fun i j ↦
      if i = 2 ∧ j = 2 then 1 else if i ≠ 2 ∧ j ≠ 2 then 1 / 2 else 0
  else
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i ≠ 0 ∧ j ≠ 0 then 1 / 2 else 0

theorem lazyPeriodicFinThree_def (k : ℕ) :
    lazyPeriodicFinThree k =
      if Even k then
        Matrix.of fun i j ↦
          if i = 2 ∧ j = 2 then 1 else if i ≠ 2 ∧ j ≠ 2 then 1 / 2 else 0
      else
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then 1 else if i ≠ 0 ∧ j ≠ 0 then 1 / 2 else 0 := rfl

/-- Positive witness: `lazyPeriodicFinThree` satisfies every hypothesis of the Nedić–Ozdaglar
theorem with `η = 1 / 2` and `B = 2` (despite failing `B = 1`), and achieves explicit exponential
decay of `timeVaryingTransition` and `kronIdMap`. -/
theorem lazyPeriodicFinThree_properties {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    (∀ k, lazyPeriodicFinThree k ∈ doublyStochastic ℝ (Fin 3)) ∧
      (∀ k i, (1 / 2 : ℝ) ≤ lazyPeriodicFinThree k i i) ∧
      (∀ k i j, 0 < lazyPeriodicFinThree k i j → (1 / 2 : ℝ) ≤ lazyPeriodicFinThree k i j) ∧
      IsPeriodicStronglyConnected lazyPeriodicFinThree 2 ∧
      ¬ IsPeriodicStronglyConnected lazyPeriodicFinThree 1 ∧
      (∀ {k s : ℕ}, s ≤ k → ∀ i j : Fin 3,
        |(timeVaryingTransition lazyPeriodicFinThree k s) i j - (3 : ℝ)⁻¹| ≤
          (71 / 72 : ℝ)⁻¹ ^ 2 * ((71 / 72 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (k - s)) ∧
      (∀ {k s : ℕ}, s ≤ k → ∀ y : PiLp 2 fun _ : Fin 3 ↦ E,
        ‖kronIdMap (timeVaryingTransition lazyPeriodicFinThree k s - completeConsensus (Fin 3)) y‖ ≤
          (71 / 72 : ℝ)⁻¹ ^ 2 * ((71 / 72 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (k - s) * ‖y‖) := by
  have hW : ∀ k, lazyPeriodicFinThree k ∈ doublyStochastic ℝ (Fin 3) := fun k ↦ by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hk : Even k <;>
        simp only [lazyPeriodicFinThree, hk, ↓reduceIte, Matrix.of_apply] <;> split_ifs <;> norm_num
    · by_cases hk : Even k <;> fin_cases i <;>
        norm_num [lazyPeriodicFinThree, hk, Fin.sum_univ_three]
    · by_cases hk : Even k <;> fin_cases j <;>
        norm_num [lazyPeriodicFinThree, hk, Fin.sum_univ_three]
  have hdiag : ∀ k i, (1 / 2 : ℝ) ≤ lazyPeriodicFinThree k i i := fun k i ↦ by
    by_cases hk : Even k <;>
      simp only [lazyPeriodicFinThree, hk, ↓reduceIte, Matrix.of_apply] <;>
      split_ifs <;> norm_num <;> tauto
  have hpos : ∀ k i j, 0 < lazyPeriodicFinThree k i j →
      (1 / 2 : ℝ) ≤ lazyPeriodicFinThree k i j := fun k i j hij ↦ by
    by_cases hk : Even k <;>
      simp only [lazyPeriodicFinThree, hk, ↓reduceIte, Matrix.of_apply] at hij ⊢ <;>
      split_ifs at hij ⊢ <;> linarith
  have hconn : IsPeriodicStronglyConnected lazyPeriodicFinThree 2 := by
    refine ⟨by norm_num, fun k u v ↦ ?_⟩
    set D := Digraph.ofArcSet
      {(j, i) | ∃ l ∈ Finset.Icc 1 2, 0 < lazyPeriodicFinThree (k + l) i j}
    have hstep : ∀ {a b : Fin 3},
        (0 < lazyPeriodicFinThree (k + 1) b a ∨ 0 < lazyPeriodicFinThree (k + 2) b a) →
          D.Adj a b := fun h ↦ by
      simp only [D, Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc]
      rcases h with h1 | h2
      · exact ⟨1, ⟨le_rfl, by norm_num⟩, h1⟩
      · exact ⟨2, ⟨by norm_num, le_rfl⟩, h2⟩
    have hev2 : Even (k + 1) → ¬ Even (k + 2) := fun he ↦ by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.even_add_one]; exact not_not.mpr he
    have hnot2 : ¬ Even (k + 1) → Even (k + 2) := fun ho ↦ by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.even_add_one]; exact ho
    have h01 : D.Adj 0 1 := hstep (by
      by_cases he : Even (k + 1)
      · exact Or.inl (by norm_num [lazyPeriodicFinThree, he])
      · exact Or.inr (by norm_num [lazyPeriodicFinThree, hnot2 he]))
    have h10 : D.Adj 1 0 := hstep (by
      by_cases he : Even (k + 1)
      · exact Or.inl (by norm_num [lazyPeriodicFinThree, he])
      · exact Or.inr (by norm_num [lazyPeriodicFinThree, hnot2 he]))
    have h12 : D.Adj 1 2 := hstep (by
      by_cases he : Even (k + 1)
      · exact Or.inr (by norm_num [lazyPeriodicFinThree, hev2 he])
      · exact Or.inl (by norm_num [lazyPeriodicFinThree, he]))
    have h21 : D.Adj 2 1 := hstep (by
      by_cases he : Even (k + 1)
      · exact Or.inr (by norm_num [lazyPeriodicFinThree, hev2 he])
      · exact Or.inl (by norm_num [lazyPeriodicFinThree, he]))
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact Relation.ReflTransGen.single h10
    · exact .refl
    · exact Relation.ReflTransGen.single h12
    · exact (Relation.ReflTransGen.single h21).tail h10
    · exact Relation.ReflTransGen.single h21
    · exact .refl
  have hnot1 : ¬ IsPeriodicStronglyConnected lazyPeriodicFinThree 1 := by
    intro h1
    have hreach := h1.isStronglyConnected 1 2 0
    have hno : ∀ u, (Digraph.ofArcSet
        {(j, i) | ∃ l ∈ Finset.Icc 1 1, 0 < lazyPeriodicFinThree (1 + l) i j}).Adj 2 u →
        u = 2 := by
      intro u hu
      simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc] at hu
      obtain ⟨l, ⟨hl1, hl1'⟩, hlpos⟩ := hu
      obtain rfl : l = 1 := le_antisymm hl1' hl1
      have hev : Even (1 + 1) := by decide
      fin_cases u <;> (try rfl) <;> norm_num [lazyPeriodicFinThree, hev] at hlpos
    have hstay : ∀ {a b : Fin 3}, Relation.ReflTransGen (Digraph.ofArcSet
        {(j, i) | ∃ l ∈ Finset.Icc 1 1, 0 < lazyPeriodicFinThree (1 + l) i j}).Adj a b →
        a = 2 → b = 2 := by
      intro a b hab
      induction hab with
      | refl => exact id
      | tail _ hbc ih => exact fun ha ↦ hno _ (ih ha ▸ hbc)
    exact absurd (hstay hreach rfl) (by decide)
  have hnorm_num : (1 : ℝ) - (1 / 2 : ℝ) / (4 * ((Fintype.card (Fin 3) : ℝ) ^ 2)) = 71 / 72 := by
    norm_num
  have hcard3 : (Fintype.card (Fin 3) : ℝ)⁻¹ = (3 : ℝ)⁻¹ := by norm_num
  refine ⟨hW, hdiag, hpos, hconn, hnot1, fun hsk i j ↦ ?_, fun hsk y ↦ ?_⟩
  · simpa only [hnorm_num, hcard3, Nat.cast_ofNat] using
      abs_timeVaryingTransition_sub_inv_card_le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        hW hdiag hpos hconn hsk i j
  · simpa only [hnorm_num, Nat.cast_ofNat] using
      norm_kronIdMap_timeVaryingTransition_sub_le (E := E) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) hW hdiag hpos hconn hsk y

/-- Constant `Fin 2` swap matrix `[[0, 1], [1, 0]]` swapping `0 ↔ 1` without self-loops. -/
noncomputable def swapFinTwo (_k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

theorem swapFinTwo_def (k : ℕ) :
    swapFinTwo k = Matrix.of fun i j ↦ if i ≠ j then 1 else 0 := rfl

/-- **Sharpness of positive self-loops**: `swapFinTwo` is doubly stochastic, satisfies the
`η = 1 / 2` positive-entry bound and `B = 1` periodic strong connectivity, yet lacks positive
self-loops and never converges:
`|(timeVaryingTransition swapFinTwo (2 * m) 0) 0 0 - 1 / 2| = 1 / 2` for all `m`. -/
theorem swapFinTwo_sharpness :
    (∀ k, swapFinTwo k ∈ doublyStochastic ℝ (Fin 2)) ∧
      (∀ k i j, 0 < swapFinTwo k i j → (1 / 2 : ℝ) ≤ swapFinTwo k i j) ∧
      IsPeriodicStronglyConnected swapFinTwo 1 ∧
      (∀ k i, swapFinTwo k i i = 0) ∧
      (∀ m : ℕ, |(timeVaryingTransition swapFinTwo (2 * m) 0) 0 0 - 1 / 2| = 1 / 2) := by
  have hW : ∀ k, swapFinTwo k ∈ doublyStochastic ℝ (Fin 2) := fun k ↦ by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by simp only [swapFinTwo, Matrix.of_apply]; split_ifs <;> norm_num,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [swapFinTwo, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [swapFinTwo, Fin.sum_univ_two]
  have hpos : ∀ k i j, 0 < swapFinTwo k i j → (1 / 2 : ℝ) ≤ swapFinTwo k i j :=
    fun k i j hij ↦ by
      simp only [swapFinTwo, Matrix.of_apply] at hij ⊢; split_ifs at hij ⊢ <;> linarith
  have hconn : IsPeriodicStronglyConnected swapFinTwo 1 := by
    refine ⟨le_rfl, fun k u v ↦ ?_⟩
    set D := Digraph.ofArcSet {(j, i) | ∃ l ∈ Finset.Icc 1 1, 0 < swapFinTwo (k + l) i j}
    have h01 : D.Adj 0 1 := by
      simp only [D, Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc]
      exact ⟨1, ⟨le_rfl, le_rfl⟩, by norm_num [swapFinTwo]⟩
    have h10 : D.Adj 1 0 := by
      simp only [D, Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc]
      exact ⟨1, ⟨le_rfl, le_rfl⟩, by norm_num [swapFinTwo]⟩
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h10
    · exact .refl
  have hdiag0 : ∀ k i, swapFinTwo k i i = 0 := fun k i ↦ by simp [swapFinTwo]
  have hsq : swapFinTwo 0 * swapFinTwo 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [swapFinTwo, Matrix.mul_apply, Fin.sum_univ_two]
  have hconst : ∀ s d, transitionProd swapFinTwo s d = (swapFinTwo 0) ^ d := by
    intro s d
    induction d with
    | zero => simp
    | succ d ih => rw [transitionProd_succ, ih, pow_succ']; rfl
  have hpow : ∀ m : ℕ, (swapFinTwo 0) ^ (2 * m) = 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, ih, one_mul, sq, hsq]
  refine ⟨hW, hpos, hconn, hdiag0, fun m ↦ ?_⟩
  rw [timeVaryingTransition_of_le swapFinTwo (Nat.zero_le _), Nat.sub_zero, hconst, pow_succ',
    hpow, Matrix.mul_one]
  norm_num [swapFinTwo]

end Witnesses

end Matrix
