module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Contiguous Runs on One-Indexed Infinite Words

This module develops maximal contiguous runs on `1`-indexed infinite sequences `x : ℕ → α`
(indexing positive positions `1, 2, 3, ...`) over an arbitrary alphabet `α`:

1. **Finite-run sequences (`InfiniteWord.HasFiniteRuns`)**:
   sequences whose adjacent values change infinitely often (`∀ m ≥ 1, ∃ k ≥ m, x (k + 1) ≠ x k`),
   with parity-alternation criteria `HasFiniteRuns.of_even_ne_odd` and
   `HasFiniteRuns.of_odd_ne_even`.
2. **Run endpoints (`InfiniteWord.runEnd`), run starts (`InfiniteWord.runStart`), and run lengths
   (`InfiniteWord.runLength`)**:
   unconditional well-foundedness via `sInf` (`runEnd x 0 = 0`, strictly increasing `runEnd x` and
   `runStart x`, `runLength x n ≥ 1` for `n ≥ 1`, and `∑ i ∈ Finset.Icc 1 n, runLength x i =
   runEnd x n`), constant-value and boundary-change laws under `HasFiniteRuns x`, and the
   axiomatic uniqueness theorems `runEnd_eq_of_spec` and `runEnd_eq_of_spec'`.
3. **Run values (`InfiniteWord.runVal`), run sums (`InfiniteWord.runSum`), and two-valued
   alternation**:
   run-wise constant values `runVal x (n + 1) ≠ runVal x n`, `AddCommMonoid` run sums
   `runSum x n = runLength x n • runVal x n` (and `runLength x n * runVal x n` on `ℕ`), prefix-sum
   partition `∑ i ∈ Finset.Icc 1 n, runSum x i = ∑ j ∈ Finset.Icc 1 (runEnd x n), x j`, and exact
   parity formulas for two-valued sequences.
4. **Inverse run-index function (`InfiniteWord.runIndex`)**:
   the least run index `t ≥ 1` with `m ≤ runEnd x t`, interval containment `runStart x (runIndex x
   m) ≤ m ≤ runEnd x (runIndex x m)`, left-inverse identity `runIndex x (runEnd x n) = n`, step
   recurrence, and jump-counting formula `runIndex x m = 1 + ∑ j ∈ Finset.Ico 1 m, ...`.
5. **Concrete witnesses**:
   exact evaluations on the alternating Boolean word `n ↦ decide (n % 2 = 1)` and a period-`4`
   two-run `{1, 2}` word, together with refutation of `HasFiniteRuns` on the constant word.

## Main declarations

* `InfiniteWord.HasFiniteRuns`, `InfiniteWord.hasFiniteRuns_def`, `InfiniteWord.hasFiniteRuns_iff`,
  `InfiniteWord.HasFiniteRuns.of_even_ne_odd`, `InfiniteWord.HasFiniteRuns.of_odd_ne_even`.
* `InfiniteWord.runEnd`, `InfiniteWord.runEnd_def`, `InfiniteWord.runEnd_zero`,
  `InfiniteWord.runEnd_strictMono`, `InfiniteWord.lt_runEnd_succ`, `InfiniteWord.le_runEnd`,
  `InfiniteWord.runEnd_pos`, `InfiniteWord.ne_succ_runEnd`, `InfiniteWord.eq_of_lt_runEnd_le`,
  `InfiniteWord.eq_of_mem_Icc_runEnd`, `InfiniteWord.ne_succ_runEnd_of_mem_Icc`,
  `InfiniteWord.runEnd_eq_of_spec`, `InfiniteWord.runEnd_eq_of_spec'`.
* `InfiniteWord.runStart`, `InfiniteWord.runStart_def`, `InfiniteWord.runStart_zero`,
  `InfiniteWord.runStart_succ`, `InfiniteWord.runStart_eq_add_one`,
  `InfiniteWord.runStart_le_runEnd`, `InfiniteWord.runStart_strictMono`,
  `InfiniteWord.eq_of_mem_Icc_runStart_runEnd`, `InfiniteWord.ne_succ_runEnd_runStart`.
* `InfiniteWord.runLength`, `InfiniteWord.runLength_def`, `InfiniteWord.runLength_zero`,
  `InfiniteWord.runLength_succ`, `InfiniteWord.runLength_eq_sub_add_one`,
  `InfiniteWord.runLength_pos`, `InfiniteWord.sum_runLength_eq_runEnd`.
* `InfiniteWord.runVal`, `InfiniteWord.runVal_def`, `InfiniteWord.runVal_zero`,
  `InfiniteWord.runVal_succ`, `InfiniteWord.runVal_succ_ne`, `InfiniteWord.runSum`,
  `InfiniteWord.runSum_def`, `InfiniteWord.runSum_zero`, `InfiniteWord.runSum_eq_sum`,
  `InfiniteWord.runSum_eq_nsmul`, `InfiniteWord.runSum_nat_eq_mul`,
  `InfiniteWord.sum_runSum_eq_sum`.
* `InfiniteWord.runVal_two_valued_odd`, `InfiniteWord.runVal_two_valued_even`,
  `InfiniteWord.runSum_two_valued_odd`, `InfiniteWord.runSum_two_valued_even`,
  `InfiniteWord.runSum_one_two_odd`, `InfiniteWord.runSum_one_two_even`.
* `InfiniteWord.runIndex`, `InfiniteWord.runIndex_def`, `InfiniteWord.runIndex_pos`,
  `InfiniteWord.le_runEnd_runIndex`, `InfiniteWord.runEnd_sub_one_lt_runIndex`,
  `InfiniteWord.mem_Icc_runStart_runEnd_runIndex`, `InfiniteWord.runIndex_le_iff`,
  `InfiniteWord.runIndex_one`, `InfiniteWord.runIndex_runEnd`,
  `InfiniteWord.runIndex_succ_eq_self`, `InfiniteWord.runIndex_succ_eq_succ`,
  `InfiniteWord.runIndex_eq_one_add_sum`.

## References

* Jeffrey Shallit, *Cloitre's Self-Generating Sequence*, arXiv:2501.00784 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace InfiniteWord

/-! ### 1. Finite-Run Sequences -/

section FiniteRuns

variable {α : Type*}

/-- A `1`-indexed sequence `x : ℕ → α` has finite runs if every positive index `m ≥ 1` is
followed by some index `k ≥ m` where `x (k + 1) ≠ x k`. -/
def HasFiniteRuns (x : ℕ → α) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ≤ k ∧ x (k + 1) ≠ x k

/-- Definitional unfolding of `HasFiniteRuns`. -/
theorem hasFiniteRuns_def (x : ℕ → α) :
    HasFiniteRuns x = ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ≤ k ∧ x (k + 1) ≠ x k := (rfl)

/-- Characterization of `HasFiniteRuns`. -/
theorem hasFiniteRuns_iff {x : ℕ → α} :
    HasFiniteRuns x ↔ ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ≤ k ∧ x (k + 1) ≠ x k := Iff.rfl

/-- If `x (2 * m) ≠ x (2 * m + 1)` for all `m ≥ 1`, then `x` has finite runs. -/
theorem HasFiniteRuns.of_even_ne_odd {x : ℕ → α}
    (h : ∀ m : ℕ, 1 ≤ m → x (2 * m) ≠ x (2 * m + 1)) : HasFiniteRuns x :=
  fun m hm ↦ ⟨2 * m, by omega, (h m hm).symm⟩

/-- If `x (2 * m - 1) ≠ x (2 * m)` for all `m ≥ 1`, then `x` has finite runs. -/
theorem HasFiniteRuns.of_odd_ne_even {x : ℕ → α}
    (h : ∀ m : ℕ, 1 ≤ m → x (2 * m - 1) ≠ x (2 * m)) : HasFiniteRuns x := by
  intro m hm
  refine ⟨2 * m - 1, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact (h m hm).symm

end FiniteRuns

/-! ### 2. Run Endpoints, Starts, and Lengths -/

section RunEndpoints

variable {α : Type*}

/-- The `n`-th run endpoint `runEnd x n` of a `1`-indexed sequence `x : ℕ → α`, with
`runEnd x 0 = 0` and `runEnd x (n + 1)` defined as the least `k > runEnd x n` where `x` jumps (or
`runEnd x n + 1` if no jump occurs past `runEnd x n`). -/
noncomputable def runEnd (x : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {k : ℕ | runEnd x n < k ∧
      (x (k + 1) ≠ x k ∨ ¬ ∃ j : ℕ, runEnd x n < j ∧ x (j + 1) ≠ x j)}

/-- Definitional unfolding of `runEnd`. -/
theorem runEnd_def (x : ℕ → α) (n : ℕ) :
    runEnd x n = match n with
      | 0 => 0
      | m + 1 => sInf {k : ℕ | runEnd x m < k ∧
          (x (k + 1) ≠ x k ∨ ¬ ∃ j : ℕ, runEnd x m < j ∧ x (j + 1) ≠ x j)} := by
  cases n <;> rfl

/-- Recursive unfolding of `runEnd x (n + 1)`. -/
theorem runEnd_succ (x : ℕ → α) (n : ℕ) :
    runEnd x (n + 1) = sInf {k : ℕ | runEnd x n < k ∧
      (x (k + 1) ≠ x k ∨ ¬ ∃ j : ℕ, runEnd x n < j ∧ x (j + 1) ≠ x j)} := (rfl)

/-- The `0`-th run endpoint is `0`. -/
@[simp, grind =]
theorem runEnd_zero (x : ℕ → α) : runEnd x 0 = 0 := (rfl)

private lemma runEnd_set_nonempty (x : ℕ → α) (n : ℕ) :
    {k : ℕ | runEnd x n < k ∧
      (x (k + 1) ≠ x k ∨ ¬ ∃ j : ℕ, runEnd x n < j ∧ x (j + 1) ≠ x j)}.Nonempty := by
  classical
  by_cases h : ∃ j : ℕ, runEnd x n < j ∧ x (j + 1) ≠ x j
  · obtain ⟨j, hj1, hj2⟩ := h
    exact ⟨j, hj1, Or.inl hj2⟩
  · exact ⟨runEnd x n + 1, Nat.lt_succ_self _, Or.inr h⟩

/-- Every run endpoint strictly precedes the next: `runEnd x n < runEnd x (n + 1)`. -/
theorem lt_runEnd_succ (x : ℕ → α) (n : ℕ) : runEnd x n < runEnd x (n + 1) :=
  (Nat.sInf_mem (runEnd_set_nonempty x n)).1

/-- The run-endpoint sequence `runEnd x` is strictly increasing on `ℕ`. -/
theorem runEnd_strictMono (x : ℕ → α) : StrictMono (runEnd x) :=
  strictMono_nat_of_lt_succ (lt_runEnd_succ x)

/-- The run-endpoint sequence `runEnd x` is monotone on `ℕ`. -/
theorem runEnd_mono (x : ℕ → α) : Monotone (runEnd x) :=
  (runEnd_strictMono x).monotone

/-- Every run index `n` satisfies `n ≤ runEnd x n`. -/
theorem le_runEnd (x : ℕ → α) (n : ℕ) : n ≤ runEnd x n :=
  (runEnd_strictMono x).id_le n

/-- Every positive run index `n ≥ 1` has a positive endpoint `1 ≤ runEnd x n`. -/
theorem runEnd_pos (x : ℕ → α) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ runEnd x n :=
  hn.trans (le_runEnd x n)

/-- Under `HasFiniteRuns x`, `runEnd x (n + 1)` is the least `k > runEnd x n` with
`x (k + 1) ≠ x k`. -/
theorem runEnd_succ_eq_sInf {x : ℕ → α} (hx : HasFiniteRuns x) (n : ℕ) :
    runEnd x (n + 1) = sInf {k : ℕ | runEnd x n < k ∧ x (k + 1) ≠ x k} := by
  have hex : ∃ j : ℕ, runEnd x n < j ∧ x (j + 1) ≠ x j := by
    obtain ⟨j, hj1, hj2⟩ := hx (runEnd x n + 1) (by omega)
    exact ⟨j, by omega, hj2⟩
  rw [runEnd_succ]
  congr 1
  ext k
  simp [hex]

/-- Under `HasFiniteRuns x`, `x` changes value immediately after every positive run endpoint
`runEnd x n`. -/
theorem ne_succ_runEnd {x : ℕ → α} (hx : HasFiniteRuns x) {n : ℕ} (hn : 1 ≤ n) :
    x (runEnd x n + 1) ≠ x (runEnd x n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hex : ∃ j : ℕ, runEnd x m < j ∧ x (j + 1) ≠ x j := by
    obtain ⟨j, hj1, hj2⟩ := hx (runEnd x m + 1) (by omega)
    exact ⟨j, by omega, hj2⟩
  have hmem := Nat.sInf_mem (s := {k : ℕ | runEnd x m < k ∧ x (k + 1) ≠ x k}) hex
  rw [← runEnd_succ_eq_sInf hx m] at hmem
  exact hmem.2

/-- Under `HasFiniteRuns x`, `x` is constant on the half-open interval
`(runEnd x n, runEnd x (n + 1)]`. -/
theorem eq_of_lt_runEnd_le {x : ℕ → α} (hx : HasFiniteRuns x) {n j : ℕ}
    (hj1 : runEnd x n < j) (hj2 : j ≤ runEnd x (n + 1)) : x j = x (runEnd x n + 1) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hj1) with rfl | hlt
    · rfl
    · have hkeq : x (k + 1) = x k := by
        by_contra hne
        have hs : runEnd x (n + 1) ≤ k := by
          rw [runEnd_succ_eq_sInf hx n]
          exact Nat.sInf_le ⟨hlt, hne⟩
        omega
      exact hkeq.trans (ih hlt (by omega))

/-- Under `HasFiniteRuns x`, `x` is constant on `[runEnd x (n - 1) + 1, runEnd x n]` for every
`n ≥ 1`. -/
theorem eq_of_mem_Icc_runEnd {x : ℕ → α} (hx : HasFiniteRuns x) {n j : ℕ} (hn : 1 ≤ n)
    (hj1 : runEnd x (n - 1) + 1 ≤ j) (hj2 : j ≤ runEnd x n) : x j = x (runEnd x (n - 1) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  exact eq_of_lt_runEnd_le hx hj1 hj2

/-- Under `HasFiniteRuns x`, `x (runEnd x n + 1)` differs from the run value
`x (runEnd x (n - 1) + 1)` for every `n ≥ 1`. -/
theorem ne_succ_runEnd_of_mem_Icc {x : ℕ → α} (hx : HasFiniteRuns x) {n : ℕ} (hn : 1 ≤ n) :
    x (runEnd x n + 1) ≠ x (runEnd x (n - 1) + 1) := by
  have hle : runEnd x (n - 1) + 1 ≤ runEnd x n := by
    have hlt := lt_runEnd_succ x (n - 1)
    rw [Nat.sub_add_cancel hn] at hlt
    exact hlt
  rw [← eq_of_mem_Icc_runEnd hx hn hle le_rfl]
  exact ne_succ_runEnd hx hn

/-- Axiomatic uniqueness of `runEnd x`: any strictly increasing sequence `f : ℕ → ℕ` with `f 0 = 0`
such that `x` is constant on `[f (n - 1) + 1, f n]` and jumps at `f n + 1` equals `runEnd x`. -/
theorem runEnd_eq_of_spec {x : ℕ → α} {f : ℕ → ℕ}
    (hf0 : f 0 = 0)
    (hf_lt : ∀ n, f n < f (n + 1))
    (hf_ne : ∀ n, 1 ≤ n → x (f n + 1) ≠ x (f (n - 1) + 1))
    (hf_eq : ∀ n j, 1 ≤ n → f (n - 1) + 1 ≤ j → j ≤ f n → x j = x (f (n - 1) + 1)) :
    ∀ n, runEnd x n = f n := by
  intro n
  induction n with
  | zero => exact hf0.symm
  | succ m ih =>
    have hjump : x (f (m + 1) + 1) ≠ x (f (m + 1)) := by
      have h1 := hf_ne (m + 1) (by omega)
      have h2 := hf_eq (m + 1) (f (m + 1)) (by omega) (by simpa using Nat.succ_le_of_lt (hf_lt m))
        le_rfl
      simpa [h2] using h1
    have hle : runEnd x (m + 1) ≤ f (m + 1) := by
      rw [runEnd_succ]
      exact Nat.sInf_le ⟨ih ▸ hf_lt m, Or.inl hjump⟩
    refine le_antisymm hle ?_
    by_contra! hlt
    set k := runEnd x (m + 1)
    have hex : ∃ j : ℕ, runEnd x m < j ∧ x (j + 1) ≠ x j :=
      ⟨f (m + 1), ih ▸ hf_lt m, hjump⟩
    have hk_mem := Nat.sInf_mem (runEnd_set_nonempty x m)
    change runEnd x m < k ∧ (x (k + 1) ≠ x k ∨ ¬ ∃ j : ℕ, runEnd x m < j ∧ x (j + 1) ≠ x j)
      at hk_mem
    have hkne : x (k + 1) ≠ x k := hk_mem.2.resolve_right (not_not.2 hex)
    have hk1 : x k = x (f m + 1) :=
      hf_eq (m + 1) k (by omega) (by simpa [ih] using hk_mem.1) hlt.le
    have hk2 : x (k + 1) = x (f m + 1) :=
      hf_eq (m + 1) (k + 1) (by omega) (by simpa [ih] using Nat.le_succ_of_le hk_mem.1) hlt
    exact hkne (hk2.trans hk1.symm)

/-- Variant of `runEnd_eq_of_spec` requiring constancy of `x` only on `[f (n - 1) + 2, f n]`. -/
theorem runEnd_eq_of_spec' {x : ℕ → α} {f : ℕ → ℕ}
    (hf0 : f 0 = 0)
    (hf_lt : ∀ n, f n < f (n + 1))
    (hf_ne : ∀ n, 1 ≤ n → x (f n + 1) ≠ x (f (n - 1) + 1))
    (hf_eq : ∀ n j, 1 ≤ n → f (n - 1) + 2 ≤ j → j ≤ f n → x j = x (f (n - 1) + 1)) :
    ∀ n, runEnd x n = f n := by
  refine runEnd_eq_of_spec hf0 hf_lt hf_ne fun n j hn hj1 hj2 ↦ ?_
  rcases eq_or_lt_of_le hj1 with rfl | hlt
  · rfl
  · exact hf_eq n j hn hlt hj2

end RunEndpoints

/-! ### 3. Run Starts and Run Lengths -/

section RunStartLength

variable {α : Type*}

/-- The `n`-th run start `runStart x n` of a `1`-indexed sequence `x : ℕ → α`, with
`runStart x 0 = 0` and `runStart x n = runEnd x (n - 1) + 1` for `n ≥ 1`. -/
noncomputable def runStart (x : ℕ → α) (n : ℕ) : ℕ :=
  if n = 0 then 0 else runEnd x (n - 1) + 1

/-- Definitional unfolding of `runStart`. -/
theorem runStart_def (x : ℕ → α) (n : ℕ) :
    runStart x n = if n = 0 then 0 else runEnd x (n - 1) + 1 := (rfl)

/-- The `0`-th run start is `0`. -/
@[simp, grind =]
theorem runStart_zero (x : ℕ → α) : runStart x 0 = 0 := (rfl)

/-- For `n + 1`, `runStart x (n + 1) = runEnd x n + 1`. -/
@[simp, grind =]
theorem runStart_succ (x : ℕ → α) (n : ℕ) : runStart x (n + 1) = runEnd x n + 1 := (rfl)

/-- For `n ≥ 1`, `runStart x n = runEnd x (n - 1) + 1`. -/
theorem runStart_eq_add_one (x : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    runStart x n = runEnd x (n - 1) + 1 := by
  rw [runStart_def]
  split_ifs
  · omega
  · rfl

/-- For `n ≥ 1`, `1 ≤ runStart x n`. -/
theorem runStart_pos (x : ℕ → α) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ runStart x n := by
  rw [runStart_eq_add_one x hn]
  omega

/-- Every run start is at most its run endpoint: `runStart x n ≤ runEnd x n`. -/
theorem runStart_le_runEnd (x : ℕ → α) (n : ℕ) : runStart x n ≤ runEnd x n := by
  cases n with
  | zero => simp
  | succ m => exact lt_runEnd_succ x m

/-- The run-start sequence `runStart x` is strictly increasing on `ℕ`. -/
theorem runStart_strictMono (x : ℕ → α) : StrictMono (runStart x) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m => exact Nat.succ_lt_succ (lt_runEnd_succ x m)

/-- Under `HasFiniteRuns x`, `x` is constant on `[runStart x n, runEnd x n]` for every `n ≥ 1`. -/
theorem eq_of_mem_Icc_runStart_runEnd {x : ℕ → α} (hx : HasFiniteRuns x) {n j : ℕ} (hn : 1 ≤ n)
    (hj1 : runStart x n ≤ j) (hj2 : j ≤ runEnd x n) : x j = x (runStart x n) := by
  rw [runStart_eq_add_one x hn] at hj1 ⊢
  exact eq_of_mem_Icc_runEnd hx hn hj1 hj2

/-- Under `HasFiniteRuns x`, `x (runEnd x n + 1) ≠ x (runStart x n)` for every `n ≥ 1`. -/
theorem ne_succ_runEnd_runStart {x : ℕ → α} (hx : HasFiniteRuns x) {n : ℕ} (hn : 1 ≤ n) :
    x (runEnd x n + 1) ≠ x (runStart x n) := by
  rw [runStart_eq_add_one x hn]
  exact ne_succ_runEnd_of_mem_Icc hx hn

/-- The length `runLength x n = runEnd x n - runEnd x (n - 1)` of the `n`-th run. -/
noncomputable def runLength (x : ℕ → α) (n : ℕ) : ℕ :=
  runEnd x n - runEnd x (n - 1)

/-- Definitional unfolding of `runLength`. -/
theorem runLength_def (x : ℕ → α) (n : ℕ) :
    runLength x n = runEnd x n - runEnd x (n - 1) := (rfl)

/-- The `0`-th run length is `0`. -/
@[simp, grind =]
theorem runLength_zero (x : ℕ → α) : runLength x 0 = 0 := by
  simp [runLength]

/-- For `n + 1`, `runLength x (n + 1) = runEnd x (n + 1) - runEnd x n`. -/
@[simp, grind =]
theorem runLength_succ (x : ℕ → α) (n : ℕ) :
    runLength x (n + 1) = runEnd x (n + 1) - runEnd x n := (rfl)

/-- For `n ≥ 1`, `runLength x n = (runEnd x n - runStart x n) + 1`. -/
theorem runLength_eq_sub_add_one (x : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    runLength x n = (runEnd x n - runStart x n) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hlt := lt_runEnd_succ x m
  rw [runLength_succ, runStart_succ]
  omega

/-- Every positive run index `n ≥ 1` has positive run length `1 ≤ runLength x n`. -/
theorem runLength_pos (x : ℕ → α) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ runLength x n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hlt := lt_runEnd_succ x m
  rw [runLength_succ]
  omega

/-- For `n ≥ 1`, the interval `Finset.Icc (runStart x n) (runEnd x n)` has cardinality
`runLength x n`. -/
theorem card_Icc_runStart_runEnd (x : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc (runStart x n) (runEnd x n)).card = runLength x n := by
  have hle := runStart_le_runEnd x n
  rw [Nat.card_Icc, runLength_eq_sub_add_one x hn]
  omega

/-- The sum of the first `n` run lengths equals the `n`-th run endpoint `runEnd x n`. -/
theorem sum_runLength_eq_runEnd (x : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, runLength x i = runEnd x n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, runLength_succ]
    exact Nat.add_sub_of_le (lt_runEnd_succ x m).le

end RunStartLength

/-! ### 4. Run Values, Run Sums, and Two-Valued Sequences -/

section RunValSum

variable {α : Type*}

/-- The letter value `runVal x n = x (runStart x n)` of the `n`-th run of `x : ℕ → α`. -/
noncomputable def runVal (x : ℕ → α) (n : ℕ) : α :=
  x (runStart x n)

/-- Definitional unfolding of `runVal`. -/
theorem runVal_def (x : ℕ → α) (n : ℕ) : runVal x n = x (runStart x n) := (rfl)

/-- At `n = 0`, `runVal x 0 = x 0`. -/
@[simp, grind =]
theorem runVal_zero (x : ℕ → α) : runVal x 0 = x 0 := (rfl)

/-- For `n + 1`, `runVal x (n + 1) = x (runEnd x n + 1)`. -/
@[simp, grind =]
theorem runVal_succ (x : ℕ → α) (n : ℕ) : runVal x (n + 1) = x (runEnd x n + 1) := (rfl)

/-- At `n = 1`, `runVal x 1 = x 1`. -/
theorem runVal_one (x : ℕ → α) : runVal x 1 = x 1 := (rfl)

/-- Under `HasFiniteRuns x`, consecutive runs have distinct values:
`runVal x (n + 1) ≠ runVal x n` for all `n ≥ 1`. -/
theorem runVal_succ_ne {x : ℕ → α} (hx : HasFiniteRuns x) {n : ℕ} (hn : 1 ≤ n) :
    runVal x (n + 1) ≠ runVal x n := by
  rw [runVal_succ, runVal_def]
  exact ne_succ_runEnd_runStart hx hn

/-- Under `HasFiniteRuns x`, every position `j ∈ [runStart x n, runEnd x n]` (`n ≥ 1`) satisfies
`x j = runVal x n`. -/
theorem eq_runVal_of_mem_Icc {x : ℕ → α} (hx : HasFiniteRuns x) {n j : ℕ} (hn : 1 ≤ n)
    (hj1 : runStart x n ≤ j) (hj2 : j ≤ runEnd x n) : x j = runVal x n :=
  eq_of_mem_Icc_runStart_runEnd hx hn hj1 hj2

/-- The sum of entries of `x : ℕ → β` over the `n`-th run `[runStart x n, runEnd x n]` (and `0`
at `n = 0`). -/
noncomputable def runSum {β : Type*} [AddCommMonoid β] (x : ℕ → β) (n : ℕ) : β :=
  if n = 0 then 0 else ∑ j ∈ Finset.Icc (runStart x n) (runEnd x n), x j

/-- Definitional unfolding of `runSum`. -/
theorem runSum_def {β : Type*} [AddCommMonoid β] (x : ℕ → β) (n : ℕ) :
    runSum x n = if n = 0 then 0 else ∑ j ∈ Finset.Icc (runStart x n) (runEnd x n), x j := (rfl)

/-- At `n = 0`, `runSum x 0 = 0`. -/
@[simp, grind =]
theorem runSum_zero {β : Type*} [AddCommMonoid β] (x : ℕ → β) : runSum x 0 = 0 := (rfl)

/-- For `n ≥ 1`, `runSum x n` equals the interval sum over `Finset.Icc (runStart x n) (runEnd x n)`.
-/
theorem runSum_eq_sum {β : Type*} [AddCommMonoid β] (x : ℕ → β) {n : ℕ} (hn : 1 ≤ n) :
    runSum x n = ∑ j ∈ Finset.Icc (runStart x n) (runEnd x n), x j := by
  rw [runSum_def]
  split_ifs
  · omega
  · rfl

/-- For `n + 1`, `runSum x (n + 1)` equals the interval sum over
`Finset.Icc (runEnd x n + 1) (runEnd x (n + 1))`. -/
theorem runSum_succ {β : Type*} [AddCommMonoid β] (x : ℕ → β) (n : ℕ) :
    runSum x (n + 1) = ∑ j ∈ Finset.Icc (runEnd x n + 1) (runEnd x (n + 1)), x j :=
  runSum_eq_sum x (by omega)

/-- Under `HasFiniteRuns x`, `runSum x n = runLength x n • runVal x n` for every `n ≥ 1`. -/
theorem runSum_eq_nsmul {β : Type*} [AddCommMonoid β] {x : ℕ → β} (hx : HasFiniteRuns x)
    {n : ℕ} (hn : 1 ≤ n) : runSum x n = runLength x n • runVal x n := by
  rw [runSum_eq_sum x hn]
  have hcongr : ∑ j ∈ Finset.Icc (runStart x n) (runEnd x n), x j =
      ∑ _j ∈ Finset.Icc (runStart x n) (runEnd x n), runVal x n := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact eq_runVal_of_mem_Icc hx hn hj.1 hj.2
  rw [hcongr, Finset.sum_const, card_Icc_runStart_runEnd x hn]

/-- Over `ℕ`, under `HasFiniteRuns x`, `runSum x n = runLength x n * runVal x n` for `n ≥ 1`. -/
theorem runSum_nat_eq_mul {x : ℕ → ℕ} (hx : HasFiniteRuns x) {n : ℕ} (hn : 1 ≤ n) :
    runSum x n = runLength x n * runVal x n := by
  rw [runSum_eq_nsmul hx hn, nsmul_eq_mul, Nat.cast_id]

/-- The sum of the first `n` run sums equals the prefix sum over `Finset.Icc 1 (runEnd x n)`. -/
theorem sum_runSum_eq_sum {β : Type*} [AddCommMonoid β] (x : ℕ → β) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, runSum x i = ∑ j ∈ Finset.Icc 1 (runEnd x n), x j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, runSum_succ]
    rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
      ← Finset.Ico_succ_right_eq_Icc]
    exact Finset.sum_Ico_consecutive x (Nat.le_add_left 1 (runEnd x m))
      (Nat.succ_le_succ (lt_runEnd_succ x m).le)

private lemma runVal_two_valued_aux {x : ℕ → α} (hx : HasFiniteRuns x) {c₁ c₂ : α}
    (hval : ∀ j : ℕ, 1 ≤ j → x j = c₁ ∨ x j = c₂) (hx1 : x 1 = c₁) (k : ℕ) :
    runVal x (2 * k + 1) = c₁ ∧ runVal x (2 * k + 2) = c₂ := by
  have hmem : ∀ n : ℕ, 1 ≤ n → runVal x n = c₁ ∨ runVal x n = c₂ :=
    fun n hn ↦ hval (runStart x n) (runStart_pos x hn)
  induction k with
  | zero =>
    have h1 : runVal x 1 = c₁ := hx1
    have h2 : runVal x 2 = c₂ := by
      rcases hmem 2 (by omega) with h2 | h2
      · exact absurd (h2.trans h1.symm) (runVal_succ_ne hx le_rfl)
      · exact h2
    exact ⟨h1, h2⟩
  | succ m ih =>
    have hodd : runVal x (2 * (m + 1) + 1) = c₁ := by
      rcases hmem (2 * (m + 1) + 1) (by omega) with h | h
      · exact h
      · have hne : runVal x (2 * m + 2 + 1) ≠ runVal x (2 * m + 2) :=
          runVal_succ_ne hx (by omega)
        rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by omega] at h
        exact absurd (h.trans ih.2.symm) hne
    have heven : runVal x (2 * (m + 1) + 2) = c₂ := by
      rcases hmem (2 * (m + 1) + 2) (by omega) with h | h
      · exact absurd (h.trans hodd.symm) (runVal_succ_ne hx (by omega))
      · exact h
    exact ⟨hodd, heven⟩

/-- In a two-valued sequence `x` with `HasFiniteRuns x` and `x 1 = c₁`, every odd-indexed run has
value `c₁`. -/
theorem runVal_two_valued_odd {x : ℕ → α} (hx : HasFiniteRuns x) {c₁ c₂ : α}
    (hval : ∀ j : ℕ, 1 ≤ j → x j = c₁ ∨ x j = c₂) (hx1 : x 1 = c₁) (k : ℕ) :
    runVal x (2 * k + 1) = c₁ :=
  (runVal_two_valued_aux hx hval hx1 k).1

/-- In a two-valued sequence `x` with `HasFiniteRuns x` and `x 1 = c₁`, every positive
even-indexed run `2 * k` (`k ≥ 1`) has value `c₂`. -/
theorem runVal_two_valued_even {x : ℕ → α} (hx : HasFiniteRuns x) {c₁ c₂ : α}
    (hval : ∀ j : ℕ, 1 ≤ j → x j = c₁ ∨ x j = c₂) (hx1 : x 1 = c₁) {k : ℕ} (hk : 1 ≤ k) :
    runVal x (2 * k) = c₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  exact (runVal_two_valued_aux hx hval hx1 m).2

/-- In a two-valued sequence `x : ℕ → β` with `HasFiniteRuns x` and `x 1 = c₁`, every
odd-indexed run sum equals `runLength x (2 * k + 1) • c₁`. -/
theorem runSum_two_valued_odd {β : Type*} [AddCommMonoid β] {x : ℕ → β} (hx : HasFiniteRuns x)
    {c₁ c₂ : β} (hval : ∀ j : ℕ, 1 ≤ j → x j = c₁ ∨ x j = c₂) (hx1 : x 1 = c₁) (k : ℕ) :
    runSum x (2 * k + 1) = runLength x (2 * k + 1) • c₁ := by
  rw [runSum_eq_nsmul hx (by omega), runVal_two_valued_odd hx hval hx1 k]

/-- In a two-valued sequence `x : ℕ → β` with `HasFiniteRuns x` and `x 1 = c₁`, every
even-indexed run sum equals `runLength x (2 * k) • c₂`. -/
theorem runSum_two_valued_even {β : Type*} [AddCommMonoid β] {x : ℕ → β} (hx : HasFiniteRuns x)
    {c₁ c₂ : β} (hval : ∀ j : ℕ, 1 ≤ j → x j = c₁ ∨ x j = c₂) (hx1 : x 1 = c₁) (k : ℕ) :
    runSum x (2 * k) = runLength x (2 * k) • c₂ := by
  cases k with
  | zero => simp
  | succ m =>
    rw [runSum_eq_nsmul hx (by omega), runVal_two_valued_even hx hval hx1 (by omega)]

/-- In a `{1, 2}`-valued sequence `x : ℕ → ℕ` with `HasFiniteRuns x` and `x 1 = 1`, every
odd-indexed run sum equals its run length. -/
theorem runSum_one_two_odd {x : ℕ → ℕ} (hx : HasFiniteRuns x)
    (hval : ∀ j : ℕ, 1 ≤ j → x j = 1 ∨ x j = 2) (hx1 : x 1 = 1) (k : ℕ) :
    runSum x (2 * k + 1) = runLength x (2 * k + 1) := by
  rw [runSum_two_valued_odd hx hval hx1 k, nsmul_eq_mul, Nat.cast_id, mul_one]

/-- In a `{1, 2}`-valued sequence `x : ℕ → ℕ` with `HasFiniteRuns x` and `x 1 = 1`, every
even-indexed run sum equals twice its run length. -/
theorem runSum_one_two_even {x : ℕ → ℕ} (hx : HasFiniteRuns x)
    (hval : ∀ j : ℕ, 1 ≤ j → x j = 1 ∨ x j = 2) (hx1 : x 1 = 1) (k : ℕ) :
    runSum x (2 * k) = 2 * runLength x (2 * k) := by
  rw [runSum_two_valued_even hx hval hx1 k, nsmul_eq_mul, Nat.cast_id, mul_comm]

end RunValSum

/-! ### 5. Inverse Run-Index Function -/

section RunIndex

variable {α : Type*}

/-- The inverse run-index function `runIndex x m`: the least run index `t ≥ 1` such that
`m ≤ runEnd x t`. -/
noncomputable def runIndex (x : ℕ → α) (m : ℕ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ m ≤ runEnd x t}

/-- Definitional unfolding of `runIndex`. -/
theorem runIndex_def (x : ℕ → α) (m : ℕ) :
    runIndex x m = sInf {t : ℕ | 1 ≤ t ∧ m ≤ runEnd x t} := (rfl)

private lemma runIndex_set_nonempty (x : ℕ → α) (m : ℕ) :
    {t : ℕ | 1 ≤ t ∧ m ≤ runEnd x t}.Nonempty :=
  ⟨max 1 m, le_max_left 1 m, (le_max_right 1 m).trans (le_runEnd x (max 1 m))⟩

/-- For every `m : ℕ`, `1 ≤ runIndex x m`. -/
theorem runIndex_pos (x : ℕ → α) (m : ℕ) : 1 ≤ runIndex x m :=
  (Nat.sInf_mem (runIndex_set_nonempty x m)).1

/-- For every `m : ℕ`, `m ≤ runEnd x (runIndex x m)`. -/
theorem le_runEnd_runIndex (x : ℕ → α) (m : ℕ) : m ≤ runEnd x (runIndex x m) :=
  (Nat.sInf_mem (runIndex_set_nonempty x m)).2

/-- For every `t ≥ 1`, `runIndex x m ≤ t ↔ m ≤ runEnd x t`. -/
theorem runIndex_le_iff (x : ℕ → α) (m : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    runIndex x m ≤ t ↔ m ≤ runEnd x t := by
  refine ⟨fun h ↦ (le_runEnd_runIndex x m).trans ((runEnd_mono x) h), fun h ↦ ?_⟩
  exact Nat.sInf_le ⟨ht, h⟩

/-- For every `t ≥ 1`, `t < runIndex x m ↔ runEnd x t < m`. -/
theorem lt_runIndex_iff (x : ℕ → α) (m : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    t < runIndex x m ↔ runEnd x t < m := by
  rw [← not_le, runIndex_le_iff x m ht, not_le]

/-- For every `m ≥ 1`, `runEnd x (runIndex x m - 1) < m`. -/
theorem runEnd_sub_one_lt_runIndex (x : ℕ → α) {m : ℕ} (hm : 1 ≤ m) :
    runEnd x (runIndex x m - 1) < m := by
  have hpos := runIndex_pos x m
  rcases eq_or_lt_of_le hpos with h1 | hgt
  · rw [← h1]
    simp only [Nat.sub_self, runEnd_zero]
    omega
  · exact (lt_runIndex_iff x m (by omega)).1 (by omega)

/-- For every `m ≥ 1`, `m` lies in the closed run interval
`[runStart x (runIndex x m), runEnd x (runIndex x m)]`. -/
theorem mem_Icc_runStart_runEnd_runIndex (x : ℕ → α) {m : ℕ} (hm : 1 ≤ m) :
    runStart x (runIndex x m) ≤ m ∧ m ≤ runEnd x (runIndex x m) := by
  refine ⟨?_, le_runEnd_runIndex x m⟩
  rw [runStart_eq_add_one x (runIndex_pos x m)]
  exact runEnd_sub_one_lt_runIndex x hm

/-- For every `m ≥ 1`, `m ∈ Finset.Icc (runStart x (runIndex x m)) (runEnd x (runIndex x m))`. -/
theorem mem_finset_Icc_runStart_runEnd_runIndex (x : ℕ → α) {m : ℕ} (hm : 1 ≤ m) :
    m ∈ Finset.Icc (runStart x (runIndex x m)) (runEnd x (runIndex x m)) :=
  Finset.mem_Icc.2 (mem_Icc_runStart_runEnd_runIndex x hm)

/-- Under `HasFiniteRuns x`, `runVal x (runIndex x m) = x m` for every `m ≥ 1`. -/
theorem runVal_runIndex {x : ℕ → α} (hx : HasFiniteRuns x) {m : ℕ} (hm : 1 ≤ m) :
    runVal x (runIndex x m) = x m := by
  obtain ⟨h1, h2⟩ := mem_Icc_runStart_runEnd_runIndex x hm
  exact (eq_runVal_of_mem_Icc hx (runIndex_pos x m) h1 h2).symm

/-- At `m = 1`, `runIndex x 1 = 1`. -/
@[simp, grind =]
theorem runIndex_one (x : ℕ → α) : runIndex x 1 = 1 :=
  le_antisymm ((runIndex_le_iff x 1 le_rfl).2 (runEnd_pos x le_rfl)) (runIndex_pos x 1)

/-- At `m = 0`, `runIndex x 0 = 1`. -/
@[simp, grind =]
theorem runIndex_zero (x : ℕ → α) : runIndex x 0 = 1 :=
  le_antisymm ((runIndex_le_iff x 0 le_rfl).2 (Nat.zero_le _)) (runIndex_pos x 0)

/-- The inverse run-index function `runIndex x` is monotone on `ℕ`. -/
theorem runIndex_mono (x : ℕ → α) : Monotone (runIndex x) := by
  intro a b hab
  exact (runIndex_le_iff x a (runIndex_pos x b)).2 (hab.trans (le_runEnd_runIndex x b))

/-- For every `n ≥ 1`, `runIndex x (runEnd x n) = n`. -/
theorem runIndex_runEnd (x : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    runIndex x (runEnd x n) = n :=
  le_antisymm ((runIndex_le_iff x (runEnd x n) hn).2 le_rfl)
    ((runEnd_strictMono x).le_iff_le.1 (le_runEnd_runIndex x (runEnd x n)))

/-- Under `HasFiniteRuns x`, if `x (m + 1) = x m` (`m ≥ 1`), then `runIndex x (m + 1) =
runIndex x m`. -/
theorem runIndex_succ_eq_self {x : ℕ → α} (hx : HasFiniteRuns x) {m : ℕ} (hm : 1 ≤ m)
    (heq : x (m + 1) = x m) : runIndex x (m + 1) = runIndex x m := by
  obtain ⟨hs, he⟩ := mem_Icc_runStart_runEnd_runIndex x hm
  have hle1 : runIndex x m ≤ runIndex x (m + 1) := runIndex_mono x (Nat.le_succ m)
  have ht : 1 ≤ runIndex x m := runIndex_pos x m
  have hle2 : m + 1 ≤ runEnd x (runIndex x m) := by
    rcases eq_or_lt_of_le he with hmeq | hmlt
    · have h1 := eq_of_mem_Icc_runStart_runEnd hx ht hs he
      have hne := ne_succ_runEnd_runStart hx ht
      rw [← hmeq] at hne
      exact absurd (heq.trans h1) hne
    · exact hmlt
  exact le_antisymm ((runIndex_le_iff x (m + 1) ht).2 hle2) hle1

/-- Under `HasFiniteRuns x`, if `x (m + 1) ≠ x m` (`m ≥ 1`), then `runIndex x (m + 1) =
runIndex x m + 1`. -/
theorem runIndex_succ_eq_succ {x : ℕ → α} (hx : HasFiniteRuns x) {m : ℕ} (hm : 1 ≤ m)
    (hne : x (m + 1) ≠ x m) : runIndex x (m + 1) = runIndex x m + 1 := by
  obtain ⟨hs, he⟩ := mem_Icc_runStart_runEnd_runIndex x hm
  have ht : 1 ≤ runIndex x m := runIndex_pos x m
  have hmeq : m = runEnd x (runIndex x m) := by
    rcases eq_or_lt_of_le he with h | hlt
    · exact h
    · have h1 := eq_of_mem_Icc_runStart_runEnd hx ht hs he
      have h2 := eq_of_mem_Icc_runStart_runEnd hx ht (by omega) hlt
      exact absurd (h2.trans h1.symm) hne
  have hlt1 : runEnd x (runIndex x m) < m + 1 := by omega
  have hle2 : m + 1 ≤ runEnd x (runIndex x m + 1) :=
    (congrArg (· + 1) hmeq).trans_le (lt_runEnd_succ x (runIndex x m))
  have h1 : runIndex x m + 1 ≤ runIndex x (m + 1) :=
    (lt_runIndex_iff x (m + 1) ht).2 hlt1
  have h2 : runIndex x (m + 1) ≤ runIndex x m + 1 :=
    (runIndex_le_iff x (m + 1) (by omega)).2 hle2
  exact le_antisymm h2 h1

/-- Under `HasFiniteRuns x`, for every `m ≥ 1`, `runIndex x m` counts `1` plus the number of
transitions `j ∈ Finset.Ico 1 m` where `x (j + 1) ≠ x j`. -/
theorem runIndex_eq_one_add_sum [DecidableEq α] {x : ℕ → α} (hx : HasFiniteRuns x)
    {m : ℕ} (hm : 1 ≤ m) :
    runIndex x m = 1 + ∑ j ∈ Finset.Ico 1 m, if x (j + 1) = x j then 0 else 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    split_ifs with heq
    · rw [runIndex_succ_eq_self hx hk heq, ih, add_zero]
    · rw [runIndex_succ_eq_succ hx hk heq, ih]
      omega

end RunIndex

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

private def altBoolSeq (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The alternating Boolean sequence `n ↦ decide (n % 2 = 1)` has finite runs. -/
theorem hasFiniteRuns_alternating :
    HasFiniteRuns (fun n : ℕ ↦ decide (n % 2 = 1)) := by
  refine HasFiniteRuns.of_even_ne_odd fun m _ ↦ ?_
  have h1 : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  simp [h1, h2]

/-- Every run of the alternating Boolean sequence `n ↦ decide (n % 2 = 1)` ends at `n`. -/
theorem runEnd_alternating (n : ℕ) :
    runEnd (fun k : ℕ ↦ decide (k % 2 = 1)) n = n := by
  change runEnd altBoolSeq n = n
  refine runEnd_eq_of_spec' rfl Nat.lt_succ_self (fun m hm ↦ ?_) (fun m j hm hj1 hj2 ↦ ?_) n
  · simp only [altBoolSeq, ne_eq, decide_eq_decide]
    omega
  · omega

/-- Every positive run of `n ↦ decide (n % 2 = 1)` has length `1`. -/
theorem runLength_alternating {n : ℕ} (hn : 1 ≤ n) :
    runLength (fun k : ℕ ↦ decide (k % 2 = 1)) n = 1 := by
  rw [runLength_def, runEnd_alternating, runEnd_alternating]
  omega

/-- The inverse run-index function on `n ↦ decide (n % 2 = 1)` is the identity on `m ≥ 1`. -/
theorem runIndex_alternating {m : ℕ} (hm : 1 ≤ m) :
    runIndex (fun k : ℕ ↦ decide (k % 2 = 1)) m = m := by
  simpa only [runEnd_alternating] using
    runIndex_runEnd (fun k : ℕ ↦ decide (k % 2 = 1)) hm

/-- The constant sequence `fun _ ↦ (0 : ℕ)` does not have finite runs. -/
theorem not_hasFiniteRuns_const : ¬ HasFiniteRuns (fun _ : ℕ ↦ (0 : ℕ)) := by
  intro h
  obtain ⟨k, _, hk⟩ := h 1 le_rfl
  exact hk rfl

/-- Period-`4` block-`2` sequence `1, 1, 2, 2, 1, 1, 2, 2, ...` on positive indices. -/
def twoRunSeq (n : ℕ) : ℕ := if (n - 1) / 2 % 2 = 0 then 1 else 2

/-- Definitional unfolding of `twoRunSeq`. -/
theorem twoRunSeq_def (n : ℕ) :
    twoRunSeq n = if (n - 1) / 2 % 2 = 0 then 1 else 2 := (rfl)

/-- The period-`4` block-`2` sequence `1, 1, 2, 2, ...` has finite runs. -/
theorem hasFiniteRuns_twoRunSeq : HasFiniteRuns twoRunSeq := by
  refine HasFiniteRuns.of_even_ne_odd fun m hm ↦ ?_
  have h1 : (2 * m - 1) / 2 = m - 1 := by omega
  have h2 : (2 * m + 1 - 1) / 2 = m := by omega
  simp only [twoRunSeq, h1, h2]
  split_ifs <;> omega

/-- Every run of `twoRunSeq` ends at `2 * n`. -/
theorem runEnd_twoRunSeq (n : ℕ) : runEnd twoRunSeq n = 2 * n := by
  refine runEnd_eq_of_spec rfl (fun m ↦ by omega) (fun m hm ↦ ?_) (fun m j hm hj1 hj2 ↦ ?_) n
  · have h1 : (2 * m + 1 - 1) / 2 = m := by omega
    have h2 : (2 * (m - 1) + 1 - 1) / 2 = m - 1 := by omega
    simp only [twoRunSeq, h1, h2]
    split_ifs <;> omega
  · have h1 : (j - 1) / 2 = m - 1 := by omega
    have h2 : (2 * (m - 1) + 1 - 1) / 2 = m - 1 := by omega
    simp only [twoRunSeq, h1, h2]

/-- Every positive run of `twoRunSeq` has length `2`. -/
theorem runLength_twoRunSeq {n : ℕ} (hn : 1 ≤ n) : runLength twoRunSeq n = 2 := by
  rw [runLength_def, runEnd_twoRunSeq, runEnd_twoRunSeq]
  omega

/-- On `twoRunSeq`, odd-indexed runs have sum `2` and positive even-indexed runs have sum `4`. -/
theorem runSum_twoRunSeq_odd_and_even (k : ℕ) :
    runSum twoRunSeq (2 * k + 1) = 2 ∧ runSum twoRunSeq (2 * (k + 1)) = 4 := by
  have hval : ∀ j : ℕ, 1 ≤ j → twoRunSeq j = 1 ∨ twoRunSeq j = 2 := by
    intro j _
    simp only [twoRunSeq]
    split_ifs <;> simp
  have hx1 : twoRunSeq 1 = 1 := by simp [twoRunSeq]
  refine ⟨?_, ?_⟩
  · rw [runSum_one_two_odd hasFiniteRuns_twoRunSeq hval hx1 k, runLength_twoRunSeq (by omega)]
  · rw [runSum_one_two_even hasFiniteRuns_twoRunSeq hval hx1 (k + 1),
      runLength_twoRunSeq (by omega)]

end Witnesses

end InfiniteWord
