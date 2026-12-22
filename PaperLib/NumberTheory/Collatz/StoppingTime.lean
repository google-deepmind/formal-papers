module

public import PaperLib.NumberTheory.Collatz.Basic

/-!
# Stopping Times, Termination, and Classical Equivalence for the Collatz Map

This module extends `PaperLib.NumberTheory.Collatz.Basic` with:

1. **Additional properties of the shortcut Collatz map** `PaperLib.Nat.collatzStep`:
   power-of-two step `Nat.collatzStep_two_pow_succ`, zero characterization
   `Nat.collatzStep_eq_zero_iff`, half-step lower bound $n \le 2\,T(n)$
   (`Nat.collatzStep_ge_half`, `Nat.le_two_pow_mul_iterate_collatzStep`), and the unique positive
   preimage of `1` (`Nat.collatzStep_eq_one_iff`).
2. **Classical Collatz map and orbit equivalence**: unaccelerated map
   `Nat.collatzClassicStep` ($C(n) = n/2$ if even, $3n + 1$ if odd) and exact orbit termination
   equivalence with `PaperLib.Nat.collatzStep` for every $n \ge 1$
   (`Nat.exists_iterate_collatzClassicStep_eq_one_iff`).
3. **Termination predicate and total stopping time**: `Nat.CollatzTerminates` with step and
   iterate invariance, powers-of-two and concrete witnesses, and `Nat.collatzStoppingTime`
   ($\sigma(n) := \min \{k \in \mathbb{N} : T^k(n) = 1\}$) with minimality, recurrence,
   $\sigma(2^k) = k$, and the logarithmic lower bound $\log n / \log 2 \le \sigma(n)$.
4. **Canonical conjecture bridges**: classical reformulation `Nat.collatzConjecture_iff_classic`
   and termination helpers `Nat.CollatzConjecture.terminates` and
   `Nat.CollatzConjecture.iterate_collatzStoppingTime` for `PaperLib.Nat.CollatzConjecture`.

Every declaration in this module uses only standard Lean axioms (zero `sorry`, zero custom
axioms, zero `megatheorem`).

## Main declarations

- `Nat.collatzStep_two_pow_succ`, `Nat.collatzStep_eq_zero_iff`, `Nat.collatzStep_ge_half`,
  `Nat.le_two_pow_mul_iterate_collatzStep`, `Nat.collatzStep_eq_one_iff`.
- `Nat.collatzClassicStep`, `Nat.collatzClassicStep_def`, `Nat.collatzClassicStep_zero`,
  `Nat.collatzClassicStep_one`, `Nat.collatzClassicStep_two`, `Nat.collatzClassicStep_two_mul`,
  `Nat.collatzClassicStep_two_mul_add_one`, `Nat.collatzClassicStep_of_even`,
  `Nat.collatzClassicStep_of_odd`, `Nat.collatzClassicStep_iterate_two_of_odd`,
  `Nat.exists_iterate_collatzClassicStep_eq_iterate_collatzStep`,
  `Nat.exists_iterate_collatzClassicStep_eq_one_iff`.
- `Nat.CollatzTerminates`, `Nat.collatzTerminates_def`, `Nat.collatzTerminates_iff`,
  `Nat.collatzTerminates_iff_classic`, `Nat.collatzTerminates_one`, `Nat.collatzTerminates_two`,
  `Nat.iterate_collatzStep_two_pow`, `Nat.collatzTerminates_two_pow`,
  `Nat.CollatzTerminates.of_step`, `Nat.CollatzTerminates.step`,
  `Nat.collatzTerminates_step_iff`, `Nat.CollatzTerminates.of_iterate`,
  `Nat.CollatzTerminates.iterate`, `Nat.not_collatzTerminates_zero`, `Nat.collatzTerminates_three`,
  `Nat.collatzTerminates_ten`, `Nat.collatzTerminates_seven`.
- `Nat.collatzStoppingTime`, `Nat.collatzStoppingTime_def`,
  `Nat.collatzStoppingTime_eq_zero_of_not`, `Nat.collatzStoppingTime_zero`,
  `Nat.collatzStoppingTime_one`, `Nat.iterate_collatzStoppingTime`,
  `Nat.lt_collatzStoppingTime_ne_one`, `Nat.collatzStoppingTime_le_of_iterate_eq_one`,
  `Nat.collatzStoppingTime_eq_iff_of_terminates`, `Nat.collatzStoppingTime_pos`,
  `Nat.collatzStoppingTime_eq_zero_iff`, `Nat.two_le_iterate_of_lt_collatzStoppingTime`,
  `Nat.one_le_iterate_of_le_collatzStoppingTime`,
  `Nat.iterate_collatzStoppingTime_sub_one_eq_two`, `Nat.collatzStoppingTime_step`,
  `Nat.collatzStoppingTime_two_pow`, `Nat.le_two_pow_collatzStoppingTime`,
  `Nat.log_div_log_two_le_collatzStoppingTime`, `Nat.collatzStoppingTime_two`,
  `Nat.collatzStoppingTime_three`, `Nat.collatzStoppingTime_ten`.
- `Nat.collatzConjecture_iff_classic`, `Nat.CollatzConjecture.terminates`,
  `Nat.CollatzConjecture.iterate_collatzStoppingTime`.

## References

* Matt Hohertz, *Bounds for zeros of Collatz polynomials, with necessary and sufficient
  strictness conditions*, arXiv:2012.08006 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open PaperLib.Nat

/-! ### 1. Additional Properties of `PaperLib.Nat.collatzStep` -/

/-- Action of `PaperLib.Nat.collatzStep` on positive powers of two: $T(2^{k + 1}) = 2^k$. -/
theorem collatzStep_two_pow_succ (k : ℕ) : collatzStep (2 ^ (k + 1)) = 2 ^ k := by
  rw [pow_succ', collatzStep_two_mul]

/-- Zero characterization: $T(n) = 0 \iff n = 0$. -/
@[simp, grind =]
theorem collatzStep_eq_zero_iff {n : ℕ} : collatzStep n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (collatzStep_pos (pos_of_ne_zero hne)).ne' h
  · rintro rfl
    exact collatzStep_zero

/-- Every natural number satisfies $n \le 2 T(n)$. -/
theorem collatzStep_ge_half (n : ℕ) : n ≤ 2 * collatzStep n := by
  rcases even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [collatzStep_two_mul]
  · rw [collatzStep_two_mul_add_one]
    omega

/-- Iterated half-step lower bound: $n \le 2^k T^k(n)$ for all $n, k \in \mathbb{N}$. -/
theorem le_two_pow_mul_iterate_collatzStep (n k : ℕ) : n ≤ 2 ^ k * collatzStep^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_left (2 ^ k) (collatzStep_ge_half _))

/-- Unique positive preimage of `1` under `PaperLib.Nat.collatzStep`:
for $n \ge 1$, $T(n) = 1 \iff n = 2$. -/
theorem collatzStep_eq_one_iff {n : ℕ} (hn : 1 ≤ n) : collatzStep n = 1 ↔ n = 2 := by
  rcases even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [collatzStep_two_mul]
    omega
  · rw [collatzStep_two_mul_add_one]
    have hge : 1 ≤ 2 * m + 1 := hn
    omega

/-! ### 2. The Classical Collatz Map and Orbit Equivalence -/

/-- The classical (unaccelerated) Collatz map $C : \mathbb{N} \to \mathbb{N}$ defined by
$C(n) = n / 2$ when $n$ is even and $C(n) = 3n + 1$ when $n$ is odd. -/
def collatzClassicStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- Definitional unfolding of `Nat.collatzClassicStep`. -/
lemma collatzClassicStep_def (n : ℕ) :
    collatzClassicStep n = if Even n then n / 2 else 3 * n + 1 :=
  rfl

/-- Evaluation of `Nat.collatzClassicStep` at `0`: $C(0) = 0$. -/
@[simp, grind =]
theorem collatzClassicStep_zero : collatzClassicStep 0 = 0 := by
  simp [collatzClassicStep]

/-- Evaluation of `Nat.collatzClassicStep` at `1`: $C(1) = 4$. -/
@[simp, grind =]
theorem collatzClassicStep_one : collatzClassicStep 1 = 4 := by
  simp [collatzClassicStep]

/-- Evaluation of `Nat.collatzClassicStep` at `2`: $C(2) = 1$. -/
@[simp, grind =]
theorem collatzClassicStep_two : collatzClassicStep 2 = 1 := by
  simp [collatzClassicStep]

/-- Evaluation of `Nat.collatzClassicStep` on even inputs: $C(2n) = n$. -/
@[simp, grind =]
theorem collatzClassicStep_two_mul (n : ℕ) : collatzClassicStep (2 * n) = n := by
  simp [collatzClassicStep]

/-- Evaluation of `Nat.collatzClassicStep` on odd inputs: $C(2n + 1) = 6n + 4$. -/
@[simp, grind =]
theorem collatzClassicStep_two_mul_add_one (n : ℕ) :
    collatzClassicStep (2 * n + 1) = 6 * n + 4 := by
  have hodd : ¬ Even (2 * n + 1) := by
    rw [not_even_iff_odd]
    exact ⟨n, rfl⟩
  rw [collatzClassicStep, ite_eq_right hodd]
  omega

/-- Value of `Nat.collatzClassicStep` on an arbitrary even integer $n$. -/
theorem collatzClassicStep_of_even {n : ℕ} (hn : Even n) : collatzClassicStep n = n / 2 :=
  ite_eq_left hn

/-- Value of `Nat.collatzClassicStep` on an arbitrary odd integer $n$. -/
theorem collatzClassicStep_of_odd {n : ℕ} (hn : Odd n) : collatzClassicStep n = 3 * n + 1 :=
  ite_eq_right (not_even_iff_odd.mpr hn)

/-- Two classical steps from an odd integer equal one shortcut step: $C^2(n) = T(n)$. -/
theorem collatzClassicStep_iterate_two_of_odd {n : ℕ} (hn : Odd n) :
    collatzClassicStep^[2] n = collatzStep n := by
  rcases hn with ⟨m, rfl⟩
  have h6 : 6 * m + 4 = 2 * (3 * m + 2) := by omega
  rw [Function.iterate_succ_apply', Function.iterate_one, collatzClassicStep_two_mul_add_one, h6,
    collatzClassicStep_two_mul, collatzStep_two_mul_add_one]

/-- Every shortcut iterate $T^k(n)$ appears along the classical orbit $\{C^m(n)\}_{m \ge 0}$. -/
theorem exists_iterate_collatzClassicStep_eq_iterate_collatzStep (n k : ℕ) :
    ∃ m : ℕ, collatzClassicStep^[m] n = collatzStep^[k] n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    rcases even_or_odd (collatzStep^[k] n) with hev | hodd
    · refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm, collatzClassicStep_of_even hev,
        Function.iterate_succ_apply', collatzStep_of_even hev]
    · refine ⟨m + 2, ?_⟩
      rw [add_comm m 2, Function.iterate_add_apply, hm, collatzClassicStep_iterate_two_of_odd hodd,
        Function.iterate_succ_apply']

private theorem exists_iterate_collatzStep_of_classic :
    ∀ m n : ℕ, 1 ≤ n → collatzClassicStep^[m] n = 1 → ∃ k : ℕ, collatzStep^[k] n = 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n hn hm
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, hm⟩
    · rcases even_or_odd' n with ⟨a, rfl | rfl⟩
      · have hm1 : collatzClassicStep^[m - 1] a = 1 := by
          have hsucc : m = (m - 1) + 1 := by omega
          rw [hsucc, Function.iterate_succ_apply, collatzClassicStep_two_mul] at hm
          exact hm
        have ha : 1 ≤ a := by omega
        obtain ⟨k, hk⟩ := ih (m - 1) (by omega) a ha hm1
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, collatzStep_two_mul, hk]⟩
      · have hm_ge_two : 2 ≤ m := by
          by_contra! hlt
          have hm1 : m = 1 := by omega
          subst hm1
          rw [Function.iterate_one, collatzClassicStep_two_mul_add_one] at hm
          omega
        have hm2 : collatzClassicStep^[m - 2] (3 * a + 2) = 1 := by
          have hadd : m = (m - 2) + 2 := by omega
          have h2 : collatzClassicStep^[2] (2 * a + 1) = 3 * a + 2 := by
            rw [collatzClassicStep_iterate_two_of_odd ⟨a, rfl⟩, collatzStep_two_mul_add_one]
          rw [hadd, Function.iterate_add_apply, h2] at hm
          exact hm
        obtain ⟨k, hk⟩ := ih (m - 2) (by omega) (3 * a + 2) (by omega) hm2
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, collatzStep_two_mul_add_one, hk]⟩

/-- Exact orbit termination equivalence between the classical Collatz map $C$ and the shortcut
Collatz map $T$ for every positive integer $n \ge 1$. -/
theorem exists_iterate_collatzClassicStep_eq_one_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, collatzClassicStep^[k] n = 1) ↔ (∃ k : ℕ, collatzStep^[k] n = 1) := by
  constructor
  · rintro ⟨m, hm⟩
    exact exists_iterate_collatzStep_of_classic m n hn hm
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := exists_iterate_collatzClassicStep_eq_iterate_collatzStep n k
    exact ⟨m, hm.trans hk⟩

/-! ### 3. Termination Predicate -/

/-- Termination predicate for the shortcut Collatz map: `n` terminates if $T^k(n) = 1$ for some
$k \in \mathbb{N}$. -/
def CollatzTerminates (n : ℕ) : Prop :=
  ∃ k : ℕ, collatzStep^[k] n = 1

/-- Definitional equality for `Nat.CollatzTerminates`. -/
lemma collatzTerminates_def (n : ℕ) :
    CollatzTerminates n = (∃ k : ℕ, collatzStep^[k] n = 1) :=
  rfl

/-- Unfolding characterization of `Nat.CollatzTerminates`. -/
@[simp, grind =]
theorem collatzTerminates_iff (n : ℕ) :
    CollatzTerminates n ↔ ∃ k : ℕ, collatzStep^[k] n = 1 :=
  Iff.rfl

/-- Equivalence between `Nat.CollatzTerminates` and classical $3n + 1$ termination for $n \ge 1$. -/
theorem collatzTerminates_iff_classic {n : ℕ} (hn : 1 ≤ n) :
    CollatzTerminates n ↔ ∃ k : ℕ, collatzClassicStep^[k] n = 1 :=
  (exists_iterate_collatzClassicStep_eq_one_iff hn).symm

/-- Termination witness at $n = 1$. -/
theorem collatzTerminates_one : CollatzTerminates 1 :=
  ⟨0, rfl⟩

/-- Termination witness at $n = 2$. -/
theorem collatzTerminates_two : CollatzTerminates 2 :=
  ⟨1, collatzStep_two⟩

/-- Exact evaluation $T^k(2^k) = 1$ for every $k \in \mathbb{N}$. -/
theorem iterate_collatzStep_two_pow (k : ℕ) : collatzStep^[k] (2 ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, collatzStep_two_pow_succ, ih]

/-- Every power of two $2^k$ terminates under `PaperLib.Nat.collatzStep`. -/
theorem collatzTerminates_two_pow (k : ℕ) : CollatzTerminates (2 ^ k) :=
  ⟨k, iterate_collatzStep_two_pow k⟩

/-- Backward step closure: if $T(n)$ terminates, then $n$ terminates. -/
theorem CollatzTerminates.of_step {n : ℕ} (h : CollatzTerminates (collatzStep n)) :
    CollatzTerminates n := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

/-- Forward step invariance: if $n$ terminates, then $T(n)$ terminates. -/
theorem CollatzTerminates.step {n : ℕ} (h : CollatzTerminates n) :
    CollatzTerminates (collatzStep n) := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [Function.iterate_zero_apply] at hk
    subst hk
    exact ⟨1, collatzStep_two⟩
  | succ k =>
    rw [Function.iterate_succ_apply] at hk
    exact ⟨k, hk⟩

/-- Step invariance equivalence: $T(n)$ terminates if and only if $n$ terminates. -/
theorem collatzTerminates_step_iff {n : ℕ} :
    CollatzTerminates (collatzStep n) ↔ CollatzTerminates n :=
  ⟨CollatzTerminates.of_step, CollatzTerminates.step⟩

/-- Backward iterate closure: if $T^k(n)$ terminates, then $n$ terminates. -/
theorem CollatzTerminates.of_iterate {n : ℕ} (k : ℕ)
    (h : CollatzTerminates (collatzStep^[k] n)) : CollatzTerminates n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (CollatzTerminates.of_step h)

/-- Forward iterate invariance: if $n$ terminates, then $T^k(n)$ terminates. -/
theorem CollatzTerminates.iterate {n : ℕ} (h : CollatzTerminates n) (k : ℕ) :
    CollatzTerminates (collatzStep^[k] n) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact CollatzTerminates.step ih

/-- Negative sharpness witness: `0` does not terminate under `PaperLib.Nat.collatzStep`. -/
theorem not_collatzTerminates_zero : ¬ CollatzTerminates 0 := by
  rintro ⟨k, hk⟩
  rw [collatzStep_iterate_zero] at hk
  omega

/-- Concrete termination witness: $n = 3$ reaches $1$ in $5$ shortcut steps. -/
theorem collatzTerminates_three : CollatzTerminates 3 :=
  ⟨5, collatzStep_iterate_three⟩

/-- Concrete termination witness: $n = 10$ reaches $1$ in $5$ shortcut steps. -/
theorem collatzTerminates_ten : CollatzTerminates 10 := by
  have hstep : collatzStep 10 = 5 := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, collatzStep_two_mul]
  have h3 : collatzStep 3 = 5 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, collatzStep_two_mul_add_one]
  exact CollatzTerminates.of_step (by simpa [hstep, ← h3] using collatzTerminates_three.step)

/-- Concrete termination witness: $n = 7$ reaches $1$ in $11$ shortcut steps. -/
theorem collatzTerminates_seven : CollatzTerminates 7 :=
  ⟨11, collatzStep_iterate_seven⟩

/-! ### 4. Total Stopping Time -/

/-- The total shortcut stopping time $\sigma(n) := \min\{k \in \mathbb{N} : T^k(n) = 1\}$ when
$n$ terminates under `PaperLib.Nat.collatzStep`, and `0` otherwise. -/
noncomputable def collatzStoppingTime (n : ℕ) : ℕ := by
  classical exact if h : CollatzTerminates n then Nat.find h else 0

/-- Definitional unfolding of `Nat.collatzStoppingTime`. -/
lemma collatzStoppingTime_def (n : ℕ) :
    collatzStoppingTime n =
      by classical exact if h : CollatzTerminates n then Nat.find h else 0 :=
  rfl

/-- Outside the terminating locus, `Nat.collatzStoppingTime` defaults to `0`. -/
theorem collatzStoppingTime_eq_zero_of_not {n : ℕ} (h : ¬ CollatzTerminates n) :
    collatzStoppingTime n = 0 := by
  classical rw [collatzStoppingTime_def, dite_eq_right h]

/-- Stopping time at `0` is `0` (as `0` does not terminate). -/
@[simp, grind =]
theorem collatzStoppingTime_zero : collatzStoppingTime 0 = 0 :=
  collatzStoppingTime_eq_zero_of_not not_collatzTerminates_zero

/-- Stopping time at `1` is `0`: $T^0(1) = 1$. -/
@[simp, grind =]
theorem collatzStoppingTime_one : collatzStoppingTime 1 = 0 := by
  classical
  have h1 : CollatzTerminates 1 := collatzTerminates_one
  rw [collatzStoppingTime_def, dite_eq_left h1]
  exact Nat.eq_zero_of_le_zero (Nat.find_le (n := 0) rfl)

/-- For every terminating $n$, the iterate at `collatzStoppingTime n` equals `1`. -/
theorem iterate_collatzStoppingTime {n : ℕ} (h : CollatzTerminates n) :
    collatzStep^[collatzStoppingTime n] n = 1 := by
  classical
  rw [collatzStoppingTime_def, dite_eq_left h]
  exact Nat.find_spec h

/-- Strict minimality: for every $k < \sigma(n)$, $T^k(n) \ne 1$. -/
theorem lt_collatzStoppingTime_ne_one {n k : ℕ} (hk : k < collatzStoppingTime n) :
    collatzStep^[k] n ≠ 1 := by
  by_cases h : CollatzTerminates n
  · classical
    rw [collatzStoppingTime_def, dite_eq_left h] at hk
    exact Nat.find_min h hk
  · rw [collatzStoppingTime_eq_zero_of_not h] at hk
    exact absurd hk (Nat.not_lt_zero k)

/-- Upper bound by any hitting time: $T^k(n) = 1$ implies $\sigma(n) \le k$. -/
theorem collatzStoppingTime_le_of_iterate_eq_one {n k : ℕ} (hk : collatzStep^[k] n = 1) :
    collatzStoppingTime n ≤ k := by
  classical
  have h : CollatzTerminates n := ⟨k, hk⟩
  rw [collatzStoppingTime_def, dite_eq_left h]
  exact Nat.find_le hk

/-- Characterization of `Nat.collatzStoppingTime` on terminating inputs. -/
theorem collatzStoppingTime_eq_iff_of_terminates {n : ℕ} (h : CollatzTerminates n) (k : ℕ) :
    collatzStoppingTime n = k ↔ collatzStep^[k] n = 1 ∧ ∀ j < k, collatzStep^[j] n ≠ 1 := by
  constructor
  · rintro rfl
    exact ⟨iterate_collatzStoppingTime h, fun _ hj ↦ lt_collatzStoppingTime_ne_one hj⟩
  · rintro ⟨hk, hmin⟩
    refine le_antisymm (collatzStoppingTime_le_of_iterate_eq_one hk) ?_
    by_contra! hlt
    exact hmin (collatzStoppingTime n) hlt (iterate_collatzStoppingTime h)

/-- Positivity of stopping time for terminating integers $n \ge 2$. -/
theorem collatzStoppingTime_pos {n : ℕ} (hn : 2 ≤ n) (h : CollatzTerminates n) :
    0 < collatzStoppingTime n := by
  by_contra! hle
  have h0 : collatzStoppingTime n = 0 := Nat.eq_zero_of_le_zero hle
  have hit := iterate_collatzStoppingTime h
  rw [h0, Function.iterate_zero_apply] at hit
  omega

/-- Zero characterization of stopping time on terminating integers: $\sigma(n) = 0 \iff n = 1$. -/
theorem collatzStoppingTime_eq_zero_iff {n : ℕ} (h : CollatzTerminates n) :
    collatzStoppingTime n = 0 ↔ n = 1 := by
  constructor
  · intro h0
    have hit := iterate_collatzStoppingTime h
    rwa [h0, Function.iterate_zero_apply] at hit
  · rintro rfl
    exact collatzStoppingTime_one

/-- Strict non-triviality prior to stopping: for $n \ge 1$ and $k < \sigma(n)$, $T^k(n) \ge 2$. -/
theorem two_le_iterate_of_lt_collatzStoppingTime {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < collatzStoppingTime n) : 2 ≤ collatzStep^[k] n := by
  have hge := collatzStep_iterate_pos hn k
  have hne := lt_collatzStoppingTime_ne_one hk
  omega

/-- Positivity along the stopping-time prefix:
for $n \ge 1$ and $k \le \sigma(n)$, $T^k(n) \ge 1$. -/
theorem one_le_iterate_of_le_collatzStoppingTime {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ collatzStoppingTime n) : 1 ≤ collatzStep^[k] n := by
  rcases hk.lt_or_eq with hlt | rfl
  · exact Nat.le_of_lt (two_le_iterate_of_lt_collatzStoppingTime hn hlt)
  · by_cases h : CollatzTerminates n
    · rw [iterate_collatzStoppingTime h]
    · rw [collatzStoppingTime_eq_zero_of_not h, Function.iterate_zero_apply]
      exact hn

/-- For any terminating $n \ge 2$, the penultimate iterate before reaching $1$ equals $2$:
$T^{\sigma(n) - 1}(n) = 2$. -/
theorem iterate_collatzStoppingTime_sub_one_eq_two {n : ℕ} (hn : 2 ≤ n)
    (h : CollatzTerminates n) : collatzStep^[collatzStoppingTime n - 1] n = 2 := by
  have hpos := collatzStoppingTime_pos hn h
  have h1 : 1 ≤ collatzStep^[collatzStoppingTime n - 1] n :=
    collatzStep_iterate_pos (by omega : 1 ≤ n) (collatzStoppingTime n - 1)
  have hstep : collatzStep (collatzStep^[collatzStoppingTime n - 1] n) = 1 := by
    have hsucc : collatzStoppingTime n = (collatzStoppingTime n - 1) + 1 := by omega
    calc
      collatzStep (collatzStep^[collatzStoppingTime n - 1] n)
          = collatzStep^[(collatzStoppingTime n - 1) + 1] n :=
            (Function.iterate_succ_apply' collatzStep _ n).symm
      _ = collatzStep^[collatzStoppingTime n] n := by rw [← hsucc]
      _ = 1 := iterate_collatzStoppingTime h
  exact (collatzStep_eq_one_iff h1).mp hstep

/-- One-step recurrence for `Nat.collatzStoppingTime` on terminating integers $n \ge 2$:
$\sigma(n) = \sigma(T(n)) + 1$. -/
theorem collatzStoppingTime_step {n : ℕ} (hn : 2 ≤ n) (h : CollatzTerminates n) :
    collatzStoppingTime n = collatzStoppingTime (collatzStep n) + 1 := by
  have hpos := collatzStoppingTime_pos hn h
  have hsucc : collatzStoppingTime n = (collatzStoppingTime n - 1) + 1 := by omega
  have hle1 : collatzStoppingTime (collatzStep n) ≤ collatzStoppingTime n - 1 := by
    refine collatzStoppingTime_le_of_iterate_eq_one ?_
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hsucc]
    exact iterate_collatzStoppingTime h
  have hle2 : collatzStoppingTime n ≤ collatzStoppingTime (collatzStep n) + 1 := by
    refine collatzStoppingTime_le_of_iterate_eq_one ?_
    rw [Function.iterate_succ_apply]
    exact iterate_collatzStoppingTime h.step
  omega

/-- Exact stopping time of powers of two: $\sigma(2^k) = k$ for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem collatzStoppingTime_two_pow (k : ℕ) : collatzStoppingTime (2 ^ k) = k := by
  refine le_antisymm (collatzStoppingTime_le_of_iterate_eq_one (iterate_collatzStep_two_pow k)) ?_
  have hbound := le_two_pow_mul_iterate_collatzStep (2 ^ k) (collatzStoppingTime (2 ^ k))
  rw [iterate_collatzStoppingTime (collatzTerminates_two_pow k), mul_one] at hbound
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hbound

/-- Exponential upper bound from stopping time: $n \le 2^{\sigma(n)}$ for terminating $n$. -/
theorem le_two_pow_collatzStoppingTime {n : ℕ} (h : CollatzTerminates n) :
    n ≤ 2 ^ collatzStoppingTime n := by
  simpa [iterate_collatzStoppingTime h] using
    le_two_pow_mul_iterate_collatzStep n (collatzStoppingTime n)

/-- Logarithmic lower bound on the total stopping time: for every terminating $n \ge 1$,
$\log n / \log 2 \le \sigma(n)$. -/
theorem log_div_log_two_le_collatzStoppingTime {n : ℕ} (hn : 1 ≤ n) (h : CollatzTerminates n) :
    Real.log (n : ℝ) / Real.log 2 ≤ (collatzStoppingTime n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [div_le_iff₀ hlog2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ collatzStoppingTime n := by
    exact_mod_cast le_two_pow_collatzStoppingTime h
  calc
    Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ collatzStoppingTime n) := Real.log_le_log hn_pos hpow
    _ = (collatzStoppingTime n : ℝ) * Real.log 2 := Real.log_pow 2 (collatzStoppingTime n)

/-- Concrete stopping-time evaluation: $\sigma(2) = 1$. -/
theorem collatzStoppingTime_two : collatzStoppingTime 2 = 1 := by
  simpa using collatzStoppingTime_two_pow 1

/-- Concrete stopping-time evaluation: $\sigma(3) = 5$. -/
theorem collatzStoppingTime_three : collatzStoppingTime 3 = 5 := by
  rw [collatzStoppingTime_eq_iff_of_terminates collatzTerminates_three]
  refine ⟨collatzStep_iterate_three, ?_⟩
  intro j hj
  have hs1 : collatzStep 3 = 5 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, collatzStep_two_mul_add_one]
  have hs2 : collatzStep 5 = 8 := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, collatzStep_two_mul_add_one]
  have hs3 : collatzStep 8 = 4 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, collatzStep_two_mul]
  have hs4 : collatzStep 4 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, collatzStep_two_mul]
  rcases j with _ | _ | _ | _ | _ | j
  · simp
  · simp [hs1]
  · simp [hs1, hs2]
  · simp [hs1, hs2, hs3]
  · simp [hs1, hs2, hs3, hs4]
  · omega

/-- Concrete stopping-time evaluation: $\sigma(10) = 5$. -/
theorem collatzStoppingTime_ten : collatzStoppingTime 10 = 5 := by
  have hs10 : collatzStep 10 = 5 := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, collatzStep_two_mul]
  have hs3 : collatzStep 3 = 5 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, collatzStep_two_mul_add_one]
  have h5 : collatzStoppingTime 5 = 4 := by
    have hstep := collatzStoppingTime_step (by omega : 2 ≤ 3) collatzTerminates_three
    rw [hs3, collatzStoppingTime_three] at hstep
    omega
  rw [collatzStoppingTime_step (by omega : 2 ≤ 10) collatzTerminates_ten, hs10, h5]

/-! ### 5. Conjecture Bridges -/

/-- Equivalence between `PaperLib.Nat.CollatzConjecture` and the classical $3n + 1$ formulation
using `Nat.collatzClassicStep`. -/
theorem collatzConjecture_iff_classic :
    CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatzClassicStep^[k] n = 1 := by
  rw [collatzConjecture_iff_exists_zero_le]
  refine ⟨fun h n hn ↦ (exists_iterate_collatzClassicStep_eq_one_iff hn).mpr (h n hn),
    fun h n hn ↦ (exists_iterate_collatzClassicStep_eq_one_iff hn).mp (h n hn)⟩

/-- Conditional termination of every positive integer under `PaperLib.Nat.CollatzConjecture`. -/
theorem CollatzConjecture.terminates (h : CollatzConjecture) {n : ℕ} (hn : 1 ≤ n) :
    CollatzTerminates n :=
  (collatzConjecture_iff_exists_zero_le.mp h) n hn

/-- Conditional stopping-time identity under `PaperLib.Nat.CollatzConjecture`. -/
theorem CollatzConjecture.iterate_collatzStoppingTime (h : CollatzConjecture) {n : ℕ}
    (hn : 1 ≤ n) : collatzStep^[collatzStoppingTime n] n = 1 :=
  Nat.iterate_collatzStoppingTime (CollatzConjecture.terminates h hn)

end Nat
