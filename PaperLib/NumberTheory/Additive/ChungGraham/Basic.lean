module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Chung–Graham Fibonacci Representations

This module develops the foundational theory of the **Chung–Graham representation** (1981) of
natural numbers using even-indexed Fibonacci numbers $F_{2r+2}$ ($r \ge 0$) with digits in
$\{0, 1, 2\}$. A finitely supported sequence $a : \mathbb{N} \to_0 \mathbb{N}$ is a valid
Chung–Graham representation if $a(i) \le 2$ for all $i$, $a(i) = 0$ for all odd $i$, and between
any two even indices $i < j$ with $a(i) = a(j) = 2$ there exists an even index $k$ with
$i < k < j$ and $a(k) = 0$.

With evaluation $\sum_{i} a(i) F_{i+2}$, every natural number $n \in \mathbb{N}$ admits a unique
valid Chung–Graham representation `PaperLib.Nat.chungGraham n`, giving an explicit equivalence
`PaperLib.Nat.chungGrahamEquiv` and even-indexed digit accessor `PaperLib.Nat.cgDigit n r`. All
results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Nat.IsChungGrahamRep`, `PaperLib.Nat.chungGrahamEval`: admissibility predicate for
  Chung–Graham representations and Fibonacci evaluation map $a \mapsto \sum_i a(i) F_{i+2}$.
* `PaperLib.Nat.HasNoUnclosedTwo`: predicate asserting that every even index $i < 2m$ with
  $a(i) = 2$ is followed by an even index $k \in (i, 2m)$ with $a(k) = 0$.
* `PaperLib.Nat.IsChungGrahamRep.eval_lt_fib`, `PaperLib.Nat.IsChungGrahamRep.eval_lt_fib_odd`,
  `PaperLib.Nat.IsChungGrahamRep.fib_odd_le_eval`,
  `PaperLib.Nat.support_lt_of_chungGrahamEval_lt_fib`,
  `PaperLib.Nat.IsChungGrahamRep.hasNoUnclosedTwo_of_eval_lt_fib_odd`: sharp Fibonacci interval
  bounds and their converses.
* `PaperLib.Nat.existsUnique_isChungGrahamRep`, `PaperLib.Nat.chungGraham`,
  `PaperLib.Nat.chungGrahamEquiv`: existence and uniqueness of Chung–Graham representations for
  every $n \in \mathbb{N}$.
* `PaperLib.Nat.cgDigit`, `PaperLib.Nat.sum_cgDigit_mul_fib`, `PaperLib.Nat.cgDigit_ext`,
  `PaperLib.Nat.exists_cgDigit_pos_of_pos`: even-indexed Chung–Graham digit API.
* `PaperLib.Nat.cgDigit_small_values`, `PaperLib.Nat.not_isChungGrahamRep_two_two`: small
  concrete evaluations for $n = 0, \dots, 8$ and sharpness witness showing non-uniqueness without
  the zero-between-twos condition.

## References

* Leonard Carlitz, *Fibonacci Representations*, The Fibonacci Quarterly **6** (1968),
  doi:10.1080/00150517.1968.12431213.
* John L. Brown, *Zeckendorf's Theorem and Some Applications*, The Fibonacci Quarterly **2**
  (1964), doi:10.1080/00150517.1964.12431482.
* Aviezri S. Fraenkel, *Systems of Numeration*, American Mathematical Monthly **92** (1985),
  doi:10.1080/00029890.1985.11971550.
* Peter J. Grabner, Pierre Liardet, and Robert F. Tichy, *Odometers and systems of numeration*,
  Acta Arithmetica **70** (1995), doi:10.4064/aa-70-2-103-123.
* Jean-Paul Allouche and Jeffrey Shallit, *Automatic Sequences: Theory, Applications,
  Generalizations*, Cambridge University Press (2003), doi:10.1017/cbo9780511546563.
* Rob Burns, *Shifting Zeckendorf and Chung-Graham representations*, arXiv:2507.06162 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Predicate, evaluation, and unclosed-two property -/

/-- A finitely supported sequence `a : ℕ →₀ ℕ` is a valid **Chung–Graham representation** if all
entries lie in `{0, 1, 2}`, all odd-indexed entries vanish, and between any two even indices
`i < j` with `a i = a j = 2` there exists an even index `k` with `i < k < j` and `a k = 0`. -/
def IsChungGrahamRep (a : ℕ →₀ ℕ) : Prop :=
  (∀ i, a i ≤ 2) ∧ (∀ i, Odd i → a i = 0) ∧
    ∀ i j, Even i → Even j → a i = 2 → a j = 2 → i < j →
      ∃ k, Even k ∧ i < k ∧ k < j ∧ a k = 0

/-- Definitional unfolding of `PaperLib.Nat.IsChungGrahamRep`. -/
theorem isChungGrahamRep_def (a : ℕ →₀ ℕ) :
    IsChungGrahamRep a ↔
      (∀ i, a i ≤ 2) ∧ (∀ i, Odd i → a i = 0) ∧
        ∀ i j, Even i → Even j → a i = 2 → a j = 2 → i < j →
          ∃ k, Even k ∧ i < k ∧ k < j ∧ a k = 0 :=
  Iff.rfl

/-- Every coefficient of a Chung–Graham representation is at most `2`. -/
theorem IsChungGrahamRep.le_two {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) (i : ℕ) : a i ≤ 2 :=
  ha.1 i

/-- Every odd-indexed coefficient of a Chung–Graham representation vanishes. -/
theorem IsChungGrahamRep.apply_eq_zero_of_odd {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) {i : ℕ}
    (hi : Odd i) : a i = 0 :=
  ha.2.1 i hi

/-- Every coefficient at an index of the form `2 * r + 1` vanishes in a Chung–Graham
representation. -/
theorem IsChungGrahamRep.apply_two_mul_add_one {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) (r : ℕ) :
    a (2 * r + 1) = 0 :=
  ha.apply_eq_zero_of_odd ⟨r, rfl⟩

/-- Any two occurrences of `2` at even indices `i < j` in a Chung–Graham representation are
separated by a `0` at an even index `k` with `i < k < j`. -/
theorem IsChungGrahamRep.exists_zero_between {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) {i j : ℕ}
    (hi : Even i) (hj : Even j) (hai : a i = 2) (haj : a j = 2) (hij : i < j) :
    ∃ k, Even k ∧ i < k ∧ k < j ∧ a k = 0 :=
  ha.2.2 i j hi hj hai haj hij

/-- The zero finitely supported sequence is a valid Chung–Graham representation. -/
@[simp, grind .]
theorem isChungGrahamRep_zero : IsChungGrahamRep (0 : ℕ →₀ ℕ) := by
  refine ⟨fun _ ↦ by simp, fun _ _ ↦ rfl, fun i _ _ _ hi _ _ ↦ ?_⟩
  simp at hi

/-- Characterization of when a singleton `Finsupp.single i c` is a Chung–Graham representation. -/
theorem isChungGrahamRep_single_iff {i c : ℕ} :
    IsChungGrahamRep (Finsupp.single i c) ↔ c ≤ 2 ∧ (Odd i → c = 0) := by
  classical
  constructor
  · intro ha
    refine ⟨?_, fun hi ↦ ?_⟩
    · simpa using ha.le_two i
    · simpa using ha.apply_eq_zero_of_odd hi
  · rintro ⟨hc, hodd⟩
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j₁ j₂ _ _ h1 h2 hlt ↦ ?_⟩
    · by_cases hj : j = i <;> simp [hj, hc]
    · by_cases hji : j = i
      · subst hji
        simp [hodd hj]
      · simp [Finsupp.single_eq_of_ne hji]
    · by_cases h1i : j₁ = i
      · by_cases h2i : j₂ = i
        · omega
        · simp [Finsupp.single_eq_of_ne h2i] at h2
      · simp [Finsupp.single_eq_of_ne h1i] at h1

/-- A singleton supported at an even index `2 * m` with coefficient `c ≤ 2` is a valid
Chung–Graham representation. -/
theorem isChungGrahamRep_single_two_mul (m c : ℕ) (hc : c ≤ 2) :
    IsChungGrahamRep (Finsupp.single (2 * m) c) :=
  isChungGrahamRep_single_iff.mpr
    ⟨hc, fun hodd ↦ False.elim ((_root_.Nat.not_odd_iff_even.mpr (even_two_mul m)) hodd)⟩

/-- Evaluation map of a finitely supported sequence `a : ℕ →₀ ℕ` in the shifted Fibonacci basis:
`chungGrahamEval a = ∑ i, a i * fib (i + 2)`. -/
def chungGrahamEval (a : ℕ →₀ ℕ) : ℕ :=
  a.sum fun i c ↦ c * fib (i + 2)

/-- Definitional unfolding of `PaperLib.Nat.chungGrahamEval`. -/
theorem chungGrahamEval_def (a : ℕ →₀ ℕ) :
    chungGrahamEval a = a.sum fun i c ↦ c * fib (i + 2) := by
  rfl

/-- Evaluating the zero sequence yields `0`. -/
@[simp, grind =]
theorem chungGrahamEval_zero : chungGrahamEval 0 = 0 := by
  simp [chungGrahamEval_def]

/-- Evaluating a singleton `Finsupp.single i c` yields `c * fib (i + 2)`. -/
@[simp]
theorem chungGrahamEval_single (i c : ℕ) :
    chungGrahamEval (Finsupp.single i c) = c * fib (i + 2) := by
  simp [chungGrahamEval_def]

/-- `PaperLib.Nat.chungGrahamEval` is additive on finitely supported sequences. -/
theorem chungGrahamEval_add (a b : ℕ →₀ ℕ) :
    chungGrahamEval (a + b) = chungGrahamEval a + chungGrahamEval b := by
  rw [chungGrahamEval_def, chungGrahamEval_def, chungGrahamEval_def]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- If `a` vanishes for all indices `N ≤ i`, then `chungGrahamEval a` equals the finite range sum
`∑ i ∈ Finset.range N, a i * fib (i + 2)`. -/
theorem chungGrahamEval_eq_sum_range {a : ℕ →₀ ℕ} {N : ℕ} (hsup : ∀ i, N ≤ i → a i = 0) :
    chungGrahamEval a = ∑ i ∈ Finset.range N, a i * fib (i + 2) := by
  rw [chungGrahamEval_def]
  refine Finsupp.sum_of_support_subset a ?_ _ (fun _ _ ↦ zero_mul _)
  intro i hi
  rw [Finsupp.mem_support_iff] at hi
  rw [Finset.mem_range]
  by_contra! hle
  exact hi (hsup i hle)

/-- Splitting off the `i`-th term from `chungGrahamEval a` via `a.update i 0`. -/
theorem chungGrahamEval_eq_add_update_zero (a : ℕ →₀ ℕ) (i : ℕ) :
    chungGrahamEval a = chungGrahamEval (a.update i 0) + a i * fib (i + 2) := by
  rw [chungGrahamEval_def, chungGrahamEval_def, ← Finsupp.erase_eq_update_zero, add_comm]
  exact (Finsupp.add_sum_erase' a i (fun j c ↦ c * fib (j + 2)) (fun _ ↦ zero_mul _)).symm

/-- Updating an index `i` where `a i = 0` to `c` adds `c * fib (i + 2)` to `chungGrahamEval a`. -/
theorem chungGrahamEval_update_of_apply_eq_zero {a : ℕ →₀ ℕ} {i : ℕ} (hi : a i = 0) (c : ℕ) :
    chungGrahamEval (a.update i c) = chungGrahamEval a + c * fib (i + 2) := by
  have heq : (a.update i c).update i 0 = a.update i 0 := by simp
  have h1 := chungGrahamEval_eq_add_update_zero (a.update i c) i
  have h2 := chungGrahamEval_eq_add_update_zero a i
  classical
  rw [heq, Finsupp.update_apply, ite_eq_left rfl] at h1
  rw [hi, zero_mul, add_zero] at h2
  rw [h1, h2]

/-- Replacing any single entry of a Chung–Graham representation by `0` preserves admissibility. -/
theorem IsChungGrahamRep.update_zero {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) (n : ℕ) :
    IsChungGrahamRep (a.update n 0) := by
  classical
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i j hi hj hai haj hij ↦ ?_⟩
  · rw [Finsupp.update_apply]
    split_ifs
    · exact _root_.Nat.zero_le 2
    · exact ha.le_two i
  · rw [Finsupp.update_apply]
    split_ifs
    · rfl
    · exact ha.apply_eq_zero_of_odd hi
  · rw [Finsupp.update_apply] at hai haj
    have hin : i ≠ n := by
      rintro rfl
      simp at hai
    have hjn : j ≠ n := by
      rintro rfl
      simp at haj
    rw [ite_eq_right hin] at hai
    rw [ite_eq_right hjn] at haj
    obtain ⟨k, hk_even, hik, hkj, hak⟩ := ha.exists_zero_between hi hj hai haj hij
    refine ⟨k, hk_even, hik, hkj, ?_⟩
    rw [Finsupp.update_apply]
    split_ifs
    · rfl
    · exact hak

/-- If a Chung–Graham representation `a` vanishes for `2 * (m + 1) ≤ i`, then `a.update (2 * m) 0`
vanishes for `2 * m ≤ i`. -/
theorem IsChungGrahamRep.update_two_mul_zero_support {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a)
    {m : ℕ} (hsup : ∀ i, 2 * (m + 1) ≤ i → a i = 0) :
    ∀ i, 2 * m ≤ i → a.update (2 * m) 0 i = 0 := by
  classical
  intro i hi
  rw [Finsupp.update_apply]
  split_ifs with him
  · rfl
  · rcases _root_.Nat.even_or_odd i with ⟨r, rfl⟩ | hodd
    · exact hsup (r + r) (by omega)
    · exact ha.apply_eq_zero_of_odd hodd

/-- Extending a Chung–Graham representation supported strictly below `2 * m` by setting index
`2 * m` to `1` preserves admissibility. -/
theorem IsChungGrahamRep.update_two_mul_one {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) {m : ℕ}
    (hsup : ∀ i, 2 * m ≤ i → a i = 0) :
    IsChungGrahamRep (a.update (2 * m) 1) := by
  classical
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i j hi hj hai haj hij ↦ ?_⟩
  · rw [Finsupp.update_apply]
    split_ifs
    · decide
    · exact ha.le_two i
  · rw [Finsupp.update_apply]
    split_ifs with him
    · subst him
      exact False.elim ((_root_.Nat.not_odd_iff_even.mpr (even_two_mul m)) hi)
    · exact ha.apply_eq_zero_of_odd hi
  · rw [Finsupp.update_apply] at hai haj
    have him : i ≠ 2 * m := by
      rintro rfl
      simp at hai
    have hjm : j ≠ 2 * m := by
      rintro rfl
      simp at haj
    rw [ite_eq_right him] at hai
    rw [ite_eq_right hjm] at haj
    have hj_lt : j < 2 * m := by
      by_contra! hle
      have : a j = 0 := hsup j hle
      omega
    obtain ⟨k, hk_even, hik, hkj, hak⟩ := ha.exists_zero_between hi hj hai haj hij
    refine ⟨k, hk_even, hik, hkj, ?_⟩
    rw [Finsupp.update_apply, ite_eq_right (by omega)]
    exact hak

/-- A sequence `a : ℕ →₀ ℕ` has no unclosed `2` below `2 * m` (`HasNoUnclosedTwo a m`) if every
even index `i < 2 * m` with `a i = 2` is followed by an even index `k` with `i < k < 2 * m` and
`a k = 0`. -/
def HasNoUnclosedTwo (a : ℕ →₀ ℕ) (m : ℕ) : Prop :=
  ∀ i, Even i → i < 2 * m → a i = 2 → ∃ k, Even k ∧ i < k ∧ k < 2 * m ∧ a k = 0

/-- Definitional unfolding of `PaperLib.Nat.HasNoUnclosedTwo`. -/
theorem hasNoUnclosedTwo_def (a : ℕ →₀ ℕ) (m : ℕ) :
    HasNoUnclosedTwo a m ↔
      ∀ i, Even i → i < 2 * m → a i = 2 → ∃ k, Even k ∧ i < k ∧ k < 2 * m ∧ a k = 0 :=
  Iff.rfl

/-- Every finitely supported sequence trivially has no unclosed `2` below `0`. -/
@[simp]
theorem hasNoUnclosedTwo_zero (a : ℕ →₀ ℕ) : HasNoUnclosedTwo a 0 := by
  simp [hasNoUnclosedTwo_def]

/-- The zero sequence has no unclosed `2` below any bound `2 * m`. -/
@[simp]
theorem hasNoUnclosedTwo_zero_left (m : ℕ) : HasNoUnclosedTwo 0 m := by
  intro i _ _ hi
  simp at hi

/-- Updating an entry at index `n ≥ 2 * m` does not affect `HasNoUnclosedTwo a m`. -/
theorem hasNoUnclosedTwo_update_of_le {a : ℕ →₀ ℕ} {m n : ℕ} (hmn : 2 * m ≤ n) (c : ℕ) :
    HasNoUnclosedTwo (a.update n c) m ↔ HasNoUnclosedTwo a m := by
  classical
  simp only [hasNoUnclosedTwo_def, Finsupp.update_apply]
  constructor <;> intro h i hi hil hai
  · obtain ⟨k, hk, hik, hkl, hak⟩ := h i hi hil (by rwa [ite_eq_right (by omega)])
    exact ⟨k, hk, hik, hkl, by rwa [ite_eq_right (by omega)] at hak⟩
  · rw [ite_eq_right (by omega)] at hai
    obtain ⟨k, hk, hik, hkl, hak⟩ := h i hi hil hai
    exact ⟨k, hk, hik, hkl, by rwa [ite_eq_right (by omega)]⟩

/-- If `a (2 * m) = 0`, then `a` has no unclosed `2` below `2 * (m + 1)`. -/
theorem hasNoUnclosedTwo_succ_of_apply_eq_zero {a : ℕ →₀ ℕ} {m : ℕ} (h0 : a (2 * m) = 0) :
    HasNoUnclosedTwo a (m + 1) := by
  intro i hi hil hai
  have him : i < 2 * m := by
    rcases hi with ⟨r, rfl⟩
    have hne : r + r ≠ 2 * m := by
      intro heq
      rw [heq, h0] at hai
      omega
    omega
  exact ⟨2 * m, even_two_mul m, him, by omega, h0⟩

/-- If `a (2 * m) = 1`, then `HasNoUnclosedTwo a (m + 1)` is equivalent to
`HasNoUnclosedTwo a m`. -/
theorem hasNoUnclosedTwo_succ_iff_of_apply_eq_one {a : ℕ →₀ ℕ} {m : ℕ} (h1 : a (2 * m) = 1) :
    HasNoUnclosedTwo a (m + 1) ↔ HasNoUnclosedTwo a m := by
  constructor
  · intro h i hi hil hai
    obtain ⟨k, hk, hik, hkl, hak⟩ := h i hi (by omega) hai
    have hkm : k ≠ 2 * m := by
      intro heq
      rw [heq, h1] at hak
      omega
    have hk_lt : k < 2 * m := by
      rcases hk with ⟨r, rfl⟩
      omega
    exact ⟨k, hk, hik, hk_lt, hak⟩
  · intro h i hi hil hai
    have him : i < 2 * m := by
      rcases hi with ⟨r, rfl⟩
      have hne : r + r ≠ 2 * m := by
        intro heq
        rw [heq, h1] at hai
        omega
      omega
    obtain ⟨k, hk, hik, hkl, hak⟩ := h i hi him hai
    exact ⟨k, hk, hik, by omega, hak⟩

/-- If `a (2 * m) = 2`, then `a` has an unclosed `2` at `2 * m < 2 * (m + 1)`. -/
theorem not_hasNoUnclosedTwo_succ_of_apply_eq_two {a : ℕ →₀ ℕ} {m : ℕ} (h2 : a (2 * m) = 2) :
    ¬ HasNoUnclosedTwo a (m + 1) := by
  intro h
  obtain ⟨k, hk, hik, hkl, _⟩ := h (2 * m) (even_two_mul m) (by omega) h2
  rcases hk with ⟨r, rfl⟩
  omega

/-- In a Chung–Graham representation `a`, if `a (2 * m) = 2`, then every earlier `2` at an even
index `i < 2 * m` must already be closed by a `0` before `2 * m`. -/
theorem IsChungGrahamRep.hasNoUnclosedTwo_of_apply_two_mul_eq_two {a : ℕ →₀ ℕ}
    (ha : IsChungGrahamRep a) {m : ℕ} (h2 : a (2 * m) = 2) : HasNoUnclosedTwo a m :=
  fun _ hi hil hai ↦ ha.exists_zero_between hi (even_two_mul m) hai h2 hil

/-- Extending a Chung–Graham representation supported strictly below `2 * m` by setting index
`2 * m` to `2` preserves admissibility whenever `HasNoUnclosedTwo a m` holds. -/
theorem IsChungGrahamRep.update_two_mul_two {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) {m : ℕ}
    (hsup : ∀ i, 2 * m ≤ i → a i = 0) (huncl : HasNoUnclosedTwo a m) :
    IsChungGrahamRep (a.update (2 * m) 2) := by
  classical
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i j hi hj hai haj hij ↦ ?_⟩
  · rw [Finsupp.update_apply]
    split_ifs
    · exact le_rfl
    · exact ha.le_two i
  · rw [Finsupp.update_apply]
    split_ifs with him
    · subst him
      exact False.elim ((_root_.Nat.not_odd_iff_even.mpr (even_two_mul m)) hi)
    · exact ha.apply_eq_zero_of_odd hi
  · rw [Finsupp.update_apply] at hai haj
    have him : i < 2 * m := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · have hjm : j ≤ 2 * m := by
          by_contra! hjgt
          have : a j = 0 := hsup j hjgt.le
          rw [ite_eq_right (by omega)] at haj
          omega
        omega
      · have : a i = 0 := hsup i hle
        rw [ite_eq_right (by omega)] at hai
        omega
    rw [ite_eq_right him.ne] at hai
    by_cases hjm : j = 2 * m
    · obtain ⟨k, hk, hik, hkl, hak⟩ := huncl i hi him hai
      exact ⟨k, hk, hik, by omega, by rwa [Finsupp.update_apply, ite_eq_right hkl.ne]⟩
    · have hj_lt : j < 2 * m := by
        by_contra! hle
        have : a j = 0 := hsup j hle
        rw [ite_eq_right hjm] at haj
        omega
      rw [ite_eq_right hjm] at haj
      obtain ⟨k, hk, hik, hkj, hak⟩ := ha.exists_zero_between hi hj hai haj hij
      exact ⟨k, hk, hik, hkj, by rwa [Finsupp.update_apply, ite_eq_right (by omega)]⟩

/-- Extending a Chung–Graham representation supported strictly below `2 * m` at index `2 * m` by
`c ≤ 2` preserves admissibility whenever `c = 2 → HasNoUnclosedTwo a m`. -/
theorem IsChungGrahamRep.update_two_mul {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) {m c : ℕ}
    (hsup : ∀ i, 2 * m ≤ i → a i = 0) (hc : c ≤ 2) (huncl : c = 2 → HasNoUnclosedTwo a m) :
    IsChungGrahamRep (a.update (2 * m) c) := by
  rcases _root_.Nat.le_succ_iff.mp hc with hc1 | rfl
  · rcases _root_.Nat.le_succ_iff.mp hc1 with hc0 | rfl
    · obtain rfl : c = 0 := _root_.Nat.le_zero.mp hc0
      have heq : a.update (2 * m) 0 = a := by
        rw [← hsup (2 * m) le_rfl, Finsupp.update_self]
      rwa [heq]
    · exact ha.update_two_mul_one hsup
  · exact ha.update_two_mul_two hsup (huncl rfl)

/-! ### Sharp interval bounds -/

private lemma interval_bounds_aux (m : ℕ) :
    ∀ {a : ℕ →₀ ℕ}, IsChungGrahamRep a → (∀ i, 2 * m ≤ i → a i = 0) →
      chungGrahamEval a < fib (2 * m + 2) ∧
        (HasNoUnclosedTwo a m → chungGrahamEval a < fib (2 * m + 1)) ∧
        (¬ HasNoUnclosedTwo a m → fib (2 * m + 1) ≤ chungGrahamEval a) := by
  induction m with
  | zero =>
    intro a _ hsup
    have ha0 : a = 0 := Finsupp.ext fun i ↦ hsup i (_root_.Nat.zero_le i)
    subst ha0
    simp
  | succ m ih =>
    intro a ha hsup
    set a' := a.update (2 * m) 0
    have ha' : IsChungGrahamRep a' := ha.update_zero (2 * m)
    have hsup' : ∀ i, 2 * m ≤ i → a' i = 0 := ha.update_two_mul_zero_support hsup
    obtain ⟨hlt2, hlt1, hle1⟩ := ih ha' hsup'
    have heq : chungGrahamEval a = chungGrahamEval a' + a (2 * m) * fib (2 * m + 2) :=
      chungGrahamEval_eq_add_update_zero a (2 * m)
    have huncl_eq : HasNoUnclosedTwo a' m ↔ HasNoUnclosedTwo a m :=
      hasNoUnclosedTwo_update_of_le le_rfl 0
    have hfib_odd : fib (2 * (m + 1) + 1) = fib (2 * m + 1) + fib (2 * m + 2) :=
      fib_add_two (n := 2 * m + 1)
    have hfib_even : fib (2 * (m + 1) + 2) = fib (2 * m + 1) + 2 * fib (2 * m + 2) := by
      have h3 : fib (2 * m + 3) = fib (2 * m + 1) + fib (2 * m + 2) := fib_add_two
      have h4 : fib (2 * (m + 1) + 2) = fib (2 * m + 2) + fib (2 * m + 3) := fib_add_two
      omega
    have hpos_odd : 0 < fib (2 * m + 1) := fib_pos.mpr (by omega)
    have hle_fib : fib (2 * m + 1) ≤ fib (2 * m + 2) := fib_le_fib_succ
    have hc : a (2 * m) ≤ 2 := ha.le_two (2 * m)
    rcases (by omega : a (2 * m) = 0 ∨ a (2 * m) = 1 ∨ a (2 * m) = 2) with h0 | h1 | h2
    · rw [h0, zero_mul, add_zero] at heq
      refine ⟨by omega, fun _ ↦ by omega, fun hnot ↦ ?_⟩
      exact False.elim (hnot (hasNoUnclosedTwo_succ_of_apply_eq_zero h0))
    · rw [h1, one_mul] at heq
      have hiff := hasNoUnclosedTwo_succ_iff_of_apply_eq_one h1
      refine ⟨by omega, fun hno ↦ ?_, fun hnot ↦ ?_⟩
      · have hno' : HasNoUnclosedTwo a' m := huncl_eq.mpr (hiff.mp hno)
        have := hlt1 hno'
        omega
      · have hnot' : ¬ HasNoUnclosedTwo a' m := fun hno' ↦ hnot (hiff.mpr (huncl_eq.mp hno'))
        have := hle1 hnot'
        omega
    · have hno : HasNoUnclosedTwo a m := ha.hasNoUnclosedTwo_of_apply_two_mul_eq_two h2
      have hno' : HasNoUnclosedTwo a' m := huncl_eq.mpr hno
      have hlt' : chungGrahamEval a' < fib (2 * m + 1) := hlt1 hno'
      rw [h2] at heq
      refine ⟨by omega, fun hyes ↦ ?_, fun _ ↦ by omega⟩
      exact False.elim (not_hasNoUnclosedTwo_succ_of_apply_eq_two h2 hyes)

/-- Every Chung–Graham representation vanishing at indices `≥ 2 * m` evaluates strictly below
`fib (2 * m + 2)`. -/
theorem IsChungGrahamRep.eval_lt_fib {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) {m : ℕ}
    (hsup : ∀ i, 2 * m ≤ i → a i = 0) : chungGrahamEval a < fib (2 * m + 2) :=
  (interval_bounds_aux m ha hsup).1

/-- If a Chung–Graham representation vanishes at indices `≥ 2 * m` and has no unclosed `2` below
`2 * m`, then its evaluation lies strictly below `fib (2 * m + 1)`. -/
theorem IsChungGrahamRep.eval_lt_fib_odd {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) {m : ℕ}
    (hsup : ∀ i, 2 * m ≤ i → a i = 0) (huncl : HasNoUnclosedTwo a m) :
    chungGrahamEval a < fib (2 * m + 1) :=
  (interval_bounds_aux m ha hsup).2.1 huncl

/-- Any finitely supported sequence with `chungGrahamEval a < fib (2 * m + 2)` vanishes at all
indices `i ≥ 2 * m`. -/
theorem support_lt_of_chungGrahamEval_lt_fib {a : ℕ →₀ ℕ}
    {m : ℕ} (heval : chungGrahamEval a < fib (2 * m + 2)) : ∀ i, 2 * m ≤ i → a i = 0 := by
  intro i hi
  by_contra hne
  have hai : 1 ≤ a i := _root_.Nat.pos_of_ne_zero hne
  have him : 2 * m + 2 ≤ i + 2 := by omega
  have hfib : fib (2 * m + 2) ≤ fib (i + 2) := fib_mono him
  have heq := chungGrahamEval_eq_add_update_zero a i
  have hle : fib (i + 2) ≤ a i * fib (i + 2) := _root_.Nat.le_mul_of_pos_left _ hai
  omega

/-- If a Chung–Graham representation has an unclosed `2` below `2 * m` (`¬ HasNoUnclosedTwo a m`),
then its evaluation is at least `fib (2 * m + 1)`. -/
theorem IsChungGrahamRep.fib_odd_le_eval {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) {m : ℕ}
    (huncl : ¬ HasNoUnclosedTwo a m) : fib (2 * m + 1) ≤ chungGrahamEval a := by
  by_contra! hlt
  have hlt2 : chungGrahamEval a < fib (2 * m + 2) :=
    lt_of_lt_of_le hlt fib_le_fib_succ
  have hsup := support_lt_of_chungGrahamEval_lt_fib hlt2
  have hle := (interval_bounds_aux m ha hsup).2.2 huncl
  omega

/-- Any Chung–Graham representation with `chungGrahamEval a < fib (2 * m + 1)` has no unclosed `2`
below `2 * m`. -/
theorem IsChungGrahamRep.hasNoUnclosedTwo_of_eval_lt_fib_odd {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a)
    {m : ℕ} (heval : chungGrahamEval a < fib (2 * m + 1)) : HasNoUnclosedTwo a m := by
  by_contra huncl
  have hle := ha.fib_odd_le_eval huncl
  omega

/-! ### Existence and uniqueness -/

private lemma exists_isChungGrahamRep_of_lt_fib (m : ℕ) :
    ∀ {n : ℕ}, n < fib (2 * m + 2) →
      ∃ a : ℕ →₀ ℕ, IsChungGrahamRep a ∧ (∀ i, 2 * m ≤ i → a i = 0) ∧ chungGrahamEval a = n := by
  induction m with
  | zero =>
    intro n hn
    rw [mul_zero, zero_add, fib_two] at hn
    obtain rfl : n = 0 := _root_.Nat.lt_one_iff.mp hn
    exact ⟨0, isChungGrahamRep_zero, fun _ _ ↦ rfl, chungGrahamEval_zero⟩
  | succ m ih =>
    intro n hn
    have hfib_even : fib (2 * (m + 1) + 2) = fib (2 * m + 1) + 2 * fib (2 * m + 2) := by
      have h3 : fib (2 * m + 3) = fib (2 * m + 1) + fib (2 * m + 2) := fib_add_two
      have h4 : fib (2 * (m + 1) + 2) = fib (2 * m + 2) + fib (2 * m + 3) := fib_add_two
      omega
    have hle_fib : fib (2 * m + 1) ≤ fib (2 * m + 2) := fib_le_fib_succ
    by_cases h1 : n < fib (2 * m + 2)
    · obtain ⟨a, ha, hsup, heval⟩ := ih h1
      exact ⟨a, ha, fun i hi ↦ hsup i (by omega), heval⟩
    · by_cases h2 : n < 2 * fib (2 * m + 2)
      · obtain ⟨a', ha', hsup', heval'⟩ := ih (n := n - fib (2 * m + 2)) (by omega)
        refine ⟨a'.update (2 * m) 1, ha'.update_two_mul_one hsup', fun i hi ↦ ?_, ?_⟩
        · classical
          rw [Finsupp.update_apply, ite_eq_right (by omega)]
          exact hsup' i (by omega)
        · rw [chungGrahamEval_update_of_apply_eq_zero (hsup' (2 * m) le_rfl), one_mul, heval']
          omega
      · have hr_lt_odd : n - 2 * fib (2 * m + 2) < fib (2 * m + 1) := by omega
        obtain ⟨a', ha', hsup', heval'⟩ :=
          ih (n := n - 2 * fib (2 * m + 2)) (lt_of_lt_of_le hr_lt_odd hle_fib)
        have huncl : HasNoUnclosedTwo a' m :=
          ha'.hasNoUnclosedTwo_of_eval_lt_fib_odd (heval'.symm ▸ hr_lt_odd)
        refine ⟨a'.update (2 * m) 2, ha'.update_two_mul_two hsup' huncl, fun i hi ↦ ?_, ?_⟩
        · classical
          rw [Finsupp.update_apply, ite_eq_right (by omega)]
          exact hsup' i (by omega)
        · rw [chungGrahamEval_update_of_apply_eq_zero (hsup' (2 * m) le_rfl), heval']
          omega

private lemma eq_of_isChungGrahamRep_eval_eq_of_support (m : ℕ) :
    ∀ {a b : ℕ →₀ ℕ}, IsChungGrahamRep a → IsChungGrahamRep b →
      (∀ i, 2 * m ≤ i → a i = 0) → (∀ i, 2 * m ≤ i → b i = 0) →
      chungGrahamEval a = chungGrahamEval b → a = b := by
  induction m with
  | zero =>
    intro a b _ _ ha_sup hb_sup _
    ext i
    rw [ha_sup i (_root_.Nat.zero_le i), hb_sup i (_root_.Nat.zero_le i)]
  | succ m ih =>
    intro a b ha hb ha_sup hb_sup heval
    set a' := a.update (2 * m) 0
    set b' := b.update (2 * m) 0
    have ha' : IsChungGrahamRep a' := ha.update_zero (2 * m)
    have hb' : IsChungGrahamRep b' := hb.update_zero (2 * m)
    have ha'_sup : ∀ i, 2 * m ≤ i → a' i = 0 := ha.update_two_mul_zero_support ha_sup
    have hb'_sup : ∀ i, 2 * m ≤ i → b' i = 0 := hb.update_two_mul_zero_support hb_sup
    have hlt_a' : chungGrahamEval a' < fib (2 * m + 2) := ha'.eval_lt_fib ha'_sup
    have hlt_b' : chungGrahamEval b' < fib (2 * m + 2) := hb'.eval_lt_fib hb'_sup
    have heq_a : chungGrahamEval a = chungGrahamEval a' + a (2 * m) * fib (2 * m + 2) :=
      chungGrahamEval_eq_add_update_zero a (2 * m)
    have heq_b : chungGrahamEval b = chungGrahamEval b' + b (2 * m) * fib (2 * m + 2) :=
      chungGrahamEval_eq_add_update_zero b (2 * m)
    have hdigit : a (2 * m) = b (2 * m) := by
      rcases lt_trichotomy (a (2 * m)) (b (2 * m)) with hlt | heq | hgt
      · have h1 : a (2 * m) + 1 ≤ b (2 * m) := hlt
        have hmul : (a (2 * m) + 1) * fib (2 * m + 2) ≤ b (2 * m) * fib (2 * m + 2) :=
          _root_.Nat.mul_le_mul_right _ h1
        rw [add_mul, one_mul] at hmul
        omega
      · exact heq
      · have h1 : b (2 * m) + 1 ≤ a (2 * m) := hgt
        have hmul : (b (2 * m) + 1) * fib (2 * m + 2) ≤ a (2 * m) * fib (2 * m + 2) :=
          _root_.Nat.mul_le_mul_right _ h1
        rw [add_mul, one_mul] at hmul
        omega
    have heval' : chungGrahamEval a' = chungGrahamEval b' := by
      rw [hdigit] at heq_a
      omega
    have hab' : a' = b' := ih ha' hb' ha'_sup hb'_sup heval'
    ext i
    by_cases hi : i = 2 * m
    · subst hi
      exact hdigit
    · have hi' : a' i = b' i := DFunLike.congr_fun hab' i
      classical
      simpa [a', b', Finsupp.update_apply, hi] using hi'

/-- Uniqueness of Chung–Graham representations: two valid Chung–Graham representations with the
same evaluation are equal. -/
theorem IsChungGrahamRep.eq_of_eval_eq {a b : ℕ →₀ ℕ} (ha : IsChungGrahamRep a)
    (hb : IsChungGrahamRep b) (heval : chungGrahamEval a = chungGrahamEval b) : a = b := by
  set n := chungGrahamEval a
  have hn_lt : n < fib (2 * n + 2) := by
    rcases _root_.Nat.lt_or_ge n 2 with hn2 | hn2
    · rcases (by omega : n = 0 ∨ n = 1) with hn0 | hn1
      · rw [hn0]
        decide
      · rw [hn1]
        decide
    · have h5 : 5 ≤ 2 * n + 2 := by omega
      have hle : 2 * n + 2 ≤ fib (2 * n + 2) := le_fib_self h5
      omega
  have ha_sup : ∀ i, 2 * n ≤ i → a i = 0 := support_lt_of_chungGrahamEval_lt_fib hn_lt
  have hb_sup : ∀ i, 2 * n ≤ i → b i = 0 :=
    support_lt_of_chungGrahamEval_lt_fib (heval.symm ▸ hn_lt)
  exact eq_of_isChungGrahamRep_eval_eq_of_support n ha hb ha_sup hb_sup heval

/-- **Chung–Graham's Theorem**: every natural number `n` admits a unique valid Chung–Graham
representation `a : ℕ →₀ ℕ` with `chungGrahamEval a = n`. -/
theorem existsUnique_isChungGrahamRep (n : ℕ) :
    ∃! a : ℕ →₀ ℕ, IsChungGrahamRep a ∧ chungGrahamEval a = n := by
  have hn_lt : n < fib (2 * n + 2) := by
    rcases _root_.Nat.lt_or_ge n 2 with hn2 | hn2
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
    · have hle : 2 * n + 2 ≤ fib (2 * n + 2) := le_fib_self (by omega)
      omega
  obtain ⟨a, ha, _, heval⟩ := exists_isChungGrahamRep_of_lt_fib n hn_lt
  refine ⟨a, ⟨ha, heval⟩, ?_⟩
  rintro b ⟨hb, heval_b⟩
  exact hb.eq_of_eval_eq ha (heval_b.trans heval.symm)

/-- The canonical Chung–Graham representation of a natural number `n : ℕ` as a finitely supported
sequence `ℕ →₀ ℕ`. -/
noncomputable def chungGraham (n : ℕ) : ℕ →₀ ℕ :=
  (existsUnique_isChungGrahamRep n).choose

/-- Definitional unfolding of `PaperLib.Nat.chungGraham`. -/
theorem chungGraham_def (n : ℕ) : chungGraham n = (existsUnique_isChungGrahamRep n).choose := by
  rfl

/-- `PaperLib.Nat.chungGraham n` is always a valid Chung–Graham representation. -/
theorem isChungGrahamRep_chungGraham (n : ℕ) : IsChungGrahamRep (chungGraham n) :=
  (existsUnique_isChungGrahamRep n).choose_spec.1.1

/-- Evaluating `PaperLib.Nat.chungGraham n` recovers `n`. -/
@[simp, grind =]
theorem chungGrahamEval_chungGraham (n : ℕ) : chungGrahamEval (chungGraham n) = n :=
  (existsUnique_isChungGrahamRep n).choose_spec.1.2

/-- Any valid Chung–Graham representation evaluating to `n` coincides with
`PaperLib.Nat.chungGraham n`. -/
theorem chungGraham_unique {n : ℕ} {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a)
    (heval : chungGrahamEval a = n) : chungGraham n = a :=
  ((existsUnique_isChungGrahamRep n).choose_spec.2 a ⟨ha, heval⟩).symm

/-- `PaperLib.Nat.chungGraham` is left inverse to `PaperLib.Nat.chungGrahamEval` on valid
Chung–Graham representations. -/
@[simp]
theorem chungGraham_chungGrahamEval {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) :
    chungGraham (chungGrahamEval a) = a :=
  chungGraham_unique ha rfl

/-- The Chung–Graham representation of `0` is the zero sequence. -/
@[simp, grind =]
theorem chungGraham_zero : chungGraham 0 = 0 :=
  chungGraham_unique isChungGrahamRep_zero chungGrahamEval_zero

/-- `PaperLib.Nat.chungGraham n = 0` if and only if `n = 0`. -/
@[simp]
theorem chungGraham_eq_zero_iff {n : ℕ} : chungGraham n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have he := congrArg chungGrahamEval h
    simpa using he
  · rintro rfl
    exact chungGraham_zero

/-- `PaperLib.Nat.chungGraham` is injective on `ℕ`. -/
theorem chungGraham_injective : Function.Injective chungGraham := by
  intro m n h
  have he := congrArg chungGrahamEval h
  simpa using he

/-- `chungGraham m = chungGraham n` if and only if `m = n`. -/
@[simp]
theorem chungGraham_eq_iff {m n : ℕ} : chungGraham m = chungGraham n ↔ m = n :=
  chungGraham_injective.eq_iff

/-- **Chung–Graham Equivalence**: canonical bijection between `ℕ` and valid Chung–Graham
representations `{a : ℕ →₀ ℕ // IsChungGrahamRep a}`. -/
noncomputable def chungGrahamEquiv : ℕ ≃ {a : ℕ →₀ ℕ // IsChungGrahamRep a} where
  toFun n := ⟨chungGraham n, isChungGrahamRep_chungGraham n⟩
  invFun a := chungGrahamEval a.val
  left_inv := chungGrahamEval_chungGraham
  right_inv a := Subtype.ext (chungGraham_chungGrahamEval a.property)

/-- Forward evaluation of `PaperLib.Nat.chungGrahamEquiv`. -/
@[simp]
theorem chungGrahamEquiv_apply (n : ℕ) :
    chungGrahamEquiv n = ⟨chungGraham n, isChungGrahamRep_chungGraham n⟩ := by
  rfl

/-- Coercion of `PaperLib.Nat.chungGrahamEquiv n` to `ℕ →₀ ℕ` equals
`PaperLib.Nat.chungGraham n`. -/
theorem coe_chungGrahamEquiv_apply (n : ℕ) :
    (chungGrahamEquiv n : ℕ →₀ ℕ) = chungGraham n := by
  rfl

/-- Inverse evaluation of `PaperLib.Nat.chungGrahamEquiv`. -/
@[simp]
theorem chungGrahamEquiv_symm_apply (a : {a : ℕ →₀ ℕ // IsChungGrahamRep a}) :
    chungGrahamEquiv.symm a = chungGrahamEval a.val := by
  rfl

/-! ### Even-indexed digit accessor -/

/-- The `r`-th even-indexed Chung–Graham digit of `n`, equal to `chungGraham n (2 * r)`, i.e.,
the coefficient of `fib (2 * r + 2)` in the Chung–Graham representation of `n`. -/
noncomputable def cgDigit (n r : ℕ) : ℕ :=
  chungGraham n (2 * r)

/-- Definitional unfolding of `PaperLib.Nat.cgDigit`. -/
theorem cgDigit_def (n r : ℕ) : cgDigit n r = chungGraham n (2 * r) := by
  rfl

/-- Every Chung–Graham digit of `0` is `0`. -/
@[simp, grind =]
theorem cgDigit_zero (r : ℕ) : cgDigit 0 r = 0 := by
  simp [cgDigit_def]

/-- Every Chung–Graham digit is at most `2`. -/
theorem cgDigit_le_two (n r : ℕ) : cgDigit n r ≤ 2 :=
  (isChungGrahamRep_chungGraham n).le_two (2 * r)

/-- All odd-indexed coefficients of `PaperLib.Nat.chungGraham n` vanish. -/
@[simp]
theorem chungGraham_two_mul_add_one (n r : ℕ) : chungGraham n (2 * r + 1) = 0 :=
  (isChungGrahamRep_chungGraham n).apply_two_mul_add_one r

/-- If `n < fib (2 * r + 2)`, then the `r`-th Chung–Graham digit of `n` is `0`. -/
theorem cgDigit_eq_zero_of_lt_fib {n r : ℕ} (hn : n < fib (2 * r + 2)) : cgDigit n r = 0 := by
  rw [cgDigit_def]
  refine support_lt_of_chungGrahamEval_lt_fib ?_ (2 * r) le_rfl
  simpa using hn

private lemma sum_range_two_mul_of_odd_zero (m : ℕ) (f : ℕ → ℕ)
    (hodd : ∀ r, f (2 * r + 1) = 0) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ r ∈ Finset.range m, f (2 * r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, hodd m, add_zero, ih,
      Finset.sum_range_succ]

/-- If `n < fib (2 * m + 2)`, then `n` is recovered by summing the first `m` Chung–Graham digits
against `fib (2 * r + 2)`. -/
theorem sum_cgDigit_mul_fib {n m : ℕ} (hn : n < fib (2 * m + 2)) :
    ∑ r ∈ Finset.range m, cgDigit n r * fib (2 * r + 2) = n := by
  have hsup : ∀ i, 2 * m ≤ i → chungGraham n i = 0 :=
    support_lt_of_chungGrahamEval_lt_fib (by simpa using hn)
  have heval : n = ∑ i ∈ Finset.range (2 * m), chungGraham n i * fib (i + 2) := by
    have h := chungGrahamEval_eq_sum_range hsup
    rwa [chungGrahamEval_chungGraham] at h
  conv_rhs => rw [heval]
  refine (sum_range_two_mul_of_odd_zero m (fun i ↦ chungGraham n i * fib (i + 2)) fun r ↦ ?_).symm
  simp

/-- Two natural numbers with the same Chung–Graham digits at all even indices are equal. -/
theorem cgDigit_ext {m n : ℕ} (h : ∀ r, cgDigit m r = cgDigit n r) : m = n := by
  rw [← chungGraham_eq_iff]
  ext i
  rcases _root_.Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simpa [cgDigit_def, two_mul] using h r
  · simp

/-- Every positive natural number has at least one strictly positive Chung–Graham digit. -/
theorem exists_cgDigit_pos_of_pos {n : ℕ} (hn : 0 < n) : ∃ r, 0 < cgDigit n r := by
  by_contra! h
  have h0 : ∀ r, cgDigit n r = 0 := fun r ↦ _root_.Nat.le_zero.mp (h r)
  have hn0 : n = 0 := cgDigit_ext fun r ↦ by simp [h0 r]
  omega

/-! ### Concrete small values and sharpness witness -/

private lemma isChungGrahamRep_single_zero_add_single_two {c₀ c₁ : ℕ} (hc₀ : c₀ ≤ 2)
    (hc₁ : c₁ ≤ 2) (hnot : ¬ (c₀ = 2 ∧ c₁ = 2)) :
    IsChungGrahamRep (Finsupp.single 0 c₀ + Finsupp.single 2 c₁) := by
  classical
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i j _ _ hai haj hij ↦ ?_⟩
  · simp only [add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · simp only [add_apply, Finsupp.single_apply]
    have hi0 : i ≠ 0 := by rintro rfl; exact absurd hi (by decide)
    have hi2 : i ≠ 2 := by rintro rfl; exact absurd hi (by decide)
    simp [hi0, hi2]
  · simp only [add_apply, Finsupp.single_apply] at hai haj
    have hi_cases : i = 0 ∨ i = 2 := by
      by_contra! hne
      simp [hne.1, hne.2] at hai
    have hj_cases : j = 0 ∨ j = 2 := by
      by_contra! hne
      simp [hne.1, hne.2] at haj
    rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
    · omega
    · simp only [↓reduceIte, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, add_zero, zero_add]
        at hai haj
      exact False.elim (hnot ⟨hai, haj⟩)
    · omega
    · omega

/-- Explicit Chung–Graham representation of `1`: `1 = 1 · F_2`. -/
theorem chungGraham_one : chungGraham 1 = Finsupp.single 0 1 :=
  chungGraham_unique (isChungGrahamRep_single_two_mul 0 1 (by decide))
    (by rw [chungGrahamEval_single]; decide)

/-- Explicit Chung–Graham representation of `2`: `2 = 2 · F_2`. -/
theorem chungGraham_two : chungGraham 2 = Finsupp.single 0 2 :=
  chungGraham_unique (isChungGrahamRep_single_two_mul 0 2 (by decide))
    (by rw [chungGrahamEval_single]; decide)

/-- Explicit Chung–Graham representation of `3`: `3 = 1 · F_4`. -/
theorem chungGraham_three : chungGraham 3 = Finsupp.single 2 1 :=
  chungGraham_unique (isChungGrahamRep_single_two_mul 1 1 (by decide))
    (by rw [chungGrahamEval_single]; decide)

/-- Explicit Chung–Graham representation of `4`: `4 = 1 · F_2 + 1 · F_4`. -/
theorem chungGraham_four : chungGraham 4 = Finsupp.single 0 1 + Finsupp.single 2 1 :=
  chungGraham_unique
    (isChungGrahamRep_single_zero_add_single_two (by decide) (by decide) (by decide))
    (by rw [chungGrahamEval_add, chungGrahamEval_single, chungGrahamEval_single]; decide)

/-- Explicit Chung–Graham representation of `5`: `5 = 2 · F_2 + 1 · F_4`. -/
theorem chungGraham_five : chungGraham 5 = Finsupp.single 0 2 + Finsupp.single 2 1 :=
  chungGraham_unique
    (isChungGrahamRep_single_zero_add_single_two (by decide) (by decide) (by decide))
    (by rw [chungGrahamEval_add, chungGrahamEval_single, chungGrahamEval_single]; decide)

/-- Explicit Chung–Graham representation of `6`: `6 = 2 · F_4`. -/
theorem chungGraham_six : chungGraham 6 = Finsupp.single 2 2 :=
  chungGraham_unique (isChungGrahamRep_single_two_mul 1 2 (by decide))
    (by rw [chungGrahamEval_single]; decide)

/-- Explicit Chung–Graham representation of `7`: `7 = 1 · F_2 + 2 · F_4`. -/
theorem chungGraham_seven : chungGraham 7 = Finsupp.single 0 1 + Finsupp.single 2 2 :=
  chungGraham_unique
    (isChungGrahamRep_single_zero_add_single_two (by decide) (by decide) (by decide))
    (by rw [chungGrahamEval_add, chungGrahamEval_single, chungGrahamEval_single]; decide)

/-- Explicit Chung–Graham representation of `8`: `8 = 1 · F_6`. -/
theorem chungGraham_eight : chungGraham 8 = Finsupp.single 4 1 :=
  chungGraham_unique (isChungGrahamRep_single_two_mul 2 1 (by decide))
    (by rw [chungGrahamEval_single]; decide)

/-- Concrete table of Chung–Graham digits `cgDigit n r` for `0 ≤ n ≤ 8`. -/
theorem cgDigit_small_values :
    (∀ r, cgDigit 0 r = 0) ∧
      (cgDigit 1 0 = 1 ∧ ∀ r, 1 ≤ r → cgDigit 1 r = 0) ∧
      (cgDigit 2 0 = 2 ∧ ∀ r, 1 ≤ r → cgDigit 2 r = 0) ∧
      (cgDigit 3 0 = 0 ∧ cgDigit 3 1 = 1 ∧ ∀ r, 2 ≤ r → cgDigit 3 r = 0) ∧
      (cgDigit 4 0 = 1 ∧ cgDigit 4 1 = 1 ∧ ∀ r, 2 ≤ r → cgDigit 4 r = 0) ∧
      (cgDigit 5 0 = 2 ∧ cgDigit 5 1 = 1 ∧ ∀ r, 2 ≤ r → cgDigit 5 r = 0) ∧
      (cgDigit 6 0 = 0 ∧ cgDigit 6 1 = 2 ∧ ∀ r, 2 ≤ r → cgDigit 6 r = 0) ∧
      (cgDigit 7 0 = 1 ∧ cgDigit 7 1 = 2 ∧ ∀ r, 2 ≤ r → cgDigit 7 r = 0) ∧
      (cgDigit 8 0 = 0 ∧ cgDigit 8 1 = 0 ∧ cgDigit 8 2 = 1 ∧
        ∀ r, 3 ≤ r → cgDigit 8 r = 0) := by
  classical
  refine ⟨cgDigit_zero, ?_⟩
  simp only [cgDigit_def, chungGraham_one, chungGraham_two, chungGraham_three,
    chungGraham_four, chungGraham_five, chungGraham_six, chungGraham_seven, chungGraham_eight,
    add_apply, Finsupp.single_apply]
  refine ⟨⟨by decide, fun r hr ↦ ?_⟩, ⟨by decide, fun r hr ↦ ?_⟩,
    ⟨by decide, by decide, fun r hr ↦ ?_⟩, ⟨by decide, by decide, fun r hr ↦ ?_⟩,
    ⟨by decide, by decide, fun r hr ↦ ?_⟩, ⟨by decide, by decide, fun r hr ↦ ?_⟩,
    ⟨by decide, by decide, fun r hr ↦ ?_⟩, ⟨by decide, by decide, by decide, fun r hr ↦ ?_⟩⟩
  all_goals split_ifs <;> omega

/-- Sharpness witness for the zero-between-twos condition: `a = single 0 2 + single 2 2`
satisfies `a i ≤ 2` everywhere and `a i = 0` on odd indices, and evaluates to `8 = 2 F_2 + 2 F_4`
just like the valid Chung–Graham representation `single 4 1` (`1 · F_6 = 8`), showing that
uniqueness fails without the zero-between-twos condition. -/
theorem not_isChungGrahamRep_two_two :
    ¬ IsChungGrahamRep (Finsupp.single 0 2 + Finsupp.single 2 2) ∧
      (∀ i, (Finsupp.single 0 2 + Finsupp.single 2 2 : ℕ →₀ ℕ) i ≤ 2) ∧
      (∀ i, Odd i → (Finsupp.single 0 2 + Finsupp.single 2 2 : ℕ →₀ ℕ) i = 0) ∧
      chungGrahamEval (Finsupp.single 0 2 + Finsupp.single 2 2) = 8 ∧
      chungGrahamEval (Finsupp.single 4 1) = 8 ∧
      (Finsupp.single 0 2 + Finsupp.single 2 2 : ℕ →₀ ℕ) ≠ Finsupp.single 4 1 := by
  classical
  refine ⟨fun hrep ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk, h0k, hk2, _⟩ := hrep.exists_zero_between ⟨0, rfl⟩ ⟨1, rfl⟩
      (by simp) (by simp) (by decide)
    rcases hk with ⟨r, rfl⟩
    omega
  · simp only [add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · have hi0 : i ≠ 0 := by rintro rfl; exact absurd hi (by decide)
    have hi2 : i ≠ 2 := by rintro rfl; exact absurd hi (by decide)
    simp [hi0.symm, hi2.symm]
  · rw [chungGrahamEval_add, chungGrahamEval_single, chungGrahamEval_single]
    decide
  · rw [chungGrahamEval_single]
    decide
  · intro heq
    have h0 := DFunLike.congr_fun heq 0
    simp at h0

end PaperLib.Nat
