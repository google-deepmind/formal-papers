module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The Collatz Map, Positive Classical Formulation, and Parity-Proportion Conjectures

This module formalizes both the compressed (shortcut) Collatz $3n + 1$ map
`PaperLib.Nat.collatzStep` on `ℕ` and the classical unaccelerated map `PaperLib.PNat.collatzStep` on
positive integers `ℕ+`, together with finite orbit parity counting functions
`PaperLib.Nat.collatzEvenCount` and `PaperLib.Nat.collatzOddCount`, the canonical open conjectures
`PaperLib.Nat.CollatzConjecture` and `PaperLib.Nat.CollatzEvenProportionConjecture` (modeled on
Mathlib's `RiemannHypothesis` pattern), the Eliahou–Verger-Gaugry equivalence theorem, trajectory
bridges between `PaperLib.PNat.collatzStep` and `PaperLib.Nat.collatzStep`, and concrete trajectory
and sharpness witnesses.

Every declaration in this module is proved under standard Lean axioms (zero `sorry`, zero custom
axioms).

## Main definitions

- `PaperLib.Nat.collatzStep`: compressed Collatz map $T : \mathbb{N} \to \mathbb{N}$ sending even
  $n$ to $n / 2$ and odd $n$ to $(3n + 1) / 2$.
- `PaperLib.Nat.collatzEvenCount`, `PaperLib.Nat.collatzOddCount`: parity counts over finite orbit
  prefixes $(n_0, T(n_0), \dots, T^{k-1}(n_0))$.
- `PaperLib.Nat.CollatzConjecture`: canonical open Collatz ($3n + 1$) conjecture under standard Lean
  axioms.
- `PaperLib.Nat.CollatzEvenProportionConjecture`: Eliahou–Verger-Gaugry asymptotic parity-proportion
  conjecture.
- `PaperLib.PNat.collatzStep`: classical unaccelerated Collatz map $C : \mathbb{N}_{>0} \to
  \mathbb{N}_{>0}$ sending even $n$ to $n / 2$ and odd $n$ to $3n + 1$.

## Main results

- `PaperLib.Nat.collatzStep_def`, `PaperLib.Nat.collatzStep_zero`, `PaperLib.Nat.collatzStep_one`,
  `PaperLib.Nat.collatzStep_two`, `PaperLib.Nat.collatzStep_of_even`,
  `PaperLib.Nat.collatzStep_of_odd`, `PaperLib.Nat.two_mul_collatzStep_of_even`,
  `PaperLib.Nat.two_mul_collatzStep_of_odd`, `PaperLib.Nat.collatzStep_two_mul`,
  `PaperLib.Nat.collatzStep_two_mul_add_one`, `PaperLib.Nat.collatzStep_pos`,
  `PaperLib.Nat.collatzStep_iterate_zero`, `PaperLib.Nat.collatzStep_iterate_pos`,
  `PaperLib.Nat.collatzStep_iterate_one`, `PaperLib.Nat.collatzStep_iterate_one_of_even`,
  `PaperLib.Nat.collatzStep_iterate_one_of_odd`, `PaperLib.Nat.collatzStep_iterate_two_mul_one`,
  `PaperLib.Nat.collatzStep_iterate_two_mul_add_one_one`: compressed Collatz step and iterate API.
- `PaperLib.Nat.collatzEvenCount_def`, `PaperLib.Nat.collatzOddCount_def`,
  `PaperLib.Nat.collatzEvenCount_zero`, `PaperLib.Nat.collatzOddCount_zero`,
  `PaperLib.Nat.collatzEvenCount_succ`, `PaperLib.Nat.collatzOddCount_succ`,
  `PaperLib.Nat.collatzEvenCount_add_collatzOddCount`, `PaperLib.Nat.collatzEvenCount_le`,
  `PaperLib.Nat.collatzOddCount_le`, `PaperLib.Nat.collatzEvenCount_add`,
  `PaperLib.Nat.collatzOddCount_add`, `PaperLib.Nat.collatzEvenCount_one`,
  `PaperLib.Nat.collatzOddCount_one`, `PaperLib.Nat.collatzEvenCount_zero_left`,
  `PaperLib.Nat.collatzOddCount_zero_left`: prefix parity-count arithmetic.
- `PaperLib.Nat.collatzConjecture_def`, `PaperLib.Nat.collatzConjecture_iff`,
  `PaperLib.Nat.collatzConjecture_iff_exists_zero_le`,
  `PaperLib.Nat.collatzConjecture_iff_forall_two_le_exists_lt`,
  `PaperLib.Nat.collatzEvenProportionConjecture_def`,
  `PaperLib.Nat.collatzEvenProportionConjecture_iff`,
  `PaperLib.Nat.collatzEvenProportionConjecture_iff_odd`,
  `PaperLib.Nat.collatzEvenProportion_of_eventually_one`: conjecture equivalences and asymptotic
  half-density on terminating orbits.
- `PaperLib.Nat.collatzStep_hits_one_of_le_nine`,
  `PaperLib.Nat.collatzStep_iterate_le_of_forall_le`,
  `PaperLib.Nat.three_fifths_lt_log_two_div_log`,
  `PaperLib.Nat.three_one_tenths_pow_div_two_pow_lt_one_iff`,
  `PaperLib.Nat.collatzConjecture_iff_evenProportion`: Eliahou–Verger-Gaugry equivalence
  `CollatzConjecture ↔ CollatzEvenProportionConjecture`.
- `PaperLib.PNat.collatzStep_def`, `PaperLib.PNat.collatzStep_of_even`,
  `PaperLib.PNat.collatzStep_of_odd`, `PaperLib.PNat.collatzStep_one`,
  `PaperLib.PNat.collatzStep_two`, `PaperLib.PNat.collatzStep_four`,
  `PaperLib.PNat.collatzStep_iterate_three_one`,
  `PaperLib.PNat.exists_collatzStep_iterate_eq_one_of_le_eight`,
  `PaperLib.PNat.coe_collatzStep_of_even`, `PaperLib.PNat.coe_collatzStep_iterate_two_of_odd`,
  `PaperLib.PNat.exists_iterate_eq_one_iff_nat`, `PaperLib.Nat.collatzConjecture_iff_pnat`:
  classical positive Collatz API, small starting-value verification, and equivalence with
  `PaperLib.Nat.collatzStep`.
- Concrete positive and sharpness witnesses: `PaperLib.Nat.tendsto_collatzEvenCount_one_div`,
  `PaperLib.Nat.collatzStep_iterate_three`, `PaperLib.Nat.collatzStep_iterate_seven`,
  `PaperLib.Nat.collatzStep_iterate_nine`, `PaperLib.Nat.tendsto_collatzEvenCount_three_div`,
  `PaperLib.Nat.collatzStep_iterate_zero_ne_one`, `PaperLib.Nat.tendsto_collatzEvenCount_zero_div`,
  `PaperLib.Nat.not_tendsto_collatzEvenCount_zero_div_half`,
  `PaperLib.Nat.nine_lt_collatzStep_nine_div_bound`.

## References

- J. C. Lagarias, *The $3x + 1$ problem and its generalizations*, Amer. Math. Monthly **92**
  (1985), no. 1, 3–23, doi:10.2307/2322189.
- R. Terras, *A stopping time problem on the positive integers*, Acta Arith. **30** (1976),
  no. 3, 241–252, doi:10.4064/aa-30-3-241-252.
- C. J. Everett, *Iteration of the number-theoretic function $f(2n) = n$, $f(2n + 1) = 3n + 2$*,
  Adv. Math. **25** (1977), no. 1, 42–45, doi:10.1016/0001-8708(77)90087-1.
- S. Eliahou and J.-L. Verger-Gaugry, *The $3x + 1$ conjecture and rational numeration in base
  $3/2$* (and G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford Univ. Press, 2008, ISBN 978-0-19-921986-5).
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Problem Books in Mathematics, Springer,
  New York, 2004, Problem E16, ISBN 978-0-387-20860-2.
- T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum Math. Pi
  **10** (2022), e12, doi:10.1017/fmp.2022.8.
* Shalom Eliahou, Jean-Louis Verger-Gaugry, *The number system in rational base $3/2$ and the
  $3x+1$ problem*, arXiv:2504.13716 (2025) (source licensed under CC BY 4.0).

## Tags

Collatz conjecture, 3n+1 problem, parity proportion, stopping time
-/

public section

open Filter
open scoped Topology

namespace PaperLib

namespace Nat

/-! ### 1. The Compressed Collatz Map -/

/-- The compressed Collatz $3n + 1$ map $T : \mathbb{N} \to \mathbb{N}$, sending even $n$ to
$n / 2$ and odd $n$ to $(3n + 1) / 2$. -/
@[expose] def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- Definitional equality for `PaperLib.Nat.collatzStep`. -/
lemma collatzStep_def (n : ℕ) :
    collatzStep n = if Even n then n / 2 else (3 * n + 1) / 2 :=
  rfl

@[simp, grind =]
theorem collatzStep_zero : collatzStep 0 = 0 := by
  simp [collatzStep_def]

@[simp, grind =]
theorem collatzStep_one : collatzStep 1 = 2 := by
  simp [collatzStep_def]

@[simp, grind =]
theorem collatzStep_two : collatzStep 2 = 1 := by
  simp [collatzStep_def]

/-- Evaluation of `PaperLib.Nat.collatzStep` on an even natural number. -/
theorem collatzStep_of_even {n : ℕ} (hn : Even n) : collatzStep n = n / 2 := by
  simp [collatzStep_def, hn]

/-- Evaluation of `PaperLib.Nat.collatzStep` on an odd natural number. -/
theorem collatzStep_of_odd {n : ℕ} (hn : Odd n) : collatzStep n = (3 * n + 1) / 2 := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  simp [collatzStep_def, hne]

/-- Exact doubling identity for `PaperLib.Nat.collatzStep` on an even natural number:
`2 * T(n) = n`. -/
theorem two_mul_collatzStep_of_even {n : ℕ} (hn : Even n) : 2 * collatzStep n = n := by
  rw [collatzStep_of_even hn]
  exact Nat.two_mul_div_two_of_even hn

/-- Exact doubling identity for `PaperLib.Nat.collatzStep` on an odd natural number:
`2 * T(n) = 3 * n + 1`. -/
theorem two_mul_collatzStep_of_odd {n : ℕ} (hn : Odd n) : 2 * collatzStep n = 3 * n + 1 := by
  rw [collatzStep_of_odd hn]
  have hev : Even (3 * n + 1) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨3 * k + 2, by omega⟩
  exact Nat.two_mul_div_two_of_even hev

@[simp, grind =]
theorem collatzStep_two_mul (n : ℕ) : collatzStep (2 * n) = n := by
  rw [collatzStep_of_even (_root_.even_two_mul n)]
  omega

@[simp, grind =]
theorem collatzStep_two_mul_add_one (n : ℕ) : collatzStep (2 * n + 1) = 3 * n + 2 := by
  rw [collatzStep_of_odd ⟨n, rfl⟩]
  omega

/-- `PaperLib.Nat.collatzStep` preserves strict positivity. -/
theorem collatzStep_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  rcases _root_.Nat.even_or_odd n with h | h
  · have h2 := two_mul_collatzStep_of_even h
    omega
  · have h2 := two_mul_collatzStep_of_odd h
    omega

/-- Every iterate of `PaperLib.Nat.collatzStep` starting at `0` equals `0`. -/
@[simp, grind =]
theorem collatzStep_iterate_zero (k : ℕ) : collatzStep^[k] 0 = 0 :=
  Function.iterate_fixed collatzStep_zero k

/-- Iterates of `PaperLib.Nat.collatzStep` preserve strict positivity. -/
theorem collatzStep_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < collatzStep^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos ih

/-- Exact description of the orbit of `1` under `PaperLib.Nat.collatzStep`:
it alternates `1, 2, 1, 2, ...`. -/
theorem collatzStep_iterate_one (k : ℕ) :
    collatzStep^[k] 1 = if Even k then 1 else 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases _root_.Nat.even_or_odd k with hk | hk
    · have hk1 : ¬ Even (k + 1) := by simpa [_root_.Nat.even_add_one] using hk
      simp [hk, hk1]
    · have hne : ¬ Even k := _root_.Nat.not_even_iff_odd.mpr hk
      have hk1 : Even (k + 1) := _root_.Nat.even_add_one.mpr hne
      simp [hne, hk1]

/-- Even iterates of `PaperLib.Nat.collatzStep` starting at `1` equal `1`. -/
theorem collatzStep_iterate_one_of_even {k : ℕ} (hk : Even k) : collatzStep^[k] 1 = 1 := by
  simp [collatzStep_iterate_one, hk]

/-- Odd iterates of `PaperLib.Nat.collatzStep` starting at `1` equal `2`. -/
theorem collatzStep_iterate_one_of_odd {k : ℕ} (hk : Odd k) : collatzStep^[k] 1 = 2 := by
  have hne : ¬ Even k := _root_.Nat.not_even_iff_odd.mpr hk
  simp [collatzStep_iterate_one, hne]

@[simp, grind =]
theorem collatzStep_iterate_two_mul_one (k : ℕ) : collatzStep^[2 * k] 1 = 1 :=
  collatzStep_iterate_one_of_even (_root_.even_two_mul k)

/-- Odd-index iterates of `PaperLib.Nat.collatzStep` starting at `1` equal `2`. -/
theorem collatzStep_iterate_two_mul_add_one_one (k : ℕ) : collatzStep^[2 * k + 1] 1 = 2 :=
  collatzStep_iterate_one_of_odd ⟨k, rfl⟩

/-! ### 2. Parity Counts Along Finite Orbit Prefixes -/

/-- Number of even terms in the length-`k` prefix `(n₀, T(n₀), ..., T^(k-1)(n₀))` of the
compressed Collatz orbit of `n₀`. -/
@[expose] def collatzEvenCount (n₀ k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i ↦ Even (collatzStep^[i] n₀)).card

/-- Number of odd terms in the length-`k` prefix `(n₀, T(n₀), ..., T^(k-1)(n₀))` of the
compressed Collatz orbit of `n₀`. -/
@[expose] def collatzOddCount (n₀ k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i ↦ Odd (collatzStep^[i] n₀)).card

/-- Definitional equality for `PaperLib.Nat.collatzEvenCount`. -/
lemma collatzEvenCount_def (n₀ k : ℕ) :
    collatzEvenCount n₀ k =
      ((Finset.range k).filter fun i ↦ Even (collatzStep^[i] n₀)).card :=
  rfl

/-- Definitional equality for `PaperLib.Nat.collatzOddCount`. -/
lemma collatzOddCount_def (n₀ k : ℕ) :
    collatzOddCount n₀ k =
      ((Finset.range k).filter fun i ↦ Odd (collatzStep^[i] n₀)).card :=
  rfl

@[simp, grind =]
theorem collatzEvenCount_zero (n₀ : ℕ) : collatzEvenCount n₀ 0 = 0 := by
  simp [collatzEvenCount_def]

@[simp, grind =]
theorem collatzOddCount_zero (n₀ : ℕ) : collatzOddCount n₀ 0 = 0 := by
  simp [collatzOddCount_def]

/-- One-step recurrence for `PaperLib.Nat.collatzEvenCount`. -/
theorem collatzEvenCount_succ (n₀ k : ℕ) :
    collatzEvenCount n₀ (k + 1) =
      collatzEvenCount n₀ k + if Even (collatzStep^[k] n₀) then 1 else 0 := by
  rw [collatzEvenCount_def, collatzEvenCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

/-- One-step recurrence for `PaperLib.Nat.collatzOddCount`. -/
theorem collatzOddCount_succ (n₀ k : ℕ) :
    collatzOddCount n₀ (k + 1) =
      collatzOddCount n₀ k + if Odd (collatzStep^[k] n₀) then 1 else 0 := by
  rw [collatzOddCount_def, collatzOddCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

/-- Partition identity: the even and odd counts along any length-`k` orbit prefix sum to `k`. -/
theorem collatzEvenCount_add_collatzOddCount (n₀ k : ℕ) :
    collatzEvenCount n₀ k + collatzOddCount n₀ k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzEvenCount_succ, collatzOddCount_succ]
    rcases _root_.Nat.even_or_odd (collatzStep^[k] n₀) with h | h
    · have hno : ¬ Odd (collatzStep^[k] n₀) := _root_.Nat.not_odd_iff_even.mpr h
      simp [h, hno]
      omega
    · have hne : ¬ Even (collatzStep^[k] n₀) := _root_.Nat.not_even_iff_odd.mpr h
      simp [h, hne]
      omega

/-- Upper bound `collatzEvenCount n₀ k ≤ k`. -/
theorem collatzEvenCount_le (n₀ k : ℕ) : collatzEvenCount n₀ k ≤ k := by
  have h := collatzEvenCount_add_collatzOddCount n₀ k
  omega

/-- Upper bound `collatzOddCount n₀ k ≤ k`. -/
theorem collatzOddCount_le (n₀ k : ℕ) : collatzOddCount n₀ k ≤ k := by
  have h := collatzEvenCount_add_collatzOddCount n₀ k
  omega

/-- Prefix concatenation identity for `PaperLib.Nat.collatzEvenCount`. -/
theorem collatzEvenCount_add (n₀ m k : ℕ) :
    collatzEvenCount n₀ (m + k) =
      collatzEvenCount n₀ m + collatzEvenCount (collatzStep^[m] n₀) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← _root_.Nat.add_assoc, collatzEvenCount_succ, collatzEvenCount_succ, ih,
      _root_.Nat.add_assoc]
    congr 2
    rw [_root_.Nat.add_comm m k, Function.iterate_add_apply]

/-- Prefix concatenation identity for `PaperLib.Nat.collatzOddCount`. -/
theorem collatzOddCount_add (n₀ m k : ℕ) :
    collatzOddCount n₀ (m + k) =
      collatzOddCount n₀ m + collatzOddCount (collatzStep^[m] n₀) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← _root_.Nat.add_assoc, collatzOddCount_succ, collatzOddCount_succ, ih,
      _root_.Nat.add_assoc]
    congr 2
    rw [_root_.Nat.add_comm m k, Function.iterate_add_apply]

/-- Exact even count along the `1, 2, 1, 2, ...` cycle starting at `1`. -/
theorem collatzEvenCount_one (k : ℕ) : collatzEvenCount 1 k = k / 2 := by
  induction k using _root_.Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [collatzEvenCount_succ, collatzEvenCount_zero, zero_add]
    simp
  | more k ih _ =>
    rw [collatzEvenCount_succ, collatzEvenCount_succ, ih]
    rw [collatzStep_iterate_one k, collatzStep_iterate_one (k + 1)]
    rcases _root_.Nat.even_or_odd k with hk | hk
    · have hk1 : ¬ Even (k + 1) := by simpa [_root_.Nat.even_add_one] using hk
      have he1 : ¬ Even (1 : ℕ) := by decide
      have he2 : Even (2 : ℕ) := by decide
      simp [hk, hk1, he1, he2]
    · have hne : ¬ Even k := _root_.Nat.not_even_iff_odd.mpr hk
      have hk1 : Even (k + 1) := _root_.Nat.even_add_one.mpr hne
      have he1 : ¬ Even (1 : ℕ) := by decide
      have he2 : Even (2 : ℕ) := by decide
      simp [hne, hk1, he1, he2]

/-- Exact odd count along the `1, 2, 1, 2, ...` cycle starting at `1`. -/
theorem collatzOddCount_one (k : ℕ) : collatzOddCount 1 k = (k + 1) / 2 := by
  have hsum := collatzEvenCount_add_collatzOddCount 1 k
  rw [collatzEvenCount_one] at hsum
  omega

/-- Along the fixed-point orbit of `0`, every term is even. -/
@[simp, grind =]
theorem collatzEvenCount_zero_left (k : ℕ) : collatzEvenCount 0 k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzEvenCount_succ, ih, collatzStep_iterate_zero]
    simp

/-- Along the fixed-point orbit of `0`, no term is odd. -/
@[simp, grind =]
theorem collatzOddCount_zero_left (k : ℕ) : collatzOddCount 0 k = 0 := by
  have hsum := collatzEvenCount_add_collatzOddCount 0 k
  rw [collatzEvenCount_zero_left] at hsum
  omega

/-! ### 3. Canonical Open Conjectures -/

/-- **The Collatz Conjecture** (also known as the $3n + 1$ conjecture): starting from any positive
integer $n_0 \ge 1$, iterating the compressed Collatz map $T$ reaches $1$ in finitely many steps
$k \ge 1$.

Stated as a canonical standard Lean axioms `Prop` following Mathlib's `RiemannHypothesis` pattern.
-/
@[expose] def CollatzConjecture : Prop :=
  ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n₀ = 1

/-- Definitional equality for `PaperLib.Nat.CollatzConjecture`. -/
lemma collatzConjecture_def :
    CollatzConjecture = (∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n₀ = 1) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.CollatzConjecture`. -/
@[grind =]
theorem collatzConjecture_iff :
    CollatzConjecture ↔ ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n₀ = 1 :=
  Iff.rfl

/-- Equivalence allowing `k = 0` in the stopping time (using `collatzStep^[2] 1 = 1`). -/
theorem collatzConjecture_iff_exists_zero_le :
    CollatzConjecture ↔ ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ, collatzStep^[k] n₀ = 1 := by
  rw [collatzConjecture_iff]
  constructor
  · intro h n₀ hn₀
    obtain ⟨k, -, hk⟩ := h n₀ hn₀
    exact ⟨k, hk⟩
  · intro h n₀ hn₀
    obtain ⟨k, hk⟩ := h n₀ hn₀
    rcases _root_.Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [Function.iterate_zero_apply] at hk
      subst hk
      exact ⟨2, by omega, collatzStep_iterate_two_mul_one 1⟩
    · exact ⟨k, hkpos, hk⟩

/-- Strict-descent characterization of `PaperLib.Nat.CollatzConjecture`: every integer `n₀ ≥ 2`
eventually drops strictly below `n₀` under iteration of `PaperLib.Nat.collatzStep`. -/
theorem collatzConjecture_iff_forall_two_le_exists_lt :
    CollatzConjecture ↔ ∀ n₀ : ℕ, 2 ≤ n₀ → ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n₀ < n₀ := by
  rw [collatzConjecture_iff]
  constructor
  · intro h n₀ hn₀
    obtain ⟨k, hk1, hk⟩ := h n₀ (by omega)
    exact ⟨k, hk1, by omega⟩
  · intro hdrop n₀ hn₀
    induction n₀ using _root_.Nat.strong_induction_on with
    | ind n₀ ih =>
      rcases eq_or_lt_of_le hn₀ with rfl | hn2
      · exact ⟨2, by omega, collatzStep_iterate_two_mul_one 1⟩
      · obtain ⟨k₁, hk₁, hlt⟩ := hdrop n₀ hn2
        have hpos : 0 < collatzStep^[k₁] n₀ := collatzStep_iterate_pos (by omega) k₁
        obtain ⟨k₂, hk₂, heq⟩ := ih (collatzStep^[k₁] n₀) hlt hpos
        refine ⟨k₂ + k₁, by omega, ?_⟩
        rw [Function.iterate_add_apply, heq]

/-- **The Collatz Even-Proportion Conjecture** (Eliahou–Verger-Gaugry): for every positive
integer $n_0 \ge 1$, the proportion of even integers among the first $k$ terms
$(n_0, T(n_0), \dots, T^{k-1}(n_0))$ of its compressed Collatz trajectory converges to $1/2$ as
$k \to \infty$.

Stated as a canonical standard Lean axioms `Prop` following Mathlib's `RiemannHypothesis` pattern.
-/
@[expose] def CollatzEvenProportionConjecture : Prop :=
  ∀ n₀ : ℕ, 1 ≤ n₀ →
    Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount n₀ k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ))

/-- Definitional equality for `PaperLib.Nat.CollatzEvenProportionConjecture`. -/
lemma collatzEvenProportionConjecture_def :
    CollatzEvenProportionConjecture =
      (∀ n₀ : ℕ, 1 ≤ n₀ →
        Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount n₀ k : ℝ) / (k : ℝ))
          Filter.atTop (nhds (1 / 2 : ℝ))) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.CollatzEvenProportionConjecture`. -/
@[grind =]
theorem collatzEvenProportionConjecture_iff :
    CollatzEvenProportionConjecture ↔
      ∀ n₀ : ℕ, 1 ≤ n₀ →
        Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount n₀ k : ℝ) / (k : ℝ))
          Filter.atTop (nhds (1 / 2 : ℝ)) :=
  Iff.rfl

private lemma tendsto_odd_div_iff_even_div (n₀ : ℕ) (p : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ (collatzOddCount n₀ k : ℝ) / (k : ℝ))
        Filter.atTop (nhds (1 - p)) ↔
      Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount n₀ k : ℝ) / (k : ℝ))
        Filter.atTop (nhds p) := by
  have heq :
      (fun k : ℕ ↦ (collatzOddCount n₀ k : ℝ) / (k : ℝ)) =ᶠ[Filter.atTop]
        fun k : ℕ ↦ 1 - (collatzEvenCount n₀ k : ℝ) / (k : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    have hsum : (collatzEvenCount n₀ k : ℝ) + (collatzOddCount n₀ k : ℝ) = (k : ℝ) := by
      exact_mod_cast collatzEvenCount_add_collatzOddCount n₀ k
    have hk0 : (k : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr (by omega)
    have hodd : (collatzOddCount n₀ k : ℝ) = (k : ℝ) - (collatzEvenCount n₀ k : ℝ) := by
      linarith
    dsimp only
    rw [hodd, sub_div, div_self hk0]
  have heq' :
      (fun k : ℕ ↦ (collatzEvenCount n₀ k : ℝ) / (k : ℝ)) =ᶠ[Filter.atTop]
        fun k : ℕ ↦ 1 - (collatzOddCount n₀ k : ℝ) / (k : ℝ) := by
    filter_upwards [heq] with k hk
    linarith
  constructor
  · intro h
    refine Filter.Tendsto.congr' heq'.symm ?_
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h
    simpa [sub_sub_cancel] using hsub
  · intro h
    refine Filter.Tendsto.congr' heq.symm ?_
    exact tendsto_const_nhds (x := (1 : ℝ)).sub h

/-- Reformulation of `PaperLib.Nat.CollatzEvenProportionConjecture` in terms of odd-step proportion
tending to `1 / 2`. -/
theorem collatzEvenProportionConjecture_iff_odd :
    CollatzEvenProportionConjecture ↔
      ∀ n₀ : ℕ, 1 ≤ n₀ →
        Filter.Tendsto (fun k : ℕ ↦ (collatzOddCount n₀ k : ℝ) / (k : ℝ))
          Filter.atTop (nhds (1 / 2 : ℝ)) := by
  rw [collatzEvenProportionConjecture_iff]
  refine forall₂_congr fun n₀ _ ↦ ?_
  have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  have hiff := tendsto_odd_div_iff_even_div n₀ (1 / 2 : ℝ)
  rw [hhalf] at hiff
  exact hiff.symm

/-- For any starting value `n₀` whose compressed Collatz orbit reaches `1`, the asymptotic
proportion of even iterates equals `1 / 2`. -/
theorem collatzEvenProportion_of_eventually_one {n₀ m : ℕ} (hm : collatzStep^[m] n₀ = 1) :
    Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount n₀ k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  set c : ℕ := collatzEvenCount n₀ m
  have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow_lim :
      Filter.Tendsto (fun k : ℕ ↦ 1 / 2 - ((m : ℝ) + 1) / (2 * (k : ℝ)))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hsub :
        Filter.Tendsto (fun k : ℕ ↦ (((m : ℝ) + 1) / 2) * (k : ℝ)⁻¹)
          Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := ((m : ℝ) + 1) / 2)).mul hinv
    have hcongr :
        (fun k : ℕ ↦ 1 / 2 - (((m : ℝ) + 1) / 2) * (k : ℝ)⁻¹) =
          fun k : ℕ ↦ 1 / 2 - ((m : ℝ) + 1) / (2 * (k : ℝ)) := by
      ext k
      ring
    rw [← hcongr]
    simpa using tendsto_const_nhds (x := (1 / 2 : ℝ)).sub hsub
  have hhigh_lim :
      Filter.Tendsto (fun k : ℕ ↦ 1 / 2 + (c : ℝ) / (k : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hadd :
        Filter.Tendsto (fun k : ℕ ↦ (c : ℝ) * (k : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (c : ℝ))).mul hinv
    have hcongr :
        (fun k : ℕ ↦ 1 / 2 + (c : ℝ) * (k : ℝ)⁻¹) =
          fun k : ℕ ↦ 1 / 2 + (c : ℝ) / (k : ℝ) := by
      ext k
      ring
    rw [← hcongr]
    simpa using tendsto_const_nhds (x := (1 / 2 : ℝ)).add hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · refine Filter.eventually_atTop.2 ⟨max m 1, fun k hk ↦ ?_⟩
    have hmk : m ≤ k := le_trans (le_max_left m 1) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right m 1) hk
    have hsplit : k = m + (k - m) := by omega
    have hcnt : collatzEvenCount n₀ k = c + (k - m) / 2 := by
      conv_lhs => rw [hsplit]
      rw [collatzEvenCount_add, hm, collatzEvenCount_one]
    have hnat : k ≤ 2 * collatzEvenCount n₀ k + m + 1 := by omega
    have hreal : (k : ℝ) ≤ 2 * (collatzEvenCount n₀ k : ℝ) + (m : ℝ) + 1 := by
      exact_mod_cast hnat
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [sub_le_iff_le_add]
    have hdiv : (k : ℝ) / (2 * (k : ℝ)) = 1 / 2 := by
      have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
      field_simp
    nlinarith [div_mul_cancel₀ ((collatzEvenCount n₀ k : ℝ)) hkpos.ne',
      div_mul_cancel₀ ((m : ℝ) + 1) (mul_ne_zero two_ne_zero hkpos.ne')]
  · refine Filter.eventually_atTop.2 ⟨max m 1, fun k hk ↦ ?_⟩
    have hmk : m ≤ k := le_trans (le_max_left m 1) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right m 1) hk
    have hsplit : k = m + (k - m) := by omega
    have hcnt : collatzEvenCount n₀ k = c + (k - m) / 2 := by
      conv_lhs => rw [hsplit]
      rw [collatzEvenCount_add, hm, collatzEvenCount_one]
    have hnat : 2 * collatzEvenCount n₀ k ≤ 2 * c + k := by omega
    have hreal : 2 * (collatzEvenCount n₀ k : ℝ) ≤ 2 * (c : ℝ) + (k : ℝ) := by
      exact_mod_cast hnat
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hmul :
        (collatzEvenCount n₀ k : ℝ) / (k : ℝ) * (2 * (k : ℝ)) ≤
          (1 / 2 + (c : ℝ) / (k : ℝ)) * (2 * (k : ℝ)) := by
      have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
      calc (collatzEvenCount n₀ k : ℝ) / (k : ℝ) * (2 * (k : ℝ))
          = 2 * (collatzEvenCount n₀ k : ℝ) := by field_simp
        _ ≤ 2 * (c : ℝ) + (k : ℝ) := hreal
        _ = (1 / 2 + (c : ℝ) / (k : ℝ)) * (2 * (k : ℝ)) := by field_simp; ring
    exact le_of_mul_le_mul_right hmul (by positivity)

/-! ### 4. Eliahou–Verger-Gaugry Equivalence -/

/-- Every integer `1 ≤ n ≤ 9` reaches `1` in `k ≥ 1` steps under `PaperLib.Nat.collatzStep`. -/
theorem collatzStep_hits_one_of_le_nine {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n = 1 := by
  have hcases :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨1, by omega, by decide⟩
  · exact ⟨5, by omega, by decide⟩
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨4, by omega, by decide⟩
  · exact ⟨6, by omega, by decide⟩
  · exact ⟨11, by omega, by decide⟩
  · exact ⟨3, by omega, by decide⟩
  · exact ⟨13, by omega, by decide⟩

/-- Eliahou–Verger-Gaugry orbit upper bound: if `m ≥ 10` minimizes its compressed Collatz orbit
(so `m ≤ collatzStep^[i] m` for every `i`), then for every `k : ℕ`,
`T^k(m) ≤ (3.1)^{k₁} / 2^k * m`, where `k₁ = collatzOddCount m k`. -/
theorem collatzStep_iterate_le_of_forall_le {m : ℕ} (hm : 10 ≤ m)
    (hmin : ∀ i : ℕ, m ≤ collatzStep^[i] m) (k : ℕ) :
    (collatzStep^[k] m : ℝ) ≤ (31 / 10 : ℝ) ^ collatzOddCount m k / (2 : ℝ) ^ k * (m : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set n : ℕ := collatzStep^[k] m
    have hmn : m ≤ n := hmin k
    have hn10 : 10 ≤ n := le_trans hm hmn
    rw [Function.iterate_succ_apply', collatzOddCount_succ]
    rcases _root_.Nat.even_or_odd n with hn | hn
    · have hno : ¬ Odd n := _root_.Nat.not_odd_iff_even.mpr hn
      have hstep : (collatzStep n : ℝ) = (n : ℝ) / 2 := by
        have h2 : 2 * collatzStep n = n := two_mul_collatzStep_of_even hn
        have h2r : 2 * (collatzStep n : ℝ) = (n : ℝ) := by exact_mod_cast h2
        linarith
      rw [ite_eq_right (fun h ↦ absurd h hno), add_zero, hstep, pow_succ]
      have hdiv : (n : ℝ) / 2 ≤
          ((31 / 10 : ℝ) ^ collatzOddCount m k / (2 : ℝ) ^ k * (m : ℝ)) / 2 :=
        div_le_div_of_nonneg_right ih (by norm_num)
      calc (n : ℝ) / 2
          ≤ ((31 / 10 : ℝ) ^ collatzOddCount m k / (2 : ℝ) ^ k * (m : ℝ)) / 2 := hdiv
        _ = (31 / 10 : ℝ) ^ collatzOddCount m k / ((2 : ℝ) ^ k * 2) * (m : ℝ) := by ring
    · have hstep_le : (collatzStep n : ℝ) ≤ (31 / 10 : ℝ) / 2 * (n : ℝ) := by
        have h2 : 2 * collatzStep n = 3 * n + 1 := two_mul_collatzStep_of_odd hn
        have h20 : 20 * collatzStep n ≤ 31 * n := by omega
        have h20r : (20 : ℝ) * (collatzStep n : ℝ) ≤ 31 * (n : ℝ) := by exact_mod_cast h20
        linarith
      rw [ite_eq_left (hn : Odd (collatzStep^[k] m)), pow_succ, pow_succ]
      have hmul :
          (31 / 10 : ℝ) / 2 * (n : ℝ) ≤
            (31 / 10 : ℝ) / 2 *
              ((31 / 10 : ℝ) ^ collatzOddCount m k / (2 : ℝ) ^ k * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      calc (collatzStep n : ℝ)
          ≤ (31 / 10 : ℝ) / 2 * (n : ℝ) := hstep_le
        _ ≤ (31 / 10 : ℝ) / 2 *
              ((31 / 10 : ℝ) ^ collatzOddCount m k / (2 : ℝ) ^ k * (m : ℝ)) := hmul
        _ = ((31 / 10 : ℝ) ^ collatzOddCount m k * (31 / 10 : ℝ)) /
              ((2 : ℝ) ^ k * 2) * (m : ℝ) := by ring

/-- Key logarithmic threshold `3 / 5 < log 2 / log (31 / 10)`, proved via `(31 / 10)^3 < 2^5`. -/
theorem three_fifths_lt_log_two_div_log :
    (3 / 5 : ℝ) < Real.log 2 / Real.log (31 / 10) := by
  have hpow : (31 / 10 : ℝ) ^ 3 < (2 : ℝ) ^ 5 := by norm_num
  have hlog : Real.log ((31 / 10 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hpos : 0 < Real.log (31 / 10) := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hpos]
  push_cast at hlog
  linarith

/-- Equivalence relating `(31 / 10)^k₁ / 2^k < 1` to the critical proportion `log 2 / log (31 / 10)`
for any positive horizon `k ≥ 1`. -/
theorem three_one_tenths_pow_div_two_pow_lt_one_iff {k₁ k : ℕ} (hk : 1 ≤ k) :
    (31 / 10 : ℝ) ^ k₁ / (2 : ℝ) ^ k < 1 ↔
      (k₁ : ℝ) / (k : ℝ) < Real.log 2 / Real.log (31 / 10) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h31_pos : (0 : ℝ) < (31 / 10 : ℝ) ^ k₁ := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog31_pos : 0 < Real.log (31 / 10) := Real.log_pos (by norm_num)
  rw [div_lt_one h2k_pos, ← Real.log_lt_log_iff h31_pos h2k_pos, Real.log_pow, Real.log_pow]
  rw [div_lt_div_iff₀ hk_pos hlog31_pos]
  constructor <;> intro h <;> linarith

/-- **Eliahou–Verger-Gaugry Equivalence**: `PaperLib.Nat.CollatzConjecture` holds if and only if
`PaperLib.Nat.CollatzEvenProportionConjecture` holds. -/
theorem collatzConjecture_iff_evenProportion :
    CollatzConjecture ↔ CollatzEvenProportionConjecture := by
  constructor
  · intro hc n₀ hn₀
    obtain ⟨m, -, hm⟩ := hc n₀ hn₀
    exact collatzEvenProportion_of_eventually_one hm
  · intro hp
    rw [collatzEvenProportionConjecture_iff_odd] at hp
    rw [collatzConjecture_iff_exists_zero_le]
    by_contra hnot
    push Not at hnot
    obtain ⟨n₀, hn₀, hnever⟩ := hnot
    classical
    have hex : ∃ x : ℕ, ∃ k : ℕ, collatzStep^[k] n₀ = x := ⟨n₀, 0, rfl⟩
    let m : ℕ := _root_.Nat.find hex
    have hm_mem : ∃ k : ℕ, collatzStep^[k] n₀ = m := _root_.Nat.find_spec hex
    obtain ⟨j, hj⟩ := hm_mem
    have hm_pos : 0 < m := by
      rw [← hj]
      exact collatzStep_iterate_pos hn₀ j
    have hmin : ∀ i : ℕ, m ≤ collatzStep^[i] m := fun i ↦
      _root_.Nat.find_min' hex ⟨i + j, by rw [Function.iterate_add_apply, hj]⟩
    have hm10 : 10 ≤ m := by
      by_contra hm9
      obtain ⟨r, -, hr⟩ := collatzStep_hits_one_of_le_nine hm_pos (by omega)
      exact hnever (r + j) (by rw [Function.iterate_add_apply, hj, hr])
    have htend := hp m (by omega)
    have hev : ∀ᶠ k : ℕ in Filter.atTop, (collatzOddCount m k : ℝ) / (k : ℝ) < 3 / 5 :=
      htend.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
    set k : ℕ := max K 1
    have hk_ge : K ≤ k := le_max_left K 1
    have hk1 : 1 ≤ k := le_max_right K 1
    have hprop_lt : (collatzOddCount m k : ℝ) / (k : ℝ) < Real.log 2 / Real.log (31 / 10) :=
      lt_trans (hK k hk_ge) three_fifths_lt_log_two_div_log
    have hratio_lt : (31 / 10 : ℝ) ^ collatzOddCount m k / (2 : ℝ) ^ k < 1 :=
      (three_one_tenths_pow_div_two_pow_lt_one_iff hk1).mpr hprop_lt
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hbound := collatzStep_iterate_le_of_forall_le hm10 hmin k
    have hlt_real : (collatzStep^[k] m : ℝ) < (m : ℝ) := by
      calc (collatzStep^[k] m : ℝ)
          ≤ (31 / 10 : ℝ) ^ collatzOddCount m k / (2 : ℝ) ^ k * (m : ℝ) := hbound
        _ < 1 * (m : ℝ) := mul_lt_mul_of_pos_right hratio_lt hm_real_pos
        _ = (m : ℝ) := one_mul (m : ℝ)
    have hlt_nat : collatzStep^[k] m < m := by exact_mod_cast hlt_real
    exact _root_.Nat.not_le.mpr hlt_nat (hmin k)

/-! ### 5. Positive Trajectory and Sharpness Witnesses -/

/-- Positive witness at `n₀ = 1`: the even proportion along the `1, 2, 1, 2, ...` cycle converges
to `1 / 2`. -/
theorem tendsto_collatzEvenCount_one_div :
    Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount 1 k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) :=
  collatzEvenProportion_of_eventually_one (m := 0) rfl

/-- Explicit compressed Collatz trajectory witness at `n₀ = 3`: `T⁵(3) = 1`. -/
theorem collatzStep_iterate_three : collatzStep^[5] 3 = 1 := by
  decide

/-- Explicit compressed Collatz trajectory witness at `n₀ = 7`: `T¹¹(7) = 1`. -/
theorem collatzStep_iterate_seven : collatzStep^[11] 7 = 1 := by
  decide

/-- Explicit compressed Collatz trajectory witness at `n₀ = 9`: `T¹³(9) = 1`. -/
theorem collatzStep_iterate_nine : collatzStep^[13] 9 = 1 := by
  decide

/-- Non-trivial positive trajectory witness at `n₀ = 3`: after a 5-step transient prefix reaching
`1`, the even proportion converges to `1 / 2`. -/
theorem tendsto_collatzEvenCount_three_div :
    Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount 3 k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) :=
  collatzEvenProportion_of_eventually_one collatzStep_iterate_three

/-- Sharpness witness for `1 ≤ n₀` in `PaperLib.Nat.CollatzConjecture`: `n₀ = 0` is a fixed point
and never reaches `1`. -/
theorem collatzStep_iterate_zero_ne_one (k : ℕ) : collatzStep^[k] 0 ≠ 1 := by
  simp

/-- Along `n₀ = 0`, the even proportion converges to `1` rather than `1 / 2`. -/
theorem tendsto_collatzEvenCount_zero_div :
    Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount 0 k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  have heq :
      (fun k : ℕ ↦ (collatzEvenCount 0 k : ℝ) / (k : ℝ)) =ᶠ[Filter.atTop]
        fun _ ↦ (1 : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    dsimp only
    rw [collatzEvenCount_zero_left]
    have hk0 : (k : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr (by omega)
    exact div_self hk0
  exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds

/-- Sharpness witness for `1 ≤ n₀` in `PaperLib.Nat.CollatzEvenProportionConjecture`: at `n₀ = 0`,
the even proportion fails to converge to `1 / 2`. -/
theorem not_tendsto_collatzEvenCount_zero_div_half :
    ¬ Filter.Tendsto (fun k : ℕ ↦ (collatzEvenCount 0 k : ℝ) / (k : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
  intro h
  have hlim : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_collatzEvenCount_zero_div h
  norm_num at hlim

/-- Sharpness witness for `10 ≤ m` in `PaperLib.Nat.collatzStep_iterate_le_of_forall_le`: at
`m = 9` (the largest positive integer below `10`), `T(9) = 14 > (31 / 10) * 9 / 2 = 13.95`. -/
theorem nine_lt_collatzStep_nine_div_bound :
    (31 / 10 : ℝ) ^ 1 / (2 : ℝ) ^ 1 * (9 : ℝ) < (collatzStep 9 : ℝ) := by
  have h9 : collatzStep 9 = 14 := by decide
  rw [h9]
  norm_num

end Nat

/-! ### 6. Classical Positive Collatz Map (`PaperLib.PNat.collatzStep`) and Orbit Bridges -/

namespace PNat

/-- The classical **Collatz map** ($3n + 1$ map) on positive integers `ℕ+`: sends even `n` to
`n / 2` and odd `n` to `3 * n + 1`. -/
@[expose] def collatzStep (n : ℕ+) : ℕ+ :=
  if h : Even (n : ℕ) then
    ⟨(n : ℕ) / 2, _root_.Nat.div_pos (_root_.Nat.le_of_dvd n.pos (even_iff_two_dvd.mp h)) two_pos⟩
  else
    ⟨3 * (n : ℕ) + 1, _root_.Nat.succ_pos _⟩

/-- Definitional unfolding of `PaperLib.PNat.collatzStep`. -/
theorem collatzStep_def (n : ℕ+) :
    collatzStep n =
      if h : Even (n : ℕ) then
        ⟨(n : ℕ) / 2,
          _root_.Nat.div_pos (_root_.Nat.le_of_dvd n.pos (even_iff_two_dvd.mp h)) two_pos⟩
      else
        ⟨3 * (n : ℕ) + 1, _root_.Nat.succ_pos _⟩ :=
  rfl

/-- Evaluation of `PaperLib.PNat.collatzStep` on an even positive integer. -/
theorem collatzStep_of_even {n : ℕ+} (hn : Even (n : ℕ)) :
    ((collatzStep n : ℕ+) : ℕ) = (n : ℕ) / 2 := by
  simp [collatzStep, hn]

/-- Evaluation of `PaperLib.PNat.collatzStep` on an odd positive integer. -/
theorem collatzStep_of_odd {n : ℕ+} (hn : ¬ Even (n : ℕ)) :
    ((collatzStep n : ℕ+) : ℕ) = 3 * (n : ℕ) + 1 := by
  simp [collatzStep, hn]

private lemma collatzStep_of_val_even {n m : ℕ+} (he : Even (n : ℕ))
    (hm : (n : ℕ) / 2 = (m : ℕ)) : collatzStep n = m :=
  Subtype.ext ((collatzStep_of_even he).trans hm)

private lemma collatzStep_of_val_odd {n m : ℕ+} (ho : ¬ Even (n : ℕ))
    (hm : 3 * (n : ℕ) + 1 = (m : ℕ)) : collatzStep n = m :=
  Subtype.ext ((collatzStep_of_odd ho).trans hm)

@[simp, grind =]
theorem collatzStep_one : collatzStep 1 = 4 :=
  collatzStep_of_val_odd (by decide) rfl

@[simp, grind =]
theorem collatzStep_two : collatzStep 2 = 1 :=
  collatzStep_of_val_even (by decide) rfl

@[simp, grind =]
theorem collatzStep_four : collatzStep 4 = 2 :=
  collatzStep_of_val_even (by decide) rfl

/-- The fundamental cycle `1 ↦ 4 ↦ 2 ↦ 1` of period `3` under `PaperLib.PNat.collatzStep`. -/
@[simp]
theorem collatzStep_iterate_three_one : (collatzStep^[3]) 1 = 1 := by
  simp [Function.iterate_succ_apply]

/-- Unconditional verification of the Collatz trajectory reaching `1` for all `1 ≤ n ≤ 8`. -/
theorem exists_collatzStep_iterate_eq_one_of_le_eight {n : ℕ+} (hn : n ≤ 8) :
    ∃ m : ℕ, (collatzStep^[m]) n = 1 := by
  have hval : (n : ℕ) ≤ 8 := hn
  have hpos : 1 ≤ (n : ℕ) := n.pos
  have h3 : collatzStep 3 = 10 := collatzStep_of_val_odd (by decide) rfl
  have h5 : collatzStep 5 = 16 := collatzStep_of_val_odd (by decide) rfl
  have h6 : collatzStep 6 = 3 := collatzStep_of_val_even (by decide) rfl
  have h7 : collatzStep 7 = 22 := collatzStep_of_val_odd (by decide) rfl
  have h8 : collatzStep 8 = 4 := collatzStep_of_val_even (by decide) rfl
  have h10 : collatzStep 10 = 5 := collatzStep_of_val_even (by decide) rfl
  have h11 : collatzStep 11 = 34 := collatzStep_of_val_odd (by decide) rfl
  have h13 : collatzStep 13 = 40 := collatzStep_of_val_odd (by decide) rfl
  have h16 : collatzStep 16 = 8 := collatzStep_of_val_even (by decide) rfl
  have h17 : collatzStep 17 = 52 := collatzStep_of_val_odd (by decide) rfl
  have h20 : collatzStep 20 = 10 := collatzStep_of_val_even (by decide) rfl
  have h22 : collatzStep 22 = 11 := collatzStep_of_val_even (by decide) rfl
  have h26 : collatzStep 26 = 13 := collatzStep_of_val_even (by decide) rfl
  have h34 : collatzStep 34 = 17 := collatzStep_of_val_even (by decide) rfl
  have h40 : collatzStep 40 = 20 := collatzStep_of_val_even (by decide) rfl
  have h52 : collatzStep 52 = 26 := collatzStep_of_val_even (by decide) rfl
  interval_cases h : (n : ℕ)
  · have hn1 : n = 1 := Subtype.ext h; subst hn1; exact ⟨0, rfl⟩
  · have hn2 : n = 2 := Subtype.ext h; subst hn2; exact ⟨1, by simp⟩
  · have hn3 : n = 3 := Subtype.ext h; subst hn3
    exact ⟨7, by simp [Function.iterate_succ_apply, h3, h10, h5, h16, h8]⟩
  · have hn4 : n = 4 := Subtype.ext h; subst hn4; exact ⟨2, by simp [Function.iterate_succ_apply]⟩
  · have hn5 : n = 5 := Subtype.ext h; subst hn5
    exact ⟨5, by simp [Function.iterate_succ_apply, h5, h16, h8]⟩
  · have hn6 : n = 6 := Subtype.ext h; subst hn6
    exact ⟨8, by simp [Function.iterate_succ_apply, h6, h3, h10, h5, h16, h8]⟩
  · have hn7 : n = 7 := Subtype.ext h; subst hn7
    exact ⟨16, by
      simp [Function.iterate_succ_apply, h7, h22, h11, h34, h17, h52, h26, h13, h40, h20, h10,
        h5, h16, h8]⟩
  · have hn8 : n = 8 := Subtype.ext h; subst hn8
    exact ⟨3, by simp [Function.iterate_succ_apply, h8]⟩

/-- On even positive integers, `PaperLib.PNat.collatzStep` coincides with
`PaperLib.Nat.collatzStep`. -/
theorem coe_collatzStep_of_even {n : ℕ+} (hn : Even (n : ℕ)) :
    ((collatzStep n : ℕ+) : ℕ) = PaperLib.Nat.collatzStep (n : ℕ) := by
  rw [collatzStep_of_even hn, PaperLib.Nat.collatzStep_of_even hn]

/-- On odd positive integers, two steps of `PaperLib.PNat.collatzStep` coincide with one compressed
step of `PaperLib.Nat.collatzStep`. -/
theorem coe_collatzStep_iterate_two_of_odd {n : ℕ+} (hn : ¬ Even (n : ℕ)) :
    (((collatzStep^[2]) n : ℕ+) : ℕ) = PaperLib.Nat.collatzStep (n : ℕ) := by
  have hodd : Odd (n : ℕ) := _root_.Nat.not_even_iff_odd.mp hn
  have h1 : ((collatzStep n : ℕ+) : ℕ) = 3 * (n : ℕ) + 1 := collatzStep_of_odd hn
  have hev : Even ((collatzStep n : ℕ+) : ℕ) := by
    rw [h1]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨3 * k + 2, by omega⟩
  rw [Function.iterate_succ_apply', Function.iterate_one, collatzStep_of_even hev, h1,
    PaperLib.Nat.collatzStep_of_odd hodd]

private theorem exists_pnat_iterate_eq_iterate_nat (n : ℕ+) (k : ℕ) :
    ∃ m : ℕ, (((collatzStep^[m]) n : ℕ+) : ℕ) = PaperLib.Nat.collatzStep^[k] (n : ℕ) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    let x : ℕ+ := (collatzStep^[m]) n
    have hx : (x : ℕ) = PaperLib.Nat.collatzStep^[k] (n : ℕ) := hm
    rcases _root_.Nat.even_or_odd (x : ℕ) with hev | hodd
    · refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hx]
      exact coe_collatzStep_of_even hev
    · have hne : ¬ Even (x : ℕ) := _root_.Nat.not_even_iff_odd.mpr hodd
      refine ⟨m + 2, ?_⟩
      rw [show m + 2 = (m + 1) + 1 by rfl, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      change (collatzStep (collatzStep x) : ℕ) = PaperLib.Nat.collatzStep^[k + 1] (n : ℕ)
      rw [Function.iterate_succ_apply', ← hx, ← coe_collatzStep_iterate_two_of_odd hne]
      rfl

private theorem exists_nat_iterate_eq_one_of_pnat :
    ∀ m : ℕ, ∀ n : ℕ+,
      (collatzStep^[m]) n = 1 → ∃ k : ℕ, PaperLib.Nat.collatzStep^[k] (n : ℕ) = 1 := by
  intro m
  induction m using _root_.Nat.strongRecOn with
  | ind m ih =>
    intro n hm
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, congrArg PNat.val hm⟩
    · rcases _root_.Nat.even_or_odd (n : ℕ) with hev | hodd
      · have hm1 : (collatzStep^[m - 1]) (collatzStep n) = 1 := by
          have hsucc : m = (m - 1) + 1 := by omega
          rwa [hsucc, Function.iterate_succ_apply] at hm
        obtain ⟨k, hk⟩ := ih (m - 1) (by omega) (collatzStep n) hm1
        rw [coe_collatzStep_of_even hev] at hk
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
      · have hne : ¬ Even (n : ℕ) := _root_.Nat.not_even_iff_odd.mpr hodd
        have hm_ge_two : 2 ≤ m := by
          by_contra! hlt
          have hm1 : m = 1 := by omega
          subst hm1
          rw [Function.iterate_one] at hm
          have hval := congrArg PNat.val hm
          rw [collatzStep_of_odd hne, PNat.one_coe] at hval
          have hn1 : 1 ≤ (n : ℕ) := n.pos
          omega
        have hm2 : (collatzStep^[m - 2]) ((collatzStep^[2]) n) = 1 := by
          have hadd : m = (m - 2) + 2 := by omega
          rwa [hadd, Function.iterate_add_apply] at hm
        obtain ⟨k, hk⟩ := ih (m - 2) (by omega) ((collatzStep^[2]) n) hm2
        rw [coe_collatzStep_iterate_two_of_odd hne] at hk
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

/-- Orbit termination equivalence between the classical positive map `PaperLib.PNat.collatzStep`
and the compressed map `PaperLib.Nat.collatzStep`. -/
theorem exists_iterate_eq_one_iff_nat (n : ℕ+) :
    (∃ m : ℕ, (collatzStep^[m]) n = 1) ↔
      (∃ k : ℕ, PaperLib.Nat.collatzStep^[k] (n : ℕ) = 1) := by
  constructor
  · rintro ⟨m, hm⟩
    exact exists_nat_iterate_eq_one_of_pnat m n hm
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := exists_pnat_iterate_eq_iterate_nat n k
    exact ⟨m, Subtype.ext (hm.trans hk)⟩

end PNat

namespace Nat

/-- Equivalence between `PaperLib.Nat.CollatzConjecture` and the classical $3n + 1$ formulation on
positive integers `ℕ+` via `PaperLib.PNat.collatzStep`. -/
theorem collatzConjecture_iff_pnat :
    CollatzConjecture ↔ ∀ n : ℕ+, ∃ m : ℕ, (PaperLib.PNat.collatzStep^[m]) n = 1 := by
  rw [collatzConjecture_iff_exists_zero_le]
  constructor
  · intro h n
    exact (PaperLib.PNat.exists_iterate_eq_one_iff_nat n).mpr (h (n : ℕ) n.pos)
  · intro h n hn
    exact (PaperLib.PNat.exists_iterate_eq_one_iff_nat ⟨n, hn⟩).mp (h ⟨n, hn⟩)

end Nat

end PaperLib
