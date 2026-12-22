module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard Lacunary Sequences, Symmetric Spectra, and Difference Multiplicity

A sequence of positive integers $(n_j)_{j \ge 0}$ is *Hadamard lacunary* with gap ratio $q > 1$ if
$n_0 \ge 1$ and $n_{j + 1} \ge q\,n_j$ for every $j \in \mathbb{N}$. Exponential growth restricts
additive coincidences among signed frequencies $\pm n_j$: every nonzero integer $\nu \ne 0$ admits
at most $R(q) = 4(\lfloor (q + 1)/(q - 1)^2 \rfloor + 1)$ representations $\nu = u - v$ with
$u, v$ in the nonzero lacunary spectrum, and any nonzero difference in the $m$-tail
$\{\pm n_{j + m} : j \ge 0\}$ has magnitude at least $\min(2, q - 1)\,n_m$.

This module develops the combinatorial and growth theory of Hadamard lacunary sequences under
standard Lean axioms:

1. **Hadamard lacunarity and exponential growth**: `AddCircle.IsHadamardLacunary`, strict
   monotonicity, exponential lower bounds, divergence to $+\infty$, index shifts, geometric
   power witnesses `j ↦ lam ^ j` for `lam ≥ 2`, and the negative sharpness witness
   `AddCircle.not_isHadamardLacunary_succ` for linear progressions `j ↦ j + 1`.
2. **Symmetric and tail spectra**: `AddCircle.lacunarySpectrum` and
   `AddCircle.lacunaryTailSpectrum`, membership characterizations, symmetry under negation, and
   exclusion of zero from every tail spectrum.
3. **Uniform difference-gap and difference-multiplicity bounds**:
   `AddCircle.le_abs_sub_of_mem_lacunaryTailSpectrum`, `AddCircle.hadamardDiffMultBound`,
   `AddCircle.card_filter_sub_eq_le_hadamardDiffMultBound`,
   `AddCircle.card_filter_sub_eq_le_of_subset_lacunarySpectrum`, and
   `AddCircle.exists_diff_multiplicity_bound_of_isHadamardLacunary`.

## Main declarations

* `AddCircle.IsHadamardLacunary`, `AddCircle.isHadamardLacunary_pow`,
  `AddCircle.not_isHadamardLacunary_succ`: Hadamard gap predicate, power witnesses, and linear
  non-lacunarity witness.
* `AddCircle.lacunarySpectrum`, `AddCircle.lacunaryTailSpectrum`: symmetric spectrum and
  $m$-tail spectrum.
* `AddCircle.hadamardDiffMultBound`, `AddCircle.le_abs_sub_of_mem_lacunaryTailSpectrum`,
  `AddCircle.card_filter_sub_eq_le_hadamardDiffMultBound`,
  `AddCircle.card_filter_sub_eq_le_of_subset_lacunarySpectrum`,
  `AddCircle.exists_diff_multiplicity_bound_of_isHadamardLacunary`: uniform difference-gap and
  difference-multiplicity bounds.

## References

* A. Zygmund, *Trigonometric Series*, Vol. I, 3rd ed., Cambridge University Press (2002),
  Chapter V, Section 6 and Chapter VI, Section 6.
* Gaétan Leclerc, Mostafa Sabri, Tuomas Sahlsten, *Arbitrarily Fast Quantum Dispersion in
  Long-Range Crystals*, arXiv:2608.27326 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset

namespace AddCircle

/-! ### Hadamard Lacunary Sequences and Symmetric Spectra -/

section LacunarySequence

/-- A sequence `n : ℕ → ℕ` is Hadamard lacunary with ratio `q` if `1 < q`, `1 ≤ n 0`, and
`q * n j ≤ n (j + 1)` for every `j : ℕ`. -/
def IsHadamardLacunary (q : ℝ) (n : ℕ → ℕ) : Prop :=
  1 < q ∧ 1 ≤ n 0 ∧ ∀ j : ℕ, q * (n j : ℝ) ≤ (n (j + 1) : ℝ)

/-- Unfolding identity for `AddCircle.IsHadamardLacunary`. -/
theorem isHadamardLacunary_def (q : ℝ) (n : ℕ → ℕ) :
    IsHadamardLacunary q n =
      (1 < q ∧ 1 ≤ n 0 ∧ ∀ j : ℕ, q * (n j : ℝ) ≤ (n (j + 1) : ℝ)) := by
  rw [IsHadamardLacunary]

/-- Equivalence characterization of `AddCircle.IsHadamardLacunary`. -/
@[simp]
theorem isHadamardLacunary_iff {q : ℝ} {n : ℕ → ℕ} :
    IsHadamardLacunary q n ↔ 1 < q ∧ 1 ≤ n 0 ∧ ∀ j : ℕ, q * (n j : ℝ) ≤ (n (j + 1) : ℝ) := by
  rw [IsHadamardLacunary]

/-- Gap ratio inequality `1 < q` of a Hadamard lacunary sequence. -/
theorem IsHadamardLacunary.one_lt {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n) : 1 < q :=
  hn.1

/-- Initial positivity `1 ≤ n 0` of a Hadamard lacunary sequence. -/
theorem IsHadamardLacunary.one_le_zero {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n) :
    1 ≤ n 0 :=
  hn.2.1

/-- Stepwise ratio bound `q * n j ≤ n (j + 1)` of a Hadamard lacunary sequence. -/
theorem IsHadamardLacunary.mul_le_succ {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n)
    (j : ℕ) : q * (n j : ℝ) ≤ (n (j + 1) : ℝ) :=
  hn.2.2 j

/-- Every term of a Hadamard lacunary sequence is at least `1`. -/
theorem IsHadamardLacunary.one_le {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n) :
    ∀ j : ℕ, 1 ≤ n j
  | 0 => hn.one_le_zero
  | j + 1 => by
    have hj : (1 : ℝ) ≤ (n j : ℝ) := Nat.one_le_cast.mpr (hn.one_le j)
    have hstep := hn.mul_le_succ j
    have h1 : (1 : ℝ) < (n (j + 1) : ℝ) := by nlinarith [hn.one_lt]
    exact_mod_cast h1.le

/-- Every term of a Hadamard lacunary sequence is strictly positive. -/
theorem IsHadamardLacunary.pos {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n) (j : ℕ) :
    0 < n j :=
  hn.one_le j

/-- Iterated exponential growth `q ^ k * n j ≤ n (j + k)` of a Hadamard lacunary sequence. -/
theorem IsHadamardLacunary.pow_mul_le {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n)
    (j : ℕ) : ∀ k : ℕ, q ^ k * (n j : ℝ) ≤ (n (j + k) : ℝ)
  | 0 => by simp
  | k + 1 => by
    have hq : 0 ≤ q := by linarith [hn.one_lt]
    calc
      q ^ (k + 1) * (n j : ℝ) = q * (q ^ k * (n j : ℝ)) := by ring
      _ ≤ q * (n (j + k) : ℝ) := mul_le_mul_of_nonneg_left (hn.pow_mul_le j k) hq
      _ ≤ (n (j + k + 1) : ℝ) := hn.mul_le_succ (j + k)

/-- Exponential lower bound `q ^ j * n 0 ≤ n j` of a Hadamard lacunary sequence. -/
theorem IsHadamardLacunary.pow_mul_zero_le {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n)
    (j : ℕ) : q ^ j * (n 0 : ℝ) ≤ (n j : ℝ) := by
  simpa using hn.pow_mul_le 0 j

/-- Every Hadamard lacunary sequence is strictly increasing. -/
theorem IsHadamardLacunary.strictMono {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n) :
    StrictMono n := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hj : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr (hn.pos j)
  have hlt : (n j : ℝ) < (n (j + 1) : ℝ) := by nlinarith [hn.one_lt, hn.mul_le_succ j]
  exact Nat.cast_lt.mp hlt

/-- Every Hadamard lacunary sequence diverges to `+∞`. -/
theorem IsHadamardLacunary.tendsto_atTop {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n) :
    Tendsto n atTop atTop :=
  hn.strictMono.tendsto_atTop

/-- Shifting a Hadamard lacunary sequence by `m` indices preserves Hadamard lacunarity with the
same gap ratio `q`. -/
theorem IsHadamardLacunary.shift {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n) (m : ℕ) :
    IsHadamardLacunary q (fun j ↦ n (j + m)) :=
  ⟨hn.one_lt, by simpa using hn.one_le m,
    fun j ↦ by simpa [Nat.add_right_comm] using hn.mul_le_succ (j + m)⟩

/-- Geometric power sequences `j ↦ lam ^ j` with integer base `lam ≥ 2` are Hadamard lacunary with
ratio `lam`. -/
theorem isHadamardLacunary_pow {lam : ℕ} (hlam : 2 ≤ lam) :
    IsHadamardLacunary (lam : ℝ) (fun j ↦ lam ^ j) := by
  refine ⟨?_, by simp, fun j ↦ ?_⟩
  · exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hlam)
  · dsimp only
    rw [pow_succ']
    push_cast
    exact le_rfl

/-- Negative sharpness witness: the linear sequence `j ↦ j + 1` fails the Hadamard gap condition
for every ratio `q > 1`. -/
theorem not_isHadamardLacunary_succ {q : ℝ} (hq : 1 < q) :
    ¬ IsHadamardLacunary q (fun j ↦ j + 1) := by
  intro hn
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (q - 1))
  have hstep := hn.mul_le_succ j
  have hgt : 1 < (q - 1) * (j : ℝ) := by
    rwa [mul_comm, ← div_lt_iff₀ hq1]
  push_cast at hstep
  linarith

/-- The symmetric Fourier spectrum `{0} ∪ {n j : j ∈ ℕ} ∪ {-n j : j ∈ ℕ}` associated with a
frequency sequence `n : ℕ → ℕ`. -/
def lacunarySpectrum (n : ℕ → ℕ) : Set ℤ :=
  {0} ∪ Set.range (fun j : ℕ ↦ (n j : ℤ)) ∪ Set.range (fun j : ℕ ↦ -(n j : ℤ))

/-- Unfolding identity for `AddCircle.lacunarySpectrum`. -/
theorem lacunarySpectrum_def (n : ℕ → ℕ) :
    lacunarySpectrum n =
      {0} ∪ Set.range (fun j : ℕ ↦ (n j : ℤ)) ∪ Set.range (fun j : ℕ ↦ -(n j : ℤ)) := by
  rw [lacunarySpectrum]

/-- Membership characterization for `AddCircle.lacunarySpectrum`. -/
@[simp]
theorem mem_lacunarySpectrum_iff {n : ℕ → ℕ} {k : ℤ} :
    k ∈ lacunarySpectrum n ↔
      k = 0 ∨ (∃ j : ℕ, (n j : ℤ) = k) ∨ (∃ j : ℕ, -(n j : ℤ) = k) := by
  simp [lacunarySpectrum, or_assoc]

/-- Zero lies in `lacunarySpectrum n` for every sequence `n`. -/
theorem zero_mem_lacunarySpectrum (n : ℕ → ℕ) : (0 : ℤ) ∈ lacunarySpectrum n := by
  simp

/-- `lacunarySpectrum n` is symmetric under negation. -/
theorem neg_mem_lacunarySpectrum_iff {n : ℕ → ℕ} {k : ℤ} :
    -k ∈ lacunarySpectrum n ↔ k ∈ lacunarySpectrum n := by
  simp only [mem_lacunarySpectrum_iff, neg_eq_zero]
  constructor
  · rintro (rfl | ⟨j, hj⟩ | ⟨j, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j, by omega⟩)
    · exact Or.inr (Or.inl ⟨j, by omega⟩)
  · rintro (rfl | ⟨j, hj⟩ | ⟨j, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j, by omega⟩)
    · exact Or.inr (Or.inl ⟨j, by omega⟩)

/-- The symmetric $m$-tail Fourier spectrum `{n (j + m) : j ∈ ℕ} ∪ {-n (j + m) : j ∈ ℕ}` (excluding
`0`). -/
def lacunaryTailSpectrum (n : ℕ → ℕ) (m : ℕ) : Set ℤ :=
  Set.range (fun j : ℕ ↦ (n (j + m) : ℤ)) ∪ Set.range (fun j : ℕ ↦ -(n (j + m) : ℤ))

/-- Unfolding identity for `AddCircle.lacunaryTailSpectrum`. -/
theorem lacunaryTailSpectrum_def (n : ℕ → ℕ) (m : ℕ) :
    lacunaryTailSpectrum n m =
      Set.range (fun j : ℕ ↦ (n (j + m) : ℤ)) ∪ Set.range (fun j : ℕ ↦ -(n (j + m) : ℤ)) := by
  rw [lacunaryTailSpectrum]

/-- Membership characterization for `AddCircle.lacunaryTailSpectrum`. -/
@[simp]
theorem mem_lacunaryTailSpectrum_iff {n : ℕ → ℕ} {m : ℕ} {k : ℤ} :
    k ∈ lacunaryTailSpectrum n m ↔
      (∃ j : ℕ, (n (j + m) : ℤ) = k) ∨ (∃ j : ℕ, -(n (j + m) : ℤ) = k) := by
  simp [lacunaryTailSpectrum]

/-- Every $m$-tail spectrum is contained in `lacunarySpectrum n`. -/
theorem lacunaryTailSpectrum_subset_lacunarySpectrum (n : ℕ → ℕ) (m : ℕ) :
    lacunaryTailSpectrum n m ⊆ lacunarySpectrum n := by
  intro k hk
  rcases mem_lacunaryTailSpectrum_iff.mp hk with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact mem_lacunarySpectrum_iff.mpr (Or.inr (Or.inl ⟨j + m, rfl⟩))
  · exact mem_lacunarySpectrum_iff.mpr (Or.inr (Or.inr ⟨j + m, rfl⟩))

/-- Zero never belongs to `lacunaryTailSpectrum n m` when `n` is Hadamard lacunary. -/
theorem zero_notMem_lacunaryTailSpectrum {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n)
    (m : ℕ) : (0 : ℤ) ∉ lacunaryTailSpectrum n m := by
  rw [mem_lacunaryTailSpectrum_iff]
  rintro (⟨j, hj⟩ | ⟨j, hj⟩)
  · exact Int.natCast_ne_zero.mpr (hn.pos (j + m)).ne' hj
  · exact Int.natCast_ne_zero.mpr (hn.pos (j + m)).ne' (neg_eq_zero.mp hj)

end LacunarySequence

/-! ### Difference-Gap and Difference-Multiplicity Bounds -/

section DifferenceMultiplicity

/-- Explicit upper bound `4 * (⌊(q + 1) / (q - 1) ^ 2⌋₊ + 1)` on the number of representations of
any nonzero integer as a difference of two elements of a Hadamard lacunary tail spectrum with gap
ratio `q > 1`. -/
def hadamardDiffMultBound (q : ℝ) : ℕ :=
  4 * (⌊(q + 1) / (q - 1) ^ 2⌋₊ + 1)

/-- Unfolding identity for `AddCircle.hadamardDiffMultBound`. -/
theorem hadamardDiffMultBound_def (q : ℝ) :
    hadamardDiffMultBound q = 4 * (⌊(q + 1) / (q - 1) ^ 2⌋₊ + 1) := by
  rw [hadamardDiffMultBound]

/-- `hadamardDiffMultBound q` is always at least `1`. -/
theorem one_le_hadamardDiffMultBound (q : ℝ) : 1 ≤ hadamardDiffMultBound q := by
  rw [hadamardDiffMultBound]
  omega

/-- Every nonzero difference `u - v` of elements `u, v ∈ lacunaryTailSpectrum n m` has magnitude at
least `min 2 (q - 1) * n m`. -/
theorem le_abs_sub_of_mem_lacunaryTailSpectrum {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n)
    {m : ℕ} {u v : ℤ} (hu : u ∈ lacunaryTailSpectrum n m) (hv : v ∈ lacunaryTailSpectrum n m)
    (huv : u - v ≠ 0) : min 2 (q - 1) * (n m : ℝ) ≤ |((u - v : ℤ) : ℝ)| := by
  have hnm_le : ∀ j : ℕ, (n m : ℝ) ≤ (n (j + m) : ℝ) := fun j ↦ by
    exact_mod_cast hn.strictMono.monotone (Nat.le_add_left m j)
  have hnm_pos : (0 : ℝ) ≤ (n m : ℝ) := Nat.cast_nonneg _
  have same_sign : ∀ i j : ℕ, i ≠ j →
      min 2 (q - 1) * (n m : ℝ) ≤ |(n (i + m) : ℝ) - (n (j + m) : ℝ)| := by
    intro i j hij
    wlog hlt : j < i generalizing i j
    · rw [abs_sub_comm]
      exact this j i hij.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hij)
    have hle : j + m + 1 ≤ i + m := by omega
    have hstep : q * (n (j + m) : ℝ) ≤ (n (i + m) : ℝ) :=
      (hn.mul_le_succ (j + m)).trans (by exact_mod_cast hn.strictMono.monotone hle)
    have hnj : (n m : ℝ) ≤ (n (j + m) : ℝ) := hnm_le j
    have hdiff : (q - 1) * (n m : ℝ) ≤ (n (i + m) : ℝ) - (n (j + m) : ℝ) := by
      nlinarith [hn.one_lt]
    have hnonneg : 0 ≤ (n (i + m) : ℝ) - (n (j + m) : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (hn.strictMono.monotone (by omega)))
    calc
      min 2 (q - 1) * (n m : ℝ) ≤ (q - 1) * (n m : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hnm_pos
      _ ≤ |(n (i + m) : ℝ) - (n (j + m) : ℝ)| := by rwa [abs_of_nonneg hnonneg]
  rcases mem_lacunaryTailSpectrum_iff.mp hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases mem_lacunaryTailSpectrum_iff.mp hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hij : i ≠ j := fun h ↦ huv (by subst h; ring)
    push_cast
    exact same_sign i j hij
  · push_cast
    rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
    calc
      min 2 (q - 1) * (n m : ℝ) ≤ 2 * (n m : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hnm_pos
      _ ≤ (n (i + m) : ℝ) + (n (j + m) : ℝ) := by linarith [hnm_le i, hnm_le j]
  · push_cast
    rw [show -(n (i + m) : ℝ) - (n (j + m) : ℝ) = -((n (i + m) : ℝ) + (n (j + m) : ℝ)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    calc
      min 2 (q - 1) * (n m : ℝ) ≤ 2 * (n m : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hnm_pos
      _ ≤ (n (i + m) : ℝ) + (n (j + m) : ℝ) := by linarith [hnm_le i, hnm_le j]
  · have hij : i ≠ j := fun h ↦ huv (by subst h; ring)
    push_cast
    rw [show -(n (i + m) : ℝ) - -(n (j + m) : ℝ) = -((n (i + m) : ℝ) - (n (j + m) : ℝ)) by ring,
      abs_neg]
    exact same_sign i j hij

private theorem max_abs_bounds_of_sub_eq {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n)
    {u v ν : ℤ} (hu : u ∈ lacunaryTailSpectrum n 0) (hv : v ∈ lacunaryTailSpectrum n 0)
    (huv : u - v = ν) (hν : ν ≠ 0) :
    ∃ k : ℕ, ((n k : ℝ) = max |(u : ℝ)| |(v : ℝ)|) ∧
      (|(ν : ℝ)| / 2 ≤ (n k : ℝ)) ∧ ((n k : ℝ) ≤ (q / (q - 1)) * |(ν : ℝ)|) ∧
      (u = (n k : ℤ) ∨ u = -(n k : ℤ) ∨ v = (n k : ℤ) ∨ v = -(n k : ℤ)) := by
  have h1 : ∃ i : ℕ, |(u : ℝ)| = (n i : ℝ) ∧ (u = (n i : ℤ) ∨ u = -(n i : ℤ)) := by
    rcases mem_lacunaryTailSpectrum_iff.mp hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, by simp, Or.inl (by simp)⟩
    · exact ⟨i, by simp, Or.inr (by simp)⟩
  have h2 : ∃ j : ℕ, |(v : ℝ)| = (n j : ℝ) ∧ (v = (n j : ℤ) ∨ v = -(n j : ℤ)) := by
    rcases mem_lacunaryTailSpectrum_iff.mp hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j, by simp, Or.inl (by simp)⟩
    · exact ⟨j, by simp, Or.inr (by simp)⟩
  rcases h1 with ⟨i, hau, hsu⟩
  rcases h2 with ⟨j, hav, hsv⟩
  refine ⟨max i j, ?_, ?_, ?_, ?_⟩
  · rw [hau, hav, hn.strictMono.monotone.map_max]
    simp
  · have htri : |(ν : ℝ)| ≤ |(u : ℝ)| + |(v : ℝ)| := by
      rw [← huv, Int.cast_sub]
      exact abs_sub _ _
    have hmax : max |(u : ℝ)| |(v : ℝ)| = (n (max i j) : ℝ) := by
      rw [hau, hav, hn.strictMono.monotone.map_max]
      simp
    have hle1 : |(u : ℝ)| ≤ max |(u : ℝ)| |(v : ℝ)| := le_max_left _ _
    have hle2 : |(v : ℝ)| ≤ max |(u : ℝ)| |(v : ℝ)| := le_max_right _ _
    linarith
  · have hq1 : 0 < q - 1 := sub_pos.mpr hn.one_lt
    by_cases hij : i = j
    · subst hij
      have hopp : |(ν : ℝ)| = 2 * (n i : ℝ) := by
        rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl
        · exfalso; exact hν (by omega)
        · rw [← huv]; push_cast; rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
        · rw [← huv]; push_cast
          rw [show -(n i : ℝ) - (n i : ℝ) = -(2 * (n i : ℝ)) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        · exfalso; exact hν (by omega)
      simp only [max_self]
      rw [hopp, div_mul_eq_mul_div, le_div_iff₀ hq1]
      have hni : (0 : ℝ) ≤ (n i : ℝ) := Nat.cast_nonneg _
      nlinarith [hn.one_lt]
    · have hgap : ((q - 1) / q) * (n (max i j) : ℝ) ≤ |(n i : ℝ) - (n j : ℝ)| := by
        have hq0 : 0 < q := by linarith [hn.one_lt]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [max_eq_right hlt.le, abs_sub_comm]
          have hstep : q * (n i : ℝ) ≤ (n j : ℝ) :=
            (hn.mul_le_succ i).trans (by exact_mod_cast hn.strictMono.monotone hlt)
          have hsub : (q - 1) * (n j : ℝ) ≤ q * ((n j : ℝ) - (n i : ℝ)) := by nlinarith
          have hnn : 0 ≤ (n j : ℝ) - (n i : ℝ) :=
            sub_nonneg.mpr (Nat.cast_le.mpr (hn.strictMono.monotone hlt.le))
          rw [abs_of_nonneg hnn, div_mul_eq_mul_div, div_le_iff₀ hq0]
          linarith
        · rw [max_eq_left hgt.le]
          have hstep : q * (n j : ℝ) ≤ (n i : ℝ) :=
            (hn.mul_le_succ j).trans (by exact_mod_cast hn.strictMono.monotone hgt)
          have hsub : (q - 1) * (n i : ℝ) ≤ q * ((n i : ℝ) - (n j : ℝ)) := by nlinarith
          have hnn' : 0 ≤ (n i : ℝ) - (n j : ℝ) :=
            sub_nonneg.mpr (Nat.cast_le.mpr (hn.strictMono.monotone hgt.le))
          rw [abs_of_nonneg hnn', div_mul_eq_mul_div, div_le_iff₀ hq0]
          linarith
      have hrev : |(n i : ℝ) - (n j : ℝ)| ≤ |(ν : ℝ)| := by
        rw [← hau, ← hav, ← huv, Int.cast_sub]
        exact abs_abs_sub_abs_le_abs_sub _ _
      have hcomb := hgap.trans hrev
      have hq0 : 0 < q := by linarith [hn.one_lt]
      rw [div_mul_eq_mul_div, le_div_iff₀ hq1]
      rw [div_mul_eq_mul_div, div_le_iff₀ hq0] at hcomb
      linarith
  · rcases max_choice i j with hmax | hmax <;> rw [hmax]
    · exact hsu.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    · exact hsv.elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) (fun h ↦ Or.inr (Or.inr (Or.inr h)))

/-- On any finite subset `F ⊆ lacunaryTailSpectrum n m`, every nonzero integer `ν` has at most
`hadamardDiffMultBound q` representations `u - v = ν` with `(u, v) ∈ F ×ˢ F`. -/
theorem card_filter_sub_eq_le_hadamardDiffMultBound {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (m : ℕ) (F : Finset ℤ)
    (hF : (F : Set ℤ) ⊆ lacunaryTailSpectrum n m) {ν : ℤ} (hν : ν ≠ 0) :
    ((F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)).card ≤ hadamardDiffMultBound q := by
  let n' : ℕ → ℕ := fun j ↦ n (j + m)
  have hn' : IsHadamardLacunary q n' := hn.shift m
  have hF' : (F : Set ℤ) ⊆ lacunaryTailSpectrum n' 0 := by
    simpa [n', lacunaryTailSpectrum] using hF
  have hν_pos : (0 : ℝ) < |(ν : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hν)
  have hq0 : 0 < q := by linarith [hn.one_lt]
  have hq1 : 0 < q - 1 := sub_pos.mpr hn.one_lt
  let A : ℝ := |(ν : ℝ)| / 2
  let B : ℝ := (q / (q - 1)) * |(ν : ℝ)|
  let I : Finset ℕ := (Finset.range (⌊B⌋₊ + 1)).filter
    (fun k ↦ A ≤ (n' k : ℝ) ∧ (n' k : ℝ) ≤ B)
  let pairSet : ℕ → Finset (ℤ × ℤ) := fun k ↦
    {((n' k : ℤ), (n' k : ℤ) - ν), (-(n' k : ℤ), -(n' k : ℤ) - ν),
     ((n' k : ℤ) + ν, (n' k : ℤ)), (-(n' k : ℤ) + ν, -(n' k : ℤ))}
  have hsub : (F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν) ⊆ I.biUnion pairSet := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpF, hsub_eq⟩
    rcases Finset.mem_product.mp hpF with ⟨huF, hvF⟩
    obtain ⟨k, _, hkA, hkB, hcases⟩ :=
      max_abs_bounds_of_sub_eq hn' (hF' huF) (hF' hvF) hsub_eq hν
    refine Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hkA, hkB⟩
      have hkle : (k : ℝ) ≤ B :=
        (Nat.cast_le.mpr (hn'.strictMono.id_le k)).trans hkB
      exact Nat.lt_succ_of_le (Nat.le_floor hkle)
    · rcases p with ⟨u, v⟩
      simp only at hsub_eq
      simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hcases with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))
  have hcard_pair : ∀ k ∈ I, (pairSet k).card ≤ 4 := fun k _ ↦ by
    dsimp only [pairSet]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  have hcard_I : I.card ≤ ⌊(q + 1) / (q - 1) ^ 2⌋₊ + 1 := by
    by_cases hI : I.Nonempty
    · let k₀ := I.min' hI
      let K := ⌊(q + 1) / (q - 1) ^ 2⌋₊
      have hk₀_mem : k₀ ∈ I := Finset.min'_mem I hI
      have hk₀A : A ≤ (n' k₀ : ℝ) := (Finset.mem_filter.mp hk₀_mem).2.1
      have hI_sub : I ⊆ Finset.Icc k₀ (k₀ + K) := by
        intro k hk
        have hk₀_le : k₀ ≤ k := Finset.min'_le I k hk
        have hkB : (n' k : ℝ) ≤ B := (Finset.mem_filter.mp hk).2.2
        refine Finset.mem_Icc.mpr ⟨hk₀_le, ?_⟩
        have hpow : q ^ (k - k₀) * A ≤ B := by
          calc
            q ^ (k - k₀) * A ≤ q ^ (k - k₀) * (n' k₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hk₀A (pow_nonneg hq0.le _)
            _ ≤ (n' (k₀ + (k - k₀)) : ℝ) := hn'.pow_mul_le k₀ (k - k₀)
            _ = (n' k : ℝ) := by rw [Nat.add_sub_of_le hk₀_le]
            _ ≤ B := hkB
        have hA_pos : 0 < A := by positivity
        have hqpow : q ^ (k - k₀) ≤ 2 * q / (q - 1) := by
          have : q ^ (k - k₀) * A ≤ (2 * q / (q - 1)) * A := by
            calc
              q ^ (k - k₀) * A ≤ B := hpow
              _ = (2 * q / (q - 1)) * A := by simp only [A, B]; ring
          exact le_of_mul_le_mul_right this hA_pos
        have hbern : 1 + ((k - k₀ : ℕ) : ℝ) * (q - 1) ≤ q ^ (k - k₀) := by
          simpa [add_sub_cancel] using one_add_mul_le_pow (a := q - 1) (by linarith) (k - k₀)
        have hkdiff : ((k - k₀ : ℕ) : ℝ) ≤ (q + 1) / (q - 1) ^ 2 := by
          have h1 : ((k - k₀ : ℕ) : ℝ) * (q - 1) ≤ 2 * q / (q - 1) - 1 := by linarith
          have h2 : 2 * q / (q - 1) - 1 = (q + 1) / (q - 1) := by
            field_simp [hq1.ne']
            ring
          rw [h2] at h1
          rw [sq, ← div_div, le_div_iff₀ hq1]
          exact h1
        have hkfloor : k - k₀ ≤ K := Nat.le_floor hkdiff
        omega
      calc
        I.card ≤ (Finset.Icc k₀ (k₀ + K)).card := Finset.card_le_card hI_sub
        _ = K + 1 := by simp; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      simp
  calc
    ((F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)).card
      ≤ (I.biUnion pairSet).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ I, (pairSet k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ I, 4 := Finset.sum_le_sum hcard_pair
    _ = 4 * I.card := by simp [mul_comm]
    _ ≤ hadamardDiffMultBound q := by
      rw [hadamardDiffMultBound]
      exact Nat.mul_le_mul_left 4 hcard_I

/-- When `0 ∉ F` and `(F : Set ℤ) ⊆ lacunarySpectrum n`, every nonzero difference `ν` has
multiplicity at most `hadamardDiffMultBound q` in `F ×ˢ F`. -/
theorem card_filter_sub_eq_le_of_subset_lacunarySpectrum {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (F : Finset ℤ)
    (hF : (F : Set ℤ) ⊆ lacunarySpectrum n) (h0 : (0 : ℤ) ∉ F) {ν : ℤ} (hν : ν ≠ 0) :
    ((F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)).card ≤ hadamardDiffMultBound q := by
  refine card_filter_sub_eq_le_hadamardDiffMultBound hn 0 F (fun k hk ↦ ?_) hν
  have hk0 : k ≠ 0 := fun h ↦ h0 (h ▸ hk)
  rcases mem_lacunarySpectrum_iff.mp (hF hk) with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · contradiction
  · exact mem_lacunaryTailSpectrum_iff.mpr (Or.inl ⟨j, by simp⟩)
  · exact mem_lacunaryTailSpectrum_iff.mpr (Or.inr ⟨j, by simp⟩)

/-- Combined uniform difference-gap and difference-multiplicity bound for Hadamard lacunary
sequences, with bound `R` depending only on `q`. -/
theorem exists_diff_multiplicity_bound_of_isHadamardLacunary {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (m : ℕ) {ν : ℤ}, ν ≠ 0 →
      ((∃ u ∈ lacunaryTailSpectrum n m, ∃ v ∈ lacunaryTailSpectrum n m, u - v = ν) →
        min 2 (q - 1) * (n m : ℝ) ≤ |(ν : ℝ)|) ∧
      ∀ F : Finset ℤ, (F : Set ℤ) ⊆ lacunaryTailSpectrum n m →
        ((F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)).card ≤ R :=
  ⟨hadamardDiffMultBound q, one_le_hadamardDiffMultBound q, fun m _ hν ↦
    ⟨by rintro ⟨u, hu, v, hv, rfl⟩; exact le_abs_sub_of_mem_lacunaryTailSpectrum hn hu hv hν,
      fun F hF ↦ card_filter_sub_eq_le_hadamardDiffMultBound hn m F hF hν⟩⟩

end DifferenceMultiplicity

end AddCircle
