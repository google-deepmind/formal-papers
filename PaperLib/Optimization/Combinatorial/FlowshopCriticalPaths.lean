module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.ProductMeasure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Permutation Flow Shop Scheduling, Critical Paths, and Taillard's Conjecture

Foundational theory for the $m$-machine $n$-job permutation flow shop makespan problem
($F_m \mid \mathrm{prmu} \mid C_{\max}$) over an arbitrary linearly ordered commutative additive
monoid `R`:

- Completion times and makespan: `Scheduling.flowshopCompletionNat`,
  `Scheduling.flowshopCompletion`, `Scheduling.flowshopMakespan`,
  `Scheduling.flowshopOptMakespan`.
- Right--down lattice-path critical-path equivalence: `Scheduling.cornerRDPath`,
  `Scheduling.rdPathCells`, `Scheduling.rdPathWeight`, `Scheduling.criticalPathWeight`,
  `Scheduling.flowshopMakespan_eq_criticalPathWeight`,
  `Scheduling.flowshopOptMakespan_eq_min_criticalPathWeight`.
- Classical PFSP bounds and dominance inequalities: `Scheduling.hellerMachineLB`,
  `Scheduling.ignallSchrageLB`, `Scheduling.jobLengthLB`, `Scheduling.mcmahonBurtonLB`,
  `Scheduling.hellerUB`, `Scheduling.taillardLB`.
- Taillard's conjecture (1993) and base cases: `Scheduling.flowshopSubmatrix`,
  `Scheduling.TaillardConjecture`, `Scheduling.taillardConjecture_zero`,
  `Scheduling.taillardConjecture_one`, `Scheduling.taillardConjecture_dirac`,
  `Scheduling.not_taillardConjecture_two_dirac_neg_one`.
- Non-vacuity witness: `Scheduling.fin23Witness`, `Scheduling.fin23Witness_separation`.

## Formalization notes

None.
-/

public section

namespace Scheduling

/-! ### 1. Completion Times and Makespan -/

section Completion

variable {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Zero-indexed permutation flow shop completion time `C_{i, j}` on `ℕ × ℕ` for processing
matrix `t : Fin m → Fin n → R`, returning `0` when `i ≥ m` or `j ≥ n`. -/
def flowshopCompletionNat {m n : ℕ} (t : Fin m → Fin n → R) : ℕ → ℕ → R
  | 0, 0 => if h : 0 < m ∧ 0 < n then t ⟨0, h.1⟩ ⟨0, h.2⟩ else 0
  | i + 1, 0 =>
      if h : i + 1 < m ∧ 0 < n then t ⟨i + 1, h.1⟩ ⟨0, h.2⟩ + flowshopCompletionNat t i 0 else 0
  | 0, j + 1 =>
      if h : 0 < m ∧ j + 1 < n then t ⟨0, h.1⟩ ⟨j + 1, h.2⟩ + flowshopCompletionNat t 0 j else 0
  | i + 1, j + 1 =>
      if h : i + 1 < m ∧ j + 1 < n then
        t ⟨i + 1, h.1⟩ ⟨j + 1, h.2⟩ +
          max (flowshopCompletionNat t i (j + 1)) (flowshopCompletionNat t (i + 1) j)
      else 0
termination_by a b => a + b

/-- Unfolding identity for `Scheduling.flowshopCompletionNat`. -/
theorem flowshopCompletionNat_def {m n : ℕ} (t : Fin m → Fin n → R) (i j : ℕ) :
    flowshopCompletionNat t i j = match i, j with
      | 0, 0 => if h : 0 < m ∧ 0 < n then t ⟨0, h.1⟩ ⟨0, h.2⟩ else 0
      | i' + 1, 0 => if h : i' + 1 < m ∧ 0 < n then
          t ⟨i' + 1, h.1⟩ ⟨0, h.2⟩ + flowshopCompletionNat t i' 0 else 0
      | 0, j' + 1 => if h : 0 < m ∧ j' + 1 < n then
          t ⟨0, h.1⟩ ⟨j' + 1, h.2⟩ + flowshopCompletionNat t 0 j' else 0
      | i' + 1, j' + 1 => if h : i' + 1 < m ∧ j' + 1 < n then t ⟨i' + 1, h.1⟩ ⟨j' + 1, h.2⟩ +
          max (flowshopCompletionNat t i' (j' + 1)) (flowshopCompletionNat t (i' + 1) j') else 0 :=
  by cases i <;> cases j <;> rw [flowshopCompletionNat]

@[simp] theorem flowshopCompletionNat_zero_zero {m n : ℕ} (t : Fin m → Fin n → R)
    (hm : 0 < m) (hn : 0 < n) : flowshopCompletionNat t 0 0 = t ⟨0, hm⟩ ⟨0, hn⟩ := by
  rw [flowshopCompletionNat]; split_ifs with h; exacts [rfl, absurd ⟨hm, hn⟩ h]

@[simp] theorem flowshopCompletionNat_succ_zero {m n : ℕ} (t : Fin m → Fin n → R)
    {i : ℕ} (hi : i + 1 < m) (hn : 0 < n) :
    flowshopCompletionNat t (i + 1) 0 = t ⟨i + 1, hi⟩ ⟨0, hn⟩ + flowshopCompletionNat t i 0 := by
  rw [flowshopCompletionNat]; split_ifs with h; exacts [rfl, absurd ⟨hi, hn⟩ h]

@[simp] theorem flowshopCompletionNat_zero_succ {m n : ℕ} (t : Fin m → Fin n → R)
    (hm : 0 < m) {j : ℕ} (hj : j + 1 < n) :
    flowshopCompletionNat t 0 (j + 1) = t ⟨0, hm⟩ ⟨j + 1, hj⟩ + flowshopCompletionNat t 0 j := by
  rw [flowshopCompletionNat]; split_ifs with h; exacts [rfl, absurd ⟨hm, hj⟩ h]

@[simp] theorem flowshopCompletionNat_succ_succ {m n : ℕ} (t : Fin m → Fin n → R)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n) :
    flowshopCompletionNat t (i + 1) (j + 1) = t ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ +
      max (flowshopCompletionNat t i (j + 1)) (flowshopCompletionNat t (i + 1) j) := by
  rw [flowshopCompletionNat]; split_ifs with h; exacts [rfl, absurd ⟨hi, hj⟩ h]

@[simp] theorem flowshopCompletionNat_of_not_lt {m n : ℕ} (t : Fin m → Fin n → R)
    {i j : ℕ} (h : ¬ (i < m ∧ j < n)) : flowshopCompletionNat t i j = 0 := by
  cases i <;> cases j <;> rw [flowshopCompletionNat] <;> split_ifs <;> rfl

theorem flowshopCompletionNat_mono {m n : ℕ} [IsOrderedAddMonoid R]
    {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j) (i j : ℕ) :
    flowshopCompletionNat t₁ i j ≤ flowshopCompletionNat t₂ i j := by
  have aux : ∀ d a b : ℕ, a + b = d →
      flowshopCompletionNat t₁ a b ≤ flowshopCompletionNat t₂ a b := by
    intro d; induction d with
    | zero =>
      intro a b hab; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
      by_cases h : 0 < m ∧ 0 < n
      · simp only [flowshopCompletionNat_zero_zero _ h.1 h.2]; exact ht _ _
      · simp [h]
    | succ d ih =>
      intro a b hab; rcases a with _ | a' <;> rcases b with _ | b'
      · omega
      · by_cases h : 0 < m ∧ b' + 1 < n
        · rw [flowshopCompletionNat_zero_succ _ h.1 h.2, flowshopCompletionNat_zero_succ _ h.1 h.2]
          exact add_le_add (ht _ _) (ih 0 b' (by omega))
        · simp [h]
      · by_cases h : a' + 1 < m ∧ 0 < n
        · rw [flowshopCompletionNat_succ_zero _ h.1 h.2, flowshopCompletionNat_succ_zero _ h.1 h.2]
          exact add_le_add (ht _ _) (ih a' 0 (by omega))
        · simp [h]
      · by_cases h : a' + 1 < m ∧ b' + 1 < n
        · rw [flowshopCompletionNat_succ_succ _ h.1 h.2, flowshopCompletionNat_succ_succ _ h.1 h.2]
          exact add_le_add (ht _ _)
            (max_le_max (ih a' (b' + 1) (by omega)) (ih (a' + 1) b' (by omega)))
        · simp [h]
  exact aux (i + j) i j rfl

theorem flowshopCompletionNat_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) (i j : ℕ) :
    flowshopCompletionNat (fun a b ↦ φ (t a b)) i j = φ (flowshopCompletionNat t i j) := by
  have aux : ∀ d a b : ℕ, a + b = d →
      flowshopCompletionNat (fun x y ↦ φ (t x y)) a b = φ (flowshopCompletionNat t a b) := by
    intro d; induction d with
    | zero =>
      intro a b hab; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
      by_cases h : 0 < m ∧ 0 < n
      · rw [flowshopCompletionNat_zero_zero _ h.1 h.2, flowshopCompletionNat_zero_zero _ h.1 h.2]
      · simp [h]
    | succ d ih =>
      intro a b hab; rcases a with _ | a' <;> rcases b with _ | b'
      · omega
      · by_cases h : 0 < m ∧ b' + 1 < n
        · rw [flowshopCompletionNat_zero_succ _ h.1 h.2,
            flowshopCompletionNat_zero_succ _ h.1 h.2, ih 0 b' (by omega), map_add]
        · simp [h]
      · by_cases h : a' + 1 < m ∧ 0 < n
        · rw [flowshopCompletionNat_succ_zero _ h.1 h.2,
            flowshopCompletionNat_succ_zero _ h.1 h.2, ih a' 0 (by omega), map_add]
        · simp [h]
      · by_cases h : a' + 1 < m ∧ b' + 1 < n
        · rw [flowshopCompletionNat_succ_succ _ h.1 h.2,
            flowshopCompletionNat_succ_succ _ h.1 h.2, ih a' (b' + 1) (by omega),
            ih (a' + 1) b' (by omega), map_add, hφ.map_max]
        · simp [h]
  exact aux (i + j) i j rfl

theorem flowshopCompletionNat_nonneg {m n : ℕ} [IsOrderedAddMonoid R]
    {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j) (i j : ℕ) :
    0 ≤ flowshopCompletionNat t i j :=
  calc (0 : R) = flowshopCompletionNat (fun _ _ ↦ (0 : R)) i j :=
        (flowshopCompletionNat_map (0 : R →+ R) (fun _ _ _ ↦ le_rfl) t i j).symm
    _ ≤ flowshopCompletionNat t i j := flowshopCompletionNat_mono ht i j

/-- Completion time `C_{i, j}` of job `j` on machine `i` in the identity order. -/
def flowshopCompletion {m n : ℕ} (t : Fin m → Fin n → R) (i : Fin m) (j : Fin n) : R :=
  flowshopCompletionNat t i.1 j.1

theorem flowshopCompletion_def {m n : ℕ} (t : Fin m → Fin n → R) (i : Fin m) (j : Fin n) :
    flowshopCompletion t i j = flowshopCompletionNat t i.1 j.1 := by rw [flowshopCompletion]

@[simp] theorem flowshopCompletion_zero_zero {m n : ℕ} (t : Fin m → Fin n → R)
    (hm : 0 < m) (hn : 0 < n) : flowshopCompletion t ⟨0, hm⟩ ⟨0, hn⟩ = t ⟨0, hm⟩ ⟨0, hn⟩ := by
  rw [flowshopCompletion_def, flowshopCompletionNat_zero_zero t hm hn]

@[simp] theorem flowshopCompletion_succ_zero {m n : ℕ} (t : Fin m → Fin n → R)
    {i : ℕ} (hi : i + 1 < m) (hn : 0 < n) : flowshopCompletion t ⟨i + 1, hi⟩ ⟨0, hn⟩ =
      t ⟨i + 1, hi⟩ ⟨0, hn⟩ + flowshopCompletion t ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨0, hn⟩ := by
  simp only [flowshopCompletion_def, flowshopCompletionNat_succ_zero t hi hn]

@[simp] theorem flowshopCompletion_zero_succ {m n : ℕ} (t : Fin m → Fin n → R)
    (hm : 0 < m) {j : ℕ} (hj : j + 1 < n) : flowshopCompletion t ⟨0, hm⟩ ⟨j + 1, hj⟩ =
      t ⟨0, hm⟩ ⟨j + 1, hj⟩ + flowshopCompletion t ⟨0, hm⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  simp only [flowshopCompletion_def, flowshopCompletionNat_zero_succ t hm hj]

@[simp] theorem flowshopCompletion_succ_succ {m n : ℕ} (t : Fin m → Fin n → R)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n) :
    flowshopCompletion t ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = t ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ +
      max (flowshopCompletion t ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j + 1, hj⟩)
        (flowshopCompletion t ⟨i + 1, hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  simp only [flowshopCompletion_def, flowshopCompletionNat_succ_succ t hi hj]

theorem flowshopCompletion_mono {m n : ℕ} [IsOrderedAddMonoid R] {t₁ t₂ : Fin m → Fin n → R}
    (ht : ∀ i j, t₁ i j ≤ t₂ i j) (i : Fin m) (j : Fin n) :
    flowshopCompletion t₁ i j ≤ flowshopCompletion t₂ i j := by
  rw [flowshopCompletion_def, flowshopCompletion_def]; exact flowshopCompletionNat_mono ht i.1 j.1

theorem flowshopCompletion_nonneg {m n : ℕ} [IsOrderedAddMonoid R] {t : Fin m → Fin n → R}
    (ht : ∀ i j, 0 ≤ t i j) (i : Fin m) (j : Fin n) : 0 ≤ flowshopCompletion t i j := by
  rw [flowshopCompletion_def]; exact flowshopCompletionNat_nonneg ht i.1 j.1

theorem flowshopCompletion_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) (i : Fin m) (j : Fin n) :
    flowshopCompletion (fun a b ↦ φ (t a b)) i j = φ (flowshopCompletion t i j) := by
  rw [flowshopCompletion_def, flowshopCompletion_def, flowshopCompletionNat_map φ hφ]

/-- Makespan `C_{\max}(\pi)` of job permutation `π : Equiv.Perm (Fin n)` (`0` if `m=0 ∨ n=0`). -/
def flowshopMakespan {m n : ℕ} (t : Fin m → Fin n → R) (π : Equiv.Perm (Fin n)) : R :=
  if h : 0 < m ∧ 0 < n then flowshopCompletion (fun i j ↦ t i (π j))
    ⟨m - 1, Nat.sub_lt h.1 one_pos⟩ ⟨n - 1, Nat.sub_lt h.2 one_pos⟩ else 0

theorem flowshopMakespan_def {m n : ℕ} (t : Fin m → Fin n → R) (π : Equiv.Perm (Fin n)) :
    flowshopMakespan t π = if h : 0 < m ∧ 0 < n then flowshopCompletion (fun i j ↦ t i (π j))
      ⟨m - 1, Nat.sub_lt h.1 one_pos⟩ ⟨n - 1, Nat.sub_lt h.2 one_pos⟩ else 0 := by
  rw [flowshopMakespan]

@[simp] theorem flowshopMakespan_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R)
    (π : Equiv.Perm (Fin n)) : flowshopMakespan t π = flowshopCompletion (fun i j ↦ t i (π j))
      ⟨m - 1, Nat.sub_lt hm one_pos⟩ ⟨n - 1, Nat.sub_lt hn one_pos⟩ := by
  rw [flowshopMakespan]; split_ifs with h; exacts [rfl, absurd ⟨hm, hn⟩ h]

@[simp] theorem flowshopMakespan_of_not_pos {m n : ℕ} (h : ¬ (0 < m ∧ 0 < n))
    (t : Fin m → Fin n → R) (π : Equiv.Perm (Fin n)) : flowshopMakespan t π = 0 := by
  rw [flowshopMakespan]; split_ifs; rfl

theorem flowshopMakespan_mono {m n : ℕ} [IsOrderedAddMonoid R] {t₁ t₂ : Fin m → Fin n → R}
    (ht : ∀ i j, t₁ i j ≤ t₂ i j) (π : Equiv.Perm (Fin n)) :
    flowshopMakespan t₁ π ≤ flowshopMakespan t₂ π := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [flowshopMakespan_eq h.1 h.2, flowshopMakespan_eq h.1 h.2]
    exact flowshopCompletion_mono (fun i j ↦ ht i (π j)) _ _
  · simp [h]

theorem flowshopMakespan_nonneg {m n : ℕ} [IsOrderedAddMonoid R] {t : Fin m → Fin n → R}
    (ht : ∀ i j, 0 ≤ t i j) (π : Equiv.Perm (Fin n)) : 0 ≤ flowshopMakespan t π := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [flowshopMakespan_eq h.1 h.2]; exact flowshopCompletion_nonneg (fun i j ↦ ht i (π j)) _ _
  · simp [h]

theorem flowshopMakespan_map {S : Type*} [AddCommMonoid S] [LinearOrder S] (φ : R →+ S)
    (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) (π : Equiv.Perm (Fin n)) :
    flowshopMakespan (fun i j ↦ φ (t i j)) π = φ (flowshopMakespan t π) := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [flowshopMakespan_eq h.1 h.2, flowshopMakespan_eq h.1 h.2, flowshopCompletion_map φ hφ]
  · simp [h]

/-- Optimal permutation flow shop makespan `C^*_{\max}(t) = \min_{\pi \in S_n} C_{\max}(t)`. -/
def flowshopOptMakespan {m n : ℕ} (t : Fin m → Fin n → R) : R :=
  Finset.univ.inf' Finset.univ_nonempty (flowshopMakespan t)

theorem flowshopOptMakespan_def {m n : ℕ} (t : Fin m → Fin n → R) :
    flowshopOptMakespan t = Finset.univ.inf' Finset.univ_nonempty (flowshopMakespan t) := by
  rw [flowshopOptMakespan]

theorem flowshopOptMakespan_le {m n : ℕ} (t : Fin m → Fin n → R) (π : Equiv.Perm (Fin n)) :
    flowshopOptMakespan t ≤ flowshopMakespan t π := by
  rw [flowshopOptMakespan_def]; exact Finset.inf'_le (flowshopMakespan t) (Finset.mem_univ π)

theorem le_flowshopOptMakespan_iff {m n : ℕ} {t : Fin m → Fin n → R} {r : R} :
    r ≤ flowshopOptMakespan t ↔ ∀ π : Equiv.Perm (Fin n), r ≤ flowshopMakespan t π := by
  rw [flowshopOptMakespan_def, Finset.le_inf'_iff]; simp only [Finset.mem_univ, forall_const]

theorem exists_flowshopMakespan_eq_opt {m n : ℕ} (t : Fin m → Fin n → R) :
    ∃ π : Equiv.Perm (Fin n), flowshopMakespan t π = flowshopOptMakespan t := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (flowshopMakespan t)
  exact ⟨π, hπ.symm.trans (flowshopOptMakespan_def t).symm⟩

theorem flowshopOptMakespan_mono {m n : ℕ} [IsOrderedAddMonoid R] {t₁ t₂ : Fin m → Fin n → R}
    (ht : ∀ i j, t₁ i j ≤ t₂ i j) : flowshopOptMakespan t₁ ≤ flowshopOptMakespan t₂ :=
  le_flowshopOptMakespan_iff.mpr fun π ↦
    le_trans (flowshopOptMakespan_le t₁ π) (flowshopMakespan_mono ht π)

theorem flowshopOptMakespan_nonneg {m n : ℕ} [IsOrderedAddMonoid R] {t : Fin m → Fin n → R}
    (ht : ∀ i j, 0 ≤ t i j) : 0 ≤ flowshopOptMakespan t :=
  le_flowshopOptMakespan_iff.mpr fun π ↦ flowshopMakespan_nonneg ht π

theorem flowshopOptMakespan_map {S : Type*} [AddCommMonoid S] [LinearOrder S] (φ : R →+ S)
    (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) :
    flowshopOptMakespan (fun i j ↦ φ (t i j)) = φ (flowshopOptMakespan t) := by
  rw [flowshopOptMakespan_def, flowshopOptMakespan_def,
    Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (⇑φ) fun _ _ ↦ hφ.map_min]
  exact Finset.inf'_congr Finset.univ_nonempty rfl fun π _ ↦ flowshopMakespan_map φ hφ t π

end Completion

/-! ### 2. Right--Down Lattice Paths and Critical-Path Equivalence -/

section CriticalPath

open PaperLib.CylindricPartition

private def cornerRDPathTo (a b : ℕ) : LatticePath (0, 0) ((a : ℤ), (b : ℤ)) :=
  ⟨List.replicate a false ++ List.replicate b true, by
    ext <;> simp [endPoint_def, List.count_replicate]⟩

/-- Canonical corner right--down lattice path from `(0, 0)` to `(m - 1, n - 1)`. -/
def cornerRDPath {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1) :=
  ⟨List.replicate (m - 1) false ++ List.replicate (n - 1) true, by
    ext <;> simp [endPoint_def, List.count_replicate] <;> omega⟩

theorem cornerRDPath_steps {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (cornerRDPath hm hn).steps =
      List.replicate (m - 1) false ++ List.replicate (n - 1) true := by rw [cornerRDPath]

/-- Scoped `Nonempty` instance for right--down lattice paths from `(0, 0)` to `(m - 1, n - 1)`. -/
scoped instance instNonemptyRDPath {m n : ℕ} [NeZero m] [NeZero n] :
    Nonempty (LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :=
  ⟨cornerRDPath (NeZero.pos m) (NeZero.pos n)⟩

theorem rdPath_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nonempty (LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) := ⟨cornerRDPath hm hn⟩

private theorem rdPathTo_univ_nonempty (a b : ℕ) :
    (Finset.univ : Finset (LatticePath (0, 0) ((a : ℤ), (b : ℤ)))).Nonempty :=
  ⟨cornerRDPathTo a b, Finset.mem_univ _⟩

/-- Sequence of `m + n - 1` matrix cells `(i, j) : Fin m × Fin n` visited along `P`. -/
def rdPathCells {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) (k : Fin (m + n - 1)) : Fin m × Fin n :=
  (⟨(P.vertex k.1).1.toNat, by
      have _ := P.vertex_le_fst k.1; have _ := P.vertex_fst_le_end k.1; omega⟩,
   ⟨(P.vertex k.1).2.toNat, by
      have _ := P.vertex_le_snd k.1; have _ := P.vertex_snd_le_end k.1; omega⟩)

theorem rdPathCells_def {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) (k : Fin (m + n - 1)) :
    rdPathCells hm hn P k =
      (⟨(P.vertex k.1).1.toNat, by
          have _ := P.vertex_le_fst k.1; have _ := P.vertex_fst_le_end k.1; omega⟩,
       ⟨(P.vertex k.1).2.toNat, by
          have _ := P.vertex_le_snd k.1; have _ := P.vertex_snd_le_end k.1; omega⟩) := by
  rw [rdPathCells]

theorem rdPathCells_fst_coe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) (k : Fin (m + n - 1)) :
    ((rdPathCells hm hn P k).1.1 : ℤ) = (P.vertex k.1).1 := by
  have _ := P.vertex_le_fst k.1; rw [rdPathCells_def]; dsimp only; omega

theorem rdPathCells_snd_coe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) (k : Fin (m + n - 1)) :
    ((rdPathCells hm hn P k).2.1 : ℤ) = (P.vertex k.1).2 := by
  have _ := P.vertex_le_snd k.1; rw [rdPathCells_def]; dsimp only; omega

theorem rdPathCells_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    Function.Injective (rdPathCells hm hn P) := by
  intro k₁ k₂ h
  have h1 : (P.vertex k₁.1).1 = (P.vertex k₂.1).1 := by
    rw [← rdPathCells_fst_coe hm hn P k₁, ← rdPathCells_fst_coe hm hn P k₂, h]
  have h2 : (P.vertex k₁.1).2 = (P.vertex k₂.1).2 := by
    rw [← rdPathCells_snd_coe hm hn P k₁, ← rdPathCells_snd_coe hm hn P k₂, h]
  have hlen : P.steps.length = m + n - 2 := by have := P.length_eq; omega
  exact Fin.ext (P.vertex_injective_on_le (by omega) (by omega) (Prod.ext h1 h2))

section Weight

variable {R : Type*} [AddCommMonoid R]

/-- Weight of an RD-path `P` under processing-time matrix `t : Fin m → Fin n → R`. -/
def rdPathWeight {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) : R :=
  ∑ k : Fin (m + n - 1), t (rdPathCells hm hn P k).1 (rdPathCells hm hn P k).2

theorem rdPathWeight_def {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) : rdPathWeight hm hn t P =
      ∑ k : Fin (m + n - 1), t (rdPathCells hm hn P k).1 (rdPathCells hm hn P k).2 := by
  rw [rdPathWeight]

theorem rdPathWeight_mono {m n : ℕ} [PartialOrder R] [IsOrderedAddMonoid R] (hm : 0 < m)
    (hn : 0 < n) {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    rdPathWeight hm hn t₁ P ≤ rdPathWeight hm hn t₂ P := by
  rw [rdPathWeight_def, rdPathWeight_def]; exact Finset.sum_le_sum fun _ _ ↦ ht _ _

theorem rdPathWeight_map {S : Type*} [AddCommMonoid S] (φ : R →+ S) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (t : Fin m → Fin n → R) (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    rdPathWeight hm hn (fun i j ↦ φ (t i j)) P = φ (rdPathWeight hm hn t P) := by
  simp [rdPathWeight_def, map_sum]

theorem rdPathWeight_le_of_le {m n : ℕ} [PartialOrder R] [IsOrderedAddMonoid R] (hm : 0 < m)
    (hn : 0 < n) {t : Fin m → Fin n → R} {c : R} (hc : ∀ i j, t i j ≤ c)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    rdPathWeight hm hn t P ≤ (m + n - 1) • c := by
  rw [rdPathWeight_def]; exact le_trans (Finset.sum_le_sum fun _ _ ↦ hc _ _) (by simp)

theorem le_rdPathWeight_of_le {m n : ℕ} [PartialOrder R] [IsOrderedAddMonoid R] (hm : 0 < m)
    (hn : 0 < n) {t : Fin m → Fin n → R} {c : R} (hc : ∀ i j, c ≤ t i j)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    (m + n - 1) • c ≤ rdPathWeight hm hn t P := by
  rw [rdPathWeight_def]; exact le_trans (by simp) (Finset.sum_le_sum fun _ _ ↦ hc _ _)

theorem rdPathWeight_eq_sum_image {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    rdPathWeight hm hn t P = ∑ c ∈ Finset.univ.image (rdPathCells hm hn P), t c.1 c.2 := by
  rw [rdPathWeight_def, Finset.sum_image]
  intro k₁ _ k₂ _ h; exact rdPathCells_injective hm hn P h

theorem rdPathWeight_eq_sum_vertices {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    rdPathWeight hm hn t P = ∑ p ∈ P.vertices,
      if _h : 0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < n then
        t ⟨p.1.toNat, by omega⟩ ⟨p.2.toNat, by omega⟩ else 0 := by
  classical
  have hlen : P.steps.length + 1 = m + n - 1 := by have := P.length_eq; omega
  have himg : P.vertices = Finset.univ.image (fun k : Fin (m + n - 1) ↦ P.vertex k.1) := by
    ext p; simp only [LatticePath.mem_vertices, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, by omega⟩, h⟩, fun ⟨k, h⟩ ↦ ⟨k.1, by omega, h⟩⟩
  rw [himg, Finset.sum_image]
  · rw [rdPathWeight_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have _ := P.vertex_le_fst k.1; have _ := P.vertex_fst_le_end k.1
    have _ := P.vertex_le_snd k.1; have _ := P.vertex_snd_le_end k.1
    split_ifs with hcond
    · exact congrArg₂ t
        (Fin.ext (Int.ofNat.inj ((Int.toNat_of_nonneg (P.vertex_le_fst k.1)).trans
          (rdPathCells_fst_coe hm hn P k).symm)))
        (Fin.ext (Int.ofNat.inj ((Int.toNat_of_nonneg (P.vertex_le_snd k.1)).trans
          (rdPathCells_snd_coe hm hn P k).symm)))
    · exact absurd (by omega) hcond
  · intro k₁ _ k₂ _ hk; exact Fin.ext (P.vertex_injective_on_le (by omega) (by omega) hk)

theorem rdPathWeight_le_sum {m n : ℕ} [PartialOrder R] [IsOrderedAddMonoid R] (hm : 0 < m)
    (hn : 0 < n) {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    rdPathWeight hm hn t P ≤ ∑ i : Fin m, ∑ j : Fin n, t i j := by
  rw [rdPathWeight_eq_sum_image hm hn t P,
    ← Fintype.sum_prod_type (f := fun c : Fin m × Fin n ↦ t c.1 c.2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦ ht c.1 c.2

private lemma sum_fin_eq_sum_Iio {m : ℕ} (i : Fin m) (g : Fin m → R) :
    (∑ k : Fin i.1, g ⟨k.1, by omega⟩) = ∑ k ∈ Finset.Iio i, g k :=
  Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩)
    (fun k _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr k.isLt))
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h))
    (fun k hk ↦ ⟨⟨k.1, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun _ _ ↦ rfl

private lemma sum_fin_eq_sum_Ioi {m : ℕ} (i : Fin m) (g : Fin m → R) :
    (∑ d : Fin (m - 1 - i.1), g ⟨i.1 + 1 + d.1, by omega⟩) = ∑ k ∈ Finset.Ioi i, g k :=
  Finset.sum_bij (fun d _ ↦ ⟨i.1 + 1 + d.1, by omega⟩)
    (fun d _ ↦ Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp; omega)))
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg (Fin.val (n := m)) h; dsimp at this; omega))
    (fun k hk ↦ have hlt : i.1 < k.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hk)
      ⟨⟨k.1 - (i.1 + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    fun _ _ ↦ rfl

private def rdPathWeightPrefix {m n : ℕ} (t : Fin m → Fin n → R) {a b : ℕ} (ha : a < m)
    (hb : b < n) (P : LatticePath (0, 0) ((a : ℤ), (b : ℤ))) : R :=
  ∑ k : Fin (a + b + 1),
    t ⟨(P.vertex k.1).1.toNat, by
        have _ := P.vertex_le_fst k.1; have _ := P.vertex_fst_le_end k.1; omega⟩
      ⟨(P.vertex k.1).2.toNat, by
        have _ := P.vertex_le_snd k.1; have _ := P.vertex_snd_le_end k.1; omega⟩

private theorem rdPathWeightPrefix_snoc {m n : ℕ} (t : Fin m → Fin n → R)
    {a' b' a b : ℕ} (ha' : a' < m) (hb' : b' < n) (ha : a < m) (hb : b < n)
    {Q : LatticePath (0, 0) ((a' : ℤ), (b' : ℤ))} {P : LatticePath (0, 0) ((a : ℤ), (b : ℤ))}
    {step : Bool} (hsteps : P.steps = Q.steps ++ [step]) :
    rdPathWeightPrefix t ha hb P = rdPathWeightPrefix t ha' hb' Q + t ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hQlen : Q.steps.length = a' + b' := by have := Q.length_eq; omega
  have hPlen : P.steps.length = a + b := by have := P.length_eq; omega
  have hlen : a + b + 1 = (a' + b' + 1) + 1 := by
    have := congrArg List.length hsteps; simp at this; omega
  have hcast : rdPathWeightPrefix t ha hb P = ∑ k : Fin ((a' + b' + 1) + 1),
      t ⟨(P.vertex k.1).1.toNat, by
          have _ := P.vertex_le_fst k.1; have _ := P.vertex_fst_le_end k.1; omega⟩
        ⟨(P.vertex k.1).2.toNat, by
          have _ := P.vertex_le_snd k.1; have _ := P.vertex_snd_le_end k.1; omega⟩ := by
    rw [rdPathWeightPrefix]; exact Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_castSucc, rdPathWeightPrefix]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hv : P.vertex k.1 = Q.vertex k.1 := by
      simp only [LatticePath.vertex_def, hsteps]; rw [List.take_append_of_le_length (by omega)]
    exact congrArg₂ t (Fin.ext (by simp [hv])) (Fin.ext (by simp [hv]))
  · have hv : P.vertex (a' + b' + 1) = ((a : ℤ), (b : ℤ)) := by
      rw [show a' + b' + 1 = P.steps.length by omega, P.vertex_length]
    exact congrArg₂ t (Fin.ext (by simp [hv])) (Fin.ext (by simp [hv]))

end Weight

section CriticalWeight

variable {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Maximum weight of a right--down lattice path from `(0, 0)` to `(m - 1, n - 1)`. -/
noncomputable def criticalPathWeight {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (t : Fin m → Fin n → R) : R :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨cornerRDPath hm hn⟩) (rdPathWeight hm hn t)

theorem criticalPathWeight_def {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    criticalPathWeight hm hn t =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨cornerRDPath hm hn⟩)
        (rdPathWeight hm hn t) := by rw [criticalPathWeight]

theorem le_criticalPathWeight {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R)
    (P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    rdPathWeight hm hn t P ≤ criticalPathWeight hm hn t := by
  rw [criticalPathWeight_def]; exact Finset.le_sup' (rdPathWeight hm hn t) (Finset.mem_univ P)

theorem criticalPathWeight_le_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {t : Fin m → Fin n → R}
    {r : R} : criticalPathWeight hm hn t ≤ r ↔
      ∀ P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1), rdPathWeight hm hn t P ≤ r := by
  rw [criticalPathWeight_def, Finset.sup'_le_iff]; simp only [Finset.mem_univ, forall_const]

theorem exists_rdPathWeight_eq_criticalPathWeight {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (t : Fin m → Fin n → R) : ∃ P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1),
      rdPathWeight hm hn t P = criticalPathWeight hm hn t := by
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨cornerRDPath hm hn⟩) (rdPathWeight hm hn t)
  exact ⟨P, hP.symm.trans (criticalPathWeight_def hm hn t).symm⟩

theorem criticalPathWeight_map {S : Type*} [AddCommMonoid S] [LinearOrder S] (φ : R →+ S)
    (hφ : Monotone φ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    criticalPathWeight hm hn (fun i j ↦ φ (t i j)) = φ (criticalPathWeight hm hn t) := by
  rw [criticalPathWeight_def, criticalPathWeight_def, Finset.apply_sup'_eq_sup'_comp
    (Finset.univ_nonempty_iff.mpr ⟨cornerRDPath hm hn⟩) (⇑φ) fun _ _ ↦ hφ.map_max]
  exact Finset.sup'_congr (Finset.univ_nonempty_iff.mpr ⟨cornerRDPath hm hn⟩) rfl
    fun P _ ↦ rdPathWeight_map φ hm hn t P

theorem criticalPathWeight_mono {m n : ℕ} [IsOrderedAddMonoid R] (hm : 0 < m) (hn : 0 < n)
    {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j) :
    criticalPathWeight hm hn t₁ ≤ criticalPathWeight hm hn t₂ :=
  (criticalPathWeight_le_iff hm hn).mpr fun P ↦
    le_trans (rdPathWeight_mono hm hn ht P) (le_criticalPathWeight hm hn t₂ P)

private def snocFalse {a b : ℕ} (Q : LatticePath (0, 0) ((a : ℤ), (b : ℤ))) :
    LatticePath (0, 0) (((a + 1 : ℕ) : ℤ), (b : ℤ)) :=
  ⟨Q.steps ++ [false], by rw [endPoint_append, Q.endPoint_eq]; ext <;> simp [endPoint_def]⟩

private def snocTrue {a b : ℕ} (Q : LatticePath (0, 0) ((a : ℤ), (b : ℤ))) :
    LatticePath (0, 0) ((a : ℤ), ((b + 1 : ℕ) : ℤ)) :=
  ⟨Q.steps ++ [true], by rw [endPoint_append, Q.endPoint_eq]; ext <;> simp [endPoint_def]⟩

private theorem flowshopCompletionNat_eq_sup_rdPathWeightPrefix {m n : ℕ}
    [IsOrderedAddMonoid R] (t : Fin m → Fin n → R) :
    ∀ d a b : ℕ, a + b = d → ∀ (ha : a < m) (hb : b < n), flowshopCompletionNat t a b =
      Finset.univ.sup' (rdPathTo_univ_nonempty a b) (rdPathWeightPrefix t ha hb) := by
  intro d; induction d with
  | zero =>
    intro a b hab ha hb; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    rw [flowshopCompletionNat_zero_zero t ha hb]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun P _ ↦ ?_)
    · have h0 : rdPathWeightPrefix t ha hb (cornerRDPathTo 0 0) = t ⟨0, ha⟩ ⟨0, hb⟩ := by
        simp [rdPathWeightPrefix]
      rw [← h0]; exact Finset.le_sup' (rdPathWeightPrefix t ha hb) (Finset.mem_univ _)
    · have hP : P = cornerRDPathTo 0 0 :=
        LatticePath.ext (List.length_eq_zero_iff.mp (by have := P.length_eq; omega))
      rw [hP]; simp [rdPathWeightPrefix]
  | succ d ih =>
    intro a b hab ha hb; refine le_antisymm ?_ (Finset.sup'_le _ _ fun P _ ↦ ?_)
    · rcases a with _ | a' <;> rcases b with _ | b'
      · omega
      · have hb' : b' < n := by omega
        obtain ⟨Q, _, hQ⟩ := Finset.exists_mem_eq_sup' (rdPathTo_univ_nonempty 0 b')
          (rdPathWeightPrefix t ha hb')
        rw [flowshopCompletionNat_zero_succ t ha hb, ih 0 b' (by omega) ha hb', hQ, add_comm,
          ← rdPathWeightPrefix_snoc t ha hb' ha hb (Q := Q) (P := snocTrue Q) rfl]
        exact Finset.le_sup' (rdPathWeightPrefix t ha hb) (Finset.mem_univ _)
      · have ha' : a' < m := by omega
        obtain ⟨Q, _, hQ⟩ := Finset.exists_mem_eq_sup' (rdPathTo_univ_nonempty a' 0)
          (rdPathWeightPrefix t ha' hb)
        rw [flowshopCompletionNat_succ_zero t ha hb, ih a' 0 (by omega) ha' hb, hQ, add_comm,
          ← rdPathWeightPrefix_snoc t ha' hb ha hb (Q := Q) (P := snocFalse Q) rfl]
        exact Finset.le_sup' (rdPathWeightPrefix t ha hb) (Finset.mem_univ _)
      · have ha' : a' < m := by omega
        have hb' : b' < n := by omega
        obtain ⟨Q₁, _, hQ₁⟩ := Finset.exists_mem_eq_sup' (rdPathTo_univ_nonempty a' (b' + 1))
          (rdPathWeightPrefix t ha' hb)
        obtain ⟨Q₂, _, hQ₂⟩ := Finset.exists_mem_eq_sup' (rdPathTo_univ_nonempty (a' + 1) b')
          (rdPathWeightPrefix t ha hb')
        rw [flowshopCompletionNat_succ_succ t ha hb, ← max_add_add_left]
        refine max_le ?_ ?_
        · rw [ih a' (b' + 1) (by omega) ha' hb, hQ₁, add_comm,
            ← rdPathWeightPrefix_snoc t ha' hb ha hb (Q := Q₁) (P := snocFalse Q₁) rfl]
          exact Finset.le_sup' (rdPathWeightPrefix t ha hb) (Finset.mem_univ _)
        · rw [ih (a' + 1) b' (by omega) ha hb', hQ₂, add_comm,
            ← rdPathWeightPrefix_snoc t ha hb' ha hb (Q := Q₂) (P := snocTrue Q₂) rfl]
          exact Finset.le_sup' (rdPathWeightPrefix t ha hb) (Finset.mem_univ _)
    · have hne : P.steps ≠ [] := by rw [← List.length_pos_iff, P.length_eq]; omega
      have hdl : P.steps = P.steps.dropLast ++ [P.steps.getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      have hEnd : endPoint (endPoint (0, 0) P.steps.dropLast) [P.steps.getLast hne] =
          ((a : ℤ), (b : ℤ)) := by rw [← endPoint_append, ← hdl, P.endPoint_eq]
      cases hlast : P.steps.getLast hne
      · rw [hlast] at hEnd hdl
        have hfst := congrArg Prod.fst hEnd; have hsnd := congrArg Prod.snd hEnd
        simp [endPoint_def] at hfst hsnd
        have ha_pos : 0 < a := by have := endPoint_le_fst (0, 0) P.steps.dropLast; omega
        let Q : LatticePath (0, 0) (((a - 1 : ℕ) : ℤ), (b : ℤ)) :=
          ⟨P.steps.dropLast, by ext <;> simp [endPoint_def] <;> omega⟩
        have ha' : a - 1 < m := by omega
        have hQ : rdPathWeightPrefix t ha' hb Q ≤ flowshopCompletionNat t (a - 1) b := by
          rw [ih (a - 1) b (by omega) ha' hb]; exact Finset.le_sup' _ (Finset.mem_univ Q)
        rw [rdPathWeightPrefix_snoc t ha' hb ha hb (Q := Q) (P := P) hdl]
        refine le_trans (add_le_add hQ le_rfl) ?_
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
        cases b with
        | zero => rw [Nat.succ_sub_one, flowshopCompletionNat_succ_zero t ha hb, add_comm]
        | succ b' => rw [Nat.succ_sub_one, flowshopCompletionNat_succ_succ t ha hb, add_comm]
                     exact add_le_add_right (le_max_left _ _) _
      · rw [hlast] at hEnd hdl
        have hfst := congrArg Prod.fst hEnd; have hsnd := congrArg Prod.snd hEnd
        simp [endPoint_def] at hfst hsnd
        have hb_pos : 0 < b := by have := endPoint_le_snd (0, 0) P.steps.dropLast; omega
        let Q : LatticePath (0, 0) ((a : ℤ), ((b - 1 : ℕ) : ℤ)) :=
          ⟨P.steps.dropLast, by ext <;> simp [endPoint_def] <;> omega⟩
        have hb' : b - 1 < n := by omega
        have hQ : rdPathWeightPrefix t ha hb' Q ≤ flowshopCompletionNat t a (b - 1) := by
          rw [ih a (b - 1) (by omega) ha hb']; exact Finset.le_sup' _ (Finset.mem_univ Q)
        rw [rdPathWeightPrefix_snoc t ha hb' ha hb (Q := Q) (P := P) hdl]
        refine le_trans (add_le_add hQ le_rfl) ?_
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_pos.ne'
        cases a with
        | zero => rw [Nat.succ_sub_one, flowshopCompletionNat_zero_succ t ha hb, add_comm]
        | succ a' => rw [Nat.succ_sub_one, flowshopCompletionNat_succ_succ t ha hb, add_comm]
                     exact add_le_add_right (le_max_right _ _) _

/-- Critical-path theorem for `Scheduling.flowshopCompletion` at the terminal cell. -/
theorem flowshopCompletion_last_eq_criticalPathWeight {m n : ℕ} [IsOrderedAddMonoid R]
    (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    flowshopCompletion t ⟨m - 1, Nat.sub_lt hm one_pos⟩ ⟨n - 1, Nat.sub_lt hn one_pos⟩ =
      criticalPathWeight hm hn t := by
  have hm' : m - 1 < m := Nat.sub_lt hm one_pos; have hn' : n - 1 < n := Nat.sub_lt hn one_pos
  rw [flowshopCompletion_def, flowshopCompletionNat_eq_sup_rdPathWeightPrefix t
    ((m - 1) + (n - 1)) (m - 1) (n - 1) rfl hm' hn']
  refine le_antisymm (Finset.sup'_le _ _ fun Q _ ↦ ?_)
    ((criticalPathWeight_le_iff hm hn).mpr fun P ↦ ?_)
  · let P : LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1) :=
      ⟨Q.steps, by rw [Q.endPoint_eq]; ext <;> omega⟩
    have hwt : rdPathWeightPrefix t hm' hn' Q = rdPathWeight hm hn t P := by
      rw [rdPathWeightPrefix, rdPathWeight_def]
      refine Fintype.sum_equiv (finCongr (by omega : m - 1 + (n - 1) + 1 = m + n - 1)) _ _
        fun k ↦ ?_
      exact congrArg₂ t
        (Fin.ext (Int.ofNat.inj ((Int.toNat_of_nonneg (Q.vertex_le_fst k.1)).trans
          (rdPathCells_fst_coe hm hn P (finCongr _ k)).symm)))
        (Fin.ext (Int.ofNat.inj ((Int.toNat_of_nonneg (Q.vertex_le_snd k.1)).trans
          (rdPathCells_snd_coe hm hn P (finCongr _ k)).symm)))
    rw [hwt]; exact le_criticalPathWeight hm hn t P
  · let Q : LatticePath (0, 0) (((m - 1 : ℕ) : ℤ), ((n - 1 : ℕ) : ℤ)) :=
      ⟨P.steps, by rw [P.endPoint_eq]; ext <;> omega⟩
    have hwt : rdPathWeight hm hn t P = rdPathWeightPrefix t hm' hn' Q := by
      rw [rdPathWeight_def, rdPathWeightPrefix]
      refine Fintype.sum_equiv (finCongr (by omega : m + n - 1 = m - 1 + (n - 1) + 1)) _ _
        fun k ↦ ?_
      exact congrArg₂ t
        (Fin.ext (Int.ofNat.inj ((rdPathCells_fst_coe hm hn P k).trans
          (Int.toNat_of_nonneg (Q.vertex_le_fst k.1)).symm)))
        (Fin.ext (Int.ofNat.inj ((rdPathCells_snd_coe hm hn P k).trans
          (Int.toNat_of_nonneg (Q.vertex_le_snd k.1)).symm)))
    rw [hwt]; exact Finset.le_sup' (rdPathWeightPrefix t hm' hn') (Finset.mem_univ Q)

theorem flowshopMakespan_eq_criticalPathWeight {m n : ℕ} [IsOrderedAddMonoid R] (hm : 0 < m)
    (hn : 0 < n) (t : Fin m → Fin n → R) (π : Equiv.Perm (Fin n)) :
    flowshopMakespan t π = criticalPathWeight hm hn (fun i j ↦ t i (π j)) := by
  rw [flowshopMakespan_eq hm hn, flowshopCompletion_last_eq_criticalPathWeight hm hn]

theorem flowshopOptMakespan_eq_min_criticalPathWeight {m n : ℕ} [IsOrderedAddMonoid R]
    (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    flowshopOptMakespan t = Finset.univ.inf' Finset.univ_nonempty
      (fun π : Equiv.Perm (Fin n) ↦ criticalPathWeight hm hn (fun i j ↦ t i (π j))) := by
  rw [flowshopOptMakespan_def]
  exact Finset.inf'_congr Finset.univ_nonempty rfl fun π _ ↦
    flowshopMakespan_eq_criticalPathWeight hm hn t π

end CriticalWeight

end CriticalPath

/-! ### 3. Classical PFSP Bounds -/

section Bounds

section LinearBounds

variable {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Heller's machine-load lower bound `\max_i \sum_j t_{i, j}` (`0` when `m = 0 ∨ n = 0`). -/
def hellerMachineLB {m n : ℕ} (t : Fin m → Fin n → R) : R :=
  if h : 0 < m ∧ 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.1⟩⟩)
    fun i : Fin m ↦ ∑ j : Fin n, t i j else 0

theorem hellerMachineLB_def {m n : ℕ} (t : Fin m → Fin n → R) :
    hellerMachineLB t = if h : 0 < m ∧ 0 < n then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.1⟩⟩)
        fun i : Fin m ↦ ∑ j : Fin n, t i j else 0 := by rw [hellerMachineLB]

@[simp] theorem hellerMachineLB_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    hellerMachineLB t = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      fun i : Fin m ↦ ∑ j : Fin n, t i j := by
  rw [hellerMachineLB]; split_ifs with h; exacts [rfl, absurd ⟨hm, hn⟩ h]

@[simp] theorem hellerMachineLB_of_not_pos {m n : ℕ} (h : ¬ (0 < m ∧ 0 < n))
    (t : Fin m → Fin n → R) : hellerMachineLB t = 0 := by rw [hellerMachineLB]; split_ifs; rfl

/-- Ignall--Schrage machine-based lower bound (`0` when `m = 0 ∨ n = 0`). -/
def ignallSchrageLB {m n : ℕ} (t : Fin m → Fin n → R) : R :=
  if h : 0 < m ∧ 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.1⟩⟩) fun i ↦
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
        fun j : Fin n ↦ ∑ k ∈ Finset.Iio i, t k j) + (∑ j : Fin n, t i j) +
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
        fun j : Fin n ↦ ∑ k ∈ Finset.Ioi i, t k j) else 0

theorem ignallSchrageLB_def {m n : ℕ} (t : Fin m → Fin n → R) : ignallSchrageLB t =
    if h : 0 < m ∧ 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.1⟩⟩) fun i ↦
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
          fun j : Fin n ↦ ∑ k ∈ Finset.Iio i, t k j) + (∑ j : Fin n, t i j) +
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
          fun j : Fin n ↦ ∑ k ∈ Finset.Ioi i, t k j) else 0 := by rw [ignallSchrageLB]

@[simp] theorem ignallSchrageLB_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    ignallSchrageLB t = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun i : Fin m ↦
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          fun j : Fin n ↦ ∑ k ∈ Finset.Iio i, t k j) + (∑ j : Fin n, t i j) +
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          fun j : Fin n ↦ ∑ k ∈ Finset.Ioi i, t k j) := by
  rw [ignallSchrageLB]; split_ifs with h; exacts [rfl, absurd ⟨hm, hn⟩ h]

@[simp] theorem ignallSchrageLB_of_not_pos {m n : ℕ} (h : ¬ (0 < m ∧ 0 < n))
    (t : Fin m → Fin n → R) : ignallSchrageLB t = 0 := by rw [ignallSchrageLB]; split_ifs; rfl

/-- Job-length lower bound `\max_j \sum_i t_{i, j}` (`0` when `m = 0 ∨ n = 0`). -/
def jobLengthLB {m n : ℕ} (t : Fin m → Fin n → R) : R :=
  if h : 0 < m ∧ 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
    fun j : Fin n ↦ ∑ i : Fin m, t i j else 0

theorem jobLengthLB_def {m n : ℕ} (t : Fin m → Fin n → R) : jobLengthLB t =
    if h : 0 < m ∧ 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
      fun j : Fin n ↦ ∑ i : Fin m, t i j else 0 := by rw [jobLengthLB]

@[simp] theorem jobLengthLB_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    jobLengthLB t = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      fun j : Fin n ↦ ∑ i : Fin m, t i j := by
  rw [jobLengthLB]; split_ifs with h; exacts [rfl, absurd ⟨hm, hn⟩ h]

@[simp] theorem jobLengthLB_of_not_pos {m n : ℕ} (h : ¬ (0 < m ∧ 0 < n))
    (t : Fin m → Fin n → R) : jobLengthLB t = 0 := by rw [jobLengthLB]; split_ifs; rfl

/-- McMahon--Burton job-based lower bound (`0` when `m = 0 ∨ n = 0`). -/
def mcmahonBurtonLB {m n : ℕ} (t : Fin m → Fin n → R) : R :=
  if h : 0 < m ∧ 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩) fun j ↦
    (∑ i : Fin m, t i j) +
      ∑ k ∈ Finset.univ.erase j, min (t ⟨0, h.1⟩ k) (t ⟨m - 1, Nat.sub_lt h.1 one_pos⟩ k) else 0

theorem mcmahonBurtonLB_def {m n : ℕ} (t : Fin m → Fin n → R) : mcmahonBurtonLB t =
    if h : 0 < m ∧ 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩) fun j ↦
      (∑ i : Fin m, t i j) + ∑ k ∈ Finset.univ.erase j,
        min (t ⟨0, h.1⟩ k) (t ⟨m - 1, Nat.sub_lt h.1 one_pos⟩ k) else 0 := by rw [mcmahonBurtonLB]

@[simp] theorem mcmahonBurtonLB_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    mcmahonBurtonLB t = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j ↦
      (∑ i : Fin m, t i j) + ∑ k ∈ Finset.univ.erase j,
        min (t ⟨0, hm⟩ k) (t ⟨m - 1, Nat.sub_lt hm one_pos⟩ k) := by
  rw [mcmahonBurtonLB]; split_ifs with h; exacts [rfl, absurd ⟨hm, hn⟩ h]

@[simp] theorem mcmahonBurtonLB_of_not_pos {m n : ℕ} (h : ¬ (0 < m ∧ 0 < n))
    (t : Fin m → Fin n → R) : mcmahonBurtonLB t = 0 := by rw [mcmahonBurtonLB]; split_ifs; rfl

/-- Heller's serial upper bound `\sum_i \sum_j t_{i, j}` (`0` when `m = 0 ∨ n = 0`). -/
def hellerUB {m n : ℕ} (t : Fin m → Fin n → R) : R :=
  if _h : 0 < m ∧ 0 < n then ∑ i : Fin m, ∑ j : Fin n, t i j else 0

omit [LinearOrder R] in
theorem hellerUB_def {m n : ℕ} (t : Fin m → Fin n → R) :
    hellerUB t = if _h : 0 < m ∧ 0 < n then ∑ i : Fin m, ∑ j : Fin n, t i j else 0 := by
  rw [hellerUB]

omit [LinearOrder R] in
@[simp] theorem hellerUB_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R) :
    hellerUB t = ∑ i : Fin m, ∑ j : Fin n, t i j := by
  rw [hellerUB]; split_ifs with h; exacts [rfl, absurd ⟨hm, hn⟩ h]

omit [LinearOrder R] in
@[simp] theorem hellerUB_of_not_pos {m n : ℕ} (h : ¬ (0 < m ∧ 0 < n))
    (t : Fin m → Fin n → R) : hellerUB t = 0 := by rw [hellerUB]; split_ifs; rfl

/-- Taillard's combined lower bound `max (ignallSchrageLB t) (jobLengthLB t)`. -/
def taillardLB {m n : ℕ} (t : Fin m → Fin n → R) : R :=
  max (ignallSchrageLB t) (jobLengthLB t)

theorem taillardLB_def {m n : ℕ} (t : Fin m → Fin n → R) :
    taillardLB t = max (ignallSchrageLB t) (jobLengthLB t) := by rw [taillardLB]

@[simp] theorem taillardLB_eq {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) (t : Fin m → Fin n → R) :
    taillardLB t = max (ignallSchrageLB t) (jobLengthLB t) := taillardLB_def t

@[simp] theorem taillardLB_of_not_pos {m n : ℕ} (h : ¬ (0 < m ∧ 0 < n))
    (t : Fin m → Fin n → R) : taillardLB t = 0 := by
  rw [taillardLB_def, ignallSchrageLB_of_not_pos h, jobLengthLB_of_not_pos h, max_self]

theorem hellerMachineLB_map {S : Type*} [AddCommMonoid S] [LinearOrder S] (φ : R →+ S)
    (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) :
    hellerMachineLB (fun i j ↦ φ (t i j)) = φ (hellerMachineLB t) := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [hellerMachineLB_eq h.1 h.2, hellerMachineLB_eq h.1 h.2,
      Finset.apply_sup'_eq_sup'_comp _ (⇑φ) fun _ _ ↦ hφ.map_max]
    exact Finset.sup'_congr _ rfl fun i _ ↦ (map_sum φ _ _).symm
  · simp [h]

theorem ignallSchrageLB_map {S : Type*} [AddCommMonoid S] [LinearOrder S] (φ : R →+ S)
    (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) :
    ignallSchrageLB (fun i j ↦ φ (t i j)) = φ (ignallSchrageLB t) := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [ignallSchrageLB_eq h.1 h.2, ignallSchrageLB_eq h.1 h.2,
      Finset.apply_sup'_eq_sup'_comp _ (⇑φ) fun _ _ ↦ hφ.map_max]
    refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, map_add,
      Finset.apply_inf'_eq_inf'_comp (Finset.univ_nonempty_iff.mpr ⟨(⟨0, h.2⟩ : Fin n)⟩)
        (⇑φ) fun _ _ ↦ hφ.map_min]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (map_sum φ _ _).symm) ?_ <;>
      exact Finset.inf'_congr _ rfl fun j _ ↦ (map_sum φ _ _).symm
  · simp [h]

theorem jobLengthLB_map {S : Type*} [AddCommMonoid S] [LinearOrder S] (φ : R →+ S)
    (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) :
    jobLengthLB (fun i j ↦ φ (t i j)) = φ (jobLengthLB t) := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [jobLengthLB_eq h.1 h.2, jobLengthLB_eq h.1 h.2,
      Finset.apply_sup'_eq_sup'_comp _ (⇑φ) fun _ _ ↦ hφ.map_max]
    exact Finset.sup'_congr _ rfl fun j _ ↦ (map_sum φ _ _).symm
  · simp [h]

theorem mcmahonBurtonLB_map {S : Type*} [AddCommMonoid S] [LinearOrder S] (φ : R →+ S)
    (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) :
    mcmahonBurtonLB (fun i j ↦ φ (t i j)) = φ (mcmahonBurtonLB t) := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [mcmahonBurtonLB_eq h.1 h.2, mcmahonBurtonLB_eq h.1 h.2,
      Finset.apply_sup'_eq_sup'_comp _ (⇑φ) fun _ _ ↦ hφ.map_max]
    refine Finset.sup'_congr _ rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, map_add, map_sum, hφ.map_min]
  · simp [h]

omit [LinearOrder R] in
theorem hellerUB_map {S : Type*} [AddCommMonoid S] (φ : R →+ S) {m n : ℕ}
    (t : Fin m → Fin n → R) : hellerUB (fun i j ↦ φ (t i j)) = φ (hellerUB t) := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [hellerUB_eq h.1 h.2, hellerUB_eq h.1 h.2]; simp only [map_sum]
  · simp [h]

theorem taillardLB_map {S : Type*} [AddCommMonoid S] [LinearOrder S] (φ : R →+ S)
    (hφ : Monotone φ) {m n : ℕ} (t : Fin m → Fin n → R) :
    taillardLB (fun i j ↦ φ (t i j)) = φ (taillardLB t) := by
  rw [taillardLB_def, taillardLB_def, ignallSchrageLB_map φ hφ, jobLengthLB_map φ hφ, hφ.map_max]

end LinearBounds

section OrderedBounds

variable {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

theorem hellerMachineLB_mono {m n : ℕ} {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j) :
    hellerMachineLB t₁ ≤ hellerMachineLB t₂ := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [hellerMachineLB_eq h.1 h.2, hellerMachineLB_eq h.1 h.2]
    exact Finset.sup'_le _ _ fun i _ ↦ le_trans (Finset.sum_le_sum fun j _ ↦ ht i j)
      (Finset.le_sup' (f := fun i : Fin m ↦ ∑ j : Fin n, t₂ i j) (Finset.mem_univ i))
  · simp [h]

theorem hellerMachineLB_nonneg {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j) :
    0 ≤ hellerMachineLB t :=
  calc (0 : R) = hellerMachineLB (fun _ _ ↦ (0 : R)) :=
        (hellerMachineLB_map (0 : R →+ R) (fun _ _ _ ↦ le_rfl) t).symm
    _ ≤ hellerMachineLB t := hellerMachineLB_mono ht

theorem ignallSchrageLB_mono {m n : ℕ} {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j) :
    ignallSchrageLB t₁ ≤ ignallSchrageLB t₂ := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [ignallSchrageLB_eq h.1 h.2, ignallSchrageLB_eq h.1 h.2]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have h1 : (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
        fun j ↦ ∑ k ∈ Finset.Iio i, t₁ k j) ≤ Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩) fun j ↦ ∑ k ∈ Finset.Iio i, t₂ k j :=
      Finset.le_inf' _ _ fun j _ ↦ le_trans (Finset.inf'_le _ (Finset.mem_univ j))
        (Finset.sum_le_sum fun k _ ↦ ht k j)
    have h2 : (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
        fun j ↦ ∑ k ∈ Finset.Ioi i, t₁ k j) ≤ Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩) fun j ↦ ∑ k ∈ Finset.Ioi i, t₂ k j :=
      Finset.le_inf' _ _ fun j _ ↦ le_trans (Finset.inf'_le _ (Finset.mem_univ j))
        (Finset.sum_le_sum fun k _ ↦ ht k j)
    exact le_trans (add_le_add (add_le_add h1 (Finset.sum_le_sum fun j _ ↦ ht i j)) h2)
      (Finset.le_sup' (f := fun i : Fin m ↦
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
            fun j ↦ ∑ k ∈ Finset.Iio i, t₂ k j) + (∑ j, t₂ i j) +
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
            fun j ↦ ∑ k ∈ Finset.Ioi i, t₂ k j)) (Finset.mem_univ i))
  · simp [h]

theorem ignallSchrageLB_nonneg {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j) :
    0 ≤ ignallSchrageLB t :=
  calc (0 : R) = ignallSchrageLB (fun _ _ ↦ (0 : R)) :=
        (ignallSchrageLB_map (0 : R →+ R) (fun _ _ _ ↦ le_rfl) t).symm
    _ ≤ ignallSchrageLB t := ignallSchrageLB_mono ht

theorem jobLengthLB_mono {m n : ℕ} {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j) :
    jobLengthLB t₁ ≤ jobLengthLB t₂ := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [jobLengthLB_eq h.1 h.2, jobLengthLB_eq h.1 h.2]
    exact Finset.sup'_le _ _ fun j _ ↦ le_trans (Finset.sum_le_sum fun i _ ↦ ht i j)
      (Finset.le_sup' (f := fun j : Fin n ↦ ∑ i : Fin m, t₂ i j) (Finset.mem_univ j))
  · simp [h]

theorem jobLengthLB_nonneg {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j) :
    0 ≤ jobLengthLB t :=
  calc (0 : R) = jobLengthLB (fun _ _ ↦ (0 : R)) :=
        (jobLengthLB_map (0 : R →+ R) (fun _ _ _ ↦ le_rfl) t).symm
    _ ≤ jobLengthLB t := jobLengthLB_mono ht

theorem mcmahonBurtonLB_mono {m n : ℕ} {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j) :
    mcmahonBurtonLB t₁ ≤ mcmahonBurtonLB t₂ := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [mcmahonBurtonLB_eq h.1 h.2, mcmahonBurtonLB_eq h.1 h.2]
    refine Finset.sup'_le _ _ fun j _ ↦ le_trans (add_le_add
      (Finset.sum_le_sum fun i _ ↦ ht i j)
      (Finset.sum_le_sum fun k _ ↦ min_le_min (ht _ k) (ht _ k)))
      (Finset.le_sup' (f := fun j : Fin n ↦ (∑ i : Fin m, t₂ i j) + ∑ k ∈ Finset.univ.erase j,
        min (t₂ ⟨0, h.1⟩ k) (t₂ ⟨m - 1, Nat.sub_lt h.1 one_pos⟩ k)) (Finset.mem_univ j))
  · simp [h]

theorem mcmahonBurtonLB_nonneg {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j) :
    0 ≤ mcmahonBurtonLB t :=
  calc (0 : R) = mcmahonBurtonLB (fun _ _ ↦ (0 : R)) :=
        (mcmahonBurtonLB_map (0 : R →+ R) (fun _ _ _ ↦ le_rfl) t).symm
    _ ≤ mcmahonBurtonLB t := mcmahonBurtonLB_mono ht

theorem hellerUB_mono {m n : ℕ} {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j) :
    hellerUB t₁ ≤ hellerUB t₂ := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [hellerUB_eq h.1 h.2, hellerUB_eq h.1 h.2]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ht i j
  · simp [h]

theorem hellerUB_nonneg {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j) :
    0 ≤ hellerUB t :=
  calc (0 : R) = hellerUB (fun _ _ ↦ (0 : R)) := (hellerUB_map (0 : R →+ R) t).symm
    _ ≤ hellerUB t := hellerUB_mono ht

theorem taillardLB_mono {m n : ℕ} {t₁ t₂ : Fin m → Fin n → R} (ht : ∀ i j, t₁ i j ≤ t₂ i j) :
    taillardLB t₁ ≤ taillardLB t₂ := by
  rw [taillardLB_def, taillardLB_def]
  exact max_le_max (ignallSchrageLB_mono ht) (jobLengthLB_mono ht)

theorem taillardLB_nonneg {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j) :
    0 ≤ taillardLB t := by rw [taillardLB_def]; exact le_max_of_le_left (ignallSchrageLB_nonneg ht)

theorem hellerMachineLB_le_ignallSchrageLB {m n : ℕ} {t : Fin m → Fin n → R}
    (ht : ∀ i j, 0 ≤ t i j) : hellerMachineLB t ≤ ignallSchrageLB t := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [hellerMachineLB_eq h.1 h.2, ignallSchrageLB_eq h.1 h.2]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hb : 0 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
        fun j : Fin n ↦ ∑ k ∈ Finset.Iio i, t k j :=
      Finset.le_inf' _ _ fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ht k j
    have ha : 0 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
        fun j : Fin n ↦ ∑ k ∈ Finset.Ioi i, t k j :=
      Finset.le_inf' _ _ fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ht k j
    exact le_trans (le_trans (le_add_of_nonneg_left hb) (le_add_of_nonneg_right ha))
      (Finset.le_sup' (f := fun i : Fin m ↦
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
            fun j ↦ ∑ k ∈ Finset.Iio i, t k j) + (∑ j : Fin n, t i j) +
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩)
            fun j ↦ ∑ k ∈ Finset.Ioi i, t k j)) (Finset.mem_univ i))
  · simp [h]

theorem sum_row_le_ignallSchrageLB {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ a b, 0 ≤ t a b)
    (i : Fin m) : ∑ j : Fin n, t i j ≤ ignallSchrageLB t := by
  by_cases hn : 0 < n
  · have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    exact le_trans (by
      rw [hellerMachineLB_eq hm hn]
      exact Finset.le_sup' (f := fun i : Fin m ↦ ∑ j : Fin n, t i j) (Finset.mem_univ i))
      (hellerMachineLB_le_ignallSchrageLB ht)
  · obtain rfl : n = 0 := by omega
    simp

theorem jobLengthLB_le_mcmahonBurtonLB {m n : ℕ} {t : Fin m → Fin n → R}
    (ht : ∀ i j, 0 ≤ t i j) : jobLengthLB t ≤ mcmahonBurtonLB t := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [jobLengthLB_eq h.1 h.2, mcmahonBurtonLB_eq h.1 h.2]
    refine Finset.sup'_le _ _ fun j _ ↦ le_trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun k _ ↦ le_min (ht _ k) (ht _ k)))
      (Finset.le_sup' (f := fun j : Fin n ↦ (∑ i : Fin m, t i j) + ∑ k ∈ Finset.univ.erase j,
        min (t ⟨0, h.1⟩ k) (t ⟨m - 1, Nat.sub_lt h.1 one_pos⟩ k)) (Finset.mem_univ j))
  · simp [h]

theorem sum_col_le_mcmahonBurtonLB {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ a b, 0 ≤ t a b)
    (j : Fin n) : ∑ i : Fin m, t i j ≤ mcmahonBurtonLB t := by
  by_cases hm : 0 < m
  · have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    exact le_trans (by
      rw [jobLengthLB_eq hm hn]
      exact Finset.le_sup' (f := fun j : Fin n ↦ ∑ i : Fin m, t i j) (Finset.mem_univ j))
      (jobLengthLB_le_mcmahonBurtonLB ht)
  · obtain rfl : m = 0 := by omega
    simp

private lemma count_map_not (s : List Bool) (b : Bool) : (s.map (!·)).count b = s.count (!b) := by
  induction s with | nil => simp | cons a s ih => cases a <;> cases b <;> simp [ih]

private def transposePath {m n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    PaperLib.CylindricPartition.LatticePath (0, 0) ((n : ℤ) - 1, (m : ℤ) - 1) :=
  ⟨P.steps.map (!·), by
    have := P.count_false; have := P.count_true
    ext <;> simp [PaperLib.CylindricPartition.endPoint_def, count_map_not] <;> omega⟩

omit [LinearOrder R] [IsOrderedAddMonoid R] in
private theorem rdPathWeight_transpose {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : Fin m → Fin n → R)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1)) :
    rdPathWeight hn hm (fun j i ↦ t i j) (transposePath P) = rdPathWeight hm hn t P := by
  rw [rdPathWeight_def, rdPathWeight_def]
  refine Fintype.sum_equiv (finCongr (by omega : n + m - 1 = m + n - 1)) _ _ fun k ↦ ?_
  have hv : (transposePath P).vertex k.1 = ((P.vertex k.1).2, (P.vertex k.1).1) := by
    simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, transposePath, ← List.map_take,
      PaperLib.CylindricPartition.endPoint_def, count_map_not]; simp
  let k' : Fin (m + n - 1) := finCongr (by omega) k
  have hk' : k' = finCongr (by omega) k := rfl
  have hkval : k'.1 = k.1 := rfl
  have h1 := rdPathCells_fst_coe hn hm (transposePath P) k
  have h2 := rdPathCells_snd_coe hn hm (transposePath P) k
  have h3 := rdPathCells_fst_coe hm hn P k'
  have h4 := rdPathCells_snd_coe hm hn P k'
  rw [hv] at h1 h2; rw [hkval] at h3 h4; rw [← hk']
  exact congrArg₂ t (Fin.ext (by omega)) (Fin.ext (by omega))

private def machineCrossRDPath {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) (i : Fin m) :
    PaperLib.CylindricPartition.LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) - 1) :=
  ⟨List.replicate i.1 false ++ List.replicate (n - 1) true ++
      List.replicate (m - 1 - i.1) false, by
    ext <;> simp [PaperLib.CylindricPartition.endPoint_def, List.count_replicate] <;> omega⟩

omit [LinearOrder R] [IsOrderedAddMonoid R] in
private theorem rdPathWeight_machineCrossRDPath {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : Fin m → Fin n → R) (i : Fin m) :
    rdPathWeight hm hn u (machineCrossRDPath hm hn i) =
      (∑ k ∈ Finset.Iio i, u k ⟨0, hn⟩) + (∑ j : Fin n, u i j) +
        (∑ k ∈ Finset.Ioi i, u k ⟨n - 1, Nat.sub_lt hn one_pos⟩) := by
  let P := machineCrossRDPath hm hn i
  let f : ℕ → R := fun k ↦ if h : k < m + n - 1 then
    u (rdPathCells hm hn P ⟨k, h⟩).1 (rdPathCells hm hn P ⟨k, h⟩).2 else 0
  have h1 : ∀ k ≤ i.1, P.vertex k = ((k : ℤ), 0) := fun k hk ↦ by
    simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, P, machineCrossRDPath,
      List.append_assoc,
      List.take_append_of_le_length (by simp; omega : k ≤ (List.replicate i.1 false).length),
      List.take_replicate, Nat.min_eq_left hk]
    ext <;> simp [PaperLib.CylindricPartition.endPoint_def, List.count_replicate]
  have h2 : ∀ j ≤ n - 1, P.vertex (i.1 + j) = ((i.1 : ℤ), (j : ℤ)) := fun j hj ↦ by
    simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, P, machineCrossRDPath,
      List.append_assoc]
    rw [List.take_append, List.take_of_length_le (by simp), List.length_replicate,
      Nat.add_sub_cancel_left, List.take_append_of_le_length (by simp; omega :
        j ≤ (List.replicate (n - 1) true).length), List.take_replicate, Nat.min_eq_left hj,
      PaperLib.CylindricPartition.endPoint_append]
    ext <;> simp [PaperLib.CylindricPartition.endPoint_def, List.count_replicate]
  have h3 : ∀ d ≤ m - 1 - i.1,
      P.vertex (i.1 + (n - 1) + d) = (((i.1 + d : ℕ) : ℤ), ((n - 1 : ℕ) : ℤ)) := fun d hd ↦ by
    simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, P, machineCrossRDPath]
    rw [List.take_append, List.take_of_length_le (by simp), List.length_append,
      List.length_replicate, List.length_replicate, Nat.add_sub_cancel_left, List.take_replicate,
      Nat.min_eq_left hd, PaperLib.CylindricPartition.endPoint_append,
        PaperLib.CylindricPartition.endPoint_append]
    ext <;> simp [PaperLib.CylindricPartition.endPoint_def, List.count_replicate]
  have hcast : rdPathWeight hm hn u P = ∑ k : Fin (i.1 + (n + (m - 1 - i.1))), f k.1 := by
    rw [rdPathWeight_def]
    exact Fintype.sum_equiv (finCongr (by omega : m + n - 1 = i.1 + (n + (m - 1 - i.1)))) _ _
      fun k ↦ by simp [f, k.isLt]
  rw [hcast, Fin.sum_univ_add, Fin.sum_univ_add, ← add_assoc]
  have hf_at : ∀ k (hk : k < m + n - 1) (a : Fin m) (b : Fin n),
      P.vertex k = ((a.1 : ℤ), (b.1 : ℤ)) → f k = u a b := fun k hk a b hv ↦ by
    have hfst := rdPathCells_fst_coe hm hn P ⟨k, hk⟩
    have hsnd := rdPathCells_snd_coe hm hn P ⟨k, hk⟩
    rw [hv] at hfst hsnd; simp only [f, hk, ↓reduceDIte]
    exact congrArg₂ u (Fin.ext (by omega)) (Fin.ext (by omega))
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [← sum_fin_eq_sum_Iio i (fun k ↦ u k ⟨0, hn⟩)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Fin.val_castAdd]
      exact hf_at k.1 (by omega) ⟨k.1, by omega⟩ ⟨0, hn⟩ (h1 k.1 (le_of_lt k.isLt))
  · exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Fin.val_natAdd, Fin.val_castAdd]
      exact hf_at (i.1 + j.1) (by omega) i j (h2 j.1 (by omega))
  · rw [← sum_fin_eq_sum_Ioi i (fun k ↦ u k ⟨n - 1, Nat.sub_lt hn one_pos⟩)]
    exact Finset.sum_congr rfl fun d _ ↦ by
      simp only [Fin.val_natAdd]
      refine hf_at (i.1 + (n + d.1)) (by omega) ⟨i.1 + 1 + d.1, by omega⟩
        ⟨n - 1, Nat.sub_lt hn one_pos⟩ ?_
      have hv := h3 (d.1 + 1) (by omega)
      rw [show i.1 + (n + d.1) = i.1 + (n - 1) + (d.1 + 1) by omega, hv]
      exact Prod.ext (by dsimp; omega) rfl

theorem ignallSchrageLB_le_flowshopMakespan {m n : ℕ} (t : Fin m → Fin n → R)
    (π : Equiv.Perm (Fin n)) : ignallSchrageLB t ≤ flowshopMakespan t π := by
  by_cases h : 0 < m ∧ 0 < n
  · obtain ⟨hm, hn⟩ := h
    rw [ignallSchrageLB_eq hm hn, flowshopMakespan_eq_criticalPathWeight hm hn t π]
    refine Finset.sup'_le _ _ fun i _ ↦ le_trans ?_
      (le_criticalPathWeight hm hn _ (machineCrossRDPath hm hn i))
    rw [rdPathWeight_machineCrossRDPath hm hn (fun r c ↦ t r (π c)) i, Equiv.sum_comp π (t i)]
    exact add_le_add (add_le_add (Finset.inf'_le _ (Finset.mem_univ (π ⟨0, hn⟩))) le_rfl)
      (Finset.inf'_le _ (Finset.mem_univ (π ⟨n - 1, Nat.sub_lt hn one_pos⟩)))
  · simp [h]

theorem ignallSchrageLB_le_flowshopOptMakespan {m n : ℕ} (t : Fin m → Fin n → R) :
    ignallSchrageLB t ≤ flowshopOptMakespan t :=
  le_flowshopOptMakespan_iff.mpr fun π ↦ ignallSchrageLB_le_flowshopMakespan t π

theorem mcmahonBurtonLB_le_flowshopMakespan {m n : ℕ} (t : Fin m → Fin n → R)
    (π : Equiv.Perm (Fin n)) : mcmahonBurtonLB t ≤ flowshopMakespan t π := by
  by_cases h : 0 < m ∧ 0 < n
  · obtain ⟨hm, hn⟩ := h
    rw [mcmahonBurtonLB_eq hm hn, flowshopMakespan_eq_criticalPathWeight hm hn t π]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    let p : Fin n := π.symm j
    let f : Fin n → R := fun k ↦ min (t ⟨0, hm⟩ k) (t ⟨m - 1, Nat.sub_lt hm one_pos⟩ k)
    have hsplit : (∑ c ∈ Finset.Iio p, f (π c)) + (∑ c ∈ Finset.Ioi p, f (π c)) =
        ∑ k ∈ Finset.univ.erase j, f k := by
      have hdisj : Disjoint (Finset.Iio p) (Finset.Ioi p) := Finset.disjoint_left.mpr fun c h1 h2 ↦
        absurd (lt_trans (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)) (lt_irrefl c)
      have hunion : Finset.Iio p ∪ Finset.Ioi p = Finset.univ.erase p := by
        ext c; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
          Finset.mem_univ, and_true, Fin.lt_def]; omega
      rw [← Finset.sum_union hdisj, hunion]
      exact Finset.sum_bij (fun c _ ↦ π c)
        (fun c hc ↦ Finset.mem_erase.mpr ⟨fun hcj ↦ (Finset.mem_erase.mp hc).1
          (π.injective (hcj.trans (π.apply_symm_apply j).symm)), Finset.mem_univ _⟩)
        (fun _ _ _ _ hab ↦ π.injective hab)
        (fun k hk ↦ ⟨π.symm k, Finset.mem_erase.mpr
          ⟨fun hkp ↦ (Finset.mem_erase.mp hk).1 (π.symm.injective hkp), Finset.mem_univ _⟩,
          π.apply_symm_apply k⟩)
        fun _ _ ↦ rfl
    let Q := transposePath (machineCrossRDPath hn hm p)
    have hwt : rdPathWeight hm hn (fun r c ↦ t r (π c)) Q =
        (∑ c ∈ Finset.Iio p, t ⟨0, hm⟩ (π c)) + (∑ i : Fin m, t i j) +
          (∑ c ∈ Finset.Ioi p, t ⟨m - 1, Nat.sub_lt hm one_pos⟩ (π c)) := by
      rw [show Q = transposePath (machineCrossRDPath hn hm p) from rfl,
        rdPathWeight_transpose hn hm (fun c r ↦ t r (π c)) (machineCrossRDPath hn hm p),
        rdPathWeight_machineCrossRDPath hn hm (fun c r ↦ t r (π c)) p,
        show π p = j from π.apply_symm_apply j]
    refine le_trans ?_ (le_criticalPathWeight hm hn _ Q)
    rw [hwt, ← hsplit]
    calc (∑ i : Fin m, t i j) + ((∑ c ∈ Finset.Iio p, f (π c)) + (∑ c ∈ Finset.Ioi p, f (π c))) =
          (∑ c ∈ Finset.Iio p, f (π c)) + (∑ i : Fin m, t i j) +
            (∑ c ∈ Finset.Ioi p, f (π c)) := by ac_rfl
      _ ≤ (∑ c ∈ Finset.Iio p, t ⟨0, hm⟩ (π c)) + (∑ i : Fin m, t i j) +
            (∑ c ∈ Finset.Ioi p, t ⟨m - 1, Nat.sub_lt hm one_pos⟩ (π c)) :=
          add_le_add (add_le_add (Finset.sum_le_sum fun c _ ↦ min_le_left _ _) le_rfl)
            (Finset.sum_le_sum fun c _ ↦ min_le_right _ _)
  · simp [h]

theorem mcmahonBurtonLB_le_flowshopOptMakespan {m n : ℕ} (t : Fin m → Fin n → R) :
    mcmahonBurtonLB t ≤ flowshopOptMakespan t :=
  le_flowshopOptMakespan_iff.mpr fun π ↦ mcmahonBurtonLB_le_flowshopMakespan t π

theorem jobLengthLB_le_flowshopOptMakespan {m n : ℕ} {t : Fin m → Fin n → R}
    (ht : ∀ i j, 0 ≤ t i j) : jobLengthLB t ≤ flowshopOptMakespan t :=
  le_trans (jobLengthLB_le_mcmahonBurtonLB ht) (mcmahonBurtonLB_le_flowshopOptMakespan t)

theorem taillardLB_le_flowshopOptMakespan {m n : ℕ} {t : Fin m → Fin n → R}
    (ht : ∀ i j, 0 ≤ t i j) : taillardLB t ≤ flowshopOptMakespan t :=
  max_le (ignallSchrageLB_le_flowshopOptMakespan t) (jobLengthLB_le_flowshopOptMakespan ht)

theorem flowshopMakespan_le_hellerUB {m n : ℕ} {t : Fin m → Fin n → R} (ht : ∀ i j, 0 ≤ t i j)
    (π : Equiv.Perm (Fin n)) : flowshopMakespan t π ≤ hellerUB t := by
  by_cases h : 0 < m ∧ 0 < n
  · rw [flowshopMakespan_eq_criticalPathWeight h.1 h.2 t π, hellerUB_eq h.1 h.2,
      criticalPathWeight_le_iff h.1 h.2]; intro P
    calc rdPathWeight h.1 h.2 (fun i j ↦ t i (π j)) P ≤ ∑ i : Fin m, ∑ j : Fin n, t i (π j) :=
          rdPathWeight_le_sum h.1 h.2 (fun i j ↦ ht i (π j)) P
      _ = ∑ i : Fin m, ∑ j : Fin n, t i j :=
          Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp π (t i)
  · simp [h]

theorem flowshopOptMakespan_le_hellerUB {m n : ℕ} {t : Fin m → Fin n → R}
    (ht : ∀ i j, 0 ≤ t i j) : flowshopOptMakespan t ≤ hellerUB t :=
  le_trans (flowshopOptMakespan_le t 1) (flowshopMakespan_le_hellerUB ht 1)

end OrderedBounds

end Bounds

/-! ### 4. Taillard's Conjecture (1993) -/

section Taillard

open MeasureTheory Filter
open scoped Topology ENNReal

/-- Top-left `m × n` submatrix from an infinite processing-time array `ω : ℕ × ℕ → R`. -/
def flowshopSubmatrix {R : Type*} (ω : ℕ × ℕ → R) (m n : ℕ) : Fin m → Fin n → R :=
  fun i j ↦ ω (i.1, j.1)

@[simp, grind =] theorem flowshopSubmatrix_apply {R : Type*} (ω : ℕ × ℕ → R) (m n : ℕ)
    (i : Fin m) (j : Fin n) : flowshopSubmatrix ω m n i j = ω (i.1, j.1) := by
  rw [flowshopSubmatrix]

/-- **Taillard's Conjecture (1993)** for `m` machines and processing-time law `μ : Measure ℝ`:
under `Measure.infinitePi (fun _ : ℕ × ℕ ↦ μ)`, the probability that the `m × n` optimal makespan
equals Taillard's lower bound converges to `1` as `n → ∞`. -/
def TaillardConjecture (m : ℕ) (μ : Measure ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)
    {ω | flowshopOptMakespan (flowshopSubmatrix ω m n) = taillardLB (flowshopSubmatrix ω m n)})
    atTop (𝓝 1)

theorem taillardConjecture_def (m : ℕ) (μ : Measure ℝ) : TaillardConjecture m μ =
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)
      {ω | flowshopOptMakespan (flowshopSubmatrix ω m n) = taillardLB (flowshopSubmatrix ω m n)})
      atTop (𝓝 1) := by rw [TaillardConjecture]

@[simp, grind =] theorem taillardConjecture_iff (m : ℕ) (μ : Measure ℝ) :
    TaillardConjecture m μ ↔ Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)
      {ω | flowshopOptMakespan (flowshopSubmatrix ω m n) = taillardLB (flowshopSubmatrix ω m n)})
      atTop (𝓝 1) := by rw [taillardConjecture_def]

private theorem flowshopMakespan_one_eq_sum {n : ℕ} (hn : 0 < n) (t : Fin 1 → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) : flowshopMakespan t π = ∑ j : Fin n, t 0 j := by
  have aux : ∀ k (hk : k < n),
      flowshopCompletion (fun i j ↦ t i (π j)) ⟨0, Nat.one_pos⟩ ⟨k, hk⟩ =
        ∑ j ∈ Finset.Iic ⟨k, hk⟩, t 0 (π j) := by
    intro k; induction k with
    | zero => intro hk; rw [flowshopCompletion_zero_zero _ Nat.one_pos hk]
              have hiic : Finset.Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} := by
                ext j; simp [Fin.ext_iff, Fin.le_def]
              rw [hiic, Finset.sum_singleton]; rfl
    | succ k ih => intro hk; have hk' : k < n := Nat.lt_of_succ_lt hk
                   rw [flowshopCompletion_zero_succ _ Nat.one_pos hk, ih hk']
                   have hiic : Finset.Iic (⟨k + 1, hk⟩ : Fin n) =
                       insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, hk'⟩) := by
                     ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
                     omega
                   rw [hiic, Finset.sum_insert (by simp [Fin.le_def])]; rfl
  rw [flowshopMakespan_eq Nat.one_pos hn]
  have huniv : Finset.Iic (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n) = Finset.univ := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega
  simpa [huniv, Equiv.sum_comp π (t 0)] using aux (n - 1) (Nat.sub_lt hn one_pos)

private theorem flowshopOptMakespan_one_eq_taillardLB {n : ℕ} {t : Fin 1 → Fin n → ℝ}
    (ht : ∀ i j, 0 ≤ t i j) : flowshopOptMakespan t = taillardLB t := by
  by_cases hn : 0 < n
  · refine le_antisymm ?_ (taillardLB_le_flowshopOptMakespan ht)
    have hopt : flowshopOptMakespan t = ∑ j : Fin n, t 0 j := by
      rw [flowshopOptMakespan_def, Finset.inf'_congr Finset.univ_nonempty rfl
        fun π _ ↦ flowshopMakespan_one_eq_sum hn t π, Finset.inf'_const]
    have his : ignallSchrageLB t = ∑ j : Fin n, t 0 j := by
      rw [ignallSchrageLB_eq Nat.one_pos hn]
      have hsup : ∀ i ∈ (Finset.univ : Finset (Fin 1)),
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
              fun j : Fin n ↦ ∑ k ∈ Finset.Iio i, t k j) + (∑ j : Fin n, t i j) +
            (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
              fun j : Fin n ↦ ∑ k ∈ Finset.Ioi i, t k j) = ∑ j : Fin n, t 0 j := fun i _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have h1 : Finset.Iio (0 : Fin 1) = ∅ := by ext x; fin_cases x; simp
        simp [h1]
      rw [Finset.sup'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.one_pos⟩⟩) rfl hsup,
        Finset.sup'_const]
    rw [hopt]; exact le_trans (by rw [his]) (le_max_left _ _)
  · obtain rfl : n = 0 := by omega
    simp [flowshopOptMakespan_def, Finset.inf'_const]

theorem taillardConjecture_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    TaillardConjecture 0 μ := by
  rw [taillardConjecture_iff]
  have huniv : ∀ n : ℕ, {ω : ℕ × ℕ → ℝ | flowshopOptMakespan (flowshopSubmatrix ω 0 n) =
      taillardLB (flowshopSubmatrix ω 0 n)} = Set.univ := fun n ↦ by
    ext ω; simp [flowshopOptMakespan_def, Finset.inf'_const]
  simp_rw [huniv, measure_univ]; exact tendsto_const_nhds

theorem taillardConjecture_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    TaillardConjecture 1 μ := by
  rw [taillardConjecture_iff]
  have hcoord : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ μ), 0 ≤ ω p := fun p ↦ by
    rw [ae_iff]
    have hpre : {ω : ℕ × ℕ → ℝ | ¬ (0 ≤ ω p)} = (fun ω ↦ ω p) ⁻¹' Set.Iio 0 := by
      ext ω; simp [Set.mem_Iio]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply p) measurableSet_Iio,
      Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ μ) p]
    simpa [ae_iff, Set.Iio] using hμ
  have hmeas : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)
      {ω | flowshopOptMakespan (flowshopSubmatrix ω 1 n) =
        taillardLB (flowshopSubmatrix ω 1 n)} = 1 := fun n ↦ by
    let P := Measure.infinitePi fun _ : ℕ × ℕ ↦ μ
    let S : Set (ℕ × ℕ → ℝ) := {ω | flowshopOptMakespan (flowshopSubmatrix ω 1 n) =
      taillardLB (flowshopSubmatrix ω 1 n)}
    have hae : ∀ᵐ ω ∂P, ω ∈ S := by
      filter_upwards [ae_all_iff.mpr fun j : Fin n ↦ hcoord (0, j.1)] with ω hω
      refine flowshopOptMakespan_one_eq_taillardLB fun i j ↦ ?_
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simpa [flowshopSubmatrix_apply] using hω j
    have hc : P Sᶜ = 0 := ae_iff.mp hae
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
      _ = P S := by rw [hc, add_zero]
  simp_rw [hmeas]; exact tendsto_const_nhds

theorem taillardConjecture_dirac (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    TaillardConjecture m (Measure.dirac c) := by
  rw [taillardConjecture_iff, Measure.infinitePi_dirac]
  have hconst : ∀ n : ℕ, flowshopOptMakespan (flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n) =
      taillardLB (flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n) := fun n ↦ by
    by_cases h : 0 < m ∧ 0 < n
    · obtain ⟨hm, hn⟩ := h
      refine le_antisymm ?_ (taillardLB_le_flowshopOptMakespan fun _ _ ↦ hc)
      have hopt : flowshopOptMakespan (flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n) =
          ((m + n - 1 : ℕ) : ℝ) * c := by
        rw [flowshopOptMakespan_eq_min_criticalPathWeight hm hn]
        have hcrit : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), criticalPathWeight hm hn
            (fun i j ↦ flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n i (π j)) =
            ((m + n - 1 : ℕ) : ℝ) * c := fun π _ ↦ by
          have hwt : ∀ P : PaperLib.CylindricPartition.LatticePath (0, 0) ((m : ℤ) - 1, (n : ℤ) -
            1),
              rdPathWeight hm hn (fun i j ↦ flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n i (π j)) P =
              ((m + n - 1 : ℕ) : ℝ) * c := fun P ↦ by
            simp [rdPathWeight_def, Finset.sum_const, nsmul_eq_mul]
          rw [criticalPathWeight_def, Finset.sup'_congr
            (Finset.univ_nonempty_iff.mpr ⟨cornerRDPath hm hn⟩) rfl fun P _ ↦ hwt P,
            Finset.sup'_const]
        rw [Finset.inf'_congr Finset.univ_nonempty rfl hcrit, Finset.inf'_const]
      have his : ignallSchrageLB (flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n) =
          ((m + n - 1 : ℕ) : ℝ) * c := by
        rw [ignallSchrageLB_eq hm hn]
        have hitem : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j : Fin n ↦
              ∑ k ∈ Finset.Iio i, flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n k j) +
            (∑ j : Fin n, flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n i j) +
            (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j : Fin n ↦
              ∑ k ∈ Finset.Ioi i, flowshopSubmatrix (fun _ : ℕ × ℕ ↦ c) m n k j) =
            ((m + n - 1 : ℕ) : ℝ) * c := fun i _ ↦ by
          simp only [flowshopSubmatrix_apply, Finset.sum_const, Fin.card_Iio, Fin.card_Ioi,
            Finset.card_fin, nsmul_eq_mul, Finset.inf'_const]
          rw [← add_mul, ← add_mul, show (i.1 : ℝ) + (n : ℝ) + ((m - 1 - i.1 : ℕ) : ℝ) =
            ((m + n - 1 : ℕ) : ℝ) by
            exact_mod_cast (by omega : i.1 + n + (m - 1 - i.1) = m + n - 1)]
        rw [Finset.sup'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) rfl hitem,
          Finset.sup'_const]
      rw [hopt]; exact le_trans (by rw [his]) (le_max_left _ _)
    · simp [flowshopOptMakespan_def, h, Finset.inf'_const]
  have hmeas : ∀ n : ℕ, Measure.dirac (fun _ : ℕ × ℕ ↦ c)
      {ω | flowshopOptMakespan (flowshopSubmatrix ω m n) =
        taillardLB (flowshopSubmatrix ω m n)} = 1 := fun n ↦ Measure.dirac_apply_of_mem (hconst n)
  simp_rw [hmeas]; exact tendsto_const_nhds

theorem not_taillardConjecture_two_dirac_neg_one : ¬ TaillardConjecture 2 (Measure.dirac (-1)) := by
  rw [taillardConjecture_iff, Measure.infinitePi_dirac]
  let ω₀ : ℕ × ℕ → ℝ := fun _ ↦ -1
  have hneq : ∀ n : ℕ, 2 ≤ n →
      flowshopOptMakespan (flowshopSubmatrix ω₀ 2 n) ≠ taillardLB (flowshopSubmatrix ω₀ 2 n) := by
    intro n hn
    have hopt : flowshopOptMakespan (flowshopSubmatrix ω₀ 2 n) = -((2 + n - 1 : ℕ) : ℝ) := by
      rw [flowshopOptMakespan_eq_min_criticalPathWeight (by decide) (by omega)]
      have hcrit : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          criticalPathWeight (by decide : 0 < 2) (by omega : 0 < n)
            (fun i j ↦ flowshopSubmatrix ω₀ 2 n i (π j)) = -((2 + n - 1 : ℕ) : ℝ) := fun π _ ↦ by
        have hwt : ∀ P : PaperLib.CylindricPartition.LatticePath (0, 0) ((2 : ℤ) - 1, (n : ℤ) - 1),
            rdPathWeight (by decide : 0 < 2) (by omega : 0 < n)
              (fun i j ↦ flowshopSubmatrix ω₀ 2 n i (π j)) P = -((2 + n - 1 : ℕ) : ℝ) := fun P ↦ by
          simp [rdPathWeight_def, ω₀, Finset.sum_const, nsmul_eq_mul]
        rw [criticalPathWeight_def, Finset.sup'_congr
          (Finset.univ_nonempty_iff.mpr ⟨cornerRDPath (by decide) (by omega)⟩) rfl fun P _ ↦ hwt P,
          Finset.sup'_const]
      rw [Finset.inf'_congr Finset.univ_nonempty rfl hcrit, Finset.inf'_const]
    have hjob : jobLengthLB (flowshopSubmatrix ω₀ 2 n) = -2 := by
      rw [jobLengthLB_eq (by decide) (by omega)]
      have hc : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          ∑ i : Fin 2, flowshopSubmatrix ω₀ 2 n i j = -2 := fun j _ ↦ by simp [ω₀]
      rw [Finset.sup'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) rfl hc,
        Finset.sup'_const]
    have hlt : -((2 + n - 1 : ℕ) : ℝ) < -2 := by
      have : (2 : ℝ) < ((2 + n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < 2 + n - 1)
      linarith
    rw [hopt]
    exact ne_of_lt (lt_of_lt_of_le hlt (le_trans (le_of_eq hjob.symm) (le_max_right _ _)))
  have hs_mble : MeasurableSet ({ω₀} : Set (ℕ × ℕ → ℝ)) := by
    rw [← Set.univ_pi_singleton]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hev : ∀ n : ℕ, 2 ≤ n → Measure.dirac ω₀ {ω | flowshopOptMakespan (flowshopSubmatrix ω 2 n) =
      taillardLB (flowshopSubmatrix ω 2 n)} = 0 := fun n hn ↦ by
    rw [← nonpos_iff_eq_zero]
    calc Measure.dirac ω₀ {ω | flowshopOptMakespan (flowshopSubmatrix ω 2 n) =
            taillardLB (flowshopSubmatrix ω 2 n)}
        ≤ Measure.dirac ω₀ {ω₀}ᶜ := measure_mono (Set.subset_compl_singleton_iff.mpr (hneq n hn))
      _ = 0 := by simp [Measure.dirac_apply' _ hs_mble.compl]
  intro htend
  exact absurd (tendsto_nhds_unique htend
    (tendsto_atTop_of_eventually_const (i₀ := 2) hev)) one_ne_zero

end Taillard

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `2 × 3` natural-number processing-time matrix separating all classical bounds. -/
def fin23Witness : Fin 2 → Fin 3 → ℕ
  | 0, 0 => 2 | 0, 1 => 4 | 0, 2 => 4
  | 1, 0 => 3 | 1, 1 => 5 | 1, 2 => 5

private lemma fin23_cell_eq (a : Fin 2) (b : Fin 3)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((2 : ℤ) - 1, (3 : ℤ) - 1)) (k : Fin 4)
    (hv : P.vertex k.1 = ((a.1 : ℤ), (b.1 : ℤ))) :
    rdPathCells (by decide : 0 < 2) (by decide : 0 < 3) P k = (a, b) := by
  have h1 := rdPathCells_fst_coe (by decide : 0 < 2) (by decide : 0 < 3) P k
  have h2 := rdPathCells_snd_coe (by decide : 0 < 2) (by decide : 0 < 3) P k
  rw [hv] at h1 h2; dsimp only at h1 h2
  exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))

theorem fin23Witness_separation :
    flowshopMakespan fin23Witness 1 =
        criticalPathWeight (by decide : 0 < 2) (by decide : 0 < 3)
          (fun i j ↦ fin23Witness i ((1 : Equiv.Perm (Fin 3)) j)) ∧
      hellerMachineLB fin23Witness < ignallSchrageLB fin23Witness ∧
      ignallSchrageLB fin23Witness ≤ flowshopOptMakespan fin23Witness ∧
      flowshopOptMakespan fin23Witness < hellerUB fin23Witness ∧
      jobLengthLB fin23Witness < mcmahonBurtonLB fin23Witness := by
  have hm : 0 < 2 := by decide
  have hn : 0 < 3 := by decide
  have hcrit : flowshopMakespan fin23Witness 1 =
      criticalPathWeight hm hn (fun i j ↦ fin23Witness i ((1 : Equiv.Perm (Fin 3)) j)) :=
    flowshopMakespan_eq_criticalPathWeight hm hn fin23Witness 1
  have hhelLB : hellerMachineLB fin23Witness = 13 := by
    rw [hellerMachineLB_eq (by decide) (by decide)]; decide
  have hisLB : ignallSchrageLB fin23Witness = 15 := by
    rw [ignallSchrageLB_eq (by decide) (by decide)]; decide
  have hjobLB : jobLengthLB fin23Witness = 9 := by
    rw [jobLengthLB_eq (by decide) (by decide)]; decide
  have hmbLB : mcmahonBurtonLB fin23Witness = 15 := by
    rw [mcmahonBurtonLB_eq (by decide) (by decide)]; decide
  have hhelUB : hellerUB fin23Witness = 23 := by
    rw [hellerUB_eq (by decide) (by decide)]; decide
  have hmk1 : flowshopMakespan fin23Witness 1 = 16 := by
    rw [flowshopMakespan_eq hm hn, flowshopCompletion_def]; simp [fin23Witness]
  have h04 : ∀ j : Fin 3, j ≠ 0 → fin23Witness 0 j = 4 := by decide
  have h15 : ∀ j : Fin 3, j ≠ 0 → fin23Witness 1 j = 5 := by decide
  have hopt_ge : 16 ≤ flowshopOptMakespan fin23Witness := by
    rw [le_flowshopOptMakespan_iff]; intro π
    rw [flowshopMakespan_eq_criticalPathWeight hm hn fin23Witness π]
    by_cases h0 : π 0 = 0
    · let P : PaperLib.CylindricPartition.LatticePath (0, 0) ((2 : ℤ) - 1, (3 : ℤ) - 1) :=
        ⟨[true, false, true], by decide⟩
      have h1 : π 1 ≠ 0 := fun h ↦ absurd (π.injective (h.trans h0.symm)) (by decide)
      have h2 : π 2 ≠ 0 := fun h ↦ absurd (π.injective (h.trans h0.symm)) (by decide)
      have hwt : rdPathWeight hm hn (fun i j ↦ fin23Witness i (π j)) P = 16 := by
        rw [rdPathWeight_def, Fin.sum_univ_four,
          fin23_cell_eq 0 0 P 0 (by decide), fin23_cell_eq 0 1 P 1 (by decide),
          fin23_cell_eq 1 1 P 2 (by decide), fin23_cell_eq 1 2 P 3 (by decide)]
        dsimp only; rw [h0, h04 _ h1, h15 _ h1, h15 _ h2]; decide
      exact hwt ▸ le_criticalPathWeight hm hn (fun i j ↦ fin23Witness i (π j)) P
    · let P : PaperLib.CylindricPartition.LatticePath (0, 0) ((2 : ℤ) - 1, (3 : ℤ) - 1) :=
        ⟨[false, true, true], by decide⟩
      have hrow1 : (∑ j : Fin 3, fin23Witness 1 (π j)) = 13 := by
        rw [Equiv.sum_comp π (fin23Witness 1)]; decide
      have hwt : rdPathWeight hm hn (fun i j ↦ fin23Witness i (π j)) P = 17 := by
        rw [rdPathWeight_def, Fin.sum_univ_four,
          fin23_cell_eq 0 0 P 0 (by decide), fin23_cell_eq 1 0 P 1 (by decide),
          fin23_cell_eq 1 1 P 2 (by decide), fin23_cell_eq 1 2 P 3 (by decide)]
        dsimp only
        have hsum : fin23Witness 1 (π 0) + fin23Witness 1 (π 1) + fin23Witness 1 (π 2) = 13 := by
          simpa [Fin.sum_univ_three, add_assoc] using hrow1
        rw [h04 _ h0, add_assoc (4 : ℕ), add_assoc (4 : ℕ), hsum]
      exact le_trans (by decide : 16 ≤ 17)
        (hwt ▸ le_criticalPathWeight hm hn (fun i j ↦ fin23Witness i (π j)) P)
  have hopt : flowshopOptMakespan fin23Witness = 16 :=
    le_antisymm (le_trans (flowshopOptMakespan_le fin23Witness 1) (le_of_eq hmk1)) hopt_ge
  refine ⟨hcrit, ?_, ?_, ?_, ?_⟩ <;> omega

end Witness

end Scheduling
