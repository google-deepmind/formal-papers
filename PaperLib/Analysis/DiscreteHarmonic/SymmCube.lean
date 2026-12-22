module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Discrete Symmetric Cubes, Dyadic Intervals, Weights, and Weighted `ℓ^p` Spaces

Foundational discrete harmonic analysis infrastructure on `ℤ` and `ℤ^d`, covering symmetric
discrete intervals and cubes, canonical dyadic intervals and their one- and two-sided dilations,
positive discrete weights with their associated weighted counting measures, discrete weighted
`ℓ^p_ω(ℤ)` spaces, finite weighted Hölder inequalities, and the discrete weighted layer-cake
formula.

## Main declarations

* `MeasureTheory.discreteSymmInterval`, `MeasureTheory.discreteSymmCube`: symmetric discrete
  intervals `S_{m,N} = [m - N, m + N] ∩ ℤ` and `d`-dimensional cubes `S_{m,N} ⊂ ℤ^d`, with
  cardinality, monotonicity, doubling containment, dilation ratio bounds, and 1D equivalence.
* `MeasureTheory.discreteDyadicInterval`, `MeasureTheory.discreteDyadicIndex`,
  `MeasureTheory.discreteDyadicParentIndex`: canonical discrete dyadic intervals
  `I_{N,j} = {(j - 1) 2^N + 1, ..., j 2^N}` with index characterization, child decomposition,
  parent inclusion, and nested-or-disjoint dyadic grid property.
* `MeasureTheory.discreteDyadicLeftDilate`, `MeasureTheory.discreteDyadicRightDilate`,
  `MeasureTheory.discreteDyadicSymmDilate`: one-sided and symmetric integer dilations of dyadic
  intervals, with inclusions, cardinalities, and parent identification.
* `MeasureTheory.IsDiscreteInterval`, `MeasureTheory.IsNatDiscreteInterval`: finite nonempty
  discrete interval predicates on `ℤ` and `ℕ`, with non-vacuity and non-tautology witnesses.
* `MeasureTheory.IsDiscreteWeight`, `MeasureTheory.IsNatDiscreteWeight`,
  `MeasureTheory.discreteWeightSum`, `MeasureTheory.natDiscreteWeightSum`,
  `MeasureTheory.discreteWeightMeasure`: strictly positive discrete weights, finite weight sums,
  and the canonical `σ`-finite weighted counting measure on `ℤ`.
* `MeasureTheory.discreteWeightedLpENorm`, `MeasureTheory.discreteWeightedLpNorm`,
  `MeasureTheory.MemDiscreteWeightedLp`: discrete weighted `ℓ^p_ω(ℤ)` extended norm, real norm,
  membership predicate, scaling, Lebesgue-integral identification, finite-sum bounds, finite
  weighted Hölder inequalities (`MeasureTheory.sum_abs_mul_weight_le_rpow_mul_weightSum`,
  `MeasureTheory.sum_abs_le_rpow_mul_inv_weight`), and the discrete weighted layer-cake identities
  (`MeasureTheory.tsum_rpow_mul_weight_eq_lintegral`,
  `MeasureTheory.discreteWeightedLpENorm_rpow_eq_lintegral_distribution`).

## References

* Xuebing Hao, Shuai Yang, Baode Li, *The Hardy-Littlewood Maximal Operator on Discrete Weighted
  Morrey Spaces*, arXiv:2309.00804 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Symmetric Discrete Intervals and Cubes -/

/-- The symmetric discrete interval centered at `m ∈ ℤ` of radius `N ∈ ℕ`:
`S_{m,N} = {k ∈ ℤ | m - N ≤ k ≤ m + N}`. -/
def discreteSymmInterval (m : ℤ) (N : ℕ) : Finset ℤ := Finset.Icc (m - N) (m + N)

theorem discreteSymmInterval_def (m : ℤ) (N : ℕ) :
    discreteSymmInterval m N = Finset.Icc (m - N) (m + N) := rfl

@[simp, grind =] theorem mem_discreteSymmInterval {m k : ℤ} {N : ℕ} :
    k ∈ discreteSymmInterval m N ↔ m - N ≤ k ∧ k ≤ m + N := by simp [discreteSymmInterval]

theorem mem_discreteSymmInterval_iff_abs {m k : ℤ} {N : ℕ} :
    k ∈ discreteSymmInterval m N ↔ |k - m| ≤ (N : ℤ) := by
  rw [mem_discreteSymmInterval, abs_le]; omega

theorem self_mem_discreteSymmInterval (m : ℤ) (N : ℕ) :
    m ∈ discreteSymmInterval m N := by rw [mem_discreteSymmInterval]; omega

@[simp] theorem discreteSymmInterval_zero (m : ℤ) :
    discreteSymmInterval m 0 = {m} := by simp [discreteSymmInterval]

/-- Cardinality of the symmetric discrete interval `S_{m,N}`: `|S_{m,N}| = 2N + 1`. -/
@[simp] theorem card_discreteSymmInterval (m : ℤ) (N : ℕ) :
    (discreteSymmInterval m N).card = 2 * N + 1 := by rw [discreteSymmInterval, Int.card_Icc]; omega

@[simp] theorem discreteSymmInterval_nonempty (m : ℤ) (N : ℕ) :
    (discreteSymmInterval m N).Nonempty := ⟨m, self_mem_discreteSymmInterval m N⟩

/-- Monotonicity of symmetric discrete intervals in the radius. -/
theorem discreteSymmInterval_mono (m : ℤ) {M N : ℕ} (h : M ≤ N) :
    discreteSymmInterval m M ⊆ discreteSymmInterval m N := fun _ hk ↦ by
  rw [mem_discreteSymmInterval] at hk ⊢; omega

/-- Recentering containment: if `k ∈ S_{m,N}`, then `S_{m,N} ⊆ S_{k,2N}`. -/
theorem discreteSymmInterval_subset_of_mem {m k : ℤ} {N : ℕ}
    (hk : k ∈ discreteSymmInterval m N) :
    discreteSymmInterval m N ⊆ discreteSymmInterval k (2 * N) := fun _ hj ↦ by
  rw [mem_discreteSymmInterval] at hk hj ⊢; omega

/-- Doubling inclusion `S_{m,N} ⊆ S_{m,2N}`. -/
theorem discreteSymmInterval_subset_doubling (m : ℤ) (N : ℕ) :
    discreteSymmInterval m N ⊆ discreteSymmInterval m (2 * N) :=
  discreteSymmInterval_mono m (by omega)

/-- Integer dilation monotonicity `S_{m,N} ⊆ S_{m,cN}` for `c ≥ 1`. -/
theorem discreteSymmInterval_dilate_mono (m : ℤ) (N : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    discreteSymmInterval m N ⊆ discreteSymmInterval m (c * N) :=
  discreteSymmInterval_mono m (Nat.le_mul_of_pos_left N (by omega))

/-- Sharp cardinality ratio bound `|S_{m,cN}| / |S_{m,N}| ≤ c` for any integer dilation `c ≥ 1`. -/
theorem card_discreteSymmInterval_dilate_le_self (m : ℤ) (N : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    ((discreteSymmInterval m (c * N)).card : ℝ) / ((discreteSymmInterval m N).card : ℝ) ≤
      (c : ℝ) := by
  rw [card_discreteSymmInterval, card_discreteSymmInterval]
  have hpos : (0 : ℝ) < (2 * N + 1 : ℕ) := by positivity
  rw [div_le_iff₀ hpos]
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  push_cast; nlinarith

/-- Cardinality ratio bound `|S_{m,cN}| / |S_{m,N}| ≤ (3/2) c` for any integer dilation `c ≥ 1`. -/
theorem card_discreteSymmInterval_dilate_le (m : ℤ) (N : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    ((discreteSymmInterval m (c * N)).card : ℝ) / ((discreteSymmInterval m N).card : ℝ) ≤
      (3 / 2 : ℝ) * (c : ℝ) := by
  have hle := card_discreteSymmInterval_dilate_le_self m N hc
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  linarith

/-- The `d`-dimensional symmetric discrete cube centered at `m ∈ ℤ^d` of radius `N ∈ ℕ`:
`S_{m,N} = {k ∈ ℤ^d | ∀ i, |k i - m i| ≤ N}`. -/
def discreteSymmCube {d : ℕ} (m : Fin d → ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ discreteSymmInterval (m i) N

theorem discreteSymmCube_def {d : ℕ} (m : Fin d → ℤ) (N : ℕ) :
    discreteSymmCube m N = Fintype.piFinset fun i ↦ discreteSymmInterval (m i) N := rfl

@[simp, grind =] theorem mem_discreteSymmCube {d : ℕ} {m k : Fin d → ℤ} {N : ℕ} :
    k ∈ discreteSymmCube m N ↔ ∀ i, k i ∈ discreteSymmInterval (m i) N := by
  simp [discreteSymmCube]

theorem mem_discreteSymmCube_iff_abs {d : ℕ} {m k : Fin d → ℤ} {N : ℕ} :
    k ∈ discreteSymmCube m N ↔ ∀ i, |k i - m i| ≤ (N : ℤ) := by
  rw [mem_discreteSymmCube]; exact forall_congr' fun _ ↦ mem_discreteSymmInterval_iff_abs

theorem self_mem_discreteSymmCube {d : ℕ} (m : Fin d → ℤ) (N : ℕ) :
    m ∈ discreteSymmCube m N :=
  mem_discreteSymmCube.mpr fun i ↦ self_mem_discreteSymmInterval (m i) N

/-- Cardinality of the `d`-dimensional symmetric discrete cube `S_{m,N}`: `(2N + 1)^d`. -/
@[simp] theorem card_discreteSymmCube {d : ℕ} (m : Fin d → ℤ) (N : ℕ) :
    (discreteSymmCube m N).card = (2 * N + 1) ^ d := by
  rw [discreteSymmCube, Fintype.card_piFinset]; simp

@[simp] theorem discreteSymmCube_nonempty {d : ℕ} (m : Fin d → ℤ) (N : ℕ) :
    (discreteSymmCube m N).Nonempty := ⟨m, self_mem_discreteSymmCube m N⟩

@[simp] theorem discreteSymmCube_zero {d : ℕ} (m : Fin d → ℤ) :
    discreteSymmCube m 0 = {m} := by ext k; simp [funext_iff]

/-- Monotonicity of `d`-dimensional symmetric discrete cubes in the radius. -/
theorem discreteSymmCube_mono {d : ℕ} (m : Fin d → ℤ) {M N : ℕ} (h : M ≤ N) :
    discreteSymmCube m M ⊆ discreteSymmCube m N := fun _ hk ↦
  mem_discreteSymmCube.mpr fun i ↦ discreteSymmInterval_mono (m i) h (mem_discreteSymmCube.mp hk i)

/-- Recentering containment in `ℤ^d`: if `k ∈ S_{m,N}`, then `S_{m,N} ⊆ S_{k,2N}`. -/
theorem discreteSymmCube_subset_of_mem {d : ℕ} {m k : Fin d → ℤ} {N : ℕ}
    (hk : k ∈ discreteSymmCube m N) :
    discreteSymmCube m N ⊆ discreteSymmCube k (2 * N) := fun _ hj ↦
  mem_discreteSymmCube.mpr fun i ↦
    discreteSymmInterval_subset_of_mem (mem_discreteSymmCube.mp hk i)
      (mem_discreteSymmCube.mp hj i)

/-- Identification of the 1D symmetric discrete cube with `discreteSymmInterval` via
`Equiv.funUnique (Fin 1) ℤ`. -/
theorem map_discreteSymmCube_fin_one (m : ℤ) (N : ℕ) :
    (discreteSymmCube (fun _ : Fin 1 ↦ m) N).map (Equiv.funUnique (Fin 1) ℤ).toEmbedding =
      discreteSymmInterval m N := by
  ext k
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.funUnique_apply, mem_discreteSymmCube]
  exact ⟨fun ⟨_, hf, h⟩ ↦ h ▸ hf 0, fun hk ↦ ⟨fun _ ↦ k, fun _ ↦ hk, rfl⟩⟩

/-! ### 2. Discrete Dyadic Intervals, Dilations, and Interval Predicates -/

/-- The canonical discrete dyadic interval at scale `N ∈ ℕ` and index `j ∈ ℤ`:
`I_{N,j} = {(j - 1) * 2^N + 1, ..., j * 2^N}`. -/
def discreteDyadicInterval (N : ℕ) (j : ℤ) : Finset ℤ :=
  Finset.Icc ((j - 1) * (2 ^ N : ℤ) + 1) (j * (2 ^ N : ℤ))

theorem discreteDyadicInterval_def (N : ℕ) (j : ℤ) :
    discreteDyadicInterval N j = Finset.Icc ((j - 1) * (2 ^ N : ℤ) + 1) (j * (2 ^ N : ℤ)) := rfl

/-- The unique dyadic interval index at scale `N` containing `k ∈ ℤ`, defined via Euclidean
division as `(k - 1) / 2^N + 1`. -/
def discreteDyadicIndex (N : ℕ) (k : ℤ) : ℤ := (k - 1) / (2 ^ N : ℤ) + 1

theorem discreteDyadicIndex_def (N : ℕ) (k : ℤ) :
    discreteDyadicIndex N k = (k - 1) / (2 ^ N : ℤ) + 1 := rfl

/-- The parent dyadic index at scale `N + 1` of the dyadic interval with index `j` at scale `N`,
defined via Euclidean division as `(j + 1) / 2`. -/
def discreteDyadicParentIndex (j : ℤ) : ℤ := (j + 1) / 2

theorem discreteDyadicParentIndex_def (j : ℤ) :
    discreteDyadicParentIndex j = (j + 1) / 2 := rfl

@[simp, grind =] theorem mem_discreteDyadicInterval {N : ℕ} {j k : ℤ} :
    k ∈ discreteDyadicInterval N j ↔ (j - 1) * (2 ^ N : ℤ) + 1 ≤ k ∧ k ≤ j * (2 ^ N : ℤ) := by
  simp [discreteDyadicInterval]

@[simp] theorem card_discreteDyadicInterval (N : ℕ) (j : ℤ) :
    (discreteDyadicInterval N j).card = 2 ^ N := by
  rw [discreteDyadicInterval, Int.card_Icc]
  have h : j * (2 ^ N : ℤ) + 1 - ((j - 1) * (2 ^ N : ℤ) + 1) = ((2 ^ N : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.toNat_natCast]

@[simp] theorem discreteDyadicInterval_nonempty (N : ℕ) (j : ℤ) :
    (discreteDyadicInterval N j).Nonempty := by
  rw [← Finset.card_pos, card_discreteDyadicInterval]; positivity

@[simp] theorem discreteDyadicInterval_zero (j : ℤ) :
    discreteDyadicInterval 0 j = {j} := by
  ext k; simp only [mem_discreteDyadicInterval, pow_zero, mul_one, Finset.mem_singleton]; omega

/-- Membership in `I_{N,j}` is equivalent to `discreteDyadicIndex N k = j`. -/
theorem mem_discreteDyadicInterval_iff_index_eq {N : ℕ} {j k : ℤ} :
    k ∈ discreteDyadicInterval N j ↔ discreteDyadicIndex N k = j := by
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hdiv := Int.mul_ediv_add_emod (k - 1) (2 ^ N : ℤ)
  have hmod0 : 0 ≤ (k - 1) % (2 ^ N : ℤ) := Int.emod_nonneg _ h2.ne'
  have hmodlt : (k - 1) % (2 ^ N : ℤ) < (2 ^ N : ℤ) := Int.emod_lt_of_pos _ h2
  rw [mem_discreteDyadicInterval, discreteDyadicIndex]
  constructor
  · rintro ⟨h1, h2'⟩
    have hq : (k - 1) / (2 ^ N : ℤ) = j - 1 := by nlinarith
    omega
  · intro hq; have hq' : (k - 1) / (2 ^ N : ℤ) = j - 1 := by omega
    rw [hq'] at hdiv; constructor <;> nlinarith

theorem mem_discreteDyadicInterval_self (N : ℕ) (k : ℤ) :
    k ∈ discreteDyadicInterval N (discreteDyadicIndex N k) :=
  mem_discreteDyadicInterval_iff_index_eq.mpr rfl

/-- Every discrete dyadic interval `I_{N,j}` lies in its parent interval at scale `N + 1`. -/
theorem discreteDyadicInterval_subset_parent (N : ℕ) (j : ℤ) :
    discreteDyadicInterval N j ⊆ discreteDyadicInterval (N + 1) (discreteDyadicParentIndex j) := by
  intro k hk
  rw [mem_discreteDyadicInterval] at hk ⊢
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hdiv := Int.mul_ediv_add_emod (j + 1) 2
  have hmod0 : 0 ≤ (j + 1) % 2 := Int.emod_nonneg _ (by norm_num)
  have hmodlt : (j + 1) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  rw [discreteDyadicParentIndex, pow_succ]
  constructor <;> nlinarith

/-- Distinct discrete dyadic intervals at the same scale are disjoint. -/
theorem discreteDyadicInterval_disjoint_of_ne {N : ℕ} {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) :
    Disjoint (discreteDyadicInterval N j₁) (discreteDyadicInterval N j₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  exact hne ((mem_discreteDyadicInterval_iff_index_eq.mp hk₁).symm.trans
    (mem_discreteDyadicInterval_iff_index_eq.mp hk₂))

private theorem exists_discreteDyadicInterval_superset (N d : ℕ) (j : ℤ) :
    ∃ j' : ℤ, discreteDyadicInterval N j ⊆ discreteDyadicInterval (N + d) j' := by
  induction d with
  | zero => exact ⟨j, subset_rfl⟩
  | succ d ih =>
    obtain ⟨j', hj'⟩ := ih
    exact ⟨discreteDyadicParentIndex j',
      hj'.trans (discreteDyadicInterval_subset_parent (N + d) j')⟩

/-- Dyadic grid property: any two discrete dyadic intervals are either nested or disjoint. -/
theorem discreteDyadicInterval_nested_or_disjoint (N₁ N₂ : ℕ) (j₁ j₂ : ℤ) :
    discreteDyadicInterval N₁ j₁ ⊆ discreteDyadicInterval N₂ j₂ ∨
      discreteDyadicInterval N₂ j₂ ⊆ discreteDyadicInterval N₁ j₁ ∨
      Disjoint (discreteDyadicInterval N₁ j₁) (discreteDyadicInterval N₂ j₂) := by
  by_cases hdisj : Disjoint (discreteDyadicInterval N₁ j₁) (discreteDyadicInterval N₂ j₂)
  · exact Or.inr (Or.inr hdisj)
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨k, hk₁, hk₂⟩ := hdisj
    rcases le_total N₁ N₂ with hle | hle
    · left
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨j', hj'⟩ := exists_discreteDyadicInterval_superset N₁ d j₁
      have heq : j' = j₂ :=
        (mem_discreteDyadicInterval_iff_index_eq.mp (hj' hk₁)).symm.trans
          (mem_discreteDyadicInterval_iff_index_eq.mp hk₂)
      rwa [← heq]
    · right; left
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨j', hj'⟩ := exists_discreteDyadicInterval_superset N₂ d j₂
      have heq : j' = j₁ :=
        (mem_discreteDyadicInterval_iff_index_eq.mp (hj' hk₂)).symm.trans
          (mem_discreteDyadicInterval_iff_index_eq.mp hk₁)
      rwa [← heq]

/-- Partition of a discrete dyadic interval `I_{N+1,j}` into its left and right children. -/
theorem discreteDyadicInterval_eq_union_children (N : ℕ) (j : ℤ) :
    discreteDyadicInterval (N + 1) j =
      discreteDyadicInterval N (2 * j - 1) ∪ discreteDyadicInterval N (2 * j) := by
  ext k
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  simp only [Finset.mem_union, mem_discreteDyadicInterval, pow_succ]
  constructor
  · rintro ⟨h1, h2'⟩
    by_cases hmid : k ≤ (2 * j - 1) * (2 ^ N : ℤ)
    · left; exact ⟨by linarith, hmid⟩
    · right; exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩) <;> constructor <;> nlinarith

/-- The left and right children of a discrete dyadic interval are disjoint. -/
theorem discreteDyadicInterval_children_disjoint (N : ℕ) (j : ℤ) :
    Disjoint (discreteDyadicInterval N (2 * j - 1)) (discreteDyadicInterval N (2 * j)) :=
  discreteDyadicInterval_disjoint_of_ne (by omega)

/-- The `n`-fold left dilation of `I_{N,j}`: `{(j - n) * 2^N + 1, ..., j * 2^N}`. -/
def discreteDyadicLeftDilate (n N : ℕ) (j : ℤ) : Finset ℤ :=
  Finset.Icc ((j - n) * (2 ^ N : ℤ) + 1) (j * (2 ^ N : ℤ))

/-- The `n`-fold right dilation of `I_{N,j}`: `{(j - 1) * 2^N + 1, ..., (j + n - 1) * 2^N}`. -/
def discreteDyadicRightDilate (n N : ℕ) (j : ℤ) : Finset ℤ :=
  Finset.Icc ((j - 1) * (2 ^ N : ℤ) + 1) ((j + n - 1) * (2 ^ N : ℤ))

/-- The symmetric `(2n - 1)`-fold dilation of `I_{N,j}`:
`{(j - n) * 2^N + 1, ..., (j + n - 1) * 2^N}`. -/
def discreteDyadicSymmDilate (n N : ℕ) (j : ℤ) : Finset ℤ :=
  Finset.Icc ((j - n) * (2 ^ N : ℤ) + 1) ((j + n - 1) * (2 ^ N : ℤ))

theorem discreteDyadicLeftDilate_def (n N : ℕ) (j : ℤ) :
    discreteDyadicLeftDilate n N j =
      Finset.Icc ((j - n) * (2 ^ N : ℤ) + 1) (j * (2 ^ N : ℤ)) := rfl

theorem discreteDyadicRightDilate_def (n N : ℕ) (j : ℤ) :
    discreteDyadicRightDilate n N j =
      Finset.Icc ((j - 1) * (2 ^ N : ℤ) + 1) ((j + n - 1) * (2 ^ N : ℤ)) := rfl

theorem discreteDyadicSymmDilate_def (n N : ℕ) (j : ℤ) :
    discreteDyadicSymmDilate n N j =
      Finset.Icc ((j - n) * (2 ^ N : ℤ) + 1) ((j + n - 1) * (2 ^ N : ℤ)) := rfl

@[simp, grind =] theorem mem_discreteDyadicLeftDilate {n N : ℕ} {j k : ℤ} :
    k ∈ discreteDyadicLeftDilate n N j ↔
      (j - n) * (2 ^ N : ℤ) + 1 ≤ k ∧ k ≤ j * (2 ^ N : ℤ) := by simp [discreteDyadicLeftDilate]

@[simp, grind =] theorem mem_discreteDyadicRightDilate {n N : ℕ} {j k : ℤ} :
    k ∈ discreteDyadicRightDilate n N j ↔
      (j - 1) * (2 ^ N : ℤ) + 1 ≤ k ∧ k ≤ (j + n - 1) * (2 ^ N : ℤ) := by
  simp [discreteDyadicRightDilate]

@[simp, grind =] theorem mem_discreteDyadicSymmDilate {n N : ℕ} {j k : ℤ} :
    k ∈ discreteDyadicSymmDilate n N j ↔
      (j - n) * (2 ^ N : ℤ) + 1 ≤ k ∧ k ≤ (j + n - 1) * (2 ^ N : ℤ) := by
  simp [discreteDyadicSymmDilate]

@[simp] theorem discreteDyadicLeftDilate_one (N : ℕ) (j : ℤ) :
    discreteDyadicLeftDilate 1 N j = discreteDyadicInterval N j := by
  simp [discreteDyadicLeftDilate, discreteDyadicInterval]

@[simp] theorem discreteDyadicRightDilate_one (N : ℕ) (j : ℤ) :
    discreteDyadicRightDilate 1 N j = discreteDyadicInterval N j := by
  simp [discreteDyadicRightDilate, discreteDyadicInterval]

@[simp] theorem discreteDyadicSymmDilate_one (N : ℕ) (j : ℤ) :
    discreteDyadicSymmDilate 1 N j = discreteDyadicInterval N j := by
  simp [discreteDyadicSymmDilate, discreteDyadicInterval]

theorem discreteDyadicInterval_subset_leftDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    discreteDyadicInterval N j ⊆ discreteDyadicLeftDilate n N j := fun _ hk ↦ by
  rw [mem_discreteDyadicInterval] at hk; rw [mem_discreteDyadicLeftDilate]
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  exact ⟨by nlinarith, hk.2⟩

theorem discreteDyadicInterval_subset_rightDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    discreteDyadicInterval N j ⊆ discreteDyadicRightDilate n N j := fun _ hk ↦ by
  rw [mem_discreteDyadicInterval] at hk; rw [mem_discreteDyadicRightDilate]
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  exact ⟨hk.1, by nlinarith⟩

theorem discreteDyadicLeftDilate_subset_symmDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    discreteDyadicLeftDilate n N j ⊆ discreteDyadicSymmDilate n N j := fun _ hk ↦ by
  rw [mem_discreteDyadicLeftDilate] at hk; rw [mem_discreteDyadicSymmDilate]
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  exact ⟨hk.1, by nlinarith⟩

theorem discreteDyadicRightDilate_subset_symmDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    discreteDyadicRightDilate n N j ⊆ discreteDyadicSymmDilate n N j := fun _ hk ↦ by
  rw [mem_discreteDyadicRightDilate] at hk; rw [mem_discreteDyadicSymmDilate]
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  exact ⟨by nlinarith, hk.2⟩

theorem discreteDyadicInterval_subset_symmDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    discreteDyadicInterval N j ⊆ discreteDyadicSymmDilate n N j :=
  (discreteDyadicInterval_subset_leftDilate hn N j).trans
    (discreteDyadicLeftDilate_subset_symmDilate hn N j)

@[simp] theorem card_discreteDyadicLeftDilate (n N : ℕ) (j : ℤ) :
    (discreteDyadicLeftDilate n N j).card = n * 2 ^ N := by
  rw [discreteDyadicLeftDilate, Int.card_Icc]
  have h : j * (2 ^ N : ℤ) + 1 - ((j - n) * (2 ^ N : ℤ) + 1) = ((n * 2 ^ N : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.toNat_natCast]

@[simp] theorem card_discreteDyadicRightDilate (n N : ℕ) (j : ℤ) :
    (discreteDyadicRightDilate n N j).card = n * 2 ^ N := by
  rw [discreteDyadicRightDilate, Int.card_Icc]
  have h :
      (j + n - 1) * (2 ^ N : ℤ) + 1 - ((j - 1) * (2 ^ N : ℤ) + 1) = ((n * 2 ^ N : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.toNat_natCast]

theorem card_discreteDyadicSymmDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    (discreteDyadicSymmDilate n N j).card = (2 * n - 1) * 2 ^ N := by
  rw [discreteDyadicSymmDilate, Int.card_Icc]
  have hsub : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  have h :
      (j + n - 1) * (2 ^ N : ℤ) + 1 - ((j - n) * (2 ^ N : ℤ) + 1) =
        (((2 * n - 1) * 2 ^ N : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hsub]; push_cast; ring
  rw [h, Int.toNat_natCast]

/-- The dyadic parent of `I_{N,j}` equals either its 2-fold left dilation or its 2-fold right
dilation. -/
theorem discreteDyadicInterval_parent_eq_left_or_right (N : ℕ) (j : ℤ) :
    discreteDyadicInterval (N + 1) (discreteDyadicParentIndex j) =
        discreteDyadicLeftDilate 2 N j ∨
      discreteDyadicInterval (N + 1) (discreteDyadicParentIndex j) =
        discreteDyadicRightDilate 2 N j := by
  have hdiv := Int.mul_ediv_add_emod (j + 1) 2
  have hmod0 : 0 ≤ (j + 1) % 2 := Int.emod_nonneg _ (by norm_num)
  have hmodlt : (j + 1) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have hcases : (j + 1) % 2 = 0 ∨ (j + 1) % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · right; ext k
    simp only [mem_discreteDyadicInterval, mem_discreteDyadicRightDilate,
      discreteDyadicParentIndex, pow_succ]
    have hp : 2 * ((j + 1) / 2) = j + 1 := by omega
    have hL : (((j + 1) / 2 - 1) * (2 ^ N * 2 : ℤ) + 1) = (j - 1) * (2 ^ N : ℤ) + 1 := by
      linear_combination (2 ^ N : ℤ) * hp
    have hR : ((j + 1) / 2) * (2 ^ N * 2 : ℤ) = (j + (2 : ℕ) - 1) * (2 ^ N : ℤ) := by
      push_cast; linear_combination (2 ^ N : ℤ) * hp
    rw [hL, hR]
  · left; ext k
    simp only [mem_discreteDyadicInterval, mem_discreteDyadicLeftDilate,
      discreteDyadicParentIndex, pow_succ]
    have hp : 2 * ((j + 1) / 2) = j := by omega
    have hL : (((j + 1) / 2 - 1) * (2 ^ N * 2 : ℤ) + 1) = (j - (2 : ℕ)) * (2 ^ N : ℤ) + 1 := by
      push_cast; linear_combination (2 ^ N : ℤ) * hp
    have hR : ((j + 1) / 2) * (2 ^ N * 2 : ℤ) = j * (2 ^ N : ℤ) := by
      linear_combination (2 ^ N : ℤ) * hp
    rw [hL, hR]

/-- A finite subset `J ⊂ ℤ` is a discrete interval if it is a nonempty closed integer interval
`Finset.Icc a b` with `a ≤ b`. -/
def IsDiscreteInterval (J : Finset ℤ) : Prop := ∃ a b : ℤ, a ≤ b ∧ J = Finset.Icc a b

theorem isDiscreteInterval_iff {J : Finset ℤ} :
    IsDiscreteInterval J ↔ ∃ a b : ℤ, a ≤ b ∧ J = Finset.Icc a b := Iff.rfl

theorem IsDiscreteInterval.nonempty {J : Finset ℤ} (hJ : IsDiscreteInterval J) : J.Nonempty := by
  rcases hJ with ⟨a, _, hab, rfl⟩; exact ⟨a, Finset.left_mem_Icc.mpr hab⟩

theorem IsDiscreteInterval.card_pos {J : Finset ℤ} (hJ : IsDiscreteInterval J) : 0 < J.card :=
  Finset.card_pos.mpr hJ.nonempty

theorem isDiscreteInterval_Icc {a b : ℤ} (hab : a ≤ b) : IsDiscreteInterval (Finset.Icc a b) :=
  ⟨a, b, hab, rfl⟩

@[simp] theorem isDiscreteInterval_singleton (a : ℤ) : IsDiscreteInterval ({a} : Finset ℤ) :=
  ⟨a, a, le_rfl, by simp⟩

@[simp] theorem isDiscreteInterval_discreteSymmInterval (m : ℤ) (N : ℕ) :
    IsDiscreteInterval (discreteSymmInterval m N) := ⟨m - N, m + N, by omega, rfl⟩

@[simp] theorem isDiscreteInterval_discreteDyadicInterval (N : ℕ) (j : ℤ) :
    IsDiscreteInterval (discreteDyadicInterval N j) := by
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  exact ⟨(j - 1) * (2 ^ N : ℤ) + 1, j * (2 ^ N : ℤ), by nlinarith, rfl⟩

theorem isDiscreteInterval_discreteDyadicLeftDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    IsDiscreteInterval (discreteDyadicLeftDilate n N j) := by
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  exact ⟨(j - n) * (2 ^ N : ℤ) + 1, j * (2 ^ N : ℤ), by nlinarith, rfl⟩

theorem isDiscreteInterval_discreteDyadicRightDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    IsDiscreteInterval (discreteDyadicRightDilate n N j) := by
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  exact ⟨(j - 1) * (2 ^ N : ℤ) + 1, (j + n - 1) * (2 ^ N : ℤ), by nlinarith, rfl⟩

theorem isDiscreteInterval_discreteDyadicSymmDilate {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (j : ℤ) :
    IsDiscreteInterval (discreteDyadicSymmDilate n N j) := by
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  exact ⟨(j - n) * (2 ^ N : ℤ) + 1, (j + n - 1) * (2 ^ N : ℤ), by nlinarith, rfl⟩

/-- Non-tautology witness: `{0, 2} ⊂ ℤ` is not a discrete interval. -/
theorem not_isDiscreteInterval_pair : ¬ IsDiscreteInterval ({0, 2} : Finset ℤ) := by
  rintro ⟨a, b, -, h⟩
  have h0 : (0 : ℤ) ∈ Finset.Icc a b := h ▸ by simp
  have h2 : (2 : ℤ) ∈ Finset.Icc a b := h ▸ by simp
  rw [Finset.mem_Icc] at h0 h2
  have h1 : (1 : ℤ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← h] at h1; simp at h1

/-- A finite subset `J ⊂ ℕ` is a discrete interval if it is a nonempty closed interval
`Finset.Icc a b` with `a ≤ b`. -/
def IsNatDiscreteInterval (J : Finset ℕ) : Prop := ∃ a b : ℕ, a ≤ b ∧ J = Finset.Icc a b

theorem isNatDiscreteInterval_iff {J : Finset ℕ} :
    IsNatDiscreteInterval J ↔ ∃ a b : ℕ, a ≤ b ∧ J = Finset.Icc a b := Iff.rfl

theorem IsNatDiscreteInterval.nonempty {J : Finset ℕ} (hJ : IsNatDiscreteInterval J) :
    J.Nonempty := by rcases hJ with ⟨a, _, hab, rfl⟩; exact ⟨a, Finset.left_mem_Icc.mpr hab⟩

theorem IsNatDiscreteInterval.card_pos {J : Finset ℕ} (hJ : IsNatDiscreteInterval J) :
    0 < J.card := Finset.card_pos.mpr hJ.nonempty

theorem isNatDiscreteInterval_Icc {a b : ℕ} (hab : a ≤ b) :
    IsNatDiscreteInterval (Finset.Icc a b) := ⟨a, b, hab, rfl⟩

@[simp] theorem isNatDiscreteInterval_singleton (a : ℕ) :
    IsNatDiscreteInterval ({a} : Finset ℕ) := ⟨a, a, le_rfl, by simp⟩

/-- Non-tautology witness: `{0, 2} ⊂ ℕ` is not a discrete interval. -/
theorem not_isNatDiscreteInterval_pair : ¬ IsNatDiscreteInterval ({0, 2} : Finset ℕ) := by
  rintro ⟨a, b, -, h⟩
  have h0 : (0 : ℕ) ∈ Finset.Icc a b := h ▸ by simp
  have h2 : (2 : ℕ) ∈ Finset.Icc a b := h ▸ by simp
  rw [Finset.mem_Icc] at h0 h2
  have h1 : (1 : ℕ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← h] at h1; simp at h1

/-! ### 3. Discrete Weights, Weight Sums, and Weighted Counting Measure -/

/-- A discrete weight on `ℤ` is a strictly positive real-valued sequence `ω : ℤ → ℝ`. -/
def IsDiscreteWeight (ω : ℤ → ℝ) : Prop := ∀ k : ℤ, 0 < ω k

theorem isDiscreteWeight_def {ω : ℤ → ℝ} : IsDiscreteWeight ω ↔ ∀ k : ℤ, 0 < ω k := Iff.rfl

theorem IsDiscreteWeight.pos {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (k : ℤ) : 0 < ω k := hω k

theorem IsDiscreteWeight.nonneg {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (k : ℤ) : 0 ≤ ω k :=
  (hω k).le

theorem IsDiscreteWeight.ne_zero {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (k : ℤ) : ω k ≠ 0 :=
  (hω k).ne'

@[simp] theorem isDiscreteWeight_const_one : IsDiscreteWeight (fun _ : ℤ ↦ (1 : ℝ)) :=
  fun _ ↦ zero_lt_one

/-- Non-tautology witness: the zero sequence is not a discrete weight on `ℤ`. -/
theorem not_isDiscreteWeight_zero : ¬ IsDiscreteWeight (fun _ : ℤ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl 0 (h 0)

/-- A discrete weight on `ℕ` is a strictly positive real-valued sequence `ω : ℕ → ℝ`. -/
def IsNatDiscreteWeight (ω : ℕ → ℝ) : Prop := ∀ k : ℕ, 0 < ω k

theorem isNatDiscreteWeight_def {ω : ℕ → ℝ} : IsNatDiscreteWeight ω ↔ ∀ k : ℕ, 0 < ω k := Iff.rfl

theorem IsNatDiscreteWeight.pos {ω : ℕ → ℝ} (hω : IsNatDiscreteWeight ω) (k : ℕ) : 0 < ω k := hω k

theorem IsNatDiscreteWeight.nonneg {ω : ℕ → ℝ} (hω : IsNatDiscreteWeight ω) (k : ℕ) : 0 ≤ ω k :=
  (hω k).le

theorem IsNatDiscreteWeight.ne_zero {ω : ℕ → ℝ} (hω : IsNatDiscreteWeight ω) (k : ℕ) : ω k ≠ 0 :=
  (hω k).ne'

@[simp] theorem isNatDiscreteWeight_const_one : IsNatDiscreteWeight (fun _ : ℕ ↦ (1 : ℝ)) :=
  fun _ ↦ zero_lt_one

/-- Non-tautology witness: the zero sequence is not a discrete weight on `ℕ`. -/
theorem not_isNatDiscreteWeight_zero : ¬ IsNatDiscreteWeight (fun _ : ℕ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl 0 (h 0)

/-- The finite weight sum `ω(J) = ∑_{k ∈ J} ω(k)` for a weight `ω : ℤ → ℝ` and `J : Finset ℤ`. -/
def discreteWeightSum (ω : ℤ → ℝ) (J : Finset ℤ) : ℝ := ∑ k ∈ J, ω k

theorem discreteWeightSum_def (ω : ℤ → ℝ) (J : Finset ℤ) :
    discreteWeightSum ω J = ∑ k ∈ J, ω k := rfl

@[simp] theorem discreteWeightSum_empty (ω : ℤ → ℝ) : discreteWeightSum ω ∅ = 0 := by
  simp [discreteWeightSum]

@[simp] theorem discreteWeightSum_singleton (ω : ℤ → ℝ) (k : ℤ) :
    discreteWeightSum ω {k} = ω k := by simp [discreteWeightSum]

theorem discreteWeightSum_union_of_disjoint (ω : ℤ → ℝ) {J₁ J₂ : Finset ℤ} (h : Disjoint J₁ J₂) :
    discreteWeightSum ω (J₁ ∪ J₂) = discreteWeightSum ω J₁ + discreteWeightSum ω J₂ :=
  Finset.sum_union h

theorem discreteWeightSum_mono {ω : ℤ → ℝ} {J₁ J₂ : Finset ℤ}
    (hω : ∀ k ∈ J₂, 0 ≤ ω k) (hsub : J₁ ⊆ J₂) :
    discreteWeightSum ω J₁ ≤ discreteWeightSum ω J₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hω k hk

theorem discreteWeightSum_nonneg {ω : ℤ → ℝ} {J : Finset ℤ} (hω : ∀ k ∈ J, 0 ≤ ω k) :
    0 ≤ discreteWeightSum ω J := Finset.sum_nonneg hω

theorem discreteWeightSum_pos {ω : ℤ → ℝ} {J : Finset ℤ}
    (hω : ∀ k ∈ J, 0 < ω k) (hJ : J.Nonempty) : 0 < discreteWeightSum ω J := Finset.sum_pos hω hJ

theorem IsDiscreteWeight.discreteWeightSum_nonneg {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) (J : Finset ℤ) : 0 ≤ discreteWeightSum ω J :=
  MeasureTheory.discreteWeightSum_nonneg fun k _ ↦ hω.nonneg k

theorem IsDiscreteWeight.discreteWeightSum_pos {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) {J : Finset ℤ} (hJ : J.Nonempty) : 0 < discreteWeightSum ω J :=
  MeasureTheory.discreteWeightSum_pos (fun k _ ↦ hω.pos k) hJ

@[simp] theorem discreteWeightSum_const_one (J : Finset ℤ) :
    discreteWeightSum (fun _ : ℤ ↦ (1 : ℝ)) J = (J.card : ℝ) := by simp [discreteWeightSum]

theorem discreteWeightSum_smul (c : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) :
    discreteWeightSum (fun k ↦ c * ω k) J = c * discreteWeightSum ω J := by
  simp [discreteWeightSum, Finset.mul_sum]

/-- The finite weight sum `ω(J) = ∑_{k ∈ J} ω(k)` for a weight `ω : ℕ → ℝ` and `J : Finset ℕ`. -/
def natDiscreteWeightSum (ω : ℕ → ℝ) (J : Finset ℕ) : ℝ := ∑ k ∈ J, ω k

theorem natDiscreteWeightSum_def (ω : ℕ → ℝ) (J : Finset ℕ) :
    natDiscreteWeightSum ω J = ∑ k ∈ J, ω k := rfl

@[simp] theorem natDiscreteWeightSum_empty (ω : ℕ → ℝ) : natDiscreteWeightSum ω ∅ = 0 := by
  simp [natDiscreteWeightSum]

@[simp] theorem natDiscreteWeightSum_singleton (ω : ℕ → ℝ) (k : ℕ) :
    natDiscreteWeightSum ω {k} = ω k := by simp [natDiscreteWeightSum]

theorem natDiscreteWeightSum_union_of_disjoint (ω : ℕ → ℝ) {J₁ J₂ : Finset ℕ}
    (h : Disjoint J₁ J₂) :
    natDiscreteWeightSum ω (J₁ ∪ J₂) = natDiscreteWeightSum ω J₁ + natDiscreteWeightSum ω J₂ :=
  Finset.sum_union h

theorem natDiscreteWeightSum_mono {ω : ℕ → ℝ} {J₁ J₂ : Finset ℕ}
    (hω : ∀ k ∈ J₂, 0 ≤ ω k) (hsub : J₁ ⊆ J₂) :
    natDiscreteWeightSum ω J₁ ≤ natDiscreteWeightSum ω J₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hω k hk

theorem natDiscreteWeightSum_nonneg {ω : ℕ → ℝ} {J : Finset ℕ} (hω : ∀ k ∈ J, 0 ≤ ω k) :
    0 ≤ natDiscreteWeightSum ω J := Finset.sum_nonneg hω

theorem natDiscreteWeightSum_pos {ω : ℕ → ℝ} {J : Finset ℕ}
    (hω : ∀ k ∈ J, 0 < ω k) (hJ : J.Nonempty) : 0 < natDiscreteWeightSum ω J :=
  Finset.sum_pos hω hJ

theorem IsNatDiscreteWeight.natDiscreteWeightSum_nonneg {ω : ℕ → ℝ}
    (hω : IsNatDiscreteWeight ω) (J : Finset ℕ) : 0 ≤ natDiscreteWeightSum ω J :=
  MeasureTheory.natDiscreteWeightSum_nonneg fun k _ ↦ hω.nonneg k

theorem IsNatDiscreteWeight.natDiscreteWeightSum_pos {ω : ℕ → ℝ}
    (hω : IsNatDiscreteWeight ω) {J : Finset ℕ} (hJ : J.Nonempty) :
    0 < natDiscreteWeightSum ω J :=
  MeasureTheory.natDiscreteWeightSum_pos (fun k _ ↦ hω.pos k) hJ

@[simp] theorem natDiscreteWeightSum_const_one (J : Finset ℕ) :
    natDiscreteWeightSum (fun _ : ℕ ↦ (1 : ℝ)) J = (J.card : ℝ) := by simp [natDiscreteWeightSum]

theorem natDiscreteWeightSum_smul (c : ℝ) (ω : ℕ → ℝ) (J : Finset ℕ) :
    natDiscreteWeightSum (fun k ↦ c * ω k) J = c * natDiscreteWeightSum ω J := by
  simp [natDiscreteWeightSum, Finset.mul_sum]

/-- The canonical weighted counting measure on `ℤ` associated with `ω : ℤ → ℝ`, defined as
`Measure.count.withDensity (fun k ↦ ENNReal.ofReal (ω k))`. -/
noncomputable def discreteWeightMeasure (ω : ℤ → ℝ) : Measure ℤ :=
  Measure.count.withDensity (fun k ↦ ENNReal.ofReal (ω k))

theorem discreteWeightMeasure_def (ω : ℤ → ℝ) :
    discreteWeightMeasure ω = Measure.count.withDensity (fun k ↦ ENNReal.ofReal (ω k)) := rfl

/-- The weighted counting measure `discreteWeightMeasure ω` is `σ`-finite for every `ω : ℤ → ℝ`. -/
instance instSigmaFiniteDiscreteWeightMeasure (ω : ℤ → ℝ) :
    SigmaFinite (discreteWeightMeasure ω) :=
  SigmaFinite.withDensity_ofReal ω

/-- Evaluation of `discreteWeightMeasure ω` on an arbitrary subset `s ⊆ ℤ` as a `tsum`. -/
theorem discreteWeightMeasure_apply (ω : ℤ → ℝ) (s : Set ℤ) :
    discreteWeightMeasure ω s = ∑' k : s, ENNReal.ofReal (ω k) := by
  rw [discreteWeightMeasure, withDensity_apply _ MeasurableSet.of_discrete,
    lintegral_countable _ s.to_countable]
  simp [Measure.count_singleton']

@[simp] theorem discreteWeightMeasure_singleton (ω : ℤ → ℝ) (k : ℤ) :
    discreteWeightMeasure ω {k} = ENNReal.ofReal (ω k) := by
  rw [discreteWeightMeasure_apply]; simp

/-- On a finite subset `J : Finset ℤ` where `ω ≥ 0`, `discreteWeightMeasure ω` agrees with
`ENNReal.ofReal (discreteWeightSum ω J)`. -/
theorem discreteWeightMeasure_coe_finset {ω : ℤ → ℝ} {J : Finset ℤ} (hω : ∀ k ∈ J, 0 ≤ ω k) :
    discreteWeightMeasure ω (J : Set ℤ) = ENNReal.ofReal (discreteWeightSum ω J) := by
  rw [discreteWeightMeasure_apply, tsum_fintype, Finset.univ_eq_attach, discreteWeightSum,
    ENNReal.ofReal_sum_of_nonneg hω]
  exact Finset.sum_attach J (fun k ↦ ENNReal.ofReal (ω k))

/-- Lebesgue integration against `discreteWeightMeasure ω` is the weighted `tsum` over `ℤ`. -/
theorem lintegral_discreteWeightMeasure (ω : ℤ → ℝ) (f : ℤ → ℝ≥0∞) :
    ∫⁻ k, f k ∂(discreteWeightMeasure ω) = ∑' k : ℤ, f k * ENNReal.ofReal (ω k) := by
  rw [discreteWeightMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
      (measurable_of_countable _),
    lintegral_count]
  exact tsum_congr fun _ ↦ mul_comm _ _

/-! ### 4. Discrete Weighted `ℓ^p_ω(ℤ)` Spaces, Weighted Hölder, and Layer-Cake Formula -/

/-- The `ℝ≥0∞`-valued discrete weighted `ℓ^p_ω(ℤ)` norm `(∑_{k ∈ ℤ} |x(k)|^p ω(k))^{1/p}`. -/
noncomputable def discreteWeightedLpENorm (p : ℝ) (ω x : ℤ → ℝ) : ℝ≥0∞ :=
  (∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k)) ^ (1 / p)

theorem discreteWeightedLpENorm_def (p : ℝ) (ω x : ℤ → ℝ) :
    discreteWeightedLpENorm p ω x = (∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k)) ^ (1 / p) := rfl

/-- The real-valued discrete weighted `ℓ^p_ω(ℤ)` norm `((discreteWeightedLpENorm p ω x).toReal)`. -/
noncomputable def discreteWeightedLpNorm (p : ℝ) (ω x : ℤ → ℝ) : ℝ :=
  (discreteWeightedLpENorm p ω x).toReal

theorem discreteWeightedLpNorm_def (p : ℝ) (ω x : ℤ → ℝ) :
    discreteWeightedLpNorm p ω x = (discreteWeightedLpENorm p ω x).toReal := rfl

/-- Membership predicate for the discrete weighted space `ℓ^p_ω(ℤ)`: finite extended norm. -/
def MemDiscreteWeightedLp (p : ℝ) (ω x : ℤ → ℝ) : Prop := discreteWeightedLpENorm p ω x < ⊤

theorem memDiscreteWeightedLp_def {p : ℝ} {ω x : ℤ → ℝ} :
    MemDiscreteWeightedLp p ω x ↔ discreteWeightedLpENorm p ω x < ⊤ := Iff.rfl

theorem discreteWeightedLpNorm_nonneg (p : ℝ) (ω x : ℤ → ℝ) :
    0 ≤ discreteWeightedLpNorm p ω x := ENNReal.toReal_nonneg

theorem discreteWeightedLpENorm_zero {p : ℝ} (hp : 0 < p) (ω : ℤ → ℝ) :
    discreteWeightedLpENorm p ω 0 = 0 := by
  rw [discreteWeightedLpENorm]; simp [Real.zero_rpow hp.ne', hp]

theorem discreteWeightedLpNorm_zero {p : ℝ} (hp : 0 < p) (ω : ℤ → ℝ) :
    discreteWeightedLpNorm p ω 0 = 0 := by
  rw [discreteWeightedLpNorm, discreteWeightedLpENorm_zero hp, ENNReal.toReal_zero]

/-- Non-vacuity witness: the zero sequence belongs to `ℓ^p_ω(ℤ)` for every `p > 0`. -/
theorem memDiscreteWeightedLp_zero {p : ℝ} (hp : 0 < p) (ω : ℤ → ℝ) :
    MemDiscreteWeightedLp p ω 0 := by
  rw [MemDiscreteWeightedLp, discreteWeightedLpENorm_zero hp]; exact ENNReal.zero_lt_top

/-- Absolute homogeneity of `discreteWeightedLpENorm` for `p > 0`. -/
theorem discreteWeightedLpENorm_smul {p : ℝ} (hp : 0 < p) (ω : ℤ → ℝ) (c : ℝ) (x : ℤ → ℝ) :
    discreteWeightedLpENorm p ω (c • x) =
      ENNReal.ofReal |c| * discreteWeightedLpENorm p ω x := by
  rw [discreteWeightedLpENorm, discreteWeightedLpENorm]
  have hterm :
      (fun k : ℤ ↦ ENNReal.ofReal (|(c • x) k| ^ p * ω k)) =
        fun k : ℤ ↦ ENNReal.ofReal (|c| ^ p) * ENNReal.ofReal (|x k| ^ p * ω k) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg (x k)), mul_assoc,
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) p)]
  rw [hterm, ENNReal.tsum_mul_left,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg c) hp.le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Absolute homogeneity of `discreteWeightedLpNorm` for `p > 0`. -/
theorem discreteWeightedLpNorm_smul {p : ℝ} (hp : 0 < p) (ω : ℤ → ℝ) (c : ℝ) (x : ℤ → ℝ) :
    discreteWeightedLpNorm p ω (c • x) = |c| * discreteWeightedLpNorm p ω x := by
  rw [discreteWeightedLpNorm, discreteWeightedLpENorm_smul hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), discreteWeightedLpNorm]

/-- Raising `discreteWeightedLpENorm` to the `p`-th power recovers the weighted `p`-th-power
`tsum` for `p > 0`. -/
theorem discreteWeightedLpENorm_rpow {p : ℝ} (hp : 0 < p) (ω x : ℤ → ℝ) :
    discreteWeightedLpENorm p ω x ^ p = ∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k) := by
  rw [discreteWeightedLpENorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Identification of `(discreteWeightedLpENorm p ω x) ^ p` with the Lebesgue integral of
`|x|^p` against `discreteWeightMeasure ω` for `p > 0`. -/
theorem discreteWeightedLpENorm_rpow_eq_lintegral {p : ℝ} (hp : 0 < p) (ω x : ℤ → ℝ) :
    discreteWeightedLpENorm p ω x ^ p =
      ∫⁻ k, ENNReal.ofReal |x k| ^ p ∂(discreteWeightMeasure ω) := by
  rw [discreteWeightedLpENorm_rpow hp, lintegral_discreteWeightMeasure]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg (x k)) p),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x k)) hp.le]

/-- Any finite partial weighted `p`-th-power sum is bounded above by
`(discreteWeightedLpNorm p ω x) ^ p` whenever `x ∈ ℓ^p_ω(ℤ)` and `p > 0`. -/
theorem sum_rpow_mul_weight_le_discreteWeightedLpNorm_rpow {p : ℝ} (hp : 0 < p)
    {ω x : ℤ → ℝ} (hx : MemDiscreteWeightedLp p ω x) (J : Finset ℤ) :
    ∑ k ∈ J, |x k| ^ p * ω k ≤ discreteWeightedLpNorm p ω x ^ p := by
  have hrpow :
      ENNReal.ofReal (discreteWeightedLpNorm p ω x ^ p) =
        discreteWeightedLpENorm p ω x ^ p := by
    rw [discreteWeightedLpNorm, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hx.ne]
  have hsum :
      ENNReal.ofReal (∑ k ∈ J, |x k| ^ p * ω k) ≤
        ∑ k ∈ J, ENNReal.ofReal (|x k| ^ p * ω k) := by
    induction J using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (discreteWeightedLpNorm_nonneg p ω x) p),
    hrpow, discreteWeightedLpENorm_rpow hp]
  exact hsum.trans (sum_le_tsum J)

/-- Non-tautology witness: the constant-`1` sequence does not belong to `ℓ^p_1(ℤ)` for `p > 0`. -/
theorem not_memDiscreteWeightedLp_const_one {p : ℝ} (hp : 0 < p) :
    ¬ MemDiscreteWeightedLp p (fun _ : ℤ ↦ (1 : ℝ)) (fun _ : ℤ ↦ (1 : ℝ)) := by
  rw [MemDiscreteWeightedLp, discreteWeightedLpENorm]
  have htsum : (∑' _ : ℤ, ENNReal.ofReal (|(1 : ℝ)| ^ p * 1)) = ⊤ := by
    simp only [abs_one, Real.one_rpow, mul_one, ENNReal.ofReal_one]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rw [htsum, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)]
  exact lt_irrefl ⊤

private lemma holderConjugate_div_sub_one {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  have hpm1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  field_simp; ring

/-- Finite weighted Hölder inequality: for `1 < p` and `ω ≥ 0` on `J`,
`∑_{k ∈ J} |x(k)| ω(k) ≤ (∑_{k ∈ J} |x(k)|^p ω(k))^{1/p} · ω(J)^{1 - 1/p}`. -/
theorem sum_abs_mul_weight_le_rpow_mul_weightSum {p : ℝ} (hp : 1 < p)
    {ω : ℤ → ℝ} {J : Finset ℤ} (hω : ∀ k ∈ J, 0 ≤ ω k) (x : ℤ → ℝ) :
    ∑ k ∈ J, |x k| * ω k ≤
      (∑ k ∈ J, |x k| ^ p * ω k) ^ (1 / p) * (discreteWeightSum ω J) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div_sub_one hp
  have hinvq : 1 / q = 1 - 1 / p := by
    have h := hpq.inv_add_inv_eq_inv; simp only [one_div] at h ⊢; linarith
  have h1p : (1 / p : ℝ) * p = 1 := one_div_mul_cancel hp0.ne'
  have h1q : (1 / q : ℝ) * q = 1 := one_div_mul_cancel hpq.symm.pos.ne'
  let f : ℤ → ℝ := fun k ↦ |x k| * (ω k) ^ (1 / p)
  let g : ℤ → ℝ := fun k ↦ (ω k) ^ (1 / q)
  have hf : ∀ k ∈ J, 0 ≤ f k := fun k hk ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hω k hk) _)
  have hg : ∀ k ∈ J, 0 ≤ g k := fun k hk ↦ Real.rpow_nonneg (hω k hk) _
  have hfg : ∑ k ∈ J, |x k| * ω k = ∑ k ∈ J, f k * g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    change |x k| * ω k = |x k| * (ω k) ^ (1 / p) * (ω k) ^ (1 / q)
    rw [mul_assoc, ← Real.rpow_add' (hω k hk)]
    · rw [hinvq, add_sub_cancel, Real.rpow_one]
    · rw [hinvq, add_sub_cancel]; exact one_ne_zero
  have hfp : ∑ k ∈ J, f k ^ p = ∑ k ∈ J, |x k| ^ p * ω k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    change (|x k| * (ω k) ^ (1 / p)) ^ p = |x k| ^ p * ω k
    rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (hω k hk) _),
      ← Real.rpow_mul (hω k hk), h1p, Real.rpow_one]
  have hgq : ∑ k ∈ J, g k ^ q = discreteWeightSum ω J := by
    rw [discreteWeightSum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    change ((ω k) ^ (1 / q)) ^ q = ω k
    rw [← Real.rpow_mul (hω k hk), h1q, Real.rpow_one]
  calc
    ∑ k ∈ J, |x k| * ω k = ∑ k ∈ J, f k * g k := hfg
    _ ≤ (∑ k ∈ J, f k ^ p) ^ (1 / p) * (∑ k ∈ J, g k ^ q) ^ (1 / q) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg J hpq hf hg
    _ = (∑ k ∈ J, |x k| ^ p * ω k) ^ (1 / p) * (discreteWeightSum ω J) ^ (1 - 1 / p) := by
      rw [hfp, hgq, hinvq]

/-- Finite weighted Hölder inequality with inverse weight: for `1 < p` and `ω > 0` on `J`,
`∑_{k ∈ J} |x(k)| ≤ (∑_{k ∈ J} |x(k)|^p ω(k))^{1/p} · (∑_{k ∈ J} ω(k)^{-1/(p-1)})^{1 - 1/p}`. -/
theorem sum_abs_le_rpow_mul_inv_weight {p : ℝ} (hp : 1 < p)
    {ω : ℤ → ℝ} {J : Finset ℤ} (hω : ∀ k ∈ J, 0 < ω k) (x : ℤ → ℝ) :
    ∑ k ∈ J, |x k| ≤
      (∑ k ∈ J, |x k| ^ p * ω k) ^ (1 / p) *
        (∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpm1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div_sub_one hp
  have hinvq : 1 / q = 1 - 1 / p := by
    have h := hpq.inv_add_inv_eq_inv; simp only [one_div] at h ⊢; linarith
  have h1p : (1 / p : ℝ) * p = 1 := one_div_mul_cancel hp0.ne'
  have hneg : (-(1 / p) : ℝ) * q = -(1 / (p - 1)) := by dsimp only [q]; field_simp
  let f : ℤ → ℝ := fun k ↦ |x k| * (ω k) ^ (1 / p)
  let g : ℤ → ℝ := fun k ↦ (ω k) ^ (-(1 / p))
  have hf : ∀ k ∈ J, 0 ≤ f k := fun k hk ↦
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hω k hk).le _)
  have hg : ∀ k ∈ J, 0 ≤ g k := fun k hk ↦ Real.rpow_nonneg (hω k hk).le _
  have hfg : ∑ k ∈ J, |x k| = ∑ k ∈ J, f k * g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    change |x k| = |x k| * (ω k) ^ (1 / p) * (ω k) ^ (-(1 / p))
    rw [mul_assoc, ← Real.rpow_add (hω k hk), add_neg_cancel, Real.rpow_zero, mul_one]
  have hfp : ∑ k ∈ J, f k ^ p = ∑ k ∈ J, |x k| ^ p * ω k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    change (|x k| * (ω k) ^ (1 / p)) ^ p = |x k| ^ p * ω k
    rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (hω k hk).le _),
      ← Real.rpow_mul (hω k hk).le, h1p, Real.rpow_one]
  have hgq : ∑ k ∈ J, g k ^ q = ∑ k ∈ J, (ω k) ^ (-(1 / (p - 1))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    change ((ω k) ^ (-(1 / p))) ^ q = (ω k) ^ (-(1 / (p - 1)))
    rw [← Real.rpow_mul (hω k hk).le, hneg]
  calc
    ∑ k ∈ J, |x k| = ∑ k ∈ J, f k * g k := hfg
    _ ≤ (∑ k ∈ J, f k ^ p) ^ (1 / p) * (∑ k ∈ J, g k ^ q) ^ (1 / q) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg J hpq hf hg
    _ = (∑ k ∈ J, |x k| ^ p * ω k) ^ (1 / p) *
          (∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p) := by
      rw [hfp, hgq, hinvq]

/-- Discrete weighted layer-cake (Cavalieri) formula for `ℝ≥0∞`-valued sequences on `ℤ`: for
`p > 0`, `∑_{k ∈ ℤ} f(k)^p ω(k) = ∫_0^∞ p t^{p-1} μ_ω({k ∈ ℤ | t < f(k)}) dt`. -/
theorem tsum_rpow_mul_weight_eq_lintegral {p : ℝ} (hp : 0 < p) (ω : ℤ → ℝ) (f : ℤ → ℝ≥0∞) :
    ∑' k : ℤ, f k ^ p * ENNReal.ofReal (ω k) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) *
          discreteWeightMeasure ω {k : ℤ | ENNReal.ofReal t < f k} := by
  rw [← lintegral_discreteWeightMeasure ω (fun k ↦ f k ^ p),
    TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (discreteWeightMeasure ω)
      (measurable_of_countable f).aemeasurable hp,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [ENNReal.ofReal_mul hp.le, mul_comm (discreteWeightMeasure ω _) _, mul_assoc]

/-- Discrete weighted layer-cake (Cavalieri) formula for the `p`-th power of
`discreteWeightedLpENorm`: for `p > 0`,
`‖x‖_{ℓ^p_ω}^p = ∫_0^∞ p t^{p-1} μ_ω({k ∈ ℤ | t < |x(k)|}) dt`. -/
theorem discreteWeightedLpENorm_rpow_eq_lintegral_distribution
    {p : ℝ} (hp : 0 < p) (ω x : ℤ → ℝ) :
    discreteWeightedLpENorm p ω x ^ p =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) *
          discreteWeightMeasure ω {k : ℤ | t < |x k|} := by
  rw [discreteWeightedLpENorm_rpow_eq_lintegral hp, lintegral_discreteWeightMeasure,
    tsum_rpow_mul_weight_eq_lintegral hp ω (fun k ↦ ENNReal.ofReal |x k|)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  congr 2; ext k
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)

end MeasureTheory
