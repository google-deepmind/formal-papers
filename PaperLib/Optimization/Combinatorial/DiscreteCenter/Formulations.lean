module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Combinatorial.DiscreteCenter.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Discrete $p$-Center Mixed-Integer Linear Programming Formulations

Classical assignment, projected cut, and distance-level mixed-integer linear programming (MILP)
formulations and exactness equivalences for the discrete $p$-center problem over `ℝ`, proved under
standard Lean axioms:

- **Binary indicator summation helpers**: cardinality correspondence `sum_eq_card_filter_of_binary`,
  singleton extraction `existsUnique_eq_one_of_binary_sum_eq_one`, subset inclusion
  `filter_eq_one_subset_of_le`, and one-hot inner-product evaluation
  `sum_mul_eq_of_binary_sum_eq_one`.
- **Classical assignment `(x, y, z)` formulation**:
  `Optimization.DiscreteCenter.IsClassicPCenterFeasible`, exact equivalence with `maxServiceRadius`
  (`IsClassicPCenterFeasible.serviceRadius_le`, `isClassicPCenterFeasible_of_serviceRadius_le`),
  and single-assignment lower-bound lifting `classicPCenter_lift_of_le`.
- **Projected `(y, z)` formulation**: `Optimization.DiscreteCenter.cutRhs`, `cutRhs_max_left`,
  `Optimization.DiscreteCenter.IsProjPCenterFeasible`, binary cut equivalence
  `forall_cutRhs_le_iff_maxServiceRadius_le`, and lifted-distance equivalence
  `forall_lifted_cutRhs_le_iff`.
- **Elloumi–Labbé–Pochet `(y, u, z)` distance-level formulation**:
  `Optimization.DiscreteCenter.IsElloumiPCenterFeasible` and exact projection equivalence
  `exists_u_isElloumiPCenterFeasible_iff`.

## Main declarations

- `Optimization.DiscreteCenter.sum_eq_card_filter_of_binary`,
  `Optimization.DiscreteCenter.existsUnique_eq_one_of_binary_sum_eq_one`,
  `Optimization.DiscreteCenter.filter_eq_one_subset_of_le`
- `Optimization.DiscreteCenter.IsClassicPCenterFeasible`,
  `Optimization.DiscreteCenter.isClassicPCenterFeasible_of_serviceRadius_le`,
  `Optimization.DiscreteCenter.classicPCenter_lift_of_le`
- `Optimization.DiscreteCenter.cutRhs`, `Optimization.DiscreteCenter.cutRhs_max_left`,
  `Optimization.DiscreteCenter.IsProjPCenterFeasible`,
  `Optimization.DiscreteCenter.forall_cutRhs_le_iff_maxServiceRadius_le`,
  `Optimization.DiscreteCenter.forall_lifted_cutRhs_le_iff`
- `Optimization.DiscreteCenter.IsElloumiPCenterFeasible`,
  `Optimization.DiscreteCenter.exists_u_isElloumiPCenterFeasible_iff`

## References

* Christof Brandstetter, Markus Sinnl, *Mixed-integer linear programming approaches for nested
  $p$-center problems with absolute and relative regret objectives*, arXiv:2409.11346 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.DiscreteCenter

open Optimization

/-! ### Binary indicator summation helpers -/

section BinarySumHelpers

/-- A binary vector `y : κ → ℝ` sums to the cardinality of `{j | y j = 1}`. -/
theorem sum_eq_card_filter_of_binary {κ : Type*} [Fintype κ] {y : κ → ℝ}
    (hy : ∀ j, IsBinary (y j)) :
    ∑ j : κ, y j = ((Finset.univ.filter (fun j ↦ y j = 1)).card : ℝ) := by
  classical
  have hPart : (∑ j : κ, y j) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ y j = 1), y j +
        ∑ j ∈ Finset.univ.filter (fun j ↦ y j ≠ 1), y j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ y j = 1) y]
  rw [hPart]
  have hOnes : ∑ j ∈ Finset.univ.filter (fun j ↦ y j = 1), y j =
      ((Finset.univ.filter (fun j ↦ y j = 1)).card : ℝ) := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j ↦ y j = 1), y j
        = ∑ _j ∈ Finset.univ.filter (fun j ↦ y j = 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun _ hj ↦ (Finset.mem_filter.mp hj).2
      _ = ((Finset.univ.filter (fun j ↦ y j = 1)).card : ℝ) := by simp
  have hZeros : ∑ j ∈ Finset.univ.filter (fun j ↦ y j ≠ 1), y j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (hy j).eq_zero_of_ne_one (Finset.mem_filter.mp hj).2
  rw [hOnes, hZeros, add_zero]

/-- If `y : κ → ℝ` is binary and `∑ j, y j = (p : ℝ)`, then `{j | y j = 1}` has card `p`. -/
theorem card_filter_eq_of_binary_sum_eq {κ : Type*} [Fintype κ] {y : κ → ℝ} {p : ℕ}
    (hy : ∀ j, IsBinary (y j)) (hSum : ∑ j : κ, y j = (p : ℝ)) :
    (Finset.univ.filter (fun j ↦ y j = 1)).card = p := by
  have hCast : ((Finset.univ.filter (fun j ↦ y j = 1)).card : ℝ) = (p : ℝ) := by
    rw [← sum_eq_card_filter_of_binary hy, hSum]
  exact Nat.cast_injective hCast

/-- A binary vector `x : κ → ℝ` summing to `1` has a unique entry equal to `1` and all other
entries equal to `0`. -/
theorem existsUnique_eq_one_of_binary_sum_eq_one {κ : Type*} [Fintype κ] {x : κ → ℝ}
    (hx : ∀ j, IsBinary (x j)) (hSum : ∑ j : κ, x j = 1) :
    ∃! j : κ, x j = 1 := by
  have hCard : (Finset.univ.filter (fun j ↦ x j = 1)).card = 1 :=
    card_filter_eq_of_binary_sum_eq hx (by simpa using hSum)
  obtain ⟨j₀, hj₀Eq⟩ := Finset.card_eq_one.mp hCard
  have hj₀Mem : j₀ ∈ Finset.univ.filter (fun j ↦ x j = 1) := by
    rw [hj₀Eq]
    exact Finset.mem_singleton_self j₀
  refine ⟨j₀, (Finset.mem_filter.mp hj₀Mem).2, fun j hj ↦ ?_⟩
  have hjMem : j ∈ Finset.univ.filter (fun j ↦ x j = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  rw [hj₀Eq, Finset.mem_singleton] at hjMem
  exact hjMem

/-- Monotone inequality `y₀ j ≤ y₁ j` between binary indicators yields subset inclusion. -/
theorem filter_eq_one_subset_of_le {κ : Type*} [Fintype κ] {y₀ y₁ : κ → ℝ}
    (h₁ : ∀ j, IsBinary (y₁ j)) (hle : ∀ j, y₀ j ≤ y₁ j) :
    Finset.univ.filter (fun j ↦ y₀ j = 1) ⊆ Finset.univ.filter (fun j ↦ y₁ j = 1) := by
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have h1 := hle j
  rw [hj] at h1
  rcases h₁ j with hZero | hOne
  · linarith
  · exact hOne

/-- If `x : κ → ℝ` is binary with `∑ j, x j = 1` and `x j₀ = 1`, then `∑ j, f j * x j = f j₀`. -/
theorem sum_mul_eq_of_binary_sum_eq_one {κ : Type*} [Fintype κ] {x : κ → ℝ} {j₀ : κ}
    (hx : ∀ j, IsBinary (x j)) (hSum : ∑ j : κ, x j = 1) (hj₀ : x j₀ = 1) (f : κ → ℝ) :
    ∑ j : κ, f j * x j = f j₀ := by
  obtain ⟨_, _, hUniq⟩ := existsUnique_eq_one_of_binary_sum_eq_one hx hSum
  rw [Finset.sum_eq_single j₀]
  · rw [hj₀, mul_one]
  · intro j _ hne
    have hZero : x j = 0 := (hx j).eq_zero_of_ne_one fun hj1 ↦
      hne ((hUniq j hj1).trans (hUniq j₀ hj₀).symm)
    rw [hZero, mul_zero]
  · intro hAbs; exact absurd (Finset.mem_univ j₀) hAbs

end BinarySumHelpers

/-! ### Classical assignment $(x, y, z)$ formulation -/

section ClassicPCenter

/-- Feasibility predicate for the classical $(x, y, z)$ MILP formulation of discrete $p$CP. -/
def IsClassicPCenterFeasible {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) (p : ℕ)
    (x : ι → κ → ℝ) (y : κ → ℝ) (z : ℝ) : Prop :=
  (∑ j : κ, y j = (p : ℝ)) ∧
    (∀ i : ι, ∑ j : κ, x i j = 1) ∧
    (∀ i : ι, ∀ j : κ, x i j ≤ y j) ∧
    (∀ i : ι, ∑ j : κ, d i j * x i j ≤ z) ∧
    (∀ i : ι, ∀ j : κ, IsBinary (x i j)) ∧
    (∀ j : κ, IsBinary (y j)) ∧
    0 ≤ z

theorem isClassicPCenterFeasible_def {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ)
    (p : ℕ) (x : ι → κ → ℝ) (y : κ → ℝ) (z : ℝ) :
    IsClassicPCenterFeasible d p x y z =
      ((∑ j : κ, y j = (p : ℝ)) ∧
        (∀ i : ι, ∑ j : κ, x i j = 1) ∧
        (∀ i : ι, ∀ j : κ, x i j ≤ y j) ∧
        (∀ i : ι, ∑ j : κ, d i j * x i j ≤ z) ∧
        (∀ i : ι, ∀ j : κ, IsBinary (x i j)) ∧
        (∀ j : κ, IsBinary (y j)) ∧
        0 ≤ z) := by rfl

@[simp, grind =]
theorem isClassicPCenterFeasible_iff {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ)
    (p : ℕ) (x : ι → κ → ℝ) (y : κ → ℝ) (z : ℝ) :
    IsClassicPCenterFeasible d p x y z ↔
      (∑ j : κ, y j = (p : ℝ)) ∧
        (∀ i : ι, ∑ j : κ, x i j = 1) ∧
        (∀ i : ι, ∀ j : κ, x i j ≤ y j) ∧
        (∀ i : ι, ∑ j : κ, d i j * x i j ≤ z) ∧
        (∀ i : ι, ∀ j : κ, IsBinary (x i j)) ∧
        (∀ j : κ, IsBinary (y j)) ∧
        0 ≤ z := by rfl

/-- Every classical `(x, y, z)` feasible solution extracts an open facility set `S` of card `p`
whose `maxServiceRadius` is at most `z`. -/
theorem IsClassicPCenterFeasible.serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {p : ℕ} {x : ι → κ → ℝ} {y : κ → ℝ} {z : ℝ}
    (hp : 0 < p) (h : IsClassicPCenterFeasible d p x y z) :
    ∃ hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)),
      maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) (hS.nonempty hp) ≤ z := by
  rcases (isClassicPCenterFeasible_iff d p x y z).mp h with
    ⟨hCardY, hAssign, hOpen, hPush, hxBin, hyBin, _⟩
  have hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)) :=
    (isPCenterFeasible_iff _ _ _).mpr
      ⟨Finset.subset_univ _, card_filter_eq_of_binary_sum_eq hyBin hCardY⟩
  refine ⟨hS, ?_⟩
  rw [maxServiceRadius_def, serviceRadius_le_iff]
  intro i _
  obtain ⟨j₀, hj₀, _⟩ := existsUnique_eq_one_of_binary_sum_eq_one (hxBin i) (hAssign i)
  have hy₁ : y j₀ = 1 := by
    have hle := hOpen i j₀
    rw [hj₀] at hle
    rcases hyBin j₀ with h0 | h1
    · linarith
    · exact h1
  refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hy₁⟩, ?_⟩
  have hSumEq := sum_mul_eq_of_binary_sum_eq_one (hxBin i) (hAssign i) hj₀ (fun j ↦ d i j)
  linarith [hPush i]

/-- Every `p`-center feasible set `S` with `maxServiceRadius d S hS ≤ z` and `0 ≤ z` lifts to a
feasible `(x, y, z)` solution of the classical formulation. -/
theorem isClassicPCenterFeasible_of_serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {p : ℕ} (hp : 0 < p) {S : Finset κ}
    (hS : IsPCenterFeasible Finset.univ p S) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : maxServiceRadius d S (hS.nonempty hp) ≤ z) :
    ∃ x : ι → κ → ℝ, ∃ y : κ → ℝ,
      IsClassicPCenterFeasible d p x y z ∧
        (Finset.univ.filter (fun j ↦ y j = 1) = S) := by
  classical
  have hSn : S.Nonempty := hS.nonempty hp
  let jMin : ι → κ := fun i ↦ (exists_mem_assignedDist_eq d hSn i).choose
  have hjMinSpec : ∀ i : ι, jMin i ∈ S ∧ assignedDist d S hSn i = d i (jMin i) :=
    fun i ↦ (exists_mem_assignedDist_eq d hSn i).choose_spec
  let y : κ → ℝ := fun j ↦ if j ∈ S then 1 else 0
  let x : ι → κ → ℝ := fun i j ↦ if j = jMin i then 1 else 0
  have hyBin : ∀ j, IsBinary (y j) := fun j ↦ isBinary_ite (j ∈ S)
  have hxBin : ∀ i j, IsBinary (x i j) := fun i j ↦ isBinary_ite (j = jMin i)
  have hFilter : Finset.univ.filter (fun j ↦ y j = 1) = S := by
    ext j
    simp [y]
  refine ⟨x, y, (isClassicPCenterFeasible_iff d p x y z).mpr ⟨?_, ?_, ?_, ?_, hxBin, hyBin, hz0⟩,
    hFilter⟩
  · rw [sum_eq_card_filter_of_binary hyBin, hFilter, hS.card_eq]
  · intro i
    simp [x]
  · intro i j
    dsimp [x, y]
    split_ifs with hj1 hj2 hj2
    · exact le_rfl
    · exact absurd (hj1 ▸ (hjMinSpec i).1) hj2
    · exact zero_le_one
    · exact le_rfl
  · intro i
    have hEq : ∑ j : κ, d i j * x i j = d i (jMin i) := by
      simp [x]
    rw [hEq, ← (hjMinSpec i).2]
    exact le_trans (assignedDist_le_maxServiceRadius hSn i) hz

/-- Single-assignment lifting inequality: for binary assignment `xRow` summing to `1`, if
`∑ j, dRow j * xRow j ≤ z` and `lb ≤ z`, then `∑ j, max lb (dRow j) * xRow j ≤ z`. -/
theorem classicPCenter_lift_of_le {κ : Type*} [Fintype κ] {dRow : κ → ℝ} {xRow : κ → ℝ}
    {lb z : ℝ} (hxBin : ∀ j, IsBinary (xRow j)) (hSum : ∑ j : κ, xRow j = 1)
    (hPush : ∑ j : κ, dRow j * xRow j ≤ z) (hLb : lb ≤ z) :
    ∑ j : κ, max lb (dRow j) * xRow j ≤ z := by
  obtain ⟨j₀, hj₀, _⟩ := existsUnique_eq_one_of_binary_sum_eq_one hxBin hSum
  rw [sum_mul_eq_of_binary_sum_eq_one hxBin hSum hj₀ (fun j ↦ max lb (dRow j))]
  rw [sum_mul_eq_of_binary_sum_eq_one hxBin hSum hj₀ dRow] at hPush
  exact max_le hLb hPush

end ClassicPCenter

/-! ### Projected $(y, z)$ formulation -/

section ProjectedPCenter

/-- Right-hand side of the projected cut for cost vector `c : κ → ℝ` at facility `j`:
`c j - ∑_{j' : c j' < c j} (c j - c j') * y j'`. -/
noncomputable def cutRhs {κ : Type*} [Fintype κ] (c : κ → ℝ) (y : κ → ℝ) (j : κ) : ℝ :=
  by
    classical
    exact c j - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < c j), (c j - c j') * y j'

theorem cutRhs_def {κ : Type*} [Fintype κ] (c : κ → ℝ) (y : κ → ℝ) (j : κ) :
    cutRhs c y j =
      by
        classical
        exact c j - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < c j), (c j - c j') * y j' := by rfl

/-- Truncating costs below `lb` preserves the strict-comparison summation set in `cutRhs`, so the
lifted sum over `{j' | c j' < c j}` equals `cutRhs (fun j' ↦ max lb (c j')) y j`. -/
theorem cutRhs_max_left {κ : Type*} [Fintype κ] (lb : ℝ) (c : κ → ℝ) (y : κ → ℝ) (j : κ) :
    cutRhs (fun j' ↦ max lb (c j')) y j =
      max lb (c j) -
        ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ c j' < c j),
          (max lb (c j) - max lb (c j')) * y j' := by
  classical
  rw [cutRhs_def]
  congr 1
  by_cases hcj : c j ≤ lb
  · have hMax : max lb (c j) = lb := max_eq_left hcj
    have hLhsZero :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ max lb (c j') < max lb (c j)),
          (max lb (c j) - max lb (c j')) * y j' = 0 := by
      refine Finset.sum_eq_zero fun j' hj' ↦ ?_
      have hLt := (Finset.mem_filter.mp hj').2
      rw [hMax] at hLt
      exact absurd (le_max_left lb (c j')) (not_le_of_gt hLt)
    have hRhsZero :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < c j),
          (max lb (c j) - max lb (c j')) * y j' = 0 := by
      refine Finset.sum_eq_zero fun j' hj' ↦ ?_
      have hLt := (Finset.mem_filter.mp hj').2
      have hMax' : max lb (c j') = lb := max_eq_left (le_trans hLt.le hcj)
      rw [hMax, hMax', sub_self, zero_mul]
    rw [hLhsZero, hRhsZero]
  · have hLbLt : lb < c j := lt_of_not_ge hcj
    have hFiltEq :
        Finset.univ.filter (fun j' ↦ max lb (c j') < max lb (c j)) =
          Finset.univ.filter (fun j' ↦ c j' < c j) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_eq_right hLbLt.le]
      exact ⟨fun h ↦ lt_of_le_of_lt (le_max_right lb (c j')) h, fun h ↦ max_lt hLbLt h⟩
    rw [hFiltEq]

/-- Master binary cut equivalence: for binary `y : κ → ℝ` with nonempty support `S`,
`∀ i j, cutRhs (c i) y j ≤ z` holds if and only if `maxServiceRadius c S hS ≤ z`. -/
theorem forall_cutRhs_le_iff_maxServiceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {c : ι → κ → ℝ} {y : κ → ℝ} (hy : ∀ j, IsBinary (y j))
    (hS : (Finset.univ.filter (fun j ↦ y j = 1)).Nonempty) {z : ℝ} :
    (∀ i : ι, ∀ j : κ, cutRhs (c i) y j ≤ z) ↔
      maxServiceRadius c (Finset.univ.filter (fun j ↦ y j = 1)) hS ≤ z := by
  classical
  let S := Finset.univ.filter (fun j ↦ y j = 1)
  change (∀ i j, cutRhs (c i) y j ≤ z) ↔ maxServiceRadius c S hS ≤ z
  constructor
  · intro hCut
    rw [maxServiceRadius_def, serviceRadius_le_iff]
    intro i _
    obtain ⟨j₀, hj₀, hEq⟩ := exists_mem_assignedDist_eq c hS i
    refine ⟨j₀, hj₀, ?_⟩
    have hSumZero :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c i j' < c i j₀), (c i j₀ - c i j') * y j' = 0 := by
      refine Finset.sum_eq_zero fun j' hj' ↦ ?_
      have hLt : c i j' < c i j₀ := (Finset.mem_filter.mp hj').2
      have hj'NotS : j' ∉ S := fun hMem ↦ by
        have hLe := assignedDist_le (d := c) (i := i) hS hMem
        rw [hEq] at hLe
        exact not_le_of_gt hLt hLe
      have hy0 : y j' = 0 := (hy j').eq_zero_of_ne_one fun h1 ↦
        hj'NotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j', h1⟩)
      rw [hy0, mul_zero]
    have hCut0 := hCut i j₀
    rw [cutRhs_def] at hCut0
    change c i j₀ -
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c i j' < c i j₀), (c i j₀ - c i j') * y j' ≤ z
      at hCut0
    rw [hSumZero, sub_zero] at hCut0
    exact hCut0
  · intro hRad i j
    have hmLe : assignedDist c S hS i ≤ z :=
      le_trans (assignedDist_le_maxServiceRadius hS i) hRad
    obtain ⟨j₀, hj₀, hEq⟩ := exists_mem_assignedDist_eq c hS i
    have hmEq : assignedDist c S hS i = c i j₀ := hEq
    have hNonneg : ∀ j' ∈ Finset.univ.filter (fun j' ↦ c i j' < c i j),
        0 ≤ (c i j - c i j') * y j' := fun j' hj' ↦
      mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj').2.le) (hy j').nonneg
    rw [cutRhs_def]
    change c i j -
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c i j' < c i j), (c i j - c i j') * y j' ≤ z
    by_cases hCmp : c i j ≤ c i j₀
    · have hSumNonneg :
          0 ≤ ∑ j' ∈ Finset.univ.filter (fun j' ↦ c i j' < c i j), (c i j - c i j') * y j' :=
        Finset.sum_nonneg hNonneg
      linarith
    · have hj₀Mem : j₀ ∈ Finset.univ.filter (fun j' ↦ c i j' < c i j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, lt_of_not_ge hCmp⟩
      have hj₀Term : (c i j - c i j₀) * y j₀ = c i j - c i j₀ := by
        have hy1 : y j₀ = 1 := (Finset.mem_filter.mp hj₀).2
        rw [hy1, mul_one]
      have hTermLe :
          c i j - c i j₀ ≤
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ c i j' < c i j), (c i j - c i j') * y j' := by
        rw [← hj₀Term]
        exact Finset.single_le_sum hNonneg hj₀Mem
      linarith

/-- Lifted binary cut equivalence: for binary `y` with nonempty support `S`, the lifted cuts
`cutRhs (fun j' ↦ max lb (d i j')) y j ≤ z` hold for all `i, j` iff `lb ≤ z` and
`maxServiceRadius d S hS ≤ z`. -/
theorem forall_lifted_cutRhs_le_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} {lb : ℝ} {y : κ → ℝ} (hy : ∀ j, IsBinary (y j))
    (hS : (Finset.univ.filter (fun j ↦ y j = 1)).Nonempty) {z : ℝ} :
    (∀ i : ι, ∀ j : κ, cutRhs (fun j' ↦ max lb (d i j')) y j ≤ z) ↔
      lb ≤ z ∧ maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) hS ≤ z := by
  rw [forall_cutRhs_le_iff_maxServiceRadius_le hy hS, maxServiceRadius_def,
    serviceRadius_max_left, max_le_iff, maxServiceRadius_def]

/-- Feasibility predicate for the projected `(y, z)` MILP formulation of discrete $p$CP. -/
def IsProjPCenterFeasible {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) (p : ℕ)
    (y : κ → ℝ) (z : ℝ) : Prop :=
  (∑ j : κ, y j = (p : ℝ)) ∧
    (∀ i : ι, ∀ j : κ, cutRhs (d i) y j ≤ z) ∧
    (∀ j : κ, IsBinary (y j)) ∧
    0 ≤ z

theorem isProjPCenterFeasible_def {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) (p : ℕ)
    (y : κ → ℝ) (z : ℝ) :
    IsProjPCenterFeasible d p y z =
      ((∑ j : κ, y j = (p : ℝ)) ∧
        (∀ i : ι, ∀ j : κ, cutRhs (d i) y j ≤ z) ∧
        (∀ j : κ, IsBinary (y j)) ∧
        0 ≤ z) := by rfl

@[simp, grind =]
theorem isProjPCenterFeasible_iff {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) (p : ℕ)
    (y : κ → ℝ) (z : ℝ) :
    IsProjPCenterFeasible d p y z ↔
      (∑ j : κ, y j = (p : ℝ)) ∧
        (∀ i : ι, ∀ j : κ, cutRhs (d i) y j ≤ z) ∧
        (∀ j : κ, IsBinary (y j)) ∧
        0 ≤ z := by rfl

/-- Projected `(y, z)` feasibility equivalence with `maxServiceRadius d S hS ≤ z`. -/
theorem isProjPCenterFeasible_iff_serviceRadius {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {p : ℕ} (hp : 0 < p) {y : κ → ℝ}
    (hy : ∀ j, IsBinary (y j)) (hSum : ∑ j : κ, y j = (p : ℝ)) {z : ℝ} (hz0 : 0 ≤ z) :
    IsProjPCenterFeasible d p y z ↔
      ∃ hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)),
        maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) (hS.nonempty hp) ≤ z := by
  have hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)) :=
    (isPCenterFeasible_iff _ _ _).mpr
      ⟨Finset.subset_univ _, card_filter_eq_of_binary_sum_eq hy hSum⟩
  have hSn := hS.nonempty hp
  rw [isProjPCenterFeasible_iff]
  refine ⟨fun ⟨_, hCut, _, _⟩ ↦ ⟨hS, (forall_cutRhs_le_iff_maxServiceRadius_le hy hSn).mp hCut⟩,
    fun ⟨_, hRad⟩ ↦ ⟨hSum, (forall_cutRhs_le_iff_maxServiceRadius_le hy hSn).mpr hRad, hy, hz0⟩⟩

/-- Every projected `(y, z)` feasible solution gives `maxServiceRadius ≤ z` for `S`. -/
theorem IsProjPCenterFeasible.serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {p : ℕ} {y : κ → ℝ} {z : ℝ} (hp : 0 < p)
    (h : IsProjPCenterFeasible d p y z) :
    ∃ hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)),
      maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) (hS.nonempty hp) ≤ z := by
  rw [isProjPCenterFeasible_iff] at h
  exact (isProjPCenterFeasible_iff_serviceRadius hp h.2.2.1 h.1 h.2.2.2).mp
    ((isProjPCenterFeasible_iff d p y z).mpr h)

/-- Any `p`-center feasible `S` with `maxServiceRadius d S hS ≤ z` and `0 ≤ z` induces a feasible
`(y, z)` solution of the projected formulation. -/
theorem isProjPCenterFeasible_of_serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {p : ℕ} (hp : 0 < p) {S : Finset κ}
    (hS : IsPCenterFeasible Finset.univ p S) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : maxServiceRadius d S (hS.nonempty hp) ≤ z) :
    ∃ y : κ → ℝ, IsProjPCenterFeasible d p y z ∧ Finset.univ.filter (fun j ↦ y j = 1) = S := by
  classical
  let y : κ → ℝ := fun j ↦ if j ∈ S then 1 else 0
  have hyBin : ∀ j, IsBinary (y j) := fun j ↦ isBinary_ite (j ∈ S)
  have hFilter : Finset.univ.filter (fun j ↦ y j = 1) = S := by
    ext j; simp [y]
  have hSum : ∑ j : κ, y j = (p : ℝ) := by
    rw [sum_eq_card_filter_of_binary hyBin, hFilter, hS.card_eq]
  refine ⟨y, ?_, hFilter⟩
  rw [isProjPCenterFeasible_iff_serviceRadius hp hyBin hSum hz0]
  have hS' : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)) := by
    rwa [hFilter]
  refine ⟨hS', ?_⟩
  simpa [hFilter] using hz

end ProjectedPCenter

/-! ### Elloumi–Labbé–Pochet $(y, u, z)$ distance-level formulation -/

section ElloumiPCenter

/-- Feasibility predicate for the Elloumi–Labbé–Pochet $(y, u, z)$ distance-level MILP
formulation of discrete $p$CP on nonempty finite `ι` and `κ`. -/
def IsElloumiPCenterFeasible {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (d : ι → κ → ℝ) (p : ℕ) (y : κ → ℝ)
    (u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : ℝ) : Prop :=
  (∑ j : κ, y j = (p : ℝ)) ∧
    (prevDist d Finset.univ Finset.univ
        ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
      ∑ k : Fin (distFinset d Finset.univ Finset.univ).card,
        (distOrderEmb d Finset.univ Finset.univ k - prevDist d Finset.univ Finset.univ k) *
          u k ≤ z) ∧
    (∀ i : ι, ∀ k : Fin (distFinset d Finset.univ Finset.univ).card,
      (k ∈ custDistIndices d Finset.univ Finset.univ i ∨
        k.val + 1 = (distFinset d Finset.univ Finset.univ).card) →
      1 ≤ u k +
        ∑ j ∈ @Finset.univ κ _ |>.filter
          (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y j) ∧
    (∀ k : Fin (distFinset d Finset.univ Finset.univ).card,
      ∀ hNext : k.val + 1 < (distFinset d Finset.univ Finset.univ).card,
      u ⟨k.val + 1, hNext⟩ ≤ u k) ∧
    (∀ j : κ, IsBinary (y j)) ∧
    (∀ k : Fin (distFinset d Finset.univ Finset.univ).card, IsBinary (u k))

theorem isElloumiPCenterFeasible_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (d : ι → κ → ℝ) (p : ℕ) (y : κ → ℝ)
    (u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : ℝ) :
    IsElloumiPCenterFeasible d p y u z =
      ((∑ j : κ, y j = (p : ℝ)) ∧
        (prevDist d Finset.univ Finset.univ
            ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
          ∑ k : Fin (distFinset d Finset.univ Finset.univ).card,
            (distOrderEmb d Finset.univ Finset.univ k - prevDist d Finset.univ Finset.univ k) *
              u k ≤ z) ∧
        (∀ i : ι, ∀ k : Fin (distFinset d Finset.univ Finset.univ).card,
          (k ∈ custDistIndices d Finset.univ Finset.univ i ∨
            k.val + 1 = (distFinset d Finset.univ Finset.univ).card) →
          1 ≤ u k +
            ∑ j ∈ @Finset.univ κ _ |>.filter
              (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y j) ∧
        (∀ k : Fin (distFinset d Finset.univ Finset.univ).card,
          ∀ hNext : k.val + 1 < (distFinset d Finset.univ Finset.univ).card,
          u ⟨k.val + 1, hNext⟩ ≤ u k) ∧
        (∀ j : κ, IsBinary (y j)) ∧
        (∀ k : Fin (distFinset d Finset.univ Finset.univ).card, IsBinary (u k))) := by rfl

@[simp, grind =]
theorem isElloumiPCenterFeasible_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (d : ι → κ → ℝ) (p : ℕ) (y : κ → ℝ)
    (u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : ℝ) :
    IsElloumiPCenterFeasible d p y u z ↔
      (∑ j : κ, y j = (p : ℝ)) ∧
        (prevDist d Finset.univ Finset.univ
            ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
          ∑ k : Fin (distFinset d Finset.univ Finset.univ).card,
            (distOrderEmb d Finset.univ Finset.univ k - prevDist d Finset.univ Finset.univ k) *
              u k ≤ z) ∧
        (∀ i : ι, ∀ k : Fin (distFinset d Finset.univ Finset.univ).card,
          (k ∈ custDistIndices d Finset.univ Finset.univ i ∨
            k.val + 1 = (distFinset d Finset.univ Finset.univ).card) →
          1 ≤ u k +
            ∑ j ∈ @Finset.univ κ _ |>.filter
              (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y j) ∧
        (∀ k : Fin (distFinset d Finset.univ Finset.univ).card,
          ∀ hNext : k.val + 1 < (distFinset d Finset.univ Finset.univ).card,
          u ⟨k.val + 1, hNext⟩ ≤ u k) ∧
        (∀ j : κ, IsBinary (y j)) ∧
        (∀ k : Fin (distFinset d Finset.univ Finset.univ).card, IsBinary (u k)) := by rfl

/-- Downward step inequality `u ⟨k + 1, _⟩ ≤ u k` implies `Antitone u`. -/
theorem antitone_of_succ_le {K : ℕ} {u : Fin K → ℝ}
    (h : ∀ k : Fin K, ∀ hNext : k.val + 1 < K, u ⟨k.val + 1, hNext⟩ ≤ u k) :
    Antitone u := by
  intro k₁ k₂ h₁₂
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k₂.val = k₁.val + m := ⟨k₂.val - k₁.val, by omega⟩
  induction m generalizing k₂ with
  | zero =>
    have hEq : k₂ = k₁ := Fin.ext (by omega)
    subst hEq
    exact le_rfl
  | succ m ih =>
    let prev : Fin K := ⟨k₂.val - 1, by omega⟩
    have hStep := h prev (by dsimp [prev]; omega)
    have hEq : (⟨prev.val + 1, by dsimp [prev]; omega⟩ : Fin K) = k₂ :=
      Fin.ext (by dsimp [prev]; omega)
    rw [hEq] at hStep
    exact le_trans hStep (ih (Fin.mk_le_mk.mpr (by omega)) (by dsimp [prev]; omega))

/-- For every Elloumi–Labbé–Pochet feasible solution `(y, u, z)`, any `k` with
`D k ≤ maxServiceRadius d S hS` must satisfy `u k = 1`. -/
theorem IsElloumiPCenterFeasible.u_eq_one_of_le_serviceRadius {ι κ : Type*} [Fintype ι]
    [Nonempty ι] [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} {p : ℕ} (hp : 0 < p) {y : κ → ℝ}
    {u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ} {z : ℝ}
    (h : IsElloumiPCenterFeasible d p y u z)
    (hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)))
    {k : Fin (distFinset d Finset.univ Finset.univ).card}
    (hkLe : distOrderEmb d Finset.univ Finset.univ k ≤
      maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) (hS.nonempty hp)) :
    u k = 1 := by
  classical
  rw [isElloumiPCenterFeasible_iff] at h
  rcases h with ⟨_, _, hCover, hNest, hyBin, huBin⟩
  let I : Finset ι := Finset.univ
  let J : Finset κ := Finset.univ
  let D := distOrderEmb d I J
  let S := Finset.univ.filter (fun j ↦ y j = 1)
  have hSn := hS.nonempty hp
  obtain ⟨iStar, _, hAssEq⟩ :=
    exists_mem_serviceRadius_eq_assignedDist d Finset.univ_nonempty hSn
  obtain ⟨jStar, _, hjStarEq⟩ := exists_mem_assignedDist_eq d hSn iStar
  have hRadEq : maxServiceRadius d S hSn = d iStar jStar := by
    rw [maxServiceRadius_def, hAssEq, hjStarEq]
  obtain ⟨kStar, hkStar⟩ :=
    exists_distOrderEmb_eq (mem_distFinset_iff.mpr
      ⟨iStar, Finset.mem_univ _, jStar, Finset.mem_univ _, hRadEq.symm⟩)
  have hkMem : kStar ∈ custDistIndices d I J iStar :=
    mem_custDistIndices_iff.mpr ⟨jStar, Finset.mem_univ _, (hkStar.trans hRadEq).symm⟩
  have hSumZero :
      ∑ j ∈ Finset.univ.filter (fun j ↦ d iStar j < D kStar), y j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hLt := (Finset.mem_filter.mp hj).2
    have hNotS : j ∉ S := fun hMem ↦ by
      have hAss := assignedDist_le (d := d) (i := iStar) hSn hMem
      rw [hjStarEq, ← hRadEq, ← hkStar] at hAss
      exact not_lt_of_ge hAss hLt
    exact (hyBin j).eq_zero_of_ne_one fun h1 ↦
      hNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
  have hCovStar := hCover iStar kStar (Or.inl hkMem)
  have huStar : u kStar = 1 := by
    have hCov' : 1 ≤ u kStar +
        ∑ j ∈ Finset.univ.filter (fun j ↦ d iStar j < D kStar), y j := by
      simpa using hCovStar
    rw [hSumZero, add_zero] at hCov'
    rcases huBin kStar with h0 | h1
    · linarith
    · exact h1
  have hkLeStar : k ≤ kStar := by
    rw [← (distOrderEmb d I J).le_iff_le]
    exact hkLe.trans (by rw [hkStar])
  have hAnti := antitone_of_succ_le hNest
  have huGe := huStar ▸ hAnti hkLeStar
  rcases huBin k with h0 | h1
  · linarith
  · exact h1

/-- Nonnegative distances force `0 ≤ z` for every Elloumi–Labbé–Pochet feasible solution. -/
theorem IsElloumiPCenterFeasible.z_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {p : ℕ}
    {y : κ → ℝ} {u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ} {z : ℝ}
    (h : IsElloumiPCenterFeasible d p y u z) : 0 ≤ z := by
  rw [isElloumiPCenterFeasible_iff] at h
  rcases h with ⟨_, hPush, _, _, _, huBin⟩
  have hTermNonneg : ∀ k : Fin (distFinset d Finset.univ Finset.univ).card,
      0 ≤ (distOrderEmb d Finset.univ Finset.univ k -
        prevDist d Finset.univ Finset.univ k) * u k := fun k ↦
    mul_nonneg (sub_nonneg.mpr (prevDist_le_distOrderEmb (fun i _ j _ ↦ hd i j) k))
      (huBin k).nonneg
  have hSumNonneg := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hTermNonneg k
  rw [prevDist_zero] at hPush
  linarith

/-- Every Elloumi–Labbé–Pochet feasible solution `(y, u, z)` with nonnegative distances satisfies
`maxServiceRadius d S hS ≤ z` for `S = {j | y j = 1}`. -/
theorem IsElloumiPCenterFeasible.serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {p : ℕ}
    (hp : 0 < p) {y : κ → ℝ} {u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ} {z : ℝ}
    (h : IsElloumiPCenterFeasible d p y u z) :
    ∃ hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)),
      maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) (hS.nonempty hp) ≤ z := by
  have hIff := (isElloumiPCenterFeasible_iff d p y u z).mp h
  rcases hIff with ⟨hCardY, hPush, _, _, hyBin, huBin⟩
  let I : Finset ι := Finset.univ
  let J : Finset κ := Finset.univ
  let K := (distFinset d I J).card
  let D := distOrderEmb d I J
  let hKPos : 0 < K := (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos
  let S := Finset.univ.filter (fun j ↦ y j = 1)
  have hS : IsPCenterFeasible Finset.univ p S :=
    (isPCenterFeasible_iff _ _ _).mpr
      ⟨Finset.subset_univ _, card_filter_eq_of_binary_sum_eq hyBin hCardY⟩
  refine ⟨hS, ?_⟩
  have hSn := hS.nonempty hp
  obtain ⟨kStar, hkStar⟩ :=
    exists_distOrderEmb_eq_serviceRadius d Finset.univ_nonempty hSn (Finset.subset_univ _)
  have hTermNonneg : ∀ k : Fin K, 0 ≤ (D k - prevDist d I J k) * u k := fun k ↦
    mul_nonneg (sub_nonneg.mpr (prevDist_le_distOrderEmb
      (fun i _ j _ ↦ hd i j) k)) (huBin k).nonneg
  let zeroK : Fin K := ⟨0, hKPos⟩
  have hZeroLe : zeroK ≤ kStar := Nat.zero_le kStar.val
  have hIccLe :
      ∑ k ∈ Finset.Icc zeroK kStar, (D k - prevDist d I J k) * u k ≤
        ∑ k : Fin K, (D k - prevDist d I J k) * u k :=
    Finset.sum_le_univ_sum_of_nonneg hTermNonneg
  have hIccEq :
      ∑ k ∈ Finset.Icc zeroK kStar, (D k - prevDist d I J k) * u k =
        ∑ k ∈ Finset.Icc zeroK kStar, (D k - prevDist d I J k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkLe : k ≤ kStar := (Finset.mem_Icc.mp hk).2
    have hDkLe : D k ≤ maxServiceRadius d S hSn := by
      rw [maxServiceRadius_def, ← hkStar]
      exact (distOrderEmb_strictMono d I J).monotone hkLe
    rw [h.u_eq_one_of_le_serviceRadius hp hS hDkLe, mul_one]
  calc
    maxServiceRadius d S hSn
      = D kStar := by rw [maxServiceRadius_def, hkStar]
    _ = prevDist d I J zeroK + ∑ k ∈ Finset.Icc zeroK kStar, (D k - prevDist d I J k) :=
        (prevDist_add_sum_sub_eq_distOrderEmb d I J hZeroLe).symm
    _ = prevDist d I J zeroK + ∑ k ∈ Finset.Icc zeroK kStar, (D k - prevDist d I J k) * u k := by
        rw [hIccEq]
    _ ≤ prevDist d I J zeroK + ∑ k : Fin K, (D k - prevDist d I J k) * u k :=
        add_le_add le_rfl hIccLe
    _ ≤ z := hPush

/-- Any `p`-center feasible set `S` with `maxServiceRadius d S hS ≤ z` lifts to a feasible
Elloumi–Labbé–Pochet `(y, u, z)` triple. -/
theorem isElloumiPCenterFeasible_of_serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} {p : ℕ}
    (hp : 0 < p) {y : κ → ℝ} (hy : ∀ j, IsBinary (y j)) (hSum : ∑ j : κ, y j = (p : ℝ))
    (hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)))
    {z : ℝ}
    (hz : maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) (hS.nonempty hp) ≤ z) :
    ∃ u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ,
      IsElloumiPCenterFeasible d p y u z ∧
        ∀ k, u k =
          if distOrderEmb d Finset.univ Finset.univ k ≤
              maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) (hS.nonempty hp)
            then 1 else 0 := by
  classical
  let I : Finset ι := Finset.univ
  let J : Finset κ := Finset.univ
  let K := (distFinset d I J).card
  let D := distOrderEmb d I J
  let hKPos : 0 < K := (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos
  let S := Finset.univ.filter (fun j ↦ y j = 1)
  have hSn := hS.nonempty hp
  let r := maxServiceRadius d S hSn
  let u : Fin K → ℝ := fun k ↦ if D k ≤ r then 1 else 0
  have huBin : ∀ k, IsBinary (u k) := fun k ↦ isBinary_ite (D k ≤ r)
  obtain ⟨kStar, hkStar⟩ :=
    exists_distOrderEmb_eq_serviceRadius d Finset.univ_nonempty hSn (Finset.subset_univ _)
  have hkStarEq : D kStar = r := hkStar.trans (maxServiceRadius_def d S hSn).symm
  let zeroK : Fin K := ⟨0, hKPos⟩
  have hZeroLe : zeroK ≤ kStar := Nat.zero_le kStar.val
  refine ⟨u, (isElloumiPCenterFeasible_iff d p y u z).mpr ⟨hSum, ?_, ?_, ?_, hy, huBin⟩,
    fun _ ↦ rfl⟩
  · have hSumEq :
        ∑ k : Fin K, (D k - prevDist d I J k) * u k =
          ∑ k ∈ Finset.Icc zeroK kStar, (D k - prevDist d I J k) := by
      have hSplit :=
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin K ↦ k ≤ kStar)
          (fun k ↦ (D k - prevDist d I J k) * u k)
      have hFilt1 : Finset.univ.filter (fun k : Fin K ↦ k ≤ kStar) = Finset.Icc zeroK kStar := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def,
          zeroK]
        exact ⟨fun hk ↦ ⟨Nat.zero_le k.val, hk⟩, fun hk ↦ hk.2⟩
      have hS1 :
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ≤ kStar),
            (D k - prevDist d I J k) * u k =
              ∑ k ∈ Finset.Icc zeroK kStar, (D k - prevDist d I J k) := by
        rw [hFilt1]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hDkLe : D k ≤ r := by
          rw [← hkStarEq]
          exact (distOrderEmb_strictMono d I J).monotone (Finset.mem_Icc.mp hk).2
        simp [u, hDkLe]
      have hS2 :
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ ¬ k ≤ kStar),
            (D k - prevDist d I J k) * u k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkGt : kStar < k := lt_of_not_ge (Finset.mem_filter.mp hk).2
        have hDkGt : r < D k := by
          rw [← hkStarEq]
          exact distOrderEmb_strictMono d I J hkGt
        simp [u, not_le_of_gt hDkGt]
      rw [← hSplit, hS1, hS2, add_zero]
    rw [hSumEq, prevDist_add_sum_sub_eq_distOrderEmb d I J hZeroLe, hkStarEq]
    exact hz
  · intro i k _
    by_cases hDk : D k ≤ r
    · have hu1 : u k = 1 := by simp [u, hDk]
      have hSumNonneg :
          0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ d i j < D k), y j :=
        Finset.sum_nonneg fun j _ ↦ (hy j).nonneg
      rw [hu1]
      linarith
    · have hrLt : r < D k := lt_of_not_ge hDk
      have hRadLe : serviceRadius d Finset.univ Finset.univ_nonempty S hSn ≤ r :=
        (maxServiceRadius_def d S hSn).symm.le
      have hCov := (serviceRadius_le_iff Finset.univ_nonempty hSn).mp hRadLe
      obtain ⟨j₀, hj₀, hj₀Le⟩ := hCov i (Finset.mem_univ i)
      have hj₀Mem : j₀ ∈ Finset.univ.filter (fun j ↦ d i j < D k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, lt_of_le_of_lt hj₀Le hrLt⟩
      have hy1 : y j₀ = 1 := (Finset.mem_filter.mp hj₀).2
      have hSingle :
          1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ d i j < D k), y j := by
        rw [← hy1]
        exact Finset.single_le_sum (fun j _ ↦ (hy j).nonneg) hj₀Mem
      linarith [(huBin k).nonneg]
  · intro k hNext
    dsimp [u]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hMono : D k ≤ D ⟨k.val + 1, hNext⟩ :=
        (distOrderEmb_strictMono d I J).monotone (Fin.mk_le_mk.mpr (by omega))
      exact absurd (le_trans hMono h1) h2
    · exact zero_le_one
    · exact le_rfl

/-- Exact projection equivalence for the Elloumi–Labbé–Pochet `(y, u, z)` formulation. -/
theorem exists_u_isElloumiPCenterFeasible_iff {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {p : ℕ}
    (hp : 0 < p) {y : κ → ℝ} (hy : ∀ j, IsBinary (y j)) (hSum : ∑ j : κ, y j = (p : ℝ))
    {z : ℝ} :
    (∃ u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ,
        IsElloumiPCenterFeasible d p y u z) ↔
      ∃ hS : IsPCenterFeasible Finset.univ p (Finset.univ.filter (fun j ↦ y j = 1)),
        maxServiceRadius d (Finset.univ.filter (fun j ↦ y j = 1)) (hS.nonempty hp) ≤ z := by
  constructor
  · rintro ⟨u, hu⟩
    exact hu.serviceRadius_le hd hp
  · rintro ⟨hS', hRad⟩
    obtain ⟨u, hu, _⟩ :=
      isElloumiPCenterFeasible_of_serviceRadius_le hp hy hSum hS' hRad
    exact ⟨u, hu⟩

end ElloumiPCenter

/-! ### Non-vacuity check -/

section Benchmark

private def formBenchmarkDist : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => 20
  | 0, 2 => 15
  | 1, 0 => 20
  | 1, 1 => 0
  | 1, 2 => 15

/-- Joint non-vacuity check: on a `Fin 2 × Fin 3` nonnegative distance matrix, all three MILP
formulations simultaneously admit a feasible solution for `p = 1` at optimal radius `15`. -/
theorem exists_joint_milp_feasible_solution :
    ∃ (d : Fin 2 → Fin 3 → ℝ) (x : Fin 2 → Fin 3 → ℝ) (y : Fin 3 → ℝ)
      (u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ),
      (∀ i j, 0 ≤ d i j) ∧
      IsClassicPCenterFeasible d 1 x y 15 ∧
      IsProjPCenterFeasible d 1 y 15 ∧
      IsElloumiPCenterFeasible d 1 y u 15 := by
  have hS : IsPCenterFeasible Finset.univ 1 ({2} : Finset (Fin 3)) := by
    simp [isPCenterFeasible_iff]
  have hRad :
      maxServiceRadius formBenchmarkDist ({2} : Finset (Fin 3)) (hS.nonempty (by decide)) ≤
        15 := by
    rw [maxServiceRadius_def, serviceRadius_le_iff]
    intro i _
    fin_cases i <;> exact ⟨2, by simp, by simp [formBenchmarkDist]⟩
  obtain ⟨x, y, hClassic, hFilt⟩ :=
    isClassicPCenterFeasible_of_serviceRadius_le (d := formBenchmarkDist) (by decide) hS
      (by norm_num) hRad
  have hClassicIff := (isClassicPCenterFeasible_iff formBenchmarkDist 1 x y 15).mp hClassic
  have hProj : IsProjPCenterFeasible formBenchmarkDist 1 y 15 := by
    rw [isProjPCenterFeasible_iff_serviceRadius (by decide) hClassicIff.2.2.2.2.2.1 hClassicIff.1
      (by norm_num)]
    exact ⟨hFilt ▸ hS, by simpa [hFilt] using hRad⟩
  obtain ⟨u, hElloumi, _⟩ :=
    isElloumiPCenterFeasible_of_serviceRadius_le (d := formBenchmarkDist) (by decide)
      hClassicIff.2.2.2.2.2.1 hClassicIff.1 (hFilt ▸ hS) (z := 15) (by simpa [hFilt] using hRad)
  refine ⟨formBenchmarkDist, x, y, u, ?_, hClassic, hProj, hElloumi⟩
  intro i j; fin_cases i <;> fin_cases j <;> simp [formBenchmarkDist]

end Benchmark

end Optimization.DiscreteCenter
