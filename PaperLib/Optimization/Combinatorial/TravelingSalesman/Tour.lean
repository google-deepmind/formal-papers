module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tour Traveling Salesman Problem: Cutset ILP, Cycle Bijections, and LP Relaxation

This module develops the Dantzig–Fulkerson–Johnson cutset integer linear programming (ILP)
formulation and continuous linear programming (LP) relaxation of the asymmetric Tour Traveling
Salesman Problem (Tour-TSP) on finite vertex types `V`, built directly on `Matrix V V R`,
`PaperLib.UnitCommitment.IsBinaryMatrix`, `PaperLib.UnitCommitment.IsUnitBoxMatrix`,
`PaperLib.UnitCommitment.grandSum`, `Equiv.Perm V`, `Digraph.IsDirectedCycle`,
`Digraph.HasDirectedHamiltonCycle`, `Digraph.IsOneFactor`, `Digraph.permCycleList`, and
`Digraph.permCycleCount`.

## Main declarations

All declarations below reside in `namespace PaperLib.Optimization.TravelingSalesman`.

- **Objective and feasibility predicates**: `PaperLib.Optimization.TravelingSalesman.tourCost`,
  `PaperLib.Optimization.TravelingSalesman.tourCost_eq_grandSum_hadamard`,
  `PaperLib.Optimization.TravelingSalesman.SatisfiesDegree`,
  `PaperLib.Optimization.TravelingSalesman.SatisfiesOutCutset`,
  `PaperLib.Optimization.TravelingSalesman.SatisfiesInCutset`,
  `PaperLib.Optimization.TravelingSalesman.HasZeroDiagonal`,
  `PaperLib.Optimization.TravelingSalesman.IsTourLPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.IsTourILPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.IsAssignmentILPFeasible`.
- **Cut-flow conservation and loop exclusion**:
  `PaperLib.Optimization.TravelingSalesman.cut_flow_eq_of_satisfiesDegree`,
  `satisfiesOutCutset_iff_satisfiesInCutset_of_satisfiesDegree`,
  `PaperLib.Optimization.TravelingSalesman.hasZeroDiagonal_of_satisfiesOutCutset`,
  `PaperLib.Optimization.TravelingSalesman.not_exists_isTourILPFeasible_fin_one`,
  `satisfiesDegree_and_outCutset_and_not_hasZeroDiagonal_fin_one`.
- **Single-cycle permutation and Hamiltonian directed-cycle bijections**:
  `PaperLib.Optimization.TravelingSalesman.permToMatrix`,
  `PaperLib.Optimization.TravelingSalesman.tourCost_permToMatrix`,
  `PaperLib.Optimization.TravelingSalesman.isTourILPFeasible_permToMatrix_iff`,
  `PaperLib.Optimization.TravelingSalesman.existsUnique_perm_of_isTourILPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.isTourILPFeasible_iff_exists_perm`,
  `PaperLib.Optimization.TravelingSalesman.cycleToMatrix`,
  `PaperLib.Optimization.TravelingSalesman.tourListCost`,
  `PaperLib.Optimization.TravelingSalesman.tourListCost_isRotated`,
  `PaperLib.Optimization.TravelingSalesman.tourCost_cycleToMatrix`,
  `PaperLib.Optimization.TravelingSalesman.isTourILPFeasible_iff_exists_directedCycle`,
  `PaperLib.Optimization.TravelingSalesman.isTourILPFeasible_iff_exists_directedCycle_head`,
  `PaperLib.Optimization.TravelingSalesman.existsUnique_directedCycle_head_of_isTourILPFeasible`.
- **Existence, LP relaxation lower bound, and `Fin 4` subtour separation**:
  `PaperLib.Optimization.TravelingSalesman.exists_isTourILPFeasible_of_two_le_card`,
  `PaperLib.Optimization.TravelingSalesman.exists_isMinOn_tourCost_ilp`,
  `PaperLib.Optimization.TravelingSalesman.exists_optimal_anchored_directedCycle`,
  `PaperLib.Optimization.TravelingSalesman.IsTourILPFeasible.isTourLPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.convex_isTourLPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.tourLPOptVal_le_tourILPOptVal`,
  `PaperLib.Optimization.TravelingSalesman.fin4TwoCycleMatrix`,
  `PaperLib.Optimization.TravelingSalesman.fin4BlockCostMatrix`,
  `PaperLib.Optimization.TravelingSalesman.isAssignmentILPFeasible_fin4TwoCycleMatrix`,
  `PaperLib.Optimization.TravelingSalesman.not_satisfiesOutCutset_fin4TwoCycleMatrix`,
  `PaperLib.Optimization.TravelingSalesman.tourCost_fin4TwoCycleMatrix_lt_of_isTourILPFeasible`.

## References

* Xiaotong Guo, Baichuan Mo, Qingyi Wang, *Amazon Last-Mile Delivery Trajectory Prediction Using
  Hierarchical TSP with Customized Cost Matrix*, arXiv:2302.02102 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.TravelingSalesman

/-! ### Section 1: Objective and Feasibility Predicates -/

section Defs

/-- The linear tour cost `∑ i : V, ∑ j : V, t i j * x i j` of an arc-decision matrix `x` with
respect to an arc-cost (or travel-time) matrix `t`. -/
@[expose]
def tourCost {V R : Type*} [Fintype V] [AddCommMonoid R] [Mul R] (t x : Matrix V V R) : R :=
  ∑ i : V, ∑ j : V, t i j * x i j

lemma tourCost_def {V R : Type*} [Fintype V] [AddCommMonoid R] [Mul R] (t x : Matrix V V R) :
    tourCost t x = ∑ i : V, ∑ j : V, t i j * x i j := rfl

/-- The linear tour cost `tourCost t x` equals the grand sum of the Hadamard product `t ⊙ x`. -/
theorem tourCost_eq_grandSum_hadamard {V R : Type*} [Fintype V] [AddCommMonoid R] [Mul R]
    (t x : Matrix V V R) :
    tourCost t x = PaperLib.UnitCommitment.grandSum (t ⊙ x) := rfl

/-- Transposing both the arc-cost matrix and the decision matrix preserves `tourCost`. -/
@[simp]
theorem tourCost_transpose {V R : Type*} [Fintype V] [AddCommMonoid R] [Mul R]
    (t x : Matrix V V R) :
    tourCost tᵀ xᵀ = tourCost t x := by
  rw [tourCost_eq_grandSum_hadamard, tourCost_eq_grandSum_hadamard]
  have hhad : tᵀ ⊙ xᵀ = (t ⊙ x)ᵀ := rfl
  rw [hhad, PaperLib.UnitCommitment.grandSum_transpose]

@[simp]
theorem tourCost_zero_left {V R : Type*} [Fintype V] [NonUnitalNonAssocSemiring R]
    (x : Matrix V V R) : tourCost 0 x = 0 := by
  simp [tourCost_def]

@[simp]
theorem tourCost_zero_right {V R : Type*} [Fintype V] [NonUnitalNonAssocSemiring R]
    (t : Matrix V V R) : tourCost t 0 = 0 := by
  simp [tourCost_def]

theorem tourCost_add_left {V R : Type*} [Fintype V] [NonUnitalNonAssocSemiring R]
    (t₁ t₂ x : Matrix V V R) :
    tourCost (t₁ + t₂) x = tourCost t₁ x + tourCost t₂ x := by
  simp [tourCost_def, add_mul, Finset.sum_add_distrib]

theorem tourCost_add_right {V R : Type*} [Fintype V] [NonUnitalNonAssocSemiring R]
    (t x₁ x₂ : Matrix V V R) :
    tourCost t (x₁ + x₂) = tourCost t x₁ + tourCost t x₂ := by
  simp [tourCost_def, mul_add, Finset.sum_add_distrib]

/-- A matrix `x : Matrix V V R` satisfies the Tour-TSP degree constraints if every column sum
equals `1` (unit in-degree) and every row sum equals `1` (unit out-degree). -/
@[expose]
def SatisfiesDegree {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    (x : Matrix V V R) : Prop :=
  (∀ j : V, ∑ i : V, x i j = 1) ∧ (∀ i : V, ∑ j : V, x i j = 1)

lemma satisfiesDegree_def {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    (x : Matrix V V R) :
    SatisfiesDegree x = ((∀ j : V, ∑ i : V, x i j = 1) ∧ (∀ i : V, ∑ j : V, x i j = 1)) := rfl

@[grind =]
theorem satisfiesDegree_iff {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    {x : Matrix V V R} :
    SatisfiesDegree x ↔ (∀ j : V, ∑ i : V, x i j = 1) ∧ (∀ i : V, ∑ j : V, x i j = 1) := Iff.rfl

/-- Reformulation of `SatisfiesDegree` via `PaperLib.UnitCommitment.colSum` and
`PaperLib.UnitCommitment.rowSum`. -/
theorem satisfiesDegree_iff_colSum_and_rowSum {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    {x : Matrix V V R} :
    SatisfiesDegree x ↔
      (∀ j : V, PaperLib.UnitCommitment.colSum x j = 1) ∧
        (∀ i : V, PaperLib.UnitCommitment.rowSum x i = 1) := by
  simp [satisfiesDegree_iff]

/-- Matrix transposition preserves `SatisfiesDegree`. -/
theorem SatisfiesDegree.transpose {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    {x : Matrix V V R} (h : SatisfiesDegree x) : SatisfiesDegree xᵀ :=
  ⟨h.2, h.1⟩

/-- A matrix `x : Matrix V V R` satisfies the outgoing subtour-elimination cutset constraints if
every proper nonempty vertex subset `S : Finset V` has outgoing flow at least `1`. -/
@[expose]
def SatisfiesOutCutset {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R] [LE R]
    (x : Matrix V V R) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 1 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j

lemma satisfiesOutCutset_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] (x : Matrix V V R) :
    SatisfiesOutCutset x =
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 1 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) := rfl

@[grind =]
theorem satisfiesOutCutset_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] {x : Matrix V V R} :
    SatisfiesOutCutset x ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 1 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := Iff.rfl

/-- A matrix `x : Matrix V V R` satisfies the incoming subtour-elimination cutset constraints if
every proper nonempty vertex subset `S : Finset V` has incoming flow at least `1`. -/
@[expose]
def SatisfiesInCutset {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R] [LE R]
    (x : Matrix V V R) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 1 ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j

lemma satisfiesInCutset_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] (x : Matrix V V R) :
    SatisfiesInCutset x =
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 1 ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) := rfl

@[grind =]
theorem satisfiesInCutset_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] {x : Matrix V V R} :
    SatisfiesInCutset x ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 1 ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := Iff.rfl

/-- Outgoing cutsets on `xᵀ` coincide with incoming cutsets on `x`. -/
theorem satisfiesOutCutset_transpose_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] [One R] [LE R] {x : Matrix V V R} :
    SatisfiesOutCutset xᵀ ↔ SatisfiesInCutset x := by
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [show (∑ i ∈ S, ∑ j ∈ Sᶜ, xᵀ i j) = ∑ j ∈ Sᶜ, ∑ i ∈ S, x j i from Finset.sum_comm]

/-- Incoming cutsets on `xᵀ` coincide with outgoing cutsets on `x`. -/
theorem satisfiesInCutset_transpose_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] [One R] [LE R] {x : Matrix V V R} :
    SatisfiesInCutset xᵀ ↔ SatisfiesOutCutset x := by
  rw [← satisfiesOutCutset_transpose_iff, Matrix.transpose_transpose]

/-- A matrix `x : Matrix V V R` has zero diagonal (no self-loops) if `x i i = 0` for all `i : V`. -/
@[expose]
def HasZeroDiagonal {V R : Type*} [Zero R] (x : Matrix V V R) : Prop :=
  ∀ i : V, x i i = 0

lemma hasZeroDiagonal_def {V R : Type*} [Zero R] (x : Matrix V V R) :
    HasZeroDiagonal x = (∀ i : V, x i i = 0) := rfl

@[grind =]
theorem hasZeroDiagonal_iff {V R : Type*} [Zero R] {x : Matrix V V R} :
    HasZeroDiagonal x ↔ ∀ i : V, x i i = 0 := Iff.rfl

/-- Matrix transposition preserves `HasZeroDiagonal`. -/
theorem HasZeroDiagonal.transpose {V R : Type*} [Zero R] {x : Matrix V V R}
    (h : HasZeroDiagonal x) : HasZeroDiagonal xᵀ := h

/-- Continuous Tour-TSP LP relaxation feasibility: degree equations, outgoing and incoming cutset
inequalities, zero diagonal, and continuous unit-box bounds `0 ≤ x i j ≤ 1`. -/
@[expose]
def IsTourLPFeasible {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R] [LE R]
    (x : Matrix V V R) : Prop :=
  SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ SatisfiesInCutset x ∧
    HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsUnitBoxMatrix x

lemma isTourLPFeasible_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] (x : Matrix V V R) :
    IsTourLPFeasible x =
      (SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ SatisfiesInCutset x ∧
        HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsUnitBoxMatrix x) := rfl

@[grind =]
theorem isTourLPFeasible_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] {x : Matrix V V R} :
    IsTourLPFeasible x ↔
      SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ SatisfiesInCutset x ∧
        HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsUnitBoxMatrix x := Iff.rfl

/-- Integer Tour-TSP ILP feasibility: degree equations, outgoing and incoming cutset inequalities,
zero diagonal, and binary `{0, 1}` integrality. -/
@[expose]
def IsTourILPFeasible {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R] [LE R]
    (x : Matrix V V R) : Prop :=
  SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ SatisfiesInCutset x ∧
    HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsBinaryMatrix x

lemma isTourILPFeasible_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] (x : Matrix V V R) :
    IsTourILPFeasible x =
      (SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ SatisfiesInCutset x ∧
        HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsBinaryMatrix x) := rfl

@[grind =]
theorem isTourILPFeasible_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] {x : Matrix V V R} :
    IsTourILPFeasible x ↔
      SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ SatisfiesInCutset x ∧
        HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsBinaryMatrix x := Iff.rfl

/-- Loopless assignment ILP feasibility (the relaxation of Tour-ILP obtained by omitting subtour
cutset inequalities): degree equations, zero diagonal, and binary `{0, 1}` integrality. -/
@[expose]
def IsAssignmentILPFeasible {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    (x : Matrix V V R) : Prop :=
  SatisfiesDegree x ∧ HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsBinaryMatrix x

lemma isAssignmentILPFeasible_def {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    (x : Matrix V V R) :
    IsAssignmentILPFeasible x =
      (SatisfiesDegree x ∧ HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsBinaryMatrix x) := rfl

@[grind =]
theorem isAssignmentILPFeasible_iff {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    {x : Matrix V V R} :
    IsAssignmentILPFeasible x ↔
      SatisfiesDegree x ∧ HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsBinaryMatrix x := Iff.rfl

/-- Every Tour-ILP feasible matrix is assignment-ILP feasible. -/
theorem IsTourILPFeasible.isAssignmentILPFeasible {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] [One R] [LE R] {x : Matrix V V R} (hx : IsTourILPFeasible x) :
    IsAssignmentILPFeasible x :=
  ⟨hx.1, hx.2.2.2.1, hx.2.2.2.2⟩

/-- Matrix transposition preserves `IsTourLPFeasible`. -/
theorem IsTourLPFeasible.transpose {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] {x : Matrix V V R} (hx : IsTourLPFeasible x) :
    IsTourLPFeasible xᵀ :=
  ⟨hx.1.transpose, satisfiesOutCutset_transpose_iff.mpr hx.2.2.1,
    satisfiesInCutset_transpose_iff.mpr hx.2.1, hx.2.2.2.1.transpose,
    (PaperLib.UnitCommitment.isUnitBoxMatrix_iff xᵀ).mpr fun i j ↦
      (PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 j i⟩

/-- Matrix transposition preserves `IsTourILPFeasible`. -/
theorem IsTourILPFeasible.transpose {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] {x : Matrix V V R} (hx : IsTourILPFeasible x) :
    IsTourILPFeasible xᵀ :=
  ⟨hx.1.transpose, satisfiesOutCutset_transpose_iff.mpr hx.2.2.1,
    satisfiesInCutset_transpose_iff.mpr hx.2.1, hx.2.2.2.1.transpose,
    (PaperLib.UnitCommitment.isBinaryMatrix_iff xᵀ).mpr fun i j ↦
      (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hx.2.2.2.2 j i⟩

/-- Matrix transposition preserves `IsAssignmentILPFeasible`. -/
theorem IsAssignmentILPFeasible.transpose {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    {x : Matrix V V R} (hx : IsAssignmentILPFeasible x) :
    IsAssignmentILPFeasible xᵀ :=
  ⟨hx.1.transpose, hx.2.1.transpose,
    (PaperLib.UnitCommitment.isBinaryMatrix_iff xᵀ).mpr fun i j ↦
      (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hx.2.2 j i⟩

end Defs

/-! ### Section 2: Cut-Flow Conservation, Cutset Redundancy, and Loop Exclusion -/

section CutFlowAndLoopExclusion

/-- **Cut-flow conservation**: over any additive commutative group `R` with `1 : R` (in particular,
any commutative ring `R`), if `x` satisfies the in-degree and out-degree equations
`SatisfiesDegree x`, then for every vertex subset `S : Finset V` the outgoing flow from `S` to `Sᶜ`
equals the incoming flow from `Sᶜ` to `S`. -/
theorem cut_flow_eq_of_satisfiesDegree {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] {x : Matrix V V R} (hdeg : SatisfiesDegree x) (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := by
  have hrow : (∑ i ∈ S, ∑ j ∈ S, x i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j = ∑ _i ∈ S, (1 : R) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_sum_compl S (fun j ↦ x i j), hdeg.2 i]
  have hSS : (∑ j ∈ S, ∑ i ∈ S, x i j) = ∑ i ∈ S, ∑ j ∈ S, x i j := Finset.sum_comm
  have hScS : (∑ j ∈ S, ∑ i ∈ Sᶜ, x i j) = ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := Finset.sum_comm
  have hcol : (∑ i ∈ S, ∑ j ∈ S, x i j) + ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j = ∑ _j ∈ S, (1 : R) := by
    rw [← hSS, ← hScS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_add_sum_compl S (fun i ↦ x i j), hdeg.1 j]
  exact add_left_cancel (hrow.trans hcol.symm)

/-- Under `SatisfiesDegree x`, outgoing cutset constraints and incoming cutset constraints are
equivalent. -/
theorem satisfiesOutCutset_iff_satisfiesInCutset_of_satisfiesDegree
    {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R] [One R] [LE R]
    {x : Matrix V V R} (hdeg : SatisfiesDegree x) :
    SatisfiesOutCutset x ↔ SatisfiesInCutset x := by
  simp only [satisfiesOutCutset_iff, satisfiesInCutset_iff, cut_flow_eq_of_satisfiesDegree hdeg]

/-- Reduced characterization of `IsTourLPFeasible` omitting the redundant incoming cutset
constraints. -/
theorem isTourLPFeasible_iff_of_outCutset {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [LE R] {x : Matrix V V R} :
    IsTourLPFeasible x ↔
      SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ HasZeroDiagonal x ∧
        PaperLib.UnitCommitment.IsUnitBoxMatrix x := by
  rw [isTourLPFeasible_iff]
  refine ⟨fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩, fun ⟨h1, h2, h4, h5⟩ ↦ ?_⟩
  exact ⟨h1, h2, (satisfiesOutCutset_iff_satisfiesInCutset_of_satisfiesDegree h1).mp h2, h4, h5⟩

/-- Reduced characterization of `IsTourILPFeasible` omitting the redundant incoming cutset
constraints. -/
theorem isTourILPFeasible_iff_of_outCutset {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [LE R] {x : Matrix V V R} :
    IsTourILPFeasible x ↔
      SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ HasZeroDiagonal x ∧
        PaperLib.UnitCommitment.IsBinaryMatrix x := by
  rw [isTourILPFeasible_iff]
  refine ⟨fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩, fun ⟨h1, h2, h4, h5⟩ ↦ ?_⟩
  exact ⟨h1, h2, (satisfiesOutCutset_iff_satisfiesInCutset_of_satisfiesDegree h1).mp h2, h4, h5⟩

/-- **Automatic loop exclusion for `2 ≤ Fintype.card V`**: if `x` is entrywise nonnegative,
satisfies the degree equations and outgoing cutset constraints, and `V` has at least `2` vertices,
then `HasZeroDiagonal x` holds automatically. -/
theorem hasZeroDiagonal_of_satisfiesOutCutset {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R]
    {x : Matrix V V R} (hdeg : SatisfiesDegree x) (hout : SatisfiesOutCutset x)
    (hnonneg : ∀ i j : V, 0 ≤ x i j) (hcard : 2 ≤ Fintype.card V) :
    HasZeroDiagonal x := by
  intro i
  have hne_univ : ({i} : Finset V) ≠ Finset.univ := by
    intro hEq
    have hc : ({i} : Finset V).card = (Finset.univ : Finset V).card := congrArg Finset.card hEq
    simp only [Finset.card_singleton, Finset.card_univ] at hc
    omega
  have hcut : (1 : R) ≤ ∑ j ∈ ({i} : Finset V)ᶜ, x i j := by
    simpa using hout {i} (Finset.singleton_nonempty i) hne_univ
  have hrow : x i i + ∑ j ∈ ({i} : Finset V)ᶜ, x i j = 1 := by
    simpa using (Finset.sum_add_sum_compl ({i} : Finset V) (fun j ↦ x i j)).trans (hdeg.2 i)
  have hle0 : x i i ≤ 0 := by
    have h1 : x i i + 1 ≤ 0 + 1 := by
      calc
        x i i + 1 ≤ x i i + ∑ j ∈ ({i} : Finset V)ᶜ, x i j := add_le_add_right hcut (x i i)
        _ = 1 := hrow
        _ = 0 + 1 := (zero_add 1).symm
    exact le_of_add_le_add_right h1
  exact le_antisymm hle0 (hnonneg i i)

/-- On any nonempty finite type `V` over an additive monoid where `1 ≠ 0`, satisfying both
`SatisfiesDegree x` and `HasZeroDiagonal x` forces `2 ≤ Fintype.card V`. -/
theorem two_le_card_of_satisfiesDegree_hasZeroDiagonal {V R : Type*} [Fintype V] [Nonempty V]
    [AddCommMonoid R] [One R] [NeZero (1 : R)] {x : Matrix V V R}
    (hdeg : SatisfiesDegree x) (hdiag : HasZeroDiagonal x) :
    2 ≤ Fintype.card V := by
  by_contra hlt
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have huniv : (Finset.univ : Finset V) = {i₀} := by
    ext j; simp [hsub.elim j i₀]
  have h1 : (1 : R) = 0 := by
    calc
      (1 : R) = ∑ j : V, x i₀ j := (hdeg.2 i₀).symm
      _ = ∑ j ∈ ({i₀} : Finset V), x i₀ j := by rw [huniv]
      _ = x i₀ i₀ := Finset.sum_singleton _ _
      _ = 0 := hdiag i₀
  exact NeZero.ne (1 : R) h1

/-- On any nonempty finite type `V` with `(1 : R) ≠ 0`, every Tour-LP feasible matrix forces
`2 ≤ Fintype.card V`. -/
theorem two_le_card_of_isTourLPFeasible {V R : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [AddCommMonoid R] [One R] [LE R] [NeZero (1 : R)] {x : Matrix V V R}
    (hx : IsTourLPFeasible x) : 2 ≤ Fintype.card V :=
  two_le_card_of_satisfiesDegree_hasZeroDiagonal hx.1 hx.2.2.2.1

/-- Negative `Fin 1` witness for LP relaxation: no `1 × 1` matrix over `R` (`1 ≠ 0`) is Tour-LP
feasible. -/
theorem not_exists_isTourLPFeasible_fin_one (R : Type*) [AddCommMonoid R] [One R] [LE R]
    [NeZero (1 : R)] :
    ¬ ∃ x : Matrix (Fin 1) (Fin 1) R, IsTourLPFeasible x := by
  rintro ⟨x, hx⟩
  have h2 := two_le_card_of_isTourLPFeasible hx
  simp at h2

/-- Negative `Fin 1` witness for ILP: no `1 × 1` matrix over `R` (`1 ≠ 0`) is Tour-ILP feasible. -/
theorem not_exists_isTourILPFeasible_fin_one (R : Type*) [AddCommMonoid R] [One R] [LE R]
    [NeZero (1 : R)] :
    ¬ ∃ x : Matrix (Fin 1) (Fin 1) R, IsTourILPFeasible x := by
  rintro ⟨x, hx⟩
  have h2 := two_le_card_of_satisfiesDegree_hasZeroDiagonal hx.1 hx.2.2.2.1
  simp at h2

/-- Sharpness of `2 ≤ Fintype.card V` in `hasZeroDiagonal_of_satisfiesOutCutset`: on `Fin 1`,
the `1 × 1` all-ones matrix `Matrix.of (fun _ _ ↦ 1)` satisfies `SatisfiesDegree`,
`SatisfiesOutCutset`, `SatisfiesInCutset`, and `PaperLib.UnitCommitment.IsBinaryMatrix`, while
failing `HasZeroDiagonal`. -/
theorem satisfiesDegree_and_outCutset_and_not_hasZeroDiagonal_fin_one
    (R : Type*) [AddCommMonoid R] [One R] [LE R] [NeZero (1 : R)] :
    let x : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ 1
    SatisfiesDegree x ∧ SatisfiesOutCutset x ∧ SatisfiesInCutset x ∧
      PaperLib.UnitCommitment.IsBinaryMatrix x ∧ ¬ HasZeroDiagonal x := by
  refine ⟨⟨fun j ↦ by simp, fun i ↦ by simp⟩, ?_, ?_,
    PaperLib.UnitCommitment.IsBinaryMatrix.of_one, ?_⟩
  · intro S ⟨s, hs⟩ hne
    exfalso
    apply hne
    ext u
    fin_cases u; fin_cases s; simpa using hs
  · intro S ⟨s, hs⟩ hne
    exfalso
    apply hne
    ext u
    fin_cases u; fin_cases s; simpa using hs
  · intro hdiag
    exact NeZero.ne (1 : R) (hdiag 0)

end CutFlowAndLoopExclusion

/-! ### Section 3: Permutations, Cycle Matrices, and Hamiltonian Cycle Bijections -/

section PermAndCycleBijection

/-- The binary `{0, 1}` arc-incidence matrix of a permutation `σ : Equiv.Perm V`, having entry `1`
at `(i, j)` when `σ i = j` and `0` otherwise. -/
@[expose]
def permToMatrix {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (σ : Equiv.Perm V) : Matrix V V R :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

lemma permToMatrix_def {V R : Type*} [DecidableEq V] [Zero R] [One R] (σ : Equiv.Perm V) :
    (permToMatrix σ : Matrix V V R) = Matrix.of (fun i j ↦ if σ i = j then 1 else 0) := rfl

@[simp, grind =]
theorem permToMatrix_apply {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (σ : Equiv.Perm V) (i j : V) :
    (permToMatrix σ : Matrix V V R) i j = if σ i = j then 1 else 0 := rfl

/-- Over any type with `(1 : R) ≠ 0`, `permToMatrix` is injective. -/
theorem permToMatrix_injective {V R : Type*} [DecidableEq V] [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (permToMatrix (V := V) (R := R)) := by
  intro σ τ hEq
  ext i
  have h := congrArg (fun M : Matrix V V R ↦ M i (σ i)) hEq
  simp only [permToMatrix_apply, ↓reduceIte] at h
  by_contra hne
  have h' : τ i ≠ σ i := Ne.symm hne
  simp only [h', ↓reduceIte] at h
  exact NeZero.ne (1 : R) h

/-- Inverting a permutation transposes its arc-incidence matrix. -/
@[simp]
theorem permToMatrix_inv {V R : Type*} [DecidableEq V] [Zero R] [One R] (σ : Equiv.Perm V) :
    (permToMatrix σ⁻¹ : Matrix V V R) = (permToMatrix σ)ᵀ := by
  ext i j
  have h : (σ⁻¹ i = j) ↔ (σ j = i) :=
    ⟨fun hij ↦ by rw [← hij]; simp, fun hji ↦ by rw [← hji]; simp⟩
  simp only [Matrix.transpose_apply, permToMatrix_apply, h]

/-- Every permutation matrix is binary. -/
theorem isBinaryMatrix_permToMatrix {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (σ : Equiv.Perm V) :
    PaperLib.UnitCommitment.IsBinaryMatrix (permToMatrix σ : Matrix V V R) := by
  rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
  intro i j
  by_cases h : σ i = j <;> simp [permToMatrix_apply, h]

/-- Every permutation matrix satisfies `SatisfiesDegree`. -/
theorem satisfiesDegree_permToMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] [One R] (σ : Equiv.Perm V) :
    SatisfiesDegree (permToMatrix σ : Matrix V V R) := by
  refine ⟨fun j ↦ ?_, fun i ↦ by simp [permToMatrix_apply]⟩
  have hiff : ∀ i : V, (σ i = j) ↔ (i = σ.symm j) := fun _ ↦ σ.eq_symm_apply.symm
  simp [permToMatrix_apply, hiff]

/-- Over a type with `(1 : R) ≠ 0`, `permToMatrix σ` has zero diagonal if and only if `σ` is
fixed-point-free. -/
theorem hasZeroDiagonal_permToMatrix_iff {V R : Type*} [DecidableEq V] [Zero R] [One R]
    [NeZero (1 : R)] (σ : Equiv.Perm V) :
    HasZeroDiagonal (permToMatrix σ : Matrix V V R) ↔ ∀ i : V, σ i ≠ i := by
  simp [hasZeroDiagonal_iff, permToMatrix_apply, NeZero.ne (1 : R)]

/-- Evaluating `tourCost` at `permToMatrix σ` sums `t i (σ i)` over all `i : V`. -/
@[simp]
theorem tourCost_permToMatrix {V R : Type*} [Fintype V] [DecidableEq V] [NonAssocSemiring R]
    (t : Matrix V V R) (σ : Equiv.Perm V) :
    tourCost t (permToMatrix σ) = ∑ i : V, t i (σ i) := by
  simp [tourCost_def, permToMatrix_apply]

private lemma existsUnique_eq_one_of_sum_eq_one {V R : Type*} [Fintype V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {f : V → R}
    (hbin : ∀ k : V, f k = 0 ∨ f k = 1) (hsum : ∑ k : V, f k = 1) :
    ∃! k : V, f k = 1 := by
  classical
  have hnonneg : ∀ k : V, 0 ≤ f k := fun k ↦ by
    rcases hbin k with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  have hex : ∃ k : V, f k = 1 := by
    by_contra! hall
    have h0 : ∀ k : V, f k = 0 := fun k ↦ (hbin k).resolve_right (hall k)
    have hsum0 : ∑ k : V, f k = 0 := by simp [h0]
    exact one_ne_zero (hsum.symm.trans hsum0)
  obtain ⟨k₀, hk₀⟩ := hex
  refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩
  by_contra hne
  have hpair : (1 : R) + 1 ≤ ∑ k : V, f k := by
    calc
      (1 : R) + 1 = f k₁ + f k₀ := by rw [hk₁, hk₀]
      _ = ∑ k ∈ ({k₁, k₀} : Finset V), f k := (Finset.sum_pair hne).symm
      _ ≤ ∑ k : V, f k := Finset.sum_le_univ_sum_of_nonneg hnonneg
  linarith [hsum, (zero_lt_one : (0 : R) < 1)]

/-- Every binary matrix satisfying `SatisfiesDegree` arises as `permToMatrix σ` for a unique
permutation `σ : Equiv.Perm V`. -/
theorem existsUnique_perm_of_satisfiesDegree_isBinaryMatrix {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x : Matrix V V R}
    (hdeg : SatisfiesDegree x) (hbin : PaperLib.UnitCommitment.IsBinaryMatrix x) :
    ∃! σ : Equiv.Perm V, x = permToMatrix σ := by
  have hbin' := (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hbin
  have hrow : ∀ i : V, ∃! j : V, x i j = 1 := fun i ↦
    existsUnique_eq_one_of_sum_eq_one (fun j ↦ hbin' i j) (hdeg.2 i)
  have hcol : ∀ j : V, ∃! i : V, x i j = 1 := fun j ↦
    existsUnique_eq_one_of_sum_eq_one (fun i ↦ hbin' i j) (hdeg.1 j)
  let f : V → V := fun i ↦ (hrow i).choose
  have hf_spec : ∀ i : V, x i (f i) = 1 := fun i ↦ (hrow i).choose_spec.1
  have hf_uniq : ∀ i j : V, x i j = 1 ↔ f i = j := fun i j ↦
    ⟨fun h ↦ ((hrow i).choose_spec.2 j h).symm, fun h ↦ h ▸ hf_spec i⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i₁ i₂ hEq ↦ ?_, fun j ↦ ⟨(hcol j).choose, ?_⟩⟩
    · exact (hcol (f i₁)).unique (hf_spec i₁) (hEq ▸ hf_spec i₂)
    · exact (hf_uniq _ j).mp (hcol j).choose_spec.1
  let σ : Equiv.Perm V := Equiv.ofBijective f hf_bij
  have hxσ : x = permToMatrix σ := by
    ext i j
    simp only [permToMatrix_apply, σ, Equiv.ofBijective_apply]
    by_cases hij : f i = j
    · simp [hij, (hf_uniq i j).mpr hij]
    · simp [hij, (hbin' i j).resolve_right (mt (hf_uniq i j).mp hij)]
  refine ⟨σ, hxσ, fun τ hτ ↦ ?_⟩
  exact permToMatrix_injective (hτ.symm.trans hxσ)

/-- A matrix is assignment-ILP feasible if and only if it is the permutation matrix of a
fixed-point-free permutation. -/
theorem isAssignmentILPFeasible_iff_exists_perm {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x : Matrix V V R} :
    IsAssignmentILPFeasible x ↔
      ∃ σ : Equiv.Perm V, (∀ i : V, σ i ≠ i) ∧ x = permToMatrix σ := by
  constructor
  · rintro ⟨hdeg, hdiag, hbin⟩
    obtain ⟨σ, rfl, _⟩ := existsUnique_perm_of_satisfiesDegree_isBinaryMatrix hdeg hbin
    exact ⟨σ, (hasZeroDiagonal_permToMatrix_iff σ).mp hdiag, rfl⟩
  · rintro ⟨σ, hfix, rfl⟩
    exact ⟨satisfiesDegree_permToMatrix σ, (hasZeroDiagonal_permToMatrix_iff σ).mpr hfix,
      isBinaryMatrix_permToMatrix σ⟩

/-- On a nonempty finite vertex type `V`, `permToMatrix σ` satisfies the outgoing cutset
constraints if and only if `σ` has a single cycle (`Digraph.permCycleCount σ = 1`). -/
theorem satisfiesOutCutset_permToMatrix_iff {V R : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (σ : Equiv.Perm V) :
    SatisfiesOutCutset (permToMatrix σ : Matrix V V R) ↔ Digraph.permCycleCount σ = 1 := by
  have hcut_sum : ∀ S : Finset V,
      (∑ i ∈ S, ∑ j ∈ Sᶜ, (permToMatrix σ : Matrix V V R) i j) =
        ∑ i ∈ S, if σ i ∉ S then (1 : R) else 0 := by
    intro S
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [permToMatrix_apply]
  have hcut_iff : SatisfiesOutCutset (permToMatrix σ : Matrix V V R) ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, σ i ∉ S := by
    rw [satisfiesOutCutset_iff]
    refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    rw [hcut_sum S]
    constructor
    · intro hle
      by_contra! hall
      have h0 : (∑ i ∈ S, if σ i ∉ S then (1 : R) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]
      linarith [hle, h0, (zero_lt_one : (0 : R) < 1)]
    · rintro ⟨i₀, hi₀, hnot⟩
      have h1 : (1 : R) ≤ (if σ i₀ ∉ S then (1 : R) else 0) := by simp [hnot]
      exact h1.trans (Finset.single_le_sum (f := fun i ↦ if σ i ∉ S then (1 : R) else 0)
        (fun i _ ↦ by split_ifs <;> norm_num) hi₀)
  rw [hcut_iff]
  constructor
  · intro hout
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let S₀ : Finset V := (Digraph.permCycleList σ v₀).toFinset
    have hv₀ : v₀ ∈ S₀ :=
      List.mem_toFinset.mpr ((Digraph.mem_permCycleList_iff_sameCycle σ v₀ v₀).mpr .rfl)
    have hinv : ∀ i ∈ S₀, σ i ∈ S₀ := fun i hi ↦ by
      have hsc : σ.SameCycle v₀ i :=
        (Digraph.mem_permCycleList_iff_sameCycle σ v₀ i).mp (List.mem_toFinset.mp hi)
      have hsc' : σ.SameCycle v₀ (σ i) := hsc.trans ⟨1, by simp⟩
      exact List.mem_toFinset.mpr ((Digraph.mem_permCycleList_iff_sameCycle σ v₀ (σ i)).mpr hsc')
    have hS₀_univ : S₀ = Finset.univ := by
      by_contra hne
      obtain ⟨i, hi, hnot⟩ := hout S₀ ⟨v₀, hv₀⟩ hne
      exact hnot (hinv i hi)
    have hall_eq : ∀ v : V, (Digraph.permCycleList σ v).toFinset = Finset.univ := fun v ↦ by
      have hv_in : v ∈ S₀ := hS₀_univ ▸ Finset.mem_univ v
      have hsc_v : σ.SameCycle v₀ v :=
        (Digraph.mem_permCycleList_iff_sameCycle σ v₀ v).mp (List.mem_toFinset.mp hv_in)
      ext w
      simp only [List.mem_toFinset, Digraph.mem_permCycleList_iff_sameCycle, Finset.mem_univ,
        iff_true]
      have hw_in : w ∈ S₀ := hS₀_univ ▸ Finset.mem_univ w
      exact hsc_v.symm.trans
        ((Digraph.mem_permCycleList_iff_sameCycle σ v₀ w).mp (List.mem_toFinset.mp hw_in))
    rw [Digraph.permCycleCount_eq_card_image]
    have himg : (Finset.univ.image fun v : V ↦ (Digraph.permCycleList σ v).toFinset) =
        {Finset.univ} := by
      ext T
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hall_eq, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨v₀, h.symm⟩⟩
    rw [himg, Finset.card_singleton]
  · intro hcnt S ⟨u, hu⟩ hne_univ
    have hex_w : ∃ w : V, w ∉ S := by
      by_contra! hall_S
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall_S)
    obtain ⟨w, hw⟩ := hex_w
    rw [Digraph.permCycleCount_eq_card_image, Finset.card_eq_one] at hcnt
    obtain ⟨T, hT⟩ := hcnt
    have huT : (Digraph.permCycleList σ u).toFinset = T :=
      Finset.mem_singleton.mp (hT ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have hwT : (Digraph.permCycleList σ w).toFinset = T :=
      Finset.mem_singleton.mp (hT ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w))
    have hw_mem : w ∈ (Digraph.permCycleList σ u).toFinset := by
      rw [huT, ← hwT, List.mem_toFinset, Digraph.mem_permCycleList_iff_sameCycle]
    obtain ⟨n, hn⟩ :=
      ((Digraph.mem_permCycleList_iff_sameCycle σ u w).mp
        (List.mem_toFinset.mp hw_mem)).exists_nat_pow_eq
    by_contra! hall
    have hiter : ∀ k : ℕ, (σ^[k]) u ∈ S := fun k ↦ by
      induction k with
      | zero => exact hu
      | succ k ih => rw [Function.iterate_succ_apply']; exact hall _ ih
    have hpow : (σ^[n]) u = w := by rwa [← Equiv.Perm.coe_pow]
    exact hw (hpow ▸ hiter n)

/-- On a nonempty finite vertex type `V`, `permToMatrix σ` is Tour-ILP feasible if and only if
`2 ≤ Fintype.card V` and `Digraph.permCycleCount σ = 1`. -/
theorem isTourILPFeasible_permToMatrix_iff {V R : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (σ : Equiv.Perm V) :
    IsTourILPFeasible (permToMatrix σ : Matrix V V R) ↔
      2 ≤ Fintype.card V ∧ Digraph.permCycleCount σ = 1 := by
  rw [isTourILPFeasible_iff_of_outCutset]
  constructor
  · rintro ⟨hdeg, hout, hdiag, _⟩
    exact ⟨two_le_card_of_satisfiesDegree_hasZeroDiagonal hdeg hdiag,
      (satisfiesOutCutset_permToMatrix_iff σ).mp hout⟩
  · rintro ⟨hcard, hcnt⟩
    have hdeg := satisfiesDegree_permToMatrix (R := R) σ
    have hout := (satisfiesOutCutset_permToMatrix_iff (R := R) σ).mpr hcnt
    have hbin := isBinaryMatrix_permToMatrix (R := R) σ
    have hnonneg : ∀ i j : V, 0 ≤ (permToMatrix σ : Matrix V V R) i j := fun i j ↦
      ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff (permToMatrix σ : Matrix V V R)).mp
        hbin.isUnitBoxMatrix i j).1
    exact ⟨hdeg, hout, hasZeroDiagonal_of_satisfiesOutCutset hdeg hout hnonneg hcard, hbin⟩

/-- Every Tour-ILP feasible matrix on a nonempty finite vertex type `V` comes from a unique
single-cycle permutation `σ : Equiv.Perm V`. -/
theorem existsUnique_perm_of_isTourILPFeasible {V R : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x : Matrix V V R}
    (hx : IsTourILPFeasible x) :
    ∃! σ : Equiv.Perm V, Digraph.permCycleCount σ = 1 ∧ x = permToMatrix σ := by
  obtain ⟨σ, rfl, huniq⟩ := existsUnique_perm_of_satisfiesDegree_isBinaryMatrix hx.1 hx.2.2.2.2
  have hcnt : Digraph.permCycleCount σ = 1 :=
    ((isTourILPFeasible_permToMatrix_iff σ).mp hx).2
  exact ⟨σ, ⟨hcnt, rfl⟩, fun τ hτ ↦ huniq τ hτ.2⟩

/-- On a nonempty finite vertex type `V`, a matrix `x` is Tour-ILP feasible if and only if
`2 ≤ Fintype.card V` and `x = permToMatrix σ` for some single-cycle permutation `σ`. -/
theorem isTourILPFeasible_iff_exists_perm {V R : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x : Matrix V V R} :
    IsTourILPFeasible x ↔
      2 ≤ Fintype.card V ∧
        ∃ σ : Equiv.Perm V, Digraph.permCycleCount σ = 1 ∧ x = permToMatrix σ := by
  constructor
  · intro hx
    have hcard := two_le_card_of_satisfiesDegree_hasZeroDiagonal hx.1 hx.2.2.2.1
    obtain ⟨σ, hσ, _⟩ := existsUnique_perm_of_isTourILPFeasible hx
    exact ⟨hcard, σ, hσ⟩
  · rintro ⟨hcard, σ, hcnt, rfl⟩
    exact (isTourILPFeasible_permToMatrix_iff σ).mpr ⟨hcard, hcnt⟩

/-- The `{0, 1}` cycle arc-incidence matrix of a vertex list `C : List V`, with entry `1` at
`(i, j)` if `(i, j)` appears as a consecutive or closing arc in `C.zip (C.rotate 1)`, and `0`
otherwise. -/
@[expose]
def cycleToMatrix {V R : Type*} [DecidableEq V] [Zero R] [One R] (C : List V) : Matrix V V R :=
  Matrix.of fun i j ↦ if (i, j) ∈ C.zip (C.rotate 1) then 1 else 0

lemma cycleToMatrix_def {V R : Type*} [DecidableEq V] [Zero R] [One R] (C : List V) :
    (cycleToMatrix C : Matrix V V R) =
      Matrix.of (fun i j ↦ if (i, j) ∈ C.zip (C.rotate 1) then 1 else 0) := rfl

@[simp, grind =]
theorem cycleToMatrix_apply {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (C : List V) (i j : V) :
    (cycleToMatrix C : Matrix V V R) i j = if (i, j) ∈ C.zip (C.rotate 1) then 1 else 0 := rfl

/-- The cyclic tour cost of a vertex list `C : List V` with respect to an arc-cost matrix `t`,
summing consecutive arc costs together with the closing arc from last to first vertex. -/
@[expose]
def tourListCost {V R : Type*} [AddCommMonoid R] (t : Matrix V V R) (C : List V) : R :=
  (List.zipWith (fun i j ↦ t i j) C (C.rotate 1)).sum

lemma tourListCost_def {V R : Type*} [AddCommMonoid R] (t : Matrix V V R) (C : List V) :
    tourListCost t C = (List.zipWith (fun i j ↦ t i j) C (C.rotate 1)).sum := rfl

@[simp]
theorem tourListCost_nil {V R : Type*} [AddCommMonoid R] (t : Matrix V V R) :
    tourListCost t ([] : List V) = 0 := rfl

private lemma zipWith_cons_append_singleton {V α : Type*} (g : V → V → α) (u w : V) :
    ∀ xs : List V,
      List.zipWith g (u :: xs) (xs ++ [w]) =
        List.zipWith g (u :: xs) xs ++ [g ((u :: xs).getLast (List.cons_ne_nil u xs)) w]
  | [] => rfl
  | v :: ys => by
    simp only [List.cons_append, List.zipWith_cons_cons, zipWith_cons_append_singleton g v w ys,
      List.getLast_cons (List.cons_ne_nil v ys)]

/-- Explicit chain-plus-closing-arc formula for `tourListCost`: for any nonempty list `C`,
`tourListCost t C` equals the sum of consecutive arc costs `(List.zipWith (fun i j ↦ t i j) C
C.tail).sum` plus the closing arc cost `t (C.getLast h) (C.head h)`. -/
theorem tourListCost_eq_sum_chain_add_closing {V R : Type*} [AddCommMonoid R]
    (t : Matrix V V R) {C : List V} (h : C ≠ []) :
    tourListCost t C =
      (List.zipWith (fun i j ↦ t i j) C C.tail).sum + t (C.getLast h) (C.head h) := by
  cases C with
  | nil => exact absurd rfl h
  | cons a xs =>
    have hrot : (a :: xs).rotate 1 = xs ++ [a] := by simp [List.rotate_cons_succ]
    rw [tourListCost_def, hrot, zipWith_cons_append_singleton (fun i j ↦ t i j) a a xs,
      List.sum_append, List.sum_singleton, List.tail_cons, List.head_cons]

private lemma zip_rotate_one {V : Type*} (C : List V) :
    (C.rotate 1).zip ((C.rotate 1).rotate 1) = (C.zip (C.rotate 1)).rotate 1 := by
  cases C with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b xs =>
      have h1 : (a :: b :: xs).rotate 1 = (b :: xs) ++ [a] := by simp [List.rotate_cons_succ]
      have h2 : ((a :: b :: xs).rotate 1).rotate 1 = (xs ++ [a]) ++ [b] := by
        rw [h1, List.cons_append, List.rotate_cons_succ, List.rotate_zero]
      have h3 : (a :: b :: xs).zip ((a :: b :: xs).rotate 1) =
          (a, b) :: (b :: xs).zip (xs ++ [a]) := by
        rw [h1]; rfl
      rw [h3, h2, h1, List.rotate_cons_succ, List.rotate_zero,
        List.zip_append (by simp : (b :: xs).length = (xs ++ [a]).length)]
      rfl

private lemma zip_rotate {V : Type*} (C : List V) :
    ∀ k : ℕ, (C.rotate k).zip ((C.rotate k).rotate 1) = (C.zip (C.rotate 1)).rotate k
  | 0 => by simp
  | k + 1 => by
    rw [← List.rotate_rotate, zip_rotate_one (C.rotate k), zip_rotate C k, List.rotate_rotate]

/-- Rotating a vertex list by `k` steps leaves `cycleToMatrix` unchanged. -/
@[simp]
theorem cycleToMatrix_rotate {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (C : List V) (k : ℕ) :
    (cycleToMatrix (C.rotate k) : Matrix V V R) = cycleToMatrix C := by
  ext i j
  rw [cycleToMatrix_apply, cycleToMatrix_apply, zip_rotate]
  simp only [List.mem_rotate]

/-- Any two rotation-equivalent vertex lists induce the same `cycleToMatrix`. -/
theorem cycleToMatrix_of_isRotated {V R : Type*} [DecidableEq V] [Zero R] [One R]
    {C C' : List V} (hrot : C ~r C') :
    (cycleToMatrix C : Matrix V V R) = cycleToMatrix C' := by
  obtain ⟨k, rfl⟩ := hrot
  exact (cycleToMatrix_rotate C k).symm

private lemma sum_zipWith_rotate {V R : Type*} [AddCommMonoid R]
    (g : V → V → R) (C : List V) (k : ℕ) :
    (List.zipWith g (C.rotate k) ((C.rotate k).rotate 1)).sum =
      (List.zipWith g C (C.rotate 1)).sum := by
  have hmap : ∀ L : List V,
      (List.zipWith g L (L.rotate 1)).sum =
        (List.map (fun p : V × V ↦ g p.1 p.2) (L.zip (L.rotate 1))).sum :=
    fun L ↦ by rw [List.map_zip_eq_zipWith]; rfl
  rw [hmap, hmap, zip_rotate]
  exact ((List.rotate_perm (C.zip (C.rotate 1)) k).map (fun p : V × V ↦ g p.1 p.2)).sum_eq

/-- Rotating a vertex list by `k` steps leaves `tourListCost` unchanged. -/
@[simp]
theorem tourListCost_rotate {V R : Type*} [AddCommMonoid R]
    (t : Matrix V V R) (C : List V) (k : ℕ) :
    tourListCost t (C.rotate k) = tourListCost t C :=
  sum_zipWith_rotate (fun i j ↦ t i j) C k

/-- Cyclic rotation invariance of `tourListCost`: rotation-equivalent vertex lists have equal tour
cost. -/
theorem tourListCost_isRotated {V R : Type*} [AddCommMonoid R]
    (t : Matrix V V R) {C C' : List V} (hrot : C ~r C') :
    tourListCost t C = tourListCost t C' := by
  obtain ⟨k, rfl⟩ := hrot
  exact (tourListCost_rotate t C k).symm

private lemma sum_indicator_of_nodup {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] (g : V → V → R) :
    ∀ {E : List (V × V)}, E.Nodup →
      (∑ i : V, ∑ j : V, if (i, j) ∈ E then g i j else 0) =
        (E.map fun p ↦ g p.1 p.2).sum
  | [], _ => by simp
  | (i₀, j₀) :: rest, hnd => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hpt : ∀ i j : V,
        (if (i, j) ∈ (i₀, j₀) :: rest then g i j else 0) =
          (if i = i₀ ∧ j = j₀ then g i j else 0) + (if (i, j) ∈ rest then g i j else 0) := by
      intro i j
      by_cases hij : i = i₀ ∧ j = j₀
      · rcases hij with ⟨rfl, rfl⟩
        simp [hnot]
      · have hne : (i, j) ≠ (i₀, j₀) := fun hEq ↦ hij ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
        simp [hij, hne]
    simp only [hpt, Finset.sum_add_distrib, List.map_cons, List.sum_cons,
      sum_indicator_of_nodup g hnd']
    congr 1
    simp [ite_and]

private lemma sum_prod_cycle_indicator {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] (g : V → V → R) {C : List V} (hnd : C.Nodup) :
    (∑ i : V, ∑ j : V, if (i, j) ∈ C.zip (C.rotate 1) then g i j else 0) =
      (List.zipWith g C (C.rotate 1)).sum := by
  have hfst : (C.zip (C.rotate 1)).map Prod.fst = C := List.map_fst_zip (by simp)
  have hEnd : (C.zip (C.rotate 1)).Nodup := List.Nodup.of_map Prod.fst (hfst.symm ▸ hnd)
  rw [sum_indicator_of_nodup g hEnd, List.map_zip_eq_zipWith]
  rfl

/-- For every duplicate-free vertex list `C : List V`, the matrix objective `tourCost t
(cycleToMatrix C)` equals `tourListCost t C`. -/
theorem tourCost_cycleToMatrix {V R : Type*} [Fintype V] [DecidableEq V] [NonAssocSemiring R]
    (t : Matrix V V R) {C : List V} (hnd : C.Nodup) :
    tourCost t (cycleToMatrix C) = tourListCost t C := by
  rw [tourCost_def, tourListCost_def, ← sum_prod_cycle_indicator (fun i j ↦ t i j) hnd]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [cycleToMatrix_apply]

private lemma mem_zip_rotate_one_permCycleList {V : Type*} [Fintype V]
    (σ : Equiv.Perm V) (v₀ : V) (hcnt : Digraph.permCycleCount σ = 1) (i j : V) :
    (i, j) ∈ (Digraph.permCycleList σ v₀).zip ((Digraph.permCycleList σ v₀).rotate 1) ↔
      σ i = j := by
  classical
  set C := Digraph.permCycleList σ v₀
  set p := Function.minimalPeriod σ v₀
  have hcnt_img := hcnt
  rw [Digraph.permCycleCount_eq_card_image, Finset.card_eq_one] at hcnt_img
  obtain ⟨T, hT⟩ := hcnt_img
  have hall_mem : ∀ w : V, w ∈ C := fun w ↦ by
    have hv₀T : C.toFinset = T :=
      Finset.mem_singleton.mp (hT ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀))
    have hwT : (Digraph.permCycleList σ w).toFinset = T :=
      Finset.mem_singleton.mp (hT ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w))
    have hw_in : w ∈ C.toFinset := by
      rw [hv₀T, ← hwT, List.mem_toFinset, Digraph.mem_permCycleList_iff_sameCycle]
    exact List.mem_toFinset.mp hw_in
  have hClen : C.length = p := Digraph.permCycleList_length σ v₀
  have hget_rot : ∀ (k : ℕ) (hk : k < C.length),
      (C.rotate 1)[k]'(by simpa using hk) = σ (C[k]'hk) := by
    intro k hk
    rw [List.getElem_rotate]
    have hk' : k < p := hClen ▸ hk
    simp only [C, Digraph.permCycleList_def, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range]
    by_cases hlast : k + 1 < p
    · rw [Nat.mod_eq_of_lt hlast, Function.iterate_succ_apply']
    · have hkeq : k + 1 = p := by omega
      rw [hkeq, Nat.mod_self, Function.iterate_zero_apply,
        ← Function.iterate_succ_apply' σ k v₀, Nat.succ_eq_add_one, hkeq]
      exact Function.iterate_minimalPeriod.symm
  constructor
  · intro hmem
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hmem
    have hkC : k < C.length := by simpa using hk
    have hpair : (C[k]'hkC, (C.rotate 1)[k]'(by simpa using hkC)) = (i, j) := by
      simpa [List.getElem_zip] using hEq
    rw [← (Prod.mk.inj hpair).1, ← (Prod.mk.inj hpair).2, hget_rot k hkC]
  · rintro rfl
    obtain ⟨k, hkC, rfl⟩ := List.getElem_of_mem (hall_mem i)
    have hkZ : k < (C.zip (C.rotate 1)).length := by simp [hkC]
    have hpair : (C.zip (C.rotate 1))[k]'hkZ = (C[k]'hkC, σ (C[k]'hkC)) := by
      simp [List.getElem_zip, hget_rot k hkC]
    exact hpair ▸ List.getElem_mem hkZ

private lemma cycleToMatrix_permCycleList {V R : Type*} [Fintype V] [DecidableEq V]
    [Zero R] [One R] (σ : Equiv.Perm V) (v₀ : V) (hcnt : Digraph.permCycleCount σ = 1) :
    (cycleToMatrix (Digraph.permCycleList σ v₀) : Matrix V V R) = permToMatrix σ := by
  ext i j
  simp [cycleToMatrix_apply, permToMatrix_apply, mem_zip_rotate_one_permCycleList σ v₀ hcnt]

private lemma exists_perm_of_spanning_directedCycle {V R : Type*} [Fintype V] [DecidableEq V]
    [Zero R] [One R] {C : List V}
    (hC : (⊤ : Digraph V).loopless.IsDirectedCycle C) (hlen : C.length = Fintype.card V) :
    2 ≤ Fintype.card V ∧
      ∃ σ : Equiv.Perm V,
        Digraph.permCycleCount σ = 1 ∧
        (cycleToMatrix C : Matrix V V R) = permToMatrix σ ∧
        (∀ k : ℕ, ∀ hk : k < C.length, (σ^[k]) (C.head hC.ne_nil) = C[k]'hk) := by
  have hcard2 : 2 ≤ Fintype.card V :=
    hlen ▸ hC.two_le_length_of_isLoopless (Digraph.isLoopless_loopless ⊤)
  set n := Fintype.card V
  have : NeZero n := ⟨by omega⟩
  let f : ZMod n → V := fun t ↦ C[t.val]'(hlen.symm ▸ ZMod.val_lt t)
  have hfinj : Function.Injective f := fun t₁ t₂ hEq ↦ by
    have hidx : (⟨t₁.val, hlen.symm ▸ ZMod.val_lt t₁⟩ : Fin C.length) =
        ⟨t₂.val, hlen.symm ▸ ZMod.val_lt t₂⟩ :=
      (List.nodup_iff_injective_getElem.mp hC.nodup) hEq
    exact ZMod.val_injective _ (Fin.mk.inj hidx)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, ZMod.card n⟩
  let ψ : ZMod n ≃ V := Equiv.ofBijective f hfbij
  have hψ_apply : ∀ t : ZMod n, ψ t = C[t.val]'(hlen.symm ▸ ZMod.val_lt t) := fun _ ↦ rfl
  let σ : Equiv.Perm V := ψ.symm.trans ((Equiv.addRight (1 : ZMod n)).trans ψ)
  have hσ_ψ : ∀ t : ZMod n, σ (ψ t) = ψ (t + 1) := fun t ↦ by
    simp [σ, ψ.symm_apply_apply]
  have hiter_ψ : ∀ k : ℕ, (σ^[k]) (ψ 0) = ψ (k : ZMod n) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, hσ_ψ, Nat.cast_succ]
  have hcnt : Digraph.permCycleCount σ = 1 := by
    have hall_sc : ∀ v : V, σ.SameCycle (ψ 0) v := fun v ↦ by
      refine ⟨(ψ.symm v).val, ?_⟩
      rw [zpow_natCast, Equiv.Perm.coe_pow, hiter_ψ, ZMod.natCast_zmod_val, ψ.apply_symm_apply]
    have hall_eq : ∀ v : V, (Digraph.permCycleList σ v).toFinset = Finset.univ := fun v ↦ by
      ext w
      simp only [List.mem_toFinset, Digraph.mem_permCycleList_iff_sameCycle, Finset.mem_univ,
        iff_true]
      exact (hall_sc v).symm.trans (hall_sc w)
    rw [Digraph.permCycleCount_eq_card_image]
    have himg : (Finset.univ.image fun v : V ↦ (Digraph.permCycleList σ v).toFinset) =
        {Finset.univ} := by
      ext T
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hall_eq, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨ψ 0, h.symm⟩⟩
    rw [himg, Finset.card_singleton]
  have hget_rot : ∀ (k : ℕ) (hk : k < C.length),
      (C.rotate 1)[k]'(by simpa using hk) = σ (C[k]'hk) := by
    intro k hk
    rw [List.getElem_rotate]
    have hkn : k < n := hlen ▸ hk
    have hck : C[k]'hk = ψ (k : ZMod n) := by
      rw [hψ_apply]
      congr 1
      exact (ZMod.val_natCast_of_lt hkn).symm
    rw [hck, hσ_ψ, hψ_apply]
    congr 1
    have hcast : ((k : ZMod n) + 1) = ((k + 1 : ℕ) : ZMod n) := by push_cast; rfl
    rw [hcast, ZMod.val_natCast, hlen]
  have hmat : (cycleToMatrix C : Matrix V V R) = permToMatrix σ := by
    ext i j
    simp only [cycleToMatrix_apply, permToMatrix_apply]
    have hiff : (i, j) ∈ C.zip (C.rotate 1) ↔ σ i = j := by
      constructor
      · intro hmem
        obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hmem
        have hkC : k < C.length := by simpa using hk
        have hpair : (C[k]'hkC, (C.rotate 1)[k]'(by simpa using hkC)) = (i, j) := by
          simpa [List.getElem_zip] using hEq
        rw [← (Prod.mk.inj hpair).1, ← (Prod.mk.inj hpair).2, hget_rot k hkC]
      · rintro rfl
        have hi : i ∈ C := by
          have : ψ (ψ.symm i) = i := ψ.apply_symm_apply i
          rw [← this, hψ_apply]
          exact List.getElem_mem _
        obtain ⟨k, hkC, rfl⟩ := List.getElem_of_mem hi
        have hkZ : k < (C.zip (C.rotate 1)).length := by simp [hkC]
        have hpair : (C.zip (C.rotate 1))[k]'hkZ = (C[k]'hkC, σ (C[k]'hkC)) := by
          simp [List.getElem_zip, hget_rot k hkC]
        exact hpair ▸ List.getElem_mem hkZ
    by_cases h : σ i = j <;> simp [hiff, h]
  refine ⟨hcard2, σ, hcnt, hmat, fun k hk ↦ ?_⟩
  have hhead : C.head hC.ne_nil = ψ 0 := by
    rw [List.head_eq_getElem_zero, hψ_apply]
    congr 1; simp
  rw [hhead, hiter_ψ, hψ_apply]
  congr 1
  exact ZMod.val_natCast_of_lt (hlen ▸ hk)

/-- Every spanning directed cycle `C` in `(⊤ : Digraph V).loopless` yields a Tour-ILP feasible
matrix `cycleToMatrix C` and a directed Hamilton cycle in `(⊤ : Digraph V).loopless`. -/
theorem isTourILPFeasible_cycleToMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {C : List V}
    (hC : (⊤ : Digraph V).loopless.IsDirectedCycle C) (hlen : C.length = Fintype.card V) :
    IsTourILPFeasible (cycleToMatrix C : Matrix V V R) ∧
      (⊤ : Digraph V).loopless.HasDirectedHamiltonCycle := by
  obtain ⟨hcard2, σ, hcnt, hmat, _⟩ := exists_perm_of_spanning_directedCycle (R := R) hC hlen
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact ⟨hmat ▸ (isTourILPFeasible_permToMatrix_iff σ).mpr ⟨hcard2, hcnt⟩,
    hC.hasDirectedHamiltonCycle_of_length_eq_card hlen⟩

/-- Given a basepoint `v₀ : V`, every Tour-ILP feasible matrix `x` arises from a **unique**
spanning directed cycle `C` in `(⊤ : Digraph V).loopless` anchored at `C.head? = some v₀`. -/
theorem existsUnique_directedCycle_head_of_isTourILPFeasible {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (v₀ : V) {x : Matrix V V R} (hx : IsTourILPFeasible x) :
    ∃! C : List V,
      (⊤ : Digraph V).loopless.IsDirectedCycle C ∧
      C.length = Fintype.card V ∧
      C.head? = some v₀ ∧
      x = cycleToMatrix C := by
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨σ, ⟨hcnt, rfl⟩, hσ_uniq⟩ := existsUnique_perm_of_isTourILPFeasible hx
  have hfix : ∀ v : V, σ v ≠ v := (hasZeroDiagonal_permToMatrix_iff (R := R) σ).mp hx.2.2.2.1
  have h1f : (⊤ : Digraph V).loopless.IsOneFactor σ :=
    Digraph.isOneFactor_iff.mpr fun v ↦
      (Digraph.loopless_adj ⊤ v (σ v)).mpr ⟨trivial, (hfix v).symm⟩
  let C₀ := Digraph.permCycleList σ v₀
  have hC₀_cyc : (⊤ : Digraph V).loopless.IsDirectedCycle C₀ :=
    h1f.isDirectedCycle_permCycleList v₀
  have hC₀_len : C₀.length = Fintype.card V := by
    have hcnt_img := hcnt
    rw [Digraph.permCycleCount_eq_card_image, Finset.card_eq_one] at hcnt_img
    obtain ⟨T, hT⟩ := hcnt_img
    have htoFinset : C₀.toFinset = Finset.univ := by
      ext w
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      have hv₀T : C₀.toFinset = T :=
        Finset.mem_singleton.mp (hT ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀))
      have hwT : (Digraph.permCycleList σ w).toFinset = T :=
        Finset.mem_singleton.mp (hT ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w))
      have hw_in : w ∈ C₀.toFinset := by
        rw [hv₀T, ← hwT, List.mem_toFinset, Digraph.mem_permCycleList_iff_sameCycle]
      exact List.mem_toFinset.mp hw_in
    rw [← List.toFinset_card_of_nodup (Digraph.permCycleList_nodup σ v₀), htoFinset,
      Finset.card_univ]
  have hC₀_head : C₀.head? = some v₀ := by
    rw [List.head?_eq_some_head hC₀_cyc.ne_nil, List.head_eq_getElem_zero]
    simp [C₀, Digraph.permCycleList_def]
  have hC₀_mat : (permToMatrix σ : Matrix V V R) = cycleToMatrix C₀ :=
    (cycleToMatrix_permCycleList σ v₀ hcnt).symm
  refine ⟨C₀, ⟨hC₀_cyc, hC₀_len, hC₀_head, hC₀_mat⟩, ?_⟩
  rintro C ⟨hC_cyc, hC_len, hC_head, hC_mat⟩
  obtain ⟨_, τ, hτ_cnt, hτ_mat, hτ_get⟩ :=
    exists_perm_of_spanning_directedCycle (R := R) hC_cyc hC_len
  have hτ_eq : τ = σ := hσ_uniq τ ⟨hτ_cnt, hC_mat.trans hτ_mat⟩
  subst hτ_eq
  have hhead_eq : C.head hC_cyc.ne_nil = v₀ := by
    simpa [List.head?_eq_some_head hC_cyc.ne_nil] using hC_head
  refine List.ext_getElem (hC_len.trans hC₀_len.symm) fun k hk₁ hk₂ ↦ ?_
  rw [← hτ_get k hk₁, hhead_eq]
  simp [C₀, Digraph.permCycleList_def]

/-- Anchored Hamiltonian directed-cycle characterization: for any fixed start vertex `v₀ : V`,
`IsTourILPFeasible x` holds if and only if `x = cycleToMatrix C` for a spanning directed cycle `C`
in `(⊤ : Digraph V).loopless` starting at `v₀`. -/
theorem isTourILPFeasible_iff_exists_directedCycle_head {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (v₀ : V) {x : Matrix V V R} :
    IsTourILPFeasible x ↔
      ∃ C : List V,
        (⊤ : Digraph V).loopless.IsDirectedCycle C ∧
        C.length = Fintype.card V ∧
        C.head? = some v₀ ∧
        x = cycleToMatrix C :=
  ⟨fun hx ↦ let ⟨C, hC, _⟩ := existsUnique_directedCycle_head_of_isTourILPFeasible v₀ hx; ⟨C, hC⟩,
    fun ⟨_, hC, hlen, _, hEq⟩ ↦ hEq ▸ (isTourILPFeasible_cycleToMatrix hC hlen).1⟩

/-- Unanchored Hamiltonian directed-cycle characterization on any nonempty finite vertex type `V`:
`IsTourILPFeasible x` holds if and only if `x = cycleToMatrix C` for some spanning directed cycle
`C` in `(⊤ : Digraph V).loopless` of length `Fintype.card V`. -/
theorem isTourILPFeasible_iff_exists_directedCycle {V R : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x : Matrix V V R} :
    IsTourILPFeasible x ↔
      ∃ C : List V,
        (⊤ : Digraph V).loopless.IsDirectedCycle C ∧
        C.length = Fintype.card V ∧
        x = cycleToMatrix C := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun hx ↦ ?_, fun ⟨_, hC, hlen, hEq⟩ ↦ hEq ▸ (isTourILPFeasible_cycleToMatrix hC hlen).1⟩
  obtain ⟨C, ⟨hC, hlen, _, hEq⟩, _⟩ := existsUnique_directedCycle_head_of_isTourILPFeasible v₀ hx
  exact ⟨C, hC, hlen, hEq⟩

end PermAndCycleBijection

/-! ### Section 4: Existence, Global Attainment, and LP Relaxation Lower Bound -/

section ExistenceAndLPRelaxation

/-- When `2 ≤ Fintype.card V`, there exists at least one Tour-ILP feasible tour matrix on `V`. -/
theorem exists_isTourILPFeasible_of_two_le_card {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (hcard : 2 ≤ Fintype.card V) :
    ∃ x : Matrix V V R, IsTourILPFeasible x := by
  have hham := Digraph.hasDirectedHamiltonCycle_top_loopless hcard
  obtain ⟨C, hC, hlen⟩ :=
    Digraph.exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
  exact ⟨cycleToMatrix C, (isTourILPFeasible_cycleToMatrix hC hlen).1⟩

/-- Whenever `2 ≤ Fintype.card V`, the finite nonempty feasible set `{x | IsTourILPFeasible x}`
attains a global minimum of `tourCost t` for every cost matrix `t : Matrix V V R` over a linearly
ordered commutative ring `R` (in particular `R = ℝ`). -/
theorem exists_isMinOn_tourCost_ilp {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (hcard : 2 ≤ Fintype.card V)
    (t : Matrix V V R) :
    ∃ xStar ∈ {x : Matrix V V R | IsTourILPFeasible x},
      IsMinOn (tourCost t) {x : Matrix V V R | IsTourILPFeasible x} xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    PaperLib.UnitCommitment.exists_max_of_finite_binary (α := Rᵒᵈ)
      (P := IsTourILPFeasible) (fun _ hx ↦ hx.2.2.2.2)
      (exists_isTourILPFeasible_of_two_le_card hcard)
      (fun x ↦ OrderDual.toDual (tourCost t x))
  exact ⟨xStar, hxStar, fun x hx ↦ hmin x hx⟩

/-- Given `2 ≤ Fintype.card V` and a start vertex `v₀ : V`, there exists an anchored optimal
Hamiltonian directed cycle `CStar` starting at `v₀` whose tour cost minimizes `tourCost t` over all
Tour-ILP feasible matrices. -/
theorem exists_optimal_anchored_directedCycle {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (hcard : 2 ≤ Fintype.card V)
    (v₀ : V) (t : Matrix V V R) :
    ∃ CStar : List V,
      (⊤ : Digraph V).loopless.IsDirectedCycle CStar ∧
      CStar.length = Fintype.card V ∧
      CStar.head? = some v₀ ∧
      IsTourILPFeasible (cycleToMatrix CStar : Matrix V V R) ∧
      tourCost t (cycleToMatrix CStar) = tourListCost t CStar ∧
      ∀ x : Matrix V V R, IsTourILPFeasible x → tourListCost t CStar ≤ tourCost t x := by
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_tourCost_ilp hcard t
  obtain ⟨CStar, ⟨hC, hlen, hhead, hEq⟩, _⟩ :=
    existsUnique_directedCycle_head_of_isTourILPFeasible v₀ hxStar
  subst hEq
  have hcost : tourCost t (cycleToMatrix CStar) = tourListCost t CStar :=
    tourCost_cycleToMatrix t hC.nodup
  exact ⟨CStar, hC, hlen, hhead, hxStar, hcost, fun x hx ↦ hcost ▸ hmin hx⟩

/-- Every Tour-ILP feasible matrix is Tour-LP feasible. -/
theorem IsTourILPFeasible.isTourLPFeasible {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] [One R] [Preorder R] [ZeroLEOneClass R] {x : Matrix V V R}
    (hx : IsTourILPFeasible x) : IsTourLPFeasible x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.isUnitBoxMatrix⟩

/-- The continuous Tour-LP feasible set `{x : Matrix V V R | IsTourLPFeasible x}` is convex over
any ordered semiring `R`. -/
theorem convex_isTourLPFeasible {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    Convex R {x : Matrix V V R | IsTourLPFeasible x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, fun i ↦ ?_,
    PaperLib.UnitCommitment.convex_isUnitBoxMatrix hx.2.2.2.2 hy.2.2.2.2 ha hb hab⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1.1 j, hy.1.1 j, mul_one, hab]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1.2 i, hy.1.2 i, mul_one, hab]
  · intro S hne hne_univ
    have hsum : (∑ i ∈ S, ∑ j ∈ Sᶜ, (a • x + b • y) i j) =
        a * (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) + b * (∑ i ∈ S, ∑ j ∈ Sᶜ, y i j) := by
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    calc
      (1 : R) = a * 1 + b * 1 := by rw [mul_one, mul_one, hab]
      _ ≤ a * (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) + b * (∑ i ∈ S, ∑ j ∈ Sᶜ, y i j) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 S hne hne_univ) ha)
          (mul_le_mul_of_nonneg_left (hy.2.1 S hne hne_univ) hb)
      _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, (a • x + b • y) i j := hsum.symm
  · intro S hne hne_univ
    have hsum : (∑ i ∈ Sᶜ, ∑ j ∈ S, (a • x + b • y) i j) =
        a * (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) + b * (∑ i ∈ Sᶜ, ∑ j ∈ S, y i j) := by
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    calc
      (1 : R) = a * 1 + b * 1 := by rw [mul_one, mul_one, hab]
      _ ≤ a * (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) + b * (∑ i ∈ Sᶜ, ∑ j ∈ S, y i j) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.1 S hne hne_univ) ha)
          (mul_le_mul_of_nonneg_left (hy.2.2.1 S hne hne_univ) hb)
      _ = ∑ i ∈ Sᶜ, ∑ j ∈ S, (a • x + b • y) i j := hsum.symm
  · simp [hx.2.2.2.1 i, hy.2.2.2.1 i]

/-- For every real travel-time matrix `t : Matrix V V ℝ`, the image of `tourCost t` on the
continuous Tour-LP feasible set is bounded below. -/
theorem bddBelow_image_tourCost_isTourLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (t : Matrix V V ℝ) :
    BddBelow (tourCost t '' {x : Matrix V V ℝ | IsTourLPFeasible x}) := by
  refine ⟨-(∑ i : V, ∑ j : V, |t i j|), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [tourCost_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hx0, hx1⟩ := (PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 i j
  rcases le_or_gt 0 (t i j) with ht | ht
  · have h1 : -|t i j| ≤ 0 := neg_nonpos.mpr (abs_nonneg (t i j))
    exact h1.trans (mul_nonneg ht hx0)
  · rw [abs_of_neg ht, neg_neg]
    nlinarith

/-- **Tour-LP relaxation lower bound**: for `2 ≤ Fintype.card V` and any `t : Matrix V V ℝ`, the
optimal objective value of the continuous Tour-LP relaxation is at most the optimal objective value
of the integer Tour-ILP. -/
theorem tourLPOptVal_le_tourILPOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (t : Matrix V V ℝ) :
    sInf (tourCost t '' {x : Matrix V V ℝ | IsTourLPFeasible x}) ≤
      sInf (tourCost t '' {x : Matrix V V ℝ | IsTourILPFeasible x}) := by
  obtain ⟨x₀, hx₀⟩ := exists_isTourILPFeasible_of_two_le_card (R := ℝ) hcard
  exact csInf_le_csInf (bddBelow_image_tourCost_isTourLPFeasible t)
    ⟨tourCost t x₀, x₀, hx₀, rfl⟩
    (Set.image_mono fun _ hx ↦ hx.isTourLPFeasible)

end ExistenceAndLPRelaxation

/-! ### Section 5: Concrete `Fin 4` Subtour Separation Witness -/

section Fin4Separation

/-- The `4 × 4` binary arc-decision matrix of the two disjoint `2`-cycles `(0 ↔ 1)` and `(2 ↔ 3)`
on `Fin 4`. -/
@[expose]
def fin4TwoCycleMatrix {R : Type*} [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

lemma fin4TwoCycleMatrix_def {R : Type*} [Zero R] [One R] :
    (fin4TwoCycleMatrix : Matrix (Fin 4) (Fin 4) R) =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
        then 1 else 0 := rfl

@[simp, grind =]
theorem fin4TwoCycleMatrix_apply {R : Type*} [Zero R] [One R] (i j : Fin 4) :
    (fin4TwoCycleMatrix : Matrix (Fin 4) (Fin 4) R) i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      then 1 else 0 := rfl

/-- Concrete `4 × 4` two-cluster block travel-time matrix on `Fin 4`, with diagonal `0`,
intra-cluster travel cost `1` inside `{0, 1}` and `{2, 3}`, and inter-cluster travel cost `2`
between `{0, 1}` and `{2, 3}`. -/
@[expose]
def fin4BlockCostMatrix {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 2] :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = j then 0 else if (i.val < 2 ↔ j.val < 2) then 1 else 2

lemma fin4BlockCostMatrix_def {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 2] :
    (fin4BlockCostMatrix : Matrix (Fin 4) (Fin 4) R) =
      Matrix.of fun i j ↦
        if i = j then 0 else if (i.val < 2 ↔ j.val < 2) then 1 else 2 := rfl

@[simp, grind =]
theorem fin4BlockCostMatrix_apply {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 2]
    (i j : Fin 4) :
    (fin4BlockCostMatrix : Matrix (Fin 4) (Fin 4) R) i j =
      if i = j then 0 else if (i.val < 2 ↔ j.val < 2) then 1 else 2 := rfl

/-- `fin4TwoCycleMatrix` satisfies the loopless assignment constraints
(`IsAssignmentILPFeasible`). -/
theorem isAssignmentILPFeasible_fin4TwoCycleMatrix (R : Type*) [AddCommMonoid R] [One R] :
    IsAssignmentILPFeasible (fin4TwoCycleMatrix : Matrix (Fin 4) (Fin 4) R) := by
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    fin_cases j <;> simp [fin4TwoCycleMatrix_apply]
  · rw [Fin.sum_univ_four]
    fin_cases i <;> simp [fin4TwoCycleMatrix_apply]
  · fin_cases i <;> simp [fin4TwoCycleMatrix_apply]
  · rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [fin4TwoCycleMatrix_apply]

/-- Across the proper nonempty cut `S = {0, 1}` on `Fin 4`, `fin4TwoCycleMatrix` has zero outgoing
flow. -/
theorem outCut_fin4TwoCycleMatrix_pair (R : Type*) [AddCommMonoid R] [One R] :
    ∑ i ∈ ({0, 1} : Finset (Fin 4)), ∑ j ∈ ({0, 1} : Finset (Fin 4))ᶜ,
      (fin4TwoCycleMatrix : Matrix (Fin 4) (Fin 4) R) i j = 0 := by
  have hcompl : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  rw [hcompl]
  simp [fin4TwoCycleMatrix_apply]

/-- `fin4TwoCycleMatrix` violates `SatisfiesOutCutset` (witnessed on `S = {0, 1}`). -/
theorem not_satisfiesOutCutset_fin4TwoCycleMatrix (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ SatisfiesOutCutset (fin4TwoCycleMatrix : Matrix (Fin 4) (Fin 4) R) := by
  intro hout
  have hne : ({0, 1} : Finset (Fin 4)).Nonempty := by simp
  have hne_univ : ({0, 1} : Finset (Fin 4)) ≠ Finset.univ := by decide
  have hcut := hout {0, 1} hne hne_univ
  rw [outCut_fin4TwoCycleMatrix_pair] at hcut
  exact not_le_of_gt zero_lt_one hcut

/-- `fin4TwoCycleMatrix` is not Tour-LP feasible. -/
theorem not_isTourLPFeasible_fin4TwoCycleMatrix (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ IsTourLPFeasible (fin4TwoCycleMatrix : Matrix (Fin 4) (Fin 4) R) :=
  fun hx ↦ not_satisfiesOutCutset_fin4TwoCycleMatrix R hx.2.1

/-- `fin4TwoCycleMatrix` is not Tour-ILP feasible. -/
theorem not_isTourILPFeasible_fin4TwoCycleMatrix (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ IsTourILPFeasible (fin4TwoCycleMatrix : Matrix (Fin 4) (Fin 4) R) :=
  fun hx ↦ not_satisfiesOutCutset_fin4TwoCycleMatrix R hx.2.1

/-- Under `fin4BlockCostMatrix`, the two-subtour matrix `fin4TwoCycleMatrix` has total cost `4`. -/
theorem tourCost_fin4BlockCostMatrix_fin4TwoCycleMatrix (R : Type*) [Semiring R] :
    tourCost (fin4BlockCostMatrix : Matrix (Fin 4) (Fin 4) R) fin4TwoCycleMatrix = 4 := by
  rw [tourCost_def]
  simp only [Fin.sum_univ_four, fin4BlockCostMatrix_apply, fin4TwoCycleMatrix_apply]
  norm_num

/-- Every Tour-LP feasible matrix on `Fin 4` has cost at least `6` with respect to
`fin4BlockCostMatrix`. -/
theorem six_le_tourCost_fin4BlockCostMatrix_of_isTourLPFeasible
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Matrix (Fin 4) (Fin 4) R} (hx : IsTourLPFeasible x) :
    6 ≤ tourCost fin4BlockCostMatrix x := by
  let S : Finset (Fin 4) := {0, 1}
  have hSne : S.Nonempty := by simp [S]
  have hSuniv : S ≠ Finset.univ := by decide
  have hScompl : Sᶜ = ({2, 3} : Finset (Fin 4)) := by decide
  have hout : (1 : R) ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := hx.2.1 S hSne hSuniv
  have hin : (1 : R) ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := hx.2.2.1 S hSne hSuniv
  have hr0 := hx.1.2 0; have hr1 := hx.1.2 1; have hr2 := hx.1.2 2; have hr3 := hx.1.2 3
  have hd0 := hx.2.2.2.1 0; have hd1 := hx.2.2.2.1 1
  have hd2 := hx.2.2.2.1 2; have hd3 := hx.2.2.2.1 3
  rw [Fin.sum_univ_four] at hr0 hr1 hr2 hr3
  rw [hScompl] at hout hin
  simp only [S, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] at hout hin
  rw [tourCost_def]
  simp only [Fin.sum_univ_four, fin4BlockCostMatrix_apply]
  norm_num at *
  linarith

/-- **Subtour separation on `Fin 4` (LP & ILP)**: `fin4TwoCycleMatrix` attains strictly smaller
cost on `fin4BlockCostMatrix` (`4 < 6`) than every Tour-LP feasible matrix. -/
theorem tourCost_fin4TwoCycleMatrix_lt_of_isTourLPFeasible
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Matrix (Fin 4) (Fin 4) R} (hx : IsTourLPFeasible x) :
    tourCost (fin4BlockCostMatrix : Matrix (Fin 4) (Fin 4) R) fin4TwoCycleMatrix <
      tourCost fin4BlockCostMatrix x := by
  rw [tourCost_fin4BlockCostMatrix_fin4TwoCycleMatrix]
  have h6 := six_le_tourCost_fin4BlockCostMatrix_of_isTourLPFeasible hx
  linarith [(zero_lt_one : (0 : R) < 1)]

/-- **Subtour separation on `Fin 4` (ILP)**: `fin4TwoCycleMatrix` satisfies
`IsAssignmentILPFeasible`, violates `SatisfiesOutCutset`, and attains strictly smaller cost on
`fin4BlockCostMatrix` than every `IsTourILPFeasible` tour. -/
theorem tourCost_fin4TwoCycleMatrix_lt_of_isTourILPFeasible
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Matrix (Fin 4) (Fin 4) R} (hx : IsTourILPFeasible x) :
    tourCost (fin4BlockCostMatrix : Matrix (Fin 4) (Fin 4) R) fin4TwoCycleMatrix <
      tourCost fin4BlockCostMatrix x :=
  tourCost_fin4TwoCycleMatrix_lt_of_isTourLPFeasible hx.isTourLPFeasible

/-- Tightness of the lower bound `6` on `Fin 4`: the Hamiltonian directed cycle `[0, 1, 2, 3]`
is Tour-ILP feasible and achieves exact cost `6` under `fin4BlockCostMatrix`. -/
theorem exists_isTourILPFeasible_tourCost_fin4BlockCostMatrix_eq_six
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    let C : List (Fin 4) := [0, 1, 2, 3]
    IsTourILPFeasible (cycleToMatrix C : Matrix (Fin 4) (Fin 4) R) ∧
      tourCost (fin4BlockCostMatrix : Matrix (Fin 4) (Fin 4) R) (cycleToMatrix C) = 6 := by
  intro C
  have hC : (⊤ : Digraph (Fin 4)).loopless.IsDirectedCycle C := by
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, by simp [C, Digraph.loopless_adj]⟩
    simp [C, List.isChain_cons_cons, Digraph.loopless_adj]
  refine ⟨(isTourILPFeasible_cycleToMatrix hC (by decide)).1, ?_⟩
  rw [tourCost_cycleToMatrix _ hC.nodup, tourListCost_def]
  simp [C, List.rotate_cons_succ, fin4BlockCostMatrix_apply]
  norm_num

end Fin4Separation

end PaperLib.Optimization.TravelingSalesman
