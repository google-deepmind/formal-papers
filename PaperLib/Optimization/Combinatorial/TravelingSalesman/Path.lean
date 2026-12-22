module

public import PaperLib.Optimization.Combinatorial.TravelingSalesman.Tour

/-!
# Path Traveling Salesman Problem: Cutset ILP, Path Bijections, and Tour Reduction

This module develops the cutset integer linear programming (ILP) formulation and continuous LP
relaxation of the asymmetric Path Traveling Salesman Problem (Path-TSP) with prescribed start vertex
`v₀` and end vertex `v_d` on finite vertex types `V`, built on `Matrix V V R`,
`PaperLib.UnitCommitment.IsBinaryMatrix`, `PaperLib.UnitCommitment.IsUnitBoxMatrix`,
`Digraph.IsDirectedPathFromTo`, and `PaperLib.Optimization.Combinatorial.TravelingSalesman.Tour`.

## Main declarations

- **Feasibility predicates and matrix encodings**:
  `PaperLib.Optimization.TravelingSalesman.SatisfiesPathDegree`,
  `PaperLib.Optimization.TravelingSalesman.SatisfiesPathOutCutset`,
  `PaperLib.Optimization.TravelingSalesman.SatisfiesPathInCutset`,
  `PaperLib.Optimization.TravelingSalesman.IsPathLPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.IsPathILPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.closePathWithReturnArc`,
  `PaperLib.Optimization.TravelingSalesman.pathToMatrix`,
  `PaperLib.Optimization.TravelingSalesman.pathListCost`.
- **Path cut-flow algebra, cutset equivalence, and loop exclusion**:
  `PaperLib.Optimization.TravelingSalesman.path_cut_flow_sub_eq_of_satisfiesPathDegree`,
  `PaperLib.Optimization.TravelingSalesman.path_cut_flow_diff_of_satisfiesPathDegree`,
  `PaperLib.Optimization.TravelingSalesman.satisfiesPathOutCutset_iff_satisfiesPathInCutset`,
  `PaperLib.Optimization.TravelingSalesman.hasZeroDiagonal_of_satisfiesPathOutCutset`,
  `PaperLib.Optimization.TravelingSalesman.not_isPathLPFeasible_of_eq`,
  `PaperLib.Optimization.TravelingSalesman.not_isPathILPFeasible_of_eq`.
- **Return-arc bijection with Tour-TSP**:
  `PaperLib.Optimization.TravelingSalesman.IsPathLPFeasible.isTourLPFeasible_closePath`,
  `PaperLib.Optimization.TravelingSalesman.isPathLPFeasible_iff_isTourLPFeasible_closePath`,
  `PaperLib.Optimization.TravelingSalesman.isPathILPFeasible_iff_isTourILPFeasible_closePath`,
  `PaperLib.Optimization.TravelingSalesman.tourCost_closePathWithReturnArc`.
- **Hamiltonian directed-path bijection**:
  `PaperLib.Optimization.TravelingSalesman.tourCost_pathToMatrix`,
  `PaperLib.Optimization.TravelingSalesman.isPathILPFeasible_pathToMatrix`,
  `PaperLib.Optimization.TravelingSalesman.existsUnique_directedPathFromTo_of_isPathILPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.isPathILPFeasible_iff_exists_directedPathFromTo`.
- **Existence, attainment, LP lower bound, and finite separation witnesses**:
  `PaperLib.Optimization.TravelingSalesman.exists_isPathILPFeasible_of_ne`,
  `PaperLib.Optimization.TravelingSalesman.exists_isMinOn_pathCost_ilp`,
  `PaperLib.Optimization.TravelingSalesman.exists_optimal_directedPathFromTo`,
  `PaperLib.Optimization.TravelingSalesman.IsPathILPFeasible.isPathLPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.convex_isPathLPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.bddBelow_image_pathCost_isPathLPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.pathLPOptVal_le_pathILPOptVal`,
  `PaperLib.Optimization.TravelingSalesman.fin3PathCostMatrix`,
  `PaperLib.Optimization.TravelingSalesman.isPathILPFeasible_fin3Path`,
  `PaperLib.Optimization.TravelingSalesman.fin3Path_optimal_of_isPathLPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.fin4PathSubtourMatrix`,
  `PaperLib.Optimization.TravelingSalesman.fin4PathBlockCostMatrix`,
  `PaperLib.Optimization.TravelingSalesman.satisfiesPathDegree_fin4PathSubtourMatrix`,
  `PaperLib.Optimization.TravelingSalesman.not_satisfiesPathOutCutset_fin4PathSubtourMatrix`,
  `PaperLib.Optimization.TravelingSalesman.tourCost_fin4PathSubtourMatrix_lt_of_isPathILPFeasible`,
  `PaperLib.Optimization.TravelingSalesman.exists_isPathILPFeasible_fin4PathBlockCost_eq_five`.

## References

* Xiaotong Guo, Baichuan Mo, Qingyi Wang, *Amazon Last-Mile Delivery Trajectory Prediction Using
  Hierarchical TSP with Customized Cost Matrix*, arXiv:2302.02102 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.TravelingSalesman

/-! ### Section 1: Path Degree, Cutset, and Feasibility Predicates -/

section Defs

/-- A matrix `x : Matrix V V R` satisfies the `(v₀, v_d)` Path-TSP degree constraints if every
interior vertex has unit in-degree and unit out-degree, `v₀` has out-degree `1` and in-degree `0`,
and `v_d` has in-degree `1` and out-degree `0`. -/
@[expose]
def SatisfiesPathDegree {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    (v₀ v_d : V) (x : Matrix V V R) : Prop :=
  (∀ j : V, j ≠ v₀ → j ≠ v_d → ∑ i : V, x i j = 1) ∧
  (∀ i : V, i ≠ v₀ → i ≠ v_d → ∑ j : V, x i j = 1) ∧
  (∑ j : V, x v₀ j = 1) ∧
  (∑ i : V, x i v_d = 1) ∧
  (∑ j : V, x v_d j = 0) ∧
  (∑ i : V, x i v₀ = 0)

lemma satisfiesPathDegree_def {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    (v₀ v_d : V) (x : Matrix V V R) :
    SatisfiesPathDegree v₀ v_d x =
      ((∀ j : V, j ≠ v₀ → j ≠ v_d → ∑ i : V, x i j = 1) ∧
      (∀ i : V, i ≠ v₀ → i ≠ v_d → ∑ j : V, x i j = 1) ∧
      (∑ j : V, x v₀ j = 1) ∧
      (∑ i : V, x i v_d = 1) ∧
      (∑ j : V, x v_d j = 0) ∧
      (∑ i : V, x i v₀ = 0)) := rfl

@[grind =]
theorem satisfiesPathDegree_iff {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    {v₀ v_d : V} {x : Matrix V V R} :
    SatisfiesPathDegree v₀ v_d x ↔
      (∀ j : V, j ≠ v₀ → j ≠ v_d → ∑ i : V, x i j = 1) ∧
      (∀ i : V, i ≠ v₀ → i ≠ v_d → ∑ j : V, x i j = 1) ∧
      (∑ j : V, x v₀ j = 1) ∧
      (∑ i : V, x i v_d = 1) ∧
      (∑ j : V, x v_d j = 0) ∧
      (∑ i : V, x i v₀ = 0) := Iff.rfl

/-- Reformulation of `SatisfiesPathDegree` via `PaperLib.UnitCommitment.colSum` and
`PaperLib.UnitCommitment.rowSum`. -/
theorem satisfiesPathDegree_iff_colSum_and_rowSum {V R : Type*} [Fintype V] [AddCommMonoid R]
    [One R] {v₀ v_d : V} {x : Matrix V V R} :
    SatisfiesPathDegree v₀ v_d x ↔
      (∀ j : V, j ≠ v₀ → j ≠ v_d → PaperLib.UnitCommitment.colSum x j = 1) ∧
      (∀ i : V, i ≠ v₀ → i ≠ v_d → PaperLib.UnitCommitment.rowSum x i = 1) ∧
      (PaperLib.UnitCommitment.rowSum x v₀ = 1) ∧
      (PaperLib.UnitCommitment.colSum x v_d = 1) ∧
      (PaperLib.UnitCommitment.rowSum x v_d = 0) ∧
      (PaperLib.UnitCommitment.colSum x v₀ = 0) := by
  simp [satisfiesPathDegree_iff]

/-- Matrix transposition reverses path direction in `SatisfiesPathDegree` from `(v₀, v_d)` to
`(v_d, v₀)`. -/
theorem SatisfiesPathDegree.transpose {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    {v₀ v_d : V} {x : Matrix V V R} (h : SatisfiesPathDegree v₀ v_d x) :
    SatisfiesPathDegree v_d v₀ xᵀ :=
  ⟨fun j hj1 hj2 ↦ h.2.1 j hj2 hj1, fun i hi1 hi2 ↦ h.1 i hi2 hi1,
    h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- A matrix `x : Matrix V V R` satisfies the outgoing Path-TSP cutset constraints for terminal
vertex `v_d` if every nonempty vertex subset `S : Finset V` with `v_d ∉ S` has outgoing flow at
least `1`. -/
@[expose]
def SatisfiesPathOutCutset {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] (v_d : V) (x : Matrix V V R) : Prop :=
  ∀ S : Finset V, S.Nonempty → v_d ∉ S → 1 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j

lemma satisfiesPathOutCutset_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] (v_d : V) (x : Matrix V V R) :
    SatisfiesPathOutCutset v_d x =
      (∀ S : Finset V, S.Nonempty → v_d ∉ S → 1 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) := rfl

@[grind =]
theorem satisfiesPathOutCutset_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] {v_d : V} {x : Matrix V V R} :
    SatisfiesPathOutCutset v_d x ↔
      ∀ S : Finset V, S.Nonempty → v_d ∉ S → 1 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := Iff.rfl

/-- A matrix `x : Matrix V V R` satisfies the incoming Path-TSP cutset constraints for initial
vertex `v₀` if every nonempty vertex subset `S : Finset V` with `v₀ ∉ S` has incoming flow at
least `1`. -/
@[expose]
def SatisfiesPathInCutset {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] (v₀ : V) (x : Matrix V V R) : Prop :=
  ∀ S : Finset V, S.Nonempty → v₀ ∉ S → 1 ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j

lemma satisfiesPathInCutset_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] (v₀ : V) (x : Matrix V V R) :
    SatisfiesPathInCutset v₀ x =
      (∀ S : Finset V, S.Nonempty → v₀ ∉ S → 1 ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) := rfl

@[grind =]
theorem satisfiesPathInCutset_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] {v₀ : V} {x : Matrix V V R} :
    SatisfiesPathInCutset v₀ x ↔
      ∀ S : Finset V, S.Nonempty → v₀ ∉ S → 1 ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := Iff.rfl

/-- Outgoing path cutsets on `xᵀ` coincide with incoming path cutsets on `x`. -/
theorem satisfiesPathOutCutset_transpose_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] [One R] [LE R] {v : V} {x : Matrix V V R} :
    SatisfiesPathOutCutset v xᵀ ↔ SatisfiesPathInCutset v x := by
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [show (∑ i ∈ S, ∑ j ∈ Sᶜ, xᵀ i j) = ∑ j ∈ Sᶜ, ∑ i ∈ S, x j i from Finset.sum_comm]

/-- Incoming path cutsets on `xᵀ` coincide with outgoing path cutsets on `x`. -/
theorem satisfiesPathInCutset_transpose_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] [One R] [LE R] {v : V} {x : Matrix V V R} :
    SatisfiesPathInCutset v xᵀ ↔ SatisfiesPathOutCutset v x := by
  rw [← satisfiesPathOutCutset_transpose_iff, Matrix.transpose_transpose]

/-- Continuous `(v₀, v_d)` Path-TSP LP relaxation feasibility: path degree equations, outgoing and
incoming path cutset inequalities, zero diagonal, and continuous unit-box bounds
`0 ≤ x i j ≤ 1`. -/
@[expose]
def IsPathLPFeasible {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R] [LE R]
    (v₀ v_d : V) (x : Matrix V V R) : Prop :=
  SatisfiesPathDegree v₀ v_d x ∧ SatisfiesPathOutCutset v_d x ∧ SatisfiesPathInCutset v₀ x ∧
    HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsUnitBoxMatrix x

lemma isPathLPFeasible_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] (v₀ v_d : V) (x : Matrix V V R) :
    IsPathLPFeasible v₀ v_d x =
      (SatisfiesPathDegree v₀ v_d x ∧ SatisfiesPathOutCutset v_d x ∧
        SatisfiesPathInCutset v₀ x ∧ HasZeroDiagonal x ∧
        PaperLib.UnitCommitment.IsUnitBoxMatrix x) := rfl

@[grind =]
theorem isPathLPFeasible_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] {v₀ v_d : V} {x : Matrix V V R} :
    IsPathLPFeasible v₀ v_d x ↔
      SatisfiesPathDegree v₀ v_d x ∧ SatisfiesPathOutCutset v_d x ∧
        SatisfiesPathInCutset v₀ x ∧ HasZeroDiagonal x ∧
        PaperLib.UnitCommitment.IsUnitBoxMatrix x := Iff.rfl

/-- Integer `(v₀, v_d)` Path-TSP ILP feasibility: path degree equations, outgoing and incoming path
cutset inequalities, zero diagonal, and binary `{0, 1}` integrality. -/
@[expose]
def IsPathILPFeasible {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R] [LE R]
    (v₀ v_d : V) (x : Matrix V V R) : Prop :=
  SatisfiesPathDegree v₀ v_d x ∧ SatisfiesPathOutCutset v_d x ∧ SatisfiesPathInCutset v₀ x ∧
    HasZeroDiagonal x ∧ PaperLib.UnitCommitment.IsBinaryMatrix x

lemma isPathILPFeasible_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] (v₀ v_d : V) (x : Matrix V V R) :
    IsPathILPFeasible v₀ v_d x =
      (SatisfiesPathDegree v₀ v_d x ∧ SatisfiesPathOutCutset v_d x ∧
        SatisfiesPathInCutset v₀ x ∧ HasZeroDiagonal x ∧
        PaperLib.UnitCommitment.IsBinaryMatrix x) := rfl

@[grind =]
theorem isPathILPFeasible_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    [LE R] {v₀ v_d : V} {x : Matrix V V R} :
    IsPathILPFeasible v₀ v_d x ↔
      SatisfiesPathDegree v₀ v_d x ∧ SatisfiesPathOutCutset v_d x ∧
        SatisfiesPathInCutset v₀ x ∧ HasZeroDiagonal x ∧
        PaperLib.UnitCommitment.IsBinaryMatrix x := Iff.rfl

/-- Every Path-ILP feasible matrix is Path-LP feasible. -/
theorem IsPathILPFeasible.isPathLPFeasible {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] [One R] [Preorder R] [ZeroLEOneClass R] {v₀ v_d : V} {x : Matrix V V R}
    (hx : IsPathILPFeasible v₀ v_d x) : IsPathLPFeasible v₀ v_d x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.isUnitBoxMatrix⟩

/-- Matrix transposition reverses path endpoints in `IsPathLPFeasible`. -/
theorem IsPathLPFeasible.transpose {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] {v₀ v_d : V} {x : Matrix V V R} (hx : IsPathLPFeasible v₀ v_d x) :
    IsPathLPFeasible v_d v₀ xᵀ :=
  ⟨hx.1.transpose, satisfiesPathOutCutset_transpose_iff.mpr hx.2.2.1,
    satisfiesPathInCutset_transpose_iff.mpr hx.2.1, hx.2.2.2.1.transpose,
    (PaperLib.UnitCommitment.isUnitBoxMatrix_iff xᵀ).mpr fun i j ↦
      (PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 j i⟩

/-- Matrix transposition reverses path endpoints in `IsPathILPFeasible`. -/
theorem IsPathILPFeasible.transpose {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] {v₀ v_d : V} {x : Matrix V V R} (hx : IsPathILPFeasible v₀ v_d x) :
    IsPathILPFeasible v_d v₀ xᵀ :=
  ⟨hx.1.transpose, satisfiesPathOutCutset_transpose_iff.mpr hx.2.2.1,
    satisfiesPathInCutset_transpose_iff.mpr hx.2.1, hx.2.2.2.1.transpose,
    (PaperLib.UnitCommitment.isBinaryMatrix_iff xᵀ).mpr fun i j ↦
      (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hx.2.2.2.2 j i⟩

/-- Closing a `(v₀, v_d)` path matrix `x` by inserting the dummy return arc `(v_d, v₀)` with
weight `1`. -/
@[expose]
def closePathWithReturnArc {V R : Type*} [DecidableEq V] [One R]
    (v₀ v_d : V) (x : Matrix V V R) : Matrix V V R :=
  Matrix.of fun i j ↦ if i = v_d ∧ j = v₀ then 1 else x i j

lemma closePathWithReturnArc_def {V R : Type*} [DecidableEq V] [One R]
    (v₀ v_d : V) (x : Matrix V V R) :
    closePathWithReturnArc v₀ v_d x =
      Matrix.of (fun i j ↦ if i = v_d ∧ j = v₀ then 1 else x i j) := rfl

@[simp, grind =]
theorem closePathWithReturnArc_apply {V R : Type*} [DecidableEq V] [One R]
    (v₀ v_d : V) (x : Matrix V V R) (i j : V) :
    closePathWithReturnArc v₀ v_d x i j = if i = v_d ∧ j = v₀ then 1 else x i j := rfl

@[simp]
theorem closePathWithReturnArc_transpose {V R : Type*} [DecidableEq V] [One R]
    (v₀ v_d : V) (x : Matrix V V R) :
    (closePathWithReturnArc v₀ v_d x)ᵀ = closePathWithReturnArc v_d v₀ xᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, closePathWithReturnArc_apply, and_comm]

/-- Adding the dummy return arc `(v_d, v₀)` when `x v_d v₀ = 0` increases `tourCost t x` by
`t v_d v₀`. -/
theorem tourCost_closePathWithReturnArc {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (t : Matrix V V R) {v₀ v_d : V} {x : Matrix V V R}
    (hx0 : x v_d v₀ = 0) :
    tourCost t (closePathWithReturnArc v₀ v_d x) = tourCost t x + t v_d v₀ := by
  have hpt : ∀ i j : V,
      t i j * closePathWithReturnArc v₀ v_d x i j =
        t i j * x i j + if i = v_d ∧ j = v₀ then t v_d v₀ else 0 := fun i j ↦ by
    by_cases h : i = v_d ∧ j = v₀
    · rcases h with ⟨rfl, rfl⟩
      simp [hx0]
    · simp [h]
  simp only [tourCost_def, hpt, Finset.sum_add_distrib]
  congr 1
  simp [ite_and]

end Defs

/-! ### Section 2: Cut-Flow Conservation, Loop Exclusion, and Tour-TSP Reduction -/

section CutFlowAndTourReduction

private lemma sum_row_eq_ite {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    {v₀ v_d : V} {x : Matrix V V R} (hdeg : SatisfiesPathDegree v₀ v_d x) (i : V) :
    ∑ j : V, x i j = if i = v_d then 0 else 1 := by
  by_cases hid : i = v_d
  · subst hid; simpa using hdeg.2.2.2.2.1
  · by_cases hi0 : i = v₀
    · subst hi0; simp [hid, hdeg.2.2.1]
    · simp [hid, hdeg.2.1 i hi0 hid]

private lemma sum_col_eq_ite {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R] [One R]
    {v₀ v_d : V} {x : Matrix V V R} (hdeg : SatisfiesPathDegree v₀ v_d x) (j : V) :
    ∑ i : V, x i j = if j = v₀ then 0 else 1 := by
  by_cases hj0 : j = v₀
  · subst hj0; simpa using hdeg.2.2.2.2.2
  · by_cases hjd : j = v_d
    · subst hjd; simp [hj0, hdeg.2.2.2.1]
    · simp [hj0, hdeg.1 j hj0 hjd]

/-- **Master path cut-flow identity**: under `SatisfiesPathDegree v₀ v_d x` over an additive
commutative group `R` with `1 : R`, the net outgoing flow across any subset `S : Finset V` equals
`(if v₀ ∈ S then 1 else 0) - (if v_d ∈ S then 1 else 0)`. -/
theorem path_cut_flow_sub_eq_of_satisfiesPathDegree {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] {v₀ v_d : V} {x : Matrix V V R}
    (hdeg : SatisfiesPathDegree v₀ v_d x) (S : Finset V) :
    (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) - (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) =
      (if v₀ ∈ S then (1 : R) else 0) - (if v_d ∈ S then 1 else 0) := by
  have hrow : (∑ i ∈ S, ∑ j ∈ S, x i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j =
      (∑ _i ∈ S, (1 : R)) - (if v_d ∈ S then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i ∈ S, (∑ j ∈ S, x i j + ∑ j ∈ Sᶜ, x i j)
          = ∑ i ∈ S, ∑ j : V, x i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_sum_compl S (fun j ↦ x i j)
      _ = ∑ i ∈ S, ((1 : R) - if i = v_d then 1 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [sum_row_eq_ite hdeg i]; split_ifs <;> simp
      _ = (∑ _i ∈ S, (1 : R)) - ∑ i ∈ S, (if i = v_d then (1 : R) else 0) :=
        Finset.sum_sub_distrib (f := fun _ ↦ (1 : R)) (g := fun i ↦ if i = v_d then (1 : R) else 0)
      _ = (∑ _i ∈ S, (1 : R)) - (if v_d ∈ S then 1 else 0) := by
        rw [Finset.sum_ite_eq']
  have hSS : (∑ j ∈ S, ∑ i ∈ S, x i j) = ∑ i ∈ S, ∑ j ∈ S, x i j := Finset.sum_comm
  have hScS : (∑ j ∈ S, ∑ i ∈ Sᶜ, x i j) = ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := Finset.sum_comm
  have hcol : (∑ i ∈ S, ∑ j ∈ S, x i j) + ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j =
      (∑ _j ∈ S, (1 : R)) - (if v₀ ∈ S then 1 else 0) := by
    rw [← hSS, ← hScS, ← Finset.sum_add_distrib]
    calc
      ∑ j ∈ S, (∑ i ∈ S, x i j + ∑ i ∈ Sᶜ, x i j)
          = ∑ j ∈ S, ∑ i : V, x i j :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_sum_compl S (fun i ↦ x i j)
      _ = ∑ j ∈ S, ((1 : R) - if j = v₀ then 1 else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [sum_col_eq_ite hdeg j]; split_ifs <;> simp
      _ = (∑ _j ∈ S, (1 : R)) - ∑ j ∈ S, (if j = v₀ then (1 : R) else 0) :=
        Finset.sum_sub_distrib (f := fun _ ↦ (1 : R)) (g := fun j ↦ if j = v₀ then (1 : R) else 0)
      _ = (∑ _j ∈ S, (1 : R)) - (if v₀ ∈ S then 1 else 0) := by
        rw [Finset.sum_ite_eq']
  have hdiff : ((∑ i ∈ S, ∑ j ∈ S, x i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) -
      ((∑ i ∈ S, ∑ j ∈ S, x i j) + ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) =
        ((∑ _i ∈ S, (1 : R)) - (if v_d ∈ S then 1 else 0)) -
          ((∑ _j ∈ S, (1 : R)) - (if v₀ ∈ S then 1 else 0)) :=
    congrArg₂ (· - ·) hrow hcol
  simpa [add_sub_add_left_eq_sub, sub_sub_sub_cancel_left] using hdiff

/-- **Casewise path cut-flow balance**: under `SatisfiesPathDegree v₀ v_d x`, separating `v₀`
from `v_d` gives net flow `+1` (when `v₀ ∈ S, v_d ∉ S`) or `-1` (when `v₀ ∉ S, v_d ∈ S`), while
subsets separating neither endpoint have equal outgoing and incoming flow. -/
theorem path_cut_flow_diff_of_satisfiesPathDegree {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] {v₀ v_d : V} {x : Matrix V V R}
    (hdeg : SatisfiesPathDegree v₀ v_d x) (S : Finset V) :
    ((v₀ ∈ S ∧ v_d ∉ S) →
      (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) - (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) = 1) ∧
    ((v₀ ∉ S ∧ v_d ∈ S) →
      (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) - (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) = 1) ∧
    ((v₀ ∈ S ↔ v_d ∈ S) →
      ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) := by
  have hm := path_cut_flow_sub_eq_of_satisfiesPathDegree hdeg S
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hv₀, hvd⟩
    simpa [hv₀, hvd] using hm
  · rintro ⟨hv₀, hvd⟩
    simp only [hv₀, ↓reduceIte, hvd, zero_sub] at hm
    have hneg := congrArg Neg.neg hm
    simpa [neg_sub] using hneg
  · intro hiff
    have h0 : (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) - (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) = 0 := by
      rw [hm]
      by_cases hv₀ : v₀ ∈ S
      · simp [hv₀, hiff.mp hv₀]
      · simp [hv₀, mt hiff.mpr hv₀]
    exact sub_eq_zero.mp h0

/-- Under `SatisfiesPathDegree v₀ v_d x` and entrywise nonnegativity `∀ i j, 0 ≤ x i j`,
outgoing path cutsets for `v_d` and incoming path cutsets for `v₀` are equivalent. -/
theorem satisfiesPathOutCutset_iff_satisfiesPathInCutset {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R] {v₀ v_d : V}
    {x : Matrix V V R} (hdeg : SatisfiesPathDegree v₀ v_d x)
    (hnonneg : ∀ i j : V, 0 ≤ x i j) :
    SatisfiesPathOutCutset v_d x ↔ SatisfiesPathInCutset v₀ x := by
  have hflow := path_cut_flow_diff_of_satisfiesPathDegree hdeg
  constructor
  · intro hout S hSne hv₀
    by_cases hvd : v_d ∈ S
    · have hsub : (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) - (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) = 1 :=
        (hflow S).2.1 ⟨hv₀, hvd⟩
      have h0 : 0 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j
      have h1 : (1 : R) ≤ 1 + ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := le_add_of_nonneg_right h0
      calc
        (1 : R) ≤ 1 + ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := h1
        _ = (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j - ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := by
          rw [hsub]
        _ = ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := sub_add_cancel _ _
    · rw [← (hflow S).2.2 ⟨fun h ↦ (hv₀ h).elim, fun h ↦ (hvd h).elim⟩]
      exact hout S hSne hvd
  · intro hin S hSne hvd
    by_cases hv₀ : v₀ ∈ S
    · have hsub : (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) - (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) = 1 :=
        (hflow S).1 ⟨hv₀, hvd⟩
      have h0 : 0 ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j
      have h1 : (1 : R) ≤ 1 + ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := le_add_of_nonneg_right h0
      calc
        (1 : R) ≤ 1 + ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := h1
        _ = (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j - ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) + ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := by
          rw [hsub]
        _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := sub_add_cancel _ _
    · rw [(hflow S).2.2 ⟨fun h ↦ (hv₀ h).elim, fun h ↦ (hvd h).elim⟩]
      exact hin S hSne hv₀

/-- Reduced characterization of `IsPathLPFeasible` omitting the redundant incoming cutset
constraints. -/
theorem isPathLPFeasible_iff_of_outCutset {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R]
    {v₀ v_d : V} {x : Matrix V V R} :
    IsPathLPFeasible v₀ v_d x ↔
      SatisfiesPathDegree v₀ v_d x ∧ SatisfiesPathOutCutset v_d x ∧ HasZeroDiagonal x ∧
        PaperLib.UnitCommitment.IsUnitBoxMatrix x := by
  rw [isPathLPFeasible_iff]
  refine ⟨fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩, fun ⟨h1, h2, h4, h5⟩ ↦ ?_⟩
  have hnonneg : ∀ i j : V, 0 ≤ x i j := fun i j ↦
    ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp h5 i j).1
  exact ⟨h1, h2, (satisfiesPathOutCutset_iff_satisfiesPathInCutset h1 hnonneg).mp h2, h4, h5⟩

/-- Reduced characterization of `IsPathILPFeasible` omitting the redundant incoming cutset
constraints. -/
theorem isPathILPFeasible_iff_of_outCutset {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R]
    {v₀ v_d : V} {x : Matrix V V R} :
    IsPathILPFeasible v₀ v_d x ↔
      SatisfiesPathDegree v₀ v_d x ∧ SatisfiesPathOutCutset v_d x ∧ HasZeroDiagonal x ∧
        PaperLib.UnitCommitment.IsBinaryMatrix x := by
  rw [isPathILPFeasible_iff]
  refine ⟨fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩, fun ⟨h1, h2, h4, h5⟩ ↦ ?_⟩
  have hnonneg : ∀ i j : V, 0 ≤ x i j := fun i j ↦
    ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp h5.isUnitBoxMatrix i j).1
  exact ⟨h1, h2, (satisfiesPathOutCutset_iff_satisfiesPathInCutset h1 hnonneg).mp h2, h4, h5⟩

/-- Under `SatisfiesPathDegree v₀ v_d x` and entrywise nonnegativity, every outgoing entry from the
terminal vertex `v_d` vanishes. -/
theorem SatisfiesPathDegree.row_end_eq_zero {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    [PartialOrder R] [IsOrderedAddMonoid R] {v₀ v_d : V} {x : Matrix V V R}
    (hdeg : SatisfiesPathDegree v₀ v_d x) (hnonneg : ∀ i j : V, 0 ≤ x i j) (j : V) :
    x v_d j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg v_d k).mp hdeg.2.2.2.2.1 j
    (Finset.mem_univ j)

/-- Under `SatisfiesPathDegree v₀ v_d x` and entrywise nonnegativity, every incoming entry into the
initial vertex `v₀` vanishes. -/
theorem SatisfiesPathDegree.col_start_eq_zero {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    [PartialOrder R] [IsOrderedAddMonoid R] {v₀ v_d : V} {x : Matrix V V R}
    (hdeg : SatisfiesPathDegree v₀ v_d x) (hnonneg : ∀ i j : V, 0 ≤ x i j) (i : V) :
    x i v₀ = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k v₀).mp hdeg.2.2.2.2.2 i
    (Finset.mem_univ i)

/-- **Automatic loop exclusion for Path-TSP**: if `x` is entrywise nonnegative and satisfies the
path degree and outgoing path cutset constraints, then `HasZeroDiagonal x` holds. -/
theorem hasZeroDiagonal_of_satisfiesPathOutCutset {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R] {v₀ v_d : V}
    {x : Matrix V V R} (hdeg : SatisfiesPathDegree v₀ v_d x)
    (hout : SatisfiesPathOutCutset v_d x) (hnonneg : ∀ i j : V, 0 ≤ x i j) :
    HasZeroDiagonal x := by
  intro i
  by_cases hid : i = v_d
  · subst hid; exact hdeg.row_end_eq_zero hnonneg i
  · have hnot : v_d ∉ ({i} : Finset V) := by simp [Ne.symm hid]
    have hcut : (1 : R) ≤ ∑ j ∈ ({i} : Finset V)ᶜ, x i j := by
      simpa using hout {i} (Finset.singleton_nonempty i) hnot
    have hsum1 : ∑ j : V, x i j = 1 := by simp [sum_row_eq_ite hdeg i, hid]
    have hrow : x i i + ∑ j ∈ ({i} : Finset V)ᶜ, x i j = 1 := by
      simpa using (Finset.sum_add_sum_compl ({i} : Finset V) (fun j ↦ x i j)).trans hsum1
    have hle0 : x i i ≤ 0 := by
      have h1 : x i i + 1 ≤ 0 + 1 := by
        calc
          x i i + 1 ≤ x i i + ∑ j ∈ ({i} : Finset V)ᶜ, x i j := add_le_add_right hcut (x i i)
          _ = 1 := hrow
          _ = 0 + 1 := (zero_add 1).symm
      exact le_of_add_le_add_right h1
    exact le_antisymm hle0 (hnonneg i i)

/-- If `v₀ = v_d` and `(1 : R) ≠ 0`, no matrix satisfies `SatisfiesPathDegree v₀ v_d x`. -/
theorem not_satisfiesPathDegree_of_eq {V R : Type*} [Fintype V] [AddCommMonoid R] [One R]
    [NeZero (1 : R)] {v₀ v_d : V} (hv : v₀ = v_d) (x : Matrix V V R) :
    ¬ SatisfiesPathDegree v₀ v_d x := fun hdeg ↦ by
  subst hv
  exact NeZero.ne (1 : R) (hdeg.2.2.1.symm.trans hdeg.2.2.2.2.1)

/-- If `v₀ = v_d` and `(1 : R) ≠ 0`, no matrix is Path-LP feasible (covering `|V| = 1`). -/
theorem not_isPathLPFeasible_of_eq {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] [NeZero (1 : R)] {v₀ v_d : V} (hv : v₀ = v_d) (x : Matrix V V R) :
    ¬ IsPathLPFeasible v₀ v_d x := fun hx ↦
  not_satisfiesPathDegree_of_eq hv x hx.1

/-- If `v₀ = v_d` and `(1 : R) ≠ 0`, no matrix is Path-ILP feasible (covering `|V| = 1`). -/
theorem not_isPathILPFeasible_of_eq {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] [NeZero (1 : R)] {v₀ v_d : V} (hv : v₀ = v_d) (x : Matrix V V R) :
    ¬ IsPathILPFeasible v₀ v_d x := fun hx ↦
  not_satisfiesPathDegree_of_eq hv x hx.1

private lemma closePathWithReturnArc_eq_add_indicator {V R : Type*} [DecidableEq V]
    [AddCommMonoid R] [One R] {v₀ v_d : V} {x : Matrix V V R} (hx0 : x v_d v₀ = 0) (i j : V) :
    closePathWithReturnArc v₀ v_d x i j =
      x i j + if i = v_d ∧ j = v₀ then 1 else 0 := by
  by_cases h : i = v_d ∧ j = v₀
  · rcases h with ⟨rfl, rfl⟩; simp [hx0]
  · simp [h]

private lemma sum_out_closePath {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] {v₀ v_d : V} {x : Matrix V V R} (hx0 : x v_d v₀ = 0) (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ Sᶜ, closePathWithReturnArc v₀ v_d x i j =
      (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) + if v_d ∈ S ∧ v₀ ∉ S then 1 else 0 := by
  simp only [closePathWithReturnArc_eq_add_indicator hx0, Finset.sum_add_distrib]
  congr 1
  simp [ite_and]

/-- **Forward Tour-TSP reduction (LP)**: when `v₀ ≠ v_d`, closing any Path-LP feasible matrix `x`
with the dummy return arc `(v_d, v₀)` yields a Tour-LP feasible matrix. -/
theorem IsPathLPFeasible.isTourLPFeasible_closePath {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R] {v₀ v_d : V}
    (hne : v₀ ≠ v_d) {x : Matrix V V R} (hx : IsPathLPFeasible v₀ v_d x) :
    IsTourLPFeasible (closePathWithReturnArc v₀ v_d x) := by
  have hnonneg : ∀ i j : V, 0 ≤ x i j := fun i j ↦
    ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 i j).1
  have hx0 : x v_d v₀ = 0 := hx.1.row_end_eq_zero hnonneg v₀
  have hdeg : SatisfiesDegree (closePathWithReturnArc v₀ v_d x) := by
    rw [satisfiesDegree_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · simp only [closePathWithReturnArc_eq_add_indicator hx0, Finset.sum_add_distrib]
      rw [sum_col_eq_ite hx.1 j]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_and]
      split_ifs <;> simp
    · simp only [closePathWithReturnArc_eq_add_indicator hx0, Finset.sum_add_distrib]
      rw [sum_row_eq_ite hx.1 i]
      simp only [ite_and]
      split_ifs <;> simp
  have hout : SatisfiesOutCutset (closePathWithReturnArc v₀ v_d x) := by
    rw [satisfiesOutCutset_iff]
    intro S hSne hSuniv
    rw [sum_out_closePath hx0 S]
    by_cases hvd : v_d ∈ S
    · by_cases hv₀ : v₀ ∈ S
      · have hcompl_ne : Sᶜ.Nonempty := by
          obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.mp fun hem ↦ by
            apply hSuniv
            ext z
            exact ⟨fun _ ↦ Finset.mem_univ z, fun _ ↦
              by_contra fun hz ↦ Finset.notMem_empty z (hem ▸ Finset.mem_compl.mpr hz)⟩
          exact ⟨w, hw⟩
        have hvd_compl : v_d ∉ Sᶜ := by simp [hvd]
        have hflow : ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j :=
          (path_cut_flow_diff_of_satisfiesPathDegree hx.1 S).2.2 ⟨fun _ ↦ hvd, fun _ ↦ hv₀⟩
        have hcut : (1 : R) ≤ ∑ i ∈ Sᶜ, ∑ j ∈ (Sᶜ)ᶜ, x i j := hx.2.1 Sᶜ hcompl_ne hvd_compl
        rw [compl_compl] at hcut
        simpa [hv₀, hflow] using hcut
      · have hx_nonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j :=
          Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j
        simpa [hvd, hv₀] using le_add_of_nonneg_left (a := (1 : R)) hx_nonneg
    · simpa [hvd] using hx.2.1 S hSne hvd
  have hin : SatisfiesInCutset (closePathWithReturnArc v₀ v_d x) :=
    (satisfiesOutCutset_iff_satisfiesInCutset_of_satisfiesDegree hdeg).mp hout
  have hdiag : HasZeroDiagonal (closePathWithReturnArc v₀ v_d x) := by
    rw [hasZeroDiagonal_iff]
    intro i
    have hnot : ¬ (i = v_d ∧ i = v₀) := fun ⟨h1, h2⟩ ↦ hne (h2.symm.trans h1)
    simpa [closePathWithReturnArc_apply, hnot] using hx.2.2.2.1 i
  have hbox : PaperLib.UnitCommitment.IsUnitBoxMatrix (closePathWithReturnArc v₀ v_d x) := by
    rw [PaperLib.UnitCommitment.isUnitBoxMatrix_iff]
    intro i j
    by_cases h : i = v_d ∧ j = v₀
    · have h01 : (0 : R) ≤ 1 := by
        have hbox0 := (PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 v₀ v₀
        exact hbox0.1.trans hbox0.2
      simp [closePathWithReturnArc_apply, h, h01]
    · simpa [closePathWithReturnArc_apply, h] using
        (PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 i j
  exact (isTourLPFeasible_iff).mpr ⟨hdeg, hout, hin, hdiag, hbox⟩

/-- **Exact LP return-arc bijection**: when `v₀ ≠ v_d`, `x` is Path-LP feasible if and only if
`closePathWithReturnArc v₀ v_d x` is Tour-LP feasible and `x v_d v₀ = 0`. -/
theorem isPathLPFeasible_iff_isTourLPFeasible_closePath {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R] {v₀ v_d : V}
    (hne : v₀ ≠ v_d) {x : Matrix V V R} :
    IsPathLPFeasible v₀ v_d x ↔
      IsTourLPFeasible (closePathWithReturnArc v₀ v_d x) ∧ x v_d v₀ = 0 := by
  constructor
  · intro hx
    have hnonneg : ∀ i j : V, 0 ≤ x i j := fun i j ↦
      ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 i j).1
    exact ⟨hx.isTourLPFeasible_closePath hne, hx.1.row_end_eq_zero hnonneg v₀⟩
  · rintro ⟨hy, hx0⟩
    rw [isTourLPFeasible_iff] at hy
    rcases hy with ⟨hdeg_y, hout_y, hin_y, hdiag_y, hbox_y⟩
    have hdeg_y' := satisfiesDegree_iff.mp hdeg_y
    have hdeg_x : SatisfiesPathDegree v₀ v_d x := by
      have hcol : ∀ j : V, (∑ i : V, x i j) + (if j = v₀ then 1 else 0) = 1 := fun j ↦ by
        have hyj := hdeg_y'.1 j
        simp only [closePathWithReturnArc_eq_add_indicator hx0, Finset.sum_add_distrib] at hyj
        simpa [ite_and] using hyj
      have hrow : ∀ i : V, (∑ j : V, x i j) + (if i = v_d then 1 else 0) = 1 := fun i ↦ by
        have hyi := hdeg_y'.2 i
        simp only [closePathWithReturnArc_eq_add_indicator hx0, Finset.sum_add_distrib] at hyi
        simpa [ite_and] using hyi
      refine ⟨fun j hj0 hjd ↦ by simpa [hj0] using hcol j,
        fun i hi0 hid ↦ by simpa [hid] using hrow i,
        by simpa [hne] using hrow v₀,
        by simpa [hne.symm] using hcol v_d,
        by have hvd := hrow v_d; simp only [↓reduceIte] at hvd; exact add_eq_right.mp hvd,
        by have hv0 := hcol v₀; simp only [↓reduceIte] at hv0; exact add_eq_right.mp hv0⟩
    have hout_x : SatisfiesPathOutCutset v_d x := fun S hSne hvd ↦ by
      have hSne_univ : S ≠ Finset.univ := fun huniv ↦ hvd (huniv ▸ Finset.mem_univ v_d)
      have hcut := (satisfiesOutCutset_iff.mp hout_y) S hSne hSne_univ
      rw [sum_out_closePath hx0 S] at hcut
      have hneg : ¬ (v_d ∈ S ∧ v₀ ∉ S) := fun h ↦ hvd h.1
      simpa [hneg] using hcut
    have hin_x : SatisfiesPathInCutset v₀ x := fun S hSne hv₀ ↦ by
      have hSne_univ : S ≠ Finset.univ := fun huniv ↦ hv₀ (huniv ▸ Finset.mem_univ v₀)
      have hcut := (satisfiesInCutset_iff.mp hin_y) S hSne hSne_univ
      have hsum : ∑ i ∈ Sᶜ, ∑ j ∈ S, closePathWithReturnArc v₀ v_d x i j =
          ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        have hnot : ¬ (i = v_d ∧ j = v₀) := fun ⟨_, hj0⟩ ↦ hv₀ (hj0 ▸ hj)
        simp [closePathWithReturnArc_apply, hnot]
      rwa [hsum] at hcut
    have hdiag_x : HasZeroDiagonal x := fun i ↦ by
      have hnot : ¬ (i = v_d ∧ i = v₀) := fun ⟨h1, h2⟩ ↦ hne (h2.symm.trans h1)
      simpa [closePathWithReturnArc_apply, hnot] using (hasZeroDiagonal_iff.mp hdiag_y) i
    have hbox_x : PaperLib.UnitCommitment.IsUnitBoxMatrix x := by
      rw [PaperLib.UnitCommitment.isUnitBoxMatrix_iff]
      intro i j
      by_cases h : i = v_d ∧ j = v₀
      · have h01 : (0 : R) ≤ 1 := by
          simpa [closePathWithReturnArc_apply] using
            ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff _).mp hbox_y v_d v₀).1
        rw [h.1, h.2, hx0]
        exact ⟨le_rfl, h01⟩
      · simpa [closePathWithReturnArc_apply, h] using
          (PaperLib.UnitCommitment.isUnitBoxMatrix_iff _).mp hbox_y i j
    exact (isPathLPFeasible_iff).mpr ⟨hdeg_x, hout_x, hin_x, hdiag_x, hbox_x⟩

/-- **Exact ILP return-arc bijection**: when `v₀ ≠ v_d`, `x` is Path-ILP feasible if and only if
`closePathWithReturnArc v₀ v_d x` is Tour-ILP feasible and `x v_d v₀ = 0`. -/
theorem isPathILPFeasible_iff_isTourILPFeasible_closePath {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] [One R] [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R]
    {v₀ v_d : V} (hne : v₀ ≠ v_d) {x : Matrix V V R} :
    IsPathILPFeasible v₀ v_d x ↔
      IsTourILPFeasible (closePathWithReturnArc v₀ v_d x) ∧ x v_d v₀ = 0 := by
  constructor
  · intro hx
    have hlp : IsTourLPFeasible (closePathWithReturnArc v₀ v_d x) ∧ x v_d v₀ = 0 :=
      (isPathLPFeasible_iff_isTourLPFeasible_closePath hne).mp hx.isPathLPFeasible
    rw [isTourLPFeasible_iff] at hlp
    have hbin : PaperLib.UnitCommitment.IsBinaryMatrix (closePathWithReturnArc v₀ v_d x) := by
      rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
      intro i j
      by_cases h : i = v_d ∧ j = v₀
      · right; simp [closePathWithReturnArc_apply, h]
      · simpa [closePathWithReturnArc_apply, h] using
          (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hx.2.2.2.2 i j
    exact ⟨(isTourILPFeasible_iff).mpr
      ⟨hlp.1.1, hlp.1.2.1, hlp.1.2.2.1, hlp.1.2.2.2.1, hbin⟩, hlp.2⟩
  · rintro ⟨hy, hx0⟩
    have hbin_y := (isTourILPFeasible_iff.mp hy).2.2.2.2
    have hlp_y : IsTourLPFeasible (closePathWithReturnArc v₀ v_d x) := by
      rcases isTourILPFeasible_iff.mp hy with ⟨h1, h2, h3, h4, h5⟩
      exact (isTourLPFeasible_iff).mpr ⟨h1, h2, h3, h4, h5.isUnitBoxMatrix⟩
    have hlp_x := ((isPathLPFeasible_iff_isTourLPFeasible_closePath hne).mpr ⟨hlp_y, hx0⟩)
    rw [isPathLPFeasible_iff] at hlp_x
    have hbin_x : PaperLib.UnitCommitment.IsBinaryMatrix x := by
      rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
      intro i j
      by_cases h : i = v_d ∧ j = v₀
      · rcases h with ⟨rfl, rfl⟩; left; exact hx0
      · simpa [closePathWithReturnArc_apply, h] using
          (PaperLib.UnitCommitment.isBinaryMatrix_iff _).mp hbin_y i j
    exact (isPathILPFeasible_iff).mpr
      ⟨hlp_x.1, hlp_x.2.1, hlp_x.2.2.1, hlp_x.2.2.2.1, hbin_x⟩

end CutFlowAndTourReduction

/-! ### Section 3: Path Matrices and Hamiltonian Directed-Path Bijection -/

section DirectedPathBijection

/-- The `{0, 1}` arc-incidence matrix of a vertex list `P : List V`, having entry `1` at
`(i, j)` if `(i, j) ∈ P.zip P.tail` and `0` otherwise. -/
@[expose]
def pathToMatrix {V R : Type*} [DecidableEq V] [Zero R] [One R] (P : List V) : Matrix V V R :=
  Matrix.of fun i j ↦ if (i, j) ∈ P.zip P.tail then 1 else 0

lemma pathToMatrix_def {V R : Type*} [DecidableEq V] [Zero R] [One R] (P : List V) :
    (pathToMatrix P : Matrix V V R) =
      Matrix.of (fun i j ↦ if (i, j) ∈ P.zip P.tail then 1 else 0) := rfl

@[simp, grind =]
theorem pathToMatrix_apply {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (P : List V) (i j : V) :
    (pathToMatrix P : Matrix V V R) i j = if (i, j) ∈ P.zip P.tail then 1 else 0 := rfl

@[simp]
theorem pathToMatrix_nil {V R : Type*} [DecidableEq V] [Zero R] [One R] :
    (pathToMatrix ([] : List V) : Matrix V V R) = 0 := by
  ext i j; simp

@[simp]
theorem pathToMatrix_singleton {V R : Type*} [DecidableEq V] [Zero R] [One R] (v : V) :
    (pathToMatrix ([v] : List V) : Matrix V V R) = 0 := by
  ext i j; simp

/-- The open-path list cost of a vertex list `P : List V` with respect to an arc-cost matrix `t`,
summing `t i j` over consecutive arcs `(i, j)` in `P.zip P.tail`. -/
@[expose]
def pathListCost {V R : Type*} [AddCommMonoid R] (t : Matrix V V R) (P : List V) : R :=
  (List.zipWith (fun i j ↦ t i j) P P.tail).sum

lemma pathListCost_def {V R : Type*} [AddCommMonoid R] (t : Matrix V V R) (P : List V) :
    pathListCost t P = (List.zipWith (fun i j ↦ t i j) P P.tail).sum := rfl

@[simp]
theorem pathListCost_nil {V R : Type*} [AddCommMonoid R] (t : Matrix V V R) :
    pathListCost t ([] : List V) = 0 := rfl

@[simp]
theorem pathListCost_singleton {V R : Type*} [AddCommMonoid R] (t : Matrix V V R) (v : V) :
    pathListCost t [v] = 0 := rfl

@[simp]
theorem pathListCost_cons_cons {V R : Type*} [AddCommMonoid R]
    (t : Matrix V V R) (a b : V) (xs : List V) :
    pathListCost t (a :: b :: xs) = t a b + pathListCost t (b :: xs) := rfl

/-- Cyclic list tour cost equals open-path list cost plus the closing arc cost. -/
theorem tourListCost_eq_pathListCost_add_closing {V R : Type*} [AddCommMonoid R]
    (t : Matrix V V R) {C : List V} (h : C ≠ []) :
    tourListCost t C = pathListCost t C + t (C.getLast h) (C.head h) :=
  tourListCost_eq_sum_chain_add_closing t h

private lemma zip_tail_append_singleton {V : Type*} (a : V) :
    ∀ R : List V, (R ++ [a]).zip (R ++ [a]).tail =
      R.zip R.tail ++ match R.getLast? with | none => [] | some b => [(b, a)]
  | [] => rfl
  | [b] => rfl
  | b :: c :: rs => by
    have ih := zip_tail_append_singleton a (c :: rs)
    simpa [List.zip_cons_cons, List.tail_cons, List.getLast?_cons_cons] using ih

private lemma zip_tail_reverse {V : Type*} :
    ∀ P : List V, P.reverse.zip P.reverse.tail = (P.zip P.tail).reverse.map Prod.swap
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => by
    have ih := zip_tail_reverse (b :: xs)
    have hget : (b :: xs).reverse.getLast? = some b := by simp
    have hzip := zip_tail_append_singleton a (b :: xs).reverse
    rw [hget] at hzip
    have h1 : (a :: b :: xs).reverse = (b :: xs).reverse ++ [a] := List.reverse_cons
    have h2 : (a :: b :: xs).zip (a :: b :: xs).tail = (a, b) :: (b :: xs).zip (b :: xs).tail :=
      rfl
    have h3 : (((a, b) :: (b :: xs).zip (b :: xs).tail).reverse.map Prod.swap) =
        ((b :: xs).zip (b :: xs).tail).reverse.map Prod.swap ++ [(b, a)] := by
      simp [List.reverse_cons]
    rw [h1, hzip, h2, h3, ← ih]

/-- Reversing a vertex list transposes its `pathToMatrix` arc-incidence matrix. -/
@[simp]
theorem pathToMatrix_reverse {V R : Type*} [DecidableEq V] [Zero R] [One R] (P : List V) :
    (pathToMatrix P.reverse : Matrix V V R) = (pathToMatrix P)ᵀ := by
  ext i j
  have hmem : (i, j) ∈ P.reverse.zip P.reverse.tail ↔ (j, i) ∈ P.zip P.tail := by
    rw [zip_tail_reverse]
    simp only [List.mem_map, List.mem_reverse, Prod.exists, Prod.swap_prod_mk]
    exact ⟨fun ⟨x, y, hxy, hEq⟩ ↦ (Prod.mk.inj hEq).1 ▸ (Prod.mk.inj hEq).2 ▸ hxy,
      fun h ↦ ⟨j, i, h, rfl⟩⟩
  simp only [Matrix.transpose_apply, pathToMatrix_apply, hmem]

/-- Reversing a vertex list and transposing the cost matrix preserves `pathListCost`. -/
@[simp]
theorem pathListCost_reverse {V R : Type*} [AddCommMonoid R] (t : Matrix V V R) (P : List V) :
    pathListCost tᵀ P.reverse = pathListCost t P := by
  have hmap : ∀ L : List V,
      (List.zipWith (fun i j ↦ t i j) L L.tail).sum =
        ((L.zip L.tail).map fun p : V × V ↦ t p.1 p.2).sum := fun L ↦ by
    rw [List.map_zip_eq_zipWith]; rfl
  have hmapT :
      (List.zipWith (fun i j ↦ tᵀ i j) P.reverse P.reverse.tail).sum =
        ((P.reverse.zip P.reverse.tail).map fun p : V × V ↦ t p.2 p.1).sum := by
    rw [List.map_zip_eq_zipWith]; rfl
  rw [pathListCost_def, pathListCost_def, hmap, hmapT, zip_tail_reverse, List.map_map]
  have hfun : ((fun p : V × V ↦ t p.2 p.1) ∘ Prod.swap) = fun p : V × V ↦ t p.1 p.2 := rfl
  have hmap_rev : (List.map (fun p : V × V ↦ t p.1 p.2) (P.zip P.tail).reverse) =
      (List.map (fun p : V × V ↦ t p.1 p.2) (P.zip P.tail)).reverse :=
    List.map_reverse
  rw [hfun, hmap_rev]
  exact (List.reverse_perm ((P.zip P.tail).map fun p : V × V ↦ t p.1 p.2)).sum_eq

private lemma nodup_zip_tail {V : Type*} : ∀ {P : List V}, P.Nodup → (P.zip P.tail).Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: xs, hnd => by
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have hsub : ∀ p ∈ (b :: xs).zip xs, p.1 ∈ b :: xs := fun p hp ↦ (List.of_mem_zip hp).1
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ha (hsub (a, b) hmem), nodup_zip_tail hnd'⟩

private lemma sum_indicator_of_nodup_path {V R : Type*} [Fintype V] [DecidableEq V]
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
      · rcases hij with ⟨rfl, rfl⟩; simp [hnot]
      · have hne : (i, j) ≠ (i₀, j₀) := fun hEq ↦ hij ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
        simp [hij, hne]
    simp only [hpt, Finset.sum_add_distrib, List.map_cons, List.sum_cons,
      sum_indicator_of_nodup_path g hnd']
    congr 1
    simp [ite_and]

/-- For every duplicate-free vertex list `P : List V`, the matrix objective `tourCost t
(pathToMatrix P)` equals `pathListCost t P`. -/
theorem tourCost_pathToMatrix {V R : Type*} [Fintype V] [DecidableEq V] [NonAssocSemiring R]
    (t : Matrix V V R) {P : List V} (hnd : P.Nodup) :
    tourCost t (pathToMatrix P) = pathListCost t P := by
  rw [tourCost_def, pathListCost_def]
  have hmap : ((P.zip P.tail).map fun p : V × V ↦ t p.1 p.2).sum =
      (List.zipWith (fun i j ↦ t i j) P P.tail).sum := by
    rw [List.map_zip_eq_zipWith]; rfl
  rw [← hmap, ← sum_indicator_of_nodup_path (fun i j ↦ t i j) (nodup_zip_tail hnd)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [pathToMatrix_apply]

private lemma zip_cons_append_singleton_path {V : Type*} (u w : V) :
    ∀ xs : List V,
      (u :: xs).zip (xs ++ [w]) =
        (u :: xs).zip xs ++ [((u :: xs).getLast (List.cons_ne_nil u xs), w)]
  | [] => rfl
  | v :: ys => by
    simp only [List.cons_append, List.zip_cons_cons, zip_cons_append_singleton_path v w ys,
      List.getLast_cons (List.cons_ne_nil v ys)]

private lemma zip_rotate_one_eq_zip_tail_append {V : Type*} {P : List V} {v₀ v_d : V}
    (hhead : P.head? = some v₀) (hlast : P.getLast? = some v_d) :
    P.zip (P.rotate 1) = P.zip P.tail ++ [(v_d, v₀)] := by
  cases P with
  | nil => simp at hhead
  | cons a xs =>
    have ha : a = v₀ := by simpa using hhead
    subst ha
    have hrot : (a :: xs).rotate 1 = xs ++ [a] := by simp [List.rotate_cons_succ]
    have hgl : (a :: xs).getLast (List.cons_ne_nil a xs) = v_d := by
      simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil a xs)] using hlast
    rw [hrot, zip_cons_append_singleton_path a a xs, hgl, List.tail_cons]

private lemma cycleToMatrix_eq_closePath_pathToMatrix {V R : Type*} [DecidableEq V] [Zero R]
    [One R] {P : List V} {v₀ v_d : V} (hnd : P.Nodup) (hhead : P.head? = some v₀)
    (hlast : P.getLast? = some v_d) :
    (cycleToMatrix P : Matrix V V R) = closePathWithReturnArc v₀ v_d (pathToMatrix P) ∧
      (pathToMatrix P : Matrix V V R) v_d v₀ = 0 := by
  have hzip := zip_rotate_one_eq_zip_tail_append hhead hlast
  have hv₀_not_tail : v₀ ∉ P.tail := by
    cases P with
    | nil => simp at hhead
    | cons a xs =>
      have ha : a = v₀ := by simpa using hhead
      subst ha
      exact (List.nodup_cons.mp hnd).1
  have hnot_mem : (v_d, v₀) ∉ P.zip P.tail := fun hmem ↦
    hv₀_not_tail (List.of_mem_zip hmem).2
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [cycleToMatrix_apply, closePathWithReturnArc_apply, pathToMatrix_apply, hzip,
      List.mem_append, List.mem_singleton]
    by_cases h : i = v_d ∧ j = v₀
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hpair : (i, j) ≠ (v_d, v₀) := fun hEq ↦ h ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
      simp [h, hpair]
  · simp [pathToMatrix_apply, hnot_mem]

private lemma isDirectedCycle_of_isDirectedPathFromTo {V : Type*} {P : List V} {v₀ v_d : V}
    (hne : v₀ ≠ v_d) (hP : (⊤ : Digraph V).loopless.IsDirectedPathFromTo P v₀ v_d) :
    (⊤ : Digraph V).loopless.IsDirectedCycle P := by
  refine ⟨hP.isDirectedPath.ne_nil, hP.isDirectedPath.nodup, hP.isDirectedPath.isChain, ?_⟩
  have hhead : P.head hP.isDirectedPath.ne_nil = v₀ := by
    simpa [List.head?_eq_some_head hP.isDirectedPath.ne_nil] using hP.head?_eq
  have hlast : P.getLast hP.isDirectedPath.ne_nil = v_d := by
    simpa [List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil] using hP.getLast?_eq
  rw [hhead, hlast]
  exact (Digraph.loopless_adj ⊤ v_d v₀).mpr ⟨trivial, hne.symm⟩

/-- Every spanning directed path `P` from `v₀` to `v_d` (`v₀ ≠ v_d`) in `(⊤ : Digraph V).loopless`
yields a Path-ILP feasible matrix `pathToMatrix P`. -/
theorem isPathILPFeasible_pathToMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {v₀ v_d : V} (hne : v₀ ≠ v_d)
    {P : List V} (hP : (⊤ : Digraph V).loopless.IsDirectedPathFromTo P v₀ v_d)
    (hlen : P.length = Fintype.card V) :
    IsPathILPFeasible v₀ v_d (pathToMatrix P : Matrix V V R) := by
  have hC := isDirectedCycle_of_isDirectedPathFromTo hne hP
  have hTour := (isTourILPFeasible_cycleToMatrix (R := R) hC hlen).1
  obtain ⟨hmat, h0⟩ :=
    cycleToMatrix_eq_closePath_pathToMatrix (R := R) hP.isDirectedPath.nodup
      hP.head?_eq hP.getLast?_eq
  exact (isPathILPFeasible_iff_isTourILPFeasible_closePath hne).mpr ⟨hmat ▸ hTour, h0⟩

/-- Every `(v₀, v_d)` Path-ILP feasible matrix (`v₀ ≠ v_d`) arises from a **unique** spanning
directed path `P` from `v₀` to `v_d` in `(⊤ : Digraph V).loopless`. -/
theorem existsUnique_directedPathFromTo_of_isPathILPFeasible {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {v₀ v_d : V}
    (hne : v₀ ≠ v_d) {x : Matrix V V R} (hx : IsPathILPFeasible v₀ v_d x) :
    ∃! P : List V,
      (⊤ : Digraph V).loopless.IsDirectedPathFromTo P v₀ v_d ∧
      P.length = Fintype.card V ∧
      x = pathToMatrix P := by
  obtain ⟨hy, hx0⟩ := (isPathILPFeasible_iff_isTourILPFeasible_closePath hne).mp hx
  obtain ⟨C, ⟨hC_cyc, hC_len, hC_head, hC_mat⟩, hC_uniq⟩ :=
    existsUnique_directedCycle_head_of_isTourILPFeasible v₀ hy
  have hmem : (v_d, v₀) ∈ C.zip (C.rotate 1) := by
    have h1 : (cycleToMatrix C : Matrix V V R) v_d v₀ = 1 := by
      have h := congrArg (fun M : Matrix V V R ↦ M v_d v₀) hC_mat
      simpa [closePathWithReturnArc_apply] using h.symm
    rw [cycleToMatrix_apply] at h1
    by_contra hnot
    simp only [hnot, ↓reduceIte] at h1
    exact zero_ne_one h1
  have hC_last : C.getLast? = some v_d := by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hC_cyc.ne_nil
    have hc : c = v₀ := by simpa using hC_head
    subst hc
    have hrot : (c :: cs).rotate 1 = cs ++ [c] := by simp [List.rotate_cons_succ]
    rw [hrot, zip_cons_append_singleton_path c c cs, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with htail | hpair
    · exact ((List.nodup_cons.mp hC_cyc.nodup).1 (List.of_mem_zip htail).2).elim
    · have hgl : (c :: cs).getLast (List.cons_ne_nil c cs) = v_d := (Prod.mk.inj hpair).1.symm
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil c cs), hgl]
  have hC_path : (⊤ : Digraph V).loopless.IsDirectedPathFromTo C v₀ v_d :=
    ⟨hC_cyc.isDirectedPath, hC_head, hC_last⟩
  obtain ⟨hclose, hC0⟩ :=
    cycleToMatrix_eq_closePath_pathToMatrix (R := R) hC_cyc.nodup hC_head hC_last
  have hx_eq : x = pathToMatrix C := by
    ext i j
    by_cases hij : i = v_d ∧ j = v₀
    · rcases hij with ⟨rfl, rfl⟩; rw [hx0, hC0]
    · have h := congrArg (fun M : Matrix V V R ↦ M i j) (hC_mat.trans hclose)
      simpa [closePathWithReturnArc_apply, hij] using h
  refine ⟨C, ⟨hC_path, hC_len, hx_eq⟩, ?_⟩
  rintro P ⟨hP_path, hP_len, rfl⟩
  have hP_cyc := isDirectedCycle_of_isDirectedPathFromTo hne hP_path
  obtain ⟨hP_close, _⟩ :=
    cycleToMatrix_eq_closePath_pathToMatrix (R := R) hP_path.isDirectedPath.nodup
      hP_path.head?_eq hP_path.getLast?_eq
  have hmat_eq : closePathWithReturnArc v₀ v_d (pathToMatrix P : Matrix V V R) = cycleToMatrix P :=
    hP_close.symm
  exact hC_uniq P ⟨hP_cyc, hP_len, hP_path.head?_eq, hmat_eq⟩

/-- Exact characterization of Path-ILP feasibility (`v₀ ≠ v_d`) by spanning directed paths from
`v₀` to `v_d` in `(⊤ : Digraph V).loopless`. -/
theorem isPathILPFeasible_iff_exists_directedPathFromTo {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {v₀ v_d : V} (hne : v₀ ≠ v_d)
    {x : Matrix V V R} :
    IsPathILPFeasible v₀ v_d x ↔
      ∃ P : List V,
        (⊤ : Digraph V).loopless.IsDirectedPathFromTo P v₀ v_d ∧
        P.length = Fintype.card V ∧
        x = pathToMatrix P :=
  ⟨fun hx ↦ let ⟨P, hP, _⟩ := existsUnique_directedPathFromTo_of_isPathILPFeasible hne hx; ⟨P, hP⟩,
    fun ⟨_, hP, hlen, hEq⟩ ↦ hEq ▸ isPathILPFeasible_pathToMatrix hne hP hlen⟩

end DirectedPathBijection

/-! ### Section 4: Feasibility, Global Attainment, and LP Relaxation Lower Bound -/

section ExistenceAndLPRelaxation

/-- Whenever `v₀ ≠ v_d`, there exists at least one `(v₀, v_d)` Path-ILP feasible matrix on `V`. -/
theorem exists_isPathILPFeasible_of_ne {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {v₀ v_d : V} (hne : v₀ ≠ v_d) :
    ∃ x : Matrix V V R, IsPathILPFeasible v₀ v_d x := by
  let S : Finset V := Finset.univ \ {v₀, v_d}
  let P : List V := v₀ :: (S.toList ++ [v_d])
  have hv₀_notS : v₀ ∉ S.toList := by simp [S]
  have hvd_notS : v_d ∉ S.toList := by simp [S]
  have hnd : P.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨S.nodup_toList, List.nodup_singleton _,
      fun x hx y hy ↦ ?_⟩⟩
    · simp [hv₀_notS, hne]
    · simp only [List.mem_singleton] at hy
      subst hy
      exact fun h ↦ hvd_notS (h ▸ hx)
  have hchain : P.IsChain (⊤ : Digraph V).loopless.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    refine (Digraph.loopless_adj ⊤ P[i] P[i + 1]).mpr ⟨trivial, fun hEq ↦ ?_⟩
    have hidx : (⟨i, by omega⟩ : Fin P.length) = ⟨i + 1, hi⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) hEq
    have hval : i = i + 1 := Fin.mk.inj hidx
    omega
  have hhead : P.head? = some v₀ := rfl
  have hlast : P.getLast? = some v_d := by
    have hPeq : P = (v₀ :: S.toList) ++ [v_d] := rfl
    rw [hPeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp
  have hsub : ({v₀, v_d} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hcard2 : 2 ≤ Fintype.card V := by
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hlen : P.length = Fintype.card V := by
    have hScard : S.card = Fintype.card V - 2 := by
      simp [S, Finset.card_sdiff, hsub, Finset.card_pair hne]
    have hPlen : P.length = S.toList.length + 2 := by
      simp [P, Nat.add_assoc]
    rw [hPlen, Finset.length_toList, hScard]
    omega
  exact ⟨pathToMatrix P,
    isPathILPFeasible_pathToMatrix hne ⟨⟨List.cons_ne_nil _ _, hnd, hchain⟩, hhead, hlast⟩ hlen⟩

/-- Whenever `v₀ ≠ v_d`, the finite nonempty feasible set `{x | IsPathILPFeasible v₀ v_d x}`
attains a global minimum of `tourCost t` for every cost matrix `t : Matrix V V R`. -/
theorem exists_isMinOn_pathCost_ilp {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {v₀ v_d : V} (hne : v₀ ≠ v_d)
    (t : Matrix V V R) :
    ∃ xStar ∈ {x : Matrix V V R | IsPathILPFeasible v₀ v_d x},
      IsMinOn (tourCost t) {x : Matrix V V R | IsPathILPFeasible v₀ v_d x} xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    PaperLib.UnitCommitment.exists_max_of_finite_binary (α := Rᵒᵈ)
      (P := IsPathILPFeasible v₀ v_d) (fun _ hx ↦ hx.2.2.2.2)
      (exists_isPathILPFeasible_of_ne hne)
      (fun x ↦ OrderDual.toDual (tourCost t x))
  exact ⟨xStar, hxStar, fun x hx ↦ hmin x hx⟩

/-- Whenever `v₀ ≠ v_d`, there exists an optimal spanning directed path `PStar` from `v₀` to
`v_d` in `(⊤ : Digraph V).loopless` minimizing `tourCost t` over all Path-ILP feasible matrices. -/
theorem exists_optimal_directedPathFromTo {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {v₀ v_d : V} (hne : v₀ ≠ v_d)
    (t : Matrix V V R) :
    ∃ PStar : List V,
      (⊤ : Digraph V).loopless.IsDirectedPathFromTo PStar v₀ v_d ∧
      PStar.length = Fintype.card V ∧
      IsPathILPFeasible v₀ v_d (pathToMatrix PStar : Matrix V V R) ∧
      tourCost t (pathToMatrix PStar) = pathListCost t PStar ∧
      ∀ x : Matrix V V R, IsPathILPFeasible v₀ v_d x → pathListCost t PStar ≤ tourCost t x := by
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_pathCost_ilp hne t
  obtain ⟨PStar, ⟨hP, hlen, hEq⟩, _⟩ :=
    existsUnique_directedPathFromTo_of_isPathILPFeasible hne hxStar
  subst hEq
  have hcost : tourCost t (pathToMatrix PStar) = pathListCost t PStar :=
    tourCost_pathToMatrix t hP.isDirectedPath.nodup
  exact ⟨PStar, hP, hlen, hxStar, hcost, fun x hx ↦ hcost ▸ hmin hx⟩

/-- The continuous Path-LP feasible set `{x : Matrix V V R | IsPathLPFeasible v₀ v_d x}` is
convex over any ordered semiring `R`. -/
theorem convex_isPathLPFeasible {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] (v₀ v_d : V) :
    Convex R {x : Matrix V V R | IsPathLPFeasible v₀ v_d x} := by
  intro x hx y hy a b ha hb hab
  have hadd_one : ∀ f g : R, f = 1 → g = 1 → a * f + b * g = 1 := fun f g hf hg ↦ by
    rw [hf, hg, mul_one, mul_one, hab]
  refine ⟨⟨fun j hj0 hjd ↦ ?_, fun i hi0 hid ↦ ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun i ↦ ?_,
    PaperLib.UnitCommitment.convex_isUnitBoxMatrix hx.2.2.2.2 hy.2.2.2.2 ha hb hab⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact hadd_one _ _ (hx.1.1 j hj0 hjd) (hy.1.1 j hj0 hjd)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact hadd_one _ _ (hx.1.2.1 i hi0 hid) (hy.1.2.1 i hi0 hid)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact hadd_one _ _ hx.1.2.2.1 hy.1.2.2.1
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact hadd_one _ _ hx.1.2.2.2.1 hy.1.2.2.2.1
  · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1.2.2.2.2.1, hy.1.2.2.2.2.1]
  · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1.2.2.2.2.2, hy.1.2.2.2.2.2]
  · intro S hne hvd
    have hsum : (∑ i ∈ S, ∑ j ∈ Sᶜ, (a • x + b • y) i j) =
        a * (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) + b * (∑ i ∈ S, ∑ j ∈ Sᶜ, y i j) := by
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    calc
      (1 : R) = a * 1 + b * 1 := by rw [mul_one, mul_one, hab]
      _ ≤ a * (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) + b * (∑ i ∈ S, ∑ j ∈ Sᶜ, y i j) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 S hne hvd) ha)
          (mul_le_mul_of_nonneg_left (hy.2.1 S hne hvd) hb)
      _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, (a • x + b • y) i j := hsum.symm
  · intro S hne hv₀
    have hsum : (∑ i ∈ Sᶜ, ∑ j ∈ S, (a • x + b • y) i j) =
        a * (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) + b * (∑ i ∈ Sᶜ, ∑ j ∈ S, y i j) := by
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    calc
      (1 : R) = a * 1 + b * 1 := by rw [mul_one, mul_one, hab]
      _ ≤ a * (∑ i ∈ Sᶜ, ∑ j ∈ S, x i j) + b * (∑ i ∈ Sᶜ, ∑ j ∈ S, y i j) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.1 S hne hv₀) ha)
          (mul_le_mul_of_nonneg_left (hy.2.2.1 S hne hv₀) hb)
      _ = ∑ i ∈ Sᶜ, ∑ j ∈ S, (a • x + b • y) i j := hsum.symm
  · simp [hx.2.2.2.1 i, hy.2.2.2.1 i]

/-- For every real travel-time matrix `t : Matrix V V ℝ`, the image of `tourCost t` on the
continuous Path-LP feasible set is bounded below. -/
theorem bddBelow_image_pathCost_isPathLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ v_d : V) (t : Matrix V V ℝ) :
    BddBelow (tourCost t '' {x : Matrix V V ℝ | IsPathLPFeasible v₀ v_d x}) := by
  refine ⟨-(∑ i : V, ∑ j : V, |t i j|), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [tourCost_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hx0, hx1⟩ := (PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 i j
  rcases le_or_gt 0 (t i j) with ht | ht
  · exact (neg_nonpos.mpr (abs_nonneg (t i j))).trans (mul_nonneg ht hx0)
  · rw [abs_of_neg ht, neg_neg]
    nlinarith

/-- **Path-LP relaxation lower bound**: whenever `v₀ ≠ v_d`, for any `t : Matrix V V ℝ`, the
optimal objective value of the continuous Path-LP relaxation is at most that of the integer
Path-ILP. -/
theorem pathLPOptVal_le_pathILPOptVal {V : Type*} [Fintype V] [DecidableEq V] {v₀ v_d : V}
    (hne : v₀ ≠ v_d) (t : Matrix V V ℝ) :
    sInf (tourCost t '' {x : Matrix V V ℝ | IsPathLPFeasible v₀ v_d x}) ≤
      sInf (tourCost t '' {x : Matrix V V ℝ | IsPathILPFeasible v₀ v_d x}) := by
  obtain ⟨x₀, hx₀⟩ := exists_isPathILPFeasible_of_ne (R := ℝ) hne
  exact csInf_le_csInf (bddBelow_image_pathCost_isPathLPFeasible v₀ v_d t)
    ⟨tourCost t x₀, x₀, hx₀, rfl⟩
    (Set.image_mono fun _ hx ↦ hx.isPathLPFeasible)

end ExistenceAndLPRelaxation

/-! ### Section 5: Concrete `Fin 3` Optimality and `Fin 4` Subtour Separation Witnesses -/

section Fin3AndFin4Witnesses

/-- Concrete `3 × 3` cost matrix on `Fin 3` with diagonal `0`, forward chain arcs `(0, 1)` and
`(1, 2)` of cost `1`, and all other off-diagonal arcs of cost `4`. -/
@[expose]
def fin3PathCostMatrix {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 4] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = j then 0 else if i.val + 1 = j.val then 1 else 4

lemma fin3PathCostMatrix_def {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 4] :
    (fin3PathCostMatrix : Matrix (Fin 3) (Fin 3) R) =
      Matrix.of fun i j ↦
        if i = j then 0 else if i.val + 1 = j.val then 1 else 4 := rfl

@[simp, grind =]
theorem fin3PathCostMatrix_apply {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 4] (i j : Fin 3) :
    (fin3PathCostMatrix : Matrix (Fin 3) (Fin 3) R) i j =
      if i = j then 0 else if i.val + 1 = j.val then 1 else 4 := rfl

/-- Positive non-vacuity witness on `Fin 3`: the Hamiltonian path `[0, 1, 2]` induces a
`(0, 2)` Path-ILP feasible matrix. -/
theorem isPathILPFeasible_fin3Path (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    IsPathILPFeasible (0 : Fin 3) 2
      (pathToMatrix ([0, 1, 2] : List (Fin 3)) : Matrix (Fin 3) (Fin 3) R) := by
  have hP :
      (⊤ : Digraph (Fin 3)).loopless.IsDirectedPathFromTo ([0, 1, 2] : List (Fin 3)) 0 2 := by
    refine ⟨⟨List.cons_ne_nil _ _, by decide, ?_⟩, rfl, rfl⟩
    simp [List.isChain_cons_cons, Digraph.loopless_adj]
  exact isPathILPFeasible_pathToMatrix (by decide) hP (by decide)

/-- Under `fin3PathCostMatrix`, `[0, 1, 2]` has path cost `2`. -/
theorem tourCost_fin3PathCostMatrix_fin3Path (R : Type*) [Semiring R] :
    tourCost (fin3PathCostMatrix : Matrix (Fin 3) (Fin 3) R)
        (pathToMatrix ([0, 1, 2] : List (Fin 3))) = 2 ∧
      pathListCost (fin3PathCostMatrix : Matrix (Fin 3) (Fin 3) R)
        ([0, 1, 2] : List (Fin 3)) = 2 := by
  have hlist :
      pathListCost (fin3PathCostMatrix : Matrix (Fin 3) (Fin 3) R)
        ([0, 1, 2] : List (Fin 3)) = 2 := by
    simp [fin3PathCostMatrix_apply]
    norm_num
  refine ⟨?_, hlist⟩
  rw [tourCost_pathToMatrix _ (by decide : ([0, 1, 2] : List (Fin 3)).Nodup), hlist]

/-- Optimality of `[0, 1, 2]` on `Fin 3`: every `(0, 2)` Path-LP feasible matrix (and in
particular every `(0, 2)` Path-ILP feasible matrix) has cost at least `2` under
`fin3PathCostMatrix`. -/
theorem fin3Path_optimal_of_isPathLPFeasible {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {x : Matrix (Fin 3) (Fin 3) R}
    (hx : IsPathLPFeasible (0 : Fin 3) 2 x) :
    pathListCost (fin3PathCostMatrix : Matrix (Fin 3) (Fin 3) R) ([0, 1, 2] : List (Fin 3)) ≤
      tourCost fin3PathCostMatrix x := by
  have hnonneg : ∀ i j : Fin 3, 0 ≤ x i j := fun i j ↦
    ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 i j).1
  have hc0 := hx.1.col_start_eq_zero hnonneg
  have hr2 := hx.1.row_end_eq_zero hnonneg
  have hr1 : ∑ j : Fin 3, x 1 j = 1 := hx.1.2.1 1 (by decide) (by decide)
  have hc1 : ∑ i : Fin 3, x i 1 = 1 := hx.1.1 1 (by decide) (by decide)
  have hr0 : ∑ j : Fin 3, x 0 j = 1 := hx.1.2.2.1
  have hd0 := hx.2.2.2.1 0
  have hd1 := hx.2.2.2.1 1
  have hd2 := hx.2.2.2.1 2
  have h10 := hc0 1; have h20 := hc0 2
  have h21 := hr2 1
  rw [Fin.sum_univ_three] at hr1 hc1 hr0
  have hx12 : x 1 2 = 1 := by linarith
  have hx01 : x 0 1 = 1 := by linarith
  have hx02 : x 0 2 = 0 := by linarith
  rw [(tourCost_fin3PathCostMatrix_fin3Path R).2, tourCost_def]
  simp only [Fin.sum_univ_three, fin3PathCostMatrix_apply]
  norm_num [hd0, hd1, hd2, h10, h20, h21, hx12, hx01, hx02]

/-- The `4 × 4` binary matrix of the partial `(0 → 2)` path `[0, 2]` together with the disjoint
`2`-cycle `(1 ↔ 3)` on `Fin 4`. -/
@[expose]
def fin4PathSubtourMatrix {R : Type*} [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0

lemma fin4PathSubtourMatrix_def {R : Type*} [Zero R] [One R] :
    (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0 := rfl

@[simp, grind =]
theorem fin4PathSubtourMatrix_apply {R : Type*} [Zero R] [One R] (i j : Fin 4) :
    (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0 := rfl

/-- Concrete `4 × 4` two-cluster cost matrix separating `(0, 2)` path degree relaxation from cutset
feasibility: diagonal `0`, intra-cluster cost `1` inside `{0, 2}` and `{1, 3}`, and inter-cluster
cost `2` between `{0, 2}` and `{1, 3}`. -/
@[expose]
def fin4PathBlockCostMatrix {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 2] :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = j then 0 else if ((i = 0 ∨ i = 2) ↔ (j = 0 ∨ j = 2)) then 1 else 2

lemma fin4PathBlockCostMatrix_def {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 2] :
    (fin4PathBlockCostMatrix : Matrix (Fin 4) (Fin 4) R) =
      Matrix.of fun i j ↦
        if i = j then 0 else if ((i = 0 ∨ i = 2) ↔ (j = 0 ∨ j = 2)) then 1 else 2 := rfl

@[simp, grind =]
theorem fin4PathBlockCostMatrix_apply {R : Type*} [OfNat R 0] [OfNat R 1] [OfNat R 2]
    (i j : Fin 4) :
    (fin4PathBlockCostMatrix : Matrix (Fin 4) (Fin 4) R) i j =
      if i = j then 0 else if ((i = 0 ∨ i = 2) ↔ (j = 0 ∨ j = 2)) then 1 else 2 := rfl

/-- `fin4PathSubtourMatrix` satisfies the `(0, 2)` path degree equations, zero diagonal, and
binary integrality. -/
theorem satisfiesPathDegree_fin4PathSubtourMatrix (R : Type*) [AddCommMonoid R] [One R] :
    SatisfiesPathDegree (0 : Fin 4) 2 (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) ∧
      HasZeroDiagonal (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) ∧
      PaperLib.UnitCommitment.IsBinaryMatrix
        (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) := by
  refine ⟨⟨fun j hj0 hj2 ↦ ?_, fun i hi0 hi2 ↦ ?_, ?_, ?_, ?_, ?_⟩, fun i ↦ ?_, ?_⟩
  · fin_cases j <;> simp at hj0 hj2 <;> simp [fin4PathSubtourMatrix_apply]
  · fin_cases i <;> simp at hi0 hi2 <;> simp [fin4PathSubtourMatrix_apply]
  · simp [fin4PathSubtourMatrix_apply]
  · simp [fin4PathSubtourMatrix_apply]
  · simp [fin4PathSubtourMatrix_apply]
  · simp [fin4PathSubtourMatrix_apply]
  · fin_cases i <;> simp [fin4PathSubtourMatrix_apply]
  · rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [fin4PathSubtourMatrix_apply]

/-- Across the subtour cut `S = {1, 3}` (note `2 ∉ S`), `fin4PathSubtourMatrix` has zero outgoing
flow. -/
theorem outCut_fin4PathSubtourMatrix_subtour (R : Type*) [AddCommMonoid R] [One R] :
    ∑ i ∈ ({1, 3} : Finset (Fin 4)), ∑ j ∈ ({1, 3} : Finset (Fin 4))ᶜ,
      (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) i j = 0 := by
  have hcompl : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
  rw [hcompl]
  simp [fin4PathSubtourMatrix_apply]

/-- `fin4PathSubtourMatrix` violates `SatisfiesPathOutCutset 2` (witnessed on `S = {1, 3}`). -/
theorem not_satisfiesPathOutCutset_fin4PathSubtourMatrix (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ SatisfiesPathOutCutset (2 : Fin 4) (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) := by
  intro hout
  have hne : ({1, 3} : Finset (Fin 4)).Nonempty := by simp
  have hnot : (2 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) := by decide
  have hcut := hout {1, 3} hne hnot
  rw [outCut_fin4PathSubtourMatrix_subtour] at hcut
  exact not_le_of_gt zero_lt_one hcut

/-- `fin4PathSubtourMatrix` is not `(0, 2)` Path-LP feasible. -/
theorem not_isPathLPFeasible_fin4PathSubtourMatrix (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ IsPathLPFeasible (0 : Fin 4) 2 (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) :=
  fun hx ↦ not_satisfiesPathOutCutset_fin4PathSubtourMatrix R hx.2.1

/-- `fin4PathSubtourMatrix` is not `(0, 2)` Path-ILP feasible. -/
theorem not_isPathILPFeasible_fin4PathSubtourMatrix (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ IsPathILPFeasible (0 : Fin 4) 2 (fin4PathSubtourMatrix : Matrix (Fin 4) (Fin 4) R) :=
  fun hx ↦ not_satisfiesPathOutCutset_fin4PathSubtourMatrix R hx.2.1

/-- Under `fin4PathBlockCostMatrix`, the subtour matrix `fin4PathSubtourMatrix` has cost `3`. -/
theorem tourCost_fin4PathBlockCostMatrix_fin4PathSubtourMatrix (R : Type*) [Semiring R] :
    tourCost (fin4PathBlockCostMatrix : Matrix (Fin 4) (Fin 4) R) fin4PathSubtourMatrix = 3 := by
  rw [tourCost_def]
  simp only [Fin.sum_univ_four, fin4PathBlockCostMatrix_apply, fin4PathSubtourMatrix_apply]
  norm_num

/-- Every `(0, 2)` Path-LP feasible matrix on `Fin 4` has cost at least `5` with respect to
`fin4PathBlockCostMatrix`. -/
theorem five_le_tourCost_fin4PathBlockCostMatrix_of_isPathLPFeasible
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Matrix (Fin 4) (Fin 4) R} (hx : IsPathLPFeasible (0 : Fin 4) 2 x) :
    5 ≤ tourCost fin4PathBlockCostMatrix x := by
  let S : Finset (Fin 4) := {1, 3}
  have hSne : S.Nonempty := by simp [S]
  have hnot2 : (2 : Fin 4) ∉ S := by decide
  have hnot0 : (0 : Fin 4) ∉ S := by decide
  have hScompl : Sᶜ = ({0, 2} : Finset (Fin 4)) := by decide
  have hout : (1 : R) ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := hx.2.1 S hSne hnot2
  have hin : (1 : R) ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x i j := hx.2.2.1 S hSne hnot0
  have hr0 := hx.1.2.2.1
  have hr1 := hx.1.2.1 1 (by decide) (by decide)
  have hc2 := hx.1.2.2.2.1
  have hr3 := hx.1.2.1 3 (by decide) (by decide)
  have hnonneg : ∀ i j : Fin 4, 0 ≤ x i j := fun i j ↦
    ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 i j).1
  have hr2 := hx.1.row_end_eq_zero hnonneg
  have hc0 := hx.1.col_start_eq_zero hnonneg
  have h20 := hr2 0; have h21 := hr2 1; have h22 := hr2 2; have h23 := hr2 3
  have h00 := hc0 0; have h10 := hc0 1; have h30 := hc0 3
  have hd1 := hx.2.2.2.1 1; have hd3 := hx.2.2.2.1 3
  rw [Fin.sum_univ_four] at hr0 hr1 hc2 hr3
  rw [hScompl] at hout hin
  simp only [S, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
    Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)] at hout hin
  rw [tourCost_def]
  simp only [Fin.sum_univ_four, fin4PathBlockCostMatrix_apply]
  norm_num at *
  linarith

/-- **Subtour separation on `Fin 4` (Path-LP)**: `fin4PathSubtourMatrix` attains strictly smaller
cost on `fin4PathBlockCostMatrix` (`3 < 5`) than every `(0, 2)` Path-LP feasible matrix. -/
theorem tourCost_fin4PathSubtourMatrix_lt_of_isPathLPFeasible
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Matrix (Fin 4) (Fin 4) R} (hx : IsPathLPFeasible (0 : Fin 4) 2 x) :
    tourCost (fin4PathBlockCostMatrix : Matrix (Fin 4) (Fin 4) R) fin4PathSubtourMatrix <
      tourCost fin4PathBlockCostMatrix x := by
  rw [tourCost_fin4PathBlockCostMatrix_fin4PathSubtourMatrix]
  have h5 := five_le_tourCost_fin4PathBlockCostMatrix_of_isPathLPFeasible hx
  linarith [(zero_lt_one : (0 : R) < 1)]

/-- **Subtour separation on `Fin 4` (Path-ILP)**: `fin4PathSubtourMatrix` satisfies
`SatisfiesPathDegree 0 2`, `HasZeroDiagonal`, and `PaperLib.UnitCommitment.IsBinaryMatrix`, violates
`SatisfiesPathOutCutset 2`, and strictly beats every `(0, 2)` Path-ILP feasible path on
`fin4PathBlockCostMatrix`. -/
theorem tourCost_fin4PathSubtourMatrix_lt_of_isPathILPFeasible
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Matrix (Fin 4) (Fin 4) R} (hx : IsPathILPFeasible (0 : Fin 4) 2 x) :
    tourCost (fin4PathBlockCostMatrix : Matrix (Fin 4) (Fin 4) R) fin4PathSubtourMatrix <
      tourCost fin4PathBlockCostMatrix x :=
  tourCost_fin4PathSubtourMatrix_lt_of_isPathLPFeasible hx.isPathLPFeasible

/-- Tightness of the lower bound `5` on `Fin 4`: the Hamiltonian `(0, 2)` path `[0, 1, 3, 2]` is
Path-ILP feasible and achieves exact cost `5` under `fin4PathBlockCostMatrix`. -/
theorem exists_isPathILPFeasible_fin4PathBlockCost_eq_five
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    let P : List (Fin 4) := [0, 1, 3, 2]
    IsPathILPFeasible (0 : Fin 4) 2 (pathToMatrix P : Matrix (Fin 4) (Fin 4) R) ∧
      tourCost (fin4PathBlockCostMatrix : Matrix (Fin 4) (Fin 4) R) (pathToMatrix P) = 5 := by
  intro P
  have hP : (⊤ : Digraph (Fin 4)).loopless.IsDirectedPathFromTo P 0 2 := by
    refine ⟨⟨List.cons_ne_nil _ _, by decide, ?_⟩, rfl, rfl⟩
    simp [P, List.isChain_cons_cons, Digraph.loopless_adj]
  refine ⟨isPathILPFeasible_pathToMatrix (by decide) hP (by decide), ?_⟩
  rw [tourCost_pathToMatrix _ hP.isDirectedPath.nodup, pathListCost_def]
  simp [P, fin4PathBlockCostMatrix_apply]
  norm_num

end Fin3AndFin4Witnesses

end PaperLib.Optimization.TravelingSalesman
