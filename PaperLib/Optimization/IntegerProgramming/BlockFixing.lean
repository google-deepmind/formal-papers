module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Partition Relax-and-Fix, Fix-and-Optimize, and Orbit Symmetry Breaking

Optimization infrastructure for mixed-binary programs over `ℝ`: binary and unit-interval
vectors (specializing `PaperLib.UnitCommitment.IsBinaryVec` and
`PaperLib.UnitCommitment.IsUnitBoxVec`), LP fractionality rate, canonical `MixedBinaryProgram`,
integrality and optimality gaps, Big-$M$ vs. indicator linearizations, block-partition
Relax-and-Fix, window-neighborhood Fix-and-Optimize, and interchangeable-orbit permutation symmetry
breaking.

## Main declarations

- **Binary & fractionality**: `IsBinaryVec`, `IsUnitIntervalVec`,
  `IsBinaryVec.isUnitIntervalVec`, `isBinaryVec_zero`, `isBinaryVec_one`, `isBinaryVec_comp`,
  `fractionalCoords`, `integralCoords`, `disjoint_integralCoords_fractionalCoords`,
  `card_integralCoords_add_card_fractionalCoords`, `lpFractionalityRate`, `integralCoordRate`,
  `integralCoordRate_add_lpFractionalityRate`, `lpFractionalityRate_nonneg`,
  `lpFractionalityRate_le_one`, `lpFractionalityRate_eq_zero_iff_isBinaryVec`,
  `integralCoordRate_ge_of_lpFractionalityRate_le`.
- **Programs & gaps**: `MixedBinaryProgram`, `Constraints`, `IsMIPFeasible`, `IsLPRelaxFeasible`,
  `mipFeasibleSet`, `lpRelaxFeasibleSet`, `IsMIPFeasible.isLPRelaxFeasible`,
  `mipFeasibleSet_subset_lpRelaxFeasibleSet`, `lpRelax_obj_le_mip_obj`, `relativeIntegralityGap`,
  `relativeOptimalityGap`, `optLP_eq_one_sub_relativeIntegralityGap_mul`,
  `relativeIntegralityGap_nonneg`, `relativeIntegralityGap_antitone_optLP`,
  `relativeOptimalityGap_nonneg`, `relativeOptimalityGap_le_iff`,
  `antitone_relativeOptimalityGap_of_antitone_monotone`.
- **Big-$M$ vs. indicator**: `IndUpper`, `IndLower`, `BigMUpper`, `BigMLower`,
  `IsIndTightenedUpper`, `IsIndTightenedLower`, `bigMUpper_iff_indUpper`,
  `bigMLower_iff_indLower`, `bigMLower_and_bigMUpper_iff`, `not_bigMUpper_zero_iff`,
  `not_bigMLower_zero_iff`, `IsIndTightenedUpper.bigMUpper`, `IsIndTightenedLower.bigMLower`,
  `exists_mem_Ioo_bigMUpper_not_isIndTightenedUpper`,
  `exists_mem_Ioo_bigMLower_not_isIndTightenedLower`.
- **Relax-and-Fix & Fix-and-Optimize**: `IsRelaxFixSubproblemFeasible`, `relaxFixFeasibleSet`,
  `IsRelaxFixTrajectory`, `isRelaxFixSubproblemFeasible_zero_of_isMIPFeasible`,
  `lpRelax_obj_le_relaxFix_zero_obj`, `relaxFix_zero_obj_le_mip_obj`,
  `IsRelaxFixTrajectory.isBinary_on_le`, `IsRelaxFixTrajectory.eq_of_le`,
  `IsRelaxFixTrajectory.isMIPFeasible_last`, `IsFixOptimizeSubproblemFeasible`,
  `fixOptimizeFeasibleSet`, `IsMIPFeasible.mem_fixOptimizeFeasibleSet_self`,
  `fixOptimizeFeasibleSet_nonempty`, `IsFixOptimizeStep`, `IsFixOptimizeTrajectory`,
  `isMIPFeasible_of_isFixOptimizeTrajectory`, `antitone_obj_of_isFixOptimizeTrajectory`,
  `obj_last_le_obj_zero`, `relaxFix_then_fixOptimize`.
- **Orbit symmetry breaking**: `IsClassPreservingPerm`, `IsSymmetryBroken`,
  `IsClassPermInvariant`, `exists_classPreservingPerm_isSymmetryBroken`,
  `exists_symmetryBroken_of_isClassPermInvariant`, `isMinOn_symmetryBroken_of_isMinOn`.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  `doi:10.1007/978-3-319-11008-0`.
- J. D. Kelly and J. L. Mann, "Flowsheet decomposition heuristic for scheduling: a relax-and-fix
  method," *Computers & Chemical Engineering* 28(11) (2004), 2193–2200,
  `doi:10.1016/j.compchemeng.2004.03.009`.
- F. Margot, "Symmetry in Integer Linear Programming," in *50 Years of Integer Programming
  1958–2008*, Springer, 2009, 647–686, `doi:10.1007/978-3-540-68279-0_17`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
- L. Wolsey, *Integer Programming*, Wiley, 2020, `doi:10.1002/9781119606475`.
-/

public section

namespace Optimization

/-! ### Binary vectors, unit-interval vectors, and LP fractionality rate -/

section BinaryUnitIntervalAndFractionality

variable {ι α : Type*}

/-- A real vector `x : ι → ℝ` is binary if every coordinate belongs to `{0, 1}`. -/
abbrev IsBinaryVec (x : ι → ℝ) : Prop := PaperLib.UnitCommitment.IsBinaryVec x

lemma isBinaryVec_def (x : ι → ℝ) : IsBinaryVec x = (∀ i : ι, IsBinary (x i)) := rfl

@[simp, grind =] lemma isBinaryVec_iff {x : ι → ℝ} :
    IsBinaryVec x ↔ ∀ i : ι, IsBinary (x i) := Iff.rfl

/-- The zero vector is binary. -/
theorem isBinaryVec_zero : IsBinaryVec (0 : ι → ℝ) := fun _ ↦ isBinary_zero

/-- The constant-one vector is binary. -/
theorem isBinaryVec_one : IsBinaryVec (1 : ι → ℝ) := fun _ ↦ isBinary_one

/-- Reindexing a binary vector preserves binarity. -/
theorem isBinaryVec_comp (f : α → ι) {x : ι → ℝ} (hx : IsBinaryVec x) :
    IsBinaryVec (x ∘ f) := PaperLib.UnitCommitment.isBinaryVec_comp f hx

/-- Reindexing by an equivalence preserves and reflects binarity. -/
theorem isBinaryVec_comp_equiv_iff (e : α ≃ ι) {x : ι → ℝ} :
    IsBinaryVec (x ∘ e) ↔ IsBinaryVec x :=
  PaperLib.UnitCommitment.isBinaryVec_comp_equiv_iff e

/-- A real vector `x : ι → ℝ` lies in the unit hypercube `[0, 1]^ι`. -/
abbrev IsUnitIntervalVec (x : ι → ℝ) : Prop := PaperLib.UnitCommitment.IsUnitBoxVec x

lemma isUnitIntervalVec_def (x : ι → ℝ) :
    IsUnitIntervalVec x = (∀ i : ι, 0 ≤ x i ∧ x i ≤ 1) := rfl

@[simp, grind =] lemma isUnitIntervalVec_iff {x : ι → ℝ} :
    IsUnitIntervalVec x ↔ ∀ i : ι, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- Every binary vector lies in `[0, 1]^ι`. -/
theorem IsBinaryVec.isUnitIntervalVec {x : ι → ℝ} (hx : IsBinaryVec x) :
    IsUnitIntervalVec x := PaperLib.UnitCommitment.IsBinaryVec.isUnitBoxVec hx

section FiniteCoords
variable [Fintype ι]

/-- Classical finite set of coordinates `i` at which `¬ IsBinary (x i)`. -/
@[expose] noncomputable def fractionalCoords (x : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ ¬ IsBinary (x i)) (Classical.decPred _) Finset.univ

lemma fractionalCoords_def (x : ι → ℝ) : fractionalCoords x =
    @Finset.filter ι (fun i ↦ ¬ IsBinary (x i)) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_fractionalCoords_iff {x : ι → ℝ} {i : ι} :
    i ∈ fractionalCoords x ↔ ¬ IsBinary (x i) := by simp [fractionalCoords]

/-- Classical finite set of coordinates `i` at which `IsBinary (x i)`. -/
@[expose] noncomputable def integralCoords (x : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ IsBinary (x i)) (Classical.decPred _) Finset.univ

lemma integralCoords_def (x : ι → ℝ) : integralCoords x =
    @Finset.filter ι (fun i ↦ IsBinary (x i)) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_integralCoords_iff {x : ι → ℝ} {i : ι} :
    i ∈ integralCoords x ↔ IsBinary (x i) := by simp [integralCoords]

/-- On `x ∈ [0, 1]^ι`, `i ∈ fractionalCoords x` iff `x i ∈ (0, 1)`. -/
theorem mem_fractionalCoords_iff_mem_Ioo {x : ι → ℝ} (hx : IsUnitIntervalVec x) {i : ι} :
    i ∈ fractionalCoords x ↔ x i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_fractionalCoords_iff, isBinary_iff, Set.mem_Ioo]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ hb ↦ by rcases hb with heq | heq <;> linarith⟩
  push Not at h
  exact ⟨lt_of_le_of_ne (hx i).1 (Ne.symm h.1), lt_of_le_of_ne (hx i).2 h.2⟩

/-- `fractionalCoords x` is empty if and only if `x` is binary. -/
theorem fractionalCoords_eq_empty_iff {x : ι → ℝ} :
    fractionalCoords x = ∅ ↔ IsBinaryVec x := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_fractionalCoords_iff, not_not, isBinaryVec_iff]

/-- `integralCoords x` and `fractionalCoords x` are disjoint. -/
theorem disjoint_integralCoords_fractionalCoords (x : ι → ℝ) :
    Disjoint (integralCoords x) (fractionalCoords x) :=
  Finset.disjoint_left.mpr fun _ hi hf ↦
    (mem_fractionalCoords_iff.mp hf) (mem_integralCoords_iff.mp hi)

/-- `integralCoords x` and `fractionalCoords x` partition `Finset.univ`. -/
theorem union_integralCoords_fractionalCoords [DecidableEq ι] (x : ι → ℝ) :
    integralCoords x ∪ fractionalCoords x = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_integralCoords_iff, mem_fractionalCoords_iff,
    Finset.mem_univ, iff_true]; exact Classical.em (IsBinary (x i))

/-- The counts of binary and non-binary coordinates sum to `Fintype.card ι`. -/
theorem card_integralCoords_add_card_fractionalCoords (x : ι → ℝ) :
    (integralCoords x).card + (fractionalCoords x).card = Fintype.card ι := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_integralCoords_fractionalCoords x),
    union_integralCoords_fractionalCoords x, Finset.card_univ]

/-- LP fractionality rate `(fractionalCoords x).card / Fintype.card ι`. -/
@[expose] noncomputable def lpFractionalityRate (x : ι → ℝ) : ℝ :=
  ((fractionalCoords x).card : ℝ) / (Fintype.card ι : ℝ)

lemma lpFractionalityRate_def (x : ι → ℝ) :
    lpFractionalityRate x = ((fractionalCoords x).card : ℝ) / (Fintype.card ι : ℝ) := rfl

@[simp, grind =] lemma lpFractionalityRate_apply (x : ι → ℝ) :
    lpFractionalityRate x = ((fractionalCoords x).card : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Integral coordinate rate `(integralCoords x).card / Fintype.card ι`. -/
@[expose] noncomputable def integralCoordRate (x : ι → ℝ) : ℝ :=
  ((integralCoords x).card : ℝ) / (Fintype.card ι : ℝ)

lemma integralCoordRate_def (x : ι → ℝ) :
    integralCoordRate x = ((integralCoords x).card : ℝ) / (Fintype.card ι : ℝ) := rfl

@[simp, grind =] lemma integralCoordRate_apply (x : ι → ℝ) :
    integralCoordRate x = ((integralCoords x).card : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- The LP fractionality rate is nonnegative. -/
theorem lpFractionalityRate_nonneg (x : ι → ℝ) : 0 ≤ lpFractionalityRate x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The LP fractionality rate is at most `1`. -/
theorem lpFractionalityRate_le_one (x : ι → ℝ) : lpFractionalityRate x ≤ 1 := by
  rw [lpFractionalityRate_apply]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hPos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hPos)).mpr
      (by exact_mod_cast Finset.card_le_univ (fractionalCoords x))

/-- On a nonempty finite index type, `integralCoordRate x + lpFractionalityRate x = 1`. -/
theorem integralCoordRate_add_lpFractionalityRate [Nonempty ι] (x : ι → ℝ) :
    integralCoordRate x + lpFractionalityRate x = 1 := by
  have hPos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [integralCoordRate_apply, lpFractionalityRate_apply, ← add_div]
  have hSum : ((integralCoords x).card : ℝ) + ((fractionalCoords x).card : ℝ) =
      (Fintype.card ι : ℝ) := by exact_mod_cast card_integralCoords_add_card_fractionalCoords x
  rw [hSum, div_self hPos.ne']

/-- On a nonempty finite index type, `lpFractionalityRate x = 0` iff `IsBinaryVec x`. -/
theorem lpFractionalityRate_eq_zero_iff_isBinaryVec [Nonempty ι] {x : ι → ℝ} :
    lpFractionalityRate x = 0 ↔ IsBinaryVec x := by
  have hNe : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [lpFractionalityRate_apply, div_eq_zero_iff]
  simp only [hNe, or_false, Nat.cast_eq_zero, Finset.card_eq_zero, fractionalCoords_eq_empty_iff]

/-- If `lpFractionalityRate x ≤ η` on a nonempty finite type, then
`1 - η ≤ integralCoordRate x`. -/
theorem integralCoordRate_ge_of_lpFractionalityRate_le [Nonempty ι] {x : ι → ℝ} {η : ℝ}
    (hFrac : lpFractionalityRate x ≤ η) : 1 - η ≤ integralCoordRate x := by
  linarith [integralCoordRate_add_lpFractionalityRate x]

end FiniteCoords
end BinaryUnitIntervalAndFractionality

/-! ### Canonical mixed-binary programs and LP relaxation -/

section MixedBinaryProgramSection

/-- A mixed-binary optimization program with binary variables `x : ι → ℝ`, auxiliary variables
`y : γ`, objective `obj`, and underlying constraint set `constraintSet`. -/
@[ext]
structure MixedBinaryProgram (ι γ : Type*) where
  /-- Objective functional to minimize. -/
  obj : (ι → ℝ) → γ → ℝ
  /-- Underlying constraint set on `(x, y)` before imposing integrality or unit-box bounds. -/
  constraintSet : Set ((ι → ℝ) × γ)

namespace MixedBinaryProgram
variable {ι γ : Type*} (P : MixedBinaryProgram ι γ)

/-- Predicate asserting that `(x, y)` lies in `P.constraintSet`. -/
@[expose] def Constraints (x : ι → ℝ) (y : γ) : Prop := (x, y) ∈ P.constraintSet

lemma constraints_def (x : ι → ℝ) (y : γ) :
    P.Constraints x y = ((x, y) ∈ P.constraintSet) := rfl

@[simp, grind =] lemma constraints_iff {x : ι → ℝ} {y : γ} :
    P.Constraints x y ↔ (x, y) ∈ P.constraintSet := Iff.rfl

/-- MIP feasibility: `x` is binary and satisfies `P.Constraints x y`. -/
@[expose] def IsMIPFeasible (x : ι → ℝ) (y : γ) : Prop := IsBinaryVec x ∧ P.Constraints x y

lemma isMIPFeasible_def (x : ι → ℝ) (y : γ) :
    P.IsMIPFeasible x y = (IsBinaryVec x ∧ P.Constraints x y) := rfl

@[simp, grind =] lemma isMIPFeasible_iff {x : ι → ℝ} {y : γ} :
    P.IsMIPFeasible x y ↔ IsBinaryVec x ∧ P.Constraints x y := Iff.rfl

/-- LP relaxation feasibility: `x ∈ [0, 1]^ι` and satisfies `P.Constraints x y`. -/
@[expose] def IsLPRelaxFeasible (x : ι → ℝ) (y : γ) : Prop :=
  IsUnitIntervalVec x ∧ P.Constraints x y

lemma isLPRelaxFeasible_def (x : ι → ℝ) (y : γ) :
    P.IsLPRelaxFeasible x y = (IsUnitIntervalVec x ∧ P.Constraints x y) := rfl

@[simp, grind =] lemma isLPRelaxFeasible_iff {x : ι → ℝ} {y : γ} :
    P.IsLPRelaxFeasible x y ↔ IsUnitIntervalVec x ∧ P.Constraints x y := Iff.rfl

/-- The set of all MIP-feasible pairs `(x, y)` for `P`. -/
@[expose] def mipFeasibleSet : Set ((ι → ℝ) × γ) := {p | P.IsMIPFeasible p.1 p.2}

lemma mipFeasibleSet_def : P.mipFeasibleSet = {p | P.IsMIPFeasible p.1 p.2} := rfl

@[simp, grind =] lemma mem_mipFeasibleSet_iff {p : (ι → ℝ) × γ} :
    p ∈ P.mipFeasibleSet ↔ P.IsMIPFeasible p.1 p.2 := Iff.rfl

/-- The set of all LP-relaxation feasible pairs `(x, y)` for `P`. -/
@[expose] def lpRelaxFeasibleSet : Set ((ι → ℝ) × γ) := {p | P.IsLPRelaxFeasible p.1 p.2}

lemma lpRelaxFeasibleSet_def : P.lpRelaxFeasibleSet = {p | P.IsLPRelaxFeasible p.1 p.2} := rfl

@[simp, grind =] lemma mem_lpRelaxFeasibleSet_iff {p : (ι → ℝ) × γ} :
    p ∈ P.lpRelaxFeasibleSet ↔ P.IsLPRelaxFeasible p.1 p.2 := Iff.rfl

/-- Every MIP-feasible pair is LP-relaxation feasible. -/
theorem IsMIPFeasible.isLPRelaxFeasible {P : MixedBinaryProgram ι γ} {x : ι → ℝ} {y : γ}
    (h : P.IsMIPFeasible x y) : P.IsLPRelaxFeasible x y := ⟨h.1.isUnitIntervalVec, h.2⟩

/-- The MIP feasible set is contained in the LP relaxation feasible set. -/
theorem mipFeasibleSet_subset_lpRelaxFeasibleSet :
    P.mipFeasibleSet ⊆ P.lpRelaxFeasibleSet := fun _ h ↦ h.isLPRelaxFeasible

/-- LP relaxation lower bound: any minimizer of `P.obj` over `P.lpRelaxFeasibleSet` has objective
at most `P.obj xIP yIP` for every MIP-feasible `(xIP, yIP)`. -/
theorem lpRelax_obj_le_mip_obj {xLP xIP : ι → ℝ} {yLP yIP : γ}
    (hMin : IsMinOn (fun p ↦ P.obj p.1 p.2) P.lpRelaxFeasibleSet (xLP, yLP))
    (hMIP : P.IsMIPFeasible xIP yIP) : P.obj xLP yLP ≤ P.obj xIP yIP :=
  isMinOn_iff.mp hMin (xIP, yIP) hMIP.isLPRelaxFeasible

end MixedBinaryProgram
end MixedBinaryProgramSection

/-! ### Integrality gap and relative optimality gap -/

section IntegralityAndOptimalityGaps

/-- Relative integrality gap `(optIP - optLP) / optIP`. -/
@[expose] noncomputable def relativeIntegralityGap (optIP optLP : ℝ) : ℝ :=
  (optIP - optLP) / optIP

lemma relativeIntegralityGap_def (optIP optLP : ℝ) :
    relativeIntegralityGap optIP optLP = (optIP - optLP) / optIP := rfl

@[simp, grind =] lemma relativeIntegralityGap_apply (optIP optLP : ℝ) :
    relativeIntegralityGap optIP optLP = (optIP - optLP) / optIP := rfl

/-- Relative optimality gap `(inc - lb) / inc`. -/
@[expose] noncomputable def relativeOptimalityGap (inc lb : ℝ) : ℝ := (inc - lb) / inc

lemma relativeOptimalityGap_def (inc lb : ℝ) :
    relativeOptimalityGap inc lb = (inc - lb) / inc := rfl

@[simp, grind =] lemma relativeOptimalityGap_apply (inc lb : ℝ) :
    relativeOptimalityGap inc lb = (inc - lb) / inc := rfl

/-- Reconstruction of `optLP` from `optIP ≠ 0` and `relativeIntegralityGap optIP optLP`. -/
theorem optLP_eq_one_sub_relativeIntegralityGap_mul {optIP optLP : ℝ} (hNe : optIP ≠ 0) :
    optLP = (1 - relativeIntegralityGap optIP optLP) * optIP := by
  rw [relativeIntegralityGap_apply]; field_simp [hNe]; ring

/-- For `0 < optIP` and `optLP ≤ optIP`, the relative integrality gap is nonnegative. -/
theorem relativeIntegralityGap_nonneg {optIP optLP : ℝ} (hPos : 0 < optIP)
    (hLe : optLP ≤ optIP) : 0 ≤ relativeIntegralityGap optIP optLP :=
  div_nonneg (sub_nonneg.mpr hLe) hPos.le

/-- For `0 < optIP`, increasing `optLP` monotonically reduces `relativeIntegralityGap`. -/
theorem relativeIntegralityGap_antitone_optLP {optIP optLP₁ optLP₂ : ℝ} (hPos : 0 < optIP)
    (hLe : optLP₁ ≤ optLP₂) :
    relativeIntegralityGap optIP optLP₂ ≤ relativeIntegralityGap optIP optLP₁ :=
  div_le_div_of_nonneg_right (by linarith) hPos.le

/-- For `0 < inc` and `lb ≤ inc`, the relative optimality gap is nonnegative. -/
theorem relativeOptimalityGap_nonneg {inc lb : ℝ} (hPos : 0 < inc) (hLe : lb ≤ inc) :
    0 ≤ relativeOptimalityGap inc lb :=
  div_nonneg (sub_nonneg.mpr hLe) hPos.le

/-- For `0 < inc`, `relativeOptimalityGap inc lb ≤ ε` iff `(1 - ε) * inc ≤ lb`. -/
theorem relativeOptimalityGap_le_iff {inc lb ε : ℝ} (hPos : 0 < inc) :
    relativeOptimalityGap inc lb ≤ ε ↔ (1 - ε) * inc ≤ lb := by
  rw [relativeOptimalityGap_apply, div_le_iff₀ hPos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `0 < inc`, `lb ≤ optIP`, and `relativeOptimalityGap inc lb ≤ ε`, we have
`(1 - ε) * inc ≤ optIP`. -/
theorem one_sub_mul_inc_le_of_relativeOptimalityGap_le {inc lb optIP ε : ℝ}
    (hPos : 0 < inc) (hLb : lb ≤ optIP) (hGap : relativeOptimalityGap inc lb ≤ ε) :
    (1 - ε) * inc ≤ optIP :=
  le_trans ((relativeOptimalityGap_le_iff hPos).mp hGap) hLb

/-- If `inc` is antitone and positive and `lb` is monotone and nonnegative over a preorder `α`,
then `k ↦ relativeOptimalityGap (inc k) (lb k)` is antitone. -/
theorem antitone_relativeOptimalityGap_of_antitone_monotone {α : Type*} [Preorder α]
    {inc lb : α → ℝ} (hIncAnti : Antitone inc) (hLbMono : Monotone lb)
    (hIncPos : ∀ k, 0 < inc k) (hLbNonneg : ∀ k, 0 ≤ lb k) :
    Antitone (fun k ↦ relativeOptimalityGap (inc k) (lb k)) := by
  intro j k hjk; dsimp only
  rw [relativeOptimalityGap_apply, relativeOptimalityGap_apply, sub_div, sub_div,
    div_self (hIncPos j).ne', div_self (hIncPos k).ne']
  have hDiv : lb j / inc j ≤ lb k / inc k := calc
    lb j / inc j ≤ lb j / inc k :=
      div_le_div_of_nonneg_left (hLbNonneg j) (hIncPos k) (hIncAnti hjk)
    _ ≤ lb k / inc k := div_le_div_of_nonneg_right (hLbMono hjk) (hIncPos k).le
  linarith

end IntegralityAndOptimalityGaps

/-! ### Big-$M$ versus indicator linearizations -/

section BigMVsIndicator

/-- Upper indicator constraint: `x = 1 → lhs ≤ rhs`. -/
@[expose] def IndUpper (lhs rhs x : ℝ) : Prop := x = 1 → lhs ≤ rhs

lemma indUpper_def (lhs rhs x : ℝ) : IndUpper lhs rhs x = (x = 1 → lhs ≤ rhs) := rfl

@[simp, grind =] lemma indUpper_iff {lhs rhs x : ℝ} :
    IndUpper lhs rhs x ↔ (x = 1 → lhs ≤ rhs) := Iff.rfl

/-- Lower indicator constraint: `x = 1 → rhs ≤ lhs`. -/
@[expose] def IndLower (lhs rhs x : ℝ) : Prop := x = 1 → rhs ≤ lhs

lemma indLower_def (lhs rhs x : ℝ) : IndLower lhs rhs x = (x = 1 → rhs ≤ lhs) := rfl

@[simp, grind =] lemma indLower_iff {lhs rhs x : ℝ} :
    IndLower lhs rhs x ↔ (x = 1 → rhs ≤ lhs) := Iff.rfl

/-- Big-$M$ upper linearization: `lhs - M * (1 - x) ≤ rhs`. -/
@[expose] def BigMUpper (lhs rhs M x : ℝ) : Prop := lhs - M * (1 - x) ≤ rhs

lemma bigMUpper_def (lhs rhs M x : ℝ) : BigMUpper lhs rhs M x = (lhs - M * (1 - x) ≤ rhs) := rfl

@[simp, grind =] lemma bigMUpper_iff {lhs rhs M x : ℝ} :
    BigMUpper lhs rhs M x ↔ lhs - M * (1 - x) ≤ rhs := Iff.rfl

/-- Big-$M$ lower linearization: `rhs ≤ lhs + M * (1 - x)`. -/
@[expose] def BigMLower (lhs rhs M x : ℝ) : Prop := rhs ≤ lhs + M * (1 - x)

lemma bigMLower_def (lhs rhs M x : ℝ) : BigMLower lhs rhs M x = (rhs ≤ lhs + M * (1 - x)) := rfl

@[simp, grind =] lemma bigMLower_iff {lhs rhs M x : ℝ} :
    BigMLower lhs rhs M x ↔ rhs ≤ lhs + M * (1 - x) := Iff.rfl

/-- Indicator-tightened upper domain on `[0, 1]`: `0 ≤ x ≤ 1` and `0 < x → lhs ≤ rhs`. -/
@[expose] def IsIndTightenedUpper (lhs rhs x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ (0 < x → lhs ≤ rhs)

lemma isIndTightenedUpper_def (lhs rhs x : ℝ) :
    IsIndTightenedUpper lhs rhs x = (0 ≤ x ∧ x ≤ 1 ∧ (0 < x → lhs ≤ rhs)) := rfl

@[simp, grind =] lemma isIndTightenedUpper_iff {lhs rhs x : ℝ} :
    IsIndTightenedUpper lhs rhs x ↔ 0 ≤ x ∧ x ≤ 1 ∧ (0 < x → lhs ≤ rhs) := Iff.rfl

/-- Indicator-tightened lower domain on `[0, 1]`: `0 ≤ x ≤ 1` and `0 < x → rhs ≤ lhs`. -/
@[expose] def IsIndTightenedLower (lhs rhs x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ (0 < x → rhs ≤ lhs)

lemma isIndTightenedLower_def (lhs rhs x : ℝ) :
    IsIndTightenedLower lhs rhs x = (0 ≤ x ∧ x ≤ 1 ∧ (0 < x → rhs ≤ lhs)) := rfl

@[simp, grind =] lemma isIndTightenedLower_iff {lhs rhs x : ℝ} :
    IsIndTightenedLower lhs rhs x ↔ 0 ≤ x ∧ x ≤ 1 ∧ (0 < x → rhs ≤ lhs) := Iff.rfl

private lemma indLower_iff_neg {lhs rhs x : ℝ} :
    IndLower lhs rhs x ↔ IndUpper (-lhs) (-rhs) x := by
  simp only [indLower_iff, indUpper_iff, neg_le_neg_iff]

private lemma bigMLower_iff_neg {lhs rhs M x : ℝ} :
    BigMLower lhs rhs M x ↔ BigMUpper (-lhs) (-rhs) M x := by
  simp only [bigMLower_iff, bigMUpper_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma isIndTightenedLower_iff_neg {lhs rhs x : ℝ} :
    IsIndTightenedLower lhs rhs x ↔ IsIndTightenedUpper (-lhs) (-rhs) x := by
  simp only [isIndTightenedLower_iff, isIndTightenedUpper_iff, neg_le_neg_iff]

/-- On binary `x ∈ {0, 1}`, `BigMUpper lhs rhs M x ↔ IndUpper lhs rhs x` if
`lhs - rhs ≤ M`. -/
theorem bigMUpper_iff_indUpper {lhs rhs M x : ℝ} (hx : IsBinary x) (hM : lhs - rhs ≤ M) :
    BigMUpper lhs rhs M x ↔ IndUpper lhs rhs x := by
  rcases hx with rfl | rfl
  · simp only [bigMUpper_iff, indUpper_iff]
    exact ⟨fun _ h ↦ by norm_num at h, fun _ ↦ by linarith⟩
  · simp only [bigMUpper_iff, indUpper_iff, sub_self, mul_zero, sub_zero, true_implies]

/-- On binary `x ∈ {0, 1}`, `BigMLower lhs rhs M x ↔ IndLower lhs rhs x` if
`rhs - lhs ≤ M`. -/
theorem bigMLower_iff_indLower {lhs rhs M x : ℝ} (hx : IsBinary x) (hM : rhs - lhs ≤ M) :
    BigMLower lhs rhs M x ↔ IndLower lhs rhs x := by
  rw [bigMLower_iff_neg, indLower_iff_neg]; exact bigMUpper_iff_indUpper hx (by linarith)

/-- Two-sided binary equivalence between Big-$M$ and indicator constraints. -/
theorem bigMLower_and_bigMUpper_iff {lhs low up MLow MUp x : ℝ} (hx : IsBinary x)
    (hLow : low - lhs ≤ MLow) (hUp : lhs - up ≤ MUp) :
    (BigMLower lhs low MLow x ∧ BigMUpper lhs up MUp x) ↔
      (x = 1 → low ≤ lhs ∧ lhs ≤ up) := by
  rw [bigMLower_iff_indLower hx hLow, bigMUpper_iff_indUpper hx hUp]
  exact ⟨fun ⟨hL, hU⟩ h1 ↦ ⟨hL h1, hU h1⟩,
    fun h ↦ ⟨fun h1 ↦ (h h1).1, fun h1 ↦ (h h1).2⟩⟩

/-- Spurious cutoff of `x = 0` by `BigMUpper` occurs iff `M < lhs - rhs`. -/
theorem not_bigMUpper_zero_iff {lhs rhs M : ℝ} : ¬ BigMUpper lhs rhs M 0 ↔ M < lhs - rhs := by
  simp only [bigMUpper_iff, sub_zero, mul_one, not_le]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Spurious cutoff of `x = 0` by `BigMLower` occurs iff `M < rhs - lhs`. -/
theorem not_bigMLower_zero_iff {lhs rhs M : ℝ} : ¬ BigMLower lhs rhs M 0 ↔ M < rhs - lhs := by
  rw [bigMLower_iff_neg, not_bigMUpper_zero_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Polyhedral inclusion: whenever `lhs - rhs ≤ M`, `IsIndTightenedUpper` implies `BigMUpper`. -/
theorem IsIndTightenedUpper.bigMUpper {lhs rhs M x : ℝ}
    (h : IsIndTightenedUpper lhs rhs x) (hM : lhs - rhs ≤ M) : BigMUpper lhs rhs M x := by
  rw [bigMUpper_iff]
  rcases eq_or_lt_of_le h.1 with hx0 | hxPos
  · rw [← hx0]; linarith
  · have hle : lhs ≤ rhs := h.2.2 hxPos
    have hEq : lhs - M * (1 - x) - rhs = x * (lhs - rhs) + (1 - x) * (lhs - M - rhs) := by ring
    have hT1 : x * (lhs - rhs) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.1 (by linarith)
    have hT2 : (1 - x) * (lhs - M - rhs) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2.1) (by linarith)
    linarith

/-- Polyhedral inclusion: whenever `rhs - lhs ≤ M`, `IsIndTightenedLower` implies `BigMLower`. -/
theorem IsIndTightenedLower.bigMLower {lhs rhs M x : ℝ}
    (h : IsIndTightenedLower lhs rhs x) (hM : rhs - lhs ≤ M) : BigMLower lhs rhs M x :=
  bigMLower_iff_neg.mpr ((isIndTightenedLower_iff_neg.mp h).bigMUpper (by linarith))

/-- Strict tightening on `(0, 1)`: when `rhs < lhs` and `lhs - rhs < M`, some `x ∈ (0, 1)`
satisfies `BigMUpper` while violating `IsIndTightenedUpper`. -/
theorem exists_mem_Ioo_bigMUpper_not_isIndTightenedUpper {lhs rhs M : ℝ}
    (hViol : rhs < lhs) (hStrict : lhs - rhs < M) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, BigMUpper lhs rhs M x ∧ ¬ IsIndTightenedUpper lhs rhs x := by
  have hM : 0 < M := by linarith
  have h2M : 0 < 2 * M := by linarith
  let x : ℝ := (M - (lhs - rhs)) / (2 * M)
  have hxPos : 0 < x := div_pos (by linarith) h2M
  refine ⟨x, ⟨hxPos, (div_lt_one h2M).mpr (by linarith)⟩, ?_,
    fun hT ↦ not_le_of_gt hViol (hT.2.2 hxPos)⟩
  rw [bigMUpper_iff]
  have hEq : M * (1 - x) = (M + (lhs - rhs)) / 2 := by dsimp [x]; field_simp [hM.ne']; ring
  linarith

/-- Strict tightening on `(0, 1)`: when `lhs < rhs` and `rhs - lhs < M`, some `x ∈ (0, 1)`
satisfies `BigMLower` while violating `IsIndTightenedLower`. -/
theorem exists_mem_Ioo_bigMLower_not_isIndTightenedLower {lhs rhs M : ℝ}
    (hViol : lhs < rhs) (hStrict : rhs - lhs < M) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, BigMLower lhs rhs M x ∧ ¬ IsIndTightenedLower lhs rhs x := by
  rcases exists_mem_Ioo_bigMUpper_not_isIndTightenedUpper (lhs := -lhs) (rhs := -rhs) (M := M)
      (by linarith) (by linarith) with ⟨x, hxIoo, hBigM, hNot⟩
  exact ⟨x, hxIoo, bigMLower_iff_neg.mpr hBigM,
    fun h ↦ hNot (isIndTightenedLower_iff_neg.mp h)⟩

end BigMVsIndicator

/-! ### Block-partition Relax-and-Fix -/

section BlockPartitionRelaxAndFix
namespace MixedBinaryProgram

section Explicit
variable {ι γ : Type*} {K : ℕ} (P : MixedBinaryProgram ι γ) (block : Fin K → Set ι)

/-- Stage-`k` Relax-and-Fix subproblem feasibility: `x ∈ [0, 1]^ι`, `P.Constraints x y`,
`x` agrees with `prev` on earlier blocks `j < k`, and `x` is binary on `block k`. -/
@[expose] def IsRelaxFixSubproblemFeasible (k : Fin K) (prev x : ι → ℝ) (y : γ) : Prop :=
  IsUnitIntervalVec x ∧ P.Constraints x y ∧
    (∀ j : Fin K, j < k → ∀ i ∈ block j, x i = prev i) ∧
    (∀ i ∈ block k, IsBinary (x i))

lemma isRelaxFixSubproblemFeasible_def (k : Fin K) (prev x : ι → ℝ) (y : γ) :
    P.IsRelaxFixSubproblemFeasible block k prev x y =
      (IsUnitIntervalVec x ∧ P.Constraints x y ∧
        (∀ j : Fin K, j < k → ∀ i ∈ block j, x i = prev i) ∧
        (∀ i ∈ block k, IsBinary (x i))) := rfl

@[simp, grind =] lemma isRelaxFixSubproblemFeasible_iff {k : Fin K} {prev x : ι → ℝ} {y : γ} :
    P.IsRelaxFixSubproblemFeasible block k prev x y ↔
      IsUnitIntervalVec x ∧ P.Constraints x y ∧
        (∀ j : Fin K, j < k → ∀ i ∈ block j, x i = prev i) ∧
        (∀ i ∈ block k, IsBinary (x i)) :=
  Iff.rfl

/-- Equivalent characterization fixing `x` to `prev` on `⋃ (j : Fin K) (_ : j < k), block j`. -/
theorem isRelaxFixSubproblemFeasible_iff_iUnion {k : Fin K} {prev x : ι → ℝ} {y : γ} :
    P.IsRelaxFixSubproblemFeasible block k prev x y ↔
      IsUnitIntervalVec x ∧ P.Constraints x y ∧
        (∀ i ∈ ⋃ (j : Fin K) (_ : j < k), block j, x i = prev i) ∧
        (∀ i ∈ block k, IsBinary (x i)) := by
  simp only [isRelaxFixSubproblemFeasible_iff, Set.mem_iUnion, forall_exists_index]
  exact and_congr_right' <| and_congr_right' <| and_congr_left'
    ⟨fun h i j hjk hi ↦ h j hjk i hi, fun h j hjk i hi ↦ h i j hjk hi⟩

/-- At stage `0`, the fixing clause is vacuous, so feasibility is independent of `prev`. -/
theorem isRelaxFixSubproblemFeasible_zero_iff (hK : 0 < K) (prev x : ι → ℝ) (y : γ) :
    P.IsRelaxFixSubproblemFeasible block ⟨0, hK⟩ prev x y ↔
      IsUnitIntervalVec x ∧ P.Constraints x y ∧
        ∀ i ∈ block ⟨0, hK⟩, IsBinary (x i) := by
  simp only [isRelaxFixSubproblemFeasible_iff]
  exact and_congr_right' <| and_congr_right'
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j.val), h⟩⟩

/-- Feasible set of the stage-`k` Relax-and-Fix subproblem around previous iterate `prev`. -/
@[expose] def relaxFixFeasibleSet (k : Fin K) (prev : ι → ℝ) : Set ((ι → ℝ) × γ) :=
  {p | P.IsRelaxFixSubproblemFeasible block k prev p.1 p.2}

lemma relaxFixFeasibleSet_def (k : Fin K) (prev : ι → ℝ) :
    P.relaxFixFeasibleSet block k prev =
      {p | P.IsRelaxFixSubproblemFeasible block k prev p.1 p.2} := rfl

@[simp, grind =] lemma mem_relaxFixFeasibleSet_iff {k : Fin K} {prev : ι → ℝ}
    {p : (ι → ℝ) × γ} : p ∈ P.relaxFixFeasibleSet block k prev ↔
      P.IsRelaxFixSubproblemFeasible block k prev p.1 p.2 := Iff.rfl

/-- Every Relax-and-Fix subproblem feasible set is contained in `P.lpRelaxFeasibleSet`. -/
theorem relaxFixFeasibleSet_subset_lpRelaxFeasibleSet (k : Fin K) (prev : ι → ℝ) :
    P.relaxFixFeasibleSet block k prev ⊆ P.lpRelaxFeasibleSet := fun _ h ↦ ⟨h.1, h.2.1⟩

/-- Every MIP-feasible point is feasible in the initial (`k = 0`) Relax-and-Fix subproblem. -/
theorem isRelaxFixSubproblemFeasible_zero_of_isMIPFeasible (hK : 0 < K) (prev : ι → ℝ)
    {x : ι → ℝ} {y : γ} (hMIP : P.IsMIPFeasible x y) :
    P.IsRelaxFixSubproblemFeasible block ⟨0, hK⟩ prev x y :=
  (P.isRelaxFixSubproblemFeasible_zero_iff block hK prev x y).mpr
    ⟨hMIP.1.isUnitIntervalVec, hMIP.2, fun i _ ↦ hMIP.1 i⟩

/-- Initial lower-bound sandwich (left): LP optimum `≤` any stage-`0` Relax-and-Fix objective. -/
theorem lpRelax_obj_le_relaxFix_zero_obj (hK : 0 < K) (prev : ι → ℝ)
    {xLP xRF : ι → ℝ} {yLP yRF : γ}
    (hMinLP : IsMinOn (fun p ↦ P.obj p.1 p.2) P.lpRelaxFeasibleSet (xLP, yLP))
    (hRF : P.IsRelaxFixSubproblemFeasible block ⟨0, hK⟩ prev xRF yRF) :
    P.obj xLP yLP ≤ P.obj xRF yRF := isMinOn_iff.mp hMinLP (xRF, yRF) ⟨hRF.1, hRF.2.1⟩

/-- Initial lower-bound sandwich (right): stage-`0` Relax-and-Fix optimum `≤` any MIP
objective. -/
theorem relaxFix_zero_obj_le_mip_obj (hK : 0 < K) (prev : ι → ℝ)
    {xRF xIP : ι → ℝ} {yRF yIP : γ}
    (hMinRF : IsMinOn (fun p ↦ P.obj p.1 p.2)
      (P.relaxFixFeasibleSet block ⟨0, hK⟩ prev) (xRF, yRF))
    (hMIP : P.IsMIPFeasible xIP yIP) : P.obj xRF yRF ≤ P.obj xIP yIP :=
  isMinOn_iff.mp hMinRF (xIP, yIP)
    (P.isRelaxFixSubproblemFeasible_zero_of_isMIPFeasible block hK prev hMIP)

/-- A `K`-stage Relax-and-Fix trajectory over `block : Fin K → Set ι`. -/
@[expose] def IsRelaxFixTrajectory (xs : Fin K → ι → ℝ) (ys : Fin K → γ) : Prop :=
  (∀ k : Fin K, k.val = 0 →
    IsUnitIntervalVec (xs k) ∧ P.Constraints (xs k) (ys k) ∧
      ∀ i ∈ block k, IsBinary (xs k i)) ∧
  (∀ j k : Fin K, j.val + 1 = k.val →
    P.IsRelaxFixSubproblemFeasible block k (xs j) (xs k) (ys k))

lemma isRelaxFixTrajectory_def (xs : Fin K → ι → ℝ) (ys : Fin K → γ) :
    P.IsRelaxFixTrajectory block xs ys =
      ((∀ k : Fin K, k.val = 0 → IsUnitIntervalVec (xs k) ∧ P.Constraints (xs k) (ys k) ∧
          ∀ i ∈ block k, IsBinary (xs k i)) ∧
        (∀ j k : Fin K, j.val + 1 = k.val →
          P.IsRelaxFixSubproblemFeasible block k (xs j) (xs k) (ys k))) := rfl

@[simp, grind =] lemma isRelaxFixTrajectory_iff {xs : Fin K → ι → ℝ} {ys : Fin K → γ} :
    P.IsRelaxFixTrajectory block xs ys ↔
      (∀ k : Fin K, k.val = 0 → IsUnitIntervalVec (xs k) ∧ P.Constraints (xs k) (ys k) ∧
        ∀ i ∈ block k, IsBinary (xs k i)) ∧
      (∀ j k : Fin K, j.val + 1 = k.val →
        P.IsRelaxFixSubproblemFeasible block k (xs j) (xs k) (ys k)) := Iff.rfl

end Explicit

section Trajectory
variable {ι γ : Type*} {K : ℕ} {P : MixedBinaryProgram ι γ} {block : Fin K → Set ι}
  {xs : Fin K → ι → ℝ} {ys : Fin K → γ}
/-- Every stage of a Relax-and-Fix trajectory is LP-relaxation feasible. -/
theorem IsRelaxFixTrajectory.isLPRelaxFeasible (h : P.IsRelaxFixTrajectory block xs ys)
    (k : Fin K) : P.IsLPRelaxFeasible (xs k) (ys k) := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkPos
  · exact ⟨(h.1 k hk0).1, (h.1 k hk0).2.1⟩
  · have hs := h.2 ⟨k.val - 1, by omega⟩ k (by dsimp; omega); exact ⟨hs.1, hs.2.1⟩

/-- Every coordinate in `block k` is binary at stage `k` of a Relax-and-Fix trajectory. -/
theorem IsRelaxFixTrajectory.isBinary_on_block (h : P.IsRelaxFixTrajectory block xs ys)
    (k : Fin K) {i : ι} (hi : i ∈ block k) : IsBinary (xs k i) := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkPos
  · exact (h.1 k hk0).2.2 i hi
  · exact (h.2 ⟨k.val - 1, by omega⟩ k (by dsimp; omega)).2.2.2 i hi

/-- Agreement invariance: if `m ≤ j ≤ k` and `i ∈ block m`, then `xs k i = xs j i`. -/
theorem IsRelaxFixTrajectory.eq_of_le (h : P.IsRelaxFixTrajectory block xs ys)
    {m j k : Fin K} (hmj : m ≤ j) (hjk : j ≤ k) {i : ι} (hi : i ∈ block m) :
    xs k i = xs j i := by
  have aux : ∀ d : ℕ, ∀ r : Fin K, r.val = j.val + d → xs r i = xs j i := by
    intro d; induction d with
    | zero => intro r hr; rw [Fin.ext (by omega : r.val = j.val)]
    | succ d ih =>
      intro r hr
      let prev : Fin K := ⟨j.val + d, by omega⟩
      have hmp : m < r := Fin.lt_def.mpr (by have := Fin.le_def.mp hmj; omega)
      rw [(h.2 prev r (by dsimp [prev]; omega)).2.2.1 m hmp i hi, ih prev rfl]
  exact aux (k.val - j.val) k (by have := Fin.le_def.mp hjk; omega)

/-- Inductive binary invariance: at stage `k`, every coordinate in `block j` (`j ≤ k`) is
binary. -/
theorem IsRelaxFixTrajectory.isBinary_on_le (h : P.IsRelaxFixTrajectory block xs ys)
    {j k : Fin K} (hjk : j ≤ k) {i : ι} (hi : i ∈ block j) : IsBinary (xs k i) := by
  rw [h.eq_of_le le_rfl hjk hi]; exact h.isBinary_on_block j hi

/-- Indexed-union form of inductive binary invariance across `⋃ j ≤ k, block j`. -/
theorem IsRelaxFixTrajectory.isBinary_on_iUnion_le (h : P.IsRelaxFixTrajectory block xs ys)
    (k : Fin K) {i : ι} (hi : i ∈ ⋃ (j : Fin K) (_ : j ≤ k), block j) :
    IsBinary (xs k i) := by
  simp only [Set.mem_iUnion] at hi; rcases hi with ⟨j, hjk, hij⟩; exact h.isBinary_on_le hjk hij

/-- Terminal MIP feasibility: when `0 < K` and `⋃ k, block k = Set.univ`, the final stage
`⟨K - 1, _⟩` of any Relax-and-Fix trajectory is fully MIP-feasible for `P`. -/
theorem IsRelaxFixTrajectory.isMIPFeasible_last (h : P.IsRelaxFixTrajectory block xs ys)
    (hK : 0 < K) (hCover : (⋃ k : Fin K, block k) = Set.univ) :
    P.IsMIPFeasible (xs ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
      (ys ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) := by
  let last : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  refine ⟨fun i ↦ ?_, (h.isLPRelaxFeasible last).2⟩
  have hiMem : i ∈ ⋃ k : Fin K, block k := by rw [hCover]; trivial
  rcases Set.mem_iUnion.mp hiMem with ⟨j, hij⟩
  exact h.isBinary_on_le (Fin.le_def.mpr (by dsimp [last]; omega)) hij

end Trajectory
end MixedBinaryProgram
end BlockPartitionRelaxAndFix

/-! ### Window-neighborhood Fix-and-Optimize -/

section WindowFixAndOptimize
namespace MixedBinaryProgram

section Explicit
variable {ι γ : Type*} (P : MixedBinaryProgram ι γ)

/-- Fix-and-Optimize subproblem feasibility over `window ⊆ ι` around incumbent `incX`. -/
@[expose] def IsFixOptimizeSubproblemFeasible (window : Set ι) (incX x : ι → ℝ)
    (y : γ) : Prop :=
  P.IsMIPFeasible x y ∧ ∀ i : ι, i ∉ window → x i = incX i

lemma isFixOptimizeSubproblemFeasible_def (window : Set ι) (incX x : ι → ℝ) (y : γ) :
    P.IsFixOptimizeSubproblemFeasible window incX x y =
      (P.IsMIPFeasible x y ∧ ∀ i : ι, i ∉ window → x i = incX i) := rfl

@[simp, grind =] lemma isFixOptimizeSubproblemFeasible_iff {window : Set ι}
    {incX x : ι → ℝ} {y : γ} : P.IsFixOptimizeSubproblemFeasible window incX x y ↔
      P.IsMIPFeasible x y ∧ ∀ i : ι, i ∉ window → x i = incX i := Iff.rfl

/-- Feasible set of the Fix-and-Optimize subproblem over `window` around incumbent `incX`. -/
@[expose] def fixOptimizeFeasibleSet (window : Set ι) (incX : ι → ℝ) :
    Set ((ι → ℝ) × γ) :=
  {p | P.IsFixOptimizeSubproblemFeasible window incX p.1 p.2}

lemma fixOptimizeFeasibleSet_def (window : Set ι) (incX : ι → ℝ) :
    P.fixOptimizeFeasibleSet window incX =
      {p | P.IsFixOptimizeSubproblemFeasible window incX p.1 p.2} := rfl

@[simp, grind =] lemma mem_fixOptimizeFeasibleSet_iff {window : Set ι} {incX : ι → ℝ}
    {p : (ι → ℝ) × γ} : p ∈ P.fixOptimizeFeasibleSet window incX ↔
      P.IsFixOptimizeSubproblemFeasible window incX p.1 p.2 := Iff.rfl

/-- Every Fix-and-Optimize subproblem feasible set is contained in `P.mipFeasibleSet`. -/
theorem fixOptimizeFeasibleSet_subset_mipFeasibleSet (window : Set ι) (incX : ι → ℝ) :
    P.fixOptimizeFeasibleSet window incX ⊆ P.mipFeasibleSet := fun _ h ↦ h.1

/-- Enlarging the free window monotonically enlarges `fixOptimizeFeasibleSet`. -/
theorem fixOptimizeFeasibleSet_mono {w₁ w₂ : Set ι} (hSub : w₁ ⊆ w₂)
    (incX : ι → ℝ) :
    P.fixOptimizeFeasibleSet w₁ incX ⊆ P.fixOptimizeFeasibleSet w₂ incX :=
  fun _ h ↦ ⟨h.1, fun i hi ↦ h.2 i fun h1 ↦ hi (hSub h1)⟩

/-- A single improving Fix-and-Optimize step from `(incX, incY)` to `(x, y)` over `window`. -/
@[expose] def IsFixOptimizeStep (window : Set ι) (incX : ι → ℝ) (incY : γ) (x : ι → ℝ)
    (y : γ) : Prop :=
  P.IsFixOptimizeSubproblemFeasible window incX x y ∧ P.obj x y ≤ P.obj incX incY

lemma isFixOptimizeStep_def (window : Set ι) (incX : ι → ℝ) (incY : γ) (x : ι → ℝ)
    (y : γ) :
    P.IsFixOptimizeStep window incX incY x y =
      (P.IsFixOptimizeSubproblemFeasible window incX x y ∧ P.obj x y ≤ P.obj incX incY) := rfl

@[simp, grind =] lemma isFixOptimizeStep_iff {window : Set ι} {incX : ι → ℝ} {incY : γ}
    {x : ι → ℝ} {y : γ} : P.IsFixOptimizeStep window incX incY x y ↔
      P.IsFixOptimizeSubproblemFeasible window incX x y ∧ P.obj x y ≤ P.obj incX incY := Iff.rfl

/-- An `S`-step Fix-and-Optimize trajectory over `windows : Fin S → Set ι`. -/
@[expose] def IsFixOptimizeTrajectory {S : ℕ} (windows : Fin S → Set ι)
    (xs : Fin (S + 1) → ι → ℝ) (ys : Fin (S + 1) → γ) : Prop :=
  P.IsMIPFeasible (xs 0) (ys 0) ∧ ∀ s : Fin S, P.IsFixOptimizeStep (windows s)
    (xs s.castSucc) (ys s.castSucc) (xs s.succ) (ys s.succ)

lemma isFixOptimizeTrajectory_def {S : ℕ} (windows : Fin S → Set ι)
    (xs : Fin (S + 1) → ι → ℝ) (ys : Fin (S + 1) → γ) :
    P.IsFixOptimizeTrajectory windows xs ys = (P.IsMIPFeasible (xs 0) (ys 0) ∧
      ∀ s : Fin S, P.IsFixOptimizeStep (windows s)
        (xs s.castSucc) (ys s.castSucc) (xs s.succ) (ys s.succ)) := rfl

@[simp, grind =] lemma isFixOptimizeTrajectory_iff {S : ℕ} {windows : Fin S → Set ι}
    {xs : Fin (S + 1) → ι → ℝ} {ys : Fin (S + 1) → γ} :
    P.IsFixOptimizeTrajectory windows xs ys ↔ P.IsMIPFeasible (xs 0) (ys 0) ∧
      ∀ s : Fin S, P.IsFixOptimizeStep (windows s)
        (xs s.castSucc) (ys s.castSucc) (xs s.succ) (ys s.succ) := Iff.rfl

end Explicit

section Implicit
variable {ι γ : Type*} {P : MixedBinaryProgram ι γ}

/-- Any MIP-feasible incumbent belongs to its own Fix-and-Optimize feasible set. -/
theorem IsMIPFeasible.mem_fixOptimizeFeasibleSet_self {x : ι → ℝ} {y : γ}
    (h : P.IsMIPFeasible x y) (window : Set ι) : (x, y) ∈ P.fixOptimizeFeasibleSet window x :=
  ⟨h, fun _ _ ↦ rfl⟩

/-- The Fix-and-Optimize subproblem around any MIP-feasible incumbent is nonempty. -/
theorem fixOptimizeFeasibleSet_nonempty (window : Set ι) {incX : ι → ℝ} {incY : γ}
    (h : P.IsMIPFeasible incX incY) : (P.fixOptimizeFeasibleSet window incX).Nonempty :=
  ⟨(incX, incY), h.mem_fixOptimizeFeasibleSet_self window⟩

/-- Any minimizer over `fixOptimizeFeasibleSet` improves or matches the incumbent objective. -/
theorem obj_le_of_isMinOn_fixOptimize {window : Set ι} {incX x : ι → ℝ} {incY y : γ}
    (hInc : P.IsMIPFeasible incX incY)
    (hMin : IsMinOn (fun p ↦ P.obj p.1 p.2) (P.fixOptimizeFeasibleSet window incX) (x, y)) :
    P.obj x y ≤ P.obj incX incY :=
  isMinOn_iff.mp hMin (incX, incY) (hInc.mem_fixOptimizeFeasibleSet_self window)

section FOTrajectory
variable {S : ℕ} {windows : Fin S → Set ι} {xs : Fin (S + 1) → ι → ℝ}
  {ys : Fin (S + 1) → γ}

/-- Every iterate along a Fix-and-Optimize trajectory is MIP-feasible. -/
theorem isMIPFeasible_of_isFixOptimizeTrajectory (h : P.IsFixOptimizeTrajectory windows xs ys)
    (s : Fin (S + 1)) : P.IsMIPFeasible (xs s) (ys s) :=
  Fin.cases h.1 (fun t ↦ (h.2 t).1.1) s

/-- The objective sequence along a Fix-and-Optimize trajectory is antitone. -/
theorem antitone_obj_of_isFixOptimizeTrajectory (h : P.IsFixOptimizeTrajectory windows xs ys) :
    Antitone (fun s : Fin (S + 1) ↦ P.obj (xs s) (ys s)) := by
  intro a b hab
  have aux : ∀ d : ℕ, ∀ r : Fin (S + 1), r.val = a.val + d →
      P.obj (xs r) (ys r) ≤ P.obj (xs a) (ys a) := by
    intro d; induction d with
    | zero => intro r hr; rw [Fin.ext (by omega : r.val = a.val)]
    | succ d ih =>
      intro r hr
      let t : Fin S := ⟨a.val + d, by omega⟩
      have hrt : r = t.succ := Fin.ext (by simp [t]; omega)
      rw [hrt]; exact le_trans (h.2 t).2 (ih t.castSucc (by dsimp [t]))
  exact aux (b.val - a.val) b (by have := Fin.le_def.mp hab; omega)

/-- The terminal Fix-and-Optimize iterate has objective at most the initial iterate. -/
theorem obj_last_le_obj_zero (h : P.IsFixOptimizeTrajectory windows xs ys) :
    P.obj (xs (Fin.last S)) (ys (Fin.last S)) ≤ P.obj (xs 0) (ys 0) :=
  antitone_obj_of_isFixOptimizeTrajectory h (Fin.zero_le (Fin.last S))

end FOTrajectory

/-- Combined Relax-and-Fix followed by Fix-and-Optimize soundness. -/
theorem relaxFix_then_fixOptimize {K S : ℕ} {block : Fin K → Set ι}
    {xRF : Fin K → ι → ℝ} {yRF : Fin K → γ} {windows : Fin S → Set ι}
    {xFO : Fin (S + 1) → ι → ℝ} {yFO : Fin (S + 1) → γ}
    (hK : 0 < K) (hCover : (⋃ k : Fin K, block k) = Set.univ)
    (hRF : P.IsRelaxFixTrajectory block xRF yRF)
    (hx0 : xFO 0 = xRF ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
    (hy0 : yFO 0 = yRF ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
    (hSteps : ∀ s : Fin S, P.IsFixOptimizeStep (windows s)
      (xFO s.castSucc) (yFO s.castSucc) (xFO s.succ) (yFO s.succ)) :
    P.IsFixOptimizeTrajectory windows xFO yFO ∧
      ∀ s : Fin (S + 1), P.IsMIPFeasible (xFO s) (yFO s) ∧
        P.obj (xFO s) (yFO s) ≤
          P.obj (xRF ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
            (yRF ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) := by
  have hInit : P.IsMIPFeasible (xFO 0) (yFO 0) := by
    rw [hx0, hy0]; exact hRF.isMIPFeasible_last hK hCover
  have hTraj : P.IsFixOptimizeTrajectory windows xFO yFO := ⟨hInit, hSteps⟩
  refine ⟨hTraj, fun s ↦ ⟨isMIPFeasible_of_isFixOptimizeTrajectory hTraj s, ?_⟩⟩
  have hLe := antitone_obj_of_isFixOptimizeTrajectory hTraj (Fin.zero_le s)
  dsimp only at hLe; rwa [hx0, hy0] at hLe

end Implicit
end MixedBinaryProgram
end WindowFixAndOptimize

/-! ### Interchangeable-orbit permutation symmetry breaking -/

section OrbitSymmetryBreaking

variable {ι κ α : Type*}

/-- A permutation `π : Equiv.Perm ι` preserves `cls : ι → κ` if
`∀ i, cls (π i) = cls i`. -/
@[expose] def IsClassPreservingPerm (cls : ι → κ) (π : Equiv.Perm ι) : Prop :=
  ∀ i : ι, cls (π i) = cls i

lemma isClassPreservingPerm_def (cls : ι → κ) (π : Equiv.Perm ι) :
    IsClassPreservingPerm cls π = (∀ i : ι, cls (π i) = cls i) := rfl

@[simp, grind =] lemma isClassPreservingPerm_iff {cls : ι → κ} {π : Equiv.Perm ι} :
    IsClassPreservingPerm cls π ↔ ∀ i : ι, cls (π i) = cls i := Iff.rfl

/-- The identity permutation `Equiv.refl ι` preserves every class map. -/
theorem isClassPreservingPerm_refl (cls : ι → κ) :
    IsClassPreservingPerm cls (Equiv.refl ι) := fun _ ↦ rfl

/-- The identity element `1 : Equiv.Perm ι` preserves every class map. -/
theorem isClassPreservingPerm_one (cls : ι → κ) :
    IsClassPreservingPerm cls (1 : Equiv.Perm ι) := fun _ ↦ rfl

/-- The inverse of a class-preserving permutation is class-preserving. -/
theorem IsClassPreservingPerm.symm {cls : ι → κ} {π : Equiv.Perm ι}
    (h : IsClassPreservingPerm cls π) : IsClassPreservingPerm cls π.symm :=
  fun i ↦ by simpa using (h (π.symm i)).symm

/-- Composition via `Equiv.trans` of class-preserving permutations is class-preserving. -/
theorem IsClassPreservingPerm.trans {cls : ι → κ} {π₁ π₂ : Equiv.Perm ι}
    (h₁ : IsClassPreservingPerm cls π₁) (h₂ : IsClassPreservingPerm cls π₂) :
    IsClassPreservingPerm cls (π₁.trans π₂) :=
  fun i ↦ by simpa [Equiv.trans_apply] using (h₂ (π₁ i)).trans (h₁ i)

/-- Group multiplication of class-preserving permutations is class-preserving. -/
theorem IsClassPreservingPerm.mul {cls : ι → κ} {π₁ π₂ : Equiv.Perm ι}
    (h₁ : IsClassPreservingPerm cls π₁) (h₂ : IsClassPreservingPerm cls π₂) :
    IsClassPreservingPerm cls (π₁ * π₂) :=
  fun i ↦ by simpa [Equiv.Perm.mul_apply] using (h₁ (π₂ i)).trans (h₂ i)

/-- `Equiv.swap a b` preserves `cls` if and only if `cls a = cls b`. -/
theorem isClassPreservingPerm_swap_iff [DecidableEq ι] {cls : ι → κ} {a b : ι} :
    IsClassPreservingPerm cls (Equiv.swap a b) ↔ cls a = cls b := by
  refine ⟨fun h ↦ by simpa [Equiv.swap_apply_left] using (h a).symm, fun hab i ↦ ?_⟩
  by_cases hia : i = a
  · subst hia; simpa [Equiv.swap_apply_left] using hab.symm
  · by_cases hib : i = b
    · subst hib; simpa [Equiv.swap_apply_right] using hab
    · simp [Equiv.swap_apply_of_ne_of_ne hia hib]

/-- Swapping two elements in the same class preserves `cls`. -/
theorem isClassPreservingPerm_swap [DecidableEq ι] {cls : ι → κ} {a b : ι}
    (hab : cls a = cls b) : IsClassPreservingPerm cls (Equiv.swap a b) :=
  isClassPreservingPerm_swap_iff.mpr hab

/-- Symmetry-breaking predicate: within each class of `cls`, `score : ι → ℝ` is
non-increasing. -/
@[expose] def IsSymmetryBroken [Preorder ι] (cls : ι → κ) (score : ι → ℝ) : Prop :=
  ∀ i j : ι, cls i = cls j → i ≤ j → score j ≤ score i

lemma isSymmetryBroken_def [Preorder ι] (cls : ι → κ) (score : ι → ℝ) :
    IsSymmetryBroken cls score =
      (∀ i j : ι, cls i = cls j → i ≤ j → score j ≤ score i) := rfl

@[simp, grind =] lemma isSymmetryBroken_iff [Preorder ι] {cls : ι → κ} {score : ι → ℝ} :
    IsSymmetryBroken cls score ↔
      ∀ i j : ι, cls i = cls j → i ≤ j → score j ≤ score i := Iff.rfl

/-- Feasibility and objective invariance under all class-preserving permutations `π` of `ι`. -/
@[expose] def IsClassPermInvariant (cls : ι → κ) (Feas : (ι → α) → Prop)
    (obj : (ι → α) → ℝ) : Prop :=
  ∀ (u : ι → α) (π : Equiv.Perm ι), IsClassPreservingPerm cls π →
    (Feas (u ∘ π) ↔ Feas u) ∧ obj (u ∘ π) = obj u

lemma isClassPermInvariant_def (cls : ι → κ) (Feas : (ι → α) → Prop)
    (obj : (ι → α) → ℝ) :
    IsClassPermInvariant cls Feas obj =
      (∀ (u : ι → α) (π : Equiv.Perm ι), IsClassPreservingPerm cls π →
        (Feas (u ∘ π) ↔ Feas u) ∧ obj (u ∘ π) = obj u) := rfl

@[simp, grind =] lemma isClassPermInvariant_iff {cls : ι → κ} {Feas : (ι → α) → Prop}
    {obj : (ι → α) → ℝ} : IsClassPermInvariant cls Feas obj ↔
      ∀ (u : ι → α) (π : Equiv.Perm ι), IsClassPreservingPerm cls π →
        (Feas (u ∘ π) ↔ Feas u) ∧ obj (u ∘ π) = obj u := Iff.rfl

private noncomputable def classInversions [Fintype ι] [LinearOrder ι]
    (cls : ι → κ) (score : ι → ℝ) : Finset (ι × ι) :=
  @Finset.filter (ι × ι) (fun p ↦ cls p.1 = cls p.2 ∧ p.1 < p.2 ∧ score p.1 < score p.2)
    (Classical.decPred _) Finset.univ

private def swapInvMap [LinearOrder ι] (a b : ι) (p : ι × ι) : ι × ι :=
  if p.1 < a then (p.1, Equiv.swap a b p.2)
  else if b < p.2 then (Equiv.swap a b p.1, p.2) else p

private lemma swapInvMap_involutive [LinearOrder ι] {a b : ι} (hab : a < b) :
    Function.Involutive (swapInvMap a b) := by
  intro ⟨u, v⟩; unfold swapInvMap
  by_cases hua : u < a
  · simp [hua]
  · by_cases hbv : b < v
    · have hNot : ¬ Equiv.swap a b u < a := by
        by_cases ha : u = a
        · subst ha; simp [Equiv.swap_apply_left, not_lt_of_gt hab]
        · by_cases hb : u = b
          · subst hb; simp [Equiv.swap_apply_right]
          · simp [Equiv.swap_apply_of_ne_of_ne ha hb, hua]
      simp [hua, hbv, hNot]
    · simp [hua, hbv]

private lemma swap_lt_left [LinearOrder ι] {a b u v : ι} (hab : a < b) (hua : u < a)
    (huv : u < v) : u < Equiv.swap a b v := by
  by_cases hva : v = a
  · subst hva; simpa [Equiv.swap_apply_left] using lt_trans hua hab
  · by_cases hvb : v = b
    · subst hvb; simpa [Equiv.swap_apply_right] using hua
    · simpa [Equiv.swap_apply_of_ne_of_ne hva hvb] using huv

private lemma swap_lt_right [LinearOrder ι] {a b u v : ι} (hab : a < b) (hbv : b < v)
    (huv : u < v) : Equiv.swap a b u < v := by
  by_cases hua : u = a
  · subst hua; simpa [Equiv.swap_apply_left] using hbv
  · by_cases hub : u = b
    · subst hub; simpa [Equiv.swap_apply_right] using lt_trans hab hbv
    · simpa [Equiv.swap_apply_of_ne_of_ne hua hub] using huv

private lemma card_classInversions_swap_lt [Fintype ι] [LinearOrder ι]
    (cls : ι → κ) (score : ι → ℝ) {a b : ι}
    (hCls : cls a = cls b) (hab : a < b) (hSc : score a < score b) :
    (classInversions cls (score ∘ Equiv.swap a b)).card < (classInversions cls score).card := by
  classical
  have hMemAB : (a, b) ∈ classInversions cls score := by simp [classInversions, hCls, hab, hSc]
  have hPres := isClassPreservingPerm_swap hCls
  have hMaps : ∀ p ∈ classInversions cls (score ∘ Equiv.swap a b),
      swapInvMap a b p ∈ (classInversions cls score).erase (a, b) := by
    intro ⟨u, v⟩ hp
    simp only [classInversions, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] at hp
    rcases hp with ⟨huvCls, huvLt, huvSc⟩
    rw [Finset.mem_erase]; simp only [classInversions, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold swapInvMap
    by_cases hua : u < a
    · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hua) (ne_of_lt (lt_trans hua hab))] at huvSc
      simp only [hua, ↓reduceIte, ne_eq, Prod.mk.injEq, not_and]
      exact ⟨fun h _ ↦ ne_of_lt hua h, huvCls.trans (hPres v).symm,
        swap_lt_left hab hua huvLt, huvSc⟩
    · by_cases hbv : b < v
      · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hbv)) (ne_of_gt hbv)] at huvSc
        simp only [hua, ↓reduceIte, hbv, ne_eq, Prod.mk.injEq, not_and]
        exact ⟨fun _ h ↦ ne_of_gt hbv h, (hPres u).trans huvCls,
          swap_lt_right hab hbv huvLt, huvSc⟩
      · simp only [hua, ↓reduceIte, hbv, ne_eq, Prod.mk.injEq, not_and]
        rcases eq_or_lt_of_le (le_of_not_gt hua) with huEq | hauLt
        · rcases eq_or_lt_of_le (le_of_not_gt hbv) with hvEq | hvbLt
          · rw [← huEq, hvEq, Equiv.swap_apply_left, Equiv.swap_apply_right] at huvSc
            exact absurd huvSc (not_lt_of_gt hSc)
          · rw [← huEq, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
              (ne_of_gt (huEq ▸ huvLt)) (ne_of_lt hvbLt)] at huvSc
            exact ⟨fun _ h ↦ ne_of_lt hvbLt h, huvCls, huvLt, huEq ▸ lt_trans hSc huvSc⟩
        · rcases eq_or_lt_of_le (le_of_not_gt hbv) with hvEq | hvbLt
          · rw [hvEq, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hauLt) (ne_of_lt (hvEq ▸ huvLt)),
              Equiv.swap_apply_right] at huvSc
            exact ⟨fun h _ ↦ ne_of_gt hauLt h, huvCls, huvLt, hvEq ▸ lt_trans huvSc hSc⟩
          · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hauLt) (ne_of_lt (lt_trans huvLt hvbLt)),
              Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hauLt huvLt))
                (ne_of_lt hvbLt)] at huvSc
            exact ⟨fun h _ ↦ ne_of_gt hauLt h, huvCls, huvLt, huvSc⟩
  exact lt_of_le_of_lt (Finset.card_le_card_of_injOn (swapInvMap a b) hMaps
    (swapInvMap_involutive hab).injective.injOn) (Finset.card_lt_card (Finset.erase_ssubset hMemAB))

/-- Finite-orbit sorting theorem: on a finite linearly ordered index type `ι`, any real score
`score : ι → ℝ` can be permuted within classes of `cls : ι → κ` into a symmetry-broken
vector. -/
theorem exists_classPreservingPerm_isSymmetryBroken [Finite ι] [LinearOrder ι]
    (cls : ι → κ) (score : ι → ℝ) :
    ∃ π : Equiv.Perm ι, IsClassPreservingPerm cls π ∧
      IsSymmetryBroken cls (score ∘ π) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  have aux : ∀ n : ℕ, ∀ f : ι → ℝ, (classInversions cls f).card = n →
      ∃ π : Equiv.Perm ι, IsClassPreservingPerm cls π ∧ IsSymmetryBroken cls (f ∘ π) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f hCard
      by_cases hSB : IsSymmetryBroken cls f
      · exact ⟨Equiv.refl ι, isClassPreservingPerm_refl cls, hSB⟩
      · simp only [isSymmetryBroken_iff] at hSB; push Not at hSB
        rcases hSB with ⟨a, b, hCls, habLe, hSc⟩
        have hab : a < b := lt_of_le_of_ne habLe fun h ↦ by subst h; exact lt_irrefl _ hSc
        have hLt := card_classInversions_swap_lt cls f hCls hab hSc
        rw [hCard] at hLt
        rcases ih (classInversions cls (f ∘ Equiv.swap a b)).card hLt
            (f ∘ Equiv.swap a b) rfl with ⟨π', hπ', hSort⟩
        exact ⟨π'.trans (Equiv.swap a b), hπ'.trans (isClassPreservingPerm_swap hCls),
          by simpa [Function.comp_def, Equiv.trans_apply] using hSort⟩
  exact aux (classInversions cls score).card score rfl

/-- Orbit symmetry-breaking reduction: under `IsClassPermInvariant cls Feas obj`, every
feasible `u : ι → α` can be permuted within classes to a feasible, symmetry-broken `u ∘ π`
with identical objective value. -/
theorem exists_symmetryBroken_of_isClassPermInvariant [Finite ι] [LinearOrder ι]
    {cls : ι → κ} {Feas : (ι → α) → Prop} {obj : (ι → α) → ℝ}
    (hInv : IsClassPermInvariant cls Feas obj) (scoreOf : α → ℝ)
    {u : ι → α} (hu : Feas u) :
    ∃ π : Equiv.Perm ι, IsClassPreservingPerm cls π ∧ Feas (u ∘ π) ∧
      obj (u ∘ π) = obj u ∧ IsSymmetryBroken cls (scoreOf ∘ (u ∘ π)) := by
  rcases exists_classPreservingPerm_isSymmetryBroken cls (scoreOf ∘ u) with ⟨π, hπ, hSB⟩
  have hP := hInv u π hπ; exact ⟨π, hπ, hP.1.mpr hu, hP.2, hSB⟩

/-- Optimality preservation under orbit symmetry breaking: if `u` minimizes `obj` over
`{v | Feas v}`, then some class-preserving `u ∘ π` is feasible, symmetry-broken, achieves
`obj (u ∘ π) = obj u`, and minimizes `obj` over both `{v | Feas v}` and the symmetry-broken
feasible set `{v | Feas v ∧ IsSymmetryBroken cls (scoreOf ∘ v)}`. -/
theorem isMinOn_symmetryBroken_of_isMinOn [Finite ι] [LinearOrder ι]
    {cls : ι → κ} {Feas : (ι → α) → Prop} {obj : (ι → α) → ℝ}
    (hInv : IsClassPermInvariant cls Feas obj) (scoreOf : α → ℝ) {u : ι → α}
    (hu : Feas u) (hMin : IsMinOn obj {v | Feas v} u) :
    ∃ π : Equiv.Perm ι, IsClassPreservingPerm cls π ∧ Feas (u ∘ π) ∧
      IsSymmetryBroken cls (scoreOf ∘ (u ∘ π)) ∧ obj (u ∘ π) = obj u ∧
      IsMinOn obj {v | Feas v} (u ∘ π) ∧
      IsMinOn obj {v | Feas v ∧ IsSymmetryBroken cls (scoreOf ∘ v)} (u ∘ π) := by
  rcases exists_symmetryBroken_of_isClassPermInvariant hInv scoreOf hu with
    ⟨π, hπ, hFeas, hObj, hSB⟩
  refine ⟨π, hπ, hFeas, hSB, hObj,
    isMinOn_iff.mpr fun v hv ↦ by rw [hObj]; exact isMinOn_iff.mp hMin v hv,
    isMinOn_iff.mpr fun v hv ↦ by rw [hObj]; exact isMinOn_iff.mp hMin v hv.1⟩

end OrbitSymmetryBreaking

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witnesses for `IsBinaryVec`, `IsUnitIntervalVec`, and
`lpFractionalityRate` on `Fin 2 → ℝ`. -/
private theorem exists_binary_unitInterval_witnesses :
    (∃ x : Fin 2 → ℝ, IsBinaryVec x ∧ x 0 ≠ x 1) ∧
    (∃ x : Fin 2 → ℝ,
      IsUnitIntervalVec x ∧ ¬ IsBinaryVec x ∧ lpFractionalityRate x = 1 / 2) ∧
    (∃ x : Fin 2 → ℝ, ¬ IsUnitIntervalVec x) := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1
  have hSet : fractionalCoords x = ({0} : Finset (Fin 2)) := by
    ext i; simp only [mem_fractionalCoords_iff, Finset.mem_singleton, x]
    split_ifs with h <;> simp [h]
  refine ⟨⟨fun i ↦ if i = 0 then 0 else 1,
      fun i ↦ by dsimp; split_ifs <;> simp, by norm_num⟩,
    ⟨x, fun i ↦ by dsimp [x]; split_ifs <;> norm_num,
      fun h ↦ by have h0 := h 0; simp [x] at h0,
      by rw [lpFractionalityRate_apply, hSet]; norm_num⟩,
    ⟨fun _ ↦ 2, fun h ↦ by linarith [(h 0).2]⟩⟩

/-- Strict separation between `mipFeasibleSet` and `lpRelaxFeasibleSet` on
`Fin 2 → ℝ` × `ℝ`. -/
theorem exists_mixedBinaryProgram_strict_gap :
    ∃ (P : MixedBinaryProgram (Fin 2) ℝ) (xLP xIP : Fin 2 → ℝ) (yLP yIP : ℝ),
      P.IsLPRelaxFeasible xLP yLP ∧ ¬ P.IsMIPFeasible xLP yLP ∧
        P.IsMIPFeasible xIP yIP ∧ P.obj xLP yLP < P.obj xIP yIP ∧
        0 < relativeIntegralityGap (P.obj xIP yIP) (P.obj xLP yLP) := by
  let P : MixedBinaryProgram (Fin 2) ℝ :=
    { obj := fun x _ ↦ x 0 + x 1 + 1, constraintSet := {p | 1 / 2 ≤ p.1 0} }
  refine ⟨P, fun i ↦ if i = 0 then 1 / 2 else 0, fun i ↦ if i = 0 then 1 else 0, 0, 0,
    ⟨fun i ↦ by dsimp; split_ifs <;> norm_num, by simp [P]⟩,
    fun h ↦ by have h0 := h.1 0; simp at h0,
    ⟨fun i ↦ by dsimp; split_ifs <;> simp, by simp [P]; norm_num⟩,
    by simp [P]; norm_num, by simp [P, relativeIntegralityGap]; norm_num⟩

/-- Positive and negative witnesses for `IndUpper`, `IndLower`, `BigMUpper`, `BigMLower`,
`IsIndTightenedUpper`, and `IsIndTightenedLower` on `ℝ`. -/
private theorem exists_bigM_indicator_witnesses :
    (∃ x, x = 1 ∧ IndUpper 3 5 x) ∧ (∃ x, ¬ IndUpper 6 5 x) ∧
    (∃ x, x = 1 ∧ IndLower 5 3 x) ∧ (∃ x, ¬ IndLower 2 3 x) ∧
    (∃ x, BigMUpper 6 5 2 x) ∧ (∃ x, ¬ BigMUpper 6 5 2 x) ∧
    (∃ x, BigMLower 2 3 2 x) ∧ (∃ x, ¬ BigMLower 2 3 2 x) ∧
    (∃ x, 0 < x ∧ IsIndTightenedUpper 3 5 x) ∧ (∃ x, ¬ IsIndTightenedUpper 6 5 x) ∧
    (∃ x, 0 < x ∧ IsIndTightenedLower 5 3 x) ∧ (∃ x, ¬ IsIndTightenedLower 2 3 x) := by
  refine ⟨⟨1, rfl, fun _ ↦ by norm_num⟩, ⟨1, fun h ↦ by linarith [h rfl]⟩,
    ⟨1, rfl, fun _ ↦ by norm_num⟩, ⟨1, fun h ↦ by linarith [h rfl]⟩,
    ⟨0, by simp; norm_num⟩, ⟨1, by simp; norm_num⟩,
    ⟨0, by simp; norm_num⟩, ⟨1, by simp; norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num⟩,
    ⟨1 / 2, fun h ↦ by linarith [h.2.2 (by norm_num)]⟩,
    ⟨1 / 2, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num⟩,
    ⟨1 / 2, fun h ↦ by linarith [h.2.2 (by norm_num)]⟩⟩

/-- Positive and negative witnesses for `IsRelaxFixTrajectory` and `IsFixOptimizeTrajectory` on
`Fin 2` × `ℝ`. -/
private theorem exists_relaxFix_fixOptimize_witnesses :
    (∃ (P : MixedBinaryProgram (Fin 2) ℝ) (block : Fin 2 → Set (Fin 2))
      (xs : Fin 2 → Fin 2 → ℝ) (ys : Fin 2 → ℝ),
      (⋃ k : Fin 2, block k) = Set.univ ∧ P.IsRelaxFixTrajectory block xs ys ∧
        ¬ IsBinaryVec (xs 0) ∧ P.IsMIPFeasible (xs 1) (ys 1)) ∧
    (∃ (P : MixedBinaryProgram (Fin 2) ℝ) (block : Fin 2 → Set (Fin 2))
      (xs : Fin 2 → Fin 2 → ℝ) (ys : Fin 2 → ℝ),
      ¬ P.IsRelaxFixTrajectory block xs ys) ∧
    (∃ (P : MixedBinaryProgram (Fin 2) ℝ) (windows : Fin 2 → Set (Fin 2))
      (xs : Fin 3 → Fin 2 → ℝ) (ys : Fin 3 → ℝ),
      P.IsFixOptimizeTrajectory windows xs ys ∧
        P.obj (xs (Fin.last 2)) (ys (Fin.last 2)) < P.obj (xs 0) (ys 0)) ∧
    (∃ (P : MixedBinaryProgram (Fin 2) ℝ) (windows : Fin 2 → Set (Fin 2))
      (xs : Fin 3 → Fin 2 → ℝ) (ys : Fin 3 → ℝ),
      ¬ P.IsFixOptimizeTrajectory windows xs ys) := by
  let P : MixedBinaryProgram (Fin 2) ℝ :=
    { obj := fun x y ↦ x 0 + x 1 + y, constraintSet := Set.univ }
  let block : Fin 2 → Set (Fin 2) := fun k ↦ {k}
  let xRF : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = 0 then (if i = 0 then 1 else 1 / 2) else 1
  have hCover : (⋃ k : Fin 2, block k) = Set.univ := by ext i; simp [block]
  have hRF : P.IsRelaxFixTrajectory block xRF (fun _ ↦ 0) := by
    refine ⟨fun k hk ↦ ?_, fun j k hjk ↦ ?_⟩
    · obtain rfl : k = 0 := Fin.ext hk
      exact ⟨fun i ↦ by dsimp [xRF]; split_ifs <;> norm_num, trivial,
        fun i hi ↦ by obtain rfl : i = 0 := hi; simp [xRF]⟩
    · obtain rfl : j = 0 := Fin.ext (by omega); obtain rfl : k = 1 := Fin.ext (by omega)
      exact ⟨fun i ↦ by simp [xRF], trivial, fun m hm i hi ↦ by
        obtain rfl : m = 0 := Fin.ext (by omega); obtain rfl : i = 0 := hi; simp [xRF],
        fun i _ ↦ by simp [xRF]⟩
  let xFO : Fin 3 → Fin 2 → ℝ := fun s i ↦
    if s = 0 then 1 else if s = 1 then (if i = 0 then 0 else 1) else 0
  refine ⟨⟨P, block, xRF, fun _ ↦ 0, hCover, hRF,
      fun h ↦ by have h1 := h 1; simp [xRF] at h1, hRF.isMIPFeasible_last (by decide) hCover⟩,
    ⟨P, block, fun _ _ ↦ 1 / 2, fun _ ↦ 0,
      fun h ↦ by have h0 := (h.1 0 rfl).2.2 0 rfl; simp at h0⟩,
    ⟨P, fun s ↦ {s}, xFO, fun _ ↦ 0,
      ⟨⟨isBinaryVec_one, trivial⟩, ?_⟩, by simp [P, xFO]⟩,
    ⟨P, fun _ ↦ Set.univ, fun s _ ↦ if s = 0 then 0 else 1, fun _ ↦ 0,
      fun h ↦ by have hLe := (h.2 0).2; simp [P] at hLe; norm_num at hLe⟩⟩
  intro s; by_cases hs : s = 0
  · subst hs
    exact ⟨⟨⟨fun i ↦ by dsimp [xFO]; split_ifs <;> simp, trivial⟩,
      fun i hi ↦ by simp only [Set.mem_singleton_iff] at hi; simp [xFO, hi]⟩,
      by simp [P, xFO]⟩
  · obtain rfl : s = 1 := Fin.ext (by omega)
    exact ⟨⟨⟨fun i ↦ by simp [xFO], trivial⟩, fun i hi ↦ by
      simp only [Set.mem_singleton_iff] at hi
      have hi0 : i = 0 := Fin.ext (by omega)
      simp [xFO, hi0]⟩,
      by simp [P, xFO]⟩

/-- Positive and negative witnesses for `IsClassPreservingPerm`, `IsSymmetryBroken`, and
`IsClassPermInvariant` on `Fin 3`. -/
private theorem exists_orbit_symmetry_witnesses :
    (∃ (cls : Fin 3 → Fin 2) (π : Equiv.Perm (Fin 3)),
      π ≠ 1 ∧ IsClassPreservingPerm cls π) ∧
    (∃ (cls : Fin 3 → Fin 2) (π : Equiv.Perm (Fin 3)), ¬ IsClassPreservingPerm cls π) ∧
    (∃ (cls : Fin 3 → Fin 2) (score : Fin 3 → ℝ),
      score 0 ≠ score 1 ∧ IsSymmetryBroken cls score) ∧
    (∃ (cls : Fin 3 → Fin 2) (score : Fin 3 → ℝ), ¬ IsSymmetryBroken cls score) ∧
    (∃ (cls : Fin 3 → Fin 2) (Feas : (Fin 3 → ℝ) → Prop) (obj : (Fin 3 → ℝ) → ℝ),
      (∃ u, Feas u) ∧ (∃ u, ¬ Feas u) ∧ IsClassPermInvariant cls Feas obj) ∧
    (∃ (cls : Fin 3 → Fin 2) (obj : (Fin 3 → ℝ) → ℝ),
      ¬ IsClassPermInvariant cls (fun _ ↦ True) obj) := by
  let cls : Fin 3 → Fin 2 := fun i ↦ if i = 2 then 1 else 0
  refine ⟨⟨cls, Equiv.swap 0 1, by decide, isClassPreservingPerm_swap (by decide)⟩,
    ⟨cls, Equiv.swap 0 2, fun h ↦ by have h0 := h 0; revert h0; decide⟩,
    ⟨cls, fun i ↦ if i = 0 then 2 else 1, by norm_num, fun i j _ hle ↦ by
      by_cases hj : j = 0
      · subst hj; obtain rfl : i = 0 := le_antisymm hle (Fin.zero_le i); exact le_rfl
      · simp only [hj, ↓reduceIte]; split_ifs <;> norm_num⟩,
    ⟨cls, fun i ↦ if i = 0 then 0 else 1, fun h ↦ by
      have h01 := h 0 1 (by decide) (by decide); norm_num at h01⟩,
    ⟨cls, IsBinaryVec, fun u ↦ ∑ i : Fin 3, u i,
      ⟨0, isBinaryVec_zero⟩, ⟨fun _ ↦ 2, fun h ↦ by have h0 := h 0; simp at h0⟩,
      fun u π _ ↦ ⟨isBinaryVec_comp_equiv_iff π, Equiv.sum_comp π u⟩⟩,
    ⟨cls, fun u ↦ u 0, fun h ↦ ?_⟩⟩
  have hEq := (h (fun i ↦ if i = 0 then 0 else 1) (Equiv.swap 0 1)
    (isClassPreservingPerm_swap (by decide))).2
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  simp [Function.comp_apply, h0] at hEq

end Witnesses

end Optimization
