module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.LinearProgramming.StandardForm

/-!
# Reduced-Cost Variable Fixing and Overlapping Block Consistency Propagation

Reusable optimization infrastructure for linear programming reduced-cost variable fixing,
finite pairwise consistency propagation across overlapping blocks of local patterns, fractional
overlap-mass support consistency, and closed-tree optimality certificates `[L, U]` on reduced
master problems.

## Main declarations

- **Standard-form minimization & maximization LP bridges**:
  `dualObj_add_dualSlack_mul_le_primalObj`,
  `eq_zero_of_isPrimalFeasible_of_lt_dualObj_add_dualSlack`,
  `eq_zero_of_isPrimalFeasible_of_isBinary_of_lt_dualObj_add_dualSlack`,
  `eq_zero_of_isPrimalFeasible_of_isBinaryVec_of_lt_dualObj_add_dualSlack`,
  `HasReducedCostBound`, `hasReducedCostBound_def`, `hasReducedCostBound_iff`,
  `HasReducedCostBound.rc_nonpos`, `HasReducedCostBound.obj_le_add_sum`,
  `HasReducedCostBound.obj_le`, `hasReducedCostBound_empty`,
  `dotProduct_eq_dualObj_add_sum_reducedCost`, `reducedCost_nonpos_iff_isDualFeasible_neg`,
  `hasReducedCostBound_mulVec_eq`, `hasReducedCostBound_mulVec_eq_of_isDualFeasible_neg`.
- **Dead coordinates & maximization reduced-cost fixing**:
  `IsDeadCoord`, `isDeadCoord_def`, `isDeadCoord_iff`, `isDeadCoord_iff_lt_neg_sub`, `deadCoords`,
  `deadCoords_def`, `mem_deadCoords_iff`, `deadCoords_eq_empty_of_forall_ge`, `deadCoords_mono`,
  `HasReducedCostBound.obj_le_add_mul_of_mem`, `HasReducedCostBound.obj_le_add_of_one_le`,
  `HasReducedCostBound.eq_zero_of_isDeadCoord_of_ge`,
  `HasReducedCostBound.eq_zero_of_isDeadCoord_of_lt`,
  `HasReducedCostBound.eq_zero_of_isBinary_of_isDeadCoord_of_ge`,
  `HasReducedCostBound.eq_zero_of_isBinary_of_isDeadCoord_of_lt`,
  `HasReducedCostBound.eq_zero_of_isBinaryVec_of_isDeadCoord_of_ge`,
  `HasReducedCostBound.eq_zero_of_isBinaryVec_of_isDeadCoord_of_lt`,
  `HasReducedCostBound.eq_zero_of_le_of_lt`, `HasReducedCostBound.eq_zero_of_isBinary_of_le_of_lt`,
  `HasReducedCostBound.eq_zero_of_isBinaryVec_of_le_of_lt`, `HasReducedCostBound.mono_set`,
  `IsDeadCoord.mono_threshold`.
- **Overlapping block consistency propagation & overlap-mass support**:
  `AgreeOnOverlap`, `agreeOnOverlap_def`, `agreeOnOverlap_iff`, `instDecidableAgreeOnOverlap`,
  `agreeOnOverlap_refl`, `agreeOnOverlap_symm`, `agreeOnOverlap_comm`, `agreeOnOverlap_inter`,
  `agreeOnOverlap_iff_inter_overlap`, `IsPairwiseConsistent`, `isPairwiseConsistent_def`,
  `isPairwiseConsistent_iff`, `isPairwiseConsistent_empty`, `pairwiseConsistentStep`,
  `pairwiseConsistentStep_def`, `mem_pairwiseConsistentStep_iff`, `pairwiseConsistentStep_empty`,
  `pairwiseConsistentStep_subset`, `pairwiseConsistentStep_mono`,
  `isPairwiseConsistent_iff_fixedPoint`, `pairwiseConsistentClosure`,
  `pairwiseConsistentClosure_def`, `pairwiseConsistentClosure_apply`,
  `pairwiseConsistentClosure_empty`, `mem_pairwiseConsistentStep_of_global`,
  `mem_iterate_pairwiseConsistentStep_of_global`, `mem_pairwiseConsistentClosure_of_global`,
  `pairwiseConsistentClosure_subset`, `isPairwiseConsistent_pairwiseConsistentClosure`,
  `pairwiseConsistentStep_pairwiseConsistentClosure`, `pairwiseConsistentClosure_mono`,
  `subset_pairwiseConsistentClosure_of_isPairwiseConsistent`, `pairwiseConsistentClosure_idem`,
  `pairwiseConsistentClosure_eq_self_of_isPairwiseConsistent`,
  `mem_pairwiseConsistentClosure_iff_exists_isPairwiseConsistent`, `posSupport`, `posSupport_def`,
  `mem_posSupport_iff`, `posSupport_subset`, `posSupport_zero`,
  `isPairwiseConsistent_posSupport_of_overlap_sum_eq`,
  `posSupport_subset_pairwiseConsistentClosure_of_overlap_sum_eq`.
- **Combined pruning & reduced-problem certificate intervals**:
  `survivingPatterns`, `survivingPatterns_def`, `survivingPatterns_apply`,
  `survivingPatterns_false`, `survivingPatterns_true`, `survivingPatterns_empty`,
  `survivingPatterns_subset`, `not_isDead_of_mem_survivingPatterns`,
  `isPairwiseConsistent_survivingPatterns`, `pairwiseConsistentStep_survivingPatterns`,
  `pairwiseConsistentClosure_survivingPatterns`, `mem_survivingPatterns_of_global`,
  `survivingPatterns_anti_isDead`, `survivingPatterns_mono_patterns`,
  `mem_survivingPatterns_isDeadCoord_of_ge`, `mem_survivingPatterns_isDeadCoord_of_lt`,
  `le_max_of_reduced_upperBound`, `le_of_reduced_upperBound`, `mem_Icc_of_reduced_certificate`,
  `le_threshold_of_no_improving_in_reduced`, `le_threshold_of_reduced_eq_empty`,
  `isMaxOn_of_no_improving_in_reduced`, `eq_and_isMaxOn_of_no_improving_in_reduced`,
  `isMaxOn_of_reduced_eq_empty`, `eq_and_isMaxOn_of_reduced_eq_empty`, `certificate_width_decomp`.
- **Non-vacuity & sharpness witnesses**:
  `exists_hasReducedCostBound_and_isDeadCoord_fin2`, `exists_not_hasReducedCostBound_fin2`,
  `exists_agreeOnOverlap_separation_fin3`, `exists_pairwiseConsistentClosure_strict_subset_fin3`,
  `exists_posSupport_overlap_sum_eq_fin3`, `exists_not_le_of_reduced_upperBound_lt_threshold_fin2`.

## References

* Yasuyuki Ihara, *A Unified Column Generation and Elimination Method for Solving Large-Scale
  Set Partitioning Problems*, arXiv:2503.16652 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Optimization

/-! ### Standard-form LP reduced-cost bounds and variable fixing -/

section MinimizationStandardForm
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [PartialOrder R] [IsOrderedRing R]
  {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}

/-- Standard-form LP minimization coordinatewise dual-slack lower bound: for primal feasible `x`
and dual feasible `y`, `b ⬝ᵥ y + LinearProgramming.dualSlack A c y j * x j ≤ c ⬝ᵥ x`. -/
theorem dualObj_add_dualSlack_mul_le_primalObj (hx : LinearProgramming.IsPrimalFeasible A b x)
    (hy : LinearProgramming.IsDualFeasible A c y) (j : n) :
    b ⬝ᵥ y + LinearProgramming.dualSlack A c y j * x j ≤ c ⬝ᵥ x := by
  have hsingle : LinearProgramming.dualSlack A c y j * x j ≤
      LinearProgramming.dualSlack A c y ⬝ᵥ x :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hy.dualSlack_nonneg i) (hx.nonneg i))
      (Finset.mem_univ j)
  rw [← LinearProgramming.primalObj_sub_dualObj_eq y hx] at hsingle
  calc b ⬝ᵥ y + LinearProgramming.dualSlack A c y j * x j
      ≤ b ⬝ᵥ y + (c ⬝ᵥ x - b ⬝ᵥ y) := add_le_add le_rfl hsingle
    _ = c ⬝ᵥ x := add_sub_cancel _ _

/-- Standard-form LP minimization reduced-cost variable fixing: if `x` is primal feasible, `y` is
dual feasible, `x j = 0 ∨ 1 ≤ x j`, `c ⬝ᵥ x ≤ U`, and
`U < b ⬝ᵥ y + LinearProgramming.dualSlack A c y j`, then `x j = 0`. -/
theorem eq_zero_of_isPrimalFeasible_of_lt_dualObj_add_dualSlack
    (hx : LinearProgramming.IsPrimalFeasible A b x)
    (hy : LinearProgramming.IsDualFeasible A c y) {j : n} (hxj : x j = 0 ∨ 1 ≤ x j) {U : R}
    (hObj : c ⬝ᵥ x ≤ U) (hGap : U < b ⬝ᵥ y + LinearProgramming.dualSlack A c y j) :
    x j = 0 := by
  rcases hxj with h0 | h1
  · exact h0
  · have hmul : LinearProgramming.dualSlack A c y j ≤
        LinearProgramming.dualSlack A c y j * x j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (hy.dualSlack_nonneg j)
    have hle : b ⬝ᵥ y + LinearProgramming.dualSlack A c y j ≤ U :=
      (add_le_add le_rfl hmul).trans
        ((dualObj_add_dualSlack_mul_le_primalObj hx hy j).trans hObj)
    exact False.elim ((not_lt_of_ge hle) hGap)

end MinimizationStandardForm

section MinimizationStandardFormReal
variable {m n : Type*} [Fintype m] [Fintype n]
  {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} {y : m → ℝ}

/-- Binary-coordinate specialization of standard-form minimization reduced-cost variable fixing. -/
theorem eq_zero_of_isPrimalFeasible_of_isBinary_of_lt_dualObj_add_dualSlack
    (hx : LinearProgramming.IsPrimalFeasible A b x)
    (hy : LinearProgramming.IsDualFeasible A c y) {j : n} (hxj : IsBinary (x j)) {U : ℝ}
    (hObj : c ⬝ᵥ x ≤ U) (hGap : U < b ⬝ᵥ y + LinearProgramming.dualSlack A c y j) :
    x j = 0 :=
  eq_zero_of_isPrimalFeasible_of_lt_dualObj_add_dualSlack hx hy
    (((isBinary_iff (x j)).mp hxj).imp_right fun h ↦ h.ge) hObj hGap

/-- Binary-vector specialization of standard-form minimization reduced-cost variable fixing. -/
theorem eq_zero_of_isPrimalFeasible_of_isBinaryVec_of_lt_dualObj_add_dualSlack
    (hx : LinearProgramming.IsPrimalFeasible A b x)
    (hy : LinearProgramming.IsDualFeasible A c y) (hxBin : IsBinaryVec x) {j : n} {U : ℝ}
    (hObj : c ⬝ᵥ x ≤ U) (hGap : U < b ⬝ᵥ y + LinearProgramming.dualSlack A c y j) :
    x j = 0 :=
  eq_zero_of_isPrimalFeasible_of_isBinary_of_lt_dualObj_add_dualSlack hx hy
    (isBinaryVec_iff.mp hxBin j) hObj hGap

end MinimizationStandardFormReal

section MaximizationReducedCostBound

section DeadCoordGeneral
variable {n : Type*}

/-- Coordinate `j` is *dead* for LP upper bound `v`, reduced-cost vector `rc`, and incumbent
threshold `L` if `v + rc j < L`. -/
def IsDeadCoord (v : ℝ) (rc : n → ℝ) (L : ℝ) (j : n) : Prop := v + rc j < L

lemma isDeadCoord_def (v : ℝ) (rc : n → ℝ) (L : ℝ) (j : n) :
    IsDeadCoord v rc L j = (v + rc j < L) := rfl

@[simp, grind =] lemma isDeadCoord_iff {v : ℝ} {rc : n → ℝ} {L : ℝ} {j : n} :
    IsDeadCoord v rc L j ↔ v + rc j < L := Iff.rfl

/-- Equivalent gap characterization `rc j < -(v - L)` of `IsDeadCoord v rc L j`. -/
theorem isDeadCoord_iff_lt_neg_sub {v : ℝ} {rc : n → ℝ} {L : ℝ} {j : n} :
    IsDeadCoord v rc L j ↔ rc j < -(v - L) := by
  rw [isDeadCoord_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Incumbent monotonicity of `IsDeadCoord`: a coordinate dead at `L₁` remains dead at `L₂ ≥ L₁`. -/
theorem IsDeadCoord.mono_threshold {v : ℝ} {rc : n → ℝ} {L₁ L₂ : ℝ} {j : n}
    (hL : L₁ ≤ L₂) (h : IsDeadCoord v rc L₁ j) : IsDeadCoord v rc L₂ j := lt_of_lt_of_le h hL

end DeadCoordGeneral

section FiniteReducedCost
variable {n : Type*} [Fintype n]

/-- Maximization reduced-cost upper bound on `P ⊆ (n → ℝ)`: `rc ≤ 0` coordinatewise and every
nonnegative `x ∈ P` satisfies `obj x ≤ v + ∑ j, rc j * x j`. -/
def HasReducedCostBound (P : Set (n → ℝ)) (obj : (n → ℝ) → ℝ) (v : ℝ) (rc : n → ℝ) : Prop :=
  (∀ j, rc j ≤ 0) ∧ ∀ x ∈ P, (∀ j, 0 ≤ x j) → obj x ≤ v + ∑ j, rc j * x j

lemma hasReducedCostBound_def (P : Set (n → ℝ)) (obj : (n → ℝ) → ℝ) (v : ℝ) (rc : n → ℝ) :
    HasReducedCostBound P obj v rc =
      ((∀ j, rc j ≤ 0) ∧ ∀ x ∈ P, (∀ j, 0 ≤ x j) → obj x ≤ v + ∑ j, rc j * x j) := rfl

/-- Classical finite set of dead coordinates `{j : n | IsDeadCoord v rc L j}`. -/
noncomputable def deadCoords (v : ℝ) (rc : n → ℝ) (L : ℝ) : Finset n :=
  @Finset.filter n (IsDeadCoord v rc L) (Classical.decPred _) Finset.univ

lemma deadCoords_def (v : ℝ) (rc : n → ℝ) (L : ℝ) :
    deadCoords v rc L =
      @Finset.filter n (IsDeadCoord v rc L) (Classical.decPred _) Finset.univ := rfl

variable {P Q : Set (n → ℝ)} {obj : (n → ℝ) → ℝ} {v L L₁ L₂ : ℝ} {rc x : n → ℝ} {j : n}

@[simp, grind =] lemma hasReducedCostBound_iff :
    HasReducedCostBound P obj v rc ↔
      (∀ i, rc i ≤ 0) ∧ ∀ y ∈ P, (∀ i, 0 ≤ y i) → obj y ≤ v + ∑ i, rc i * y i := Iff.rfl

/-- Every coordinate of `rc` under `HasReducedCostBound P obj v rc` is nonpositive. -/
theorem HasReducedCostBound.rc_nonpos (h : HasReducedCostBound P obj v rc) (i : n) : rc i ≤ 0 :=
  h.1 i

/-- Full reduced-cost sum upper bound for a nonnegative vector `x ∈ P`. -/
theorem HasReducedCostBound.obj_le_add_sum (h : HasReducedCostBound P obj v rc) (hxP : x ∈ P)
    (hx : ∀ i, 0 ≤ x i) : obj x ≤ v + ∑ i, rc i * x i := h.2 x hxP hx

/-- On the empty domain `∅`, `HasReducedCostBound` reduces to coordinatewise nonpositivity. -/
theorem hasReducedCostBound_empty (obj : (n → ℝ) → ℝ) (v : ℝ) :
    HasReducedCostBound ∅ obj v rc ↔ ∀ i, rc i ≤ 0 := by simp

/-- Root upper bound: every nonnegative `x ∈ P` satisfies `obj x ≤ v`. -/
theorem HasReducedCostBound.obj_le (h : HasReducedCostBound P obj v rc) (hxP : x ∈ P)
    (hx : ∀ i, 0 ≤ x i) : obj x ≤ v := by
  have hsum : ∑ i, rc i * x i ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (h.rc_nonpos i) (hx i)
  linarith [h.obj_le_add_sum hxP hx]

/-- Coordinatewise reduced-cost upper bound: for any nonnegative `x ∈ P` and `j : n`,
`obj x ≤ v + rc j * x j`. -/
theorem HasReducedCostBound.obj_le_add_mul_of_mem (h : HasReducedCostBound P obj v rc)
    (hxP : x ∈ P) (hx : ∀ i, 0 ≤ x i) (j : n) : obj x ≤ v + rc j * x j := by
  classical
  have hsplit : ∑ i, rc i * x i = rc j * x j + ∑ i ∈ Finset.univ.erase j, rc i * x i :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ rc i * x i) (Finset.mem_univ j)).symm
  have hrest : ∑ i ∈ Finset.univ.erase j, rc i * x i ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (h.rc_nonpos i) (hx i)
  linarith [h.obj_le_add_sum hxP hx]

/-- Unit-activation upper bound: if `x ∈ P` is nonnegative and `1 ≤ x j`, then
`obj x ≤ v + rc j`. -/
theorem HasReducedCostBound.obj_le_add_of_one_le (h : HasReducedCostBound P obj v rc)
    (hxP : x ∈ P) (hx : ∀ i, 0 ≤ x i) (hxj : 1 ≤ x j) : obj x ≤ v + rc j := by
  have hmul : rc j * x j ≤ rc j * 1 := mul_le_mul_of_nonpos_left hxj (h.rc_nonpos j)
  linarith [h.obj_le_add_mul_of_mem hxP hx j]

@[simp, grind =] lemma mem_deadCoords_iff : j ∈ deadCoords v rc L ↔ IsDeadCoord v rc L j := by
  simp [deadCoords_def]

/-- `deadCoords v rc L` is empty whenever `L ≤ v + rc i` for every `i`. -/
theorem deadCoords_eq_empty_of_forall_ge (h : ∀ i, L ≤ v + rc i) : deadCoords v rc L = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi; rw [mem_deadCoords_iff, isDeadCoord_iff] at hi; linarith [h i]

/-- Increasing the incumbent threshold `L₁ ≤ L₂` monotonically enlarges `deadCoords v rc`. -/
theorem deadCoords_mono (hL : L₁ ≤ L₂) : deadCoords v rc L₁ ⊆ deadCoords v rc L₂ :=
  fun _ hj ↦ mem_deadCoords_iff.mpr ((mem_deadCoords_iff.mp hj).mono_threshold hL)

/-- Maximization reduced-cost variable fixing: if `HasReducedCostBound P obj v rc`, `x ∈ P` is
nonnegative, `x j = 0 ∨ 1 ≤ x j`, `L ≤ obj x`, and `IsDeadCoord v rc L j`, then `x j = 0`. -/
theorem HasReducedCostBound.eq_zero_of_isDeadCoord_of_ge (h : HasReducedCostBound P obj v rc)
    (hxP : x ∈ P) (hx : ∀ i, 0 ≤ x i) (hxj : x j = 0 ∨ 1 ≤ x j)
    (hL : L ≤ obj x) (hDead : IsDeadCoord v rc L j) : x j = 0 := by
  rcases hxj with h0 | h1
  · exact h0
  · linarith [h.obj_le_add_of_one_le hxP hx h1, isDeadCoord_iff.mp hDead]

/-- Strict-improvement corollary of `HasReducedCostBound.eq_zero_of_isDeadCoord_of_ge`. -/
theorem HasReducedCostBound.eq_zero_of_isDeadCoord_of_lt (h : HasReducedCostBound P obj v rc)
    (hxP : x ∈ P) (hx : ∀ i, 0 ≤ x i) (hxj : x j = 0 ∨ 1 ≤ x j)
    (hL : L < obj x) (hDead : IsDeadCoord v rc L j) : x j = 0 :=
  h.eq_zero_of_isDeadCoord_of_ge hxP hx hxj hL.le hDead

/-- Binary-coordinate specialization of `HasReducedCostBound.eq_zero_of_isDeadCoord_of_ge`. -/
theorem HasReducedCostBound.eq_zero_of_isBinary_of_isDeadCoord_of_ge
    (h : HasReducedCostBound P obj v rc) (hxP : x ∈ P) (hx : ∀ i, 0 ≤ x i) (hxj : IsBinary (x j))
    (hL : L ≤ obj x) (hDead : IsDeadCoord v rc L j) : x j = 0 :=
  h.eq_zero_of_isDeadCoord_of_ge hxP hx
    (((isBinary_iff (x j)).mp hxj).imp_right fun h1 ↦ h1.ge) hL hDead

/-- Binary-coordinate specialization of `HasReducedCostBound.eq_zero_of_isDeadCoord_of_lt`. -/
theorem HasReducedCostBound.eq_zero_of_isBinary_of_isDeadCoord_of_lt
    (h : HasReducedCostBound P obj v rc) (hxP : x ∈ P) (hx : ∀ i, 0 ≤ x i) (hxj : IsBinary (x j))
    (hL : L < obj x) (hDead : IsDeadCoord v rc L j) : x j = 0 :=
  h.eq_zero_of_isBinary_of_isDeadCoord_of_ge hxP hx hxj hL.le hDead

/-- Binary-vector specialization of `HasReducedCostBound.eq_zero_of_isDeadCoord_of_ge`. -/
theorem HasReducedCostBound.eq_zero_of_isBinaryVec_of_isDeadCoord_of_ge
    (h : HasReducedCostBound P obj v rc) (hxP : x ∈ P) (hx : IsBinaryVec x)
    (hL : L ≤ obj x) (hDead : IsDeadCoord v rc L j) : x j = 0 :=
  h.eq_zero_of_isBinary_of_isDeadCoord_of_ge hxP
    (fun i ↦ (isBinaryVec_iff.mp hx i).nonneg) (isBinaryVec_iff.mp hx j) hL hDead

/-- Binary-vector specialization of `HasReducedCostBound.eq_zero_of_isDeadCoord_of_lt`. -/
theorem HasReducedCostBound.eq_zero_of_isBinaryVec_of_isDeadCoord_of_lt
    (h : HasReducedCostBound P obj v rc) (hxP : x ∈ P) (hx : IsBinaryVec x)
    (hL : L < obj x) (hDead : IsDeadCoord v rc L j) : x j = 0 :=
  h.eq_zero_of_isBinaryVec_of_isDeadCoord_of_ge hxP hx hL.le hDead

/-- Strict-objective reduced-cost fixing variant: if `v + rc j ≤ L` and `L < obj x`, then any
coordinate `j` satisfying `x j = 0 ∨ 1 ≤ x j` must vanish (`x j = 0`). -/
theorem HasReducedCostBound.eq_zero_of_le_of_lt (h : HasReducedCostBound P obj v rc)
    (hxP : x ∈ P) (hx : ∀ i, 0 ≤ x i) (hxj : x j = 0 ∨ 1 ≤ x j)
    (hrcL : v + rc j ≤ L) (hL : L < obj x) : x j = 0 := by
  rcases hxj with h0 | h1
  · exact h0
  · linarith [h.obj_le_add_of_one_le hxP hx h1]

/-- Binary-coordinate specialization of `HasReducedCostBound.eq_zero_of_le_of_lt`. -/
theorem HasReducedCostBound.eq_zero_of_isBinary_of_le_of_lt (h : HasReducedCostBound P obj v rc)
    (hxP : x ∈ P) (hx : ∀ i, 0 ≤ x i) (hxj : IsBinary (x j))
    (hrcL : v + rc j ≤ L) (hL : L < obj x) : x j = 0 :=
  h.eq_zero_of_le_of_lt hxP hx (((isBinary_iff (x j)).mp hxj).imp_right fun h1 ↦ h1.ge) hrcL hL

/-- Binary-vector specialization of `HasReducedCostBound.eq_zero_of_le_of_lt`. -/
theorem HasReducedCostBound.eq_zero_of_isBinaryVec_of_le_of_lt (h : HasReducedCostBound P obj v rc)
    (hxP : x ∈ P) (hx : IsBinaryVec x) (hrcL : v + rc j ≤ L) (hL : L < obj x) : x j = 0 :=
  h.eq_zero_of_isBinary_of_le_of_lt hxP (fun i ↦ (isBinaryVec_iff.mp hx i).nonneg)
    (isBinaryVec_iff.mp hx j) hrcL hL

/-- Subtree restriction invariance: if `Q ⊆ P`, root reduced-cost bounds on `P` remain valid on
`Q`. -/
theorem HasReducedCostBound.mono_set (hQP : Q ⊆ P) (h : HasReducedCostBound P obj v rc) :
    HasReducedCostBound Q obj v rc := ⟨h.1, fun y hyQ hy ↦ h.2 y (hQP hyQ) hy⟩

end FiniteReducedCost

section DualFeasibleNeg
variable {m n : Type*} [Fintype m]

/-- Nonpositivity of maximization reduced costs `c - Aᵀ *ᵥ y` is equivalent to standard-form
minimization dual feasibility `LinearProgramming.IsDualFeasible A (-c) (-y)`. -/
theorem reducedCost_nonpos_iff_isDualFeasible_neg {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} :
    (∀ j, (c - Aᵀ *ᵥ y) j ≤ 0) ↔ LinearProgramming.IsDualFeasible A (-c) (-y) := by
  rw [LinearProgramming.isDualFeasible_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Pi.sub_apply, Matrix.mulVec_neg, Pi.neg_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end DualFeasibleNeg

section MaximizationStandardFormBridge
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Exact standard-form maximization reduced-cost identity: whenever `A *ᵥ x = b`,
`c ⬝ᵥ x = b ⬝ᵥ y + ∑ j, (c - Aᵀ *ᵥ y) j * x j`. -/
theorem dotProduct_eq_dualObj_add_sum_reducedCost {A : Matrix m n ℝ} {b : m → ℝ}
    {c x : n → ℝ} (y : m → ℝ) (hx : A *ᵥ x = b) :
    c ⬝ᵥ x = b ⬝ᵥ y + ∑ j, (c - Aᵀ *ᵥ y) j * x j := by
  have hby : b ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
    rw [← hx, dotProduct_comm (A *ᵥ x) y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hsum : ∑ j, (c - Aᵀ *ᵥ y) j * x j = c ⬝ᵥ x - (Aᵀ *ᵥ y) ⬝ᵥ x :=
    sub_dotProduct c (Aᵀ *ᵥ y) x
  rw [hby, hsum, add_sub_cancel]

/-- Standard-form maximization bridge to `HasReducedCostBound` from nonpositive reduced costs
`∀ j, (c - Aᵀ *ᵥ y) j ≤ 0`. -/
theorem hasReducedCostBound_mulVec_eq {A : Matrix m n ℝ} (b : m → ℝ) {c : n → ℝ} {y : m → ℝ}
    (hrc : ∀ j, (c - Aᵀ *ᵥ y) j ≤ 0) :
    HasReducedCostBound {x | A *ᵥ x = b} (fun x ↦ c ⬝ᵥ x) (b ⬝ᵥ y) (c - Aᵀ *ᵥ y) :=
  ⟨hrc, fun _ hx _ ↦ (dotProduct_eq_dualObj_add_sum_reducedCost y hx).le⟩

/-- Standard-form maximization bridge to `HasReducedCostBound` from
`LinearProgramming.IsDualFeasible A (-c) (-y)`. -/
theorem hasReducedCostBound_mulVec_eq_of_isDualFeasible_neg {A : Matrix m n ℝ} (b : m → ℝ)
    {c : n → ℝ} {y : m → ℝ} (hy : LinearProgramming.IsDualFeasible A (-c) (-y)) :
    HasReducedCostBound {x | A *ᵥ x = b} (fun x ↦ c ⬝ᵥ x) (b ⬝ᵥ y) (c - Aᵀ *ᵥ y) :=
  hasReducedCostBound_mulVec_eq b (reducedCost_nonpos_iff_isDualFeasible_neg.mpr hy)

end MaximizationStandardFormBridge
end MaximizationReducedCostBound

/-! ### Overlapping block pairwise consistency propagation and overlap-mass support -/

section OverlapConsistency

section OverlapDefs
variable {ι C : Type*} [DecidableEq C]

/-- Two finite patterns `T` (for block `i`) and `T'` (for block `k`) *agree on the overlap* of
`R i` and `R k` if `T ∩ R k = T' ∩ R i`. -/
def AgreeOnOverlap (R : ι → Finset C) (i k : ι) (T T' : Finset C) : Prop := T ∩ R k = T' ∩ R i

lemma agreeOnOverlap_def (R : ι → Finset C) (i k : ι) (T T' : Finset C) :
    AgreeOnOverlap R i k T T' = (T ∩ R k = T' ∩ R i) := rfl

@[simp, grind =] lemma agreeOnOverlap_iff {R : ι → Finset C} {i k : ι} {T T' : Finset C} :
    AgreeOnOverlap R i k T T' ↔ T ∩ R k = T' ∩ R i := Iff.rfl

/-- Decidability of `AgreeOnOverlap R i k T T'` when `C` has decidable equality. -/
instance instDecidableAgreeOnOverlap (R : ι → Finset C) (i k : ι) (T T' : Finset C) :
    Decidable (AgreeOnOverlap R i k T T') := decEq (T ∩ R k) (T' ∩ R i)

/-- Every pattern agrees with itself on the self-overlap of block `i`. -/
theorem agreeOnOverlap_refl (R : ι → Finset C) (i : ι) (T : Finset C) :
    AgreeOnOverlap R i i T T := rfl

/-- Overlap agreement is symmetric upon swapping `(i, T)` and `(k, T')`. -/
theorem agreeOnOverlap_symm {R : ι → Finset C} {i k : ι} {T T' : Finset C}
    (h : AgreeOnOverlap R i k T T') : AgreeOnOverlap R k i T' T := h.symm

/-- Symmetric equivalence for `AgreeOnOverlap`. -/
theorem agreeOnOverlap_comm {R : ι → Finset C} {i k : ι} {T T' : Finset C} :
    AgreeOnOverlap R i k T T' ↔ AgreeOnOverlap R k i T' T := eq_comm

/-- Local traces `X ∩ R i` and `X ∩ R k` of any global finite set `X : Finset C` agree on the
overlap of blocks `i` and `k`. -/
theorem agreeOnOverlap_inter (R : ι → Finset C) (i k : ι) (X : Finset C) :
    AgreeOnOverlap R i k (X ∩ R i) (X ∩ R k) := by
  rw [agreeOnOverlap_iff, Finset.inter_assoc, Finset.inter_comm (R i) (R k), ← Finset.inter_assoc]

/-- When `T ⊆ R i` and `T' ⊆ R k`, `AgreeOnOverlap R i k T T'` is equivalent to equality of
restrictions to the shared intersection `R i ∩ R k`. -/
theorem agreeOnOverlap_iff_inter_overlap {R : ι → Finset C} {i k : ι} {T T' : Finset C}
    (hT : T ⊆ R i) (hT' : T' ⊆ R k) :
    AgreeOnOverlap R i k T T' ↔ T ∩ (R i ∩ R k) = T' ∩ (R i ∩ R k) := by
  rw [agreeOnOverlap_iff, ← Finset.inter_assoc, Finset.inter_eq_left.mpr hT,
    Finset.inter_comm (R i) (R k), ← Finset.inter_assoc, Finset.inter_eq_left.mpr hT']

/-- A family of finite pattern sets `S : ι → Finset (Finset C)` is *pairwise consistent* relative
to blocks `R` if every `T ∈ S i` admits an overlap-compatible partner `T' ∈ S k` in every block
`k`. -/
def IsPairwiseConsistent (R : ι → Finset C) (S : ι → Finset (Finset C)) : Prop :=
  ∀ i, ∀ T ∈ S i, ∀ k, ∃ T' ∈ S k, AgreeOnOverlap R i k T T'

lemma isPairwiseConsistent_def (R : ι → Finset C) (S : ι → Finset (Finset C)) :
    IsPairwiseConsistent R S =
      (∀ i, ∀ T ∈ S i, ∀ k, ∃ T' ∈ S k, AgreeOnOverlap R i k T T') := rfl

@[simp, grind =] lemma isPairwiseConsistent_iff {R : ι → Finset C}
    {S : ι → Finset (Finset C)} :
    IsPairwiseConsistent R S ↔
      ∀ i, ∀ T ∈ S i, ∀ k, ∃ T' ∈ S k, AgreeOnOverlap R i k T T' := Iff.rfl

/-- The empty pattern family is vacuously pairwise consistent. -/
theorem isPairwiseConsistent_empty (R : ι → Finset C) :
    IsPairwiseConsistent R (fun _ ↦ (∅ : Finset (Finset C))) := by simp

end OverlapDefs

section FinitePropagation
variable {ι C : Type*} [DecidableEq C] [Fintype ι]

/-- Decidable one-step pairwise overlap consistency filtering operator on candidate pattern sets
`S : ι → Finset (Finset C)`. -/
def pairwiseConsistentStep (R : ι → Finset C) (S : ι → Finset (Finset C)) (i : ι) :
    Finset (Finset C) :=
  (S i).filter fun T ↦ ∀ k : ι, ∃ T' ∈ S k, AgreeOnOverlap R i k T T'

lemma pairwiseConsistentStep_def (R : ι → Finset C) (S : ι → Finset (Finset C)) (i : ι) :
    pairwiseConsistentStep R S i =
      (S i).filter fun T ↦ ∀ k : ι, ∃ T' ∈ S k, AgreeOnOverlap R i k T T' := rfl

/-- Pairwise consistency closure obtained by iterating `pairwiseConsistentStep R` for
`∑ i, (S i).card` steps. -/
def pairwiseConsistentClosure (R : ι → Finset C) (S : ι → Finset (Finset C)) :
    ι → Finset (Finset C) :=
  (pairwiseConsistentStep R)^[∑ i, (S i).card] S

lemma pairwiseConsistentClosure_def (R : ι → Finset C) (S : ι → Finset (Finset C)) :
    pairwiseConsistentClosure R S = (pairwiseConsistentStep R)^[∑ i, (S i).card] S := rfl

lemma pairwiseConsistentClosure_apply (R : ι → Finset C) (S : ι → Finset (Finset C)) (i : ι) :
    pairwiseConsistentClosure R S i = ((pairwiseConsistentStep R)^[∑ k, (S k).card] S) i := rfl

/-- One-step filtering preserves the empty pattern family. -/
@[simp] theorem pairwiseConsistentStep_empty (R : ι → Finset C) (i : ι) :
    pairwiseConsistentStep R (fun _ ↦ ∅) i = ∅ := by simp [pairwiseConsistentStep_def]

/-- One step of pairwise consistency filtering shrinks each block's candidate set. -/
theorem pairwiseConsistentStep_subset (R : ι → Finset C) (S : ι → Finset (Finset C)) (i : ι) :
    pairwiseConsistentStep R S i ⊆ S i := Finset.filter_subset _ _

/-- Pairwise consistency closure preserves the empty pattern family. -/
@[simp] theorem pairwiseConsistentClosure_empty (R : ι → Finset C) :
    pairwiseConsistentClosure R (fun _ ↦ (∅ : Finset (Finset C))) = fun _ ↦ ∅ := by
  simp [pairwiseConsistentClosure_def]

private lemma iterate_pairwiseConsistentStep_subset (R : ι → Finset C)
    (S : ι → Finset (Finset C)) (n : ℕ) (i : ι) :
    ((pairwiseConsistentStep R)^[n] S) i ⊆ S i := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ _ ih =>
    rw [Function.iterate_succ_apply']; exact (pairwiseConsistentStep_subset R _ i).trans ih

/-- `pairwiseConsistentClosure R S` is a coordinatewise subfamily of `S`. -/
theorem pairwiseConsistentClosure_subset (R : ι → Finset C) (S : ι → Finset (Finset C)) (i : ι) :
    pairwiseConsistentClosure R S i ⊆ S i :=
  iterate_pairwiseConsistentStep_subset R S (∑ k, (S k).card) i

variable {R : ι → Finset C} {S S' S₁ S₂ : ι → Finset (Finset C)} {X T : Finset C}

@[simp, grind =] lemma mem_pairwiseConsistentStep_iff {i : ι} :
    T ∈ pairwiseConsistentStep R S i ↔
      T ∈ S i ∧ ∀ k : ι, ∃ T' ∈ S k, AgreeOnOverlap R i k T T' := Finset.mem_filter

/-- Coordinatewise monotonicity of `pairwiseConsistentStep`. -/
theorem pairwiseConsistentStep_mono (h : ∀ i, S₁ i ⊆ S₂ i) (i : ι) :
    pairwiseConsistentStep R S₁ i ⊆ pairwiseConsistentStep R S₂ i := by
  intro U hU; rw [mem_pairwiseConsistentStep_iff] at hU ⊢
  exact ⟨h i hU.1, fun k ↦ let ⟨T', hT'S, hAg⟩ := hU.2 k; ⟨T', h k hT'S, hAg⟩⟩

/-- `S` is pairwise consistent if and only if it is a fixed point of `pairwiseConsistentStep R`. -/
theorem isPairwiseConsistent_iff_fixedPoint :
    IsPairwiseConsistent R S ↔ pairwiseConsistentStep R S = S := by
  refine ⟨fun h ↦ ?_, fun hEq i U hU k ↦ ?_⟩
  · funext i; ext U; rw [mem_pairwiseConsistentStep_iff]
    exact ⟨fun hU ↦ hU.1, fun hU ↦ ⟨hU, h i U hU⟩⟩
  · rw [← hEq] at hU; exact (mem_pairwiseConsistentStep_iff.mp hU).2 k

/-- Global-witness preservation under one step: if every trace `X ∩ R i` lies in `S i`, then
every `X ∩ R i` survives `pairwiseConsistentStep R S i`. -/
theorem mem_pairwiseConsistentStep_of_global (hX : ∀ i, X ∩ R i ∈ S i) (i : ι) :
    X ∩ R i ∈ pairwiseConsistentStep R S i :=
  mem_pairwiseConsistentStep_iff.mpr ⟨hX i, fun k ↦ ⟨X ∩ R k, hX k, agreeOnOverlap_inter R i k X⟩⟩

/-- Global-witness preservation across any number `n` of propagation passes. -/
theorem mem_iterate_pairwiseConsistentStep_of_global (hX : ∀ i, X ∩ R i ∈ S i) (n : ℕ) (i : ι) :
    X ∩ R i ∈ ((pairwiseConsistentStep R)^[n] S) i := by
  revert i; induction n with
  | zero => exact hX
  | succ _ ih =>
    intro i; rw [Function.iterate_succ_apply']; exact mem_pairwiseConsistentStep_of_global ih i

/-- Global-witness preservation for `pairwiseConsistentClosure`: if `∀ i, X ∩ R i ∈ S i`, then
`∀ i, X ∩ R i ∈ pairwiseConsistentClosure R S i`. -/
theorem mem_pairwiseConsistentClosure_of_global (hX : ∀ i, X ∩ R i ∈ S i) (i : ι) :
    X ∩ R i ∈ pairwiseConsistentClosure R S i :=
  mem_iterate_pairwiseConsistentStep_of_global hX (∑ k, (S k).card) i

private lemma iterate_pairwiseConsistentStep_mono (h : ∀ i, S₁ i ⊆ S₂ i) (n : ℕ) (i : ι) :
    ((pairwiseConsistentStep R)^[n] S₁) i ⊆ ((pairwiseConsistentStep R)^[n] S₂) i := by
  revert i; induction n with
  | zero => exact h
  | succ _ ih =>
    intro i; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact pairwiseConsistentStep_mono ih i

private lemma sum_card_step_lt_of_ne (hNe : pairwiseConsistentStep R S ≠ S) :
    (∑ i, (pairwiseConsistentStep R S i).card) < ∑ i, (S i).card := by
  have hEx : ∃ i₀, pairwiseConsistentStep R S i₀ ≠ S i₀ := by
    by_contra hall; push Not at hall; exact hNe (funext hall)
  rcases hEx with ⟨i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (pairwiseConsistentStep_subset R S i))
    ⟨i₀, Finset.mem_univ i₀, Finset.card_lt_card
      (ssubset_iff_subset_ne.mpr ⟨pairwiseConsistentStep_subset R S i₀, hi₀⟩)⟩

private lemma fixedPoint_iterate_of_sum_card_le (R : ι → Finset C) :
    ∀ (n : ℕ) (U : ι → Finset (Finset C)), (∑ i, (U i).card) ≤ n →
      pairwiseConsistentStep R ((pairwiseConsistentStep R)^[n] U) =
        (pairwiseConsistentStep R)^[n] U
  | 0, U, h0 => by
    have hEmpty : ∀ i, U i = ∅ := fun i ↦ Finset.card_eq_zero.mp <|
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans h0)
    funext i
    simpa only [Function.iterate_zero_apply] using Finset.Subset.antisymm
      (pairwiseConsistentStep_subset R U i) (by rw [hEmpty i]; exact Finset.empty_subset _)
  | n + 1, U, hle => by
    by_cases hEq : pairwiseConsistentStep R U = U
    · rw [Function.iterate_fixed hEq (n + 1), hEq]
    · have hLt := sum_card_step_lt_of_ne hEq
      simpa only [Function.iterate_succ_apply] using
        fixedPoint_iterate_of_sum_card_le R n (pairwiseConsistentStep R U) (by omega)

/-- Stabilization identity: `pairwiseConsistentClosure R U` is a fixed point of
`pairwiseConsistentStep R`. -/
@[simp, grind =] theorem pairwiseConsistentStep_pairwiseConsistentClosure (R : ι → Finset C)
    (U : ι → Finset (Finset C)) :
    pairwiseConsistentStep R (pairwiseConsistentClosure R U) = pairwiseConsistentClosure R U :=
  fixedPoint_iterate_of_sum_card_le R (∑ i, (U i).card) U le_rfl

/-- Finite stabilization theorem: `pairwiseConsistentClosure R U` is pairwise consistent. -/
theorem isPairwiseConsistent_pairwiseConsistentClosure (R : ι → Finset C)
    (U : ι → Finset (Finset C)) : IsPairwiseConsistent R (pairwiseConsistentClosure R U) :=
  isPairwiseConsistent_iff_fixedPoint.mpr (pairwiseConsistentStep_pairwiseConsistentClosure R U)

/-- Greatest pairwise-consistent subfamily property: every pairwise-consistent `S'` contained in
`S` is contained in `pairwiseConsistentClosure R S`. -/
theorem subset_pairwiseConsistentClosure_of_isPairwiseConsistent (hSub : ∀ i, S' i ⊆ S i)
    (hCons : IsPairwiseConsistent R S') (i : ι) : S' i ⊆ pairwiseConsistentClosure R S i := by
  have hFix := Function.iterate_fixed (isPairwiseConsistent_iff_fixedPoint.mp hCons)
    (∑ k, (S k).card)
  have hMono := iterate_pairwiseConsistentStep_mono (R := R) hSub (∑ k, (S k).card) i
  rwa [hFix] at hMono

/-- Coordinatewise monotonicity of `pairwiseConsistentClosure`. -/
theorem pairwiseConsistentClosure_mono (h : ∀ i, S₁ i ⊆ S₂ i) (i : ι) :
    pairwiseConsistentClosure R S₁ i ⊆ pairwiseConsistentClosure R S₂ i :=
  subset_pairwiseConsistentClosure_of_isPairwiseConsistent
    (fun k ↦ (pairwiseConsistentClosure_subset R S₁ k).trans (h k))
    (isPairwiseConsistent_pairwiseConsistentClosure R S₁) i

/-- Every pairwise-consistent family equals its own `pairwiseConsistentClosure`. -/
theorem pairwiseConsistentClosure_eq_self_of_isPairwiseConsistent
    (hCons : IsPairwiseConsistent R S) : pairwiseConsistentClosure R S = S := by
  funext i
  exact Finset.Subset.antisymm (pairwiseConsistentClosure_subset R S i)
    (subset_pairwiseConsistentClosure_of_isPairwiseConsistent
      (fun _ ↦ Finset.Subset.refl _) hCons i)

/-- Idempotence of `pairwiseConsistentClosure`. -/
@[simp, grind =] theorem pairwiseConsistentClosure_idem (R : ι → Finset C)
    (U : ι → Finset (Finset C)) :
    pairwiseConsistentClosure R (pairwiseConsistentClosure R U) = pairwiseConsistentClosure R U :=
  pairwiseConsistentClosure_eq_self_of_isPairwiseConsistent
    (isPairwiseConsistent_pairwiseConsistentClosure R U)

/-- Membership in `pairwiseConsistentClosure R S i` holds if and only if `T` belongs to some
pairwise-consistent subfamily `S'` of `S`. -/
theorem mem_pairwiseConsistentClosure_iff_exists_isPairwiseConsistent {i : ι} :
    T ∈ pairwiseConsistentClosure R S i ↔
      ∃ S' : ι → Finset (Finset C), (∀ k, S' k ⊆ S k) ∧ IsPairwiseConsistent R S' ∧ T ∈ S' i :=
  ⟨fun hT ↦ ⟨pairwiseConsistentClosure R S, pairwiseConsistentClosure_subset R S,
      isPairwiseConsistent_pairwiseConsistentClosure R S, hT⟩,
    fun ⟨_, hSub, hCons, hT⟩ ↦ subset_pairwiseConsistentClosure_of_isPairwiseConsistent
      hSub hCons i hT⟩

end FinitePropagation

section OverlapMassBridge

/-- Classical positive-weight support `(S i).filter (fun T ↦ 0 < lam i T)` of real weights `lam`
on candidate sets `S`. -/
noncomputable def posSupport {ι α : Type*} (S : ι → Finset α) (lam : ι → α → ℝ) (i : ι) :
    Finset α :=
  @Finset.filter α (fun T ↦ 0 < lam i T) (Classical.decPred _) (S i)

lemma posSupport_def {ι α : Type*} (S : ι → Finset α) (lam : ι → α → ℝ) (i : ι) :
    posSupport S lam i = @Finset.filter α (fun T ↦ 0 < lam i T) (Classical.decPred _) (S i) := rfl

@[simp, grind =] lemma mem_posSupport_iff {ι α : Type*} {S : ι → Finset α} {lam : ι → α → ℝ}
    {i : ι} {T : α} : T ∈ posSupport S lam i ↔ T ∈ S i ∧ 0 < lam i T := by simp [posSupport_def]

/-- `posSupport S lam i` is a subset of `S i`. -/
theorem posSupport_subset {ι α : Type*} (S : ι → Finset α) (lam : ι → α → ℝ) (i : ι) :
    posSupport S lam i ⊆ S i := fun _ hT ↦ (mem_posSupport_iff.mp hT).1

/-- Zero weights have empty positive support. -/
@[simp] theorem posSupport_zero {ι α : Type*} (S : ι → Finset α) (i : ι) :
    posSupport S (fun _ _ ↦ 0) i = ∅ := by ext T; simp

/-- Overlap-mass consistency bridge: if nonnegative weights `lam` equate total mass on every
shared overlap assignment `P : Finset C` across every pair of blocks `(i, k)`, then
`posSupport S lam` is pairwise consistent relative to `R`. -/
theorem isPairwiseConsistent_posSupport_of_overlap_sum_eq {ι C : Type*} [DecidableEq C]
    {R : ι → Finset C} {S : ι → Finset (Finset C)} {lam : ι → Finset C → ℝ}
    (hlam : ∀ i T, 0 ≤ lam i T)
    (hMass : ∀ (i k : ι) (P : Finset C),
      (∑ T ∈ (S i).filter (fun T ↦ T ∩ R k = P), lam i T) =
        ∑ T' ∈ (S k).filter (fun T' ↦ T' ∩ R i = P), lam k T') :
    IsPairwiseConsistent R (posSupport S lam) := by
  intro i T hT k
  rcases mem_posSupport_iff.mp hT with ⟨hTS, hTpos⟩
  let P : Finset C := T ∩ R k
  have hle : lam i T ≤ ∑ U ∈ (S i).filter (fun U ↦ U ∩ R k = P), lam i U :=
    Finset.single_le_sum (fun U _ ↦ hlam i U) (Finset.mem_filter.mpr ⟨hTS, rfl⟩)
  have hZeroLt : (∑ _ ∈ (S k).filter (fun T' ↦ T' ∩ R i = P), (0 : ℝ)) <
      ∑ T' ∈ (S k).filter (fun T' ↦ T' ∩ R i = P), lam k T' := by
    rw [Finset.sum_const_zero, ← hMass i k P]; exact lt_of_lt_of_le hTpos hle
  obtain ⟨T', hT'F, hT'pos⟩ := Finset.exists_lt_of_sum_lt hZeroLt
  rcases Finset.mem_filter.mp hT'F with ⟨hT'S, hT'Eq⟩
  exact ⟨T', mem_posSupport_iff.mpr ⟨hT'S, hT'pos⟩, agreeOnOverlap_iff.mpr hT'Eq.symm⟩

/-- Every positive-weight pattern of an overlap-mass consistent nonnegative weight family survives
`pairwiseConsistentClosure R S`. -/
theorem posSupport_subset_pairwiseConsistentClosure_of_overlap_sum_eq {ι C : Type*}
    [DecidableEq C] [Fintype ι] {R : ι → Finset C} {S : ι → Finset (Finset C)}
    {lam : ι → Finset C → ℝ} (hlam : ∀ i T, 0 ≤ lam i T)
    (hMass : ∀ (i k : ι) (P : Finset C),
      (∑ T ∈ (S i).filter (fun T ↦ T ∩ R k = P), lam i T) =
        ∑ T' ∈ (S k).filter (fun T' ↦ T' ∩ R i = P), lam k T')
    (i : ι) : posSupport S lam i ⊆ pairwiseConsistentClosure R S i :=
  subset_pairwiseConsistentClosure_of_isPairwiseConsistent (posSupport_subset S lam)
    (isPairwiseConsistent_posSupport_of_overlap_sum_eq hlam hMass) i

end OverlapMassBridge
end OverlapConsistency

/-! ### Combined reduced-cost and propagation pruning and certificate intervals -/

section CombinedPruningAndCertificates

section SurvivingPatterns
variable {ι C : Type*} [DecidableEq C] [Fintype ι]

/-- Surviving candidate patterns obtained by removing patterns satisfying `isDead i` in each block
`i` and applying `pairwiseConsistentClosure R`. -/
noncomputable def survivingPatterns (R : ι → Finset C) (S : ι → Finset (Finset C))
    (isDead : ι → Finset C → Prop) : ι → Finset (Finset C) :=
  pairwiseConsistentClosure R fun i ↦
    @Finset.filter (Finset C) (fun T ↦ ¬ isDead i T) (Classical.decPred _) (S i)

lemma survivingPatterns_def (R : ι → Finset C) (S : ι → Finset (Finset C))
    (isDead : ι → Finset C → Prop) :
    survivingPatterns R S isDead =
      pairwiseConsistentClosure R (fun i ↦
        @Finset.filter (Finset C) (fun T ↦ ¬ isDead i T) (Classical.decPred _) (S i)) := rfl

lemma survivingPatterns_apply (R : ι → Finset C) (S : ι → Finset (Finset C))
    (isDead : ι → Finset C → Prop) (i : ι) :
    survivingPatterns R S isDead i =
      pairwiseConsistentClosure R (fun k ↦
        @Finset.filter (Finset C) (fun T ↦ ¬ isDead k T) (Classical.decPred _) (S k)) i := rfl

/-- When no pattern is marked dead, `survivingPatterns` equals `pairwiseConsistentClosure R S`. -/
@[simp, grind =] theorem survivingPatterns_false (R : ι → Finset C) (S : ι → Finset (Finset C)) :
    survivingPatterns R S (fun _ _ ↦ False) = pairwiseConsistentClosure R S := by
  rw [survivingPatterns_def]; congr 1; funext i; ext T; simp

/-- When every pattern is marked dead, `survivingPatterns` is identically empty. -/
@[simp, grind =] theorem survivingPatterns_true (R : ι → Finset C) (S : ι → Finset (Finset C)) :
    survivingPatterns R S (fun _ _ ↦ True) = fun _ ↦ ∅ := by
  rw [survivingPatterns_def]
  have hEmpty : (fun i ↦ @Finset.filter (Finset C) (fun _ ↦ ¬ True)
      (Classical.decPred _) (S i)) = fun _ ↦ ∅ := by funext i; ext T; simp
  rw [hEmpty, pairwiseConsistentClosure_empty]

/-- Surviving patterns of an empty candidate family are empty. -/
@[simp] theorem survivingPatterns_empty (R : ι → Finset C) (isDead : ι → Finset C → Prop) :
    survivingPatterns R (fun _ ↦ ∅) isDead = fun _ ↦ ∅ := by
  rw [survivingPatterns_def]
  have hEmpty : (fun i : ι ↦ @Finset.filter (Finset C) (fun T ↦ ¬ isDead i T)
      (Classical.decPred _) ∅) = fun _ ↦ ∅ := by funext i; ext T; simp
  rw [hEmpty, pairwiseConsistentClosure_empty]

/-- Every surviving pattern belongs to the original table `S i`. -/
theorem survivingPatterns_subset (R : ι → Finset C) (S : ι → Finset (Finset C))
    (isDead : ι → Finset C → Prop) (i : ι) : survivingPatterns R S isDead i ⊆ S i :=
  fun _ hT ↦ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
    (pairwiseConsistentClosure_subset R _ i hT)).1

/-- `survivingPatterns R S isDead` is pairwise consistent relative to `R`. -/
theorem isPairwiseConsistent_survivingPatterns (R : ι → Finset C) (S : ι → Finset (Finset C))
    (isDead : ι → Finset C → Prop) : IsPairwiseConsistent R (survivingPatterns R S isDead) :=
  isPairwiseConsistent_pairwiseConsistentClosure R _

/-- `survivingPatterns` is invariant under one step of pairwise consistency filtering. -/
@[simp] theorem pairwiseConsistentStep_survivingPatterns (R : ι → Finset C)
    (S : ι → Finset (Finset C)) (isDead : ι → Finset C → Prop) :
    pairwiseConsistentStep R (survivingPatterns R S isDead) = survivingPatterns R S isDead :=
  pairwiseConsistentStep_pairwiseConsistentClosure R _

/-- `survivingPatterns` is invariant under `pairwiseConsistentClosure`. -/
@[simp] theorem pairwiseConsistentClosure_survivingPatterns (R : ι → Finset C)
    (S : ι → Finset (Finset C)) (isDead : ι → Finset C → Prop) :
    pairwiseConsistentClosure R (survivingPatterns R S isDead) = survivingPatterns R S isDead :=
  pairwiseConsistentClosure_idem R _

variable {R : ι → Finset C} {S S₁ S₂ : ι → Finset (Finset C)}
  {isDead isDead₁ isDead₂ : ι → Finset C → Prop} {X T : Finset C}

/-- No pattern in `survivingPatterns R S isDead i` satisfies `isDead i`. -/
theorem not_isDead_of_mem_survivingPatterns {i : ι} (hT : T ∈ survivingPatterns R S isDead i) :
    ¬ isDead i T :=
  ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
    (pairwiseConsistentClosure_subset R _ i hT)).2

/-- Global-witness survival: for any `X : Finset C`, if every trace `X ∩ R i` lies in `S i` and
satisfies `¬ isDead i (X ∩ R i)`, then every `X ∩ R i` lies in `survivingPatterns R S isDead i`. -/
theorem mem_survivingPatterns_of_global (hS : ∀ i, X ∩ R i ∈ S i)
    (hLive : ∀ i, ¬ isDead i (X ∩ R i)) (i : ι) : X ∩ R i ∈ survivingPatterns R S isDead i :=
  mem_pairwiseConsistentClosure_of_global
    (fun k ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hS k, hLive k⟩) i

/-- Antitonicity of `survivingPatterns` in the dead-pattern predicate `isDead`: marking more
patterns dead monotonically shrinks the surviving tables. -/
theorem survivingPatterns_anti_isDead (hImp : ∀ i U, isDead₁ i U → isDead₂ i U) (i : ι) :
    survivingPatterns R S isDead₂ i ⊆ survivingPatterns R S isDead₁ i := by
  refine pairwiseConsistentClosure_mono (fun k U hU ↦ ?_) i
  rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hU with ⟨hUS, hNot₂⟩
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hUS, fun h₁ ↦ hNot₂ (hImp k U h₁)⟩

/-- Monotonicity of `survivingPatterns` in the candidate tables `S`. -/
theorem survivingPatterns_mono_patterns (hSub : ∀ i, S₁ i ⊆ S₂ i) (i : ι) :
    survivingPatterns R S₁ isDead i ⊆ survivingPatterns R S₂ isDead i := by
  refine pairwiseConsistentClosure_mono (fun k U hU ↦ ?_) i
  rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hU with ⟨hUS, hNot⟩
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hSub k hUS, hNot⟩

/-- Combined reduced-cost and overlap-propagation survival: if `X : Finset C` has traces in `S`
and objective value `objX ≥ L` bounded by `v + rc i (X ∩ R i)` in every block `i`, then every
`X ∩ R i` survives dead-column fixing and propagation. -/
theorem mem_survivingPatterns_isDeadCoord_of_ge {v L objX : ℝ} {rc : ι → Finset C → ℝ}
    (hS : ∀ i, X ∩ R i ∈ S i) (hBound : ∀ i, objX ≤ v + rc i (X ∩ R i)) (hL : L ≤ objX) (i : ι) :
    X ∩ R i ∈ survivingPatterns R S (fun k U ↦ IsDeadCoord v (rc k) L U) i :=
  mem_survivingPatterns_of_global hS
    (fun k hDead ↦ by linarith [hBound k, isDeadCoord_iff.mp hDead]) i

/-- Strict-improvement specialization of `mem_survivingPatterns_isDeadCoord_of_ge`. -/
theorem mem_survivingPatterns_isDeadCoord_of_lt {v L objX : ℝ} {rc : ι → Finset C → ℝ}
    (hS : ∀ i, X ∩ R i ∈ S i) (hBound : ∀ i, objX ≤ v + rc i (X ∩ R i)) (hL : L < objX) (i : ι) :
    X ∩ R i ∈ survivingPatterns R S (fun k U ↦ IsDeadCoord v (rc k) L U) i :=
  mem_survivingPatterns_isDeadCoord_of_ge hS hBound hL.le i

end SurvivingPatterns

section ReducedProblemCertificates
variable {α : Type*} {Feas Reduced : Set α} {E : α → ℝ} {L U : ℝ}

/-- If every feasible solution with `L < E x` lies in `Reduced` and `E ≤ U` on `Reduced`, then
`E x ≤ max L U` for every `x ∈ Feas`. -/
theorem le_max_of_reduced_upperBound
    (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced) (hBound : ∀ x ∈ Reduced, E x ≤ U) :
    ∀ x ∈ Feas, E x ≤ max L U := by
  intro x hx
  rcases le_or_gt (E x) L with hle | hgt
  · exact hle.trans (le_max_left L U)
  · exact (hBound x (hKeep x hx hgt)).trans (le_max_right L U)

/-- Reduced-problem upper-bound transfer: when `L ≤ U` and `Reduced` retains all feasible points
with `L < E x`, any upper bound `U` on `Reduced` bounds `E` across all of `Feas`. -/
theorem le_of_reduced_upperBound (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced) (hLU : L ≤ U)
    (hBound : ∀ x ∈ Reduced, E x ≤ U) : ∀ x ∈ Feas, E x ≤ U :=
  fun x hx ↦ (le_max_of_reduced_upperBound hKeep hBound x hx).trans (max_le hLU le_rfl)

/-- Closed-tree certificate interval `[L, U]`: given an incumbent `x₀ ∈ Feas` with `L ≤ E x₀`,
`L ≤ U`, and upper bound `U` on `Reduced`, any maximizer `xStar ∈ Feas` of `E` on `Feas` has
optimal value `E xStar ∈ Set.Icc L U`. -/
theorem mem_Icc_of_reduced_certificate {x₀ xStar : α}
    (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced) (hx₀ : x₀ ∈ Feas) (hInc : L ≤ E x₀)
    (hLU : L ≤ U) (hBound : ∀ x ∈ Reduced, E x ≤ U)
    (hMax : IsMaxOn E Feas xStar) (hxStar : xStar ∈ Feas) : E xStar ∈ Set.Icc L U :=
  ⟨hInc.trans (isMaxOn_iff.mp hMax x₀ hx₀),
    le_of_reduced_upperBound hKeep hLU hBound xStar hxStar⟩

/-- If no solution in `Reduced` strictly exceeds `L` (`∀ x ∈ Reduced, E x ≤ L`), then `E x ≤ L`
across all `x ∈ Feas`. -/
theorem le_threshold_of_no_improving_in_reduced (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced)
    (hNoImp : ∀ x ∈ Reduced, E x ≤ L) : ∀ x ∈ Feas, E x ≤ L :=
  le_of_reduced_upperBound hKeep le_rfl hNoImp

/-- If `Reduced = ∅`, then no feasible solution exceeds `L` (`∀ x ∈ Feas, E x ≤ L`). -/
theorem le_threshold_of_reduced_eq_empty (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced)
    (hEmpty : Reduced = ∅) : ∀ x ∈ Feas, E x ≤ L :=
  le_threshold_of_no_improving_in_reduced hKeep fun _ hx ↦ by simp [hEmpty] at hx

/-- If `∀ x ∈ Reduced, E x ≤ L`, any point `x₀` with `L ≤ E x₀` satisfies `IsMaxOn E Feas x₀`. -/
theorem isMaxOn_of_no_improving_in_reduced {x₀ : α} (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced)
    (hNoImp : ∀ x ∈ Reduced, E x ≤ L) (hInc : L ≤ E x₀) : IsMaxOn E Feas x₀ :=
  isMaxOn_iff.mpr fun x hx ↦ (le_threshold_of_no_improving_in_reduced hKeep hNoImp x hx).trans hInc

/-- If `∀ x ∈ Reduced, E x ≤ L` and `x₀ ∈ Feas` has `L ≤ E x₀`, then `E x₀ = L` and `x₀`
maximizes `E` on `Feas`. -/
theorem eq_and_isMaxOn_of_no_improving_in_reduced {x₀ : α}
    (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced) (hNoImp : ∀ x ∈ Reduced, E x ≤ L)
    (hx₀ : x₀ ∈ Feas) (hInc : L ≤ E x₀) : E x₀ = L ∧ IsMaxOn E Feas x₀ :=
  ⟨le_antisymm (le_threshold_of_no_improving_in_reduced hKeep hNoImp x₀ hx₀) hInc,
    isMaxOn_of_no_improving_in_reduced hKeep hNoImp hInc⟩

/-- If `Reduced = ∅`, any point `x₀` with `L ≤ E x₀` satisfies `IsMaxOn E Feas x₀`. -/
theorem isMaxOn_of_reduced_eq_empty {x₀ : α} (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced)
    (hEmpty : Reduced = ∅) (hInc : L ≤ E x₀) : IsMaxOn E Feas x₀ :=
  isMaxOn_of_no_improving_in_reduced hKeep (fun _ hx ↦ by simp [hEmpty] at hx) hInc

/-- If `Reduced = ∅` and `x₀ ∈ Feas` has `L ≤ E x₀`, then `E x₀ = L` and `x₀` maximizes `E` on
`Feas`. -/
theorem eq_and_isMaxOn_of_reduced_eq_empty {x₀ : α} (hKeep : ∀ x ∈ Feas, L < E x → x ∈ Reduced)
    (hEmpty : Reduced = ∅) (hx₀ : x₀ ∈ Feas) (hInc : L ≤ E x₀) : E x₀ = L ∧ IsMaxOn E Feas x₀ :=
  eq_and_isMaxOn_of_no_improving_in_reduced hKeep (fun _ hx ↦ by simp [hEmpty] at hx) hx₀ hInc

/-- Certificate width decomposition across an intermediate master value `M ∈ [L, U]` into solver
gap `U - M ≥ 0` and model relaxation residual `M - L ≥ 0`. -/
theorem certificate_width_decomp {M : ℝ} (hLM : L ≤ M) (hMU : M ≤ U) :
    0 ≤ U - M ∧ 0 ≤ M - L ∧ (U - M) + (M - L) = U - L :=
  ⟨sub_nonneg.mpr hMU, sub_nonneg.mpr hLM, by ring⟩

end ReducedProblemCertificates
end CombinedPruningAndCertificates

/-! ### Nontrivial non-vacuity and sharpness witnesses -/

section Witnesses

private lemma fin_two_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (j : Fin 2) : P j := by
  by_cases hj : j = 0
  · exact hj ▸ h0
  · obtain rfl : j = 1 := Fin.ext (by omega); exact h1

/-- Concrete `Fin 2` standard-form LP maximization witness for `HasReducedCostBound`,
`IsDeadCoord`, and `deadCoords`: for `max {3 x₀ + x₁ : x₀ + x₁ = 1, x ≥ 0}` with dual `y = (3)`,
`v = 3`, `rc = (0, -2)`, and threshold `L = 2`, coordinate `1` is dead and fixed to `0` on binary
improving solutions while coordinate `0` survives. -/
theorem exists_hasReducedCostBound_and_isDeadCoord_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ) (y : Fin 1 → ℝ),
      let v := b ⬝ᵥ y
      let rc := c - Aᵀ *ᵥ y
      HasReducedCostBound {x | A *ᵥ x = b} (fun x ↦ c ⬝ᵥ x) v rc ∧
        deadCoords v rc 2 = ({1} : Finset (Fin 2)) ∧
        IsDeadCoord v rc 2 1 ∧ ¬ IsDeadCoord v rc 2 0 ∧
        ∀ x : Fin 2 → ℝ, A *ᵥ x = b → IsBinaryVec x → 2 ≤ c ⬝ᵥ x → x 1 = 0 ∧ x 0 = 1 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 else 1
  let y : Fin 1 → ℝ := fun _ ↦ 3
  have hrc0 : (c - Aᵀ *ᵥ y) 0 = 0 := by norm_num [A, c, y, Matrix.mulVec, dotProduct]
  have hrc1 : (c - Aᵀ *ᵥ y) 1 = -2 := by norm_num [A, c, y, Matrix.mulVec, dotProduct]
  have hv : b ⬝ᵥ y = 3 := by norm_num [b, y, dotProduct]
  have hBound : HasReducedCostBound {x | A *ᵥ x = b} (fun x ↦ c ⬝ᵥ x) (b ⬝ᵥ y) (c - Aᵀ *ᵥ y) :=
    hasReducedCostBound_mulVec_eq b (fin_two_cases _ (by rw [hrc0]) (by rw [hrc1]; norm_num))
  have hDead1 : IsDeadCoord (b ⬝ᵥ y) (c - Aᵀ *ᵥ y) 2 1 := by
    rw [isDeadCoord_iff, hv, hrc1]; norm_num
  have hNotDead0 : ¬ IsDeadCoord (b ⬝ᵥ y) (c - Aᵀ *ᵥ y) 2 0 := by
    rw [isDeadCoord_iff, hv, hrc0]; norm_num
  refine ⟨A, b, c, y, hBound, ?_, hDead1, hNotDead0, ?_⟩
  · ext j
    exact fin_two_cases (fun k ↦ k ∈ deadCoords (b ⬝ᵥ y) (c - Aᵀ *ᵥ y) 2 ↔ k ∈ ({1} : Finset _))
      (by rw [mem_deadCoords_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ (hNotDead0 h).elim, fun h ↦ absurd h (by decide)⟩)
      (by rw [mem_deadCoords_iff, Finset.mem_singleton]; exact ⟨fun _ ↦ rfl, fun _ ↦ hDead1⟩) j
  · intro x hxEq hxBin hObj
    have hx1 : x 1 = 0 :=
      hBound.eq_zero_of_isBinaryVec_of_isDeadCoord_of_ge hxEq hxBin hObj hDead1
    have hsum : x 0 + x 1 = 1 := by
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxEq 0
    exact ⟨hx1, by linarith⟩

/-- Negative witness for `HasReducedCostBound` on `Fin 2`. -/
theorem exists_not_hasReducedCostBound_fin2 :
    ∃ (P : Set (Fin 2 → ℝ)) (obj : (Fin 2 → ℝ) → ℝ) (v : ℝ) (rc : Fin 2 → ℝ),
      ¬ HasReducedCostBound P obj v rc :=
  ⟨Set.univ, fun x ↦ x 0, 0, fun _ ↦ 1, fun h ↦ by linarith [h.rc_nonpos 0]⟩

/-- Positive and negative witnesses for `AgreeOnOverlap` on `Fin 3` over `Fin 2`. -/
theorem exists_agreeOnOverlap_separation_fin3 :
    let R : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
    AgreeOnOverlap R 0 1 {0} {2} ∧ ¬ AgreeOnOverlap R 0 1 {0, 1} {2} := by decide

/-- Concrete overlapping-block propagation witness on `C = Fin 3`, `ι = Fin 2` with
`R 0 = {0, 1}`, `R 1 = {1, 2}`, `S 0 = {{0}, {0, 1}}`, and `S 1 = {{2}}`: propagation strictly
eliminates `{0, 1}` from `S 0` (`pairwiseConsistentClosure R S 0 = {{0}} ⊂ S 0`) even when zero
patterns are marked dead, proving that overlap propagation strictly strengthens per-column
reduced-cost fixing. -/
theorem exists_pairwiseConsistentClosure_strict_subset_fin3 :
    let R : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
    let S : Fin 2 → Finset (Finset (Fin 3)) := fun i ↦ if i = 0 then {{0}, {0, 1}} else {{2}}
    ¬ IsPairwiseConsistent R S ∧ pairwiseConsistentStep R S 0 = {{0}} ∧
      pairwiseConsistentStep R S 1 = {{2}} ∧ pairwiseConsistentClosure R S 0 = {{0}} ∧
      pairwiseConsistentClosure R S 1 = {{2}} ∧ pairwiseConsistentClosure R S 0 ⊂ S 0 ∧
      survivingPatterns R S (fun _ _ ↦ False) 0 ⊂ S 0 := by
  let R : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
  let S : Fin 2 → Finset (Finset (Fin 3)) := fun i ↦ if i = 0 then {{0}, {0, 1}} else {{2}}
  have hStep0 : pairwiseConsistentStep R S 0 = {{0}} := by decide
  have hStep1 : pairwiseConsistentStep R S 1 = {{2}} := by decide
  have hNotCons : ¬ IsPairwiseConsistent R S := by
    rw [isPairwiseConsistent_iff_fixedPoint]; intro hEq
    have h0 := congrFun hEq 0; rw [hStep0] at h0; revert h0; decide
  have hCl0 : pairwiseConsistentClosure R S 0 = {{0}} := by decide
  have hCl1 : pairwiseConsistentClosure R S 1 = {{2}} := by decide
  have hSsub : pairwiseConsistentClosure R S 0 ⊂ S 0 := by rw [hCl0]; decide
  refine ⟨hNotCons, hStep0, hStep1, hCl0, hCl1, hSsub, ?_⟩
  rwa [survivingPatterns_false]

/-- Nontrivial fractional overlap-mass witness on `Fin 3` over `Fin 2` whose positive support is
pairwise consistent and strictly non-empty. -/
theorem exists_posSupport_overlap_sum_eq_fin3 :
    let R : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
    let S : Fin 2 → Finset (Finset (Fin 3)) := fun i ↦ if i = 0 then {{0}, {1}} else {{1}, {2}}
    ∃ lam : Fin 2 → Finset (Fin 3) → ℝ, (∀ i T, 0 ≤ lam i T) ∧
      (∀ (i k : Fin 2) (P : Finset (Fin 3)),
        (∑ T ∈ (S i).filter (fun T ↦ T ∩ R k = P), lam i T) =
          ∑ T' ∈ (S k).filter (fun T' ↦ T' ∩ R i = P), lam k T') ∧
      posSupport S lam 0 = {{0}, {1}} ∧ IsPairwiseConsistent R (posSupport S lam) := by
  let R : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
  let S : Fin 2 → Finset (Finset (Fin 3)) := fun i ↦ if i = 0 then {{0}, {1}} else {{1}, {2}}
  have hCard : ∀ (i k : Fin 2) (P : Finset (Fin 3)),
      ((S i).filter (fun T ↦ T ∩ R k = P)).card =
        ((S k).filter (fun T' ↦ T' ∩ R i = P)).card := by decide
  have hMass : ∀ (i k : Fin 2) (P : Finset (Fin 3)),
      (∑ _ ∈ (S i).filter (fun T ↦ T ∩ R k = P), (1 / 2 : ℝ)) =
        ∑ _ ∈ (S k).filter (fun T' ↦ T' ∩ R i = P), (1 / 2 : ℝ) := fun i k P ↦ by
    simp [Finset.sum_const, hCard i k P]
  refine ⟨fun _ _ ↦ 1 / 2, fun _ _ ↦ by norm_num, hMass, ?_,
    isPairwiseConsistent_posSupport_of_overlap_sum_eq (fun _ _ ↦ by norm_num) hMass⟩
  ext T; simp only [mem_posSupport_iff, one_div, inv_pos, Nat.ofNat_pos, and_true]; rfl

/-- Hypothesis-sharpness witness for `le_of_reduced_upperBound`: when `U < L` (a reduced-problem
bound below the fixing incumbent), `∀ x ∈ Reduced, E x ≤ U` does NOT imply `∀ x ∈ Feas, E x ≤ U`. -/
theorem exists_not_le_of_reduced_upperBound_lt_threshold_fin2 :
    ∃ (Feas Reduced : Set (Fin 2)) (E : Fin 2 → ℝ) (L U : ℝ),
      U < L ∧ (∀ x ∈ Feas, L < E x → x ∈ Reduced) ∧ (∀ x ∈ Reduced, E x ≤ U) ∧
        ¬ (∀ x ∈ Feas, E x ≤ U) := by
  refine ⟨Set.univ, ∅, fun i ↦ if i = 0 then 2 else 0, 2, 1, by norm_num,
    fin_two_cases _ (fun _ hLt ↦ by norm_num at hLt) (fun _ hLt ↦ by norm_num at hLt),
    fun _ hx ↦ hx.elim, fun hall ↦ ?_⟩
  have h0 := hall 0 trivial; norm_num at h0

end Witnesses

end Optimization
