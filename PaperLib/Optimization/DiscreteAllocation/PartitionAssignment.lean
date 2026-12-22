module

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Basic.Real.Basic

/-!
# Capacitated Partition Assignments, Binary Indicator Matrices, and Catch-All Hall Feasibility

Reusable foundations for discrete partition-assignment problems in which a finite set of items
`O` is partitioned across targets `J` subject to item-target eligibility constraints, exact target
capacities on non-free targets, and optional uncapacitated ("free" / catch-all) targets:

- **Assignment indicator matrices and binary equivalence**: `assignIndicator`, binary-matrix and
  row/column/grand-sum evaluations, injectivity, and unique recovery of an assignment function from
  any binary matrix with unit row sums (`existsUnique_assign_of_isBinaryMatrix_rowSum_eq_one`).
- **Feasibility predicates**: assignment-form `IsAssignFeasible`, matrix-form
  `IsAssignMatrixFeasible`, and exact equivalence between the two formulations
  (`isAssignMatrixFeasible_assignIndicator_iff`, `isAssignMatrixFeasible_iff_exists_assign`).
- **Induced aggregated weights and demand conservation**: `assignInducedQty`, `matrixInducedQty`,
  identification under `assignIndicator`, and row-sum / grand-sum conservation laws.
- **Finite attainment**: finiteness of feasible assignment sets and minimum attainment for both
  function-form (`exists_min_of_isAssignFeasible`) and matrix-form objectives
  (`exists_min_of_isAssignMatrixFeasible` via
  `PaperLib.UnitCommitment.exists_max_of_finite_binary`).
- **Exact three-target catch-all Hall feasibility and priority greedy constructor**: deterministic
  list-based `greedyCatchAllAssign` on `Fin 3` with catch-all target `2`, sufficiency under the
  three Hall capacity bounds (`greedyCatchAllAssign_feasible_of_bounds`), necessity
  (`bounds_of_isAssignFeasible_fin3`), and complete characterization
  (`exists_isAssignFeasible_fin3_iff`).

## Main declarations

- `Optimization.assignIndicator`, `Optimization.isBinaryMatrix_assignIndicator`,
  `Optimization.rowSum_assignIndicator`, `Optimization.colSum_assignIndicator`,
  `Optimization.grandSum_assignIndicator`,
  `Optimization.existsUnique_assign_of_isBinaryMatrix_rowSum_eq_one`: assignment indicator matrices
  and unique assignment-matrix correspondence.
- `Optimization.IsAssignFeasible`, `Optimization.IsAssignMatrixFeasible`,
  `Optimization.isAssignMatrixFeasible_assignIndicator_iff`,
  `Optimization.isAssignMatrixFeasible_iff_exists_assign`,
  `Optimization.existsUnique_assign_of_isAssignMatrixFeasible`: capacitated assignment feasibility
  and binary matrix equivalence.
- `Optimization.assignInducedQty`, `Optimization.matrixInducedQty`,
  `Optimization.matrixInducedQty_assignIndicator`, `Optimization.rowSum_assignInducedQty`,
  `Optimization.rowSum_matrixInducedQty`, `Optimization.grandSum_assignInducedQty`,
  `Optimization.grandSum_matrixInducedQty`: induced aggregated quantities and demand conservation.
- `Optimization.finite_isAssignFeasible`, `Optimization.exists_min_of_isAssignFeasible`,
  `Optimization.exists_min_of_isAssignMatrixFeasible`: finiteness and attainment of optima.
- `Optimization.greedyCatchAllAssign`, `Optimization.greedyCatchAllAssign_feasible_of_bounds`,
  `Optimization.bounds_of_isAssignFeasible_fin3`, `Optimization.exists_isAssignFeasible_fin3_iff`,
  `Optimization.exists_isAssignMatrixFeasible_fin3_iff`: exact three-target catch-all Hall
  feasibility and priority greedy construction.
- `Optimization.naiveCatchAllAssign`,
  `Optimization.exists_greedyCatchAllAssign_feasible_fin_four`,
  `Optimization.exists_greedy_succeeds_naive_fails_fin_two`,
  `Optimization.not_exists_isAssignFeasible_fin_two_of_joint_deficit`: positive non-vacuity and
  negative sharpness witnesses on `Fin 3`.

## References

* Thi Minh Thu Nguyen, Loic Genest, Alain Zemkoho, *Box Allocation Optimization in Meal Kit
  Delivery*, arXiv:2509.06157 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Optimization

/-! ### Assignment indicator matrices and binary-matrix correspondence -/

section Indicator

variable {O J R : Type*}

/-- Binary `{0, 1}` indicator matrix of an assignment `σ : O → J`, with `(o, j)`-entry `1` when
`σ o = j` and `0` otherwise. -/
def assignIndicator [DecidableEq J] [Zero R] [One R] (σ : O → J) : Matrix O J R :=
  Matrix.of fun o j ↦ if σ o = j then 1 else 0

theorem assignIndicator_def [DecidableEq J] [Zero R] [One R] (σ : O → J) :
    assignIndicator (R := R) σ = Matrix.of fun o j ↦ if σ o = j then 1 else 0 := rfl

@[simp, grind =]
lemma assignIndicator_apply [DecidableEq J] [Zero R] [One R] (σ : O → J) (o : O) (j : J) :
    assignIndicator (R := R) σ o j = if σ o = j then 1 else 0 := rfl

lemma assignIndicator_apply_self [DecidableEq J] [Zero R] [One R] (σ : O → J) (o : O) :
    assignIndicator (R := R) σ o (σ o) = 1 := by
  simp

lemma assignIndicator_apply_ne [DecidableEq J] [Zero R] [One R] {σ : O → J} {o : O} {j : J}
    (h : σ o ≠ j) : assignIndicator (R := R) σ o j = 0 := by
  simp [h]

/-- `assignIndicator` is injective whenever `1 ≠ 0` in `R`. -/
theorem assignIndicator_injective [DecidableEq J] [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (assignIndicator (O := O) (J := J) (R := R)) := by
  intro σ₁ σ₂ h
  ext o
  have hentry : assignIndicator (R := R) σ₁ o (σ₁ o) = assignIndicator (R := R) σ₂ o (σ₁ o) :=
    congrArg (fun M : Matrix O J R ↦ M o (σ₁ o)) h
  by_contra hne
  simp [assignIndicator_apply, Ne.symm hne] at hentry

/-- The indicator matrix of any assignment `σ : O → J` is binary. -/
theorem isBinaryMatrix_assignIndicator [DecidableEq J] [Zero R] [One R] (σ : O → J) :
    PaperLib.UnitCommitment.IsBinaryMatrix (assignIndicator (R := R) σ) := by
  rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
  intro o j
  by_cases h : σ o = j <;> simp [h]

/-- Every row sum of `assignIndicator σ` equals `1`. -/
theorem rowSum_assignIndicator [Fintype J] [DecidableEq J] [AddCommMonoid R] [One R]
    (σ : O → J) (o : O) :
    PaperLib.UnitCommitment.rowSum (assignIndicator (R := R) σ) o = 1 := by
  rw [PaperLib.UnitCommitment.rowSum_apply]
  simp

/-- Each column sum of `assignIndicator σ` equals the number of items assigned to column `j`. -/
theorem colSum_assignIndicator [Fintype O] [DecidableEq J] [AddCommMonoidWithOne R]
    (σ : O → J) (j : J) :
    PaperLib.UnitCommitment.colSum (assignIndicator (R := R) σ) j =
      ((Finset.univ.filter fun o ↦ σ o = j).card : R) := by
  rw [PaperLib.UnitCommitment.colSum_apply]
  simp [Finset.sum_boole]

/-- The grand sum of `assignIndicator σ` equals the total number of items `|O|`. -/
theorem grandSum_assignIndicator [Fintype O] [Fintype J] [DecidableEq J]
    [AddCommMonoidWithOne R] (σ : O → J) :
    PaperLib.UnitCommitment.grandSum (assignIndicator (R := R) σ) = (Fintype.card O : R) := by
  rw [PaperLib.UnitCommitment.grandSum_eq_sum_rowSum, Finset.sum_congr rfl fun o _ ↦
    rowSum_assignIndicator (R := R) σ o]
  simp

/-- **Unique assignment-matrix correspondence**: over a strictly ordered ring `R`, every binary
matrix `x : Matrix O J R` with all row sums equal to `1` is the indicator matrix of a unique
assignment `σ : O → J`. -/
theorem existsUnique_assign_of_isBinaryMatrix_rowSum_eq_one [Fintype J] [DecidableEq J]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {x : Matrix O J R}
    (hx : PaperLib.UnitCommitment.IsBinaryMatrix x)
    (hrow : ∀ o, PaperLib.UnitCommitment.rowSum x o = 1) :
    ∃! σ : O → J, assignIndicator σ = x := by
  classical
  have huniq : ∀ o : O, ∃! j : J, x o j = 1 := by
    intro o
    let s : Finset J := Finset.univ.filter fun j : J ↦ x o j = 1
    have hsum_eq : PaperLib.UnitCommitment.rowSum x o = (s.card : R) := by
      rw [PaperLib.UnitCommitment.rowSum_apply]
      calc ∑ j : J, x o j
        _ = ∑ j : J, (if x o j = 1 then (1 : R) else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rcases (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hx o j with h | h <;>
                simp [h]
        _ = (s.card : R) := by simp [s, Finset.sum_boole]
    have hcast : ((s.card : ℕ) : R) = ((1 : ℕ) : R) :=
      hsum_eq.symm.trans ((hrow o).trans Nat.cast_one.symm)
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (Nat.cast_injective hcast)
    have hj₀_mem : j₀ ∈ s := by rw [hj₀]; exact Finset.mem_singleton_self j₀
    refine ⟨j₀, (Finset.mem_filter.mp hj₀_mem).2, fun j hj ↦ ?_⟩
    have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rwa [hj₀, Finset.mem_singleton] at hj_mem
  let σ : O → J := fun o ↦ Classical.choose (huniq o)
  have hσ_spec : ∀ o, x o (σ o) = 1 ∧ ∀ j, x o j = 1 → j = σ o :=
    fun o ↦ Classical.choose_spec (huniq o)
  have hσ_eq : assignIndicator σ = x := by
    ext o j
    rw [assignIndicator_apply]
    by_cases hij : σ o = j
    · subst hij; simp [(hσ_spec o).1]
    · simp only [hij, ite_false]
      rcases (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hx o j with h0 | h1
      · exact h0.symm
      · exact absurd ((hσ_spec o).2 j h1).symm hij
  exact ⟨σ, hσ_eq, fun σ' hσ' ↦ assignIndicator_injective (hσ'.trans hσ_eq.symm)⟩

end Indicator

/-! ### Capacitated partition assignment feasibility -/

section Feasibility

variable {O J : Type*}

/-- Assignment-form feasibility: every item `o` is placed at an eligible target `σ o`, and every
non-free target `j` receives exactly `cap j` items. -/
def IsAssignFeasible [Fintype O] [DecidableEq J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) (σ : O → J) : Prop :=
  (∀ o, elig o (σ o)) ∧
    (∀ j, ¬ free j → (Finset.univ.filter fun o ↦ σ o = j).card = cap j)

theorem isAssignFeasible_def [Fintype O] [DecidableEq J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) (σ : O → J) :
    IsAssignFeasible elig cap free σ =
      ((∀ o, elig o (σ o)) ∧
        (∀ j, ¬ free j → (Finset.univ.filter fun o ↦ σ o = j).card = cap j)) := rfl

@[simp, grind =]
theorem isAssignFeasible_iff [Fintype O] [DecidableEq J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) (σ : O → J) :
    IsAssignFeasible elig cap free σ ↔
      (∀ o, elig o (σ o)) ∧
        (∀ j, ¬ free j → (Finset.univ.filter fun o ↦ σ o = j).card = cap j) := Iff.rfl

/-- Total capacity across all non-free targets cannot exceed `|O|` when a feasible assignment
exists. -/
theorem sum_cap_le_card_of_isAssignFeasible [Fintype O] [Fintype J] [DecidableEq J]
    {elig : O → J → Prop} {cap : J → ℕ} {free : J → Prop} {σ : O → J}
    (hσ : IsAssignFeasible elig cap free σ) :
    (by classical exact ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ free j), cap j) ≤ Fintype.card O := by
  classical
  have hpart : ∀ j ∈ Finset.univ.filter (fun j : J ↦ ¬ free j),
      cap j = (Finset.univ.filter fun o : O ↦ σ o = j).card := fun j hj ↦
    (hσ.2 j (Finset.mem_filter.mp hj).2).symm
  rw [Finset.sum_congr rfl hpart]
  calc ∑ j ∈ Finset.univ.filter (fun j : J ↦ ¬ free j),
      (Finset.univ.filter fun o : O ↦ σ o = j).card
    _ ≤ ∑ j : J, (Finset.univ.filter fun o : O ↦ σ o = j).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = Fintype.card O := by
        rw [← Finset.card_eq_sum_card_fiberwise fun o _ ↦ Finset.mem_univ (σ o), Finset.card_univ]

/-- Matrix-form feasibility for `x : Matrix O J ℝ`: `x` is a binary matrix with unit row sums,
obeys entrywise eligibility `x o j ≤ 1_{elig o j}`, and achieves exact column sums `cap j` on all
non-free targets `j`. -/
def IsAssignMatrixFeasible [Fintype O] [Fintype J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) (x : Matrix O J ℝ) : Prop :=
  PaperLib.UnitCommitment.IsBinaryMatrix x ∧
    (∀ o, PaperLib.UnitCommitment.rowSum x o = 1) ∧
    (∀ o j, x o j ≤ (by classical exact if elig o j then (1 : ℝ) else 0)) ∧
    (∀ j, ¬ free j → PaperLib.UnitCommitment.colSum x j = (cap j : ℝ))

theorem isAssignMatrixFeasible_def [Fintype O] [Fintype J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) (x : Matrix O J ℝ) :
    IsAssignMatrixFeasible elig cap free x =
      (PaperLib.UnitCommitment.IsBinaryMatrix x ∧
        (∀ o, PaperLib.UnitCommitment.rowSum x o = 1) ∧
        (∀ o j, x o j ≤ (by classical exact if elig o j then (1 : ℝ) else 0)) ∧
        (∀ j, ¬ free j → PaperLib.UnitCommitment.colSum x j = (cap j : ℝ))) := rfl

@[simp, grind =]
theorem isAssignMatrixFeasible_iff [Fintype O] [Fintype J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) (x : Matrix O J ℝ) :
    IsAssignMatrixFeasible elig cap free x ↔
      PaperLib.UnitCommitment.IsBinaryMatrix x ∧
        (∀ o, PaperLib.UnitCommitment.rowSum x o = 1) ∧
        (∀ o j, x o j ≤ (by classical exact if elig o j then (1 : ℝ) else 0)) ∧
        (∀ j, ¬ free j → PaperLib.UnitCommitment.colSum x j = (cap j : ℝ)) := Iff.rfl

/-- An assignment indicator matrix `assignIndicator σ` is matrix-feasible if and only if `σ` is
assignment-feasible. -/
theorem isAssignMatrixFeasible_assignIndicator_iff [Fintype O] [Fintype J] [DecidableEq J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) (σ : O → J) :
    IsAssignMatrixFeasible elig cap free (assignIndicator (R := ℝ) σ) ↔
      IsAssignFeasible elig cap free σ := by
  classical
  rw [isAssignMatrixFeasible_iff, isAssignFeasible_iff]
  constructor
  · rintro ⟨_, _, helig, hcap⟩
    refine ⟨fun o ↦ ?_, fun j hj ↦ ?_⟩
    · have hle := helig o (σ o)
      rw [assignIndicator_apply_self] at hle
      by_contra hne
      exact not_le_of_gt zero_lt_one (by simpa [hne] using hle)
    · exact Nat.cast_injective ((colSum_assignIndicator (R := ℝ) σ j).symm.trans (hcap j hj))
  · rintro ⟨helig, hcap⟩
    refine ⟨isBinaryMatrix_assignIndicator σ, rowSum_assignIndicator σ, fun o j ↦ ?_,
      fun j hj ↦ ?_⟩
    · rw [assignIndicator_apply]
      by_cases hij : σ o = j
      · subst hij; simp [helig o]
      · by_cases he : elig o j <;> simp [hij, he]
    · rw [colSum_assignIndicator, hcap j hj]

/-- Equivalence between matrix-form feasibility of `x` and existence of a feasible assignment `σ`
whose indicator matrix equals `x`. -/
theorem isAssignMatrixFeasible_iff_exists_assign [Fintype O] [Fintype J] [DecidableEq J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) (x : Matrix O J ℝ) :
    IsAssignMatrixFeasible elig cap free x ↔
      ∃ σ : O → J, IsAssignFeasible elig cap free σ ∧ assignIndicator (R := ℝ) σ = x := by
  constructor
  · intro hx
    obtain ⟨σ, hσeq, _⟩ := existsUnique_assign_of_isBinaryMatrix_rowSum_eq_one hx.1 hx.2.1
    exact ⟨σ, (isAssignMatrixFeasible_assignIndicator_iff elig cap free σ).mp (hσeq ▸ hx), hσeq⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact (isAssignMatrixFeasible_assignIndicator_iff elig cap free σ).mpr hσ

/-- Any matrix-feasible `x` corresponds to a unique feasible assignment `σ`. -/
theorem existsUnique_assign_of_isAssignMatrixFeasible [Fintype O] [Fintype J] [DecidableEq J]
    {elig : O → J → Prop} {cap : J → ℕ} {free : J → Prop} {x : Matrix O J ℝ}
    (hx : IsAssignMatrixFeasible elig cap free x) :
    ∃! σ : O → J, IsAssignFeasible elig cap free σ ∧ assignIndicator (R := ℝ) σ = x := by
  obtain ⟨σ, hσeq, huniq⟩ := existsUnique_assign_of_isBinaryMatrix_rowSum_eq_one hx.1 hx.2.1
  exact ⟨σ, ⟨(isAssignMatrixFeasible_assignIndicator_iff elig cap free σ).mp (hσeq ▸ hx), hσeq⟩,
    fun σ' hσ' ↦ huniq σ' hσ'.2⟩

end Feasibility

/-! ### Induced aggregated weights and demand conservation -/

section InducedQuantities

variable {O J I : Type*}

/-- Weight/quantity matrix aggregated by target under assignment `σ : O → J`: entry `(i, j)` sums
`w o i` over all items `o` assigned to target `j`. -/
def assignInducedQty [DecidableEq J] [Fintype O] (w : O → I → ℝ) (σ : O → J) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ ∑ o ∈ Finset.univ.filter (fun o ↦ σ o = j), w o i

theorem assignInducedQty_def [DecidableEq J] [Fintype O] (w : O → I → ℝ) (σ : O → J) :
    assignInducedQty w σ =
      Matrix.of fun i j ↦ ∑ o ∈ Finset.univ.filter (fun o ↦ σ o = j), w o i := rfl

@[simp, grind =]
lemma assignInducedQty_apply [DecidableEq J] [Fintype O] (w : O → I → ℝ) (σ : O → J)
    (i : I) (j : J) :
    assignInducedQty w σ i j = ∑ o ∈ Finset.univ.filter (fun o ↦ σ o = j), w o i := rfl

/-- Weight/quantity matrix induced by an assignment matrix `x : Matrix O J ℝ`: entry `(i, j)`
equals `∑ o, w o i * x o j`. -/
def matrixInducedQty [Fintype O] (w : O → I → ℝ) (x : Matrix O J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ ∑ o, w o i * x o j

theorem matrixInducedQty_def [Fintype O] (w : O → I → ℝ) (x : Matrix O J ℝ) :
    matrixInducedQty w x = Matrix.of fun i j ↦ ∑ o, w o i * x o j := rfl

@[simp, grind =]
lemma matrixInducedQty_apply [Fintype O] (w : O → I → ℝ) (x : Matrix O J ℝ) (i : I) (j : J) :
    matrixInducedQty w x i j = ∑ o, w o i * x o j := rfl

/-- `matrixInducedQty w x` coincides with the matrix product `(Matrix.of fun i o ↦ w o i) * x`. -/
theorem matrixInducedQty_eq_mul [Fintype O] (w : O → I → ℝ) (x : Matrix O J ℝ) :
    matrixInducedQty w x = (Matrix.of fun i o ↦ w o i) * x := by
  ext i j
  simp [matrixInducedQty_apply, Matrix.mul_apply]

/-- For an assignment indicator matrix `assignIndicator σ`, `matrixInducedQty` coincides with
`assignInducedQty`. -/
@[simp, grind =]
theorem matrixInducedQty_assignIndicator [Fintype O] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) :
    matrixInducedQty w (assignIndicator (R := ℝ) σ) = assignInducedQty w σ := by
  ext i j
  simp only [matrixInducedQty_apply, assignIndicator_apply, assignInducedQty_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_filter]

/-- **Row-level demand conservation (matrix form)**: whenever every row sum of `x` equals `1`, the
row sum of `matrixInducedQty w x` at index `i` equals total demand `∑ o, w o i`. -/
theorem rowSum_matrixInducedQty [Fintype O] [Fintype J] (w : O → I → ℝ) {x : Matrix O J ℝ}
    (hx : ∀ o, PaperLib.UnitCommitment.rowSum x o = 1) (i : I) :
    PaperLib.UnitCommitment.rowSum (matrixInducedQty w x) i = ∑ o, w o i := by
  rw [PaperLib.UnitCommitment.rowSum_apply]
  calc ∑ j : J, matrixInducedQty w x i j
    _ = ∑ j : J, ∑ o : O, w o i * x o j :=
        Finset.sum_congr rfl fun j _ ↦ matrixInducedQty_apply w x i j
    _ = ∑ o : O, w o i * ∑ j : J, x o j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun o _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ o : O, w o i :=
        Finset.sum_congr rfl fun o _ ↦ by
          rw [← PaperLib.UnitCommitment.rowSum_apply, hx o, mul_one]

/-- **Row-level demand conservation (assignment form)**: the row sum of `assignInducedQty w σ` at
index `i` equals total demand `∑ o, w o i`. -/
theorem rowSum_assignInducedQty [Fintype O] [Fintype J] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) (i : I) :
    PaperLib.UnitCommitment.rowSum (assignInducedQty w σ) i = ∑ o, w o i := by
  rw [← matrixInducedQty_assignIndicator w σ]
  exact rowSum_matrixInducedQty w (rowSum_assignIndicator σ) i

/-- **Global demand conservation (matrix form)**: whenever every row sum of `x` equals `1`, the
grand sum of `matrixInducedQty w x` equals `∑ i, ∑ o, w o i`. -/
theorem grandSum_matrixInducedQty [Fintype O] [Fintype J] [Fintype I]
    (w : O → I → ℝ) {x : Matrix O J ℝ} (hx : ∀ o, PaperLib.UnitCommitment.rowSum x o = 1) :
    PaperLib.UnitCommitment.grandSum (matrixInducedQty w x) = ∑ i, ∑ o, w o i := by
  rw [PaperLib.UnitCommitment.grandSum_eq_sum_rowSum]
  exact Finset.sum_congr rfl fun i _ ↦ rowSum_matrixInducedQty w hx i

/-- **Global demand conservation (assignment form)**: the grand sum of `assignInducedQty w σ`
equals `∑ i, ∑ o, w o i`. -/
theorem grandSum_assignInducedQty [Fintype O] [Fintype J] [Fintype I] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) :
    PaperLib.UnitCommitment.grandSum (assignInducedQty w σ) = ∑ i, ∑ o, w o i := by
  rw [PaperLib.UnitCommitment.grandSum_eq_sum_rowSum]
  exact Finset.sum_congr rfl fun i _ ↦ rowSum_assignInducedQty w σ i

/-- Nonnegative item weights produce entrywise nonnegative `assignInducedQty`. -/
theorem assignInducedQty_nonneg [Fintype O] [DecidableEq J] {w : O → I → ℝ}
    (hw : ∀ o i, 0 ≤ w o i) (σ : O → J) (i : I) (j : J) :
    0 ≤ assignInducedQty w σ i j := by
  rw [assignInducedQty_apply]
  exact Finset.sum_nonneg fun o _ ↦ hw o i

/-- Nonnegative item weights and nonnegative assignment matrix entries produce entrywise
nonnegative `matrixInducedQty`. -/
theorem matrixInducedQty_nonneg [Fintype O] {w : O → I → ℝ} {x : Matrix O J ℝ}
    (hw : ∀ o i, 0 ≤ w o i) (hx : ∀ o j, 0 ≤ x o j) (i : I) (j : J) :
    0 ≤ matrixInducedQty w x i j := by
  rw [matrixInducedQty_apply]
  exact Finset.sum_nonneg fun o _ ↦ mul_nonneg (hw o i) (hx o j)

end InducedQuantities

/-! ### Finite attainment -/

section Attainment

variable {O J α : Type*}

/-- The set of feasible assignments `σ : O → J` is finite whenever `O` and `J` are finite. -/
theorem finite_isAssignFeasible [Fintype O] [Finite J] [DecidableEq J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) :
    {σ : O → J | IsAssignFeasible elig cap free σ}.Finite :=
  Set.toFinite _

/-- The set of matrix-feasible binary matrices `x : Matrix O J ℝ` is finite. -/
theorem finite_isAssignMatrixFeasible [Fintype O] [Fintype J]
    (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop) :
    {x : Matrix O J ℝ | IsAssignMatrixFeasible elig cap free x}.Finite :=
  PaperLib.UnitCommitment.finite_isBinaryMatrix.subset fun x hx ↦
    (isAssignMatrixFeasible_iff elig cap free x).mp hx |>.1

/-- **Finite attainment (assignment form)**: any objective `f : (O → J) → α` into a linear order
attains its global minimum over any nonempty feasible assignment set. -/
theorem exists_min_of_isAssignFeasible [Fintype O] [Finite J] [DecidableEq J] [LinearOrder α]
    {elig : O → J → Prop} {cap : J → ℕ} {free : J → Prop}
    (hne : ∃ σ₀, IsAssignFeasible elig cap free σ₀) (f : (O → J) → α) :
    ∃ σStar, IsAssignFeasible elig cap free σStar ∧
      ∀ σ, IsAssignFeasible elig cap free σ → f σStar ≤ f σ := by
  have hfin : {σ : O → J | IsAssignFeasible elig cap free σ}.Finite :=
    finite_isAssignFeasible elig cap free
  obtain ⟨σ₀, hσ₀⟩ := hne
  obtain ⟨σStar, hσStar, hmin⟩ :=
    Finset.exists_min_image hfin.toFinset f (hfin.toFinset_nonempty.mpr ⟨σ₀, hσ₀⟩)
  exact ⟨σStar, hfin.mem_toFinset.mp hσStar, fun σ hσ ↦ hmin σ (hfin.mem_toFinset.mpr hσ)⟩

/-- **Finite attainment (matrix form)**: any objective `f : Matrix O J ℝ → α` into a linear order
attains its global minimum over any nonempty matrix-feasible set, deduced from
`PaperLib.UnitCommitment.exists_max_of_finite_binary` by order duality. -/
theorem exists_min_of_isAssignMatrixFeasible [Fintype O] [Fintype J] [LinearOrder α]
    {elig : O → J → Prop} {cap : J → ℕ} {free : J → Prop}
    (hne : ∃ x₀, IsAssignMatrixFeasible elig cap free x₀) (f : Matrix O J ℝ → α) :
    ∃ xStar, IsAssignMatrixFeasible elig cap free xStar ∧
      ∀ x, IsAssignMatrixFeasible elig cap free x → f xStar ≤ f x := by
  have hP :
      ∀ x, IsAssignMatrixFeasible elig cap free x → PaperLib.UnitCommitment.IsBinaryMatrix x :=
    fun x hx ↦ (isAssignMatrixFeasible_iff elig cap free x).mp hx |>.1
  obtain ⟨xStar, hxStar, hmax⟩ :=
    PaperLib.UnitCommitment.exists_max_of_finite_binary (α := αᵒᵈ) hP hne (OrderDual.toDual ∘ f)
  exact ⟨xStar, hxStar, fun x hx ↦ hmax x hx⟩

end Attainment

/-! ### Three-target catch-all Hall feasibility and priority greedy constructor -/

section CatchAllHall

/-- Deterministic list-based priority greedy assignment onto `Fin 3` with catch-all target `2`.
To fill `c₀` slots at target `0`, it prioritizes items eligible exclusively for `0` among `{0, 1}`
(`elig o 0 && !elig o 1`) before items eligible for both `0` and `1` (`elig o 0 && elig o 1`); it
then assigns up to `c₁` remaining items eligible for `1` to target `1`, and assigns all remaining
items to `2`. -/
def greedyCatchAllAssign {O : Type*} [DecidableEq O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (L : List O) : O → Fin 3 :=
  let cand0 := (L.filter fun o ↦ elig o 0 && !elig o 1) ++ (L.filter fun o ↦ elig o 0 && elig o 1)
  let assigned0 := cand0.take c₀
  let cand1 := L.filter fun o ↦ elig o 1 && decide (o ∉ assigned0)
  let assigned1 := cand1.take c₁
  fun o ↦ if o ∈ assigned0 then 0 else if o ∈ assigned1 then 1 else 2

theorem greedyCatchAllAssign_def {O : Type*} [DecidableEq O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (L : List O) :
    greedyCatchAllAssign elig c₀ c₁ L =
      (let cand0 :=
        (L.filter fun o ↦ elig o 0 && !elig o 1) ++ (L.filter fun o ↦ elig o 0 && elig o 1)
      let assigned0 := cand0.take c₀
      let cand1 := L.filter fun o ↦ elig o 1 && decide (o ∉ assigned0)
      let assigned1 := cand1.take c₁
      fun o ↦ if o ∈ assigned0 then 0 else if o ∈ assigned1 then 1 else 2) := rfl

lemma greedyCatchAllAssign_apply {O : Type*} [DecidableEq O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (L : List O) (o : O) :
    greedyCatchAllAssign elig c₀ c₁ L o =
      (let cand0 :=
        (L.filter fun o ↦ elig o 0 && !elig o 1) ++ (L.filter fun o ↦ elig o 0 && elig o 1)
      let assigned0 := cand0.take c₀
      let cand1 := L.filter fun o ↦ elig o 1 && decide (o ∉ assigned0)
      let assigned1 := cand1.take c₁
      if o ∈ assigned0 then 0 else if o ∈ assigned1 then 1 else 2) := rfl

@[simp, grind =]
lemma greedyCatchAllAssign_nil {O : Type*} [DecidableEq O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (o : O) :
    greedyCatchAllAssign elig c₀ c₁ [] o = 2 := by
  simp [greedyCatchAllAssign_apply]

@[simp, grind =]
lemma greedyCatchAllAssign_zero_cap {O : Type*} [DecidableEq O]
    (elig : O → Fin 3 → Bool) (L : List O) (o : O) :
    greedyCatchAllAssign elig 0 0 L o = 2 := by
  simp [greedyCatchAllAssign_apply]

private lemma nodup_cand0 {O : Type*} (elig : O → Fin 3 → Bool) {L : List O} (hL : L.Nodup) :
    ((L.filter fun o ↦ elig o 0 && !elig o 1) ++
      (L.filter fun o ↦ elig o 0 && elig o 1)).Nodup := by
  refine List.nodup_append.mpr ⟨hL.filter _, hL.filter _, ?_⟩
  intro o ho0 o' ho1 hne
  subst hne
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at ho0 ho1
  exact absurd ho1.2.2 (by simp [ho0.2.2])

/-- **Sufficiency of the three-target catch-all Hall conditions**: whenever `L` enumerates `O`
without duplicates, every item is eligible for catch-all target `2`, and the three Hall capacity
inequalities hold, `greedyCatchAllAssign elig c₀ c₁ L` is feasible for capacities `![c₀, c₁, 0]`
with `2` as free target. -/
theorem greedyCatchAllAssign_feasible_of_bounds {O : Type*} [Fintype O] [DecidableEq O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (L : List O)
    (hnodup : L.Nodup) (hmem : ∀ o, o ∈ L) (h2 : ∀ o, elig o 2 = true)
    (hc₀ : c₀ ≤ (Finset.univ.filter fun o ↦ elig o 0 = true).card)
    (hc₁ : c₁ ≤ (Finset.univ.filter fun o ↦ elig o 1 = true).card)
    (hc₀₁ : c₀ + c₁ ≤ (Finset.univ.filter fun o ↦ elig o 0 = true ∨ elig o 1 = true).card) :
    IsAssignFeasible (fun o j ↦ elig o j = true) ![c₀, c₁, 0] (· = 2)
      (greedyCatchAllAssign elig c₀ c₁ L) := by
  let L0only := L.filter fun o ↦ elig o 0 && !elig o 1
  let Lboth := L.filter fun o ↦ elig o 0 && elig o 1
  let cand0 := L0only ++ Lboth
  let assigned0 := cand0.take c₀
  let cand1 := L.filter fun o ↦ elig o 1 && decide (o ∉ assigned0)
  let assigned1 := cand1.take c₁
  let σ := greedyCatchAllAssign elig c₀ c₁ L
  have hcand0_nodup : cand0.Nodup := nodup_cand0 elig hnodup
  have hass0_nodup : assigned0.Nodup := hcand0_nodup.take
  have hcand1_nodup : cand1.Nodup := hnodup.filter _
  have hass1_nodup : assigned1.Nodup := hcand1_nodup.take
  have hdisj : ∀ o, o ∈ assigned1 → o ∉ assigned0 := fun o ho1 ↦ by
    have hc1 := List.mem_of_mem_take ho1
    simp only [cand1, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hc1; exact hc1.2.2
  have hσ_eq : ∀ o, σ o = if o ∈ assigned0 then 0 else if o ∈ assigned1 then 1 else 2 :=
    fun o ↦ greedyCatchAllAssign_apply elig c₀ c₁ L o
  have hσ0_iff : ∀ o, σ o = 0 ↔ o ∈ assigned0 := fun o ↦ by
    rw [hσ_eq o]; split_ifs with h0 h1 <;> simp [h0]
  have hσ1_iff : ∀ o, σ o = 1 ↔ o ∈ assigned1 := fun o ↦ by
    rw [hσ_eq o]; split_ifs with h0 h1
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h0 (hdisj o h)⟩
    · simp [h1]
    · simp [h1]
  have hcand0_toFinset : cand0.toFinset = Finset.univ.filter fun o ↦ elig o 0 = true := by
    ext o
    simp only [cand0, L0only, Lboth, List.mem_toFinset, List.mem_append, List.mem_filter,
      Bool.and_eq_true, Bool.not_eq_true', Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.2.1) (fun h' ↦ h'.2.1), fun h0 ↦ ?_⟩
    by_cases h1 : elig o 1 = true
    · exact Or.inr ⟨hmem o, h0, h1⟩
    · exact Or.inl ⟨hmem o, h0, Bool.eq_false_iff.mpr h1⟩
  have hcand0_len : cand0.length = (Finset.univ.filter fun o ↦ elig o 0 = true).card := by
    rw [← List.toFinset_card_of_nodup hcand0_nodup, hcand0_toFinset]
  have hass0_len : assigned0.length = c₀ := by
    simp only [assigned0, List.length_take]; exact Nat.min_eq_left (hc₀.trans_eq hcand0_len.symm)
  have hcand1_toFinset :
      cand1.toFinset = Finset.univ.filter fun o ↦ elig o 1 = true ∧ o ∉ assigned0 := by
    ext o; simp [cand1, List.mem_toFinset, hmem o]
  have hcand1_ge : c₁ ≤ cand1.length := by
    by_cases hle : c₀ ≤ L0only.length
    · have hass0_eq : assigned0 = L0only.take c₀ := by
        simp [assigned0, cand0, List.take_append, Nat.sub_eq_zero_of_le hle]
      have hnone : ∀ o, elig o 1 = true → o ∉ assigned0 := fun o ho1 ho0 ↦ by
        have hm := List.mem_of_mem_take (hass0_eq ▸ ho0)
        simp only [L0only, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
        exact absurd (hm.2.2.symm.trans ho1) (by decide)
      have hcand1_eq : cand1.toFinset = Finset.univ.filter fun o ↦ elig o 1 = true := by
        rw [hcand1_toFinset]; ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnone o h⟩⟩
      rw [← List.toFinset_card_of_nodup hcand1_nodup, hcand1_eq]; exact hc₁
    · have hlt : L0only.length < c₀ := Nat.lt_of_not_ge hle
      have hL0_sub : ∀ o ∈ L0only, o ∈ assigned0 := fun o ho ↦ by
        simp only [assigned0, cand0, List.take_append, List.take_of_length_le hlt.le,
          List.mem_append]; exact Or.inl ho
      have hass0_elig0 : ∀ o ∈ assigned0, elig o 0 = true := fun o ho ↦ by
        have hm : o ∈ cand0.toFinset := List.mem_toFinset.mpr (List.mem_of_mem_take ho)
        rw [hcand0_toFinset] at hm; exact (Finset.mem_filter.mp hm).2
      have hdisj_fs : Disjoint assigned0.toFinset cand1.toFinset :=
        Finset.disjoint_left.mpr fun o ho0 ho1 ↦ by
          rw [hcand1_toFinset, Finset.mem_filter] at ho1; exact ho1.2.2 (List.mem_toFinset.mp ho0)
      have hunion : assigned0.toFinset ∪ cand1.toFinset =
          Finset.univ.filter fun o ↦ elig o 0 = true ∨ elig o 1 = true := by
        ext o
        simp only [Finset.mem_union, List.mem_toFinset, hcand1_toFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (hass0_elig0 o h0)) (fun h1 ↦ Or.inr h1.1), ?_⟩
        rintro (ho0 | ho1)
        · by_cases ha : o ∈ assigned0
          · exact Or.inl ha
          · by_cases h1 : elig o 1 = true
            · exact Or.inr ⟨h1, ha⟩
            · exact absurd (hL0_sub o (by simp [L0only, hmem o, ho0, Bool.eq_false_iff.mpr h1])) ha
        · by_cases ha : o ∈ assigned0
          · exact Or.inl ha
          · exact Or.inr ⟨ho1, ha⟩
      have hsum_card : c₀ + cand1.length =
          (Finset.univ.filter fun o ↦ elig o 0 = true ∨ elig o 1 = true).card := by
        rw [← hass0_len, ← List.toFinset_card_of_nodup hass0_nodup,
          ← List.toFinset_card_of_nodup hcand1_nodup, ← Finset.card_union_of_disjoint hdisj_fs,
          hunion]
      omega
  have hass1_len : assigned1.length = c₁ := by
    simp only [assigned1, List.length_take]; exact Nat.min_eq_left hcand1_ge
  rw [isAssignFeasible_iff]
  refine ⟨fun o ↦ ?_, fun j hj ↦ ?_⟩
  · change elig o (σ o) = true
    match hσval : σ o with
    | 0 =>
      have hm : o ∈ cand0.toFinset :=
        List.mem_toFinset.mpr (List.mem_of_mem_take ((hσ0_iff o).mp hσval))
      rw [hcand0_toFinset, Finset.mem_filter] at hm; exact hm.2
    | 1 =>
      have hm : o ∈ cand1.toFinset :=
        List.mem_toFinset.mpr (List.mem_of_mem_take ((hσ1_iff o).mp hσval))
      rw [hcand1_toFinset, Finset.mem_filter] at hm; exact hm.2.1
    | 2 => exact h2 o
  · match j with
    | 0 =>
      change (Finset.univ.filter fun o ↦ σ o = 0).card = c₀
      have hfilt : (Finset.univ.filter fun o ↦ σ o = 0) = assigned0.toFinset := by
        ext o; simp [hσ0_iff o]
      rw [hfilt, List.toFinset_card_of_nodup hass0_nodup, hass0_len]
    | 1 =>
      change (Finset.univ.filter fun o ↦ σ o = 1).card = c₁
      have hfilt : (Finset.univ.filter fun o ↦ σ o = 1) = assigned1.toFinset := by
        ext o; simp [hσ1_iff o]
      rw [hfilt, List.toFinset_card_of_nodup hass1_nodup, hass1_len]
    | 2 => exact absurd rfl hj

/-- **Necessity of the three-target catch-all Hall conditions**: any feasible assignment for
capacities `![c₀, c₁, 0]` with `2` free forces the three capacity inequalities. -/
theorem bounds_of_isAssignFeasible_fin3 {O : Type*} [Fintype O]
    {elig : O → Fin 3 → Bool} {c₀ c₁ : ℕ} {σ : O → Fin 3}
    (hσ : IsAssignFeasible (fun o j ↦ elig o j = true) ![c₀, c₁, 0] (· = 2) σ) :
    c₀ ≤ (Finset.univ.filter fun o ↦ elig o 0 = true).card ∧
      c₁ ≤ (Finset.univ.filter fun o ↦ elig o 1 = true).card ∧
      c₀ + c₁ ≤ (Finset.univ.filter fun o ↦ elig o 0 = true ∨ elig o 1 = true).card := by
  classical
  rw [isAssignFeasible_iff] at hσ
  rcases hσ with ⟨helig, hcap⟩
  have hc₀_eq : (Finset.univ.filter fun o ↦ σ o = 0).card = c₀ := hcap 0 (by decide)
  have hc₁_eq : (Finset.univ.filter fun o ↦ σ o = 1).card = c₁ := hcap 1 (by decide)
  have hsub0 : (Finset.univ.filter fun o ↦ σ o = 0) ⊆
      Finset.univ.filter fun o ↦ elig o 0 = true := fun o ho ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢; simpa [ho] using helig o
  have hsub1 : (Finset.univ.filter fun o ↦ σ o = 1) ⊆
      Finset.univ.filter fun o ↦ elig o 1 = true := fun o ho ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢; simpa [ho] using helig o
  have hdisj : Disjoint (Finset.univ.filter fun o ↦ σ o = 0)
      (Finset.univ.filter fun o ↦ σ o = 1) := Finset.disjoint_left.mpr fun o h0 h1 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  have hsub01 : (Finset.univ.filter fun o ↦ σ o = 0) ∪ (Finset.univ.filter fun o ↦ σ o = 1) ⊆
      Finset.univ.filter fun o ↦ elig o 0 = true ∨ elig o 1 = true := fun o ho ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ o, (Finset.mem_union.mp ho).elim
      (fun h0 ↦ Or.inl (Finset.mem_filter.mp (hsub0 h0)).2)
      (fun h1 ↦ Or.inr (Finset.mem_filter.mp (hsub1 h1)).2)⟩
  refine ⟨hc₀_eq ▸ Finset.card_le_card hsub0, hc₁_eq ▸ Finset.card_le_card hsub1, ?_⟩
  rw [← hc₀_eq, ← hc₁_eq, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub01

/-- **Exact three-target catch-all Hall characterization**: when every item is eligible for
catch-all target `2`, a feasible assignment for capacities `![c₀, c₁, 0]` exists if and only if
the three Hall capacity inequalities hold. -/
theorem exists_isAssignFeasible_fin3_iff {O : Type*} [Fintype O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (h2 : ∀ o, elig o 2 = true) :
    (∃ σ : O → Fin 3, IsAssignFeasible (fun o j ↦ elig o j = true) ![c₀, c₁, 0] (· = 2) σ) ↔
      c₀ ≤ (Finset.univ.filter fun o ↦ elig o 0 = true).card ∧
        c₁ ≤ (Finset.univ.filter fun o ↦ elig o 1 = true).card ∧
        c₀ + c₁ ≤ (Finset.univ.filter fun o ↦ elig o 0 = true ∨ elig o 1 = true).card := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    exact bounds_of_isAssignFeasible_fin3 hσ
  · rintro ⟨hc₀, hc₁, hc₀₁⟩
    let L : List O := (Finset.univ : Finset O).toList
    exact ⟨greedyCatchAllAssign elig c₀ c₁ L,
      greedyCatchAllAssign_feasible_of_bounds elig c₀ c₁ L
        (Finset.nodup_toList _) (fun o ↦ Finset.mem_toList.mpr (Finset.mem_univ o))
        h2 hc₀ hc₁ hc₀₁⟩

/-- **Exact three-target catch-all Hall characterization (matrix form)**: under catch-all
eligibility `∀ o, elig o 2 = true`, a feasible binary assignment matrix exists if and only if the
three Hall capacity inequalities hold. -/
theorem exists_isAssignMatrixFeasible_fin3_iff {O : Type*} [Fintype O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (h2 : ∀ o, elig o 2 = true) :
    (∃ x : Matrix O (Fin 3) ℝ,
        IsAssignMatrixFeasible (fun o j ↦ elig o j = true) ![c₀, c₁, 0] (· = 2) x) ↔
      c₀ ≤ (Finset.univ.filter fun o ↦ elig o 0 = true).card ∧
        c₁ ≤ (Finset.univ.filter fun o ↦ elig o 1 = true).card ∧
        c₀ + c₁ ≤ (Finset.univ.filter fun o ↦ elig o 0 = true ∨ elig o 1 = true).card := by
  rw [← exists_isAssignFeasible_fin3_iff elig c₀ c₁ h2]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hσ, _⟩ := (isAssignMatrixFeasible_iff_exists_assign _ _ _ x).mp hx
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨assignIndicator (R := ℝ) σ,
      (isAssignMatrixFeasible_assignIndicator_iff _ _ _ σ).mpr hσ⟩

end CatchAllHall

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

/-- Naive priority greedy assignment on `Fin 3` that takes items eligible for both `0` and `1`
before items eligible exclusively for `0` when filling `0`'s capacity `c₀`. -/
def naiveCatchAllAssign {O : Type*} [DecidableEq O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (L : List O) : O → Fin 3 :=
  let cand0 := (L.filter fun o ↦ elig o 0 && elig o 1) ++ (L.filter fun o ↦ elig o 0 && !elig o 1)
  let assigned0 := cand0.take c₀
  let cand1 := L.filter fun o ↦ elig o 1 && decide (o ∉ assigned0)
  let assigned1 := cand1.take c₁
  fun o ↦ if o ∈ assigned0 then 0 else if o ∈ assigned1 then 1 else 2

theorem naiveCatchAllAssign_def {O : Type*} [DecidableEq O]
    (elig : O → Fin 3 → Bool) (c₀ c₁ : ℕ) (L : List O) :
    naiveCatchAllAssign elig c₀ c₁ L =
      (let cand0 :=
        (L.filter fun o ↦ elig o 0 && elig o 1) ++ (L.filter fun o ↦ elig o 0 && !elig o 1)
      let assigned0 := cand0.take c₀
      let cand1 := L.filter fun o ↦ elig o 1 && decide (o ∉ assigned0)
      let assigned1 := cand1.take c₁
      fun o ↦ if o ∈ assigned0 then 0 else if o ∈ assigned1 then 1 else 2) := rfl

/-- Positive witness on `Fin 4 × Fin 3`: `greedyCatchAllAssign` constructs a feasible assignment
for `c₀ = 1, c₁ = 2` even when the `{0, 1}`-eligible item precedes the `0`-only item in `L`, its
indicator matrix is matrix-feasible, and total demand is conserved on positive recipe weights. -/
theorem exists_greedyCatchAllAssign_feasible_fin_four :
    let elig : Fin 4 → Fin 3 → Bool := fun o ↦
      match o with
      | 0 => ![true, true, true]
      | 1 => ![true, false, true]
      | 2 => ![false, true, true]
      | 3 => ![false, false, true]
    let σ := greedyCatchAllAssign elig 1 2 [0, 1, 2, 3]
    let w : Fin 4 → Fin 2 → ℝ := fun o i ↦ ((o.val + i.val + 1 : ℕ) : ℝ)
    IsAssignFeasible (fun o j ↦ elig o j = true) ![1, 2, 0] (· = 2) σ ∧
      IsAssignMatrixFeasible (fun o j ↦ elig o j = true) ![1, 2, 0] (· = 2)
        (assignIndicator (R := ℝ) σ) ∧
      PaperLib.UnitCommitment.grandSum (assignInducedQty w σ) =
        ∑ i : Fin 2, ∑ o : Fin 4, w o i := by
  intro elig σ w
  have hσ : IsAssignFeasible (fun o j ↦ elig o j = true) ![1, 2, 0] (· = 2) σ :=
    greedyCatchAllAssign_feasible_of_bounds elig 1 2 [0, 1, 2, 3]
      (by decide) (fun o ↦ by fin_cases o <;> simp) (fun o ↦ by fin_cases o <;> rfl)
      (by decide) (by decide) (by decide)
  exact ⟨hσ, (isAssignMatrixFeasible_assignIndicator_iff _ _ _ _).mpr hσ,
    grandSum_assignInducedQty _ _⟩

/-- **Sharpness witness for priority order**: on `Fin 2` with `c₀ = 1, c₁ = 1`, one `0`-only order
(`0`) and one `{0, 1}`-eligible order (`1`), `greedyCatchAllAssign` is feasible, whereas the naive
priority `naiveCatchAllAssign` (taking `{0, 1}`-eligible orders before `0`-only orders) fails for
every duplicate-free enumeration `L` of `Fin 2`. -/
theorem exists_greedy_succeeds_naive_fails_fin_two :
    let elig : Fin 2 → Fin 3 → Bool := fun o ↦
      if o = 0 then ![true, false, true] else ![true, true, true]
    IsAssignFeasible (fun o j ↦ elig o j = true) ![1, 1, 0] (· = 2)
        (greedyCatchAllAssign elig 1 1 [0, 1]) ∧
      ∀ L : List (Fin 2), L.Nodup → (∀ o, o ∈ L) →
        ¬ IsAssignFeasible (fun o j ↦ elig o j = true) ![1, 1, 0] (· = 2)
          (naiveCatchAllAssign elig 1 1 L) := by
  intro elig
  refine ⟨greedyCatchAllAssign_feasible_of_bounds elig 1 1 [0, 1]
    (by decide) (fun o ↦ by fin_cases o <;> simp) (fun o ↦ by fin_cases o <;> rfl)
    (by decide) (by decide) (by decide), ?_⟩
  intro L _ hmem hfeas
  have h1_mem : (1 : Fin 2) ∈ L.filter fun o ↦ elig o 0 && elig o 1 :=
    List.mem_filter.mpr ⟨hmem 1, by simp [elig]⟩
  have htake : (L.filter fun o ↦ elig o 0 && elig o 1).take 1 = [(1 : Fin 2)] := by
    cases hflt : L.filter fun o ↦ elig o 0 && elig o 1 with
    | nil => simp [hflt] at h1_mem
    | cons a t =>
      have ha_mem : a ∈ L.filter fun o ↦ elig o 0 && elig o 1 := hflt ▸ List.mem_cons_self
      simp only [List.mem_filter, Bool.and_eq_true] at ha_mem
      have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with rfl | rfl
      · simp [elig] at ha_mem
      · simp
  have hass0_eq :
      ((L.filter fun o ↦ elig o 0 && elig o 1) ++
        (L.filter fun o ↦ elig o 0 && !elig o 1)).take 1 = [(1 : Fin 2)] := by
    rw [List.take_append_of_le_length (Nat.succ_le_of_lt (List.length_pos_of_mem h1_mem)), htake]
  have hcard1 : (Finset.univ.filter fun o : Fin 2 ↦
      naiveCatchAllAssign elig 1 1 L o = 1).card = 1 :=
    (isAssignFeasible_iff _ _ _ _).mp hfeas |>.2 1 (by decide)
  have hfilt_empty :
      (Finset.univ.filter fun o : Fin 2 ↦ naiveCatchAllAssign elig 1 1 L o = 1) = ∅ := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have ho : o = 0 ∨ o = 1 := by omega
    rcases ho with rfl | rfl <;> intro hval
    · rw [naiveCatchAllAssign_def] at hval; dsimp only at hval; rw [hass0_eq] at hval
      split_ifs at hval with h0 h1
      · exact absurd h0 (by decide)
      · exact absurd (List.mem_of_mem_take h1) (by simp [elig])
      · exact absurd hval (by decide)
    · rw [naiveCatchAllAssign_def] at hval; dsimp only at hval; rw [hass0_eq] at hval
      simp at hval
  rw [hfilt_empty, Finset.card_empty] at hcard1
  exact absurd hcard1 (by decide)

/-- **Sharpness witness for the joint Hall bound**: on `Fin 2` with `c₀ = 1, c₁ = 1`, the two
individual capacity bounds hold (`1 ≤ 1` and `1 ≤ 1`), yet `1 + 1 ≤ 1` fails, so no feasible
assignment exists. -/
theorem not_exists_isAssignFeasible_fin_two_of_joint_deficit :
    let elig : Fin 2 → Fin 3 → Bool := fun o ↦
      if o = 0 then ![true, true, true] else ![false, false, true]
    1 ≤ (Finset.univ.filter fun o : Fin 2 ↦ elig o 0 = true).card ∧
      1 ≤ (Finset.univ.filter fun o : Fin 2 ↦ elig o 1 = true).card ∧
      ¬ 1 + 1 ≤
        (Finset.univ.filter fun o : Fin 2 ↦ elig o 0 = true ∨ elig o 1 = true).card ∧
      ¬ ∃ σ : Fin 2 → Fin 3,
        IsAssignFeasible (fun o j ↦ elig o j = true) ![1, 1, 0] (· = 2) σ := by
  intro elig
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [exists_isAssignFeasible_fin3_iff _ _ _ (fun o ↦ by fin_cases o <;> rfl)]
  intro ⟨_, _, h01⟩
  exact absurd h01 (by decide)

end Witnesses

end Optimization
