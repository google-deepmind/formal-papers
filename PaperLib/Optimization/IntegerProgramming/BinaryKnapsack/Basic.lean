module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear 0-1 Binary Knapsack Dynamic Programming

Reusable optimization infrastructure for linear 0-1 binary knapsack optimization and Bellman dynamic
programming over arbitrary real item values `v : Fin n → ℝ` and natural-number weights and
capacities:

1. **Boolean-to-real binary vector correspondence (`PaperLib.Optimization.boolToBinaryVec`,
   `PaperLib.Optimization.binaryVecToBoolEquiv`)**: canonical embedding of `Fin n → Bool` into
   `{x : Fin n → ℝ // IsBinaryVec x}` and its bundled equivalence, identifying Boolean knapsack
   weight, feasibility, and linear objective with real-vector formulations over `IsBinaryVec`.
2. **Binary knapsack problem (`PaperLib.Optimization.knapsackWeight`,
   `PaperLib.Optimization.knapsackValue`, `PaperLib.Optimization.IsBinaryKnapsackFeasible`)**:
   total weight, linear value over `ℝ`, feasibility predicate `knapsackWeight w x ≤ c`, and
   monotonicity in weights and capacity.
3. **Bellman dynamic programming recurrence (`PaperLib.Optimization.knapsackDP`,
   `PaperLib.Optimization.knapsackFinDP`, `PaperLib.Optimization.knapsackDPTable`)**: exact
   forward recurrence `0` at `i = 0`, skipping when `w i > j`, and `max` transition when
   `w i ≤ j`, together with the `(n + 1) × (c + 1)` DP matrix, nonnegativity, and two-way
   monotonicity in items and capacity.
4. **Backtracking reconstruction and Bellman optimality (`PaperLib.Optimization.knapsackBacktrack`,
   `PaperLib.Optimization.knapsackOptChoice`, `PaperLib.Optimization.knapsackOptVec`)**: explicit
   recursive subset reconstruction attaining `knapsackDP w v i j`, universal upper bound
   `sum_le_knapsackDP` for arbitrary real values `v i ∈ ℝ` without nonnegativity assumptions, and
   exact global optimality (`PaperLib.Optimization.knapsackOptChoice_optimal`,
   `PaperLib.Optimization.knapsackOptVec_optimal`).
5. **Unit-scaling invariance and $O(nc)$ complexity (`PaperLib.Optimization.knapsackDP_mul_left`,
   `PaperLib.Optimization.knapsackDPSteps`)**: invariance of DP values, backtracking subsets,
   feasibility, and optimal choices under positive integer unit scaling `k > 0`, exact table cell
   count `(n + 1) * (c + 1)`, and step count `knapsackDPSteps n c = n * (c + 1) ≤ 2 * (n * c)`.

## Main definitions

- **Boolean–binary bridge**: `PaperLib.Optimization.boolToBinaryVec`,
  `PaperLib.Optimization.binaryVecToBool`, `PaperLib.Optimization.binaryVecToBoolEquiv`.
- **Knapsack problem**: `PaperLib.Optimization.knapsackWeight`,
  `PaperLib.Optimization.knapsackValue`, `PaperLib.Optimization.IsBinaryKnapsackFeasible`.
- **Bellman DP & backtracking**: `PaperLib.Optimization.finExtendZero`,
  `PaperLib.Optimization.knapsackDP`, `PaperLib.Optimization.knapsackFinDP`,
  `PaperLib.Optimization.knapsackDPTable`, `PaperLib.Optimization.knapsackBacktrack`,
  `PaperLib.Optimization.knapsackOptChoice`, `PaperLib.Optimization.knapsackOptVec`,
  `PaperLib.Optimization.knapsackDPSteps`.

## Main results

- **Boolean–binary equivalences**: `PaperLib.Optimization.isBinaryVec_boolToBinaryVec`,
  `PaperLib.Optimization.boolToBinaryVec_injective`,
  `PaperLib.Optimization.knapsackWeight_cast_eq_sum_mul`,
  `PaperLib.Optimization.sum_mul_eq_knapsackWeight_of_isBinaryVec`,
  `PaperLib.Optimization.knapsackValue_eq_sum_mul`,
  `PaperLib.Optimization.sum_mul_eq_knapsackValue_of_isBinaryVec`,
  `PaperLib.Optimization.isBinaryKnapsackFeasible_iff_sum_mul_le`,
  `PaperLib.Optimization.isBinaryVec_knapsack_feasible_iff`.
- **Bellman DP monotonicity & optimality**: `PaperLib.Optimization.knapsackDP_nonneg`,
  `PaperLib.Optimization.knapsackDP_mono_items`, `PaperLib.Optimization.knapsackDP_mono_cap`,
  `PaperLib.Optimization.knapsackBacktrack_subset_range`,
  `PaperLib.Optimization.knapsackBacktrack_weight_le`,
  `PaperLib.Optimization.knapsackBacktrack_value_eq`,
  `PaperLib.Optimization.sum_le_knapsackDP`,
  `PaperLib.Optimization.knapsackOptChoice_feasible`,
  `PaperLib.Optimization.knapsackOptChoice_value_eq`,
  `PaperLib.Optimization.knapsackOptChoice_optimal`,
  `PaperLib.Optimization.knapsackOptVec_feasible`,
  `PaperLib.Optimization.knapsackOptVec_value_eq`,
  `PaperLib.Optimization.knapsackOptVec_optimal`.
- **Scaling & complexity**: `PaperLib.Optimization.knapsackDP_mul_left`,
  `PaperLib.Optimization.knapsackBacktrack_mul_left`,
  `PaperLib.Optimization.knapsackFinDP_mul_left`,
  `PaperLib.Optimization.isBinaryKnapsackFeasible_mul_left_iff`,
  `PaperLib.Optimization.knapsackOptChoice_mul_left`,
  `PaperLib.Optimization.knapsackDPSteps_le_two_mul`,
  `PaperLib.Optimization.card_knapsackDPTable_cells`,
  `PaperLib.Optimization.card_knapsackDPTable_cells_le_four_mul`.

## References

- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley (1988),
  DOI `10.1002/9781118627372`.
- S. Martello, D. Pisinger, and P. Toth, *Dynamic Programming and Strong Bounds for the 0-1
  Knapsack Problem*, Management Science 45(3) (1999), 414–424,
  DOI `10.1287/mnsc.45.3.414`.
- E. L. Lawler, *Fast Approximation Algorithms for Knapsack Problems*, Mathematics of Operations
  Research 4(4) (1979), 339–356, DOI `10.1287/moor.4.4.339`.
* Souvik Bhattacharyya, Nisha Singh, Salman Haider, Balaji Nagarajan, Ved Prakash Dwivedi, et
  al., *OPTIMUS: Optimization Productivity Tool for Intelligent Management of Utilizable Space*,
  arXiv:2605.14430 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### Canonical bridge between Boolean choices and real binary vectors -/

section BinaryBridge

/-- Embed a Boolean selection `b : Fin n → Bool` as a real binary vector in `{0, 1}^n`. -/
def boolToBinaryVec {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ := fun i ↦ if b i then 1 else 0

/-- Definitional unfolding lemma for `PaperLib.Optimization.boolToBinaryVec`. -/
lemma boolToBinaryVec_def {n : ℕ} (b : Fin n → Bool) :
    boolToBinaryVec b = fun i ↦ if b i then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.boolToBinaryVec`. -/
@[simp, grind =] lemma boolToBinaryVec_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolToBinaryVec b i = if b i then 1 else 0 := by rfl

/-- The all-`false` Boolean choice embeds to the zero vector. -/
@[simp] theorem boolToBinaryVec_false (n : ℕ) :
    boolToBinaryVec (fun _ : Fin n ↦ false) = 0 := by ext i; simp

/-- The all-`true` Boolean choice embeds to the all-ones vector. -/
@[simp] theorem boolToBinaryVec_true (n : ℕ) :
    boolToBinaryVec (fun _ : Fin n ↦ true) = 1 := by ext i; simp

/-- Every embedded Boolean vector satisfies `IsBinaryVec`. -/
theorem isBinaryVec_boolToBinaryVec {n : ℕ} (b : Fin n → Bool) :
    IsBinaryVec (boolToBinaryVec b) := by
  rw [isBinaryVec_iff]; intro i; rw [boolToBinaryVec_apply]
  split_ifs <;> [exact isBinary_one; exact isBinary_zero]

/-- `boolToBinaryVec` is injective. -/
theorem boolToBinaryVec_injective {n : ℕ} : Function.Injective (boolToBinaryVec (n := n)) := by
  intro b₁ b₂ h; ext i; have hi := congrFun h i; simp only [boolToBinaryVec_apply] at hi
  cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all

/-- Injectivity biconditional for `boolToBinaryVec`. -/
@[simp, grind =] theorem boolToBinaryVec_inj {n : ℕ} {b₁ b₂ : Fin n → Bool} :
    boolToBinaryVec b₁ = boolToBinaryVec b₂ ↔ b₁ = b₂ := boolToBinaryVec_injective.eq_iff

/-- Decode a real vector `x : Fin n → ℝ` into a Boolean selection via `x i = 1`. -/
noncomputable def binaryVecToBool {n : ℕ} (x : Fin n → ℝ) : Fin n → Bool :=
  fun i ↦ @decide (x i = 1) (Classical.propDecidable _)

/-- Definitional unfolding lemma for `PaperLib.Optimization.binaryVecToBool`. -/
lemma binaryVecToBool_def {n : ℕ} (x : Fin n → ℝ) :
    binaryVecToBool x = fun i ↦ @decide (x i = 1) (Classical.propDecidable _) := by rfl

/-- Coordinatewise `true` characterization for `binaryVecToBool`. -/
@[simp, grind =] theorem binaryVecToBool_eq_true_iff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    binaryVecToBool x i = true ↔ x i = 1 := by
  change @decide (x i = 1) (Classical.propDecidable _) = true ↔ x i = 1
  exact decide_eq_true_iff

/-- Coordinatewise `false` characterization for `binaryVecToBool`. -/
@[simp, grind =] theorem binaryVecToBool_eq_false_iff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    binaryVecToBool x i = false ↔ x i ≠ 1 := by
  change @decide (x i = 1) (Classical.propDecidable _) = false ↔ x i ≠ 1
  exact decide_eq_false_iff_not

/-- For a binary vector `x`, `binaryVecToBool x i = false` if and only if `x i = 0`. -/
theorem binaryVecToBool_eq_false_iff_eq_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : IsBinaryVec x) (i : Fin n) : binaryVecToBool x i = false ↔ x i = 0 := by
  rw [binaryVecToBool_eq_false_iff]
  rcases (isBinaryVec_iff.mp hx) i with h0 | h1
  · exact ⟨fun _ ↦ h0, fun _ ↦ by norm_num [h0]⟩
  · exact ⟨fun hne ↦ absurd h1 hne, fun h0 ↦ by norm_num [h1] at h0⟩

/-- Round-trip decoding of `boolToBinaryVec b` recovers `b`. -/
@[simp] theorem binaryVecToBool_boolToBinaryVec {n : ℕ} (b : Fin n → Bool) :
    binaryVecToBool (boolToBinaryVec b) = b := by ext i; cases hb : b i <;> simp [hb]

/-- Round-trip embedding of `binaryVecToBool x` recovers any binary vector `x`. -/
theorem boolToBinaryVec_binaryVecToBool {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    boolToBinaryVec (binaryVecToBool x) = x := by
  ext i; rw [boolToBinaryVec_apply]
  rcases (isBinaryVec_iff.mp hx) i with h0 | h1
  · simp [(binaryVecToBool_eq_false_iff_eq_zero hx i).mpr h0, h0]
  · simp [(binaryVecToBool_eq_true_iff x i).mpr h1, h1]

/-- Bundled equivalence `{x : Fin n → ℝ // IsBinaryVec x} ≃ (Fin n → Bool)`. -/
noncomputable def binaryVecToBoolEquiv {n : ℕ} :
    {x : Fin n → ℝ // IsBinaryVec x} ≃ (Fin n → Bool) where
  toFun x := binaryVecToBool x.val
  invFun b := ⟨boolToBinaryVec b, isBinaryVec_boolToBinaryVec b⟩
  left_inv x := Subtype.ext (boolToBinaryVec_binaryVecToBool x.property)
  right_inv b := binaryVecToBool_boolToBinaryVec b

/-- Forward evaluation of `PaperLib.Optimization.binaryVecToBoolEquiv`. -/
@[simp, grind =] lemma binaryVecToBoolEquiv_apply {n : ℕ} (x : {x : Fin n → ℝ // IsBinaryVec x}) :
    binaryVecToBoolEquiv x = binaryVecToBool x.val := by rfl

/-- Inverse evaluation of `PaperLib.Optimization.binaryVecToBoolEquiv`. -/
@[simp, grind =] lemma binaryVecToBoolEquiv_symm_apply {n : ℕ} (b : Fin n → Bool) :
    binaryVecToBoolEquiv.symm b = ⟨boolToBinaryVec b, isBinaryVec_boolToBinaryVec b⟩ := by rfl

end BinaryBridge

/-! ### Linear binary knapsack definitions and real-vector equivalences -/

section BinaryKnapsackDefs

/-- Total weight `∑ i : Fin n, if x i then w i else 0` of a Boolean item selection `x`. -/
def knapsackWeight {n : ℕ} (w : Fin n → ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then w i else 0

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackWeight`. -/
lemma knapsackWeight_def {n : ℕ} (w : Fin n → ℕ) (x : Fin n → Bool) :
    knapsackWeight w x = ∑ i : Fin n, if x i then w i else 0 := by rfl

/-- The all-`false` selection has weight `0`. -/
@[simp, grind =] lemma knapsackWeight_false {n : ℕ} (w : Fin n → ℕ) :
    knapsackWeight w (fun _ ↦ false) = 0 := by simp [knapsackWeight_def]

/-- The all-`true` selection has weight equal to the sum of all item weights. -/
lemma knapsackWeight_true {n : ℕ} (w : Fin n → ℕ) :
    knapsackWeight w (fun _ ↦ true) = ∑ i : Fin n, w i := by simp [knapsackWeight_def]

/-- Real cast of `knapsackWeight w x` equals `∑ i, (w i : ℝ) * boolToBinaryVec x i`. -/
theorem knapsackWeight_cast_eq_sum_mul {n : ℕ} (w : Fin n → ℕ) (x : Fin n → Bool) :
    (knapsackWeight w x : ℝ) = ∑ i : Fin n, (w i : ℝ) * boolToBinaryVec x i := by
  rw [knapsackWeight_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; cases hx : x i <;> simp [hx]

/-- On any binary vector `y : Fin n → ℝ`, `∑ i, (w i : ℝ) * y i` equals the cast of
`knapsackWeight w (binaryVecToBool y)`. -/
theorem sum_mul_eq_knapsackWeight_of_isBinaryVec {n : ℕ} (w : Fin n → ℕ)
    {y : Fin n → ℝ} (hy : IsBinaryVec y) :
    ∑ i : Fin n, (w i : ℝ) * y i = (knapsackWeight w (binaryVecToBool y) : ℝ) := by
  rw [knapsackWeight_cast_eq_sum_mul, boolToBinaryVec_binaryVecToBool hy]

/-- Total real objective value `∑ i : Fin n, if x i then v i else 0` of a Boolean selection. -/
def knapsackValue {n : ℕ} (v : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if x i then v i else 0

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackValue`. -/
lemma knapsackValue_def {n : ℕ} (v : Fin n → ℝ) (x : Fin n → Bool) :
    knapsackValue v x = ∑ i : Fin n, if x i then v i else 0 := by rfl

/-- The all-`false` selection has objective value `0`. -/
@[simp, grind =] lemma knapsackValue_false {n : ℕ} (v : Fin n → ℝ) :
    knapsackValue v (fun _ ↦ false) = 0 := by simp [knapsackValue_def]

/-- The all-`true` selection has objective value `∑ i, v i`. -/
lemma knapsackValue_true {n : ℕ} (v : Fin n → ℝ) :
    knapsackValue v (fun _ ↦ true) = ∑ i : Fin n, v i := by simp [knapsackValue_def]

/-- `knapsackValue v x` equals the inner product `∑ i, v i * boolToBinaryVec x i`. -/
theorem knapsackValue_eq_sum_mul {n : ℕ} (v : Fin n → ℝ) (x : Fin n → Bool) :
    knapsackValue v x = ∑ i : Fin n, v i * boolToBinaryVec x i := by
  rw [knapsackValue_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; cases hx : x i <;> simp [hx]

/-- On any binary vector `y : Fin n → ℝ`, `∑ i, v i * y i` equals
`knapsackValue v (binaryVecToBool y)`. -/
theorem sum_mul_eq_knapsackValue_of_isBinaryVec {n : ℕ} (v : Fin n → ℝ)
    {y : Fin n → ℝ} (hy : IsBinaryVec y) :
    ∑ i : Fin n, v i * y i = knapsackValue v (binaryVecToBool y) := by
  rw [knapsackValue_eq_sum_mul, boolToBinaryVec_binaryVecToBool hy]

/-- Objective equivalence over the bundled subtype `{y : Fin n → ℝ // IsBinaryVec y}`. -/
theorem knapsackValue_binaryVecToBoolEquiv {n : ℕ} (v : Fin n → ℝ)
    (y : {y : Fin n → ℝ // IsBinaryVec y}) :
    knapsackValue v (binaryVecToBoolEquiv y) = ∑ i : Fin n, v i * y.val i := by
  rw [binaryVecToBoolEquiv_apply, sum_mul_eq_knapsackValue_of_isBinaryVec v y.property]

/-- Linear 0-1 binary knapsack feasibility predicate: `knapsackWeight w x ≤ c`. -/
def IsBinaryKnapsackFeasible {n : ℕ} (w : Fin n → ℕ) (c : ℕ) (x : Fin n → Bool) : Prop :=
  knapsackWeight w x ≤ c

/-- Definitional unfolding lemma for `PaperLib.Optimization.IsBinaryKnapsackFeasible`. -/
lemma isBinaryKnapsackFeasible_def {n : ℕ} (w : Fin n → ℕ) (c : ℕ) (x : Fin n → Bool) :
    IsBinaryKnapsackFeasible w c x = (knapsackWeight w x ≤ c) := by rfl

/-- Biconditional unfolding for `PaperLib.Optimization.IsBinaryKnapsackFeasible`. -/
@[simp, grind =] lemma isBinaryKnapsackFeasible_iff {n : ℕ} (w : Fin n → ℕ) (c : ℕ)
    (x : Fin n → Bool) : IsBinaryKnapsackFeasible w c x ↔ knapsackWeight w x ≤ c := by rfl

/-- The all-`false` selection is always knapsack feasible. -/
theorem isBinaryKnapsackFeasible_false {n : ℕ} (w : Fin n → ℕ) (c : ℕ) :
    IsBinaryKnapsackFeasible w c (fun _ ↦ false) := by simp

/-- A feasible selection has total weight at most `c`. -/
theorem IsBinaryKnapsackFeasible.weight_le {n : ℕ} {w : Fin n → ℕ} {c : ℕ}
    {x : Fin n → Bool} (hx : IsBinaryKnapsackFeasible w c x) : knapsackWeight w x ≤ c := hx

/-- Feasibility is monotone in the knapsack capacity `c`. -/
theorem IsBinaryKnapsackFeasible.mono_cap {n : ℕ} {w : Fin n → ℕ} {c₁ c₂ : ℕ}
    {x : Fin n → Bool} (hc : c₁ ≤ c₂) (hx : IsBinaryKnapsackFeasible w c₁ x) :
    IsBinaryKnapsackFeasible w c₂ x := le_trans hx hc

/-- Feasibility is antitone in the item weight vector `w`. -/
theorem IsBinaryKnapsackFeasible.antitone_weight {n : ℕ} {w₁ w₂ : Fin n → ℕ} {c : ℕ}
    {x : Fin n → Bool} (hw : ∀ i, w₁ i ≤ w₂ i) (hx : IsBinaryKnapsackFeasible w₂ c x) :
    IsBinaryKnapsackFeasible w₁ c x := by
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hx; cases x i <;> simp [hw i]

/-- Real-vector feasibility equivalence for `boolToBinaryVec x`. -/
theorem isBinaryKnapsackFeasible_iff_sum_mul_le {n : ℕ} (w : Fin n → ℕ) (c : ℕ)
    (x : Fin n → Bool) : IsBinaryKnapsackFeasible w c x ↔
      ∑ i : Fin n, (w i : ℝ) * boolToBinaryVec x i ≤ (c : ℝ) := by
  rw [isBinaryKnapsackFeasible_iff, ← knapsackWeight_cast_eq_sum_mul, Nat.cast_le]

/-- Real-vector feasibility equivalence for any binary vector `y : Fin n → ℝ`. -/
theorem isBinaryKnapsackFeasible_binaryVecToBool_iff {n : ℕ} (w : Fin n → ℕ) (c : ℕ)
    {y : Fin n → ℝ} (hy : IsBinaryVec y) : IsBinaryKnapsackFeasible w c (binaryVecToBool y) ↔
      ∑ i : Fin n, (w i : ℝ) * y i ≤ (c : ℝ) := by
  rw [isBinaryKnapsackFeasible_iff, sum_mul_eq_knapsackWeight_of_isBinaryVec w hy, Nat.cast_le]

/-- Equivalence between real `IsBinaryVec` knapsack constraints and Boolean feasibility. -/
theorem isBinaryVec_knapsack_feasible_iff {n : ℕ} (w : Fin n → ℕ) (c : ℕ) (y : Fin n → ℝ) :
    (IsBinaryVec y ∧ ∑ i : Fin n, (w i : ℝ) * y i ≤ (c : ℝ)) ↔
      ∃ x : Fin n → Bool, boolToBinaryVec x = y ∧ IsBinaryKnapsackFeasible w c x := by
  constructor
  · rintro ⟨hy, hle⟩
    exact ⟨binaryVecToBool y, boolToBinaryVec_binaryVecToBool hy,
      (isBinaryKnapsackFeasible_binaryVecToBool_iff w c hy).mpr hle⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨isBinaryVec_boolToBinaryVec x, (isBinaryKnapsackFeasible_iff_sum_mul_le w c x).mp hx⟩

/-- Real-vector feasibility equivalence over `{y : Fin n → ℝ // IsBinaryVec y}`. -/
theorem isBinaryVec_knapsack_feasible_equiv_iff {n : ℕ} (w : Fin n → ℕ) (c : ℕ)
    (y : {y : Fin n → ℝ // IsBinaryVec y}) :
    ∑ i : Fin n, (w i : ℝ) * y.val i ≤ (c : ℝ) ↔
      IsBinaryKnapsackFeasible w c (binaryVecToBoolEquiv y) :=
  (isBinaryKnapsackFeasible_binaryVecToBool_iff w c y.property).symm

end BinaryKnapsackDefs

/-! ### Bellman dynamic programming recurrence, table, and monotonicity -/

section BellmanDP

/-- Zero-padded extension of a finite `Fin n`-indexed function `f : Fin n → α` to `ℕ → α`. -/
def finExtendZero {α : Type*} [Zero α] {n : ℕ} (f : Fin n → α) (k : ℕ) : α :=
  if h : k < n then f ⟨k, h⟩ else 0

/-- Definitional unfolding lemma for `PaperLib.Optimization.finExtendZero`. -/
lemma finExtendZero_def {α : Type*} [Zero α] {n : ℕ} (f : Fin n → α) (k : ℕ) :
    finExtendZero f k = if h : k < n then f ⟨k, h⟩ else 0 := by rfl

/-- Evaluation of `finExtendZero` inside `k < n`. -/
@[simp, grind =] lemma finExtendZero_of_lt {α : Type*} [Zero α] {n : ℕ} (f : Fin n → α) {k : ℕ}
    (hk : k < n) : finExtendZero f k = f ⟨k, hk⟩ := by simp [finExtendZero_def, hk]

/-- Evaluation of `finExtendZero` at indices `n ≤ k`. -/
@[simp, grind =] lemma finExtendZero_of_le {α : Type*} [Zero α] {n : ℕ} (f : Fin n → α) {k : ℕ}
    (hk : n ≤ k) : finExtendZero f k = 0 := by simp [finExtendZero_def, Nat.not_lt.mpr hk]

/-- Evaluation of `finExtendZero` at `(i : Fin n).val`. -/
lemma finExtendZero_fin {α : Type*} [Zero α] {n : ℕ} (f : Fin n → α) (i : Fin n) :
    finExtendZero f i.val = f i := by rw [finExtendZero_of_lt f i.isLt]

/-- Bellman dynamic programming recurrence for 0-1 binary knapsack over weights `w : ℕ → ℕ` and
arbitrary real values `v : ℕ → ℝ`: `knapsackDP w v i j` is the maximum value achievable using
items in `{0, ..., i - 1}` of total weight at most `j`. -/
noncomputable def knapsackDP (w : ℕ → ℕ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | i + 1, j =>
    if w i ≤ j then max (knapsackDP w v i j) (knapsackDP w v i (j - w i) + v i)
    else knapsackDP w v i j

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackDP`. -/
lemma knapsackDP_def (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    knapsackDP w v i j = match i with
      | 0 => 0
      | i' + 1 =>
        if w i' ≤ j then max (knapsackDP w v i' j) (knapsackDP w v i' (j - w i') + v i')
        else knapsackDP w v i' j := by cases i <;> rfl

/-- Base case `i = 0` of `knapsackDP`. -/
@[simp, grind =] lemma knapsackDP_zero (w : ℕ → ℕ) (v : ℕ → ℝ) (j : ℕ) :
    knapsackDP w v 0 j = 0 := by rfl

/-- Step equation for `knapsackDP` when `w i ≤ j`. -/
lemma knapsackDP_succ_of_le (w : ℕ → ℕ) (v : ℕ → ℝ) {i j : ℕ} (hw : w i ≤ j) :
    knapsackDP w v (i + 1) j =
      max (knapsackDP w v i j) (knapsackDP w v i (j - w i) + v i) := by
  change (if w i ≤ j then _ else _) = _; exact ite_eq_left hw

/-- Step equation for `knapsackDP` when `j < w i`. -/
lemma knapsackDP_succ_of_gt (w : ℕ → ℕ) (v : ℕ → ℝ) {i j : ℕ} (hw : j < w i) :
    knapsackDP w v (i + 1) j = knapsackDP w v i j := by
  change (if w i ≤ j then _ else _) = _; exact ite_eq_right (Nat.not_le.mpr hw)

/-- Congruence: `knapsackDP w v i j` depends on `w` and `v` only on indices `< i`. -/
theorem knapsackDP_congr {w₁ w₂ : ℕ → ℕ} {v₁ v₂ : ℕ → ℝ} {i : ℕ}
    (hw : ∀ k < i, w₁ k = w₂ k) (hv : ∀ k < i, v₁ k = v₂ k) (j : ℕ) :
    knapsackDP w₁ v₁ i j = knapsackDP w₂ v₂ i j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have hw_lt : ∀ k < i, w₁ k = w₂ k := fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hv_lt : ∀ k < i, v₁ k = v₂ k := fun k hk ↦ hv k (Nat.lt_succ_of_lt hk)
    have hwi : w₁ i = w₂ i := hw i (Nat.lt_succ_self i)
    have hvi : v₁ i = v₂ i := hv i (Nat.lt_succ_self i)
    by_cases h : w₁ i ≤ j
    · rw [knapsackDP_succ_of_le w₁ v₁ h, knapsackDP_succ_of_le w₂ v₂ (hwi ▸ h),
        ih hw_lt hv_lt j, ih hw_lt hv_lt (j - w₁ i), hwi, hvi]
    · have hlt1 : j < w₁ i := Nat.lt_of_not_le h
      rw [knapsackDP_succ_of_gt w₁ v₁ hlt1, knapsackDP_succ_of_gt w₂ v₂ (hwi ▸ hlt1),
        ih hw_lt hv_lt j]

/-- One-step item monotonicity: `knapsackDP w v i j ≤ knapsackDP w v (i + 1) j`. -/
theorem knapsackDP_le_succ_items (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    knapsackDP w v i j ≤ knapsackDP w v (i + 1) j := by
  by_cases h : w i ≤ j
  · rw [knapsackDP_succ_of_le w v h]; exact le_max_left _ _
  · rw [knapsackDP_succ_of_gt w v (Nat.lt_of_not_le h)]

/-- Item-count monotonicity of `knapsackDP` for arbitrary real values `v : ℕ → ℝ`. -/
theorem knapsackDP_mono_items (w : ℕ → ℕ) (v : ℕ → ℝ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (j : ℕ) :
    knapsackDP w v i₁ j ≤ knapsackDP w v i₂ j := by
  induction hi with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (knapsackDP_le_succ_items w v _ j)

/-- Nonnegativity of `knapsackDP` for arbitrary real item values `v : ℕ → ℝ`. -/
theorem knapsackDP_nonneg (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) : 0 ≤ knapsackDP w v i j := by
  simpa only [knapsackDP_zero] using knapsackDP_mono_items w v (Nat.zero_le i) j

/-- Capacity monotonicity of `knapsackDP` for arbitrary real item values `v : ℕ → ℝ`. -/
theorem knapsackDP_mono_cap (w : ℕ → ℕ) (v : ℕ → ℝ) (i : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    knapsackDP w v i j₁ ≤ knapsackDP w v i j₂ := by
  induction i generalizing j₁ j₂ with
  | zero => simp
  | succ i ih =>
    by_cases h1 : w i ≤ j₁
    · rw [knapsackDP_succ_of_le w v h1, knapsackDP_succ_of_le w v (le_trans h1 hj)]
      exact max_le_max (ih hj) (add_le_add (ih (Nat.sub_le_sub_right hj (w i))) le_rfl)
    · rw [knapsackDP_succ_of_gt w v (Nat.lt_of_not_le h1)]
      exact le_trans (ih hj) (knapsackDP_le_succ_items w v i j₂)

/-- Finite-index wrapper for `knapsackDP` using zero-padded `Fin n` weights and values. -/
noncomputable def knapsackFinDP {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (i j : ℕ) : ℝ :=
  knapsackDP (finExtendZero w) (finExtendZero v) i j

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackFinDP`. -/
lemma knapsackFinDP_def {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (i j : ℕ) :
    knapsackFinDP w v i j = knapsackDP (finExtendZero w) (finExtendZero v) i j := by rfl

/-- Base case `i = 0` of `knapsackFinDP`. -/
@[simp, grind =] lemma knapsackFinDP_zero {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (j : ℕ) :
    knapsackFinDP w v 0 j = 0 := by rfl

/-- Step equation for `knapsackFinDP` when `i < n` and `w ⟨i, hi⟩ ≤ j`. -/
lemma knapsackFinDP_succ_of_le {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) {i j : ℕ}
    (hi : i < n) (hw : w ⟨i, hi⟩ ≤ j) : knapsackFinDP w v (i + 1) j =
      max (knapsackFinDP w v i j) (knapsackFinDP w v i (j - w ⟨i, hi⟩) + v ⟨i, hi⟩) := by
  rw [knapsackFinDP_def, knapsackDP_succ_of_le _ _ (by simpa [hi] using hw)]
  simp [knapsackFinDP_def, hi]

/-- Step equation for `knapsackFinDP` when `i < n` and `j < w ⟨i, hi⟩`. -/
lemma knapsackFinDP_succ_of_gt {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) {i j : ℕ}
    (hi : i < n) (hw : j < w ⟨i, hi⟩) : knapsackFinDP w v (i + 1) j = knapsackFinDP w v i j := by
  rw [knapsackFinDP_def, knapsackDP_succ_of_gt _ _ (by simpa [hi] using hw), knapsackFinDP_def]

/-- Nonnegativity of `knapsackFinDP` for arbitrary real values `v : Fin n → ℝ`. -/
theorem knapsackFinDP_nonneg {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (i j : ℕ) :
    0 ≤ knapsackFinDP w v i j := knapsackDP_nonneg _ _ i j

/-- Item-count monotonicity of `knapsackFinDP`. -/
theorem knapsackFinDP_mono_items {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (j : ℕ) :
    knapsackFinDP w v i₁ j ≤ knapsackFinDP w v i₂ j := knapsackDP_mono_items _ _ hi j

/-- Capacity monotonicity of `knapsackFinDP`. -/
theorem knapsackFinDP_mono_cap {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (i : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    knapsackFinDP w v i j₁ ≤ knapsackFinDP w v i j₂ := knapsackDP_mono_cap _ _ i hj

/-- Explicit `(n + 1) × (c + 1)` Bellman DP matrix for items `0, ..., n - 1` and capacities
`0, ..., c`. -/
noncomputable def knapsackDPTable {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    Matrix (Fin (n + 1)) (Fin (c + 1)) ℝ := Matrix.of fun i j ↦ knapsackFinDP w v i.val j.val

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackDPTable`. -/
lemma knapsackDPTable_def {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    knapsackDPTable w v c = Matrix.of fun i j ↦ knapsackFinDP w v i.val j.val := by rfl

/-- Entrywise evaluation of `PaperLib.Optimization.knapsackDPTable`. -/
@[simp, grind =] lemma knapsackDPTable_apply {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ)
    (i : Fin (n + 1)) (j : Fin (c + 1)) :
    knapsackDPTable w v c i j = knapsackFinDP w v i.val j.val := by rfl

/-- Row `0` of `knapsackDPTable` vanishes identically. -/
lemma knapsackDPTable_zero_row {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ)
    (j : Fin (c + 1)) : knapsackDPTable w v c 0 j = 0 := by simp

/-- Bottom-right entry of `knapsackDPTable` equals `knapsackFinDP w v n c`. -/
lemma knapsackDPTable_last {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    knapsackDPTable w v c (Fin.last n) (Fin.last c) = knapsackFinDP w v n c := by simp

end BellmanDP

/-! ### Backtracking reconstruction and Bellman optimality -/

section BacktrackingAndOptimality

/-- Explicit recursive backtracking reconstruction producing a subset of `{0, ..., i - 1}` of
total weight at most `j` that attains `knapsackDP w v i j`. -/
noncomputable def knapsackBacktrack (w : ℕ → ℕ) (v : ℕ → ℝ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | i + 1, j =>
    @ite (Finset ℕ) (w i ≤ j ∧ knapsackDP w v i j < knapsackDP w v i (j - w i) + v i)
      (Classical.propDecidable _)
      (insert i (knapsackBacktrack w v i (j - w i))) (knapsackBacktrack w v i j)

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackBacktrack`. -/
lemma knapsackBacktrack_def (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    knapsackBacktrack w v i j = match i with
      | 0 => ∅
      | i' + 1 =>
        @ite (Finset ℕ) (w i' ≤ j ∧ knapsackDP w v i' j < knapsackDP w v i' (j - w i') + v i')
          (Classical.propDecidable _)
          (insert i' (knapsackBacktrack w v i' (j - w i')))
          (knapsackBacktrack w v i' j) := by cases i <;> rfl

/-- Base case `i = 0` of `knapsackBacktrack`. -/
@[simp, grind =] lemma knapsackBacktrack_zero (w : ℕ → ℕ) (v : ℕ → ℝ) (j : ℕ) :
    knapsackBacktrack w v 0 j = ∅ := by rfl

/-- Take-branch step of `knapsackBacktrack` when `w i ≤ j` and taking `i` improves `knapsackDP`. -/
lemma knapsackBacktrack_succ_take (w : ℕ → ℕ) (v : ℕ → ℝ) {i j : ℕ}
    (hw : w i ≤ j) (hv : knapsackDP w v i j < knapsackDP w v i (j - w i) + v i) :
    knapsackBacktrack w v (i + 1) j = insert i (knapsackBacktrack w v i (j - w i)) := by
  change @ite (Finset ℕ) _ (Classical.propDecidable _) _ _ = _; exact ite_eq_left ⟨hw, hv⟩

/-- Skip-branch step of `knapsackBacktrack` when `j < w i`. -/
lemma knapsackBacktrack_succ_skip_of_lt (w : ℕ → ℕ) (v : ℕ → ℝ) {i j : ℕ} (hw : j < w i) :
    knapsackBacktrack w v (i + 1) j = knapsackBacktrack w v i j := by
  change @ite (Finset ℕ) _ (Classical.propDecidable _) _ _ = _
  exact ite_eq_right fun h ↦ absurd h.1 (Nat.not_le.mpr hw)

/-- Skip-branch step of `knapsackBacktrack` when taking `i` does not improve `knapsackDP`. -/
lemma knapsackBacktrack_succ_skip_of_le (w : ℕ → ℕ) (v : ℕ → ℝ) {i j : ℕ}
    (hv : knapsackDP w v i (j - w i) + v i ≤ knapsackDP w v i j) :
    knapsackBacktrack w v (i + 1) j = knapsackBacktrack w v i j := by
  change @ite (Finset ℕ) _ (Classical.propDecidable _) _ _ = _
  exact ite_eq_right fun h ↦ absurd h.2 (not_lt_of_ge hv)

/-- Congruence: `knapsackBacktrack w v i j` depends on `w` and `v` only on indices `< i`. -/
theorem knapsackBacktrack_congr {w₁ w₂ : ℕ → ℕ} {v₁ v₂ : ℕ → ℝ} {i : ℕ}
    (hw : ∀ k < i, w₁ k = w₂ k) (hv : ∀ k < i, v₁ k = v₂ k) (j : ℕ) :
    knapsackBacktrack w₁ v₁ i j = knapsackBacktrack w₂ v₂ i j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have hw_lt : ∀ k < i, w₁ k = w₂ k := fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hv_lt : ∀ k < i, v₁ k = v₂ k := fun k hk ↦ hv k (Nat.lt_succ_of_lt hk)
    have hwi : w₁ i = w₂ i := hw i (Nat.lt_succ_self i)
    have hvi : v₁ i = v₂ i := hv i (Nat.lt_succ_self i)
    have hdp_j := knapsackDP_congr hw_lt hv_lt j
    have hdp_sub : knapsackDP w₁ v₁ i (j - w₁ i) = knapsackDP w₂ v₂ i (j - w₂ i) := by
      rw [hwi]; exact knapsackDP_congr hw_lt hv_lt (j - w₂ i)
    by_cases hle : w₁ i ≤ j
    · by_cases hlt : knapsackDP w₁ v₁ i j < knapsackDP w₁ v₁ i (j - w₁ i) + v₁ i
      · have hlt2 : knapsackDP w₂ v₂ i j < knapsackDP w₂ v₂ i (j - w₂ i) + v₂ i := by
          rwa [← hdp_j, ← hdp_sub, ← hvi]
        rw [knapsackBacktrack_succ_take w₁ v₁ hle hlt,
          knapsackBacktrack_succ_take w₂ v₂ (hwi ▸ hle) hlt2, hwi, ih hw_lt hv_lt (j - w₂ i)]
      · have hge1 := le_of_not_gt hlt
        have hge2 : knapsackDP w₂ v₂ i (j - w₂ i) + v₂ i ≤ knapsackDP w₂ v₂ i j := by
          rwa [← hdp_j, ← hdp_sub, ← hvi]
        rw [knapsackBacktrack_succ_skip_of_le w₁ v₁ hge1,
          knapsackBacktrack_succ_skip_of_le w₂ v₂ hge2, ih hw_lt hv_lt j]
    · have hlt1 : j < w₁ i := Nat.lt_of_not_le hle
      rw [knapsackBacktrack_succ_skip_of_lt w₁ v₁ hlt1,
        knapsackBacktrack_succ_skip_of_lt w₂ v₂ (hwi ▸ hlt1), ih hw_lt hv_lt j]

/-- Every index in `knapsackBacktrack w v i j` lies in `Finset.range i`. -/
theorem knapsackBacktrack_subset_range (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    knapsackBacktrack w v i j ⊆ Finset.range i := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    by_cases hw : w i ≤ j
    · by_cases hv : knapsackDP w v i j < knapsackDP w v i (j - w i) + v i
      · rw [knapsackBacktrack_succ_take w v hw hv]
        exact Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i),
          Finset.Subset.trans (ih (j - w i)) (Finset.range_mono (Nat.le_succ i))⟩
      · rw [knapsackBacktrack_succ_skip_of_le w v (le_of_not_gt hv)]
        exact Finset.Subset.trans (ih j) (Finset.range_mono (Nat.le_succ i))
    · rw [knapsackBacktrack_succ_skip_of_lt w v (Nat.lt_of_not_le hw)]
      exact Finset.Subset.trans (ih j) (Finset.range_mono (Nat.le_succ i))

private lemma notMem_knapsackBacktrack_self (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    i ∉ knapsackBacktrack w v i j := fun h ↦
  Finset.notMem_range_self (knapsackBacktrack_subset_range w v i j h)

/-- The backtracking subset has total weight at most `j`. -/
theorem knapsackBacktrack_weight_le (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    ∑ k ∈ knapsackBacktrack w v i j, w k ≤ j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    by_cases hw : w i ≤ j
    · by_cases hv : knapsackDP w v i j < knapsackDP w v i (j - w i) + v i
      · rw [knapsackBacktrack_succ_take w v hw hv,
          Finset.sum_insert (notMem_knapsackBacktrack_self w v i (j - w i))]
        have hih := ih (j - w i); omega
      · rw [knapsackBacktrack_succ_skip_of_le w v (le_of_not_gt hv)]; exact ih j
    · rw [knapsackBacktrack_succ_skip_of_lt w v (Nat.lt_of_not_le hw)]; exact ih j

/-- Exact DP value attainment by `knapsackBacktrack` for arbitrary real values `v : ℕ → ℝ`. -/
theorem knapsackBacktrack_value_eq (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    ∑ k ∈ knapsackBacktrack w v i j, v k = knapsackDP w v i j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    by_cases hw : w i ≤ j
    · by_cases hv : knapsackDP w v i j < knapsackDP w v i (j - w i) + v i
      · rw [knapsackBacktrack_succ_take w v hw hv,
          Finset.sum_insert (notMem_knapsackBacktrack_self w v i (j - w i)),
          knapsackDP_succ_of_le w v hw, max_eq_right hv.le, ih (j - w i), add_comm]
      · have hle := le_of_not_gt hv
        rw [knapsackBacktrack_succ_skip_of_le w v hle, knapsackDP_succ_of_le w v hw,
          max_eq_left hle, ih j]
    · have hlt := Nat.lt_of_not_le hw
      rw [knapsackBacktrack_succ_skip_of_lt w v hlt, knapsackDP_succ_of_gt w v hlt, ih j]

/-- Universal Bellman upper bound: for arbitrary real values `v : ℕ → ℝ`, every subset
`S ⊆ Finset.range i` of weight at most `j` has value at most `knapsackDP w v i j`. -/
theorem sum_le_knapsackDP (w : ℕ → ℕ) (v : ℕ → ℝ) {i j : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range i) (hw : ∑ k ∈ S, w k ≤ j) :
    ∑ k ∈ S, v k ≤ knapsackDP w v i j := by
  induction i generalizing j S with
  | zero => obtain rfl : S = ∅ := Finset.subset_empty.mp (by simpa using hS); simp
  | succ i ih =>
    by_cases hi : i ∈ S
    · have hSub : S.erase i ⊆ Finset.range i := fun k hk ↦ by
        rcases Finset.mem_erase.mp hk with ⟨hkne, hkS⟩
        have hlt := Finset.mem_range.mp (hS hkS); exact Finset.mem_range.mpr (by omega)
      have hw_sum := Finset.add_sum_erase S w hi
      have hwi : w i ≤ j := by omega
      have hw_erase : ∑ k ∈ S.erase i, w k ≤ j - w i := by omega
      have hv_sum := Finset.add_sum_erase S v hi
      have hih := ih hSub hw_erase
      rw [knapsackDP_succ_of_le w v hwi]; exact le_trans (by linarith) (le_max_right _ _)
    · have hSub : S ⊆ Finset.range i := fun k hk ↦ by
        have hlt := Finset.mem_range.mp (hS hk)
        have hne : k ≠ i := fun h ↦ hi (h ▸ hk)
        exact Finset.mem_range.mpr (by omega)
      exact le_trans (ih hSub hw) (knapsackDP_le_succ_items w v i j)

/-- Optimal Boolean item selection reconstructed by Bellman backtracking for a `Fin n` knapsack
instance `(w, v, c)`. -/
noncomputable def knapsackOptChoice {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    Fin n → Bool :=
  let S := knapsackBacktrack (finExtendZero w) (finExtendZero v) n c
  fun i ↦ decide (i.val ∈ S)

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackOptChoice`. -/
lemma knapsackOptChoice_def {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    knapsackOptChoice w v c = fun i : Fin n ↦
      decide (i.val ∈ knapsackBacktrack (finExtendZero w) (finExtendZero v) n c) := by
  rfl

/-- Membership characterization of `PaperLib.Optimization.knapsackOptChoice`. -/
@[simp, grind =] lemma knapsackOptChoice_apply_eq_true_iff {n : ℕ} (w : Fin n → ℕ)
    (v : Fin n → ℝ) (c : ℕ) (i : Fin n) : knapsackOptChoice w v c i = true ↔
      i.val ∈ knapsackBacktrack (finExtendZero w) (finExtendZero v) n c := by
  simp [knapsackOptChoice_def]

private def selectedIndices {n : ℕ} (x : Fin n → Bool) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).map ⟨Fin.val, Fin.val_injective⟩

private lemma selectedIndices_subset_range {n : ℕ} (x : Fin n → Bool) :
    selectedIndices x ⊆ Finset.range n := by
  intro k hk
  simp only [selectedIndices, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hk
  rcases hk with ⟨i, _, rfl⟩; exact Finset.mem_range.mpr i.isLt

private lemma sum_selectedIndices_finExtendZero {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin n → α) (x : Fin n → Bool) :
    ∑ k ∈ selectedIndices x, finExtendZero f k = ∑ i : Fin n, if x i then f i else 0 := by
  rw [selectedIndices, Finset.sum_map]; simp [Finset.sum_filter]

private lemma selectedIndices_knapsackOptChoice {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (c : ℕ) : selectedIndices (knapsackOptChoice w v c) =
      knapsackBacktrack (finExtendZero w) (finExtendZero v) n c := by
  ext k
  simp only [selectedIndices, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, knapsackOptChoice_apply_eq_true_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hk
    have hkn := Finset.mem_range.mp
      (knapsackBacktrack_subset_range (finExtendZero w) (finExtendZero v) n c hk)
    exact ⟨⟨k, hkn⟩, hk, rfl⟩

/-- Every feasible Boolean selection has value at most `knapsackFinDP w v n c`. -/
theorem knapsackValue_le_knapsackFinDP {n : ℕ} {w : Fin n → ℕ} {c : ℕ} {v : Fin n → ℝ}
    {x : Fin n → Bool} (hx : IsBinaryKnapsackFeasible w c x) :
    knapsackValue v x ≤ knapsackFinDP w v n c := by
  rw [knapsackValue_def, ← sum_selectedIndices_finExtendZero v x, knapsackFinDP_def]
  apply sum_le_knapsackDP (finExtendZero w) (finExtendZero v) (selectedIndices_subset_range x)
  rw [sum_selectedIndices_finExtendZero w x]; exact hx.weight_le

/-- The backtracking selection `knapsackOptChoice w v c` is binary knapsack feasible. -/
theorem knapsackOptChoice_feasible {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    IsBinaryKnapsackFeasible w c (knapsackOptChoice w v c) := by
  rw [isBinaryKnapsackFeasible_iff, knapsackWeight_def, ← sum_selectedIndices_finExtendZero w,
    selectedIndices_knapsackOptChoice]
  exact knapsackBacktrack_weight_le (finExtendZero w) (finExtendZero v) n c

/-- `knapsackOptChoice w v c` attains the exact DP objective `knapsackFinDP w v n c`. -/
theorem knapsackOptChoice_value_eq {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    knapsackValue v (knapsackOptChoice w v c) = knapsackFinDP w v n c := by
  rw [knapsackValue_def, ← sum_selectedIndices_finExtendZero v, selectedIndices_knapsackOptChoice,
    knapsackFinDP_def]
  exact knapsackBacktrack_value_eq (finExtendZero w) (finExtendZero v) n c

/-- Global optimality of `knapsackOptChoice w v c` over all feasible Boolean selections, with no
nonnegativity assumption on `v`. -/
theorem knapsackOptChoice_optimal {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ)
    {x : Fin n → Bool} (hx : IsBinaryKnapsackFeasible w c x) :
    knapsackValue v x ≤ knapsackValue v (knapsackOptChoice w v c) := by
  rw [knapsackOptChoice_value_eq]; exact knapsackValue_le_knapsackFinDP hx

/-- Real `{0, 1}^n` binary vector reconstructed by `knapsackOptChoice w v c`. -/
noncomputable def knapsackOptVec {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) : Fin n → ℝ :=
  boolToBinaryVec (knapsackOptChoice w v c)

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackOptVec`. -/
lemma knapsackOptVec_def {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    knapsackOptVec w v c = boolToBinaryVec (knapsackOptChoice w v c) := by rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.knapsackOptVec`. -/
@[simp, grind =] lemma knapsackOptVec_apply {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ)
    (i : Fin n) : knapsackOptVec w v c i = if knapsackOptChoice w v c i then 1 else 0 := by rfl

/-- `knapsackOptVec w v c` is a binary vector in `{0, 1}^n`. -/
theorem isBinaryVec_knapsackOptVec {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    IsBinaryVec (knapsackOptVec w v c) := isBinaryVec_boolToBinaryVec (knapsackOptChoice w v c)

/-- `knapsackOptVec w v c` satisfies the real linear capacity constraint `≤ c`. -/
theorem knapsackOptVec_feasible {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    ∑ i : Fin n, (w i : ℝ) * knapsackOptVec w v c i ≤ (c : ℝ) :=
  (isBinaryKnapsackFeasible_iff_sum_mul_le w c (knapsackOptChoice w v c)).mp
    (knapsackOptChoice_feasible w v c)

/-- `knapsackOptVec w v c` achieves the exact DP value `knapsackFinDP w v n c`. -/
theorem knapsackOptVec_value_eq {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ) :
    ∑ i : Fin n, v i * knapsackOptVec w v c i = knapsackFinDP w v n c := by
  rw [knapsackOptVec_def, ← knapsackValue_eq_sum_mul, knapsackOptChoice_value_eq]

/-- Global optimality of `knapsackOptVec w v c` over all feasible real binary vectors
`IsBinaryVec y` satisfying `∑ i, (w i : ℝ) * y i ≤ (c : ℝ)`. -/
theorem knapsackOptVec_optimal {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (c : ℕ)
    {y : Fin n → ℝ} (hy : IsBinaryVec y) (hcap : ∑ i : Fin n, (w i : ℝ) * y i ≤ (c : ℝ)) :
    ∑ i : Fin n, v i * y i ≤ ∑ i : Fin n, v i * knapsackOptVec w v c i := by
  rw [sum_mul_eq_knapsackValue_of_isBinaryVec v hy, knapsackOptVec_def, ← knapsackValue_eq_sum_mul]
  exact knapsackOptChoice_optimal w v c
    ((isBinaryKnapsackFeasible_binaryVecToBool_iff w c hy).mpr hcap)

end BacktrackingAndOptimality

/-! ### Weight-capacity unit scaling invariance and O(nc) complexity -/

section ScalingAndComplexity

/-- Scaling all weights by `k` scales `knapsackWeight` by `k`. -/
theorem knapsackWeight_mul_left {n : ℕ} (k : ℕ) (w : Fin n → ℕ) (x : Fin n → Bool) :
    knapsackWeight (fun i ↦ k * w i) x = k * knapsackWeight w x := by
  simp only [knapsackWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; cases x i <;> simp

/-- Scaling invariance of binary knapsack feasibility under positive integer scaling `0 < k`. -/
theorem isBinaryKnapsackFeasible_mul_left_iff {n : ℕ} {k : ℕ} (hk : 0 < k)
    (w : Fin n → ℕ) (c : ℕ) (x : Fin n → Bool) :
    IsBinaryKnapsackFeasible (fun i ↦ k * w i) (k * c) x ↔ IsBinaryKnapsackFeasible w c x := by
  rw [isBinaryKnapsackFeasible_iff, isBinaryKnapsackFeasible_iff, knapsackWeight_mul_left]
  exact Nat.mul_le_mul_left_iff hk

/-- Unit-scaling invariance of `knapsackDP` under `0 < k`. -/
theorem knapsackDP_mul_left {k : ℕ} (hk : 0 < k) (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    knapsackDP (fun t ↦ k * w t) v i (k * j) = knapsackDP w v i j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    by_cases hw : w i ≤ j
    · rw [knapsackDP_succ_of_le (fun t ↦ k * w t) v (Nat.mul_le_mul_left k hw),
        knapsackDP_succ_of_le w v hw, ← Nat.mul_sub_left_distrib, ih j, ih (j - w i)]
    · have hlt := Nat.lt_of_not_le hw
      rw [knapsackDP_succ_of_gt (fun t ↦ k * w t) v (Nat.mul_lt_mul_of_pos_left hlt hk),
        knapsackDP_succ_of_gt w v hlt, ih j]

/-- Unit-scaling invariance of `knapsackBacktrack` under `0 < k`. -/
theorem knapsackBacktrack_mul_left {k : ℕ} (hk : 0 < k) (w : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :
    knapsackBacktrack (fun t ↦ k * w t) v i (k * j) = knapsackBacktrack w v i j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    by_cases hw : w i ≤ j
    · have hkw := Nat.mul_le_mul_left k hw
      have hdp_j := knapsackDP_mul_left hk w v i j
      have hdp_sub :
          knapsackDP (fun t ↦ k * w t) v i (k * j - k * w i) = knapsackDP w v i (j - w i) := by
        rw [← Nat.mul_sub_left_distrib]; exact knapsackDP_mul_left hk w v i (j - w i)
      by_cases hv : knapsackDP w v i j < knapsackDP w v i (j - w i) + v i
      · have hkv : knapsackDP (fun t ↦ k * w t) v i (k * j) <
            knapsackDP (fun t ↦ k * w t) v i (k * j - k * w i) + v i := by rwa [hdp_j, hdp_sub]
        rw [knapsackBacktrack_succ_take (fun t ↦ k * w t) v hkw hkv,
          knapsackBacktrack_succ_take w v hw hv, ← Nat.mul_sub_left_distrib, ih (j - w i)]
      · have hle := le_of_not_gt hv
        have hkle : knapsackDP (fun t ↦ k * w t) v i (k * j - k * w i) + v i ≤
            knapsackDP (fun t ↦ k * w t) v i (k * j) := by rwa [hdp_j, hdp_sub]
        rw [knapsackBacktrack_succ_skip_of_le (fun t ↦ k * w t) v hkle,
          knapsackBacktrack_succ_skip_of_le w v hle, ih j]
    · have hlt := Nat.lt_of_not_le hw
      rw [knapsackBacktrack_succ_skip_of_lt (fun t ↦ k * w t) v (Nat.mul_lt_mul_of_pos_left hlt hk),
        knapsackBacktrack_succ_skip_of_lt w v hlt, ih j]

private lemma finExtendZero_mul_left {n : ℕ} (k : ℕ) (w : Fin n → ℕ) :
    finExtendZero (fun i ↦ k * w i) = fun t ↦ k * finExtendZero w t := by
  ext t; by_cases ht : t < n <;> simp [finExtendZero_def, ht]

/-- Unit-scaling invariance of `knapsackFinDP` under `0 < k`. -/
theorem knapsackFinDP_mul_left {n k : ℕ} (hk : 0 < k) (w : Fin n → ℕ) (v : Fin n → ℝ)
    (i j : ℕ) : knapsackFinDP (fun t ↦ k * w t) v i (k * j) = knapsackFinDP w v i j := by
  rw [knapsackFinDP_def, finExtendZero_mul_left, knapsackDP_mul_left hk, knapsackFinDP_def]

/-- Unit-scaling invariance of `knapsackOptChoice` under `0 < k`. -/
theorem knapsackOptChoice_mul_left {n k : ℕ} (hk : 0 < k) (w : Fin n → ℕ) (v : Fin n → ℝ)
    (c : ℕ) : knapsackOptChoice (fun t ↦ k * w t) v (k * c) = knapsackOptChoice w v c := by
  ext i; simp only [knapsackOptChoice_def, finExtendZero_mul_left, knapsackBacktrack_mul_left hk]

/-- Unit-scaling invariance of `knapsackOptVec` under `0 < k`. -/
theorem knapsackOptVec_mul_left {n k : ℕ} (hk : 0 < k) (w : Fin n → ℕ) (v : Fin n → ℝ)
    (c : ℕ) : knapsackOptVec (fun t ↦ k * w t) v (k * c) = knapsackOptVec w v c := by
  rw [knapsackOptVec_def, knapsackOptChoice_mul_left hk, knapsackOptVec_def]

/-- Number of Bellman transition steps evaluated across rows `1, ..., n` and capacities
`0, ..., c`: `n * (c + 1)`. -/
def knapsackDPSteps (n c : ℕ) : ℕ := n * (c + 1)

/-- Definitional unfolding lemma for `PaperLib.Optimization.knapsackDPSteps`. -/
lemma knapsackDPSteps_def (n c : ℕ) : knapsackDPSteps n c = n * (c + 1) := by rfl

/-- Evaluation formula for `PaperLib.Optimization.knapsackDPSteps`. -/
@[simp, grind =] lemma knapsackDPSteps_apply (n c : ℕ) : knapsackDPSteps n c = n * (c + 1) := by rfl

/-- Exact $O(nc)$ transition step bound: `knapsackDPSteps n c ≤ 2 * (n * c)` whenever `1 ≤ c`. -/
theorem knapsackDPSteps_le_two_mul {n c : ℕ} (hc : 1 ≤ c) :
    knapsackDPSteps n c ≤ 2 * (n * c) := by
  rw [knapsackDPSteps_apply]
  calc n * (c + 1) ≤ n * (c + c) := Nat.mul_le_mul_left n (Nat.add_le_add_left hc c)
    _ = 2 * (n * c) := by ring

/-- Exact cell count of the `(n + 1) × (c + 1)` DP table `knapsackDPTable w v c`. -/
theorem card_knapsackDPTable_cells (n c : ℕ) :
    Fintype.card (Fin (n + 1) × Fin (c + 1)) = (n + 1) * (c + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Decomposition of the DP table cell count into `knapsackDPSteps n c` transition cells plus the
`c + 1` base-row cells. -/
theorem card_knapsackDPTable_cells_eq_knapsackDPSteps_add (n c : ℕ) :
    Fintype.card (Fin (n + 1) × Fin (c + 1)) = knapsackDPSteps n c + (c + 1) := by
  rw [card_knapsackDPTable_cells, knapsackDPSteps_apply, Nat.add_mul, Nat.one_mul]

/-- Exact $O(nc)$ table-cell bound: `(n + 1) * (c + 1) ≤ 4 * (n * c)` whenever `1 ≤ n` and
`1 ≤ c`. -/
theorem card_knapsackDPTable_cells_le_four_mul {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    Fintype.card (Fin (n + 1) × Fin (c + 1)) ≤ 4 * (n * c) := by
  rw [card_knapsackDPTable_cells]
  calc (n + 1) * (c + 1) ≤ (n + n) * (c + c) :=
      Nat.mul_le_mul (Nat.add_le_add_left hn n) (Nat.add_le_add_left hc c)
    _ = 4 * (n * c) := by ring

end ScalingAndComplexity

/-! ### Concrete `Fin 3` witnesses -/

section Witnesses

private lemma mem_pair_iff_decide {a b : ℕ} (S : Finset ℕ) (h : S = ({a, b} : Finset ℕ))
    (k : ℕ) : decide (k ∈ S) = decide (k = a ∨ k = b) := by
  rw [h]; simp [Finset.mem_insert, Finset.mem_singleton]

private lemma dp_step1_le {w' : ℕ → ℕ} {v' : ℕ → ℝ} {j : ℕ} (hw : w' 0 ≤ j) (hv : 0 ≤ v' 0) :
    knapsackDP w' v' 1 j = v' 0 := by
  rw [knapsackDP_succ_of_le w' v' hw, knapsackDP_zero, knapsackDP_zero, zero_add, max_eq_right hv]

/-- Concrete `Fin 3` greedy suboptimality witness: with weights `![1, 4, 3]`, values `![2, 6, 4]`,
and capacity `7`, the value-to-weight ratios satisfy `2 > 3/2 > 4/3`, so ratio-greedy selects
`{0, 1}` (`![true, true, false]`) with value `8`, whereas `knapsackOptChoice` selects `{1, 2}`
(`![false, true, true]`) with global optimal value `10 > 8`. -/
private theorem knapsack_fin3_beats_greedy_witness :
    let w : Fin 3 → ℕ := ![1, 4, 3]
    let v : Fin 3 → ℝ := ![2, 6, 4]
    let greedy : Fin 3 → Bool := ![true, true, false]
    let opt := knapsackOptChoice w v 7
    (v 2 / (w 2 : ℝ) < v 1 / (w 1 : ℝ) ∧ v 1 / (w 1 : ℝ) < v 0 / (w 0 : ℝ)) ∧
      IsBinaryKnapsackFeasible w 7 greedy ∧ w 0 + w 1 ≤ 7 ∧ 7 < w 0 + w 1 + w 2 ∧
      knapsackValue v greedy = 8 ∧ opt 0 = false ∧ opt 1 = true ∧ opt 2 = true ∧
      IsBinaryKnapsackFeasible w 7 opt ∧ knapsackFinDP w v 3 7 = 10 ∧
      knapsackValue v opt = 10 ∧
      (∀ x : Fin 3 → Bool, IsBinaryKnapsackFeasible w 7 x → knapsackValue v x ≤ 10) ∧
      knapsackValue v greedy < knapsackValue v opt := by
  intro w v greedy opt
  let w' := finExtendZero w; let v' := finExtendZero v
  have hw0 : w' 0 = 1 := rfl; have hw1 : w' 1 = 4 := rfl; have hw2 : w' 2 = 3 := rfl
  have hv0 : v' 0 = 2 := rfl; have hv1 : v' 1 = 6 := rfl; have hv2 : v' 2 = 4 := rfl
  have h10 : knapsackDP w' v' 1 0 = 0 := by
    rw [knapsackDP_succ_of_gt w' v' (by omega), knapsackDP_zero]
  have h13 : knapsackDP w' v' 1 3 = 2 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h14 : knapsackDP w' v' 1 4 = 2 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h17 : knapsackDP w' v' 1 7 = 2 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h24 : knapsackDP w' v' 2 4 = 6 := by
    rw [knapsackDP_succ_of_le w' v' (by omega), h14, hw1, Nat.sub_self, h10, hv1]; norm_num
  have h27 : knapsackDP w' v' 2 7 = 8 := by
    rw [knapsackDP_succ_of_le w' v' (by omega), h17, hw1, show (7 - 4 : ℕ) = 3 by decide,
      h13, hv1]; norm_num
  have h37 : knapsackFinDP w v 3 7 = 10 := by
    rw [knapsackFinDP_def, knapsackDP_succ_of_le w' v' (by omega), h27, hw2,
      show (7 - 3 : ℕ) = 4 by decide, h24, hv2]; norm_num
  have hbt : knapsackBacktrack w' v' 3 7 = ({1, 2} : Finset ℕ) := by
    rw [knapsackBacktrack_succ_take w' v' (by omega)
        (by rw [h27, hw2, show (7 - 3 : ℕ) = 4 by decide, h24, hv2]; norm_num),
      hw2, show (7 - 3 : ℕ) = 4 by decide,
      knapsackBacktrack_succ_take w' v' (by omega)
        (by rw [h14, hw1, Nat.sub_self, h10, hv1]; norm_num),
      hw1, Nat.sub_self, knapsackBacktrack_succ_skip_of_lt w' v' (by omega),
      knapsackBacktrack_zero]
    ext k; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hopt_val : ∀ k : ℕ, decide (k ∈ knapsackBacktrack w' v' 3 7) = decide (k = 1 ∨ k = 2) :=
    mem_pair_iff_decide _ hbt
  have hval_gr : knapsackValue v greedy = 8 := by
    rw [knapsackValue_def, Fin.sum_univ_three]; norm_num [greedy, v]
  refine ⟨⟨by norm_num [v, w], by norm_num [v, w]⟩, ?_, by decide, by decide, hval_gr,
    hopt_val 0, hopt_val 1, hopt_val 2, knapsackOptChoice_feasible w v 7, h37,
    by rw [knapsackOptChoice_value_eq, h37],
    fun x hx ↦ le_trans (knapsackValue_le_knapsackFinDP hx) h37.le,
    by rw [knapsackOptChoice_value_eq, h37]; linarith⟩
  rw [isBinaryKnapsackFeasible_iff, knapsackWeight_def, Fin.sum_univ_three]; decide

/-- Concrete `Fin 3` negative-value skipping witness: with weights `![2, 2, 1]`, values
`![5, -3, 4]`, and capacity `5`, picking all three items (`fun _ ↦ true`) is feasible (`5 ≤ 5`)
with value `6`, whereas `knapsackOptChoice` skips the negative-value item `1` and picks `{0, 2}`
(`![true, false, true]`) with global optimal value `9`. -/
private theorem knapsack_fin3_negValue_witness :
    let w : Fin 3 → ℕ := ![2, 2, 1]
    let v : Fin 3 → ℝ := ![5, -3, 4]
    let opt := knapsackOptChoice w v 5
    IsBinaryKnapsackFeasible w 5 (fun _ ↦ true) ∧ knapsackValue v (fun _ ↦ true) = 6 ∧
      opt 0 = true ∧ opt 1 = false ∧ opt 2 = true ∧
      IsBinaryKnapsackFeasible w 5 opt ∧ knapsackFinDP w v 3 5 = 9 ∧
      knapsackValue v opt = 9 ∧
      (∀ x : Fin 3 → Bool, IsBinaryKnapsackFeasible w 5 x → knapsackValue v x ≤ 9) ∧
      knapsackValue v (fun _ ↦ true) < knapsackValue v opt := by
  intro w v opt
  let w' := finExtendZero w; let v' := finExtendZero v
  have hw0 : w' 0 = 2 := rfl; have hw1 : w' 1 = 2 := rfl; have hw2 : w' 2 = 1 := rfl
  have hv0 : v' 0 = 5 := rfl; have hv1 : v' 1 = -3 := rfl; have hv2 : v' 2 = 4 := rfl
  have h12 : knapsackDP w' v' 1 2 = 5 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h13 : knapsackDP w' v' 1 3 = 5 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h14 : knapsackDP w' v' 1 4 = 5 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h15 : knapsackDP w' v' 1 5 = 5 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h24 : knapsackDP w' v' 2 4 = 5 := by
    rw [knapsackDP_succ_of_le w' v' (by omega), h14, hw1,
      show (4 - 2 : ℕ) = 2 by decide, h12, hv1]; norm_num
  have h25 : knapsackDP w' v' 2 5 = 5 := by
    rw [knapsackDP_succ_of_le w' v' (by omega), h15, hw1,
      show (5 - 2 : ℕ) = 3 by decide, h13, hv1]; norm_num
  have h35 : knapsackFinDP w v 3 5 = 9 := by
    rw [knapsackFinDP_def, knapsackDP_succ_of_le w' v' (by omega), h25, hw2,
      show (5 - 1 : ℕ) = 4 by decide, h24, hv2]; norm_num
  have hbt : knapsackBacktrack w' v' 3 5 = ({0, 2} : Finset ℕ) := by
    rw [knapsackBacktrack_succ_take w' v' (by omega)
        (by rw [h25, hw2, show (5 - 1 : ℕ) = 4 by decide, h24, hv2]; norm_num),
      hw2, show (5 - 1 : ℕ) = 4 by decide,
      knapsackBacktrack_succ_skip_of_le w' v'
        (by rw [h14, hw1, show (4 - 2 : ℕ) = 2 by decide, h12, hv1]; norm_num),
      knapsackBacktrack_succ_take w' v' (by omega)
        (by rw [hw0, show (4 - 2 : ℕ) = 2 by decide, knapsackDP_zero, knapsackDP_zero, hv0]
            norm_num),
      hw0, show (4 - 2 : ℕ) = 2 by decide, knapsackBacktrack_zero]
    ext k; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hopt_val : ∀ k : ℕ, decide (k ∈ knapsackBacktrack w' v' 3 5) = decide (k = 0 ∨ k = 2) :=
    mem_pair_iff_decide _ hbt
  have hval_all : knapsackValue v (fun _ ↦ true) = 6 := by
    rw [knapsackValue_true, Fin.sum_univ_three]; norm_num [v]
  refine ⟨?_, hval_all, hopt_val 0, hopt_val 1, hopt_val 2, knapsackOptChoice_feasible w v 5, h35,
    by rw [knapsackOptChoice_value_eq, h35],
    fun x hx ↦ le_trans (knapsackValue_le_knapsackFinDP hx) h35.le,
    by rw [knapsackOptChoice_value_eq, h35]; linarith⟩
  rw [isBinaryKnapsackFeasible_iff, knapsackWeight_true, Fin.sum_univ_three]; decide

/-- Concrete `Fin 3` capacity infeasibility witness: with weights `![2, 6, 3]` and values
`![4, 100, 5]`, at capacity `5` every selection picking item `1` (`w 1 = 6 > 5`) is infeasible
despite `v 1 = 100`, while `knapsackOptChoice` selects `{0, 2}` with optimal value `9`; moreover,
at capacity `1 < min_i w i`, the unique feasible selection is `fun _ ↦ false` with value `0`. -/
private theorem knapsack_fin3_infeasible_item_witness :
    let w : Fin 3 → ℕ := ![2, 6, 3]
    let v : Fin 3 → ℝ := ![4, 100, 5]
    let opt := knapsackOptChoice w v 5
    (∀ x : Fin 3 → Bool, x 1 = true → ¬ IsBinaryKnapsackFeasible w 5 x) ∧
      opt 0 = true ∧ opt 1 = false ∧ opt 2 = true ∧
      IsBinaryKnapsackFeasible w 5 opt ∧ knapsackFinDP w v 3 5 = 9 ∧
      knapsackValue v opt = 9 ∧
      (∀ x : Fin 3 → Bool, IsBinaryKnapsackFeasible w 5 x → knapsackValue v x ≤ 9) ∧
      (∀ x : Fin 3 → Bool, IsBinaryKnapsackFeasible w 1 x → x = fun _ ↦ false) ∧
      knapsackOptChoice w v 1 = (fun _ ↦ false) ∧
      knapsackValue v (knapsackOptChoice w v 1) = 0 := by
  intro w v opt
  let w' := finExtendZero w; let v' := finExtendZero v
  have hw0 : w' 0 = 2 := rfl; have hw1 : w' 1 = 6 := rfl; have hw2 : w' 2 = 3 := rfl
  have hv0 : v' 0 = 4 := rfl; have hv2 : v' 2 = 5 := rfl
  have h12 : knapsackDP w' v' 1 2 = 4 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h15 : knapsackDP w' v' 1 5 = 4 := dp_step1_le (by omega) (by norm_num [hv0]) |>.trans hv0
  have h22 : knapsackDP w' v' 2 2 = 4 := by rw [knapsackDP_succ_of_gt w' v' (by omega), h12]
  have h25 : knapsackDP w' v' 2 5 = 4 := by rw [knapsackDP_succ_of_gt w' v' (by omega), h15]
  have h35 : knapsackFinDP w v 3 5 = 9 := by
    rw [knapsackFinDP_def, knapsackDP_succ_of_le w' v' (by omega), h25, hw2,
      show (5 - 3 : ℕ) = 2 by decide, h22, hv2]; norm_num
  have hbt : knapsackBacktrack w' v' 3 5 = ({0, 2} : Finset ℕ) := by
    rw [knapsackBacktrack_succ_take w' v' (by omega)
        (by rw [h25, hw2, show (5 - 3 : ℕ) = 2 by decide, h22, hv2]; norm_num),
      hw2, show (5 - 3 : ℕ) = 2 by decide,
      knapsackBacktrack_succ_skip_of_lt w' v' (by omega),
      knapsackBacktrack_succ_take w' v' (by omega)
        (by rw [hw0, Nat.sub_self, knapsackDP_zero, knapsackDP_zero, hv0]; norm_num),
      hw0, Nat.sub_self, knapsackBacktrack_zero]
    ext k; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hopt_val : ∀ k : ℕ, decide (k ∈ knapsackBacktrack w' v' 3 5) = decide (k = 0 ∨ k = 2) :=
    mem_pair_iff_decide _ hbt
  have hbt1 : knapsackBacktrack w' v' 3 1 = ∅ := by
    rw [knapsackBacktrack_succ_skip_of_lt w' v' (by omega),
      knapsackBacktrack_succ_skip_of_lt w' v' (by omega),
      knapsackBacktrack_succ_skip_of_lt w' v' (by omega), knapsackBacktrack_zero]
  have hopt_cap1 : knapsackOptChoice w v 1 = (fun _ ↦ false) := by
    ext i; change decide (i.val ∈ knapsackBacktrack w' v' 3 1) = false; rw [hbt1]; simp
  refine ⟨?_, hopt_val 0, hopt_val 1, hopt_val 2, knapsackOptChoice_feasible w v 5, h35,
    by rw [knapsackOptChoice_value_eq, h35],
    fun x hx ↦ le_trans (knapsackValue_le_knapsackFinDP hx) h35.le, ?_, hopt_cap1,
    by rw [hopt_cap1, knapsackValue_false]⟩
  · intro x hx1 hfeas
    have hwt := hfeas.weight_le; rw [knapsackWeight_def, Fin.sum_univ_three, hx1] at hwt
    have hw1_val : w 1 = 6 := rfl; rw [hw1_val] at hwt; simp only [ite_true] at hwt; omega
  · intro x hx
    have hwt := hx.weight_le; rw [knapsackWeight_def, Fin.sum_univ_three] at hwt
    have hw_vals : w 0 = 2 ∧ w 1 = 6 ∧ w 2 = 3 := ⟨rfl, rfl, rfl⟩
    rw [hw_vals.1, hw_vals.2.1, hw_vals.2.2] at hwt
    ext i; fin_cases i
    · cases h0 : x 0 <;> simp_all; omega
    · cases h1 : x 1 <;> simp_all; omega
    · cases h2 : x 2 <;> simp_all

end Witnesses

end PaperLib.Optimization
