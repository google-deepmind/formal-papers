module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Box Extremal Bounds, Normalized Coordinate Splitting, and Piecewise-Affine Activations

Reusable finite-dimensional optimization infrastructure for axis-aligned boxes, sign-oriented
extremal corners, subset linear bounds, normalized coordinates along sorted index permutations,
universal two-point convex splittings, and piecewise-affine scalar activations (`relu`,
`softThreshold`, `satLin`) together with their graphs on boxes.

## Main declarations

- **Boxes and extremal corners**: `Optimization.box`, `Optimization.box_def`,
  `Optimization.mem_box`, `Optimization.box_eq_Icc`, `Optimization.le_of_mem_box`,
  `Optimization.convex_box`,
  `Optimization.box_nonempty_iff`, `Optimization.lowerCorner`, `Optimization.upperCorner`,
  `Optimization.lowerCorner_mem_box`, `Optimization.upperCorner_mem_box`,
  `Optimization.mul_upperCorner_sub_lowerCorner`, `Optimization.mul_lowerCorner_le_mul`,
  `Optimization.mul_le_mul_upperCorner`, `Optimization.mul_sub_lowerCorner_nonneg`,
  `Optimization.mul_sub_upperCorner_nonpos`, `Optimization.neg_mul_lowerCorner_neg`,
  `Optimization.neg_mul_upperCorner_neg`.
- **Subset linear bounds and box extrema**: `Optimization.subsetLowerBound`,
  `Optimization.subsetUpperBound`, `Optimization.boxMin`, `Optimization.boxMax`,
  `Optimization.subsetLowerBound_empty_eq_boxMax`,
  `Optimization.subsetUpperBound_empty_eq_boxMin`,
  `Optimization.subsetLowerBound_neg_eq_neg_subsetUpperBound`,
  `Optimization.subsetUpperBound_neg_eq_neg_subsetLowerBound`, `Optimization.boxMin_neg`,
  `Optimization.boxMax_neg`, `Optimization.boxMin_le_dotProduct`,
  `Optimization.dotProduct_le_boxMax`, `Optimization.dotProduct_eq_subsetLowerBound_add`,
  `Optimization.subsetLowerBound_anti`, `Optimization.subsetUpperBound_mono`,
  `Optimization.subsetLowerBound_sub_insert`, `Optimization.subsetLowerBound_sub_insert_eq_abs`,
  `Optimization.nondegenerate_of_subsetLowerBound_insert_lt`,
  `Optimization.nondegenerate_of_subsetUpperBound_lt_insert`.
- **Normalized coordinates, sorted prefix chains, and two-point splitting**:
  `Optimization.normCoord`, `Optimization.normCoord_nonneg`, `Optimization.normCoord_le_one`,
  `Optimization.mul_sub_lowerCorner_eq_abs_mul_normCoord`,
  `Optimization.mul_sub_upperCorner_eq_neg_abs_mul_one_sub_normCoord`,
  `Optimization.div_upperCorner_sub_lowerCorner_mul_eq`, `Optimization.IsActiveSorted`,
  `Optimization.isActiveSorted_of_monotone`, `Optimization.isActiveSorted_neg_revPerm`,
  `Optimization.exists_equiv_monotone_normCoord`, `Optimization.prefixFinset`,
  `Optimization.suffixFinset`, `Optimization.prefixFinset_revPerm_eq_suffixFinset`,
  `Optimization.sortedThreshold`, `Optimization.exists_crossing_between`,
  `Optimization.lowerSplit`, `Optimization.upperSplit`, `Optimization.lowerSplit_mem_box`,
  `Optimization.upperSplit_mem_box`, `Optimization.convex_combo_lowerSplit_upperSplit`,
  `Optimization.one_sub_mul_dotProduct_lowerSplit_of_split`,
  `Optimization.mul_dotProduct_upperSplit_of_split`,
  `Optimization.dotProduct_lowerSplit_le_subsetLowerBound`.
- **Piecewise-affine activations and graphs**: `Optimization.relu`, `Optimization.softThreshold`,
  `Optimization.softThreshold_eq_relu_sub`, `Optimization.softThreshold_neg`,
  `Optimization.monotone_softThreshold`, `Optimization.satLin`, `Optimization.satLin_eq_cases`,
  `Optimization.satLin_neg`, `Optimization.monotone_satLin`, `Optimization.graphOnBox`,
  `Optimization.mem_convexHull_graphOnBox_of_between`,
  `Optimization.mem_convexHull_graphOnBox_of_split`,
  `Optimization.mem_convexHull_graphOnBox_neg_iff`.

## References

* Vinit Ranjan, Jisun Park, Stefano Gualandi, Andrea Lodi, Bartolomeo Stellato, *Exact
  Verification of First-Order Methods via Mixed-Integer Linear Programming*, arXiv:2412.11330
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Boxes and extremal corners -/

section BoxCorners

variable {ι : Type*}

/-- Axis-aligned box `{y : ι → ℝ | ∀ i, lb i ≤ y i ∧ y i ≤ ub i}`. -/
def box (lb ub : ι → ℝ) : Set (ι → ℝ) := {y | ∀ i, lb i ≤ y i ∧ y i ≤ ub i}

/-- Definitional equality for `box`. -/
theorem box_def (lb ub : ι → ℝ) : box lb ub = {y | ∀ i, lb i ≤ y i ∧ y i ≤ ub i} := rfl

/-- Membership characterization for `box`. -/
@[simp, grind =]
theorem mem_box {lb ub y : ι → ℝ} : y ∈ box lb ub ↔ ∀ i, lb i ≤ y i ∧ y i ≤ ub i := Iff.rfl

/-- An axis-aligned box equals the closed order interval `Set.Icc lb ub` in the pointwise order
on `ι → ℝ`. -/
theorem box_eq_Icc (lb ub : ι → ℝ) : box lb ub = Set.Icc lb ub := by
  ext y
  rw [mem_box, Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩

/-- Any point in `box lb ub` witnesses `lb i ≤ ub i` coordinatewise. -/
theorem le_of_mem_box {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (i : ι) : lb i ≤ ub i :=
  (hy i).1.trans (hy i).2

/-- Every axis-aligned box is convex. -/
theorem convex_box (lb ub : ι → ℝ) : Convex ℝ (box lb ub) := by
  intro y₁ hy₁ y₂ hy₂ s t hs ht hst i
  have h1 := hy₁ i; have h2 := hy₂ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc lb i = s * lb i + t * lb i := by rw [← add_mul, hst, one_mul]
      _ ≤ s * y₁ i + t * y₂ i := add_le_add (mul_le_mul_of_nonneg_left h1.1 hs)
          (mul_le_mul_of_nonneg_left h2.1 ht)
  · calc s * y₁ i + t * y₂ i ≤ s * ub i + t * ub i := add_le_add
          (mul_le_mul_of_nonneg_left h1.2 hs) (mul_le_mul_of_nonneg_left h2.2 ht)
      _ = ub i := by rw [← add_mul, hst, one_mul]

/-- An axis-aligned box is nonempty if and only if `lb i ≤ ub i` coordinatewise. -/
theorem box_nonempty_iff (lb ub : ι → ℝ) : (box lb ub).Nonempty ↔ ∀ i, lb i ≤ ub i :=
  ⟨fun ⟨_, hy⟩ i ↦ le_of_mem_box hy i, fun hlu ↦ ⟨lb, fun i ↦ ⟨le_rfl, hlu i⟩⟩⟩

/-- Sign-oriented lower extremal coordinate for minimizing `a i * y i` over `[lb i, ub i]`. -/
noncomputable def lowerCorner (a lb ub : ι → ℝ) (i : ι) : ℝ := if 0 ≤ a i then lb i else ub i

/-- Definitional equality for `lowerCorner`. -/
theorem lowerCorner_def (a lb ub : ι → ℝ) (i : ι) :
    lowerCorner a lb ub i = if 0 ≤ a i then lb i else ub i := rfl

/-- Evaluation of `lowerCorner` when `0 ≤ a i`. -/
theorem lowerCorner_of_nonneg {a : ι → ℝ} (lb ub : ι → ℝ) {i : ι} (ha : 0 ≤ a i) :
    lowerCorner a lb ub i = lb i := by rw [lowerCorner_def]; split_ifs; rfl

/-- Evaluation of `lowerCorner` when `a i < 0`. -/
theorem lowerCorner_of_neg {a : ι → ℝ} (lb ub : ι → ℝ) {i : ι} (ha : a i < 0) :
    lowerCorner a lb ub i = ub i := by
  rw [lowerCorner_def, ite_eq_right (not_le.mpr ha)]

/-- Sign-oriented upper extremal coordinate for maximizing `a i * y i` over `[lb i, ub i]`. -/
noncomputable def upperCorner (a lb ub : ι → ℝ) (i : ι) : ℝ := if 0 ≤ a i then ub i else lb i

/-- Definitional equality for `upperCorner`. -/
theorem upperCorner_def (a lb ub : ι → ℝ) (i : ι) :
    upperCorner a lb ub i = if 0 ≤ a i then ub i else lb i := rfl

/-- Evaluation of `upperCorner` when `0 ≤ a i`. -/
theorem upperCorner_of_nonneg {a : ι → ℝ} (lb ub : ι → ℝ) {i : ι} (ha : 0 ≤ a i) :
    upperCorner a lb ub i = ub i := by rw [upperCorner_def]; split_ifs; rfl

/-- Evaluation of `upperCorner` when `a i < 0`. -/
theorem upperCorner_of_neg {a : ι → ℝ} (lb ub : ι → ℝ) {i : ι} (ha : a i < 0) :
    upperCorner a lb ub i = lb i := by
  rw [upperCorner_def, ite_eq_right (not_le.mpr ha)]

/-- The lower corner lies in `box lb ub` whenever `∀ i, lb i ≤ ub i`. -/
theorem lowerCorner_mem_box (a : ι → ℝ) {lb ub : ι → ℝ} (hlu : ∀ i, lb i ≤ ub i) :
    lowerCorner a lb ub ∈ box lb ub := fun i ↦ by
  by_cases ha : 0 ≤ a i <;> simp [lowerCorner, ha, hlu i]

/-- The upper corner lies in `box lb ub` whenever `∀ i, lb i ≤ ub i`. -/
theorem upperCorner_mem_box (a : ι → ℝ) {lb ub : ι → ℝ} (hlu : ∀ i, lb i ≤ ub i) :
    upperCorner a lb ub ∈ box lb ub := fun i ↦ by
  by_cases ha : 0 ≤ a i <;> simp [upperCorner, ha, hlu i]

/-- For `a i ≠ 0`, negating `a` swaps `lowerCorner` to `upperCorner`. -/
theorem lowerCorner_neg_of_ne_zero {a : ι → ℝ} (lb ub : ι → ℝ) {i : ι} (ha : a i ≠ 0) :
    lowerCorner (-a) lb ub i = upperCorner a lb ub i := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [lowerCorner_of_nonneg _ _ (by simp; linarith), upperCorner_of_neg _ _ h]
  · rw [lowerCorner_of_neg _ _ (by simp; linarith), upperCorner_of_nonneg _ _ h.le]

/-- For `a i ≠ 0`, negating `a` swaps `upperCorner` to `lowerCorner`. -/
theorem upperCorner_neg_of_ne_zero {a : ι → ℝ} (lb ub : ι → ℝ) {i : ι} (ha : a i ≠ 0) :
    upperCorner (-a) lb ub i = lowerCorner a lb ub i := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [upperCorner_of_nonneg _ _ (by simp; linarith), lowerCorner_of_neg _ _ h]
  · rw [upperCorner_of_neg _ _ (by simp; linarith), lowerCorner_of_nonneg _ _ h.le]

/-- `upperCorner` and `lowerCorner` coincide at `i` if and only if `lb i = ub i`. -/
theorem upperCorner_eq_lowerCorner_iff (a lb ub : ι → ℝ) (i : ι) :
    upperCorner a lb ub i = lowerCorner a lb ub i ↔ lb i = ub i := by
  by_cases ha : 0 ≤ a i <;> simp [upperCorner, lowerCorner, ha, eq_comm]

/-- Exact signed-width identity `a i * (upperCorner a lb ub i - lowerCorner a lb ub i) =
|a i| * (ub i - lb i)`. -/
theorem mul_upperCorner_sub_lowerCorner (a lb ub : ι → ℝ) (i : ι) :
    a i * (upperCorner a lb ub i - lowerCorner a lb ub i) = |a i| * (ub i - lb i) := by
  by_cases ha : 0 ≤ a i
  · rw [upperCorner_of_nonneg _ _ ha, lowerCorner_of_nonneg _ _ ha, abs_of_nonneg ha]
  · have hlt : a i < 0 := not_le.mp ha
    rw [upperCorner_of_neg _ _ hlt, lowerCorner_of_neg _ _ hlt, abs_of_neg hlt]; ring

/-- Coordinatewise lower bound `a i * lowerCorner a lb ub i ≤ a i * y i` for `y ∈ box lb ub`. -/
theorem mul_lowerCorner_le_mul (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (i : ι) :
    a i * lowerCorner a lb ub i ≤ a i * y i := by
  by_cases ha : 0 ≤ a i
  · rw [lowerCorner_of_nonneg _ _ ha]; exact mul_le_mul_of_nonneg_left (hy i).1 ha
  · have hlt : a i < 0 := not_le.mp ha
    rw [lowerCorner_of_neg _ _ hlt]; exact mul_le_mul_of_nonpos_left (hy i).2 hlt.le

/-- Coordinatewise upper bound `a i * y i ≤ a i * upperCorner a lb ub i` for `y ∈ box lb ub`. -/
theorem mul_le_mul_upperCorner (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (i : ι) :
    a i * y i ≤ a i * upperCorner a lb ub i := by
  by_cases ha : 0 ≤ a i
  · rw [upperCorner_of_nonneg _ _ ha]; exact mul_le_mul_of_nonneg_left (hy i).2 ha
  · have hlt : a i < 0 := not_le.mp ha
    rw [upperCorner_of_neg _ _ hlt]; exact mul_le_mul_of_nonpos_left (hy i).1 hlt.le

/-- Nonnegativity of `a i * (y i - lowerCorner a lb ub i)` for `y ∈ box lb ub`. -/
theorem mul_sub_lowerCorner_nonneg (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (i : ι) :
    0 ≤ a i * (y i - lowerCorner a lb ub i) := by
  linarith [mul_lowerCorner_le_mul a hy i]

/-- Nonpositivity of `a i * (y i - upperCorner a lb ub i)` for `y ∈ box lb ub`. -/
theorem mul_sub_upperCorner_nonpos (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (i : ι) :
    a i * (y i - upperCorner a lb ub i) ≤ 0 := by
  linarith [mul_le_mul_upperCorner a hy i]

/-- Sign duality `(-a) i * lowerCorner (-a) lb ub i = -(a i * upperCorner a lb ub i)`, even for
`a i = 0`. -/
theorem neg_mul_lowerCorner_neg (a lb ub : ι → ℝ) (i : ι) :
    (-a) i * lowerCorner (-a) lb ub i = -(a i * upperCorner a lb ub i) := by
  by_cases ha : a i = 0
  · simp [ha]
  · rw [lowerCorner_neg_of_ne_zero lb ub ha]; simp

/-- Sign duality `(-a) i * upperCorner (-a) lb ub i = -(a i * lowerCorner a lb ub i)`, even for
`a i = 0`. -/
theorem neg_mul_upperCorner_neg (a lb ub : ι → ℝ) (i : ι) :
    (-a) i * upperCorner (-a) lb ub i = -(a i * lowerCorner a lb ub i) := by
  by_cases ha : a i = 0
  · simp [ha]
  · rw [upperCorner_neg_of_ne_zero lb ub ha]; simp

/-- Sign duality `(-a) i * (y i - lowerCorner (-a) lb ub i) =
-(a i * (y i - upperCorner a lb ub i))`. -/
theorem neg_mul_sub_lowerCorner_neg (a lb ub y : ι → ℝ) (i : ι) :
    (-a) i * (y i - lowerCorner (-a) lb ub i) = -(a i * (y i - upperCorner a lb ub i)) := by
  have h := neg_mul_lowerCorner_neg a lb ub i; simp only [Pi.neg_apply] at h ⊢; linarith

/-- Sign duality `(-a) i * (y i - upperCorner (-a) lb ub i) =
-(a i * (y i - lowerCorner a lb ub i))`. -/
theorem neg_mul_sub_upperCorner_neg (a lb ub y : ι → ℝ) (i : ι) :
    (-a) i * (y i - upperCorner (-a) lb ub i) = -(a i * (y i - lowerCorner a lb ub i)) := by
  have h := neg_mul_upperCorner_neg a lb ub i; simp only [Pi.neg_apply] at h ⊢; linarith

end BoxCorners

/-! ### Subset linear bounds and box extrema -/

section SubsetBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subset lower linear bound `L(I)`: coordinates in `I` take `lowerCorner`, coordinates in `Iᶜ`
take `upperCorner`. -/
noncomputable def subsetLowerBound (a lb ub : ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ i ∈ I, a i * lowerCorner a lb ub i + ∑ i ∈ Iᶜ, a i * upperCorner a lb ub i

/-- Definitional equality for `subsetLowerBound`. -/
theorem subsetLowerBound_def (a lb ub : ι → ℝ) (I : Finset ι) :
    subsetLowerBound a lb ub I =
      ∑ i ∈ I, a i * lowerCorner a lb ub i + ∑ i ∈ Iᶜ, a i * upperCorner a lb ub i := rfl

/-- Subset upper linear bound `U(I)`: coordinates in `I` take `upperCorner`, coordinates in `Iᶜ`
take `lowerCorner`. -/
noncomputable def subsetUpperBound (a lb ub : ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ i ∈ I, a i * upperCorner a lb ub i + ∑ i ∈ Iᶜ, a i * lowerCorner a lb ub i

/-- Definitional equality for `subsetUpperBound`. -/
theorem subsetUpperBound_def (a lb ub : ι → ℝ) (I : Finset ι) :
    subsetUpperBound a lb ub I =
      ∑ i ∈ I, a i * upperCorner a lb ub i + ∑ i ∈ Iᶜ, a i * lowerCorner a lb ub i := rfl

/-- Minimum of `dotProduct a y` over `box lb ub`. -/
noncomputable def boxMin (a lb ub : ι → ℝ) : ℝ := subsetLowerBound a lb ub Finset.univ

/-- Definitional equality for `boxMin`. -/
theorem boxMin_def (a lb ub : ι → ℝ) : boxMin a lb ub = subsetLowerBound a lb ub Finset.univ := rfl

/-- Maximum of `dotProduct a y` over `box lb ub`. -/
noncomputable def boxMax (a lb ub : ι → ℝ) : ℝ := subsetUpperBound a lb ub Finset.univ

/-- Definitional equality for `boxMax`. -/
theorem boxMax_def (a lb ub : ι → ℝ) : boxMax a lb ub = subsetUpperBound a lb ub Finset.univ := rfl

/-- Sum formula `boxMin a lb ub = ∑ i, a i * lowerCorner a lb ub i`. -/
theorem boxMin_eq_sum (a lb ub : ι → ℝ) :
    boxMin a lb ub = ∑ i, a i * lowerCorner a lb ub i := by simp [boxMin, subsetLowerBound]

/-- Sum formula `boxMax a lb ub = ∑ i, a i * upperCorner a lb ub i`. -/
theorem boxMax_eq_sum (a lb ub : ι → ℝ) :
    boxMax a lb ub = ∑ i, a i * upperCorner a lb ub i := by simp [boxMax, subsetUpperBound]

@[simp, grind =]
theorem subsetLowerBound_univ (a lb ub : ι → ℝ) :
    subsetLowerBound a lb ub Finset.univ = boxMin a lb ub := rfl

@[simp, grind =]
theorem subsetUpperBound_univ (a lb ub : ι → ℝ) :
    subsetUpperBound a lb ub Finset.univ = boxMax a lb ub := rfl

@[simp, grind =]
theorem subsetLowerBound_empty_eq_boxMax (a lb ub : ι → ℝ) :
    subsetLowerBound a lb ub ∅ = boxMax a lb ub := by simp [subsetLowerBound, boxMax_eq_sum]

@[simp, grind =]
theorem subsetUpperBound_empty_eq_boxMin (a lb ub : ι → ℝ) :
    subsetUpperBound a lb ub ∅ = boxMin a lb ub := by simp [subsetUpperBound, boxMin_eq_sum]

/-- Complement duality `subsetLowerBound a lb ub Iᶜ = subsetUpperBound a lb ub I`. -/
theorem subsetLowerBound_compl (a lb ub : ι → ℝ) (I : Finset ι) :
    subsetLowerBound a lb ub Iᶜ = subsetUpperBound a lb ub I := by
  rw [subsetLowerBound_def, subsetUpperBound_def, compl_compl, add_comm]

/-- Complement duality `subsetUpperBound a lb ub Iᶜ = subsetLowerBound a lb ub I`. -/
theorem subsetUpperBound_compl (a lb ub : ι → ℝ) (I : Finset ι) :
    subsetUpperBound a lb ub Iᶜ = subsetLowerBound a lb ub I := by
  rw [← subsetLowerBound_compl, compl_compl]

/-- Exact sign duality `subsetLowerBound (-a) lb ub I = -subsetUpperBound a lb ub I`, holding
unconditionally even when some coordinates have `a i = 0`. -/
theorem subsetLowerBound_neg_eq_neg_subsetUpperBound (a lb ub : ι → ℝ) (I : Finset ι) :
    subsetLowerBound (-a) lb ub I = -subsetUpperBound a lb ub I := by
  rw [subsetLowerBound_def, subsetUpperBound_def]
  simp_rw [neg_mul_lowerCorner_neg, neg_mul_upperCorner_neg, Finset.sum_neg_distrib]; ring

/-- Exact sign duality `subsetUpperBound (-a) lb ub I = -subsetLowerBound a lb ub I`. -/
theorem subsetUpperBound_neg_eq_neg_subsetLowerBound (a lb ub : ι → ℝ) (I : Finset ι) :
    subsetUpperBound (-a) lb ub I = -subsetLowerBound a lb ub I := by
  have h := subsetLowerBound_neg_eq_neg_subsetUpperBound (-a) lb ub I
  rw [neg_neg] at h; linarith

/-- Sign duality `boxMin (-a) lb ub = -boxMax a lb ub`. -/
theorem boxMin_neg (a lb ub : ι → ℝ) : boxMin (-a) lb ub = -boxMax a lb ub :=
  subsetLowerBound_neg_eq_neg_subsetUpperBound a lb ub Finset.univ

/-- Sign duality `boxMax (-a) lb ub = -boxMin a lb ub`. -/
theorem boxMax_neg (a lb ub : ι → ℝ) : boxMax (-a) lb ub = -boxMin a lb ub :=
  subsetUpperBound_neg_eq_neg_subsetLowerBound a lb ub Finset.univ

/-- Lower bound `boxMin a lb ub ≤ dotProduct a y` for every `y ∈ box lb ub`. -/
theorem boxMin_le_dotProduct (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) :
    boxMin a lb ub ≤ dotProduct a y := by
  rw [boxMin_eq_sum, dotProduct]
  exact Finset.sum_le_sum fun i _ ↦ mul_lowerCorner_le_mul a hy i

/-- Upper bound `dotProduct a y ≤ boxMax a lb ub` for every `y ∈ box lb ub`. -/
theorem dotProduct_le_boxMax (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) :
    dotProduct a y ≤ boxMax a lb ub := by
  rw [boxMax_eq_sum, dotProduct]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_upperCorner a hy i

/-- Decomposition of `dotProduct a y` relative to any subset `I : Finset ι`. -/
theorem dotProduct_eq_subsetLowerBound_add (a lb ub y : ι → ℝ) (I : Finset ι) :
    dotProduct a y = subsetLowerBound a lb ub I +
      ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
      ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) := by
  rw [subsetLowerBound_def, dotProduct, ← Finset.sum_add_sum_compl I (fun i ↦ a i * y i)]
  have h1 : ∑ i ∈ I, a i * lowerCorner a lb ub i +
      ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) = ∑ i ∈ I, a i * y i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ j ∈ Iᶜ, a j * upperCorner a lb ub j +
      ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) = ∑ j ∈ Iᶜ, a j * y j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Decomposition of `dotProduct a y` relative to `boxMin a lb ub`. -/
theorem dotProduct_eq_boxMin_add (a lb ub y : ι → ℝ) :
    dotProduct a y = boxMin a lb ub + ∑ i, a i * (y i - lowerCorner a lb ub i) := by
  simpa using dotProduct_eq_subsetLowerBound_add a lb ub y Finset.univ

/-- `subsetLowerBound a lb ub I = boxMin a lb ub + ∑ j ∈ Iᶜ, |a j| * (ub j - lb j)`. -/
theorem subsetLowerBound_eq_boxMin_add (a lb ub : ι → ℝ) (I : Finset ι) :
    subsetLowerBound a lb ub I = boxMin a lb ub + ∑ j ∈ Iᶜ, |a j| * (ub j - lb j) := by
  rw [subsetLowerBound_def, boxMin_eq_sum,
    ← Finset.sum_add_sum_compl I (fun i ↦ a i * lowerCorner a lb ub i)]
  have h : ∑ j ∈ Iᶜ, a j * lowerCorner a lb ub j + ∑ j ∈ Iᶜ, |a j| * (ub j - lb j) =
      ∑ j ∈ Iᶜ, a j * upperCorner a lb ub j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_upperCorner_sub_lowerCorner]; ring
  linarith

/-- `subsetLowerBound a lb ub I = boxMax a lb ub - ∑ i ∈ I, |a i| * (ub i - lb i)`. -/
theorem subsetLowerBound_eq_boxMax_sub (a lb ub : ι → ℝ) (I : Finset ι) :
    subsetLowerBound a lb ub I = boxMax a lb ub - ∑ i ∈ I, |a i| * (ub i - lb i) := by
  rw [subsetLowerBound_def, boxMax_eq_sum,
    ← Finset.sum_add_sum_compl I (fun i ↦ a i * upperCorner a lb ub i)]
  have h : ∑ i ∈ I, a i * upperCorner a lb ub i - ∑ i ∈ I, |a i| * (ub i - lb i) =
      ∑ i ∈ I, a i * lowerCorner a lb ub i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_upperCorner_sub_lowerCorner]; ring
  linarith

/-- Antitonicity of `subsetLowerBound a lb ub` in `I` when `∀ i, lb i ≤ ub i`. -/
theorem subsetLowerBound_anti (a : ι → ℝ) {lb ub : ι → ℝ} (hlu : ∀ i, lb i ≤ ub i) :
    Antitone (subsetLowerBound a lb ub) := by
  intro I J hIJ
  rw [subsetLowerBound_eq_boxMax_sub, subsetLowerBound_eq_boxMax_sub]
  have hsum : ∑ i ∈ I, |a i| * (ub i - lb i) ≤ ∑ i ∈ J, |a i| * (ub i - lb i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hIJ fun i _ _ ↦
      mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hlu i))
  linarith

/-- Monotonicity of `subsetUpperBound a lb ub` in `I` when `∀ i, lb i ≤ ub i`. -/
theorem subsetUpperBound_mono (a : ι → ℝ) {lb ub : ι → ℝ} (hlu : ∀ i, lb i ≤ ub i) :
    Monotone (subsetUpperBound a lb ub) := by
  intro I J hIJ
  have h := subsetLowerBound_anti (-a) hlu hIJ
  rw [subsetLowerBound_neg_eq_neg_subsetUpperBound,
    subsetLowerBound_neg_eq_neg_subsetUpperBound] at h
  linarith

/-- `boxMin a lb ub ≤ subsetLowerBound a lb ub I` for all `I` when `∀ i, lb i ≤ ub i`. -/
theorem boxMin_le_subsetLowerBound (a : ι → ℝ) {lb ub : ι → ℝ} (hlu : ∀ i, lb i ≤ ub i)
    (I : Finset ι) : boxMin a lb ub ≤ subsetLowerBound a lb ub I :=
  subsetLowerBound_anti a hlu (Finset.subset_univ I)

/-- `subsetLowerBound a lb ub I ≤ boxMax a lb ub` for all `I` when `∀ i, lb i ≤ ub i`. -/
theorem subsetLowerBound_le_boxMax (a : ι → ℝ) {lb ub : ι → ℝ} (hlu : ∀ i, lb i ≤ ub i)
    (I : Finset ι) : subsetLowerBound a lb ub I ≤ boxMax a lb ub := by
  simpa only [subsetLowerBound_empty_eq_boxMax] using
    subsetLowerBound_anti a hlu (Finset.empty_subset I)

/-- `boxMin a lb ub ≤ boxMax a lb ub` when `∀ i, lb i ≤ ub i`. -/
theorem boxMin_le_boxMax (a : ι → ℝ) {lb ub : ι → ℝ} (hlu : ∀ i, lb i ≤ ub i) :
    boxMin a lb ub ≤ boxMax a lb ub := by
  simpa only [subsetLowerBound_empty_eq_boxMax] using boxMin_le_subsetLowerBound a hlu ∅

/-- Step difference upon inserting `o ∉ I`:
`subsetLowerBound a lb ub I - subsetLowerBound a lb ub (insert o I) =
a o * (upperCorner a lb ub o - lowerCorner a lb ub o)`. -/
theorem subsetLowerBound_sub_insert (a lb ub : ι → ℝ) {I : Finset ι} {o : ι} (ho : o ∉ I) :
    subsetLowerBound a lb ub I - subsetLowerBound a lb ub (insert o I) =
      a o * (upperCorner a lb ub o - lowerCorner a lb ub o) := by
  rw [subsetLowerBound_eq_boxMax_sub, subsetLowerBound_eq_boxMax_sub, Finset.sum_insert ho,
    mul_upperCorner_sub_lowerCorner]; ring

/-- Absolute-value step difference upon inserting `o ∉ I`. -/
theorem subsetLowerBound_sub_insert_eq_abs (a lb ub : ι → ℝ) {I : Finset ι} {o : ι} (ho : o ∉ I) :
    subsetLowerBound a lb ub I - subsetLowerBound a lb ub (insert o I) = |a o| * (ub o - lb o) := by
  rw [subsetLowerBound_sub_insert a lb ub ho, mul_upperCorner_sub_lowerCorner]

/-- Absolute-value step difference for `subsetUpperBound` upon inserting `o ∉ I`. -/
theorem subsetUpperBound_insert_sub (a lb ub : ι → ℝ) {I : Finset ι} {o : ι} (ho : o ∉ I) :
    subsetUpperBound a lb ub (insert o I) - subsetUpperBound a lb ub I = |a o| * (ub o - lb o) := by
  have h := subsetLowerBound_sub_insert_eq_abs (-a) lb ub ho
  rw [subsetLowerBound_neg_eq_neg_subsetUpperBound,
    subsetLowerBound_neg_eq_neg_subsetUpperBound, Pi.neg_apply, abs_neg] at h
  linarith

/-- Automatic non-degeneracy: `subsetLowerBound a lb ub (insert o I) < subsetLowerBound a lb ub I`
implies `o ∉ I`, `a o ≠ 0`, `lb o < ub o`, and `upperCorner a lb ub o ≠ lowerCorner a lb ub o`. -/
theorem nondegenerate_of_subsetLowerBound_insert_lt {a lb ub : ι → ℝ} {I : Finset ι} {o : ι}
    (hlt : subsetLowerBound a lb ub (insert o I) < subsetLowerBound a lb ub I) :
    o ∉ I ∧ a o ≠ 0 ∧ lb o < ub o ∧ upperCorner a lb ub o ≠ lowerCorner a lb ub o := by
  have ho : o ∉ I := fun hmem ↦ by
    rw [Finset.insert_eq_of_mem hmem] at hlt; exact lt_irrefl _ hlt
  have hpos : 0 < |a o| * (ub o - lb o) := by
    rw [← subsetLowerBound_sub_insert_eq_abs a lb ub ho]; linarith
  have ha : a o ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hlb : lb o < ub o := sub_pos.mp (pos_of_mul_pos_right hpos (abs_pos.mpr ha).le)
  exact ⟨ho, ha, hlb, (upperCorner_eq_lowerCorner_iff a lb ub o).not.mpr hlb.ne⟩

/-- Dual automatic non-degeneracy for `subsetUpperBound`. -/
theorem nondegenerate_of_subsetUpperBound_lt_insert {a lb ub : ι → ℝ} {I : Finset ι} {o : ι}
    (hlt : subsetUpperBound a lb ub I < subsetUpperBound a lb ub (insert o I)) :
    o ∉ I ∧ a o ≠ 0 ∧ lb o < ub o ∧ lowerCorner a lb ub o ≠ upperCorner a lb ub o := by
  have hneg : subsetLowerBound (-a) lb ub (insert o I) < subsetLowerBound (-a) lb ub I := by
    rw [subsetLowerBound_neg_eq_neg_subsetUpperBound,
      subsetLowerBound_neg_eq_neg_subsetUpperBound]; linarith
  obtain ⟨ho, ha, hlb, _⟩ := nondegenerate_of_subsetLowerBound_insert_lt hneg
  exact ⟨ho, by simpa using ha, hlb, by
    rw [ne_eq, eq_comm, upperCorner_eq_lowerCorner_iff]; exact hlb.ne⟩

end SubsetBounds

/-! ### Normalized coordinates, sorted prefix chains, and universal two-point splitting -/

section NormalizedSplitting

variable {ι : Type*}

/-- Sign-oriented normalized coordinate in `[0, 1]`. -/
noncomputable def normCoord (a lb ub y : ι → ℝ) (i : ι) : ℝ :=
  if upperCorner a lb ub i = lowerCorner a lb ub i then 0
  else (y i - lowerCorner a lb ub i) / (upperCorner a lb ub i - lowerCorner a lb ub i)

/-- Definitional equality for `normCoord`. -/
theorem normCoord_def (a lb ub y : ι → ℝ) (i : ι) :
    normCoord a lb ub y i =
      if upperCorner a lb ub i = lowerCorner a lb ub i then 0
      else (y i - lowerCorner a lb ub i) / (upperCorner a lb ub i - lowerCorner a lb ub i) := rfl

/-- Nonnegativity `0 ≤ normCoord a lb ub y i` for `y ∈ box lb ub`. -/
theorem normCoord_nonneg (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (i : ι) :
    0 ≤ normCoord a lb ub y i := by
  rw [normCoord_def]; split_ifs with h
  · exact le_rfl
  · have hlb : lb i < ub i :=
      lt_of_le_of_ne (le_of_mem_box hy i) ((upperCorner_eq_lowerCorner_iff a lb ub i).not.mp h)
    by_cases ha : 0 ≤ a i
    · rw [upperCorner_of_nonneg _ _ ha, lowerCorner_of_nonneg _ _ ha]
      exact div_nonneg (sub_nonneg.mpr (hy i).1) (sub_nonneg.mpr hlb.le)
    · have hlt : a i < 0 := not_le.mp ha
      rw [upperCorner_of_neg _ _ hlt, lowerCorner_of_neg _ _ hlt]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hy i).2) (sub_nonpos.mpr hlb.le)

/-- Upper bound `normCoord a lb ub y i ≤ 1` for `y ∈ box lb ub`. -/
theorem normCoord_le_one (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (i : ι) :
    normCoord a lb ub y i ≤ 1 := by
  rw [normCoord_def]; split_ifs with h
  · exact zero_le_one
  · have hlb : lb i < ub i :=
      lt_of_le_of_ne (le_of_mem_box hy i) ((upperCorner_eq_lowerCorner_iff a lb ub i).not.mp h)
    by_cases ha : 0 ≤ a i
    · rw [upperCorner_of_nonneg _ _ ha, lowerCorner_of_nonneg _ _ ha,
        div_le_one (sub_pos.mpr hlb)]; linarith [(hy i).2]
    · have hlt : a i < 0 := not_le.mp ha
      rw [upperCorner_of_neg _ _ hlt, lowerCorner_of_neg _ _ hlt]
      have heq : (y i - ub i) / (lb i - ub i) = (ub i - y i) / (ub i - lb i) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq, div_le_one (sub_pos.mpr hlb)]; linarith [(hy i).1]

/-- Exact identity `a i * (y i - lowerCorner a lb ub i) =
|a i| * (ub i - lb i) * normCoord a lb ub y i` for `y ∈ box lb ub`. -/
theorem mul_sub_lowerCorner_eq_abs_mul_normCoord (a : ι → ℝ) {lb ub y : ι → ℝ}
    (hy : y ∈ box lb ub) (i : ι) :
    a i * (y i - lowerCorner a lb ub i) = |a i| * (ub i - lb i) * normCoord a lb ub y i := by
  rw [normCoord_def]; split_ifs with h
  · have heq : lb i = ub i := (upperCorner_eq_lowerCorner_iff a lb ub i).mp h
    have hyi : y i = lb i := le_antisymm ((hy i).2.trans heq.symm.le) (hy i).1
    have hlc : lowerCorner a lb ub i = lb i := by
      by_cases ha : 0 ≤ a i
      · exact lowerCorner_of_nonneg _ _ ha
      · rw [lowerCorner_of_neg _ _ (not_le.mp ha), heq]
    rw [hyi, hlc, heq, sub_self, mul_zero, mul_zero]
  · have hne : upperCorner a lb ub i - lowerCorner a lb ub i ≠ 0 := sub_ne_zero.mpr h
    rw [← mul_upperCorner_sub_lowerCorner a lb ub i]; field_simp [hne]

/-- Exact complementary identity `a i * (y i - upperCorner a lb ub i) =
-(|a i| * (ub i - lb i) * (1 - normCoord a lb ub y i))` for `y ∈ box lb ub`. -/
theorem mul_sub_upperCorner_eq_neg_abs_mul_one_sub_normCoord (a : ι → ℝ) {lb ub y : ι → ℝ}
    (hy : y ∈ box lb ub) (i : ι) :
    a i * (y i - upperCorner a lb ub i) =
      -(|a i| * (ub i - lb i) * (1 - normCoord a lb ub y i)) := by
  linarith [mul_sub_lowerCorner_eq_abs_mul_normCoord a hy i,
    mul_upperCorner_sub_lowerCorner a lb ub i]

/-- Rewriting a slope-normalized cut term via `normCoord` when `upperCorner ≠ lowerCorner`. -/
theorem div_upperCorner_sub_lowerCorner_mul_eq (a lb ub y : ι → ℝ) {o : ι}
    (hne : upperCorner a lb ub o ≠ lowerCorner a lb ub o) (c : ℝ) :
    (c / (upperCorner a lb ub o - lowerCorner a lb ub o)) * (y o - lowerCorner a lb ub o) =
      c * normCoord a lb ub y o := by
  rw [normCoord_def, ite_eq_right hne]; ring

/-- Sign reflection `normCoord (-a) lb ub y i = 1 - normCoord a lb ub y i` on active indices. -/
theorem normCoord_neg_of_active {a lb ub y : ι → ℝ} {i : ι} (ha : a i ≠ 0)
    (hne : upperCorner a lb ub i ≠ lowerCorner a lb ub i) :
    normCoord (-a) lb ub y i = 1 - normCoord a lb ub y i := by
  have hne' : upperCorner (-a) lb ub i ≠ lowerCorner (-a) lb ub i := by
    rw [upperCorner_neg_of_ne_zero _ _ ha, lowerCorner_neg_of_ne_zero _ _ ha]; exact hne.symm
  rw [normCoord_def (-a), ite_eq_right hne', normCoord_def a, ite_eq_right hne,
    upperCorner_neg_of_ne_zero _ _ ha, lowerCorner_neg_of_ne_zero _ _ ha]
  have hd : upperCorner a lb ub i - lowerCorner a lb ub i ≠ 0 := sub_ne_zero.mpr hne
  have hd' : lowerCorner a lb ub i - upperCorner a lb ub i ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hd, hd']; ring

/-- A bijection `e : Fin n ≃ ι` is *active-sorted* if `normCoord a lb ub y` is nondecreasing
along `e` on all active coordinates (`a i ≠ 0` and `upperCorner ≠ lowerCorner`). -/
def IsActiveSorted (a lb ub y : ι → ℝ) {n : ℕ} (e : Fin n ≃ ι) : Prop :=
  ∀ j k : Fin n, j ≤ k →
    a (e j) ≠ 0 → upperCorner a lb ub (e j) ≠ lowerCorner a lb ub (e j) →
    a (e k) ≠ 0 → upperCorner a lb ub (e k) ≠ lowerCorner a lb ub (e k) →
    normCoord a lb ub y (e j) ≤ normCoord a lb ub y (e k)

/-- Definitional equality for `IsActiveSorted`. -/
theorem isActiveSorted_def (a lb ub y : ι → ℝ) {n : ℕ} (e : Fin n ≃ ι) :
    IsActiveSorted a lb ub y e =
      (∀ j k : Fin n, j ≤ k →
        a (e j) ≠ 0 → upperCorner a lb ub (e j) ≠ lowerCorner a lb ub (e j) →
        a (e k) ≠ 0 → upperCorner a lb ub (e k) ≠ lowerCorner a lb ub (e k) →
        normCoord a lb ub y (e j) ≤ normCoord a lb ub y (e k)) := rfl

/-- Any bijection sorting `normCoord a lb ub y` nondecreasingly is active-sorted. -/
theorem isActiveSorted_of_monotone {a lb ub y : ι → ℝ} {n : ℕ} {e : Fin n ≃ ι}
    (hm : Monotone (fun k ↦ normCoord a lb ub y (e k))) :
    IsActiveSorted a lb ub y e := fun _ _ hjk _ _ _ _ ↦ hm hjk

/-- Reversing an active-sorted bijection via `Fin.revPerm` gives an active-sorted bijection
for `-a`. -/
theorem isActiveSorted_neg_revPerm {a lb ub y : ι → ℝ} {n : ℕ} {e : Fin n ≃ ι}
    (hs : IsActiveSorted a lb ub y e) :
    IsActiveSorted (-a) lb ub y (Fin.revPerm.trans e) := by
  intro j k hjk haj hnej hak hnek
  have haj' : a (e (Fin.rev j)) ≠ 0 := by simpa using haj
  have hak' : a (e (Fin.rev k)) ≠ 0 := by simpa using hak
  have hnej' : upperCorner a lb ub (e (Fin.rev j)) ≠ lowerCorner a lb ub (e (Fin.rev j)) := by
    rw [ne_eq, upperCorner_eq_lowerCorner_iff]
    exact (upperCorner_eq_lowerCorner_iff (-a) lb ub (e (Fin.rev j))).not.mp hnej
  have hnek' : upperCorner a lb ub (e (Fin.rev k)) ≠ lowerCorner a lb ub (e (Fin.rev k)) := by
    rw [ne_eq, upperCorner_eq_lowerCorner_iff]
    exact (upperCorner_eq_lowerCorner_iff (-a) lb ub (e (Fin.rev k))).not.mp hnek
  have hle := hs (Fin.rev k) (Fin.rev j) (Fin.rev_le_rev.mpr hjk) hak' hnek' haj' hnej'
  simp only [Equiv.trans_apply, Fin.revPerm_apply]
  rw [normCoord_neg_of_active haj' hnej', normCoord_neg_of_active hak' hnek']; linarith

/-- Existence of a bijection `e : Fin (Fintype.card ι) ≃ ι` sorting `normCoord a lb ub y`. -/
theorem exists_equiv_monotone_normCoord [Fintype ι] (a lb ub y : ι → ℝ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Monotone (fun k ↦ normCoord a lb ub y (e k)) := by
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℝ := fun k ↦ normCoord a lb ub y (e₀ k)
  exact ⟨(Tuple.sort f).trans e₀, Tuple.monotone_sort f⟩

/-- The `r`-element prefix finset `{e k | k < r}`. -/
def prefixFinset {n : ℕ} (e : Fin n ≃ ι) (r : ℕ) : Finset ι :=
  (Finset.univ.filter (fun k : Fin n ↦ k.val < r)).map e.toEmbedding

/-- Definitional equality for `prefixFinset`. -/
theorem prefixFinset_def {n : ℕ} (e : Fin n ≃ ι) (r : ℕ) :
    prefixFinset e r = (Finset.univ.filter (fun k : Fin n ↦ k.val < r)).map e.toEmbedding := rfl

/-- Membership characterization for `prefixFinset`. -/
theorem mem_prefixFinset {n : ℕ} (e : Fin n ≃ ι) (r : ℕ) (i : ι) :
    i ∈ prefixFinset e r ↔ (e.symm i).val < r := by
  rw [prefixFinset_def, Finset.mem_map]
  exact ⟨fun ⟨k, hk, h⟩ ↦ by subst h; simpa using (Finset.mem_filter.mp hk).2,
    fun h ↦ ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, e.apply_symm_apply i⟩⟩

@[simp, grind =]
theorem prefixFinset_zero {n : ℕ} (e : Fin n ≃ ι) : prefixFinset e 0 = ∅ := by
  ext i; simp [mem_prefixFinset]

/-- `prefixFinset e r = Finset.univ` whenever `n ≤ r`. -/
theorem prefixFinset_eq_univ [Fintype ι] {n : ℕ} (e : Fin n ≃ ι) {r : ℕ} (hr : n ≤ r) :
    prefixFinset e r = Finset.univ := by
  ext i; simp only [mem_prefixFinset, Finset.mem_univ, iff_true]
  exact lt_of_lt_of_le (e.symm i).isLt hr

/-- `prefixFinset e (r.val + 1) = insert (e r) (prefixFinset e r.val)`. -/
theorem prefixFinset_succ [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι) (r : Fin n) :
    prefixFinset e (r.val + 1) = insert (e r) (prefixFinset e r.val) := by
  ext i; simp only [mem_prefixFinset, Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
    · exact Or.inr hlt
    · left; have hsymm : e.symm i = r := Fin.ext heq; rw [← hsymm, e.apply_symm_apply]
  · rintro (rfl | hlt)
    · simp
    · exact Nat.lt_succ_of_lt hlt

/-- `e r ∉ prefixFinset e r.val`. -/
theorem apply_notMem_prefixFinset {n : ℕ} (e : Fin n ≃ ι) (r : Fin n) :
    e r ∉ prefixFinset e r.val := by simp [mem_prefixFinset]

/-- Monotonicity of `prefixFinset e` in the prefix length. -/
theorem prefixFinset_mono {n : ℕ} (e : Fin n ≃ ι) : Monotone (prefixFinset e) := fun _ _ hr _ hi ↦
  (mem_prefixFinset _ _ _).mpr (lt_of_lt_of_le ((mem_prefixFinset _ _ _).mp hi) hr)

/-- Complementary suffix finset `(prefixFinset e r)ᶜ = {e k | r ≤ k}`. -/
def suffixFinset [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι) (r : ℕ) : Finset ι :=
  (prefixFinset e r)ᶜ

/-- Definitional equality for `suffixFinset`. -/
theorem suffixFinset_def [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι) (r : ℕ) :
    suffixFinset e r = (prefixFinset e r)ᶜ := rfl

/-- Membership characterization for `suffixFinset`. -/
theorem mem_suffixFinset [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι) (r : ℕ) (i : ι) :
    i ∈ suffixFinset e r ↔ r ≤ (e.symm i).val := by
  rw [suffixFinset_def, Finset.mem_compl, mem_prefixFinset, not_lt]

/-- `suffixFinset e r.val = insert (e r) (suffixFinset e (r.val + 1))`. -/
theorem suffixFinset_eq_insert [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι) (r : Fin n) :
    suffixFinset e r.val = insert (e r) (suffixFinset e (r.val + 1)) := by
  ext i; simp only [mem_suffixFinset, Finset.mem_insert]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · left; have hsymm : e.symm i = r := Fin.ext heq.symm; rw [← hsymm, e.apply_symm_apply]
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · simp
    · exact Nat.le_of_succ_le hlt

/-- `e r ∉ suffixFinset e (r.val + 1)`. -/
theorem apply_notMem_suffixFinset_succ [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι)
    (r : Fin n) : e r ∉ suffixFinset e (r.val + 1) := by simp [mem_suffixFinset]

/-- Reversal identity `prefixFinset (Fin.revPerm.trans e) r = suffixFinset e (n - r)`. -/
theorem prefixFinset_revPerm_eq_suffixFinset [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι)
    {r : ℕ} (hr : r ≤ n) :
    prefixFinset (Fin.revPerm.trans e) r = suffixFinset e (n - r) := by
  ext i; rw [mem_prefixFinset, mem_suffixFinset]
  have hsymm : ((Fin.revPerm.trans e).symm i).val = n - ((e.symm i).val + 1) := by
    simp [Fin.revPerm, Fin.val_rev]
  rw [hsymm]; have hlt := (e.symm i).isLt; omega

/-- Running active threshold along `e : Fin n ≃ ι`: `0` at `0`, tracks the latest active
`normCoord` for `1 ≤ k ≤ n`, and equals `1` for `k > n`. -/
noncomputable def sortedThreshold (a lb ub y : ι → ℝ) {n : ℕ} (e : Fin n ≃ ι) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k < n then
      if a (e ⟨k, hk⟩) ≠ 0 ∧
          upperCorner a lb ub (e ⟨k, hk⟩) ≠ lowerCorner a lb ub (e ⟨k, hk⟩) then
        normCoord a lb ub y (e ⟨k, hk⟩)
      else sortedThreshold a lb ub y e k
    else 1

@[simp, grind =]
theorem sortedThreshold_zero (a lb ub y : ι → ℝ) {n : ℕ} (e : Fin n ≃ ι) :
    sortedThreshold a lb ub y e 0 = 0 := rfl

/-- `sortedThreshold` equals `1` at `n + 1`. -/
theorem sortedThreshold_succ_top (a lb ub y : ι → ℝ) {n : ℕ} (e : Fin n ≃ ι) :
    sortedThreshold a lb ub y e (n + 1) = 1 := by simp [sortedThreshold]

/-- `sortedThreshold` at `k + 1` equals `normCoord` at `e k` when `e k` is active. -/
theorem sortedThreshold_succ_of_active (a lb ub y : ι → ℝ) {n : ℕ} (e : Fin n ≃ ι) (k : Fin n)
    (ha : a (e k) ≠ 0) (hne : upperCorner a lb ub (e k) ≠ lowerCorner a lb ub (e k)) :
    sortedThreshold a lb ub y e (k.val + 1) = normCoord a lb ub y (e k) := by
  simp [sortedThreshold, k.isLt, ha, hne]

/-- Every value of `sortedThreshold` lies in `[0, 1]` when `y ∈ box lb ub`. -/
theorem sortedThreshold_mem_Icc {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {n : ℕ}
    (e : Fin n ≃ ι) (k : ℕ) :
    0 ≤ sortedThreshold a lb ub y e k ∧ sortedThreshold a lb ub y e k ≤ 1 := by
  induction k with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ k ih =>
    simp only [sortedThreshold]; split_ifs
    · exact ⟨normCoord_nonneg a hy _, normCoord_le_one a hy _⟩
    · exact ih
    · exact ⟨zero_le_one, le_rfl⟩

/-- `sortedThreshold a lb ub y e k ≤ normCoord a lb ub y (e m)` for active `e m` with `k ≤ m`. -/
theorem sortedThreshold_le_normCoord_of_le {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {n : ℕ}
    {e : Fin n ≃ ι} (hs : IsActiveSorted a lb ub y e) {k : ℕ} {m : Fin n} (hkm : k ≤ m.val)
    (ha : a (e m) ≠ 0) (hne : upperCorner a lb ub (e m) ≠ lowerCorner a lb ub (e m)) :
    sortedThreshold a lb ub y e k ≤ normCoord a lb ub y (e m) := by
  induction k with
  | zero => exact normCoord_nonneg a hy _
  | succ k ih =>
    have hkn : k < n := lt_of_lt_of_le (Nat.lt_of_succ_le hkm) m.isLt.le
    simp only [sortedThreshold, hkn, dite_true]; split_ifs with hact
    · exact hs ⟨k, hkn⟩ m (Fin.mk_le_mk.mpr (Nat.le_of_succ_le hkm)) hact.1 hact.2 ha hne
    · exact ih (Nat.le_of_succ_le hkm)

/-- Monotonicity of `sortedThreshold` for an active-sorted bijection `e`. -/
theorem sortedThreshold_mono {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {n : ℕ} {e : Fin n ≃ ι}
    (hs : IsActiveSorted a lb ub y e) : Monotone (sortedThreshold a lb ub y e) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  simp only [sortedThreshold]; split_ifs with hkn hact
  · exact sortedThreshold_le_normCoord_of_le hy hs (le_refl k) hact.1 hact.2
  · exact le_rfl
  · exact (sortedThreshold_mem_Icc hy e k).2

/-- On active `i ∈ prefixFinset e r`, `normCoord a lb ub y i ≤ sortedThreshold a lb ub y e r`. -/
theorem normCoord_le_sortedThreshold_of_mem {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {n : ℕ}
    {e : Fin n ≃ ι} (hs : IsActiveSorted a lb ub y e) {r : ℕ} {i : ι} (hi : i ∈ prefixFinset e r)
    (ha : a i ≠ 0) (hne : upperCorner a lb ub i ≠ lowerCorner a lb ub i) :
    normCoord a lb ub y i ≤ sortedThreshold a lb ub y e r := by
  set k := e.symm i; have hki : e k = i := e.apply_symm_apply i
  calc normCoord a lb ub y i = normCoord a lb ub y (e k) := by rw [hki]
    _ = sortedThreshold a lb ub y e (k.val + 1) :=
      (sortedThreshold_succ_of_active a lb ub y e k (hki.symm ▸ ha) (hki.symm ▸ hne)).symm
    _ ≤ sortedThreshold a lb ub y e r :=
      sortedThreshold_mono hy hs ((mem_prefixFinset e r i).mp hi)

/-- On active `j ∉ prefixFinset e r`,
`sortedThreshold a lb ub y e (r + 1) ≤ normCoord a lb ub y j`. -/
theorem sortedThreshold_succ_le_normCoord_of_notMem {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {n : ℕ} {e : Fin n ≃ ι} (hs : IsActiveSorted a lb ub y e) {r : ℕ} {j : ι}
    (hj : j ∉ prefixFinset e r) (ha : a j ≠ 0)
    (hne : upperCorner a lb ub j ≠ lowerCorner a lb ub j) :
    sortedThreshold a lb ub y e (r + 1) ≤ normCoord a lb ub y j := by
  set m := e.symm j
  have hrm : r ≤ m.val := not_lt.mp (by rwa [← mem_prefixFinset e r j])
  have hmj : e m = j := e.apply_symm_apply j
  have ha' : a (e m) ≠ 0 := hmj.symm ▸ ha
  have hne' : upperCorner a lb ub (e m) ≠ lowerCorner a lb ub (e m) := hmj.symm ▸ hne
  rcases eq_or_lt_of_le hrm with rfl | hlt
  · rw [sortedThreshold_succ_of_active a lb ub y e m ha' hne', hmj]
  · rw [← hmj]; exact sortedThreshold_le_normCoord_of_le hy hs hlt ha' hne'

/-- Discrete intermediate-value crossing lemma: if `t ≤ f a` and `f b < t` with `a ≤ b`, there
exists `r` with `a ≤ r < b`, `t ≤ f r`, and `f (r + 1) < t`. -/
theorem exists_crossing_between {a b : ℕ} (hab : a ≤ b) {f : ℕ → ℝ} {t : ℝ}
    (ha : t ≤ f a) (hb : f b < t) :
    ∃ r, a ≤ r ∧ r < b ∧ t ≤ f r ∧ f (r + 1) < t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp only [add_zero] at hb; linarith
  | succ k ih =>
    by_cases hk : t ≤ f (a + k)
    · exact ⟨a + k, Nat.le_add_right a k, Nat.lt_succ_self (a + k), hk, hb⟩
    · obtain ⟨r, har, hrk, h1, h2⟩ := ih (Nat.le_add_right a k) (not_le.mp hk)
      exact ⟨r, har, Nat.lt_succ_of_lt hrk, h1, h2⟩

/-- Universal lower branch `y₀(τ)` of the two-point normalized split of `y` at threshold `τ`. -/
noncomputable def lowerSplit (a lb ub y : ι → ℝ) (τ : ℝ) (i : ι) : ℝ :=
  if a i = 0 ∨ upperCorner a lb ub i = lowerCorner a lb ub i then y i
  else lowerCorner a lb ub i +
    (max (normCoord a lb ub y i - τ) 0 / (1 - τ)) *
      (upperCorner a lb ub i - lowerCorner a lb ub i)

/-- Definitional equality for `lowerSplit`. -/
theorem lowerSplit_def (a lb ub y : ι → ℝ) (τ : ℝ) (i : ι) :
    lowerSplit a lb ub y τ i =
      if a i = 0 ∨ upperCorner a lb ub i = lowerCorner a lb ub i then y i
      else lowerCorner a lb ub i +
        (max (normCoord a lb ub y i - τ) 0 / (1 - τ)) *
          (upperCorner a lb ub i - lowerCorner a lb ub i) := rfl

/-- Universal upper branch `y₁(τ)` of the two-point normalized split of `y` at threshold `τ`. -/
noncomputable def upperSplit (a lb ub y : ι → ℝ) (τ : ℝ) (i : ι) : ℝ :=
  if a i = 0 ∨ upperCorner a lb ub i = lowerCorner a lb ub i then y i
  else lowerCorner a lb ub i +
    (min (normCoord a lb ub y i) τ / τ) *
      (upperCorner a lb ub i - lowerCorner a lb ub i)

/-- Definitional equality for `upperSplit`. -/
theorem upperSplit_def (a lb ub y : ι → ℝ) (τ : ℝ) (i : ι) :
    upperSplit a lb ub y τ i =
      if a i = 0 ∨ upperCorner a lb ub i = lowerCorner a lb ub i then y i
      else lowerCorner a lb ub i +
        (min (normCoord a lb ub y i) τ / τ) *
          (upperCorner a lb ub i - lowerCorner a lb ub i) := rfl

private lemma corner_combo_mem_Icc {a lb ub : ι → ℝ} (hlu : ∀ i, lb i ≤ ub i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    lb i ≤ lowerCorner a lb ub i + t * (upperCorner a lb ub i - lowerCorner a lb ub i) ∧
      lowerCorner a lb ub i + t * (upperCorner a lb ub i - lowerCorner a lb ub i) ≤ ub i := by
  have hd : 0 ≤ ub i - lb i := sub_nonneg.mpr (hlu i)
  by_cases ha : 0 ≤ a i
  · rw [lowerCorner_of_nonneg _ _ ha, upperCorner_of_nonneg _ _ ha]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hlt : a i < 0 := not_le.mp ha
    rw [lowerCorner_of_neg _ _ hlt, upperCorner_of_neg _ _ hlt]
    exact ⟨by nlinarith, by nlinarith⟩

/-- For `y ∈ box lb ub` and `τ < 1`, `lowerSplit a lb ub y τ ∈ box lb ub`. -/
theorem lowerSplit_mem_box {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {τ : ℝ} (hτ1 : τ < 1) :
    lowerSplit a lb ub y τ ∈ box lb ub := fun i ↦ by
  rw [lowerSplit_def]; split_ifs with h
  · exact hy i
  · have h1m : 0 < 1 - τ := sub_pos.mpr hτ1
    exact corner_combo_mem_Icc (le_of_mem_box hy) (div_nonneg (le_max_right _ _) h1m.le)
      ((div_le_one h1m).mpr (max_le (by linarith [normCoord_le_one a hy i]) h1m.le)) i

/-- For `y ∈ box lb ub` and `0 < τ`, `upperSplit a lb ub y τ ∈ box lb ub`. -/
theorem upperSplit_mem_box {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {τ : ℝ} (hτ0 : 0 < τ) :
    upperSplit a lb ub y τ ∈ box lb ub := fun i ↦ by
  rw [upperSplit_def]; split_ifs with h
  · exact hy i
  · exact corner_combo_mem_Icc (le_of_mem_box hy)
      (div_nonneg (le_min (normCoord_nonneg a hy i) hτ0.le) hτ0.le)
      ((div_le_one hτ0).mpr (min_le_right _ _)) i

/-- Exact convex combination `(1 - τ) • lowerSplit a lb ub y τ + τ • upperSplit a lb ub y τ = y`
for `0 < τ < 1`. -/
theorem convex_combo_lowerSplit_upperSplit (a lb ub y : ι → ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (1 - τ) • lowerSplit a lb ub y τ + τ • upperSplit a lb ub y τ = y := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lowerSplit_def, upperSplit_def]
  split_ifs with h
  · ring
  · push Not at h
    have h1m : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ1.ne'
    have hτne : τ ≠ 0 := hτ0.ne'
    have hne : upperCorner a lb ub i - lowerCorner a lb ub i ≠ 0 := sub_ne_zero.mpr h.2
    have hsplit : max (normCoord a lb ub y i - τ) 0 + min (normCoord a lb ub y i) τ =
        normCoord a lb ub y i := by
      rcases le_total (normCoord a lb ub y i) τ with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left hle, zero_add]
      · rw [max_eq_left (sub_nonneg.mpr hle), min_eq_right hle]; ring
    have hy_rec : lowerCorner a lb ub i +
        normCoord a lb ub y i * (upperCorner a lb ub i - lowerCorner a lb ub i) = y i := by
      rw [normCoord_def, ite_eq_right h.2]; field_simp [hne]; ring
    calc (1 - τ) * (lowerCorner a lb ub i +
            max (normCoord a lb ub y i - τ) 0 / (1 - τ) *
              (upperCorner a lb ub i - lowerCorner a lb ub i)) +
          τ * (lowerCorner a lb ub i +
            min (normCoord a lb ub y i) τ / τ *
              (upperCorner a lb ub i - lowerCorner a lb ub i))
        = lowerCorner a lb ub i +
          (max (normCoord a lb ub y i - τ) 0 + min (normCoord a lb ub y i) τ) *
            (upperCorner a lb ub i - lowerCorner a lb ub i) := by field_simp [h1m, hτne]; ring
      _ = y i := by rw [hsplit, hy_rec]

private lemma inactive_mul_sub_eq_zero {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {i : ι}
    (h : a i = 0 ∨ upperCorner a lb ub i = lowerCorner a lb ub i) :
    a i * (y i - lowerCorner a lb ub i) = 0 ∧ |a i| * (ub i - lb i) = 0 := by
  rcases h with ha0 | heq
  · simp [ha0]
  · have hlu := (upperCorner_eq_lowerCorner_iff a lb ub i).mp heq
    have hyi : y i = lb i := le_antisymm ((hy i).2.trans hlu.symm.le) (hy i).1
    have hlc : lowerCorner a lb ub i = lb i := by
      by_cases ha : 0 ≤ a i
      · exact lowerCorner_of_nonneg _ _ ha
      · rw [lowerCorner_of_neg _ _ (not_le.mp ha), hlu]
    rw [hyi, hlc, hlu, sub_self, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩

section SplitDotProduct

variable [Fintype ι] [DecidableEq ι]

/-- Closed form for `(1 - τ) * dotProduct a (lowerSplit a lb ub y τ)`. -/
theorem one_sub_mul_dotProduct_lowerSplit (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {τ : ℝ} (hτ1 : τ < 1) :
    (1 - τ) * dotProduct a (lowerSplit a lb ub y τ) =
      (1 - τ) * boxMin a lb ub +
        ∑ i, |a i| * (ub i - lb i) * max (normCoord a lb ub y i - τ) 0 := by
  rw [dotProduct_eq_boxMin_add a lb ub (lowerSplit a lb ub y τ), mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lowerSplit_def]; split_ifs with h
  · obtain ⟨h1, h2⟩ := inactive_mul_sub_eq_zero hy h; rw [h1, h2, mul_zero, zero_mul]
  · have h1m : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ1.ne'
    rw [add_sub_cancel_left, ← mul_upperCorner_sub_lowerCorner a lb ub i]; field_simp [h1m]

/-- Closed form for `τ * dotProduct a (upperSplit a lb ub y τ)`. -/
theorem mul_dotProduct_upperSplit (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {τ : ℝ} (hτ0 : 0 < τ) :
    τ * dotProduct a (upperSplit a lb ub y τ) =
      τ * boxMin a lb ub + ∑ i, |a i| * (ub i - lb i) * min (normCoord a lb ub y i) τ := by
  rw [dotProduct_eq_boxMin_add a lb ub (upperSplit a lb ub y τ), mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [upperSplit_def]; split_ifs with h
  · obtain ⟨h1, h2⟩ := inactive_mul_sub_eq_zero hy h; rw [h1, h2, mul_zero, zero_mul]
  · have hτne : τ ≠ 0 := hτ0.ne'
    rw [add_sub_cancel_left, ← mul_upperCorner_sub_lowerCorner a lb ub i]; field_simp [hτne]

/-- Exact evaluation of `(1 - τ) * dotProduct a (lowerSplit a lb ub y τ)` relative to a separating
subset `I`. -/
theorem one_sub_mul_dotProduct_lowerSplit_of_split (a : ι → ℝ) {lb ub y : ι → ℝ}
    (hy : y ∈ box lb ub) {I : Finset ι} {τ : ℝ} (hτ1 : τ < 1)
    (hI : ∀ i ∈ I, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ τ)
    (hIc : ∀ j ∈ Iᶜ, a j ≠ 0 → upperCorner a lb ub j ≠ lowerCorner a lb ub j →
      τ ≤ normCoord a lb ub y j) :
    (1 - τ) * dotProduct a (lowerSplit a lb ub y τ) =
      (1 - τ) * subsetLowerBound a lb ub I +
        ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) := by
  rw [one_sub_mul_dotProduct_lowerSplit a hy hτ1, subsetLowerBound_eq_boxMin_add, mul_add,
    ← Finset.sum_add_sum_compl I]
  have hzero : ∑ i ∈ I, |a i| * (ub i - lb i) * max (normCoord a lb ub y i - τ) 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    by_cases ha : a i = 0
    · simp [ha]
    · by_cases heq : upperCorner a lb ub i = lowerCorner a lb ub i
      · rw [(upperCorner_eq_lowerCorner_iff a lb ub i).mp heq]; simp
      · rw [max_eq_right (sub_nonpos.mpr (hI i hi ha heq)), mul_zero]
  have hcompl : ∑ j ∈ Iᶜ, |a j| * (ub j - lb j) * max (normCoord a lb ub y j - τ) 0 =
      (1 - τ) * ∑ j ∈ Iᶜ, |a j| * (ub j - lb j) +
        ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_sub_upperCorner_eq_neg_abs_mul_one_sub_normCoord a hy j]
    by_cases ha : a j = 0
    · simp [ha]
    · by_cases heq : upperCorner a lb ub j = lowerCorner a lb ub j
      · rw [(upperCorner_eq_lowerCorner_iff a lb ub j).mp heq]; simp
      · rw [max_eq_left (sub_nonneg.mpr (hIc j hj ha heq))]; ring
  rw [hzero, zero_add, hcompl]; ring

/-- Exact evaluation of `τ * dotProduct a (upperSplit a lb ub y τ)` relative to a separating
subset `I`. -/
theorem mul_dotProduct_upperSplit_of_split (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {I : Finset ι} {τ : ℝ} (hτ0 : 0 < τ)
    (hI : ∀ i ∈ I, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ τ)
    (hIc : ∀ j ∈ Iᶜ, a j ≠ 0 → upperCorner a lb ub j ≠ lowerCorner a lb ub j →
      τ ≤ normCoord a lb ub y j) :
    τ * dotProduct a (upperSplit a lb ub y τ) =
      τ * subsetLowerBound a lb ub I + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) := by
  rw [mul_dotProduct_upperSplit a hy hτ0, subsetLowerBound_eq_boxMin_add, mul_add,
    ← Finset.sum_add_sum_compl I]
  have hleft : ∑ i ∈ I, |a i| * (ub i - lb i) * min (normCoord a lb ub y i) τ =
      ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_sub_lowerCorner_eq_abs_mul_normCoord a hy i]
    by_cases ha : a i = 0
    · simp [ha]
    · by_cases heq : upperCorner a lb ub i = lowerCorner a lb ub i
      · rw [(upperCorner_eq_lowerCorner_iff a lb ub i).mp heq]; simp
      · rw [min_eq_left (hI i hi ha heq)]
  have hright : ∑ j ∈ Iᶜ, |a j| * (ub j - lb j) * min (normCoord a lb ub y j) τ =
      τ * ∑ j ∈ Iᶜ, |a j| * (ub j - lb j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases ha : a j = 0
    · simp [ha]
    · by_cases heq : upperCorner a lb ub j = lowerCorner a lb ub j
      · rw [(upperCorner_eq_lowerCorner_iff a lb ub j).mp heq]; simp
      · rw [min_eq_right (hIc j hj ha heq)]; ring
  rw [hleft, hright]; ring

/-- Upper bound `dotProduct a (lowerSplit a lb ub y τ) ≤ subsetLowerBound a lb ub I` whenever
`normCoord a lb ub y i ≤ τ` on all active `i ∈ I`. -/
theorem dotProduct_lowerSplit_le_subsetLowerBound (a : ι → ℝ) {lb ub y : ι → ℝ}
    (hy : y ∈ box lb ub) {I : Finset ι} {τ : ℝ} (hτ1 : τ < 1)
    (hI : ∀ i ∈ I, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ τ) :
    dotProduct a (lowerSplit a lb ub y τ) ≤ subsetLowerBound a lb ub I := by
  have h1m : 0 < 1 - τ := sub_pos.mpr hτ1
  suffices h : (1 - τ) * dotProduct a (lowerSplit a lb ub y τ) ≤
      (1 - τ) * subsetLowerBound a lb ub I from le_of_mul_le_mul_left h h1m
  rw [one_sub_mul_dotProduct_lowerSplit a hy hτ1, subsetLowerBound_eq_boxMin_add, mul_add,
    ← Finset.sum_add_sum_compl I]
  have hzero : ∑ i ∈ I, |a i| * (ub i - lb i) * max (normCoord a lb ub y i - τ) 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    by_cases ha : a i = 0
    · simp [ha]
    · by_cases heq : upperCorner a lb ub i = lowerCorner a lb ub i
      · rw [(upperCorner_eq_lowerCorner_iff a lb ub i).mp heq]; simp
      · rw [max_eq_right (sub_nonpos.mpr (hI i hi ha heq)), mul_zero]
  have hle : ∑ j ∈ Iᶜ, |a j| * (ub j - lb j) * max (normCoord a lb ub y j - τ) 0 ≤
      (1 - τ) * ∑ j ∈ Iᶜ, |a j| * (ub j - lb j) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hd : 0 ≤ |a j| * (ub j - lb j) :=
      mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_of_mem_box hy j))
    have hm : max (normCoord a lb ub y j - τ) 0 ≤ 1 - τ :=
      max_le (by linarith [normCoord_le_one a hy j]) h1m.le
    calc |a j| * (ub j - lb j) * max (normCoord a lb ub y j - τ) 0
        ≤ |a j| * (ub j - lb j) * (1 - τ) := mul_le_mul_of_nonneg_left hm hd
      _ = (1 - τ) * (|a j| * (ub j - lb j)) := by ring
  linarith

end SplitDotProduct

end NormalizedSplitting

/-! ### Piecewise-affine scalar activations and graphs on boxes -/

section Activations

/-- Rectified linear unit `relu t = max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Definitional equality for `relu`. -/
theorem relu_def (t : ℝ) : relu t = max t 0 := rfl

/-- Nonnegativity `0 ≤ relu t`. -/
theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_right t 0

/-- Lower bound `t ≤ relu t`. -/
theorem le_relu (t : ℝ) : t ≤ relu t := le_max_left t 0

/-- Evaluation `relu t = t` for `0 ≤ t`. -/
theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_left ht

/-- Evaluation `relu t = 0` for `t ≤ 0`. -/
theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_right ht

@[simp, grind =]
theorem relu_zero : relu 0 = 0 := max_self 0

/-- Upper-bound characterization `relu t ≤ w ↔ t ≤ w ∧ 0 ≤ w`. -/
theorem relu_le_iff {t w : ℝ} : relu t ≤ w ↔ t ≤ w ∧ 0 ≤ w := max_le_iff

/-- Monotonicity of `relu`. -/
theorem monotone_relu : Monotone relu := fun _ _ h ↦ max_le_max_right 0 h

/-- Soft-thresholding operator with threshold `lam`. -/
noncomputable def softThreshold (lam t : ℝ) : ℝ :=
  if lam < t then t - lam else if t < -lam then t + lam else 0

/-- Definitional equality for `softThreshold`. -/
theorem softThreshold_def (lam t : ℝ) :
    softThreshold lam t = if lam < t then t - lam else if t < -lam then t + lam else 0 := rfl

/-- Evaluation `softThreshold lam t = t - lam` for `lam ≤ t` when `0 ≤ lam`. -/
theorem softThreshold_of_ge {lam t : ℝ} (hlam : 0 ≤ lam) (ht : lam ≤ t) :
    softThreshold lam t = t - lam := by
  rw [softThreshold_def]; split_ifs <;> linarith

/-- Evaluation `softThreshold lam t = t + lam` for `t ≤ -lam` when `0 ≤ lam`. -/
theorem softThreshold_of_le_neg {lam t : ℝ} (hlam : 0 ≤ lam) (ht : t ≤ -lam) :
    softThreshold lam t = t + lam := by
  rw [softThreshold_def]; split_ifs <;> linarith

/-- Evaluation `softThreshold lam t = 0` on `[-lam, lam]`. -/
theorem softThreshold_of_mem_Icc {lam t : ℝ} (h1 : -lam ≤ t) (h2 : t ≤ lam) :
    softThreshold lam t = 0 := by
  rw [softThreshold_def]; split_ifs <;> linarith

@[simp, grind =]
theorem softThreshold_zero {lam : ℝ} (hlam : 0 ≤ lam) : softThreshold lam 0 = 0 :=
  softThreshold_of_mem_Icc (by linarith) hlam

/-- Decomposition `softThreshold lam t = relu (t - lam) - relu (-t - lam)` for `0 ≤ lam`. -/
theorem softThreshold_eq_relu_sub {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    softThreshold lam t = relu (t - lam) - relu (-t - lam) := by
  by_cases h1 : lam < t
  · rw [softThreshold_of_ge hlam h1.le, relu_of_nonneg (by linarith),
      relu_of_nonpos (by linarith), sub_zero]
  · by_cases h2 : t < -lam
    · rw [softThreshold_of_le_neg hlam h2.le, relu_of_nonpos (by linarith),
        relu_of_nonneg (by linarith)]; ring
    · rw [softThreshold_of_mem_Icc (not_lt.mp h2) (not_lt.mp h1),
        relu_of_nonpos (by linarith), relu_of_nonpos (by linarith), sub_self]

/-- Oddness `softThreshold lam (-t) = -softThreshold lam t` for `0 ≤ lam`. -/
theorem softThreshold_neg {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    softThreshold lam (-t) = -softThreshold lam t := by
  rw [softThreshold_eq_relu_sub hlam, softThreshold_eq_relu_sub hlam, neg_neg]; ring

/-- Monotonicity of `softThreshold lam` for `0 ≤ lam`. -/
theorem monotone_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) : Monotone (softThreshold lam) := by
  intro t₁ t₂ h
  rw [softThreshold_eq_relu_sub hlam, softThreshold_eq_relu_sub hlam]
  linarith [monotone_relu (show t₁ - lam ≤ t₂ - lam by linarith),
    monotone_relu (show -t₂ - lam ≤ -t₁ - lam by linarith)]

/-- Upper domination `softThreshold lam t ≤ relu (t - lam)` for `0 ≤ lam`. -/
theorem softThreshold_le_relu_sub {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    softThreshold lam t ≤ relu (t - lam) := by
  rw [softThreshold_eq_relu_sub hlam]; linarith [relu_nonneg (-t - lam)]

/-- Global linear upper bound `softThreshold lam t ≤ t + lam` for `0 ≤ lam`. -/
theorem softThreshold_le_add {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    softThreshold lam t ≤ t + lam := by
  rw [softThreshold_eq_relu_sub hlam]
  rcases le_total t lam with hle | hle
  · rw [relu_of_nonpos (by linarith)]; linarith [le_relu (-t - lam)]
  · rw [relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]; linarith

/-- Global linear lower bound `t - lam ≤ softThreshold lam t` for `0 ≤ lam`. -/
theorem sub_le_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    t - lam ≤ softThreshold lam t := by
  have h := softThreshold_le_add hlam (-t); rw [softThreshold_neg hlam] at h; linarith

/-- Saturated linear (clamped identity) unit `satLin b c t = min (max t b) c`. -/
def satLin (b c t : ℝ) : ℝ := min (max t b) c

/-- Definitional equality for `satLin`. -/
theorem satLin_def (b c t : ℝ) : satLin b c t = min (max t b) c := rfl

/-- Evaluation `satLin b c t = b` for `t ≤ b` when `b ≤ c`. -/
theorem satLin_of_le_left {b c t : ℝ} (hbc : b ≤ c) (ht : t ≤ b) : satLin b c t = b := by
  rw [satLin_def, max_eq_right ht, min_eq_left hbc]

/-- Evaluation `satLin b c t = t` on `[b, c]`. -/
theorem satLin_of_mem_Icc {b c t : ℝ} (h1 : b ≤ t) (h2 : t ≤ c) : satLin b c t = t := by
  rw [satLin_def, max_eq_left h1, min_eq_left h2]

/-- Evaluation `satLin b c t = c` for `c ≤ t`. -/
theorem satLin_of_right_le {b c t : ℝ} (ht : c ≤ t) : satLin b c t = c := by
  rw [satLin_def, min_eq_right (ht.trans (le_max_left t b))]

/-- Piecewise three-branch formula for `satLin b c t` when `b ≤ c`. -/
theorem satLin_eq_cases {b c : ℝ} (hbc : b ≤ c) (t : ℝ) :
    satLin b c t = if t ≤ b then b else if c ≤ t then c else t := by
  split_ifs with h1 h2
  · exact satLin_of_le_left hbc h1
  · exact satLin_of_right_le h2
  · exact satLin_of_mem_Icc (le_of_not_ge h1) (le_of_not_ge h2)

/-- Sign reflection `satLin (-c) (-b) (-t) = -satLin b c t` for `b ≤ c`. -/
theorem satLin_neg {b c : ℝ} (hbc : b ≤ c) (t : ℝ) :
    satLin (-c) (-b) (-t) = -satLin b c t := by
  rcases le_total t b with h1 | h1
  · rw [satLin_of_le_left hbc h1, satLin_of_right_le (by linarith)]
  · rcases le_total t c with h2 | h2
    · rw [satLin_of_mem_Icc h1 h2, satLin_of_mem_Icc (by linarith) (by linarith)]
    · rw [satLin_of_right_le h2, satLin_of_le_left (by linarith) (by linarith)]

/-- Monotonicity of `satLin b c`. -/
theorem monotone_satLin (b c : ℝ) : Monotone (satLin b c) :=
  fun _ _ h ↦ min_le_min_right c (max_le_max_right b h)

/-- Lower saturation bound `b ≤ satLin b c t` when `b ≤ c`. -/
theorem left_le_satLin {b c : ℝ} (hbc : b ≤ c) (t : ℝ) : b ≤ satLin b c t :=
  le_min (le_max_right t b) hbc

/-- Upper saturation bound `satLin b c t ≤ c`. -/
theorem satLin_le_right (b c t : ℝ) : satLin b c t ≤ c := min_le_right _ _

/-- Upper domination `satLin b c t ≤ b + relu (t - b)`. -/
theorem satLin_le_relu_add (b c t : ℝ) : satLin b c t ≤ b + relu (t - b) := by
  rw [satLin_def, relu_def]
  have h : max t b = b + max (t - b) 0 := by
    rcases le_total t b with hle | hle
    · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
    · rw [max_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
  rw [← h]; exact min_le_left _ _

end Activations

/-! ### Graphs of box-constrained activations and convex-hull helpers -/

section GraphOnBox

variable {ι : Type*} [Fintype ι]

/-- Graph of `y ↦ f (dotProduct a y)` over `box lb ub`. -/
def graphOnBox (a lb ub : ι → ℝ) (f : ℝ → ℝ) : Set ((ι → ℝ) × ℝ) :=
  {p | p.1 ∈ box lb ub ∧ p.2 = f (dotProduct a p.1)}

/-- Definitional equality for `graphOnBox`. -/
theorem graphOnBox_def (a lb ub : ι → ℝ) (f : ℝ → ℝ) :
    graphOnBox a lb ub f = {p | p.1 ∈ box lb ub ∧ p.2 = f (dotProduct a p.1)} := rfl

@[simp, grind =]
theorem mem_graphOnBox {a lb ub : ι → ℝ} {f : ℝ → ℝ} {p : (ι → ℝ) × ℝ} :
    p ∈ graphOnBox a lb ub f ↔ p.1 ∈ box lb ub ∧ p.2 = f (dotProduct a p.1) := Iff.rfl

/-- Vertical interpolation inside `convexHull ℝ (graphOnBox a lb ub f)`. -/
theorem mem_convexHull_graphOnBox_of_between {a lb ub : ι → ℝ} {f : ℝ → ℝ} {y : ι → ℝ}
    {w_lo w w_hi : ℝ}
    (hlo : (y, w_lo) ∈ convexHull ℝ (graphOnBox a lb ub f))
    (hhi : (y, w_hi) ∈ convexHull ℝ (graphOnBox a lb ub f))
    (hle₁ : w_lo ≤ w) (hle₂ : w ≤ w_hi) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub f) := by
  by_cases heq : w_lo = w_hi
  · exact (le_antisymm (hle₂.trans heq.symm.le) hle₁) ▸ hlo
  · have hpos : 0 < w_hi - w_lo := sub_pos.mpr (lt_of_le_of_ne (hle₁.trans hle₂) heq)
    set t := (w - w_lo) / (w_hi - w_lo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle₁) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hcomb := convex_convexHull ℝ (graphOnBox a lb ub f) hlo hhi
      (sub_nonneg.mpr ht1) ht0 (by ring)
    have hpt : (1 - t) • (y, w_lo) + t • (y, w_hi) = (y, w) := by
      ext i
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
        have hne : w_hi - w_lo ≠ 0 := hpos.ne'; field_simp [hne]; ring
    rwa [hpt] at hcomb

/-- Two-point convex combination membership in `convexHull ℝ (graphOnBox a lb ub f)`. -/
theorem mem_convexHull_graphOnBox_of_split {a lb ub : ι → ℝ} {f : ℝ → ℝ} {y y₀ y₁ : ι → ℝ}
    {τ w : ℝ} (hy₀ : y₀ ∈ box lb ub) (hy₁ : y₁ ∈ box lb ub) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hy : (1 - τ) • y₀ + τ • y₁ = y)
    (hw : (1 - τ) * f (dotProduct a y₀) + τ * f (dotProduct a y₁) = w) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub f) := by
  have h0 : (y₀, f (dotProduct a y₀)) ∈ convexHull ℝ (graphOnBox a lb ub f) :=
    subset_convexHull ℝ _ ⟨hy₀, rfl⟩
  have h1 : (y₁, f (dotProduct a y₁)) ∈ convexHull ℝ (graphOnBox a lb ub f) :=
    subset_convexHull ℝ _ ⟨hy₁, rfl⟩
  have hcomb := convex_convexHull ℝ (graphOnBox a lb ub f) h0 h1
    (sub_nonneg.mpr hτ1) hτ0 (by ring)
  have hpt : (1 - τ) • (y₀, f (dotProduct a y₀)) + τ • (y₁, f (dotProduct a y₁)) = (y, w) := by
    ext i
    · simpa only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        congr_fun hy i
    · simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hw
  rwa [hpt] at hcomb

/-- Negation symmetry of the convex hull of a box-constrained graph when `g (-t) = -f t`. -/
theorem mem_convexHull_graphOnBox_neg_iff {a lb ub : ι → ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ t, g (-t) = -f t) (y : ι → ℝ) (w : ℝ) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub f) ↔
      (y, -w) ∈ convexHull ℝ (graphOnBox (-a) lb ub g) := by
  let φ : ((ι → ℝ) × ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ) :=
    { toFun := fun p ↦ (p.1, -p.2)
      map_add' := fun p q ↦ Prod.ext rfl (by simp only [Prod.snd_add]; ring)
      map_smul' := fun r p ↦ Prod.ext rfl (by simp) }
  have himg : φ '' graphOnBox a lb ub f = graphOnBox (-a) lb ub g := by
    ext ⟨y', w'⟩
    simp only [Set.mem_image, mem_graphOnBox, φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨y₀, w₀⟩, ⟨hy₀, hw₀⟩, hy_eq, hw_eq⟩
      dsimp only at hy₀ hw₀ hy_eq hw_eq
      subst hy_eq; rw [← hw_eq, hw₀, neg_dotProduct, hfg]; exact ⟨hy₀, rfl⟩
    · rintro ⟨hy', rfl⟩
      refine ⟨(y', -g (dotProduct (-a) y')), ⟨hy', ?_⟩, rfl, neg_neg _⟩
      rw [neg_dotProduct, hfg, neg_neg]
  have hconv : φ '' convexHull ℝ (graphOnBox a lb ub f) =
      convexHull ℝ (graphOnBox (-a) lb ub g) := by
    rw [φ.image_convexHull, himg]
  constructor
  · intro h; rw [← hconv]; exact ⟨(y, w), h, rfl⟩
  · intro h
    rw [← hconv] at h
    rcases h with ⟨⟨y₀, w₀⟩, hmem, heq⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hw⟩
    have hw' : w₀ = w := by linarith
    rwa [hw'] at hmem

end GraphOnBox

end Optimization
