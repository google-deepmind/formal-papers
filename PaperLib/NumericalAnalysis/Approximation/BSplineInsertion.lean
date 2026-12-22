module

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Böhm Knot Insertion, Clamped NURBS Spaces, and Rational Derivatives

Böhm single-knot insertion for `ℤ`-indexed Cox–de Boor B-splines and clamped rational NURBS spaces
on top of `PaperLib.NumericalAnalysis.Approximation.{BSpline,BSplineCalculus}`:

1. **Knot insertion & Böhm weights (`BSpline`)**: `insertKnot`, monotonicity, clamped knot
   preservation, `boehmRatio`, `boehmWeight`, `boehmCoeff`, convex-hull bounds, positivity,
   multiplicity-threshold simplification, and clamped endpoint weight invariance.
2. **Böhm's theorem & clamped spline spaces (`BSpline`)**: `zBasis_eq_boehm_comb`,
   `sum_boehmCoeff_mul_zBasis_insertKnot`, `boehmCoeff_unique_clamped`, `clampedSplineSpace`,
   `clampedSplineSpace_le_insertKnot`, and `clampedSplineModuleBasis`.
3. **Clamped NURBS, insertion, derivatives, and bases (`NURBS`)**: `clampedWeightDenom` and
   `clampedBasis` bridged to `NURBS.weightSum` and `NURBS.basis`, positivity, `[0, 1]` bounds,
   partition of unity, support, endpoint values/limits, weight-denominator invariance,
   `existsUnique_refined_weights_clamped`, `boehmNurbsRefinedCoeff`,
   `nurbsCombination_coarse_eq_fine_boehm`, `nurbsDifference_coarse_fine_eq`,
   `clampedNurbsSpace_le_insertKnot`, quotient-rule derivatives, linear independence,
   `clampedNurbsModuleBasis`, and concrete linear midpoint-insertion witnesses.

## Main declarations

* `BSpline.insertKnot`, `BSpline.monotone_insertKnot`, `BSpline.isClampedKnotVector_insertKnot`,
  `BSpline.boehmRatio`, `BSpline.boehmWeight`, `BSpline.boehmCoeff`, `BSpline.boehmCoeff_pos`,
  `BSpline.boehmCoeff_endpoint_weights_eq`, `BSpline.zBasis_eq_boehm_comb`,
  `BSpline.sum_boehmCoeff_mul_zBasis_insertKnot`, `BSpline.boehmCoeff_unique_clamped`,
  `BSpline.clampedSplineSpace`, `BSpline.clampedSplineSpace_le_insertKnot`,
  `BSpline.clampedSplineModuleBasis`, `BSpline.exists_linear_midpoint_insertion_witness`
* `NURBS.clampedWeightDenom`, `NURBS.clampedBasis`, `NURBS.clampedWeightDenom_pos`,
  `NURBS.sum_clampedBasis_eq_one`, `NURBS.clampedBasis_left_eq`, `NURBS.tendsto_clampedBasis_right`,
  `NURBS.clampedWeightDenom_insertKnot_eq`, `NURBS.existsUnique_refined_weights_clamped`,
  `NURBS.boehmNurbsRefinedCoeff`, `NURBS.nurbsCombination_coarse_eq_fine_boehm`,
  `NURBS.nurbsDifference_coarse_fine_eq`, `NURBS.clampedNurbsSpace_le_insertKnot`,
  `NURBS.hasDerivAt_clampedWeightDenom_succ`, `NURBS.hasDerivAt_clampedBasis_succ`,
  `NURBS.linearIndependent_clampedNurbsBasis`, `NURBS.clampedNurbsModuleBasis`,
  `NURBS.exists_linear_midpoint_nurbs_insertion_witness`
-/

@[expose] public section

namespace BSpline

/-! ### 1. Single-Knot Insertion and Böhm Convex-Combination Weights -/

/-- Insert a knot `z : ℝ` after index `k : ℤ` into `t : ℤ → ℝ`, shifting indices `> k` by `+1`. -/
def insertKnot (t : ℤ → ℝ) (k : ℤ) (z : ℝ) (i : ℤ) : ℝ :=
  if i ≤ k then t i else if i = k + 1 then z else t (i - 1)

theorem insertKnot_def (t : ℤ → ℝ) (k : ℤ) (z : ℝ) :
    insertKnot t k z = fun i ↦ if i ≤ k then t i else if i = k + 1 then z else t (i - 1) := rfl

@[simp, grind =] theorem insertKnot_apply (t : ℤ → ℝ) (k : ℤ) (z : ℝ) (i : ℤ) :
    insertKnot t k z i = if i ≤ k then t i else if i = k + 1 then z else t (i - 1) := rfl

theorem insertKnot_of_le (t : ℤ → ℝ) {k i : ℤ} (z : ℝ) (hi : i ≤ k) :
    insertKnot t k z i = t i := by simp [insertKnot_apply, hi]

@[simp high]
theorem insertKnot_succ (t : ℤ → ℝ) (k : ℤ) (z : ℝ) : insertKnot t k z (k + 1) = z := by
  rw [insertKnot_apply, ite_eq_right (by omega), ite_eq_left rfl]

theorem insertKnot_of_gt_succ (t : ℤ → ℝ) {k i : ℤ} (z : ℝ) (hi : k + 1 < i) :
    insertKnot t k z i = t (i - 1) := by
  rw [insertKnot_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Single-knot insertion preserves monotonicity whenever `t k ≤ z ≤ t (k + 1)`. -/
theorem monotone_insertKnot {t : ℤ → ℝ} (ht : Monotone t) (k : ℤ) (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) : Monotone (insertKnot t k z) := by
  intro i j hij; simp only [insertKnot_apply]; split_ifs with hi1 hj1 hj2 hi2 hj2
  · exact ht hij
  · exact (ht hi1).trans hleft
  · exact ht (by omega)
  · omega
  · exact le_rfl
  · exact hright.trans (ht (by omega))
  · omega
  · omega
  · exact ht (by omega)

/-- Inserting `z ∈ (a, b)` with `t k ≤ z ≤ t (k + 1)` at `0 ≤ k ≤ N - p - 1` into a degree-`p`
clamped knot vector on `[a, b]` yields a degree-`p` clamped knot vector with upper index `N + 1`. -/
theorem isClampedKnotVector_insertKnot {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {k : ℤ} (z : ℝ) (hk0 : 0 ≤ k)
    (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (ha : a < z) (hb : z < b) : IsClampedKnotVector (insertKnot t k z) p (N + 1) a b := by
  have hpN := ht.add_one_le
  refine ⟨by omega, ht.lt_endpoints, monotone_insertKnot ht.monotone k z hleft hright,
    fun i hi ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [Finset.mem_Icc] at hi; rw [insertKnot_of_le t z (by omega)]
    exact ht.left_clamped (Finset.mem_Icc.mpr hi)
  · rcases eq_or_lt_of_le hk0 with rfl | hk1
    · simpa using ha
    · rw [insertKnot_of_le t z (by omega)]; exact ht.lt_one
  · rw [show ((N + 1 : ℕ) : ℤ) - (p : ℤ) - 1 = (N : ℤ) - (p : ℤ) by omega]
    rcases eq_or_lt_of_le hkN with rfl | hklt
    · simpa [sub_add_cancel] using hb
    · rw [insertKnot_of_gt_succ t z (by omega)]; exact ht.sub_one_lt
  · rw [Finset.mem_Icc] at hi; rw [insertKnot_of_gt_succ t z (by omega)]
    exact ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Inserting `z` after an index `0 ≤ k ≤ N` adjoins `z` to `BSpline.interiorAndRightNodes`. -/
theorem interiorAndRightNodes_insertKnot (t : ℤ → ℝ) (N : ℕ) {k : ℤ} (z : ℝ)
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ)) :
    interiorAndRightNodes (insertKnot t k z) (N + 1) = insert z (interiorAndRightNodes t N) := by
  ext x; simp only [mem_interiorAndRightNodes, Finset.mem_Icc, Finset.mem_insert]; constructor
  · rintro ⟨i, ⟨hi1, hiN⟩, rfl⟩; rcases lt_trichotomy i (k + 1) with hlt | rfl | hgt
    · rw [insertKnot_of_le t z (by omega)]; exact Or.inr ⟨i, ⟨hi1, by omega⟩, rfl⟩
    · rw [insertKnot_succ]; exact Or.inl rfl
    · rw [insertKnot_of_gt_succ t z hgt]; exact Or.inr ⟨i - 1, ⟨by omega, by omega⟩, rfl⟩
  · rintro (rfl | ⟨i, ⟨hi1, hiN⟩, rfl⟩)
    · exact ⟨k + 1, ⟨by omega, by omega⟩, insertKnot_succ t k x⟩
    · by_cases hi : i ≤ k
      · exact ⟨i, ⟨hi1, by omega⟩, insertKnot_of_le t z hi⟩
      · exact ⟨i + 1, ⟨by omega, by omega⟩, by
          rw [insertKnot_of_gt_succ t z (by omega), add_sub_cancel_right]⟩

/-- Böhm knot-insertion ratio `(z - t (j - 1)) / (t (j + p - 1) - t (j - 1))`. -/
noncomputable def boehmRatio (t : ℤ → ℝ) (p : ℕ) (z : ℝ) (j : ℤ) : ℝ :=
  (z - t (j - 1)) / (t (j + (p : ℤ) - 1) - t (j - 1))

theorem boehmRatio_def (t : ℤ → ℝ) (p : ℕ) (z : ℝ) :
    boehmRatio t p z = fun j ↦ (z - t (j - 1)) / (t (j + (p : ℤ) - 1) - t (j - 1)) := rfl

@[simp, grind =] theorem boehmRatio_apply (t : ℤ → ℝ) (p : ℕ) (z : ℝ) (j : ℤ) :
    boehmRatio t p z j = (z - t (j - 1)) / (t (j + (p : ℤ) - 1) - t (j - 1)) := rfl

/-- Nonnegativity of `BSpline.boehmRatio` on `k + 1 - p < j ≤ k + 1` for `t k ≤ z ≤ t (k + 1)`. -/
theorem boehmRatio_nonneg {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) {k j : ℤ} (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (hlo : k + 1 - (p : ℤ) < j) (hhi : j ≤ k + 1) :
    0 ≤ boehmRatio t p z j := by
  have h1 := (ht (by omega : j - 1 ≤ k)).trans hleft
  have h2 := hright.trans (ht (by omega : k + 1 ≤ j + (p : ℤ) - 1))
  exact div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (h1.trans h2))

/-- Upper bound `BSpline.boehmRatio ≤ 1` on `k + 1 - p < j ≤ k + 1` for `t k ≤ z ≤ t (k + 1)`. -/
theorem boehmRatio_le_one {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) {k j : ℤ} (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (hlo : k + 1 - (p : ℤ) < j) (hhi : j ≤ k + 1) :
    boehmRatio t p z j ≤ 1 := by
  rw [boehmRatio_apply]
  have h1 := (ht (by omega : j - 1 ≤ k)).trans hleft
  have h2 := hright.trans (ht (by omega : k + 1 ≤ j + (p : ℤ) - 1))
  rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
  · rw [heq, sub_self, div_zero]; exact zero_le_one
  · exact (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right h2 _)

/-- Multiplicity-threshold evaluation `BSpline.boehmRatio = 1` when `t (j + p - 1) = z`. -/
theorem boehmRatio_eq_one_of_knot_eq (t : ℤ → ℝ) (p : ℕ) (z : ℝ) (j : ℤ)
    (hlt : t (j - 1) < z) (heq : t (j + (p : ℤ) - 1) = z) : boehmRatio t p z j = 1 := by
  rw [boehmRatio_apply, heq, div_self (sub_ne_zero.mpr (ne_of_gt hlt))]

/-- Piecewise Böhm convex-combination weight `α_j ∈ [0, 1]` for inserting `z` after index `k`. -/
noncomputable def boehmWeight (t : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ) (j : ℤ) : ℝ :=
  if j ≤ k + 1 - (p : ℤ) then 1 else if j ≤ k + 1 then boehmRatio t p z j else 0

theorem boehmWeight_def (t : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ) : boehmWeight t p k z = fun j ↦
    if j ≤ k + 1 - (p : ℤ) then 1 else if j ≤ k + 1 then boehmRatio t p z j else 0 := rfl

@[simp, grind =] theorem boehmWeight_apply (t : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ) (j : ℤ) :
    boehmWeight t p k z j =
      if j ≤ k + 1 - (p : ℤ) then 1 else if j ≤ k + 1 then boehmRatio t p z j else 0 := rfl

theorem boehmWeight_of_le (t : ℤ → ℝ) (p : ℕ) {k j : ℤ} (z : ℝ) (hj : j ≤ k + 1 - (p : ℤ)) :
    boehmWeight t p k z j = 1 := by simp [boehmWeight_apply, hj]

theorem boehmWeight_of_mem_Ioc (t : ℤ → ℝ) (p : ℕ) {k j : ℤ} (z : ℝ)
    (hlo : k + 1 - (p : ℤ) < j) (hhi : j ≤ k + 1) :
    boehmWeight t p k z j = boehmRatio t p z j := by simp [boehmWeight_apply, not_le.mpr hlo, hhi]

theorem boehmWeight_of_gt (t : ℤ → ℝ) (p : ℕ) {k j : ℤ} (z : ℝ) (hj : k + 1 < j) :
    boehmWeight t p k z j = 0 := by
  rw [boehmWeight_apply, ite_eq_right (by omega), ite_eq_right (not_le.mpr hj)]

/-- Nonnegativity of `BSpline.boehmWeight` for `t k ≤ z ≤ t (k + 1)`. -/
theorem boehmWeight_nonneg {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (k : ℤ) (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (j : ℤ) : 0 ≤ boehmWeight t p k z j := by
  rw [boehmWeight_apply]; split_ifs with h1 h2
  · exact zero_le_one
  · exact boehmRatio_nonneg ht p z hleft hright (not_le.mp h1) h2
  · exact le_rfl

/-- Upper bound `BSpline.boehmWeight ≤ 1` for `t k ≤ z ≤ t (k + 1)`. -/
theorem boehmWeight_le_one {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (k : ℤ) (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (j : ℤ) : boehmWeight t p k z j ≤ 1 := by
  rw [boehmWeight_apply]; split_ifs with h1 h2
  · exact le_rfl
  · exact boehmRatio_le_one ht p z hleft hright (not_le.mp h1) h2
  · exact zero_le_one

/-- Böhm refined coefficient `c⁺ j = α_j * c j + (1 - α_j) * c (j - 1)`. -/
noncomputable def boehmCoeff (t : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ) (c : ℤ → ℝ) (j : ℤ) : ℝ :=
  boehmWeight t p k z j * c j + (1 - boehmWeight t p k z j) * c (j - 1)

theorem boehmCoeff_def (t : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ) (c : ℤ → ℝ) : boehmCoeff t p k z c =
    fun j ↦ boehmWeight t p k z j * c j + (1 - boehmWeight t p k z j) * c (j - 1) := rfl

@[simp, grind =] theorem boehmCoeff_apply (t : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ)
    (c : ℤ → ℝ) (j : ℤ) : boehmCoeff t p k z c j =
      boehmWeight t p k z j * c j + (1 - boehmWeight t p k z j) * c (j - 1) := rfl

theorem boehmCoeff_of_le (t : ℤ → ℝ) (p : ℕ) {k j : ℤ} (z : ℝ) (c : ℤ → ℝ)
    (hj : j ≤ k + 1 - (p : ℤ)) : boehmCoeff t p k z c j = c j := by
  rw [boehmCoeff_apply, boehmWeight_of_le t p z hj]; ring

theorem boehmCoeff_of_gt (t : ℤ → ℝ) (p : ℕ) {k j : ℤ} (z : ℝ) (c : ℤ → ℝ) (hj : k + 1 < j) :
    boehmCoeff t p k z c j = c (j - 1) := by rw [boehmCoeff_apply, boehmWeight_of_gt t p z hj]; ring

/-- Multiplicity-threshold simplification: `boehmCoeff t p k z c j = c j` when `t (j + p - 1) = z`.
-/
theorem boehmCoeff_eq_self_of_knot_eq (t : ℤ → ℝ) (p : ℕ) {k j : ℤ} (z : ℝ) (c : ℤ → ℝ)
    (hjk : j ≤ k + 1) (hlt : t (j - 1) < z) (heq : t (j + (p : ℤ) - 1) = z) :
    boehmCoeff t p k z c j = c j := by
  by_cases hj : j ≤ k + 1 - (p : ℤ)
  · exact boehmCoeff_of_le t p z c hj
  · rw [boehmCoeff_apply, boehmWeight_of_mem_Ioc t p z (not_le.mp hj) hjk,
      boehmRatio_eq_one_of_knot_eq t p z j hlt heq]; ring

/-- Convex-hull lower bound: `min (c (j - 1)) (c j) ≤ boehmCoeff t p k z c j`. -/
theorem min_le_boehmCoeff {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (k : ℤ) (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (c : ℤ → ℝ) (j : ℤ) :
    min (c (j - 1)) (c j) ≤ boehmCoeff t p k z c j := by
  rw [boehmCoeff_apply]; nlinarith [boehmWeight_nonneg ht p k z hleft hright j,
    boehmWeight_le_one ht p k z hleft hright j, min_le_left (c (j - 1)) (c j),
    min_le_right (c (j - 1)) (c j)]

/-- Convex-hull upper bound: `boehmCoeff t p k z c j ≤ max (c (j - 1)) (c j)`. -/
theorem boehmCoeff_le_max {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (k : ℤ) (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (c : ℤ → ℝ) (j : ℤ) :
    boehmCoeff t p k z c j ≤ max (c (j - 1)) (c j) := by
  rw [boehmCoeff_apply]; nlinarith [boehmWeight_nonneg ht p k z hleft hright j,
    boehmWeight_le_one ht p k z hleft hright j, le_max_left (c (j - 1)) (c j),
    le_max_right (c (j - 1)) (c j)]

/-- Pointwise strict positivity preservation of `BSpline.boehmCoeff`. -/
theorem boehmCoeff_pos {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (k : ℤ) (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) {c : ℤ → ℝ} {j : ℤ}
    (hc0 : 0 < c (j - 1)) (hc1 : 0 < c j) : 0 < boehmCoeff t p k z c j :=
  lt_of_lt_of_le (lt_min hc0 hc1) (min_le_boehmCoeff ht p k z hleft hright c j)

/-- Clamped strict positivity preservation on `Finset.Icc (1 - p) (N + 1 - p)`. -/
theorem boehmCoeff_pos_clamped {t : ℤ → ℝ} (ht : Monotone t) (p N : ℕ) {k : ℤ} (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    {c : ℤ → ℝ} (hc : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < c i)
    {j : ℤ} (hj : j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ))) :
    0 < boehmCoeff t p k z c j := by
  rw [Finset.mem_Icc] at hj; by_cases h1 : j ≤ k + 1 - (p : ℤ)
  · rw [boehmCoeff_of_le t p z c h1]; exact hc j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
  · by_cases h2 : j ≤ k + 1
    · exact boehmCoeff_pos ht p k z hleft hright
        (hc (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hc j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩))
    · rw [boehmCoeff_of_gt t p z c (not_le.mp h2)]
      exact hc (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Clamped endpoint coefficient invariance at `1 - p` and `(N + 1) - p`. -/
theorem boehmCoeff_endpoint_weights_eq (t : ℤ → ℝ) (p N : ℕ) {k : ℤ} (z : ℝ) (c : ℤ → ℝ)
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1) :
    boehmCoeff t p k z c (1 - (p : ℤ)) = c (1 - (p : ℤ)) ∧
      boehmCoeff t p k z c (((N + 1 : ℕ) : ℤ) - (p : ℤ)) = c ((N : ℤ) - (p : ℤ)) :=
  ⟨boehmCoeff_of_le t p z c (by omega), by
    rw [boehmCoeff_of_gt t p z c (by omega),
      show ((N + 1 : ℕ) : ℤ) - (p : ℤ) - 1 = (N : ℤ) - (p : ℤ) by omega]⟩

/-! ### 2. Böhm's Knot-Insertion Theorem and Clamped Spline Spaces -/

private lemma lt_insertKnot_of_zBasis_ne_zero {t : ℤ → ℝ} (ht : Monotone t) {k : ℤ} {z : ℝ}
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) {p : ℕ} {j : ℤ} {x : ℝ}
    (hb : zBasis (insertKnot t k z) p j x ≠ 0) :
    insertKnot t k z (j - 1) < insertKnot t k z (j + (p : ℤ)) :=
  have h := mem_Ico_of_zBasis_ne_zero (monotone_insertKnot ht k z hleft hright) hb
  h.1.trans_lt h.2

private lemma boehm_term0_eq {t : ℤ → ℝ} (ht : Monotone t) {k : ℤ} {z : ℝ}
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (p : ℕ) (i : ℤ) (x : ℝ) :
    ((x - t (i - 1)) / (t (i + (p : ℤ)) - t (i - 1))) * boehmWeight t p k z i *
        zBasis (insertKnot t k z) p i x =
      boehmWeight t (p + 1) k z i * ((x - insertKnot t k z (i - 1)) /
        (insertKnot t k z (i + (p : ℤ)) - insertKnot t k z (i - 1))) *
        zBasis (insertKnot t k z) p i x := by
  by_cases hb : zBasis (insertKnot t k z) p i x = 0
  · simp [hb]
  · have hlt := lt_insertKnot_of_zBasis_ne_zero ht hleft hright hb
    congr 1; by_cases h1 : i ≤ k - (p : ℤ)
    · rw [boehmWeight_of_le t p z (by omega), boehmWeight_of_le t (p + 1) z (by omega),
        insertKnot_of_le t z (by omega), insertKnot_of_le t z (by omega)]; ring
    · by_cases h2 : i = k + 1 - (p : ℤ)
      · subst h2; rw [insertKnot_of_le t z (by omega),
          show k + 1 - (p : ℤ) + (p : ℤ) = k + 1 by omega, insertKnot_succ] at hlt ⊢
        rw [boehmWeight_of_le t p z le_rfl, boehmWeight_of_mem_Ioc t (p + 1) z (by omega)
          (by omega), boehmRatio_apply,
          show k + 1 - (p : ℤ) + ((p + 1 : ℕ) : ℤ) - 1 = k + 1 by omega]
        have := sub_ne_zero.mpr (ne_of_gt hlt)
        have := sub_ne_zero.mpr (ne_of_gt (hlt.trans_le hright)); field_simp
      · by_cases h3 : i ≤ k + 1
        · rw [boehmWeight_of_mem_Ioc t p z (by omega) h3,
            boehmWeight_of_mem_Ioc t (p + 1) z (by omega) h3, boehmRatio_apply, boehmRatio_apply,
            show i + ((p + 1 : ℕ) : ℤ) - 1 = i + (p : ℤ) by omega,
            insertKnot_of_le t z (by omega), insertKnot_of_gt_succ t z (by omega)]; ring
        · rw [boehmWeight_of_gt t p z (not_le.mp h3),
            boehmWeight_of_gt t (p + 1) z (not_le.mp h3)]; ring

private lemma boehm_term2_eq {t : ℤ → ℝ} (ht : Monotone t) {k : ℤ} {z : ℝ}
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (p : ℕ) (i : ℤ) (x : ℝ) :
    ((t (i + (p : ℤ) + 1) - x) / (t (i + (p : ℤ) + 1) - t i)) *
        (1 - boehmWeight t p k z (i + 2)) * zBasis (insertKnot t k z) p (i + 2) x =
      (1 - boehmWeight t (p + 1) k z (i + 1)) * ((insertKnot t k z (i + (p : ℤ) + 2) - x) /
        (insertKnot t k z (i + (p : ℤ) + 2) - insertKnot t k z (i + 1))) *
        zBasis (insertKnot t k z) p (i + 2) x := by
  by_cases hb : zBasis (insertKnot t k z) p (i + 2) x = 0
  · simp [hb]
  · have hlt := lt_insertKnot_of_zBasis_ne_zero ht hleft hright hb
    rw [show i + 2 - 1 = i + 1 by omega, show i + 2 + (p : ℤ) = i + (p : ℤ) + 2 by omega] at hlt
    congr 1; by_cases h1 : i + 1 ≤ k - (p : ℤ)
    · rw [boehmWeight_of_le t p z (by omega), boehmWeight_of_le t (p + 1) z (by omega)]; ring
    · by_cases h2 : i + 1 ≤ k
      · rw [insertKnot_of_le t z h2, insertKnot_of_gt_succ t z (by omega),
          show i + (p : ℤ) + 2 - 1 = i + (p : ℤ) + 1 by omega] at hlt ⊢
        rw [boehmWeight_of_mem_Ioc t p z (by omega) (by omega),
          boehmWeight_of_mem_Ioc t (p + 1) z (by omega) (by omega), boehmRatio_apply,
          boehmRatio_apply, show i + 2 - 1 = i + 1 by omega,
          show i + 2 + (p : ℤ) - 1 = i + (p : ℤ) + 1 by omega, show i + 1 - 1 = i by omega,
          show i + 1 + ((p + 1 : ℕ) : ℤ) - 1 = i + (p : ℤ) + 1 by omega]
        have := sub_ne_zero.mpr (ne_of_gt hlt)
        have := sub_ne_zero.mpr (ne_of_gt ((ht (by omega : i ≤ i + 1)).trans_lt hlt))
        field_simp; ring
      · by_cases h3 : i = k
        · subst h3; rw [insertKnot_succ, insertKnot_of_gt_succ t z (by omega),
            show i + (p : ℤ) + 2 - 1 = i + (p : ℤ) + 1 by omega] at hlt ⊢
          rw [boehmWeight_of_gt t p z (by omega), boehmWeight_of_mem_Ioc t (p + 1) z (by omega)
            le_rfl, boehmRatio_apply, show i + 1 - 1 = i by omega,
            show i + 1 + ((p + 1 : ℕ) : ℤ) - 1 = i + (p : ℤ) + 1 by omega]
          have := sub_ne_zero.mpr (ne_of_gt hlt)
          have := sub_ne_zero.mpr (ne_of_gt (hleft.trans_lt hlt)); field_simp; ring
        · rw [boehmWeight_of_gt t p z (by omega), boehmWeight_of_gt t (p + 1) z (by omega),
            insertKnot_of_gt_succ t z (by omega), insertKnot_of_gt_succ t z (by omega),
            show i + 1 - 1 = i by omega, show i + (p : ℤ) + 2 - 1 = i + (p : ℤ) + 1 by omega]; ring

private lemma boehm_term1_eq {t : ℤ → ℝ} (ht : Monotone t) {k : ℤ} {z : ℝ}
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (p : ℕ) (i : ℤ) (x : ℝ) :
    (((x - t (i - 1)) / (t (i + (p : ℤ)) - t (i - 1))) * (1 - boehmWeight t p k z (i + 1)) +
        ((t (i + (p : ℤ) + 1) - x) / (t (i + (p : ℤ) + 1) - t i)) *
          boehmWeight t p k z (i + 1)) * zBasis (insertKnot t k z) p (i + 1) x =
      (boehmWeight t (p + 1) k z i * ((insertKnot t k z (i + (p : ℤ) + 1) - x) /
          (insertKnot t k z (i + (p : ℤ) + 1) - insertKnot t k z i)) +
        (1 - boehmWeight t (p + 1) k z (i + 1)) * ((x - insertKnot t k z i) /
          (insertKnot t k z (i + (p : ℤ) + 1) - insertKnot t k z i))) *
        zBasis (insertKnot t k z) p (i + 1) x := by
  by_cases hb : zBasis (insertKnot t k z) p (i + 1) x = 0
  · simp [hb]
  · have hlt := lt_insertKnot_of_zBasis_ne_zero ht hleft hright hb
    rw [show i + 1 - 1 = i by omega, show i + 1 + (p : ℤ) = i + (p : ℤ) + 1 by omega] at hlt
    congr 1; by_cases h1 : i + 1 ≤ k - (p : ℤ)
    · rw [boehmWeight_of_le t p z (by omega), boehmWeight_of_le t (p + 1) z (by omega),
        boehmWeight_of_le t (p + 1) z (by omega),
        insertKnot_of_le t z (by omega), insertKnot_of_le t z (by omega)]; ring
    · by_cases h2 : i = k - (p : ℤ)
      · subst h2; rw [insertKnot_of_le t z (by omega : k - (p : ℤ) ≤ k),
          show k - (p : ℤ) + (p : ℤ) + 1 = k + 1 by omega, insertKnot_succ] at hlt ⊢
        rw [boehmWeight_of_le t p z (by omega), boehmWeight_of_le t (p + 1) z (by omega),
          boehmWeight_of_mem_Ioc t (p + 1) z (by omega) (by omega), boehmRatio_apply,
          show k - (p : ℤ) + 1 - 1 = k - (p : ℤ) by omega,
          show k - (p : ℤ) + 1 + ((p + 1 : ℕ) : ℤ) - 1 = k + 1 by omega]
        have := sub_ne_zero.mpr (ne_of_gt hlt)
        have := sub_ne_zero.mpr (ne_of_gt (hlt.trans_le hright)); field_simp; ring
      · by_cases h3 : i ≤ k
        · rw [insertKnot_of_le t z h3, insertKnot_of_gt_succ t z (by omega),
            show i + (p : ℤ) + 1 - 1 = i + (p : ℤ) by omega] at hlt ⊢
          rw [boehmWeight_of_mem_Ioc t p z (by omega) (by omega),
            boehmWeight_of_mem_Ioc t (p + 1) z (by omega) (by omega),
            boehmWeight_of_mem_Ioc t (p + 1) z (by omega) (by omega), boehmRatio_apply,
            boehmRatio_apply, boehmRatio_apply, show i + 1 - 1 = i by omega,
            show i + 1 + (p : ℤ) - 1 = i + (p : ℤ) by omega,
            show i + ((p + 1 : ℕ) : ℤ) - 1 = i + (p : ℤ) by omega,
            show i + 1 + ((p + 1 : ℕ) : ℤ) - 1 = i + (p : ℤ) + 1 by omega]
          have := sub_ne_zero.mpr (ne_of_gt hlt)
          have := sub_ne_zero.mpr (ne_of_gt ((ht (by omega : i - 1 ≤ i)).trans_lt hlt))
          have := sub_ne_zero.mpr (ne_of_gt (hlt.trans_le
            (ht (by omega : i + (p : ℤ) ≤ i + (p : ℤ) + 1)))); field_simp; ring
        · by_cases h4 : i = k + 1
          · subst h4; rw [insertKnot_succ, insertKnot_of_gt_succ t z (by omega),
              show k + 1 + (p : ℤ) + 1 - 1 = k + 1 + (p : ℤ) by omega] at hlt ⊢
            rw [boehmWeight_of_gt t p z (by omega), boehmWeight_of_mem_Ioc t (p + 1) z (by omega)
              le_rfl, boehmWeight_of_gt t (p + 1) z (by omega), boehmRatio_apply,
              show k + 1 - 1 = k by omega,
              show k + 1 + ((p + 1 : ℕ) : ℤ) - 1 = k + 1 + (p : ℤ) by omega]
            have := sub_ne_zero.mpr (ne_of_gt hlt)
            have := sub_ne_zero.mpr (ne_of_gt (hleft.trans_lt hlt)); field_simp; ring
          · rw [boehmWeight_of_gt t p z (by omega), boehmWeight_of_gt t (p + 1) z (by omega),
              boehmWeight_of_gt t (p + 1) z (by omega), insertKnot_of_gt_succ t z (by omega),
              insertKnot_of_gt_succ t z (by omega),
              show i + (p : ℤ) + 1 - 1 = i + (p : ℤ) by omega]; ring

/-- **Böhm's basis refinement identity**: every coarse B-spline `zBasis t p i` is a two-term linear
combination of the refined B-splines at indices `i` and `i + 1` on `insertKnot t k z`. -/
theorem zBasis_eq_boehm_comb {t : ℤ → ℝ} (ht : Monotone t) {k : ℤ} {z : ℝ}
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (p : ℕ) (i : ℤ) (x : ℝ) :
    zBasis t p i x = boehmWeight t p k z i * zBasis (insertKnot t k z) p i x +
      (1 - boehmWeight t p k z (i + 1)) * zBasis (insertKnot t k z) p (i + 1) x := by
  induction p generalizing i with
  | zero =>
    by_cases h1 : i ≤ k
    · rw [boehmWeight_of_le t 0 z (by omega), boehmWeight_of_le t 0 z (by omega), one_mul,
        sub_self, zero_mul, add_zero, zBasis_zero, zBasis_zero,
        insertKnot_of_le t z (by omega), insertKnot_of_le t z h1]
    · by_cases h2 : i = k + 1
      · subst h2
        rw [boehmWeight_of_le t 0 z (by omega), boehmWeight_of_gt t 0 z (by omega), one_mul,
          sub_zero, one_mul, zBasis_zero, zBasis_zero, zBasis_zero, show k + 1 - 1 = k by omega,
          show k + 1 + 1 - 1 = k + 1 by omega, insertKnot_of_le t z le_rfl, insertKnot_succ,
          insertKnot_of_gt_succ t z (by omega), show k + 1 + 1 - 1 = k + 1 by omega]
        by_cases hxz : x < z
        · rw [ite_eq_right fun h : z ≤ x ∧ x < t (k + 1) ↦ not_le_of_gt hxz h.1, add_zero]
          by_cases hxk : t k ≤ x
          · rw [ite_eq_left ⟨hxk, hxz.trans_le hright⟩, ite_eq_left ⟨hxk, hxz⟩]
          · rw [ite_eq_right fun h ↦ hxk h.1, ite_eq_right fun h ↦ hxk h.1]
        · push Not at hxz
          rw [ite_eq_right fun h : t k ≤ x ∧ x < z ↦ not_lt_of_ge hxz h.2, zero_add]
          by_cases hxk1 : x < t (k + 1)
          · rw [ite_eq_left ⟨hleft.trans hxz, hxk1⟩, ite_eq_left ⟨hxz, hxk1⟩]
          · rw [ite_eq_right fun h ↦ hxk1 h.2, ite_eq_right fun h ↦ hxk1 h.2]
      · rw [boehmWeight_of_gt t 0 z (by omega), boehmWeight_of_gt t 0 z (by omega), zero_mul,
          zero_add, sub_zero, one_mul, zBasis_zero, zBasis_zero,
          insertKnot_of_gt_succ t z (by omega), insertKnot_of_gt_succ t z (by omega),
          show i + 1 - 1 = i by omega]
  | succ p ih =>
    rw [zBasis_succ, ih i, ih (i + 1), zBasis_succ (insertKnot t k z) p i,
      zBasis_succ (insertKnot t k z) p (i + 1), show i + 1 + (p : ℤ) = i + (p : ℤ) + 1 by omega,
      show i + (p : ℤ) + 1 + 1 = i + (p : ℤ) + 2 by omega, show i + 1 - 1 = i by omega,
      show i + 1 + 1 = i + 2 by omega]
    linear_combination boehm_term0_eq ht hleft hright p i x +
      boehm_term1_eq ht hleft hright p i x + boehm_term2_eq ht hleft hright p i x

/-- **Böhm's Knot-Insertion Theorem**: for monotone `t`, `t k ≤ z ≤ t (k + 1)`, and `l ≤ k + 1 - p`,
`k + 1 ≤ u`, the coarse spline combination equals the refined combination with Böhm coefficients. -/
theorem sum_boehmCoeff_mul_zBasis_insertKnot {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ)
    {k l u : ℤ} (z : ℝ) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (hl : l ≤ k + 1 - (p : ℤ)) (hu : k + 1 ≤ u) (c : ℤ → ℝ) (x : ℝ) :
    ∑ i ∈ Finset.Icc l u, c i * zBasis t p i x =
      ∑ j ∈ Finset.Icc l (u + 1), boehmCoeff t p k z c j * zBasis (insertKnot t k z) p j x := by
  have h1 : ∑ i ∈ Finset.Icc l u, c i * zBasis t p i x =
      (∑ i ∈ Finset.Icc l u, (boehmWeight t p k z i * c i) * zBasis (insertKnot t k z) p i x) +
        (∑ i ∈ Finset.Icc l u, ((1 - boehmWeight t p k z (i + 1)) * c i) *
          zBasis (insertKnot t k z) p (i + 1) x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [zBasis_eq_boehm_comb ht hleft hright p i x]; ring
  have hL : ∑ i ∈ Finset.Icc l u, (boehmWeight t p k z i * c i) * zBasis (insertKnot t k z) p i x =
      ∑ j ∈ Finset.Icc l (u + 1), (boehmWeight t p k z j * c j) * zBasis (insertKnot t k z) p j x :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnot ↦ by
      rw [Finset.mem_Icc] at hj hnot; rw [boehmWeight_of_gt t p z (by omega), zero_mul, zero_mul]
  have hR_shift : ∑ i ∈ Finset.Icc l u, ((1 - boehmWeight t p k z (i + 1)) * c i) *
        zBasis (insertKnot t k z) p (i + 1) x =
      ∑ j ∈ Finset.Icc (l + 1) (u + 1),
        ((1 - boehmWeight t p k z j) * c (j - 1)) * zBasis (insertKnot t k z) p j x :=
    Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
        by have := (Finset.mem_Icc.mp hi).2; omega⟩) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩)
      (fun _ _ ↦ by rw [add_sub_cancel_right])
  have hR : ∑ j ∈ Finset.Icc (l + 1) (u + 1),
        ((1 - boehmWeight t p k z j) * c (j - 1)) * zBasis (insertKnot t k z) p j x =
      ∑ j ∈ Finset.Icc l (u + 1),
        ((1 - boehmWeight t p k z j) * c (j - 1)) * zBasis (insertKnot t k z) p j x :=
    Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj hnot ↦ by
      rw [Finset.mem_Icc] at hj hnot
      rw [boehmWeight_of_le t p z (by omega), sub_self, zero_mul, zero_mul]
  rw [h1, hL, hR_shift, hR, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [boehmCoeff_apply]; ring

/-- Clamped specialization of `BSpline.sum_boehmCoeff_mul_zBasis_insertKnot`. -/
theorem sum_boehmCoeff_mul_zBasis_insertKnot_clamped {t : ℤ → ℝ} (ht : Monotone t) (p N : ℕ)
    {k : ℤ} (z : ℝ) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1) (c : ℤ → ℝ) (x : ℝ) :
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * zBasis t p i x =
      ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
        boehmCoeff t p k z c j * zBasis (insertKnot t k z) p j x := by
  rw [show (((N + 1 : ℕ) : ℤ) - (p : ℤ)) = ((N : ℤ) - (p : ℤ)) + 1 by omega]
  exact sum_boehmCoeff_mul_zBasis_insertKnot ht p z hleft hright (by omega) (by omega) c x

/-- Uniqueness of Böhm coefficients on a clamped knot vector over `Set.Ico a b`. -/
theorem boehmCoeff_unique_clamped {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ} {k : ℤ} (z : ℝ)
    (ht : Monotone t) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hfine : IsClampedKnotVector (insertKnot t k z) p (N + 1) a b)
    (hsupp : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
      insertKnot t k z (j - 1) < insertKnot t k z (j + (p : ℤ))) (c c' : ℤ → ℝ)
    (heq : ∀ x ∈ Set.Ico a b,
      ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
          c' j * zBasis (insertKnot t k z) p j x =
        ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * zBasis t p i x) :
    ∀ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
      c' j = boehmCoeff t p k z c j := by
  have hzero := eq_zero_of_sum_zBasis_clamped_eq_zero hfine hsupp
    (fun j ↦ c' j - boehmCoeff t p k z c j) fun x hx ↦ by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [heq x hx, sum_boehmCoeff_mul_zBasis_insertKnot_clamped ht p N z hleft hright hk0 hkN c x,
        sub_self]
  exact fun j hj ↦ sub_eq_zero.mp (hzero j hj)

/-- Bounded knot multiplicity `knotMult t (-p) N τ ≤ p + 1` guarantees nondegenerate support. -/
theorem lt_support_endpoints_of_knotMult_le {t : ℤ → ℝ} (ht : Monotone t) (p N : ℕ)
    (hmult : ∀ τ : ℝ, knotMult t (-(p : ℤ)) (N : ℤ) τ ≤ p + 1)
    {i : ℤ} (hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) :
    t (i - 1) < t (i + (p : ℤ)) := by
  rw [Finset.mem_Icc] at hi; refine lt_of_le_of_ne (ht (by omega)) fun heq ↦ ?_
  have hcard := Finset.card_le_card (s := Finset.Icc (i - 1) (i + (p : ℤ)))
    (t := (Finset.Icc (-(p : ℤ)) (N : ℤ)).filter fun j ↦ t j = t (i - 1)) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        le_antisymm ((ht hj.2).trans heq.symm.le) (ht hj.1)⟩
  rw [Int.card_Icc] at hcard; have hbound := hmult (t (i - 1)); rw [knotMult_apply] at hbound; omega

/-- Clamped degree-`p` B-spline subspace spanned by `{zBasis t p i : i ∈ Icc (1 - p) (N - p)}`. -/
noncomputable def clampedSplineSpace (t : ℤ → ℝ) (p N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) -
      (p : ℤ)) ↦ zBasis t p i.val)

theorem clampedSplineSpace_def (t : ℤ → ℝ) (p N : ℕ) : clampedSplineSpace t p N =
  Submodule.span ℝ (Set.range fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦
    zBasis t p i.val) := rfl

theorem zBasis_mem_clampedSplineSpace (t : ℤ → ℝ) (p N : ℕ)
    {i : ℤ} (hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) :
    zBasis t p i ∈ clampedSplineSpace t p N := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Explicit finite linear-combination characterization of `BSpline.clampedSplineSpace`. -/
theorem mem_clampedSplineSpace_iff (t : ℤ → ℝ) (p N : ℕ) (f : ℝ → ℝ) :
    f ∈ clampedSplineSpace t p N ↔ ∃ c : ℤ → ℝ, f = fun x ↦
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * zBasis t p i x := by
  classical
  rw [clampedSplineSpace_def, Submodule.mem_span_range_iff_exists_fun]; constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun i ↦ if hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) then g ⟨i, hi⟩ else 0,
      funext fun x ↦ ?_⟩
    rw [Finset.sum_apply, ← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.property]
  · rintro ⟨c, rfl⟩; refine ⟨fun i ↦ c i.val, funext fun x ↦ ?_⟩
    rw [Finset.sum_apply, ← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- **Subspace nesting under knot insertion**: inserting `z ∈ [t k, t (k + 1)]` produces a larger
clamped spline space. -/
theorem clampedSplineSpace_le_insertKnot {t : ℤ → ℝ} (ht : Monotone t) (p N : ℕ) {k : ℤ} (z : ℝ)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) :
    clampedSplineSpace t p N ≤ clampedSplineSpace (insertKnot t k z) p (N + 1) := by
  rw [clampedSplineSpace_def, Submodule.span_le]; rintro _ ⟨⟨i, hi⟩, rfl⟩
  change zBasis t p i ∈ clampedSplineSpace (insertKnot t k z) p (N + 1)
  rw [(funext fun x ↦ zBasis_eq_boehm_comb ht hleft hright p i x
      : zBasis t p i = boehmWeight t p k z i • zBasis (insertKnot t k z) p i +
        (1 - boehmWeight t p k z (i + 1)) • zBasis (insertKnot t k z) p (i + 1))]
  rw [Finset.mem_Icc] at hi
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (zBasis_mem_clampedSplineSpace _ p (N + 1)
      (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)))
    (Submodule.smul_mem _ _ (zBasis_mem_clampedSplineSpace _ p (N + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))

/-- Bundled `Module.Basis` for `BSpline.clampedSplineSpace t p N`. -/
noncomputable def clampedSplineModuleBasis {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ))) :
    Module.Basis (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) ℝ (clampedSplineSpace t p N) :=
  (Module.Basis.span (linearIndependent_zBasis_clamped ht hsupp)).map (LinearEquiv.ofEq _ _ rfl)

@[simp] theorem clampedSplineModuleBasis_coe_apply {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ)))
    (i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) :
    ((clampedSplineModuleBasis ht hsupp i : clampedSplineSpace t p N) : ℝ → ℝ) =
      zBasis t p i.val := by simp [clampedSplineModuleBasis]; rfl

/-- **Concrete linear knot-insertion witness**: inserting `1 / 2` into the linear Bézier knot vector
on `[0, 1]` yields Böhm coefficients `(1, 2, 3)` for `c = (1, 3)` and reproduces `3 / 2` at `1 / 4`.
-/
theorem exists_linear_midpoint_insertion_witness :
    let t := bezierKnotVector 0 1
    let t' := insertKnot t 0 (1 / 2)
    let c : ℤ → ℝ := fun i ↦ if i ≤ 0 then 1 else 3
    IsClampedKnotVector t' 1 3 0 1 ∧ boehmCoeff t 1 0 (1 / 2) c 0 = 1 ∧
      boehmCoeff t 1 0 (1 / 2) c 1 = 2 ∧ boehmCoeff t 1 0 (1 / 2) c 2 = 3 ∧
      (∑ i ∈ Finset.Icc (0 : ℤ) 1, c i * zBasis t 1 i (1 / 4) = 3 / 2) ∧
      (∑ j ∈ Finset.Icc (0 : ℤ) 2,
        boehmCoeff t 1 0 (1 / 2) c j * zBasis t' 1 j (1 / 4) = 3 / 2) := by
  intro t t' c; have ht := isClampedKnotVector_bezierKnotVector 1 zero_lt_one
  have hleft : t 0 ≤ 1 / 2 := by simp [t]
  have hright : (1 / 2 : ℝ) ≤ t 1 := by simp [t]; norm_num
  have hval : ∑ i ∈ Finset.Icc (0 : ℤ) 1, c i * zBasis t 1 i (1 / 4) = 3 / 2 := by
    rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [c, t, zBasis_succ, zBasis_zero]; norm_num
  have hboehm := sum_boehmCoeff_mul_zBasis_insertKnot_clamped ht.monotone 1 2 (k := 0) (1 / 2)
    hleft hright le_rfl (by omega) c (1 / 4)
  rw [show Finset.Icc (1 - ((1 : ℕ) : ℤ)) (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Finset.Icc 0 1 by
      decide, show Finset.Icc (1 - ((1 : ℕ) : ℤ)) ((((2 + 1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) =
      Finset.Icc 0 2 by decide] at hboehm
  exact ⟨isClampedKnotVector_insertKnot ht (1 / 2) le_rfl (by omega) hleft hright
      (by norm_num) (by norm_num),
    by rw [boehmCoeff_of_le t 1 (1 / 2) c (by omega)]; simp [c],
    by rw [boehmCoeff_apply, boehmWeight_of_mem_Ioc t 1 (k := 0) (1 / 2) (by omega) (by omega),
        boehmRatio_apply]; simp [t, c]; norm_num,
    by rw [boehmCoeff_of_gt t 1 (1 / 2) c (by omega)]; simp [c], hval, hboehm.symm.trans hval⟩

end BSpline

/-! ### 3. Clamped NURBS, Knot Insertion, Derivatives, and Bundled Bases -/

namespace NURBS

/-- Clamped NURBS weight denominator `W(x) = ∑ i ∈ Icc (1 - p) (N - p), w i * zBasis t p i x`. -/
noncomputable def clampedWeightDenom (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w i * BSpline.zBasis t p i x

theorem clampedWeightDenom_def (t w : ℤ → ℝ) (p N : ℕ) : clampedWeightDenom t w p N = fun x ↦
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w i * BSpline.zBasis t p i x := rfl

@[simp, grind =] theorem clampedWeightDenom_apply (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) :
    clampedWeightDenom t w p N x =
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w i * BSpline.zBasis t p i x := rfl

/-- Clamped rational NURBS basis function `R_{i,p}(x) = (w i * zBasis t p i x) / W(x)`. -/
noncomputable def clampedBasis (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) : ℝ :=
  (w i * BSpline.zBasis t p i x) / clampedWeightDenom t w p N x

theorem clampedBasis_def (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) : clampedBasis t w p N i = fun x ↦
    (w i * BSpline.zBasis t p i x) / clampedWeightDenom t w p N x := rfl

@[simp, grind =] theorem clampedBasis_apply (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) :
    clampedBasis t w p N i x = (w i * BSpline.zBasis t p i x) / clampedWeightDenom t w p N x := rfl

/-- **Layer 3 bridge**: `NURBS.clampedWeightDenom` equals `NURBS.weightSum`. -/
theorem clampedWeightDenom_eq_weightSum (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) :
    clampedWeightDenom t w p N x =
      weightSum (fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦ w i.val)
        (fun i ↦ BSpline.zBasis t p i.val x) := by
  rw [clampedWeightDenom_apply, weightSum_def,
    ← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))]; rfl

/-- **Layer 3 bridge**: on active clamped indices, `NURBS.clampedBasis` equals `NURBS.basis`. -/
theorem clampedBasis_eq_basis (t w : ℤ → ℝ) (p N : ℕ)
    (i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) (x : ℝ) :
    clampedBasis t w p N i.val x =
      basis (fun j : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦ w j.val)
        (fun j ↦ BSpline.zBasis t p j.val x) i := by
  rw [clampedBasis_apply, basis_apply, clampedWeightDenom_eq_weightSum]

/-- Strict positivity of `NURBS.clampedWeightDenom` on `Set.Ico a b` under positive weights. -/
theorem clampedWeightDenom_pos {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    {x : ℝ} (hx : x ∈ Set.Ico a b) : 0 < clampedWeightDenom t w p N x := by
  rw [clampedWeightDenom_eq_weightSum]
  refine weightSum_pos_of_sum_eq_one (fun i ↦ hw i.val i.property)
    (fun i ↦ BSpline.zBasis_nonneg ht.monotone p i.val x) ?_
  rw [Finset.univ_eq_attach]
  simpa only [Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))
    (fun i ↦ BSpline.zBasis t p i x)] using BSpline.sum_zBasis_clamped_eq_one ht hx

/-- Nonnegativity of `NURBS.clampedBasis` for nonnegative active weights on `Set.Ico a b`. -/
theorem clampedBasis_nonneg {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 ≤ w j)
    (i : ℤ) {x : ℝ} (hx : x ∈ Set.Ico a b) : 0 ≤ clampedBasis t w p N i x := by
  by_cases hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))
  · rw [clampedBasis_eq_basis t w p N ⟨i, hi⟩ x]
    exact basis_nonneg (fun j : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦ hw j.val j.property)
      (fun j ↦ BSpline.zBasis_nonneg ht.monotone p j.val x) ⟨i, hi⟩
  · have hb : BSpline.zBasis t p i x = 0 := by
      by_contra hne; exact hi (BSpline.mem_clamped_Icc_of_zBasis_ne_zero ht hx hne)
    rw [clampedBasis_apply, hb, mul_zero, zero_div]

/-- Upper bound `NURBS.clampedBasis ≤ 1` for nonnegative active weights on `Set.Ico a b`. -/
theorem clampedBasis_le_one {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 ≤ w j)
    (i : ℤ) {x : ℝ} (hx : x ∈ Set.Ico a b) : clampedBasis t w p N i x ≤ 1 := by
  by_cases hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))
  · rw [clampedBasis_eq_basis t w p N ⟨i, hi⟩ x]
    exact basis_le_one (fun j : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦ hw j.val j.property)
      (fun j ↦ BSpline.zBasis_nonneg ht.monotone p j.val x) ⟨i, hi⟩
  · have hb : BSpline.zBasis t p i x = 0 := by
      by_contra hne; exact hi (BSpline.mem_clamped_Icc_of_zBasis_ne_zero ht hx hne)
    rw [clampedBasis_apply, hb, mul_zero, zero_div]; exact zero_le_one

/-- **Partition of unity for clamped NURBS** on `Set.Ico a b`. -/
theorem sum_clampedBasis_eq_one {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    {x : ℝ} (hx : x ∈ Set.Ico a b) :
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), clampedBasis t w p N i x = 1 := by
  rw [← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))]
  simp_rw [clampedBasis_eq_basis]
  refine sum_basis_eq_one (fun i ↦ hw i.val i.property)
    (fun i ↦ BSpline.zBasis_nonneg ht.monotone p i.val x) ?_
  rw [Finset.univ_eq_attach]
  simpa only [Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))
    (fun i ↦ BSpline.zBasis t p i x)] using BSpline.sum_zBasis_clamped_eq_one ht hx

/-- Vanishing of `NURBS.clampedBasis` outside `Set.Ico (t (i - 1)) (t (i + p))`. -/
theorem clampedBasis_eq_zero_of_not_mem_Ico {t : ℤ → ℝ} (ht : Monotone t) (w : ℤ → ℝ) (p N : ℕ)
    (i : ℤ) {x : ℝ} (hx : x ∉ Set.Ico (t (i - 1)) (t (i + (p : ℤ)))) :
    clampedBasis t w p N i x = 0 := by
  rw [clampedBasis_apply, BSpline.zBasis_eq_zero_of_not_mem_Ico ht p i hx, mul_zero, zero_div]

/-- Half-open support inclusion for `NURBS.clampedBasis`. -/
theorem support_clampedBasis_subset_Ico {t : ℤ → ℝ} (ht : Monotone t) (w : ℤ → ℝ) (p N : ℕ)
    (i : ℤ) : Function.support (clampedBasis t w p N i) ⊆ Set.Ico (t (i - 1)) (t (i + (p : ℤ))) :=
  fun _ hx ↦ by_contra fun hnot ↦ hx (clampedBasis_eq_zero_of_not_mem_Ico ht w p N i hnot)

/-- Compact closed-interval support inclusion for `NURBS.clampedBasis`. -/
theorem support_clampedBasis_subset_Icc {t : ℤ → ℝ} (ht : Monotone t) (w : ℤ → ℝ) (p N : ℕ)
    (i : ℤ) : Function.support (clampedBasis t w p N i) ⊆ Set.Icc (t (i - 1)) (t (i + (p : ℤ))) :=
  (support_clampedBasis_subset_Ico ht w p N i).trans Set.Ico_subset_Icc_self

/-- Extension invariance of `NURBS.clampedWeightDenom` on `[-p, N]` and `[1 - p, N - p]`. -/
theorem clampedWeightDenom_congr_clamped {t₁ t₂ w₁ w₂ : ℤ → ℝ} (p N : ℕ) (x : ℝ)
    (ht : ∀ k ∈ Finset.Icc (-(p : ℤ)) (N : ℤ), t₁ k = t₂ k)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w₁ i = w₂ i) :
    clampedWeightDenom t₁ w₁ p N x = clampedWeightDenom t₂ w₂ p N x :=
  Finset.sum_congr rfl fun i hi ↦ by
    rw [hw i hi, BSpline.zBasis_congr_knots p i x fun k hk ↦ ?_]
    rw [Finset.mem_Icc] at hi hk; exact ht k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Extension invariance of `NURBS.clampedBasis` for active indices `i ∈ Icc (1 - p) (N - p)`. -/
theorem clampedBasis_congr_clamped {t₁ t₂ w₁ w₂ : ℤ → ℝ} (p N : ℕ)
    {i : ℤ} (hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) (x : ℝ)
    (ht : ∀ k ∈ Finset.Icc (-(p : ℤ)) (N : ℤ), t₁ k = t₂ k)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w₁ j = w₂ j) :
    clampedBasis t₁ w₁ p N i x = clampedBasis t₂ w₂ p N i x := by
  rw [clampedBasis_apply, clampedBasis_apply, clampedWeightDenom_congr_clamped p N x ht hw,
    hw i hi, BSpline.zBasis_congr_knots p i x fun k hk ↦ ?_]
  rw [Finset.mem_Icc] at hi hk; exact ht k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Left-endpoint value of `NURBS.clampedWeightDenom`: `W(a) = w (1 - p)`. -/
theorem clampedWeightDenom_left_eq {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (w : ℤ → ℝ) :
    clampedWeightDenom t w p N a = w (1 - (p : ℤ)) := by
  rw [clampedWeightDenom_apply, ← Finset.add_sum_erase _ _
      (Finset.mem_Icc.mpr ⟨le_rfl, by have := ht.add_one_le; omega⟩ : 1 - (p : ℤ) ∈ _),
    BSpline.zBasis_clamped_left_endpoint ht, mul_one,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [BSpline.zBasis_clamped_left_endpoint_eq_zero_of_ne ht (Finset.mem_erase.mp hj).1,
        mul_zero], add_zero]

/-- Left-endpoint Kronecker-delta evaluation of `NURBS.clampedBasis`. -/
theorem clampedBasis_left_eq {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (hw : w (1 - (p : ℤ)) ≠ 0) (i : ℤ) :
    clampedBasis t w p N i a = if i = 1 - (p : ℤ) then 1 else 0 := by
  rw [clampedBasis_apply, clampedWeightDenom_left_eq ht w]; split_ifs with h
  · rw [h, BSpline.zBasis_clamped_left_endpoint ht, mul_one, div_self hw]
  · rw [BSpline.zBasis_clamped_left_endpoint_eq_zero_of_ne ht h, mul_zero, zero_div]

private lemma tendsto_mul_zBasis_right {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (w : ℤ → ℝ) (i : ℤ) :
    Filter.Tendsto (fun x ↦ w i * BSpline.zBasis t p i x) (nhdsWithin b (Set.Iio b))
      (nhds (w i * (if i = (N : ℤ) - (p : ℤ) then (1 : ℝ) else 0))) := by
  refine Filter.Tendsto.const_mul (w i) ?_; split_ifs with hi
  · subst hi; exact BSpline.tendsto_zBasis_clamped_right_endpoint ht
  · exact BSpline.tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne ht hi

/-- Right-endpoint left limit of `NURBS.clampedWeightDenom`: `W(x) → w (N - p)` as `x → b⁻`. -/
theorem tendsto_clampedWeightDenom_right {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (w : ℤ → ℝ) :
    Filter.Tendsto (clampedWeightDenom t w p N) (nhdsWithin b (Set.Iio b))
      (nhds (w ((N : ℤ) - (p : ℤ)))) := by
  have hmem : (N : ℤ) - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by have := ht.add_one_le; omega, le_rfl⟩
  have hsum : Filter.Tendsto
      (fun x ↦ ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w i * BSpline.zBasis t p i x)
      (nhdsWithin b (Set.Iio b)) (nhds (∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        w i * (if i = (N : ℤ) - (p : ℤ) then (1 : ℝ) else 0))) := by
    induction Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | cons _ _ _ ih => simp only [Finset.sum_cons]; exact (tendsto_mul_zBasis_right ht w _).add ih
  simpa [clampedWeightDenom_def, hmem] using hsum

/-- Right-endpoint left-limit Kronecker-delta property for `NURBS.clampedBasis`. -/
theorem tendsto_clampedBasis_right {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (hw : w ((N : ℤ) - (p : ℤ)) ≠ 0) (i : ℤ) :
    Filter.Tendsto (clampedBasis t w p N i) (nhdsWithin b (Set.Iio b))
      (nhds (if i = (N : ℤ) - (p : ℤ) then 1 else 0)) := by
  have hdiv := (tendsto_mul_zBasis_right ht w i).div (tendsto_clampedWeightDenom_right ht w) hw
  have hval : w i * (if i = (N : ℤ) - (p : ℤ) then (1 : ℝ) else 0) / w ((N : ℤ) - (p : ℤ)) =
      if i = (N : ℤ) - (p : ℤ) then 1 else 0 := by
    split_ifs with hi
    · rw [hi, mul_one, div_self hw]
    · simp
  rwa [hval] at hdiv

/-! #### NURBS Knot Insertion and Subspace Nesting -/

/-- **Weight-denominator invariance under knot insertion** for Böhm-transformed weights. -/
theorem clampedWeightDenom_insertKnot_eq {t : ℤ → ℝ} (ht : Monotone t) (w : ℤ → ℝ) (p N : ℕ)
    {k : ℤ} (z : ℝ) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1) (x : ℝ) :
    clampedWeightDenom (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w) p (N + 1) x =
      clampedWeightDenom t w p N x :=
  (BSpline.sum_boehmCoeff_mul_zBasis_insertKnot_clamped ht p N z hleft hright hk0 hkN w x).symm

/-- Uniqueness of refined NURBS weights preserving `NURBS.clampedWeightDenom` on `Set.Ico a b`. -/
theorem refined_weights_eq_boehmCoeff_clamped {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ} {k : ℤ} (z : ℝ)
    (ht : Monotone t) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hfine : BSpline.IsClampedKnotVector (BSpline.insertKnot t k z) p (N + 1) a b)
    (hsupp : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
      BSpline.insertKnot t k z (j - 1) < BSpline.insertKnot t k z (j + (p : ℤ))) {w' : ℤ → ℝ}
    (hw' : ∀ x ∈ Set.Ico a b,
      clampedWeightDenom (BSpline.insertKnot t k z) w' p (N + 1) x =
        clampedWeightDenom t w p N x) :
    ∀ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
      w' j = BSpline.boehmCoeff t p k z w j :=
  BSpline.boehmCoeff_unique_clamped z ht hleft hright hk0 hkN hfine hsupp w w' hw'

/-- **Existence and uniqueness of positive refined NURBS weights** preserving `clampedWeightDenom`.
-/
theorem existsUnique_refined_weights_clamped {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ} {k : ℤ} (z : ℝ)
    (ht : BSpline.IsClampedKnotVector t p N a b) (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (ha : a < z) (hb : z < b)
    (hsupp : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
      BSpline.insertKnot t k z (j - 1) < BSpline.insertKnot t k z (j + (p : ℤ)))
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i) :
    ∃! wRef : Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)) → ℝ,
      (∀ j, 0 < wRef j) ∧ ∀ x ∈ Set.Ico a b,
        ∑ j : Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
          wRef j * BSpline.zBasis (BSpline.insertKnot t k z) p j.val x =
          clampedWeightDenom t w p N x := by
  classical
  have hfine := BSpline.isClampedKnotVector_insertKnot ht z hk0 hkN hleft hright ha hb
  refine ⟨fun j ↦ BSpline.boehmCoeff t p k z w j.val,
    ⟨fun j ↦ BSpline.boehmCoeff_pos_clamped ht.monotone p N z hleft hright hk0 hkN hw j.property,
      fun x _ ↦ ?_⟩, fun wRef ⟨_, hwRef⟩ ↦ funext fun j ↦ ?_⟩
  · rw [← clampedWeightDenom_insertKnot_eq ht.monotone w p N z hleft hright hk0 hkN x,
      clampedWeightDenom_apply,
      ← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)))]; rfl
  · let S := Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ))
    let wExt : ℤ → ℝ := fun i ↦ if hi : i ∈ S then wRef ⟨i, hi⟩ else 0
    have heq := refined_weights_eq_boehmCoeff_clamped z ht.monotone hleft hright hk0 hkN hfine hsupp
      (w' := wExt) (fun x hx ↦ by
        rw [clampedWeightDenom_apply, ← Finset.sum_attach S]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hwRef x hx)
        dsimp [wExt]; rw [ite_eq_left i.property]) j.val j.property
    exact (by dsimp [wExt]; exact ite_eq_left j.property : wExt j.val = wRef j).symm.trans heq

/-- Böhm-refined NURBS coefficient `c⁺ j = boehmCoeff(c * w, j) / boehmCoeff(w, j)`. -/
noncomputable def boehmNurbsRefinedCoeff (t w : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ)
    (c : ℤ → ℝ) (j : ℤ) : ℝ :=
  BSpline.boehmCoeff t p k z (fun i ↦ c i * w i) j / BSpline.boehmCoeff t p k z w j

theorem boehmNurbsRefinedCoeff_def (t w : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ) (c : ℤ → ℝ) :
    boehmNurbsRefinedCoeff t w p k z c = fun j ↦
      BSpline.boehmCoeff t p k z (fun i ↦ c i * w i) j / BSpline.boehmCoeff t p k z w j := rfl

@[simp, grind =] theorem boehmNurbsRefinedCoeff_apply (t w : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ)
    (c : ℤ → ℝ) (j : ℤ) : boehmNurbsRefinedCoeff t w p k z c j =
      BSpline.boehmCoeff t p k z (fun i ↦ c i * w i) j / BSpline.boehmCoeff t p k z w j := rfl

/-- **NURBS knot-insertion representation**: every coarse clamped NURBS linear combination equals
the refined NURBS linear combination with coefficients `NURBS.boehmNurbsRefinedCoeff`. -/
theorem nurbsCombination_coarse_eq_fine_boehm {t w : ℤ → ℝ} (ht : Monotone t) (p N : ℕ)
    {k : ℤ} (z : ℝ) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i) (c : ℤ → ℝ) (x : ℝ) :
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * clampedBasis t w p N i x =
      ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
        boehmNurbsRefinedCoeff t w p k z c j *
          clampedBasis (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w) p (N + 1) j x := by
  have hL : ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * clampedBasis t w p N i x =
      (∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        (c i * w i) * BSpline.zBasis t p i x) / clampedWeightDenom t w p N x := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by rw [clampedBasis_apply]; ring
  have hR : ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
        boehmNurbsRefinedCoeff t w p k z c j *
          clampedBasis (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w) p (N + 1) j x =
      (∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
        BSpline.boehmCoeff t p k z (fun i ↦ c i * w i) j *
          BSpline.zBasis (BSpline.insertKnot t k z) p j x) / clampedWeightDenom t w p N x := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hwj := ne_of_gt (BSpline.boehmCoeff_pos_clamped ht p N z hleft hright hk0 hkN hw hj)
    rw [clampedBasis_apply, clampedWeightDenom_insertKnot_eq ht w p N z hleft hright hk0 hkN x,
      boehmNurbsRefinedCoeff_apply, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hwj]
  rw [hL, hR, BSpline.sum_boehmCoeff_mul_zBasis_insertKnot_clamped ht p N z hleft hright hk0 hkN]

/-- Difference of a fine and a coarse NURBS combination in the refined NURBS basis. -/
theorem nurbsDifference_coarse_fine_eq {t w : ℤ → ℝ} (ht : Monotone t) (p N : ℕ)
    {k : ℤ} (z : ℝ) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    (cFine cCoarse : ℤ → ℝ) (x : ℝ) :
    (∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
        cFine j *
          clampedBasis (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w) p (N + 1) j x) -
      (∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), cCoarse i * clampedBasis t w p N i x) =
      ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
        (cFine j - boehmNurbsRefinedCoeff t w p k z cCoarse j) *
          clampedBasis (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w) p (N + 1) j x := by
  rw [nurbsCombination_coarse_eq_fine_boehm ht p N z hleft hright hk0 hkN hw cCoarse x,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Clamped degree-`p` rational NURBS subspace spanned by active `NURBS.clampedBasis` functions. -/
noncomputable def clampedNurbsSpace (t w : ℤ → ℝ) (p N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦
    clampedBasis t w p N i.val)

theorem clampedNurbsSpace_def (t w : ℤ → ℝ) (p N : ℕ) : clampedNurbsSpace t w p N =
  Submodule.span ℝ (Set.range fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦
    clampedBasis t w p N i.val) := rfl

theorem clampedBasis_mem_clampedNurbsSpace (t w : ℤ → ℝ) (p N : ℕ)
    {i : ℤ} (hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) :
    clampedBasis t w p N i ∈ clampedNurbsSpace t w p N := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Quotient characterization of `NURBS.clampedNurbsSpace` for nonzero active weights `w`. -/
theorem mem_clampedNurbsSpace_iff_exists_div {t w : ℤ → ℝ} (p N : ℕ)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w i ≠ 0) (f : ℝ → ℝ) :
    f ∈ clampedNurbsSpace t w p N ↔
      ∃ S ∈ BSpline.clampedSplineSpace t p N, f = fun x ↦ S x / clampedWeightDenom t w p N x := by
  let divMap : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun S x ↦ S x / clampedWeightDenom t w p N x
      map_add' := fun S₁ S₂ ↦ funext fun x ↦ add_div (S₁ x) (S₂ x) _
      map_smul' := fun r S ↦ funext fun x ↦ mul_div_assoc r (S x) _ }
  suffices clampedNurbsSpace t w p N = (BSpline.clampedSplineSpace t p N).map divMap by
    rw [this, Submodule.mem_map]; exact ⟨fun ⟨S, hS, hEq⟩ ↦ ⟨S, hS, hEq.symm⟩,
      fun ⟨S, hS, hEq⟩ ↦ ⟨S, hS, hEq.symm⟩⟩
  rw [BSpline.clampedSplineSpace_def, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hmem : divMap (w i • BSpline.zBasis t p i) ∈
        Submodule.span ℝ (divMap '' Set.range fun j : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦
          BSpline.zBasis t p j.val) := by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩)
    exact hmem
  · rintro _ ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    have hEq : divMap (BSpline.zBasis t p i) = (w i)⁻¹ • clampedBasis t w p N i :=
      funext fun x ↦ by
        simp [divMap, clampedBasis_apply, ← mul_div_assoc, inv_mul_cancel_left₀ (hw i hi)]
    rw [hEq]; exact Submodule.smul_mem _ _ (clampedBasis_mem_clampedNurbsSpace t w p N hi)

/-- **Subspace nesting for clamped NURBS under knot insertion**. -/
theorem clampedNurbsSpace_le_insertKnot {t w : ℤ → ℝ} (ht : Monotone t) (p N : ℕ)
    {k : ℤ} (z : ℝ) (hleft : t k ≤ z) (hright : z ≤ t (k + 1))
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i) :
    clampedNurbsSpace t w p N ≤
      clampedNurbsSpace (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w) p (N + 1) := by
  intro f hf; rw [mem_clampedNurbsSpace_iff_exists_div p N (fun i hi ↦ ne_of_gt (hw i hi))] at hf
  rcases hf with ⟨S, hS, rfl⟩
  rw [mem_clampedNurbsSpace_iff_exists_div p (N + 1)
    (fun j hj ↦ ne_of_gt (BSpline.boehmCoeff_pos_clamped ht p N z hleft hright hk0 hkN hw hj))]
  exact ⟨S, BSpline.clampedSplineSpace_le_insertKnot ht p N z hleft hright hS, funext fun x ↦
    congr_arg (S x / ·) (clampedWeightDenom_insertKnot_eq ht w p N z hleft hright hk0 hkN x).symm⟩

/-! #### Quotient-Rule Derivatives of Clamped NURBS -/

/-- Algebraic derivative expression for the degree-`(p + 1)` clamped NURBS weight denominator. -/
noncomputable def clampedWeightDenomDeriv (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 - ((p + 1 : ℕ) : ℤ)) ((N : ℤ) - ((p + 1 : ℕ) : ℤ)),
    w i * BSpline.zBasisDeriv t p i x

theorem clampedWeightDenomDeriv_def (t w : ℤ → ℝ) (p N : ℕ) : clampedWeightDenomDeriv t w p N =
  fun x ↦ ∑ i ∈ Finset.Icc (1 - ((p + 1 : ℕ) : ℤ)) ((N : ℤ) - ((p + 1 : ℕ) : ℤ)),
    w i * BSpline.zBasisDeriv t p i x := rfl

@[simp, grind =] theorem clampedWeightDenomDeriv_apply (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) :
    clampedWeightDenomDeriv t w p N x =
      ∑ i ∈ Finset.Icc (1 - ((p + 1 : ℕ) : ℤ)) ((N : ℤ) - ((p + 1 : ℕ) : ℤ)),
        w i * BSpline.zBasisDeriv t p i x := rfl

/-- Quotient-rule algebraic derivative expression for `NURBS.clampedBasis t w (p + 1) N i`. -/
noncomputable def clampedBasisDeriv (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) : ℝ :=
  (w i * BSpline.zBasisDeriv t p i x * clampedWeightDenom t w (p + 1) N x -
    w i * BSpline.zBasis t (p + 1) i x * clampedWeightDenomDeriv t w p N x) /
    (clampedWeightDenom t w (p + 1) N x) ^ 2

theorem clampedBasisDeriv_def (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) : clampedBasisDeriv t w p N i =
  fun x ↦ (w i * BSpline.zBasisDeriv t p i x * clampedWeightDenom t w (p + 1) N x -
    w i * BSpline.zBasis t (p + 1) i x * clampedWeightDenomDeriv t w p N x) /
    (clampedWeightDenom t w (p + 1) N x) ^ 2 := rfl

@[simp, grind =] theorem clampedBasisDeriv_apply (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) :
    clampedBasisDeriv t w p N i x =
      (w i * BSpline.zBasisDeriv t p i x * clampedWeightDenom t w (p + 1) N x -
        w i * BSpline.zBasis t (p + 1) i x * clampedWeightDenomDeriv t w p N x) /
        (clampedWeightDenom t w (p + 1) N x) ^ 2 := rfl

/-- Interior two-sided derivative of `NURBS.clampedWeightDenom` on `Set.Ioo (t (m - 1)) (t m)`. -/
theorem hasDerivAt_clampedWeightDenom_succ {t : ℤ → ℝ} (ht : Monotone t) (w : ℤ → ℝ) (p N : ℕ)
    {m : ℤ} {x : ℝ} (hx : x ∈ Set.Ioo (t (m - 1)) (t m)) :
    HasDerivAt (clampedWeightDenom t w (p + 1) N) (clampedWeightDenomDeriv t w p N x) x := by
  rw [← (funext fun y ↦ by simp [clampedWeightDenom_apply]
      : (∑ i ∈ Finset.Icc (1 - ((p + 1 : ℕ) : ℤ)) ((N : ℤ) - ((p + 1 : ℕ) : ℤ)),
          fun y ↦ w i * BSpline.zBasis t (p + 1) i y) = clampedWeightDenom t w (p + 1) N)]
  exact HasDerivAt.sum fun i _ ↦ (BSpline.hasDerivAt_zBasis_succ ht p i hx).const_mul (w i)

/-- **Quotient-rule interior derivative of clamped NURBS** on an open knot span inside `[a, b)`. -/
theorem hasDerivAt_clampedBasis_succ {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t (p + 1) N a b)
    (hw : ∀ j ∈ Finset.Icc (1 - ((p + 1 : ℕ) : ℤ)) ((N : ℤ) - ((p + 1 : ℕ) : ℤ)), 0 < w j)
    (i : ℤ) {m : ℤ} {x : ℝ} (hx_span : x ∈ Set.Ioo (t (m - 1)) (t m)) (hx_ab : x ∈ Set.Ico a b) :
    HasDerivAt (clampedBasis t w (p + 1) N i) (clampedBasisDeriv t w p N i x) x :=
  ((BSpline.hasDerivAt_zBasis_succ ht.monotone p i hx_span).const_mul (w i)).div
    (hasDerivAt_clampedWeightDenom_succ ht.monotone w p N hx_span)
    (ne_of_gt (clampedWeightDenom_pos ht hw hx_ab))

/-- Pointwise `deriv` formula for `NURBS.clampedBasis` on an open knot span inside `Set.Ico a b`. -/
theorem deriv_clampedBasis_succ {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t (p + 1) N a b)
    (hw : ∀ j ∈ Finset.Icc (1 - ((p + 1 : ℕ) : ℤ)) ((N : ℤ) - ((p + 1 : ℕ) : ℤ)), 0 < w j)
    (i : ℤ) {m : ℤ} {x : ℝ} (hx_span : x ∈ Set.Ioo (t (m - 1)) (t m)) (hx_ab : x ∈ Set.Ico a b) :
    deriv (clampedBasis t w (p + 1) N i) x = clampedBasisDeriv t w p N i x :=
  (hasDerivAt_clampedBasis_succ ht hw i hx_span hx_ab).deriv

/-- Global right derivative of `NURBS.clampedWeightDenom` at every `x : ℝ`. -/
theorem hasDerivWithinAt_Ici_clampedWeightDenom_succ {t : ℤ → ℝ} (ht : Monotone t) (w : ℤ → ℝ)
    (p N : ℕ) (x : ℝ) : HasDerivWithinAt (clampedWeightDenom t w (p + 1) N)
      (clampedWeightDenomDeriv t w p N x) (Set.Ici x) x := by
  rw [← (funext fun y ↦ by simp [clampedWeightDenom_apply]
      : (∑ i ∈ Finset.Icc (1 - ((p + 1 : ℕ) : ℤ)) ((N : ℤ) - ((p + 1 : ℕ) : ℤ)),
          fun y ↦ w i * BSpline.zBasis t (p + 1) i y) = clampedWeightDenom t w (p + 1) N)]
  exact HasDerivWithinAt.sum fun i _ ↦
    (BSpline.hasDerivWithinAt_Ici_zBasis_succ ht p i x).const_mul (w i)

/-- Global right derivative of `NURBS.clampedBasis` at every point `x ∈ Set.Ico a b`. -/
theorem hasDerivWithinAt_Ici_clampedBasis_succ {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t (p + 1) N a b)
    (hw : ∀ j ∈ Finset.Icc (1 - ((p + 1 : ℕ) : ℤ)) ((N : ℤ) - ((p + 1 : ℕ) : ℤ)), 0 < w j)
    (i : ℤ) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    HasDerivWithinAt (clampedBasis t w (p + 1) N i)
      (clampedBasisDeriv t w p N i x) (Set.Ici x) x :=
  ((BSpline.hasDerivWithinAt_Ici_zBasis_succ ht.monotone p i x).const_mul (w i)).div
    (hasDerivWithinAt_Ici_clampedWeightDenom_succ ht.monotone w p N x)
    (ne_of_gt (clampedWeightDenom_pos ht hw hx))

/-! #### Linear Independence, Bundled `Module.Basis`, and Concrete Witness -/

/-- Global linear independence on `Set.Ico a b` for clamped NURBS. -/
theorem eq_zero_of_sum_clampedBasis_eq_zero {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ)))
    (c : ℤ → ℝ)
    (hsum : ∀ x ∈ Set.Ico a b,
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * clampedBasis t w p N i x = 0) :
    ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i = 0 := by
  have hcw := BSpline.eq_zero_of_sum_zBasis_clamped_eq_zero ht hsupp (fun i ↦ c i * w i) fun x hx ↦
    by
      have h0 := hsum x hx
      have hrew : ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
            c i * clampedBasis t w p N i x =
          (∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
            (c i * w i) * BSpline.zBasis t p i x) / clampedWeightDenom t w p N x := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [clampedBasis_apply]; ring
      rw [hrew, div_eq_zero_iff] at h0
      exact h0.resolve_right (ne_of_gt (clampedWeightDenom_pos ht hw hx))
  exact fun i hi ↦ (mul_eq_zero.mp (hcw i hi)).resolve_right (ne_of_gt (hw i hi))

/-- Active clamped NURBS basis functions are `ℝ`-linearly independent under positive weights. -/
theorem linearIndependent_clampedNurbsBasis {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ))) :
    LinearIndependent ℝ
      (fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦ clampedBasis t w p N i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg
  let c : ℤ → ℝ := fun i ↦
    if hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) then g ⟨i, hi⟩ else 0
  have hzero := eq_zero_of_sum_clampedBasis_eq_zero ht hw hsupp c fun x _ ↦ by
    have hx := congr_fun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    rw [← hx, ← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; rw [ite_eq_left i.property]
  intro i; have hi := hzero i.val i.property; dsimp [c] at hi; rwa [ite_eq_left i.property] at hi

/-- Bundled `Module.Basis` for `NURBS.clampedNurbsSpace t w p N`. -/
noncomputable def clampedNurbsModuleBasis {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ))) :
    Module.Basis (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) ℝ (clampedNurbsSpace t w p N) :=
  (Module.Basis.span (linearIndependent_clampedNurbsBasis ht hw hsupp)).map
    (LinearEquiv.ofEq _ _ rfl)

@[simp] theorem clampedNurbsModuleBasis_coe_apply {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ)))
    (i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) :
    ((clampedNurbsModuleBasis ht hw hsupp i : clampedNurbsSpace t w p N) : ℝ → ℝ) =
      clampedBasis t w p N i.val := by simp [clampedNurbsModuleBasis]; rfl

/-- **Concrete linear NURBS knot-insertion witness** at midpoint `z = 1 / 2` on `[0, 1]`. -/
theorem exists_linear_midpoint_nurbs_insertion_witness :
    let t := BSpline.bezierKnotVector 0 1
    let t' := BSpline.insertKnot t 0 (1 / 2)
    let w : ℤ → ℝ := fun i ↦ if i ≤ 0 then 1 else 3
    let w' := BSpline.boehmCoeff t 1 0 (1 / 2) w
    clampedWeightDenom t w 1 2 (1 / 4) = 3 / 2 ∧ clampedWeightDenom t' w' 1 3 (1 / 4) = 3 / 2 ∧
      clampedBasis t w 1 2 0 (1 / 4) = 1 / 2 ∧
      clampedBasis t w 1 2 0 (1 / 4) ≠ BSpline.zBasis t 1 0 (1 / 4) ∧
      clampedBasis t' w' 1 3 1 (1 / 4) = 2 / 3 ∧
      ∑ j ∈ Finset.Icc (0 : ℤ) 2, clampedBasis t' w' 1 3 j (1 / 4) = 1 := by
  intro t t' w w'; have ht := BSpline.isClampedKnotVector_bezierKnotVector 1 zero_lt_one
  have hleft : t 0 ≤ 1 / 2 := by simp [t]
  have hright : (1 / 2 : ℝ) ≤ t 1 := by simp [t]; norm_num
  have ht' : BSpline.IsClampedKnotVector t' 1 3 0 1 := BSpline.isClampedKnotVector_insertKnot ht
    (1 / 2) le_rfl (by omega) hleft hright (by norm_num) (by norm_num)
  have hwpos : ∀ j ∈ Finset.Icc (1 - ((1 : ℕ) : ℤ)) (((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)), 0 < w' j :=
    fun j hj ↦ BSpline.boehmCoeff_pos_clamped ht.monotone 1 2 (1 / 2) hleft hright le_rfl
      (by omega) (fun i _ ↦ by dsimp [w]; split_ifs <;> norm_num) hj
  have hW : clampedWeightDenom t w 1 2 (1 / 4) = 3 / 2 := by
    rw [clampedWeightDenom_apply,
      show Finset.Icc (1 - ((1 : ℕ) : ℤ)) (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]; simp [w, t, BSpline.zBasis_succ, BSpline.zBasis_zero]; norm_num
  have hW' := (clampedWeightDenom_insertKnot_eq ht.monotone w 1 2 (1 / 2) hleft hright le_rfl
    (by omega) (1 / 4)).trans hW
  have hb0 : BSpline.zBasis t 1 0 (1 / 4) = 3 / 4 := by
    simp [t, BSpline.zBasis_succ, BSpline.zBasis_zero]; norm_num
  have hR0 : clampedBasis t w 1 2 0 (1 / 4) = 1 / 2 := by
    rw [clampedBasis_apply, hW, hb0]; simp [w]; norm_num
  have hw'1 : w' 1 = 2 := by
    rw [show w' 1 = BSpline.boehmCoeff t 1 0 (1 / 2) w 1 from rfl, BSpline.boehmCoeff_apply,
      BSpline.boehmWeight_of_mem_Ioc t 1 (k := 0) (1 / 2) (by omega) (by omega),
      BSpline.boehmRatio_apply]; simp [t, w]; norm_num
  have hbt'1 : BSpline.zBasis t' 1 1 (1 / 4) = 1 / 2 := by
    simp [t', t, BSpline.insertKnot_apply, BSpline.zBasis_succ, BSpline.zBasis_zero]; norm_num
  exact ⟨hW, hW', hR0, by rw [hR0, hb0]; norm_num,
    by rw [clampedBasis_apply, hW', hw'1, hbt'1]; norm_num,
    by simpa using sum_clampedBasis_eq_one ht' hwpos (x := 1 / 4) ⟨by norm_num, by norm_num⟩⟩

end NURBS
