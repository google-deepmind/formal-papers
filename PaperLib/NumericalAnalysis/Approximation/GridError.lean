module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Discrete Root Mean Square Error and Range-Normalized Grid Metrics

Foundational error metrics on finite grids `{ι : Type*} [Fintype ι]` (and nonempty finite grids
`[Nonempty ι]`): the arithmetic grid mean `meanGridValue`, the grid dynamic range (spread)
`gridRange`, the root mean square error `rootMeanSquareError` (RMSE), and the range-normalized
root mean square error `normalizedRootMeanSquareError` (NRMSE), together with their algebraic,
metric, comparison, bias–variance, affine-invariance, and sharpness properties.

## Main declarations

* **Grid arithmetic mean**: `NumericalAnalysis.meanGridValue`,
  `NumericalAnalysis.meanGridValue_def`, `NumericalAnalysis.meanGridValue_zero`,
  `NumericalAnalysis.meanGridValue_add`, `NumericalAnalysis.meanGridValue_neg`,
  `NumericalAnalysis.meanGridValue_sub`, `NumericalAnalysis.meanGridValue_smul`,
  `NumericalAnalysis.meanGridValue_const_mul`, `NumericalAnalysis.meanGridValue_mono`,
  `NumericalAnalysis.meanGridValue_nonneg`, `NumericalAnalysis.meanGridValue_const`,
  `NumericalAnalysis.meanGridValue_add_const`, `NumericalAnalysis.inf'_le_meanGridValue`,
  `NumericalAnalysis.meanGridValue_le_sup'`.
* **Grid dynamic range**: `NumericalAnalysis.gridRange`, `NumericalAnalysis.gridRange_def`,
  `NumericalAnalysis.gridRange_nonneg`, `NumericalAnalysis.gridRange_const`,
  `NumericalAnalysis.gridRange_zero`, `NumericalAnalysis.sub_le_gridRange`,
  `NumericalAnalysis.abs_sub_le_gridRange`, `NumericalAnalysis.exists_sub_eq_gridRange`,
  `NumericalAnalysis.gridRange_le_iff`, `NumericalAnalysis.gridRange_eq_zero_iff`,
  `NumericalAnalysis.gridRange_pos_iff`, `NumericalAnalysis.gridRange_neg`,
  `NumericalAnalysis.gridRange_add_const`, `NumericalAnalysis.gridRange_const_mul`,
  `NumericalAnalysis.gridRange_affine`.
* **Root mean square error (RMSE)**: `NumericalAnalysis.rootMeanSquareError`,
  `NumericalAnalysis.rootMeanSquareError_def`, `NumericalAnalysis.rootMeanSquareError_nonneg`,
  `NumericalAnalysis.rootMeanSquareError_sq`, `NumericalAnalysis.rootMeanSquareError_self`,
  `NumericalAnalysis.rootMeanSquareError_comm`,
  `NumericalAnalysis.rootMeanSquareError_eq_zero_iff`,
  `NumericalAnalysis.rootMeanSquareError_pos_iff`,
  `NumericalAnalysis.rootMeanSquareError_add_const`,
  `NumericalAnalysis.rootMeanSquareError_const_mul`,
  `NumericalAnalysis.rootMeanSquareError_affine`,
  `NumericalAnalysis.rootMeanSquareError_triangle`,
  `NumericalAnalysis.rootMeanSquareError_le_of_forall_abs_sub_le`,
  `NumericalAnalysis.rootMeanSquareError_le_sup`,
  `NumericalAnalysis.abs_sub_le_sqrt_card_mul_rootMeanSquareError`,
  `NumericalAnalysis.rootMeanSquareError_sq_eq_mean_sq_add_centered`,
  `NumericalAnalysis.abs_meanGridValue_sub_le_rootMeanSquareError`.
* **Range-normalized RMSE (NRMSE)**: `NumericalAnalysis.normalizedRootMeanSquareError`,
  `NumericalAnalysis.normalizedRootMeanSquareError_def`,
  `NumericalAnalysis.normalizedRootMeanSquareError_nonneg`,
  `NumericalAnalysis.normalizedRootMeanSquareError_self`,
  `NumericalAnalysis.normalizedRootMeanSquareError_eq_zero_of_gridRange_eq_zero`,
  `NumericalAnalysis.normalizedRootMeanSquareError_eq_zero_iff`,
  `NumericalAnalysis.normalizedRootMeanSquareError_pos_iff`,
  `NumericalAnalysis.normalizedRootMeanSquareError_affine`,
  `NumericalAnalysis.rootMeanSquareError_eq_gridRange_mul_normalizedRootMeanSquareError`,
  `NumericalAnalysis.abs_meanGridValue_sub_le_gridRange_mul_normalizedRootMeanSquareError`,
  `NumericalAnalysis.normalizedRootMeanSquareError_le_sup_div`.
* **Non-vacuity & sharpness witnesses**: `NumericalAnalysis.gridRange_finTwo_pos_witness`,
  `NumericalAnalysis.normalizedRootMeanSquareError_finTwo_pos_witness`,
  `NumericalAnalysis.gridRange_finTwo_const_witness`.

## References

* Konstantinos A Mountris, Esther Pueyo, *A dual adaptive explicit time integration algorithm
  for efficiently solving the cardiac monodomain equation*, arXiv:2011.04747 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

section GridMean

variable {ι : Type*} [Fintype ι]

/-- Arithmetic mean `(∑ i, u i) / |ι|` of a real-valued profile `u` on a finite grid. -/
noncomputable def meanGridValue (u : ι → ℝ) : ℝ :=
  (∑ i, u i) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `NumericalAnalysis.meanGridValue`. -/
theorem meanGridValue_def (u : ι → ℝ) :
    meanGridValue u = (∑ i, u i) / (Fintype.card ι : ℝ) := rfl

@[simp, grind =]
theorem meanGridValue_zero : meanGridValue (0 : ι → ℝ) = 0 := by
  simp [meanGridValue_def]

/-- Additivity of `meanGridValue` on finite grids. -/
@[simp, grind =]
theorem meanGridValue_add (u v : ι → ℝ) :
    meanGridValue (u + v) = meanGridValue u + meanGridValue v := by
  simp only [meanGridValue_def, Pi.add_apply, Finset.sum_add_distrib, add_div]

@[simp, grind =]
theorem meanGridValue_neg (u : ι → ℝ) :
    meanGridValue (-u) = -meanGridValue u := by
  simp only [meanGridValue_def, Pi.neg_apply, Finset.sum_neg_distrib, neg_div]

/-- Compatibility of `meanGridValue` with subtraction of grid profiles. -/
@[simp, grind =]
theorem meanGridValue_sub (u v : ι → ℝ) :
    meanGridValue (u - v) = meanGridValue u - meanGridValue v := by
  simp only [meanGridValue_def, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]

/-- Homogeneity of `meanGridValue` under scalar multiplication. -/
@[simp, grind =]
theorem meanGridValue_smul (a : ℝ) (u : ι → ℝ) :
    meanGridValue (a • u) = a * meanGridValue u := by
  simp only [meanGridValue_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Pointwise scalar-multiplication form of `meanGridValue_smul`. -/
theorem meanGridValue_const_mul (a : ℝ) (u : ι → ℝ) :
    meanGridValue (fun i ↦ a * u i) = a * meanGridValue u :=
  meanGridValue_smul a u

/-- Monotonicity of `meanGridValue` with respect to pointwise order on the grid. -/
theorem meanGridValue_mono {u v : ι → ℝ} (h : ∀ i, u i ≤ v i) :
    meanGridValue u ≤ meanGridValue v := by
  rw [meanGridValue_def, meanGridValue_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

/-- Nonnegativity of `meanGridValue` for pointwise nonnegative grid profiles. -/
theorem meanGridValue_nonneg {u : ι → ℝ} (h : ∀ i, 0 ≤ u i) :
    0 ≤ meanGridValue u := by
  rw [← meanGridValue_zero (ι := ι)]
  exact meanGridValue_mono h

section Nonempty

variable [Nonempty ι]

private lemma card_pos_real : (0 : ℝ) < (Fintype.card ι : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma card_ne_zero_real : (Fintype.card ι : ℝ) ≠ 0 :=
  (card_pos_real (ι := ι)).ne'

/-- Constant reproduction: the arithmetic mean of a constant profile on a nonempty grid equals
that constant. -/
@[simp]
theorem meanGridValue_const (c : ℝ) : meanGridValue (fun _ : ι ↦ c) = c := by
  rw [meanGridValue_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (card_ne_zero_real (ι := ι))

/-- Translation equivariance of `meanGridValue` on a nonempty grid. -/
theorem meanGridValue_add_const (u : ι → ℝ) (b : ℝ) :
    meanGridValue (fun i ↦ u i + b) = meanGridValue u + b := by
  change meanGridValue (u + fun _ ↦ b) = meanGridValue u + b
  rw [meanGridValue_add, meanGridValue_const]

/-- The arithmetic grid mean is bounded below by the grid minimum. -/
theorem inf'_le_meanGridValue (u : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty u ≤ meanGridValue u := by
  have h := meanGridValue_mono (u := fun _ : ι ↦ Finset.univ.inf' Finset.univ_nonempty u)
    (v := u) fun i ↦ Finset.inf'_le u (Finset.mem_univ i)
  rwa [meanGridValue_const] at h

/-- The arithmetic grid mean is bounded above by the grid maximum. -/
theorem meanGridValue_le_sup' (u : ι → ℝ) :
    meanGridValue u ≤ Finset.univ.sup' Finset.univ_nonempty u := by
  have h := meanGridValue_mono (u := u)
    (v := fun _ : ι ↦ Finset.univ.sup' Finset.univ_nonempty u)
    fun i ↦ Finset.le_sup' u (Finset.mem_univ i)
  rwa [meanGridValue_const] at h

end Nonempty

end GridMean

section GridRange

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Dynamic range (spread) `max_i u i - min_i u i` of a real-valued profile `u` on a finite
nonempty grid. -/
noncomputable def gridRange (u : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.inf' Finset.univ_nonempty u

/-- Definitional expansion of `NumericalAnalysis.gridRange`. -/
theorem gridRange_def (u : ι → ℝ) :
    gridRange u =
      Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.inf' Finset.univ_nonempty u := rfl

/-- The grid dynamic range is always nonnegative. -/
theorem gridRange_nonneg (u : ι → ℝ) : 0 ≤ gridRange u := by
  rw [gridRange_def, sub_nonneg]
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (Finset.inf'_le u (Finset.mem_univ i)).trans (Finset.le_sup' u (Finset.mem_univ i))

/-- A constant grid profile has zero dynamic range. -/
@[simp]
theorem gridRange_const (c : ℝ) : gridRange (fun _ : ι ↦ c) = 0 := by
  rw [gridRange_def, Finset.sup'_const, Finset.inf'_const, sub_self]

@[simp, grind =]
theorem gridRange_zero : gridRange (0 : ι → ℝ) = 0 :=
  gridRange_const 0

/-- Every signed difference `u i - u j` is bounded above by `gridRange u`. -/
theorem sub_le_gridRange (u : ι → ℝ) (i j : ι) : u i - u j ≤ gridRange u :=
  sub_le_sub (Finset.le_sup' u (Finset.mem_univ i)) (Finset.inf'_le u (Finset.mem_univ j))

/-- Every pairwise distance `|u i - u j|` on the grid is bounded above by `gridRange u`. -/
theorem abs_sub_le_gridRange (u : ι → ℝ) (i j : ι) : |u i - u j| ≤ gridRange u :=
  abs_le.mpr ⟨by linarith [sub_le_gridRange u j i], sub_le_gridRange u i j⟩

/-- Attainment of the dynamic range by an extremal pair of grid indices. -/
theorem exists_sub_eq_gridRange (u : ι → ℝ) : ∃ i j : ι, u i - u j = gridRange u := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
  exact ⟨i, j, by rw [gridRange_def, hi, hj]⟩

/-- Upper-bound characterization of `gridRange u` by pairwise differences. -/
theorem gridRange_le_iff (u : ι → ℝ) (c : ℝ) :
    gridRange u ≤ c ↔ ∀ i j : ι, u i - u j ≤ c := by
  refine ⟨fun h i j ↦ (sub_le_gridRange u i j).trans h, fun h ↦ ?_⟩
  obtain ⟨i, j, hij⟩ := exists_sub_eq_gridRange u
  exact hij ▸ h i j

/-- A grid profile has zero dynamic range if and only if it is constant. -/
theorem gridRange_eq_zero_iff (u : ι → ℝ) :
    gridRange u = 0 ↔ ∀ i j : ι, u i = u j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ abs_sub_le_gridRange u i j))
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hconst : u = fun _ : ι ↦ u i₀ := funext fun i ↦ h i i₀
    rw [hconst, gridRange_const]

/-- A grid profile has strictly positive dynamic range if and only if it takes at least two
distinct values. -/
theorem gridRange_pos_iff (u : ι → ℝ) :
    0 < gridRange u ↔ ∃ i j : ι, u i ≠ u j := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun ⟨i, j, hij⟩ ↦ ⟨gridRange_nonneg u, fun h0 ↦
    hij ((gridRange_eq_zero_iff u).mp h0.symm i j)⟩⟩
  by_contra h
  push Not at h
  exact hne ((gridRange_eq_zero_iff u).mpr h).symm

@[simp, grind =]
theorem gridRange_neg (u : ι → ℝ) : gridRange (-u) = gridRange u := by
  apply le_antisymm
  · exact (gridRange_le_iff (-u) _).mpr fun i j ↦ by
      simpa [sub_eq_add_neg, add_comm] using sub_le_gridRange u j i
  · exact (gridRange_le_iff u _).mpr fun i j ↦ by
      have h := sub_le_gridRange (-u) j i
      simp only [Pi.neg_apply] at h
      linarith

/-- Translation invariance of `gridRange` under adding a constant offset. -/
@[simp]
theorem gridRange_add_const (u : ι → ℝ) (b : ℝ) :
    gridRange (fun i ↦ u i + b) = gridRange u := by
  apply le_antisymm
  · exact (gridRange_le_iff _ _).mpr fun i j ↦ by linarith [sub_le_gridRange u i j]
  · exact (gridRange_le_iff _ _).mpr fun i j ↦ by
      linarith [sub_le_gridRange (fun k ↦ u k + b) i j]

/-- Positive homogeneity of `gridRange` under scalar multiplication: scaling by `a` multiplies
the dynamic range by `|a|`. -/
@[simp]
theorem gridRange_const_mul (a : ℝ) (u : ι → ℝ) :
    gridRange (fun i ↦ a * u i) = |a| * gridRange u := by
  have hnonneg : ∀ {c : ℝ}, 0 ≤ c → ∀ v : ι → ℝ,
      gridRange (fun i ↦ c * v i) = c * gridRange v := by
    intro c hc v
    apply le_antisymm
    · exact (gridRange_le_iff _ _).mpr fun i j ↦ by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (sub_le_gridRange v i j) hc
    · obtain ⟨i, j, hij⟩ := exists_sub_eq_gridRange v
      rw [← hij, mul_sub]
      exact sub_le_gridRange (fun k ↦ c * v k) i j
  rcases le_or_gt 0 a with ha | ha
  · rw [hnonneg ha, abs_of_nonneg ha]
  · have hfun : (fun i ↦ a * u i) = fun i ↦ (-a) * (-u) i := by
      ext i; simp only [Pi.neg_apply]; ring
    rw [hfun, hnonneg (neg_nonneg.mpr ha.le), gridRange_neg, abs_of_neg ha]

/-- Affine scaling law for `gridRange`: adding a constant leaves the range invariant and scaling
by `a` multiplies it by `|a|`. -/
theorem gridRange_affine (a b : ℝ) (u : ι → ℝ) :
    gridRange (fun i ↦ a * u i + b) = |a| * gridRange u := by
  rw [gridRange_add_const (fun i ↦ a * u i) b, gridRange_const_mul]

end GridRange

section RootMeanSquareError

variable {ι : Type*} [Fintype ι]

/-- Root mean square error `√((∑ i, (uHat i - u i) ^ 2) / |ι|)` between two profiles on a finite
grid. -/
noncomputable def rootMeanSquareError (uHat u : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i, (uHat i - u i) ^ 2) / (Fintype.card ι : ℝ))

/-- Definitional expansion of `NumericalAnalysis.rootMeanSquareError`. -/
theorem rootMeanSquareError_def (uHat u : ι → ℝ) :
    rootMeanSquareError uHat u =
      Real.sqrt ((∑ i, (uHat i - u i) ^ 2) / (Fintype.card ι : ℝ)) := rfl

private lemma meanSqError_nonneg (uHat u : ι → ℝ) :
    0 ≤ (∑ i, (uHat i - u i) ^ 2) / (Fintype.card ι : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- The root mean square error is always nonnegative. -/
theorem rootMeanSquareError_nonneg (uHat u : ι → ℝ) :
    0 ≤ rootMeanSquareError uHat u :=
  Real.sqrt_nonneg _

/-- Exact squared-error identity for `rootMeanSquareError`. -/
theorem rootMeanSquareError_sq (uHat u : ι → ℝ) :
    rootMeanSquareError uHat u ^ 2 = (∑ i, (uHat i - u i) ^ 2) / (Fintype.card ι : ℝ) :=
  Real.sq_sqrt (meanSqError_nonneg uHat u)

/-- Reflexivity: the root mean square error of a profile with itself vanishes. -/
@[simp, grind =]
theorem rootMeanSquareError_self (u : ι → ℝ) : rootMeanSquareError u u = 0 := by
  simp [rootMeanSquareError_def]

/-- Symmetry of `rootMeanSquareError`. -/
theorem rootMeanSquareError_comm (uHat u : ι → ℝ) :
    rootMeanSquareError uHat u = rootMeanSquareError u uHat := by
  rw [rootMeanSquareError_def, rootMeanSquareError_def]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Definiteness of `rootMeanSquareError`: it vanishes if and only if the two profiles coincide. -/
theorem rootMeanSquareError_eq_zero_iff (uHat u : ι → ℝ) :
    rootMeanSquareError uHat u = 0 ↔ uHat = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, rootMeanSquareError_self]⟩
  ext i
  have : Nonempty ι := ⟨i⟩
  have hsq : (∑ j, (uHat j - u j) ^ 2) / (Fintype.card ι : ℝ) = 0 := by
    rw [← rootMeanSquareError_sq, h]; norm_num
  have hsum : ∑ j : ι, (uHat j - u j) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hsq).resolve_right (card_ne_zero_real (ι := ι))
  have hi : (uHat i - u i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- Strict positivity of `rootMeanSquareError` holds if and only if the two profiles differ. -/
theorem rootMeanSquareError_pos_iff (uHat u : ι → ℝ) :
    0 < rootMeanSquareError uHat u ↔ uHat ≠ u := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ heq ↦ hne ((rootMeanSquareError_eq_zero_iff uHat u).mpr heq).symm,
    fun hne ↦ ⟨rootMeanSquareError_nonneg uHat u, fun h0 ↦
      hne ((rootMeanSquareError_eq_zero_iff uHat u).mp h0.symm)⟩⟩

/-- Translation invariance of `rootMeanSquareError` under a common constant shift. -/
@[simp]
theorem rootMeanSquareError_add_const (uHat u : ι → ℝ) (b : ℝ) :
    rootMeanSquareError (fun i ↦ uHat i + b) (fun i ↦ u i + b) =
      rootMeanSquareError uHat u := by
  rw [rootMeanSquareError_def, rootMeanSquareError_def]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive homogeneity of `rootMeanSquareError` under simultaneous scalar multiplication. -/
@[simp]
theorem rootMeanSquareError_const_mul (a : ℝ) (uHat u : ι → ℝ) :
    rootMeanSquareError (fun i ↦ a * uHat i) (fun i ↦ a * u i) =
      |a| * rootMeanSquareError uHat u := by
  rw [rootMeanSquareError_def, rootMeanSquareError_def]
  have hsum : (∑ i, (a * uHat i - a * u i) ^ 2) / (Fintype.card ι : ℝ) =
      a ^ 2 * ((∑ i, (uHat i - u i) ^ 2) / (Fintype.card ι : ℝ)) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- Affine equivariance of `rootMeanSquareError`. -/
theorem rootMeanSquareError_affine (a b : ℝ) (uHat u : ι → ℝ) :
    rootMeanSquareError (fun i ↦ a * uHat i + b) (fun i ↦ a * u i + b) =
      |a| * rootMeanSquareError uHat u := by
  rw [rootMeanSquareError_add_const (fun i ↦ a * uHat i) (fun i ↦ a * u i) b,
    rootMeanSquareError_const_mul]

/-- Triangle inequality for `rootMeanSquareError` on a finite grid. -/
theorem rootMeanSquareError_triangle (u v w : ι → ℝ) :
    rootMeanSquareError u w ≤ rootMeanSquareError u v + rootMeanSquareError v w := by
  by_cases hne : Nonempty ι
  · have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_real (ι := ι)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ u i - v i) (fun i ↦ v i - w i)
    have hcs_div :
        ((∑ i, (u i - v i) * (v i - w i)) / (Fintype.card ι : ℝ)) ^ 2 ≤
          ((∑ i, (u i - v i) ^ 2) / (Fintype.card ι : ℝ)) *
            ((∑ i, (v i - w i) ^ 2) / (Fintype.card ι : ℝ)) := by
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    have hinner :
        (∑ i, (u i - v i) * (v i - w i)) / (Fintype.card ι : ℝ) ≤
          rootMeanSquareError u v * rootMeanSquareError v w := by
      rw [rootMeanSquareError_def, rootMeanSquareError_def,
        ← Real.sqrt_mul (meanSqError_nonneg u v)]
      exact Real.le_sqrt_of_sq_le hcs_div
    have hpt : ∑ i : ι, (u i - w i) ^ 2 =
        ∑ i : ι, (u i - v i) ^ 2 + 2 * ∑ i : ι, (u i - v i) * (v i - w i) +
          ∑ i : ι, (v i - w i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hexpand :
        (∑ i, (u i - w i) ^ 2) / (Fintype.card ι : ℝ) =
          (∑ i, (u i - v i) ^ 2) / (Fintype.card ι : ℝ) +
            2 * ((∑ i, (u i - v i) * (v i - w i)) / (Fintype.card ι : ℝ)) +
            (∑ i, (v i - w i) ^ 2) / (Fintype.card ι : ℝ) := by
      rw [hpt]; field_simp [hcard.ne']
    have hsq : rootMeanSquareError u w ^ 2 ≤
        (rootMeanSquareError u v + rootMeanSquareError v w) ^ 2 := by
      rw [rootMeanSquareError_sq, hexpand, add_sq, rootMeanSquareError_sq, rootMeanSquareError_sq]
      linarith
    have hnonneg : 0 ≤ rootMeanSquareError u v + rootMeanSquareError v w :=
      add_nonneg (rootMeanSquareError_nonneg u v) (rootMeanSquareError_nonneg v w)
    nlinarith [rootMeanSquareError_nonneg u w]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have h0 : ∀ f g : ι → ℝ, rootMeanSquareError f g = 0 := fun f g ↦ by
      simp [rootMeanSquareError_def]
    simp [h0]

/-- If every pointwise error `|uHat i - u i|` is at most `M ≥ 0`, then
`rootMeanSquareError uHat u ≤ M`. -/
theorem rootMeanSquareError_le_of_forall_abs_sub_le {uHat u : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, |uHat i - u i| ≤ M) :
    rootMeanSquareError uHat u ≤ M := by
  by_cases hne : Nonempty ι
  · have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_real (ι := ι)
    have hsum : ∑ i : ι, (uHat i - u i) ^ 2 ≤ (Fintype.card ι : ℝ) * M ^ 2 := by
      calc ∑ i : ι, (uHat i - u i) ^ 2
          ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        _ = (Fintype.card ι : ℝ) * M ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [rootMeanSquareError_def]
    calc Real.sqrt ((∑ i, (uHat i - u i) ^ 2) / (Fintype.card ι : ℝ))
        ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt ((div_le_iff₀ hcard).mpr (by linarith))
      _ = M := Real.sqrt_sq hM
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simpa [rootMeanSquareError_def] using hM

/-- Pointwise inverse inequality: every nodal error is bounded by `√|ι|` times the RMSE. -/
theorem abs_sub_le_sqrt_card_mul_rootMeanSquareError (uHat u : ι → ℝ) (i : ι) :
    |uHat i - u i| ≤ Real.sqrt (Fintype.card ι : ℝ) * rootMeanSquareError uHat u := by
  have : Nonempty ι := ⟨i⟩
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_real (ι := ι)
  have hle : (uHat i - u i) ^ 2 ≤ ∑ j : ι, (uHat j - u j) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (uHat j - u j) ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  rw [rootMeanSquareError_def, ← Real.sqrt_mul hcard.le,
    mul_div_cancel₀ _ hcard.ne', ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- Bias–variance decomposition of squared RMSE into squared mean discrepancy plus centered
squared RMSE. -/
theorem rootMeanSquareError_sq_eq_mean_sq_add_centered (uHat u : ι → ℝ) :
    rootMeanSquareError uHat u ^ 2 =
      (meanGridValue uHat - meanGridValue u) ^ 2 +
        rootMeanSquareError
          (fun i ↦ uHat i - meanGridValue uHat) (fun i ↦ u i - meanGridValue u) ^ 2 := by
  by_cases hne : Nonempty ι
  · have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_real (ι := ι)
    set m : ℝ := meanGridValue uHat - meanGridValue u
    have hsum_zero : ∑ i : ι, (uHat i - u i - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hm : (Fintype.card ι : ℝ) * m = ∑ i : ι, (uHat i - u i) := by
        dsimp only [m]
        rw [← meanGridValue_sub, meanGridValue_def]
        simp only [Pi.sub_apply]
        exact mul_div_cancel₀ _ hcard.ne'
      linarith
    have hcross : ∑ i : ι, (uHat i - u i) ^ 2 =
        ∑ i : ι, m ^ 2 + 2 * m * ∑ i : ι, (uHat i - u i - m) +
          ∑ i : ι, (uHat i - u i - m) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_eq : ∑ i : ι, (uHat i - u i) ^ 2 =
        (Fintype.card ι : ℝ) * m ^ 2 + ∑ i : ι, (uHat i - u i - m) ^ 2 := by
      rw [hcross, hsum_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcenter : ∑ i : ι, ((uHat i - meanGridValue uHat) - (u i - meanGridValue u)) ^ 2 =
        ∑ i : ι, (uHat i - u i - m) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [m]; ring
    rw [rootMeanSquareError_sq, rootMeanSquareError_sq, hcenter, hsum_eq, add_div,
      mul_div_cancel_left₀ _ hcard.ne']
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [rootMeanSquareError_def, meanGridValue_def]

/-- Mean-value control: the absolute difference of arithmetic grid means is bounded by the
root mean square error. -/
theorem abs_meanGridValue_sub_le_rootMeanSquareError (uHat u : ι → ℝ) :
    |meanGridValue uHat - meanGridValue u| ≤ rootMeanSquareError uHat u := by
  have hsq : (meanGridValue uHat - meanGridValue u) ^ 2 ≤ rootMeanSquareError uHat u ^ 2 := by
    rw [rootMeanSquareError_sq_eq_mean_sq_add_centered]
    linarith [sq_nonneg (rootMeanSquareError
      (fun i ↦ uHat i - meanGridValue uHat) (fun i ↦ u i - meanGridValue u))]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (rootMeanSquareError_nonneg uHat u)]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform ($L^\infty$) upper bound: `rootMeanSquareError` never exceeds the maximum pointwise
absolute error on a finite nonempty grid. -/
theorem rootMeanSquareError_le_sup [Nonempty ι] (uHat u : ι → ℝ) :
    rootMeanSquareError uHat u ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |uHat i - u i|) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |uHat i - u i|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |uHat i - u i|) (Finset.mem_univ i₀))
  exact rootMeanSquareError_le_of_forall_abs_sub_le hM fun i ↦
    Finset.le_sup' (fun j ↦ |uHat j - u j|) (Finset.mem_univ i)

end RootMeanSquareError

section NormalizedRootMeanSquareError

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Range-normalized root mean square error `rootMeanSquareError uHat u / gridRange u`.
Meaningful normalization requires a nonconstant reference profile (`0 < gridRange u`); on a
constant reference profile (`gridRange u = 0`), real division totalizes to `0`. -/
noncomputable def normalizedRootMeanSquareError (uHat u : ι → ℝ) : ℝ :=
  rootMeanSquareError uHat u / gridRange u

/-- Definitional expansion of `NumericalAnalysis.normalizedRootMeanSquareError`. -/
theorem normalizedRootMeanSquareError_def (uHat u : ι → ℝ) :
    normalizedRootMeanSquareError uHat u = rootMeanSquareError uHat u / gridRange u := rfl

/-- The range-normalized root mean square error is always nonnegative. -/
theorem normalizedRootMeanSquareError_nonneg (uHat u : ι → ℝ) :
    0 ≤ normalizedRootMeanSquareError uHat u :=
  div_nonneg (rootMeanSquareError_nonneg uHat u) (gridRange_nonneg u)

/-- Reflexivity: the range-normalized root mean square error of a profile with itself vanishes. -/
@[simp, grind =]
theorem normalizedRootMeanSquareError_self (u : ι → ℝ) :
    normalizedRootMeanSquareError u u = 0 := by
  rw [normalizedRootMeanSquareError_def, rootMeanSquareError_self, zero_div]

/-- Degenerate totalized-division behavior: on a constant reference profile (`gridRange u = 0`),
`normalizedRootMeanSquareError` evaluates to `0` regardless of `uHat`. -/
theorem normalizedRootMeanSquareError_eq_zero_of_gridRange_eq_zero {uHat u : ι → ℝ}
    (hu : gridRange u = 0) : normalizedRootMeanSquareError uHat u = 0 := by
  rw [normalizedRootMeanSquareError_def, hu, div_zero]

/-- On a nonconstant reference profile (`0 < gridRange u`), `normalizedRootMeanSquareError`
vanishes if and only if `uHat = u`. -/
theorem normalizedRootMeanSquareError_eq_zero_iff {uHat u : ι → ℝ} (hu : 0 < gridRange u) :
    normalizedRootMeanSquareError uHat u = 0 ↔ uHat = u := by
  rw [normalizedRootMeanSquareError_def, div_eq_zero_iff]
  simp only [hu.ne', or_false, rootMeanSquareError_eq_zero_iff]

/-- On a nonconstant reference profile (`0 < gridRange u`), `normalizedRootMeanSquareError` is
strictly positive if and only if `uHat ≠ u`. -/
theorem normalizedRootMeanSquareError_pos_iff {uHat u : ι → ℝ} (hu : 0 < gridRange u) :
    0 < normalizedRootMeanSquareError uHat u ↔ uHat ≠ u := by
  rw [normalizedRootMeanSquareError_def, div_pos_iff_of_pos_right hu,
    rootMeanSquareError_pos_iff]

/-- Affine invariance of `normalizedRootMeanSquareError` under any nondegenerate affine
transformation `x ↦ a * x + b` (`a ≠ 0`). -/
theorem normalizedRootMeanSquareError_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) (uHat u : ι → ℝ) :
    normalizedRootMeanSquareError (fun i ↦ a * uHat i + b) (fun i ↦ a * u i + b) =
      normalizedRootMeanSquareError uHat u := by
  rw [normalizedRootMeanSquareError_def, rootMeanSquareError_affine, gridRange_affine,
    mul_div_mul_left _ _ (abs_ne_zero.mpr ha), ← normalizedRootMeanSquareError_def]

/-- Exact RMSE recovery from `normalizedRootMeanSquareError` when `0 < gridRange u`. -/
theorem rootMeanSquareError_eq_gridRange_mul_normalizedRootMeanSquareError {uHat u : ι → ℝ}
    (hu : 0 < gridRange u) :
    rootMeanSquareError uHat u = gridRange u * normalizedRootMeanSquareError uHat u := by
  rw [normalizedRootMeanSquareError_def, mul_div_cancel₀ _ hu.ne']

/-- Mean-discrepancy control by `gridRange u * normalizedRootMeanSquareError uHat u` on a
nonconstant reference profile (`0 < gridRange u`). -/
theorem abs_meanGridValue_sub_le_gridRange_mul_normalizedRootMeanSquareError {uHat u : ι → ℝ}
    (hu : 0 < gridRange u) :
    |meanGridValue uHat - meanGridValue u| ≤
      gridRange u * normalizedRootMeanSquareError uHat u := by
  rw [← rootMeanSquareError_eq_gridRange_mul_normalizedRootMeanSquareError hu]
  exact abs_meanGridValue_sub_le_rootMeanSquareError uHat u

/-- Uniform ($L^\infty$) upper bound for `normalizedRootMeanSquareError`. -/
theorem normalizedRootMeanSquareError_le_sup_div (uHat u : ι → ℝ) :
    normalizedRootMeanSquareError uHat u ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |uHat i - u i|) / gridRange u :=
  div_le_div_of_nonneg_right (rootMeanSquareError_le_sup uHat u) (gridRange_nonneg u)

end NormalizedRootMeanSquareError

section Witnesses

private def finTwoRamp : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2

private def finTwoShiftedRamp : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3

private lemma gridRange_finTwoRamp : gridRange finTwoRamp = 2 := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty finTwoRamp = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (le_trans (by simp [finTwoRamp]) (Finset.le_sup' finTwoRamp (Finset.mem_univ (1 : Fin 2))))
    fin_cases i <;> simp [finTwoRamp]
  have hinf : Finset.univ.inf' Finset.univ_nonempty finTwoRamp = 0 := by
    refine le_antisymm
      (le_trans (Finset.inf'_le finTwoRamp (Finset.mem_univ (0 : Fin 2))) (by simp [finTwoRamp]))
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    fin_cases i <;> simp [finTwoRamp]
  rw [gridRange_def, hsup, hinf]; norm_num

/-- Non-vacuity witness on `Fin 2`: a nonconstant profile with strictly positive dynamic range. -/
theorem gridRange_finTwo_pos_witness :
    ∃ u : Fin 2 → ℝ, gridRange u = 2 ∧ 0 < gridRange u :=
  ⟨finTwoRamp, gridRange_finTwoRamp, by rw [gridRange_finTwoRamp]; norm_num⟩

/-- Non-vacuity and sharpness witness on `Fin 2`: a pair of profiles with strictly positive
dynamic range, `normalizedRootMeanSquareError = 1 / 2 > 0`, and equality in the mean-discrepancy
bound. -/
theorem normalizedRootMeanSquareError_finTwo_pos_witness :
    ∃ uHat u : Fin 2 → ℝ,
      0 < gridRange u ∧
      normalizedRootMeanSquareError uHat u = 1 / 2 ∧
      0 < normalizedRootMeanSquareError uHat u ∧
      |meanGridValue uHat - meanGridValue u| = rootMeanSquareError uHat u := by
  have hrmse : rootMeanSquareError finTwoShiftedRamp finTwoRamp = 1 := by
    rw [rootMeanSquareError_def, Fin.sum_univ_two]
    norm_num [finTwoShiftedRamp, finTwoRamp]
  refine ⟨finTwoShiftedRamp, finTwoRamp, by rw [gridRange_finTwoRamp]; norm_num, ?_, ?_, ?_⟩
  · rw [normalizedRootMeanSquareError_def, hrmse, gridRange_finTwoRamp]
  · rw [normalizedRootMeanSquareError_def, hrmse, gridRange_finTwoRamp]; norm_num
  · rw [hrmse, meanGridValue_def, meanGridValue_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [finTwoShiftedRamp, finTwoRamp]

/-- Degenerate-reference sharpness witness on `Fin 2`: on a constant profile `c`, `gridRange c = 0`
and `normalizedRootMeanSquareError uHat c = 0` even when `uHat ≠ c` and
`0 < rootMeanSquareError uHat c`, showing the necessity of the `0 < gridRange u` guard. -/
theorem gridRange_finTwo_const_witness :
    ∃ uHat c : Fin 2 → ℝ,
      gridRange c = 0 ∧
      uHat ≠ c ∧
      0 < rootMeanSquareError uHat c ∧
      normalizedRootMeanSquareError uHat c = 0 := by
  have hne : finTwoRamp ≠ fun _ : Fin 2 ↦ (1 : ℝ) := by
    intro h
    have h0 := congrFun h 0
    norm_num [finTwoRamp] at h0
  exact ⟨finTwoRamp, fun _ ↦ 1, gridRange_const 1, hne,
    (rootMeanSquareError_pos_iff _ _).mpr hne,
    normalizedRootMeanSquareError_eq_zero_of_gridRange_eq_zero (gridRange_const 1)⟩

end Witnesses

end NumericalAnalysis
