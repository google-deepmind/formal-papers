module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# TOPSIS Multi-Criteria Selection on Pareto Fronts

This module develops the Hwang–Yoon Technique for Order of Preference by Similarity to Ideal
Solution (TOPSIS) under minimization of all criteria over a finite candidate type `α` and
criterion index type `ι`:

- **Vector normalization, ideal vectors, separation distances, and relative closeness**:
  `topsisColNorm`, `topsisNorm`, `topsisWeighted`, coordinatewise utopia and nadir vectors
  `topsisIdealPos` and `topsisIdealNeg` (`[Nonempty α]`), Euclidean separation distances
  `topsisDistPos` and `topsisDistNeg` (`[Fintype ι]`) with bridges to `EuclideanSpace ℝ ι`
  (`WithLp.toLp 2`), and relative closeness score `topsisScore`.
- **Unit-norm columns, score bounds, triangle-inequality positivity, and extremal cases**:
  column positivity `topsisColNorm_pos_iff`, unit Euclidean column norm `sum_sq_topsisNorm_eq_one`
  for nonzero columns, unconditional score bounds `0 ≤ topsisScore M w a ≤ 1`, the Euclidean
  triangle inequality `dist_idealPos_idealNeg_le_add`, strict denominator positivity
  `topsisDistNeg_add_topsisDistPos_pos_of_weighted_ne` and `topsisDistNeg_add_topsisDistPos_pos`,
  and characterizations `topsisScore_eq_one_iff` and `topsisScore_eq_zero_iff`.
- **Scale invariance, uniform-weight invariance, strict Pareto monotonicity, and `Finset` API**:
  positive per-criterion scale invariance (`topsisNorm_scale_pos`, `topsisWeighted_scale_pos`,
  `topsisScore_scale_pos`), positive weight rescaling and uniform-weight invariance
  (`topsisScore_smul_weight_pos`, `topsisScore_const_weight_pos`), strict Pareto monotonicity
  (`topsisDistPos_lt_of_lt`, `topsisDistNeg_lt_of_lt`, `topsisScore_lt_of_lt`) and maximizer
  Pareto efficiency (`isEfficient_of_isMaxOn_topsisScore`,
  `exists_isMaxOn_and_isEfficient_topsisScore`) over arbitrary real-valued evaluation tables
  `M : α → ι → ℝ` (since `0 ≤ topsisColNorm M i` holds regardless of the sign of `M`), and the
  finite-subset wrapper `finsetTopsisScore`.
- **Convex Pareto-front knee witness and sharpness counterexamples**: exact rational scores on
  `![![1, 5], ![2, 2], ![5, 1]]` where the knee `![2, 2]` achieves `topsisScore = 3 / 4 > 1 / 2`
  and uniquely maximizes `topsisScore`, together with zero-weight, negative-weight, zero-column,
  and negative-scale counterexamples establishing sharpness of all positivity hypotheses.

## Main declarations

- `Multiobjective.topsisColNorm`, `Multiobjective.topsisNorm`, `Multiobjective.topsisWeighted`,
  `Multiobjective.topsisIdealPos`, `Multiobjective.topsisIdealNeg`, `Multiobjective.topsisDistPos`,
  `Multiobjective.topsisDistNeg`, `Multiobjective.topsisScore`.
- `Multiobjective.topsisDistPos_eq_dist_toLp`, `Multiobjective.topsisDistNeg_eq_dist_toLp`,
  `Multiobjective.sum_sq_topsisNorm_eq_one`, `Multiobjective.topsisScore_mem_Icc`,
  `Multiobjective.dist_idealPos_idealNeg_le_add`,
  `Multiobjective.topsisDistNeg_add_topsisDistPos_pos`,
  `Multiobjective.topsisScore_eq_one_iff`, `Multiobjective.topsisScore_eq_zero_iff`.
- `Multiobjective.topsisNorm_scale_pos`, `Multiobjective.topsisScore_scale_pos`,
  `Multiobjective.topsisScore_const_weight_pos`, `Multiobjective.topsisDistPos_lt_of_lt`,
  `Multiobjective.topsisDistNeg_lt_of_lt`, `Multiobjective.topsisScore_lt_of_lt`,
  `Multiobjective.isEfficient_of_isMaxOn_topsisScore`,
  `Multiobjective.exists_isMaxOn_and_isEfficient_topsisScore`.
- `Multiobjective.finsetTopsisScore`, `Multiobjective.finsetTopsisScore_const_weight_pos`,
  `Multiobjective.finsetTopsisScore_lt_of_lt`,
  `Multiobjective.isEfficient_of_isMaxOn_finsetTopsisScore`,
  `Multiobjective.exists_isMaxOn_and_isEfficient_finsetTopsisScore`,
  `Multiobjective.topsisKneeWitness`, `Multiobjective.topsisScore_topsisKneeWitness_one`.

## References

* Mingshi Cui, Kunting Qi, Byran Smucker, Durai Sundarmoorthi, *A Multi-Objective
  Capacity-Constrained Optimization of Corn Planting Scheduling*, arXiv:2503.20517 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

/-! ### Column normalization and weighted normalized evaluation tables -/

section ColumnNormalization

variable {α ι : Type*} [Fintype α]

/-- Euclidean norm `√(∑ a, M a i ^ 2)` of criterion column `i` of an evaluation table `M`. -/
noncomputable def topsisColNorm (M : α → ι → ℝ) (i : ι) : ℝ := √(∑ a, M a i ^ 2)

/-- Definitional equality for `Multiobjective.topsisColNorm`. -/
theorem topsisColNorm_def (M : α → ι → ℝ) : topsisColNorm M = fun i ↦ √(∑ a, M a i ^ 2) := rfl

/-- Evaluation formula for `Multiobjective.topsisColNorm`. -/
theorem topsisColNorm_apply (M : α → ι → ℝ) (i : ι) : topsisColNorm M i = √(∑ a, M a i ^ 2) := rfl

/-- Bridge identifying `topsisColNorm M i` with the `EuclideanSpace ℝ α` norm of column `i`. -/
theorem topsisColNorm_eq_norm_toLp (M : α → ι → ℝ) (i : ι) :
    topsisColNorm M i = ‖(WithLp.toLp 2 (fun a ↦ M a i) : EuclideanSpace ℝ α)‖ := by
  rw [topsisColNorm_apply, EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]

/-- Vector-normalized evaluation table `M a i / topsisColNorm M i` (evaluating to `0` if column `i`
is identically zero). -/
noncomputable def topsisNorm (M : α → ι → ℝ) (a : α) (i : ι) : ℝ := M a i / topsisColNorm M i

/-- Definitional equality for `Multiobjective.topsisNorm`. -/
theorem topsisNorm_def (M : α → ι → ℝ) : topsisNorm M = fun a i ↦ M a i / topsisColNorm M i := rfl

/-- Evaluation formula for `Multiobjective.topsisNorm`. -/
theorem topsisNorm_apply (M : α → ι → ℝ) (a : α) (i : ι) :
    topsisNorm M a i = M a i / topsisColNorm M i := rfl

/-- Weighted vector-normalized evaluation table `topsisNorm M a i * w i`. -/
noncomputable def topsisWeighted (M : α → ι → ℝ) (w : ι → ℝ) (a : α) (i : ι) : ℝ :=
  topsisNorm M a i * w i

/-- Definitional equality for `Multiobjective.topsisWeighted`. -/
theorem topsisWeighted_def (M : α → ι → ℝ) (w : ι → ℝ) :
    topsisWeighted M w = fun a i ↦ topsisNorm M a i * w i := rfl

/-- Evaluation formula for `Multiobjective.topsisWeighted`. -/
theorem topsisWeighted_apply (M : α → ι → ℝ) (w : ι → ℝ) (a : α) (i : ι) :
    topsisWeighted M w a i = topsisNorm M a i * w i := rfl

/-- The Euclidean norm of every column of `M` is nonnegative. -/
@[simp]
theorem topsisColNorm_nonneg (M : α → ι → ℝ) (i : ι) : 0 ≤ topsisColNorm M i := Real.sqrt_nonneg _

/-- Squared Euclidean norm of criterion column `i`. -/
theorem sq_topsisColNorm (M : α → ι → ℝ) (i : ι) : topsisColNorm M i ^ 2 = ∑ a, M a i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `topsisColNorm M i` vanishes if and only if column `i` of `M` is identically zero. -/
@[simp, grind =]
theorem topsisColNorm_eq_zero_iff {M : α → ι → ℝ} {i : ι} :
    topsisColNorm M i = 0 ↔ ∀ a, M a i = 0 := by
  rw [topsisColNorm_apply, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, sq_eq_zero_iff, forall_const]

/-- `topsisColNorm M i` is strictly positive if and only if some alternative has a nonzero entry in
column `i`. -/
@[simp, grind =]
theorem topsisColNorm_pos_iff {M : α → ι → ℝ} {i : ι} :
    0 < topsisColNorm M i ↔ ∃ a, M a i ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (topsisColNorm_nonneg M i), ne_comm, not_iff_comm,
    topsisColNorm_eq_zero_iff]
  push Not; rfl

@[simp]
theorem topsisColNorm_zero (i : ι) : topsisColNorm (0 : α → ι → ℝ) i = 0 := by
  simp only [topsisColNorm_eq_zero_iff, Pi.zero_apply, implies_true]

@[simp]
theorem topsisNorm_zero (a : α) (i : ι) : topsisNorm (0 : α → ι → ℝ) a i = 0 := by
  rw [topsisNorm_apply, Pi.zero_apply, Pi.zero_apply, zero_div]

@[simp]
theorem topsisWeighted_zero_left (w : ι → ℝ) (a : α) (i : ι) :
    topsisWeighted (0 : α → ι → ℝ) w a i = 0 := by
  rw [topsisWeighted_apply, topsisNorm_zero, zero_mul]

@[simp]
theorem topsisWeighted_zero_right (M : α → ι → ℝ) (a : α) (i : ι) :
    topsisWeighted M (0 : ι → ℝ) a i = 0 := by
  rw [topsisWeighted_apply, Pi.zero_apply, mul_zero]

/-- Each entry's absolute value is bounded above by its column Euclidean norm. -/
theorem abs_le_topsisColNorm (M : α → ι → ℝ) (a : α) (i : ι) :
    |M a i| ≤ topsisColNorm M i := by
  rw [← Real.sqrt_sq_eq_abs, topsisColNorm_apply]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun b _ ↦ sq_nonneg (M b i)) (Finset.mem_univ a))

/-- Every vector-normalized entry lies in `[-1, 1]` in absolute value. -/
theorem abs_topsisNorm_le_one (M : α → ι → ℝ) (a : α) (i : ι) :
    |topsisNorm M a i| ≤ 1 := by
  rw [topsisNorm_apply, abs_div, abs_of_nonneg (topsisColNorm_nonneg M i)]
  by_cases h0 : topsisColNorm M i = 0
  · rw [h0, div_zero]; norm_num
  · exact (div_le_one (lt_of_le_of_ne (topsisColNorm_nonneg M i) (Ne.symm h0))).mpr
      (abs_le_topsisColNorm M a i)

/-- Nonnegative entries remain nonnegative after vector normalization. -/
theorem topsisNorm_nonneg {M : α → ι → ℝ} {a : α} {i : ι} (h : 0 ≤ M a i) :
    0 ≤ topsisNorm M a i := div_nonneg h (topsisColNorm_nonneg M i)

/-- Nonnegative entries map into `[0, 1]` under vector normalization. -/
theorem topsisNorm_mem_Icc {M : α → ι → ℝ} {a : α} {i : ι} (h : 0 ≤ M a i) :
    topsisNorm M a i ∈ Set.Icc 0 1 :=
  ⟨topsisNorm_nonneg h, (le_abs_self _).trans (abs_topsisNorm_le_one M a i)⟩

/-- Whenever column `i` has at least one nonzero entry, its vector-normalized column has unit sum
of squares `∑ a, topsisNorm M a i ^ 2 = 1`. -/
theorem sum_sq_topsisNorm_eq_one {M : α → ι → ℝ} {i : ι} (h : ∃ a, M a i ≠ 0) :
    ∑ a, topsisNorm M a i ^ 2 = 1 := by
  have hpos : 0 < topsisColNorm M i := topsisColNorm_pos_iff.mpr h
  simp_rw [topsisNorm_apply, div_pow]
  rw [← Finset.sum_div, ← sq_topsisColNorm, div_self (pow_ne_zero 2 hpos.ne')]

/-- Scaling each column `j` by `s j` multiplies `topsisColNorm` by `|s i|`. -/
theorem topsisColNorm_scale (M : α → ι → ℝ) (s : ι → ℝ) (i : ι) :
    topsisColNorm (fun a j ↦ s j * M a j) i = |s i| * topsisColNorm M i := by
  rw [topsisColNorm_apply, topsisColNorm_apply]
  have hsum : ∑ a, (s i * M a i) ^ 2 = s i ^ 2 * ∑ a, M a i ^ 2 := by
    simp_rw [mul_pow]; rw [Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg (s i)), Real.sqrt_sq_eq_abs]

/-- Positive per-criterion scaling `s j > 0` scales `topsisColNorm` linearly by `s i`. -/
theorem topsisColNorm_scale_pos {M : α → ι → ℝ} {s : ι → ℝ} (hs : ∀ i, 0 < s i) (i : ι) :
    topsisColNorm (fun a j ↦ s j * M a j) i = s i * topsisColNorm M i := by
  rw [topsisColNorm_scale, abs_of_pos (hs i)]

/-- Positive per-criterion scale invariance of the vector-normalized table `topsisNorm`. -/
theorem topsisNorm_scale_pos {M : α → ι → ℝ} {s : ι → ℝ} (hs : ∀ i, 0 < s i) (a : α) (i : ι) :
    topsisNorm (fun b j ↦ s j * M b j) a i = topsisNorm M a i := by
  rw [topsisNorm_apply, topsisNorm_apply, topsisColNorm_scale_pos hs,
    mul_div_mul_left _ _ (hs i).ne']

/-- Positive per-criterion scale invariance of the weighted normalized table `topsisWeighted`. -/
theorem topsisWeighted_scale_pos {M : α → ι → ℝ} {w s : ι → ℝ} (hs : ∀ i, 0 < s i) (a : α)
    (i : ι) : topsisWeighted (fun b j ↦ s j * M b j) w a i = topsisWeighted M w a i := by
  rw [topsisWeighted_apply, topsisWeighted_apply, topsisNorm_scale_pos hs]

/-- Homogeneity of `topsisWeighted` under scalar multiplication of the weight vector. -/
theorem topsisWeighted_smul_weight (M : α → ι → ℝ) (w : ι → ℝ) (c : ℝ) (a : α) (i : ι) :
    topsisWeighted M (fun j ↦ c * w j) a i = c * topsisWeighted M w a i := by
  rw [topsisWeighted_apply, topsisWeighted_apply]; ring

/-- Pointwise monotonicity of `topsisWeighted` under `M a₁ ≤ M a₂` for nonnegative weights. -/
theorem topsisWeighted_mono {M : α → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a₁ a₂ : α}
    (hle : M a₁ ≤ M a₂) (i : ι) : topsisWeighted M w a₁ i ≤ topsisWeighted M w a₂ i := by
  rw [topsisWeighted_apply, topsisWeighted_apply]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hle i) (topsisColNorm_nonneg M i)) (hw i)

/-- Strict coordinatewise inequality `M a₁ i < M a₂ i` with `0 < w i` implies strict inequality in
`topsisWeighted`. -/
theorem topsisWeighted_lt_of_lt {M : α → ι → ℝ} {w : ι → ℝ} {i : ι} (hw : 0 < w i) {a₁ a₂ : α}
    (hlt : M a₁ i < M a₂ i) : topsisWeighted M w a₁ i < topsisWeighted M w a₂ i := by
  have hcol : 0 < topsisColNorm M i := by
    rw [topsisColNorm_pos_iff]
    by_cases ha₁ : M a₁ i = 0
    · exact ⟨a₂, fun ha₂ ↦ hlt.ne (ha₁.trans ha₂.symm)⟩
    · exact ⟨a₁, ha₁⟩
  rw [topsisWeighted_apply, topsisWeighted_apply]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hcol) hw

end ColumnNormalization

/-! ### Positive and negative ideal vectors -/

section IdealSolutions

variable {α ι : Type*} [Fintype α] [Nonempty α]

/-- Coordinatewise positive ideal (utopia) vector `min_{a : α} topsisWeighted M w a i` under
minimization of every criterion. -/
noncomputable def topsisIdealPos (M : α → ι → ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a ↦ topsisWeighted M w a i)

/-- Definitional equality for `Multiobjective.topsisIdealPos`. -/
theorem topsisIdealPos_def (M : α → ι → ℝ) (w : ι → ℝ) : topsisIdealPos M w =
    fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ topsisWeighted M w a i) := rfl

/-- Evaluation formula for `Multiobjective.topsisIdealPos`. -/
theorem topsisIdealPos_apply (M : α → ι → ℝ) (w : ι → ℝ) (i : ι) : topsisIdealPos M w i =
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ topsisWeighted M w a i) := rfl

/-- Coordinatewise negative ideal (nadir) vector `max_{a : α} topsisWeighted M w a i` under
minimization of every criterion. -/
noncomputable def topsisIdealNeg (M : α → ι → ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ topsisWeighted M w a i)

/-- Definitional equality for `Multiobjective.topsisIdealNeg`. -/
theorem topsisIdealNeg_def (M : α → ι → ℝ) (w : ι → ℝ) : topsisIdealNeg M w =
    fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ topsisWeighted M w a i) := rfl

/-- Evaluation formula for `Multiobjective.topsisIdealNeg`. -/
theorem topsisIdealNeg_apply (M : α → ι → ℝ) (w : ι → ℝ) (i : ι) : topsisIdealNeg M w i =
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ topsisWeighted M w a i) := rfl

/-- Every alternative's weighted normalized coordinate is bounded below by `topsisIdealPos`. -/
theorem topsisIdealPos_le_topsisWeighted (M : α → ι → ℝ) (w : ι → ℝ) (a : α) (i : ι) :
    topsisIdealPos M w i ≤ topsisWeighted M w a i :=
  Finset.inf'_le (fun b ↦ topsisWeighted M w b i) (Finset.mem_univ a)

/-- Every alternative's weighted normalized coordinate is bounded above by `topsisIdealNeg`. -/
theorem topsisWeighted_le_topsisIdealNeg (M : α → ι → ℝ) (w : ι → ℝ) (a : α) (i : ι) :
    topsisWeighted M w a i ≤ topsisIdealNeg M w i :=
  Finset.le_sup' (fun b ↦ topsisWeighted M w b i) (Finset.mem_univ a)

/-- Coordinatewise inequality `topsisIdealPos M w i ≤ topsisIdealNeg M w i` between the utopia and
nadir vectors. -/
theorem topsisIdealPos_le_topsisIdealNeg (M : α → ι → ℝ) (w : ι → ℝ) (i : ι) :
    topsisIdealPos M w i ≤ topsisIdealNeg M w i :=
  let ⟨a⟩ := ‹Nonempty α›
  (topsisIdealPos_le_topsisWeighted M w a i).trans (topsisWeighted_le_topsisIdealNeg M w a i)

/-- For each criterion `i`, some alternative attains `topsisIdealPos M w i`. -/
theorem exists_topsisWeighted_eq_topsisIdealPos (M : α → ι → ℝ) (w : ι → ℝ) (i : ι) :
    ∃ a, topsisWeighted M w a i = topsisIdealPos M w i := by
  obtain ⟨a, _, ha⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun b ↦ topsisWeighted M w b i)
  exact ⟨a, ha.symm⟩

/-- For each criterion `i`, some alternative attains `topsisIdealNeg M w i`. -/
theorem exists_topsisWeighted_eq_topsisIdealNeg (M : α → ι → ℝ) (w : ι → ℝ) (i : ι) :
    ∃ a, topsisWeighted M w a i = topsisIdealNeg M w i := by
  obtain ⟨a, _, ha⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b ↦ topsisWeighted M w b i)
  exact ⟨a, ha.symm⟩

/-- Characterization of `topsisIdealPos M w i = v` as an attained lower bound across `α`. -/
theorem topsisIdealPos_eq_iff {M : α → ι → ℝ} {w : ι → ℝ} {i : ι} {v : ℝ} :
    topsisIdealPos M w i = v ↔
      (∀ a, v ≤ topsisWeighted M w a i) ∧ ∃ a, topsisWeighted M w a i = v := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨fun a ↦ topsisIdealPos_le_topsisWeighted M w a i,
      exists_topsisWeighted_eq_topsisIdealPos M w i⟩
  · rintro ⟨hle, a, rfl⟩; exact le_antisymm (topsisIdealPos_le_topsisWeighted M w a i)
      (Finset.le_inf' _ _ fun b _ ↦ hle b)

/-- Characterization of `topsisIdealNeg M w i = v` as an attained upper bound across `α`. -/
theorem topsisIdealNeg_eq_iff {M : α → ι → ℝ} {w : ι → ℝ} {i : ι} {v : ℝ} :
    topsisIdealNeg M w i = v ↔
      (∀ a, topsisWeighted M w a i ≤ v) ∧ ∃ a, topsisWeighted M w a i = v := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨fun a ↦ topsisWeighted_le_topsisIdealNeg M w a i,
      exists_topsisWeighted_eq_topsisIdealNeg M w i⟩
  · rintro ⟨hle, a, rfl⟩; exact le_antisymm (Finset.sup'_le _ _ fun b _ ↦ hle b)
      (topsisWeighted_le_topsisIdealNeg M w a i)

@[simp]
theorem topsisIdealPos_zero_right (M : α → ι → ℝ) (i : ι) :
    topsisIdealPos M (0 : ι → ℝ) i = 0 := by
  let ⟨a₀⟩ := ‹Nonempty α›
  exact topsisIdealPos_eq_iff.mpr ⟨fun _ ↦ by simp, a₀, by simp⟩

@[simp]
theorem topsisIdealNeg_zero_right (M : α → ι → ℝ) (i : ι) :
    topsisIdealNeg M (0 : ι → ℝ) i = 0 := by
  let ⟨a₀⟩ := ‹Nonempty α›
  exact topsisIdealNeg_eq_iff.mpr ⟨fun _ ↦ by simp, a₀, by simp⟩

/-- Positive per-criterion scale invariance of `topsisIdealPos`. -/
theorem topsisIdealPos_scale_pos {M : α → ι → ℝ} {w s : ι → ℝ} (hs : ∀ i, 0 < s i) (i : ι) :
    topsisIdealPos (fun b j ↦ s j * M b j) w i = topsisIdealPos M w i := by
  simp_rw [topsisIdealPos_apply, topsisWeighted_scale_pos hs]

/-- Positive per-criterion scale invariance of `topsisIdealNeg`. -/
theorem topsisIdealNeg_scale_pos {M : α → ι → ℝ} {w s : ι → ℝ} (hs : ∀ i, 0 < s i) (i : ι) :
    topsisIdealNeg (fun b j ↦ s j * M b j) w i = topsisIdealNeg M w i := by
  simp_rw [topsisIdealNeg_apply, topsisWeighted_scale_pos hs]

/-- Nonnegative homogeneity of `topsisIdealPos` under scalar multiplication of the weights. -/
theorem topsisIdealPos_smul_weight_nonneg (M : α → ι → ℝ) (w : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (i : ι) : topsisIdealPos M (fun j ↦ c * w j) i = c * topsisIdealPos M w i := by
  obtain ⟨a₀, ha₀⟩ := exists_topsisWeighted_eq_topsisIdealPos M w i
  refine topsisIdealPos_eq_iff.mpr ⟨fun a ↦ ?_, a₀, by rw [topsisWeighted_smul_weight, ha₀]⟩
  rw [topsisWeighted_smul_weight]
  exact mul_le_mul_of_nonneg_left (topsisIdealPos_le_topsisWeighted M w a i) hc

/-- Nonnegative homogeneity of `topsisIdealNeg` under scalar multiplication of the weights. -/
theorem topsisIdealNeg_smul_weight_nonneg (M : α → ι → ℝ) (w : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (i : ι) : topsisIdealNeg M (fun j ↦ c * w j) i = c * topsisIdealNeg M w i := by
  obtain ⟨a₀, ha₀⟩ := exists_topsisWeighted_eq_topsisIdealNeg M w i
  refine topsisIdealNeg_eq_iff.mpr ⟨fun a ↦ ?_, a₀, by rw [topsisWeighted_smul_weight, ha₀]⟩
  rw [topsisWeighted_smul_weight]
  exact mul_le_mul_of_nonneg_left (topsisWeighted_le_topsisIdealNeg M w a i) hc

end IdealSolutions

/-! ### Euclidean separation distances, relative closeness, and Pareto monotonicity -/

section TopsisScore

variable {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]

/-- Euclidean separation distance `√(∑ i, (topsisWeighted M w a i - topsisIdealPos M w i) ^ 2)`
from alternative `a` to the positive ideal vector. -/
noncomputable def topsisDistPos (M : α → ι → ℝ) (w : ι → ℝ) (a : α) : ℝ :=
  √(∑ i, (topsisWeighted M w a i - topsisIdealPos M w i) ^ 2)

/-- Definitional equality for `Multiobjective.topsisDistPos`. -/
theorem topsisDistPos_def (M : α → ι → ℝ) (w : ι → ℝ) : topsisDistPos M w =
    fun a ↦ √(∑ i, (topsisWeighted M w a i - topsisIdealPos M w i) ^ 2) := rfl

/-- Evaluation formula for `Multiobjective.topsisDistPos`. -/
theorem topsisDistPos_apply (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    topsisDistPos M w a = √(∑ i, (topsisWeighted M w a i - topsisIdealPos M w i) ^ 2) := rfl

/-- Euclidean separation distance `√(∑ i, (topsisWeighted M w a i - topsisIdealNeg M w i) ^ 2)`
from alternative `a` to the negative ideal vector. -/
noncomputable def topsisDistNeg (M : α → ι → ℝ) (w : ι → ℝ) (a : α) : ℝ :=
  √(∑ i, (topsisWeighted M w a i - topsisIdealNeg M w i) ^ 2)

/-- Definitional equality for `Multiobjective.topsisDistNeg`. -/
theorem topsisDistNeg_def (M : α → ι → ℝ) (w : ι → ℝ) : topsisDistNeg M w =
    fun a ↦ √(∑ i, (topsisWeighted M w a i - topsisIdealNeg M w i) ^ 2) := rfl

/-- Evaluation formula for `Multiobjective.topsisDistNeg`. -/
theorem topsisDistNeg_apply (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    topsisDistNeg M w a = √(∑ i, (topsisWeighted M w a i - topsisIdealNeg M w i) ^ 2) := rfl

/-- TOPSIS relative closeness score `topsisDistNeg M w a / (topsisDistNeg M w a +
topsisDistPos M w a)` (conventionally `0` when the denominator vanishes). -/
noncomputable def topsisScore (M : α → ι → ℝ) (w : ι → ℝ) (a : α) : ℝ :=
  topsisDistNeg M w a / (topsisDistNeg M w a + topsisDistPos M w a)

/-- Definitional equality for `Multiobjective.topsisScore`. -/
theorem topsisScore_def (M : α → ι → ℝ) (w : ι → ℝ) : topsisScore M w =
    fun a ↦ topsisDistNeg M w a / (topsisDistNeg M w a + topsisDistPos M w a) := rfl

/-- Evaluation formula for `Multiobjective.topsisScore`. -/
theorem topsisScore_apply (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    topsisScore M w a = topsisDistNeg M w a / (topsisDistNeg M w a + topsisDistPos M w a) := rfl

/-- Bridge identifying `topsisDistPos M w a` with metric distance in `EuclideanSpace ℝ ι`. -/
theorem topsisDistPos_eq_dist_toLp (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    topsisDistPos M w a =
      dist (WithLp.toLp 2 (topsisWeighted M w a)) (WithLp.toLp 2 (topsisIdealPos M w)) := by
  rw [topsisDistPos_apply, EuclideanSpace.dist_eq]; simp only [Real.dist_eq, sq_abs]

/-- Bridge identifying `topsisDistNeg M w a` with metric distance in `EuclideanSpace ℝ ι`. -/
theorem topsisDistNeg_eq_dist_toLp (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    topsisDistNeg M w a =
      dist (WithLp.toLp 2 (topsisWeighted M w a)) (WithLp.toLp 2 (topsisIdealNeg M w)) := by
  rw [topsisDistNeg_apply, EuclideanSpace.dist_eq]; simp only [Real.dist_eq, sq_abs]

/-- `topsisDistPos` is nonnegative. -/
@[simp]
theorem topsisDistPos_nonneg (M : α → ι → ℝ) (w : ι → ℝ) (a : α) : 0 ≤ topsisDistPos M w a :=
  Real.sqrt_nonneg _

/-- `topsisDistNeg` is nonnegative. -/
@[simp]
theorem topsisDistNeg_nonneg (M : α → ι → ℝ) (w : ι → ℝ) (a : α) : 0 ≤ topsisDistNeg M w a :=
  Real.sqrt_nonneg _

/-- Squared Euclidean distance to the positive ideal vector. -/
theorem sq_topsisDistPos (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    topsisDistPos M w a ^ 2 = ∑ i, (topsisWeighted M w a i - topsisIdealPos M w i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Euclidean distance to the negative ideal vector. -/
theorem sq_topsisDistNeg (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    topsisDistNeg M w a ^ 2 = ∑ i, (topsisWeighted M w a i - topsisIdealNeg M w i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `topsisDistPos M w a` vanishes if and only if `topsisWeighted M w a = topsisIdealPos M w`. -/
@[simp, grind =]
theorem topsisDistPos_eq_zero_iff {M : α → ι → ℝ} {w : ι → ℝ} {a : α} :
    topsisDistPos M w a = 0 ↔ topsisWeighted M w a = topsisIdealPos M w := by
  rw [topsisDistPos_eq_dist_toLp, dist_eq_zero, (WithLp.toLp_injective 2).eq_iff]

/-- `topsisDistNeg M w a` vanishes if and only if `topsisWeighted M w a = topsisIdealNeg M w`. -/
@[simp, grind =]
theorem topsisDistNeg_eq_zero_iff {M : α → ι → ℝ} {w : ι → ℝ} {a : α} :
    topsisDistNeg M w a = 0 ↔ topsisWeighted M w a = topsisIdealNeg M w := by
  rw [topsisDistNeg_eq_dist_toLp, dist_eq_zero, (WithLp.toLp_injective 2).eq_iff]

/-- `topsisDistPos M w a` is strictly positive if and only if `topsisWeighted M w a ≠
topsisIdealPos M w`. -/
theorem topsisDistPos_pos_iff {M : α → ι → ℝ} {w : ι → ℝ} {a : α} :
    0 < topsisDistPos M w a ↔ topsisWeighted M w a ≠ topsisIdealPos M w := by
  rw [lt_iff_le_and_ne, and_iff_right (topsisDistPos_nonneg M w a), ne_comm, not_iff_not,
    topsisDistPos_eq_zero_iff]

/-- `topsisDistNeg M w a` is strictly positive if and only if `topsisWeighted M w a ≠
topsisIdealNeg M w`. -/
theorem topsisDistNeg_pos_iff {M : α → ι → ℝ} {w : ι → ℝ} {a : α} :
    0 < topsisDistNeg M w a ↔ topsisWeighted M w a ≠ topsisIdealNeg M w := by
  rw [lt_iff_le_and_ne, and_iff_right (topsisDistNeg_nonneg M w a), ne_comm, not_iff_not,
    topsisDistNeg_eq_zero_iff]

@[simp]
theorem topsisDistPos_zero_right (M : α → ι → ℝ) (a : α) : topsisDistPos M (0 : ι → ℝ) a = 0 := by
  rw [topsisDistPos_eq_zero_iff]; ext i; simp

@[simp]
theorem topsisDistNeg_zero_right (M : α → ι → ℝ) (a : α) : topsisDistNeg M (0 : ι → ℝ) a = 0 := by
  rw [topsisDistNeg_eq_zero_iff]; ext i; simp

/-- Unconditional lower bound `0 ≤ topsisScore M w a`. -/
@[simp]
theorem topsisScore_nonneg (M : α → ι → ℝ) (w : ι → ℝ) (a : α) : 0 ≤ topsisScore M w a :=
  div_nonneg (topsisDistNeg_nonneg M w a)
    (add_nonneg (topsisDistNeg_nonneg M w a) (topsisDistPos_nonneg M w a))

/-- Unconditional upper bound `topsisScore M w a ≤ 1`. -/
@[simp]
theorem topsisScore_le_one (M : α → ι → ℝ) (w : ι → ℝ) (a : α) : topsisScore M w a ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (topsisDistPos_nonneg M w a))
    (add_nonneg (topsisDistNeg_nonneg M w a) (topsisDistPos_nonneg M w a))

/-- Every TOPSIS relative closeness score belongs to `[0, 1]`. -/
theorem topsisScore_mem_Icc (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    topsisScore M w a ∈ Set.Icc 0 1 :=
  ⟨topsisScore_nonneg M w a, topsisScore_le_one M w a⟩

@[simp]
theorem topsisScore_zero_left (w : ι → ℝ) (a : α) : topsisScore (0 : α → ι → ℝ) w a = 0 := by
  have hneg : topsisDistNeg (0 : α → ι → ℝ) w a = 0 := by
    rw [topsisDistNeg_eq_zero_iff]; ext i; rw [eq_comm, topsisIdealNeg_eq_iff]
    exact ⟨fun b ↦ by simp, a, by simp⟩
  rw [topsisScore_apply, hneg, zero_div]

@[simp]
theorem topsisScore_zero_right (M : α → ι → ℝ) (a : α) : topsisScore M (0 : ι → ℝ) a = 0 := by
  rw [topsisScore_apply, topsisDistNeg_zero_right, zero_div]

/-- Euclidean triangle-inequality lower bound `‖v⁻ - v⁺‖₂ ≤ S_+(a) + S_-(a)` on the sum of TOPSIS
separation distances. -/
theorem dist_idealPos_idealNeg_le_add (M : α → ι → ℝ) (w : ι → ℝ) (a : α) :
    dist (WithLp.toLp 2 (topsisIdealPos M w)) (WithLp.toLp 2 (topsisIdealNeg M w)) ≤
      topsisDistPos M w a + topsisDistNeg M w a := by
  rw [topsisDistPos_eq_dist_toLp, topsisDistNeg_eq_dist_toLp,
    dist_comm (WithLp.toLp 2 (topsisWeighted M w a))]
  exact dist_triangle _ _ _

/-- Whenever `topsisWeighted M w` is non-constant across `α`, the TOPSIS denominator
`topsisDistNeg M w a + topsisDistPos M w a` is strictly positive for every `a : α`. -/
theorem topsisDistNeg_add_topsisDistPos_pos_of_weighted_ne {M : α → ι → ℝ} {w : ι → ℝ}
    (hne : ∃ a₁ a₂, topsisWeighted M w a₁ ≠ topsisWeighted M w a₂) (a : α) :
    0 < topsisDistNeg M w a + topsisDistPos M w a := by
  obtain ⟨a₁, a₂, h12⟩ := hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h12
  have hideal_ne : topsisIdealPos M w ≠ topsisIdealNeg M w := by
    intro heq
    have hi₀_eq : topsisIdealPos M w i₀ = topsisIdealNeg M w i₀ := congr_fun heq i₀
    exact hi₀ (by linarith [topsisIdealPos_le_topsisWeighted M w a₁ i₀,
      topsisWeighted_le_topsisIdealNeg M w a₁ i₀, topsisIdealPos_le_topsisWeighted M w a₂ i₀,
      topsisWeighted_le_topsisIdealNeg M w a₂ i₀])
  have hdist_pos :
      0 < dist (WithLp.toLp 2 (topsisIdealPos M w)) (WithLp.toLp 2 (topsisIdealNeg M w)) :=
    dist_pos.mpr fun h ↦ hideal_ne (WithLp.toLp_injective 2 h)
  linarith [dist_idealPos_idealNeg_le_add M w a]

/-- Whenever `∀ i, 0 < w i` and two alternatives have distinct evaluation rows `M a₁ ≠ M a₂`, the
TOPSIS denominator `topsisDistNeg M w a + topsisDistPos M w a` is strictly positive for all `a`. -/
theorem topsisDistNeg_add_topsisDistPos_pos {M : α → ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hne : ∃ a₁ a₂, M a₁ ≠ M a₂) (a : α) :
    0 < topsisDistNeg M w a + topsisDistPos M w a := by
  obtain ⟨a₁, a₂, h12⟩ := hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h12
  refine topsisDistNeg_add_topsisDistPos_pos_of_weighted_ne ⟨a₁, a₂, fun hV ↦ ?_⟩ a
  rcases lt_or_gt_of_ne hi₀ with hlt | hgt
  · exact (topsisWeighted_lt_of_lt (hw i₀) hlt).ne (congr_fun hV i₀)
  · exact (topsisWeighted_lt_of_lt (hw i₀) hgt).ne' (congr_fun hV i₀)

/-- Under positive denominator `0 < topsisDistNeg M w a + topsisDistPos M w a`, `topsisScore M w a`
equals `1` if and only if `topsisWeighted M w a` coincides with `topsisIdealPos M w`. -/
theorem topsisScore_eq_one_iff {M : α → ι → ℝ} {w : ι → ℝ} {a : α}
    (hpos : 0 < topsisDistNeg M w a + topsisDistPos M w a) :
    topsisScore M w a = 1 ↔ topsisWeighted M w a = topsisIdealPos M w := by
  rw [topsisScore_apply, div_eq_one_iff_eq hpos.ne', ← topsisDistPos_eq_zero_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Under positive denominator `0 < topsisDistNeg M w a + topsisDistPos M w a`, `topsisScore M w a`
equals `0` if and only if `topsisWeighted M w a` coincides with `topsisIdealNeg M w`. -/
theorem topsisScore_eq_zero_iff {M : α → ι → ℝ} {w : ι → ℝ} {a : α}
    (hpos : 0 < topsisDistNeg M w a + topsisDistPos M w a) :
    topsisScore M w a = 0 ↔ topsisWeighted M w a = topsisIdealNeg M w := by
  rw [topsisScore_apply, div_eq_zero_iff, or_iff_left hpos.ne', topsisDistNeg_eq_zero_iff]

/-- Positive per-criterion scale invariance of `topsisDistPos`. -/
theorem topsisDistPos_scale_pos {M : α → ι → ℝ} {w s : ι → ℝ} (hs : ∀ i, 0 < s i) (a : α) :
    topsisDistPos (fun b j ↦ s j * M b j) w a = topsisDistPos M w a := by
  simp_rw [topsisDistPos_apply, topsisWeighted_scale_pos hs, topsisIdealPos_scale_pos hs]

/-- Positive per-criterion scale invariance of `topsisDistNeg`. -/
theorem topsisDistNeg_scale_pos {M : α → ι → ℝ} {w s : ι → ℝ} (hs : ∀ i, 0 < s i) (a : α) :
    topsisDistNeg (fun b j ↦ s j * M b j) w a = topsisDistNeg M w a := by
  simp_rw [topsisDistNeg_apply, topsisWeighted_scale_pos hs, topsisIdealNeg_scale_pos hs]

/-- Positive per-criterion scale invariance of `topsisScore`: rescaling criterion `j` by `s j > 0`
leaves all TOPSIS closeness scores unchanged. -/
theorem topsisScore_scale_pos {M : α → ι → ℝ} {w s : ι → ℝ} (hs : ∀ i, 0 < s i) (a : α) :
    topsisScore (fun b j ↦ s j * M b j) w a = topsisScore M w a := by
  rw [topsisScore_apply, topsisScore_apply, topsisDistPos_scale_pos hs, topsisDistNeg_scale_pos hs]

/-- Nonnegative homogeneity of `topsisDistPos` under scalar multiplication of the weight vector. -/
theorem topsisDistPos_smul_weight_nonneg (M : α → ι → ℝ) (w : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (a : α) : topsisDistPos M (fun j ↦ c * w j) a = c * topsisDistPos M w a := by
  rw [topsisDistPos_apply, topsisDistPos_apply]
  have hsum : ∑ i, (topsisWeighted M (fun j ↦ c * w j) a i -
      topsisIdealPos M (fun j ↦ c * w j) i) ^ 2 =
      c ^ 2 * ∑ i, (topsisWeighted M w a i - topsisIdealPos M w i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [topsisWeighted_smul_weight, topsisIdealPos_smul_weight_nonneg M w hc]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Nonnegative homogeneity of `topsisDistNeg` under scalar multiplication of the weight vector. -/
theorem topsisDistNeg_smul_weight_nonneg (M : α → ι → ℝ) (w : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (a : α) : topsisDistNeg M (fun j ↦ c * w j) a = c * topsisDistNeg M w a := by
  rw [topsisDistNeg_apply, topsisDistNeg_apply]
  have hsum : ∑ i, (topsisWeighted M (fun j ↦ c * w j) a i -
      topsisIdealNeg M (fun j ↦ c * w j) i) ^ 2 =
      c ^ 2 * ∑ i, (topsisWeighted M w a i - topsisIdealNeg M w i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [topsisWeighted_smul_weight, topsisIdealNeg_smul_weight_nonneg M w hc]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Rescaling all criterion weights by a positive scalar `0 < c` preserves `topsisScore`. -/
theorem topsisScore_smul_weight_pos (M : α → ι → ℝ) (w : ι → ℝ) {c : ℝ} (hc : 0 < c) (a : α) :
    topsisScore M (fun j ↦ c * w j) a = topsisScore M w a := by
  rw [topsisScore_apply, topsisScore_apply, topsisDistPos_smul_weight_nonneg M w hc.le,
    topsisDistNeg_smul_weight_nonneg M w hc.le, ← mul_add, mul_div_mul_left _ _ hc.ne']

/-- Uniform-weight invariance: for any constant `0 < c`, the constant weight vector `fun _ ↦ c`
yields the same TOPSIS score as unit weights `fun _ ↦ 1`. -/
theorem topsisScore_const_weight_pos {M : α → ι → ℝ} {a : α} {c : ℝ} (hc : 0 < c) :
    topsisScore M (fun _ ↦ c) a = topsisScore M (fun _ ↦ 1) a := by
  simpa only [mul_one] using topsisScore_smul_weight_pos M (fun _ ↦ 1) hc a

/-- Strict Pareto monotonicity of `topsisDistPos`: if `∀ i, 0 < w i` and `M a₁ < M a₂` in the
pointwise order on `ι → ℝ`, then `topsisDistPos M w a₁ < topsisDistPos M w a₂`. -/
theorem topsisDistPos_lt_of_lt {M : α → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i) {a₁ a₂ : α}
    (hlt : M a₁ < M a₂) : topsisDistPos M w a₁ < topsisDistPos M w a₂ := by
  obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  have hsum_lt : ∑ i, (topsisWeighted M w a₁ i - topsisIdealPos M w i) ^ 2 <
      ∑ i, (topsisWeighted M w a₂ i - topsisIdealPos M w i) ^ 2 := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have h0 : 0 ≤ topsisWeighted M w a₁ i - topsisIdealPos M w i :=
        sub_nonneg.mpr (topsisIdealPos_le_topsisWeighted M w a₁ i)
      have h12 : topsisWeighted M w a₁ i - topsisIdealPos M w i ≤
          topsisWeighted M w a₂ i - topsisIdealPos M w i :=
        sub_le_sub_right (topsisWeighted_mono (fun j ↦ (hw j).le) hle i) _
      exact pow_le_pow_left₀ h0 h12 2
    · have h0 : 0 ≤ topsisWeighted M w a₁ i₀ - topsisIdealPos M w i₀ :=
        sub_nonneg.mpr (topsisIdealPos_le_topsisWeighted M w a₁ i₀)
      have h12 : topsisWeighted M w a₁ i₀ - topsisIdealPos M w i₀ <
          topsisWeighted M w a₂ i₀ - topsisIdealPos M w i₀ :=
        sub_lt_sub_right (topsisWeighted_lt_of_lt (hw i₀) hi₀) _
      exact pow_lt_pow_left₀ h12 h0 (by norm_num)
  rw [topsisDistPos_apply, topsisDistPos_apply]
  exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt

/-- Strict Pareto monotonicity of `topsisDistNeg`: if `∀ i, 0 < w i` and `M a₁ < M a₂` in the
pointwise order on `ι → ℝ`, then `topsisDistNeg M w a₂ < topsisDistNeg M w a₁`. -/
theorem topsisDistNeg_lt_of_lt {M : α → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i) {a₁ a₂ : α}
    (hlt : M a₁ < M a₂) : topsisDistNeg M w a₂ < topsisDistNeg M w a₁ := by
  obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  have hsub_sq : ∀ x y : ℝ, (x - y) ^ 2 = (y - x) ^ 2 := fun x y ↦ by ring
  have hsum_lt : ∑ i, (topsisWeighted M w a₂ i - topsisIdealNeg M w i) ^ 2 <
      ∑ i, (topsisWeighted M w a₁ i - topsisIdealNeg M w i) ^ 2 := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [hsub_sq (topsisWeighted M w a₂ i), hsub_sq (topsisWeighted M w a₁ i)]
      have h0 : 0 ≤ topsisIdealNeg M w i - topsisWeighted M w a₂ i :=
        sub_nonneg.mpr (topsisWeighted_le_topsisIdealNeg M w a₂ i)
      have h12 : topsisIdealNeg M w i - topsisWeighted M w a₂ i ≤
          topsisIdealNeg M w i - topsisWeighted M w a₁ i :=
        sub_le_sub_left (topsisWeighted_mono (fun j ↦ (hw j).le) hle i) _
      exact pow_le_pow_left₀ h0 h12 2
    · rw [hsub_sq (topsisWeighted M w a₂ i₀), hsub_sq (topsisWeighted M w a₁ i₀)]
      have h0 : 0 ≤ topsisIdealNeg M w i₀ - topsisWeighted M w a₂ i₀ :=
        sub_nonneg.mpr (topsisWeighted_le_topsisIdealNeg M w a₂ i₀)
      have h12 : topsisIdealNeg M w i₀ - topsisWeighted M w a₂ i₀ <
          topsisIdealNeg M w i₀ - topsisWeighted M w a₁ i₀ :=
        sub_lt_sub_left (topsisWeighted_lt_of_lt (hw i₀) hi₀) _
      exact pow_lt_pow_left₀ h12 h0 two_ne_zero
  rw [topsisDistNeg_apply, topsisDistNeg_apply]
  exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt

/-- Strict Pareto monotonicity of `topsisScore`: if `∀ i, 0 < w i` and `M a₁ < M a₂` in the
pointwise order on `ι → ℝ`, then `topsisScore M w a₂ < topsisScore M w a₁`. -/
theorem topsisScore_lt_of_lt {M : α → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i) {a₁ a₂ : α}
    (hlt : M a₁ < M a₂) : topsisScore M w a₂ < topsisScore M w a₁ := by
  have hp_lt : topsisDistPos M w a₁ < topsisDistPos M w a₂ := topsisDistPos_lt_of_lt hw hlt
  have hn_lt : topsisDistNeg M w a₂ < topsisDistNeg M w a₁ := topsisDistNeg_lt_of_lt hw hlt
  have hp₁ : 0 ≤ topsisDistPos M w a₁ := topsisDistPos_nonneg M w a₁
  have hn₂ : 0 ≤ topsisDistNeg M w a₂ := topsisDistNeg_nonneg M w a₂
  have hden₁ : 0 < topsisDistNeg M w a₁ + topsisDistPos M w a₁ := by linarith
  have hden₂ : 0 < topsisDistNeg M w a₂ + topsisDistPos M w a₂ := by linarith
  rw [topsisScore_apply, topsisScore_apply, div_lt_div_iff₀ hden₂ hden₁]
  have hmul₁ : topsisDistNeg M w a₂ * topsisDistPos M w a₁ ≤
      topsisDistNeg M w a₁ * topsisDistPos M w a₁ :=
    mul_le_mul_of_nonneg_right hn_lt.le hp₁
  have hmul₂ : topsisDistNeg M w a₁ * topsisDistPos M w a₁ <
      topsisDistNeg M w a₁ * topsisDistPos M w a₂ :=
    mul_lt_mul_of_pos_left hp_lt (hn₂.trans_lt hn_lt)
  nlinarith

/-- Under strictly positive criterion weights `∀ i, 0 < w i`, every maximizer of `topsisScore M w`
on a subset `S : Set α` is Pareto efficient on `S` for `M`. -/
theorem isEfficient_of_isMaxOn_topsisScore {M : α → ι → ℝ} {w : ι → ℝ} {S : Set α} {aStar : α}
    (haStar : aStar ∈ S) (hw : ∀ i, 0 < w i) (hmax : IsMaxOn (topsisScore M w) S aStar) :
    IsEfficient S M aStar :=
  ⟨haStar, fun _ ha hlt ↦ not_lt_of_ge (hmax ha) (topsisScore_lt_of_lt hw hlt)⟩

/-- Under strictly positive criterion weights `∀ i, 0 < w i`, there exists a global maximizer of
`topsisScore M w` on `Set.univ`, and it is Pareto efficient on `Set.univ` for `M`. -/
theorem exists_isMaxOn_and_isEfficient_topsisScore (M : α → ι → ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    ∃ aStar : α, IsMaxOn (topsisScore M w) Set.univ aStar ∧ IsEfficient Set.univ M aStar := by
  obtain ⟨aStar, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (topsisScore M w) Finset.univ_nonempty
  have hmax_univ : IsMaxOn (topsisScore M w) Set.univ aStar := fun a _ ↦ hmax a (Finset.mem_univ a)
  exact ⟨aStar, hmax_univ, isEfficient_of_isMaxOn_topsisScore (Set.mem_univ aStar) hw hmax_univ⟩

end TopsisScore

/-! ### Finite-subset TOPSIS wrapper over general decision spaces -/

section FinsetWrapper

variable {U ι : Type*} [Fintype ι]

/-- TOPSIS relative closeness score of `u : S` for an objective map `J : U → ι → ℝ` restricted to a
nonempty finite candidate set `S : Finset U`. -/
noncomputable def finsetTopsisScore (S : Finset U) (hS : S.Nonempty) (J : U → ι → ℝ)
    (w : ι → ℝ) (u : S) : ℝ :=
  @topsisScore S ι _ hS.coe_sort _ (fun x : S ↦ J x.val) w u

/-- Definitional equality for `Multiobjective.finsetTopsisScore`. -/
theorem finsetTopsisScore_def (S : Finset U) (hS : S.Nonempty) (J : U → ι → ℝ) (w : ι → ℝ) :
    finsetTopsisScore S hS J w =
      fun u ↦ @topsisScore S ι _ hS.coe_sort _ (fun x : S ↦ J x.val) w u := rfl

/-- Evaluation formula reducing `finsetTopsisScore` to `topsisScore` on the subtype `S`. -/
@[simp, grind =]
theorem finsetTopsisScore_apply (S : Finset U) (hS : S.Nonempty) (J : U → ι → ℝ) (w : ι → ℝ)
    (u : S) :
    finsetTopsisScore S hS J w u =
      @topsisScore S ι _ hS.coe_sort _ (fun x : S ↦ J x.val) w u := rfl

/-- Positive per-criterion scale invariance of `finsetTopsisScore`. -/
theorem finsetTopsisScore_scale_pos (S : Finset U) (hS : S.Nonempty) (J : U → ι → ℝ)
    {w s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : S) :
    finsetTopsisScore S hS (fun x j ↦ s j * J x j) w u = finsetTopsisScore S hS J w u := by
  let _ : Nonempty S := hS.coe_sort
  exact topsisScore_scale_pos hs u

/-- Uniform-weight invariance (`0 < c`) of `finsetTopsisScore`. -/
theorem finsetTopsisScore_const_weight_pos (S : Finset U) (hS : S.Nonempty) (J : U → ι → ℝ)
    {c : ℝ} (hc : 0 < c) (u : S) :
    finsetTopsisScore S hS J (fun _ ↦ c) u = finsetTopsisScore S hS J (fun _ ↦ 1) u := by
  let _ : Nonempty S := hS.coe_sort
  exact topsisScore_const_weight_pos hc

/-- Strict Pareto monotonicity of `finsetTopsisScore` on `S` under positive weights `∀ i, 0 < w i`.
-/
theorem finsetTopsisScore_lt_of_lt {S : Finset U} (hS : S.Nonempty) {J : U → ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {u₁ u₂ : S} (hlt : J u₁.val < J u₂.val) :
    finsetTopsisScore S hS J w u₂ < finsetTopsisScore S hS J w u₁ := by
  let _ : Nonempty S := hS.coe_sort
  exact topsisScore_lt_of_lt hw hlt

/-- Every maximizer of `finsetTopsisScore S hS J w` over `S` with `∀ i, 0 < w i` is Pareto
efficient on `(S : Set U)` for `J`. -/
theorem isEfficient_of_isMaxOn_finsetTopsisScore {S : Finset U} (hS : S.Nonempty)
    {J : U → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i) {uStar : S}
    (hmax : IsMaxOn (finsetTopsisScore S hS J w) Set.univ uStar) :
    IsEfficient (S : Set U) J uStar.val := by
  let _ : Nonempty S := hS.coe_sort
  have heff : IsEfficient Set.univ (fun x : S ↦ J x.val) uStar :=
    isEfficient_of_isMaxOn_topsisScore (Set.mem_univ uStar) hw hmax
  exact ⟨uStar.property, fun u hu hlt ↦ heff.not_lt (u := ⟨u, hu⟩) (Set.mem_univ _) hlt⟩

/-- For every nonempty `S : Finset U` and positive weight vector `∀ i, 0 < w i`, there exists an
element `uStar : S` maximizing `finsetTopsisScore S hS J w` that is Pareto efficient on
`(S : Set U)` for `J`. -/
theorem exists_isMaxOn_and_isEfficient_finsetTopsisScore {S : Finset U} (hS : S.Nonempty)
    (J : U → ι → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ uStar : S,
      IsMaxOn (finsetTopsisScore S hS J w) Set.univ uStar ∧
        IsEfficient (S : Set U) J uStar.val := by
  let _ : Nonempty S := hS.coe_sort
  obtain ⟨uStar, hmax, _⟩ :=
    exists_isMaxOn_and_isEfficient_topsisScore (fun x : S ↦ J x.val) hw
  exact ⟨uStar, hmax, isEfficient_of_isMaxOn_finsetTopsisScore hS hw hmax⟩

end FinsetWrapper

/-! ### Convex Pareto-front knee witness and sharpness counterexamples -/

section Witnesses

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | _ | k
    · exact h0
    · exact h1
    · exact h2
    · omega⟩

/-- Three-alternative two-criterion convex Pareto front `![![1, 5], ![2, 2], ![5, 1]]` whose
balanced knee is alternative `1` (`![2, 2]`). -/
def topsisKneeWitness : Fin 3 → Fin 2 → ℝ := ![![1, 5], ![2, 2], ![5, 1]]

private lemma topsisColNorm_topsisKneeWitness (i : Fin 2) :
    topsisColNorm topsisKneeWitness i = √30 := by
  revert i; rw [Fin.forall_fin_two]; constructor
  · rw [topsisColNorm_apply, Fin.sum_univ_three]
    change √((1 : ℝ) ^ 2 + 2 ^ 2 + 5 ^ 2) = √30; norm_num
  · rw [topsisColNorm_apply, Fin.sum_univ_three]
    change √((5 : ℝ) ^ 2 + 2 ^ 2 + 1 ^ 2) = √30; norm_num

private lemma topsisIdealPos_topsisKneeWitness (i : Fin 2) :
    topsisIdealPos topsisKneeWitness (fun _ ↦ 1) i = 1 / √30 := by
  have h30 : (0 : ℝ) < √30 := by positivity
  revert i; rw [Fin.forall_fin_two]; constructor
  · rw [topsisIdealPos_eq_iff]; refine ⟨?_, 0, ?_⟩
    · rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
        · rw [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness, mul_one]
          exact div_le_div_of_nonneg_right (by norm_num [topsisKneeWitness]) h30.le
    · rw [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness, mul_one]; rfl
  · rw [topsisIdealPos_eq_iff]; refine ⟨?_, 2, ?_⟩
    · rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
        · rw [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness, mul_one]
          exact div_le_div_of_nonneg_right (by norm_num [topsisKneeWitness]) h30.le
    · rw [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness, mul_one]; rfl

private lemma topsisIdealNeg_topsisKneeWitness (i : Fin 2) :
    topsisIdealNeg topsisKneeWitness (fun _ ↦ 1) i = 5 / √30 := by
  have h30 : (0 : ℝ) < √30 := by positivity
  revert i; rw [Fin.forall_fin_two]; constructor
  · rw [topsisIdealNeg_eq_iff]; refine ⟨?_, 2, ?_⟩
    · rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
        · rw [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness, mul_one]
          exact div_le_div_of_nonneg_right (by norm_num [topsisKneeWitness]) h30.le
    · rw [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness, mul_one]; rfl
  · rw [topsisIdealNeg_eq_iff]; refine ⟨?_, 0, ?_⟩
    · rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
        · rw [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness, mul_one]
          exact div_le_div_of_nonneg_right (by norm_num [topsisKneeWitness]) h30.le
    · rw [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness, mul_one]; rfl

/-- Every alternative in `topsisKneeWitness = ![![1, 5], ![2, 2], ![5, 1]]` is Pareto efficient. -/
theorem isEfficient_topsisKneeWitness (a : Fin 3) :
    IsEfficient Set.univ topsisKneeWitness a := by
  revert a; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
    rw [isEfficient_univ_iff, forall_fin_three]
  · exact ⟨lt_irrefl _, fun h ↦ by have := h.le 0; norm_num [topsisKneeWitness] at this,
      fun h ↦ by have := h.le 0; norm_num [topsisKneeWitness] at this⟩
  · exact ⟨fun h ↦ by have := h.le 1; norm_num [topsisKneeWitness] at this, lt_irrefl _,
      fun h ↦ by have := h.le 0; norm_num [topsisKneeWitness] at this⟩
  · exact ⟨fun h ↦ by have := h.le 1; norm_num [topsisKneeWitness] at this,
      fun h ↦ by have := h.le 1; norm_num [topsisKneeWitness] at this, lt_irrefl _⟩

private lemma topsisDistPos_knee_eq (a : Fin 3) :
    topsisDistPos topsisKneeWitness (fun _ ↦ 1) a =
      √(((topsisKneeWitness a 0 - 1) ^ 2 + (topsisKneeWitness a 1 - 1) ^ 2) / 30) := by
  have hsq : (√30 : ℝ) ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  rw [topsisDistPos_apply, Fin.sum_univ_two]
  simp only [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness,
    topsisIdealPos_topsisKneeWitness, mul_one]
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, hsq]

private lemma topsisDistNeg_knee_eq (a : Fin 3) :
    topsisDistNeg topsisKneeWitness (fun _ ↦ 1) a =
      √(((topsisKneeWitness a 0 - 5) ^ 2 + (topsisKneeWitness a 1 - 5) ^ 2) / 30) := by
  have hsq : (√30 : ℝ) ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  rw [topsisDistNeg_apply, Fin.sum_univ_two]
  simp only [topsisWeighted_apply, topsisNorm_apply, topsisColNorm_topsisKneeWitness,
    topsisIdealNeg_topsisKneeWitness, mul_one]
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, hsq]

/-- On `topsisKneeWitness`, extreme point `0` (`![1, 5]`) has uniform-weight TOPSIS score `1 / 2`.
-/
theorem topsisScore_topsisKneeWitness_zero :
    topsisScore topsisKneeWitness (fun _ ↦ 1) 0 = 1 / 2 := by
  have hpos : topsisDistPos topsisKneeWitness (fun _ ↦ 1) 0 = √(8 / 15) := by
    rw [topsisDistPos_knee_eq]; congr 1; norm_num [topsisKneeWitness]
  have hneg : topsisDistNeg topsisKneeWitness (fun _ ↦ 1) 0 = √(8 / 15) := by
    rw [topsisDistNeg_knee_eq]; congr 1; norm_num [topsisKneeWitness]
  have hd : (0 : ℝ) < √(8 / 15) := by positivity
  rw [topsisScore_apply, hpos, hneg]; field_simp; norm_num

/-- On `topsisKneeWitness`, the knee alternative `1` (`![2, 2]`) achieves exact uniform-weight
TOPSIS score `3 / 4`. -/
theorem topsisScore_topsisKneeWitness_one :
    topsisScore topsisKneeWitness (fun _ ↦ 1) 1 = 3 / 4 := by
  have hpos : topsisDistPos topsisKneeWitness (fun _ ↦ 1) 1 = √(1 / 15) := by
    rw [topsisDistPos_knee_eq]; congr 1; norm_num [topsisKneeWitness]
  have hneg : topsisDistNeg topsisKneeWitness (fun _ ↦ 1) 1 = 3 * √(1 / 15) := by
    rw [topsisDistNeg_knee_eq]
    have h9 : ((topsisKneeWitness 1 0 - 5) ^ 2 + (topsisKneeWitness 1 1 - 5) ^ 2) / 30 =
        3 ^ 2 * (1 / 15) := by norm_num [topsisKneeWitness]
    rw [h9, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have hd : (0 : ℝ) < √(1 / 15) := by positivity
  rw [topsisScore_apply, hpos, hneg]; field_simp; norm_num

/-- On `topsisKneeWitness`, extreme point `2` (`![5, 1]`) has uniform-weight TOPSIS score `1 / 2`.
-/
theorem topsisScore_topsisKneeWitness_two :
    topsisScore topsisKneeWitness (fun _ ↦ 1) 2 = 1 / 2 := by
  have hpos : topsisDistPos topsisKneeWitness (fun _ ↦ 1) 2 = √(8 / 15) := by
    rw [topsisDistPos_knee_eq]; congr 1; norm_num [topsisKneeWitness]
  have hneg : topsisDistNeg topsisKneeWitness (fun _ ↦ 1) 2 = √(8 / 15) := by
    rw [topsisDistNeg_knee_eq]; congr 1; norm_num [topsisKneeWitness]
  have hd : (0 : ℝ) < √(8 / 15) := by positivity
  rw [topsisScore_apply, hpos, hneg]; field_simp; norm_num

/-- The knee `1` (`![2, 2]`) strictly dominates every other candidate in uniform-weight TOPSIS
score (`3 / 4 > 1 / 2`). -/
theorem topsisScore_lt_topsisKneeWitness_one {a : Fin 3} (ha : a ≠ 1) :
    topsisScore topsisKneeWitness (fun _ ↦ 1) a <
      topsisScore topsisKneeWitness (fun _ ↦ 1) 1 := by
  revert ha a; rw [forall_fin_three]
  refine ⟨fun _ ↦ ?_, fun ha ↦ (ha rfl).elim, fun _ ↦ ?_⟩
  · rw [topsisScore_topsisKneeWitness_zero, topsisScore_topsisKneeWitness_one]; norm_num
  · rw [topsisScore_topsisKneeWitness_two, topsisScore_topsisKneeWitness_one]; norm_num

/-- The knee `1` (`![2, 2]`) maximizes `topsisScore topsisKneeWitness (fun _ ↦ 1)` on `Set.univ`. -/
theorem isMaxOn_topsisKneeWitness_one :
    IsMaxOn (topsisScore topsisKneeWitness (fun _ ↦ 1)) Set.univ 1 := by
  intro a _
  by_cases ha : a = 1
  · subst ha; exact le_rfl
  · exact (topsisScore_lt_topsisKneeWitness_one ha).le

/-- Sharpness counterexample for `∀ i, 0 < w i` in `topsisScore_lt_of_lt` and
`isEfficient_of_isMaxOn_topsisScore`: under nonnegative nonzero weights `w = ![1, 0]` on the
strictly positive table `M = ![![1, 1], ![1, 2], ![2, 2]]` (with strictly positive denominators),
`M 0 < M 1` holds yet `topsisScore M w 1 = 1 = topsisScore M w 0`, so `1` maximizes `topsisScore`
despite failing Pareto efficiency. -/
theorem exists_zero_weight_not_topsisScore_lt_and_not_isEfficient :
    ∃ (M : Fin 3 → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      (∀ a i, 0 < M a i) ∧ (∀ i, 0 ≤ w i) ∧ (∃ i₀, 0 < w i₀) ∧
      (∀ a, 0 < topsisDistNeg M w a + topsisDistPos M w a) ∧
      M 0 < M 1 ∧
      ¬ topsisScore M w 1 < topsisScore M w 0 ∧
      IsMaxOn (topsisScore M w) Set.univ 1 ∧
      ¬ IsEfficient Set.univ M 1 := by
  let M : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, 2], ![2, 2]]
  let w : Fin 2 → ℝ := ![1, 0]
  have hcol0 : topsisColNorm M 0 = √6 := by
    rw [topsisColNorm_apply, Fin.sum_univ_three]
    change √((1 : ℝ) ^ 2 + 1 ^ 2 + 2 ^ 2) = √6; norm_num
  have h6 : (0 : ℝ) < √6 := by positivity
  have hw_ne : ∃ a₁ a₂, topsisWeighted M w a₁ ≠ topsisWeighted M w a₂ := by
    refine ⟨0, 2, fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    rw [topsisWeighted_apply, topsisWeighted_apply, topsisNorm_apply, topsisNorm_apply,
      hcol0] at h0
    change (1 : ℝ) / √6 * 1 = 2 / √6 * 1 at h0
    have h12 : (1 : ℝ) = 2 := by
      have := congr_arg (· * √6) h0; field_simp at this; linarith
    norm_num at h12
  have hden : ∀ a, 0 < topsisDistNeg M w a + topsisDistPos M w a :=
    topsisDistNeg_add_topsisDistPos_pos_of_weighted_ne hw_ne
  have hV1_pos : topsisWeighted M w 1 = topsisIdealPos M w := by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor
    · rw [eq_comm, topsisIdealPos_eq_iff]; refine ⟨?_, 1, rfl⟩
      rw [forall_fin_three]; refine ⟨?_, le_rfl, ?_⟩ <;>
        · rw [topsisWeighted_apply, topsisWeighted_apply, topsisNorm_apply, topsisNorm_apply, hcol0]
          have hw0 : w 0 = 1 := rfl
          rw [hw0, mul_one, mul_one]
          exact div_le_div_of_nonneg_right (by norm_num [M]) h6.le
    · rw [eq_comm, topsisIdealPos_eq_iff]; refine ⟨fun a ↦ ?_, 1, rfl⟩
      rw [topsisWeighted_apply, topsisWeighted_apply]
      have hw1 : w 1 = 0 := rfl; rw [hw1, mul_zero, mul_zero]
  have hscore1 : topsisScore M w 1 = 1 := (topsisScore_eq_one_iff (hden 1)).mpr hV1_pos
  have hV01 : topsisWeighted M w 0 = topsisWeighted M w 1 := by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
      · rw [topsisWeighted_apply, topsisWeighted_apply, topsisNorm_apply, topsisNorm_apply]
        norm_num [M, w]
  have hscore0 : topsisScore M w 0 = 1 :=
    (topsisScore_eq_one_iff (hden 0)).mpr (hV01.trans hV1_pos)
  have hlt01 : M 0 < M 1 := by
    refine Pi.lt_def.mpr ⟨?_, 1, by norm_num [M]⟩
    rw [Pi.le_def, Fin.forall_fin_two]; exact ⟨by norm_num [M], by norm_num [M]⟩
  refine ⟨M, w, ?_, ?_, ⟨0, by norm_num [w]⟩, hden, hlt01, ?_, ?_, ?_⟩
  · rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      · rw [Fin.forall_fin_two]; exact ⟨by norm_num [M], by norm_num [M]⟩
  · rw [Fin.forall_fin_two]; exact ⟨by norm_num [w], by norm_num [w]⟩
  · rw [hscore1, hscore0]; norm_num
  · intro a _; rw [hscore1]; exact topsisScore_le_one M w a
  · intro heff; exact heff.not_lt (Set.mem_univ 0) hlt01

private lemma topsisScore_neg_one_witness :
    let M : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![2, 2]]
    StronglyDominates (M 0) (M 1) ∧
      topsisScore M (fun _ ↦ -1) 0 = 0 ∧
      topsisScore M (fun _ ↦ -1) 1 = 1 := by
  let M : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![2, 2]]
  have hcol : ∀ i, topsisColNorm M i = √5 := by
    rw [Fin.forall_fin_two]; constructor <;>
      · rw [topsisColNorm_apply, Fin.sum_univ_two]
        change √((1 : ℝ) ^ 2 + 2 ^ 2) = √5; norm_num
  have h5 : (0 : ℝ) < √5 := by positivity
  have hw_ne : ∃ a₁ a₂, topsisWeighted M (fun _ ↦ -1) a₁ ≠ topsisWeighted M (fun _ ↦ -1) a₂ := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    rw [topsisWeighted_apply, topsisWeighted_apply, topsisNorm_apply, topsisNorm_apply,
      hcol 0] at h0
    change (1 : ℝ) / √5 * (-1) = 2 / √5 * (-1) at h0
    have h12 : (1 : ℝ) = 2 := by
      have := congr_arg (fun t ↦ -t * √5) h0; field_simp at this; linarith
    norm_num at h12
  have hden : ∀ a, 0 < topsisDistNeg M (fun _ ↦ -1) a + topsisDistPos M (fun _ ↦ -1) a :=
    topsisDistNeg_add_topsisDistPos_pos_of_weighted_ne hw_ne
  have hV1 : topsisWeighted M (fun _ ↦ -1) 1 = topsisIdealPos M (fun _ ↦ -1) := by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
      · rw [eq_comm, topsisIdealPos_eq_iff]; refine ⟨?_, 1, rfl⟩
        rw [Fin.forall_fin_two]; refine ⟨?_, le_rfl⟩
        rw [topsisWeighted_apply, topsisWeighted_apply, topsisNorm_apply, topsisNorm_apply, hcol]
        have hle : (1 : ℝ) / √5 ≤ 2 / √5 := div_le_div_of_nonneg_right (by norm_num) h5.le
        dsimp [M]; linarith
  have hV0 : topsisWeighted M (fun _ ↦ -1) 0 = topsisIdealNeg M (fun _ ↦ -1) := by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
      · rw [eq_comm, topsisIdealNeg_eq_iff]; refine ⟨?_, 0, rfl⟩
        rw [Fin.forall_fin_two]; refine ⟨le_rfl, ?_⟩
        rw [topsisWeighted_apply, topsisWeighted_apply, topsisNorm_apply, topsisNorm_apply, hcol]
        have hle : (1 : ℝ) / √5 ≤ 2 / √5 := div_le_div_of_nonneg_right (by norm_num) h5.le
        dsimp [M]; linarith
  refine ⟨?_, (topsisScore_eq_zero_iff (hden 0)).mpr hV0,
    (topsisScore_eq_one_iff (hden 1)).mpr hV1⟩
  rw [stronglyDominates_fin_two]; exact ⟨by norm_num [M], by norm_num [M]⟩

/-- Sharpness counterexample with nonzero negative weights `w = fun _ ↦ -1`: on `M = ![![1, 1],
![2, 2]]`, alternative `0` strongly dominates `1`, yet `topsisScore M w 0 = 0 < 1 =
topsisScore M w 1`, strictly inverting the Pareto order. -/
theorem exists_neg_weight_topsisScore_strict_inversion :
    ∃ (M : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      (∀ a i, 0 < M a i) ∧ (∀ i, w i ≠ 0) ∧
      StronglyDominates (M 0) (M 1) ∧
      topsisScore M w 0 = 0 ∧ topsisScore M w 1 = 1 ∧
      IsMaxOn (topsisScore M w) Set.univ 1 ∧
      ¬ IsWeaklyEfficient Set.univ M 1 := by
  let M : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![2, 2]]
  obtain ⟨hdom, hs0, hs1⟩ := topsisScore_neg_one_witness
  refine ⟨M, fun _ ↦ -1, ?_, fun _ ↦ by norm_num, hdom, hs0, hs1, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨Fin.forall_fin_two.mpr ⟨by norm_num [M], by norm_num [M]⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num [M], by norm_num [M]⟩⟩
  · intro a _; rw [hs1]; exact topsisScore_le_one M (fun _ ↦ -1) a
  · intro hw_eff; exact hw_eff.not_stronglyDominates (Set.mem_univ 0) hdom

/-- Sharpness of `0 < c` in `topsisScore_const_weight_pos`: negative uniform weight `c = -1` alters
`topsisScore`. -/
theorem exists_neg_const_weight_topsisScore_ne :
    ∃ (M : Fin 2 → Fin 2 → ℝ) (a : Fin 2),
      topsisScore M (fun _ ↦ (-1 : ℝ)) a ≠ topsisScore M (fun _ ↦ (1 : ℝ)) a := by
  let M : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![2, 2]]
  obtain ⟨hdom, hs0, _⟩ := topsisScore_neg_one_witness
  have hpos_score : topsisScore M (fun _ ↦ 1) 1 < topsisScore M (fun _ ↦ 1) 0 :=
    topsisScore_lt_of_lt (fun _ ↦ zero_lt_one) hdom.lt
  refine ⟨M, 0, ?_⟩
  rw [hs0]; exact ((topsisScore_nonneg M (fun _ ↦ 1) 1).trans_lt hpos_score).ne

/-- Sharpness of `∀ i, 0 < s i` in `topsisScore_scale_pos`: scaling criteria by `s = fun _ ↦ -1`
inverts TOPSIS scores. -/
theorem exists_neg_scale_topsisScore_ne :
    ∃ (M : Fin 2 → Fin 2 → ℝ) (w s : Fin 2 → ℝ) (a : Fin 2),
      (∀ i, s i ≠ 0) ∧ (∀ i, 0 < w i) ∧
      topsisScore (fun b j ↦ s j * M b j) w a ≠ topsisScore M w a := by
  obtain ⟨M, a, hne⟩ := exists_neg_const_weight_topsisScore_ne
  refine ⟨M, fun _ ↦ 1, fun _ ↦ -1, a, fun _ ↦ by norm_num, fun _ ↦ zero_lt_one, ?_⟩
  have heq : topsisScore (fun b j ↦ (-1 : ℝ) * M b j) (fun _ ↦ 1) a =
      topsisScore M (fun _ ↦ -1) a := by
    have hV : topsisWeighted (fun b j ↦ (-1 : ℝ) * M b j) (fun _ ↦ 1) =
        topsisWeighted M (fun _ ↦ -1) := by
      ext b i
      rw [topsisWeighted_apply, topsisWeighted_apply, topsisNorm_apply, topsisNorm_apply,
        topsisColNorm_scale]
      have habs : |(-1 : ℝ)| = 1 := by norm_num
      rw [habs]; ring
    have hP : topsisIdealPos (fun b j ↦ (-1 : ℝ) * M b j) (fun _ ↦ 1) =
        topsisIdealPos M (fun _ ↦ -1) := by ext i; simp only [topsisIdealPos_apply, hV]
    have hN : topsisIdealNeg (fun b j ↦ (-1 : ℝ) * M b j) (fun _ ↦ 1) =
        topsisIdealNeg M (fun _ ↦ -1) := by ext i; simp only [topsisIdealNeg_apply, hV]
    simp only [topsisScore_apply, topsisDistPos_apply, topsisDistNeg_apply, hV, hP, hN]
  rw [heq]; exact hne

end Witnesses

end Multiobjective
