module

public import PaperLib.Analysis.Semigroups.KatoHyperbolic.ResolventIso
public import PaperLib.Analysis.Semigroups.KatoHyperbolic.VolterraSeries

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Uniform-Mesh Step Evolution Approximations and Cauchy Estimates

Piecewise-constant uniform-mesh step evolution families for Kato's hyperbolic nonautonomous linear
evolution construction on a real Hilbert space `H` with constant generator domain `GraphSpace (A 0)`
over `[0, T]`, proved under standard Lean axioms: uniform `(n + 1)`-subinterval mesh points
`meshPt`, cell-overlap durations `cellOverlap`, and cell indices `cellIdx`; step evolution
operators `stepEvolution` on `H` and their graph-space lifts `stepGraphEvolution` on
`GraphSpace (A 0)` with diagonal, cocycle, single-cell, strong continuity, Kato stability, and
intertwining properties; conjugated perturbed chains `stepConj`, uniform `GraphSpace (A 0)` norm
bounds, and the discrete Volterra identity; and the piecewise backward integral identity and
uniform mean-value Cauchy difference estimate.

## Main declarations

* `PaperLib.LinearEvolution.meshPt`, `PaperLib.LinearEvolution.cellOverlap`,
  `PaperLib.LinearEvolution.cellIdx`.
* `PaperLib.LinearEvolution.stepCellOp`, `PaperLib.LinearEvolution.stepEvolution`,
  `PaperLib.LinearEvolution.stepGraphCellOp`, `PaperLib.LinearEvolution.stepGraphEvolution`,
  `PaperLib.LinearEvolution.stepEvolution_self`, `PaperLib.LinearEvolution.stepEvolution_comp`,
  `PaperLib.LinearEvolution.stepEvolution_continuousOn`,
  `PaperLib.LinearEvolution.norm_stepEvolution_le`,
  `PaperLib.LinearEvolution.graphInclL_stepGraphEvolution`,
  `PaperLib.LinearEvolution.stepGraphEvolution_continuous`.
* `PaperLib.LinearEvolution.stepPerturbOp`, `PaperLib.LinearEvolution.stepConj`,
  `PaperLib.LinearEvolution.stepConj_eq_conj_stepGraphEvolution`,
  `PaperLib.LinearEvolution.norm_stepConj_le`,
  `PaperLib.LinearEvolution.norm_stepGraphEvolution_le`,
  `PaperLib.LinearEvolution.stepConj_discrete_volterra`.
* `PaperLib.LinearEvolution.stepEvolution_backward_integral`,
  `PaperLib.LinearEvolution.norm_stepEvolution_sub_le`.

## References

* Roberto de A. Capistrano-Filho, Boumediène Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo
  Muñoz, *On the boundary stabilization of the KdV-KdV system with time-dependent delay*,
  arXiv:2305.15532 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open TauCeti.Semigroups MeasureTheory Filter Set TopologicalSpace LinearEvolution
open scoped Topology

namespace PaperLib.LinearEvolution

universe u

/-! ### 1. Uniform Mesh and Cell-Overlap Durations -/

section UniformMesh

/-- Uniform mesh point `j * T / (n + 1)` on `[0, T]` with `n + 1` subintervals. -/
def meshPt (T : ℝ) (n j : ℕ) : ℝ := (j : ℝ) * (T / ((n : ℝ) + 1))

/-- Unfolding equality for `meshPt`. -/
theorem meshPt_def (T : ℝ) (n j : ℕ) : meshPt T n j = (j : ℝ) * (T / ((n : ℝ) + 1)) := by rfl

/-- The `0`-th mesh point is `0`. -/
@[simp] theorem meshPt_zero (T : ℝ) (n : ℕ) : meshPt T n 0 = 0 := by simp [meshPt]

/-- The `(n + 1)`-st mesh point equals `T`. -/
@[simp] theorem meshPt_last (T : ℝ) (n : ℕ) : meshPt T n (n + 1) = T := by
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [meshPt, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel₀ T hpos

/-- For `T ≥ 0`, `meshPt T n` is monotone in the grid index. -/
theorem meshPt_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    meshPt T n i ≤ meshPt T n j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hT (by positivity))

/-- For `T ≥ 0` and `j ≤ n + 1`, `meshPt T n j ∈ [0, T]`. -/
theorem meshPt_mem_Icc {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {j : ℕ} (hj : j ≤ n + 1) :
    meshPt T n j ∈ Icc (0 : ℝ) T :=
  ⟨(meshPt_zero T n).symm.trans_le (meshPt_mono hT n (Nat.zero_le j)),
   (meshPt_mono hT n hj).trans_eq (meshPt_last T n)⟩

/-- Consecutive mesh points differ by the step size `T / (n + 1)`. -/
theorem meshPt_succ_sub (T : ℝ) (n j : ℕ) :
    meshPt T n (j + 1) - meshPt T n j = T / ((n : ℝ) + 1) := by
  simp only [meshPt, Nat.cast_add, Nat.cast_one]; ring

/-- Length of the overlap of `[s, t]` with the `j`-th mesh cell `[meshPt T n j, meshPt T n (j+1)]`.
-/
def cellOverlap (T : ℝ) (n j : ℕ) (t s : ℝ) : ℝ :=
  max 0 (min t (meshPt T n (j + 1)) - max s (meshPt T n j))

/-- Unfolding equality for `cellOverlap`. -/
theorem cellOverlap_def (T : ℝ) (n j : ℕ) (t s : ℝ) :
    cellOverlap T n j t s = max 0 (min t (meshPt T n (j + 1)) - max s (meshPt T n j)) := by rfl

/-- Cell overlaps are nonnegative. -/
theorem cellOverlap_nonneg (T : ℝ) (n j : ℕ) (t s : ℝ) : 0 ≤ cellOverlap T n j t s :=
  le_max_left _ _

/-- On the diagonal `t = s`, every cell overlap vanishes. -/
@[simp] theorem cellOverlap_self (T : ℝ) (n j : ℕ) (t : ℝ) : cellOverlap T n j t t = 0 := by
  simp only [cellOverlap, max_eq_left_iff, sub_nonpos]
  exact (min_le_left _ _).trans (le_max_left _ _)

/-- If `t ≤ meshPt T n j`, then `cellOverlap T n j t s = 0`. -/
theorem cellOverlap_eq_zero_of_le_left {T : ℝ} {n j : ℕ} {t s : ℝ}
    (h : t ≤ meshPt T n j) : cellOverlap T n j t s = 0 := by
  simp only [cellOverlap, max_eq_left_iff, sub_nonpos]
  exact ((min_le_left _ _).trans h).trans (le_max_right _ _)

/-- If `meshPt T n (j + 1) ≤ s`, then `cellOverlap T n j t s = 0`. -/
theorem cellOverlap_eq_zero_of_right_le {T : ℝ} {n j : ℕ} {t s : ℝ}
    (h : meshPt T n (j + 1) ≤ s) : cellOverlap T n j t s = 0 := by
  simp only [cellOverlap, max_eq_left_iff, sub_nonpos]
  exact ((min_le_right _ _).trans h).trans (le_max_left _ _)

/-- If `[s, t]` is contained in cell `j`, then `cellOverlap T n j t s = t - s`. -/
theorem cellOverlap_eq_sub {T : ℝ} {n j : ℕ} {t s : ℝ}
    (hs : meshPt T n j ≤ s) (hst : s ≤ t) (ht : t ≤ meshPt T n (j + 1)) :
    cellOverlap T n j t s = t - s := by
  simp only [cellOverlap, min_eq_left ht, max_eq_left hs, max_eq_right (sub_nonneg.mpr hst)]

/-- Additivity of cell overlap across an intermediate point `s ≤ r ≤ t`. -/
theorem cellOverlap_add {T : ℝ} {n j : ℕ} {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) :
    cellOverlap T n j t s = cellOverlap T n j t r + cellOverlap T n j r s := by
  set a := meshPt T n j; set b := meshPt T n (j + 1)
  change max 0 (min t b - max s a) = max 0 (min t b - max r a) + max 0 (min r b - max s a)
  by_cases hab : a ≤ b
  · by_cases hra : r ≤ a
    · have hsa : s ≤ a := hsr.trans hra
      have hrb : min r b ≤ a := (min_le_left _ _).trans hra
      rw [max_eq_right hra, max_eq_right hsa, max_eq_left (sub_nonpos.mpr hrb), add_zero]
    · push Not at hra
      by_cases hbr : b ≤ r
      · have hbt : b ≤ t := hbr.trans hrt
        have htb : b ≤ max r a := hbr.trans (le_max_left _ _)
        rw [min_eq_right hbr, min_eq_right hbt, max_eq_left (sub_nonpos.mpr htb), zero_add]
      · push Not at hbr
        rw [max_eq_left hra.le, min_eq_left hbr.le]
        have h1 : r ≤ min t b := le_min hrt hbr.le
        have h2 : max s a ≤ r := max_le hsr hra.le
        rw [max_eq_right (sub_nonneg.mpr h1), max_eq_right (sub_nonneg.mpr h2),
          max_eq_right (sub_nonneg.mpr (h2.trans h1))]
        ring
  · push Not at hab
    have h0 : ∀ u v : ℝ, max 0 (min u b - max v a) = 0 := fun u v ↦
      max_eq_left (sub_nonpos.mpr (((min_le_right _ _).trans hab.le).trans (le_max_right _ _)))
    rw [h0, h0, h0, add_zero]

private lemma sum_range_cellOverlap {T : ℝ} (hT : 0 ≤ T) (n m : ℕ) {s t : ℝ} (hs : 0 ≤ s) :
    ∑ j ∈ Finset.range m, cellOverlap T n j t s = max 0 (min t (meshPt T n m) - s) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, meshPt_zero]
    exact (max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans hs))).symm
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hmono : meshPt T n m ≤ meshPt T n (m + 1) := meshPt_mono hT n (Nat.le_succ m)
    by_cases htm : t ≤ meshPt T n m
    · rw [cellOverlap_eq_zero_of_le_left htm, add_zero, min_eq_left htm,
        min_eq_left (htm.trans hmono)]
    · push Not at htm
      by_cases hms : meshPt T n m ≤ s
      · rw [max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans hms)), zero_add,
          cellOverlap_def, max_eq_left hms]
      · push Not at hms
        rw [min_eq_right htm.le, cellOverlap_def, max_eq_right hms.le]
        have h2 : meshPt T n m ≤ min t (meshPt T n (m + 1)) := le_min htm.le hmono
        rw [max_eq_right (sub_nonneg.mpr hms.le), max_eq_right (sub_nonneg.mpr h2),
          max_eq_right (sub_nonneg.mpr (hms.le.trans h2))]
        ring

/-- For `0 ≤ s ≤ t ≤ T`, the cell overlaps across all `n + 1` cells sum to `t - s`. -/
theorem sum_cellOverlap {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∑ j ∈ Finset.range (n + 1), cellOverlap T n j t s = t - s := by
  rw [sum_range_cellOverlap hT n (n + 1) hs, meshPt_last, min_eq_left ht,
    max_eq_right (sub_nonneg.mpr hst)]

/-- Joint continuity of `(t, s) ↦ cellOverlap T n j t s` on `ℝ × ℝ`. -/
theorem continuous_cellOverlap (T : ℝ) (n j : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ cellOverlap T n j p.1 p.2) := by
  unfold cellOverlap; fun_prop

/-- Clamped cell index `min ⌊r / (T / (n + 1))⌋₊ n` locating `r ∈ [0, T]` in cell `0, …, n`. -/
def cellIdx (T : ℝ) (n : ℕ) (r : ℝ) : ℕ := min (Nat.floor (r / (T / ((n : ℝ) + 1)))) n

/-- Unfolding equality for `cellIdx`. -/
theorem cellIdx_def (T : ℝ) (n : ℕ) (r : ℝ) :
    cellIdx T n r = min (Nat.floor (r / (T / ((n : ℝ) + 1)))) n := by rfl

/-- The cell index is always at most `n`. -/
theorem cellIdx_le (T : ℝ) (n : ℕ) (r : ℝ) : cellIdx T n r ≤ n := min_le_right _ _

/-- For `T > 0` and `r ≥ 0`, the left endpoint of cell `cellIdx T n r` is at most `r`. -/
theorem meshPt_cellIdx_le {T : ℝ} (hT : 0 < T) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    meshPt T n (cellIdx T n r) ≤ r := by
  set h : ℝ := T / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hT (by positivity)
  have hle : (cellIdx T n r : ℝ) ≤ r / h :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (div_nonneg hr hh.le))
  simpa only [meshPt, h, div_mul_cancel₀ r hh.ne'] using mul_le_mul_of_nonneg_right hle hh.le

/-- For `T > 0` and `r ≤ T`, the right endpoint of cell `cellIdx T n r` is at least `r`. -/
theorem le_meshPt_cellIdx_succ {T : ℝ} (hT : 0 < T) (n : ℕ) {r : ℝ} (hr : r ≤ T) :
    r ≤ meshPt T n (cellIdx T n r + 1) := by
  set h : ℝ := T / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hT (by positivity)
  by_cases hfl : Nat.floor (r / h) ≤ n
  · have hidx : cellIdx T n r = Nat.floor (r / h) := min_eq_left hfl
    have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (r / h)) hh
    rw [div_mul_cancel₀ r hh.ne'] at hmul
    simpa only [meshPt, h, hidx, Nat.cast_add, Nat.cast_one] using hmul.le
  · push Not at hfl
    rw [show cellIdx T n r = n from min_eq_right hfl.le, meshPt_last]
    exact hr

/-- For `T > 0`, `cellIdx T n` is monotone in `r`. -/
theorem cellIdx_mono {T : ℝ} (hT : 0 < T) (n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    cellIdx T n s ≤ cellIdx T n t :=
  min_le_min_right n <|
    Nat.floor_mono (div_le_div_of_nonneg_right hst (div_pos hT (by positivity)).le)

/-- For `T > 0` and `r ∈ [0, T]`, `r` lies within `T / (n + 1)` of its left mesh point. -/
theorem abs_sub_meshPt_cellIdx_le {T : ℝ} (hT : 0 < T) (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    |r - meshPt T n (cellIdx T n r)| ≤ T / ((n : ℝ) + 1) := by
  have h1 := meshPt_cellIdx_le hT n hr.1; have h2 := le_meshPt_cellIdx_succ hT n hr.2
  rw [abs_of_nonneg (sub_nonneg.mpr h1), ← meshPt_succ_sub T n (cellIdx T n r)]; linarith

/-- For `T > 0` and `r ∈ [0, T]`, `r` lies within `T / (n + 1)` of its right mesh point. -/
theorem abs_meshPt_cellIdx_succ_sub_le {T : ℝ} (hT : 0 < T) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) T) :
    |meshPt T n (cellIdx T n r + 1) - r| ≤ T / ((n : ℝ) + 1) := by
  have h1 := meshPt_cellIdx_le hT n hr.1; have h2 := le_meshPt_cellIdx_succ hT n hr.2
  rw [abs_of_nonneg (sub_nonneg.mpr h2), ← meshPt_succ_sub T n (cellIdx T n r)]; linarith

/-- If `r ∈ [meshPt T n j, meshPt T n (j + 1))` with `j ≤ n`, then `cellIdx T n r = j`. -/
theorem cellIdx_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) (n : ℕ) {j : ℕ} (hj : j ≤ n) {r : ℝ}
    (hl : meshPt T n j ≤ r) (hr : r < meshPt T n (j + 1)) : cellIdx T n r = j := by
  set h : ℝ := T / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hT (by positivity)
  have h1 : (j : ℝ) ≤ r / h := (le_div_iff₀ hh).mpr hl
  have h2 : r / h < (j : ℝ) + 1 := (div_lt_iff₀ hh).mpr (by
    simpa only [meshPt, h, Nat.cast_add, Nat.cast_one] using hr)
  have hfl : Nat.floor (r / h) = j := (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h1)).mpr ⟨h1, h2⟩
  rw [cellIdx, hfl, min_eq_left hj]

private lemma lt_meshPt_cellIdx_succ_of_lt {T : ℝ} (hT : 0 < T) (n : ℕ) {r : ℝ} (hr : r < T) :
    r < meshPt T n (cellIdx T n r + 1) := by
  set h : ℝ := T / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hT (by positivity)
  have hdiv : r / h < (n : ℝ) + 1 := (div_lt_iff₀ hh).mpr <| by
    have : ((n : ℝ) + 1) * h = T := mul_div_cancel₀ T (by positivity)
    linarith
  have hfl_le : Nat.floor (r / h) ≤ n := by
    by_cases hr0 : 0 ≤ r
    · exact Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg hr0 hh.le)).mpr (by exact_mod_cast hdiv))
    · push Not at hr0
      rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr0.le hh.le)]; exact Nat.zero_le n
  have hidx : cellIdx T n r = Nat.floor (r / h) := min_eq_left hfl_le
  have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (r / h)) hh
  rw [div_mul_cancel₀ r hh.ne'] at hmul
  simpa only [meshPt, h, hidx, Nat.cast_add, Nat.cast_one] using hmul

end UniformMesh

/-! ### 2. Step Evolution Family on `H` and `GraphSpace (A 0)` -/

section StepEvolutionH

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma unperturbedChain_eq_id {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E →L[ℝ] E) {a b : ℕ} (h : ∀ j, a ≤ j → j ≤ b → F j = ContinuousLinearMap.id ℝ E) :
    unperturbedChain F a b = ContinuousLinearMap.id ℝ E := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => rw [unperturbedChain_self]; exact h a le_rfl le_rfl
    | succ k hak ih =>
      rw [unperturbedChain_succ F hak, h (k + 1) (Nat.le_succ_of_le hak) le_rfl,
        ih (fun j h1 h2 ↦ h j h1 (Nat.le_succ_of_le h2)), ContinuousLinearMap.id_comp]
  · exact unperturbedChain_of_lt F (not_le.mp hab)

private lemma unperturbedChain_congr {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℕ → E →L[ℝ] E} {a b : ℕ} (h : ∀ j, a ≤ j → j ≤ b → F j = G j) :
    unperturbedChain F a b = unperturbedChain G a b := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => rw [unperturbedChain_self, unperturbedChain_self]; exact h a le_rfl le_rfl
    | succ k hak ih =>
      rw [unperturbedChain_succ F hak, unperturbedChain_succ G hak,
        h (k + 1) (Nat.le_succ_of_le hak) le_rfl,
        ih (fun j h1 h2 ↦ h j h1 (Nat.le_succ_of_le h2))]
  · rw [unperturbedChain_of_lt F (not_le.mp hab), unperturbedChain_of_lt G (not_le.mp hab)]

private lemma perturbedChain_congr {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G D : ℕ → E →L[ℝ] E} {a b : ℕ} (h : ∀ j, a ≤ j → j ≤ b → F j = G j) :
    perturbedChain F D a b = perturbedChain G D a b := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => rw [perturbedChain_self, perturbedChain_self]; exact h a le_rfl le_rfl
    | succ k hak ih =>
      rw [perturbedChain_succ F D hak, perturbedChain_succ G D hak,
        h (k + 1) (Nat.le_succ_of_le hak) le_rfl,
        ih (fun j h1 h2 ↦ h j h1 (Nat.le_succ_of_le h2))]
  · rw [perturbedChain_of_lt F D (not_le.mp hab), perturbedChain_of_lt G D (not_le.mp hab)]

/-- Single-cell semigroup operator `S(meshPt T n j)(cellOverlap T n j t s)` on `H` for `j ≤ n`,
and `id` for `j > n`. -/
def stepCellOp {T : ℝ} (hT : 0 ≤ T) (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H)
    (n : ℕ) (t s : ℝ) (j : ℕ) : H →L[ℝ] H :=
  if hj : j ≤ n then
    (S (meshPt T n j) (meshPt_mem_Icc hT n (Nat.le_succ_of_le hj))).realOperator
      (cellOverlap T n j t s)
  else ContinuousLinearMap.id ℝ H

/-- Unfolding equality for `stepCellOp` when `j ≤ n`. -/
theorem stepCellOp_of_le {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) (t s : ℝ) {j : ℕ}
    (hj : j ≤ n) :
    stepCellOp hT S n t s j =
      (S (meshPt T n j) (meshPt_mem_Icc hT n (Nat.le_succ_of_le hj))).realOperator
        (cellOverlap T n j t s) := by
  simp [stepCellOp, hj]

/-- Piecewise-constant uniform-mesh step evolution operator `U_n(t, s)` on `H`. -/
def stepEvolution {T : ℝ} (hT : 0 ≤ T) (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H)
    (n : ℕ) (t s : ℝ) : H →L[ℝ] H :=
  unperturbedChain (stepCellOp hT S n t s) 0 n

/-- Unfolding equality for `stepEvolution`. -/
theorem stepEvolution_def {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) (t s : ℝ) :
    stepEvolution hT S n t s = unperturbedChain (stepCellOp hT S n t s) 0 n := by rfl

private lemma stepCellOp_eq_id_of_overlap_zero {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) {t s : ℝ} {j : ℕ}
    (h : cellOverlap T n j t s = 0) : stepCellOp hT S n t s j = ContinuousLinearMap.id ℝ H := by
  by_cases hj : j ≤ n
  · rw [stepCellOp_of_le hT S n t s hj, h]
    exact ContinuousLinearMap.ext fun x ↦ (S _ _).realOperator_zero_apply x
  · simp [stepCellOp, hj]

private lemma stepCellOp_comp_of_le {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) {r s t : ℝ}
    (hsr : r ≤ s) (hst : s ≤ t) (j : ℕ) :
    (stepCellOp hT S n t s j).comp (stepCellOp hT S n s r j) = stepCellOp hT S n t r j := by
  by_cases hj : j ≤ n
  · rw [stepCellOp_of_le hT S n t s hj, stepCellOp_of_le hT S n s r hj,
      stepCellOp_of_le hT S n t r hj]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← (S _ _).realOperator_add_apply _ _
      (cellOverlap_nonneg _ _ _ _ _) (cellOverlap_nonneg _ _ _ _ _), ← cellOverlap_add hsr hst]
  · simp [stepCellOp, hj]

/-- On the diagonal `t = s`, `stepEvolution` is the identity operator. -/
@[simp] theorem stepEvolution_self {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) (t : ℝ) :
    stepEvolution hT S n t t = ContinuousLinearMap.id ℝ H :=
  unperturbedChain_eq_id _ fun j _ _ ↦
    stepCellOp_eq_id_of_overlap_zero hT S n (cellOverlap_self T n j t)

private lemma unperturbedChain_stepCellOp_comp {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) {r s t : ℝ}
    (hsr : r ≤ s) (hst : s ≤ t) (k : ℕ) :
    (unperturbedChain (stepCellOp hT S n t s) 0 k).comp
        (unperturbedChain (stepCellOp hT S n s r) 0 k) =
      unperturbedChain (stepCellOp hT S n t r) 0 k := by
  induction k with
  | zero =>
    rw [unperturbedChain_self, unperturbedChain_self, unperturbedChain_self]
    exact stepCellOp_comp_of_le hT S n hsr hst 0
  | succ k ih =>
    rw [unperturbedChain_succ _ (Nat.zero_le k), unperturbedChain_succ _ (Nat.zero_le k),
      unperturbedChain_succ _ (Nat.zero_le k)]
    by_cases hs : s ≤ meshPt T n (k + 1)
    · have hsr_id : stepCellOp hT S n s r (k + 1) = ContinuousLinearMap.id ℝ H :=
        stepCellOp_eq_id_of_overlap_zero hT S n (cellOverlap_eq_zero_of_le_left hs)
      have htr_eq : stepCellOp hT S n t s (k + 1) = stepCellOp hT S n t r (k + 1) := by
        rw [← stepCellOp_comp_of_le hT S n hsr hst (k + 1), hsr_id, ContinuousLinearMap.comp_id]
      rw [hsr_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc, ih, htr_eq]
    · push Not at hs
      have hts_id : unperturbedChain (stepCellOp hT S n t s) 0 k = ContinuousLinearMap.id ℝ H :=
        unperturbedChain_eq_id _ fun j _ hjk ↦ stepCellOp_eq_id_of_overlap_zero hT S n <|
          cellOverlap_eq_zero_of_right_le ((meshPt_mono hT n (Nat.succ_le_succ hjk)).trans hs.le)
      have htr_chain : unperturbedChain (stepCellOp hT S n s r) 0 k =
          unperturbedChain (stepCellOp hT S n t r) 0 k :=
        unperturbedChain_congr fun j _ hjk ↦ by
          have hid : stepCellOp hT S n t s j = ContinuousLinearMap.id ℝ H :=
            stepCellOp_eq_id_of_overlap_zero hT S n <|
              cellOverlap_eq_zero_of_right_le
                ((meshPt_mono hT n (Nat.succ_le_succ hjk)).trans hs.le)
          rw [← stepCellOp_comp_of_le hT S n hsr hst j, hid, ContinuousLinearMap.id_comp]
      rw [hts_id, ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc,
        stepCellOp_comp_of_le hT S n hsr hst (k + 1), htr_chain]

/-- Cocycle identity `U_n(t, s) ∘ U_n(s, r) = U_n(t, r)` for `r ≤ s ≤ t`. -/
theorem stepEvolution_comp {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ)
    {r s t : ℝ} (hsr : r ≤ s) (hst : s ≤ t) :
    (stepEvolution hT S n t s).comp (stepEvolution hT S n s r) = stepEvolution hT S n t r :=
  unperturbedChain_stepCellOp_comp hT S n hsr hst n

private lemma stepEvolution_eq_unperturbedChain_of_bounds {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ)
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) {s t : ℝ}
    (hs : meshPt T n a ≤ s) (ht : t ≤ meshPt T n (b + 1)) :
    stepEvolution hT S n t s = unperturbedChain (stepCellOp hT S n t s) a b := by
  have htrimL : unperturbedChain (stepCellOp hT S n t s) 0 n =
      unperturbedChain (stepCellOp hT S n t s) a n := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rfl
    · have h0 : unperturbedChain (stepCellOp hT S n t s) 0 (a - 1) = ContinuousLinearMap.id ℝ H :=
        unperturbedChain_eq_id _ fun j _ hja ↦ stepCellOp_eq_id_of_overlap_zero hT S n <|
          cellOverlap_eq_zero_of_right_le ((meshPt_mono hT n (by omega)).trans hs)
      rw [← unperturbedChain_comp (stepCellOp hT S n t s) (Nat.zero_le (a - 1)) (by omega),
        show a - 1 + 1 = a by omega, h0, ContinuousLinearMap.comp_id]
  have htrimR : unperturbedChain (stepCellOp hT S n t s) a n =
      unperturbedChain (stepCellOp hT S n t s) a b := by
    rcases eq_or_lt_of_le hbn with rfl | hlt
    · rfl
    · have h0 : unperturbedChain (stepCellOp hT S n t s) (b + 1) n = ContinuousLinearMap.id ℝ H :=
        unperturbedChain_eq_id _ fun j hjb _ ↦ stepCellOp_eq_id_of_overlap_zero hT S n <|
          cellOverlap_eq_zero_of_le_left (ht.trans (meshPt_mono hT n hjb))
      rw [← unperturbedChain_comp (stepCellOp hT S n t s) hab hlt, h0, ContinuousLinearMap.id_comp]
  rw [stepEvolution, htrimL, htrimR]

/-- Within a single mesh cell `[meshPt T n j, meshPt T n (j + 1)]`, `stepEvolution` reduces to the
frozen semigroup operator `(S (meshPt T n j) _).realOperator (t - s)`. -/
theorem stepEvolution_eq_realOperator_of_cell {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) {j : ℕ} (hj : j ≤ n)
    {s t : ℝ} (hs : meshPt T n j ≤ s) (hst : s ≤ t) (ht : t ≤ meshPt T n (j + 1)) :
    stepEvolution hT S n t s =
      (S (meshPt T n j) (meshPt_mem_Icc hT n (Nat.le_succ_of_le hj))).realOperator (t - s) := by
  rw [stepEvolution_eq_unperturbedChain_of_bounds hT S n le_rfl hj hs ht, unperturbedChain_self,
    stepCellOp_of_le hT S n t s hj, cellOverlap_eq_sub hs hst ht]

/-- Joint strong continuity of `(t, s) ↦ stepEvolution hT S n t s x` on all of `ℝ × ℝ`. -/
theorem stepEvolution_continuous [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) (x : H) :
    Continuous (fun p : ℝ × ℝ ↦ stepEvolution hT S n p.1 p.2 x) := by
  have haux : ∀ k : ℕ, Continuous (fun p : ℝ × ℝ ↦
      unperturbedChain (stepCellOp hT S n p.1 p.2) 0 k x) := fun k ↦ by
    induction k with
    | zero =>
      simp only [unperturbedChain_self, stepCellOp_of_le hT S n _ _ (Nat.zero_le n)]
      exact ((S (meshPt T n 0) _).continuous_realOperator_apply x).comp
        (continuous_cellOverlap T n 0)
    | succ k ih =>
      simp_rw [unperturbedChain_succ _ (Nat.zero_le k), ContinuousLinearMap.comp_apply]
      by_cases hk : k + 1 ≤ n
      · simp_rw [stepCellOp_of_le hT S n _ _ hk]
        exact (S _ _).continuous_realOperator_uncurry.comp
          ((continuous_cellOverlap T n (k + 1)).prodMk ih)
      · simpa only [stepCellOp, hk, ↓reduceDIte, ContinuousLinearMap.id_apply] using ih
  exact haux n

/-- Joint strong continuity of `(t, s) ↦ stepEvolution hT S n t s x` on `evolutionSimplex T`. -/
theorem stepEvolution_continuousOn [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H) (n : ℕ) (x : H) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stepEvolution hT S n p.1 p.2 x) (evolutionSimplex T) :=
  (stepEvolution_continuous hT S n x).continuousOn

private def stepListLen {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (t s : ℝ) (a : ℕ) :
    (len : ℕ) → (a + len ≤ n) → List (Subtype (· ∈ Icc (0 : ℝ) T) × ℝ)
  | 0, h => [(⟨meshPt T n a, meshPt_mem_Icc hT n (j := a) (by omega)⟩, cellOverlap T n a t s)]
  | len + 1, h =>
    stepListLen hT n t s a len (by omega) ++
      [(⟨meshPt T n (a + len + 1), meshPt_mem_Icc hT n (j := a + len + 1) (by omega)⟩,
        cellOverlap T n (a + len + 1) t s)]

private lemma stepListLen_props {T : ℝ} (hT : 0 ≤ T)
    (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H)
    (n : ℕ) (t s : ℝ) (a : ℕ) :
    ∀ (len : ℕ) (h : a + len ≤ n),
      (∀ x : H, (stepListLen hT n t s a len h).foldl
        (fun u p ↦ (S p.1.val p.1.property).realOperator p.2 u) x =
          unperturbedChain (stepCellOp hT S n t s) a (a + len) x) ∧
      ((stepListLen hT n t s a len h).map Prod.snd).sum =
        ∑ k ∈ Finset.Icc a (a + len), cellOverlap T n k t s ∧
      (∀ p ∈ stepListLen hT n t s a len h, 0 ≤ p.2 ∧ (p.1 : ℝ) ≤ meshPt T n (a + len)) ∧
      ((stepListLen hT n t s a len h).map (fun p ↦ (p.1 : ℝ))).Pairwise (· ≤ ·)
  | 0, h => by
    refine ⟨fun x ↦ ?_, by simp [stepListLen], fun p hp ↦ ?_, by simp [stepListLen]⟩
    · simp only [stepListLen, List.foldl_cons, List.foldl_nil, add_zero, unperturbedChain_self]
      rw [stepCellOp_of_le hT S n t s (by omega)]
    · simp only [stepListLen, List.mem_singleton] at hp; subst hp
      exact ⟨cellOverlap_nonneg _ _ _ _ _, by simp⟩
  | len + 1, h => by
    obtain ⟨hfold, hsum, hmem, hpair⟩ := stepListLen_props hT S n t s a len (by omega)
    refine ⟨fun x ↦ ?_, ?_, fun p hp ↦ ?_, ?_⟩
    · simp only [stepListLen, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold x]
      rw [show a + (len + 1) = (a + len) + 1 by omega,
        unperturbedChain_succ _ (Nat.le_add_right a len), ContinuousLinearMap.comp_apply,
        stepCellOp_of_le hT S n t s (by omega)]
    · simp only [stepListLen, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, hsum]
      rw [show a + (len + 1) = (a + len) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : a ≤ (a + len) + 1)]
    · simp only [stepListLen, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ⟨(hmem p hp).1, (hmem p hp).2.trans (meshPt_mono hT n (by omega))⟩
      · exact ⟨cellOverlap_nonneg _ _ _ _ _, by simp only [add_assoc]; exact le_rfl⟩
    · simp only [stepListLen, List.map_append, List.map_cons, List.map_nil]
      refine List.pairwise_append.mpr ⟨hpair, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hmem p hp).2.trans (meshPt_mono hT n (by omega))

/-- Kato stability bound for any unperturbed sub-chain `i ≤ j ≤ n` of `stepCellOp`. -/
theorem norm_unperturbedChain_stepCellOp_le {T C m : ℝ} (hT : 0 ≤ T)
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hstable : IsKatoStableFamily T S C m) (n : ℕ) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (t s : ℝ) :
    ‖unperturbedChain (stepCellOp hT S n t s) i j‖ ≤
      C * Real.exp (m * ∑ k ∈ Finset.Icc i j, cellOverlap T n k t s) := by
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (Real.exp_nonneg _)) fun x ↦ ?_
  have hij_len : i + (j - i) ≤ n := by omega
  obtain ⟨hfold, hsum, hmem, hpair⟩ := stepListLen_props hT S n t s i (j - i) hij_len
  have hst := hstable.2 (stepListLen hT n t s i (j - i) hij_len) hpair.isChain
    (fun p hp ↦ (hmem p hp).1) x
  rwa [hfold x, hsum, Nat.add_sub_of_le hij] at hst

/-- Kato stability bound `‖stepEvolution hT S n t s‖ ≤ C exp(m (t - s))` for `0 ≤ s ≤ t ≤ T`. -/
theorem norm_stepEvolution_le {T C m : ℝ} (hT : 0 ≤ T)
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hstable : IsKatoStableFamily T S C m) (n : ℕ) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖stepEvolution hT S n t s‖ ≤ C * Real.exp (m * (t - s)) := by
  have h := norm_unperturbedChain_stepCellOp_le hT hstable n (Nat.zero_le n) le_rfl t s
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rwa [hIcc, sum_cellOverlap hT n hs hst ht] at h

end StepEvolutionH

section StepGraphEvolution

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuous_graphSemigroupOp_apply {A₀ : H →ₗ.[ℝ] H}
    {S : StronglyContinuousSemigroup H} (hA₀ : A₀.IsClosed)
    (hdom : S.generator.domain = A₀.domain) {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → GraphSpace A₀} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ graphSemigroupOp hA₀ hdom (f x) (g x)) := by
  let ω := S.existsGrowthBound.choose
  let hb := S.existsGrowthBound.choose_spec.choose_spec
  let Λ := graphResolventEquiv hA₀ rfl hdom hb (lt_add_one ω)
  have hrew : (fun x ↦ graphSemigroupOp hA₀ hdom (f x) (g x)) =
      fun x ↦ Λ.symm (S.realOperator (f x) (Λ (g x))) := by
    funext x; apply Λ.injective
    rw [graphResolventEquiv_comp_graphSemigroupOp, Λ.apply_symm_apply]
  rw [hrew]
  exact Λ.symm.continuous.comp
    (S.continuous_realOperator_uncurry.comp (hf.prodMk (Λ.continuous.comp hg)))

variable {T : ℝ} (hT : 0 ≤ T) {A : ℝ → H →ₗ.[ℝ] H}
  {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H} (hA₀ : (A 0).IsClosed)
  (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
  (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)

/-- Single-cell graph-space semigroup operator on `GraphSpace (A 0)` for `j ≤ n`, and `id` for
`j > n`. -/
def stepGraphCellOp (n : ℕ) (t s : ℝ) (j : ℕ) : GraphSpace (A 0) →L[ℝ] GraphSpace (A 0) :=
  if hj : j ≤ n then
    let ht := meshPt_mem_Icc hT n (Nat.le_succ_of_le hj)
    graphSemigroupOp hA₀ (hgen (meshPt T n j) ht ▸ hdom (meshPt T n j) ht) (cellOverlap T n j t s)
  else ContinuousLinearMap.id ℝ (GraphSpace (A 0))

/-- Unfolding equality for `stepGraphCellOp` when `j ≤ n`. -/
theorem stepGraphCellOp_of_le (n : ℕ) (t s : ℝ) {j : ℕ} (hj : j ≤ n) :
    stepGraphCellOp hT hA₀ hgen hdom n t s j =
      graphSemigroupOp hA₀
        (hgen (meshPt T n j) (meshPt_mem_Icc hT n (Nat.le_succ_of_le hj)) ▸
          hdom (meshPt T n j) (meshPt_mem_Icc hT n (Nat.le_succ_of_le hj)))
        (cellOverlap T n j t s) := by
  simp [stepGraphCellOp, hj]

/-- Graph-space lift `U_{n, Z}(t, s)` of `stepEvolution` on `GraphSpace (A 0)`. -/
def stepGraphEvolution (n : ℕ) (t s : ℝ) : GraphSpace (A 0) →L[ℝ] GraphSpace (A 0) :=
  unperturbedChain (stepGraphCellOp hT hA₀ hgen hdom n t s) 0 n

/-- Unfolding equality for `stepGraphEvolution`. -/
theorem stepGraphEvolution_def (n : ℕ) (t s : ℝ) :
    stepGraphEvolution hT hA₀ hgen hdom n t s =
      unperturbedChain (stepGraphCellOp hT hA₀ hgen hdom n t s) 0 n := by rfl

private lemma graphInclL_unperturbedChain_stepGraphCellOp (n : ℕ) (t s : ℝ) {a b : ℕ}
    (hab : a ≤ b) (z : GraphSpace (A 0)) :
    graphInclL (A 0) (unperturbedChain (stepGraphCellOp hT hA₀ hgen hdom n t s) a b z) =
      unperturbedChain (stepCellOp hT S n t s) a b (graphInclL (A 0) z) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [unperturbedChain_self, unperturbedChain_self]
    by_cases ha : a ≤ n
    · rw [stepGraphCellOp_of_le hT hA₀ hgen hdom n t s ha, stepCellOp_of_le hT S n t s ha]
      exact graphInclL_graphSemigroupOp hA₀ _ _ z
    · simp [stepGraphCellOp, stepCellOp, ha]
  | succ k hak ih =>
    rw [unperturbedChain_succ _ hak, unperturbedChain_succ _ hak,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    by_cases hk : k + 1 ≤ n
    · rw [stepGraphCellOp_of_le hT hA₀ hgen hdom n t s hk,
        stepCellOp_of_le hT S n t s hk, graphInclL_graphSemigroupOp, ih]
    · simp only [stepGraphCellOp, stepCellOp, hk, ↓reduceDIte, ContinuousLinearMap.id_apply]
      exact ih

/-- The graph-space inclusion intertwines `stepGraphEvolution` with `stepEvolution`. -/
theorem graphInclL_stepGraphEvolution (n : ℕ) (t s : ℝ) (z : GraphSpace (A 0)) :
    graphInclL (A 0) (stepGraphEvolution hT hA₀ hgen hdom n t s z) =
      stepEvolution hT S n t s (graphInclL (A 0) z) :=
  graphInclL_unperturbedChain_stepGraphCellOp hT hA₀ hgen hdom n t s (Nat.zero_le n) z

private lemma stepGraphEvolution_eq_unperturbedChain_of_bounds (n : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) {s t : ℝ}
    (hs : meshPt T n a ≤ s) (ht : t ≤ meshPt T n (b + 1)) :
    stepGraphEvolution hT hA₀ hgen hdom n t s =
      unperturbedChain (stepGraphCellOp hT hA₀ hgen hdom n t s) a b :=
  ContinuousLinearMap.ext fun z ↦ graphInclL_injective (A 0) <| by
    rw [graphInclL_stepGraphEvolution,
      graphInclL_unperturbedChain_stepGraphCellOp _ _ _ _ _ _ _ hab,
      stepEvolution_eq_unperturbedChain_of_bounds hT S n hab hbn hs ht]

/-- On the diagonal `t = s`, `stepGraphEvolution` is the identity on `GraphSpace (A 0)`. -/
@[simp] theorem stepGraphEvolution_self (n : ℕ) (t : ℝ) :
    stepGraphEvolution hT hA₀ hgen hdom n t t = ContinuousLinearMap.id ℝ (GraphSpace (A 0)) :=
  ContinuousLinearMap.ext fun z ↦ graphInclL_injective (A 0) <| by
    rw [graphInclL_stepGraphEvolution, stepEvolution_self, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply]

/-- Cocycle identity for `stepGraphEvolution` on `GraphSpace (A 0)` for `r ≤ s ≤ t`. -/
theorem stepGraphEvolution_comp (n : ℕ) {r s t : ℝ} (hsr : r ≤ s) (hst : s ≤ t) :
    (stepGraphEvolution hT hA₀ hgen hdom n t s).comp
        (stepGraphEvolution hT hA₀ hgen hdom n s r) =
      stepGraphEvolution hT hA₀ hgen hdom n t r :=
  ContinuousLinearMap.ext fun z ↦ graphInclL_injective (A 0) <| by
    rw [ContinuousLinearMap.comp_apply, graphInclL_stepGraphEvolution,
      graphInclL_stepGraphEvolution, graphInclL_stepGraphEvolution,
      ← ContinuousLinearMap.comp_apply, stepEvolution_comp hT S n hsr hst]

/-- Joint strong continuity of `(t, s) ↦ stepGraphEvolution ... n t s z` on `ℝ × ℝ`. -/
theorem stepGraphEvolution_continuous (n : ℕ) (z : GraphSpace (A 0)) :
    Continuous (fun p : ℝ × ℝ ↦ stepGraphEvolution hT hA₀ hgen hdom n p.1 p.2 z) := by
  have haux : ∀ k : ℕ, Continuous (fun p : ℝ × ℝ ↦
      unperturbedChain (stepGraphCellOp hT hA₀ hgen hdom n p.1 p.2) 0 k z) := fun k ↦ by
    induction k with
    | zero =>
      simp only [unperturbedChain_self,
        stepGraphCellOp_of_le hT hA₀ hgen hdom n _ _ (Nat.zero_le n)]
      exact (graphSemigroupOp_continuous hA₀ _ z).comp (continuous_cellOverlap T n 0)
    | succ k ih =>
      simp_rw [unperturbedChain_succ _ (Nat.zero_le k), ContinuousLinearMap.comp_apply]
      by_cases hk : k + 1 ≤ n
      · simp_rw [stepGraphCellOp_of_le hT hA₀ hgen hdom n _ _ hk]
        exact continuous_graphSemigroupOp_apply hA₀ _ (continuous_cellOverlap T n (k + 1)) ih
      · simpa only [stepGraphCellOp, hk, ↓reduceDIte, ContinuousLinearMap.id_apply] using ih
  exact haux n

end StepGraphEvolution

/-! ### 3. Conjugated Perturbed Chain, Uniform `Z`-Bound, and Discrete Volterra Identity -/

section ConjugatedChain

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {T C m lam : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
  {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H} (hA₀ : (A 0).IsClosed)
  (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
  (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
  (hstable : IsKatoStableFamily T S C m) (hlam : m < lam)

/-- Discrete intertwining jump `(Λ(τ_{j+1}) - Λ(τ_j)) ∘ Λ(τ_j)⁻¹` for `j < n`, and `0` for
`j ≥ n`. -/
def stepPerturbOp (hT : 0 ≤ T) (n j : ℕ) : H →L[ℝ] H :=
  if hj : j < n then
    let ht₀ := meshPt_mem_Icc hT n (j := j) (by omega)
    let ht₁ := meshPt_mem_Icc hT n (j := j + 1) (by omega)
    let Λ₀ := graphResolventEquiv hA₀ (hgen _ ht₀) (hdom _ ht₀)
        (IsKatoStableFamily.hasGrowthBound hstable ht₀) hlam
    let Λ₁ := graphResolventEquiv hA₀ (hgen _ ht₁) (hdom _ ht₁)
        (IsKatoStableFamily.hasGrowthBound hstable ht₁) hlam
    (Λ₁.toContinuousLinearMap - Λ₀.toContinuousLinearMap).comp Λ₀.symm.toContinuousLinearMap
  else 0

/-- Unfolding equality for `stepPerturbOp` when `j < n`. -/
theorem stepPerturbOp_of_lt (hT : 0 ≤ T) (n : ℕ) {j : ℕ} (hj : j < n) :
    let ht₀ := meshPt_mem_Icc hT n (j := j) (by omega)
    let ht₁ := meshPt_mem_Icc hT n (j := j + 1) (by omega)
    let Λ₀ := graphResolventEquiv hA₀ (hgen _ ht₀) (hdom _ ht₀)
        (IsKatoStableFamily.hasGrowthBound hstable ht₀) hlam
    let Λ₁ := graphResolventEquiv hA₀ (hgen _ ht₁) (hdom _ ht₁)
        (IsKatoStableFamily.hasGrowthBound hstable ht₁) hlam
    stepPerturbOp hA₀ hgen hdom hstable hlam hT n j =
      (Λ₁.toContinuousLinearMap - Λ₀.toContinuousLinearMap).comp Λ₀.symm.toContinuousLinearMap := by
  simp [stepPerturbOp, hj]

/-- Conjugated perturbed chain `perturbedChain (stepCellOp ...) (stepPerturbOp ...) a b`. -/
def stepConj (hT : 0 ≤ T) (n : ℕ) (t s : ℝ) (a b : ℕ) : H →L[ℝ] H :=
  perturbedChain (stepCellOp hT S n t s) (stepPerturbOp hA₀ hgen hdom hstable hlam hT n) a b

/-- Unfolding equality for `stepConj`. -/
theorem stepConj_def (hT : 0 ≤ T) (n : ℕ) (t s : ℝ) (a b : ℕ) :
    stepConj hA₀ hgen hdom hstable hlam hT n t s a b =
      perturbedChain (stepCellOp hT S n t s)
        (stepPerturbOp hA₀ hgen hdom hstable hlam hT n) a b := by rfl

/-- Conjugation identity on any sub-chain `a ≤ b ≤ n`:
`Λ(τ_b) (Q_Z(a, b) z) = stepConj(a, b) (Λ(τ_a) z)`. -/
theorem stepConj_eq_conj_unperturbedChain (hT : 0 ≤ T) (n : ℕ) (t s : ℝ) {a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) (z : GraphSpace (A 0)) :
    let hta := meshPt_mem_Icc hT n (j := a) (Nat.le_succ_of_le (hab.trans hbn))
    let htb := meshPt_mem_Icc hT n (j := b) (Nat.le_succ_of_le hbn)
    graphResolventEquiv hA₀ (hgen _ htb) (hdom _ htb)
        (IsKatoStableFamily.hasGrowthBound hstable htb) hlam
        (unperturbedChain (stepGraphCellOp hT hA₀ hgen hdom n t s) a b z) =
      stepConj hA₀ hgen hdom hstable hlam hT n t s a b
        (graphResolventEquiv hA₀ (hgen _ hta) (hdom _ hta)
            (IsKatoStableFamily.hasGrowthBound hstable hta) hlam z)
          := by
  dsimp only
  induction b, hab using Nat.le_induction with
  | base =>
    rw [unperturbedChain_self, stepConj, perturbedChain_self,
      stepGraphCellOp_of_le hT hA₀ hgen hdom n t s hbn, stepCellOp_of_le hT S n t s hbn]
    exact graphResolventEquiv_comp_graphSemigroupOp hA₀ _ _ _ hlam _ z
  | succ k hak ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hbn
    have hklt : k < n := hbn
    rw [unperturbedChain_succ _ hak, stepConj, perturbedChain_succ _ _ hak,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      stepGraphCellOp_of_le hT hA₀ hgen hdom n t s hbn, stepCellOp_of_le hT S n t s hbn,
      graphResolventEquiv_comp_graphSemigroupOp hA₀ _ _ _ hlam]
    congr 1
    set htk := meshPt_mem_Icc hT n (j := k) (Nat.le_succ_of_le hkn)
    set htk1 := meshPt_mem_Icc hT n (j := k + 1) (Nat.le_succ_of_le hbn)
    set Λk := graphResolventEquiv hA₀ (hgen _ htk) (hdom _ htk)
        (IsKatoStableFamily.hasGrowthBound hstable htk) hlam
    set Λk1 :=
      graphResolventEquiv hA₀ (hgen _ htk1) (hdom _ htk1)
          (IsKatoStableFamily.hasGrowthBound hstable htk1) hlam
    set w := unperturbedChain (stepGraphCellOp hT hA₀ hgen hdom n t s) a k z
    have hstep : (ContinuousLinearMap.id ℝ H + stepPerturbOp hA₀ hgen hdom hstable hlam hT n k)
        (Λk w) = Λk1 w := by
      rw [add_apply, ContinuousLinearMap.id_apply,
        stepPerturbOp_of_lt hA₀ hgen hdom hstable hlam hT n hklt, ContinuousLinearMap.comp_apply]
      change Λk w + (Λk1 (Λk.symm (Λk w)) - Λk (Λk.symm (Λk w))) = Λk1 w
      rw [Λk.symm_apply_apply]; abel
    rw [ContinuousLinearMap.comp_apply, ← stepConj_def, ← ih hkn, hstep]

/-- Conjugation identity for `stepGraphEvolution` between `j₀ = cellIdx T n s` and
`j₁ = cellIdx T n t`. -/
theorem stepConj_eq_conj_stepGraphEvolution (hT : 0 < T) (n : ℕ) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (z : GraphSpace (A 0)) :
    let j₀ := cellIdx T n s; let j₁ := cellIdx T n t
    let ht₀ := meshPt_mem_Icc hT.le n (j := j₀) (Nat.le_succ_of_le (cellIdx_le T n s))
    let ht₁ := meshPt_mem_Icc hT.le n (j := j₁) (Nat.le_succ_of_le (cellIdx_le T n t))
    graphResolventEquiv hA₀ (hgen _ ht₁) (hdom _ ht₁)
        (IsKatoStableFamily.hasGrowthBound hstable ht₁) hlam
        (stepGraphEvolution hT.le hA₀ hgen hdom n t s z) =
      stepConj hA₀ hgen hdom hstable hlam hT.le n t s j₀ j₁
        (graphResolventEquiv hA₀ (hgen _ ht₀) (hdom _ ht₀)
          (IsKatoStableFamily.hasGrowthBound hstable ht₀) hlam z) := by
  dsimp only
  rw [stepGraphEvolution_eq_unperturbedChain_of_bounds hT.le hA₀ hgen hdom n
      (cellIdx_mono hT n hst) (cellIdx_le T n t)
      (meshPt_cellIdx_le hT n hs) (le_meshPt_cellIdx_succ hT n ht)]
  exact stepConj_eq_conj_unperturbedChain hA₀ hgen hdom hstable hlam hT.le n t s
    (cellIdx_mono hT n hst) (cellIdx_le T n t) z

/-- Equivalent `H`-space form of `stepConj_eq_conj_stepGraphEvolution`:
`U_n(t, s) (graphInclL (Λ(τ_{j₀})⁻¹ x)) = graphInclL (Λ(τ_{j₁})⁻¹ (stepConj(j₀, j₁) x))`. -/
theorem stepEvolution_graphInclL_symm_eq (hT : 0 < T) (n : ℕ) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : H) :
    let j₀ := cellIdx T n s; let j₁ := cellIdx T n t
    let ht₀ := meshPt_mem_Icc hT.le n (j := j₀) (Nat.le_succ_of_le (cellIdx_le T n s))
    let ht₁ := meshPt_mem_Icc hT.le n (j := j₁) (Nat.le_succ_of_le (cellIdx_le T n t))
    let Λ₀ := graphResolventEquiv hA₀ (hgen _ ht₀) (hdom _ ht₀)
        (IsKatoStableFamily.hasGrowthBound hstable ht₀) hlam
    let Λ₁ := graphResolventEquiv hA₀ (hgen _ ht₁) (hdom _ ht₁)
        (IsKatoStableFamily.hasGrowthBound hstable ht₁) hlam
    stepEvolution hT.le S n t s (graphInclL (A 0) (Λ₀.symm x)) =
      graphInclL (A 0) (Λ₁.symm (stepConj hA₀ hgen hdom hstable hlam hT.le n t s j₀ j₁ x)) := by
  dsimp only
  set ht₀ := meshPt_mem_Icc hT.le n (j := cellIdx T n s) (Nat.le_succ_of_le (cellIdx_le T n s))
  set ht₁ := meshPt_mem_Icc hT.le n (j := cellIdx T n t) (Nat.le_succ_of_le (cellIdx_le T n t))
  set Λ₀ := graphResolventEquiv hA₀ (hgen _ ht₀) (hdom _ ht₀)
      (IsKatoStableFamily.hasGrowthBound hstable ht₀) hlam
  set Λ₁ := graphResolventEquiv hA₀ (hgen _ ht₁) (hdom _ ht₁)
      (IsKatoStableFamily.hasGrowthBound hstable ht₁) hlam
  rw [← graphInclL_stepGraphEvolution hT.le hA₀ hgen hdom n t s (Λ₀.symm x)]
  congr 1; apply Λ₁.injective; rw [Λ₁.apply_symm_apply]
  have hconj := stepConj_eq_conj_stepGraphEvolution hA₀ hgen hdom hstable hlam hT n hs hst ht
    (Λ₀.symm x)
  simpa only [Λ₀, Λ₁, ContinuousLinearEquiv.apply_symm_apply] using hconj

/-- Uniform operator-norm bound on `stepConj` over all `a ≤ b ≤ n` and `0 ≤ s ≤ t ≤ T`. -/
theorem norm_stepConj_le (hT : 0 ≤ T) {K₁ L : ℝ} (hK₁ : 0 ≤ K₁) (hL : 0 ≤ L)
    (hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap‖ ≤ K₁)
    (hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).toContinuousLinearMap‖ ≤ L * |t - s|)
    (n : ℕ) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    ‖stepConj hA₀ hgen hdom hstable hlam hT n t s a b‖ ≤
      C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T) := by
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  have hP := norm_perturbedChain_le (stepCellOp hT S n t s)
    (stepPerturbOp hA₀ hgen hdom hstable hlam hT n) (fun k ↦ cellOverlap T n k t s) hstable.1 hab
    fun i j _ hij hjb ↦ norm_unperturbedChain_stepCellOp_le hT hstable n hij (hjb.trans hbn) t s
  have hsum_Δ_nn : 0 ≤ ∑ k ∈ Finset.Icc a b, cellOverlap T n k t s :=
    Finset.sum_nonneg fun k _ ↦ cellOverlap_nonneg _ _ _ _ _
  have hsum_Δ_le : ∑ k ∈ Finset.Icc a b, cellOverlap T n k t s ≤ T := by
    have hsub : Finset.Icc a b ⊆ Finset.range (n + 1) := fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    calc ∑ k ∈ Finset.Icc a b, cellOverlap T n k t s
        ≤ ∑ k ∈ Finset.range (n + 1), cellOverlap T n k t s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ cellOverlap_nonneg _ _ _ _ _
      _ = t - s := sum_cellOverlap hT n hs hst ht
      _ ≤ T := by linarith
  have hexp1 : Real.exp (m * ∑ k ∈ Finset.Icc a b, cellOverlap T n k t s) ≤ Real.exp (|m| * T) :=
    Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right (le_abs_self m) hsum_Δ_nn).trans
      (mul_le_mul_of_nonneg_left hsum_Δ_le (abs_nonneg m))
  have hD_le : ∀ j ∈ Finset.Ico a b,
      ‖stepPerturbOp hA₀ hgen hdom hstable hlam hT n j‖ ≤ L * K₁ * (T / ((n : ℝ) + 1)) := by
    intro j hj
    have hjn : j < n := (Finset.mem_Ico.mp hj).2.trans_le hbn
    rw [stepPerturbOp_of_lt hA₀ hgen hdom hstable hlam hT n hjn]
    have hstep : |meshPt T n (j + 1) - meshPt T n j| = T / ((n : ℝ) + 1) := by
      rw [meshPt_succ_sub, abs_of_nonneg (div_nonneg hT (by positivity))]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (hLipΛ _ _ _ _) (hbd₁ _ _) (norm_nonneg _)
        (mul_nonneg hL (abs_nonneg _))).trans_eq ?_
    rw [hstep]; ring
  have hsum_D : ∑ j ∈ Finset.Ico a b, ‖stepPerturbOp hA₀ hgen hdom hstable hlam hT n j‖ ≤
      L * K₁ * T := by
    have hcard : ((Finset.Ico a b).card : ℝ) ≤ (n : ℝ) + 1 := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : b - a ≤ n + 1)
    have hnn : 0 ≤ L * K₁ * (T / ((n : ℝ) + 1)) := by positivity
    calc ∑ j ∈ Finset.Ico a b, ‖stepPerturbOp hA₀ hgen hdom hstable hlam hT n j‖
        ≤ ((Finset.Ico a b).card : ℝ) * (L * K₁ * (T / ((n : ℝ) + 1))) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hD_le
      _ ≤ ((n : ℝ) + 1) * (L * K₁ * (T / ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_right hcard hnn
      _ = L * K₁ * T := by
          have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hpos]
  have hexp2 : Real.exp (C * ∑ j ∈ Finset.Ico a b,
        ‖stepPerturbOp hA₀ hgen hdom hstable hlam hT n j‖) ≤ Real.exp (C * L * K₁ * T) := by
    rw [show C * L * K₁ * T = C * (L * K₁ * T) by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_D hC)
  exact hP.trans <| mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hC) hexp2 (Real.exp_nonneg _)
    (mul_nonneg hC (Real.exp_nonneg _))

/-- Uniform `GraphSpace (A 0)` operator-norm bound on `stepGraphEvolution` independent of `n`. -/
theorem norm_stepGraphEvolution_le (hT : 0 ≤ T) {K₀ K₁ L : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hL : 0 ≤ L)
    (hbd₀ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap‖ ≤ K₀)
    (hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap‖ ≤ K₁)
    (hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).toContinuousLinearMap‖ ≤ L * |t - s|)
    (n : ℕ) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖stepGraphEvolution hT hA₀ hgen hdom n t s‖ ≤
      K₁ * K₀ * C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T) := by
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  set ht₀ := meshPt_mem_Icc hT n (j := 0) (Nat.le_succ_of_le (Nat.zero_le n))
  set htn := meshPt_mem_Icc hT n (j := n) (Nat.le_succ_of_le le_rfl)
  set Λ₀ := graphResolventEquiv hA₀ (hgen _ ht₀) (hdom _ ht₀)
      (IsKatoStableFamily.hasGrowthBound hstable ht₀) hlam
  set Λn := graphResolventEquiv hA₀ (hgen _ htn) (hdom _ htn)
      (IsKatoStableFamily.hasGrowthBound hstable htn) hlam
  have hzeq : stepGraphEvolution hT hA₀ hgen hdom n t s z =
      Λn.symm (stepConj hA₀ hgen hdom hstable hlam hT n t s 0 n (Λ₀ z)) := by
    apply Λn.injective; rw [Λn.apply_symm_apply]
    exact stepConj_eq_conj_unperturbedChain hA₀ hgen hdom hstable hlam hT n t s
      (Nat.zero_le n) le_rfl z
  have hPbd := norm_stepConj_le hA₀ hgen hdom hstable hlam hT hK₁ hL hbd₁ hLipΛ n hs hst ht
    (Nat.zero_le n) le_rfl
  rw [hzeq]
  have h1 : ‖Λ₀ z‖ ≤ K₀ * ‖z‖ := (Λ₀.toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hbd₀ _ ht₀) (norm_nonneg z))
  have h2 : ‖stepConj hA₀ hgen hdom hstable hlam hT n t s 0 n (Λ₀ z)‖ ≤
      (C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T)) * (K₀ * ‖z‖) :=
    ((stepConj hA₀ hgen hdom hstable hlam hT n t s 0 n).le_opNorm _).trans
      (mul_le_mul hPbd h1 (norm_nonneg _) (by positivity))
  calc ‖Λn.symm (stepConj hA₀ hgen hdom hstable hlam hT n t s 0 n (Λ₀ z))‖
      ≤ K₁ * ‖stepConj hA₀ hgen hdom hstable hlam hT n t s 0 n (Λ₀ z)‖ :=
        (Λn.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hbd₁ _ htn) (norm_nonneg _))
    _ ≤ K₁ * ((C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T)) * (K₀ * ‖z‖)) :=
        mul_le_mul_of_nonneg_left h2 hK₁
    _ = K₁ * K₀ * C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T) * ‖z‖ := by ring

/-- Discrete Volterra variation-of-constants identity for `stepConj` on `[cellIdx s, cellIdx t]`.
-/
theorem stepConj_discrete_volterra (hT : 0 < T) (n : ℕ) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    let j₀ := cellIdx T n s; let j₁ := cellIdx T n t
    stepConj hA₀ hgen hdom hstable hlam hT.le n t s j₀ j₁ =
      stepEvolution hT.le S n t s +
        ∑ j ∈ Finset.Ico j₀ j₁,
          (stepEvolution hT.le S n t (meshPt T n (j + 1))).comp
            ((stepPerturbOp hA₀ hgen hdom hstable hlam hT.le n j).comp
              (stepConj hA₀ hgen hdom hstable hlam hT.le n (meshPt T n (j + 1)) s j₀ j)) := by
  dsimp only
  set j₀ := cellIdx T n s; set j₁ := cellIdx T n t
  have hj01 : j₀ ≤ j₁ := cellIdx_mono hT n hst
  have hj1n : j₁ ≤ n := cellIdx_le T n t
  rw [stepConj, perturbedChain_eq_add_sum _ _ hj01,
    stepEvolution_eq_unperturbedChain_of_bounds hT.le S n hj01 hj1n
      (meshPt_cellIdx_le hT n hs) (le_meshPt_cellIdx_succ hT n ht)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj0, hjj1⟩ := Finset.mem_Ico.mp hj
  have hτ_le_t : meshPt T n (j + 1) ≤ t :=
    (meshPt_mono hT.le n hjj1).trans (meshPt_cellIdx_le hT n (hs.trans hst))
  have hs_le_τ : s ≤ meshPt T n (j + 1) :=
    (le_meshPt_cellIdx_succ hT n (hst.trans ht)).trans (meshPt_mono hT.le n (Nat.succ_le_succ hj0))
  have hleft : unperturbedChain (stepCellOp hT.le S n t s) (j + 1) j₁ =
      stepEvolution hT.le S n t (meshPt T n (j + 1)) := by
    rw [stepEvolution_eq_unperturbedChain_of_bounds hT.le S n hjj1 hj1n le_rfl
      (le_meshPt_cellIdx_succ hT n ht)]
    refine unperturbedChain_congr fun i hi _ ↦ ?_
    have hcov : cellOverlap T n i t s = cellOverlap T n i t (meshPt T n (j + 1)) := by
      simp only [cellOverlap, max_eq_right (hs_le_τ.trans (meshPt_mono hT.le n hi)),
        max_eq_right (meshPt_mono hT.le n hi)]
    simp only [stepCellOp, hcov]
  have hright : perturbedChain (stepCellOp hT.le S n t s)
        (stepPerturbOp hA₀ hgen hdom hstable hlam hT.le n) j₀ j =
      stepConj hA₀ hgen hdom hstable hlam hT.le n (meshPt T n (j + 1)) s j₀ j := by
    rw [stepConj]
    refine perturbedChain_congr fun i _ hij ↦ ?_
    have hi1 : meshPt T n (i + 1) ≤ meshPt T n (j + 1) :=
      meshPt_mono hT.le n (Nat.succ_le_succ hij)
    have hcov : cellOverlap T n i t s = cellOverlap T n i (meshPt T n (j + 1)) s := by
      simp only [cellOverlap, min_eq_right (hi1.trans hτ_le_t), min_eq_right hi1]
    simp only [stepCellOp, hcov]
  rw [hleft, hright]

end ConjugatedChain

/-! ### 4. Piecewise Derivatives, Backward Integral Identity, and Uniform Cauchy Estimate -/

section DerivativesAndCauchy

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma linearPMap_apply_eq_of_eq {A B : H →ₗ.[ℝ] H} (hAB : A = B)
    {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) : A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB; rfl

private lemma stepEvolution_hasDerivWithinAt_right_cell {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → H →ₗ.[ℝ] H} {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (n : ℕ) {j : ℕ} (hj : j ≤ n) {a b t r : ℝ}
    (ha : meshPt T n j ≤ a) (hb : b ≤ meshPt T n (j + 1)) (hbt : b ≤ t)
    (hr : r ∈ Icc a b) (z : GraphSpace (A 0)) :
    let htj := meshPt_mem_Icc hT n (j := j) (Nat.le_succ_of_le hj)
    HasDerivWithinAt (fun τ ↦ stepEvolution hT S n t τ (graphInclL (A 0) z))
      (-(stepEvolution hT S n t r (operatorOnGraphL hA₀ (hA _ htj) (hdom _ htj) z)))
      (Icc a b) r := by
  dsimp only
  set htj := meshPt_mem_Icc hT n (j := j) (Nat.le_succ_of_le hj)
  set Sj := S (meshPt T n j) htj
  have hzS : (z.val : H) ∈ Sj.domain := by
    rw [← Sj.generator_domain, hgen _ htj, hdom _ htj]; exact z.val.property
  have horb := Sj.realOperator_hasDerivWithinAt_Ici ⟨(z.val : H), hzS⟩ (sub_nonneg.mpr hr.2)
  rw [Sj.realOperator_generator_map ⟨(z.val : H), hzS⟩] at horb
  have hsub_d : HasDerivWithinAt (fun τ : ℝ ↦ b - τ) (-1 : ℝ) (Icc a b) r :=
    ((hasDerivAt_id r).const_sub b).hasDerivWithinAt
  have hcomp := HasDerivWithinAt.scomp r horb hsub_d
    (fun τ hτ ↦ Set.mem_Ici.mpr (sub_nonneg.mpr hτ.2))
  have hlin := (stepEvolution hT S n t b).hasFDerivAt.comp_hasDerivWithinAt r hcomp
  have hgen_eq : Sj.generator ⟨(z.val : H), by rw [Sj.generator_domain]; exact hzS⟩ =
      operatorOnGraphL hA₀ (hA _ htj) (hdom _ htj) z :=
    linearPMap_apply_eq_of_eq (hgen _ htj) _ _
  have hval : ∀ τ ∈ Icc a b,
      stepEvolution hT S n t τ (graphInclL (A 0) z) =
        stepEvolution hT S n t b (Sj.realOperator (b - τ) (z.val : H)) := fun τ hτ ↦ by
    symm
    rw [← stepEvolution_eq_realOperator_of_cell hT S n hj (ha.trans hτ.1) hτ.2 hb,
      ← ContinuousLinearMap.comp_apply, stepEvolution_comp hT S n hτ.2 hbt]; rfl
  have hderiv_eq : stepEvolution hT S n t b ((-1 : ℝ) • Sj.realOperator (b - r)
        (Sj.generator ⟨(z.val : H), by rw [Sj.generator_domain]; exact hzS⟩)) =
      -(stepEvolution hT S n t r (operatorOnGraphL hA₀ (hA _ htj) (hdom _ htj) z)) := by
    rw [neg_one_smul, map_neg, hgen_eq,
      ← stepEvolution_eq_realOperator_of_cell hT S n hj (ha.trans hr.1) hr.2 hb,
      ← ContinuousLinearMap.comp_apply, stepEvolution_comp hT S n hr.2 hbt]
  exact (hlin.congr hval (hval r hr)).congr_deriv hderiv_eq

private lemma stepEvolution_hasDerivWithinAt_left_cell {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → H →ₗ.[ℝ] H} {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (n : ℕ) {j : ℕ} (hj : j ≤ n) {s a b r : ℝ}
    (hsa : s ≤ a) (ha : meshPt T n j ≤ a) (hb : b ≤ meshPt T n (j + 1))
    (hr : r ∈ Icc a b) (z : GraphSpace (A 0)) :
    let htj := meshPt_mem_Icc hT n (j := j) (Nat.le_succ_of_le hj)
    HasDerivWithinAt (fun τ ↦ stepEvolution hT S n τ s (graphInclL (A 0) z))
      (operatorOnGraphL hA₀ (hA _ htj) (hdom _ htj)
        (stepGraphEvolution hT hA₀ hgen hdom n r s z)) (Icc a b) r := by
  dsimp only
  set htj := meshPt_mem_Icc hT n (j := j) (Nat.le_succ_of_le hj)
  set Sj := S (meshPt T n j) htj
  set wa := stepGraphEvolution hT hA₀ hgen hdom n a s z
  have hwaS : (wa.val : H) ∈ Sj.domain := by
    rw [← Sj.generator_domain, hgen _ htj, hdom _ htj]; exact wa.val.property
  have horb := Sj.realOperator_hasDerivWithinAt_Ici ⟨(wa.val : H), hwaS⟩ (sub_nonneg.mpr hr.1)
  have hsub_d : HasDerivWithinAt (fun τ : ℝ ↦ τ - a) (1 : ℝ) (Icc a b) r :=
    ((hasDerivAt_id r).sub_const a).hasDerivWithinAt
  have hcomp := HasDerivWithinAt.scomp r horb hsub_d
    (fun τ hτ ↦ Set.mem_Ici.mpr (sub_nonneg.mpr hτ.1))
  have hval : ∀ τ ∈ Icc a b,
      stepEvolution hT S n τ s (graphInclL (A 0) z) = Sj.realOperator (τ - a) (wa.val : H) :=
    fun τ hτ ↦ by
      symm
      change Sj.realOperator (τ - a) (graphInclL (A 0) wa) = _
      rw [graphInclL_stepGraphEvolution,
        ← stepEvolution_eq_realOperator_of_cell hT S n hj ha hτ.1 (hτ.2.trans hb),
        ← ContinuousLinearMap.comp_apply, stepEvolution_comp hT S n hsa hτ.1]
  have hderiv_eq : (1 : ℝ) • Sj.generator ⟨Sj.realOperator (r - a) (wa.val : H), by
        rw [Sj.generator_domain]; exact Sj.realOperator_mem_domain hwaS⟩ =
      operatorOnGraphL hA₀ (hA _ htj) (hdom _ htj)
        (stepGraphEvolution hT hA₀ hgen hdom n r s z) := by
    rw [one_smul, operatorOnGraphL_apply, linearPMap_apply_eq_of_eq (hgen _ htj) _ (by
        rw [← hgen _ htj, Sj.generator_domain]; exact Sj.realOperator_mem_domain hwaS)]
    congr 1; apply Subtype.ext
    change Sj.realOperator (r - a) (wa.val : H) =
      graphInclL (A 0) (stepGraphEvolution hT hA₀ hgen hdom n r s z)
    rw [← hval r hr, graphInclL_stepGraphEvolution]
  exact (hcomp.congr hval (hval r hr)).congr_deriv hderiv_eq

/-- Backward integral identity for `stepEvolution`: for `0 ≤ s₁ ≤ s₂ ≤ t ≤ T` and
`z : GraphSpace (A 0)`,
`U_n(t, s₂) z - U_n(t, s₁) z = - ∫ r in Ioc s₁ s₂, U_n(t, r) (A(meshPt T n (cellIdx T n r)) z)`.
-/
theorem stepEvolution_backward_integral {T : ℝ} (hT : 0 < T) {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (n : ℕ) {s₁ s₂ t : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂t : s₂ ≤ t) (ht : t ≤ T)
    (z : GraphSpace (A 0)) :
    stepEvolution hT.le S n t s₂ (graphInclL (A 0) z) -
        stepEvolution hT.le S n t s₁ (graphInclL (A 0) z) =
      - ∫ r in Ioc s₁ s₂,
          let htr := meshPt_mem_Icc hT.le n (j := cellIdx T n r)
            (Nat.le_succ_of_le (cellIdx_le T n r))
          stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA _ htr) (hdom _ htr) z) := by
  let g : ℝ → H := fun r ↦
    let htr := meshPt_mem_Icc hT.le n (j := cellIdx T n r) (Nat.le_succ_of_le (cellIdx_le T n r))
    stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA _ htr) (hdom _ htr) z)
  let c : ℕ → ℝ := fun j ↦ max s₁ (min s₂ (meshPt T n j))
  have hc0 : c 0 = s₁ := by
    simp only [c, meshPt_zero, min_eq_right (hs₁.trans hs₁₂), max_eq_left hs₁]
  have hclast : c (n + 1) = s₂ := by
    simp only [c, meshPt_last, min_eq_left (hs₂t.trans ht), max_eq_right hs₁₂]
  have hc_mono : ∀ {i j : ℕ}, i ≤ j → c i ≤ c j := fun hij ↦
    max_le_max_left s₁ (min_le_min_left s₂ (meshPt_mono hT.le n hij))
  have hc_le_s₂ : ∀ j : ℕ, c j ≤ s₂ := fun j ↦ max_le hs₁₂ (min_le_left _ _)
  have hcell : ∀ j < n + 1, IntegrableOn g (Ioc (c j) (c (j + 1))) volume ∧
      stepEvolution hT.le S n t (c (j + 1)) (graphInclL (A 0) z) -
          stepEvolution hT.le S n t (c j) (graphInclL (A 0) z) =
        - ∫ r in Ioc (c j) (c (j + 1)), g r := by
    intro j hj
    have hle : c j ≤ c (j + 1) := hc_mono (Nat.le_succ j)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, Ioc_self, sub_self]; exact ⟨integrableOn_empty, by simp⟩
    · have hj_le : j ≤ n := Nat.lt_succ_iff.mp hj
      have ha : meshPt T n j ≤ c j := by
        by_contra hnot; push Not at hnot
        have hmin : min s₂ (meshPt T n j) = s₂ := min_eq_left <| by
          by_contra hlt2; push Not at hlt2
          exact not_le.mpr hnot ((min_eq_right hlt2.le).symm ▸ le_max_right _ _)
        exact not_le.mpr hlt ((show c j = s₂ by simp only [c, hmin, max_eq_right hs₁₂]) ▸
          hc_le_s₂ (j + 1))
      have hb : c (j + 1) ≤ meshPt T n (j + 1) := by
        by_contra hnot; push Not at hnot
        have hcj1 : c (j + 1) = s₁ := by
          by_contra hne
          have hle' : c (j + 1) ≤ meshPt T n (j + 1) := by
            change max s₁ (min s₂ (meshPt T n (j + 1))) ≤ _
            rw [(max_choice s₁ _).resolve_left hne]; exact min_le_right _ _
          exact not_le.mpr hnot hle'
        exact not_le.mpr hlt (hcj1 ▸ le_max_left _ _)
      set htj := meshPt_mem_Icc hT.le n (j := j) (Nat.le_succ_of_le hj_le)
      let gj : ℝ → H := fun r ↦
        stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA _ htj) (hdom _ htj) z)
      have hgj_cont : Continuous gj :=
        (stepEvolution_continuous hT.le S n _).comp (continuous_const.prodMk continuous_id)
      have hgj_int : IntegrableOn gj (Ioc (c j) (c (j + 1))) volume :=
        hgj_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hae_Ioc : g =ᵐ[volume.restrict (Ioc (c j) (c (j + 1)))] gj := by
        have hne : ∀ᵐ r ∂(volume.restrict (Ioc (c j) (c (j + 1)))), r ≠ c (j + 1) := by
          rw [ae_iff]
          exact measure_mono_null (fun r hr ↦ by simpa using hr) <|
            nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton _))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with r hr hne'
        have hidx : cellIdx T n r = j :=
          cellIdx_eq_of_mem_Ico hT n hj_le (ha.trans hr.1.le)
            ((lt_of_le_of_ne hr.2 hne').trans_le hb)
        simp only [g, gj, hidx]
      refine ⟨hgj_int.congr hae_Ioc.symm, ?_⟩
      rw [integral_congr_ae hae_Ioc]
      have hftc : ∫ r in c j..c (j + 1), -gj r =
          stepEvolution hT.le S n t (c (j + 1)) (graphInclL (A 0) z) -
            stepEvolution hT.le S n t (c j) (graphInclL (A 0) z) :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle
          (fun r hr ↦ (stepEvolution_hasDerivWithinAt_right_cell hT.le hA₀ hA hgen hdom n hj_le
            ha hb ((hc_le_s₂ (j + 1)).trans hs₂t) hr z).continuousWithinAt)
          (fun r hr ↦ (stepEvolution_hasDerivWithinAt_right_cell hT.le hA₀ hA hgen hdom n hj_le
            ha hb ((hc_le_s₂ (j + 1)).trans hs₂t) ⟨hr.1.le, hr.2.le⟩ z).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (Ioc_mem_nhdsGT hr.2)
                fun u hu ↦ ⟨hr.1.le.trans hu.1.le, hu.2⟩))
          hgj_cont.neg.continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hle] at hftc
      exact hftc.symm
  have hglue : ∀ m ≤ n + 1, IntegrableOn g (Ioc (c 0) (c m)) volume ∧
      stepEvolution hT.le S n t (c m) (graphInclL (A 0) z) -
          stepEvolution hT.le S n t (c 0) (graphInclL (A 0) z) =
        - ∫ r in Ioc (c 0) (c m), g r := by
    intro m hm
    induction m with
    | zero => rw [Ioc_self, sub_self]; exact ⟨integrableOn_empty, by simp⟩
    | succ m ih =>
      obtain ⟨hint1, heq1⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hint2, heq2⟩ := hcell m hm
      have hunion : Ioc (c 0) (c m) ∪ Ioc (c m) (c (m + 1)) = Ioc (c 0) (c (m + 1)) :=
        Ioc_union_Ioc_eq_Ioc (hc_mono (Nat.zero_le m)) (hc_mono (Nat.le_succ m))
      refine ⟨hunion ▸ hint1.union hint2, ?_⟩
      rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
        neg_add, ← heq1, ← heq2]
      abel
  have hfinal := (hglue (n + 1) le_rfl).2
  rwa [hc0, hclast] at hfinal

private lemma tendsto_stepEvolution_apply {T C m : ℝ} (hT : 0 ≤ T)
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hstable : IsKatoStableFamily T S C m) (n : ℕ) {t r : ℝ} (ht : t ≤ T)
    {l : Filter ℝ} {v : ℝ → H} {y : H} (hmem : ∀ᶠ τ in l, 0 ≤ τ ∧ τ ≤ t)
    (hτ : Tendsto id l (𝓝 r)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun τ ↦ stepEvolution hT S n t τ (v τ)) l (𝓝 (stepEvolution hT S n t r y)) := by
  have h1 : Tendsto (fun τ ↦ stepEvolution hT S n t τ y) l (𝓝 (stepEvolution hT S n t r y)) :=
    ((stepEvolution_continuous hT S n y).comp
      (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hτ
  have h2 : Tendsto (fun τ ↦ stepEvolution hT S n t τ (v τ - y)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := C * Real.exp (|m| * T)
    have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hmem.mono fun τ hτm ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
        (sub_self y ▸ hv.sub_const y)).const_mul M)
    have hnorm : ‖stepEvolution hT S n t τ‖ ≤ M :=
      (norm_stepEvolution_le hT hstable n hτm.1 hτm.2 ht).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
          (mul_le_mul_of_nonneg_right (le_abs_self m) (sub_nonneg.mpr hτm.2)).trans
            (mul_le_mul_of_nonneg_left (by linarith [hτm.1, ht]) (abs_nonneg m))) hC
    exact ((stepEvolution hT S n t τ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  simpa only [map_sub, sub_add_cancel, zero_add] using h2.add h1

private lemma norm_sub_le_of_chain {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) (B : ℝ) :
    ∀ (l : List ℝ) (hl : l ≠ []), l.IsChain (fun a b ↦ ‖φ b - φ a‖ ≤ B * (b - a)) →
      ‖φ (l.getLast hl) - φ (l.head hl)‖ ≤ B * (l.getLast hl - l.head hl)
  | [], hl, _ => absurd rfl hl
  | [x], _, _ => by simp
  | x :: y :: tl, _, hc => by
    obtain ⟨hxy, htl⟩ := List.isChain_cons_cons.mp hc
    have hih := norm_sub_le_of_chain φ B (y :: tl) (List.cons_ne_nil y tl) htl
    have hlast : (x :: y :: tl).getLast (List.cons_ne_nil _ _) =
        (y :: tl).getLast (List.cons_ne_nil y tl) := rfl
    rw [hlast, List.head_cons]
    calc ‖φ ((y :: tl).getLast (List.cons_ne_nil y tl)) - φ x‖
        = ‖(φ ((y :: tl).getLast (List.cons_ne_nil y tl)) - φ y) + (φ y - φ x)‖ := by abel_nf
      _ ≤ ‖φ ((y :: tl).getLast (List.cons_ne_nil y tl)) - φ y‖ + ‖φ y - φ x‖ := norm_add_le _ _
      _ ≤ B * ((y :: tl).getLast (List.cons_ne_nil y tl) - y) + B * (y - x) := add_le_add hih hxy
      _ = B * ((y :: tl).getLast (List.cons_ne_nil y tl) - x) := by ring

private lemma pairwise_isChain_of_consecutive {α : Type*} {r : α → α → Prop} {l : List α}
    (h : ∀ i (hi : i + 1 < l.length), r l[i] l[i + 1]) : l.IsChain r := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.isChain_singleton a
    | cons b tl' =>
      exact List.isChain_cons_cons.mpr ⟨h 0 (by simp), ih fun i hi ↦ h (i +
        1) (Nat.succ_lt_succ hi)⟩

/-- Uniform mean-value Cauchy difference estimate comparing step evolutions on meshes `k` and `n`
for any `z : GraphSpace (A 0)` and `0 ≤ s ≤ t ≤ T`. -/
theorem norm_stepEvolution_sub_le {T C m lam K₀ K₁ L : ℝ} (hT : 0 < T) {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hstable : IsKatoStableFamily T S C m) (hlam : m < lam)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hL : 0 ≤ L)
    (hbd₀ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap‖ ≤ K₀)
    (hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap‖ ≤ K₁)
    (hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).toContinuousLinearMap‖ ≤ L * |t - s|)
    (n k : ℕ) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (z : GraphSpace (A 0)) :
    ‖stepEvolution hT.le S k t s (graphInclL (A 0) z) -
        stepEvolution hT.le S n t s (graphInclL (A 0) z)‖ ≤
      C * Real.exp (|m| * T) *
        (K₁ * K₀ * C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T)) *
        L * T ^ 2 * (1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1)) * ‖z‖ := by
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  set MW : ℝ := C * Real.exp (|m| * T)
  set MZ : ℝ := K₁ * K₀ * C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T)
  set B : ℝ := MW * MZ * L * T * (1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1)) * ‖z‖
  have hMW_nn : 0 ≤ MW := by positivity
  have hB_nn : 0 ≤ B := by positivity
  let φ : ℝ → H := fun r ↦
    stepEvolution hT.le S n t r (stepEvolution hT.le S k r s (graphInclL (A 0) z))
  let Spts : Finset ℝ :=
    (({s, t} : Finset ℝ) ∪ (Finset.range (n + 2)).image (meshPt T n) ∪
      (Finset.range (k + 2)).image (meshPt T k)).filter (fun r ↦ s ≤ r ∧ r ≤ t)
  let pts : List ℝ := Spts.sort (· ≤ ·)
  have hs_mem : s ∈ pts := (Finset.mem_sort _).mpr <|
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), le_rfl, hst⟩
  have ht_mem : t ∈ pts := (Finset.mem_sort _).mpr <|
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), hst, le_rfl⟩
  have hne : pts ≠ [] := List.ne_nil_of_mem hs_mem
  have hpair_le : pts.Pairwise (· ≤ ·) := Spts.pairwise_sort (· ≤ ·)
  have hnodup : pts.Nodup := Spts.sort_nodup (· ≤ ·)
  have hmem_Icc : ∀ r ∈ pts, s ≤ r ∧ r ≤ t := fun r hr ↦
    (Finset.mem_filter.mp ((Finset.mem_sort _).mp hr)).2
  have hhead : pts.head hne = s := by
    apply le_antisymm
    · have hcons := List.cons_head_tail hne
      have hp' : (pts.head hne :: pts.tail).Pairwise (· ≤ ·) := hcons.symm ▸ hpair_le
      have hs' : s ∈ pts.head hne :: pts.tail := hcons.symm ▸ hs_mem
      rcases List.mem_cons.mp hs' with heq | htail
      · exact heq.ge
      · exact (List.pairwise_cons.mp hp').1 s htail
    · exact (hmem_Icc _ (List.head_mem hne)).1
  have hlast : pts.getLast hne = t := by
    apply le_antisymm
    · exact (hmem_Icc _ (List.getLast_mem hne)).2
    · have hl' := List.dropLast_append_getLast hne
      have hpl : (pts.dropLast ++ [pts.getLast hne]).Pairwise (· ≤ ·) := hl'.symm ▸ hpair_le
      have htm : t ∈ pts.dropLast ++ [pts.getLast hne] := hl'.symm ▸ ht_mem
      rcases List.mem_append.mp htm with h1 | h2
      · exact (List.pairwise_append.mp hpl).2.2 t h1 _ (List.mem_singleton_self _)
      · exact (List.mem_singleton.mp h2).le
  have hLipA : ∀ u (hu : u ∈ Icc (0 : ℝ) T) v (hv : v ∈ Icc (0 : ℝ) T),
      ‖operatorOnGraphL hA₀ (hA v hv) (hdom v hv) -
        operatorOnGraphL hA₀ (hA u hu) (hdom u hu)‖ ≤ L * |v - u| := fun u hu v hv ↦ by
    have heq : operatorOnGraphL hA₀ (hA v hv) (hdom v hv) -
          operatorOnGraphL hA₀ (hA u hu) (hdom u hu) =
        -((graphResolventEquiv hA₀ (hgen v hv) (hdom v hv)
            (IsKatoStableFamily.hasGrowthBound hstable hv) hlam).toContinuousLinearMap -
          (graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
            (IsKatoStableFamily.hasGrowthBound hstable hu) hlam).toContinuousLinearMap) := by
      ext w
      simp only [sub_apply, neg_apply, operatorOnGraphL_apply, ContinuousLinearEquiv.coe_coe,
        graphResolventEquiv_apply]
      abel
    rw [heq, norm_neg]; exact hLipΛ u hu v hv
  have hchain : pts.IsChain (fun a b ↦ ‖φ b - φ a‖ ≤ B * (b - a)) := by
    refine pairwise_isChain_of_consecutive fun i hi ↦ ?_
    set a := pts[i]'(Nat.lt_of_succ_lt hi); set b := pts[i + 1]'hi
    have ha_mem := hmem_Icc a (List.getElem_mem _); have hb_mem := hmem_Icc b (List.getElem_mem _)
    have hab_le : a ≤ b :=
      List.pairwise_iff_getElem.mp hpair_le i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
    have hab_ne : a ≠ b := fun heq ↦ by
      have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i, Nat.lt_of_succ_lt hi⟩) (a₂ := ⟨i + 1, hi⟩) heq
      exact Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val hinj)
    have hab : a < b := lt_of_le_of_ne hab_le hab_ne
    have hno_between : ∀ r ∈ Spts, ¬(a < r ∧ r < b) := fun r hr ⟨har, hrb⟩ ↦ by
      have hrpts : r ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr hr
      obtain ⟨j, hj, hrj⟩ := List.getElem_of_mem hrpts
      rw [← hrj] at har hrb
      rcases le_or_gt j i with hji | hij
      · rcases eq_or_lt_of_le hji with rfl | hlt
        · exact lt_irrefl _ har
        · exact not_le.mpr har (List.pairwise_iff_getElem.mp hpair_le j i hj
            (Nat.lt_of_succ_lt hi) hlt)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hEq | hlt
        · subst hEq; exact lt_irrefl _ hrb
        · exact not_le.mpr hrb (List.pairwise_iff_getElem.mp hpair_le (i + 1) j hi hj hlt)
    have hjn_le : cellIdx T n a ≤ n := cellIdx_le T n a
    have hjk_le : cellIdx T k a ≤ k := cellIdx_le T k a
    have ha_jn : meshPt T n (cellIdx T n a) ≤ a := meshPt_cellIdx_le hT n (hs.trans ha_mem.1)
    have ha_jk : meshPt T k (cellIdx T k a) ≤ a := meshPt_cellIdx_le hT k (hs.trans ha_mem.1)
    have hb_jn : b ≤ meshPt T n (cellIdx T n a + 1) := by
      by_contra hnot; push Not at hnot
      have ha_lt := lt_meshPt_cellIdx_succ_of_lt hT n (hab.trans_le (hb_mem.2.trans ht))
      refine hno_between (meshPt T n (cellIdx T n a + 1)) ?_ ⟨ha_lt, hnot⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨cellIdx T n a + 1, Finset.mem_range.mpr (by omega), rfl⟩)),
        ha_mem.1.trans ha_lt.le, hnot.le.trans hb_mem.2⟩
    have hb_jk : b ≤ meshPt T k (cellIdx T k a + 1) := by
      by_contra hnot; push Not at hnot
      have ha_lt := lt_meshPt_cellIdx_succ_of_lt hT k (hab.trans_le (hb_mem.2.trans ht))
      refine hno_between (meshPt T k (cellIdx T k a + 1)) ?_ ⟨ha_lt, hnot⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨cellIdx T k a + 1, Finset.mem_range.mpr (by omega), rfl⟩),
        ha_mem.1.trans ha_lt.le, hnot.le.trans hb_mem.2⟩
    set jn := cellIdx T n a; set jk := cellIdx T k a
    set htn := meshPt_mem_Icc hT.le n (j := jn) (Nat.le_succ_of_le hjn_le)
    set htk := meshPt_mem_Icc hT.le k (j := jk) (Nat.le_succ_of_le hjk_le)
    let φ' : ℝ → H := fun r ↦ stepEvolution hT.le S n t r
      ((operatorOnGraphL hA₀ (hA _ htk) (hdom _ htk) -
        operatorOnGraphL hA₀ (hA _ htn) (hdom _ htn))
          (stepGraphEvolution hT.le hA₀ hgen hdom k r s z))
    have hderiv : ∀ r ∈ Icc a b, HasDerivWithinAt φ (φ' r) (Icc a b) r := fun r hr ↦ by
      set w := stepGraphEvolution hT.le hA₀ hgen hdom k r s z
      have hback := stepEvolution_hasDerivWithinAt_right_cell hT.le hA₀ hA hgen hdom n
        hjn_le ha_jn hb_jn hb_mem.2 hr w
      rw [graphInclL_stepGraphEvolution] at hback
      have hfwd := stepEvolution_hasDerivWithinAt_left_cell hT.le hA₀ hA hgen hdom k
        hjk_le ha_mem.1 ha_jk hb_jk hr z
      rw [hasDerivWithinAt_iff_tendsto_slope] at hback hfwd ⊢
      have hmem : ∀ᶠ τ in 𝓝[Icc a b \ {r}] r, 0 ≤ τ ∧ τ ≤ t :=
        eventually_nhdsWithin_of_forall fun τ hτ ↦
          ⟨hs.trans (ha_mem.1.trans hτ.1.1), hτ.1.2.trans hb_mem.2⟩
      have hprod := (tendsto_stepEvolution_apply hT.le hstable n ht hmem
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hfwd).add hback
      have hlim : stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA _ htk) (hdom _ htk) w) +
            -(stepEvolution hT.le S n t r (operatorOnGraphL hA₀ (hA _ htn) (hdom _ htn) w)) =
          φ' r := by simp only [φ', w, sub_apply, map_sub]; abel
      rw [hlim] at hprod
      refine hprod.congr fun τ ↦ ?_
      simp only [φ, slope_def_module, map_smul, map_sub, smul_sub]; abel
    have hbound : ∀ r ∈ Icc a b, ‖φ' r‖ ≤ B := fun r hr ↦ by
      have hr0 : 0 ≤ r := hs.trans (ha_mem.1.trans hr.1)
      have hrs : s ≤ r := ha_mem.1.trans hr.1
      have hrt : r ≤ t := hr.2.trans hb_mem.2
      have hUn : ‖stepEvolution hT.le S n t r‖ ≤ MW :=
        (norm_stepEvolution_le hT.le hstable n hr0 hrt ht).trans <|
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
            (mul_le_mul_of_nonneg_right (le_abs_self m) (sub_nonneg.mpr hrt)).trans
              (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m))) hC
      have hUkZ : ‖stepGraphEvolution hT.le hA₀ hgen hdom k r s z‖ ≤ MZ * ‖z‖ :=
        ((stepGraphEvolution hT.le hA₀ hgen hdom k r s).le_opNorm z).trans <|
          mul_le_mul_of_nonneg_right
            (norm_stepGraphEvolution_le hA₀ hgen hdom hstable hlam hT.le hK₀ hK₁ hL hbd₀ hbd₁
              hLipΛ k hs hrs (hrt.trans ht)) (norm_nonneg z)
      have hdist_mesh : |meshPt T k jk - meshPt T n jn| ≤
          T * (1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := by
        have h1 : |meshPt T k jk - r| ≤ T / ((k : ℝ) + 1) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha_jk.trans hr.1)),
            ← meshPt_succ_sub T k jk]; linarith [hr.2.trans hb_jk]
        have h2 : |r - meshPt T n jn| ≤ T / ((n : ℝ) + 1) := by
          rw [abs_of_nonneg (sub_nonneg.mpr (ha_jn.trans hr.1)), ← meshPt_succ_sub T n jn]
          linarith [hr.2.trans hb_jn]
        calc |meshPt T k jk - meshPt T n jn|
            = |(meshPt T k jk - r) + (r - meshPt T n jn)| := by ring_nf
          _ ≤ |meshPt T k jk - r| + |r - meshPt T n jn| := abs_add_le _ _
          _ ≤ T / ((k : ℝ) + 1) + T / ((n : ℝ) + 1) := add_le_add h1 h2
          _ = T * (1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := by ring
      have hdiffA := (hLipA _ htn _ htk).trans (mul_le_mul_of_nonneg_left hdist_mesh hL)
      calc ‖φ' r‖
          ≤ MW * (L * (T * (1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1))) * (MZ * ‖z‖)) :=
            ((stepEvolution hT.le S n t r).le_opNorm _).trans <|
              mul_le_mul hUn ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hdiffA hUkZ (norm_nonneg _) (by positivity))) (norm_nonneg _) hMW_nn
        _ = B := by dsimp [B]; ring
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ hderiv r hr) hbound (left_mem_Icc.mpr hab_le) (right_mem_Icc.mpr hab_le)
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab_le)] at hmvt
  have htel := norm_sub_le_of_chain φ B pts hne hchain
  rw [hhead, hlast] at htel
  have hφt : φ t = stepEvolution hT.le S k t s (graphInclL (A 0) z) := by
    simp only [φ, stepEvolution_self, ContinuousLinearMap.id_apply]
  have hφs : φ s = stepEvolution hT.le S n t s (graphInclL (A 0) z) := by
    simp only [φ, stepEvolution_self, ContinuousLinearMap.id_apply]
  rw [hφt, hφs] at htel
  calc ‖stepEvolution hT.le S k t s (graphInclL (A 0) z) -
          stepEvolution hT.le S n t s (graphInclL (A 0) z)‖
      ≤ B * (t - s) := htel
    _ ≤ B * T := mul_le_mul_of_nonneg_left (by linarith) hB_nn
    _ = C * Real.exp (|m| * T) *
          (K₁ * K₀ * C * Real.exp (|m| * T) * Real.exp (C * L * K₁ * T)) *
          L * T ^ 2 * (1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1)) * ‖z‖ := by
        dsimp [B, MW, MZ]; ring

end DerivativesAndCauchy

end PaperLib.LinearEvolution
