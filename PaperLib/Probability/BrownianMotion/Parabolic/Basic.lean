module

public import PaperLib.Probability.BrownianMotion.Integrated
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Piecewise Parabolic Interpolation of Brownian Paths

This module provides the deterministic pathwise foundation for single-interval and piecewise
parabolic approximation of continuous real processes on `[0, T]` with `N` uniform steps:

1. **Uniform grids and parabolic tilt (`ProbabilityTheory.parabolicGridPt`,
   `ProbabilityTheory.parabolicTilt`, `ProbabilityTheory.parabolicTiltLin`)**:
   uniform grid nodes `j * T / N`, the parabolic area defect
   `H_{s,t}(W) = -(W_t - W_s)/2 + (∫_s^t (W_u - W_s) du) / (t - s)`, and its linearized form in
   terms of `integratedBrownian`.
2. **Single-interval quadratic interpolant (`ProbabilityTheory.parabolicInterp`,
   `ProbabilityTheory.parabolicApprox`)**:
   endpoint interpolation, pathwise derivative, exact cell-integral identity, uniqueness among
   degree-`≤ 2` polynomials (`existsUnique_quadratic_eq_of_endpoints_integral`), and normalized
   standard-coordinate representation (`parabolicApprox_eq_std`).
3. **Piecewise parabolic paths and two-level identities
   (`ProbabilityTheory.piecewiseParabolicOfCoeffs`, `ProbabilityTheory.piecewiseParabolic`,
   `ProbabilityTheory.parabolicStdInc`, `ProbabilityTheory.parabolicStdTilt`,
   `ProbabilityTheory.parabolicUnitPath`)**:
   global pathwise continuity on `ℝ≥0`, grid-node agreement, cell-integral preservation, Borel
   measurability of the unit-interval path reconstruction map, and exact pathwise decomposition of
   coarse increments, coarse integrals, and coarse parabolic tilts into fine-grid data.

## Main declarations

* `ProbabilityTheory.parabolicGridPt`, `ProbabilityTheory.parabolicCellIdx`
* `ProbabilityTheory.parabolicTilt`, `ProbabilityTheory.parabolicTiltLin`
* `ProbabilityTheory.parabolicInterp`, `ProbabilityTheory.parabolicApprox`
* `ProbabilityTheory.existsUnique_quadratic_eq_of_endpoints_integral`
* `ProbabilityTheory.piecewiseParabolicOfCoeffs`, `ProbabilityTheory.piecewiseParabolic`
* `ProbabilityTheory.parabolicStdInc`, `ProbabilityTheory.parabolicStdTilt`
* `ProbabilityTheory.continuous_piecewiseParabolicOfCoeffs`,
  `ProbabilityTheory.continuous_piecewiseParabolic`
* `ProbabilityTheory.parabolicUnitPath`, `ProbabilityTheory.measurable_parabolicUnitPath`
* `ProbabilityTheory.coarseIncrement_eq_sum_fineIncrement`,
  `ProbabilityTheory.coarseIntegral_eq_sum_fine`, `ProbabilityTheory.coarseTilt_eq_sum_fine`

## References

* Josselin Garnier, Laurent Mertz, *A control variate method based on polynomial approximation
  of Brownian path*, arXiv:2511.08021 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Uniform grids and parabolic tilt -/

/-- Grid node `(j : ℝ≥0) * T / N` on `[0, T]` with `N` uniform steps. -/
def parabolicGridPt (T : ℝ≥0) (N j : ℕ) : ℝ≥0 :=
  (j : ℝ≥0) * T / N

/-- Definitional expansion of `parabolicGridPt`. -/
theorem parabolicGridPt_def (T : ℝ≥0) (N j : ℕ) :
    parabolicGridPt T N j = (j : ℝ≥0) * T / N := rfl

/-- Evaluation of `parabolicGridPt` at `j = 0`. -/
@[simp, grind =]
theorem parabolicGridPt_zero (T : ℝ≥0) (N : ℕ) :
    parabolicGridPt T N 0 = 0 := by
  simp [parabolicGridPt_def]

/-- At index `N ≠ 0`, `parabolicGridPt T N N = T`. -/
@[simp, grind =]
theorem parabolicGridPt_self (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0) :
    parabolicGridPt T N N = T := by
  simp [parabolicGridPt_def, mul_div_cancel_left₀, hN]

/-- `parabolicGridPt T N` is monotone in the grid index. -/
theorem parabolicGridPt_mono (T : ℝ≥0) (N : ℕ) :
    Monotone (parabolicGridPt T N) := by
  intro i j hij
  simp only [parabolicGridPt_def]
  gcongr

/-- Coercion of `parabolicGridPt T N j` to `ℝ`. -/
theorem coe_parabolicGridPt (T : ℝ≥0) (N j : ℕ) :
    (parabolicGridPt T N j : ℝ) = (j : ℝ) * (T : ℝ) / N := by
  simp [parabolicGridPt_def]

/-- Step width between consecutive grid nodes. -/
theorem coe_parabolicGridPt_sub (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    (parabolicGridPt T N (j + 1) : ℝ) - (parabolicGridPt T N j : ℝ) = (T : ℝ) / N := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [coe_parabolicGridPt, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Fine grid node `i * q + 0` coincides with the coarse node `i`. -/
theorem parabolicGridPt_fine_zero (T : ℝ≥0) (N : ℕ) {q : ℕ} (hq : q ≠ 0) (i : ℕ) :
    parabolicGridPt T (N * q) (i * q) = parabolicGridPt T N i := by
  simp only [parabolicGridPt_def, Nat.cast_mul]
  rw [mul_assoc (i : ℝ≥0), mul_comm (q : ℝ≥0) T, ← mul_assoc (i : ℝ≥0) T (q : ℝ≥0),
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hq)]

/-- Parabolic tilt (area adjustment) `H_{s,t}(W)` of a process `W` on `[s, t]`:
`-(W t ω - W s ω) / 2 + (∫ u in s..t, (W u.toNNReal ω - W s ω)) / (t - s)`. -/
def parabolicTilt {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  -((W t ω - W s ω) / 2) +
    (∫ u in (s : ℝ)..(t : ℝ), (W u.toNNReal ω - W s ω)) / ((t : ℝ) - s)

/-- Definitional expansion of `parabolicTilt`. -/
theorem parabolicTilt_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) :
    parabolicTilt W = fun s t ω ↦
      -((W t ω - W s ω) / 2) +
        (∫ u in (s : ℝ)..(t : ℝ), (W u.toNNReal ω - W s ω)) / ((t : ℝ) - s) := rfl

/-- Pointwise evaluation of `parabolicTilt`. -/
@[simp, grind =]
theorem parabolicTilt_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    parabolicTilt W s t ω =
      -((W t ω - W s ω) / 2) +
        (∫ u in (s : ℝ)..(t : ℝ), (W u.toNNReal ω - W s ω)) / ((t : ℝ) - s) := rfl

/-- `parabolicTilt` vanishes on degenerate intervals `s = t`. -/
theorem parabolicTilt_self {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    parabolicTilt W s s ω = 0 := by
  simp [parabolicTilt_apply]

/-- Linearized representation of `parabolicTilt` using `integratedBrownian`. -/
def parabolicTiltLin {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  -((W t ω - W s ω) / 2) +
    ((integratedBrownian W t ω - integratedBrownian W s ω) - ((t : ℝ) - s) * W s ω) /
      ((t : ℝ) - s)

/-- Definitional expansion of `parabolicTiltLin`. -/
theorem parabolicTiltLin_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) :
    parabolicTiltLin W = fun s t ω ↦
      -((W t ω - W s ω) / 2) +
        ((integratedBrownian W t ω - integratedBrownian W s ω) - ((t : ℝ) - s) * W s ω) /
          ((t : ℝ) - s) := rfl

/-- Pointwise evaluation of `parabolicTiltLin`. -/
@[simp, grind =]
theorem parabolicTiltLin_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    parabolicTiltLin W s t ω =
      -((W t ω - W s ω) / 2) +
        ((integratedBrownian W t ω - integratedBrownian W s ω) - ((t : ℝ) - s) * W s ω) /
          ((t : ℝ) - s) := rfl

/-- For every continuous path `W · ω`, `parabolicTilt` agrees identically with `parabolicTiltLin`.
-/
theorem parabolicTilt_eq_parabolicTiltLin_of_continuous {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun u ↦ W u ω)) (s t : ℝ≥0) :
    parabolicTilt W s t ω = parabolicTiltLin W s t ω := by
  have hint0s : IntervalIntegrable (fun u : ℝ ↦ W u.toNNReal ω) volume 0 (s : ℝ) :=
    (hcont.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hint0t : IntervalIntegrable (fun u : ℝ ↦ W u.toNNReal ω) volume 0 (t : ℝ) :=
    (hcont.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hintst : IntervalIntegrable (fun u : ℝ ↦ W u.toNNReal ω) volume (s : ℝ) (t : ℝ) :=
    (hcont.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hsub : (∫ u in (s : ℝ)..(t : ℝ), (W u.toNNReal ω - W s ω)) =
      (integratedBrownian W t ω - integratedBrownian W s ω) - ((t : ℝ) - s) * W s ω := by
    rw [intervalIntegral.integral_sub hintst intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      ← intervalIntegral.integral_interval_sub_left hint0t hint0s]
    rfl
  rw [parabolicTilt_apply, parabolicTiltLin_apply, hsub]

/-! ### Single-interval quadratic interpolation -/

/-- Single-interval parabolic quadratic interpolant on `[s, t]` with endpoint values `y₀, y₁` and
tilt parameter `hst`:
`y₀ + ((u - s) / (t - s)) * (y₁ - y₀) + 6 * (u - s) * (t - u) / (t - s) ^ 2 * hst`. -/
def parabolicInterp (s t y₀ y₁ hst u : ℝ) : ℝ :=
  y₀ + (u - s) / (t - s) * (y₁ - y₀) + 6 * (u - s) * (t - u) / (t - s) ^ 2 * hst

/-- Definitional expansion of `parabolicInterp`. -/
theorem parabolicInterp_def (s t y₀ y₁ hst : ℝ) :
    parabolicInterp s t y₀ y₁ hst =
      fun u ↦ y₀ + (u - s) / (t - s) * (y₁ - y₀) +
        6 * (u - s) * (t - u) / (t - s) ^ 2 * hst := rfl

/-- Pointwise evaluation of `parabolicInterp`. -/
@[simp, grind =]
theorem parabolicInterp_apply (s t y₀ y₁ hst u : ℝ) :
    parabolicInterp s t y₀ y₁ hst u =
      y₀ + (u - s) / (t - s) * (y₁ - y₀) + 6 * (u - s) * (t - u) / (t - s) ^ 2 * hst := rfl

/-- Left-endpoint value of `parabolicInterp`. -/
theorem parabolicInterp_left (s t y₀ y₁ hst : ℝ) :
    parabolicInterp s t y₀ y₁ hst s = y₀ := by
  simp [parabolicInterp_apply]

/-- Right-endpoint value of `parabolicInterp` whenever `s ≠ t`. -/
theorem parabolicInterp_right {s t : ℝ} (hst_ne : s ≠ t) (y₀ y₁ hst : ℝ) :
    parabolicInterp s t y₀ y₁ hst t = y₁ := by
  have hts : t - s ≠ 0 := sub_ne_zero.mpr hst_ne.symm
  simp only [parabolicInterp_apply, sub_self, mul_zero, zero_div, zero_mul, add_zero]
  rw [div_self hts, one_mul]
  ring

/-- Derivative of `parabolicInterp s t y₀ y₁ hst` in `u`. -/
theorem hasDerivAt_parabolicInterp (s t y₀ y₁ hst u : ℝ) :
    HasDerivAt (parabolicInterp s t y₀ y₁ hst)
      ((y₁ - y₀) / (t - s) + 6 * (t + s - 2 * u) / (t - s) ^ 2 * hst) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ y₀ + (x - s) / (t - s) * (y₁ - y₀))
      ((y₁ - y₀) / (t - s)) u := by
    have ha : HasDerivAt (fun x : ℝ ↦ (x - s) / (t - s) * (y₁ - y₀))
        ((1 / (t - s)) * (y₁ - y₀)) u :=
      (((hasDerivAt_id u).sub_const s).div_const (t - s)).mul_const (y₁ - y₀)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ha.const_add y₀
  have h2 : HasDerivAt (fun x : ℝ ↦ 6 * (x - s) * (t - x) / (t - s) ^ 2 * hst)
      (6 * (t + s - 2 * u) / (t - s) ^ 2 * hst) u := by
    have hp : HasDerivAt (fun x : ℝ ↦ (x - s) * (t - x))
        (1 * (t - u) + (u - s) * (-1)) u :=
      ((hasDerivAt_id u).sub_const s).mul ((hasDerivAt_id u).const_sub t)
    have hp' : HasDerivAt (fun x : ℝ ↦ 6 * (x - s) * (t - x) / (t - s) ^ 2 * hst)
        (6 * (1 * (t - u) + (u - s) * (-1)) / (t - s) ^ 2 * hst) u := by
      have h' := (((hp.const_mul 6).div_const ((t - s) ^ 2)).mul_const hst)
      simpa only [mul_assoc] using h'
    convert hp' using 2
    ring
  rw [parabolicInterp_def]
  exact h1.fun_add h2

/-- Integral of `parabolicInterp s t y₀ y₁ hst` over `[s, t]` when `s ≠ t`. -/
theorem integral_parabolicInterp {s t : ℝ} (hst_ne : s ≠ t) (y₀ y₁ hst : ℝ) :
    (∫ u in s..t, parabolicInterp s t y₀ y₁ hst u) =
      (t - s) * (y₀ + (y₁ - y₀) / 2 + hst) := by
  have hts : t - s ≠ 0 := sub_ne_zero.mpr hst_ne.symm
  have hlin : (∫ u in s..t, (u - s)) = (t - s) ^ 2 / 2 := by
    have hu : (∫ u in s..t, u) = (t ^ 2 - s ^ 2) / 2 := integral_id
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) s t)
        intervalIntegrable_const, hu, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hquad : (∫ u in s..t, (u - s) * (t - u)) = (t - s) ^ 3 / 6 := by
    have hfun : (fun u : ℝ ↦ (u - s) * (t - u)) =
        fun u ↦ -u ^ 2 + (s + t) * u - s * t := by
      ext u; ring
    rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_neg, integral_pow, intervalIntegral.integral_const_mul,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact intervalIntegrable_const
  have hsplit : (∫ u in s..t, parabolicInterp s t y₀ y₁ hst u) =
      (∫ _ in s..t, y₀) +
        (∫ u in s..t, (u - s) / (t - s) * (y₁ - y₀)) +
        (∫ u in s..t, 6 * (u - s) * (t - u) / (t - s) ^ 2 * hst) := by
    simp only [parabolicInterp_def]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
    · exact intervalIntegrable_const
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hsplit, intervalIntegral.integral_const, smul_eq_mul]
  have hi1 : (∫ u in s..t, (u - s) / (t - s) * (y₁ - y₀)) =
      (y₁ - y₀) / (t - s) * (∫ u in s..t, (u - s)) := by
    have heq : (fun u : ℝ ↦ (u - s) / (t - s) * (y₁ - y₀)) =
        fun u ↦ (y₁ - y₀) / (t - s) * (u - s) := by
      ext u; ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hi2 : (∫ u in s..t, 6 * (u - s) * (t - u) / (t - s) ^ 2 * hst) =
      (6 * hst / (t - s) ^ 2) * (∫ u in s..t, (u - s) * (t - u)) := by
    have heq : (fun u : ℝ ↦ 6 * (u - s) * (t - u) / (t - s) ^ 2 * hst) =
        fun u ↦ (6 * hst / (t - s) ^ 2) * ((u - s) * (t - u)) := by
      ext u; ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hi1, hi2, hlin, hquad]
  field_simp [hts]

/-- **Uniqueness of the quadratic parabolic interpolant**: for `s < t` and real data `y₀, y₁, m`,
there is a unique polynomial `P : Polynomial ℝ` of degree `≤ 2` with `P.eval s = y₀`,
`P.eval t = y₁`, and `∫ u in s..t, P.eval u = m`, evaluating pointwise to
`parabolicInterp s t y₀ y₁ (-(y₁ - y₀) / 2 + (m - (t - s) * y₀) / (t - s))`. -/
theorem existsUnique_quadratic_eq_of_endpoints_integral {s t : ℝ} (hst : s < t) (y₀ y₁ m : ℝ) :
    ∃! P : Polynomial ℝ, P.natDegree ≤ 2 ∧ P.eval s = y₀ ∧ P.eval t = y₁ ∧
      (∫ u in s..t, P.eval u) = m := by
  have hts : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  have hne : s ≠ t := hst.ne
  let h : ℝ := -(y₁ - y₀) / 2 + (m - (t - s) * y₀) / (t - s)
  let P₀ : Polynomial ℝ :=
    Polynomial.C y₀ +
      Polynomial.C ((y₁ - y₀) / (t - s)) * (Polynomial.X - Polynomial.C s) +
      Polynomial.C (6 * h / (t - s) ^ 2) *
        ((Polynomial.X - Polynomial.C s) * (Polynomial.C t - Polynomial.X))
  have hP₀_eval (u : ℝ) : P₀.eval u = parabolicInterp s t y₀ y₁ h u := by
    simp only [P₀, parabolicInterp_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hP₀_deg : P₀.natDegree ≤ 2 := by
    have hd1 : (Polynomial.C y₀).natDegree ≤ 2 := by simp
    have hd2 : (Polynomial.C ((y₁ - y₀) / (t - s)) *
        (Polynomial.X - Polynomial.C s)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hX : (Polynomial.X - Polynomial.C s).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      linarith [Polynomial.natDegree_C ((y₁ - y₀) / (t - s))]
    have hd3 : (Polynomial.C (6 * h / (t - s) ^ 2) *
        ((Polynomial.X - Polynomial.C s) * (Polynomial.C t - Polynomial.X))).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hX1 : (Polynomial.X - Polynomial.C s).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have hX2 : (Polynomial.C t - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have hm : ((Polynomial.X - Polynomial.C s) * (Polynomial.C t - Polynomial.X)).natDegree ≤
          2 := (Polynomial.natDegree_mul_le).trans (by linarith)
      linarith [Polynomial.natDegree_C (6 * h / (t - s) ^ 2)]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hd1 hd2)) hd3)
  have hP₀_int : (∫ u in s..t, P₀.eval u) = m := by
    simp_rw [hP₀_eval]
    rw [integral_parabolicInterp hne]
    dsimp only [h]
    field_simp [hts]
    ring
  refine ⟨P₀, ⟨hP₀_deg, ?_, ?_, hP₀_int⟩, fun P ⟨hP_deg, hPs, hPt, hPint⟩ ↦ ?_⟩
  · simp [hP₀_eval]
  · rw [hP₀_eval, parabolicInterp_right hne]
  · let Q : Polynomial ℝ := P - P₀
    have hQ_deg : Q.natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le P P₀).trans (max_le hP_deg hP₀_deg)
    have hQ_eval (u : ℝ) : Q.eval u = Q.coeff 2 * u ^ 2 + Q.coeff 1 * u + Q.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        mul_one, pow_one]
      ring
    have hQs : Q.eval s = 0 := by simp [Q, hPs, hP₀_eval]
    have hQt : Q.eval t = 0 := by
      rw [Polynomial.eval_sub, hPt, hP₀_eval, parabolicInterp_right hne, sub_self]
    have hQint : (∫ u in s..t, Q.eval u) = 0 := by
      have hsub : (fun u ↦ Q.eval u) = fun u ↦ P.eval u - P₀.eval u := by
        ext u; simp [Q]
      rw [hsub, intervalIntegral.integral_sub
        (P.continuous.intervalIntegrable s t) (P₀.continuous.intervalIntegrable s t),
        hPint, hP₀_int, sub_self]
    rw [hQ_eval] at hQs hQt
    have hQint' : (∫ u in s..t, (Q.coeff 2 * u ^ 2 + Q.coeff 1 * u + Q.coeff 0)) = 0 := by
      simpa only [hQ_eval] using hQint
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul] at hQint'
    have hlin1 : Q.coeff 2 * (t ^ 2 - s ^ 2) + Q.coeff 1 * (t - s) = 0 := by linarith
    have hc1 : Q.coeff 1 = -Q.coeff 2 * (s + t) := by
      have hfac : (t - s) * (Q.coeff 2 * (t + s) + Q.coeff 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact absurd h0 hts
      · linarith
    have hc0 : Q.coeff 0 = Q.coeff 2 * s * t := by
      rw [hc1] at hQs
      linarith
    rw [hc1, hc0] at hQint'
    have hfac2 : Q.coeff 2 * (t - s) ^ 3 = 0 := by linarith
    have hpos3 : (t - s) ^ 3 ≠ 0 := pow_ne_zero 3 hts
    have hc2 : Q.coeff 2 = 0 := (mul_eq_zero.mp hfac2).resolve_right hpos3
    have hc1' : Q.coeff 1 = 0 := by simp [hc1, hc2]
    have hc0' : Q.coeff 0 = 0 := by simp [hc0, hc2]
    have hQ0 : Q = 0 := by
      ext n
      rcases le_or_gt n 2 with hn | hn
      · interval_cases n <;> simp [hc0', hc1', hc2]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hn)
    exact sub_eq_zero.mp hQ0

/-- Single-interval parabolic approximation of a process `W` on `[s, t]`. -/
def parabolicApprox {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (u : ℝ) (ω : Ω) : ℝ :=
  parabolicInterp s t (W s ω) (W t ω) (parabolicTilt W s t ω) u

/-- Definitional expansion of `parabolicApprox`. -/
theorem parabolicApprox_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) :
    parabolicApprox W s t =
      fun u ω ↦ parabolicInterp s t (W s ω) (W t ω) (parabolicTilt W s t ω) u := rfl

/-- Pointwise evaluation of `parabolicApprox`. -/
@[simp, grind =]
theorem parabolicApprox_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (u : ℝ) (ω : Ω) :
    parabolicApprox W s t u ω =
      parabolicInterp s t (W s ω) (W t ω) (parabolicTilt W s t ω) u := rfl

/-- Left-endpoint agreement `parabolicApprox W s t s ω = W s ω`. -/
theorem parabolicApprox_left {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    parabolicApprox W s t s ω = W s ω :=
  parabolicInterp_left _ _ _ _ _

/-- Right-endpoint agreement `parabolicApprox W s t t ω = W t ω` whenever `s < t`. -/
theorem parabolicApprox_right {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s < t) (ω : Ω) :
    parabolicApprox W s t t ω = W t ω :=
  parabolicInterp_right (NNReal.coe_lt_coe.mpr hst).ne _ _ _

/-- Integral agreement of `parabolicApprox W s t` with `W` on `[s, t]`. -/
theorem integral_parabolicApprox {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} (hst : s < t) {ω : Ω}
    (hint : IntervalIntegrable (fun u : ℝ ↦ W u.toNNReal ω) volume (s : ℝ) (t : ℝ)) :
    (∫ u in (s : ℝ)..(t : ℝ), parabolicApprox W s t u ω) =
      ∫ u in (s : ℝ)..(t : ℝ), W u.toNNReal ω := by
  have hne : (s : ℝ) ≠ (t : ℝ) := (NNReal.coe_lt_coe.mpr hst).ne
  have hts : (t : ℝ) - s ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [parabolicApprox_def, integral_parabolicInterp hne]
  have hsub : (∫ u in (s : ℝ)..(t : ℝ), (W u.toNNReal ω - W s ω)) =
      (∫ u in (s : ℝ)..(t : ℝ), W u.toNNReal ω) - ((t : ℝ) - s) * W s ω := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [parabolicTilt_apply, hsub]
  field_simp [hts]
  ring

/-- Derivative of `parabolicApprox W s t · ω` at `u`. -/
theorem hasDerivAt_parabolicApprox {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (u : ℝ) (ω : Ω) :
    HasDerivAt (fun x ↦ parabolicApprox W s t x ω)
      ((W t ω - W s ω) / ((t : ℝ) - s) +
        6 * ((t : ℝ) + s - 2 * u) / ((t : ℝ) - s) ^ 2 * parabolicTilt W s t ω) u :=
  hasDerivAt_parabolicInterp s t (W s ω) (W t ω) (parabolicTilt W s t ω) u

/-- Normalized representation of `parabolicApprox` on `[s, t]` (`s < t`) via
`g = (W t - W s) / √(t - s)` and `g' = √12 * H_{s,t} / √(t - s)`. -/
theorem parabolicApprox_eq_std {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s < t)
    (u : ℝ) (ω : Ω) :
    parabolicApprox W s t u ω =
      W s ω + (u - s) / Real.sqrt ((t : ℝ) - s) * ((W t ω - W s ω) / Real.sqrt ((t : ℝ) - s)) +
        Real.sqrt 3 * (u - s) * ((t : ℝ) - u) / ((t : ℝ) - s) ^ (3 / 2 : ℝ) *
          (Real.sqrt 12 * parabolicTilt W s t ω / Real.sqrt ((t : ℝ) - s)) := by
  have hpos : 0 < (t : ℝ) - s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hsqrt : Real.sqrt ((t : ℝ) - s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt ((t : ℝ) - s) ^ 2 = (t : ℝ) - s := Real.sq_sqrt hpos.le
  have hrpow : ((t : ℝ) - s) ^ (3 / 2 : ℝ) = ((t : ℝ) - s) * Real.sqrt ((t : ℝ) - s) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h12 : Real.sqrt 3 * Real.sqrt 12 = 6 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 : ℝ) * 12 = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [parabolicApprox_apply, parabolicInterp_apply, hrpow]
  field_simp [hpos.ne', hsqrt]
  rw [hsq]
  have h12' : Real.sqrt 3 * Real.sqrt 12 * ((u - ↑s) * (↑t - u) * parabolicTilt W s t ω) =
      6 * ((u - ↑s) * (↑t - u) * parabolicTilt W s t ω) := by
    rw [h12]
  linear_combination -((↑t - ↑s) * h12')

/-! ### Piecewise parabolic paths on a uniform grid -/

/-- Strictly increasing grid step `parabolicGridPt T N i < parabolicGridPt T N (i + 1)` when
`0 < T` and `0 < N`. -/
theorem parabolicGridPt_lt_succ {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    parabolicGridPt T N i < parabolicGridPt T N (i + 1) := by
  rw [← NNReal.coe_lt_coe, coe_parabolicGridPt, coe_parabolicGridPt, Nat.cast_add, Nat.cast_one]
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  nlinarith [show (i : ℝ) * (T : ℝ) / N = (i : ℝ) * ((T : ℝ) / N) by ring,
    show ((i : ℝ) + 1) * (T : ℝ) / N = ((i : ℝ) + 1) * ((T : ℝ) / N) by ring]

/-- Cell index in `0, ..., N - 1` for time `u : ℝ≥0` on `[0, T]` with `N` equal subintervals. -/
def parabolicCellIdx (T : ℝ≥0) (N : ℕ) (u : ℝ≥0) : ℕ :=
  min ⌊min (u : ℝ) (T : ℝ) / ((T : ℝ) / N)⌋₊ (N - 1)

/-- For `0 < N`, `parabolicCellIdx T N u < N`. -/
theorem parabolicCellIdx_lt (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (u : ℝ≥0) :
    parabolicCellIdx T N u < N :=
  Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.one_pos)

/-- For `0 < T`, `0 < N`, and `u < T`, `u` lies in the closed cell
`[parabolicGridPt T N (parabolicCellIdx T N u), parabolicGridPt T N (parabolicCellIdx T N u + 1)]`.
-/
theorem mem_Icc_parabolicCellIdx {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {u : ℝ≥0}
    (hu : u < T) :
    parabolicGridPt T N (parabolicCellIdx T N u) ≤ u ∧
      u ≤ parabolicGridPt T N (parabolicCellIdx T N u + 1) := by
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hfl_lt : ⌊(u : ℝ) / ((T : ℝ) / N)⌋₊ < N := by
    rw [Nat.floor_lt (div_nonneg u.coe_nonneg hh.le), div_lt_iff₀ hh]
    calc
      (u : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr hu
      _ = (N : ℝ) * ((T : ℝ) / N) := by field_simp [Nat.cast_ne_zero.mpr hN.ne']
  have hidx : parabolicCellIdx T N u = ⌊(u : ℝ) / ((T : ℝ) / N)⌋₊ := by
    dsimp only [parabolicCellIdx]
    rw [min_eq_left (NNReal.coe_le_coe.mpr hu.le), min_eq_left (Nat.le_sub_one_of_lt hfl_lt)]
  constructor
  · rw [← NNReal.coe_le_coe, coe_parabolicGridPt, hidx]
    have hfl := Nat.floor_le (div_nonneg u.coe_nonneg hh.le)
    calc
      (⌊(u : ℝ) / ((T : ℝ) / N)⌋₊ : ℝ) * (T : ℝ) / N =
          (⌊(u : ℝ) / ((T : ℝ) / N)⌋₊ : ℝ) * ((T : ℝ) / N) := by ring
      _ ≤ (u : ℝ) := (le_div_iff₀ hh).mp hfl
  · rw [← NNReal.coe_le_coe, coe_parabolicGridPt, hidx]
    have hfl := Nat.lt_floor_add_one ((u : ℝ) / ((T : ℝ) / N))
    have hlt' := (div_lt_iff₀ hh).mp hfl
    linarith [show ((⌊(u : ℝ) / ((T : ℝ) / N)⌋₊ + 1 : ℕ) : ℝ) * (T : ℝ) / N =
      ((⌊(u : ℝ) / ((T : ℝ) / N)⌋₊ : ℝ) + 1) * ((T : ℝ) / N) by push_cast; ring]

/-- For `0 < T`, `0 < N`, and `u ∈ [i * h, (i + 1) * h)` with `i < N`, `parabolicCellIdx = i`. -/
theorem parabolicCellIdx_eq_of_mem_Ico {T : ℝ≥0} (hT : 0 < T) {N i : ℕ} (hi : i < N)
    {u : ℝ≥0} (hlo : parabolicGridPt T N i ≤ u) (hhi : u < parabolicGridPt T N (i + 1)) :
    parabolicCellIdx T N u = i := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  have hN_ne : N ≠ 0 := hN.ne'
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have huT : (u : ℝ) ≤ T := by
    have h1 : parabolicGridPt T N (i + 1) ≤ parabolicGridPt T N N :=
      parabolicGridPt_mono T N (Nat.succ_le_of_lt hi)
    rw [parabolicGridPt_self T hN_ne] at h1
    exact NNReal.coe_le_coe.mpr (hhi.le.trans h1)
  have hmin : min (u : ℝ) (T : ℝ) = u := min_eq_left huT
  have hlow : (i : ℝ) ≤ (u : ℝ) / ((T : ℝ) / N) := by
    rw [le_div_iff₀ hh]
    simpa [coe_parabolicGridPt, mul_div_assoc] using NNReal.coe_le_coe.mpr hlo
  have hupp : (u : ℝ) / ((T : ℝ) / N) < ((i + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hh]
    simpa [coe_parabolicGridPt, mul_div_assoc] using NNReal.coe_lt_coe.mpr hhi
  have hfl : ⌊min (u : ℝ) (T : ℝ) / ((T : ℝ) / N)⌋₊ = i := by
    rw [hmin, Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) hlow)]
    exact ⟨hlow, by exact_mod_cast hupp⟩
  rw [parabolicCellIdx, hfl, min_eq_left (Nat.le_sub_one_of_lt hi)]

/-- At the terminal horizon `T ≤ u`, `parabolicCellIdx T N u = N - 1` when `0 < T` and `0 < N`. -/
theorem parabolicCellIdx_of_ge {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {u : ℝ≥0}
    (hu : T ≤ u) :
    parabolicCellIdx T N u = N - 1 := by
  have hh : (T : ℝ) / N ≠ 0 := (div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)).ne'
  have hmin : min (u : ℝ) (T : ℝ) = T := min_eq_right (NNReal.coe_le_coe.mpr hu)
  have hdiv : (T : ℝ) / ((T : ℝ) / N) = N := by
    field_simp [(NNReal.coe_pos.mpr hT).ne', hh]
  rw [parabolicCellIdx, hmin, hdiv, Nat.floor_natCast, min_eq_right (Nat.sub_le N 1)]

/-- Continuous piecewise parabolic path on `[0, T]` (constant `w0 + √h * ∑_{j < N} g j` on `[T, ∞)`)
constructed from initial value `w0` and normalized cell coefficients `g, g' : ℕ → Ω → ℝ`. -/
def piecewiseParabolicOfCoeffs {Ω : Type*} (T : ℝ≥0) (N : ℕ) (w0 : Ω → ℝ)
    (g g' : ℕ → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  if T = 0 ∨ N = 0 then w0 ω
  else
    let i := parabolicCellIdx T N u
    let h : ℝ := (T : ℝ) / N
    let t₀ : ℝ := (i : ℝ) * h
    let t₁ : ℝ := ((i + 1 : ℕ) : ℝ) * h
    let u' : ℝ := min (u : ℝ) (T : ℝ)
    w0 ω + Real.sqrt h * (∑ j ∈ Finset.range i, g j ω) +
      (u' - t₀) / Real.sqrt h * g i ω +
      Real.sqrt 3 * (u' - t₀) * (t₁ - u') / h ^ (3 / 2 : ℝ) * g' i ω

/-- Definitional expansion of `piecewiseParabolicOfCoeffs`. -/
theorem piecewiseParabolicOfCoeffs_def {Ω : Type*} (T : ℝ≥0) (N : ℕ) (w0 : Ω → ℝ)
    (g g' : ℕ → Ω → ℝ) :
    piecewiseParabolicOfCoeffs T N w0 g g' = fun u ω ↦
      if T = 0 ∨ N = 0 then w0 ω
      else
        let i := parabolicCellIdx T N u
        let h : ℝ := (T : ℝ) / N
        let t₀ : ℝ := (i : ℝ) * h
        let t₁ : ℝ := ((i + 1 : ℕ) : ℝ) * h
        let u' : ℝ := min (u : ℝ) (T : ℝ)
        w0 ω + Real.sqrt h * (∑ j ∈ Finset.range i, g j ω) +
          (u' - t₀) / Real.sqrt h * g i ω +
          Real.sqrt 3 * (u' - t₀) * (t₁ - u') / h ^ (3 / 2 : ℝ) * g' i ω := rfl

/-- Pointwise evaluation of `piecewiseParabolicOfCoeffs`. -/
@[simp, grind =]
theorem piecewiseParabolicOfCoeffs_apply {Ω : Type*} (T : ℝ≥0) (N : ℕ) (w0 : Ω → ℝ)
    (g g' : ℕ → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    piecewiseParabolicOfCoeffs T N w0 g g' u ω =
      if T = 0 ∨ N = 0 then w0 ω
      else
        let i := parabolicCellIdx T N u
        let h : ℝ := (T : ℝ) / N
        let t₀ : ℝ := (i : ℝ) * h
        let t₁ : ℝ := ((i + 1 : ℕ) : ℝ) * h
        let u' : ℝ := min (u : ℝ) (T : ℝ)
        w0 ω + Real.sqrt h * (∑ j ∈ Finset.range i, g j ω) +
          (u' - t₀) / Real.sqrt h * g i ω +
          Real.sqrt 3 * (u' - t₀) * (t₁ - u') / h ^ (3 / 2 : ℝ) * g' i ω := rfl

/-- Formula for `piecewiseParabolicOfCoeffs` on a closed cell `u ∈ [i * h, (i + 1) * h]`. -/
theorem piecewiseParabolicOfCoeffs_of_mem_Icc {Ω : Type*} {T : ℝ≥0} (hT : 0 < T) {N i : ℕ}
    (hi : i < N) (w0 : Ω → ℝ) (g g' : ℕ → Ω → ℝ) {u : ℝ≥0}
    (hlo : parabolicGridPt T N i ≤ u) (hhi : u ≤ parabolicGridPt T N (i + 1)) (ω : Ω) :
    piecewiseParabolicOfCoeffs T N w0 g g' u ω =
      w0 ω + Real.sqrt ((T : ℝ) / N) * (∑ j ∈ Finset.range i, g j ω) +
        ((u : ℝ) - (i : ℝ) * ((T : ℝ) / N)) / Real.sqrt ((T : ℝ) / N) * g i ω +
        Real.sqrt 3 * ((u : ℝ) - (i : ℝ) * ((T : ℝ) / N)) *
          (((i + 1 : ℕ) : ℝ) * ((T : ℝ) / N) - (u : ℝ)) /
          ((T : ℝ) / N) ^ (3 / 2 : ℝ) * g' i ω := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  have hT_ne : T ≠ 0 := hT.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have huT : (u : ℝ) ≤ T := by
    have h1 : parabolicGridPt T N (i + 1) ≤ parabolicGridPt T N N :=
      parabolicGridPt_mono T N (Nat.succ_le_of_lt hi)
    rw [parabolicGridPt_self T hN_ne] at h1
    exact NNReal.coe_le_coe.mpr (hhi.trans h1)
  have hmin : min (u : ℝ) (T : ℝ) = u := min_eq_left huT
  rcases hhi.eq_or_lt with rfl | hlt
  · by_cases hi1 : i + 1 < N
    · have hidx : parabolicCellIdx T N (parabolicGridPt T N (i + 1)) = i + 1 :=
        parabolicCellIdx_eq_of_mem_Ico hT hi1 le_rfl (parabolicGridPt_lt_succ hT hN (i + 1))
      rw [piecewiseParabolicOfCoeffs_apply]
      split_ifs with hbad
      · exact absurd hbad (not_or.mpr ⟨hT_ne, hN_ne⟩)
      dsimp only
      rw [hidx, hmin]
      have hpos : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
      have hsq : Real.sqrt ((T : ℝ) / N) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hpt : (parabolicGridPt T N (i + 1) : ℝ) = ((i + 1 : ℕ) : ℝ) * ((T : ℝ) / N) := by
        simp [coe_parabolicGridPt, mul_div_assoc]
      rw [hpt]
      simp only [sub_self, zero_div, zero_mul, mul_zero, add_zero, Finset.sum_range_succ, mul_add]
      have hdiff : ((i + 1 : ℕ) : ℝ) * ((T : ℝ) / N) - (i : ℝ) * ((T : ℝ) / N) =
          (T : ℝ) / N := by
        push_cast; ring
      have hsq' : (T : ℝ) / N / Real.sqrt ((T : ℝ) / N) = Real.sqrt ((T : ℝ) / N) := by
        rw [div_eq_iff hsq, ← sq, Real.sq_sqrt hpos.le]
      rw [hdiff, hsq']
      ring
    · have hi_eq : i = N - 1 := by omega
      have hpt : parabolicGridPt T N (i + 1) = T := by
        rw [hi_eq, Nat.sub_add_cancel hN, parabolicGridPt_self T hN_ne]
      have hidx : parabolicCellIdx T N (parabolicGridPt T N (i + 1)) = i := by
        rw [hpt, parabolicCellIdx_of_ge hT hN le_rfl, hi_eq]
      rw [piecewiseParabolicOfCoeffs_apply]
      split_ifs with hbad
      · exact absurd hbad (not_or.mpr ⟨hT_ne, hN_ne⟩)
      dsimp only
      rw [hidx, hmin]
  · have hidx : parabolicCellIdx T N u = i := parabolicCellIdx_eq_of_mem_Ico hT hi hlo hlt
    rw [piecewiseParabolicOfCoeffs_apply]
    split_ifs with hbad
    · exact absurd hbad (not_or.mpr ⟨hT_ne, hN_ne⟩)
    dsimp only
    rw [hidx, hmin]

/-- Grid-node evaluation of `piecewiseParabolicOfCoeffs`: for every `j ≤ N`, the value at
`parabolicGridPt T N j` is `w0 ω + √((T : ℝ) / N) * ∑ m ∈ Finset.range j, g m ω`. -/
theorem piecewiseParabolicOfCoeffs_gridPt {Ω : Type*} {T : ℝ≥0} (hT : 0 < T) {N : ℕ}
    (hN : 0 < N) (w0 : Ω → ℝ) (g g' : ℕ → Ω → ℝ) {j : ℕ} (hj : j ≤ N) (ω : Ω) :
    piecewiseParabolicOfCoeffs T N w0 g g' (parabolicGridPt T N j) ω =
      w0 ω + Real.sqrt ((T : ℝ) / N) * (∑ m ∈ Finset.range j, g m ω) := by
  rcases hj.eq_or_lt with rfl | hlt
  · have hm : j - 1 < j := Nat.sub_lt hN Nat.one_pos
    have hlo : parabolicGridPt T j (j - 1) ≤ parabolicGridPt T j j :=
      parabolicGridPt_mono T j (Nat.sub_le j 1)
    rw [piecewiseParabolicOfCoeffs_of_mem_Icc hT hm w0 g g' hlo (by rw [Nat.sub_add_cancel hN]) ω]
    have hpos : 0 < (T : ℝ) / j := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
    have hsqrt : Real.sqrt ((T : ℝ) / j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hpt1 : (parabolicGridPt T j j : ℝ) = (j : ℝ) * ((T : ℝ) / j) := by
      simp [coe_parabolicGridPt, mul_div_assoc]
    have hpt2 : (parabolicGridPt T j j : ℝ) - ((j - 1 : ℕ) : ℝ) * ((T : ℝ) / j) =
        (T : ℝ) / j := by
      rw [hpt1, Nat.cast_sub hN, Nat.cast_one]; ring
    have hzero : ((j - 1 + 1 : ℕ) : ℝ) * ((T : ℝ) / j) - (parabolicGridPt T j j : ℝ) = 0 := by
      rw [Nat.sub_add_cancel hN, hpt1, sub_self]
    rw [hzero, mul_zero, zero_div, zero_mul, add_zero, hpt2]
    have hsq : ((T : ℝ) / j) / Real.sqrt ((T : ℝ) / j) = Real.sqrt ((T : ℝ) / j) := by
      rw [div_eq_iff hsqrt, ← sq, Real.sq_sqrt hpos.le]
    rw [hsq, add_assoc, ← mul_add, ← Finset.sum_range_succ, Nat.sub_add_cancel hN]
  · have hlt' : parabolicGridPt T N j < parabolicGridPt T N (j + 1) :=
      parabolicGridPt_lt_succ hT hN j
    rw [piecewiseParabolicOfCoeffs_of_mem_Icc hT hlt w0 g g' le_rfl hlt'.le ω]
    have hpt : (parabolicGridPt T N j : ℝ) = (j : ℝ) * ((T : ℝ) / N) := by
      simp [coe_parabolicGridPt, mul_div_assoc]
    simp [hpt]

/-- For `T ≤ u`, `piecewiseParabolicOfCoeffs` is constant and equal to its terminal value at `T`.
-/
theorem piecewiseParabolicOfCoeffs_of_ge {Ω : Type*} {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (w0 : Ω → ℝ) (g g' : ℕ → Ω → ℝ) {u : ℝ≥0} (hu : T ≤ u) (ω : Ω) :
    piecewiseParabolicOfCoeffs T N w0 g g' u ω =
      w0 ω + Real.sqrt ((T : ℝ) / N) * (∑ m ∈ Finset.range N, g m ω) := by
  have hT_ne : T ≠ 0 := hT.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have hmin : min (u : ℝ) (T : ℝ) = T := min_eq_right (NNReal.coe_le_coe.mpr hu)
  rw [piecewiseParabolicOfCoeffs_apply]
  split_ifs with hbad
  · exact absurd hbad (not_or.mpr ⟨hT_ne, hN_ne⟩)
  dsimp only
  rw [parabolicCellIdx_of_ge hT hN hu, hmin]
  have hpos : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hsqrt : Real.sqrt ((T : ℝ) / N) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hN1 : ((N - 1 + 1 : ℕ) : ℝ) * ((T : ℝ) / N) - (T : ℝ) = 0 := by
    rw [Nat.sub_add_cancel hN]
    field_simp [Nat.cast_ne_zero.mpr hN_ne]; ring
  have hdiff : (T : ℝ) - ((N - 1 : ℕ) : ℝ) * ((T : ℝ) / N) = (T : ℝ) / N := by
    rw [Nat.cast_sub hN, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr hN_ne]; ring
  have hsq : ((T : ℝ) / N) / Real.sqrt ((T : ℝ) / N) = Real.sqrt ((T : ℝ) / N) := by
    rw [div_eq_iff hsqrt, ← sq, Real.sq_sqrt hpos.le]
  rw [hN1, mul_zero, zero_div, zero_mul, add_zero, hdiff, hsq, add_assoc,
    ← mul_add, ← Finset.sum_range_succ, Nat.sub_add_cancel hN]

/-- Pathwise sample continuity of `piecewiseParabolicOfCoeffs` on all of `ℝ≥0`. -/
theorem continuous_piecewiseParabolicOfCoeffs {Ω : Type*} (T : ℝ≥0) (N : ℕ) (w0 : Ω → ℝ)
    (g g' : ℕ → Ω → ℝ) (ω : Ω) :
    Continuous (fun u : ℝ≥0 ↦ piecewiseParabolicOfCoeffs T N w0 g g' u ω) := by
  by_cases hTN : T = 0 ∨ N = 0
  · have hconst : (fun u : ℝ≥0 ↦ piecewiseParabolicOfCoeffs T N w0 g g' u ω) = fun _ ↦ w0 ω := by
      ext u; simp [piecewiseParabolicOfCoeffs_apply, hTN]
    rw [hconst]
    exact continuous_const
  rcases not_or.mp hTN with ⟨hT0, hN0⟩
  have hT : 0 < T := pos_iff_ne_zero.mpr hT0
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  have hcell (i : ℕ) (hi : i < N) :
      ContinuousOn (fun u : ℝ≥0 ↦ piecewiseParabolicOfCoeffs T N w0 g g' u ω)
        (Icc (parabolicGridPt T N i) (parabolicGridPt T N (i + 1))) := by
    let f : ℝ≥0 → ℝ := fun u ↦
      w0 ω + Real.sqrt ((T : ℝ) / N) * (∑ j ∈ Finset.range i, g j ω) +
        ((u : ℝ) - (i : ℝ) * ((T : ℝ) / N)) / Real.sqrt ((T : ℝ) / N) * g i ω +
        Real.sqrt 3 * ((u : ℝ) - (i : ℝ) * ((T : ℝ) / N)) *
          (((i + 1 : ℕ) : ℝ) * ((T : ℝ) / N) - (u : ℝ)) /
          ((T : ℝ) / N) ^ (3 / 2 : ℝ) * g' i ω
    have hf : Continuous f := by dsimp only [f]; fun_prop
    refine hf.continuousOn.congr fun u hu ↦ ?_
    exact piecewiseParabolicOfCoeffs_of_mem_Icc hT hi w0 g g' hu.1 hu.2 ω
  have htail : ContinuousOn (fun u : ℝ≥0 ↦ piecewiseParabolicOfCoeffs T N w0 g g' u ω)
      (Ici T) := by
    refine (continuousOn_const (c :=
      w0 ω + Real.sqrt ((T : ℝ) / N) * (∑ m ∈ Finset.range N, g m ω))).congr fun u hu ↦ ?_
    exact piecewiseParabolicOfCoeffs_of_ge hT hN w0 g g' hu ω
  have hprefix : ∀ k ≤ N,
      ContinuousOn (fun u : ℝ≥0 ↦ piecewiseParabolicOfCoeffs T N w0 g g' u ω)
        (Icc 0 (parabolicGridPt T N k)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [parabolicGridPt_zero, Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have hm : m ≤ N := Nat.le_of_succ_le hk
      have hle : (0 : ℝ≥0) ≤ parabolicGridPt T N m := bot_le
      have hle2 : parabolicGridPt T N m ≤ parabolicGridPt T N (m + 1) :=
        parabolicGridPt_mono T N (Nat.le_succ m)
      have hunion := (ih hm).union_of_isClosed (hcell m hk) isClosed_Icc isClosed_Icc
      simpa only [Icc_union_Icc_eq_Icc hle hle2] using hunion
  have hIccT : ContinuousOn (fun u : ℝ≥0 ↦ piecewiseParabolicOfCoeffs T N w0 g g' u ω)
      (Icc 0 T) := by
    simpa only [parabolicGridPt_self T hN0] using hprefix N le_rfl
  have hfull : ContinuousOn (fun u : ℝ≥0 ↦ piecewiseParabolicOfCoeffs T N w0 g g' u ω)
      (Icc 0 T ∪ Ici T) :=
    ContinuousOn.union_of_isClosed hIccT htail isClosed_Icc isClosed_Ici
  have huniv : (Icc (0 : ℝ≥0) T ∪ Ici T) = univ := by
    ext u
    simp only [mem_union, mem_Icc, zero_le, true_and, mem_Ici, mem_univ, iff_true]
    exact le_total u T
  rw [huniv] at hfull
  exact continuousOn_univ.mp hfull

/-- Normalized cell Brownian increment `(W (t_{i+1}) - W (t_i)) / √(T / N)`. -/
def parabolicStdInc {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) (ω : Ω) : ℝ :=
  (W (parabolicGridPt T N (i + 1)) ω - W (parabolicGridPt T N i) ω) / Real.sqrt ((T : ℝ) / N)

/-- Normalized cell parabolic tilt `√12 * H_{t_i, t_{i+1}}(W) / √(T / N)`. -/
def parabolicStdTilt {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt 12 * parabolicTilt W (parabolicGridPt T N i) (parabolicGridPt T N (i + 1)) ω /
    Real.sqrt ((T : ℝ) / N)

/-- Definitional expansion of `parabolicStdInc`. -/
theorem parabolicStdInc_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) :
    parabolicStdInc W T N i = fun ω ↦
      (W (parabolicGridPt T N (i + 1)) ω - W (parabolicGridPt T N i) ω) /
        Real.sqrt ((T : ℝ) / N) := rfl

/-- Definitional expansion of `parabolicStdTilt`. -/
theorem parabolicStdTilt_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) :
    parabolicStdTilt W T N i = fun ω ↦
      Real.sqrt 12 * parabolicTilt W (parabolicGridPt T N i) (parabolicGridPt T N (i + 1)) ω /
        Real.sqrt ((T : ℝ) / N) := rfl

/-- Piecewise parabolic approximation of a process `W` on `[0, T]` with `N` uniform cells. -/
def piecewiseParabolic {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N : ℕ)
    (u : ℝ≥0) (ω : Ω) : ℝ :=
  piecewiseParabolicOfCoeffs T N (W 0) (parabolicStdInc W T N) (parabolicStdTilt W T N) u ω

/-- Definitional expansion of `piecewiseParabolic`. -/
theorem piecewiseParabolic_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N : ℕ) :
    piecewiseParabolic W T N =
      piecewiseParabolicOfCoeffs T N (W 0) (parabolicStdInc W T N) (parabolicStdTilt W T N) :=
  rfl

/-- Sample path continuity of `piecewiseParabolic W T N` on `ℝ≥0` for every path `ω`. -/
theorem continuous_piecewiseParabolic {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N : ℕ) (ω : Ω) :
    Continuous (fun u : ℝ≥0 ↦ piecewiseParabolic W T N u ω) :=
  continuous_piecewiseParabolicOfCoeffs T N (W 0) (parabolicStdInc W T N)
    (parabolicStdTilt W T N) ω

/-- On any cell `[t_i, t_{i+1}]` (`i < N`), `piecewiseParabolic W T N u ω` equals
`parabolicApprox W t_i t_{i+1} u ω`. -/
theorem piecewiseParabolic_of_mem_Icc {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} (hT : 0 < T)
    {N i : ℕ} (hi : i < N) {u : ℝ≥0}
    (hlo : parabolicGridPt T N i ≤ u) (hhi : u ≤ parabolicGridPt T N (i + 1)) (ω : Ω) :
    piecewiseParabolic W T N u ω =
      parabolicApprox W (parabolicGridPt T N i) (parabolicGridPt T N (i + 1)) u ω := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  have hN_ne : N ≠ 0 := hN.ne'
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hsqrt : Real.sqrt ((T : ℝ) / N) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hlt : parabolicGridPt T N i < parabolicGridPt T N (i + 1) :=
    parabolicGridPt_lt_succ hT hN i
  have hdiff : (parabolicGridPt T N (i + 1) : ℝ) - (parabolicGridPt T N i : ℝ) = (T : ℝ) / N :=
    coe_parabolicGridPt_sub T hN_ne i
  have hsum : W 0 ω + Real.sqrt ((T : ℝ) / N) *
      (∑ j ∈ Finset.range i, parabolicStdInc W T N j ω) = W (parabolicGridPt T N i) ω := by
    have hterm (j : ℕ) : Real.sqrt ((T : ℝ) / N) * parabolicStdInc W T N j ω =
        W (parabolicGridPt T N (j + 1)) ω - W (parabolicGridPt T N j) ω := by
      simp only [parabolicStdInc_def]
      exact mul_div_cancel₀ _ hsqrt
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k ↦ W (parabolicGridPt T N k) ω) i, parabolicGridPt_zero]
    ring
  rw [piecewiseParabolic_def, piecewiseParabolicOfCoeffs_of_mem_Icc hT hi _ _ _ hlo hhi ω,
    parabolicApprox_eq_std W hlt u ω, hsum, hdiff]
  simp only [coe_parabolicGridPt, mul_div_assoc, parabolicStdInc_def, parabolicStdTilt_def]

/-- Grid-node agreement
`piecewiseParabolic W T N (parabolicGridPt T N j) ω = W (parabolicGridPt T N j) ω`
for all `j ≤ N`. -/
theorem piecewiseParabolic_gridPt {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j ≤ N) (ω : Ω) :
    piecewiseParabolic W T N (parabolicGridPt T N j) ω = W (parabolicGridPt T N j) ω := by
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hsqrt : Real.sqrt ((T : ℝ) / N) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  rw [piecewiseParabolic_def, piecewiseParabolicOfCoeffs_gridPt hT hN _ _ _ hj ω]
  have hterm (m : ℕ) : Real.sqrt ((T : ℝ) / N) * parabolicStdInc W T N m ω =
      W (parabolicGridPt T N (m + 1)) ω - W (parabolicGridPt T N m) ω := by
    simp only [parabolicStdInc_def]
    exact mul_div_cancel₀ _ hsqrt
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun k ↦ W (parabolicGridPt T N k) ω) j, parabolicGridPt_zero]
  ring

/-- For `T ≤ u`, `piecewiseParabolic W T N u ω = W T ω` whenever `0 < T` and `0 < N`. -/
theorem piecewiseParabolic_of_ge {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) {u : ℝ≥0} (hu : T ≤ u) (ω : Ω) :
    piecewiseParabolic W T N u ω = W T ω := by
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hsqrt : Real.sqrt ((T : ℝ) / N) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  rw [piecewiseParabolic_def, piecewiseParabolicOfCoeffs_of_ge hT hN _ _ _ hu ω]
  have hterm (m : ℕ) : Real.sqrt ((T : ℝ) / N) * parabolicStdInc W T N m ω =
      W (parabolicGridPt T N (m + 1)) ω - W (parabolicGridPt T N m) ω := by
    simp only [parabolicStdInc_def]
    exact mul_div_cancel₀ _ hsqrt
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun k ↦ W (parabolicGridPt T N k) ω) N, parabolicGridPt_zero,
    parabolicGridPt_self T hN.ne']
  ring

/-- Exact cell-integral agreement of `piecewiseParabolic W T N` with `W` on each cell
`[t_i, t_{i+1}]` (`i < N`). -/
theorem integral_piecewiseParabolic_cell {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T)
    {N i : ℕ} (hi : i < N) {ω : Ω}
    (hint : IntervalIntegrable (fun u : ℝ ↦ W u.toNNReal ω) volume
      (parabolicGridPt T N i : ℝ) (parabolicGridPt T N (i + 1) : ℝ)) :
    (∫ u in (parabolicGridPt T N i : ℝ)..(parabolicGridPt T N (i + 1) : ℝ),
        piecewiseParabolic W T N u.toNNReal ω) =
      ∫ u in (parabolicGridPt T N i : ℝ)..(parabolicGridPt T N (i + 1) : ℝ),
        W u.toNNReal ω := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  have hlt : parabolicGridPt T N i < parabolicGridPt T N (i + 1) :=
    parabolicGridPt_lt_succ hT hN i
  have hcongr : EqOn
      (fun u : ℝ ↦ piecewiseParabolic W T N u.toNNReal ω)
      (fun u : ℝ ↦ parabolicApprox W (parabolicGridPt T N i) (parabolicGridPt T N (i + 1)) u ω)
      (uIcc (parabolicGridPt T N i : ℝ) (parabolicGridPt T N (i + 1) : ℝ)) := by
    intro u hu
    rw [uIcc_of_le (NNReal.coe_le_coe.mpr hlt.le)] at hu
    have hu_nn : 0 ≤ u := (NNReal.coe_nonneg _).trans hu.1
    have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu_nn
    have hlo : parabolicGridPt T N i ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, hu_coe]; exact hu.1
    have hhi : u.toNNReal ≤ parabolicGridPt T N (i + 1) := by
      rw [← NNReal.coe_le_coe, hu_coe]; exact hu.2
    dsimp only
    rw [piecewiseParabolic_of_mem_Icc W hT hi hlo hhi ω, hu_coe]
  rw [intervalIntegral.integral_congr hcongr]
  exact integral_parabolicApprox hlt hint

/-- Canonical continuous path in `C(unitInterval, ℝ)` reconstructed on `[0, 1]` from initial
value `w0` and normalized cell coefficients `(g, g') : (Fin N → ℝ) × (Fin N → ℝ)`. -/
def parabolicUnitPath {N : ℕ} (w0 : ℝ) (g g' : Fin N → ℝ) : C(unitInterval, ℝ) :=
  unitIntervalRestrict
    (piecewiseParabolicOfCoeffs 1 N (fun _ : Unit ↦ w0)
      (fun i _ ↦ if hi : i < N then g ⟨i, hi⟩ else 0)
      (fun i _ ↦ if hi : i < N then g' ⟨i, hi⟩ else 0))
    (fun _ ↦ continuous_piecewiseParabolicOfCoeffs 1 N _ _ _ ()) ()

/-- Pointwise evaluation of `parabolicUnitPath`. -/
@[simp, grind =]
theorem parabolicUnitPath_apply {N : ℕ} (w0 : ℝ) (g g' : Fin N → ℝ) (t : unitInterval) :
    parabolicUnitPath w0 g g' t =
      piecewiseParabolicOfCoeffs 1 N (fun _ : Unit ↦ w0)
        (fun i _ ↦ if hi : i < N then g ⟨i, hi⟩ else 0)
        (fun i _ ↦ if hi : i < N then g' ⟨i, hi⟩ else 0) ⟨t.val, t.property.1⟩ () := by
  rw [parabolicUnitPath, unitIntervalRestrict_apply]

/-- Borel measurability of `p ↦ parabolicUnitPath w0 p.1 p.2` on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
@[fun_prop]
theorem measurable_parabolicUnitPath (N : ℕ) (w0 : ℝ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ parabolicUnitPath w0 p.1 p.2) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  let u : ℝ≥0 := ⟨t.val, t.property.1⟩
  have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ parabolicUnitPath w0 p.1 p.2 t) =
      fun p ↦ piecewiseParabolicOfCoeffs 1 N (fun _ : Unit ↦ w0)
        (fun i _ ↦ if hi : i < N then p.1 ⟨i, hi⟩ else 0)
        (fun i _ ↦ if hi : i < N then p.2 ⟨i, hi⟩ else 0) u () := by
    ext p; exact parabolicUnitPath_apply w0 p.1 p.2 t
  rw [heq]
  change Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
    if (1 : ℝ≥0) = 0 ∨ N = 0 then w0
    else
      let i := parabolicCellIdx 1 N u
      let h : ℝ := (1 : ℝ) / N
      let t₀ : ℝ := (i : ℝ) * h
      let t₁ : ℝ := ((i + 1 : ℕ) : ℝ) * h
      let u' : ℝ := min (u : ℝ) (1 : ℝ)
      w0 + Real.sqrt h * (∑ j ∈ Finset.range i, if hj : j < N then p.1 ⟨j, hj⟩ else 0) +
        (u' - t₀) / Real.sqrt h * (if hi : i < N then p.1 ⟨i, hi⟩ else 0) +
        Real.sqrt 3 * (u' - t₀) * (t₁ - u') / h ^ (3 / 2 : ℝ) *
          (if hi : i < N then p.2 ⟨i, hi⟩ else 0)
  split_ifs
  · exact measurable_const
  · fun_prop

/-! ### Pathwise two-level fine/coarse decompositions -/

/-- Pathwise decomposition of a coarse Brownian increment `W (t_{i+1}) - W (t_i)` into fine
increments on `N' = N * q` subintervals. -/
theorem coarseIncrement_eq_sum_fineIncrement {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    {N q : ℕ} (hq : q ≠ 0) (i : ℕ) (ω : Ω) :
    W (parabolicGridPt T N (i + 1)) ω - W (parabolicGridPt T N i) ω =
      ∑ j ∈ Finset.range q,
        (W (parabolicGridPt T (N * q) (i * q + j + 1)) ω -
          W (parabolicGridPt T (N * q) (i * q + j)) ω) := by
  have hsum := Finset.sum_range_sub
    (fun j ↦ W (parabolicGridPt T (N * q) (i * q + j)) ω) q
  have h0 : parabolicGridPt T (N * q) (i * q + 0) = parabolicGridPt T N i := by
    simpa only [add_zero] using parabolicGridPt_fine_zero T N hq i
  have hq' : parabolicGridPt T (N * q) (i * q + q) = parabolicGridPt T N (i + 1) := by
    have hidx : i * q + q = (i + 1) * q := by ring
    rw [hidx, parabolicGridPt_fine_zero T N hq (i + 1)]
  rw [h0, hq'] at hsum
  simpa only [add_assoc] using hsum.symm

/-- Auxiliary summation identity `∑ j < q, ∑ m < j, f m = ∑ m < q, (q - 1 - m : ℝ) * f m`. -/
private lemma sum_range_sum_range_lt (q : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range q, ∑ m ∈ Finset.range j, f m =
      ∑ m ∈ Finset.range q, ((q - 1 - m : ℕ) : ℝ) * f m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m ≤ q - 1 := by
      have : m < q := Finset.mem_range.mp hm
      omega
    have hq_pos : 1 ≤ q := Nat.one_le_of_lt (Finset.mem_range.mp hm)
    have hsub : q - m = q - 1 - m + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    ring

/-- Pathwise decomposition of the coarse centered integral
`∫ u in t_i..t_{i+1}, (W u.toNNReal ω - W t_i ω)` into fine increments `δW_i^j` and fine
parabolic tilts `H_i^j` whenever `W · ω` is continuous. -/
theorem coarseIntegral_eq_sum_fine {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T)
    {N q : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (i : ℕ) {ω : Ω}
    (hcont : Continuous (fun u ↦ W u ω)) :
    (∫ u in (parabolicGridPt T N i : ℝ)..(parabolicGridPt T N (i + 1) : ℝ),
        (W u.toNNReal ω - W (parabolicGridPt T N i) ω)) =
      ((T : ℝ) / (N * q)) * ∑ j ∈ Finset.range q,
        (parabolicTilt W (parabolicGridPt T (N * q) (i * q + j))
            (parabolicGridPt T (N * q) (i * q + j + 1)) ω +
          ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) *
            (W (parabolicGridPt T (N * q) (i * q + j + 1)) ω -
              W (parabolicGridPt T (N * q) (i * q + j)) ω)) := by
  let h' : ℝ := (T : ℝ) / (N * q)
  let s : ℕ → ℝ≥0 := fun j ↦ parabolicGridPt T (N * q) (i * q + j)
  let δW : ℕ → ℝ := fun j ↦ W (s (j + 1)) ω - W (s j) ω
  let H : ℕ → ℝ := fun j ↦ parabolicTilt W (s j) (s (j + 1)) ω
  have hNq : N * q ≠ 0 := Nat.mul_ne_zero hN hq
  have hh' : h' ≠ 0 := by
    have : (0 : ℝ) < (T : ℝ) / ((N : ℝ) * (q : ℝ)) :=
      div_pos (NNReal.coe_pos.mpr hT)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)))
    exact this.ne'
  have hs0 : s 0 = parabolicGridPt T N i := by
    simpa only [s, add_zero] using parabolicGridPt_fine_zero T N hq i
  have hsq : s q = parabolicGridPt T N (i + 1) := by
    have hidx : i * q + q = (i + 1) * q := by ring
    dsimp only [s]
    rw [hidx, parabolicGridPt_fine_zero T N hq (i + 1)]
  have hstep (j : ℕ) : (s (j + 1) : ℝ) - (s j : ℝ) = h' := by
    simpa [s, h', Nat.cast_mul, add_assoc] using coe_parabolicGridPt_sub T hNq (i * q + j)
  have hint_sub (j : ℕ) :
      (∫ u in (s j : ℝ)..(s (j + 1) : ℝ), (W u.toNNReal ω - W (s 0) ω)) =
        h' * H j + h' / 2 * δW j + h' * ∑ m ∈ Finset.range j, δW m := by
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ W u.toNNReal ω - W (s j) ω) volume
        (s j : ℝ) (s (j + 1) : ℝ) :=
      ((hcont.comp continuous_real_toNNReal).sub continuous_const).intervalIntegrable _ _
    have heq : (fun u : ℝ ↦ W u.toNNReal ω - W (s 0) ω) =
        fun u ↦ (W u.toNNReal ω - W (s j) ω) + (W (s j) ω - W (s 0) ω) := by
      ext u; ring
    rw [heq, intervalIntegral.integral_add hint1 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hstep j]
    have htele : W (s j) ω - W (s 0) ω = ∑ m ∈ Finset.range j, δW m := by
      simpa only [δW] using (Finset.sum_range_sub (fun m ↦ W (s m) ω) j).symm
    have hH : (∫ u in (s j : ℝ)..(s (j + 1) : ℝ), (W u.toNNReal ω - W (s j) ω)) =
        h' * H j + h' / 2 * δW j := by
      simp only [H, parabolicTilt_apply, δW, hstep j]
      field_simp [hh']
      ring
    rw [hH, htele]
  have hsplit : (∫ u in (s 0 : ℝ)..(s q : ℝ), (W u.toNNReal ω - W (s 0) ω)) =
      ∑ j ∈ Finset.range q, ∫ u in (s j : ℝ)..(s (j + 1) : ℝ), (W u.toNNReal ω - W (s 0) ω) := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j ↦ (s j : ℝ))
      (f := fun u : ℝ ↦ W u.toNNReal ω - W (s 0) ω) (n := q) fun j _ ↦
      ((hcont.comp continuous_real_toNNReal).sub continuous_const).intervalIntegrable _ _
    exact this.symm
  rw [← hs0, ← hsq, hsplit]
  simp_rw [hint_sub]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_range_sum_range_lt]
  have hrhs_split :
      ((T : ℝ) / (N * q)) * ∑ j ∈ Finset.range q,
          (parabolicTilt W (parabolicGridPt T (N * q) (i * q + j))
              (parabolicGridPt T (N * q) (i * q + j + 1)) ω +
            ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) *
              (W (parabolicGridPt T (N * q) (i * q + j + 1)) ω -
                W (parabolicGridPt T (N * q) (i * q + j)) ω)) =
        h' * ∑ j ∈ Finset.range q, H j +
          h' * ∑ j ∈ Finset.range q, ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * δW j := by
    rw [Finset.sum_add_distrib, mul_add]
    rfl
  rw [hrhs_split]
  have htail_eq :
      h' / 2 * ∑ j ∈ Finset.range q, δW j +
          h' * ∑ m ∈ Finset.range q, ((q - 1 - m : ℕ) : ℝ) * δW m =
        h' * ∑ j ∈ Finset.range q, ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * δW j := by
    have hmul : h' / 2 * ∑ j ∈ Finset.range q, δW j =
        h' * ∑ j ∈ Finset.range q, (1 / 2 : ℝ) * δW j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (h' * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj_lt : j < q := Finset.mem_range.mp hj
    have hsub_cast : ((q - 1 - j : ℕ) : ℝ) = (q : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub_cast]
    ring
  linarith

/-- Pathwise decomposition of the coarse parabolic tilt `H_{t_i, t_{i+1}}(W)` into fine
normalized increments `g_i^j` and fine normalized parabolic adjustments `f_i^j`. -/
theorem coarseTilt_eq_sum_fine {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T)
    {N q : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (i : ℕ) {ω : Ω}
    (hcont : Continuous (fun u ↦ W u ω)) :
    parabolicTilt W (parabolicGridPt T N i) (parabolicGridPt T N (i + 1)) ω =
      (Real.sqrt ((T : ℝ) / (N * q)) / 2) *
        (∑ j ∈ Finset.range q,
          (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
            parabolicStdInc W T (N * q) (i * q + j) ω +
          (1 / (Real.sqrt 3 * q)) * ∑ j ∈ Finset.range q,
            parabolicStdTilt W T (N * q) (i * q + j) ω) := by
  have hh' : 0 < (T : ℝ) / ((N : ℝ) * (q : ℝ)) :=
    div_pos (NNReal.coe_pos.mpr hT)
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)))
  have hh : 0 < (T : ℝ) / N :=
    div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hsqrt : Real.sqrt ((T : ℝ) / ((N : ℝ) * (q : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hh').ne'
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hstep : (parabolicGridPt T N (i + 1) : ℝ) - (parabolicGridPt T N i : ℝ) = (T : ℝ) / N :=
    coe_parabolicGridPt_sub T hN i
  rw [parabolicTilt_apply, hstep, coarseIncrement_eq_sum_fineIncrement W T hq i ω,
    coarseIntegral_eq_sum_fine hT hN hq i hcont]
  have hterm_inc (j : ℕ) :
      W (parabolicGridPt T (N * q) (i * q + j + 1)) ω -
        W (parabolicGridPt T (N * q) (i * q + j)) ω =
      Real.sqrt ((T : ℝ) / ((N : ℝ) * (q : ℝ))) * parabolicStdInc W T (N * q) (i * q + j) ω := by
    simp only [parabolicStdInc_def, Nat.cast_mul, add_assoc]
    exact (mul_div_cancel₀ _ hsqrt).symm
  have hterm_tilt (j : ℕ) :
      parabolicTilt W (parabolicGridPt T (N * q) (i * q + j))
          (parabolicGridPt T (N * q) (i * q + j + 1)) ω =
        (Real.sqrt ((T : ℝ) / ((N : ℝ) * (q : ℝ))) / (2 * Real.sqrt 3)) *
          parabolicStdTilt W T (N * q) (i * q + j) ω := by
    simp only [parabolicStdTilt_def, Nat.cast_mul, add_assoc, h12]
    field_simp [hsqrt, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  simp_rw [hterm_inc, hterm_tilt, Finset.sum_add_distrib]
  have hsum_tilt :
      ∑ x ∈ Finset.range q, (Real.sqrt ((T : ℝ) / ((N : ℝ) * (q : ℝ))) / (2 * Real.sqrt 3)) *
          parabolicStdTilt W T (N * q) (i * q + x) ω =
        (Real.sqrt ((T : ℝ) / ((N : ℝ) * (q : ℝ))) / (2 * Real.sqrt 3)) *
          ∑ x ∈ Finset.range q, parabolicStdTilt W T (N * q) (i * q + x) ω :=
    (Finset.mul_sum _ _ _).symm
  have hsum_inc :
      ∑ x ∈ Finset.range q, ((q : ℝ) + 1 / 2 - ((x : ℝ) + 1)) *
          (Real.sqrt ((T : ℝ) / ((N : ℝ) * (q : ℝ))) *
            parabolicStdInc W T (N * q) (i * q + x) ω) =
        Real.sqrt ((T : ℝ) / ((N : ℝ) * (q : ℝ))) * ∑ x ∈ Finset.range q,
          ((q : ℝ) + 1 / 2 - ((x : ℝ) + 1)) * parabolicStdInc W T (N * q) (i * q + x) ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_tilt, hsum_inc]
  have hrhs : ∑ j ∈ Finset.range q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
        parabolicStdInc W T (N * q) (i * q + j) ω =
      (2 / (q : ℝ)) * ∑ j ∈ Finset.range q,
        ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * parabolicStdInc W T (N * q) (i * q + j) ω -
      ∑ j ∈ Finset.range q, parabolicStdInc W T (N * q) (i * q + j) ω := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hq_pos.ne']
    ring
  rw [hrhs]
  have hdiv : ((T : ℝ) / ((N : ℝ) * (q : ℝ))) / ((T : ℝ) / N) = 1 / (q : ℝ) := by
    field_simp [hh.ne', hq_pos.ne']
  rw [mul_div_right_comm ((T : ℝ) / ((N : ℝ) * (q : ℝ))), hdiv]
  field_simp [hq_pos.ne', hsqrt, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have hinv : ((N : ℝ) * (q : ℝ))⁻¹ = (q : ℝ)⁻¹ * (N : ℝ)⁻¹ := by
    rw [mul_inv, mul_comm]
  rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv, hinv]
  ring

end ProbabilityTheory

