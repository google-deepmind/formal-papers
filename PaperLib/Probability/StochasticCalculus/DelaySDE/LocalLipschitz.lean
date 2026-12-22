module

public import PaperLib.Probability.StochasticCalculus.DelaySDE.Basic
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import Mathlib.Probability.Process.Stopping

import PaperLib.Probability.StochasticCalculus.DelaySDE.PathwiseUniqueness
import PaperLib.Probability.StochasticCalculus.DelaySDE.PicardExistence
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Patching

/-!
# Locally Lipschitz Delay SDEs: Radial Truncation, Exit Stopping, and Uniqueness

This module develops locally Lipschitz multidimensional stochastic differential delay equations
(SDDEs) in `EuclideanSpace ℝ d`:

1. **Radial ball projection**: `ProbabilityTheory.radialBallProj` onto closed balls of radius
   `R ≥ 0` in any real normed space, with `2`-Lipschitz continuity and ball-preserving bounds.
2. **Locally Lipschitz coefficients and radial truncation**:
   `ProbabilityTheory.IsLocallyLipschitzDelaySDECoeff` (with joint continuity of `b` and `σ`) and
   `ProbabilityTheory.isMultiLipschitzBoundDelaySDECoeff_radialBallProj`.
3. **Gated ball-exit stopping times and ambient null-augmentation**:
   `ProbabilityTheory.gatedBallExitTime`, its stopping-time, norm-bound, and exhaustion API, and
   `ProbabilityTheory.IsMultiBrownianDelaySDESolution.ambientNullAugmentation`.
4. **Global pathwise uniqueness under local Lipschitz continuity**:
   `ProbabilityTheory.isMultiBrownianDelaySDESolution_indist_of_locallyLipschitz` (without any
   initial moment assumption on `ξ`).

## Main declarations

* `ProbabilityTheory.radialBallProj`, `ProbabilityTheory.radialBallProj_def`,
  `ProbabilityTheory.radialBallProj_eq_self`, `ProbabilityTheory.norm_radialBallProj_le`,
  `ProbabilityTheory.lipschitz_radialBallProj`
* `ProbabilityTheory.IsLocallyLipschitzDelaySDECoeff`,
  `ProbabilityTheory.isLocallyLipschitzDelaySDECoeff_iff`,
  `ProbabilityTheory.IsLocallyLipschitzDelaySDECoeff.continuous_drift`,
  `ProbabilityTheory.IsLocallyLipschitzDelaySDECoeff.continuous_diffusion`,
  `ProbabilityTheory.isMultiLipschitzBoundDelaySDECoeff_radialBallProj`
* `ProbabilityTheory.gatedBallExitTime`, `ProbabilityTheory.isStoppingTime_gatedBallExitTime`,
  `ProbabilityTheory.gatedBallExitTime_pos_props`,
  `ProbabilityTheory.norm_le_of_le_gatedBallExitTime`,
  `ProbabilityTheory.norm_stoppedProcess_gatedBallExitTime_le`,
  `ProbabilityTheory.norm_stoppedProcess_gatedBallExitTime_ge`,
  `ProbabilityTheory.le_norm_of_gatedBallExitTime_eq_zero`,
  `ProbabilityTheory.eventually_lt_gatedBallExitTime`
* `ProbabilityTheory.IsMultiBrownianDelaySDESolution.ambientNullAugmentation`,
  `ProbabilityTheory.isMultiBrownianDelaySDESolution_indist_of_locallyLipschitz`

## References

* Guangqiang Lan, Qi Liu, *Mean square exponential stability of numerical methods for stochastic
  differential delay equations*, arXiv:2306.12116 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section RadialBallProj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial retraction onto the closed ball of radius `R` centered at `0`. -/
def radialBallProj (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Definitional unfolding lemma for `ProbabilityTheory.radialBallProj`. -/
theorem radialBallProj_def (R : ℝ) (x : E) :
    radialBallProj R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by rfl

/-- `radialBallProj R` fixes every vector with `‖x‖ ≤ R`. -/
@[simp]
theorem radialBallProj_eq_self {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) :
    radialBallProj R x = x := by
  rw [radialBallProj_def]; exact ite_eq_left hx

/-- Every value of `radialBallProj R` has norm at most `R` when `0 ≤ R`. -/
theorem norm_radialBallProj_le {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ‖radialBallProj R x‖ ≤ R := by
  rw [radialBallProj_def]
  by_cases h : ‖x‖ ≤ R
  · rwa [ite_eq_left h]
  · have hlt : R < ‖x‖ := lt_of_not_ge h
    have hxpos : 0 < ‖x‖ := hR.trans_lt hlt
    rw [ite_eq_right h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hxpos.le),
      div_mul_cancel₀ _ hxpos.ne']

/-- On any real normed space, `radialBallProj R` (`0 ≤ R`) is `2`-Lipschitz. -/
theorem lipschitz_radialBallProj {R : ℝ} (hR : 0 ≤ R) (x y : E) :
    ‖radialBallProj R x - radialBallProj R y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · rw [radialBallProj_eq_self hx, radialBallProj_eq_self hy]
    linarith [norm_nonneg (x - y)]
  · have hyt : R < ‖y‖ := lt_of_not_ge hy
    have hypos : 0 < ‖y‖ := hR.trans_lt hyt
    rw [radialBallProj_eq_self hx, radialBallProj_def, ite_eq_right hy]
    have hdec : x - (R / ‖y‖) • y = (x - y) + (1 - R / ‖y‖) • y := by
      rw [sub_smul, one_smul]; abel
    have hcoeff_nn : 0 ≤ 1 - R / ‖y‖ := sub_nonneg.mpr ((div_le_one hypos).mpr hyt.le)
    have h2 : (1 - R / ‖y‖) * ‖y‖ = ‖y‖ - R := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hypos.ne']
    have htri : ‖x - (R / ‖y‖) • y‖ ≤ ‖x - y‖ + (‖y‖ - R) := by
      calc ‖x - (R / ‖y‖) • y‖ = ‖(x - y) + (1 - R / ‖y‖) • y‖ := by rw [hdec]
        _ ≤ ‖x - y‖ + ‖(1 - R / ‖y‖) • y‖ := norm_add_le _ _
        _ = ‖x - y‖ + (1 - R / ‖y‖) * ‖y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
        _ = ‖x - y‖ + (‖y‖ - R) := by rw [h2]
    have hyn : ‖y‖ - R ≤ ‖x - y‖ := by
      calc ‖y‖ - R ≤ ‖y‖ - ‖x‖ := by linarith
        _ ≤ |‖y‖ - ‖x‖| := le_abs_self _
        _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
        _ = ‖x - y‖ := norm_sub_rev y x
    linarith
  · have hxt : R < ‖x‖ := lt_of_not_ge hx
    have hxpos : 0 < ‖x‖ := hR.trans_lt hxt
    rw [radialBallProj_def, ite_eq_right hx, radialBallProj_eq_self hy]
    have hdec : (R / ‖x‖) • x - y = (x - y) - (1 - R / ‖x‖) • x := by
      rw [sub_smul, one_smul]; abel
    have hcoeff_nn : 0 ≤ 1 - R / ‖x‖ := sub_nonneg.mpr ((div_le_one hxpos).mpr hxt.le)
    have h2 : (1 - R / ‖x‖) * ‖x‖ = ‖x‖ - R := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hxpos.ne']
    have htri : ‖(R / ‖x‖) • x - y‖ ≤ ‖x - y‖ + (‖x‖ - R) := by
      calc ‖(R / ‖x‖) • x - y‖ = ‖(x - y) - (1 - R / ‖x‖) • x‖ := by rw [hdec]
        _ ≤ ‖x - y‖ + ‖(1 - R / ‖x‖) • x‖ := norm_sub_le _ _
        _ = ‖x - y‖ + (1 - R / ‖x‖) * ‖x‖ := by
            rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
        _ = ‖x - y‖ + (‖x‖ - R) := by rw [h2]
    have hxn : ‖x‖ - R ≤ ‖x - y‖ := by
      calc ‖x‖ - R ≤ ‖x‖ - ‖y‖ := by linarith
        _ ≤ |‖x‖ - ‖y‖| := le_abs_self _
        _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    linarith
  · have hxt : R < ‖x‖ := lt_of_not_ge hx
    have hyt : R < ‖y‖ := lt_of_not_ge hy
    have hxpos : 0 < ‖x‖ := hR.trans_lt hxt
    have hypos : 0 < ‖y‖ := hR.trans_lt hyt
    rw [radialBallProj_def, radialBallProj_def, ite_eq_right hx, ite_eq_right hy]
    have hdec : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by
      rw [smul_sub, sub_smul]; abel
    have hr_le : R / ‖x‖ ≤ 1 := (div_le_one hxpos).mpr hxt.le
    have hr_nn : 0 ≤ R / ‖x‖ := div_nonneg hR hxpos.le
    have hdiff : (R / ‖x‖ - R / ‖y‖) = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
      field_simp [hxpos.ne', hypos.ne']
    have hterm2 : |R / ‖x‖ - R / ‖y‖| * ‖y‖ ≤ ‖x - y‖ := by
      rw [hdiff, abs_div, abs_mul, abs_of_nonneg hR, abs_of_pos (mul_pos hxpos hypos)]
      have heq : R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by
        field_simp [hxpos.ne', hypos.ne']
      rw [heq]
      calc (R / ‖x‖) * |‖y‖ - ‖x‖| ≤ 1 * ‖y - x‖ :=
            mul_le_mul hr_le (abs_norm_sub_norm_le y x) (abs_nonneg _) zero_le_one
        _ = ‖x - y‖ := by rw [one_mul, norm_sub_rev]
    calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
        = ‖(R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y‖ := by rw [hdec]
      _ ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖(R / ‖x‖ - R / ‖y‖) • y‖ := norm_add_le _ _
      _ = (R / ‖x‖) * ‖x - y‖ + |R / ‖x‖ - R / ‖y‖| * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_nn, Real.norm_eq_abs]
      _ ≤ 1 * ‖x - y‖ + ‖x - y‖ := add_le_add
          (mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)) hterm2
      _ = 2 * ‖x - y‖ := by ring

end RadialBallProj

section CoeffPredicates

variable {d κ : Type*} [Fintype d] [Fintype κ]

/-- Local Lipschitz continuity for multidimensional delay SDE drift and diffusion coefficients
`(b, σ)` on every closed ball of radius `R > 0`. -/
def IsLocallyLipschitzDelaySDECoeff
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧
    ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
      ‖b x y - b x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) ∧
        ∑ k : κ, ‖σ x y k - σ x' y' k‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2

/-- Definitional `↔` characterization of `IsLocallyLipschitzDelaySDECoeff`. -/
@[simp, grind =]
theorem isLocallyLipschitzDelaySDECoeff_iff
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d} :
    IsLocallyLipschitzDelaySDECoeff b σ ↔
      ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧
        ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
          ‖b x y - b x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) ∧
            ∑ k : κ, ‖σ x y k - σ x' y' k‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2 :=
  Iff.rfl

private lemma continuous_of_pair_locally_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {φ : E → E → F}
    (hφ : ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
        ‖φ x y - φ x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) :
    Continuous (fun p : E × E ↦ φ p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨x, y⟩ ↦ ?_
  let R : ℝ := max ‖x‖ ‖y‖ + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (le_max_of_le_left (norm_nonneg x)) zero_lt_one
  obtain ⟨L, _, hL⟩ := hφ R hR
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hLpos : (0 : ℝ) < L + 1 := by linarith
  refine ⟨min 1 (ε / (2 * (L + 1))), lt_min zero_lt_one (div_pos hε (by linarith)), ?_⟩
  intro ⟨x', y'⟩ hlt
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have hlt1 : dist x' x < 1 := hlt.1.trans_le (min_le_left _ _)
  have hlt2 : dist y' y < 1 := hlt.2.trans_le (min_le_left _ _)
  have hx' : ‖x'‖ ≤ R := by
    have htri : ‖x'‖ ≤ ‖x' - x‖ + ‖x‖ := by simpa using norm_add_le (x' - x) x
    rw [← dist_eq_norm] at htri
    linarith [le_max_left ‖x‖ ‖y‖]
  have hy' : ‖y'‖ ≤ R := by
    have htri : ‖y'‖ ≤ ‖y' - y‖ + ‖y‖ := by simpa using norm_add_le (y' - y) y
    rw [← dist_eq_norm] at htri
    linarith [le_max_right ‖x‖ ‖y‖]
  have hx : ‖x‖ ≤ R := by linarith [le_max_left ‖x‖ ‖y‖]
  have hy : ‖y‖ ≤ R := by linarith [le_max_right ‖x‖ ‖y‖]
  have hsum : dist x' x + dist y' y < 2 * (ε / (2 * (L + 1))) := by
    have ha := hlt.1.trans_le (min_le_right _ _)
    have hb := hlt.2.trans_le (min_le_right _ _)
    linarith
  calc dist (φ x' y') (φ x y) = ‖φ x' y' - φ x y‖ := dist_eq_norm _ _
    _ ≤ L * (‖x' - x‖ + ‖y' - y‖) := hL x' y' x y hx' hy' hx hy
    _ = L * (dist x' x + dist y' y) := by simp only [dist_eq_norm]
    _ ≤ (L + 1) * (dist x' x + dist y' y) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg dist_nonneg dist_nonneg)
    _ < (L + 1) * (2 * (ε / (2 * (L + 1)))) := mul_lt_mul_of_pos_left hsum hLpos
    _ = ε := by have : L + 1 ≠ 0 := hLpos.ne'; field_simp

/-- Local Lipschitz continuity implies joint continuity of `b`. -/
theorem IsLocallyLipschitzDelaySDECoeff.continuous_drift
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (h : IsLocallyLipschitzDelaySDECoeff b σ) :
    Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ b p.1 p.2) :=
  continuous_of_pair_locally_lipschitz fun R hR ↦ by
    obtain ⟨L, hL0, hL⟩ := h R hR
    exact ⟨L, hL0, fun x y x' y' hx hy hx' hy' ↦ (hL x y x' y' hx hy hx' hy').1⟩

/-- Local Lipschitz continuity implies joint continuity of each diffusion column `σ · · k`. -/
theorem IsLocallyLipschitzDelaySDECoeff.continuous_diffusion
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (h : IsLocallyLipschitzDelaySDECoeff b σ) (k : κ) :
    Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ σ p.1 p.2 k) := by
  refine continuous_of_pair_locally_lipschitz
    (E := EuclideanSpace ℝ d) (F := EuclideanSpace ℝ d) (φ := fun x y ↦ σ x y k) fun R hR ↦ ?_
  obtain ⟨L, hL0, hL⟩ := h R hR
  refine ⟨L, hL0, fun x y x' y' hx hy hx' hy' ↦ ?_⟩
  have hsq : ‖σ x y k - σ x' y' k‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ ‖σ x y j - σ x' y' j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hL x y x' y' hx hy hx' hy').2
  rw [← abs_of_nonneg (norm_nonneg _),
    ← abs_of_nonneg (mul_nonneg hL0 (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
  exact sq_le_sq.mp hsq

end CoeffPredicates

section RadialTruncationAndExit

/-- Radial truncation onto the closed ball of radius `R > 0` turns any
`IsLocallyLipschitzDelaySDECoeff b σ` pair into globally Lipschitz and uniformly bounded
coefficients satisfying `IsMultiLipschitzBoundDelaySDECoeff`. -/
theorem isMultiLipschitzBoundDelaySDECoeff_radialBallProj {d κ : Type*} [Fintype d] [Fintype κ]
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hloc : IsLocallyLipschitzDelaySDECoeff b σ) {R : ℝ} (hR : 0 < R) :
    ∃ L M : ℝ, IsMultiLipschitzBoundDelaySDECoeff L M
      (fun x y ↦ b (radialBallProj R x) (radialBallProj R y))
      (fun x y k ↦ σ (radialBallProj R x) (radialBallProj R y) k) := by
  obtain ⟨L_R, hLR0, hLR⟩ := hloc R hR
  let M_R : ℝ := ‖b 0 0‖ + 2 * (∑ k : κ, ‖σ 0 0 k‖) + 4 * L_R * R
  have hMR0 : 0 ≤ M_R := by
    have h0 : (0 : ℝ) ≤ ‖b 0 0‖ := norm_nonneg _
    have h1 : (0 : ℝ) ≤ ∑ k : κ, ‖σ 0 0 k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : (0 : ℝ) ≤ 4 * L_R * R := by nlinarith
    dsimp only [M_R]; linarith
  refine ⟨2 * L_R, M_R, isMultiLipschitzBoundDelaySDECoeff_iff.mpr
    ⟨by positivity, hMR0, ?_, ?_, ?_, ?_⟩⟩
  · intro x y x' y'
    have hpx := norm_radialBallProj_le hR.le x
    have hpy := norm_radialBallProj_le hR.le y
    have hpx' := norm_radialBallProj_le hR.le x'
    have hpy' := norm_radialBallProj_le hR.le y'
    have h1 := (hLR _ _ _ _ hpx hpy hpx' hpy').1
    have h2 := lipschitz_radialBallProj hR.le x x'
    have h3 := lipschitz_radialBallProj hR.le y y'
    calc ‖b (radialBallProj R x) (radialBallProj R y) -
          b (radialBallProj R x') (radialBallProj R y')‖
        ≤ L_R * (‖radialBallProj R x - radialBallProj R x'‖ +
            ‖radialBallProj R y - radialBallProj R y'‖) := h1
      _ ≤ L_R * (2 * ‖x - x'‖ + 2 * ‖y - y'‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 h3) hLR0
      _ = 2 * L_R * (‖x - x'‖ + ‖y - y'‖) := by ring
  · intro x y x' y'
    have hpx := norm_radialBallProj_le hR.le x
    have hpy := norm_radialBallProj_le hR.le y
    have hpx' := norm_radialBallProj_le hR.le x'
    have hpy' := norm_radialBallProj_le hR.le y'
    have h1 := (hLR _ _ _ _ hpx hpy hpx' hpy').2
    have h2 := lipschitz_radialBallProj hR.le x x'
    have h3 := lipschitz_radialBallProj hR.le y y'
    have hsum : L_R * (‖radialBallProj R x - radialBallProj R x'‖ +
        ‖radialBallProj R y - radialBallProj R y'‖) ≤
        2 * L_R * (‖x - x'‖ + ‖y - y'‖) := by
      calc L_R * (‖radialBallProj R x - radialBallProj R x'‖ +
            ‖radialBallProj R y - radialBallProj R y'‖)
          ≤ L_R * (2 * ‖x - x'‖ + 2 * ‖y - y'‖) :=
            mul_le_mul_of_nonneg_left (add_le_add h2 h3) hLR0
        _ = 2 * L_R * (‖x - x'‖ + ‖y - y'‖) := by ring
    exact h1.trans (pow_le_pow_left₀
      (mul_nonneg hLR0 (add_nonneg (norm_nonneg _) (norm_nonneg _))) hsum 2)
  · intro x y
    have hpx := norm_radialBallProj_le hR.le x
    have hpy := norm_radialBallProj_le hR.le y
    have h0 : ‖(0 : EuclideanSpace ℝ d)‖ ≤ R := by rw [norm_zero]; exact hR.le
    have h1 := (hLR _ _ 0 0 hpx hpy h0 h0).1
    simp only [sub_zero] at h1
    have h2 : ‖b (radialBallProj R x) (radialBallProj R y)‖ ≤
        ‖b (radialBallProj R x) (radialBallProj R y) - b 0 0‖ + ‖b 0 0‖ := by
      simpa using norm_add_le (b (radialBallProj R x) (radialBallProj R y) - b 0 0) (b 0 0)
    have h3 : L_R * (‖radialBallProj R x‖ + ‖radialBallProj R y‖) ≤ 2 * L_R * R := by
      nlinarith
    have hsum_s : (0 : ℝ) ≤ ∑ k : κ, ‖σ 0 0 k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hlr_nn : 0 ≤ L_R * R := mul_nonneg hLR0 hR.le
    change _ ≤ ‖b 0 0‖ + 2 * (∑ k : κ, ‖σ 0 0 k‖) + 4 * L_R * R
    linarith
  · intro x y
    have hpx := norm_radialBallProj_le hR.le x
    have hpy := norm_radialBallProj_le hR.le y
    have h0 : ‖(0 : EuclideanSpace ℝ d)‖ ≤ R := by rw [norm_zero]; exact hR.le
    have h1 := (hLR _ _ 0 0 hpx hpy h0 h0).2
    simp only [sub_zero] at h1
    have h2 : L_R * (‖radialBallProj R x‖ + ‖radialBallProj R y‖) ≤ 2 * L_R * R := by
      nlinarith
    have hsq1 : ∑ k : κ, ‖σ (radialBallProj R x) (radialBallProj R y) k - σ 0 0 k‖ ^ 2 ≤
        (2 * L_R * R) ^ 2 :=
      h1.trans (pow_le_pow_left₀
        (mul_nonneg hLR0 (add_nonneg (norm_nonneg _) (norm_nonneg _))) h2 2)
    have hpt (k : κ) : ‖σ (radialBallProj R x) (radialBallProj R y) k‖ ^ 2 ≤
        2 * ‖σ (radialBallProj R x) (radialBallProj R y) k - σ 0 0 k‖ ^ 2 +
          2 * ‖σ 0 0 k‖ ^ 2 := by
      have htri : ‖σ (radialBallProj R x) (radialBallProj R y) k‖ ≤
          ‖σ (radialBallProj R x) (radialBallProj R y) k - σ 0 0 k‖ + ‖σ 0 0 k‖ := by
        simpa using norm_add_le
          (σ (radialBallProj R x) (radialBallProj R y) k - σ 0 0 k) (σ 0 0 k)
      have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖σ (radialBallProj R x) (radialBallProj R y) k - σ 0 0 k‖ - ‖σ 0 0 k‖)]
    have hsum_pt : ∑ k : κ, ‖σ (radialBallProj R x) (radialBallProj R y) k‖ ^ 2 ≤
        2 * (∑ k : κ, ‖σ (radialBallProj R x) (radialBallProj R y) k - σ 0 0 k‖ ^ 2) +
          2 * (∑ k : κ, ‖σ 0 0 k‖ ^ 2) := by
      calc ∑ k : κ, ‖σ (radialBallProj R x) (radialBallProj R y) k‖ ^ 2
          ≤ ∑ k : κ, (2 * ‖σ (radialBallProj R x) (radialBallProj R y) k - σ 0 0 k‖ ^ 2 +
              2 * ‖σ 0 0 k‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ hpt k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsq_s : ∑ k : κ, ‖σ 0 0 k‖ ^ 2 ≤ (∑ k : κ, ‖σ 0 0 k‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ norm_nonneg _
    have hS_nn : 0 ≤ ∑ k : κ, ‖σ 0 0 k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hb_nn : 0 ≤ ‖b 0 0‖ := norm_nonneg _
    have hlr_nn : 0 ≤ L_R * R := mul_nonneg hLR0 hR.le
    have hfin : 2 * (2 * L_R * R) ^ 2 + 2 * (∑ k : κ, ‖σ 0 0 k‖) ^ 2 ≤ M_R ^ 2 := by
      dsimp only [M_R]
      nlinarith [sq_nonneg (‖b 0 0‖), sq_nonneg (∑ k : κ, ‖σ 0 0 k‖), sq_nonneg (L_R * R)]
    calc ∑ k : κ, ‖σ (radialBallProj R x) (radialBallProj R y) k‖ ^ 2
        ≤ 2 * (∑ k : κ, ‖σ (radialBallProj R x) (radialBallProj R y) k - σ 0 0 k‖ ^ 2) +
            2 * (∑ k : κ, ‖σ 0 0 k‖ ^ 2) := hsum_pt
      _ ≤ 2 * (2 * L_R * R) ^ 2 + 2 * (∑ k : κ, ‖σ 0 0 k‖) ^ 2 := by linarith
      _ ≤ M_R ^ 2 := hfin


private lemma norm_le_of_le_hittingAfter_ball_loc {E Ω : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : Continuous (fun t ↦ X t ω)) {r : ℝ}
    (h0 : ‖X 0 ω‖ ≤ r) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ Function.hittingAfter (X · ω) (Metric.ball 0 r)ᶜ 0) :
    ‖X s ω‖ ≤ r := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs0
  · exact h0
  · let u (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) * s
    have hu_lt (n : ℕ) : u n < s := by
      have hf : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; exact lt_add_one (n : ℝ≥0)
      simpa only [u, one_mul] using mul_lt_mul_of_pos_right hf hs0
    have hmem (n : ℕ) : ‖X (u n) ω‖ < r := by
      have hlt : (u n : WithTop ℝ≥0) < Function.hittingAfter (X · ω) (Metric.ball 0 r)ᶜ 0 :=
        (WithTop.coe_lt_coe.mpr (hu_lt n)).trans_le hs
      have hnot : X (u n) ω ∉ (Metric.ball 0 r)ᶜ := fun hm ↦
        not_le_of_gt hlt (Function.hittingAfter_le_of_mem zero_le hm)
      simpa only [Set.mem_compl_iff, not_not, Metric.mem_ball, dist_zero_right] using hnot
    have hu_tend : Tendsto u atTop (𝓝 s) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
      have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
        rw [← NNReal.tendsto_coe]
        simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using h1
      simpa only [one_mul] using h2.mul_const s
    exact le_of_tendsto (hc.norm.continuousAt.tendsto.comp hu_tend)
      (.of_forall fun n ↦ (hmem n).le)

/-- Gated first exit time from the open ball `Metric.ball 0 r` starting at `0`, collapsing to
`0` unless `‖ξ ω‖ < r` and `X' 0 ω = ξ ω (clampDelayTime τ 0)`. -/
def gatedBallExitTime {d Ω : Type*} [Fintype d] {τ : ℝ≥0}
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    (X' : ℝ≥0 → Ω → EuclideanSpace ℝ d) (r : ℝ) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if ‖ξ ω‖ < r ∧ X' 0 ω = ξ ω (clampDelayTime τ 0) then
    Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0
  else 0

/-- `gatedBallExitTime ξ X' r` is a stopping time for `𝒢` whenever `ξ` is `𝒢 0`-strongly
measurable and `X'` is `𝒢`-adapted with continuous sample paths. -/
theorem isStoppingTime_gatedBallExitTime {d Ω : Type*} [Fintype d]
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[𝒢 0] ξ)
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX'_ad : Adapted 𝒢 X') (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω)) (r : ℝ) :
    IsStoppingTime 𝒢 (gatedBallExitTime ξ X' r) := by
  classical
  let A : Set Ω := {ω | ‖ξ ω‖ < r ∧ X' 0 ω = ξ ω (clampDelayTime τ 0)}
  have hA : MeasurableSet[𝒢 0] A := by
    let _ : MeasurableSpace Ω := 𝒢 0
    have hξ0_sm : StronglyMeasurable[𝒢 0] (fun ω ↦ ξ ω (clampDelayTime τ 0)) :=
      ((ContinuousMap.measurable_eval (clampDelayTime τ 0)).comp
        hξ_meas.measurable).stronglyMeasurable
    have hm1 : MeasurableSet {ω | ‖ξ ω‖ < r} :=
      (continuous_norm.measurable.comp hξ_meas.measurable) measurableSet_Iio
    have hm2 : MeasurableSet {ω | X' 0 ω = ξ ω (clampDelayTime τ 0)} := by
      rw [show {ω | X' 0 ω = ξ ω (clampDelayTime τ 0)} =
          (fun ω ↦ X' 0 ω - ξ ω (clampDelayTime τ 0)) ⁻¹' {0} by ext ω; simp [sub_eq_zero]]
      exact ((hX'_ad 0).stronglyMeasurable.sub hξ0_sm).measurable (measurableSet_singleton 0)
    exact hm1.inter hm2
  have hhit : IsStoppingTime 𝒢 (fun ω ↦ Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0) :=
    hX'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX'_cont Metric.isOpen_ball 0
  intro t
  have heq : {ω | gatedBallExitTime ξ X' r ω ≤ t} =
      (A ∩ {ω | Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0 ≤ t}) ∪ Aᶜ := by
    ext ω
    dsimp only [gatedBallExitTime]
    by_cases hω : ω ∈ A
    · have hτ_eq : (if ‖ξ ω‖ < r ∧ X' 0 ω = ξ ω (clampDelayTime τ 0) then
          Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0 else 0) =
          Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0 := ite_eq_left hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun h ↦ Or.inl ⟨hω, hτ_eq ▸ h⟩,
        fun h ↦ h.elim (fun h1 ↦ hτ_eq.symm ▸ h1.2) (fun h2 ↦ absurd hω h2)⟩
    · have hτ_eq : (if ‖ξ ω‖ < r ∧ X' 0 ω = ξ ω (clampDelayTime τ 0) then
          Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0 else 0) = 0 := ite_eq_right hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hτ_eq]
      exact iff_of_true (WithTop.coe_le_coe.mpr zero_le) (Or.inr hω)
  rw [heq]
  exact ((𝒢.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hA).inter (hhit t)).union
    (𝒢.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hA).compl

/-- Positivity of `gatedBallExitTime ξ X' r ω` implies `‖ξ ω‖ < r` and initial agreement
`X' 0 ω = ξ ω (clampDelayTime τ 0)`. -/
theorem gatedBallExitTime_pos_props {d Ω : Type*} [Fintype d] {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ d} {r : ℝ} {ω : Ω}
    (hpos : (0 : WithTop ℝ≥0) < gatedBallExitTime ξ X' r ω) :
    ‖ξ ω‖ < r ∧ X' 0 ω = ξ ω (clampDelayTime τ 0) := by
  classical
  by_contra hnot
  have h0 : gatedBallExitTime ξ X' r ω = 0 := by
    dsimp only [gatedBallExitTime]; exact ite_eq_right hnot
  exact not_lt_of_ge (h0 ▸ le_rfl) hpos

/-- Along continuous paths, `‖X' s ω‖ ≤ r` for all `0 < s ≤ gatedBallExitTime ξ X' r ω`. -/
theorem norm_le_of_le_gatedBallExitTime {d Ω : Type*} [Fintype d] {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    {r : ℝ} {ω : Ω} {s : ℝ≥0} (hs_pos : (0 : WithTop ℝ≥0) < s)
    (hs_le : (s : WithTop ℝ≥0) ≤ gatedBallExitTime ξ X' r ω) :
    ‖X' s ω‖ ≤ r := by
  classical
  have hprops := gatedBallExitTime_pos_props (hs_pos.trans_le hs_le)
  have hs_hit : (s : WithTop ℝ≥0) ≤ Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0 := by
    dsimp only [gatedBallExitTime] at hs_le; rwa [ite_eq_left hprops] at hs_le
  exact norm_le_of_le_hittingAfter_ball_loc (hX'_cont ω)
    (by rw [hprops.2]; exact ((ξ ω).norm_coe_le_norm _).trans hprops.1.le) hs_hit

/-- The stopped process at `gatedBallExitTime ξ X' r` stays bounded by `max ‖ξ ω‖ r`. -/
theorem norm_stoppedProcess_gatedBallExitTime_le {d Ω : Type*} [Fintype d] {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    {r : ℝ} {ω : Ω} (h0 : X' 0 ω = ξ ω (clampDelayTime τ 0)) (t : ℝ≥0) :
    ‖MeasureTheory.stoppedProcess X' (gatedBallExitTime ξ X' r) t ω‖ ≤ max ‖ξ ω‖ r := by
  by_cases hτ0 : (0 : WithTop ℝ≥0) < gatedBallExitTime ξ X' r ω
  · have hprops := gatedBallExitTime_pos_props hτ0
    rcases le_total (t : WithTop ℝ≥0) (gatedBallExitTime ξ X' r ω) with hle_t | hge_t
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
      · rw [stoppedProcess_eq_of_le (zero_le.trans_lt hτ0 |>.le), hprops.2]
        exact ((ξ ω).norm_coe_le_norm _).trans (le_max_left _ _)
      · rw [stoppedProcess_eq_of_le hle_t]
        exact (norm_le_of_le_gatedBallExitTime hX'_cont (WithTop.coe_lt_coe.mpr ht0) hle_t).trans
          (le_max_right _ _)
    · have htop_ne : gatedBallExitTime ξ X' r ω ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hge_t
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp htop_ne
      rw [stoppedProcess_eq_of_ge hge_t, ← hu,
        show (u : WithTop ℝ≥0).untopA = u from WithTop.untopD_coe _ _]
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
      · rw [hprops.2]; exact ((ξ ω).norm_coe_le_norm _).trans (le_max_left _ _)
      · exact (norm_le_of_le_gatedBallExitTime hX'_cont (WithTop.coe_lt_coe.mpr hu0)
          (show (u : WithTop ℝ≥0) ≤ gatedBallExitTime ξ X' r ω from hu ▸ le_rfl)).trans
          (le_max_right _ _)
  · have hτ_eq0 : gatedBallExitTime ξ X' r ω = 0 := le_antisymm (not_lt.mp hτ0) zero_le
    rw [stoppedProcess_eq_of_ge (hτ_eq0 ▸ WithTop.coe_le_coe.mpr zero_le), hτ_eq0]
    change ‖X' ((0 : ℝ≥0) : WithTop ℝ≥0).untopA ω‖ ≤ _
    rw [show ((0 : ℝ≥0) : WithTop ℝ≥0).untopA = 0 from WithTop.untopD_coe _ _, h0]
    exact ((ξ ω).norm_coe_le_norm _).trans (le_max_left _ _)

/-- When `0 < gatedBallExitTime ξ X' r ω ≤ T`, the stopped process at `T` reaches norm
at least `r`. -/
theorem norm_stoppedProcess_gatedBallExitTime_ge {d Ω : Type*} [Fintype d] {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    {r : ℝ} {ω : Ω} {T : ℝ≥0}
    (hpos : (0 : WithTop ℝ≥0) < gatedBallExitTime ξ X' r ω)
    (hle : gatedBallExitTime ξ X' r ω ≤ (T : WithTop ℝ≥0)) :
    r ≤ ‖MeasureTheory.stoppedProcess X' (gatedBallExitTime ξ X' r) T ω‖ := by
  classical
  have hprops := gatedBallExitTime_pos_props hpos
  have hhit_le : Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0 ≤ (T : WithTop ℝ≥0) := by
    dsimp only [gatedBallExitTime] at hle; rwa [ite_eq_left hprops] at hle
  obtain ⟨u, hu_eq, _, hu_mem⟩ := (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ d))
    (ε := r)).isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous
    (hX'_cont ω).isRightContinuous (ne_top_of_le_ne_top WithTop.coe_ne_top hhit_le)
  have htau_eq : gatedBallExitTime ξ X' r ω = u := by
    dsimp only [gatedBallExitTime]; rw [ite_eq_left hprops, hu_eq]
  rw [stoppedProcess_eq_of_ge hle, htau_eq,
    show (u : WithTop ℝ≥0).untopA = u from WithTop.untopD_coe _ _]
  simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hu_mem

/-- Along continuous paths satisfying `X' 0 ω = ξ ω (clampDelayTime τ 0)`,
`T < gatedBallExitTime ξ X' (R + 1) ω` holds for all sufficiently large `R : ℕ`. -/
theorem eventually_lt_gatedBallExitTime {d Ω : Type*} [Fintype d] {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    {ω : Ω} (h0 : X' 0 ω = ξ ω (clampDelayTime τ 0)) (T : ℝ≥0) :
    ∀ᶠ R : ℕ in atTop, (T : WithTop ℝ≥0) < gatedBallExitTime ξ X' ((R : ℝ) + 1) ω := by
  classical
  let B_ball (R : ℕ) : Set (EuclideanSpace ℝ d) := Metric.ball 0 ((R : ℝ) + 1)
  have hB_mono : Monotone B_ball := fun m n hmn x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hcov (s : ℝ≥0) : ∃ R : ℕ, X' s ω ∈ B_ball R := by
    obtain ⟨R, hR⟩ := exists_nat_gt ‖X' s ω‖
    exact ⟨R, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖ξ ω‖
  have hev := (hX'_cont ω).eventually_lt_hittingAfter_compl (fun _ ↦ Metric.isOpen_ball) hB_mono
    hcov T
  filter_upwards [eventually_ge_atTop R₀, hev] with R hR hhit
  have hlt_r : ‖ξ ω‖ < (R : ℝ) + 1 := by
    have hR_le : (R₀ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
    linarith
  dsimp only [gatedBallExitTime]
  rwa [ite_eq_left ⟨hlt_r, h0⟩]

/-- If `X' 0 ω = ξ ω (clampDelayTime τ 0)` and `gatedBallExitTime ξ X' r ω = 0`, then
`r ≤ ‖ξ ω‖`. -/
theorem le_norm_of_gatedBallExitTime_eq_zero {d Ω : Type*} [Fintype d] {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ d} {r : ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ X' t ω))
    (h0 : X' 0 ω = ξ ω (clampDelayTime τ 0))
    (hzero : gatedBallExitTime ξ X' r ω = 0) :
    r ≤ ‖ξ ω‖ := by
  classical
  refine le_of_not_gt fun hlt ↦ ?_
  have hp : ‖ξ ω‖ < r ∧ X' 0 ω = ξ ω (clampDelayTime τ 0) := ⟨hlt, h0⟩
  have hτ_eq0 := hzero
  dsimp only [gatedBallExitTime] at hτ_eq0
  rw [ite_eq_left hp] at hτ_eq0
  have hhit_le : Function.hittingAfter (X' · ω) (Metric.ball 0 r)ᶜ 0 ≤ (0 : WithTop ℝ≥0) :=
    hτ_eq0.le
  obtain ⟨u, hu_eq, hu_le, hu_mem⟩ :=
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ d))
      (ε := r)).isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous hc.isRightContinuous
      (ne_top_of_le_ne_top WithTop.coe_ne_top hhit_le)
  have hu0 : u = 0 := le_antisymm (WithTop.coe_le_coe.mp (hu_eq ▸ hhit_le)) hu_le
  have hx0 : X' 0 ω ∈ (Metric.ball (0 : EuclideanSpace ℝ d) r)ᶜ := hu0 ▸ hu_mem
  rw [h0] at hx0
  have hn_le : ‖ξ ω (clampDelayTime τ 0)‖ ≤ ‖ξ ω‖ := (ξ ω).norm_coe_le_norm _
  simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx0
  linarith

/-- Lift any strong multi-Brownian delay SDE solution with continuous coefficients `(b, σ)`
to an everywhere-continuous adapted modification relative to `ℱ.ambientNullAugmentation P`
that remains a strong delay SDE solution for `hB.ambientNullAugmentation`. -/
theorem IsMultiBrownianDelaySDESolution.ambientNullAugmentation {d κ Ω : Type*}
    [Finite d] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ b p.1 p.2))
    (hσ_cont : ∀ k : κ,
      Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ σ p.1 p.2 k))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX : IsMultiBrownianDelaySDESolution hB τf ξ b σ X) :
    ∃ X' : ℝ≥0 → Ω → EuclideanSpace ℝ d,
      Adapted (ℱ.ambientNullAugmentation P) X' ∧
        (∀ ω, Continuous (fun t ↦ X' t ω)) ∧
        X' ≡ᵐ[P] X ∧
        IsMultiBrownianDelaySDESolution hB.ambientNullAugmentation τf ξ b σ X' := by
  have := hB.isProbabilityMeasure
  have : Fintype d := Fintype.ofFinite d
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hle : ℱ ≤ 𝒢 := (Filtration.ambientNullAugmentation P).le_closure ℱ
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  have hξ_meas' : StronglyMeasurable[𝒢 0] ξ := hξ_meas.mono (hle 0)
  obtain ⟨X', hX'_ad, hX'_cont, hX'_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hX.adapted hX.ae_continuous
  refine ⟨X', hX'_ad, hX'_cont, hX'_ind, isMultiBrownianDelaySDESolution_iff.mpr
    ⟨hX'_ad, .of_forall hX'_cont, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [hX'_ind, hX.zero_ae_eq] with ω h1 h2; rw [h1 0, h2]
  · intro k j
    exact locallyBrownianIntegrable_delay_comp (F := fun x y ↦ (σ x y k).ofLp j)
      hτf_meas hτf_nonneg hξ_meas' hX'_ad (.of_forall hX'_cont)
      ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hσ_cont k))
  · intro j T
    exact .of_forall fun ω ↦ integrableOn_delay_comp (F := fun x y ↦ (b x y).ofLp j)
      hτf_meas hτf_nonneg (ξ ω) (hX'_cont ω)
      ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hb_cont) T
  · intro j
    let σX (k : κ) (s : ℝ≥0) (ω : Ω) : ℝ :=
      (σ (predictableLeftSample X s ω) (delayPredictableSample τf ξ X s ω) k).ofLp j
    let σX' (k : κ) (s : ℝ≥0) (ω : Ω) : ℝ :=
      (σ (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω) k).ofLp j
    have hσX'_loc (k : κ) : LocallyBrownianIntegrable 𝒢 P (σX' k) :=
      locallyBrownianIntegrable_delay_comp (F := fun x y ↦ (σ x y k).ofLp j)
        hτf_meas hτf_nonneg hξ_meas' hX'_ad (.of_forall hX'_cont)
        ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hσ_cont k))
    have haug (k : κ) :
        (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (σX k) ≡ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (σX k) :=
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
        (hcB k) (hX.locallyBrownianIntegrable k j)
    have hcongr (k : κ) :
        (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (σX' k) ≡ᵐ[P]
          (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (σX k) := by
      refine (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
        (hσX'_loc k) ((locallyBrownianIntegrable_mono hle
          (hX.locallyBrownianIntegrable k j)).isStronglyPredictable) fun _T ↦ ?_
      filter_upwards [hX'_ind] with ω hω
      refine .of_forall fun s ↦ ?_
      have hcX : Continuous (fun u ↦ X u ω) := (hX'_cont ω).congr fun u ↦ hω u
      have hp : predictableLeftSample X' s ω = predictableLeftSample X s ω := by
        rw [predictableLeftSample_eq_of_continuous (hX'_cont ω),
          predictableLeftSample_eq_of_continuous hcX, hω s]
      have hd : delayPredictableSample τf ξ X' s ω = delayPredictableSample τf ξ X s ω := by
        rw [delayPredictableSample_eq_of_continuous (hX'_cont ω),
          delayPredictableSample_eq_of_continuous hcX]
        simp only [extendedDelayPath_def, hω]
      dsimp only [σX', σX]; rw [hp, hd]
    filter_upwards [hX'_ind, hX.ae_eq_decomp j, ae_all_iff.mpr haug,
      ae_all_iff.mpr hcongr] with ω hω hdec haugω hconω t
    have hito_eq : multiLocalItoIntegral hB' σX' t ω = multiLocalItoIntegral hB σX t ω := by
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ (hconω k t).trans (haugω k t)
    have hdrift_eq : ∫ s in Set.Iic t,
        (b (X' s ω) (extendedDelayPath (ξ ω) (fun r ↦ X' r ω) ((s : ℝ) - τf s))).ofLp j ∂nnvolume =
        ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      simp only [extendedDelayPath_def, hω]
    rw [hω t, hdec t, hito_eq, hdrift_eq]


end RadialTruncationAndExit

section KhasminskiiPublic

variable {d κ Ω : Type*} [Fintype d] [Fintype κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : κ → ℝ≥0 → Ω → ℝ}

/-- **Global pathwise uniqueness for locally Lipschitz delay SDEs**: any two strong solutions `X`
and `Y` for the same locally Lipschitz coefficients `(b, σ)`, measurable nonnegative delay `τf`, and
`ℱ 0`-strongly measurable initial path `ξ` are `P`-indistinguishable (with no moment restriction on
`ξ`). -/
theorem isMultiBrownianDelaySDESolution_indist_of_locallyLipschitz
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hloc : IsLocallyLipschitzDelaySDECoeff b σ)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX : IsMultiBrownianDelaySDESolution hB τf ξ b σ X)
    (hY : IsMultiBrownianDelaySDESolution hB τf ξ b σ Y) :
    X ≡ᵐ[P] Y := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hle : ℱ ≤ 𝒢 := (Filtration.ambientNullAugmentation P).le_closure ℱ
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  have hξ_meas' : StronglyMeasurable[𝒢 0] ξ := hξ_meas.mono (hle 0)
  obtain ⟨X', hX'_ad, hX'_cont, hX'_ind, hX'_sol⟩ := hX.ambientNullAugmentation hcB hτf_meas
    hτf_nonneg hξ_meas hloc.continuous_drift hloc.continuous_diffusion
  obtain ⟨Y', hY'_ad, hY'_cont, hY'_ind, hY'_sol⟩ := hY.ambientNullAugmentation hcB hτf_meas
    hτf_nonneg hξ_meas hloc.continuous_drift hloc.continuous_diffusion
  have hagree_R (R : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤
        min (gatedBallExitTime ξ X' ((R : ℝ) + 1) ω)
          (gatedBallExitTime ξ Y' ((R : ℝ) + 1) ω) →
      X' t ω = Y' t ω := by
    let r : ℝ := (R : ℝ) + 1
    have hr : 0 < r := by positivity
    let bR : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d :=
      fun x y ↦ b (radialBallProj r x) (radialBallProj r y)
    let σR : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d :=
      fun x y k ↦ σ (radialBallProj r x) (radialBallProj r y) k
    obtain ⟨L_R, M_R, hcoeff_R⟩ := isMultiLipschitzBoundDelaySDECoeff_radialBallProj hloc hr
    obtain ⟨Z_R, _, hZ_sol⟩ := exists_isMultiBrownianDelaySDESolution_of_lipschitzBound hB' hcB
      hτf_meas hτf_nonneg ξ hξ_meas' hcoeff_R
    have heq_b : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) r,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) r, b x y = bR x y := fun x hx y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      dsimp only [bR]; rw [radialBallProj_eq_self hx, radialBallProj_eq_self hy]
    have heq_σ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) r,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) r, σ x y = σR x y := fun x hx y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      ext k j; dsimp only [σR]; rw [radialBallProj_eq_self hx, radialBallProj_eq_self hy]
    have hτX := isStoppingTime_gatedBallExitTime hξ_meas' hX'_ad hX'_cont r
    have hτY := isStoppingTime_gatedBallExitTime hξ_meas' hY'_ad hY'_cont r
    have hXZ := isMultiBrownianDelaySDESolution_stopped_indist_of_eqOn hcB hτf_meas hτf_nonneg
      hξ_meas' hcoeff_R.isMultiLipschitzDelaySDECoeff hX'_sol hZ_sol heq_b heq_σ hτX
      (.of_forall fun ω hpos s ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((ξ ω).norm_coe_le_norm s).trans (gatedBallExitTime_pos_props hpos).1.le)
      (.of_forall fun ω t hpos htle ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
        · rw [(gatedBallExitTime_pos_props hpos).2]
          exact ((ξ ω).norm_coe_le_norm _).trans (gatedBallExitTime_pos_props hpos).1.le
        · exact norm_le_of_le_gatedBallExitTime hX'_cont (WithTop.coe_lt_coe.mpr ht0) htle)
    have hYZ := isMultiBrownianDelaySDESolution_stopped_indist_of_eqOn hcB hτf_meas hτf_nonneg
      hξ_meas' hcoeff_R.isMultiLipschitzDelaySDECoeff hY'_sol hZ_sol heq_b heq_σ hτY
      (.of_forall fun ω hpos s ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((ξ ω).norm_coe_le_norm s).trans (gatedBallExitTime_pos_props hpos).1.le)
      (.of_forall fun ω t hpos htle ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
        · rw [(gatedBallExitTime_pos_props hpos).2]
          exact ((ξ ω).norm_coe_le_norm _).trans (gatedBallExitTime_pos_props hpos).1.le
        · exact norm_le_of_le_gatedBallExitTime hY'_cont (WithTop.coe_lt_coe.mpr ht0) htle)
    filter_upwards [hXZ, hYZ] with ω h1 h2 t ht
    have ht1 : (t : WithTop ℝ≥0) ≤ gatedBallExitTime ξ X' r ω := ht.trans inf_le_left
    have ht2 : (t : WithTop ℝ≥0) ≤ gatedBallExitTime ξ Y' r ω := ht.trans inf_le_right
    have e1 := h1 t; have e2 := h2 t
    rw [stoppedProcess_eq_of_le ht1, stoppedProcess_eq_of_le ht1] at e1
    rw [stoppedProcess_eq_of_le ht2, stoppedProcess_eq_of_le ht2] at e2
    exact e1.trans e2.symm
  have hXY' : X' ≡ᵐ[P] Y' := by
    filter_upwards [hX'_ind, hX.zero_ae_eq, hY'_ind, hY.zero_ae_eq,
      ae_all_iff.mpr hagree_R] with ω hX'ω hX0 hY'ω hY0 hall t
    have hevX := eventually_lt_gatedBallExitTime hX'_cont ((hX'ω 0).trans hX0) t
    have hevY := eventually_lt_gatedBallExitTime hY'_cont ((hY'ω 0).trans hY0) t
    obtain ⟨R, hR⟩ := (hevX.and hevY).exists
    exact hall R t (le_min hR.1.le hR.2.le)
  exact hX'_ind.symm.trans (hXY'.trans hY'_ind)

end KhasminskiiPublic

end ProbabilityTheory

end
end
