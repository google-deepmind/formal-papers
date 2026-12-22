module

public import PaperLib.Optimization.NonlinearProgramming.SimplexResource
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saturating Rational-Logarithmic Water-Filling on the Scaled Simplex

Constrained maximization of a separable saturating rational-logarithmic objective
$\sum_{i \in s} w_i \log_2(1 + \beta_i \alpha_i / (\alpha_i + \varepsilon_i))$ over the scaled
probability simplex `Optimization.simplexBudgetSet s P`, proved under standard Lean axioms:

1. **Saturating Rational-Logarithmic Utility and Quadratic KKT Policy**:
   - `Optimization.rationalLogUtility`, `Optimization.rationalLogDeriv`, and
     `Optimization.rationalLogAlloc`: coordinate utility `w * log_2 (1 + β * x / (x + ε))`, exact
     marginal utility `w * β * ε / (log 2 * ((1 + β) * x + ε) * (x + ε))`, and closed-form
     quadratic water-filling response `max 0 ((-(2 + β) * ε + √(β^2 * ε^2 + 4 * ν * w * β *
     (1 + β) * ε)) / (2 * (1 + β)))`.
   - `Optimization.hasDerivAt_rationalLogUtility`, `Optimization.hasDerivAt_rationalLogDeriv`,
     `Optimization.deriv_rationalLogDeriv_neg`, and `Optimization.strictAntiOn_rationalLogDeriv`:
     exact first and second derivatives on `[0, ∞)`, strict negativity of the second derivative,
     and strict antitonicity of the marginal utility.
   - `Optimization.rationalLogAlloc_pos_iff`, `Optimization.rationalLogAlloc_eq_zero_iff`, and
     `Optimization.rationalLogAlloc_kkt`: active-set threshold `ε / (w * β) < ν` and exact KKT
     complementarity at multiplier `1 / (ν * log 2)`.
   - `Optimization.monotoneOn_rationalLogAlloc`, `Optimization.strictMonoOn_rationalLogAlloc`,
     and `Optimization.continuous_rationalLogAlloc`: monotonicity, strict monotonicity on the
     active regime `[ε / (w * β), ∞)`, and continuity of the water-filling response.
2. **Lagrange Multiplier Existence/Uniqueness and Simplex Optimality**:
   - `Optimization.existsUnique_rationalLogMultiplier`,
     `Optimization.isMaxOn_rationalLogSimplex_of_multiplier`, and
     `Optimization.existsUnique_rationalLogSimplexMax`: existence and uniqueness of the positive
     Lagrange multiplier `ν > 0` satisfying `∑ i ∈ s, rationalLogAlloc (w i) (β i) (ε i) ν = P`,
     yielding global optimality and uniqueness on `s` over `Optimization.simplexBudgetSet s P`.

## Main declarations

- `Optimization.rationalLogUtility`, `Optimization.rationalLogUtility_def`,
  `Optimization.rationalLogUtility_zero`.
- `Optimization.rationalLogDeriv`, `Optimization.rationalLogDeriv_def`.
- `Optimization.rationalLogAlloc`, `Optimization.rationalLogAlloc_def`,
  `Optimization.rationalLogAlloc_nonneg`.
- `Optimization.hasDerivAt_rationalLogUtility`, `Optimization.hasDerivAt_rationalLogDeriv`,
  `Optimization.deriv_rationalLogDeriv_neg`, `Optimization.strictAntiOn_rationalLogDeriv`.
- `Optimization.rationalLogAlloc_pos_iff`, `Optimization.rationalLogAlloc_eq_zero_iff`,
  `Optimization.rationalLogAlloc_kkt`.
- `Optimization.monotoneOn_rationalLogAlloc`, `Optimization.strictMonoOn_rationalLogAlloc`,
  `Optimization.continuous_rationalLogAlloc`.
- `Optimization.existsUnique_rationalLogMultiplier`,
  `Optimization.isMaxOn_rationalLogSimplex_of_multiplier`,
  `Optimization.existsUnique_rationalLogSimplexMax`.

## References

* Mingyao Cui, Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi Mao, et al., *Rydberg Atomic
  Receivers for Multi-Band Communications and Sensing*, arXiv:2505.24168 (2025) (source licensed
  under CC0 1.0).
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Optimization

section RationalLogPolicy

variable {ι : Type*}

/-- Saturating rational-logarithmic coordinate utility
`w * Real.logb 2 (1 + β * x / (x + ε))`. -/
noncomputable def rationalLogUtility (w β ε x : ℝ) : ℝ :=
  w * Real.logb 2 (1 + β * x / (x + ε))

/-- Definitional unfolding of `Optimization.rationalLogUtility`. -/
theorem rationalLogUtility_def (w β ε x : ℝ) :
    rationalLogUtility w β ε x = w * Real.logb 2 (1 + β * x / (x + ε)) := by rfl

/-- Evaluation of `Optimization.rationalLogUtility` at zero allocation vanishes. -/
@[simp, grind =]
theorem rationalLogUtility_zero (w β ε : ℝ) :
    rationalLogUtility w β ε 0 = 0 := by
  simp [rationalLogUtility_def]

/-- Marginal utility `w * β * ε / (Real.log 2 * ((1 + β) * x + ε) * (x + ε))` of
`rationalLogUtility w β ε` with respect to `x`. -/
noncomputable def rationalLogDeriv (w β ε x : ℝ) : ℝ :=
  w * β * ε / (Real.log 2 * ((1 + β) * x + ε) * (x + ε))

/-- Definitional unfolding of `Optimization.rationalLogDeriv`. -/
theorem rationalLogDeriv_def (w β ε x : ℝ) :
    rationalLogDeriv w β ε x = w * β * ε / (Real.log 2 * ((1 + β) * x + ε) * (x + ε)) := by rfl

/-- Closed-form quadratic KKT water-filling allocation
`max 0 ((-(2 + β) * ε + √(β^2 * ε^2 + 4 * nu * w * β * (1 + β) * ε)) / (2 * (1 + β)))`. -/
noncomputable def rationalLogAlloc (w β ε nu : ℝ) : ℝ :=
  max 0 ((-(2 + β) * ε + Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε)) /
    (2 * (1 + β)))

/-- Definitional unfolding of `Optimization.rationalLogAlloc`. -/
theorem rationalLogAlloc_def (w β ε nu : ℝ) :
    rationalLogAlloc w β ε nu =
      max 0 ((-(2 + β) * ε + Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε)) /
        (2 * (1 + β))) := by rfl

/-- Nonnegativity of `Optimization.rationalLogAlloc`. -/
@[simp]
theorem rationalLogAlloc_nonneg (w β ε nu : ℝ) : 0 ≤ rationalLogAlloc w β ε nu := by
  rw [rationalLogAlloc_def]
  exact le_max_left _ _

/-- Exact first derivative of `rationalLogUtility w β ε` on `[0, ∞)`. -/
theorem hasDerivAt_rationalLogUtility {w β ε x : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hx : 0 ≤ x) :
    HasDerivAt (rationalLogUtility w β ε) (rationalLogDeriv w β ε x) x := by
  have hxε : x + ε ≠ 0 := by linarith
  have hnum : (1 + β) * x + ε ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun t : ℝ ↦ ((1 + β) * t + ε) / (t + ε))
      (((1 + β) * (x + ε) - ((1 + β) * x + ε) * 1) / (x + ε) ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + β) * t + ε) (1 + β) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 + β)).add_const ε
    have h2 : HasDerivAt (fun t : ℝ ↦ t + ε) 1 x := by
      simpa using (hasDerivAt_id x).add_const ε
    exact h1.div h2 hxε
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (((1 + β) * t + ε) / (t + ε)))
      ((((1 + β) * (x + ε) - ((1 + β) * x + ε) * 1) / (x + ε) ^ 2) /
        (((1 + β) * x + ε) / (x + ε))) x :=
    hdiv.log (div_ne_zero hnum hxε)
  have hscale := hlog.const_mul (w / Real.log 2)
  have hfun_eq : (fun t : ℝ ↦ (w / Real.log 2) * Real.log (((1 + β) * t + ε) / (t + ε))) =
      rationalLogUtility w β ε := by
    ext t
    by_cases ht : t + ε = 0
    · simp [rationalLogUtility_def, Real.logb, ht]
    · have hfrac : 1 + β * t / (t + ε) = ((1 + β) * t + ε) / (t + ε) := by
        field_simp [ht]
        ring
      simp only [rationalLogUtility_def, Real.logb, hfrac]
      ring
  have hderiv_eq : (w / Real.log 2) *
      ((((1 + β) * (x + ε) - ((1 + β) * x + ε) * 1) / (x + ε) ^ 2) /
        (((1 + β) * x + ε) / (x + ε))) = rationalLogDeriv w β ε x := by
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    simp only [rationalLogDeriv_def]
    field_simp [hxε, hnum, hlog2]
    ring
  rw [hfun_eq, hderiv_eq] at hscale
  exact hscale

/-- Exact second derivative of `rationalLogUtility w β ε` on `[0, ∞)`. -/
theorem hasDerivAt_rationalLogDeriv {w β ε x : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hx : 0 ≤ x) :
    HasDerivAt (rationalLogDeriv w β ε)
      (-(w * β * ε * (2 * (1 + β) * x + (2 + β) * ε)) /
        (Real.log 2 * ((1 + β) * x + ε) ^ 2 * (x + ε) ^ 2)) x := by
  have hxε : x + ε ≠ 0 := by linarith
  have hnum : (1 + β) * x + ε ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hden_ne : Real.log 2 * ((1 + β) * x + ε) * (x + ε) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlog2 hnum) hxε
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log 2 * ((1 + β) * t + ε))
      (Real.log 2 * (1 + β)) x := by
    simpa using (((hasDerivAt_id x).const_mul (1 + β)).add_const ε).const_mul (Real.log 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ t + ε) 1 x := by
    simpa using (hasDerivAt_id x).add_const ε
  have hden : HasDerivAt (fun t : ℝ ↦ Real.log 2 * ((1 + β) * t + ε) * (t + ε))
      (Real.log 2 * (1 + β) * (x + ε) + Real.log 2 * ((1 + β) * x + ε) * 1) x :=
    h1.mul h2
  have hinv := (hden.inv hden_ne).const_mul (w * β * ε)
  convert hinv using 1
  · ext t
    simp only [rationalLogDeriv_def, div_eq_mul_inv, Pi.inv_apply]
  · field_simp [hxε, hnum, hlog2]
    ring

/-- For positive `w, β, ε` and `x ≥ 0`, the second derivative of `rationalLogUtility w β ε`
at `x` is strictly negative. -/
theorem deriv_rationalLogDeriv_neg {w β ε x : ℝ}
    (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) (hx : 0 ≤ x) :
    deriv (rationalLogDeriv w β ε) x < 0 := by
  rw [(hasDerivAt_rationalLogDeriv hβ hε hx).deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : 0 < w * β * ε * (2 * (1 + β) * x + (2 + β) * ε) := by positivity
  have hden : 0 < Real.log 2 * ((1 + β) * x + ε) ^ 2 * (x + ε) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- For positive `w, β, ε`, the marginal utility `rationalLogDeriv w β ε` is strictly antitone on
`[0, ∞)`. -/
theorem strictAntiOn_rationalLogDeriv {w β ε : ℝ}
    (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) :
    StrictAntiOn (rationalLogDeriv w β ε) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  simp only [rationalLogDeriv_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx1 : 0 < (1 + β) * x + ε := by positivity
  have hx2 : 0 < x + ε := by linarith
  have hy1 : (1 + β) * x + ε < (1 + β) * y + ε := by nlinarith
  have hy2 : x + ε < y + ε := by linarith
  have hden_lt : Real.log 2 * ((1 + β) * x + ε) * (x + ε) <
      Real.log 2 * ((1 + β) * y + ε) * (y + ε) := by
    have hmul1 : Real.log 2 * ((1 + β) * x + ε) < Real.log 2 * ((1 + β) * y + ε) :=
      mul_lt_mul_of_pos_left hy1 hlog2
    exact mul_lt_mul' hmul1.le hy2 hx2.le (mul_pos hlog2 (hx1.trans hy1))
  exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt

/-- Active-set cutoff threshold: `rationalLogAlloc w β ε nu > 0 ↔ ε / (w * β) < nu`. -/
theorem rationalLogAlloc_pos_iff {w β ε nu : ℝ}
    (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) (hnu : 0 ≤ nu) :
    0 < rationalLogAlloc w β ε nu ↔ ε / (w * β) < nu := by
  simp only [rationalLogAlloc_def, lt_max_iff, lt_self_iff_false, false_or]
  have hden : 0 < 2 * (1 + β) := by positivity
  rw [div_pos_iff_of_pos_right hden]
  have hlin_nn : 0 ≤ (2 + β) * ε := by positivity
  have hrad_nn : 0 ≤ β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε := by positivity
  have hdiff : (β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε) - ((2 + β) * ε) ^ 2 =
      4 * (1 + β) * ε * (nu * (w * β) - ε) := by ring
  constructor
  · intro hlt
    have hsqrt_gt : (2 + β) * ε <
        Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε) := by linarith
    have hsq_lt := mul_self_lt_mul_self hlin_nn hsqrt_gt
    rw [Real.mul_self_sqrt hrad_nn, ← sq] at hsq_lt
    have hpos : 0 < 4 * (1 + β) * ε * (nu * (w * β) - ε) := by linarith
    have hfac : 0 < 4 * (1 + β) * ε := by positivity
    have hsub : 0 < nu * (w * β) - ε := pos_of_mul_pos_right hpos hfac.le
    exact (div_lt_iff₀ (mul_pos hw hβ)).mpr (by linarith)
  · intro hgt
    have hmul : ε < nu * (w * β) := (div_lt_iff₀ (mul_pos hw hβ)).mp hgt
    have hfac : 0 < 4 * (1 + β) * ε := by positivity
    have hpos : 0 < 4 * (1 + β) * ε * (nu * (w * β) - ε) :=
      mul_pos hfac (sub_pos.mpr hmul)
    have hsq_lt : ((2 + β) * ε) ^ 2 <
        β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε := by linarith
    have hsqrt_gt : (2 + β) * ε <
        Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε) := by
      rw [← Real.sqrt_sq hlin_nn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    linarith

/-- Inactive regime: `rationalLogAlloc w β ε nu = 0 ↔ nu ≤ ε / (w * β)` for `nu ≥ 0`. -/
theorem rationalLogAlloc_eq_zero_iff {w β ε nu : ℝ}
    (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) (hnu : 0 ≤ nu) :
    rationalLogAlloc w β ε nu = 0 ↔ nu ≤ ε / (w * β) := by
  constructor
  · intro h
    by_contra hgt
    have hpos := (rationalLogAlloc_pos_iff hw hβ hε hnu).mpr (not_le.mp hgt)
    linarith
  · intro hle
    by_contra hne
    have hpos := lt_of_le_of_ne (rationalLogAlloc_nonneg w β ε nu) (Ne.symm hne)
    have hgt := (rationalLogAlloc_pos_iff hw hβ hε hnu).mp hpos
    linarith

/-- KKT complementarity satisfied by `rationalLogAlloc w β ε nu` at multiplier
`mu = 1 / (nu * Real.log 2)`. -/
theorem rationalLogAlloc_kkt {w β ε nu : ℝ}
    (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) (hnu : 0 < nu) :
    let x := rationalLogAlloc w β ε nu
    0 ≤ x ∧ rationalLogDeriv w β ε x ≤ 1 / (nu * Real.log 2) ∧
      x * (rationalLogDeriv w β ε x - 1 / (nu * Real.log 2)) = 0 := by
  intro x
  have hx_nn : 0 ≤ x := rationalLogAlloc_nonneg w β ε nu
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt nu (ε / (w * β)) with hle | hgt
  · have hx0 : x = 0 := (rationalLogAlloc_eq_zero_iff hw hβ hε hnu.le).mpr hle
    refine ⟨hx_nn, ?_, by simp [hx0]⟩
    rw [hx0]
    simp only [rationalLogDeriv_def, mul_zero, zero_add]
    have hnu_mul : nu * (w * β) ≤ ε := (le_div_iff₀ (mul_pos hw hβ)).mp hle
    have hnum : w * β * ε / (Real.log 2 * ε * ε) = w * β / (Real.log 2 * ε) := by
      field_simp [hε.ne', hlog2.ne']
    rw [hnum, div_le_div_iff₀ (mul_pos hlog2 hε) (mul_pos hnu hlog2)]
    nlinarith
  · have hrad_nn : 0 ≤ β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε := by positivity
    have hx_eq : x = (-(2 + β) * ε + Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε)) /
        (2 * (1 + β)) := by
      change rationalLogAlloc w β ε nu = _
      rw [rationalLogAlloc_def]
      refine max_eq_right ?_
      have hpos_iff := (rationalLogAlloc_pos_iff hw hβ hε hnu.le).mpr hgt
      simp only [rationalLogAlloc_def, lt_max_iff, lt_self_iff_false, false_or] at hpos_iff
      exact hpos_iff.le
    have hlin_eq : 2 * (1 + β) * x + (2 + β) * ε =
        Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε) := by
      rw [hx_eq]
      have hden : 2 * (1 + β) ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hsq_eq : (2 * (1 + β) * x + (2 + β) * ε) ^ 2 =
        β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε := by
      rw [hlin_eq, Real.sq_sqrt hrad_nn]
    have hquad_eq : ((1 + β) * x + ε) * (x + ε) = nu * w * β * ε := by
      have hfac : 4 * (1 + β) * (((1 + β) * x + ε) * (x + ε) - nu * w * β * ε) =
          (2 * (1 + β) * x + (2 + β) * ε) ^ 2 -
            (β ^ 2 * ε ^ 2 + 4 * nu * w * β * (1 + β) * ε) := by ring
      have hzero : 4 * (1 + β) * (((1 + β) * x + ε) * (x + ε) - nu * w * β * ε) = 0 := by
        linarith
      have hpos4 : (4 * (1 + β) : ℝ) ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hpos4)
    have hderiv_eq : rationalLogDeriv w β ε x = 1 / (nu * Real.log 2) := by
      simp only [rationalLogDeriv_def]
      rw [mul_assoc (Real.log 2), hquad_eq]
      field_simp [hnu.ne', hw.ne', hβ.ne', hε.ne', hlog2.ne']
    exact ⟨hx_nn, hderiv_eq.le, by rw [hderiv_eq, sub_self, mul_zero]⟩

private lemma monotoneOn_rationalLogAlloc {w β ε : ℝ}
    (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) :
    MonotoneOn (rationalLogAlloc w β ε) (Ici 0) := by
  intro nu₁ _ nu₂ _ hle
  simp only [rationalLogAlloc_def]
  apply max_le_max le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add le_rfl
  apply Real.sqrt_le_sqrt
  have hmul : 0 ≤ 4 * w * β * (1 + β) * ε := by positivity
  have hprod : nu₁ * (4 * w * β * (1 + β) * ε) ≤ nu₂ * (4 * w * β * (1 + β) * ε) :=
    mul_le_mul_of_nonneg_right hle hmul
  linarith

private lemma strictMonoOn_rationalLogAlloc {w β ε : ℝ}
    (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) :
    StrictMonoOn (rationalLogAlloc w β ε) (Ici (ε / (w * β))) := by
  intro nu₁ hnu₁ nu₂ _ hlt
  simp only [mem_Ici] at hnu₁
  have hnu₁_nn : 0 ≤ nu₁ := le_trans (by positivity) hnu₁
  have hnu₂_pos : 0 < nu₂ := lt_of_le_of_lt hnu₁_nn hlt
  have hpos2 : 0 < rationalLogAlloc w β ε nu₂ :=
    (rationalLogAlloc_pos_iff hw hβ hε hnu₂_pos.le).mpr (lt_of_le_of_lt hnu₁ hlt)
  rcases eq_or_lt_of_le (rationalLogAlloc_nonneg w β ε nu₁) with h1_zero | h1_pos
  · rw [← h1_zero]; exact hpos2
  · have h1_eq : rationalLogAlloc w β ε nu₁ =
        (-(2 + β) * ε + Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu₁ * w * β * (1 + β) * ε)) /
          (2 * (1 + β)) := by
      rw [rationalLogAlloc_def]
      refine max_eq_right ?_
      simp only [rationalLogAlloc_def, lt_max_iff, lt_self_iff_false, false_or] at h1_pos
      exact h1_pos.le
    have h2_eq : rationalLogAlloc w β ε nu₂ =
        (-(2 + β) * ε + Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu₂ * w * β * (1 + β) * ε)) /
          (2 * (1 + β)) := by
      rw [rationalLogAlloc_def]
      refine max_eq_right ?_
      simp only [rationalLogAlloc_def, lt_max_iff, lt_self_iff_false, false_or] at hpos2
      exact hpos2.le
    rw [h1_eq, h2_eq]
    apply div_lt_div_of_pos_right _ (by positivity)
    apply add_lt_add_right
    have hrad1_nn : 0 ≤ β ^ 2 * ε ^ 2 + 4 * nu₁ * w * β * (1 + β) * ε := by positivity
    apply Real.sqrt_lt_sqrt hrad1_nn
    have hfac : 0 < 4 * w * β * (1 + β) * ε := by positivity
    nlinarith

private lemma continuous_rationalLogAlloc (w β ε : ℝ) :
    Continuous (rationalLogAlloc w β ε) := by
  unfold rationalLogAlloc
  fun_prop

private lemma exists_large_rationalLogAlloc {w β ε : ℝ}
    (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) (M : ℝ) :
    ∃ nu₀ : ℝ, 0 ≤ nu₀ ∧ M ≤ rationalLogAlloc w β ε nu₀ := by
  let B : ℝ := max 0 (2 * (1 + β) * M + (2 + β) * ε)
  have hB_nn : 0 ≤ B := le_max_left _ _
  have hfac : 0 < 4 * w * β * (1 + β) * ε := by positivity
  let nu₀ : ℝ := B ^ 2 / (4 * w * β * (1 + β) * ε)
  have hnu₀_nn : 0 ≤ nu₀ := by positivity
  refine ⟨nu₀, hnu₀_nn, ?_⟩
  have hrad_ge : B ^ 2 ≤ β ^ 2 * ε ^ 2 + 4 * nu₀ * w * β * (1 + β) * ε := by
    have hmul : 4 * nu₀ * w * β * (1 + β) * ε = B ^ 2 := by
      dsimp only [nu₀]
      field_simp [hfac.ne']
    linarith [sq_nonneg (β * ε)]
  have hsqrt_ge : B ≤ Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu₀ * w * β * (1 + β) * ε) := by
    rw [← Real.sqrt_sq hB_nn]
    exact Real.sqrt_le_sqrt hrad_ge
  have hge_lin : 2 * (1 + β) * M + (2 + β) * ε ≤
      Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu₀ * w * β * (1 + β) * ε) :=
    (le_max_right _ _).trans hsqrt_ge
  have hdiv : M ≤ (-(2 + β) * ε + Real.sqrt (β ^ 2 * ε ^ 2 + 4 * nu₀ * w * β * (1 + β) * ε)) /
      (2 * (1 + β)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [rationalLogAlloc_def]
  exact hdiv.trans (le_max_right _ _)

/-- Existence and uniqueness of the positive Lagrange multiplier `nu > 0` satisfying
`∑ i ∈ s, rationalLogAlloc (w i) (β i) (ε i) nu = P` for nonempty `s`, `P > 0`, and positive
coordinate parameters `w, β, ε`. -/
theorem existsUnique_rationalLogMultiplier {s : Finset ι} {P : ℝ} {w β ε : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P)
    (hw : ∀ i ∈ s, 0 < w i) (hβ : ∀ i ∈ s, 0 < β i) (hε : ∀ i ∈ s, 0 < ε i) :
    ∃! nu : ℝ, 0 < nu ∧ ∑ i ∈ s, rationalLogAlloc (w i) (β i) (ε i) nu = P := by
  let G : ℝ → ℝ := fun nu ↦ ∑ i ∈ s, rationalLogAlloc (w i) (β i) (ε i) nu
  have hG_cont : Continuous G := by
    change Continuous fun nu ↦ (s.val.map fun i ↦ rationalLogAlloc (w i) (β i) (ε i) nu).sum
    induction s.val using Multiset.induction with
    | empty => simp [continuous_const]
    | @cons i m ih =>
      simp_rw [Multiset.map_cons, Multiset.sum_cons]
      exact (continuous_rationalLogAlloc (w i) (β i) (ε i)).add ih
  have hG_zero : G 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact (rationalLogAlloc_eq_zero_iff (hw i hi) (hβ i hi) (hε i hi) le_rfl).mpr
      (div_nonneg (hε i hi).le (mul_pos (hw i hi) (hβ i hi)).le)
  obtain ⟨i₀, hi₀⟩ := id hs
  obtain ⟨nu_hi, hnu_hi_nn, hnu_hi_ge⟩ :=
    exists_large_rationalLogAlloc (hw i₀ hi₀) (hβ i₀ hi₀) (hε i₀ hi₀) P
  have hG_hi : P ≤ G nu_hi := by
    calc P ≤ rationalLogAlloc (w i₀) (β i₀) (ε i₀) nu_hi := hnu_hi_ge
      _ ≤ G nu_hi := Finset.single_le_sum (fun i _ ↦ rationalLogAlloc_nonneg _ _ _ _) hi₀
  obtain ⟨nuStar, hnuStar_mem, hnuStar_eq⟩ :=
    intermediate_value_Icc hnu_hi_nn hG_cont.continuousOn
      (by rw [hG_zero]; exact ⟨hP.le, hG_hi⟩)
  have hnuStar_pos : 0 < nuStar := by
    rcases eq_or_lt_of_le hnuStar_mem.1 with h0 | hpos
    · rw [← h0, hG_zero] at hnuStar_eq
      linarith
    · exact hpos
  refine ⟨nuStar, ⟨hnuStar_pos, hnuStar_eq⟩, fun nu' ⟨hnu'_pos, hnu'_eq⟩ ↦ ?_⟩
  obtain ⟨i_min, hi_min, hi_min_eq⟩ := Finset.exists_mem_eq_inf' hs fun i ↦ ε i / (w i * β i)
  let nu_min : ℝ := s.inf' hs fun i ↦ ε i / (w i * β i)
  have hnu_min_pos : 0 < nu_min := by
    change 0 < s.inf' hs fun i ↦ ε i / (w i * β i)
    rw [hi_min_eq]
    exact div_pos (hε i_min hi_min) (mul_pos (hw i_min hi_min) (hβ i_min hi_min))
  have hG_zero_of_le : ∀ nu : ℝ, 0 ≤ nu → nu ≤ nu_min → G nu = 0 := by
    intro nu hnu_nn hle
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hle_i : nu ≤ ε i / (w i * β i) :=
      hle.trans (Finset.inf'_le (fun j ↦ ε j / (w j * β j)) hi)
    exact (rationalLogAlloc_eq_zero_iff (hw i hi) (hβ i hi) (hε i hi) hnu_nn).mpr hle_i
  have hnuStar_gt : nu_min < nuStar := by
    by_contra hle
    have h0 := hG_zero_of_le nuStar hnuStar_pos.le (not_lt.mp hle)
    linarith
  have hnu'_gt : nu_min < nu' := by
    by_contra hle
    have h0 := hG_zero_of_le nu' hnu'_pos.le (not_lt.mp hle)
    linarith
  have hG_strict : ∀ a b : ℝ, nu_min < a → a < b → G a < G b := by
    intro a b ha hab
    have ha_nn : 0 ≤ a := hnu_min_pos.le.trans ha.le
    have hb_nn : 0 ≤ b := ha_nn.trans hab.le
    have ha_min : ε i_min / (w i_min * β i_min) ≤ a := by
      rw [← hi_min_eq]; exact ha.le
    have hb_min : ε i_min / (w i_min * β i_min) ≤ b := ha_min.trans hab.le
    refine Finset.sum_lt_sum
      (fun i hi ↦ monotoneOn_rationalLogAlloc (hw i hi) (hβ i hi) (hε i hi) ha_nn hb_nn hab.le)
      ⟨i_min, hi_min,
        strictMonoOn_rationalLogAlloc (hw i_min hi_min) (hβ i_min hi_min) (hε i_min hi_min)
          ha_min hb_min hab⟩
  rcases lt_trichotomy nu' nuStar with hlt | rfl | hgt
  · have := hG_strict nu' nuStar hnu'_gt hlt
    linarith
  · rfl
  · have := hG_strict nuStar nu' hnuStar_gt hgt
    linarith

/-- Existence and uniqueness of the global maximizer for saturating rational-logarithmic
simplex maximization: `α⋆ i = rationalLogAlloc (w i) (β i) (ε i) nu⋆`. -/
theorem existsUnique_rationalLogSimplexMax {s : Finset ι} {P : ℝ} {w β ε : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P)
    (hw : ∀ i ∈ s, 0 < w i) (hβ : ∀ i ∈ s, 0 < β i) (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ nu : ℝ, 0 < nu ∧
      (∀ nu' : ℝ, 0 < nu' →
        ∑ i ∈ s, rationalLogAlloc (w i) (β i) (ε i) nu' = P → nu' = nu) ∧
      let α : ι → ℝ := fun i ↦ rationalLogAlloc (w i) (β i) (ε i) nu
      α ∈ simplexBudgetSet s P ∧
      IsMaxOn (fun y : ι → ℝ ↦ ∑ i ∈ s, rationalLogUtility (w i) (β i) (ε i) (y i))
        (simplexBudgetSet s P) α ∧
      (∀ y : ι → ℝ, y ∈ simplexBudgetSet s P →
        IsMaxOn (fun z : ι → ℝ ↦ ∑ i ∈ s, rationalLogUtility (w i) (β i) (ε i) (z i))
          (simplexBudgetSet s P) y → Set.EqOn y α s) := by
  obtain ⟨nu, ⟨hnu_pos, hnu_sum⟩, hnu_uniq⟩ :=
    existsUnique_rationalLogMultiplier hs hP hw hβ hε
  refine ⟨nu, hnu_pos, fun nu' hnu'_pos hnu'_sum ↦ hnu_uniq nu' ⟨hnu'_pos, hnu'_sum⟩, ?_⟩
  dsimp only
  let α : ι → ℝ := fun i ↦ rationalLogAlloc (w i) (β i) (ε i) nu
  have hderiv : ∀ i ∈ s, ∀ x ≥ 0,
      HasDerivAt (rationalLogUtility (w i) (β i) (ε i))
        (rationalLogDeriv (w i) (β i) (ε i) x) x :=
    fun i hi x hx ↦ hasDerivAt_rationalLogUtility (hβ i hi) (hε i hi) hx
  have hstrict : ∀ i ∈ s, StrictAntiOn (rationalLogDeriv (w i) (β i) (ε i)) (Ici 0) :=
    fun i hi ↦ strictAntiOn_rationalLogDeriv (hw i hi) (hβ i hi) (hε i hi)
  have hanti : ∀ i ∈ s, AntitoneOn (rationalLogDeriv (w i) (β i) (ε i)) (Ici 0) :=
    fun i hi a ha b hb hab ↦ (hstrict i hi).antitoneOn ha hb hab
  have hkkt : ∀ i ∈ s, 0 ≤ α i ∧
      rationalLogDeriv (w i) (β i) (ε i) (α i) ≤ 1 / (nu * Real.log 2) ∧
      α i * (rationalLogDeriv (w i) (β i) (ε i) (α i) - 1 / (nu * Real.log 2)) = 0 :=
    fun i hi ↦ rationalLogAlloc_kkt (hw i hi) (hβ i hi) (hε i hi) hnu_pos
  obtain ⟨hmem, hmax⟩ := isMaxOn_simplexBudgetSet_of_kkt hderiv hanti hkkt hnu_sum
  exact ⟨hmem, hmax, fun y hy hy_max ↦
    eqOn_of_isMaxOn_simplexBudgetSet hderiv hstrict hkkt hnu_sum hy hy_max⟩

end RationalLogPolicy

section ConcreteWitnesses

/-- Concrete `Fin 2` interior witness for `existsUnique_rationalLogSimplexMax` where both
coordinates receive strictly positive allocation `(1/2, 1/2)` at `nu = 3`. -/
theorem exists_rationalLogSimplex_interior_witness_fin2 :
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let ε : Fin 2 → ℝ := fun _ ↦ 1
    let α : Fin 2 → ℝ := fun i ↦ rationalLogAlloc (w i) (β i) (ε i) 3
    (∀ i, 0 < α i) ∧
      α ∈ simplexBudgetSet Finset.univ 1 ∧
      IsMaxOn (fun y : Fin 2 → ℝ ↦ ∑ i, rationalLogUtility (w i) (β i) (ε i) (y i))
        (simplexBudgetSet Finset.univ 1) α := by
  intro w β ε α
  have hval : ∀ i : Fin 2, α i = 1 / 2 := fun i ↦ by
    dsimp only [α, w, β, ε]
    rw [rationalLogAlloc_def,
      show (1 ^ 2 * 1 ^ 2 + 4 * 3 * 1 * 1 * (1 + 1) * 1 : ℝ) = 5 ^ 2 by norm_num]
    have hsqrt : Real.sqrt ((5 : ℝ) ^ 2) = 5 := Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    norm_num
  have hpos : ∀ i : Fin 2, 0 < α i := fun i ↦ by rw [hval i]; norm_num
  have hsum : ∑ i : Fin 2, α i = 1 := by
    rw [Fin.sum_univ_two, hval 0]
    norm_num
  obtain ⟨nu, _, hnu_uniq, hmem, hmax, _⟩ := existsUnique_rationalLogSimplexMax
    (s := (Finset.univ : Finset (Fin 2))) (P := 1) (w := w) (β := β) (ε := ε)
    Finset.univ_nonempty one_pos (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos)
  have hnu_eq : (3 : ℝ) = nu := hnu_uniq 3 (by norm_num) hsum
  have hα_eq : α = fun i ↦ rationalLogAlloc (w i) (β i) (ε i) nu := by
    ext i; dsimp only [α]; rw [hnu_eq]
  refine ⟨hpos, ?_, ?_⟩
  · rw [hα_eq]; exact hmem
  · rw [hα_eq]; exact hmax

/-- Concrete `Fin 2` boundary active-set witness for `existsUnique_rationalLogSimplexMax` where
band 1 has high noise offset `ε 1 = 10` so `nu = 6 ≤ 10` forces `α 1 = 0` and `α 0 = 1`. -/
theorem exists_rationalLogSimplex_boundary_witness_fin2 :
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let ε : Fin 2 → ℝ := ![1, 10]
    let α : Fin 2 → ℝ := fun i ↦ rationalLogAlloc (w i) (β i) (ε i) 6
    α 0 = 1 ∧ α 1 = 0 ∧
      α ∈ simplexBudgetSet Finset.univ 1 ∧
      IsMaxOn (fun y : Fin 2 → ℝ ↦ ∑ i, rationalLogUtility (w i) (β i) (ε i) (y i))
        (simplexBudgetSet Finset.univ 1) α := by
  intro w β ε α
  have h0 : α 0 = 1 := by
    dsimp only [α, w, β, ε]
    rw [Matrix.cons_val_zero, rationalLogAlloc_def,
      show (1 ^ 2 * 1 ^ 2 + 4 * 6 * 1 * 1 * (1 + 1) * 1 : ℝ) = 7 ^ 2 by norm_num]
    have hsqrt : Real.sqrt ((7 : ℝ) ^ 2) = 7 := Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    norm_num
  have hε1 : (0 : ℝ) < ε 1 := by
    simp only [ε, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have h1 : α 1 = 0 := by
    refine (rationalLogAlloc_eq_zero_iff one_pos one_pos hε1 (by norm_num)).mpr ?_
    simp only [ε, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hsum : ∑ i : Fin 2, α i = 1 := by
    rw [Fin.sum_univ_two, h0, h1, add_zero]
  obtain ⟨nu, _, hnu_uniq, hmem, hmax, _⟩ := existsUnique_rationalLogSimplexMax
    (s := (Finset.univ : Finset (Fin 2))) (P := 1) (w := w) (β := β) (ε := ε)
    Finset.univ_nonempty one_pos (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos)
    (fun i _ ↦ by fin_cases i <;> simp [ε])
  have hnu_eq : (6 : ℝ) = nu := hnu_uniq 6 (by norm_num) hsum
  have hα_eq : α = fun i ↦ rationalLogAlloc (w i) (β i) (ε i) nu := by
    ext i; dsimp only [α]; rw [hnu_eq]
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [hα_eq]; exact hmem
  · rw [hα_eq]; exact hmax

end ConcreteWitnesses

end Optimization
