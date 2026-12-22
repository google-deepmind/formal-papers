/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Piecewise $C^1$ Quadratic-Extended Logarithmic Barriers

This module develops the one-dimensional piecewise $C^1$ quadratic-extended logarithmic barrier
potential and its multi-constraint maximum over finite constraint families:

1. **Piecewise $C^1$ quadratic-extended log-barrier**:
   `Optimization.quadLogBarrier` and `Optimization.quadLogBarrierDeriv` splice the classical
   logarithmic barrier $h \mapsto -\varepsilon \log h$ on $(l, \infty)$ with a matching quadratic
   polynomial on $(-\infty, l]$, yielding a globally $C^1$ function on $\mathbb{R}$ for every
   threshold $l > 0$ (`Optimization.hasDerivAt_quadLogBarrier`,
   `Optimization.contDiff_one_quadLogBarrier`).
2. **Monotonicity, convexity, and global $L$-smoothness**:
   for $\varepsilon \ge 0$ and $l > 0$, the barrier is antitone (strictly antitone for
   $\varepsilon > 0$), convex (strictly convex for $\varepsilon > 0$), satisfies the boundary lower
   bound $-\varepsilon \log l + \frac{3}{2}\varepsilon$ on $(-\infty, 0]$, and has a globally
   $(\varepsilon / l^2)$-Lipschitz derivative (`Optimization.lipschitzWith_quadLogBarrierDeriv`),
   contrasting with the classical logarithmic barrier $h \mapsto -\varepsilon \log h$ whose
   derivative blows up near $0$ (`Optimization.not_lipschitzOnWith_neg_mul_log_Ioi`).
3. **Multi-constraint maximum barrier**:
   `Optimization.maxQuadLogBarrier` aggregates a finite nonempty family of constraint values via
   `Finset.sup'`, equals the barrier evaluated at `Finset.inf'` for $\varepsilon \ge 0$ and $l > 0$,
   preserves continuity, preserves convexity when composed with concave constraint functions on a
   convex set, and is invariant under index permutations.
4. **Non-vacuity and sharpness witnesses**:
   concrete evaluations at $\varepsilon = 1, l = 1$ and counterexamples at $\varepsilon = -1, l = 1$
   showing that convexity and antitonicity fail without $\varepsilon \ge 0$.

## Main declarations

* `Optimization.quadLogBarrier`, `Optimization.quadLogBarrier_def`,
  `Optimization.quadLogBarrier_of_lt`, `Optimization.quadLogBarrier_of_le`,
  `Optimization.quadLogBarrier_at_threshold`, `Optimization.quadLogBarrier_zero_eps`,
  `Optimization.quadLogBarrier_mul`.
* `Optimization.quadLogBarrierDeriv`, `Optimization.quadLogBarrierDeriv_def`,
  `Optimization.quadLogBarrierDeriv_of_lt`, `Optimization.quadLogBarrierDeriv_of_le`,
  `Optimization.quadLogBarrierDeriv_at_threshold`.
* `Optimization.hasDerivAt_quadLogBarrier`, `Optimization.deriv_quadLogBarrier`,
  `Optimization.continuous_quadLogBarrierDeriv`, `Optimization.contDiff_one_quadLogBarrier`,
  `Optimization.continuous_quadLogBarrier`.
* `Optimization.quadLogBarrierDeriv_nonpos`, `Optimization.quadLogBarrierDeriv_neg`,
  `Optimization.antitone_quadLogBarrier`, `Optimization.strictAnti_quadLogBarrier`,
  `Optimization.monotone_quadLogBarrierDeriv`, `Optimization.convexOn_univ_quadLogBarrier`,
  `Optimization.strictConvexOn_univ_quadLogBarrier`,
  `Optimization.lipschitzWith_quadLogBarrierDeriv`,
  `Optimization.not_lipschitzOnWith_neg_mul_log_Ioi`,
  `Optimization.quadLogBarrier_ge_of_nonpos`.
* `Optimization.maxQuadLogBarrier`, `Optimization.maxQuadLogBarrier_def`,
  `Optimization.le_maxQuadLogBarrier`, `Optimization.maxQuadLogBarrier_le_iff`,
  `Optimization.maxQuadLogBarrier_eq_quadLogBarrier_inf'`,
  `Optimization.continuous_maxQuadLogBarrier`,
  `Optimization.convexOn_maxQuadLogBarrier_of_concaveOn`,
  `Optimization.maxQuadLogBarrier_comp_equiv`.
* `Optimization.quadLogBarrier_one_one_one`, `Optimization.quadLogBarrierDeriv_one_one_one`,
  `Optimization.quadLogBarrier_one_one_zero`,
  `Optimization.not_convexOn_univ_quadLogBarrier_neg_one`,
  `Optimization.not_antitone_quadLogBarrier_neg_one`.

## References

* Qian Zhang, Shanqing Liu, Jerome Darbon, George Karniadakis, *A Transformer-based Approach for
  Real-time Multi-agent Path Planning with Varying Initial/Final Conditions*, arXiv:2610.30388
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Optimization

/-! ### 1. Definitions and basic algebraic API -/

section Basic

/-- Piecewise $C^1$ quadratic-extended logarithmic barrier with barrier parameter `ε` and
switching threshold `l`: equals `-(ε * Real.log h)` for `l < h` and its matching quadratic
extension `-(ε * Real.log l) + (ε / 2) * (((h - 2 * l) / l) ^ 2 - 1)` for `h ≤ l`. -/
def quadLogBarrier (ε l h : ℝ) : ℝ :=
  if l < h then -(ε * Real.log h)
  else -(ε * Real.log l) + (ε / 2) * (((h - 2 * l) / l) ^ 2 - 1)

/-- Definitional formula for `Optimization.quadLogBarrier`. -/
theorem quadLogBarrier_def (ε l h : ℝ) :
    quadLogBarrier ε l h =
      if l < h then -(ε * Real.log h)
      else -(ε * Real.log l) + (ε / 2) * (((h - 2 * l) / l) ^ 2 - 1) := rfl

@[simp, grind =]
theorem quadLogBarrier_of_lt {ε l h : ℝ} (hlh : l < h) :
    quadLogBarrier ε l h = -(ε * Real.log h) := by
  simp [quadLogBarrier_def, hlh]

@[simp, grind =]
theorem quadLogBarrier_of_le {ε l h : ℝ} (hhl : h ≤ l) :
    quadLogBarrier ε l h = -(ε * Real.log l) + (ε / 2) * (((h - 2 * l) / l) ^ 2 - 1) := by
  simp [quadLogBarrier_def, not_lt.mpr hhl]

/-- At the switching threshold `h = l` with `l ≠ 0`,
`quadLogBarrier ε l l = -(ε * Real.log l)`. -/
theorem quadLogBarrier_at_threshold {ε l : ℝ} (hl : l ≠ 0) :
    quadLogBarrier ε l l = -(ε * Real.log l) := by
  rw [quadLogBarrier_of_le le_rfl]
  have h1 : (l - 2 * l) / l = -1 := by
    field_simp [hl]
    ring
  rw [h1]
  ring

@[simp, grind =]
theorem quadLogBarrier_zero_eps (l h : ℝ) : quadLogBarrier 0 l h = 0 := by
  rw [quadLogBarrier_def]
  split_ifs <;> ring

/-- Homogeneity of `quadLogBarrier` in the barrier parameter `ε`. -/
theorem quadLogBarrier_mul (c ε l h : ℝ) :
    quadLogBarrier (c * ε) l h = c * quadLogBarrier ε l h := by
  rw [quadLogBarrier_def, quadLogBarrier_def]
  split_ifs <;> ring

/-- Derivative of the piecewise $C^1$ quadratic-extended logarithmic barrier `quadLogBarrier ε l`:
equals `-(ε / h)` for `l < h` and `ε * (h - 2 * l) / l ^ 2` for `h ≤ l`. -/
def quadLogBarrierDeriv (ε l h : ℝ) : ℝ :=
  if l < h then -(ε / h) else ε * (h - 2 * l) / l ^ 2

/-- Definitional formula for `Optimization.quadLogBarrierDeriv`. -/
theorem quadLogBarrierDeriv_def (ε l h : ℝ) :
    quadLogBarrierDeriv ε l h = if l < h then -(ε / h) else ε * (h - 2 * l) / l ^ 2 := rfl

@[simp, grind =]
theorem quadLogBarrierDeriv_of_lt {ε l h : ℝ} (hlh : l < h) :
    quadLogBarrierDeriv ε l h = -(ε / h) := by
  simp [quadLogBarrierDeriv_def, hlh]

@[simp, grind =]
theorem quadLogBarrierDeriv_of_le {ε l h : ℝ} (hhl : h ≤ l) :
    quadLogBarrierDeriv ε l h = ε * (h - 2 * l) / l ^ 2 := by
  simp [quadLogBarrierDeriv_def, not_lt.mpr hhl]

/-- At the switching threshold `h = l` with `l ≠ 0`, `quadLogBarrierDeriv ε l l = -(ε / l)`. -/
theorem quadLogBarrierDeriv_at_threshold {ε l : ℝ} (hl : l ≠ 0) :
    quadLogBarrierDeriv ε l l = -(ε / l) := by
  rw [quadLogBarrierDeriv_of_le le_rfl]
  field_simp [hl]
  ring

end Basic

/-! ### 2. Global $C^1$ regularity -/

section Smoothness

private lemma hasDerivAt_neg_mul_log {ε h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(ε * Real.log t)) (-(ε / h)) h := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ε * Real.log t) (ε * h⁻¹) h :=
    (Real.hasDerivAt_log hh).const_mul ε
  have h2 : HasDerivAt (fun t : ℝ ↦ -(ε * Real.log t)) (-(ε * h⁻¹)) h := h1.neg
  rwa [← div_eq_mul_inv] at h2

private lemma hasDerivAt_quadBranch (ε l h : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(ε * Real.log l) + (ε / 2) * (((t - 2 * l) / l) ^ 2 - 1))
      (ε * (h - 2 * l) / l ^ 2) h := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - 2 * l) / l) (1 / l) h := by
    simpa using ((hasDerivAt_id h).sub_const (2 * l)).div_const l
  have hsq : HasDerivAt (fun t : ℝ ↦ ((t - 2 * l) / l) ^ 2 - 1)
      (2 * ((h - 2 * l) / l) ^ (2 - 1) * (1 / l)) h :=
    (hlin.pow 2).sub_const 1
  have htot : HasDerivAt
      (fun t : ℝ ↦ -(ε * Real.log l) + (ε / 2) * (((t - 2 * l) / l) ^ 2 - 1))
      ((ε / 2) * (2 * ((h - 2 * l) / l) ^ (2 - 1) * (1 / l))) h :=
    (hsq.const_mul (ε / 2)).const_add (-(ε * Real.log l))
  convert htot using 1
  norm_num only
  field_simp [hl]

/-- For every threshold `l > 0`, `quadLogBarrier ε l` is differentiable everywhere on `ℝ` with
derivative `quadLogBarrierDeriv ε l h` at `h`, matching both value and derivative `-(ε / l)` at
the junction `h = l`. -/
theorem hasDerivAt_quadLogBarrier {l : ℝ} (hl : 0 < l) (ε h : ℝ) :
    HasDerivAt (quadLogBarrier ε l) (quadLogBarrierDeriv ε l h) h := by
  rcases lt_trichotomy l h with hlh | rfl | hhl
  · rw [quadLogBarrierDeriv_of_lt hlh]
    have hEq : quadLogBarrier ε l =ᶠ[𝓝 h] fun t : ℝ ↦ -(ε * Real.log t) := by
      filter_upwards [Ioi_mem_nhds hlh] with t ht
      exact quadLogBarrier_of_lt ht
    exact (hasDerivAt_neg_mul_log (hl.trans hlh).ne').congr_of_eventuallyEq hEq
  · rw [quadLogBarrierDeriv_at_threshold hl.ne']
    have hLeft : HasDerivWithinAt (quadLogBarrier ε l) (-(ε / l)) (Iic l) l := by
      have hQuad : HasDerivWithinAt
          (fun t : ℝ ↦ -(ε * Real.log l) + (ε / 2) * (((t - 2 * l) / l) ^ 2 - 1))
          (-(ε / l)) (Iic l) l := by
        have h := (hasDerivAt_quadBranch ε l l hl.ne').hasDerivWithinAt (s := Iic l)
        convert h using 1
        field_simp [hl.ne']
        ring
      exact hQuad.congr (fun t ht ↦ quadLogBarrier_of_le ht) (quadLogBarrier_of_le le_rfl)
    have hRight : HasDerivWithinAt (quadLogBarrier ε l) (-(ε / l)) (Ici l) l := by
      have hLog : HasDerivWithinAt (fun t : ℝ ↦ -(ε * Real.log t)) (-(ε / l)) (Ioi l) l :=
        (hasDerivAt_neg_mul_log hl.ne').hasDerivWithinAt
      have hLog' : HasDerivWithinAt (quadLogBarrier ε l) (-(ε / l)) (Ioi l) l :=
        hLog.congr (fun t ht ↦ quadLogBarrier_of_lt ht) (quadLogBarrier_at_threshold hl.ne')
      exact hLog'.Ici_of_Ioi
    simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hLeft.union hRight
  · rw [quadLogBarrierDeriv_of_le hhl.le]
    have hEq : quadLogBarrier ε l =ᶠ[𝓝 h]
        fun t : ℝ ↦ -(ε * Real.log l) + (ε / 2) * (((t - 2 * l) / l) ^ 2 - 1) := by
      filter_upwards [Iio_mem_nhds hhl] with t ht
      exact quadLogBarrier_of_le ht.le
    exact (hasDerivAt_quadBranch ε l h hl.ne').congr_of_eventuallyEq hEq

/-- Explicit formula for `deriv (quadLogBarrier ε l) h` when `0 < l`. -/
@[simp, grind =]
theorem deriv_quadLogBarrier {l : ℝ} (hl : 0 < l) (ε h : ℝ) :
    deriv (quadLogBarrier ε l) h = quadLogBarrierDeriv ε l h :=
  (hasDerivAt_quadLogBarrier hl ε h).deriv

/-- For every threshold `l > 0`, the derivative `quadLogBarrierDeriv ε l` is continuous on
`ℝ`. -/
theorem continuous_quadLogBarrierDeriv {l : ℝ} (hl : 0 < l) (ε : ℝ) :
    Continuous (quadLogBarrierDeriv ε l) := by
  rw [continuous_iff_continuousAt]
  intro h
  rcases lt_trichotomy l h with hlh | rfl | hhl
  · have hEq : quadLogBarrierDeriv ε l =ᶠ[𝓝 h] fun t : ℝ ↦ -(ε / t) := by
      filter_upwards [Ioi_mem_nhds hlh] with t ht
      exact quadLogBarrierDeriv_of_lt ht
    have hCont : ContinuousAt (fun t : ℝ ↦ -(ε / t)) h :=
      (continuousAt_const.div continuousAt_id (hl.trans hlh).ne').neg
    exact hCont.congr hEq.symm
  · have hLeft : ContinuousWithinAt (quadLogBarrierDeriv ε l) (Iic l) l := by
      have hPoly : ContinuousWithinAt (fun t : ℝ ↦ ε * (t - 2 * l) / l ^ 2) (Iic l) l :=
        (((continuous_id.sub continuous_const).const_mul ε).div_const (l ^ 2)).continuousWithinAt
      exact hPoly.congr (fun t ht ↦ quadLogBarrierDeriv_of_le ht)
        (quadLogBarrierDeriv_of_le le_rfl)
    have hRight : ContinuousWithinAt (quadLogBarrierDeriv ε l) (Ici l) l := by
      have hInv : ContinuousWithinAt (fun t : ℝ ↦ -(ε / t)) (Ici l) l :=
        (continuousAt_const.div continuousAt_id hl.ne').neg.continuousWithinAt
      refine hInv.congr (fun t ht ↦ ?_) (quadLogBarrierDeriv_at_threshold hl.ne')
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact quadLogBarrierDeriv_at_threshold hl.ne'
      · exact quadLogBarrierDeriv_of_lt hlt
    simpa [Iic_union_Ici, continuousWithinAt_univ] using hLeft.union hRight
  · have hEq : quadLogBarrierDeriv ε l =ᶠ[𝓝 h] fun t : ℝ ↦ ε * (t - 2 * l) / l ^ 2 := by
      filter_upwards [Iio_mem_nhds hhl] with t ht
      exact quadLogBarrierDeriv_of_le ht.le
    have hCont : ContinuousAt (fun t : ℝ ↦ ε * (t - 2 * l) / l ^ 2) h :=
      (((continuous_id.sub continuous_const).const_mul ε).div_const (l ^ 2)).continuousAt
    exact hCont.congr hEq.symm

/-- For every threshold `l > 0`, `quadLogBarrier ε l` is globally $C^1$ on `ℝ`. -/
theorem contDiff_one_quadLogBarrier {l : ℝ} (hl : 0 < l) (ε : ℝ) :
    ContDiff ℝ 1 (quadLogBarrier ε l) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun h ↦ (hasDerivAt_quadLogBarrier hl ε h).differentiableAt, ?_⟩
  have hEq : deriv (quadLogBarrier ε l) = quadLogBarrierDeriv ε l :=
    funext (deriv_quadLogBarrier hl ε)
  rw [hEq]
  exact continuous_quadLogBarrierDeriv hl ε

/-- For every threshold `l > 0`, `quadLogBarrier ε l` is globally continuous on `ℝ`. -/
theorem continuous_quadLogBarrier {l : ℝ} (hl : 0 < l) (ε : ℝ) :
    Continuous (quadLogBarrier ε l) :=
  (contDiff_one_quadLogBarrier hl ε).continuous

end Smoothness

/-! ### 3. Monotonicity, convexity, Lipschitz gradient, and boundary lower bound -/

section MonotonicityConvexityLipschitz

/-- For `0 ≤ ε` and `0 < l`, the derivative `quadLogBarrierDeriv ε l h` is nonpositive for all
`h : ℝ`. -/
theorem quadLogBarrierDeriv_nonpos {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 < l) (h : ℝ) :
    quadLogBarrierDeriv ε l h ≤ 0 := by
  by_cases hlh : l < h
  · rw [quadLogBarrierDeriv_of_lt hlh]
    exact neg_nonpos.mpr (div_nonneg hε (hl.trans hlh).le)
  · rw [quadLogBarrierDeriv_of_le (not_lt.mp hlh)]
    have hsub : h - 2 * l ≤ 0 := by linarith [not_lt.mp hlh]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε hsub) (sq_nonneg l)

/-- For `0 < ε` and `0 < l`, the derivative `quadLogBarrierDeriv ε l h` is strictly negative for
all `h : ℝ`. -/
theorem quadLogBarrierDeriv_neg {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) (h : ℝ) :
    quadLogBarrierDeriv ε l h < 0 := by
  by_cases hlh : l < h
  · rw [quadLogBarrierDeriv_of_lt hlh]
    exact neg_neg_of_pos (div_pos hε (hl.trans hlh))
  · rw [quadLogBarrierDeriv_of_le (not_lt.mp hlh)]
    have hsub : h - 2 * l < 0 := by linarith [not_lt.mp hlh]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε hsub) (sq_pos_of_pos hl)

/-- For `0 ≤ ε` and `0 < l`, `quadLogBarrier ε l` is antitone on `ℝ`. -/
theorem antitone_quadLogBarrier {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 < l) :
    Antitone (quadLogBarrier ε l) :=
  antitone_of_deriv_nonpos (fun h ↦ (hasDerivAt_quadLogBarrier hl ε h).differentiableAt)
    (fun h ↦ by rw [deriv_quadLogBarrier hl]; exact quadLogBarrierDeriv_nonpos hε hl h)

/-- For `0 < ε` and `0 < l`, `quadLogBarrier ε l` is strictly antitone on `ℝ`. -/
theorem strictAnti_quadLogBarrier {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) :
    StrictAnti (quadLogBarrier ε l) :=
  strictAnti_of_deriv_neg
    (fun h ↦ by rw [deriv_quadLogBarrier hl]; exact quadLogBarrierDeriv_neg hε hl h)

/-- For `0 ≤ ε` and `0 < l`, `quadLogBarrierDeriv ε l` is monotone on `ℝ`. -/
theorem monotone_quadLogBarrierDeriv {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 < l) :
    Monotone (quadLogBarrierDeriv ε l) := by
  intro x y hxy
  by_cases hx : l < x
  · have hy : l < y := hx.trans_le hxy
    rw [quadLogBarrierDeriv_of_lt hx, quadLogBarrierDeriv_of_lt hy]
    exact neg_le_neg (div_le_div_of_nonneg_left hε (hl.trans hx) hxy)
  · by_cases hy : l < y
    · have h1 : quadLogBarrierDeriv ε l x ≤ quadLogBarrierDeriv ε l l := by
        rw [quadLogBarrierDeriv_of_le (not_lt.mp hx), quadLogBarrierDeriv_of_le le_rfl]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [not_lt.mp hx]) hε) (sq_nonneg l)
      have h2 : quadLogBarrierDeriv ε l l ≤ quadLogBarrierDeriv ε l y := by
        rw [quadLogBarrierDeriv_at_threshold hl.ne', quadLogBarrierDeriv_of_lt hy]
        exact neg_le_neg (div_le_div_of_nonneg_left hε hl hy.le)
      exact h1.trans h2
    · rw [quadLogBarrierDeriv_of_le (not_lt.mp hx), quadLogBarrierDeriv_of_le (not_lt.mp hy)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hε) (sq_nonneg l)

private lemma strictMono_quadLogBarrierDeriv {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) :
    StrictMono (quadLogBarrierDeriv ε l) := by
  intro x y hxy
  by_cases hx : l < x
  · have hy : l < y := hx.trans hxy
    rw [quadLogBarrierDeriv_of_lt hx, quadLogBarrierDeriv_of_lt hy]
    exact neg_lt_neg (div_lt_div_of_pos_left hε (hl.trans hx) hxy)
  · by_cases hy : l < y
    · have h1 : quadLogBarrierDeriv ε l x ≤ quadLogBarrierDeriv ε l l :=
        monotone_quadLogBarrierDeriv hε.le hl (not_lt.mp hx)
      have h2 : quadLogBarrierDeriv ε l l < quadLogBarrierDeriv ε l y := by
        rw [quadLogBarrierDeriv_at_threshold hl.ne', quadLogBarrierDeriv_of_lt hy]
        exact neg_lt_neg (div_lt_div_of_pos_left hε hl hy)
      exact h1.trans_lt h2
    · rw [quadLogBarrierDeriv_of_le (not_lt.mp hx), quadLogBarrierDeriv_of_le (not_lt.mp hy)]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (by linarith) hε) (sq_pos_of_pos hl)

/-- For `0 ≤ ε` and `0 < l`, `quadLogBarrier ε l` is convex on `Set.univ`. -/
theorem convexOn_univ_quadLogBarrier {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 < l) :
    ConvexOn ℝ Set.univ (quadLogBarrier ε l) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ (continuous_quadLogBarrier hl ε).continuousOn
    (fun h _ ↦ (hasDerivAt_quadLogBarrier hl ε h).differentiableAt.differentiableWithinAt) ?_
  intro x _ y _ hxy
  rw [deriv_quadLogBarrier hl, deriv_quadLogBarrier hl]
  exact monotone_quadLogBarrierDeriv hε hl hxy

/-- For `0 < ε` and `0 < l`, `quadLogBarrier ε l` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_univ_quadLogBarrier {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) :
    StrictConvexOn ℝ Set.univ (quadLogBarrier ε l) := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (continuous_quadLogBarrier hl ε).continuousOn ?_
  intro x _ y _ hxy
  rw [deriv_quadLogBarrier hl, deriv_quadLogBarrier hl]
  exact strictMono_quadLogBarrierDeriv hε hl hxy

private lemma quadLogBarrierDeriv_sub_le_of_le {ε l x y : ℝ} (hε : 0 ≤ ε) (hl : 0 < l)
    (hxy : x ≤ y) :
    quadLogBarrierDeriv ε l y - quadLogBarrierDeriv ε l x ≤ (ε / l ^ 2) * (y - x) := by
  by_cases hx : l < x
  · have hy : l < y := hx.trans_le hxy
    rw [quadLogBarrierDeriv_of_lt hy, quadLogBarrierDeriv_of_lt hx]
    have hdiff : -(ε / y) - -(ε / x) = ε * (y - x) / (x * y) := by
      have hx0 : x ≠ 0 := (hl.trans hx).ne'
      have hy0 : y ≠ 0 := (hl.trans hy).ne'
      field_simp [hx0, hy0]
      ring
    rw [hdiff, div_mul_eq_mul_div]
    have hl2 : l ^ 2 ≤ x * y := by nlinarith
    exact div_le_div_of_nonneg_left (mul_nonneg hε (sub_nonneg.mpr hxy)) (sq_pos_of_pos hl) hl2
  · by_cases hy : l < y
    · have h1 : quadLogBarrierDeriv ε l y - quadLogBarrierDeriv ε l l ≤
          (ε / l ^ 2) * (y - l) := by
        rw [quadLogBarrierDeriv_of_lt hy, quadLogBarrierDeriv_at_threshold hl.ne']
        have hdiff : -(ε / y) - -(ε / l) = ε * (y - l) / (l * y) := by
          have hy0 : y ≠ 0 := (hl.trans hy).ne'
          field_simp [hl.ne', hy0]
          ring
        rw [hdiff, div_mul_eq_mul_div]
        have hl2 : l ^ 2 ≤ l * y := by nlinarith
        exact div_le_div_of_nonneg_left
          (mul_nonneg hε (sub_nonneg.mpr hy.le)) (sq_pos_of_pos hl) hl2
      have h2 : quadLogBarrierDeriv ε l l - quadLogBarrierDeriv ε l x =
          (ε / l ^ 2) * (l - x) := by
        rw [quadLogBarrierDeriv_of_le le_rfl, quadLogBarrierDeriv_of_le (not_lt.mp hx)]
        ring
      linarith
    · rw [quadLogBarrierDeriv_of_le (not_lt.mp hy), quadLogBarrierDeriv_of_le (not_lt.mp hx)]
      exact le_of_eq (by ring)

/-- For `0 ≤ ε` and `0 < l`, the derivative `quadLogBarrierDeriv ε l` is globally
`(ε / l ^ 2)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_quadLogBarrierDeriv {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 < l) :
    LipschitzWith ⟨ε / l ^ 2, div_nonneg hε (sq_nonneg l)⟩ (quadLogBarrierDeriv ε l) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have hmono : 0 ≤ quadLogBarrierDeriv ε l y - quadLogBarrierDeriv ε l x :=
      sub_nonneg.mpr (monotone_quadLogBarrierDeriv hε hl hxy)
    rw [abs_sub_comm, abs_of_nonneg hmono, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact quadLogBarrierDeriv_sub_le_of_le hε hl hxy
  · have hmono : 0 ≤ quadLogBarrierDeriv ε l x - quadLogBarrierDeriv ε l y :=
      sub_nonneg.mpr (monotone_quadLogBarrierDeriv hε hl hyx)
    rw [abs_of_nonneg hmono, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact quadLogBarrierDeriv_sub_le_of_le hε hl hyx

/-- Contrast with the classical unextended logarithmic barrier: for `0 < ε`, the map
`h ↦ -(ε * Real.log h)` is not Lipschitz on `Set.Ioi 0` for any constant `K : ℝ≥0`. -/
theorem not_lipschitzOnWith_neg_mul_log_Ioi {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ¬ LipschitzOnWith K (fun h : ℝ ↦ -(ε * Real.log h)) (Set.Ioi 0) := by
  intro hLip
  rw [lipschitzOnWith_iff_dist_le_mul] at hLip
  let M : ℝ := (K : ℝ) / ε + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (div_nonneg K.coe_nonneg hε.le) one_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  let x : ℝ := (Real.exp 1 * M)⁻¹
  let y : ℝ := M⁻¹
  have hx : x ∈ Set.Ioi (0 : ℝ) := inv_pos.mpr (mul_pos he_pos hM_pos)
  have hy : y ∈ Set.Ioi (0 : ℝ) := inv_pos.mpr hM_pos
  have hbound := hLip x hx y hy
  simp only [Real.dist_eq] at hbound
  have hlog : Real.log y - Real.log x = 1 := by
    rw [← Real.log_div hy.ne' hx.ne']
    have hdiv : y / x = Real.exp 1 := by
      dsimp [x, y]
      field_simp [hM_pos.ne', he_pos.ne']
    rw [hdiv, Real.log_exp]
  have hlhs : |-(ε * Real.log x) - -(ε * Real.log y)| = ε := by
    have h1 : -(ε * Real.log x) - -(ε * Real.log y) = ε * (Real.log y - Real.log x) := by ring
    rw [h1, hlog, mul_one, abs_of_pos hε]
  have hxy_le : |x - y| ≤ M⁻¹ := by
    have h1 : y - x = (Real.exp 1 - 1) / (Real.exp 1 * M) := by
      dsimp [x, y]
      field_simp [hM_pos.ne', he_pos.ne']
    have hpos : 0 ≤ y - x := by
      rw [h1]
      exact div_nonneg (sub_nonneg.mpr he_gt_one.le) (mul_pos he_pos hM_pos).le
    rw [abs_sub_comm, abs_of_nonneg hpos, h1]
    have hnum : Real.exp 1 - 1 ≤ Real.exp 1 := by linarith
    have hden : 0 < Real.exp 1 * M := mul_pos he_pos hM_pos
    calc (Real.exp 1 - 1) / (Real.exp 1 * M)
        ≤ Real.exp 1 / (Real.exp 1 * M) := div_le_div_of_nonneg_right hnum hden.le
      _ = M⁻¹ := by field_simp [hM_pos.ne', he_pos.ne']
  rw [hlhs] at hbound
  have hK : ε ≤ (K : ℝ) * M⁻¹ :=
    hbound.trans (mul_le_mul_of_nonneg_left hxy_le K.coe_nonneg)
  have hKM : ε * M ≤ (K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hK hM_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hM_pos.ne', mul_one] at hmul
  have hM_eq : ε * M = (K : ℝ) + ε := by
    dsimp [M]
    field_simp [hε.ne']
  linarith

/-- Boundary lower bound: for `0 ≤ ε`, `0 < l`, and every `h ≤ 0`, the quadratic-extended
barrier is bounded below by `-(ε * Real.log l) + 3 * ε / 2`. -/
theorem quadLogBarrier_ge_of_nonpos {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 < l)
    {h : ℝ} (hh : h ≤ 0) :
    -(ε * Real.log l) + 3 * ε / 2 ≤ quadLogBarrier ε l h := by
  have h0 : quadLogBarrier ε l 0 = -(ε * Real.log l) + 3 * ε / 2 := by
    rw [quadLogBarrier_of_le hl.le]
    have hdiv : (0 - 2 * l) / l = -2 := by
      field_simp [hl.ne']
      ring
    rw [hdiv]
    ring
  rw [← h0]
  exact antitone_quadLogBarrier hε hl hh

end MonotonicityConvexityLipschitz

/-! ### 4. Multi-constraint maximum barrier -/

section MaxBarrier

/-- Multi-constraint maximum barrier aggregating `quadLogBarrier ε l (h i)` over a nonempty finite
constraint set `s`. -/
def maxQuadLogBarrier {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (ε l : ℝ) (h : ι → ℝ) : ℝ :=
  s.sup' hs (fun i ↦ quadLogBarrier ε l (h i))

/-- Definitional formula for `Optimization.maxQuadLogBarrier`. -/
theorem maxQuadLogBarrier_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (ε l : ℝ) (h : ι → ℝ) :
    maxQuadLogBarrier s hs ε l h = s.sup' hs (fun i ↦ quadLogBarrier ε l (h i)) := rfl

/-- Each individual barrier value in `s` is bounded above by `maxQuadLogBarrier`. -/
theorem le_maxQuadLogBarrier {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ε l : ℝ) (h : ι → ℝ) {i : ι} (hi : i ∈ s) :
    quadLogBarrier ε l (h i) ≤ maxQuadLogBarrier s hs ε l h :=
  Finset.le_sup' (fun j ↦ quadLogBarrier ε l (h j)) hi

/-- Upper bound characterization for `Optimization.maxQuadLogBarrier`. -/
@[simp, grind =]
theorem maxQuadLogBarrier_le_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ε l : ℝ) (h : ι → ℝ) {b : ℝ} :
    maxQuadLogBarrier s hs ε l h ≤ b ↔ ∀ i ∈ s, quadLogBarrier ε l (h i) ≤ b :=
  Finset.sup'_le_iff hs (fun i ↦ quadLogBarrier ε l (h i))

/-- For `0 ≤ ε` and `0 < l`, the maximum quadratic-extended log-barrier over `s` equals the
barrier evaluated at the minimum constraint value `s.inf' hs h`. -/
theorem maxQuadLogBarrier_eq_quadLogBarrier_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 < l) (h : ι → ℝ) :
    maxQuadLogBarrier s hs ε l h = quadLogBarrier ε l (s.inf' hs h) := by
  apply le_antisymm
  · rw [maxQuadLogBarrier_le_iff]
    intro i hi
    exact antitone_quadLogBarrier hε hl (Finset.inf'_le h hi)
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hs h
    rw [hmin]
    exact le_maxQuadLogBarrier hs ε l h hi₀

/-- Continuity of `x ↦ maxQuadLogBarrier s hs ε l (fun i ↦ h i x)` for `0 < l` when each
constraint function `h i` (`i ∈ s`) is continuous. -/
theorem continuous_maxQuadLogBarrier {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) {ε l : ℝ} (hl : 0 < l) (h : ι → X → ℝ)
    (hh : ∀ i ∈ s, Continuous (h i)) :
    Continuous (fun x ↦ maxQuadLogBarrier s hs ε l (fun i ↦ h i x)) := by
  have hcomp : ∀ i ∈ s, Continuous (fun x ↦ quadLogBarrier ε l (h i x)) :=
    fun i hi ↦ (continuous_quadLogBarrier hl ε).comp (hh i hi)
  simpa only [maxQuadLogBarrier_def] using Continuous.finset_sup'_apply hs hcomp

/-- Convexity of `x ↦ maxQuadLogBarrier s hs ε l (fun i ↦ h i x)` on a convex set `S` when
`0 ≤ ε`, `0 < l`, and each constraint function `h i` (`i ∈ s`) is concave on `S`. -/
theorem convexOn_maxQuadLogBarrier_of_concaveOn {ι E : Type*}
    [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (hs : s.Nonempty) {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 < l)
    {S : Set E} (hS : Convex ℝ S) (h : ι → E → ℝ)
    (hh : ∀ i ∈ s, ConcaveOn ℝ S (h i)) :
    ConvexOn ℝ S (fun x ↦ maxQuadLogBarrier s hs ε l (fun i ↦ h i x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [maxQuadLogBarrier_le_iff]
  intro i hi
  have hconc : a • h i x + b • h i y ≤ h i (a • x + b • y) :=
    (hh i hi).2 hx hy ha hb hab
  have h1 : quadLogBarrier ε l (h i (a • x + b • y)) ≤
      quadLogBarrier ε l (a • h i x + b • h i y) :=
    antitone_quadLogBarrier hε hl hconc
  have h2 : quadLogBarrier ε l (a • h i x + b • h i y) ≤
      a • quadLogBarrier ε l (h i x) + b • quadLogBarrier ε l (h i y) :=
    (convexOn_univ_quadLogBarrier hε hl).2 (mem_univ _) (mem_univ _) ha hb hab
  have hxle : quadLogBarrier ε l (h i x) ≤ maxQuadLogBarrier s hs ε l (fun j ↦ h j x) :=
    le_maxQuadLogBarrier hs ε l (fun j ↦ h j x) hi
  have hyle : quadLogBarrier ε l (h i y) ≤ maxQuadLogBarrier s hs ε l (fun j ↦ h j y) :=
    le_maxQuadLogBarrier hs ε l (fun j ↦ h j y) hi
  exact (h1.trans h2).trans (add_le_add (mul_le_mul_of_nonneg_left hxle ha)
    (mul_le_mul_of_nonneg_left hyle hb))

/-- Permutation invariance of `maxQuadLogBarrier` over `Finset.univ` under any equivalence
`e : ι ≃ ι`. -/
theorem maxQuadLogBarrier_comp_equiv {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι ≃ ι) (ε l : ℝ) (h : ι → ℝ) :
    maxQuadLogBarrier Finset.univ Finset.univ_nonempty ε l (h ∘ e) =
      maxQuadLogBarrier Finset.univ Finset.univ_nonempty ε l h := by
  apply le_antisymm
  · rw [maxQuadLogBarrier_le_iff]
    intro i _
    exact le_maxQuadLogBarrier Finset.univ_nonempty ε l h (Finset.mem_univ (e i))
  · rw [maxQuadLogBarrier_le_iff]
    intro i _
    have hi : quadLogBarrier ε l ((h ∘ e) (e.symm i)) ≤
        maxQuadLogBarrier Finset.univ Finset.univ_nonempty ε l (h ∘ e) :=
      le_maxQuadLogBarrier Finset.univ_nonempty ε l (h ∘ e) (Finset.mem_univ (e.symm i))
    simpa [Function.comp_apply] using hi

end MaxBarrier

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness at `ε = 1`, `l = 1`, `h = 1`: `quadLogBarrier 1 1 1 = 0`. -/
theorem quadLogBarrier_one_one_one : quadLogBarrier 1 1 1 = 0 := by
  rw [quadLogBarrier_at_threshold one_ne_zero, Real.log_one, mul_zero, neg_zero]

/-- Concrete derivative witness at `ε = 1`, `l = 1`, `h = 1`:
`quadLogBarrierDeriv 1 1 1 = -1`. -/
theorem quadLogBarrierDeriv_one_one_one : quadLogBarrierDeriv 1 1 1 = -1 := by
  rw [quadLogBarrierDeriv_at_threshold one_ne_zero, div_one]

/-- Concrete boundary witness at `ε = 1`, `l = 1`, `h = 0`: `quadLogBarrier 1 1 0 = 3 / 2`. -/
theorem quadLogBarrier_one_one_zero : quadLogBarrier 1 1 0 = 3 / 2 := by
  rw [quadLogBarrier_of_le (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]
  norm_num

/-- Sharpness witness for convexity: at `ε = -1` and `l = 1`, `quadLogBarrier (-1) 1` fails to be
convex on `Set.univ`. -/
theorem not_convexOn_univ_quadLogBarrier_neg_one :
    ¬ ConvexOn ℝ Set.univ (quadLogBarrier (-1) 1) := by
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : quadLogBarrier (-1) 1 0 = -(3 / 2 : ℝ) := by
    rw [quadLogBarrier_of_le (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]
    norm_num
  have h1 : quadLogBarrier (-1) 1 1 = 0 := by
    rw [quadLogBarrier_at_threshold one_ne_zero, Real.log_one, mul_zero, neg_zero]
  have hhalf : quadLogBarrier (-1) 1 (1 / 2) = -(5 / 8 : ℝ) := by
    rw [quadLogBarrier_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Real.log_one]
    norm_num
  have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  rw [harg, hhalf, h0, h1] at hmid
  norm_num at hmid

/-- Sharpness witness for antitonicity: at `ε = -1` and `l = 1`, `quadLogBarrier (-1) 1` fails to
be antitone on `ℝ`. -/
theorem not_antitone_quadLogBarrier_neg_one :
    ¬ Antitone (quadLogBarrier (-1) 1) := by
  intro hanti
  have hle := hanti (zero_le_one : (0 : ℝ) ≤ 1)
  have h0 : quadLogBarrier (-1) 1 0 = -(3 / 2 : ℝ) := by
    rw [quadLogBarrier_of_le (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]
    norm_num
  have h1 : quadLogBarrier (-1) 1 1 = 0 := by
    rw [quadLogBarrier_at_threshold one_ne_zero, Real.log_one, mul_zero, neg_zero]
  rw [h0, h1] at hle
  norm_num at hle

end Witnesses

end Optimization
