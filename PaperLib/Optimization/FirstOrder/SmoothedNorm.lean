/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# The Smoothed Euclidean Norm, Conjugate Duality, and Dual Proximal Maps

This module develops the convex analysis and Hilbert proximal calculus of the smoothed Euclidean
norm `Optimization.smoothedNorm α t := Real.sqrt (α + ‖t‖ ^ 2)` (`α ≥ 0`) and its extended-real
Legendre–Fenchel conjugate `Optimization.smoothedNormDual α s`:

- **Smoothed Euclidean norm (`Optimization.smoothedNorm`)**: `1`-Lipschitz continuity
  (`abs_smoothedNorm_sub_le`), global convexity on any real seminormed space
  (`convexOn_smoothedNorm`), extended-real properness/lower-semicontinuity/epigraphical convexity,
  and Fréchet differentiability and gradient formula `(Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t` for `α > 0`.
- **Extended-real Fenchel conjugate (`Optimization.smoothedNormDual`)**: exact computation on any
  real inner product space (`fenchelConjugate_smoothedNorm_eq`), specialization at `α = 0` to the
  characteristic indicator of the closed unit ball (`smoothedNormDual_zero_alpha`), properness,
  epigraphical convexity, lower semicontinuity, completeness-free biconjugation
  (`fenchelConjugate_smoothedNormDual_eq`), and the closed unit-ball variational supremum formula
  (`smoothedNorm_eq_sSup_closedBall`).
- **Subdifferentials and dual Hilbert proximal operators**: complete characterization of
  `TauCeti.subdifferential (innerₗ E) (smoothedNormDual α)` both at `α = 0` (normal cone of the
  unit ball) and for `α > 0` (`mem_subdifferential_smoothedNormDual_iff_of_pos`, which is empty on
  the unit sphere), together with closed-form radial proximal formulas
  `VariationalAnalysis.proximalOp (smoothedNormDual α) σ w` via the unique root `r ∈ (0, 1)` of
  `r * (1 + σ * Real.sqrt α / Real.sqrt (1 - r ^ 2)) = ‖w‖` (`w ≠ 0`).
- **Nontrivial positive, negative, and sharpness witnesses**: concrete calculations on
  `EuclideanSpace ℝ (Fin 2)` and `ℝ` verifying `smoothedNorm_eq_sSup_closedBall`, `proximalOp` at
  `α = 0` and `α = 1`, `⊤` evaluation outside the closed unit ball, and emptiness of the
  subdifferential on the boundary `|p| = 1` for `α > 0`.

## Main declarations

- `Optimization.smoothedNorm`, `Optimization.smoothedNorm_def`, `Optimization.smoothedNorm_apply`,
  `Optimization.smoothedNorm_zero`, `Optimization.smoothedNorm_neg`,
  `Optimization.smoothedNorm_zero_alpha`, `Optimization.smoothedNorm_nonneg`,
  `Optimization.smoothedNorm_pos`, `Optimization.abs_smoothedNorm_sub_le`,
  `Optimization.continuous_smoothedNorm`, `Optimization.convexOn_smoothedNorm`,
  `Optimization.isProperPotential_smoothedNorm_ereal`,
  `Optimization.lowerSemicontinuous_smoothedNorm_ereal`,
  `Optimization.convex_epigraph_smoothedNorm_ereal`, `Optimization.hasFDerivAt_smoothedNorm`,
  `Optimization.hasGradientAt_smoothedNorm`, `Optimization.gradient_smoothedNorm`.
- `Optimization.smoothedNormDual`, `Optimization.smoothedNormDual_def`,
  `Optimization.smoothedNormDual_of_norm_le`, `Optimization.smoothedNormDual_of_one_lt_norm`,
  `Optimization.smoothedNormDual_zero_alpha`, `Optimization.smoothedNormDual_ne_bot`,
  `Optimization.smoothedNormDual_nonpos_of_norm_le`,
  `Optimization.fenchelConjugate_smoothedNorm_eq`,
  `Optimization.isProperPotential_smoothedNormDual`,
  `Optimization.convex_epigraph_smoothedNormDual`,
  `Optimization.lowerSemicontinuous_smoothedNormDual`,
  `Optimization.fenchelConjugate_smoothedNormDual_eq`,
  `Optimization.smoothedNorm_eq_sSup_closedBall`.
- `Optimization.mem_subdifferential_smoothedNormDual_zero_iff`,
  `Optimization.smul_mem_subdifferential_smoothedNormDual_of_norm_lt_one`,
  `Optimization.mem_subdifferential_smoothedNormDual_iff_of_pos`,
  `Optimization.subdifferential_smoothedNormDual_eq_empty_of_one_le_norm`,
  `Optimization.proximalOp_smoothedNormDual_zero_alpha`,
  `Optimization.proximalOp_smoothedNormDual_zero`,
  `Optimization.existsUnique_radial_smoothedNormDual_root`,
  `Optimization.eq_proximalOp_smoothedNormDual_iff_of_pos`,
  `Optimization.norm_proximalOp_smoothedNormDual_lt_one_of_pos`,
  `Optimization.proximalOp_smoothedNormDual_eq_smul_of_pos`,
  `Optimization.existsUnique_radial_proximalOp_smoothedNormDual_of_pos`.
- `Optimization.smoothedNorm_witness_sSup_closedBall`,
  `Optimization.proximalOp_smoothedNormDual_zero_alpha_witness`,
  `Optimization.proximalOp_smoothedNormDual_pos_witness`,
  `Optimization.smoothedNormDual_eq_top_witness`,
  `Optimization.subdifferential_smoothedNormDual_boundary_empty_witness`.

## References

* Zhi-Feng Pang, Yuping Duan, *Primal-dual method to the minimized surface regularization for
  image restoration*, arXiv:1605.09113 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Optimization

/-! ### 1. Smoothed Euclidean norm and regularity -/

section SmoothedNorm

private lemma le_sqrt_mul_sqrt_of_nonneg {α u v : ℝ} (hα : 0 ≤ α) :
    α + u * v ≤ Real.sqrt (α + u ^ 2) * Real.sqrt (α + v ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (u - v)]

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The smoothed Euclidean norm $\sqrt{\alpha + \|t\|^2}$ on a seminormed additive group. -/
noncomputable def smoothedNorm (α : ℝ) (t : E) : ℝ :=
  Real.sqrt (α + ‖t‖ ^ 2)

/-- Definitional unfolding of `Optimization.smoothedNorm`. -/
theorem smoothedNorm_def (α : ℝ) (t : E) :
    smoothedNorm α t = Real.sqrt (α + ‖t‖ ^ 2) := rfl

/-- Evaluation rule for `Optimization.smoothedNorm`. -/
@[simp, grind =]
theorem smoothedNorm_apply (α : ℝ) (t : E) :
    smoothedNorm α t = Real.sqrt (α + ‖t‖ ^ 2) := rfl

/-- Evaluating `smoothedNorm α` at `0` gives `Real.sqrt α`. -/
theorem smoothedNorm_zero (α : ℝ) : smoothedNorm α (0 : E) = Real.sqrt α := by
  simp

/-- `smoothedNorm α` is even in its vector argument. -/
theorem smoothedNorm_neg (α : ℝ) (t : E) : smoothedNorm α (-t) = smoothedNorm α t := by
  simp

/-- At `α = 0`, `smoothedNorm 0 t` reduces to `‖t‖`. -/
theorem smoothedNorm_zero_alpha (t : E) : smoothedNorm 0 t = ‖t‖ := by
  rw [smoothedNorm_def, zero_add, Real.sqrt_sq (norm_nonneg t)]

/-- `smoothedNorm α t` is always nonnegative. -/
theorem smoothedNorm_nonneg (α : ℝ) (t : E) : 0 ≤ smoothedNorm α t :=
  Real.sqrt_nonneg _

/-- For `0 < α`, `smoothedNorm α t` is strictly positive everywhere. -/
theorem smoothedNorm_pos {α : ℝ} (hα : 0 < α) (t : E) : 0 < smoothedNorm α t :=
  Real.sqrt_pos.2 (by positivity)

/-- For `0 ≤ α`, `smoothedNorm α` is `1`-Lipschitz:
`|smoothedNorm α x - smoothedNorm α y| ≤ ‖x - y‖`. -/
theorem abs_smoothedNorm_sub_le {α : ℝ} (hα : 0 ≤ α) (x y : E) :
    |smoothedNorm α x - smoothedNorm α y| ≤ ‖x - y‖ := by
  rw [smoothedNorm_def, smoothedNorm_def]
  have hmul := le_sqrt_mul_sqrt_of_nonneg (u := ‖x‖) (v := ‖y‖) hα
  have hsqx : Real.sqrt (α + ‖x‖ ^ 2) ^ 2 = α + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsqy : Real.sqrt (α + ‖y‖ ^ 2) ^ 2 = α + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm_diff : (‖x‖ - ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have h := abs_norm_sub_norm_le x y
    rw [← sq_abs (‖x‖ - ‖y‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq : (Real.sqrt (α + ‖x‖ ^ 2) - Real.sqrt (α + ‖y‖ ^ 2)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    linarith [show (Real.sqrt (α + ‖x‖ ^ 2) - Real.sqrt (α + ‖y‖ ^ 2)) ^ 2 =
      Real.sqrt (α + ‖x‖ ^ 2) ^ 2 + Real.sqrt (α + ‖y‖ ^ 2) ^ 2 -
        2 * (Real.sqrt (α + ‖x‖ ^ 2) * Real.sqrt (α + ‖y‖ ^ 2)) by ring]
  exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg _))

/-- `smoothedNorm α` is continuous on `E` for every `α : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_smoothedNorm (α : ℝ) : Continuous (smoothedNorm α : E → ℝ) := by
  rw [show (smoothedNorm α : E → ℝ) = fun x ↦ Real.sqrt (α + ‖x‖ ^ 2) from
    funext (smoothedNorm_def α)]
  exact (continuous_const.add (continuous_norm.pow 2)).sqrt

/-- The extended-real coercion of `smoothedNorm α` is a proper potential. -/
theorem isProperPotential_smoothedNorm_ereal (α : ℝ) :
    VariationalAnalysis.IsProperPotential (fun t : E ↦ (smoothedNorm α t : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- The extended-real coercion of `smoothedNorm α` is lower semicontinuous. -/
theorem lowerSemicontinuous_smoothedNorm_ereal (α : ℝ) :
    LowerSemicontinuous (fun t : E ↦ (smoothedNorm α t : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_smoothedNorm α)).lowerSemicontinuous

end Seminormed

section NormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `0 ≤ α`, `smoothedNorm α` is convex on `Set.univ`. -/
theorem convexOn_smoothedNorm {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ (Set.univ : Set E) (smoothedNorm α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smoothedNorm_def, smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hmul := le_sqrt_mul_sqrt_of_nonneg (u := ‖x‖) (v := ‖y‖) hα
  have hsqx : Real.sqrt (α + ‖x‖ ^ 2) ^ 2 = α + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsqy : Real.sqrt (α + ‖y‖ ^ 2) ^ 2 = α + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hα_split : α = (a + b) ^ 2 * α := by rw [hab, one_pow, one_mul]
  have hpow : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc α + ‖a • x + b • y‖ ^ 2
      ≤ α + (a * ‖x‖ + b * ‖y‖) ^ 2 := by linarith
    _ = a ^ 2 * (α + ‖x‖ ^ 2) + b ^ 2 * (α + ‖y‖ ^ 2) + 2 * a * b * (α + ‖x‖ * ‖y‖) := by
        conv_lhs => rw [hα_split]
        ring
    _ ≤ a ^ 2 * Real.sqrt (α + ‖x‖ ^ 2) ^ 2 + b ^ 2 * Real.sqrt (α + ‖y‖ ^ 2) ^ 2 +
          2 * a * b * (Real.sqrt (α + ‖x‖ ^ 2) * Real.sqrt (α + ‖y‖ ^ 2)) := by
        rw [hsqx, hsqy]
        gcongr
    _ = (a * Real.sqrt (α + ‖x‖ ^ 2) + b * Real.sqrt (α + ‖y‖ ^ 2)) ^ 2 := by ring

/-- For `0 ≤ α`, the extended-real coercion of `smoothedNorm α` has convex real epigraph. -/
theorem convex_epigraph_smoothedNorm_ereal {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ {p : E × ℝ | (smoothedNorm α p.1 : EReal) ≤ p.2} := by
  convert (convexOn_smoothedNorm hα).convex_epigraph using 1
  ext ⟨z, r⟩
  simp [EReal.coe_le_coe_iff]

end NormedSpace

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 < α`, `smoothedNorm α` is Fréchet differentiable everywhere with derivative
`innerSL ℝ ((Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t)`. -/
theorem hasFDerivAt_smoothedNorm {α : ℝ} (hα : 0 < α) (t : E) :
    HasFDerivAt (smoothedNorm α) (innerSL ℝ ((Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t)) t := by
  have hpos : 0 < α + ‖t‖ ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (α + ‖t‖ ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : HasFDerivAt (fun x : E ↦ α + ‖x‖ ^ 2) (2 • innerSL ℝ t) t :=
    (hasStrictFDerivAt_norm_sq t).hasFDerivAt.const_add α
  have hsqrt := hsq.sqrt hpos.ne'
  have heq : (1 / (2 * Real.sqrt (α + ‖t‖ ^ 2))) • (2 • innerSL ℝ t) =
      innerSL ℝ ((Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t) := by
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hs_pos.ne']
  rw [heq] at hsqrt
  have hfn : smoothedNorm α = fun y : E ↦ Real.sqrt (α + ‖y‖ ^ 2) :=
    funext (smoothedNorm_def α)
  rw [hfn]
  exact hsqrt

/-- For `0 < α` on a Hilbert space, `smoothedNorm α` has gradient
`(Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t` at `t`. -/
theorem hasGradientAt_smoothedNorm [CompleteSpace E] {α : ℝ} (hα : 0 < α) (t : E) :
    HasGradientAt (smoothedNorm α) ((Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t) t := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ E ((Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t) =
      innerSL ℝ ((Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t) := rfl
  rw [hdual]
  exact hasFDerivAt_smoothedNorm hα t

/-- For `0 < α` on a Hilbert space, `gradient (smoothedNorm α) t` equals
`(Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t`. -/
theorem gradient_smoothedNorm [CompleteSpace E] {α : ℝ} (hα : 0 < α) (t : E) :
    gradient (smoothedNorm α) t = (Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t :=
  (hasGradientAt_smoothedNorm hα t).gradient

end Calculus

end SmoothedNorm

/-! ### 2. Extended-real Fenchel conjugate `smoothedNormDual` -/

section SmoothedNormDualDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The extended-real Fenchel conjugate of `smoothedNorm α`: `-Real.sqrt (α * (1 - ‖s‖ ^ 2))` on
the closed unit ball `‖s‖ ≤ 1` and `⊤` outside. -/
noncomputable def smoothedNormDual (α : ℝ) (s : E) : EReal := by
  classical exact if ‖s‖ ≤ 1 then ((-Real.sqrt (α * (1 - ‖s‖ ^ 2)) : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `Optimization.smoothedNormDual`. -/
theorem smoothedNormDual_def (α : ℝ) (s : E) :
    smoothedNormDual α s =
      (by classical exact if ‖s‖ ≤ 1 then ((-Real.sqrt (α * (1 - ‖s‖ ^ 2)) : ℝ) : EReal) else ⊤) :=
  rfl

/-- Evaluation of `smoothedNormDual α` inside the closed unit ball `‖s‖ ≤ 1`. -/
@[simp, grind =]
theorem smoothedNormDual_of_norm_le {α : ℝ} {s : E} (hs : ‖s‖ ≤ 1) :
    smoothedNormDual α s = -(Real.sqrt (α * (1 - ‖s‖ ^ 2)) : EReal) := by
  classical
  simp [smoothedNormDual_def, hs]

/-- Evaluation of `smoothedNormDual α` outside the closed unit ball `1 < ‖s‖`. -/
@[simp, grind =]
theorem smoothedNormDual_of_one_lt_norm {α : ℝ} {s : E} (hs : 1 < ‖s‖) :
    smoothedNormDual α s = ⊤ := by
  classical
  simp [smoothedNormDual_def, not_le.2 hs]

/-- At `α = 0`, `smoothedNormDual 0` coincides with the characteristic indicator of the closed unit
ball `Metric.closedBall (0 : E) 1`. -/
theorem smoothedNormDual_zero_alpha (s : E) :
    smoothedNormDual 0 s = VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) 1) s := by
  by_cases hs : ‖s‖ ≤ 1
  · rw [smoothedNormDual_of_norm_le hs,
      VariationalAnalysis.charIndicator_of_mem (mem_closedBall_zero_iff.2 hs)]
    simp
  · rw [smoothedNormDual_of_one_lt_norm (lt_of_not_ge hs),
      VariationalAnalysis.charIndicator_of_notMem (mt mem_closedBall_zero_iff.1 hs)]

/-- `smoothedNormDual α s` never takes the value `-∞`. -/
theorem smoothedNormDual_ne_bot (α : ℝ) (s : E) : smoothedNormDual α s ≠ ⊥ := by
  by_cases hs : ‖s‖ ≤ 1
  · rw [smoothedNormDual_of_norm_le hs]
    simp
  · rw [smoothedNormDual_of_one_lt_norm (lt_of_not_ge hs)]
    exact top_ne_bot

/-- Inside the closed unit ball `‖s‖ ≤ 1`, `smoothedNormDual α s` is nonpositive. -/
theorem smoothedNormDual_nonpos_of_norm_le {α : ℝ} {s : E} (hs : ‖s‖ ≤ 1) :
    smoothedNormDual α s ≤ 0 := by
  rw [smoothedNormDual_of_norm_le hs, ← EReal.coe_zero, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith [Real.sqrt_nonneg (α * (1 - ‖s‖ ^ 2))]

/-- `smoothedNormDual α` is a proper extended-real potential. -/
theorem isProperPotential_smoothedNormDual (α : ℝ) :
    VariationalAnalysis.IsProperPotential (smoothedNormDual α : E → EReal) :=
  ⟨smoothedNormDual_ne_bot α, 0, by
    rw [smoothedNormDual_of_norm_le (by simp)]
    simp⟩

end SmoothedNormDualDefs

section FenchelConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_add_sqrt_le_smoothedNorm {α : ℝ} (hα : 0 ≤ α) {s : E} (hs : ‖s‖ ≤ 1) (t : E) :
    ⟪t, s⟫_ℝ + Real.sqrt (α * (1 - ‖s‖ ^ 2)) ≤ smoothedNorm α t := by
  rw [smoothedNorm_def]
  have h1s : 0 ≤ 1 - ‖s‖ ^ 2 := sub_nonneg.2 (by nlinarith [norm_nonneg s])
  have hmul_sqrt : Real.sqrt (α * (1 - ‖s‖ ^ 2)) = Real.sqrt α * Real.sqrt (1 - ‖s‖ ^ 2) :=
    Real.sqrt_mul hα _
  have hsq1 : Real.sqrt (1 - ‖s‖ ^ 2) ^ 2 = 1 - ‖s‖ ^ 2 := Real.sq_sqrt h1s
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα
  have hsq : (‖t‖ * ‖s‖ + Real.sqrt (α * (1 - ‖s‖ ^ 2))) ^ 2 ≤ α + ‖t‖ ^ 2 := by
    have hdiff : α + ‖t‖ ^ 2 - (‖t‖ * ‖s‖ + Real.sqrt α * Real.sqrt (1 - ‖s‖ ^ 2)) ^ 2 =
        (‖t‖ * Real.sqrt (1 - ‖s‖ ^ 2) - ‖s‖ * Real.sqrt α) ^ 2 := by
      have hexp1 : (‖t‖ * ‖s‖ + Real.sqrt α * Real.sqrt (1 - ‖s‖ ^ 2)) ^ 2 =
          ‖t‖ ^ 2 * ‖s‖ ^ 2 + 2 * ‖t‖ * ‖s‖ * Real.sqrt α * Real.sqrt (1 - ‖s‖ ^ 2) +
            Real.sqrt α ^ 2 * Real.sqrt (1 - ‖s‖ ^ 2) ^ 2 := by ring
      have hexp2 : (‖t‖ * Real.sqrt (1 - ‖s‖ ^ 2) - ‖s‖ * Real.sqrt α) ^ 2 =
          ‖t‖ ^ 2 * Real.sqrt (1 - ‖s‖ ^ 2) ^ 2 -
            2 * ‖t‖ * ‖s‖ * Real.sqrt α * Real.sqrt (1 - ‖s‖ ^ 2) +
            ‖s‖ ^ 2 * Real.sqrt α ^ 2 := by ring
      rw [hexp1, hexp2, hsq1, hsqα]
      ring
    rw [hmul_sqrt]
    linarith [sq_nonneg (‖t‖ * Real.sqrt (1 - ‖s‖ ^ 2) - ‖s‖ * Real.sqrt α)]
  calc ⟪t, s⟫_ℝ + Real.sqrt (α * (1 - ‖s‖ ^ 2))
      ≤ ‖t‖ * ‖s‖ + Real.sqrt (α * (1 - ‖s‖ ^ 2)) := by
        linarith [real_inner_le_norm t s]
    _ ≤ Real.sqrt (α + ‖t‖ ^ 2) := Real.le_sqrt_of_sq_le hsq

private lemma exists_mem_closedBall_eq_smoothedNorm {α : ℝ} (hα : 0 ≤ α) (t : E) :
    ∃ s ∈ Metric.closedBall (0 : E) 1,
      ⟪t, s⟫_ℝ + Real.sqrt (α * (1 - ‖s‖ ^ 2)) = smoothedNorm α t := by
  by_cases hzero : α = 0 ∧ t = 0
  · refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    simp [hzero.1, hzero.2]
  · have hpos : 0 < α + ‖t‖ ^ 2 := by
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have ht : t ≠ 0 := fun ht0 ↦ hzero ⟨rfl, ht0⟩
        have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
        positivity
      · positivity
    have hs_pos : 0 < Real.sqrt (α + ‖t‖ ^ 2) := Real.sqrt_pos.2 hpos
    let d : ℝ := Real.sqrt (α + ‖t‖ ^ 2)
    let s : E := d⁻¹ • t
    have hd_sq : d ^ 2 = α + ‖t‖ ^ 2 := Real.sq_sqrt hpos.le
    have hs_norm : ‖s‖ = ‖t‖ / d := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le), inv_mul_eq_div]
    have hs_le : ‖s‖ ≤ 1 := by
      rw [hs_norm, div_le_one hs_pos]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hs_sq_compl : 1 - ‖s‖ ^ 2 = α / d ^ 2 := by
      rw [hs_norm, div_pow, hd_sq]
      field_simp [hpos.ne']
      ring
    have hsqrt_compl : Real.sqrt (α * (1 - ‖s‖ ^ 2)) = α / d := by
      rw [hs_sq_compl, ← mul_div_assoc, ← sq, Real.sqrt_div (sq_nonneg α),
        Real.sqrt_sq hα, Real.sqrt_sq hs_pos.le]
    refine ⟨s, mem_closedBall_zero_iff.2 hs_le, ?_⟩
    rw [hsqrt_compl, real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div]
    calc ‖t‖ ^ 2 / d + α / d = (α + ‖t‖ ^ 2) / d := by ring
      _ = d ^ 2 / d := by rw [hd_sq]
      _ = d := by field_simp [hs_pos.ne']

/-- **Exact Legendre–Fenchel conjugate of the smoothed Euclidean norm**: for `0 ≤ α` on any real
inner product space `E`, `(smoothedNorm α)⋆ = smoothedNormDual α`. -/
theorem fenchelConjugate_smoothedNorm_eq {α : ℝ} (hα : 0 ≤ α) (s : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun t ↦ (smoothedNorm α t : EReal)) s =
      smoothedNormDual α s := by
  rcases lt_trichotomy ‖s‖ 1 with hs_lt | hs_eq | hs_gt
  · have hs_le : ‖s‖ ≤ 1 := hs_lt.le
    rw [smoothedNormDual_of_norm_le hs_le]
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun t ↦ ?_) ?_
    · rw [innerₗ_apply_apply, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [inner_add_sqrt_le_smoothedNorm hα hs_le t]
    · have h1s : 0 < 1 - ‖s‖ ^ 2 := sub_pos.2 (by nlinarith [norm_nonneg s])
      have hd_pos : 0 < Real.sqrt (1 - ‖s‖ ^ 2) := Real.sqrt_pos.2 h1s
      let c : ℝ := Real.sqrt α / Real.sqrt (1 - ‖s‖ ^ 2)
      let t₀ : E := c • s
      have hc_nonneg : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) hd_pos.le
      have hα_t₀ : α + ‖t₀‖ ^ 2 = α / (1 - ‖s‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg hc_nonneg, mul_pow]
        dsimp only [c]
        rw [div_pow, Real.sq_sqrt hα, Real.sq_sqrt h1s.le]
        field_simp [h1s.ne']
        ring
      have hsn_t₀ : smoothedNorm α t₀ = Real.sqrt α / Real.sqrt (1 - ‖s‖ ^ 2) := by
        rw [smoothedNorm_def, hα_t₀, Real.sqrt_div hα]
      have heval : ⟪t₀, s⟫_ℝ - smoothedNorm α t₀ = -Real.sqrt (α * (1 - ‖s‖ ^ 2)) := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hsn_t₀, Real.sqrt_mul hα]
        dsimp only [c]
        have hd_sq : Real.sqrt (1 - ‖s‖ ^ 2) ^ 2 = 1 - ‖s‖ ^ 2 := Real.sq_sqrt h1s.le
        field_simp [hd_pos.ne']
        rw [hd_sq]
        ring
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun t ↦ (smoothedNorm α t : EReal)) t₀ s
      rwa [innerₗ_apply_apply, ← EReal.coe_sub, heval, EReal.coe_neg] at hsub
  · rw [smoothedNormDual_of_norm_le hs_eq.le, hs_eq]
    simp only [one_pow, sub_self, mul_zero, Real.sqrt_zero, EReal.coe_zero, neg_zero]
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun t ↦ ?_) ?_
    · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_nonpos]
      have h := inner_add_sqrt_le_smoothedNorm hα hs_eq.le t
      rw [hs_eq] at h
      simp only [one_pow, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h
      exact sub_nonpos.2 h
    · by_contra! hlt
      set F := TauCeti.fenchelConjugate (innerₗ E) (fun t ↦ (smoothedNorm α t : EReal)) s
      have hne_bot : F ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) s
      have hne_top : F ≠ ⊤ := hlt.ne_top
      set r : ℝ := F.toReal
      have hr_eq : (r : EReal) = F := EReal.coe_toReal hne_top hne_bot
      have hr_neg : r < 0 := by
        rw [← hr_eq] at hlt
        exact EReal.coe_lt_coe_iff.1 (by simpa using hlt)
      let ε : ℝ := -r / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (α / (2 * ε))
      have h_ineq : α + (n : ℝ) ^ 2 < ((n : ℝ) + ε) ^ 2 := by
        have h2ε : 0 < 2 * ε := by linarith
        have hlt2 := (div_lt_iff₀ h2ε).1 hn
        nlinarith [sq_pos_of_pos hε]
      have hsqrt_lt : Real.sqrt (α + (n : ℝ) ^ 2) < (n : ℝ) + ε :=
        Real.sqrt_lt' (by positivity) |>.2 h_ineq
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun t ↦ (smoothedNorm α t : EReal)) ((n : ℝ) • s) s
      change ((⟪(n : ℝ) • s, s⟫_ℝ : EReal) - (smoothedNorm α ((n : ℝ) • s) : EReal)) ≤ F at hsub
      rw [← hr_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, smoothedNorm_def, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_natCast, hs_eq, one_pow,
        mul_one] at hsub
      dsimp only [ε] at hsqrt_lt
      linarith
  · rw [smoothedNormDual_of_one_lt_norm hs_gt]
    by_contra hne_top
    set F := TauCeti.fenchelConjugate (innerₗ E) (fun t ↦ (smoothedNorm α t : EReal)) s
    have hne_bot : F ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) s
    set r : ℝ := F.toReal
    have hr_eq : (r : EReal) = F := EReal.coe_toReal hne_top hne_bot
    have hnorm_pos : 0 < ‖s‖ := zero_lt_one.trans hs_gt
    have hstep : 0 < ‖s‖ * (‖s‖ - 1) := mul_pos hnorm_pos (sub_pos.2 hs_gt)
    let c : ℝ := max 0 ((r + 1 + Real.sqrt α) / (‖s‖ * (‖s‖ - 1)))
    have hc0 : 0 ≤ c := le_max_left _ _
    have hc1 : r + 1 + Real.sqrt α ≤ c * (‖s‖ * (‖s‖ - 1)) :=
      (div_le_iff₀ hstep).1 (le_max_right _ _)
    have hsqrt_le : smoothedNorm α (c • s) ≤ Real.sqrt α + c * ‖s‖ := by
      rw [smoothedNorm_def, norm_smul, Real.norm_of_nonneg hc0]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hα, Real.sqrt_nonneg α, mul_nonneg hc0 hnorm_pos.le]
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun t ↦ (smoothedNorm α t : EReal)) (c • s) s
    change ((⟪c • s, s⟫_ℝ : EReal) - (smoothedNorm α (c • s) : EReal)) ≤ F at hsub
    rw [← hr_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hsub
    linarith

/-- For `0 ≤ α`, `smoothedNormDual α` has convex real epigraph. -/
theorem convex_epigraph_smoothedNormDual {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ {p : E × ℝ | smoothedNormDual α p.1 ≤ (p.2 : EReal)} := by
  have hfun : smoothedNormDual α =
      TauCeti.fenchelConjugate (innerₗ E) (fun t ↦ (smoothedNorm α t : EReal)) :=
    funext fun s ↦ (fenchelConjugate_smoothedNorm_eq hα s).symm
  rw [hfun]
  exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) _

/-- For `0 ≤ α`, `smoothedNormDual α` is lower semicontinuous on `E`. -/
theorem lowerSemicontinuous_smoothedNormDual {α : ℝ} (hα : 0 ≤ α) :
    LowerSemicontinuous (smoothedNormDual α : E → EReal) := by
  have hfun : smoothedNormDual α =
      TauCeti.fenchelConjugate (innerₗ E) (fun t ↦ (smoothedNorm α t : EReal)) :=
    funext fun s ↦ (fenchelConjugate_smoothedNorm_eq hα s).symm
  rw [hfun]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

/-- **Biconjugation of the smoothed Euclidean norm without completeness**: for `0 ≤ α` on any real
inner product space `E`, `(smoothedNormDual α)⋆ t = smoothedNorm α t`. -/
theorem fenchelConjugate_smoothedNormDual_eq {α : ℝ} (hα : 0 ≤ α) (t : E) :
    TauCeti.fenchelConjugate (innerₗ E) (smoothedNormDual α) t = (smoothedNorm α t : EReal) := by
  have hfun : smoothedNormDual α =
      TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (smoothedNorm α u : EReal)) :=
    funext fun s ↦ (fenchelConjugate_smoothedNorm_eq hα s).symm
  refine le_antisymm ?_ ?_
  · rw [hfun]
    simpa only [flip_innerₗ] using
      TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ E)
        (fun u ↦ (smoothedNorm α u : EReal)) t
  · obtain ⟨s, hs_ball, hs_eq⟩ := exists_mem_closedBall_eq_smoothedNorm hα t
    have hs_norm : ‖s‖ ≤ 1 := mem_closedBall_zero_iff.1 hs_ball
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (smoothedNormDual α) s t
    rw [innerₗ_apply_apply, real_inner_comm, smoothedNormDual_of_norm_le hs_norm,
      ← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add, hs_eq] at hsub
    exact hsub

/-- **Closed unit-ball variational supremum representation of `smoothedNorm`**: for `0 ≤ α`,
`smoothedNorm α t = sSup ((fun s ↦ ⟪t, s⟫_ℝ + Real.sqrt (α * (1 - ‖s‖ ^ 2))) '' closedBall 0 1)`. -/
theorem smoothedNorm_eq_sSup_closedBall {α : ℝ} (hα : 0 ≤ α) (t : E) :
    smoothedNorm α t =
      sSup ((fun s : E ↦ ⟪t, s⟫_ℝ + Real.sqrt (α * (1 - ‖s‖ ^ 2))) '' Metric.closedBall 0 1) := by
  set S : Set ℝ :=
    (fun s : E ↦ ⟪t, s⟫_ℝ + Real.sqrt (α * (1 - ‖s‖ ^ 2))) '' Metric.closedBall 0 1
  have hS_ne : S.Nonempty := ⟨_, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hS_bdd : ∀ y ∈ S, y ≤ smoothedNorm α t := by
    rintro y ⟨s, hs, rfl⟩
    have hs_norm : ‖s‖ ≤ 1 := mem_closedBall_zero_iff.1 hs
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (smoothedNormDual α) s t
    rw [fenchelConjugate_smoothedNormDual_eq hα t, innerₗ_apply_apply, real_inner_comm,
      smoothedNormDual_of_norm_le hs_norm, ← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add,
      EReal.coe_le_coe_iff] at hsub
    exact hsub
  obtain ⟨s₀, hs₀_ball, hs₀_eq⟩ := exists_mem_closedBall_eq_smoothedNorm hα t
  exact le_antisymm
    (le_csSup ⟨smoothedNorm α t, hS_bdd⟩ ⟨s₀, hs₀_ball, hs₀_eq⟩)
    (csSup_le hS_ne hS_bdd)

end FenchelConjugate

/-! ### 3. Subdifferential and Hilbert proximal operator of `smoothedNormDual` -/

section SubdifferentialAndProximal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At `α = 0`, the subdifferential of `smoothedNormDual 0` is the normal cone to the closed unit
ball `‖p‖ ≤ 1`. -/
theorem mem_subdifferential_smoothedNormDual_zero_iff {p v : E} :
    v ∈ TauCeti.subdifferential (innerₗ E) (smoothedNormDual 0) p ↔
      ‖p‖ ≤ 1 ∧ ∀ z : E, ‖z‖ ≤ 1 → ⟪z - p, v⟫_ℝ ≤ 0 := by
  have hfun : smoothedNormDual (0 : ℝ) =
      VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) 1) :=
    funext smoothedNormDual_zero_alpha
  rw [hfun, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  simp only [mem_closedBall_zero_iff, innerₗ_apply_apply]

/-- For `0 < α` and `‖p‖ < 1`, `(Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p` is a subgradient of
`smoothedNormDual α` at `p`. -/
theorem smul_mem_subdifferential_smoothedNormDual_of_norm_lt_one {α : ℝ} (hα : 0 < α) {p : E}
    (hp : ‖p‖ < 1) :
    (Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p ∈
      TauCeti.subdifferential (innerₗ E) (smoothedNormDual α) p := by
  have hp_sq : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  have h1p : 0 < 1 - ‖p‖ ^ 2 := sub_pos.2 hp_sq
  have hd_pos : 0 < Real.sqrt (1 - ‖p‖ ^ 2) := Real.sqrt_pos.2 h1p
  let v : E := (Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p
  have hα_v : α + ‖v‖ ^ 2 = α / (1 - ‖p‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hd_pos.le), mul_pow,
      div_pow, Real.sq_sqrt hα.le, Real.sq_sqrt h1p.le]
    field_simp [h1p.ne']
    ring
  have hsn_v : smoothedNorm α v = Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2) := by
    rw [smoothedNorm_def, hα_v, Real.sqrt_div hα.le]
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, fenchelConjugate_smoothedNormDual_eq
    hα.le, smoothedNormDual_of_norm_le hp.le, innerₗ_apply_apply, hsn_v, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Real.sqrt_mul hα.le]
  have hreal : -Real.sqrt α * Real.sqrt (1 - ‖p‖ ^ 2) + Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2) =
      Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2) * ‖p‖ ^ 2 := by
    have hd_sq : Real.sqrt (1 - ‖p‖ ^ 2) ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt h1p.le
    field_simp [hd_pos.ne']
    nlinarith [hd_sq]
  rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  linarith

/-- **Complete subdifferential characterization of `smoothedNormDual α` for `0 < α`**:
`v ∈ ∂(smoothedNormDual α)(p)` if and only if `‖p‖ < 1` and
`v = (Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p`. -/
theorem mem_subdifferential_smoothedNormDual_iff_of_pos {α : ℝ} (hα : 0 < α) {p v : E} :
    v ∈ TauCeti.subdifferential (innerₗ E) (smoothedNormDual α) p ↔
      ‖p‖ < 1 ∧ v = (Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p := by
  refine ⟨fun hv ↦ ?_, fun ⟨hp, hv⟩ ↦
    hv ▸ smul_mem_subdifferential_smoothedNormDual_of_norm_lt_one hα hp⟩
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    fenchelConjugate_smoothedNormDual_eq hα.le, innerₗ_apply_apply] at hv
  by_cases hp_le : ‖p‖ ≤ 1
  · rw [smoothedNormDual_of_norm_le hp_le, ← EReal.coe_neg, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hv
    rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
    · refine ⟨hp_lt, ?_⟩
      have hp_sq : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
      have h1p : 0 < 1 - ‖p‖ ^ 2 := sub_pos.2 hp_sq
      have hd_pos : 0 < Real.sqrt (1 - ‖p‖ ^ 2) := Real.sqrt_pos.2 h1p
      let c : ℝ := Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)
      let q : ℝ := Real.sqrt (α * (1 - ‖p‖ ^ 2))
      have hsum : Real.sqrt (α + ‖v‖ ^ 2) = ⟪p, v⟫_ℝ + q := by
        rw [← smoothedNorm_def]; linarith
      have hsq_eq : α + ‖v‖ ^ 2 = (⟪p, v⟫_ℝ + q) ^ 2 := by
        rw [← hsum, Real.sq_sqrt (by positivity)]
      have hq_sq : q ^ 2 = α * (1 - ‖p‖ ^ 2) := Real.sq_sqrt (by positivity)
      have hqc : c * (1 - ‖p‖ ^ 2) = q := by
        dsimp only [c, q]
        rw [Real.sqrt_mul hα.le]
        have hd_sq : Real.sqrt (1 - ‖p‖ ^ 2) ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt h1p.le
        field_simp [hd_pos.ne']
        nlinarith [hd_sq]
      have hc_sq : c ^ 2 * (1 - ‖p‖ ^ 2) = α := by
        dsimp only [c]
        rw [div_pow, Real.sq_sqrt hα.le, Real.sq_sqrt h1p.le]
        field_simp [h1p.ne']
      have hcs : ⟪p, v⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs ⟪p, v⟫_ℝ]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p v) 2
      have hnorm_diff : (1 - ‖p‖ ^ 2) * ‖v - c • p‖ ^ 2 ≤ 0 := by
        have hexpand : ‖v - c • p‖ ^ 2 = ‖v‖ ^ 2 - 2 * c * ⟪p, v⟫_ℝ + c ^ 2 * ‖p‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
            Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hd_pos.le), mul_pow]
          ring
        calc (1 - ‖p‖ ^ 2) * ‖v - c • p‖ ^ 2
            = (1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 - 2 * (c * (1 - ‖p‖ ^ 2)) * ⟪p, v⟫_ℝ +
                (c ^ 2 * (1 - ‖p‖ ^ 2)) * ‖p‖ ^ 2 := by rw [hexpand]; ring
          _ = (1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 - 2 * q * ⟪p, v⟫_ℝ + α * ‖p‖ ^ 2 := by rw [hqc, hc_sq]
          _ = ⟪p, v⟫_ℝ ^ 2 - ‖p‖ ^ 2 * ‖v‖ ^ 2 := by linarith [hsq_eq, hq_sq]
          _ ≤ 0 := by linarith
      have hle0 : ‖v - c • p‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnorm_diff h1p
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (v - c • p)]))
    · exfalso
      rw [hp_eq] at hv
      norm_num [smoothedNorm_def] at hv
      have hcs : ⟪p, v⟫_ℝ ≤ ‖v‖ := by simpa [hp_eq] using real_inner_le_norm p v
      have hlt : ‖v‖ < Real.sqrt (α + ‖v‖ ^ 2) :=
        Real.lt_sqrt_of_sq_lt (by linarith)
      linarith
  · rw [smoothedNormDual_of_one_lt_norm (lt_of_not_ge hp_le),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hv
    exact absurd hv (EReal.coe_ne_top _).symm

/-- For `0 < α`, the subdifferential of `smoothedNormDual α` is empty at every point with
`1 ≤ ‖p‖`. -/
theorem subdifferential_smoothedNormDual_eq_empty_of_one_le_norm {α : ℝ} (hα : 0 < α) {p : E}
    (hp : 1 ≤ ‖p‖) : TauCeti.subdifferential (innerₗ E) (smoothedNormDual α) p = ∅ := by
  ext v
  simp only [mem_subdifferential_smoothedNormDual_iff_of_pos hα, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hlt
  exact absurd hlt (not_lt.2 hp)

/-- **Unique radial root for the smoothed-norm dual proximal map**: for `0 < α`, `0 < σ`, and
`0 < c`, there exists a unique `r ∈ (0, 1)` solving
`r * (1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2)) = c`. -/
theorem existsUnique_radial_smoothedNormDual_root {α : ℝ} (hα : 0 < α) {σ : ℝ≥0} (hσ : 0 < σ)
    {c : ℝ} (hc : 0 < c) :
    ∃! r : ℝ, 0 < r ∧ r < 1 ∧
      r * (1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2)) = c := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  let g : ℝ → ℝ := fun r ↦ r * (1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2))
  have hg_mono : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ → r₂ < 1 → g r₁ < g r₂ := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    have hr₂_pos : 0 < r₂ := hr₁.trans_lt hr₁₂
    have h1r₂ : 0 < 1 - r₂ ^ 2 := sub_pos.2 (by nlinarith)
    have h1r_lt : 1 - r₂ ^ 2 < 1 - r₁ ^ 2 := by nlinarith
    have hsqrt_lt : Real.sqrt (1 - r₂ ^ 2) < Real.sqrt (1 - r₁ ^ 2) :=
      Real.sqrt_lt_sqrt h1r₂.le h1r_lt
    have hdiv_lt : (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r₁ ^ 2) <
        (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r₂ ^ 2) :=
      div_lt_div_of_pos_left (mul_pos hσ_pos (Real.sqrt_pos.2 hα))
        (Real.sqrt_pos.2 h1r₂) hsqrt_lt
    have hfac_pos : 0 < 1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r₁ ^ 2) := by
      have : 0 < Real.sqrt (1 - r₁ ^ 2) := Real.sqrt_pos.2 (h1r₂.trans h1r_lt)
      positivity
    exact mul_lt_mul'' hr₁₂ (by linarith) hr₁ hfac_pos.le
  let ε : ℝ := min (1 / 2) ((σ : ℝ) ^ 2 * α / (8 * c ^ 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (mul_pos (sq_pos_of_pos hσ_pos) hα)
    (by positivity))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_bound : ε ≤ (σ : ℝ) ^ 2 * α / (8 * c ^ 2) := min_le_right _ _
  let b : ℝ := 1 - ε
  have hb_ge : 1 / 2 ≤ b := by dsimp only [b]; linarith
  have hb_pos : 0 < b := by linarith
  have hb_lt : b < 1 := by dsimp only [b]; linarith
  have h1b_pos : 0 < 1 - b ^ 2 := sub_pos.2 (by nlinarith)
  have h1b_le : 1 - b ^ 2 ≤ ((σ : ℝ) * Real.sqrt α / (2 * c)) ^ 2 := by
    have h2ε : 1 - b ^ 2 = ε * (2 - ε) := by dsimp only [b]; ring
    have hε2 : ε * (2 - ε) ≤ 2 * ε := by nlinarith
    have h8 : 2 * ε ≤ (σ : ℝ) ^ 2 * α / (4 * c ^ 2) := by
      linarith [(le_div_iff₀ (by positivity : 0 < 8 * c ^ 2)).1 hε_le_bound,
        (le_div_iff₀ (by positivity : 0 < 4 * c ^ 2)).2 (show 2 * ε * (4 * c ^ 2) =
          ε * (8 * c ^ 2) by ring ▸ (le_div_iff₀ (by positivity : 0 < 8 * c ^ 2)).1 hε_le_bound)]
    calc 1 - b ^ 2 = ε * (2 - ε) := h2ε
      _ ≤ 2 * ε := hε2
      _ ≤ (σ : ℝ) ^ 2 * α / (4 * c ^ 2) := h8
      _ = ((σ : ℝ) * Real.sqrt α / (2 * c)) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hα.le]; ring
  have hsqrt_b_le : Real.sqrt (1 - b ^ 2) ≤ (σ : ℝ) * Real.sqrt α / (2 * c) :=
    Real.sqrt_le_iff.2 ⟨by positivity, h1b_le⟩
  have hdiv_ge : 2 * c ≤ (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - b ^ 2) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 h1b_pos)]
    calc 2 * c * Real.sqrt (1 - b ^ 2)
        ≤ 2 * c * ((σ : ℝ) * Real.sqrt α / (2 * c)) :=
          mul_le_mul_of_nonneg_left hsqrt_b_le (by positivity)
      _ = (σ : ℝ) * Real.sqrt α := by field_simp [hc.ne']
  have hgb_gt : c < g b := by
    have h1 : 2 * c < 1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - b ^ 2) := by linarith
    have h2 : c ≤ b * (2 * c) := by nlinarith
    have h3 : b * (2 * c) < b * (1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - b ^ 2)) :=
      mul_lt_mul_of_pos_left h1 hb_pos
    exact h2.trans_lt h3
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := by
    refine continuousOn_id.mul (continuousOn_const.add (continuousOn_const.div ?_ ?_))
    · exact (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
    · intro x hx
      have hx1 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      exact (Real.sqrt_pos.2 (by linarith)).ne'
  have hc_mem : c ∈ Set.Icc (g 0) (g b) := ⟨by simp [g, hc.le], hgb_gt.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hb_pos.le hg_cont hc_mem
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
    · simp [g] at hr_eq; linarith
    · exact hlt
  have hr_lt : r < 1 := hr_mem.2.trans_lt hb_lt
  refine ⟨r, ⟨hr_pos, hr_lt, hr_eq⟩, fun r' ⟨hr'0, hr'1, hr'eq⟩ ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | heq | hgt
  · exact absurd (hr'eq.trans hr_eq.symm) (hg_mono hr'0.le hlt hr_lt).ne
  · exact heq
  · exact absurd (hr_eq.trans hr'eq.symm) (hg_mono hr_pos.le hgt hr'1).ne

section CompleteSpace

variable [CompleteSpace E]

/-- At `α = 0` and `0 < σ`, the proximal operator of `smoothedNormDual 0` is Euclidean projection
onto the closed unit ball: `proximalOp (smoothedNormDual 0) σ w = (max 1 ‖w‖)⁻¹ • w`. -/
theorem proximalOp_smoothedNormDual_zero_alpha {σ : ℝ≥0} (hσ : 0 < σ) (w : E) :
    VariationalAnalysis.proximalOp (smoothedNormDual 0) σ w = (max 1 ‖w‖)⁻¹ • w := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_smoothedNormDual 0) (convex_epigraph_smoothedNormDual le_rfl)
    (lowerSemicontinuous_smoothedNormDual le_rfl) hσ,
    mem_subdifferential_smoothedNormDual_zero_iff]
  set p : E := (max 1 ‖w‖)⁻¹ • w
  have hm_pos : 0 < max 1 ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm_pos.le), inv_mul_eq_div,
      div_le_one hm_pos]
    exact le_max_right _ _
  · rw [real_inner_smul_right]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hσ_pos.le) ?_
    by_cases hw : ‖w‖ ≤ 1
    · have hp_eq : p = w := by simp [p, max_eq_left hw]
      simp [hp_eq]
    · have hw_gt : 1 < ‖w‖ := lt_of_not_ge hw
      have hm_eq : max 1 ‖w‖ = ‖w‖ := max_eq_right hw_gt.le
      have hp_eq : p = ‖w‖⁻¹ • w := by simp [p, hm_eq]
      have hp_norm : ‖p‖ = 1 := by
        rw [hp_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zero_lt_one.trans hw_gt).le),
          inv_mul_cancel₀ (zero_lt_one.trans hw_gt).ne']
      have hwp : w - p = (‖w‖ - 1) • p := by
        rw [hp_eq]
        calc w - ‖w‖⁻¹ • w = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
          _ = ((‖w‖ - 1) * ‖w‖⁻¹) • w := by
              congr 1
              field_simp [(zero_lt_one.trans hw_gt).ne']
          _ = (‖w‖ - 1) • (‖w‖⁻¹ • w) := by rw [mul_smul]
      rw [hwp, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hp_norm, one_pow]
      refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw_gt.le) ?_
      have hzp : ⟪z, p⟫_ℝ ≤ 1 := by
        simpa [hp_norm] using (real_inner_le_norm z p).trans (mul_le_mul_of_nonneg_right hz
          (norm_nonneg p))
      linarith

/-- For `0 ≤ α` and `0 < σ`, `proximalOp (smoothedNormDual α) σ 0 = 0`. -/
theorem proximalOp_smoothedNormDual_zero {α : ℝ} (hα : 0 ≤ α) {σ : ℝ≥0} (hσ : 0 < σ) :
    VariationalAnalysis.proximalOp (smoothedNormDual α) σ (0 : E) = 0 := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_smoothedNormDual α) (convex_epigraph_smoothedNormDual hα)
    (lowerSemicontinuous_smoothedNormDual hα) hσ, sub_self, smul_zero]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [mem_subdifferential_smoothedNormDual_zero_iff]
    simp
  · rw [mem_subdifferential_smoothedNormDual_iff_of_pos hα_pos]
    simp

/-- **Characterization of the Hilbert proximal operator of `smoothedNormDual α`**
(`0 < α`, `0 < σ`): `p = proximalOp (smoothedNormDual α) σ w` if and only if `‖p‖ < 1` and
`p + ((σ : ℝ) * Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p = w`. -/
theorem eq_proximalOp_smoothedNormDual_iff_of_pos {α : ℝ} (hα : 0 < α) {σ : ℝ≥0} (hσ : 0 < σ)
    {w p : E} :
    p = VariationalAnalysis.proximalOp (smoothedNormDual α) σ w ↔
      ‖p‖ < 1 ∧ p + ((σ : ℝ) * Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p = w := by
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_smoothedNormDual α) (convex_epigraph_smoothedNormDual hα.le)
    (lowerSemicontinuous_smoothedNormDual hα.le) hσ,
    mem_subdifferential_smoothedNormDual_iff_of_pos hα]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have hs := congrArg ((σ : ℝ) • ·) h
    simp only [smul_smul, mul_inv_cancel₀ hσ_ne, one_smul] at hs
    calc p + ((σ : ℝ) * Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p
        = p + (σ : ℝ) • ((Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p) := by
          rw [smul_smul, mul_div_assoc]
      _ = p + (w - p) := by rw [smul_smul, ← hs]
      _ = w := add_sub_cancel p w
  · intro h
    have hs : w - p = ((σ : ℝ) * (Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2))) • p := by
      rw [← h, mul_div_assoc]; abel
    rw [hs, smul_smul, inv_mul_cancel_left₀ hσ_ne]

/-- For `0 < α` and `0 < σ`, `‖proximalOp (smoothedNormDual α) σ w‖ < 1` for every `w : E`. -/
theorem norm_proximalOp_smoothedNormDual_lt_one_of_pos {α : ℝ} (hα : 0 < α) {σ : ℝ≥0}
    (hσ : 0 < σ) (w : E) :
    ‖VariationalAnalysis.proximalOp (smoothedNormDual α) σ w‖ < 1 :=
  ((eq_proximalOp_smoothedNormDual_iff_of_pos hα hσ).1 rfl).1

/-- **Radial closed-form formula for the dual proximal map (`0 < α`, `0 < σ`, `w ≠ 0`)**: if
`r ∈ (0, 1)` satisfies `r * (1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2)) = ‖w‖`, then
`proximalOp (smoothedNormDual α) σ w = (r / ‖w‖) • w`. -/
theorem proximalOp_smoothedNormDual_eq_smul_of_pos {α : ℝ} (hα : 0 < α) {σ : ℝ≥0} (hσ : 0 < σ)
    {w : E} (hw : w ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr : r * (1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2)) = ‖w‖) :
    VariationalAnalysis.proximalOp (smoothedNormDual α) σ w = (r / ‖w‖) • w := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  let p : E := (r / ‖w‖) • w
  have hp_norm : ‖p‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
  have hp_eq : p + ((σ : ℝ) * Real.sqrt α / Real.sqrt (1 - ‖p‖ ^ 2)) • p = w := by
    dsimp only [p]
    rw [hp_norm, smul_smul, ← add_smul]
    have hcoef : r / ‖w‖ + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2) * (r / ‖w‖) = 1 := by
      calc r / ‖w‖ + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2) * (r / ‖w‖)
          = (r * (1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2))) / ‖w‖ := by ring
        _ = ‖w‖ / ‖w‖ := by rw [hr]
        _ = 1 := div_self hw_pos.ne'
    rw [hcoef, one_smul]
  exact ((eq_proximalOp_smoothedNormDual_iff_of_pos hα hσ).2 ⟨hp_norm ▸ hr1, hp_eq⟩).symm

/-- Existence and uniqueness of the radial scaling factor `r ∈ (0, 1)` realizing
`proximalOp (smoothedNormDual α) σ w = (r / ‖w‖) • w` for `w ≠ 0`. -/
theorem existsUnique_radial_proximalOp_smoothedNormDual_of_pos {α : ℝ} (hα : 0 < α) {σ : ℝ≥0}
    (hσ : 0 < σ) {w : E} (hw : w ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ r < 1 ∧
      r * (1 + (σ : ℝ) * Real.sqrt α / Real.sqrt (1 - r ^ 2)) = ‖w‖ ∧
      VariationalAnalysis.proximalOp (smoothedNormDual α) σ w = (r / ‖w‖) • w := by
  obtain ⟨r, ⟨hr0, hr1, hr⟩, huniq⟩ :=
    existsUnique_radial_smoothedNormDual_root hα hσ (norm_pos_iff.2 hw)
  exact ⟨r, ⟨hr0, hr1, hr, proximalOp_smoothedNormDual_eq_smul_of_pos hα hσ hw hr0 hr1 hr⟩,
    fun r' ⟨hr'0, hr'1, hr', _⟩ ↦ huniq r' ⟨hr'0, hr'1, hr'⟩⟩

end CompleteSpace

end SubdifferentialAndProximal

/-! ### 4. Positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: at `α = 16` and `t = (3, 0)`,
`smoothedNorm 16 t = 5` and the closed unit-ball variational supremum equals `5`. -/
theorem smoothedNorm_witness_sSup_closedBall :
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    smoothedNorm 16 t = 5 ∧
      sSup ((fun s : EuclideanSpace ℝ (Fin 2) ↦ ⟪t, s⟫_ℝ + Real.sqrt (16 * (1 - ‖s‖ ^ 2))) ''
        Metric.closedBall 0 1) = 5 := by
  intro t
  have ht_norm : ‖t‖ = 3 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [t, Fin.sum_univ_two]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsn : smoothedNorm 16 t = 5 := by
    rw [smoothedNorm_def, ht_norm]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hsn, (smoothedNorm_eq_sSup_closedBall (by norm_num) t).symm.trans hsn⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` at `α = 0`: outside the unit ball at
`w = (3, 4)`, `proximalOp (smoothedNormDual 0) 1 w = (3 / 5, 4 / 5)`. -/
theorem proximalOp_smoothedNormDual_zero_alpha_witness :
    VariationalAnalysis.proximalOp (smoothedNormDual 0) 1
        (WithLp.toLp 2 ![(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5] := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  have hw_norm : ‖w‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [w, Fin.sum_univ_two]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [proximalOp_smoothedNormDual_zero_alpha zero_lt_one w, hw_norm]
  ext i
  fin_cases i <;> norm_num [w]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` at `α = 1`, `σ = 1`: at `w = (27 / 20, 0)`,
the unique radial root is `r = 3 / 5` and `proximalOp (smoothedNormDual 1) 1 w = (3 / 5, 0)`. -/
theorem proximalOp_smoothedNormDual_pos_witness :
    VariationalAnalysis.proximalOp (smoothedNormDual 1) 1
        (WithLp.toLp 2 ![(27 / 20 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![(3 / 5 : ℝ), 0] := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(27 / 20 : ℝ), 0]
  have hw_norm : ‖w‖ = 27 / 20 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [w, Fin.sum_univ_two]
    rw [show (729 : ℝ) = 27 ^ 2 by norm_num, show (400 : ℝ) = 20 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_norm; norm_num at hw_norm
  have hr : (3 / 5 : ℝ) * (1 + ((1 : ℝ≥0) : ℝ) * Real.sqrt 1 / Real.sqrt (1 - (3 / 5 : ℝ) ^ 2)) =
      ‖w‖ := by
    rw [hw_norm, show (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  rw [proximalOp_smoothedNormDual_eq_smul_of_pos zero_lt_one zero_lt_one hw_ne
    (by norm_num) (by norm_num) hr, hw_norm]
  ext i
  fin_cases i <;> norm_num [w]

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: outside the closed unit ball at `s = (2, 0)`,
`‖s‖ = 2` and `smoothedNormDual 1 s = ⊤`. -/
theorem smoothedNormDual_eq_top_witness :
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    ‖s‖ = 2 ∧ smoothedNormDual 1 s = ⊤ := by
  intro s
  have hs_norm : ‖s‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [s, Fin.sum_univ_two]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hs_norm, smoothedNormDual_of_one_lt_norm (by linarith)⟩

/-- Sharpness witness: for `α = 1 > 0`, the subdifferential of `smoothedNormDual 1` at the
boundary point `1 : ℝ` is empty (`‖(1 : ℝ)‖ = 1`), in contrast to `α = 0`. -/
theorem subdifferential_smoothedNormDual_boundary_empty_witness :
    TauCeti.subdifferential (innerₗ ℝ) (smoothedNormDual 1) (1 : ℝ) = ∅ :=
  subdifferential_smoothedNormDual_eq_empty_of_one_le_norm zero_lt_one (by norm_num)

end Witnesses

end Optimization
