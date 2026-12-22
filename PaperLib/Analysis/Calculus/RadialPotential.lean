/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.HalfLinePrimitive
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radially Symmetric Potentials, Vector Flux Jacobians, and Power-Exponential Jensen Bounds

Reusable calculus and convex-analytic infrastructure on real normed and inner product spaces and
finite measure spaces:

1. **Radially symmetric vector flux and scalar potential**:
   - `radialFlux ψ x`: the odd radial vector field `(ψ ‖x‖ / ‖x‖) • x` for `x ≠ 0` (guarded to
     `0` at `x = 0`), with norm identity, radial pairing `⟪radialFlux ψ x, x⟫_ℝ = ψ ‖x‖ * ‖x‖`,
     continuity on `E` when `ContinuousOn ψ (Ici 0)` and `ψ 0 = 0`, and global monotonicity
     `0 ≤ ⟪radialFlux ψ x - radialFlux ψ y, x - y⟫_ℝ` when `ψ` is nonnegative and nondecreasing on
     `[0, ∞)`.
   - `radialPotential ψ x`: the radial primitive `∫ r in (0 : ℝ)..‖x‖, ψ r`, with full Fréchet
     differentiability `HasFDerivAt (radialPotential ψ) (innerSL ℝ (radialFlux ψ x)) x` at every
     `x : E` including the origin, quadratic growth bounds from affine/linear bounds on `ψ`, and
     global convexity `ConvexOn ℝ univ (radialPotential ψ)` for monotone nonnegative `ψ`.
2. **Radial flux Jacobian and segment FTC identity**:
   - `radialFluxDeriv a b x : E →L[ℝ] E`: the rank-one perturbed dilation operator
     `h ↦ b • h + ((a - b) / ‖x‖ ^ 2 * ⟪x, h⟫_ℝ) • x` (guarded to `0` at `x = 0`), matching
     `fderiv ℝ (radialFlux ψ) x` at `x ≠ 0` with `a = ψ'`, `b = ψ ‖x‖ / ‖x‖`, exact quadratic form
     `⟪radialFluxDeriv a b x h, h⟫_ℝ`, two-sided Rayleigh bounds by `min a b` and `max a b`, and
     the segment FTC representation of `⟪radialFlux ψ u - radialFlux ψ v, u - v⟫_ℝ` (including
     automatic interval integrability when `0 ≤ deriv ψ` on `(0, ∞)`).
3. **Exponential vs power and Jensen power/reciprocal inequalities**:
   - `rpow_mul_le_exp`: `(Real.exp 1 / l) ^ l * x ^ l ≤ Real.exp x` for `l > 0` and `x ≥ 0`.
   - `strictConvexOn_rpow_neg` and `convexOn_rpow_neg`: convexity of `r ↦ r ^ (-q)` on `(0, ∞)`.
   - Supporting-tangent Jensen inequalities for `r ↦ r ^ (-q)` (`q ≥ 0` on `(0, ∞)`) and
     `r ↦ r ^ l` (`l ≥ 1` on `[0, ∞)`) on probability spaces, finite-measure set averages, and
     `[0, 1]` interval integrals.
4. **Non-vacuity and sharpness witnesses** on `EuclideanSpace ℝ (Fin 2)` and `ℝ`.

## Main declarations

* `radialFlux`, `radialFlux_def`, `radialFlux_zero`, `radialFlux_apply_of_ne_zero`,
  `radialFlux_eq_smul`, `radialFlux_neg`, `norm_radialFlux`, `inner_radialFlux_self`,
  `continuous_radialFlux`, `inner_sub_radialFlux_sub_nonneg`.
* `radialPotential`, `radialPotential_def`, `radialPotential_zero`, `radialPotential_nonneg`,
  `hasFDerivAt_radialPotential`, `radialPotential_le_of_affine_growth`,
  `radialPotential_le_of_linear_growth`, `convexOn_radialPotential`.
* `radialFluxDeriv`, `radialFluxDeriv_def`, `radialFluxDeriv_zero`, `radialFluxDeriv_apply`,
  `radialFluxDeriv_apply_of_ne_zero`, `hasFDerivAt_radialFlux_of_ne_zero`,
  `inner_radialFluxDeriv_self_eq`, `min_mul_norm_sq_le_inner_radialFluxDeriv`,
  `inner_radialFluxDeriv_le_max_mul_norm_sq`, `radialFlux_sub_inner_eq_integral`,
  `radialFlux_sub_inner_eq_integral_of_deriv_nonneg`.
* `rpow_mul_le_exp`, `strictConvexOn_rpow_neg`, `convexOn_rpow_neg`,
  `rpow_neg_integral_le_integral_rpow_neg`, `integral_rpow_neg_inv_le_integral`,
  `rpow_integral_le_integral_rpow`, `rpow_neg_setAverage_le_setAverage_rpow_neg`,
  `setAverage_rpow_neg_inv_le_setAverage`, `rpow_setAverage_le_setAverage_rpow`,
  `rpow_neg_intervalIntegral_le_intervalIntegral_rpow_neg`,
  `intervalIntegral_rpow_neg_inv_le_intervalIntegral`,
  `rpow_intervalIntegral_le_intervalIntegral_rpow`.

## References

* Florian Seib, Wilhelm Stannat, Jonas M. Tölle, *Stability and moment estimates for the
  stochastic singular $\Phi$-Laplace equation*, arXiv:2103.03194 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal

/-! ### 1. Radially symmetric vector flux and scalar potential -/

section RadialFlux

variable {E : Type*} [NormedAddCommGroup E]

section NormedSpace

variable [NormedSpace ℝ E]

/-- Radially symmetric vector flux induced by a scalar profile `ψ : ℝ → ℝ` on a real normed
space: `(ψ ‖x‖ / ‖x‖) • x` for `x ≠ 0`, and `0` at `x = 0`. -/
def radialFlux (ψ : ℝ → ℝ) (x : E) : E := by
  classical
  exact if x = 0 then 0 else (ψ ‖x‖ / ‖x‖) • x

/-- Definitional unfolding of `radialFlux`. -/
theorem radialFlux_def (ψ : ℝ → ℝ) (x : E) :
    radialFlux ψ x = by
      classical
      exact if x = 0 then 0 else (ψ ‖x‖ / ‖x‖) • x := by
  classical
  rw [radialFlux]

@[simp, grind =]
theorem radialFlux_zero (ψ : ℝ → ℝ) : radialFlux ψ (0 : E) = 0 := by
  classical
  simp [radialFlux_def]

/-- Evaluation of `radialFlux` away from the origin. -/
theorem radialFlux_apply_of_ne_zero (ψ : ℝ → ℝ) {x : E} (hx : x ≠ 0) :
    radialFlux ψ x = (ψ ‖x‖ / ‖x‖) • x := by
  classical
  simp [radialFlux_def, hx]

/-- Unconditional smul formula for `radialFlux` on `E`, valid even at `x = 0`. -/
theorem radialFlux_eq_smul (ψ : ℝ → ℝ) (x : E) :
    radialFlux ψ x = (ψ ‖x‖ / ‖x‖) • x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact radialFlux_apply_of_ne_zero ψ hx

/-- `radialFlux ψ` is unconditionally odd as a vector field on `E`. -/
theorem radialFlux_neg (ψ : ℝ → ℝ) (x : E) : radialFlux ψ (-x) = -radialFlux ψ x := by
  simp [radialFlux_eq_smul]

/-- Scaling the radial profile scales `radialFlux`. -/
theorem radialFlux_const_mul (c : ℝ) (ψ : ℝ → ℝ) (x : E) :
    radialFlux (fun r ↦ c * ψ r) x = c • radialFlux ψ x := by
  simp [radialFlux_eq_smul, smul_smul, mul_div_assoc']

/-- Additivity of `radialFlux` in the radial profile. -/
theorem radialFlux_add (ψ₁ ψ₂ : ℝ → ℝ) (x : E) :
    radialFlux (fun r ↦ ψ₁ r + ψ₂ r) x = radialFlux ψ₁ x + radialFlux ψ₂ x := by
  simp [radialFlux_eq_smul, add_div, add_smul]

/-- Norm of `radialFlux ψ x` away from the origin. -/
theorem norm_radialFlux_of_ne_zero (ψ : ℝ → ℝ) {x : E} (hx : x ≠ 0) :
    ‖radialFlux ψ x‖ = |ψ ‖x‖| := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialFlux_apply_of_ne_zero ψ hx, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne']

/-- Norm of `radialFlux ψ x` everywhere when `ψ 0 = 0`. -/
theorem norm_radialFlux {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0) (x : E) :
    ‖radialFlux ψ x‖ = |ψ ‖x‖| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hψ0]
  · exact norm_radialFlux_of_ne_zero ψ hx

/-- Norm of `radialFlux ψ x` for nonnegative `ψ ‖x‖` when `ψ 0 = 0`. -/
theorem norm_radialFlux_of_nonneg {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0) {x : E} (hψ_nn : 0 ≤ ψ ‖x‖) :
    ‖radialFlux ψ x‖ = ψ ‖x‖ :=
  (norm_radialFlux hψ0 x).trans (abs_of_nonneg hψ_nn)

/-- Continuity of `radialFlux ψ` on `E` when `ψ` is continuous on `[0, ∞)` and `ψ 0 = 0`. -/
theorem continuous_radialFlux {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ0 : ψ 0 = 0) :
    Continuous (radialFlux (E := E) ψ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hψ_tend : Tendsto (fun y : E ↦ |ψ ‖y‖|) (𝓝 (0 : E)) (𝓝 0) := by
      have h0 : ContinuousWithinAt ψ (Ici 0) 0 := hψ_cont 0 (mem_Ici.mpr le_rfl)
      have hnorm : Tendsto (fun y : E ↦ ‖y‖) (𝓝 (0 : E)) (𝓝[Ici 0] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [norm_zero] using
            ((continuous_norm (E := E)).continuousAt (x := 0)).tendsto)
          (Eventually.of_forall fun y ↦ norm_nonneg y)
      simpa [hψ0] using (h0.tendsto.comp hnorm).abs
    rw [ContinuousAt, radialFlux_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_radialFlux hψ0] using hψ_tend
  · have hψx : ContinuousAt (fun y : E ↦ ψ ‖y‖) x :=
      (hψ_cont.continuousAt (Ici_mem_nhds (norm_pos_iff.mpr hx))).comp continuous_norm.continuousAt
    have hcont_at : ContinuousAt (fun y : E ↦ (ψ ‖y‖ / ‖y‖) • y) x :=
      (hψx.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
    simpa only [← radialFlux_eq_smul] using hcont_at

end NormedSpace

section InnerProduct

variable [InnerProductSpace ℝ E]

/-- Inner product of `radialFlux ψ x` with `x`. -/
theorem inner_radialFlux_self (ψ : ℝ → ℝ) (x : E) :
    ⟪radialFlux ψ x, x⟫_ℝ = ψ ‖x‖ * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [radialFlux_apply_of_ne_zero ψ hx, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hnx]

/-- Monotonicity of `radialFlux ψ` as a monotone operator on `E` when `ψ` is nonnegative and
nondecreasing on `[0, ∞)`. -/
theorem inner_sub_radialFlux_sub_nonneg {ψ : ℝ → ℝ} (hψ_mono : MonotoneOn ψ (Ici 0))
    (hψ_nn : ∀ r ≥ 0, 0 ≤ ψ r) (x y : E) :
    0 ≤ ⟪radialFlux ψ x - radialFlux ψ y, x - y⟫_ℝ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [inner_radialFlux_self] using mul_nonneg (hψ_nn ‖y‖ (norm_nonneg y)) (norm_nonneg y)
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [inner_radialFlux_self] using mul_nonneg (hψ_nn ‖x‖ (norm_nonneg x)) (norm_nonneg x)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hψx : 0 ≤ ψ ‖x‖ := hψ_nn ‖x‖ hnx.le
  have hψy : 0 ≤ ψ ‖y‖ := hψ_nn ‖y‖ hny.le
  have hexpand : ⟪radialFlux ψ x - radialFlux ψ y, x - y⟫_ℝ =
      ψ ‖x‖ * ‖x‖ + ψ ‖y‖ * ‖y‖ - (ψ ‖x‖ / ‖x‖ + ψ ‖y‖ / ‖y‖) * ⟪x, y⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_radialFlux_self, inner_radialFlux_self,
      radialFlux_apply_of_ne_zero ψ hx, radialFlux_apply_of_ne_zero ψ hy,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm y x]
    ring
  have hcs : (ψ ‖x‖ / ‖x‖ + ψ ‖y‖ / ‖y‖) * ⟪x, y⟫_ℝ ≤
      (ψ ‖x‖ / ‖x‖ + ψ ‖y‖ / ‖y‖) * (‖x‖ * ‖y‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (by positivity)
  have hdiff : (ψ ‖x‖ / ‖x‖ + ψ ‖y‖ / ‖y‖) * (‖x‖ * ‖y‖) =
      ψ ‖x‖ * ‖y‖ + ψ ‖y‖ * ‖x‖ := by
    field_simp [hnx.ne', hny.ne']
  have hmono_prod : 0 ≤ (ψ ‖x‖ - ψ ‖y‖) * (‖x‖ - ‖y‖) := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hψ_mono hnx.le hny.le hxy))
        (sub_nonpos.mpr hxy)
    · exact mul_nonneg (sub_nonneg.mpr (hψ_mono hny.le hnx.le hyx)) (sub_nonneg.mpr hyx)
  linarith

end InnerProduct

/-- Radially symmetric potential induced by `ψ : ℝ → ℝ`: `∫ r in (0 : ℝ)..‖x‖, ψ r`. -/
def radialPotential (ψ : ℝ → ℝ) (x : E) : ℝ :=
  ∫ r in (0 : ℝ)..‖x‖, ψ r

/-- Definitional unfolding of `radialPotential`. -/
theorem radialPotential_def (ψ : ℝ → ℝ) (x : E) :
    radialPotential ψ x = ∫ r in (0 : ℝ)..‖x‖, ψ r := by
  rw [radialPotential]

@[simp, grind =]
theorem radialPotential_zero (ψ : ℝ → ℝ) : radialPotential ψ (0 : E) = 0 := by
  simp [radialPotential_def]

/-- Symmetry of `radialPotential` under negation. -/
theorem radialPotential_neg (ψ : ℝ → ℝ) (x : E) :
    radialPotential ψ (-x) = radialPotential ψ x := by
  simp [radialPotential_def]

/-- Nonnegativity of `radialPotential ψ x` for nonnegative `ψ` on `[0, ∞)`. -/
theorem radialPotential_nonneg {ψ : ℝ → ℝ} (hψ_nn : ∀ r ≥ 0, 0 ≤ ψ r) (x : E) :
    0 ≤ radialPotential ψ x := by
  rw [radialPotential_def]
  exact intervalIntegral.integral_nonneg (norm_nonneg x) fun r hr ↦ hψ_nn r hr.1

/-- Quadratic-plus-linear growth bound for `radialPotential ψ` from an affine bound
`ψ r ≤ a * r + b`. -/
theorem radialPotential_le_of_affine_growth {ψ : ℝ → ℝ} {a b : ℝ} {x : E}
    (hψ_int : IntervalIntegrable ψ volume 0 ‖x‖)
    (hψ_le : ∀ r ∈ Icc (0 : ℝ) ‖x‖, ψ r ≤ a * r + b) :
    radialPotential ψ x ≤ (a / 2) * ‖x‖ ^ 2 + b * ‖x‖ := by
  rw [radialPotential_def]
  have hint_rhs : IntervalIntegrable (fun r : ℝ ↦ a * r + b) volume 0 ‖x‖ :=
    ((continuous_const.mul continuous_id').add continuous_const).intervalIntegrable 0 ‖x‖
  have hmono : (∫ r in (0 : ℝ)..‖x‖, ψ r) ≤ ∫ r in (0 : ℝ)..‖x‖, (a * r + b) :=
    intervalIntegral.integral_mono_on (norm_nonneg x) hψ_int hint_rhs hψ_le
  have hid : IntervalIntegrable (fun r : ℝ ↦ a * r) volume 0 ‖x‖ :=
    (continuous_const.mul continuous_id').intervalIntegrable 0 ‖x‖
  rw [intervalIntegral.integral_add hid intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul] at hmono
  linarith

/-- Quadratic growth bound for `radialPotential ψ` when `ψ` is continuous on `[0, ∞)` and
satisfies the linear growth bound `ψ r ≤ C * r` for `r ≥ 0`. -/
theorem radialPotential_le_of_linear_growth {ψ : ℝ → ℝ} {C : ℝ}
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_le : ∀ r ≥ 0, ψ r ≤ C * r) (x : E) :
    radialPotential ψ x ≤ (C / 2) * ‖x‖ ^ 2 := by
  have hint : IntervalIntegrable ψ volume 0 ‖x‖ :=
    (hψ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (norm_nonneg x)
  simpa using radialPotential_le_of_affine_growth hint (a := C) (b := 0) fun r hr ↦ by
    simpa using hψ_le r hr.1

/-- Global convexity of `radialPotential ψ` on `E` when `ψ` is nondecreasing on `[0, ∞)` and
`0 ≤ ψ 0` (requiring no continuity of `ψ`). -/
theorem convexOn_radialPotential_of_nonneg [NormedSpace ℝ E] {ψ : ℝ → ℝ}
    (hψ_mono : MonotoneOn ψ (Ici 0)) (hψ0 : 0 ≤ ψ 0) :
    ConvexOn ℝ univ (radialPotential (E := E) ψ) := by
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, ψ s
  have hψ_nn : ∀ r ≥ 0, 0 ≤ ψ r := fun r hr ↦ hψ0.trans (hψ_mono (mem_Ici.mpr le_rfl) hr hr)
  have hint : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → IntervalIntegrable ψ volume a b := by
    intro a b ha hab
    exact (hψ_mono.mono (fun r hr ↦ ha.trans (uIcc_of_le hab ▸ hr).1)).intervalIntegrable
  have hF_mono : MonotoneOn F (Ici 0) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hr₁) (hint hr₁ hr₁₂)
    have hpos : 0 ≤ ∫ s in r₁..r₂, ψ s :=
      intervalIntegral.integral_nonneg hr₁₂ fun s hs ↦ hψ_nn s (hr₁.trans hs.1)
    change F r₁ ≤ F r₂
    linarith
  have hF_conv : ConvexOn ℝ (Ici 0) F := by
    refine ⟨convex_Ici 0, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
    wlog hr₁₂ : r₁ ≤ r₂ generalizing r₁ r₂ a b
    · have := this r₂ hr₂ r₁ hr₁ b a hb ha (by linarith) (le_of_not_ge hr₁₂)
      simpa only [smul_eq_mul, add_comm] using this
    set m : ℝ := a * r₁ + b * r₂ with hm_def
    have hmr1 : m - r₁ = b * (r₂ - r₁) := by
      rw [hm_def]
      calc a * r₁ + b * r₂ - r₁ = (a + b - 1) * r₁ + b * (r₂ - r₁) := by ring
        _ = b * (r₂ - r₁) := by rw [hab, sub_self, zero_mul, zero_add]
    have hr2m : r₂ - m = a * (r₂ - r₁) := by
      rw [hm_def]
      calc r₂ - (a * r₁ + b * r₂) = (1 - (a + b)) * r₂ + a * (r₂ - r₁) := by ring
        _ = a * (r₂ - r₁) := by rw [hab, sub_self, zero_mul, zero_add]
    have hm_ge : r₁ ≤ m := sub_nonneg.mp (hmr1.symm ▸ mul_nonneg hb (sub_nonneg.mpr hr₁₂))
    have hm_le : m ≤ r₂ := sub_nonneg.mp (hr2m.symm ▸ mul_nonneg ha (sub_nonneg.mpr hr₁₂))
    have hm0 : 0 ≤ m := hr₁.trans hm_ge
    have hF1 : F m - F r₁ = ∫ s in r₁..m, ψ s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hr₁) (hint hr₁ hm_ge)
      linarith
    have hF2 : F r₂ - F m = ∫ s in m..r₂, ψ s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hm0) (hint hm0 hm_le)
      linarith
    have hupper : F m - F r₁ ≤ (m - r₁) * ψ m := by
      rw [hF1]
      have hle := intervalIntegral.integral_mono_on hm_ge (hint hr₁ hm_ge)
        (intervalIntegrable_const (c := ψ m)) fun s hs ↦
          hψ_mono (hr₁.trans hs.1) hm0 hs.2
      simpa using hle
    have hlower : (r₂ - m) * ψ m ≤ F r₂ - F m := by
      rw [hF2]
      have hle := intervalIntegral.integral_mono_on hm_le (intervalIntegrable_const (c := ψ m))
        (hint hm0 hm_le) fun s hs ↦
          hψ_mono hm0 (hm0.trans hs.1) hs.1
      simpa using hle
    rw [hmr1] at hupper
    rw [hr2m] at hlower
    have hmul1 : a * (F m - F r₁) ≤ a * (b * (r₂ - r₁) * ψ m) :=
      mul_le_mul_of_nonneg_left hupper ha
    have hmul2 : b * (a * (r₂ - r₁) * ψ m) ≤ b * (F r₂ - F m) :=
      mul_le_mul_of_nonneg_left hlower hb
    have hkey : a * (F m - F r₁) ≤ b * (F r₂ - F m) :=
      hmul1.trans (le_of_eq_of_le (by ring) hmul2)
    have hcombine : (a + b) * F m ≤ a * F r₁ + b * F r₂ := by linarith
    rw [hab, one_mul, hm_def] at hcombine
    simpa only [smul_eq_mul] using hcombine
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm_le : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : F ‖a • x + b • y‖ ≤ F (a * ‖x‖ + b * ‖y‖) :=
    hF_mono (norm_nonneg _)
      (add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y))) hnorm_le
  have h2 : F (a • ‖x‖ + b • ‖y‖) ≤ a • F ‖x‖ + b • F ‖y‖ :=
    hF_conv.2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  simpa only [radialPotential_def, F, smul_eq_mul] using h1.trans h2

/-- Global convexity of `radialPotential ψ` on `E` when `ψ` is nondecreasing on `[0, ∞)` and
`ψ 0 = 0`. -/
theorem convexOn_radialPotential [NormedSpace ℝ E] {ψ : ℝ → ℝ} (hψ_mono : MonotoneOn ψ (Ici 0))
    (hψ0 : ψ 0 = 0) : ConvexOn ℝ univ (radialPotential (E := E) ψ) :=
  convexOn_radialPotential_of_nonneg hψ_mono hψ0.ge

/-- Global Fréchet differentiability of `radialPotential ψ` on an inner product space `E`
(including at `x = 0`) when `ψ` is continuous on `[0, ∞)` and `ψ 0 = 0`, with derivative
`innerSL ℝ (radialFlux ψ x)`. -/
theorem hasFDerivAt_radialPotential [InnerProductSpace ℝ E] {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ0 : ψ 0 = 0) (x : E) :
    HasFDerivAt (radialPotential ψ) (innerSL ℝ (radialFlux ψ x)) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialFlux_zero, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, radialPotential_zero, sub_zero, zero_apply]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hψ_cont 0 (mem_Ici.mpr le_rfl)) c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_pos] with y hy
    rw [mem_ball_zero_iff] at hy
    rw [radialPotential_def, Real.norm_eq_abs]
    have hbound : ∀ r ∈ uIoc (0 : ℝ) ‖y‖, ‖ψ r‖ ≤ c := by
      intro r hr
      rw [uIoc_of_le (norm_nonneg y)] at hr
      have hr_dist : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2.trans_lt hy
      have hmem := hδ (le_of_lt hr.1) hr_dist
      rw [hψ0, Real.dist_eq, sub_zero] at hmem
      exact hmem.le
    calc ‖∫ r in (0 : ℝ)..‖y‖, ψ r‖
        ≤ c * |‖y‖ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = c * ‖y‖ := by simp [abs_of_nonneg (norm_nonneg y)]
  · have h_eq : radialPotential ψ = fun y : E ↦ TauCeti.halfLinePrimitive ψ ‖y‖ := by
      funext y
      rw [radialPotential_def, TauCeti.halfLinePrimitive_eq_integral_of_nonneg (norm_nonneg y)]
    have hloc : LocallyIntegrableOn ψ (Ici 0) :=
      hψ_cont.locallyIntegrableOn measurableSet_Ici
    have hd1 : HasDerivAt (TauCeti.halfLinePrimitive ψ) (ψ ‖x‖) ‖x‖ :=
      TauCeti.hasDerivAt_halfLinePrimitive hloc (hψ_cont ‖x‖ (norm_nonneg x)) (norm_nonneg x)
    have hd2 : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
      TauCeti.hasFDerivAt_norm_of_ne hx
    rw [h_eq]
    refine (hd1.comp_hasFDerivAt x hd2).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      radialFlux_apply_of_ne_zero ψ hx, real_inner_smul_left]
    ring

/-- Differentiability of `radialPotential ψ` on `E`. -/
theorem differentiable_radialPotential [InnerProductSpace ℝ E] {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ0 : ψ 0 = 0) :
    Differentiable ℝ (radialPotential (E := E) ψ) := fun x ↦
  (hasFDerivAt_radialPotential hψ_cont hψ0 x).differentiableAt

/-- Fréchet derivative of `radialPotential ψ` on `E`. -/
theorem fderiv_radialPotential [InnerProductSpace ℝ E] {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ0 : ψ 0 = 0) (x : E) :
    fderiv ℝ (radialPotential ψ) x = innerSL ℝ (radialFlux ψ x) :=
  (hasFDerivAt_radialPotential hψ_cont hψ0 x).fderiv

end RadialFlux

/-! ### 2. Radial flux Jacobian and segment FTC identity -/

section RadialFluxDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial-angular Jacobian operator `h ↦ b • h + ((a - b) / ‖x‖ ^ 2 * ⟪x, h⟫_ℝ) • x` for
`x ≠ 0`, guarded to `0` at `x = 0`. When `a = ψ' ‖x‖` and `b = ψ ‖x‖ / ‖x‖`, this is the Fréchet
derivative of `radialFlux ψ` at `x ≠ 0`. -/
def radialFluxDeriv (a b : ℝ) (x : E) : E →L[ℝ] E := by
  classical
  exact if x = 0 then 0 else
    b • ContinuousLinearMap.id ℝ E + (((a - b) / ‖x‖ ^ 2) • innerSL ℝ x).smulRight x

/-- Definitional unfolding of `radialFluxDeriv`. -/
theorem radialFluxDeriv_def (a b : ℝ) (x : E) :
    radialFluxDeriv a b x = by
      classical
      exact if x = 0 then 0 else
        b • ContinuousLinearMap.id ℝ E + (((a - b) / ‖x‖ ^ 2) • innerSL ℝ x).smulRight x := by
  classical
  rw [radialFluxDeriv]

@[simp, grind =]
theorem radialFluxDeriv_zero (a b : ℝ) : radialFluxDeriv a b (0 : E) = 0 := by
  classical
  simp [radialFluxDeriv_def]

/-- Pointwise action of `radialFluxDeriv` away from the origin. -/
theorem radialFluxDeriv_apply_of_ne_zero (a b : ℝ) {x : E} (hx : x ≠ 0) (h : E) :
    radialFluxDeriv a b x h = b • h + ((a - b) / ‖x‖ ^ 2 * ⟪x, h⟫_ℝ) • x := by
  classical
  simp [radialFluxDeriv_def, hx]

/-- Pointwise action of `radialFluxDeriv` at any `x : E`. -/
theorem radialFluxDeriv_apply (a b : ℝ) (x h : E) :
    radialFluxDeriv a b x h = by
      classical
      exact if x = 0 then 0 else b • h + ((a - b) / ‖x‖ ^ 2 * ⟪x, h⟫_ℝ) • x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp [radialFluxDeriv_apply_of_ne_zero a b hx, hx]

/-- Fréchet derivative of `radialFlux ψ` away from the origin. -/
theorem hasFDerivAt_radialFlux_of_ne_zero {ψ : ℝ → ℝ} {ψ' : ℝ} {x : E} (hx : x ≠ 0)
    (hψ : HasDerivAt ψ ψ' ‖x‖) :
    HasFDerivAt (radialFlux ψ) (radialFluxDeriv ψ' (ψ ‖x‖ / ‖x‖) x) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hq : HasDerivAt (fun r : ℝ ↦ ψ r / r) ((ψ' * ‖x‖ - ψ ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hψ.div (hasDerivAt_id ‖x‖) hnx
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
    TauCeti.hasFDerivAt_norm_of_ne hx
  have hg : HasFDerivAt (fun y : E ↦ ψ ‖y‖ / ‖y‖)
      (((ψ' * ‖x‖ - ψ ‖x‖) / ‖x‖ ^ 2) • (‖x‖⁻¹ • innerSL ℝ x)) x := by
    simpa only [Function.comp_def, mul_one] using hq.comp_hasFDerivAt x hnorm
  have hprod := hg.smul (hasFDerivAt_id x)
  have hflux : HasFDerivAt (radialFlux ψ)
      ((ψ ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ E +
        ((((ψ' * ‖x‖ - ψ ‖x‖) / ‖x‖ ^ 2) • (‖x‖⁻¹ • innerSL ℝ x))).smulRight x) x :=
    hprod.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ radialFlux_eq_smul ψ y)
  refine hflux.congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    radialFluxDeriv_apply_of_ne_zero _ _ hx]
  congr 1
  congr 1
  field_simp [hnx]

/-- Quadratic form of `radialFluxDeriv a b x` at `x ≠ 0`. -/
theorem inner_radialFluxDeriv_self_eq (a b : ℝ) {x : E} (hx : x ≠ 0) (h : E) :
    ⟪radialFluxDeriv a b x h, h⟫_ℝ =
      b * ‖h‖ ^ 2 + (a - b) * (⟪x, h⟫_ℝ ^ 2 / ‖x‖ ^ 2) := by
  rw [radialFluxDeriv_apply_of_ne_zero a b hx, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- Lower Rayleigh bound for `radialFluxDeriv a b x` at `x ≠ 0`. -/
theorem min_mul_norm_sq_le_inner_radialFluxDeriv (a b : ℝ) {x : E} (hx : x ≠ 0) (h : E) :
    min a b * ‖h‖ ^ 2 ≤ ⟪radialFluxDeriv a b x h, h⟫_ℝ := by
  rw [inner_radialFluxDeriv_self_eq a b hx]
  have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  set θ : ℝ := ⟪x, h⟫_ℝ ^ 2 / ‖x‖ ^ 2
  have hθ0 : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ ‖h‖ ^ 2 := by
    rw [div_le_iff₀ hnx]
    have hcs := abs_real_inner_le_norm x h
    have hsq : ⟪x, h⟫_ℝ ^ 2 ≤ (‖x‖ * ‖h‖) ^ 2 := by
      rw [← sq_abs ⟪x, h⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith [show (‖x‖ * ‖h‖) ^ 2 = ‖h‖ ^ 2 * ‖x‖ ^ 2 by ring]
  have hdecomp : b * ‖h‖ ^ 2 + (a - b) * θ = a * θ + b * (‖h‖ ^ 2 - θ) := by ring
  rw [hdecomp]
  have h1 : min a b * θ ≤ a * θ := mul_le_mul_of_nonneg_right (min_le_left a b) hθ0
  have h2 : min a b * (‖h‖ ^ 2 - θ) ≤ b * (‖h‖ ^ 2 - θ) :=
    mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.mpr hθ_le)
  linarith

/-- Upper Rayleigh bound for `radialFluxDeriv a b x` at `x ≠ 0`. -/
theorem inner_radialFluxDeriv_le_max_mul_norm_sq (a b : ℝ) {x : E} (hx : x ≠ 0) (h : E) :
    ⟪radialFluxDeriv a b x h, h⟫_ℝ ≤ max a b * ‖h‖ ^ 2 := by
  rw [inner_radialFluxDeriv_self_eq a b hx]
  have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  set θ : ℝ := ⟪x, h⟫_ℝ ^ 2 / ‖x‖ ^ 2
  have hθ0 : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ ‖h‖ ^ 2 := by
    rw [div_le_iff₀ hnx]
    have hcs := abs_real_inner_le_norm x h
    have hsq : ⟪x, h⟫_ℝ ^ 2 ≤ (‖x‖ * ‖h‖) ^ 2 := by
      rw [← sq_abs ⟪x, h⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith [show (‖x‖ * ‖h‖) ^ 2 = ‖h‖ ^ 2 * ‖x‖ ^ 2 by ring]
  have hdecomp : b * ‖h‖ ^ 2 + (a - b) * θ = a * θ + b * (‖h‖ ^ 2 - θ) := by ring
  rw [hdecomp]
  have h1 : a * θ ≤ max a b * θ := mul_le_mul_of_nonneg_right (le_max_left a b) hθ0
  have h2 : b * (‖h‖ ^ 2 - θ) ≤ max a b * (‖h‖ ^ 2 - θ) :=
    mul_le_mul_of_nonneg_right (le_max_right a b) (sub_nonneg.mpr hθ_le)
  linarith

private lemma line_zero_set_countable (u v : E) (huv : u ≠ v) :
    ({t : ℝ | v + t • (u - v) = 0}).Countable := by
  have hsub : ({t : ℝ | v + t • (u - v) = 0}).Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    have h1 : t₁ • (u - v) = -v := eq_neg_of_add_eq_zero_right ht₁
    have h2 : t₂ • (u - v) = -v := eq_neg_of_add_eq_zero_right ht₂
    have hsub_smul : (t₁ - t₂) • (u - v) = 0 := by rw [sub_smul, h1, h2, sub_self]
    rcases smul_eq_zero.mp hsub_smul with ht | h0
    · exact sub_eq_zero.mp ht
    · exact False.elim (huv (sub_eq_zero.mp h0))
  exact hsub.countable

private lemma hasDerivAt_radialFlux_line {ψ : ℝ → ℝ} (u v : E)
    (hψ_diff : ∀ r > 0, DifferentiableAt ℝ ψ r) {t : ℝ} (ht : v + t • (u - v) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ⟪radialFlux ψ (v + s • (u - v)), u - v⟫_ℝ)
      ⟪radialFluxDeriv (deriv ψ ‖v + t • (u - v)‖)
        (ψ ‖v + t • (u - v)‖ / ‖v + t • (u - v)‖) (v + t • (u - v)) (u - v), u - v⟫_ℝ t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ v + s • (u - v)) (u - v) t := by
    simpa using ((hasDerivAt_id t).smul_const (u - v)).const_add v
  have hψd : HasDerivAt ψ (deriv ψ ‖v + t • (u - v)‖) ‖v + t • (u - v)‖ :=
    (hψ_diff ‖v + t • (u - v)‖ (norm_pos_iff.mpr ht)).hasDerivAt
  have hflux := (hasFDerivAt_radialFlux_of_ne_zero ht hψd).comp_hasDerivAt t hγ
  exact (hflux.inner ℝ (hasDerivAt_const t (u - v))).congr_deriv (by simp)

/-- Segment FTC identity expressing `⟪radialFlux ψ u - radialFlux ψ v, u - v⟫_ℝ` via
`radialFluxDeriv` along the segment `t ↦ v + t • (u - v)`, using the countable exceptional-set FTC
for the at-most-one crossing of the origin. -/
theorem radialFlux_sub_inner_eq_integral {ψ : ℝ → ℝ} (u v : E)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hψ_diff : ∀ r > 0, DifferentiableAt ℝ ψ r)
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ ⟪radialFluxDeriv (deriv ψ ‖v + t • (u - v)‖)
        (ψ ‖v + t • (u - v)‖ / ‖v + t • (u - v)‖) (v + t • (u - v)) (u - v),
        u - v⟫_ℝ) volume 0 1) :
    ⟪radialFlux ψ u - radialFlux ψ v, u - v⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        ⟪radialFluxDeriv (deriv ψ ‖v + t • (u - v)‖)
          (ψ ‖v + t • (u - v)‖ / ‖v + t • (u - v)‖) (v + t • (u - v)) (u - v),
          u - v⟫_ℝ := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  let f : ℝ → ℝ := fun t ↦ ⟪radialFlux ψ (v + t • (u - v)), u - v⟫_ℝ
  let f' : ℝ → ℝ := fun t ↦ ⟪radialFluxDeriv (deriv ψ ‖v + t • (u - v)‖)
    (ψ ‖v + t • (u - v)‖ / ‖v + t • (u - v)‖) (v + t • (u - v)) (u - v), u - v⟫_ℝ
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have hcont_flux : Continuous (radialFlux (E := E) ψ) := continuous_radialFlux hψ_cont hψ0
    have hcont_f : Continuous f :=
      (hcont_flux.comp (continuous_const.add (continuous_id'.smul continuous_const))).inner
        continuous_const
    exact hcont_f.continuousOn
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le f f' zero_le_one
    (line_zero_set_countable u v huv) hf_cont
    (fun t ht ↦ hasDerivAt_radialFlux_line u v hψ_diff ht.2) hint
  rw [hftc]
  simp [f, inner_sub_left]

/-- Segment FTC identity for `radialFlux` with automatic integrability when `0 ≤ deriv ψ` on
`(0, ∞)` and `ψ 0 = 0`. -/
theorem radialFlux_sub_inner_eq_integral_of_deriv_nonneg {ψ : ℝ → ℝ} (u v : E)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hψ_diff : ∀ r > 0, DifferentiableAt ℝ ψ r)
    (hψ'_nn : ∀ r > 0, 0 ≤ deriv ψ r) :
    ⟪radialFlux ψ u - radialFlux ψ v, u - v⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        ⟪radialFluxDeriv (deriv ψ ‖v + t • (u - v)‖)
          (ψ ‖v + t • (u - v)‖ / ‖v + t • (u - v)‖) (v + t • (u - v)) (u - v),
          u - v⟫_ℝ := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  have hψ_mono : MonotoneOn ψ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ_cont
      (fun r hr ↦ (hψ_diff r (by simpa [interior_Ici] using hr)).differentiableWithinAt)
      (fun r hr ↦ hψ'_nn r (by simpa [interior_Ici] using hr))
  have hψ_nn : ∀ r ≥ 0, 0 ≤ ψ r := fun r hr ↦ hψ0 ▸ hψ_mono (mem_Ici.mpr le_rfl) hr hr
  let f : ℝ → ℝ := fun t ↦ ⟪radialFlux ψ (v + t • (u - v)), u - v⟫_ℝ
  let f' : ℝ → ℝ := fun t ↦ ⟪radialFluxDeriv (deriv ψ ‖v + t • (u - v)‖)
    (ψ ‖v + t • (u - v)‖ / ‖v + t • (u - v)‖) (v + t • (u - v)) (u - v), u - v⟫_ℝ
  have hf_cont : Continuous f :=
    ((continuous_radialFlux (E := E) hψ_cont hψ0).comp
      (continuous_const.add (continuous_id'.smul continuous_const))).inner continuous_const
  have hf'_nn : ∀ t : ℝ, v + t • (u - v) ≠ 0 → 0 ≤ f' t := by
    intro t ht
    have hnr : 0 < ‖v + t • (u - v)‖ := norm_pos_iff.mpr ht
    have hmin : 0 ≤ min (deriv ψ ‖v + t • (u - v)‖)
        (ψ ‖v + t • (u - v)‖ / ‖v + t • (u - v)‖) :=
      le_min (hψ'_nn _ hnr) (div_nonneg (hψ_nn _ hnr.le) hnr.le)
    have hray := min_mul_norm_sq_le_inner_radialFluxDeriv
      (deriv ψ ‖v + t • (u - v)‖) (ψ ‖v + t • (u - v)‖ / ‖v + t • (u - v)‖) ht (u - v)
    exact (mul_nonneg hmin (sq_nonneg _)).trans hray
  have hint : IntervalIntegrable f' volume 0 1 := by
    by_cases hcross : ∃ t₀ ∈ Ioo (0 : ℝ) 1, v + t₀ • (u - v) = 0
    · obtain ⟨t₀, ht₀, hz₀⟩ := hcross
      have hne_of_ne : ∀ t : ℝ, t ≠ t₀ → v + t • (u - v) ≠ 0 := by
        intro t htt₀ hz
        have hsub : (t - t₀) • (u - v) = 0 := by
          calc (t - t₀) • (u - v) = (v + t • (u - v)) - (v + t₀ • (u - v)) := by
                rw [sub_smul]; abel
            _ = 0 := by rw [hz, hz₀, sub_self]
        rcases smul_eq_zero.mp hsub with h | h
        · exact htt₀ (sub_eq_zero.mp h)
        · exact huv (sub_eq_zero.mp h)
      have hi1 : IntervalIntegrable f' volume 0 t₀ :=
        intervalIntegral.intervalIntegrable_deriv_of_nonneg hf_cont.continuousOn
          (fun t ht ↦ by
            rw [min_eq_left ht₀.1.le, max_eq_right ht₀.1.le] at ht
            exact hasDerivAt_radialFlux_line u v hψ_diff (hne_of_ne t ht.2.ne))
          (fun t ht ↦ by
            rw [min_eq_left ht₀.1.le, max_eq_right ht₀.1.le] at ht
            exact hf'_nn t (hne_of_ne t ht.2.ne))
      have hi2 : IntervalIntegrable f' volume t₀ 1 :=
        intervalIntegral.intervalIntegrable_deriv_of_nonneg hf_cont.continuousOn
          (fun t ht ↦ by
            rw [min_eq_left ht₀.2.le, max_eq_right ht₀.2.le] at ht
            exact hasDerivAt_radialFlux_line u v hψ_diff (hne_of_ne t ht.1.ne'))
          (fun t ht ↦ by
            rw [min_eq_left ht₀.2.le, max_eq_right ht₀.2.le] at ht
            exact hf'_nn t (hne_of_ne t ht.1.ne'))
      exact hi1.trans hi2
    · push Not at hcross
      exact intervalIntegral.intervalIntegrable_deriv_of_nonneg hf_cont.continuousOn
        (fun t ht ↦ by
          simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
          exact hasDerivAt_radialFlux_line u v hψ_diff (hcross t ht))
        (fun t ht ↦ by
          simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
          exact hf'_nn t (hcross t ht))
  exact radialFlux_sub_inner_eq_integral u v hψ_cont hψ0 hψ_diff hint

end RadialFluxDeriv

/-! ### 3. Exponential vs power and Jensen power/reciprocal inequalities -/

section PowerExpAndJensen

/-- Power-versus-exponential bound: `(Real.exp 1 / l) ^ l * x ^ l ≤ Real.exp x` for `l > 0`
and `x ≥ 0`. Equality holds at `x = l`. -/
theorem rpow_mul_le_exp {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ x) :
    (Real.exp 1 / l) ^ l * x ^ l ≤ Real.exp x := by
  have hlin : Real.exp 1 * (x / l) ≤ Real.exp (x / l) := Real.exp_one_mul_le_exp
  have hrpow := Real.rpow_le_rpow (by positivity) hlin hl.le
  have hlhs : (Real.exp 1 * (x / l)) ^ l = (Real.exp 1 / l) ^ l * x ^ l := by
    rw [show Real.exp 1 * (x / l) = (Real.exp 1 / l) * x by ring]
    exact Real.mul_rpow (by positivity) hx
  have hrhs : (Real.exp (x / l)) ^ l = Real.exp x := by
    rw [← Real.exp_mul, div_mul_cancel₀ _ hl.ne']
  linarith

/-- Strict convexity of `r ↦ r ^ (-q)` on `(0, ∞)` for `q > 0`. -/
theorem strictConvexOn_rpow_neg {q : ℝ} (hq : 0 < q) :
    StrictConvexOn ℝ (Ioi 0) fun r : ℝ ↦ r ^ (-q) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_
  · exact (continuousOn_id.rpow_const fun r hr ↦ Or.inl (ne_of_gt hr))
  · intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have hd1 : deriv (fun s : ℝ ↦ s ^ (-q)) =ᶠ[𝓝 r] fun s : ℝ ↦ (-q) * s ^ (-q - 1) := by
      filter_upwards [Ioi_mem_nhds hr0] with s hs
      exact ((hasDerivAt_id s).rpow_const (Or.inl (ne_of_gt hs))).deriv.trans (by simp)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (-q) * s ^ (-q - 1))
        ((-q) * ((-q - 1) * r ^ (-q - 1 - 1))) r := by
      simpa using ((hasDerivAt_id r).rpow_const (Or.inl hr0.ne')).const_mul (-q)
    change 0 < deriv (deriv (fun s : ℝ ↦ s ^ (-q))) r
    rw [hd1.deriv_eq, hd2.deriv]
    have hpos : 0 < q * (q + 1) * r ^ (-q - 1 - 1) :=
      mul_pos (mul_pos hq (by linarith)) (Real.rpow_pos_of_pos hr0 _)
    linarith

/-- Convexity of `r ↦ r ^ (-q)` on `(0, ∞)` for `q ≥ 0`. -/
theorem convexOn_rpow_neg {q : ℝ} (hq : 0 ≤ q) :
    ConvexOn ℝ (Ioi 0) fun r : ℝ ↦ r ^ (-q) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simpa using (convexOn_const (1 : ℝ) (convex_Ioi (0 : ℝ)))
  · exact (strictConvexOn_rpow_neg hq_pos).convexOn

private lemma convexOn_add_deriv_mul_sub_le {s : Set ℝ} {g : ℝ → ℝ} {c g' : ℝ}
    (hg : ConvexOn ℝ s g) (hc : c ∈ s) (hd : HasDerivAt g g' c) {r : ℝ} (hr : r ∈ s) :
    g c + g' * (r - c) ≤ g r := by
  rcases lt_trichotomy r c with hrc | rfl | hcr
  · have hsl := hg.slope_le_of_hasDerivAt hr hc hrc hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hrc)] at hsl
    linarith
  · simp
  · have hsl := hg.le_slope_of_hasDerivAt hc hr hcr hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hcr)] at hsl
    linarith

private lemma integral_pos_of_pos_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hfi : Integrable f μ) :
    0 < ∫ x, f x ∂μ := by
  have hf_nn : 0 ≤ᵐ[μ] f := hf_pos.mono fun _ h ↦ h.le
  have hnn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae hf_nn
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hae0 : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hfi).mp hzero.symm
  rcases (hf_pos.and hae0).exists with ⟨x, hx1, hx2⟩
  exact hx1.ne' hx2

/-- **Jensen's inequality for negative powers `r ↦ r ^ (-q)` (`q ≥ 0`) on probability spaces**,
proved via supporting tangent lines on `(0, ∞)` without requiring a uniform lower bound away from
`0`. -/
theorem rpow_neg_integral_le_integral_rpow_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hfi : Integrable f μ)
    (hfqi : Integrable (fun x ↦ f x ^ (-q)) μ) :
    (∫ x, f x ∂μ) ^ (-q) ≤ ∫ x, f x ^ (-q) ∂μ := by
  set c : ℝ := ∫ x, f x ∂μ
  have hc_pos : 0 < c := integral_pos_of_pos_ae hf_pos hfi
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ (-q)) ((-q) * c ^ (-q - 1)) c := by
    simpa using (hasDerivAt_id c).rpow_const (p := -q) (Or.inl hc_pos.ne')
  have htan : ∀ᵐ x ∂μ, c ^ (-q) + (-q) * c ^ (-q - 1) * (f x - c) ≤ f x ^ (-q) :=
    hf_pos.mono fun x hx ↦
      convexOn_add_deriv_mul_sub_le (convexOn_rpow_neg hq) hc_pos hd hx
  have hint_tan : Integrable (fun x ↦ c ^ (-q) + (-q) * c ^ (-q - 1) * (f x - c)) μ :=
    (integrable_const _).add (((hfi.sub (integrable_const c))).const_mul _)
  have hmono := integral_mono_ae hint_tan hfqi htan
  have hlhs : (∫ x, (c ^ (-q) + (-q) * c ^ (-q - 1) * (f x - c)) ∂μ) = c ^ (-q) := by
    have hdiff : Integrable (fun x ↦ f x - c) μ := hfi.sub (integrable_const c)
    rw [integral_add (integrable_const _) (hdiff.const_mul _),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_sub hfi (integrable_const c),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    simp [c]
  linarith

/-- **Negative-power-mean Jensen inequality on probability spaces**: for `q > 0` and `f > 0`
a.e., `(∫ x, f x ^ (-q) ∂μ) ^ (-(1 / q)) ≤ ∫ x, f x ∂μ`. -/
theorem integral_rpow_neg_inv_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {q : ℝ} (hq : 0 < q)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hfi : Integrable f μ)
    (hfqi : Integrable (fun x ↦ f x ^ (-q)) μ) :
    (∫ x, f x ^ (-q) ∂μ) ^ (-(1 / q)) ≤ ∫ x, f x ∂μ := by
  have hc_pos : 0 < ∫ x, f x ∂μ := integral_pos_of_pos_ae hf_pos hfi
  have hmain := rpow_neg_integral_le_integral_rpow_neg hq.le hf_pos hfi hfqi
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hc_pos (-q)) hmain
    (neg_nonpos.mpr (div_nonneg zero_le_one hq.le))
  have hsimp : ((∫ x, f x ∂μ) ^ (-q)) ^ (-(1 / q)) = ∫ x, f x ∂μ := by
    rw [← Real.rpow_mul hc_pos.le]
    have hq_ne : (-q) * (-(1 / q)) = 1 := by field_simp [hq.ne']
    rw [hq_ne, Real.rpow_one]
  exact hpow.trans_eq hsimp

/-- **Jensen's inequality for powers `r ↦ r ^ l` (`l ≥ 1`) on probability spaces**. -/
theorem rpow_integral_le_integral_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {l : ℝ} (hl : 1 ≤ l)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hfi : Integrable f μ)
    (hfli : Integrable (fun x ↦ f x ^ l) μ) :
    (∫ x, f x ∂μ) ^ l ≤ ∫ x, f x ^ l ∂μ := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ l) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (le_trans zero_le_one hl)
  exact (convexOn_rpow hl).map_integral_le hcont isClosed_Ici hf_nn hfi hfli

/-- **Jensen's inequality for negative powers `r ↦ r ^ (-q)` (`q ≥ 0`) on finite-measure set
averages**: `(⨍ x in s, f x ∂μ) ^ (-q) ≤ ⨍ x in s, f x ^ (-q) ∂μ`. -/
theorem rpow_neg_setAverage_le_setAverage_rpow_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs0 : μ s ≠ 0) (hs_top : μ s ≠ ∞) {f : α → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hf_pos : ∀ᵐ x ∂μ.restrict s, 0 < f x) (hfi : IntegrableOn f s μ)
    (hfqi : IntegrableOn (fun x ↦ f x ^ (-q)) s μ) :
    (⨍ x in s, f x ∂μ) ^ (-q) ≤ ⨍ x in s, f x ^ (-q) ∂μ := by
  have : Fact (μ s < ∞) := ⟨hs_top.lt_top⟩
  have : NeZero (μ.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using hs0⟩
  have hν_ae : ∀ᵐ x ∂((μ.restrict s univ)⁻¹ • μ.restrict s), 0 < f x :=
    Measure.ae_mono' Measure.smul_absolutelyContinuous hf_pos
  exact rpow_neg_integral_le_integral_rpow_neg hq hν_ae hfi.to_average hfqi.to_average

/-- **Negative-power-mean Jensen inequality for finite-measure set averages**:
`(⨍ x in s, f x ^ (-q) ∂μ) ^ (-(1 / q)) ≤ ⨍ x in s, f x ∂μ`. -/
theorem setAverage_rpow_neg_inv_le_setAverage {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs0 : μ s ≠ 0) (hs_top : μ s ≠ ∞) {f : α → ℝ} {q : ℝ} (hq : 0 < q)
    (hf_pos : ∀ᵐ x ∂μ.restrict s, 0 < f x) (hfi : IntegrableOn f s μ)
    (hfqi : IntegrableOn (fun x ↦ f x ^ (-q)) s μ) :
    (⨍ x in s, f x ^ (-q) ∂μ) ^ (-(1 / q)) ≤ ⨍ x in s, f x ∂μ := by
  have : Fact (μ s < ∞) := ⟨hs_top.lt_top⟩
  have : NeZero (μ.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using hs0⟩
  have hν_ae : ∀ᵐ x ∂((μ.restrict s univ)⁻¹ • μ.restrict s), 0 < f x :=
    Measure.ae_mono' Measure.smul_absolutelyContinuous hf_pos
  exact integral_rpow_neg_inv_le_integral hq hν_ae hfi.to_average hfqi.to_average

/-- **Jensen's inequality for powers `r ↦ r ^ l` (`l ≥ 1`) on finite-measure set averages**:
`(⨍ x in s, f x ∂μ) ^ l ≤ ⨍ x in s, f x ^ l ∂μ`. -/
theorem rpow_setAverage_le_setAverage_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs0 : μ s ≠ 0) (hs_top : μ s ≠ ∞) {f : α → ℝ} {l : ℝ} (hl : 1 ≤ l)
    (hf_nn : ∀ᵐ x ∂μ.restrict s, 0 ≤ f x) (hfi : IntegrableOn f s μ)
    (hfli : IntegrableOn (fun x ↦ f x ^ l) s μ) :
    (⨍ x in s, f x ∂μ) ^ l ≤ ⨍ x in s, f x ^ l ∂μ := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ l) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (le_trans zero_le_one hl)
  exact (convexOn_rpow hl).map_set_average_le hcont isClosed_Ici hs0 hs_top hf_nn hfi hfli

/-- **Jensen's inequality for `r ↦ r ^ (-q)` (`q ≥ 0`) on `[0, 1]` interval integrals**. -/
theorem rpow_neg_intervalIntegral_le_intervalIntegral_rpow_neg {f : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hf_pos : ∀ᵐ t ∂volume.restrict (Ioc 0 1), 0 < f t)
    (hfi : IntervalIntegrable f volume 0 1)
    (hfqi : IntervalIntegrable (fun t ↦ f t ^ (-q)) volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t) ^ (-q) ≤ ∫ t in (0 : ℝ)..1, f t ^ (-q) := by
  have hvol0 : volume (Ioc (0 : ℝ) 1) ≠ 0 := by simp
  have hvol_top : volume (Ioc (0 : ℝ) 1) ≠ ∞ := by simp
  have h1 := rpow_neg_setAverage_le_setAverage_rpow_neg hvol0 hvol_top hq hf_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfi)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfqi)
  simpa [setAverage_eq, Real.volume_real_Ioc_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] using h1

/-- **Negative-power-mean Jensen inequality on `[0, 1]` interval integrals**:
`(∫ t in (0 : ℝ)..1, f t ^ (-q)) ^ (-(1 / q)) ≤ ∫ t in (0 : ℝ)..1, f t`. -/
theorem intervalIntegral_rpow_neg_inv_le_intervalIntegral {f : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hf_pos : ∀ᵐ t ∂volume.restrict (Ioc 0 1), 0 < f t)
    (hfi : IntervalIntegrable f volume 0 1)
    (hfqi : IntervalIntegrable (fun t ↦ f t ^ (-q)) volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t ^ (-q)) ^ (-(1 / q)) ≤ ∫ t in (0 : ℝ)..1, f t := by
  have hvol0 : volume (Ioc (0 : ℝ) 1) ≠ 0 := by simp
  have hvol_top : volume (Ioc (0 : ℝ) 1) ≠ ∞ := by simp
  have h1 := setAverage_rpow_neg_inv_le_setAverage hvol0 hvol_top hq hf_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfi)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfqi)
  simpa [setAverage_eq, Real.volume_real_Ioc_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] using h1

/-- **Jensen's inequality for `r ↦ r ^ l` (`l ≥ 1`) on `[0, 1]` interval integrals**. -/
theorem rpow_intervalIntegral_le_intervalIntegral_rpow {f : ℝ → ℝ} {l : ℝ} (hl : 1 ≤ l)
    (hf_nn : ∀ᵐ t ∂volume.restrict (Ioc 0 1), 0 ≤ f t)
    (hfi : IntervalIntegrable f volume 0 1)
    (hfli : IntervalIntegrable (fun t ↦ f t ^ l) volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t) ^ l ≤ ∫ t in (0 : ℝ)..1, f t ^ l := by
  have hvol0 : volume (Ioc (0 : ℝ) 1) ≠ 0 := by simp
  have hvol_top : volume (Ioc (0 : ℝ) 1) ≠ ∞ := by simp
  have h1 := rpow_setAverage_le_setAverage_rpow hvol0 hvol_top hl hf_nn
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfi)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfli)
  simpa [setAverage_eq, Real.volume_real_Ioc_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] using h1

end PowerExpAndJensen

/-! ### 4. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: for the cubic radial profile `ψ r = r ^ 3`,
`radialFlux ψ` is strictly monotone between `0` and `e₀ = (1, 0)`, `radialPotential ψ` is convex
and differentiable everywhere on `ℝ²`, and `radialPotential ψ e₀ = 1 / 4`. -/
theorem radialPotential_cubic_witness_fin2 :
    let ψ : ℝ → ℝ := fun r ↦ r ^ 3
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ConvexOn ℝ univ (radialPotential (E := EuclideanSpace ℝ (Fin 2)) ψ) ∧
      HasFDerivAt (radialPotential ψ) (innerSL ℝ (radialFlux ψ e₀)) e₀ ∧
      radialPotential ψ e₀ = 1 / 4 ∧
      0 < ⟪radialFlux ψ e₀ - radialFlux ψ 0, e₀ - 0⟫_ℝ := by
  intro ψ e₀
  have hcont : ContinuousOn ψ (Ici 0) := (continuous_pow 3).continuousOn
  have h0 : ψ 0 = 0 := by simp [ψ]
  have hmono : MonotoneOn ψ (Ici 0) := fun r hr s hs hrs ↦ pow_le_pow_left₀ hr hrs 3
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hpot : radialPotential ψ e₀ = 1 / 4 := by
    rw [radialPotential_def, he₀_norm]
    simp [ψ, integral_pow]
    norm_num
  have hpos : 0 < ⟪radialFlux ψ e₀ - radialFlux ψ 0, e₀ - 0⟫_ℝ := by
    rw [radialFlux_zero (E := EuclideanSpace ℝ (Fin 2)), sub_zero, sub_zero,
      inner_radialFlux_self, he₀_norm]
    norm_num [ψ]
  exact ⟨convexOn_radialPotential hmono h0, hasFDerivAt_radialPotential hcont h0 e₀, hpot, hpos⟩

/-- Negative / sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the non-monotone profile
`ψ r = r - r ^ 2` satisfies `ψ 0 = 0` and continuity on `[0, ∞)`, yet `radialPotential ψ` fails
convexity on `ℝ²` and `radialFlux ψ` fails monotonicity between `(1, 0)` and `(2, 0)`. -/
theorem radialPotential_nonconvex_witness_fin2 :
    let ψ : ℝ → ℝ := fun r ↦ r - r ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ¬ ConvexOn ℝ univ (radialPotential (E := EuclideanSpace ℝ (Fin 2)) ψ) ∧
      ⟪radialFlux ψ ((2 : ℝ) • e₀) - radialFlux ψ e₀, (2 : ℝ) • e₀ - e₀⟫_ℝ < 0 := by
  intro ψ e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have : ‖e₀‖ = 0 := by rw [h, norm_zero]
    linarith
  have h2_norm : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, he₀_norm, mul_one]
  have h2_ne : (2 : ℝ) • e₀ ≠ 0 := smul_ne_zero two_ne_zero he₀_ne
  have hp1 : radialPotential ψ e₀ = 1 / 6 := by
    rw [radialPotential_def, he₀_norm]
    simp only [ψ]
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
      ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]
    norm_num
  have hp2 : radialPotential ψ ((2 : ℝ) • e₀) = -(2 / 3 : ℝ) := by
    rw [radialPotential_def, h2_norm]
    simp only [ψ]
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 2)
      ((continuous_pow 2).intervalIntegrable 0 2), integral_id, integral_pow]
    norm_num
  have hnot_conv : ¬ ConvexOn ℝ univ (radialPotential (E := EuclideanSpace ℝ (Fin 2)) ψ) := by
    intro hc
    have hmid := hc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (mem_univ ((2 : ℝ) • e₀))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have harg : ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • ((2 : ℝ) • e₀)) =
        e₀ := by
      rw [smul_zero, zero_add, smul_smul]
      norm_num
    rw [harg, hp1, radialPotential_zero (E := EuclideanSpace ℝ (Fin 2)), hp2] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  have hinner_neg : ⟪radialFlux ψ ((2 : ℝ) • e₀) - radialFlux ψ e₀, (2 : ℝ) • e₀ - e₀⟫_ℝ < 0 := by
    have hf1 : radialFlux ψ e₀ = 0 := by
      rw [radialFlux_apply_of_ne_zero ψ he₀_ne, he₀_norm]
      simp [ψ]
    have hf2 : radialFlux ψ ((2 : ℝ) • e₀) = (-2 : ℝ) • e₀ := by
      rw [radialFlux_apply_of_ne_zero ψ h2_ne, h2_norm]
      simp only [ψ]
      rw [smul_smul]
      congr 1
      norm_num
    have hsub : (2 : ℝ) • e₀ - e₀ = e₀ := by
      rw [two_smul, add_sub_cancel_right]
    rw [hf1, hf2, sub_zero, hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  exact ⟨hnot_conv, hinner_neg⟩

/-- Sharpness witness for `rpow_mul_le_exp`: equality holds at `x = l` for every `l > 0`. -/
theorem rpow_mul_le_exp_sharpness {l : ℝ} (hl : 0 < l) :
    (Real.exp 1 / l) ^ l * l ^ l = Real.exp l := by
  refine le_antisymm (rpow_mul_le_exp hl hl.le) ?_
  rw [← Real.mul_rpow (by positivity) hl.le, div_mul_cancel₀ _ hl.ne', Real.exp_one_rpow]

end Witnesses

end

