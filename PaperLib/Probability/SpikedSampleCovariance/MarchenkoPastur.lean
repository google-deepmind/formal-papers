module

public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic

/-!
# The Marchenko–Pastur Distribution and Its Real Stieltjes Transform

For `γ : ℝ`, the Marchenko–Pastur spectral edges are `a_-(γ) = (1 - √γ)²`
(`ProbabilityTheory.marchenkoPasturLowerEdge`) and `a_+(γ) = (1 + √γ)²`
(`ProbabilityTheory.marchenkoPasturUpperEdge`). `ProbabilityTheory.marchenkoPasturMeasure γ`
extends `TauCeti.Probability.marchenkoPastur` from `ℝ≥0` to `ℝ` by `0` on `(-∞, 0)`
(`ProbabilityTheory.marchenkoPasturMeasure_coe_nnreal`,
`ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur`), equaling `δ₁` at `γ = 0` and
`max 0 (1 - γ⁻¹) • δ₀` plus bulk density `ProbabilityTheory.marchenkoPasturDensity γ` for `γ > 0`.

Above `a_+(γ)`, we evaluate the Poisson–semicircle integral and the real resolvent transforms of
`TauCeti.Probability.marchenkoPastur` and `marchenkoPasturMeasure` in radical closed form
(`ProbabilityTheory.marchenkoPasturStieltjes`), prove its quadratic equation, derivatives, and
strict monotonicity, and establish the integral representation, strict antitonicity, lower slope
bound, and exact range `(1, 1 + (√γ)⁻¹)` of `ψ_γ(z) = -z m_γ(z)`
(`ProbabilityTheory.marchenkoPasturMasterFun`).

## Main declarations

- `ProbabilityTheory.marchenkoPasturLowerEdge`, `ProbabilityTheory.marchenkoPasturUpperEdge`,
  `ProbabilityTheory.marchenkoPasturUpperEdge_eq_of_nonneg`,
  `ProbabilityTheory.marchenkoPasturDensity`, `ProbabilityTheory.marchenkoPasturMeasure`,
  `ProbabilityTheory.marchenkoPasturMeasure_coe_nnreal`,
  `ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur`: edges, density, and `ℝ` measure.
- `ProbabilityTheory.intervalIntegrable_sin_sq_div_add_mul_cos`,
  `ProbabilityTheory.two_div_pi_mul_integral_sin_sq_div_add_mul_cos`,
  `ProbabilityTheory.two_div_pi_mul_integral_sin_sq_div_add_mul_cos_eq_div_sq`: Poisson–semicircle
  integral `(2 / π) ∫₀^π sin² φ / (A + B cos φ) dφ`.
- `ProbabilityTheory.integrable_marchenkoPasturDensity`,
  `ProbabilityTheory.integral_marchenkoPasturDensity`,
  `ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure_iff`,
  `ProbabilityTheory.marchenkoPasturMeasure_real_singleton_zero`,
  `ProbabilityTheory.support_marchenkoPasturMeasure_subset`,
  `ProbabilityTheory.integral_id_marchenkoPasturMeasure`,
  `ProbabilityTheory.integral_sq_marchenkoPasturMeasure`: bulk mass `min 1 γ⁻¹`, probability
  characterization, zero atom, support bound, and first two moments.
- `ProbabilityTheory.marchenkoPasturStieltjes`, `ProbabilityTheory.marchenkoPasturMasterFun`,
  `ProbabilityTheory.integrable_sub_inv_marchenkoPasturMeasure`,
  `ProbabilityTheory.integral_sub_inv_marchenkoPasturMeasure`,
  `ProbabilityTheory.resolventTransform_marchenkoPastur_eq_stieltjes`,
  `ProbabilityTheory.resolventTransform_marchenkoPasturMeasure_eq`,
  `ProbabilityTheory.marchenkoPasturMasterFun_eq_one_add_integral`,
  `ProbabilityTheory.marchenkoPasturStieltjes_quad_eq`,
  `ProbabilityTheory.hasDerivAt_marchenkoPasturStieltjes`,
  `ProbabilityTheory.hasDerivAt_marchenkoPasturStieltjes_integral`,
  `ProbabilityTheory.strictMonoOn_marchenkoPasturStieltjes`: Stieltjes transform, quadratic law,
  derivatives, and strict monotonicity.
- `ProbabilityTheory.marchenkoPasturMasterFun_upperEdge`,
  `ProbabilityTheory.strictAntiOn_Ici_marchenkoPasturMasterFun`,
  `ProbabilityTheory.strictAntiOn_marchenkoPasturMasterFun`,
  `ProbabilityTheory.sub_le_mul_abs_marchenkoPasturMasterFun_sub`,
  `ProbabilityTheory.image_marchenkoPasturMasterFun_Ioi`,
  `ProbabilityTheory.image_marchenkoPasturMasterFun_zero_Ioi`: edge value `1 + (√γ)⁻¹`, strict
  antitonicity, lower slope bound, and exact range on `(a_+(γ), ∞)`.

## References

* Ofir Lindenbaum, Stefan Steinerberger, *Refined Least Squares for Support Recovery*,
  arXiv:2103.10949 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Definitions

/-- Lower spectral edge `a_-(γ) = (1 - √γ)²` of the Marchenko–Pastur bulk distribution. -/
noncomputable def marchenkoPasturLowerEdge (γ : ℝ) : ℝ := (1 - Real.sqrt γ) ^ 2

/-- Definitional formula `a_-(γ) = (1 - √γ)²` for `marchenkoPasturLowerEdge`. -/
theorem marchenkoPasturLowerEdge_def (γ : ℝ) :
    marchenkoPasturLowerEdge γ = (1 - Real.sqrt γ) ^ 2 := (rfl)

/-- At `γ = 0`, the lower Marchenko–Pastur spectral edge equals `1`. -/
@[simp, grind =] theorem marchenkoPasturLowerEdge_zero : marchenkoPasturLowerEdge 0 = 1 := by
  simp [marchenkoPasturLowerEdge_def]

/-- The lower Marchenko–Pastur spectral edge is nonnegative for every `γ : ℝ`. -/
theorem marchenkoPasturLowerEdge_nonneg (γ : ℝ) : 0 ≤ marchenkoPasturLowerEdge γ := sq_nonneg _

/-- Upper spectral edge `a_+(γ) = (1 + √γ)²` of the Marchenko–Pastur bulk distribution. -/
noncomputable def marchenkoPasturUpperEdge (γ : ℝ) : ℝ := (1 + Real.sqrt γ) ^ 2

/-- Definitional formula `a_+(γ) = (1 + √γ)²` for `marchenkoPasturUpperEdge`. -/
theorem marchenkoPasturUpperEdge_def (γ : ℝ) :
    marchenkoPasturUpperEdge γ = (1 + Real.sqrt γ) ^ 2 := (rfl)

/-- At `γ = 0`, the upper Marchenko–Pastur spectral edge equals `1`. -/
@[simp, grind =] theorem marchenkoPasturUpperEdge_zero : marchenkoPasturUpperEdge 0 = 1 := by
  simp [marchenkoPasturUpperEdge_def]

private theorem sub_edges (γ : ℝ) :
    marchenkoPasturUpperEdge γ - marchenkoPasturLowerEdge γ = 4 * Real.sqrt γ := by
  rw [marchenkoPasturUpperEdge_def, marchenkoPasturLowerEdge_def]; ring

/-- For `0 ≤ γ`, the upper Marchenko–Pastur spectral edge expands as `1 + 2 √γ + γ`. -/
theorem marchenkoPasturUpperEdge_eq_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    marchenkoPasturUpperEdge γ = 1 + 2 * Real.sqrt γ + γ := by
  rw [marchenkoPasturUpperEdge_def]; linear_combination Real.sq_sqrt hγ

/-- The upper Marchenko–Pastur edge is at least `1` for every `γ : ℝ`. -/
theorem one_le_marchenkoPasturUpperEdge (γ : ℝ) : 1 ≤ marchenkoPasturUpperEdge γ := by
  rw [marchenkoPasturUpperEdge_def]; nlinarith [Real.sqrt_nonneg γ, sq_nonneg (Real.sqrt γ)]

/-- The upper Marchenko–Pastur edge is strictly positive for every `γ : ℝ`. -/
theorem marchenkoPasturUpperEdge_pos (γ : ℝ) : 0 < marchenkoPasturUpperEdge γ :=
  zero_lt_one.trans_le (one_le_marchenkoPasturUpperEdge γ)

/-- The lower spectral edge never exceeds the upper spectral edge. -/
theorem marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge (γ : ℝ) :
    marchenkoPasturLowerEdge γ ≤ marchenkoPasturUpperEdge γ := by
  linarith [sub_edges γ, Real.sqrt_nonneg γ]

/-- The Marchenko–Pastur bulk interval `(a_-(γ), a_+(γ))` is nondegenerate iff `0 < γ`. -/
@[simp, grind =] theorem marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff {γ : ℝ} :
    marchenkoPasturLowerEdge γ < marchenkoPasturUpperEdge γ ↔ 0 < γ := by
  rw [← sub_pos, sub_edges]
  exact ⟨fun h ↦ Real.sqrt_pos.mp (by linarith), fun h ↦ by linarith [Real.sqrt_pos.mpr h]⟩

/-- For `0 ≤ γ`, the arithmetic mean of `a_-(γ)` and `a_+(γ)` is `1 + γ`. -/
theorem marchenkoPasturLowerEdge_add_marchenkoPasturUpperEdge_div_two {γ : ℝ} (hγ : 0 ≤ γ) :
    (marchenkoPasturLowerEdge γ + marchenkoPasturUpperEdge γ) / 2 = 1 + γ := by
  rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
  linear_combination Real.sq_sqrt hγ

/-- For `0 ≤ γ`, the geometric mean of `a_-(γ)` and `a_+(γ)` is `|1 - γ|`. -/
theorem sqrt_marchenkoPasturLowerEdge_mul_marchenkoPasturUpperEdge {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.sqrt (marchenkoPasturLowerEdge γ * marchenkoPasturUpperEdge γ) = |1 - γ| := by
  have hmul : marchenkoPasturLowerEdge γ * marchenkoPasturUpperEdge γ = (1 - γ) ^ 2 := by
    rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def, ← mul_pow,
      show (1 - Real.sqrt γ) * (1 + Real.sqrt γ) = 1 - γ by linear_combination -Real.sq_sqrt hγ]
  rw [hmul, Real.sqrt_sq_eq_abs]

/-- Quadratic discriminant identity `(z - a_-(γ))(z - a_+(γ)) = (z + γ - 1)² - 4 γ z` (`0 ≤ γ`). -/
theorem sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge {γ : ℝ} (hγ : 0 ≤ γ)
    (z : ℝ) : (z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ) =
      (z + γ - 1) ^ 2 - 4 * γ * z := by
  rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
  calc (z - (1 - Real.sqrt γ) ^ 2) * (z - (1 + Real.sqrt γ) ^ 2)
      = (z - 1 - Real.sqrt γ ^ 2) ^ 2 - 4 * Real.sqrt γ ^ 2 := by ring
    _ = (z + γ - 1) ^ 2 - 4 * γ * z := by rw [Real.sq_sqrt hγ]; ring

/-- Bulk density `√((x - a_-(γ))(a_+(γ) - x)) / (2π γ x)` on `(a_-(γ), a_+(γ))` (`0 < γ`). -/
noncomputable def marchenkoPasturDensity (γ x : ℝ) : ℝ :=
  if 0 < γ ∧ x ∈ Ioo (marchenkoPasturLowerEdge γ) (marchenkoPasturUpperEdge γ) then
    Real.sqrt ((x - marchenkoPasturLowerEdge γ) * (marchenkoPasturUpperEdge γ - x)) /
      (2 * Real.pi * γ * x)
  else 0

/-- Piecewise formula for `marchenkoPasturDensity γ x`. -/
theorem marchenkoPasturDensity_def (γ x : ℝ) : marchenkoPasturDensity γ x =
    if 0 < γ ∧ x ∈ Ioo (marchenkoPasturLowerEdge γ) (marchenkoPasturUpperEdge γ) then
      Real.sqrt ((x - marchenkoPasturLowerEdge γ) * (marchenkoPasturUpperEdge γ - x)) /
        (2 * Real.pi * γ * x)
    else 0 := (rfl)

/-- At `γ = 0`, `marchenkoPasturDensity 0` vanishes identically. -/
@[simp, grind =] theorem marchenkoPasturDensity_zero (x : ℝ) : marchenkoPasturDensity 0 x = 0 := by
  simp [marchenkoPasturDensity_def]

/-- For `γ ≤ 0`, `marchenkoPasturDensity γ` vanishes identically. -/
theorem marchenkoPasturDensity_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) (x : ℝ) :
    marchenkoPasturDensity γ x = 0 := by
  rw [marchenkoPasturDensity_def, ite_eq_right_iff]; rintro ⟨hpos, -⟩; linarith

/-- Outside `(a_-(γ), a_+(γ))`, `marchenkoPasturDensity γ x = 0`. -/
theorem marchenkoPasturDensity_of_notMem_Ioo {γ x : ℝ}
    (hx : x ∉ Ioo (marchenkoPasturLowerEdge γ) (marchenkoPasturUpperEdge γ)) :
    marchenkoPasturDensity γ x = 0 := by
  rw [marchenkoPasturDensity_def, ite_eq_right_iff]; rintro ⟨-, hmem⟩; exact absurd hmem hx

/-- On `(a_-(γ), a_+(γ))` for `0 < γ`, `marchenkoPasturDensity γ x` equals the radical quotient. -/
theorem marchenkoPasturDensity_of_mem_Ioo {γ x : ℝ} (hγ : 0 < γ)
    (hx : x ∈ Ioo (marchenkoPasturLowerEdge γ) (marchenkoPasturUpperEdge γ)) :
    marchenkoPasturDensity γ x =
      Real.sqrt ((x - marchenkoPasturLowerEdge γ) * (marchenkoPasturUpperEdge γ - x)) /
        (2 * Real.pi * γ * x) := by
  rw [marchenkoPasturDensity_def, ite_eq_left_iff]; exact fun hnot ↦ absurd ⟨hγ, hx⟩ hnot

/-- For `0 < γ`, `marchenkoPasturDensity γ x` agrees globally on `ℝ` with the radical quotient. -/
theorem marchenkoPasturDensity_eq_sqrt_div {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    marchenkoPasturDensity γ x =
      Real.sqrt ((x - marchenkoPasturLowerEdge γ) * (marchenkoPasturUpperEdge γ - x)) /
        (2 * Real.pi * γ * x) := by
  by_cases hx : x ∈ Ioo (marchenkoPasturLowerEdge γ) (marchenkoPasturUpperEdge γ)
  · exact marchenkoPasturDensity_of_mem_Ioo hγ hx
  · rw [marchenkoPasturDensity_of_notMem_Ioo hx]
    have hlt := marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hγ
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    have hle : (x - marchenkoPasturLowerEdge γ) * (marchenkoPasturUpperEdge γ - x) ≤ 0 :=
      hx.elim (fun h ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith))
        (fun h ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr h))
    rw [Real.sqrt_eq_zero_of_nonpos hle, zero_div]

/-- The Marchenko–Pastur bulk density is nonnegative everywhere. -/
theorem marchenkoPasturDensity_nonneg (γ x : ℝ) : 0 ≤ marchenkoPasturDensity γ x := by
  rw [marchenkoPasturDensity_def]; split_ifs with h
  · have := (marchenkoPasturLowerEdge_nonneg γ).trans_lt h.2.1; have := h.1; positivity
  · exact le_rfl

/-- `marchenkoPasturDensity γ` is Borel-measurable for every `γ : ℝ`. -/
@[fun_prop] theorem measurable_marchenkoPasturDensity (γ : ℝ) :
    Measurable (marchenkoPasturDensity γ) := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [funext (marchenkoPasturDensity_of_nonpos hγ)]; exact measurable_const
  · rw [funext (marchenkoPasturDensity_eq_sqrt_div hγ)]; fun_prop

/-- Real-parameter Marchenko–Pastur law extending `TauCeti.Probability.marchenkoPastur` by `0`. -/
noncomputable def marchenkoPasturMeasure (γ : ℝ) : Measure ℝ :=
  if hγ : 0 ≤ γ then TauCeti.Probability.marchenkoPastur ⟨γ, hγ⟩ else 0

/-- For `0 ≤ γ`, `marchenkoPasturMeasure γ` equals `TauCeti.Probability.marchenkoPastur ⟨γ, hγ⟩`. -/
theorem marchenkoPasturMeasure_eq_marchenkoPastur {γ : ℝ} (hγ : 0 ≤ γ) :
    marchenkoPasturMeasure γ = TauCeti.Probability.marchenkoPastur ⟨γ, hγ⟩ := by
  simp [marchenkoPasturMeasure, hγ]

/-- On `ℝ≥0`, `marchenkoPasturMeasure` agrees with `TauCeti.Probability.marchenkoPastur`. -/
@[simp, grind =] theorem marchenkoPasturMeasure_coe_nnreal (y : ℝ≥0) :
    marchenkoPasturMeasure y = TauCeti.Probability.marchenkoPastur y := by
  rw [marchenkoPasturMeasure_eq_marchenkoPastur y.coe_nonneg]; rfl

/-- At `γ = 0`, `marchenkoPasturMeasure 0` is the Dirac point mass at `1`. -/
@[simp] theorem marchenkoPasturMeasure_zero : marchenkoPasturMeasure 0 = Measure.dirac 1 :=
  marchenkoPasturMeasure_eq_marchenkoPastur le_rfl ▸ TauCeti.Probability.marchenkoPastur_zero

/-- For `γ < 0`, `marchenkoPasturMeasure γ = 0`. -/
theorem marchenkoPasturMeasure_of_neg {γ : ℝ} (hγ : γ < 0) : marchenkoPasturMeasure γ = 0 := by
  simp [marchenkoPasturMeasure, hγ.not_ge]

/-- For `0 < γ`, `marchenkoPasturMeasure γ` decomposes into its zero atom and continuous bulk. -/
theorem marchenkoPasturMeasure_of_pos {γ : ℝ} (hγ : 0 < γ) :
    marchenkoPasturMeasure γ = ENNReal.ofReal (max 0 (1 - γ⁻¹)) • Measure.dirac 0 +
      volume.withDensity (fun x ↦ ENNReal.ofReal (marchenkoPasturDensity γ x)) := by
  let y : ℝ≥0 := ⟨γ, hγ.le⟩; have hy : 0 < y := hγ
  change marchenkoPasturMeasure y = _
  rw [marchenkoPasturMeasure_coe_nnreal, TauCeti.Probability.marchenkoPastur_eq_withDensity hy]
  congr 1
  · have heq : ((y : ℝ) - 1) / (y : ℝ) = 1 - γ⁻¹ := by
      change (γ - 1) / γ = _; rw [sub_div, div_self hγ.ne', one_div]
    simp [heq]
  · congr 1; funext x
    rw [marchenkoPasturDensity_eq_sqrt_div hγ, marchenkoPasturLowerEdge_def,
      marchenkoPasturUpperEdge_def, mul_comm (x - _)]; rfl

/-- Three-branch decomposition of `marchenkoPasturMeasure γ` for `γ < 0`, `γ = 0`, and `0 < γ`. -/
theorem marchenkoPasturMeasure_def (γ : ℝ) : marchenkoPasturMeasure γ =
    if γ < 0 then 0 else if γ = 0 then Measure.dirac 1
    else ENNReal.ofReal (max 0 (1 - γ⁻¹)) • Measure.dirac 0 +
      volume.withDensity (fun x ↦ ENNReal.ofReal (marchenkoPasturDensity γ x)) := by
  rcases lt_trichotomy γ 0 with h | rfl | h
  · simp [h, marchenkoPasturMeasure_of_neg h]
  · simp
  · simp [h.not_gt, h.ne', marchenkoPasturMeasure_of_pos h]

/-- Real Stieltjes transform `m_γ(z)` of the Marchenko–Pastur law above the upper edge `a_+(γ)`. -/
noncomputable def marchenkoPasturStieltjes (γ z : ℝ) : ℝ :=
  if γ = 0 then (1 - z)⁻¹ else -(z + γ - 1 -
    Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))) / (2 * γ * z)

/-- Piecewise closed-form definition of `marchenkoPasturStieltjes γ z`. -/
theorem marchenkoPasturStieltjes_def (γ z : ℝ) : marchenkoPasturStieltjes γ z =
    if γ = 0 then (1 - z)⁻¹ else -(z + γ - 1 -
      Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))) /
        (2 * γ * z) := (rfl)

/-- At `γ = 0`, `marchenkoPasturStieltjes 0 z = (1 - z)⁻¹`. -/
@[simp, grind =] theorem marchenkoPasturStieltjes_zero (z : ℝ) :
    marchenkoPasturStieltjes 0 z = (1 - z)⁻¹ := by simp [marchenkoPasturStieltjes_def]

/-- For `γ ≠ 0`, `marchenkoPasturStieltjes γ z` equals the radical quotient formula. -/
theorem marchenkoPasturStieltjes_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (z : ℝ) :
    marchenkoPasturStieltjes γ z = -(z + γ - 1 -
      Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))) /
        (2 * γ * z) := by
  rw [marchenkoPasturStieltjes_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hγ]

/-- The Marchenko–Pastur master potential `ψ_γ(z) = -z m_γ(z)`. -/
noncomputable def marchenkoPasturMasterFun (γ z : ℝ) : ℝ := -z * marchenkoPasturStieltjes γ z

/-- Definitional formula `ψ_γ(z) = -z m_γ(z)` for `marchenkoPasturMasterFun`. -/
theorem marchenkoPasturMasterFun_def (γ z : ℝ) :
    marchenkoPasturMasterFun γ z = -z * marchenkoPasturStieltjes γ z := (rfl)

/-- At `γ = 0`, `marchenkoPasturMasterFun 0 z = -z * (1 - z)⁻¹`. -/
@[simp, grind =] theorem marchenkoPasturMasterFun_zero (z : ℝ) :
    marchenkoPasturMasterFun 0 z = -z * (1 - z)⁻¹ := by
  rw [marchenkoPasturMasterFun_def, marchenkoPasturStieltjes_zero]

/-- For `γ ≠ 0` and `z ≠ 0`, `marchenkoPasturMasterFun γ z` cancels the factor `z`. -/
theorem marchenkoPasturMasterFun_of_ne_zero {γ z : ℝ} (hγ : γ ≠ 0) (hz : z ≠ 0) :
    marchenkoPasturMasterFun γ z = (z + γ - 1 -
      Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))) /
        (2 * γ) := by
  rw [marchenkoPasturMasterFun_def, marchenkoPasturStieltjes_of_ne_zero hγ]; field_simp

end Definitions

section PoissonSemicircle

private theorem add_mul_cos_pos {A B : ℝ} (hAB : |B| < A) (φ : ℝ) :
    0 < A + B * Real.cos φ := by
  obtain ⟨hBA, hAB'⟩ := abs_lt.mp hAB; obtain ⟨hc1, hc2⟩ := abs_le.mp (Real.abs_cos_le_one φ)
  rcases le_or_gt 0 B with hB | hB <;> nlinarith

/-- For `|B| < A`, `φ ↦ sin² φ / (A + B cos φ)` is interval-integrable on `[0, π]`. -/
theorem intervalIntegrable_sin_sq_div_add_mul_cos {A B : ℝ} (hAB : |B| < A) :
    IntervalIntegrable (fun φ ↦ Real.sin φ ^ 2 / (A + B * Real.cos φ)) volume 0 Real.pi :=
  (Continuous.div (by fun_prop) (by fun_prop) fun φ ↦
    (add_mul_cos_pos hAB φ).ne').intervalIntegrable 0 Real.pi

private theorem integral_sin_sq_div_sub_mul_cos {A c : ℝ} (hc : 0 < c) (hcA : c < A) :
    ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 2 / (A - c * Real.cos φ) =
      Real.pi * (A - Real.sqrt (A ^ 2 - c ^ 2)) / c ^ 2 := by
  let a := A - c; let b := A + c
  let f : ℝ → ℝ := fun φ ↦ A - c * Real.cos φ; let f' : ℝ → ℝ := fun φ ↦ c * Real.sin φ
  let g : ℝ → ℝ := fun x ↦ Real.sqrt ((x - a) * (b - x)) / x
  have ha : 0 < a := sub_pos.mpr hcA; have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hf_deriv : ∀ φ ∈ uIcc 0 Real.pi, HasDerivAt f (f' φ) φ := fun φ _ ↦
    (((Real.hasDerivAt_cos φ).const_mul c).const_sub A).congr_deriv (by dsimp only [f']; ring)
  have hg_cont : ContinuousOn g (f '' uIcc 0 Real.pi) := by
    dsimp only [g]; refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
    rintro _ ⟨φ, -, rfl⟩; dsimp only [f]; rw [sub_eq_add_neg, ← neg_mul]
    exact (add_mul_cos_pos (B := -c) (by rwa [abs_neg, abs_of_pos hc]) φ).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := Real.pi) hf_deriv (by dsimp only [f']; fun_prop) hg_cont
  dsimp only [g] at hsub
  rw [show f 0 = a by simp [f, a], show f Real.pi = b by simp [f, b],
    TauCeti.integral_sqrt_mul_sub_mul_sub_div ha.le hab] at hsub
  have hcongr : ∫ φ in (0 : ℝ)..Real.pi, (g ∘ f) φ * f' φ =
      c ^ 2 * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 2 / (A - c * Real.cos φ) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.pi_nonneg] at hφ
    have hsin : 0 ≤ c * Real.sin φ := mul_nonneg hc.le (Real.sin_nonneg_of_mem_Icc hφ)
    have hrad : (f φ - a) * (b - f φ) = (c * Real.sin φ) ^ 2 := by
      dsimp only [f, a, b]; linear_combination -c ^ 2 * Real.sin_sq_add_cos_sq φ
    dsimp only [Function.comp_apply, g, f, f']; rw [hrad, Real.sqrt_sq hsin]; ring
  rw [hcongr, show (a + b) / 2 = A by dsimp only [a, b]; ring,
    show a * b = A ^ 2 - c ^ 2 by dsimp only [a, b]; ring] at hsub
  rw [eq_div_iff (pow_ne_zero 2 hc.ne'), mul_comm]; exact hsub

/-- **Poisson–semicircle trigonometric integral** (rationalized form for `B ≠ 0`): for `|B| < A`
and `B ≠ 0`, `(2 / π) ∫₀^π sin² φ / (A + B cos φ) dφ = 2 (A - √(A² - B²)) / B²`. -/
theorem two_div_pi_mul_integral_sin_sq_div_add_mul_cos_eq_div_sq {A B : ℝ} (hAB : |B| < A)
    (hB : B ≠ 0) :
    (2 / Real.pi) * (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 2 / (A + B * Real.cos φ)) =
      2 * (A - Real.sqrt (A ^ 2 - B ^ 2)) / B ^ 2 := by
  have hint : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 2 / (A + B * Real.cos φ) =
      Real.pi * (A - Real.sqrt (A ^ 2 - B ^ 2)) / B ^ 2 := by
    rcases hB.lt_or_gt with hneg | hpos
    · have heq : (fun φ ↦ Real.sin φ ^ 2 / (A + B * Real.cos φ)) =
          fun φ ↦ Real.sin φ ^ 2 / (A - (-B) * Real.cos φ) := by ext φ; ring
      rw [heq, integral_sin_sq_div_sub_mul_cos (neg_pos.mpr hneg)
        (by rwa [abs_of_neg hneg] at hAB), neg_sq]
    · let h : ℝ → ℝ := fun ψ ↦ Real.sin ψ ^ 2 / (A - B * Real.cos ψ)
      have heq : (fun φ ↦ Real.sin φ ^ 2 / (A + B * Real.cos φ)) = fun φ ↦ h (Real.pi - φ) := by
        ext φ; dsimp only [h]; rw [Real.sin_pi_sub, Real.cos_pi_sub]; ring
      rw [heq, intervalIntegral.integral_comp_sub_left h Real.pi, sub_self, sub_zero]
      exact integral_sin_sq_div_sub_mul_cos hpos (by rwa [abs_of_pos hpos] at hAB)
  rw [hint]; field_simp [Real.pi_ne_zero]

/-- **Poisson–semicircle trigonometric integral**: for all `A, B : ℝ` with `|B| < A`,
`(2 / π) ∫₀^π sin² φ / (A + B cos φ) dφ = 2 / (A + √(A² - B²))`. -/
theorem two_div_pi_mul_integral_sin_sq_div_add_mul_cos {A B : ℝ} (hAB : |B| < A) :
    (2 / Real.pi) * (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 2 / (A + B * Real.cos φ)) =
      2 / (A + Real.sqrt (A ^ 2 - B ^ 2)) := by
  have hA : 0 < A := (abs_nonneg B).trans_lt hAB
  rcases eq_or_ne B 0 with rfl | hB
  · simp only [zero_mul, add_zero, div_eq_mul_inv, intervalIntegral.integral_mul_const,
      integral_sin_sq, Real.sin_zero, Real.sin_pi, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq hA.le]
    field_simp [Real.pi_ne_zero, hA.ne']; ring
  · rw [two_div_pi_mul_integral_sin_sq_div_add_mul_cos_eq_div_sq hAB hB]
    obtain ⟨h1, h2⟩ := abs_lt.mp hAB
    have hden := add_pos_of_pos_of_nonneg hA (Real.sqrt_nonneg (A ^ 2 - B ^ 2))
    rw [div_eq_div_iff (pow_ne_zero 2 hB) hden.ne']
    linear_combination -2 * Real.sq_sqrt (by nlinarith : 0 ≤ A ^ 2 - B ^ 2)

end PoissonSemicircle

section MomentsAndSupport

/-- For every `γ : ℝ`, `marchenkoPasturDensity γ` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_marchenkoPasturDensity (γ : ℝ) :
    Integrable (marchenkoPasturDensity γ) volume := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [funext (marchenkoPasturDensity_of_nonpos hγ)]; exact integrable_zero _ _ _
  · have ha := marchenkoPasturLowerEdge_nonneg γ
    have hab := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ
    have hint := (TauCeti.intervalIntegrable_sqrt_mul_sub_mul_sub_div ha
      (ha.trans hab)).const_mul (2 * Real.pi * γ)⁻¹
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hint
    have hsupp : Function.support (marchenkoPasturDensity γ) ⊆
        Ioo (marchenkoPasturLowerEdge γ) (marchenkoPasturUpperEdge γ) := fun x hx ↦ by
      by_contra hnot; exact hx (marchenkoPasturDensity_of_notMem_Ioo hnot)
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    exact hint.congr_fun (fun x _ ↦ by rw [marchenkoPasturDensity_eq_sqrt_div hγ]; ring)
      measurableSet_Ioo

/-- For `0 < γ`, the Lebesgue integral of `marchenkoPasturDensity γ` over `ℝ` is `min 1 γ⁻¹`. -/
theorem integral_marchenkoPasturDensity {γ : ℝ} (hγ : 0 < γ) :
    ∫ x, marchenkoPasturDensity γ x = min 1 γ⁻¹ := by
  let y : ℝ≥0 := ⟨γ, hγ.le⟩; have hy : 0 < y := hγ
  have hm := TauCeti.Probability.marchenkoPastur_compl_singleton_zero hy
  rw [← marchenkoPasturMeasure_coe_nnreal, show (y : ℝ) = γ from rfl,
    marchenkoPasturMeasure_of_pos hγ, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton 0).compl, indicator_of_notMem (by simp),
    smul_zero, zero_add, withDensity_apply _ (measurableSet_singleton 0).compl,
    Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff]),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_marchenkoPasturDensity γ)
      (ae_of_all _ (marchenkoPasturDensity_nonneg γ))] at hm
  have h1 := congrArg ENNReal.toReal hm
  rwa [ENNReal.toReal_ofReal (integral_nonneg (marchenkoPasturDensity_nonneg γ)),
    ENNReal.toReal_ofReal (le_min zero_le_one (inv_nonneg.mpr hγ.le))] at h1

/-- For `0 ≤ γ`, `marchenkoPasturMeasure γ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_marchenkoPasturMeasure {γ : ℝ} (hγ : 0 ≤ γ) :
    IsProbabilityMeasure (marchenkoPasturMeasure γ) :=
  marchenkoPasturMeasure_eq_marchenkoPastur hγ ▸
    TauCeti.Probability.isProbabilityMeasure_marchenkoPastur ⟨γ, hγ⟩

/-- Sharp characterization: `marchenkoPasturMeasure γ` is a probability measure iff `0 ≤ γ`. -/
theorem isProbabilityMeasure_marchenkoPasturMeasure_iff {γ : ℝ} :
    IsProbabilityMeasure (marchenkoPasturMeasure γ) ↔ 0 ≤ γ :=
  ⟨fun h ↦ by by_contra hlt; exact absurd (marchenkoPasturMeasure_of_neg (not_le.mp hlt)) h.ne_zero,
   isProbabilityMeasure_marchenkoPasturMeasure⟩

/-- For `0 < γ`, `marchenkoPasturMeasure γ {0} = ENNReal.ofReal (max 0 (1 - γ⁻¹))`. -/
theorem marchenkoPasturMeasure_singleton_zero {γ : ℝ} (hγ : 0 < γ) :
    marchenkoPasturMeasure γ {0} = ENNReal.ofReal (max 0 (1 - γ⁻¹)) := by
  let y : ℝ≥0 := ⟨γ, hγ.le⟩; change marchenkoPasturMeasure y {0} = _
  rw [marchenkoPasturMeasure_coe_nnreal, TauCeti.Probability.marchenkoPastur_singleton_zero]
  have heq : ((y : ℝ) - 1) / (y : ℝ) = 1 - γ⁻¹ := by
    change (γ - 1) / γ = _; rw [sub_div, div_self hγ.ne', one_div]
  simp [heq]

/-- For `0 < γ`, the real mass `(marchenkoPasturMeasure γ).real {0}` equals `max 0 (1 - γ⁻¹)`. -/
theorem marchenkoPasturMeasure_real_singleton_zero {γ : ℝ} (hγ : 0 < γ) :
    (marchenkoPasturMeasure γ).real {0} = max 0 (1 - γ⁻¹) := by
  rw [measureReal_def, marchenkoPasturMeasure_singleton_zero hγ,
    ENNReal.toReal_ofReal (le_max_left 0 _)]

/-- Sharp characterization: `marchenkoPasturMeasure γ {0} = 0` if and only if `γ ≤ 1`. -/
theorem marchenkoPasturMeasure_singleton_zero_eq_zero_iff {γ : ℝ} :
    marchenkoPasturMeasure γ {0} = 0 ↔ γ ≤ 1 := by
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · simp [marchenkoPasturMeasure_of_neg hneg, hneg.le.trans zero_le_one]
  · simp
  · rw [marchenkoPasturMeasure_singleton_zero hpos, ENNReal.ofReal_eq_zero]; simp [one_le_inv₀ hpos]

/-- For `γ ≤ 1` (in particular `0 ≤ γ ≤ 1`), `marchenkoPasturMeasure γ {0} = 0`. -/
theorem marchenkoPasturMeasure_singleton_zero_eq_zero {γ : ℝ} (hγ : γ ≤ 1) :
    marchenkoPasturMeasure γ {0} = 0 := marchenkoPasturMeasure_singleton_zero_eq_zero_iff.mpr hγ

/-- Sharp characterization: `0 < (marchenkoPasturMeasure γ).real {0}` if and only if `1 < γ`. -/
theorem marchenkoPasturMeasure_real_singleton_zero_pos_iff {γ : ℝ} :
    0 < (marchenkoPasturMeasure γ).real {0} ↔ 1 < γ := by
  rcases le_or_gt γ 1 with hle | hgt
  · simp [measureReal_def, marchenkoPasturMeasure_singleton_zero_eq_zero hle, not_lt.mpr hle]
  · rw [marchenkoPasturMeasure_real_singleton_zero (zero_lt_one.trans hgt)]
    exact ⟨fun _ ↦ hgt, fun _ ↦ lt_max_of_lt_right (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt))⟩

/-- For `1 < γ`, the zero-eigenvalue atom `(marchenkoPasturMeasure γ).real {0}` is positive. -/
theorem marchenkoPasturMeasure_real_singleton_zero_pos {γ : ℝ} (hγ : 1 < γ) :
    0 < (marchenkoPasturMeasure γ).real {0} :=
  marchenkoPasturMeasure_real_singleton_zero_pos_iff.mpr hγ

/-- Almost every point under `marchenkoPasturMeasure γ` belongs to `[0, a_+(γ)]`. -/
theorem ae_mem_Icc_marchenkoPasturMeasure (γ : ℝ) :
    ∀ᵐ x ∂marchenkoPasturMeasure γ, x ∈ Icc 0 (marchenkoPasturUpperEdge γ) := by
  rcases lt_or_ge γ 0 with hneg | hγ
  · simp [marchenkoPasturMeasure_of_neg hneg]
  · rw [marchenkoPasturMeasure_eq_marchenkoPastur hγ, marchenkoPasturUpperEdge_def]
    exact TauCeti.Probability.ae_mem_Icc_zero_marchenkoPastur ⟨γ, hγ⟩

/-- `marchenkoPasturMeasure γ` assigns zero mass to the complement of `[0, a_+(γ)]`. -/
theorem marchenkoPasturMeasure_compl_Icc_eq_zero (γ : ℝ) :
    marchenkoPasturMeasure γ (Icc 0 (marchenkoPasturUpperEdge γ))ᶜ = 0 :=
  ae_iff.mp (ae_mem_Icc_marchenkoPasturMeasure γ)

/-- The topological support of `marchenkoPasturMeasure γ` is contained in `[0, a_+(γ)]`. -/
theorem support_marchenkoPasturMeasure_subset (γ : ℝ) :
    (marchenkoPasturMeasure γ).support ⊆ Icc 0 (marchenkoPasturUpperEdge γ) := by
  rcases lt_or_ge γ 0 with hneg | hγ
  · simp [marchenkoPasturMeasure_of_neg hneg]
  · rw [marchenkoPasturMeasure_eq_marchenkoPastur hγ, marchenkoPasturUpperEdge_def]
    exact TauCeti.Probability.support_marchenkoPastur_subset_Icc ⟨γ, hγ⟩

private theorem integrable_pow_marchenkoPasturMeasure (γ : ℝ) (k : ℕ) :
    Integrable (fun x ↦ x ^ k) (marchenkoPasturMeasure γ) := by
  rcases lt_or_ge γ 0 with hneg | hγ
  · rw [marchenkoPasturMeasure_of_neg hneg]; exact integrable_zero_measure
  · exact marchenkoPasturMeasure_eq_marchenkoPastur hγ ▸
      TauCeti.Probability.integrable_pow_marchenkoPastur ⟨γ, hγ⟩ k

/-- The identity function is integrable under `marchenkoPasturMeasure γ`. -/
theorem integrable_id_marchenkoPasturMeasure (γ : ℝ) :
    Integrable (fun x ↦ x) (marchenkoPasturMeasure γ) := by
  simpa only [pow_one] using integrable_pow_marchenkoPasturMeasure γ 1

/-- For `0 ≤ γ`, the first moment of `marchenkoPasturMeasure γ` is `1`. -/
theorem integral_id_marchenkoPasturMeasure {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ x, x ∂marchenkoPasturMeasure γ = 1 :=
  marchenkoPasturMeasure_eq_marchenkoPastur hγ ▸
    TauCeti.Probability.integral_id_marchenkoPastur ⟨γ, hγ⟩

/-- The square function `x ↦ x ^ 2` is integrable under `marchenkoPasturMeasure γ`. -/
theorem integrable_sq_marchenkoPasturMeasure (γ : ℝ) :
    Integrable (fun x ↦ x ^ 2) (marchenkoPasturMeasure γ) :=
  integrable_pow_marchenkoPasturMeasure γ 2

/-- For `0 ≤ γ`, the second moment of `marchenkoPasturMeasure γ` is `1 + γ`. -/
theorem integral_sq_marchenkoPasturMeasure {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ x, x ^ 2 ∂marchenkoPasturMeasure γ = 1 + γ :=
  marchenkoPasturMeasure_eq_marchenkoPastur hγ ▸
    TauCeti.Probability.integral_sq_marchenkoPastur ⟨γ, hγ⟩

end MomentsAndSupport

section StieltjesAndMaster

private theorem notMem_support_marchenkoPasturMeasure_of_gt {γ z : ℝ}
    (hz : marchenkoPasturUpperEdge γ < z) : z ∉ (marchenkoPasturMeasure γ).support := fun hmem ↦
  by linarith [(support_marchenkoPasturMeasure_subset γ hmem).2]

/-- For `a_+(γ) < z`, `x ↦ (x - z)⁻¹` is integrable under `marchenkoPasturMeasure γ`. -/
theorem integrable_sub_inv_marchenkoPasturMeasure {γ z : ℝ} (hz : marchenkoPasturUpperEdge γ < z) :
    Integrable (fun x ↦ (x - z)⁻¹) (marchenkoPasturMeasure γ) := by
  rcases lt_or_ge γ 0 with hneg | hγ
  · rw [marchenkoPasturMeasure_of_neg hneg]; exact integrable_zero_measure
  · have := isProbabilityMeasure_marchenkoPasturMeasure hγ
    have hnot : (z : ℝ) ∉ (marchenkoPasturMeasure γ).support :=
      notMem_support_marchenkoPasturMeasure_of_gt hz
    exact (integrable_resolvent (by simpa using hnot)).congr
      (ae_of_all _ fun x ↦ by simp [resolvent, Ring.inverse_eq_inv'])

/-- For `a_+(γ) < z`, `x ↦ x / (z - x)` is integrable under `marchenkoPasturMeasure γ`. -/
theorem integrable_div_sub_marchenkoPasturMeasure {γ z : ℝ} (hz : marchenkoPasturUpperEdge γ < z) :
    Integrable (fun x ↦ x / (z - x)) (marchenkoPasturMeasure γ) := by
  rcases lt_or_ge γ 0 with hneg | hγ
  · rw [marchenkoPasturMeasure_of_neg hneg]; exact integrable_zero_measure
  · have := isProbabilityMeasure_marchenkoPasturMeasure hγ
    refine (((integrable_sub_inv_marchenkoPasturMeasure hz).const_mul (-z)).sub
      (integrable_const 1)).congr ?_
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx
    simp only [Pi.sub_apply]
    field_simp [sub_ne_zero.mpr (hx.2.trans_lt hz).ne', sub_ne_zero.mpr (hx.2.trans_lt hz).ne]; ring

private theorem neg_mul_resolventTransform_eq_one_add_integral {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) :
    -z * resolventTransform (marchenkoPasturMeasure γ) z =
      1 + ∫ x, x / (z - x) ∂marchenkoPasturMeasure γ := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ
  rw [resolventTransform_apply, ← integral_const_mul]
  have hae : (fun x ↦ -z * resolvent (R := ℝ) z x) =ᵐ[marchenkoPasturMeasure γ]
      fun x ↦ 1 + x / (z - x) := by
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx
    simp only [resolvent, Ring.inverse_eq_inv', Algebra.algebraMap_self, RingHom.id_apply]
    field_simp [sub_ne_zero.mpr (hx.2.trans_lt hz).ne', sub_ne_zero.mpr (hx.2.trans_lt hz).ne]; ring
  rw [integral_congr_ae hae, integral_add (integrable_const 1)
    (integrable_div_sub_marchenkoPasturMeasure hz), integral_const, probReal_univ, one_smul]

/-- **Real Stieltjes transform of `TauCeti.Probability.marchenkoPastur`**: for `y : ℝ≥0` and
`a_+(y) < z`, `resolventTransform (TauCeti.Probability.marchenkoPastur y) z = m_y(z)`. -/
theorem resolventTransform_marchenkoPastur_eq_stieltjes {y : ℝ≥0} {z : ℝ}
    (hz : marchenkoPasturUpperEdge y < z) :
    resolventTransform (TauCeti.Probability.marchenkoPastur y) z =
      marchenkoPasturStieltjes y z := by
  rcases eq_zero_or_pos y with rfl | hy
  · rw [TauCeti.Probability.marchenkoPastur_zero, resolventTransform_dirac, NNReal.coe_zero,
      marchenkoPasturStieltjes_zero]; simp [resolvent, Ring.inverse_eq_inv']
  · have hy' : (0 : ℝ) < y := hy; have hz_pos : 0 < z := (marchenkoPasturUpperEdge_pos y).trans hz
    have h2 : 2 * Real.sqrt y ≤ z - (1 + y) := by
      linarith [marchenkoPasturUpperEdge_eq_of_nonneg y.coe_nonneg]
    have hsemi : ∫ x, x / (z - x) ∂TauCeti.Probability.marchenkoPastur y =
        (z - (1 + y) - Real.sqrt ((z - (1 + y)) ^ 2 - 4 * y)) / (2 * y) := by
      have hsmul := TauCeti.Probability.integral_smul_marchenkoPastur y fun x : ℝ ↦ (z - x)⁻¹
      simp only [smul_eq_mul, ← div_eq_mul_inv] at hsmul
      have hmap : (TauCeti.Probability.semicircleReal (1 + y) y).map (fun x ↦ z + (-1) * x) =
          TauCeti.Probability.semicircleReal (z - (1 + y)) y := by
        rw [TauCeti.Probability.map_affine_semicircleReal]; congr 1 <;> [ring; simp]
      rw [hsmul, ← TauCeti.Probability.integral_inv_semicircleReal hy h2, ← hmap,
        integral_map (by fun_prop) measurable_inv.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ congrArg Inv.inv (by ring))
    have hres := neg_mul_resolventTransform_eq_one_add_integral y.coe_nonneg hz
    rw [marchenkoPasturMeasure_coe_nnreal] at hres
    have hrad : (z - (1 + (y : ℝ))) ^ 2 - 4 * y =
        (z - marchenkoPasturLowerEdge y) * (z - marchenkoPasturUpperEdge y) := by
      rw [sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge y.coe_nonneg]; ring
    apply mul_left_cancel₀ (neg_ne_zero.mpr hz_pos.ne')
    rw [hres, hsemi, hrad, marchenkoPasturStieltjes_of_ne_zero hy'.ne']; field_simp; ring

/-- For `0 ≤ γ` and `a_+(γ) < z`, `resolventTransform (marchenkoPasturMeasure γ) z = m_γ(z)`. -/
theorem resolventTransform_marchenkoPasturMeasure_eq {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) :
    resolventTransform (marchenkoPasturMeasure γ) z = marchenkoPasturStieltjes γ z :=
  marchenkoPasturMeasure_eq_marchenkoPastur hγ ▸
    resolventTransform_marchenkoPastur_eq_stieltjes (y := ⟨γ, hγ⟩) hz

/-- For `0 ≤ γ` and `a_+(γ) < z`, `∫ (x - z)⁻¹ d(marchenkoPasturMeasure γ)(x) = m_γ(z)`. -/
theorem integral_sub_inv_marchenkoPasturMeasure {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) :
    ∫ x, (x - z)⁻¹ ∂marchenkoPasturMeasure γ = marchenkoPasturStieltjes γ z := by
  rw [← resolventTransform_marchenkoPasturMeasure_eq hγ hz, resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [resolvent, Ring.inverse_eq_inv'])

/-- **Master potential integral representation**: for `0 ≤ γ` and `a_+(γ) < z`,
`marchenkoPasturMasterFun γ z = 1 + ∫ x / (z - x) d(marchenkoPasturMeasure γ)(x)`. -/
theorem marchenkoPasturMasterFun_eq_one_add_integral {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) :
    marchenkoPasturMasterFun γ z = 1 + ∫ x, x / (z - x) ∂marchenkoPasturMeasure γ := by
  rw [marchenkoPasturMasterFun_def, ← resolventTransform_marchenkoPasturMeasure_eq hγ hz,
    neg_mul_resolventTransform_eq_one_add_integral hγ hz]

/-- Radical recovery (`0 < γ`, `a_+(γ) ≤ z`): `2 γ z m_γ(z) + z + γ - 1 = √((z - a_-)(z - a_+))`. -/
theorem two_mul_mul_marchenkoPasturStieltjes_add {γ z : ℝ} (hγ : 0 < γ)
    (hz : marchenkoPasturUpperEdge γ ≤ z) : 2 * γ * z * marchenkoPasturStieltjes γ z + z + γ - 1 =
      Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ)) := by
  have hz_pos : 0 < z := (marchenkoPasturUpperEdge_pos γ).trans_le hz
  rw [marchenkoPasturStieltjes_of_ne_zero hγ.ne']; field_simp; ring

/-- **Quadratic self-consistency up to the bulk edge** (`0 < γ`, `a_+(γ) ≤ z`):
`γ z m_γ(z)² + (z + γ - 1) m_γ(z) + 1 = 0`. -/
theorem marchenkoPasturStieltjes_quad_eq_of_pos_of_ge {γ z : ℝ} (hγ : 0 < γ)
    (hz : marchenkoPasturUpperEdge γ ≤ z) :
    γ * z * (marchenkoPasturStieltjes γ z) ^ 2 +
      (z + γ - 1) * marchenkoPasturStieltjes γ z + 1 = 0 := by
  have hz_pos : 0 < z := (marchenkoPasturUpperEdge_pos γ).trans_le hz
  have hrad_nonneg : 0 ≤ (z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ) :=
    mul_nonneg (sub_nonneg.mpr ((marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ).trans hz))
      (sub_nonneg.mpr hz)
  have hsq := congrArg (· ^ 2) (two_mul_mul_marchenkoPasturStieltjes_add hγ hz)
  rw [Real.sq_sqrt hrad_nonneg,
    sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hγ.le] at hsq
  have hfac : 4 * γ * z * (γ * z * (marchenkoPasturStieltjes γ z) ^ 2 +
      (z + γ - 1) * marchenkoPasturStieltjes γ z + 1) = 0 := by linear_combination hsq
  exact (mul_eq_zero.mp hfac).resolve_left (by positivity)

/-- Quadratic identity (`0 ≤ γ`, `a_+(γ) < z`): `γ z m_γ(z)² + (z + γ - 1) m_γ(z) + 1 = 0`. -/
theorem marchenkoPasturStieltjes_quad_eq {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) : γ * z * (marchenkoPasturStieltjes γ z) ^ 2 +
      (z + γ - 1) * marchenkoPasturStieltjes γ z + 1 = 0 := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [marchenkoPasturStieltjes_zero]; rw [marchenkoPasturUpperEdge_zero] at hz
    field_simp [sub_ne_zero.mpr hz.ne]; ring
  · exact marchenkoPasturStieltjes_quad_eq_of_pos_of_ge hγ_pos hz.le

private theorem master_den_pos {γ z : ℝ} (hγ : 0 < γ) (hz : marchenkoPasturUpperEdge γ ≤ z) :
    0 < (z - 1 - γ) +
      Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ)) := by
  linarith [marchenkoPasturUpperEdge_eq_of_nonneg hγ.le, Real.sqrt_pos.mpr hγ,
    Real.sqrt_nonneg ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))]

/-- Rationalized monotone formula for `marchenkoPasturMasterFun γ z` (`0 < γ`, `a_+(γ) ≤ z`). -/
theorem marchenkoPasturMasterFun_eq_one_add_two_div {γ z : ℝ} (hγ : 0 < γ)
    (hz : marchenkoPasturUpperEdge γ ≤ z) : marchenkoPasturMasterFun γ z = 1 + 2 / ((z - 1 - γ) +
      Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))) := by
  have hz_pos : 0 < z := (marchenkoPasturUpperEdge_pos γ).trans_le hz
  have hrad_nonneg : 0 ≤ (z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ) :=
    mul_nonneg (sub_nonneg.mpr ((marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ).trans hz))
      (sub_nonneg.mpr hz)
  set R := Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))
  have hdiff_sq : (z - 1 - γ) ^ 2 - R ^ 2 = 4 * γ := by
    dsimp only [R]; rw [Real.sq_sqrt hrad_nonneg,
      sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hγ.le]; ring
  rw [marchenkoPasturMasterFun_of_ne_zero hγ.ne' hz_pos.ne']
  change (z + γ - 1 - R) / (2 * γ) = 1 + 2 / ((z - 1 - γ) + R)
  have hden : (z - 1 - γ) + R ≠ 0 := (master_den_pos hγ hz).ne'
  field_simp [hγ.ne', hden]; linear_combination hdiff_sq

/-- Above `a_+(γ)` (`0 ≤ γ`), `marchenkoPasturStieltjes γ z < 0`. -/
theorem marchenkoPasturStieltjes_neg {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) : marchenkoPasturStieltjes γ z < 0 := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [marchenkoPasturStieltjes_zero]; rw [marchenkoPasturUpperEdge_zero] at hz
    exact inv_lt_zero.mpr (by linarith)
  · have hz_pos : 0 < z := (marchenkoPasturUpperEdge_pos γ).trans hz
    have hψ := marchenkoPasturMasterFun_eq_one_add_two_div hγ_pos hz.le
    rw [marchenkoPasturMasterFun_def] at hψ
    nlinarith [div_pos two_pos (master_den_pos hγ_pos hz.le)]

/-- Above `a_+(γ)` (`0 ≤ γ`), `0 < 1 + γ * marchenkoPasturStieltjes γ z`. -/
theorem one_add_mul_marchenkoPasturStieltjes_pos {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) : 0 < 1 + γ * marchenkoPasturStieltjes γ z := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp
  · have hz_pos : 0 < z := (marchenkoPasturUpperEdge_pos γ).trans hz
    rw [show 1 + γ * marchenkoPasturStieltjes γ z = (z - γ + 1 +
        Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))) /
          (2 * z) by rw [marchenkoPasturStieltjes_of_ne_zero hγ_pos.ne']; field_simp; ring]
    exact div_pos (by linarith [marchenkoPasturUpperEdge_eq_of_nonneg hγ_pos.le,
      Real.sqrt_nonneg γ,
      Real.sqrt_nonneg ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))])
      (by positivity)

/-- **Integral derivative of `marchenkoPasturStieltjes`**: for `0 ≤ γ` and `a_+(γ) < z`,
`marchenkoPasturStieltjes γ` has derivative `∫ (x - z)⁻² d(marchenkoPasturMeasure γ)(x)` at `z`. -/
theorem hasDerivAt_marchenkoPasturStieltjes_integral {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) : HasDerivAt (marchenkoPasturStieltjes γ)
      (∫ x, (x - z)⁻¹ ^ 2 ∂marchenkoPasturMeasure γ) z := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ
  have hres := hasDerivAt_resolventTransform (A := ℝ) (μ := marchenkoPasturMeasure γ) z
    (by simpa using notMem_support_marchenkoPasturMeasure_of_gt hz)
  have hev : marchenkoPasturStieltjes γ =ᶠ[𝓝 z] resolventTransform (marchenkoPasturMeasure γ) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact (resolventTransform_marchenkoPasturMeasure_eq hγ hw).symm
  exact (hres.congr_of_eventuallyEq hev).congr_deriv
    (integral_congr_ae (ae_of_all _ fun x ↦ by simp [resolvent, Ring.inverse_eq_inv']))

/-- **Explicit derivative of `marchenkoPasturStieltjes`**: for `0 ≤ γ` and `a_+(γ) < z`,
`m_γ'(z) = -(m_γ(z) (1 + γ m_γ(z))) / √((z - a_-(γ))(z - a_+(γ)))`. -/
theorem hasDerivAt_marchenkoPasturStieltjes {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) : HasDerivAt (marchenkoPasturStieltjes γ)
      (-(marchenkoPasturStieltjes γ z * (1 + γ * marchenkoPasturStieltjes γ z)) /
        Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ))) z := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [marchenkoPasturUpperEdge_zero] at hz
    have hinv := (((hasDerivAt_id z).const_sub 1).inv (sub_ne_zero.mpr hz.ne)).congr_of_eventuallyEq
      (Eventually.of_forall marchenkoPasturStieltjes_zero)
    rw [marchenkoPasturStieltjes_zero, marchenkoPasturLowerEdge_zero,
      marchenkoPasturUpperEdge_zero, ← sq, Real.sqrt_sq (sub_pos.mpr hz).le]
    refine hinv.congr_deriv ?_
    simp only [id]; field_simp [sub_ne_zero.mpr hz.ne, sub_ne_zero.mpr hz.ne']; ring
  · have hd := hasDerivAt_marchenkoPasturStieltjes_integral hγ hz
    set d := ∫ x, (x - z)⁻¹ ^ 2 ∂marchenkoPasturMeasure γ
    have hrad_pos : 0 < (z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ) :=
      mul_pos (sub_pos.mpr ((marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ).trans_lt hz))
        (sub_pos.mpr hz)
    let F : ℝ → ℝ := fun w ↦ γ * w * (marchenkoPasturStieltjes γ w * marchenkoPasturStieltjes γ w) +
      (w + γ - 1) * marchenkoPasturStieltjes γ w + 1
    have hF0 : HasDerivAt F 0 z := (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      simpa [F, sq] using marchenkoPasturStieltjes_quad_eq hγ_pos.le hw
    have hFd : HasDerivAt F (marchenkoPasturStieltjes γ z * (1 + γ * marchenkoPasturStieltjes γ z) +
        (2 * γ * z * marchenkoPasturStieltjes γ z + z + γ - 1) * d) z :=
      ((((hasDerivAt_id z).const_mul γ).mul (hd.mul hd)).add
        ((((hasDerivAt_id z).add_const γ).sub_const 1).mul hd)).add_const 1 |>.congr_deriv
        (by simp only [id, Pi.mul_apply]; ring)
    have heq0 := hFd.unique hF0
    rw [two_mul_mul_marchenkoPasturStieltjes_add hγ_pos hz.le] at heq0
    have hd_eq : d = -(marchenkoPasturStieltjes γ z * (1 + γ * marchenkoPasturStieltjes γ z)) /
        Real.sqrt ((z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ)) := by
      rw [eq_div_iff (Real.sqrt_pos.mpr hrad_pos).ne']; linarith
    exact hd_eq ▸ hd

/-- For `0 ≤ γ` and `a_+(γ) < z`, `0 < deriv (marchenkoPasturStieltjes γ) z`. -/
theorem deriv_marchenkoPasturStieltjes_pos {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : marchenkoPasturUpperEdge γ < z) : 0 < deriv (marchenkoPasturStieltjes γ) z := by
  rw [(hasDerivAt_marchenkoPasturStieltjes hγ hz).deriv]
  have hab := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ
  exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (marchenkoPasturStieltjes_neg hγ hz)
    (one_add_mul_marchenkoPasturStieltjes_pos hγ hz)))
    (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (hab.trans_lt hz)) (sub_pos.mpr hz)))

/-- For `0 ≤ γ`, `marchenkoPasturStieltjes γ` is strictly increasing on `(a_+(γ), ∞)`. -/
theorem strictMonoOn_marchenkoPasturStieltjes {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictMonoOn (marchenkoPasturStieltjes γ) (Ioi (marchenkoPasturUpperEdge γ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun z hz ↦ (hasDerivAt_marchenkoPasturStieltjes hγ hz).continuousAt.continuousWithinAt)
    fun z hz ↦ ?_
  rw [interior_Ioi] at hz; exact deriv_marchenkoPasturStieltjes_pos hγ hz

/-- Critical BBP threshold value `ψ_γ(a_+(γ)) = 1 + (√γ)⁻¹` for `0 < γ`. -/
theorem marchenkoPasturMasterFun_upperEdge {γ : ℝ} (hγ : 0 < γ) :
    marchenkoPasturMasterFun γ (marchenkoPasturUpperEdge γ) = 1 + (Real.sqrt γ)⁻¹ := by
  rw [marchenkoPasturMasterFun_eq_one_add_two_div hγ le_rfl, sub_self, mul_zero, Real.sqrt_zero,
    add_zero, show marchenkoPasturUpperEdge γ - 1 - γ = 2 * Real.sqrt γ by
      linarith [marchenkoPasturUpperEdge_eq_of_nonneg hγ.le]]
  have := Real.sqrt_pos.mpr hγ; field_simp

/-- For `0 < γ`, `marchenkoPasturMasterFun γ` is strictly decreasing on `[a_+(γ), ∞)`. -/
theorem strictAntiOn_Ici_marchenkoPasturMasterFun {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (marchenkoPasturMasterFun γ) (Ici (marchenkoPasturUpperEdge γ)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [marchenkoPasturMasterFun_eq_one_add_two_div hγ hz₁,
    marchenkoPasturMasterFun_eq_one_add_two_div hγ hz₂]
  have hab := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ
  set R₁ := Real.sqrt ((z₁ - marchenkoPasturLowerEdge γ) * (z₁ - marchenkoPasturUpperEdge γ))
  set R₂ := Real.sqrt ((z₂ - marchenkoPasturLowerEdge γ) * (z₂ - marchenkoPasturUpperEdge γ))
  have hR_le : R₁ ≤ R₂ := Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith)
    (sub_nonneg.mpr hz₁) (sub_nonneg.mpr (hab.trans (hz₁.trans hlt.le))))
  linarith [div_lt_div_of_pos_left two_pos (master_den_pos hγ hz₁)
    (by linarith : (z₁ - 1 - γ) + R₁ < (z₂ - 1 - γ) + R₂)]

/-- For `0 ≤ γ`, `marchenkoPasturMasterFun γ` is strictly decreasing on `(a_+(γ), ∞)`. -/
theorem strictAntiOn_marchenkoPasturMasterFun {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictAntiOn (marchenkoPasturMasterFun γ) (Ioi (marchenkoPasturUpperEdge γ)) := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · intro z₁ hz₁ z₂ hz₂ hlt
    rw [marchenkoPasturUpperEdge_zero, mem_Ioi] at hz₁ hz₂
    have hrew {z : ℝ} (hz : 1 < z) : marchenkoPasturMasterFun 0 z = 1 + (z - 1)⁻¹ := by
      rw [marchenkoPasturMasterFun_zero]
      field_simp [sub_ne_zero.mpr hz.ne, sub_ne_zero.mpr hz.ne']; ring
    rw [hrew hz₁, hrew hz₂]
    linarith [inv_strictAnti₀ (sub_pos.mpr hz₁) (by linarith : z₁ - 1 < z₂ - 1)]
  · exact (strictAntiOn_Ici_marchenkoPasturMasterFun hγ_pos).mono Ioi_subset_Ici_self

private theorem sub_le_mul_marchenkoPasturMasterFun_sub_of_le {γ Λ z₁ z₂ : ℝ} (hγ : 0 ≤ γ)
    (hz₁ : z₁ ∈ Ioc (marchenkoPasturUpperEdge γ) Λ)
    (hz₂ : z₂ ∈ Ioc (marchenkoPasturUpperEdge γ) Λ) (hle : z₁ ≤ z₂) :
    z₂ - z₁ ≤ Λ ^ 2 * (marchenkoPasturMasterFun γ z₁ - marchenkoPasturMasterFun γ z₂) := by
  have hΛ_pos : 0 < Λ := (marchenkoPasturUpperEdge_pos γ).trans (hz₁.1.trans_le hz₁.2)
  rw [marchenkoPasturMasterFun_eq_one_add_integral hγ hz₁.1,
    marchenkoPasturMasterFun_eq_one_add_integral hγ hz₂.1, add_sub_add_left_eq_sub,
    ← integral_sub (integrable_div_sub_marchenkoPasturMeasure hz₁.1)
      (integrable_div_sub_marchenkoPasturMeasure hz₂.1)]
  have hmono : ∫ x, ((z₂ - z₁) / Λ ^ 2) * x ∂marchenkoPasturMeasure γ ≤
      ∫ x, (x / (z₁ - x) - x / (z₂ - x)) ∂marchenkoPasturMeasure γ := by
    refine integral_mono_ae
      ((integrable_id_marchenkoPasturMeasure γ).const_mul ((z₂ - z₁) / Λ ^ 2))
      ((integrable_div_sub_marchenkoPasturMeasure hz₁.1).sub
        (integrable_div_sub_marchenkoPasturMeasure hz₂.1)) ?_
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx
    have hzx₁ : 0 < z₁ - x := sub_pos.mpr (hx.2.trans_lt hz₁.1)
    have hzx₂ : 0 < z₂ - x := sub_pos.mpr (hx.2.trans_lt hz₂.1)
    have hprod_le : (z₁ - x) * (z₂ - x) ≤ Λ ^ 2 := (mul_le_mul (by linarith [hx.1, hz₁.2])
      (by linarith [hx.1, hz₂.2]) hzx₂.le hΛ_pos.le).trans_eq (sq Λ).symm
    rw [show x / (z₁ - x) - x / (z₂ - x) = ((z₂ - z₁) * x) / ((z₁ - x) * (z₂ - x)) by
      field_simp [hzx₁.ne', hzx₂.ne']; ring,
      show ((z₂ - z₁) / Λ ^ 2) * x = ((z₂ - z₁) * x) / Λ ^ 2 by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hle) hx.1)
      (mul_pos hzx₁ hzx₂) hprod_le
  rw [integral_const_mul, integral_id_marchenkoPasturMeasure hγ, mul_one] at hmono
  linarith [(div_le_iff₀ (sq_pos_of_pos hΛ_pos)).mp hmono]

/-- Lower slope bound (`0 ≤ γ`, `z₁, z₂ ∈ (a_+(γ), Λ]`): `|z₁ - z₂| ≤ Λ² |ψ_γ(z₁) - ψ_γ(z₂)|`. -/
theorem sub_le_mul_abs_marchenkoPasturMasterFun_sub {γ Λ z₁ z₂ : ℝ} (hγ : 0 ≤ γ)
    (hz₁ : z₁ ∈ Ioc (marchenkoPasturUpperEdge γ) Λ)
    (hz₂ : z₂ ∈ Ioc (marchenkoPasturUpperEdge γ) Λ) :
    |z₁ - z₂| ≤ Λ ^ 2 * |marchenkoPasturMasterFun γ z₁ - marchenkoPasturMasterFun γ z₂| := by
  rcases le_total z₁ z₂ with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (sub_le_mul_marchenkoPasturMasterFun_sub_of_le hγ hz₁ hz₂ hle).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg Λ))
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
    exact (sub_le_mul_marchenkoPasturMasterFun_sub_of_le hγ hz₂ hz₁ hle).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg Λ))

private theorem marchenkoPasturUpperEdge_lt_add_one_mul_one_add_div {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : Real.sqrt γ < θ) : marchenkoPasturUpperEdge γ < (θ + 1) * (1 + γ / θ) := by
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr hγ).trans hθ
  have hdiff : (θ + 1) * (1 + γ / θ) - marchenkoPasturUpperEdge γ = (θ - Real.sqrt γ) ^ 2 / θ := by
    rw [marchenkoPasturUpperEdge_eq_of_nonneg hγ.le, eq_div_iff hθ_pos.ne']
    linear_combination -Real.sq_sqrt hγ.le + (θ + 1) * div_mul_cancel₀ γ hθ_pos.ne'
  linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hθ)) hθ_pos]

private theorem marchenkoPasturMasterFun_add_one_mul_one_add_div {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : Real.sqrt γ < θ) : marchenkoPasturMasterFun γ ((θ + 1) * (1 + γ / θ)) = 1 + θ⁻¹ := by
  set z := (θ + 1) * (1 + γ / θ)
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr hγ).trans hθ
  have hz_pos : 0 < z := (marchenkoPasturUpperEdge_pos γ).trans
    (marchenkoPasturUpperEdge_lt_add_one_mul_one_add_div hγ hθ)
  have hrad_eq : (z - marchenkoPasturLowerEdge γ) * (z - marchenkoPasturUpperEdge γ) =
      ((θ ^ 2 - γ) / θ) ^ 2 := by
    rw [sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hγ.le]
    dsimp only [z]; field_simp; ring
  rw [marchenkoPasturMasterFun_of_ne_zero hγ.ne' hz_pos.ne', hrad_eq,
    Real.sqrt_sq (div_pos (sub_pos.mpr (Real.lt_sq_of_sqrt_lt hθ)) hθ_pos).le]
  dsimp only [z]; field_simp; ring

/-- **Exact range of `marchenkoPasturMasterFun` for `0 < γ`**:
`marchenkoPasturMasterFun γ '' Set.Ioi (marchenkoPasturUpperEdge γ) = Set.Ioo 1 (1 + (√γ)⁻¹)`. -/
theorem image_marchenkoPasturMasterFun_Ioi {γ : ℝ} (hγ : 0 < γ) :
    marchenkoPasturMasterFun γ '' Ioi (marchenkoPasturUpperEdge γ) =
      Ioo 1 (1 + (Real.sqrt γ)⁻¹) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, marchenkoPasturMasterFun_upperEdge hγ ▸
      strictAntiOn_Ici_marchenkoPasturMasterFun hγ le_rfl hz.le hz⟩
    rw [marchenkoPasturMasterFun_eq_one_add_two_div hγ hz.le]
    linarith [div_pos two_pos (master_den_pos hγ hz.le)]
  · rintro ⟨hw₁, hw₂⟩
    have hθ : Real.sqrt γ < (w - 1)⁻¹ :=
      (lt_inv_comm₀ (Real.sqrt_pos.mpr hγ) (sub_pos.mpr hw₁)).mpr (by linarith)
    refine ⟨((w - 1)⁻¹ + 1) * (1 + γ / (w - 1)⁻¹),
      marchenkoPasturUpperEdge_lt_add_one_mul_one_add_div hγ hθ, ?_⟩
    rw [marchenkoPasturMasterFun_add_one_mul_one_add_div hγ hθ, inv_inv]; ring

/-- **Exact range at `γ = 0`**: `marchenkoPasturMasterFun 0 '' Set.Ioi 1 = Set.Ioi 1`. -/
theorem image_marchenkoPasturMasterFun_zero_Ioi :
    marchenkoPasturMasterFun 0 '' Ioi 1 = Ioi 1 := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_Ioi] at hz ⊢; rw [marchenkoPasturMasterFun_zero, show -z * (1 - z)⁻¹ = 1 + (z - 1)⁻¹ by
      field_simp [sub_ne_zero.mpr hz.ne, sub_ne_zero.mpr hz.ne']; ring]
    linarith [inv_pos.mpr (sub_pos.mpr hz)]
  · intro hw; rw [mem_Ioi] at hw
    refine ⟨1 + (w - 1)⁻¹, by rw [mem_Ioi]; linarith [inv_pos.mpr (sub_pos.mpr hw)], ?_⟩
    rw [marchenkoPasturMasterFun_zero]; field_simp [(sub_pos.mpr hw).ne']; ring

end StieltjesAndMaster

section Witnesses

/-- Concrete positive witness (`γ = 1`): `marchenkoPasturMeasure 1` is a probability measure. -/
theorem isProbabilityMeasure_marchenkoPasturMeasure_one :
    IsProbabilityMeasure (marchenkoPasturMeasure 1) :=
  isProbabilityMeasure_marchenkoPasturMeasure zero_le_one

/-- Concrete positive witness (`γ = 2`): `marchenkoPasturMeasure 2` is a probability measure. -/
theorem isProbabilityMeasure_marchenkoPasturMeasure_two :
    IsProbabilityMeasure (marchenkoPasturMeasure 2) :=
  isProbabilityMeasure_marchenkoPasturMeasure zero_le_two

/-- Negative witness (`γ = -1`): `marchenkoPasturMeasure (-1)` is not a probability measure. -/
theorem not_isProbabilityMeasure_marchenkoPasturMeasure_neg_one :
    ¬ IsProbabilityMeasure (marchenkoPasturMeasure (-1)) := by
  rw [isProbabilityMeasure_marchenkoPasturMeasure_iff]; norm_num

/-- Supercritical positive atom witness (`γ = 2`): `0 < (marchenkoPasturMeasure 2).real {0}`. -/
theorem marchenkoPasturMeasure_real_singleton_zero_two_pos :
    0 < (marchenkoPasturMeasure 2).real {0} :=
  marchenkoPasturMeasure_real_singleton_zero_pos one_lt_two

/-- Subcritical zero-atom witness (`γ = 1 / 2`): `(marchenkoPasturMeasure (1 / 2)).real {0} = 0`. -/
theorem marchenkoPasturMeasure_real_singleton_zero_half :
    (marchenkoPasturMeasure (1 / 2)).real {0} = 0 ∧
      ¬ 0 < (marchenkoPasturMeasure (1 / 2)).real {0} :=
  ⟨by rw [marchenkoPasturMeasure_real_singleton_zero (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num,
   by rw [marchenkoPasturMeasure_real_singleton_zero_pos_iff]; norm_num⟩

end Witnesses

end ProbabilityTheory
