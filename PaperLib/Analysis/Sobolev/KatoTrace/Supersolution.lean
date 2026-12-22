module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Harmonic Supersolution and Beta Integrals for Kato's Trace Hardy Inequality

This module constructs the sharp harmonic supersolution on the upper half-space
`{x : WithLp 2 (ℝ × E) | 0 < x.fst}` used to prove Kato's trace Hardy inequality in dimension
`n = Module.finrank ℝ E + 1 ≥ 3`, evaluates the accompanying Beta integrals, and computes the exact
boundary logarithmic normal derivative.

## Main declarations

* `MeasureTheory.katoTraceConst`, `MeasureTheory.katoTraceConst_def`,
  `MeasureTheory.katoTraceConst_pos`, `MeasureTheory.katoTraceConst_four`: the sharp Kato trace
  Hardy constant `2 * Γ(n / 4) ^ 2 / Γ((n - 2) / 4) ^ 2`, positivity for `n ≥ 3`, and
  `katoTraceConst 4 = 2 / π`.
* `MeasureTheory.integral_Ioi_rpow_sub_one_div_one_add_rpow`,
  `MeasureTheory.integral_Ioi_rpow_sub_one_div_one_add_sq_rpow`,
  `MeasureTheory.integrableOn_Ioi_rpow_sub_one_div_one_add_sq_rpow`,
  `MeasureTheory.integral_Ioi_rpow_div_one_add_sq_rpow`,
  `MeasureTheory.integrableOn_Ioi_rpow_div_one_add_sq_rpow`: Beta-of-the-second-kind and radial
  Cauchy-type Beta integral evaluations and integrability on `(0, ∞)`.
* `MeasureTheory.katoSupersolution`, `MeasureTheory.katoSupersolution_def`: the harmonic
  supersolution `w(x) = ∫_{0}^∞ τ^{α - 1} ((x₁ + τ)² + ‖x'‖²)^{-α} dτ` (`α = (dim E - 1) / 2`)
  built by superposing shifted Newtonian kernels along the inward normal ray.
* `MeasureTheory.katoSupersolution_pos_of_fst_pos`,
  `MeasureTheory.katoSupersolution_pos_of_zero_fst`,
  `MeasureTheory.hasFDerivAt_katoSupersolution`, `MeasureTheory.fderiv_katoSupersolution_fst`,
  `MeasureTheory.contDiffOn_katoSupersolution`, `MeasureTheory.contDiffAt_katoSupersolution`,
  `MeasureTheory.laplacian_katoSupersolution`, `MeasureTheory.contDiffAt_katoSupersolution_add`,
  `MeasureTheory.laplacian_katoSupersolution_add`: positivity, `C²` regularity, exact Fréchet and
  normal derivatives, harmonicity `Δ w = 0` on `{x | 0 < x.fst}`, and shifted versions on
  `{x | -ε < x.fst}`.
* `MeasureTheory.katoSupersolution_zero_fst`, `MeasureTheory.tendsto_katoSupersolution_nhdsGT_zero`,
  `MeasureTheory.tendsto_neg_fderiv_katoSupersolution_fst_nhdsGT_zero`,
  `MeasureTheory.tendsto_neg_fderiv_katoSupersolution_div_nhdsGT_zero`,
  `MeasureTheory.neg_fderiv_katoSupersolution_div_nonneg`: exact boundary evaluation, normal limits
  as `ε → 0⁺`, convergence of `-∂₁w(ε, x') / w(ε, x') → katoTraceConst (dim E + 1) / ‖x'‖` for
  `x' ≠ 0`, and nonnegativity for all `ε > 0`.

## References

* Gian Paolo Leonardi, Giacomo Vianello, *Stability of axial free-boundary hyperplanes in
  circular cones*, arXiv:2502.21205 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter InnerProductSpace Laplacian Set TauCeti Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Kato trace Hardy constant -/

/-- The sharp constant `2 * Γ(n / 4) ^ 2 / Γ((n - 2) / 4) ^ 2` in Kato's trace Hardy inequality
on an `n`-dimensional half-space (`n ≥ 3`). -/
def katoTraceConst (n : ℕ) : ℝ :=
  2 * Real.Gamma ((n : ℝ) / 4) ^ 2 / Real.Gamma (((n : ℝ) - 2) / 4) ^ 2

/-- Unfolding formula for `MeasureTheory.katoTraceConst`. -/
theorem katoTraceConst_def (n : ℕ) :
    katoTraceConst n =
      2 * Real.Gamma ((n : ℝ) / 4) ^ 2 / Real.Gamma (((n : ℝ) - 2) / 4) ^ 2 := by
  rw [katoTraceConst]

/-- In dimension `n ≥ 3`, the Kato trace Hardy constant `katoTraceConst n` is strictly positive. -/
theorem katoTraceConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < katoTraceConst n := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < Real.Gamma ((n : ℝ) / 4) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (((n : ℝ) - 2) / 4) := Real.Gamma_pos_of_pos (by linarith)
  rw [katoTraceConst_def]
  positivity

/-- In total dimension `n = 4` (boundary dimension `3`), `katoTraceConst 4 = 2 / π`. -/
@[simp]
theorem katoTraceConst_four : katoTraceConst 4 = 2 / Real.pi := by
  rw [katoTraceConst_def]
  norm_num [Real.Gamma_one, Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]

/-! ### 2. Beta-of-the-second-kind integrals -/

/-- **Beta integral of the second kind** on `(0, ∞)`:
`∫ s in (0, ∞), s ^ (a - 1) / (1 + s) ^ (a + b) = Γ(a) Γ(b) / Γ(a + b)` for `a, b > 0`. -/
theorem integral_Ioi_rpow_sub_one_div_one_add_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ (a - 1) / (1 + s) ^ (a + b) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := integral_rpow_mul_one_add_rpow ha hb
  rw [ProbabilityTheory.beta] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith)]

/-- Radial Beta integral on `(0, ∞)` with exponent `α > 0`:
`∫ u in (0, ∞), u ^ (α - 1) / (1 + u ^ 2) ^ α = (1 / 2) * Γ(α / 2) ^ 2 / Γ(α)`. -/
theorem integral_Ioi_rpow_sub_one_div_one_add_sq_rpow {α : ℝ} (hα : 0 < α) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) / (1 + u ^ 2) ^ α =
      (1 / 2) * Real.Gamma (α / 2) ^ 2 / Real.Gamma α := by
  have h := integral_rpow_mul_one_add_sq_rpow (s := α) (r := 2 * α) hα (by linarith)
  have h1 : (2 * α - α) / 2 = α / 2 := by ring
  have h2 : -(2 * α) / 2 = -α := by ring
  rw [h1, h2, ProbabilityTheory.beta, add_halves α, ← sq] at h
  rw [show (1 / 2 : ℝ) * Real.Gamma (α / 2) ^ 2 / Real.Gamma α =
      Real.Gamma (α / 2) ^ 2 / Real.Gamma α / 2 by ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]

/-- Integrability of `u ↦ u ^ (α - 1) / (1 + u ^ 2) ^ α` on `(0, ∞)` for `α > 0`. -/
theorem integrableOn_Ioi_rpow_sub_one_div_one_add_sq_rpow {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / (1 + u ^ 2) ^ α) (Set.Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioi_rpow_sub_one_div_one_add_sq_rpow hα]
  have h1 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  have h2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

/-- Shifted radial Beta integral on `(0, ∞)` with exponent `α > 0`:
`∫ u in (0, ∞), u ^ α / (1 + u ^ 2) ^ (α + 1) = (1 / 2) * Γ((α + 1) / 2) ^ 2 / Γ(α + 1)`. -/
theorem integral_Ioi_rpow_div_one_add_sq_rpow {α : ℝ} (hα : 0 < α) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ α / (1 + u ^ 2) ^ (α + 1) =
      (1 / 2) * Real.Gamma ((α + 1) / 2) ^ 2 / Real.Gamma (α + 1) := by
  have h := integral_rpow_mul_one_add_sq_rpow (s := α + 1) (r := 2 * (α + 1))
    (by linarith) (by linarith)
  have h1 : (2 * (α + 1) - (α + 1)) / 2 = (α + 1) / 2 := by ring
  have h2 : -(2 * (α + 1)) / 2 = -(α + 1) := by ring
  rw [add_sub_cancel_right, h1, h2, ProbabilityTheory.beta, add_halves (α + 1), ← sq] at h
  rw [show (1 / 2 : ℝ) * Real.Gamma ((α + 1) / 2) ^ 2 / Real.Gamma (α + 1) =
      Real.Gamma ((α + 1) / 2) ^ 2 / Real.Gamma (α + 1) / 2 by ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]

/-- Integrability of `u ↦ u ^ α / (1 + u ^ 2) ^ (α + 1)` on `(0, ∞)` for `α > 0`. -/
theorem integrableOn_Ioi_rpow_div_one_add_sq_rpow {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ u ^ α / (1 + u ^ 2) ^ (α + 1)) (Set.Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioi_rpow_div_one_add_sq_rpow hα]
  have h1 : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma integral_Ioi_rpow_sub_one_mul_sq_add_sq_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∫ τ in Set.Ioi (0 : ℝ), τ ^ (α - 1) * (c ^ 2 + τ ^ 2) ^ (-α) =
      c ^ (-α) * ((1 / 2) * Real.Gamma (α / 2) ^ 2 / Real.Gamma α) := by
  have h := integral_comp_mul_left_Ioi
    (fun τ : ℝ ↦ τ ^ (α - 1) * (c ^ 2 + τ ^ 2) ^ (-α)) 0 hc
  rw [mul_zero, smul_eq_mul] at h
  have hscaled : ∫ u in Set.Ioi (0 : ℝ),
      c * ((c * u) ^ (α - 1) * (c ^ 2 + (c * u) ^ 2) ^ (-α)) =
      c ^ (-α) * ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) / (1 + u ^ 2) ^ α := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hc2 : c ^ 2 + (c * u) ^ 2 = c ^ 2 * (1 + u ^ 2) := by ring
    rw [Real.mul_rpow hc.le hu.le, hc2, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
    have hp1 : c * (c ^ (α - 1) * ((c ^ 2) ^ α)⁻¹) = c ^ (-α) := by
      calc c * (c ^ (α - 1) * ((c ^ 2) ^ α)⁻¹)
          = c ^ (1 : ℝ) * (c ^ (α - 1) * c ^ (-(2 * α))) := by
              rw [Real.rpow_one, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
                ← Real.rpow_neg (by positivity)]
              simp
        _ = c ^ (-α) := by
              rw [← Real.rpow_add hc, ← Real.rpow_add hc]
              congr 1
              ring
    calc c * (c ^ (α - 1) * u ^ (α - 1) * (((c ^ 2) ^ α)⁻¹ * ((1 + u ^ 2) ^ α)⁻¹))
        = (c * (c ^ (α - 1) * ((c ^ 2) ^ α)⁻¹)) *
            (u ^ (α - 1) * ((1 + u ^ 2) ^ α)⁻¹) := by ring
      _ = c ^ (-α) * (u ^ (α - 1) * ((1 + u ^ 2) ^ α)⁻¹) := by rw [hp1]
  rw [integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hscaled
  rw [hscaled, integral_Ioi_rpow_sub_one_div_one_add_sq_rpow hα]

private lemma integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow {α c : ℝ} (hα : 0 < α)
    (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (α - 1) * (c ^ 2 + τ ^ 2) ^ (-α)) (Set.Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hc]
  have h1 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  have h2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

private lemma integral_Ioi_rpow_mul_sq_add_sq_rpow_succ {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∫ τ in Set.Ioi (0 : ℝ), τ ^ α * (c ^ 2 + τ ^ 2) ^ (-(α + 1)) =
      c ^ (-(α + 1)) * ((1 / 2) * Real.Gamma ((α + 1) / 2) ^ 2 / Real.Gamma (α + 1)) := by
  have h := integral_comp_mul_left_Ioi
    (fun τ : ℝ ↦ τ ^ α * (c ^ 2 + τ ^ 2) ^ (-(α + 1))) 0 hc
  rw [mul_zero, smul_eq_mul] at h
  have hscaled : ∫ u in Set.Ioi (0 : ℝ),
      c * ((c * u) ^ α * (c ^ 2 + (c * u) ^ 2) ^ (-(α + 1))) =
      c ^ (-(α + 1)) * ∫ u in Set.Ioi (0 : ℝ), u ^ α / (1 + u ^ 2) ^ (α + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hc2 : c ^ 2 + (c * u) ^ 2 = c ^ 2 * (1 + u ^ 2) := by ring
    rw [Real.mul_rpow hc.le hu.le, hc2, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
    have hp1 : c * (c ^ α * ((c ^ 2) ^ (α + 1))⁻¹) = c ^ (-(α + 1)) := by
      calc c * (c ^ α * ((c ^ 2) ^ (α + 1))⁻¹)
          = c ^ (1 : ℝ) * (c ^ α * c ^ (-(2 * (α + 1)))) := by
              rw [Real.rpow_one, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
                ← Real.rpow_neg (by positivity)]
              simp
        _ = c ^ (-(α + 1)) := by
              rw [← Real.rpow_add hc, ← Real.rpow_add hc]
              congr 1
              ring
    calc c * (c ^ α * u ^ α * (((c ^ 2) ^ (α + 1))⁻¹ * ((1 + u ^ 2) ^ (α + 1))⁻¹))
        = (c * (c ^ α * ((c ^ 2) ^ (α + 1))⁻¹)) *
            (u ^ α * ((1 + u ^ 2) ^ (α + 1))⁻¹) := by ring
      _ = c ^ (-(α + 1)) * (u ^ α * ((1 + u ^ 2) ^ (α + 1))⁻¹) := by rw [hp1]
  rw [integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hscaled
  rw [hscaled, integral_Ioi_rpow_div_one_add_sq_rpow hα]

private lemma integrableOn_Ioi_rpow_mul_sq_add_sq_rpow_succ {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ α * (c ^ 2 + τ ^ 2) ^ (-(α + 1))) (Set.Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioi_rpow_mul_sq_add_sq_rpow_succ hα hc]
  have h1 : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-! ### 3. The harmonic supersolution and positivity -/

section Supersolution

/-- Harmonic supersolution on the half-space `WithLp 2 (ℝ × E)` built by integrating the
Newtonian kernel `‖x - (-τ, 0)‖ ^ (2 - (dim E + 1))` against `τ ^ ((dim E - 1) / 2 - 1)` over
`τ ∈ (0, ∞)`. -/
def katoSupersolution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : WithLp 2 (ℝ × E)) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ),
    τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) *
      ((x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2))

/-- Unfolding formula for `MeasureTheory.katoSupersolution`. -/
theorem katoSupersolution_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : WithLp 2 (ℝ × E)) :
    katoSupersolution E x =
      ∫ τ in Set.Ioi (0 : ℝ),
        τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) *
          ((x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  rw [katoSupersolution]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma alpha_pos (hm : 2 ≤ Module.finrank ℝ E) :
    0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hm
  linarith

omit [InnerProductSpace ℝ E] in
private lemma kernel_norm_sq_eq (x : WithLp 2 (ℝ × E)) (τ : ℝ) :
    ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ ^ 2 = (x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [sub_neg_eq_add]

private lemma kernel_norm_rpow_eq (x : WithLp 2 (ℝ × E)) (τ : ℝ) :
    ((x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) =
      ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ ^ (-((Module.finrank ℝ E : ℝ) - 1)) := by
  have hsq : ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ ^ 2 = (x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2 :=
    kernel_norm_sq_eq x τ
  rw [← hsq, ← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

omit [InnerProductSpace ℝ E] in
private lemma kernel_pos_of_fst_pos {c : ℝ} (hc : 0 < c) {x : WithLp 2 (ℝ × E)}
    (hx : c < x.fst) {τ : ℝ} (hτ : 0 < τ) :
    0 < (x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2 ∧
      c ^ 2 + τ ^ 2 ≤ (x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2 := by
  have h0 : 0 < x.fst + τ := by linarith
  have h2 : c ^ 2 + τ ^ 2 ≤ (c + τ) ^ 2 := by nlinarith
  have h3 : (c + τ) ^ 2 ≤ (x.fst + τ) ^ 2 := by
    have : c + τ ≤ x.fst + τ := by linarith
    exact pow_le_pow_left₀ (by linarith) this 2
  have h4 : (x.fst + τ) ^ 2 ≤ (x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨by positivity, h2.trans (h3.trans h4)⟩

omit [InnerProductSpace ℝ E] in
private lemma norm_sub_pole_ge_of_fst_gt {c : ℝ} (hc : 0 < c) {x : WithLp 2 (ℝ × E)}
    (hx : c < x.fst) {τ : ℝ} (hτ : 0 < τ) :
    √(c ^ 2 + τ ^ 2) ≤ ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ ∧
      c ≤ ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ ∧
      x - WithLp.toLp 2 (-τ, (0 : E)) ≠ 0 := by
  have hkp := (kernel_pos_of_fst_pos hc hx hτ).2
  rw [← kernel_norm_sq_eq] at hkp
  have hsqrt : √(c ^ 2 + τ ^ 2) ≤ ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hkp
  have hc_le : c ≤ ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ :=
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg τ))).trans hsqrt
  have hne : x - WithLp.toLp 2 (-τ, (0 : E)) ≠ 0 :=
    norm_pos_iff.mp (hc.trans_le hc_le)
  exact ⟨hsqrt, hc_le, hne⟩

private lemma integrableOn_katoKernel_of_fst_pos (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    IntegrableOn (fun τ : ℝ ↦
      τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) *
        ((x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)))
      (Set.Ioi 0) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  have hc : 0 < x.fst / 2 := half_pos hx
  refine (integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hc).mono' ?_ ?_
  · refine (ContinuousOn.mul ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · intro τ (hτ : 0 < τ)
      exact (Real.continuousAt_rpow_const τ (α - 1) (Or.inl hτ.ne')).continuousWithinAt
    · intro τ (hτ : 0 < τ)
      have h0 : 0 < x.fst + τ := by linarith
      have hpos : (x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2 ≠ 0 := by positivity
      have hc_base : ContinuousAt (fun s : ℝ ↦ (x.fst + s) ^ 2 + ‖x.snd‖ ^ 2) τ :=
        ((continuousAt_const.add continuousAt_id).pow 2).add continuousAt_const
      exact (hc_base.rpow_const (Or.inl hpos)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hkp := kernel_pos_of_fst_pos hc (by linarith : x.fst / 2 < x.fst) hτ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg hkp.1.le _))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ.le _)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hkp.2 (by linarith)

/-- For `2 ≤ dim E`, the supersolution `katoSupersolution E x` is strictly positive on the open
half-space `{x | 0 < x.fst}`. -/
theorem katoSupersolution_pos_of_fst_pos (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    0 < katoSupersolution E x := by
  rw [katoSupersolution_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsup : (Function.support fun τ : ℝ ↦
        τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) *
          ((x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2))) ∩
        Set.Ioi 0 = Set.Ioi 0 := by
      rw [inter_eq_right]
      intro τ (hτ : 0 < τ)
      rw [Function.mem_support]
      have h0 : 0 < x.fst + τ := by linarith
      have hkp : 0 < (x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2 := by positivity
      exact mul_ne_zero (Real.rpow_pos_of_pos hτ _).ne' (Real.rpow_pos_of_pos hkp _).ne'
    rw [hsup, Real.volume_Ioi, ← ENNReal.ofReal_zero]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have h0 : 0 < x.fst + τ := by linarith
    have hkp : 0 < (x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2 := by positivity
    exact mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg hkp.le _)
  · exact integrableOn_katoKernel_of_fst_pos hm hx

/-- At boundary points `(0, x')` with `x' ≠ 0`, `katoSupersolution E (0, x')` is strictly
positive. -/
theorem katoSupersolution_pos_of_zero_fst (hm : 2 ≤ Module.finrank ℝ E)
    {x' : E} (hx' : x' ≠ 0) :
    0 < katoSupersolution E (WithLp.toLp 2 (0, x')) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  have hr : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  rw [katoSupersolution_def]
  have heq : EqOn (fun τ : ℝ ↦
      τ ^ (α - 1) * (((WithLp.toLp 2 ((0 : ℝ), x')).fst + τ) ^ 2 +
        ‖(WithLp.toLp 2 ((0 : ℝ), x')).snd‖ ^ 2) ^ (-α))
      (fun τ : ℝ ↦ τ ^ (α - 1) * (‖x'‖ ^ 2 + τ ^ 2) ^ (-α)) (Set.Ioi 0) := by
    intro τ _
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_add, add_comm (τ ^ 2)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hr]
  have h1 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  have h2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

end Supersolution

/-! ### 4. `C²` regularity, derivatives, and harmonicity on the half-space -/

section Regularity

private noncomputable def kernelF (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : WithLp 2 (ℝ × E)) (τ : ℝ) : ℝ :=
  τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) *
    ((x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2))

private noncomputable def kernelGrad (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  let q := -((Module.finrank ℝ E : ℝ) - 1)
  (q * ‖z‖ ^ (q - 2)) • innerSL ℝ z

private noncomputable def kernelHess (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  let q := -((Module.finrank ℝ E : ℝ) - 1)
  let L : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ := innerSL ℝ
  ((q * (q - 2) * ‖z‖ ^ (q - 4)) • innerSL ℝ z).smulRight (innerSL ℝ z) +
    (q * ‖z‖ ^ (q - 2)) • L

private noncomputable def kernelF' (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : WithLp 2 (ℝ × E)) (τ : ℝ) : WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) •
    kernelGrad E (x - WithLp.toLp 2 (-τ, (0 : E)))

private noncomputable def kernelF'' (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : WithLp 2 (ℝ × E)) (τ : ℝ) :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) •
    kernelHess E (x - WithLp.toLp 2 (-τ, (0 : E)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_kernelGrad {z : WithLp 2 (ℝ × E)} (hz : z ≠ 0) :
    HasFDerivAt (kernelGrad E) (kernelHess E z) z := by
  set q := -((Module.finrank ℝ E : ℝ) - 1)
  have hc : HasFDerivAt (fun y : WithLp 2 (ℝ × E) ↦ q * ‖y‖ ^ (q - 2))
      ((q * (q - 2) * ‖z‖ ^ (q - 4)) • innerSL ℝ z) z := by
    refine ((hasFDerivAt_norm_rpow_of_ne (q - 2) hz).const_mul q).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring_nf
  have hi : HasFDerivAt (innerSL ℝ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] ℝ)
      (innerSL ℝ : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ) z :=
    (innerSL ℝ).hasFDerivAt
  refine (hc.smul hi).congr_fderiv ?_
  ext v w
  have hinner : (innerSL ℝ : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ) v w = ⟪v, w⟫_ℝ :=
    innerSL_apply_apply (𝕜 := ℝ) v w
  simp only [kernelHess, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, smul_eq_mul, hinner]
  dsimp only [q]
  ring_nf

private lemma hasFDerivAt_kernelF {x : WithLp 2 (ℝ × E)} {τ : ℝ}
    (hz : x - WithLp.toLp 2 (-τ, (0 : E)) ≠ 0) :
    HasFDerivAt (fun y ↦ kernelF E y τ) (kernelF' E x τ) x := by
  set pτ := WithLp.toLp 2 (-τ, (0 : E))
  set q := -((Module.finrank ℝ E : ℝ) - 1)
  have hsub : HasFDerivAt (fun y : WithLp 2 (ℝ × E) ↦ y - pτ)
      (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E))) x :=
    (hasFDerivAt_id x).sub_const pτ
  have h1 : HasFDerivAt (fun y : WithLp 2 (ℝ × E) ↦ ‖y - pτ‖ ^ q) (kernelGrad E (x - pτ)) x := by
    refine ((hasFDerivAt_norm_rpow_of_ne q hz).comp x hsub).congr_fderiv ?_
    ext v
    simp only [kernelGrad, ContinuousLinearMap.comp_id, smul_apply, coe_innerSL_apply, smul_eq_mul]
    dsimp only [q]
  have heq : (fun y : WithLp 2 (ℝ × E) ↦ kernelF E y τ) =
      fun y ↦ τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) * ‖y - pτ‖ ^ q := by
    ext y
    exact congrArg (τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) * ·) (kernel_norm_rpow_eq y τ)
  rw [heq]
  exact h1.const_mul _

private lemma hasFDerivAt_kernelF' {x : WithLp 2 (ℝ × E)} {τ : ℝ}
    (hz : x - WithLp.toLp 2 (-τ, (0 : E)) ≠ 0) :
    HasFDerivAt (fun y ↦ kernelF' E y τ) (kernelF'' E x τ) x := by
  set pτ := WithLp.toLp 2 (-τ, (0 : E))
  have hsub : HasFDerivAt (fun y : WithLp 2 (ℝ × E) ↦ y - pτ)
      (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E))) x :=
    (hasFDerivAt_id x).sub_const pτ
  have h1 : HasFDerivAt (fun y : WithLp 2 (ℝ × E) ↦ kernelGrad E (y - pτ))
      (kernelHess E (x - pτ)) x := by
    refine ((hasFDerivAt_kernelGrad hz).comp x hsub).congr_fderiv ?_
    ext v w
    simp
  exact h1.const_smul (τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1))

private lemma fderiv_kernelF_eq {x : WithLp 2 (ℝ × E)} {τ : ℝ}
    (hz : x - WithLp.toLp 2 (-τ, (0 : E)) ≠ 0) :
    fderiv ℝ (fun y ↦ kernelF E y τ) x = kernelF' E x τ :=
  (hasFDerivAt_kernelF hz).fderiv

private lemma fderiv_fderiv_kernelF_eq {x : WithLp 2 (ℝ × E)} {τ : ℝ}
    (hτ : 0 < τ) (hx : 0 < x.fst) :
    fderiv ℝ (fderiv ℝ (fun y ↦ kernelF E y τ)) x = kernelF'' E x τ := by
  set pτ := WithLp.toLp 2 (-τ, (0 : E))
  have hne : x - pτ ≠ 0 := (norm_sub_pole_ge_of_fst_gt (half_pos hx) (by linarith) hτ).2.2
  have hopen : IsOpen {y : WithLp 2 (ℝ × E) | x.fst / 2 < y.fst} :=
    isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ E).fst
  have hev : fderiv ℝ (fun y ↦ kernelF E y τ) =ᶠ[𝓝 x] fun y ↦ kernelF' E y τ := by
    filter_upwards [hopen.mem_nhds (by linarith : x.fst / 2 < x.fst)] with y hy
    exact fderiv_kernelF_eq (norm_sub_pole_ge_of_fst_gt (half_pos hx) hy hτ).2.2
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_kernelF' hne).fderiv

private lemma norm_kernelF'_le (hm : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 < c)
    {x : WithLp 2 (ℝ × E)} (hx : c < x.fst) {τ : ℝ} (hτ : 0 < τ) :
    ‖kernelF' E x τ‖ ≤
      abs ((Module.finrank ℝ E : ℝ) - 1) * c⁻¹ *
        (τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) * (c ^ 2 + τ ^ 2) ^
          (-(((Module.finrank ℝ E : ℝ) - 1) / 2))) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  set q := -((Module.finrank ℝ E : ℝ) - 1)
  set z := x - WithLp.toLp 2 (-τ, (0 : E))
  have hα : 0 < α := alpha_pos hm
  obtain ⟨_, hc_le, hz⟩ := norm_sub_pole_ge_of_fst_gt hc hx hτ
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz_eq : ‖kernelGrad E z‖ = abs q * ‖z‖ ^ (q - 1) := by
    rw [kernelGrad, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hzn _), mul_assoc, ← Real.rpow_add_one hzn.ne']
    dsimp only [q]
    ring_nf
  have hpow1 : ‖z‖ ^ (q - 1) ≤ c⁻¹ * (c ^ 2 + τ ^ 2) ^ (-α) := by
    have hinv : ‖z‖ ^ (-1 : ℝ) ≤ c⁻¹ := by
      rw [Real.rpow_neg_one]
      exact inv_anti₀ hc hc_le
    have hq : ‖z‖ ^ q ≤ (c ^ 2 + τ ^ 2) ^ (-α) := by
      have hsq := (kernel_pos_of_fst_pos hc hx hτ).2
      rw [← kernel_norm_sq_eq] at hsq
      calc ‖z‖ ^ q = (‖z‖ ^ 2) ^ (-α) := by
            rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hzn.le]
            congr 1; push_cast; dsimp [q, α]; ring
        _ ≤ (c ^ 2 + τ ^ 2) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
    calc ‖z‖ ^ (q - 1) = ‖z‖ ^ (-1 : ℝ) * ‖z‖ ^ q := by
          rw [← Real.rpow_add hzn]; ring_nf
      _ ≤ c⁻¹ * (c ^ 2 + τ ^ 2) ^ (-α) :=
          mul_le_mul hinv hq (Real.rpow_nonneg hzn.le _) (inv_nonneg.2 hc.le)
  rw [kernelF', norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _), hz_eq]
  have habs : abs q = abs ((Module.finrank ℝ E : ℝ) - 1) := abs_neg _
  rw [habs]
  calc τ ^ (α - 1) * (abs ((Module.finrank ℝ E : ℝ) - 1) * ‖z‖ ^ (q - 1))
      ≤ τ ^ (α - 1) * (abs ((Module.finrank ℝ E : ℝ) - 1) * (c⁻¹ * (c ^ 2 + τ ^ 2) ^ (-α))) := by
        gcongr
    _ = abs ((Module.finrank ℝ E : ℝ) - 1) * c⁻¹ * (τ ^ (α - 1) * (c ^ 2 + τ ^ 2) ^ (-α)) := by
        ring

private lemma norm_kernelF''_le (hm : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 < c)
    {x : WithLp 2 (ℝ × E)} (hx : c < x.fst) {τ : ℝ} (hτ : 0 < τ) :
    ‖kernelF'' E x τ‖ ≤
      abs ((Module.finrank ℝ E : ℝ) - 1) * (abs (-((Module.finrank ℝ E : ℝ) - 1) - 2) + 1) *
        (c ^ 2)⁻¹ * (τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) * (c ^ 2 + τ ^ 2) ^
          (-(((Module.finrank ℝ E : ℝ) - 1) / 2))) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  set q := -((Module.finrank ℝ E : ℝ) - 1)
  set z := x - WithLp.toLp 2 (-τ, (0 : E))
  have hα : 0 < α := alpha_pos hm
  obtain ⟨_, hc_le, hz⟩ := norm_sub_pole_ge_of_fst_gt hc hx hτ
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hhess : kernelHess E z = fderiv ℝ (fderiv ℝ fun y : WithLp 2 (ℝ × E) ↦ ‖y‖ ^ q) z := by
    have hev : fderiv ℝ (fun y : WithLp 2 (ℝ × E) ↦ ‖y‖ ^ q) =ᶠ[𝓝 z] kernelGrad E := by
      filter_upwards [eventually_ne_nhds hz] with y hy
      exact (hasFDerivAt_norm_rpow_of_ne q hy).fderiv
    rw [hev.fderiv_eq, (hasFDerivAt_kernelGrad hz).fderiv]
  have hnorm_eq :
      ‖kernelHess E z‖ = ‖iteratedFDeriv ℝ 2 (fun y : WithLp 2 (ℝ × E) ↦ ‖y‖ ^ q) z‖ := by
    rw [hhess, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hbound := (norm_iteratedFDeriv_two_norm_rpow_le q hz).trans_eq' hnorm_eq.symm
  have hpow2 : ‖z‖ ^ (q - 2) ≤ (c ^ 2)⁻¹ * (c ^ 2 + τ ^ 2) ^ (-α) := by
    have hinv2 : ‖z‖ ^ (-2 : ℝ) ≤ (c ^ 2)⁻¹ := by
      have hsq : c ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hzn.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) hsq
    have hq : ‖z‖ ^ q ≤ (c ^ 2 + τ ^ 2) ^ (-α) := by
      have hsq := (kernel_pos_of_fst_pos hc hx hτ).2
      rw [← kernel_norm_sq_eq] at hsq
      calc ‖z‖ ^ q = (‖z‖ ^ 2) ^ (-α) := by
            rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hzn.le]
            congr 1; push_cast; dsimp [q, α]; ring
        _ ≤ (c ^ 2 + τ ^ 2) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
    calc ‖z‖ ^ (q - 2) = ‖z‖ ^ (-2 : ℝ) * ‖z‖ ^ q := by
          rw [← Real.rpow_add hzn]; ring_nf
      _ ≤ (c ^ 2)⁻¹ * (c ^ 2 + τ ^ 2) ^ (-α) :=
          mul_le_mul hinv2 hq (Real.rpow_nonneg hzn.le _) (by positivity)
  rw [kernelF'', norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
  have habs : abs q = abs ((Module.finrank ℝ E : ℝ) - 1) := abs_neg _
  have hstep : ‖kernelHess E z‖ ≤
      abs ((Module.finrank ℝ E : ℝ) - 1) * (abs (q - 2) + 1) * (c ^ 2)⁻¹ *
        (c ^ 2 + τ ^ 2) ^ (-α) := by
    calc ‖kernelHess E z‖
        ≤ abs q * (abs (q - 2) + 1) * ‖z‖ ^ (q - 2) := hbound
      _ ≤ abs q * (abs (q - 2) + 1) * ((c ^ 2)⁻¹ * (c ^ 2 + τ ^ 2) ^ (-α)) := by gcongr
      _ = abs ((Module.finrank ℝ E : ℝ) - 1) * (abs (q - 2) + 1) * (c ^ 2)⁻¹ *
            (c ^ 2 + τ ^ 2) ^ (-α) := by rw [habs]; ring
  calc τ ^ (α - 1) * ‖kernelHess E z‖
      ≤ τ ^ (α - 1) * (abs ((Module.finrank ℝ E : ℝ) - 1) * (abs (q - 2) + 1) * (c ^ 2)⁻¹ *
          (c ^ 2 + τ ^ 2) ^ (-α)) := by gcongr
    _ = abs ((Module.finrank ℝ E : ℝ) - 1) * (abs (q - 2) + 1) * (c ^ 2)⁻¹ *
          (τ ^ (α - 1) * (c ^ 2 + τ ^ 2) ^ (-α)) := by ring

private lemma continuous_kernelGrad_on_ne :
    ContinuousOn (kernelGrad E) {z : WithLp 2 (ℝ × E) | z ≠ 0} := by
  intro z (hz : z ≠ 0)
  have h1 : ContinuousAt (fun y : WithLp 2 (ℝ × E) ↦
      (-((Module.finrank ℝ E : ℝ) - 1)) * ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) - 1) - 2)) z :=
    continuousAt_const.mul
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz)))
  exact (h1.smul (innerSL ℝ : WithLp 2 (ℝ × E) →L[ℝ] _).continuous.continuousAt).continuousWithinAt

private lemma continuous_kernelHess_on_ne :
    ContinuousOn (kernelHess E) {z : WithLp 2 (ℝ × E) | z ≠ 0} := by
  intro z (hz : z ≠ 0)
  set q := -((Module.finrank ℝ E : ℝ) - 1)
  have h1 : ContinuousAt (fun y : WithLp 2 (ℝ × E) ↦ q * (q - 2) * ‖y‖ ^ (q - 4)) z :=
    continuousAt_const.mul
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz)))
  have h2 : ContinuousAt (fun y : WithLp 2 (ℝ × E) ↦ q * ‖y‖ ^ (q - 2)) z :=
    continuousAt_const.mul
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz)))
  have hi : Continuous (innerSL ℝ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] ℝ) :=
    (innerSL ℝ).continuous
  have hs : ContinuousAt (fun y : WithLp 2 (ℝ × E) ↦
      ((q * (q - 2) * ‖y‖ ^ (q - 4)) • innerSL ℝ y).smulRight (innerSL ℝ y)) z :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (WithLp 2 (ℝ × E))
      (WithLp 2 (ℝ × E) →L[ℝ] ℝ)).continuous₂.continuousAt.comp₂
      (h1.smul hi.continuousAt) hi.continuousAt
  have hconst : ContinuousAt (fun _ : WithLp 2 (ℝ × E) ↦
      (innerSL ℝ : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ)) z := continuousAt_const
  exact (hs.add (h2.smul hconst)).continuousWithinAt

variable [FiniteDimensional ℝ E]

private lemma aestronglyMeasurable_kernelF' {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    AEStronglyMeasurable (fun τ : ℝ ↦ kernelF' E x τ) (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  have hz : x - WithLp.toLp 2 (-τ, (0 : E)) ≠ 0 :=
    (norm_sub_pole_ge_of_fst_gt (half_pos hx) (by linarith) hτ).2.2
  have hp : ContinuousAt (fun s : ℝ ↦ x - WithLp.toLp 2 (-s, (0 : E))) τ :=
    continuousAt_const.sub (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_neg.prodMk continuous_const)).continuousAt)
  have hr : ContinuousAt (fun s : ℝ ↦ s ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1)) τ :=
    Real.continuousAt_rpow_const τ _ (Or.inl hτ.ne')
  have hc : ContinuousAt (fun s : ℝ ↦ kernelGrad E (x - WithLp.toLp 2 (-s, (0 : E)))) τ :=
    ContinuousAt.comp (g := kernelGrad E)
      ((continuous_kernelGrad_on_ne (E := E)).continuousAt (isOpen_ne.mem_nhds hz)) hp
  exact (hr.smul hc).continuousWithinAt

private lemma aestronglyMeasurable_kernelF'' {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    AEStronglyMeasurable (fun τ : ℝ ↦ kernelF'' E x τ) (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  have hz : x - WithLp.toLp 2 (-τ, (0 : E)) ≠ 0 :=
    (norm_sub_pole_ge_of_fst_gt (half_pos hx) (by linarith) hτ).2.2
  have hp : ContinuousAt (fun s : ℝ ↦ x - WithLp.toLp 2 (-s, (0 : E))) τ :=
    continuousAt_const.sub (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_neg.prodMk continuous_const)).continuousAt)
  have hr : ContinuousAt (fun s : ℝ ↦ s ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1)) τ :=
    Real.continuousAt_rpow_const τ _ (Or.inl hτ.ne')
  have hc : ContinuousAt (fun s : ℝ ↦ kernelHess E (x - WithLp.toLp 2 (-s, (0 : E)))) τ :=
    ContinuousAt.comp (g := kernelHess E)
      ((continuous_kernelHess_on_ne (E := E)).continuousAt (isOpen_ne.mem_nhds hz)) hp
  exact (hr.smul hc).continuousWithinAt

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma mem_nhds_fst_half {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    {y : WithLp 2 (ℝ × E) | x.fst / 2 < y.fst} ∈ 𝓝 x :=
  (isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ E).fst).mem_nhds
    (half_lt_self hx)

private lemma hasFDerivAt_katoSupersolution_aux (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    HasFDerivAt (katoSupersolution E) (∫ τ in Set.Ioi (0 : ℝ), kernelF' E x τ) x := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  set c := x.fst / 2
  have hc : 0 < c := half_pos hx
  set s := {y : WithLp 2 (ℝ × E) | c < y.fst}
  have hs_mem : s ∈ 𝓝 x := mem_nhds_fst_half hx
  set bound : ℝ → ℝ := fun τ ↦ abs ((Module.finrank ℝ E : ℝ) - 1) * c⁻¹ *
    (τ ^ (α - 1) * (c ^ 2 + τ ^ 2) ^ (-α))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hc).const_mul _
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun τ ↦ kernelF E y τ)
      (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs_mem] with y (hy : c < y.fst)
    exact (integrableOn_katoKernel_of_fst_pos hm (hc.trans hy)).aestronglyMeasurable
  have hF_int : Integrable (fun τ ↦ kernelF E x τ) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_katoKernel_of_fst_pos hm hx
  have hF'_meas : AEStronglyMeasurable (fun τ ↦ kernelF' E x τ) (volume.restrict (Set.Ioi 0)) :=
    aestronglyMeasurable_kernelF' hx
  have h_bound : ∀ᵐ τ ∂volume.restrict (Set.Ioi 0), ∀ y ∈ s, ‖kernelF' E y τ‖ ≤ bound τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ y (hy : c < y.fst)
    exact norm_kernelF'_le hm hc hy hτ
  have h_diff : ∀ᵐ τ ∂volume.restrict (Set.Ioi 0), ∀ y ∈ s,
      HasFDerivAt (fun z ↦ kernelF E z τ) (kernelF' E y τ) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ y (hy : c < y.fst)
    exact hasFDerivAt_kernelF (norm_sub_pole_ge_of_fst_gt hc hy hτ).2.2
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs_mem hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff

/-- At every point `x` in the open half-space `{x | 0 < x.fst}`, `katoSupersolution E` is
Fréchet differentiable with derivative given by differentiating under the integral sign. -/
theorem hasFDerivAt_katoSupersolution (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    HasFDerivAt (katoSupersolution E)
      (∫ τ in Set.Ioi (0 : ℝ),
        τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) •
          (-((Module.finrank ℝ E : ℝ) - 1) *
            ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ ^ (-((Module.finrank ℝ E : ℝ) - 1) - 2)) •
            innerSL ℝ (x - WithLp.toLp 2 (-τ, (0 : E)))) x :=
  hasFDerivAt_katoSupersolution_aux hm hx

private lemma integrable_kernelF'_at (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    Integrable (fun τ ↦ kernelF' E x τ) (volume.restrict (Set.Ioi 0)) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  have hc : 0 < x.fst / 2 := half_pos hx
  refine ((integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hc).const_mul
    (abs ((Module.finrank ℝ E : ℝ) - 1) * (x.fst / 2)⁻¹)).mono'
    (aestronglyMeasurable_kernelF' hx) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact norm_kernelF'_le hm hc (by linarith : x.fst / 2 < x.fst) hτ

private lemma integrable_kernelF''_at (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    Integrable (fun τ ↦ kernelF'' E x τ) (volume.restrict (Set.Ioi 0)) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  have hc : 0 < x.fst / 2 := half_pos hx
  set C := abs ((Module.finrank ℝ E : ℝ) - 1) *
    (abs (-((Module.finrank ℝ E : ℝ) - 1) - 2) + 1) * (x.fst / 2 ^ 1 ^ 1) ^ (-2 : ℤ)
  have hbound : Integrable (fun τ : ℝ ↦
      abs ((Module.finrank ℝ E : ℝ) - 1) * (abs (-((Module.finrank ℝ E : ℝ) - 1) - 2) + 1) *
        (x.fst / 2 ^ 1 ^ 1) ^ (-2 : ℤ) * (τ ^ (α - 1) * ((x.fst / 2) ^ 2 + τ ^ 2) ^ (-α)))
      (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hc).const_mul C
  refine hbound.mono' (aestronglyMeasurable_kernelF'' hx) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hle := norm_kernelF''_le hm hc (by linarith : x.fst / 2 < x.fst) hτ
  simpa [zpow_neg, zpow_two, pow_one] using hle

/-- Exact normal derivative `∂₁ (katoSupersolution E) x` at `x` with `0 < x.fst`. -/
theorem fderiv_katoSupersolution_fst (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    fderiv ℝ (katoSupersolution E) x (WithLp.toLp 2 (1, (0 : E))) =
      -((Module.finrank ℝ E : ℝ) - 1) * ∫ τ in Set.Ioi (0 : ℝ),
        τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) * (x.fst + τ) *
          ((x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) := by
  have hf := (hasFDerivAt_katoSupersolution_aux hm hx).fderiv
  have hint : Integrable (fun τ ↦ kernelF' E x τ) (volume.restrict (Set.Ioi 0)) :=
    integrable_kernelF'_at hm hx
  rw [hf, ContinuousLinearMap.integral_apply hint, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  have hsq : ‖x - WithLp.toLp 2 (-τ, (0 : E))‖ ^ (-((Module.finrank ℝ E : ℝ) - 1) - 2) =
      ((x.fst + τ) ^ 2 + ‖x.snd‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) := by
    rw [← kernel_norm_sq_eq x τ, ← Real.rpow_natCast ‖_‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hip : (innerSL ℝ (x - WithLp.toLp 2 (-τ, (0 : E)))) (WithLp.toLp 2 (1, (0 : E))) =
      x.fst + τ := by
    simp [WithLp.prod_inner_apply, sub_neg_eq_add]
  simp only [kernelF', kernelGrad, smul_apply, smul_eq_mul, hip, hsq]
  ring

private lemma hasFDerivAt_fderiv_katoSupersolution (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    HasFDerivAt (fderiv ℝ (katoSupersolution E))
      (∫ τ in Set.Ioi (0 : ℝ), kernelF'' E x τ) x := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  set c := x.fst / 2
  have hc : 0 < c := half_pos hx
  set s := {y : WithLp 2 (ℝ × E) | c < y.fst}
  have hs_mem : s ∈ 𝓝 x := mem_nhds_fst_half hx
  set bound : ℝ → ℝ := fun τ ↦
    abs ((Module.finrank ℝ E : ℝ) - 1) * (abs (-((Module.finrank ℝ E : ℝ) - 1) - 2) + 1) *
      (c ^ 2)⁻¹ * (τ ^ (α - 1) * (c ^ 2 + τ ^ 2) ^ (-α))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hc).const_mul _
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun τ ↦ kernelF' E y τ)
      (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs_mem] with y (hy : c < y.fst)
    exact aestronglyMeasurable_kernelF' (hc.trans hy)
  have hF_int : Integrable (fun τ ↦ kernelF' E x τ) (volume.restrict (Set.Ioi 0)) :=
    integrable_kernelF'_at hm hx
  have hF'_meas : AEStronglyMeasurable (fun τ ↦ kernelF'' E x τ) (volume.restrict (Set.Ioi 0)) :=
    aestronglyMeasurable_kernelF'' hx
  have h_bound : ∀ᵐ τ ∂volume.restrict (Set.Ioi 0), ∀ y ∈ s, ‖kernelF'' E y τ‖ ≤ bound τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ y (hy : c < y.fst)
    exact norm_kernelF''_le hm hc hy hτ
  have h_diff : ∀ᵐ τ ∂volume.restrict (Set.Ioi 0), ∀ y ∈ s,
      HasFDerivAt (fun z ↦ kernelF' E z τ) (kernelF'' E y τ) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ y (hy : c < y.fst)
    exact hasFDerivAt_kernelF' (norm_sub_pole_ge_of_fst_gt hc hy hτ).2.2
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_mem hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff
  refine hder.congr_of_eventuallyEq ?_
  filter_upwards [hs_mem] with y (hy : c < y.fst)
  exact (hasFDerivAt_katoSupersolution_aux hm (hc.trans hy)).fderiv

private lemma continuousOn_integral_kernelF'' (hm : 2 ≤ Module.finrank ℝ E) {c : ℝ}
    (hc : 0 < c) :
    ContinuousOn (fun y ↦ ∫ τ in Set.Ioi (0 : ℝ), kernelF'' E y τ)
      {y : WithLp 2 (ℝ × E) | c < y.fst} := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  apply continuousOn_of_dominated (bound := fun τ ↦
    abs ((Module.finrank ℝ E : ℝ) - 1) * (abs (-((Module.finrank ℝ E : ℝ) - 1) - 2) + 1) *
      (c ^ 2)⁻¹ * (τ ^ (α - 1) * (c ^ 2 + τ ^ 2) ^ (-α)))
  · intro y (hy : c < y.fst)
    exact aestronglyMeasurable_kernelF'' (hc.trans hy)
  · intro y (hy : c < y.fst)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact norm_kernelF''_le hm hc hy hτ
  · exact (integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hc).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    intro y (hy : c < y.fst)
    have hz : y - WithLp.toLp 2 (-τ, (0 : E)) ≠ 0 :=
      (norm_sub_pole_ge_of_fst_gt hc hy hτ).2.2
    have hsub : ContinuousAt (fun z : WithLp 2 (ℝ × E) ↦ z - WithLp.toLp 2 (-τ, (0 : E))) y :=
      (continuous_id.sub continuous_const).continuousAt
    have hc_at : ContinuousAt
        (fun z : WithLp 2 (ℝ × E) ↦ kernelHess E (z - WithLp.toLp 2 (-τ, (0 : E)))) y :=
      ContinuousAt.comp (g := kernelHess E)
        ((continuous_kernelHess_on_ne (E := E)).continuousAt (isOpen_ne.mem_nhds hz)) hsub
    exact ((continuousAt_const (y := τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1))).smul
      hc_at).continuousWithinAt

/-- On the open half-space `{x | 0 < x.fst}`, `katoSupersolution E` is twice continuously
differentiable (`C²`). -/
theorem contDiffOn_katoSupersolution (hm : 2 ≤ Module.finrank ℝ E) :
    ContDiffOn ℝ 2 (katoSupersolution E) {x : WithLp 2 (ℝ × E) | 0 < x.fst} := by
  have hopen : IsOpen {x : WithLp 2 (ℝ × E) | 0 < x.fst} :=
    isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ E).fst
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun x hx ↦
    (hasFDerivAt_katoSupersolution_aux hm hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun x hx ↦
    (hasFDerivAt_fderiv_katoSupersolution hm hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  intro x (hx : 0 < x.fst)
  have heq : fderiv ℝ (fderiv ℝ (katoSupersolution E)) =ᶠ[𝓝 x]
      fun y ↦ ∫ τ in Set.Ioi (0 : ℝ), kernelF'' E y τ := by
    filter_upwards [mem_nhds_fst_half hx] with y hy
    exact (hasFDerivAt_fderiv_katoSupersolution hm ((half_pos hx).trans hy)).fderiv
  have hca : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ (katoSupersolution E)) y) x :=
    ((continuousOn_integral_kernelF'' hm (half_pos hx)).continuousAt
      (mem_nhds_fst_half hx)).congr heq.symm
  exact hca.continuousWithinAt

/-- At every point `x` with `0 < x.fst`, `katoSupersolution E` is `C²` at `x`. -/
theorem contDiffAt_katoSupersolution (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    ContDiffAt ℝ 2 (katoSupersolution E) x :=
  have hopen : IsOpen {y : WithLp 2 (ℝ × E) | 0 < y.fst} :=
    isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ E).fst
  (contDiffOn_katoSupersolution hm).contDiffAt (hopen.mem_nhds hx)

private lemma finrank_withLp_prod :
    Module.finrank ℝ (WithLp 2 (ℝ × E)) = 1 + Module.finrank ℝ E := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self]

/-- **Harmonicity of the Kato supersolution**: for `2 ≤ dim E`, `Δ (katoSupersolution E) x = 0`
at every point `x` in the open half-space `{x | 0 < x.fst}`. -/
theorem laplacian_katoSupersolution (hm : 2 ≤ Module.finrank ℝ E)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    Δ (katoSupersolution E) x = 0 := by
  rw [laplacian_eq_traceL, (hasFDerivAt_fderiv_katoSupersolution hm hx).fderiv]
  have hcomm := (traceL (E := WithLp 2 (ℝ × E)) (F := ℝ)).integral_comp_comm
    (integrable_kernelF''_at hm hx)
  rw [← hcomm]
  have hzero : EqOn (fun τ : ℝ ↦ (traceL (E := WithLp 2 (ℝ × E)) (F := ℝ)) (kernelF'' E x τ))
      (fun _ ↦ 0) (Set.Ioi 0) := by
    intro τ (hτ : 0 < τ)
    dsimp only
    rw [← fderiv_fderiv_kernelF_eq hτ hx, ← laplacian_eq_traceL]
    set pτ := WithLp.toLp 2 (-τ, (0 : E))
    have hne : x - pτ ≠ 0 := (norm_sub_pole_ge_of_fst_gt (half_pos hx) (by linarith) hτ).2.2
    have hcont : ContDiffAt ℝ 2
        (fun y : WithLp 2 (ℝ × E) ↦ ‖y - pτ‖ ^ (-((Module.finrank ℝ E : ℝ) - 1))) x :=
      ((contDiffAt_norm ℝ hne).comp x (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne
        (norm_ne_zero_iff.mpr hne)
    have hfun : (fun y : WithLp 2 (ℝ × E) ↦ kernelF E y τ) =
        τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) •
          (fun y : WithLp 2 (ℝ × E) ↦ ‖y - pτ‖ ^ (-((Module.finrank ℝ E : ℝ) - 1))) := by
      ext y
      exact congrArg (τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) * ·) (kernel_norm_rpow_eq y τ)
    rw [hfun, laplacian_smul _ hcont, smul_eq_mul]
    have htrans : (fun y : WithLp 2 (ℝ × E) ↦ ‖y - pτ‖ ^ (-((Module.finrank ℝ E : ℝ) - 1))) =
        fun y ↦ (fun z : WithLp 2 (ℝ × E) ↦ ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 1)))
          (y + (-pτ)) := by
      ext y; simp [sub_eq_add_neg]
    rw [htrans, congrFun (laplacian_comp_add_right
        (fun z : WithLp 2 (ℝ × E) ↦ ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) - 1))) (-pτ)) x,
      ← sub_eq_add_neg, laplacian_norm_rpow_of_ne _ hne, finrank_withLp_prod]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]

/-- Regularity of the ε-shifted supersolution `x ↦ katoSupersolution E (x + (ε, 0))` on
`{x | -ε < x.fst}`. -/
theorem contDiffAt_katoSupersolution_add (hm : 2 ≤ Module.finrank ℝ E) {ε : ℝ}
    {x : WithLp 2 (ℝ × E)} (hx : -ε < x.fst) :
    ContDiffAt ℝ 2 (fun y ↦ katoSupersolution E (y + WithLp.toLp 2 (ε, (0 : E)))) x :=
  (contDiffAt_katoSupersolution hm (by simp; linarith)).comp x (contDiffAt_id.add contDiffAt_const)

/-- Harmonicity of the ε-shifted supersolution `x ↦ katoSupersolution E (x + (ε, 0))` on
`{x | -ε < x.fst}`. -/
theorem laplacian_katoSupersolution_add (hm : 2 ≤ Module.finrank ℝ E) {ε : ℝ}
    {x : WithLp 2 (ℝ × E)} (hx : -ε < x.fst) :
    Δ (fun y ↦ katoSupersolution E (y + WithLp.toLp 2 (ε, (0 : E)))) x = 0 := by
  rw [laplacian_comp_add_right]
  exact laplacian_katoSupersolution hm (by simp; linarith)

end Regularity

/-! ### 5. Exact boundary values and limits as `ε → 0⁺` -/

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact value of `katoSupersolution E` on the boundary hyperplane `{0} × E` away from zero. -/
theorem katoSupersolution_zero_fst (hm : 2 ≤ Module.finrank ℝ E) {x' : E} (hx' : x' ≠ 0) :
    katoSupersolution E (WithLp.toLp 2 (0, x')) =
      (1 / 2) * (Real.Gamma ((((Module.finrank ℝ E + 1 : ℕ) : ℝ) - 2) / 4) ^ 2 /
        Real.Gamma ((((Module.finrank ℝ E + 1 : ℕ) : ℝ) - 2) / 2)) *
        ‖x'‖ ^ (-((((Module.finrank ℝ E + 1 : ℕ) : ℝ) - 2) / 2)) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  have hr : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  have heq : EqOn (fun τ : ℝ ↦
      τ ^ (α - 1) * (((WithLp.toLp 2 ((0 : ℝ), x')).fst + τ) ^ 2 +
        ‖(WithLp.toLp 2 ((0 : ℝ), x')).snd‖ ^ 2) ^ (-α))
      (fun τ : ℝ ↦ τ ^ (α - 1) * (‖x'‖ ^ 2 + τ ^ 2) ^ (-α)) (Set.Ioi 0) := by
    intro τ _
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_add, add_comm (τ ^ 2)]
  rw [katoSupersolution_def, setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hr]
  have hn : (((Module.finrank ℝ E + 1 : ℕ) : ℝ) - 2) / 2 = α := by
    push_cast; dsimp [α]; ring
  have hn4 : (((Module.finrank ℝ E + 1 : ℕ) : ℝ) - 2) / 4 = α / 2 := by
    push_cast; dsimp [α]; ring
  rw [hn, hn4]
  ring

private lemma katoSupersolution_toLp_eq (ε : ℝ) (x' : E) :
    katoSupersolution E (WithLp.toLp 2 (ε, x')) =
      ∫ τ in Set.Ioi (0 : ℝ),
        τ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2 - 1) * ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^
          (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  rw [katoSupersolution_def]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]

/-- Continuity of `ε ↦ katoSupersolution E (ε, x')` at `ε = 0⁺` for every `x' ≠ 0`. -/
theorem tendsto_katoSupersolution_nhdsGT_zero (hm : 2 ≤ Module.finrank ℝ E)
    {x' : E} (hx' : x' ≠ 0) :
    Tendsto (fun ε : ℝ ↦ katoSupersolution E (WithLp.toLp 2 (ε, x')))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (katoSupersolution E (WithLp.toLp 2 (0, x')))) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  have hr : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  simp_rw [katoSupersolution_toLp_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ : ℝ ↦ τ ^ (α - 1) * (‖x'‖ ^ 2 + τ ^ 2) ^ (-α)) ?_ ?_
    (integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hr) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hm_int :=
      integrableOn_katoKernel_of_fst_pos hm (x := WithLp.toLp 2 (ε, x')) (by simpa using hε)
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using hm_int.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have h0 : 0 < ε + τ := by linarith
    have hle : ‖x'‖ ^ 2 + τ ^ 2 ≤ (ε + τ) ^ 2 + ‖x'‖ ^ 2 := by nlinarith
    have hpow : ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-α) ≤ (‖x'‖ ^ 2 + τ ^ 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    have hnn : 0 ≤ τ ^ (α - 1) * ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-α) :=
      mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hτ.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have h0 : 0 < (0 : ℝ) + τ := by linarith
    have hlim : Tendsto (fun ε : ℝ ↦ (ε + τ) ^ 2 + ‖x'‖ ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 ((0 + τ) ^ 2 + ‖x'‖ ^ 2)) :=
      (((tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id).add tendsto_const_nhds).pow 2).add
        tendsto_const_nhds
    have hpow : Tendsto (fun ε : ℝ ↦ ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-α)) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (((0 + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-α))) :=
      hlim.rpow_const (Or.inl (by positivity))
    exact tendsto_const_nhds.mul hpow

variable [FiniteDimensional ℝ E]

/-- Normal derivative boundary limit as `ε → 0⁺` for every `x' ≠ 0`:
`-∂₁ (katoSupersolution E) (ε, x') →
  (n - 2) * (1 / 2) * (Γ(n / 4) ^ 2 / Γ(n / 2)) * ‖x'‖ ^ (-n / 2)`. -/
theorem tendsto_neg_fderiv_katoSupersolution_fst_nhdsGT_zero (hm : 2 ≤ Module.finrank ℝ E)
    {x' : E} (hx' : x' ≠ 0) :
    Tendsto (fun ε : ℝ ↦ -fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x'))
        (WithLp.toLp 2 (1, (0 : E))))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((((Module.finrank ℝ E + 1 : ℕ) : ℝ) - 2) * (1 / 2) *
        (Real.Gamma (((Module.finrank ℝ E + 1 : ℕ) : ℝ) / 4) ^ 2 /
          Real.Gamma (((Module.finrank ℝ E + 1 : ℕ) : ℝ) / 2)) *
        ‖x'‖ ^ (-(((Module.finrank ℝ E + 1 : ℕ) : ℝ) / 2)))) := by
  set α := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hα : 0 < α := alpha_pos hm
  have hr : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  have heq : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      -fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) =
        ((Module.finrank ℝ E : ℝ) - 1) * ∫ τ in Set.Ioi (0 : ℝ),
          τ ^ (α - 1) * (ε + τ) * ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-(α + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [fderiv_katoSupersolution_fst hm (by simpa using hε)]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, neg_mul, neg_neg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    have hexp : -(((Module.finrank ℝ E : ℝ) + 1) / 2) = -(α + 1) := by dsimp [α]; ring
    rw [hexp]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  set bound : ℝ → ℝ := fun τ ↦
    ‖x'‖⁻¹ * (τ ^ (α - 1) * (‖x'‖ ^ 2 + τ ^ 2) ^ (-α)) +
      τ ^ α * (‖x'‖ ^ 2 + τ ^ 2) ^ (-(α + 1))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    ((integrableOn_Ioi_rpow_sub_one_mul_sq_add_sq_rpow hα hr).const_mul _).add
      (integrableOn_Ioi_rpow_mul_sq_add_sq_rpow_succ hα hr)
  have hint_fn : Tendsto (fun ε : ℝ ↦ ∫ τ in Set.Ioi (0 : ℝ),
        τ ^ (α - 1) * (ε + τ) * ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-(α + 1)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ τ in Set.Ioi (0 : ℝ), τ ^ α * (‖x'‖ ^ 2 + τ ^ 2) ^ (-(α + 1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine (ContinuousOn.aestronglyMeasurable (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi)
      have h0 : 0 < ε + τ := by linarith
      have h1 : ContinuousAt (fun s : ℝ ↦ s ^ (α - 1) * (ε + s)) τ :=
        (Real.continuousAt_rpow_const τ (α - 1) (Or.inl hτ.ne')).mul
          (continuousAt_const.add continuousAt_id)
      have h2 : ContinuousAt (fun s : ℝ ↦ ((ε + s) ^ 2 + ‖x'‖ ^ 2) ^ (-(α + 1))) τ :=
        (((continuousAt_const.add continuousAt_id).pow 2).add continuousAt_const).rpow_const
          (Or.inl (ne_of_gt (add_pos (pow_pos h0 2) (pow_pos hr 2))))
      exact (h1.mul h2).continuousWithinAt
    · have hnhds : Set.Ioo (0 : ℝ) ‖x'‖ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hr)
      filter_upwards [hnhds] with ε ⟨hε0, hεr⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have h0 : 0 < ε + τ := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hτ.le _) h0.le)
        (Real.rpow_nonneg (by positivity) _))]
      have hsq : ‖x'‖ ^ 2 + τ ^ 2 ≤ (ε + τ) ^ 2 + ‖x'‖ ^ 2 := by nlinarith
      have hpow1 : ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-(α + 1)) ≤ (‖x'‖ ^ 2 + τ ^ 2) ^ (-(α + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
      have hpow2 : (‖x'‖ ^ 2 + τ ^ 2) ^ (-(α + 1)) ≤ (‖x'‖ ^ 2)⁻¹ * (‖x'‖ ^ 2 + τ ^ 2) ^ (-α) := by
        have hpos : 0 < ‖x'‖ ^ 2 + τ ^ 2 := by positivity
        rw [show -(α + 1) = -1 + (-α) by ring, Real.rpow_add hpos, Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg τ)))
          (Real.rpow_nonneg hpos.le _)
      have hτpow : τ ^ (α - 1) * τ = τ ^ α := by
        rw [← Real.rpow_add_one hτ.ne']; ring_nf
      calc τ ^ (α - 1) * (ε + τ) * ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-(α + 1))
          ≤ τ ^ (α - 1) * (‖x'‖ + τ) * (‖x'‖ ^ 2 + τ ^ 2) ^ (-(α + 1)) := by
            gcongr
        _ = ‖x'‖ * (τ ^ (α - 1) * (‖x'‖ ^ 2 + τ ^ 2) ^ (-(α + 1))) +
              (τ ^ (α - 1) * τ) * (‖x'‖ ^ 2 + τ ^ 2) ^ (-(α + 1)) := by ring
        _ ≤ ‖x'‖ * (τ ^ (α - 1) * ((‖x'‖ ^ 2)⁻¹ * (‖x'‖ ^ 2 + τ ^ 2) ^ (-α))) +
              τ ^ α * (‖x'‖ ^ 2 + τ ^ 2) ^ (-(α + 1)) := by
            rw [hτpow]
            gcongr
        _ = bound τ := by dsimp [bound]; field_simp [hr.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have h0 : 0 < (0 : ℝ) + τ := by linarith
      have h1 : Tendsto (fun ε : ℝ ↦ τ ^ (α - 1) * (ε + τ)) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (τ ^ (α - 1) * (0 + τ))) :=
        tendsto_const_nhds.mul
          ((tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id).add tendsto_const_nhds)
      have h2 : Tendsto (fun ε : ℝ ↦ ((ε + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-(α + 1)))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (((0 + τ) ^ 2 + ‖x'‖ ^ 2) ^ (-(α + 1)))) :=
        (((tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id).add tendsto_const_nhds).pow 2
          |>.add tendsto_const_nhds).rpow_const (Or.inl (by positivity))
      have hval1 : τ ^ (α - 1) * (0 + τ) = τ ^ α := by
        rw [zero_add, ← Real.rpow_add_one hτ.ne']; ring_nf
      have hval2 : (0 + τ) ^ 2 + ‖x'‖ ^ 2 = ‖x'‖ ^ 2 + τ ^ 2 := by ring
      rw [hval1] at h1
      rw [hval2] at h2
      exact h1.mul h2
  have hlim := hint_fn.const_mul ((Module.finrank ℝ E : ℝ) - 1)
  rw [integral_Ioi_rpow_mul_sq_add_sq_rpow_succ hα hr] at hlim
  convert hlim using 2
  have hn1 : (((Module.finrank ℝ E + 1 : ℕ) : ℝ) - 2) = (Module.finrank ℝ E : ℝ) - 1 := by
    push_cast; ring
  have hn2 : (((Module.finrank ℝ E + 1 : ℕ) : ℝ) / 2) = α + 1 := by
    push_cast; dsimp [α]; ring
  have hn4 : (((Module.finrank ℝ E + 1 : ℕ) : ℝ) / 4) = (α + 1) / 2 := by
    push_cast; dsimp [α]; ring
  rw [hn1, hn2, hn4]
  ring

/-- Boundary ratio limit as `ε → 0⁺`: for every `x' ≠ 0`,
`-∂₁ w(ε, x') / w(ε, x') → katoTraceConst (dim E + 1) / ‖x'‖`. -/
theorem tendsto_neg_fderiv_katoSupersolution_div_nhdsGT_zero (hm : 2 ≤ Module.finrank ℝ E)
    {x' : E} (hx' : x' ≠ 0) :
    Tendsto (fun ε : ℝ ↦ -(fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x'))
        (WithLp.toLp 2 (1, (0 : E)))) / katoSupersolution E (WithLp.toLp 2 (ε, x')))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (katoTraceConst (Module.finrank ℝ E + 1) / ‖x'‖)) := by
  have hnum := tendsto_neg_fderiv_katoSupersolution_fst_nhdsGT_zero hm hx'
  have hden := tendsto_katoSupersolution_nhdsGT_zero hm hx'
  have hden0 : katoSupersolution E (WithLp.toLp 2 (0, x')) ≠ 0 :=
    (katoSupersolution_pos_of_zero_fst hm hx').ne'
  have hdiv := hnum.div hden hden0
  rw [katoSupersolution_zero_fst hm hx'] at hdiv
  convert hdiv using 2
  set n : ℝ := ((Module.finrank ℝ E + 1 : ℕ) : ℝ)
  have hn3 : (3 : ℝ) ≤ n := by
    have : 3 ≤ Module.finrank ℝ E + 1 := by omega
    dsimp only [n]
    exact_mod_cast this
  have hα_pos : 0 < (n - 2) / 2 := by linarith
  have hr : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  have hGamma_rec : Real.Gamma (n / 2) = ((n - 2) / 2) * Real.Gamma ((n - 2) / 2) := by
    rw [show n / 2 = (n - 2) / 2 + 1 by ring, Real.Gamma_add_one hα_pos.ne']
  have hG1 : Real.Gamma ((n - 2) / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((n - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
  have hpow_div : ‖x'‖ ^ (-(n / 2)) / ‖x'‖ ^ (-((n - 2) / 2)) = ‖x'‖⁻¹ := by
    rw [← Real.rpow_sub hr]
    have hexp : -(n / 2) - -((n - 2) / 2) = -1 := by ring
    rw [hexp, Real.rpow_neg_one]
  rw [katoTraceConst_def]
  change 2 * Real.Gamma (n / 4) ^ 2 / Real.Gamma ((n - 2) / 4) ^ 2 / ‖x'‖ =
    (n - 2) * (1 / 2) * (Real.Gamma (n / 4) ^ 2 / Real.Gamma (n / 2)) * ‖x'‖ ^ (-(n / 2)) /
      ((1 / 2) * (Real.Gamma ((n - 2) / 4) ^ 2 / Real.Gamma ((n - 2) / 2)) *
        ‖x'‖ ^ (-((n - 2) / 2)))
  rw [hGamma_rec]
  have hcal : (n - 2) * (1 / 2) *
        (Real.Gamma (n / 4) ^ 2 / ((n - 2) / 2 * Real.Gamma ((n - 2) / 2))) *
        ‖x'‖ ^ (-(n / 2)) /
      ((1 / 2) * (Real.Gamma ((n - 2) / 4) ^ 2 / Real.Gamma ((n - 2) / 2)) *
        ‖x'‖ ^ (-((n - 2) / 2))) =
      (2 * Real.Gamma (n / 4) ^ 2 / Real.Gamma ((n - 2) / 4) ^ 2) *
        (‖x'‖ ^ (-(n / 2)) / ‖x'‖ ^ (-((n - 2) / 2))) := by
    have hn20 : n - 2 ≠ 0 := by linarith
    field_simp [hG1, hG2, hn20]
  rw [hcal, hpow_div, div_eq_mul_inv]

/-- For every `ε > 0` and every `x' : E`, the ratio `-∂₁ w(ε, x') / w(ε, x')` is nonnegative. -/
theorem neg_fderiv_katoSupersolution_div_nonneg (hm : 2 ≤ Module.finrank ℝ E)
    {ε : ℝ} (hε : 0 < ε) (x' : E) :
    0 ≤ -(fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x'))
      (WithLp.toLp 2 (1, (0 : E)))) / katoSupersolution E (WithLp.toLp 2 (ε, x')) := by
  have hx : 0 < (WithLp.toLp 2 (ε, x')).fst := by simpa using hε
  have hden : 0 < katoSupersolution E (WithLp.toLp 2 (ε, x')) :=
    katoSupersolution_pos_of_fst_pos hm hx
  have hnum : 0 ≤ -fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x'))
      (WithLp.toLp 2 (1, (0 : E))) := by
    rw [fderiv_katoSupersolution_fst hm hx, neg_mul_eq_neg_mul, neg_neg]
    have hm1 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hm
      linarith
    refine mul_nonneg hm1 (setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_)
    have h1 : 0 ≤ (WithLp.toLp 2 (ε, x')).fst + τ := by
      simp only [WithLp.toLp_fst]
      linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hτ.le _) h1) (Real.rpow_nonneg (by positivity) _)
  exact div_nonneg hnum hden.le

end Boundary

end MeasureTheory
