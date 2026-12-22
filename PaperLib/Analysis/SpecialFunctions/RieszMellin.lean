module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Riesz--Mellin Kernel Constants, Half-Line Integrals, and $\mathrm{sinc}^2$ Identities

This module develops the canonical kernel constants of the fractional Laplacian and the Riesz flux
operator, Euler's beta reflection integral, the Mellin transforms of $\sin s$ and $1 - \cos s$ on
$(0, \infty)$, and the $\csc^2$ and $\mathrm{sinc}^2$ partial-fraction identities over $\mathbb{Z}$.

## Main declarations

* `Real.fracLaplacianConst`, `Real.fracLaplacianConst_def`, `Real.fracLaplacianConst_pos`,
  `Real.fracLaplacianConst_one`, `Real.fracLaplacianConst_eq_kwasnicki`: the hypersingular
  fractional Laplacian constant $C_\alpha = \Gamma(1 + \alpha)\sin(\pi\alpha/2)/\pi$, positivity
  on $(0, 2)$, evaluation at $\alpha = 1$, and Kwaśnicki's symmetric Gamma form.
* `Real.rieszFluxConst`, `Real.rieszFluxConst_def`, `Real.rieszFluxConst_pos`,
  `Real.rieszFluxConst_one`, `Real.rieszFluxConst_eq_Gamma_mul_sin`,
  `Real.rieszFluxConst_eq_inv_two_Gamma_cos`, `Real.rieszFluxConst_eq_two_rpow_Gamma`:
  the Riesz flux kernel constant $\kappa_\alpha = C_\alpha / \alpha$ and its three equivalent
  Gamma-trigonometric forms via Euler's reflection formula and Legendre's duplication formula.
* `Real.integrableOn_rpow_div_one_add_Ioi`, `Real.integral_rpow_div_one_add_Ioi`,
  `Real.integrableOn_rpow_div_one_add_sq_Ioi`, `Real.integral_rpow_div_one_add_sq_Ioi`:
  Euler's beta reflection integral
  $\int_0^\infty v^{\beta - 1}(1 + v)^{-1}\,dv = \pi / \sin(\pi\beta)$ for $0 < \beta < 1$
  and its quadratic specialization on $(0, 2)$.
* `Real.integrableOn_sin_div_rpow_Ioi`, `Real.integral_sin_div_rpow_Ioi`,
  `Real.integral_sin_div_rpow_Ioi_eq_Gamma`, `Real.integrableOn_sin_mul_div_rpow_Ioi`,
  `Real.integral_sin_mul_div_rpow_Ioi_real`, `Real.integral_sin_mul_div_rpow_Ioi`:
  half-line Mellin sine integrals $\int_0^\infty z^{-\alpha}\sin(kz)\,dz$ for $1 < \alpha < 2$.
* `Real.integrableOn_one_sub_cos_div_rpow_Ioi`, `Real.integral_one_sub_cos_div_rpow_Ioi`,
  `Real.integrableOn_one_sub_cos_mul_div_rpow_Ioi`, `Real.integral_one_sub_cos_mul_div_rpow_Ioi`:
  half-line Mellin cosine-difference integrals $\int_0^\infty z^{-1-\alpha}(1 - \cos(az))\,dz$
  for $0 < \alpha < 2$.
* `Real.hasSum_inv_add_mul_pi_sq`, `Real.hasSum_sinc_add_mul_pi_sq`, `Real.hasSum_odd_inv_sq`,
  `Real.hasSum_odd_inv_sq_ne`, `Real.hasSum_odd_inv_sq_subtype`:
  partial-fraction expansion $\sum_{m \in \mathbb{Z}} (z + m\pi)^{-2} = \sin^{-2} z$, the
  unconditional partition of unity $\sum_{m \in \mathbb{Z}} \mathrm{sinc}^2(z + m\pi) = 1$, and
  the odd reciprocal-square series $\sum_{m \in \mathbb{Z}} (2m + 1)^{-2} = \pi^2 / 4$.

## References

* Piotr Garbaczewski, Mariusz Żaba, *Levy processes in bounded domains: Path-wise reflection
  scenarios and signatures of confinement*, arXiv:2201.09582 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Fractional Laplacian and Riesz Flux Kernel Constants -/

/-- The hypersingular normalization constant of the one-dimensional fractional Laplacian
$(-\Delta)^{\alpha/2}$, given by $C_\alpha = \Gamma(1 + \alpha)\sin(\pi\alpha/2)/\pi$. -/
noncomputable def fracLaplacianConst (α : ℝ) : ℝ :=
  Gamma (1 + α) * sin (π * α / 2) / π

/-- Definitional unfolding of `Real.fracLaplacianConst`. -/
theorem fracLaplacianConst_def (α : ℝ) :
    fracLaplacianConst α = Gamma (1 + α) * sin (π * α / 2) / π :=
  rfl

/-- The normalization constant of the Riesz flux operator $\mathcal{R}_\alpha$, given by
$\kappa_\alpha = C_\alpha / \alpha$. -/
noncomputable def rieszFluxConst (α : ℝ) : ℝ :=
  fracLaplacianConst α / α

/-- Definitional unfolding of `Real.rieszFluxConst`. -/
theorem rieszFluxConst_def (α : ℝ) :
    rieszFluxConst α = fracLaplacianConst α / α :=
  rfl

/-- For `0 < α < 2`, the fractional Laplacian constant `Real.fracLaplacianConst α` is positive. -/
theorem fracLaplacianConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    0 < fracLaplacianConst α := by
  rw [fracLaplacianConst_def]
  have hGamma : 0 < Gamma (1 + α) := Gamma_pos_of_pos (by linarith)
  have hsin : 0 < sin (π * α / 2) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  positivity

/-- For `0 < α < 2`, the Riesz flux constant `Real.rieszFluxConst α` is positive. -/
theorem rieszFluxConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    0 < rieszFluxConst α :=
  div_pos (fracLaplacianConst_pos hα₀ hα₂) hα₀

/-- Special value at `α = 1`: `fracLaplacianConst 1 = 1 / π`. -/
theorem fracLaplacianConst_one : fracLaplacianConst 1 = 1 / π := by
  rw [fracLaplacianConst_def, one_add_one_eq_two, Gamma_two, mul_one,
    sin_pi_div_two, one_mul, one_div]

/-- Special value at `α = 1`: `rieszFluxConst 1 = 1 / π`. -/
theorem rieszFluxConst_one : rieszFluxConst 1 = 1 / π := by
  rw [rieszFluxConst_def, fracLaplacianConst_one, div_one]

/-- For `0 < α`, `Real.rieszFluxConst α = Γ(α) * sin (π * α / 2) / π`. -/
theorem rieszFluxConst_eq_Gamma_mul_sin {α : ℝ} (hα : 0 < α) :
    rieszFluxConst α = Gamma α * sin (π * α / 2) / π := by
  rw [rieszFluxConst_def, fracLaplacianConst_def, add_comm 1 α, Gamma_add_one hα.ne']
  field_simp

/-- Euler-reflection representation of `Real.rieszFluxConst`: for `0 < α < 2` with `α ≠ 1`,
`rieszFluxConst α = (2 * Γ(1 - α) * cos (π * α / 2))⁻¹`. -/
theorem rieszFluxConst_eq_inv_two_Gamma_cos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hα₂ : α < 2) :
    rieszFluxConst α = (2 * Gamma (1 - α) * cos (π * α / 2))⁻¹ := by
  rw [rieszFluxConst_eq_Gamma_mul_sin hα₀]
  have href := Gamma_mul_Gamma_one_sub α
  have hsin_double : sin (π * α) = 2 * sin (π * α / 2) * cos (π * α / 2) := by
    simpa [mul_div_cancel₀ (π * α) (two_ne_zero : (2 : ℝ) ≠ 0)] using sin_two_mul (π * α / 2)
  have hsin_half : sin (π * α / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  have hcos_half : cos (π * α / 2) ≠ 0 := by
    intro hcos
    rw [cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    have hpi : α = 2 * k + 1 := by
      have h2 : π * α = π * (2 * (k : ℝ) + 1) := by linarith
      exact mul_left_cancel₀ pi_ne_zero h2
    have hlt : (k : ℝ) < 1 := by linarith
    have hgt : (-1 : ℝ) < k := by linarith
    have hlt_int : k < 1 := by exact_mod_cast hlt
    have hgt_int : -1 < k := by exact_mod_cast hgt
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, mul_zero, zero_add] at hpi
    exact hα₁ hpi
  have hsin : sin (π * α) ≠ 0 := by
    rw [hsin_double]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsin_half) hcos_half
  have hmul : 2 * Gamma (1 - α) * cos (π * α / 2) * (Gamma α * sin (π * α / 2) / π) = 1 := by
    calc
      2 * Gamma (1 - α) * cos (π * α / 2) * (Gamma α * sin (π * α / 2) / π)
          = (Gamma α * Gamma (1 - α)) * (2 * sin (π * α / 2) * cos (π * α / 2)) / π := by ring
      _ = (π / sin (π * α)) * sin (π * α) / π := by rw [href, hsin_double]
      _ = 1 := by field_simp [hsin, pi_ne_zero]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Legendre-duplication representation of `Real.rieszFluxConst`: for `0 < α < 2`,
`rieszFluxConst α = 2 ^ (α - 1) * Γ((1 + α) / 2) / (√π * Γ(1 - α / 2))`. -/
theorem rieszFluxConst_eq_two_rpow_Gamma {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    rieszFluxConst α = 2 ^ (α - 1) * Gamma ((1 + α) / 2) / (√π * Gamma (1 - α / 2)) := by
  rw [rieszFluxConst_eq_Gamma_mul_sin hα₀]
  have href := Gamma_mul_Gamma_one_sub (α / 2)
  have hdup := Gamma_mul_Gamma_add_half (α / 2)
  rw [show α / 2 + 1 / 2 = (1 + α) / 2 by ring, show 2 * (α / 2) = α by ring] at hdup
  rw [show π * (α / 2) = π * α / 2 by ring] at href
  have hG_half : Gamma (α / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hG_one_sub : Gamma (1 - α / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hsin : sin (π * α / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  have hsqrt : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h2pos : (2 : ℝ) ^ (α - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hpow : (2 : ℝ) ^ (1 - α) = (2 ^ (α - 1))⁻¹ := by
    rw [← rpow_neg zero_le_two, neg_sub]
  have hG_eq : Gamma α = 2 ^ (α - 1) * Gamma (α / 2) * Gamma ((1 + α) / 2) / √π := by
    have h1 : Gamma (α / 2) * Gamma ((1 + α) / 2) = Gamma α * (2 ^ (α - 1))⁻¹ * √π := by
      rwa [← hpow]
    calc
      Gamma α = Gamma α * (2 ^ (α - 1))⁻¹ * √π * 2 ^ (α - 1) / √π := by
          field_simp [h2pos, hsqrt]
      _ = Gamma (α / 2) * Gamma ((1 + α) / 2) * 2 ^ (α - 1) / √π := by rw [← h1]
      _ = 2 ^ (α - 1) * Gamma (α / 2) * Gamma ((1 + α) / 2) / √π := by ring
  have hsin_eq : sin (π * α / 2) / π = (Gamma (α / 2) * Gamma (1 - α / 2))⁻¹ := by
    rw [href]
    field_simp
  rw [mul_div_assoc, hsin_eq, hG_eq]
  field_simp

/-- Kwaśnicki's symmetric Gamma representation of `Real.fracLaplacianConst`: for `0 < α < 2`,
`fracLaplacianConst α = 2 ^ α * Γ((1 + α) / 2) / (√π * |Γ(-α / 2)|)`. -/
theorem fracLaplacianConst_eq_kwasnicki {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    fracLaplacianConst α =
      2 ^ α * Gamma ((1 + α) / 2) / (√π * |Gamma (-α / 2)|) := by
  have hriesz := rieszFluxConst_eq_two_rpow_Gamma hα₀ hα₂
  have hfrac : fracLaplacianConst α = α * rieszFluxConst α := by
    rw [rieszFluxConst_def]
    field_simp [hα₀.ne']
  have hG_rec : Gamma (1 - α / 2) = (-α / 2) * Gamma (-α / 2) := by
    rw [show (1 - α / 2 : ℝ) = -α / 2 + 1 by ring,
      Gamma_add_one (div_ne_zero (neg_ne_zero.mpr hα₀.ne') two_ne_zero)]
  have hG_pos : 0 < Gamma (1 - α / 2) := Gamma_pos_of_pos (by linarith)
  have hG_neg : Gamma (-α / 2) < 0 := by
    nlinarith [hG_rec, hG_pos, hα₀]
  have habs : |Gamma (-α / 2)| = (2 / α) * Gamma (1 - α / 2) := by
    rw [abs_of_neg hG_neg, hG_rec]
    field_simp [hα₀.ne']
  have hpow : (2 : ℝ) ^ α = 2 * 2 ^ (α - 1) := by
    have heq : (1 : ℝ) + (α - 1) = α := by ring
    conv_lhs => rw [← heq]
    rw [rpow_add two_pos, rpow_one]
  rw [hfrac, hriesz, habs, hpow]
  have hG_one_sub : Gamma (1 - α / 2) ≠ 0 := hG_pos.ne'
  have hsqrt : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hα₀.ne', hG_one_sub, hsqrt]

/-! ### Euler's Beta Reflection Integral -/

/-- For `0 < β < 1`, the beta reflection integrand `v ↦ v ^ (β - 1) / (1 + v)` is integrable
on `(0, ∞)`. -/
theorem integrableOn_rpow_div_one_add_Ioi {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    IntegrableOn (fun v : ℝ ↦ v ^ (β - 1) / (1 + v)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_div_add β 1 hβ₀ hβ₁ one_pos).congr_fun
    (fun v _ ↦ by dsimp only; rw [add_comm 1 v]) measurableSet_Ioi

/-- **Euler's beta reflection integral**: for `0 < β < 1`,
`∫ v in Ioi 0, v ^ (β - 1) / (1 + v) = π / sin (π * β)`. -/
theorem integral_rpow_div_one_add_Ioi {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∫ v in Ioi (0 : ℝ), v ^ (β - 1) / (1 + v) = π / sin (π * β) := by
  have h := TauCeti.integral_rpow_div_add β 1 hβ₀ hβ₁ one_pos
  rw [one_rpow, one_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [add_comm 1 v]

/-- For `0 < α < 2`, `u ↦ u ^ (α - 1) / (1 + u ^ 2)` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_div_one_add_sq_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / (1 + u ^ 2)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_div_sq_add_sq hα₀ hα₂ one_ne_zero).congr_fun
    (fun u _ ↦ by dsimp only; rw [one_pow, add_comm 1 (u ^ 2)]) measurableSet_Ioi

/-- For `0 < α < 2`,
`∫ u in Ioi 0, u ^ (α - 1) / (1 + u ^ 2) = π / (2 * sin (π * α / 2))`. -/
theorem integral_rpow_div_one_add_sq_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    ∫ u in Ioi (0 : ℝ), u ^ (α - 1) / (1 + u ^ 2) = π / (2 * sin (π * α / 2)) :=
  TauCeti.integral_rpow_div_one_add_sq hα₀ hα₂

/-! ### Mellin Transforms of Sine and Cosine on `(0, ∞)` -/

/-- For `1 < α < 2`, `s ↦ sin s / s ^ α` is integrable on `(0, ∞)`. -/
theorem integrableOn_sin_div_rpow_Ioi {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    IntegrableOn (fun s : ℝ ↦ sin s / s ^ α) (Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_sin (alpha := α - 1) ⟨by linarith, by linarith⟩
  refine h.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, show -((α - 1) + 1) = -α by ring, rpow_neg hs.le, inv_mul_eq_div]

/-- For `1 < α < 2`,
`∫ s in Ioi 0, sin s / s ^ α = (2 * rieszFluxConst α)⁻¹`. -/
theorem integral_sin_div_rpow_Ioi {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∫ s in Ioi (0 : ℝ), sin s / s ^ α = (2 * rieszFluxConst α)⁻¹ := by
  have h := TauCeti.integral_Ioi_rpow_mul_sin (alpha := α - 1) ⟨by linarith, by linarith⟩
  have heq : ∫ s in Ioi (0 : ℝ), sin s / s ^ α =
      ∫ s in Ioi (0 : ℝ), s ^ (-((α - 1) + 1)) • sin s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [smul_eq_mul, show -((α - 1) + 1) = -α by ring, rpow_neg hs.le, inv_mul_eq_div]
  rw [heq, h, sub_add_cancel]
  have hcos : cos (π * (α - 1) / 2) = sin (π * α / 2) := by
    rw [show π * (α - 1) / 2 = π * α / 2 - π / 2 by ring, cos_sub_pi_div_two]
  rw [hcos, rieszFluxConst_eq_Gamma_mul_sin (by linarith)]
  have hGamma : Gamma α ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hsin : sin (π * α / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  field_simp [hGamma, hsin, pi_ne_zero]

/-- Gamma-cosine form of `Real.integral_sin_div_rpow_Ioi`: for `1 < α < 2`,
`∫ s in Ioi 0, sin s / s ^ α = Γ(1 - α) * cos (π * α / 2)`. -/
theorem integral_sin_div_rpow_Ioi_eq_Gamma {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∫ s in Ioi (0 : ℝ), sin s / s ^ α = Gamma (1 - α) * cos (π * α / 2) := by
  rw [integral_sin_div_rpow_Ioi hα₁ hα₂,
    rieszFluxConst_eq_inv_two_Gamma_cos (by linarith) hα₁.ne' hα₂]
  have h2 : (2 : ℝ) * (2 * Gamma (1 - α) * cos (π * α / 2))⁻¹ =
      (Gamma (1 - α) * cos (π * α / 2))⁻¹ := by
    ring_nf
  rw [h2, inv_inv]

/-- For `1 < α < 2` and any `a : ℝ`, `z ↦ sin (a * z) / z ^ α` is integrable on `(0, ∞)`. -/
theorem integrableOn_sin_mul_div_rpow_Ioi {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (a : ℝ) :
    IntegrableOn (fun z : ℝ ↦ sin (a * z) / z ^ α) (Ioi 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  have h : IntegrableOn (fun z : ℝ ↦ sin (|a| * z) / (|a| * z) ^ α) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ ↦ sin s / s ^ α) 0 ha_abs).mpr
      (by simpa [mul_zero] using integrableOn_sin_div_rpow_Ioi hα₁ hα₂)
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hneg : IntegrableOn (fun z : ℝ ↦ |a| ^ α * -(sin (|a| * z) / (|a| * z) ^ α)) (Ioi 0) :=
      (h.neg).const_mul (|a| ^ α)
    refine hneg.congr_fun (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_neg ha_neg, mul_rpow (by linarith) hz.le, neg_mul, sin_neg]
    have hpow : (-a) ^ α ≠ 0 := (rpow_pos_of_pos (by linarith) _).ne'
    field_simp [hpow]
  · have hpos : IntegrableOn (fun z : ℝ ↦ |a| ^ α * (sin (|a| * z) / (|a| * z) ^ α)) (Ioi 0) :=
      h.const_mul (|a| ^ α)
    refine hpos.congr_fun (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos ha_pos, mul_rpow ha_pos.le hz.le]
    have hpow : a ^ α ≠ 0 := (rpow_pos_of_pos ha_pos _).ne'
    field_simp [hpow]

/-- Real-parameter scaled Mellin sine integral: for `1 < α < 2` and `a : ℝ`,
`∫ z in Ioi 0, sin (a * z) / z ^ α = sign a * |a| ^ (α - 1) * (2 * rieszFluxConst α)⁻¹`. -/
theorem integral_sin_mul_div_rpow_Ioi_real {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (a : ℝ) :
    ∫ z in Ioi (0 : ℝ), sin (a * z) / z ^ α =
      Real.sign a * |a| ^ (α - 1) * (2 * rieszFluxConst α)⁻¹ := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have ha_abs : 0 < |a| := abs_pos.mpr ha.ne
    have hcomp := integral_comp_mul_left_Ioi (fun s : ℝ ↦ sin s / s ^ α) 0 ha_abs
    rw [mul_zero, smul_eq_mul, integral_sin_div_rpow_Ioi hα₁ hα₂] at hcomp
    have hcongr : ∫ z in Ioi (0 : ℝ), sin (a * z) / z ^ α =
        -(|a| ^ α * ∫ z in Ioi (0 : ℝ), sin (|a| * z) / (|a| * z) ^ α) := by
      rw [← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      rw [mul_rpow ha_abs.le hz.le, abs_of_neg ha, neg_mul, sin_neg]
      have hpow : (-a) ^ α ≠ 0 := (rpow_pos_of_pos (by linarith) _).ne'
      field_simp [hpow]
    rw [hcongr, hcomp, sign_of_neg ha, show α - 1 = α + (-1) by ring, rpow_add ha_abs,
      rpow_neg_one]
    ring
  · simp [zero_rpow (by linarith : α - 1 ≠ 0)]
  · have hcomp := integral_comp_mul_left_Ioi (fun s : ℝ ↦ sin s / s ^ α) 0 ha
    rw [mul_zero, smul_eq_mul, integral_sin_div_rpow_Ioi hα₁ hα₂] at hcomp
    have hcongr : ∫ z in Ioi (0 : ℝ), sin (a * z) / z ^ α =
        a ^ α * ∫ z in Ioi (0 : ℝ), sin (a * z) / (a * z) ^ α := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      rw [mul_rpow ha.le hz.le]
      have hpow : a ^ α ≠ 0 := (rpow_pos_of_pos ha _).ne'
      field_simp [hpow]
    rw [hcongr, hcomp, sign_of_pos ha, abs_of_pos ha, show α - 1 = α + (-1) by ring,
      rpow_add ha, rpow_neg_one]
    ring

/-- Integer-frequency scaled Mellin sine integral: for `1 < α < 2` and `k : ℤ`,
`∫ z in Ioi 0, sin (k * z) / z ^ α = Int.sign k * |k| ^ (α - 1) * (2 * rieszFluxConst α)⁻¹`. -/
theorem integral_sin_mul_div_rpow_Ioi {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (k : ℤ) :
    ∫ z in Ioi (0 : ℝ), sin ((k : ℝ) * z) / z ^ α =
      (Int.sign k : ℝ) * |(k : ℝ)| ^ (α - 1) * (2 * rieszFluxConst α)⁻¹ := by
  rw [integral_sin_mul_div_rpow_Ioi_real hα₁ hα₂ (k : ℝ), sign_intCast]

/-- For `0 < α < 2`, `s ↦ (1 - cos s) / s ^ (1 + α)` is integrable on `(0, ∞)`. -/
theorem integrableOn_one_sub_cos_div_rpow_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IntegrableOn (fun s : ℝ ↦ (1 - cos s) / s ^ (1 + α)) (Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := α) (t := 1) hα₀ hα₂
  refine h.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [one_mul, show -(α + 1) = -(1 + α) by ring, rpow_neg hs.le, inv_mul_eq_div]

/-- For `0 < α < 2`,
`∫ s in Ioi 0, (1 - cos s) / s ^ (1 + α) = (2 * fracLaplacianConst α)⁻¹`. -/
theorem integral_one_sub_cos_div_rpow_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    ∫ s in Ioi (0 : ℝ), (1 - cos s) / s ^ (1 + α) = (2 * fracLaplacianConst α)⁻¹ := by
  have h := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := α) hα₀ hα₂ 1
  have heq : ∫ s in Ioi (0 : ℝ), (1 - cos s) / s ^ (1 + α) =
      ∫ s in Ioi (0 : ℝ), s ^ (-(α + 1)) * (1 - cos (1 * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [one_mul, show -(α + 1) = -(1 + α) by ring, rpow_neg hs.le, inv_mul_eq_div]
  rw [heq, h, abs_one, one_rpow, one_mul, fracLaplacianConst_def, add_comm 1 α]
  have hGamma : Gamma (α + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hsin : sin (π * α / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  field_simp [hGamma, hsin, pi_ne_zero]

/-- For `0 < α < 2` and any `a : ℝ`, `z ↦ (1 - cos (a * z)) / z ^ (1 + α)` is integrable
on `(0, ∞)`. -/
theorem integrableOn_one_sub_cos_mul_div_rpow_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (a : ℝ) :
    IntegrableOn (fun z : ℝ ↦ (1 - cos (a * z)) / z ^ (1 + α)) (Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := α) (t := a) hα₀ hα₂
  refine h.congr_fun (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show -(α + 1) = -(1 + α) by ring, rpow_neg hz.le, inv_mul_eq_div]

/-- Scaled Mellin cosine-difference integral: for `0 < α < 2` and `a : ℝ`,
`∫ z in Ioi 0, (1 - cos (a * z)) / z ^ (1 + α) = |a| ^ α * (2 * fracLaplacianConst α)⁻¹`. -/
theorem integral_one_sub_cos_mul_div_rpow_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (a : ℝ) :
    ∫ z in Ioi (0 : ℝ), (1 - cos (a * z)) / z ^ (1 + α) =
      |a| ^ α * (2 * fracLaplacianConst α)⁻¹ := by
  have h := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := α) hα₀ hα₂ a
  have heq : ∫ z in Ioi (0 : ℝ), (1 - cos (a * z)) / z ^ (1 + α) =
      ∫ z in Ioi (0 : ℝ), z ^ (-(α + 1)) * (1 - cos (a * z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [show -(α + 1) = -(1 + α) by ring, rpow_neg hz.le, inv_mul_eq_div]
  rw [heq, h, fracLaplacianConst_def, add_comm 1 α]
  have hGamma : Gamma (α + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hsin : sin (π * α / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  field_simp [hGamma, hsin, pi_ne_zero]

/-! ### $\csc^2$ and $\mathrm{sinc}^2$ Partial-Fraction Identities -/

private lemma cot_series_real {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    HasSum (fun n : ℕ ↦ 1 / (x - (n + 1 : ℝ)) + 1 / (x + (n + 1 : ℝ)))
      (π * (cos (π * x) / sin (π * x)) - 1 / x) := by
  have hxC : (x : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨m, hm⟩
    exact hx m (Complex.ofReal_inj.mp hm.symm)
  have hs : HasSum (fun n : ℕ ↦ cotTerm (x : ℂ) n)
      (π * Complex.cot (π * (x : ℂ)) - 1 / (x : ℂ)) := by
    rw [cot_series_rep' hxC]
    exact (summable_cotTerm hxC).hasSum
  have hre := Complex.reCLM.hasSum hs
  have hre_lhs : (fun n : ℕ ↦ Complex.reCLM (cotTerm (x : ℂ) n)) =
      fun n : ℕ ↦ 1 / (x - (n + 1 : ℝ)) + 1 / (x + (n + 1 : ℝ)) := by
    ext n
    have hc : cotTerm (x : ℂ) n =
        (((1 / (x - (n + 1 : ℝ)) + 1 / (x + (n + 1 : ℝ)) : ℝ) : ℂ)) := by
      dsimp [cotTerm]
      push_cast
      rfl
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  have hre_rhs : Complex.reCLM (π * Complex.cot (π * (x : ℂ)) - 1 / (x : ℂ)) =
      π * (cos (π * x) / sin (π * x)) - 1 / x := by
    have hc : π * Complex.cot (π * (x : ℂ)) - 1 / (x : ℂ) =
        (((π * (cos (π * x) / sin (π * x)) - 1 / x : ℝ) : ℂ)) := by
      rw [Complex.cot_eq_cos_div_sin]
      push_cast
      rfl
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  rwa [hre_lhs, hre_rhs] at hre

private lemma summable_cotTerm_deriv_bound (x₀ : ℝ) (hx₀ : ∀ m : ℤ, x₀ ≠ m) :
    ∃ δ > 0, ∃ u : ℕ → ℝ, Summable u ∧
      (∀ y ∈ Ioo (x₀ - δ) (x₀ + δ), ∀ m : ℤ, δ ≤ |y - m| ∧ y ≠ m) ∧
      (∀ n : ℕ, ∀ y ∈ Ioo (x₀ - δ) (x₀ + δ),
        ‖-((y - (n + 1 : ℝ)) ^ 2)⁻¹ - ((y + (n + 1 : ℝ)) ^ 2)⁻¹‖ ≤ u n) := by
  let a : ℤ := ⌊x₀⌋
  have ha_lt : (a : ℝ) < x₀ := lt_of_le_of_ne (Int.floor_le x₀) (hx₀ a).symm
  have hlt_a1 : x₀ < (a + 1 : ℝ) := by exact_mod_cast Int.lt_floor_add_one x₀
  let δ : ℝ := min (x₀ - a) ((a + 1 : ℝ) - x₀) / 2
  have hδ : 0 < δ := by
    have : 0 < min (x₀ - a) ((a + 1 : ℝ) - x₀) := lt_min (by linarith) (by linarith)
    positivity
  have hδ1 : δ ≤ (x₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (x₀ - a) ((a + 1 : ℝ) - x₀)]
  have hδ2 : δ ≤ ((a + 1 : ℝ) - x₀) / 2 := by
    dsimp [δ]; linarith [min_le_right (x₀ - a) ((a + 1 : ℝ) - x₀)]
  let M : ℕ := ⌈|x₀| + δ⌉₊ + 1
  let u : ℕ → ℝ := fun n ↦
    if n + 1 ≤ M then 2 * (δ ^ 2)⁻¹ else 2 * (((n + 1 : ℝ) - M) ^ 2)⁻¹
  have hu : Summable u := by
    have hbase : Summable (fun k : ℕ ↦ 2 * ((k : ℝ) ^ 2)⁻¹) := by
      have hz := (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
      simpa [one_div] using hz
    rw [← summable_nat_add_iff M]
    refine ((summable_nat_add_iff 1).mpr hbase).congr fun n ↦ ?_
    have hnot : ¬ (n + M) + 1 ≤ M := by omega
    dsimp only [u]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
    have hcast : ((n + M : ℕ) : ℝ) + 1 - M = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
  refine ⟨δ, hδ, u, hu, ?_, ?_⟩
  · intro y hy m
    have hy_lo : (a : ℝ) + δ < y := by linarith [hy.1]
    have hy_hi : y < (a + 1 : ℝ) - δ := by linarith [hy.2]
    have hdist : δ ≤ |y - m| := by
      rcases le_or_gt m a with hm | hm
      · have hm' : (m : ℝ) ≤ a := Int.cast_le.mpr hm
        have hpos : δ ≤ y - m := by linarith
        exact hpos.trans (le_abs_self _)
      · have hm' : (a + 1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hm
        have hpos : δ ≤ m - y := by linarith
        simpa [abs_sub_comm] using hpos.trans (le_abs_self _)
    have hne : y ≠ m := by
      intro heq
      rw [heq, sub_self, abs_zero] at hdist
      linarith
    exact ⟨hdist, hne⟩
  · intro n y hy
    have hy_lo : (a : ℝ) + δ < y := by linarith [hy.1]
    have hy_hi : y < (a + 1 : ℝ) - δ := by linarith [hy.2]
    have hdist_int (m : ℤ) : δ ≤ |y - (m : ℝ)| := by
      rcases le_or_gt m a with hm | hm
      · have hm' : (m : ℝ) ≤ a := Int.cast_le.mpr hm
        exact (by linarith : δ ≤ y - m).trans (le_abs_self _)
      · have hm' : (a + 1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hm
        simpa [abs_sub_comm] using (by linarith : δ ≤ m - y).trans (le_abs_self _)
    have hdist_sub : δ ≤ |y - (n + 1 : ℝ)| := by
      convert hdist_int (n + 1 : ℤ) using 2
      push_cast
      ring
    have hdist_add : δ ≤ |y + (n + 1 : ℝ)| := by
      convert hdist_int (-(n + 1 : ℤ)) using 2
      push_cast
      ring
    have htri : ‖-((y - (n + 1 : ℝ)) ^ 2)⁻¹ - ((y + (n + 1 : ℝ)) ^ 2)⁻¹‖ ≤
        ((y - (n + 1 : ℝ)) ^ 2)⁻¹ + ((y + (n + 1 : ℝ)) ^ 2)⁻¹ := by
      calc
        ‖-((y - (n + 1 : ℝ)) ^ 2)⁻¹ - ((y + (n + 1 : ℝ)) ^ 2)⁻¹‖
            ≤ ‖-((y - (n + 1 : ℝ)) ^ 2)⁻¹‖ + ‖((y + (n + 1 : ℝ)) ^ 2)⁻¹‖ := norm_sub_le _ _
        _ = ((y - (n + 1 : ℝ)) ^ 2)⁻¹ + ((y + (n + 1 : ℝ)) ^ 2)⁻¹ := by
            rw [norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine htri.trans ?_
    dsimp only [u]
    split_ifs with hn
    · have h1 : ((y - (n + 1 : ℝ)) ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ := by
        rw [← sq_abs (y - (n + 1 : ℝ))]
        exact inv_anti₀ (sq_pos_of_pos hδ) (by gcongr)
      have h2 : ((y + (n + 1 : ℝ)) ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ := by
        rw [← sq_abs (y + (n + 1 : ℝ))]
        exact inv_anti₀ (sq_pos_of_pos hδ) (by gcongr)
      linarith
    · have hy_abs : |y| ≤ |x₀| + δ := by
        rw [abs_le]
        have hx := abs_le.mp (le_refl |x₀|)
        constructor <;> linarith [hy.1, hy.2]
      have hM : |x₀| + δ ≤ (M : ℝ) := by
        have h1 : |x₀| + δ ≤ (⌈|x₀| + δ⌉₊ : ℝ) := Nat.le_ceil _
        dsimp [M]; push_cast; linarith
      have hpos : 0 < (n + 1 : ℝ) - M := by
        have : M < n + 1 := Nat.lt_of_not_le hn
        have : (M : ℝ) < (n + 1 : ℝ) := by exact_mod_cast this
        linarith
      have hsub_ge : (n + 1 : ℝ) - M ≤ |y - (n + 1 : ℝ)| := by
        have htr := abs_sub_abs_le_abs_sub (n + 1 : ℝ) y
        rw [abs_sub_comm, abs_of_pos (by positivity : 0 < (n + 1 : ℝ))] at htr
        linarith
      have hadd_ge : (n + 1 : ℝ) - M ≤ |y + (n + 1 : ℝ)| := by
        have htr := abs_sub_abs_le_abs_sub (n + 1 : ℝ) (-y)
        rw [sub_neg_eq_add, abs_neg, abs_of_pos (by positivity : 0 < (n + 1 : ℝ)),
          add_comm (n + 1 : ℝ) y] at htr
        linarith
      have h1 : ((y - (n + 1 : ℝ)) ^ 2)⁻¹ ≤ (((n + 1 : ℝ) - M) ^ 2)⁻¹ := by
        rw [← sq_abs (y - (n + 1 : ℝ))]
        exact inv_anti₀ (sq_pos_of_pos hpos) (by gcongr)
      have h2 : ((y + (n + 1 : ℝ)) ^ 2)⁻¹ ≤ (((n + 1 : ℝ) - M) ^ 2)⁻¹ := by
        rw [← sq_abs (y + (n + 1 : ℝ))]
        exact inv_anti₀ (sq_pos_of_pos hpos) (by gcongr)
      linarith

/-- **Partial-fraction expansion of `csc²`**: for every `z : ℝ` avoiding `π * ℤ`,
`∑_{m ∈ ℤ} (z + m * π)⁻² = (sin z)⁻²`. -/
theorem hasSum_inv_add_mul_pi_sq {z : ℝ} (hz : ∀ m : ℤ, z + m * π ≠ 0) :
    HasSum (fun m : ℤ ↦ ((z + m * π) ^ 2)⁻¹) ((sin z) ^ 2)⁻¹ := by
  let x₀ : ℝ := z / π
  have hx₀ : ∀ m : ℤ, x₀ ≠ m := by
    intro m hm
    apply hz (-m)
    have hxm : z = m * π := (div_eq_iff pi_ne_zero).mp hm
    push_cast
    linarith
  obtain ⟨δ, hδ, u, hu, hdom, hbound⟩ := summable_cotTerm_deriv_bound x₀ hx₀
  let g : ℕ → ℝ → ℝ := fun n y ↦ 1 / (y - (n + 1 : ℝ)) + 1 / (y + (n + 1 : ℝ))
  let g' : ℕ → ℝ → ℝ := fun n y ↦ -((y - (n + 1 : ℝ)) ^ 2)⁻¹ - ((y + (n + 1 : ℝ)) ^ 2)⁻¹
  have hg_deriv : ∀ n : ℕ, ∀ y ∈ Ioo (x₀ - δ) (x₀ + δ), HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    have hsub : y - (n + 1 : ℝ) ≠ 0 := by
      intro h0
      apply (hdom y hy (n + 1 : ℤ)).2
      push_cast
      linarith
    have hadd : y + (n + 1 : ℝ) ≠ 0 := by
      intro h0
      apply (hdom y hy (-(n + 1 : ℤ))).2
      push_cast
      linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / (t - (n + 1 : ℝ))) (-((y - (n + 1 : ℝ)) ^ 2)⁻¹) y := by
      convert ((hasDerivAt_id' y).sub_const (n + 1 : ℝ)).inv hsub using 1
      · ext t; exact one_div _
      · rw [neg_div, one_div]
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / (t + (n + 1 : ℝ))) (-((y + (n + 1 : ℝ)) ^ 2)⁻¹) y := by
      convert ((hasDerivAt_id' y).add_const (n + 1 : ℝ)).inv hadd using 1
      · ext t; exact one_div _
      · rw [neg_div, one_div]
    exact hd1.add hd2
  have hx₀_mem : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hsum0 : Summable (fun n ↦ g n x₀) := (cot_series_real hx₀).summable
  have htsum_deriv : HasDerivAt (fun y ↦ ∑' n : ℕ, g n y) (∑' n : ℕ, g' n x₀) x₀ :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg_deriv hbound
      hx₀_mem hsum0 hx₀_mem
  have heq : (fun y ↦ ∑' n : ℕ, g n y) =ᶠ[𝓝 x₀]
      fun y ↦ π * (cos (π * y) / sin (π * y)) - 1 / y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with y hy
    exact (cot_series_real fun m ↦ (hdom y hy m).2).tsum_eq
  have hcot_deriv1 : HasDerivAt (fun y ↦ π * (cos (π * y) / sin (π * y)) - 1 / y)
      (∑' n : ℕ, g' n x₀) x₀ :=
    htsum_deriv.congr_of_eventuallyEq heq.symm
  have hsin_ne : sin (π * x₀) ≠ 0 := by
    rw [show π * x₀ = z by dsimp [x₀]; field_simp [pi_ne_zero]]
    intro hsin
    rw [sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    exact hz (-k) (by push_cast; linarith)
  have hx₀_ne : x₀ ≠ 0 := by simpa using hx₀ 0
  have hcot_deriv2 : HasDerivAt (fun y ↦ π * (cos (π * y) / sin (π * y)) - 1 / y)
      (-(π ^ 2 / (sin (π * x₀)) ^ 2) + (x₀ ^ 2)⁻¹) x₀ := by
    have hcos : HasDerivAt (fun y : ℝ ↦ cos (π * y)) (-sin (π * x₀) * π) x₀ := by
      simpa [mul_one] using ((hasDerivAt_id' x₀).const_mul π).cos
    have hsin : HasDerivAt (fun y : ℝ ↦ sin (π * y)) (cos (π * x₀) * π) x₀ := by
      simpa [mul_one] using ((hasDerivAt_id' x₀).const_mul π).sin
    have hdiv : HasDerivAt (fun y : ℝ ↦ cos (π * y) / sin (π * y))
        ((-sin (π * x₀) * π * sin (π * x₀) - cos (π * x₀) * (cos (π * x₀) * π)) /
          (sin (π * x₀)) ^ 2) x₀ :=
      hcos.div hsin hsin_ne
    have hdiv' : HasDerivAt (fun y : ℝ ↦ π * (cos (π * y) / sin (π * y)))
        (-(π ^ 2 / (sin (π * x₀)) ^ 2)) x₀ := by
      convert hdiv.const_mul π using 1
      have hsc := sin_sq_add_cos_sq (π * x₀)
      calc
        -(π ^ 2 / sin (π * x₀) ^ 2)
            = -(π ^ 2 * 1) / sin (π * x₀) ^ 2 := by ring
        _ = -(π ^ 2 * (sin (π * x₀) ^ 2 + cos (π * x₀) ^ 2)) / sin (π * x₀) ^ 2 := by rw [hsc]
        _ = π * ((-sin (π * x₀) * π * sin (π * x₀) - cos (π * x₀) * (cos (π * x₀) * π)) /
            sin (π * x₀) ^ 2) := by ring
    have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(x₀ ^ 2)⁻¹) x₀ := by
      convert (hasDerivAt_id' x₀).inv hx₀_ne using 1
      · ext y; exact one_div y
      · rw [neg_div, one_div]
    convert hdiv'.sub hinv using 1
    ring
  have heq_deriv := hcot_deriv2.unique hcot_deriv1
  have hsum_pos : Summable (fun n : ℕ ↦ ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹) := by
    refine Summable.of_norm_bounded hu fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hb := hbound n x₀ hx₀_mem
    have h0 : 0 ≤ ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹ := by positivity
    have h1 : 0 ≤ ((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ := by positivity
    have hnorm : ‖-((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ - ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹‖ =
        ((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ + ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹ := by
      rw [show -((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ - ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹ =
          -(((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ + ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹) by ring,
        norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith
  have hsum_neg : Summable (fun n : ℕ ↦ ((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹) := by
    refine Summable.of_norm_bounded hu fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hb := hbound n x₀ hx₀_mem
    have h0 : 0 ≤ ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹ := by positivity
    have h1 : 0 ≤ ((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ := by positivity
    have hnorm : ‖-((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ - ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹‖ =
        ((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ + ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹ := by
      rw [show -((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ - ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹ =
          -(((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹ + ((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹) by ring,
        norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith
  have hsum_int : Summable (fun m : ℤ ↦ ((x₀ + m) ^ 2)⁻¹) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff 1]
      exact hsum_pos.congr fun n ↦ by push_cast; ring_nf
    · rw [← summable_nat_add_iff 1]
      exact hsum_neg.congr fun n ↦ by push_cast; ring_nf
  have htsum_int : ∑' m : ℤ, ((x₀ + m) ^ 2)⁻¹ = π ^ 2 / (sin (π * x₀)) ^ 2 := by
    have hsplit := tsum_int_eq_zero_add_tsum_pnat hsum_int
    have hp1 : Summable (fun n : ℕ+ ↦ ((x₀ + ((n : ℤ) : ℝ)) ^ 2)⁻¹) :=
      hsum_int.comp_injective (Nat.cast_injective.comp PNat.coe_injective)
    have hp2 : Summable (fun n : ℕ+ ↦ ((x₀ + ((-n : ℤ) : ℝ)) ^ 2)⁻¹) :=
      hsum_int.comp_injective (neg_injective.comp (Nat.cast_injective.comp PNat.coe_injective))
    rw [hsplit, add_assoc, ← hp1.tsum_add hp2]
    have hp_nat : ∑' n : ℕ+, (((x₀ + ((n : ℤ) : ℝ)) ^ 2)⁻¹ + ((x₀ + ((-n : ℤ) : ℝ)) ^ 2)⁻¹) =
        ∑' n : ℕ, (((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹ + ((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹) := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ ((x₀ + ((n : ℤ) : ℝ)) ^ 2)⁻¹ +
          ((x₀ + ((-n : ℤ) : ℝ)) ^ 2)⁻¹)]
      refine tsum_congr fun n ↦ ?_
      push_cast
      ring_nf
    have hneg_tsum : ∑' n : ℕ, g' n x₀ =
        -(∑' n : ℕ, (((x₀ + (n + 1 : ℝ)) ^ 2)⁻¹ + ((x₀ - (n + 1 : ℝ)) ^ 2)⁻¹)) := by
      rw [← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      dsimp [g']
      ring
    rw [hp_nat]
    rw [hneg_tsum] at heq_deriv
    simp only [Int.cast_zero, add_zero]
    linarith
  have hhas_x0 : HasSum (fun m : ℤ ↦ ((x₀ + m) ^ 2)⁻¹) (π ^ 2 / (sin (π * x₀)) ^ 2) :=
    htsum_int ▸ hsum_int.hasSum
  have hhas_div := hhas_x0.div_const (π ^ 2)
  convert hhas_div using 1
  · ext m
    have hx_eq : x₀ + m = (z + m * π) / π := by
      dsimp [x₀]
      field_simp [pi_ne_zero]
    rw [hx_eq]
    field_simp [pi_ne_zero]
  · rw [show π * x₀ = z by dsimp [x₀]; field_simp [pi_ne_zero]]
    field_simp [pi_ne_zero]

/-- **Unconditional `sinc²` partition of unity**: for every `z : ℝ`,
`∑_{m ∈ ℤ} (sinc (z + m * π)) ^ 2 = 1`. -/
theorem hasSum_sinc_add_mul_pi_sq (z : ℝ) :
    HasSum (fun m : ℤ ↦ (sinc (z + m * π)) ^ 2) 1 := by
  by_cases hz : ∀ m : ℤ, z + m * π ≠ 0
  · have hsin : sin z ≠ 0 := by
      intro h0
      rw [sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      exact hz (-k) (by push_cast; linarith)
    have hs := (hasSum_inv_add_mul_pi_sq hz).mul_left ((sin z) ^ 2)
    convert hs using 1
    · ext m
      have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm m (2 : ℕ), zpow_mul]
        norm_cast
        simp
      rw [sinc_of_ne_zero (hz m), div_pow, div_eq_mul_inv, sin_add_int_mul_pi, mul_pow,
        hsq, one_mul]
    · rw [mul_inv_cancel₀ (pow_ne_zero 2 hsin)]
  · push Not at hz
    obtain ⟨m₀, hm₀⟩ := hz
    have hite :
        (fun m : ℤ ↦ (sinc (z + m * π)) ^ 2) = fun m : ℤ ↦ if m = m₀ then (1 : ℝ) else 0 := by
      ext m
      rcases eq_or_ne m m₀ with rfl | hm
      · simp [hm₀]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h))]
        have hsub : z + m * π = ((m - m₀ : ℤ) : ℝ) * π := by
          push_cast
          linarith
        have hne : z + m * π ≠ 0 := by
          rw [hsub]
          exact mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hm)) pi_ne_zero
        rw [sinc_of_ne_zero hne, hsub, sin_int_mul_pi, zero_div, zero_pow two_ne_zero]
    rw [hite]
    exact hasSum_ite_eq m₀ (1 : ℝ)

/-- **Odd reciprocal-square series**: `∑_{m ∈ ℤ} ((2 * m + 1) ^ 2)⁻¹ = π ^ 2 / 4`. -/
theorem hasSum_odd_inv_sq :
    HasSum (fun m : ℤ ↦ ((2 * (m : ℝ) + 1) ^ 2)⁻¹) (π ^ 2 / 4) := by
  have hz : ∀ m : ℤ, π / 2 + m * π ≠ 0 := by
    intro m hm
    have h1 : (2 * (m : ℝ) + 1) * (π / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hodd | hpi
    · have : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast hodd
      omega
    · linarith [pi_pos]
  have hs := (hasSum_inv_add_mul_pi_sq hz).mul_left (π ^ 2 / 4)
  convert hs using 1
  · ext m
    have heq : π / 2 + m * π = (2 * (m : ℝ) + 1) * (π / 2) := by ring
    rw [heq, mul_pow, mul_inv, show ((π / 2) ^ 2)⁻¹ = (π ^ 2 / 4)⁻¹ by ring, mul_left_comm,
      mul_inv_cancel₀ (by positivity : π ^ 2 / 4 ≠ 0), mul_one]
  · rw [sin_pi_div_two, one_pow, inv_one, mul_one]

/-- Punctured odd reciprocal-square series (indicator form):
`∑_{m ≠ 0, -1} ((2 * m + 1) ^ 2)⁻¹ = π ^ 2 / 4 - 2`. -/
theorem hasSum_odd_inv_sq_ne :
    HasSum (fun m : ℤ ↦ if m = 0 ∨ m = -1 then (0 : ℝ) else ((2 * (m : ℝ) + 1) ^ 2)⁻¹)
      (π ^ 2 / 4 - 2) := by
  have h1 := hasSum_ite_sub_hasSum hasSum_odd_inv_sq (0 : ℤ)
  have h2 := hasSum_ite_sub_hasSum h1 (-1 : ℤ)
  convert h2 using 1
  · ext m
    by_cases hm0 : m = 0
    · simp [hm0]
    · by_cases hm1 : m = -1
      · simp [hm1]
      · simp [hm0, hm1]
  · norm_num
    ring

/-- Punctured odd reciprocal-square series (subtype form):
`∑_{m : {m : ℤ // m ≠ 0 ∧ m ≠ -1}} ((2 * m + 1) ^ 2)⁻¹ = π ^ 2 / 4 - 2`. -/
theorem hasSum_odd_inv_sq_subtype :
    HasSum (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ -1} ↦ ((2 * (m.val : ℝ) + 1) ^ 2)⁻¹)
      (π ^ 2 / 4 - 2) := by
  have hsub : HasSum ((fun m : ℤ ↦ ((2 * (m : ℝ) + 1) ^ 2)⁻¹) ∘
      (Subtype.val : ({m : ℤ | m ≠ 0 ∧ m ≠ -1}) → ℤ)) (π ^ 2 / 4 - 2) := by
    rw [hasSum_subtype_iff_indicator]
    convert hasSum_odd_inv_sq_ne using 1
    ext m
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hm0 : m = 0 <;> by_cases hm1 : m = -1 <;> simp [hm0, hm1]
  exact hsub

end Real
