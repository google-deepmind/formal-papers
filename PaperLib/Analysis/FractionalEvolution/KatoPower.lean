module

public import TauCeti.Analysis.Semigroups.Generator.Closed

import PaperLib.Analysis.OperatorSemigroup.CoreChernoff
import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.Analysis.Convex.Cone.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Kato Fractional Powers, Balakrishnan Formulas, and Closed Convex Cone Invariance

This module develops the real-variable Balakrishnan and Kato integral calculus for resolvent
families on real Banach spaces, together with closed convex cone invariance, a direct bridge to
contraction-semigroup backward-Euler convergence, and spectral domain inclusions:

1. **Balakrishnan normalization constant and scalar Beta–Gamma identities**:
   defines `balakrishnanConst α = sin (π α) / π` and evaluates the scalar fractional-power
   integrals `balakrishnanConst α * ∫ s in Ioi 0, s ^ (-α) / (s + κ) = κ ^ (-α)` and
   `balakrishnanConst α * ∫ s in Ioi 0, s ^ (α - 1) * (κ / (s + κ)) = κ ^ α` for
   `0 < α < 1` and `0 < κ` via `TauCeti.integral_rpow_div_add`.
2. **Kato resolvent kernel and step resolvent kernel**:
   defines `katoResolventKernel α lam s` and `katoStepResolventKernel α τ s`, proves strict
   positivity, the uniform domination bound by `s ^ (-α)`, scaling
   `katoStepResolventKernel α τ s = τ⁻¹ * katoResolventKernel α τ⁻¹ s`, integrability against
   `(s + κ)⁻¹` on `Ioi 0`, and the exact `α = 1 / 2` scalar Kato resolvent identity
   `∫ s in Ioi 0, katoResolventKernel (1 / 2) lam s / (s + κ) = (lam + √κ)⁻¹`.
3. **Banach-space Kato fractional powers and resolvent integral operators**:
   defines `katoNegPower`, `balakrishnanPower`, `katoResolvent`, and `katoStepResolvent` for an
   arbitrary resolvent family `R : ℝ → E →L[ℝ] E` on a real normed space, proves the eigenvector
   reproduction theorems on `(s + κ)⁻¹`-eigenvectors of `R`, and establishes closed convex cone
   invariance (`integral_mem_closed_convexCone`, `katoNegPower_mem_cone`,
   `katoResolvent_mem_cone`, `katoStepResolvent_mem_cone`).
4. **Contraction semigroup cone invariance and backward-Euler bridge**:
   combines `StronglyContinuousSemigroup.mapsTo_convexCone_iff_mapsTo_resolvent` and
   `ContractionSemigroup.tendsto_backwardEuler_pos` to deduce simultaneous semigroup cone
   invariance, backward-Euler iterate cone invariance, and strong backward-Euler convergence.
5. **Spectral domain inclusion and nontrivial witnesses**:
   proves the elementary spectral weight inequality `κ ^ (2 * α) ≤ 1 + κ ^ (2 * β)` for
   `0 ≤ κ`, `0 ≤ α ≤ β`, deduces summability inclusion for spectral Sobolev scales, and provides
   nontrivial positive and negative witnesses on `ℝ` with `ConvexCone.positive ℝ ℝ`.

## Main declarations

* `FractionalEvolution.balakrishnanConst`, `FractionalEvolution.balakrishnanConst_pos`,
  `FractionalEvolution.balakrishnanConst_one_sub`: Balakrishnan normalization constant.
* `FractionalEvolution.integrableOn_katoNegPower_scalar`,
  `FractionalEvolution.integral_katoNegPower_scalar`,
  `FractionalEvolution.integrableOn_balakrishnanPower_scalar`,
  `FractionalEvolution.integral_balakrishnanPower_scalar`: scalar Beta–Gamma identities.
* `FractionalEvolution.katoResolventKernel`, `FractionalEvolution.katoStepResolventKernel`,
  `FractionalEvolution.katoResolventKernel_pos`,
  `FractionalEvolution.katoStepResolventKernel_pos`,
  `FractionalEvolution.katoStepResolventKernel_eq_inv_mul_katoResolventKernel`,
  `FractionalEvolution.integrableOn_katoResolventKernel_div_add`,
  `FractionalEvolution.integrableOn_katoStepResolventKernel_div_add`,
  `FractionalEvolution.integral_katoResolventKernel_one_half_div_add`,
  `FractionalEvolution.integral_katoStepResolventKernel_one_half_div_add`:
  Kato resolvent kernels, positivity, integrability, and exact `α = 1 / 2` scalar identities.
* `FractionalEvolution.katoNegPower`, `FractionalEvolution.balakrishnanPower`,
  `FractionalEvolution.katoResolvent`, `FractionalEvolution.katoStepResolvent`:
  Banach-space Kato fractional powers and resolvent integral operators.
* `FractionalEvolution.katoNegPower_of_resolvent_eigen`,
  `FractionalEvolution.balakrishnanPower_of_resolvent_eigen`,
  `FractionalEvolution.katoResolvent_one_half_of_resolvent_eigen`,
  `FractionalEvolution.katoStepResolvent_one_half_of_resolvent_eigen`:
  Banach-space eigenvector reproduction theorems.
* `FractionalEvolution.integral_mem_closed_convexCone`,
  `FractionalEvolution.katoNegPower_mem_cone`,
  `FractionalEvolution.katoResolvent_mem_cone`,
  `FractionalEvolution.katoStepResolvent_mem_cone`:
  closed convex cone invariance for Bochner integrals and Kato operators.
* `TauCeti.Semigroups.ContractionSemigroup.mapsTo_convexCone_and_tendsto_backwardEuler`:
  contraction semigroup cone invariance and backward-Euler convergence bridge.
* `FractionalEvolution.rpow_two_mul_le_one_add_rpow_two_mul`,
  `FractionalEvolution.summable_spectral_rpow_of_le`: spectral domain inclusion.
* `FractionalEvolution.exists_katoPower_and_cone_invariance_witness`:
  nontrivial positive and negative witnesses on `ℝ`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace FractionalEvolution

/-! ### 1. Balakrishnan normalization constant and scalar Beta–Gamma identities -/

section BalakrishnanScalar

/-- The Balakrishnan–Kato normalization constant `sin (π α) / π`. -/
def balakrishnanConst (α : ℝ) : ℝ :=
  Real.sin (Real.pi * α) / Real.pi

/-- Definitional equality for `balakrishnanConst α`. -/
theorem balakrishnanConst_def (α : ℝ) :
    balakrishnanConst α = Real.sin (Real.pi * α) / Real.pi := by
  rw [balakrishnanConst]

/-- At `α = 1 / 2`, the Balakrishnan normalization constant equals `π⁻¹`. -/
theorem balakrishnanConst_one_half :
    balakrishnanConst (1 / 2) = Real.pi⁻¹ := by
  rw [balakrishnanConst, mul_one_div, Real.sin_pi_div_two, one_div]

/-- For `0 < α < 1`, `balakrishnanConst α` is strictly positive. -/
theorem balakrishnanConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < balakrishnanConst α := by
  rw [balakrishnanConst]
  have hsin : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  exact div_pos hsin Real.pi_pos

/-- Reflection symmetry `balakrishnanConst (1 - α) = balakrishnanConst α`. -/
theorem balakrishnanConst_one_sub (α : ℝ) :
    balakrishnanConst (1 - α) = balakrishnanConst α := by
  rw [balakrishnanConst, balakrishnanConst, mul_sub, mul_one, Real.sin_pi_sub]

/-- For `0 < α < 1` and `0 < κ`, the scalar Kato negative-power integrand `s ^ (-α) / (s + κ)` is
integrable on `Set.Ioi 0`. -/
theorem integrableOn_katoNegPower_scalar {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-α) / (s + κ)) (Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_div_add (1 - α) κ (by linarith) (by linarith) hκ
  simpa only [show (1 - α) - 1 = -α by ring] using h

/-- **Scalar Kato negative-power Beta–Gamma identity**: for `0 < α < 1` and `0 < κ`,
`balakrishnanConst α * ∫ s in Ioi 0, s ^ (-α) / (s + κ) = κ ^ (-α)`. -/
theorem integral_katoNegPower_scalar {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) :
    balakrishnanConst α * ∫ s in Ioi (0 : ℝ), s ^ (-α) / (s + κ) = κ ^ (-α) := by
  have h := TauCeti.integral_rpow_div_add (1 - α) κ (by linarith) (by linarith) hκ
  rw [show (1 - α) - 1 = -α by ring] at h
  rw [h, ← balakrishnanConst_one_sub α, balakrishnanConst]
  have hsin : Real.sin (Real.pi * (1 - α)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- For `0 < α < 1` and `0 < κ`, the scalar Balakrishnan positive-power integrand
`s ^ (α - 1) * (κ / (s + κ))` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_balakrishnanPower_scalar {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hκ : 0 < κ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (κ / (s + κ))) (Ioi 0) := by
  have h := (TauCeti.integrableOn_rpow_div_add α κ hα0 hα1 hκ).const_mul κ
  exact h.congr (ae_of_all _ fun s ↦ by ring)

/-- **Scalar Balakrishnan positive-power Beta–Gamma identity**: for `0 < α < 1` and `0 < κ`,
`balakrishnanConst α * ∫ s in Ioi 0, s ^ (α - 1) * (κ / (s + κ)) = κ ^ α`. -/
theorem integral_balakrishnanPower_scalar {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) :
    balakrishnanConst α * ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (κ / (s + κ)) = κ ^ α := by
  have heq : (∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (κ / (s + κ))) =
      κ * ∫ s in Ioi (0 : ℝ), s ^ (α - 1) / (s + κ) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [heq, TauCeti.integral_rpow_div_add α κ hα0 hα1 hκ, balakrishnanConst]
  have hsin : Real.sin (Real.pi * α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hκpow : κ * κ ^ (α - 1) = κ ^ α := by
    rw [Real.rpow_sub_one hκ.ne', mul_div_cancel₀ _ hκ.ne']
  calc
    Real.sin (Real.pi * α) / Real.pi * (κ * (κ ^ (α - 1) * (Real.pi / Real.sin (Real.pi * α))))
        = κ * κ ^ (α - 1) := by field_simp
    _ = κ ^ α := hκpow

end BalakrishnanScalar

/-! ### 2. Kato resolvent kernel and step resolvent kernel -/

section KatoKernel

/-- The **Kato resolvent kernel** for fractional exponent `α` and spectral parameter `lam`:
`katoResolventKernel α lam s = (sin (π α) / π) * s ^ α / (lam² + 2 lam s^α cos (π α) + s^(2α))`. -/
def katoResolventKernel (α lam s : ℝ) : ℝ :=
  balakrishnanConst α * s ^ α /
    (lam ^ 2 + 2 * lam * s ^ α * Real.cos (Real.pi * α) + s ^ (2 * α))

/-- Definitional equality for `katoResolventKernel α lam s`. -/
theorem katoResolventKernel_def (α lam s : ℝ) :
    katoResolventKernel α lam s =
      balakrishnanConst α * s ^ α /
        (lam ^ 2 + 2 * lam * s ^ α * Real.cos (Real.pi * α) + s ^ (2 * α)) := by
  rw [katoResolventKernel]

/-- The **Kato backward-Euler step resolvent kernel** for fractional exponent `α` and step size `τ`:
`katoStepResolventKernel α τ s = (sin (π α) / π) * (τ s^α) / (1 + 2 τ s^α cos (π α) + τ² s^(2α))`.
-/
def katoStepResolventKernel (α τ s : ℝ) : ℝ :=
  balakrishnanConst α * (τ * s ^ α) /
    (1 + 2 * τ * s ^ α * Real.cos (Real.pi * α) + τ ^ 2 * s ^ (2 * α))

/-- Definitional equality for `katoStepResolventKernel α τ s`. -/
theorem katoStepResolventKernel_def (α τ s : ℝ) :
    katoStepResolventKernel α τ s =
      balakrishnanConst α * (τ * s ^ α) /
        (1 + 2 * τ * s ^ α * Real.cos (Real.pi * α) + τ ^ 2 * s ^ (2 * α)) := by
  rw [katoStepResolventKernel]

private theorem katoResolventDenom_eq_sum_sq {α lam s : ℝ} (hs : 0 ≤ s) :
    lam ^ 2 + 2 * lam * s ^ α * Real.cos (Real.pi * α) + s ^ (2 * α) =
      (lam + s ^ α * Real.cos (Real.pi * α)) ^ 2 + (s ^ α * Real.sin (Real.pi * α)) ^ 2 := by
  have h2α : s ^ (2 * α) = (s ^ α) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hs, Real.rpow_two]
  rw [h2α]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * α)
  nlinarith

private theorem katoResolventDenom_ge_sq_sin {α lam s : ℝ} (hs : 0 ≤ s) :
    (s ^ α * Real.sin (Real.pi * α)) ^ 2 ≤
      lam ^ 2 + 2 * lam * s ^ α * Real.cos (Real.pi * α) + s ^ (2 * α) := by
  rw [katoResolventDenom_eq_sum_sq hs]
  linarith [sq_nonneg (lam + s ^ α * Real.cos (Real.pi * α))]

/-- For `0 < α < 1` and `0 < s`, `katoResolventKernel α lam s` is strictly positive (for every
real spectral parameter `lam`). -/
theorem katoResolventKernel_pos {α lam s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    0 < katoResolventKernel α lam s := by
  rw [katoResolventKernel]
  have hsin : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  have hnum : 0 < balakrishnanConst α * s ^ α :=
    mul_pos (balakrishnanConst_pos hα0 hα1) (Real.rpow_pos_of_pos hs α)
  have hden : 0 < lam ^ 2 + 2 * lam * s ^ α * Real.cos (Real.pi * α) + s ^ (2 * α) :=
    lt_of_lt_of_le (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hs α) hsin))
      (katoResolventDenom_ge_sq_sin hs.le)
  exact div_pos hnum hden

/-- Uniform domination bound for the Kato resolvent kernel: for `0 < α < 1` and `0 < s`,
`katoResolventKernel α lam s ≤ (π * sin (π α))⁻¹ * s ^ (-α)`. -/
theorem katoResolventKernel_le_rpow_neg {α lam s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    katoResolventKernel α lam s ≤ (Real.pi * Real.sin (Real.pi * α))⁻¹ * s ^ (-α) := by
  rw [katoResolventKernel]
  have hsin : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hnum : 0 ≤ balakrishnanConst α * s ^ α :=
    mul_nonneg (balakrishnanConst_pos hα0 hα1).le hsα.le
  have hsq : 0 < (s ^ α * Real.sin (Real.pi * α)) ^ 2 := sq_pos_of_pos (mul_pos hsα hsin)
  refine (div_le_div_of_nonneg_left hnum hsq (katoResolventDenom_ge_sq_sin hs.le)).trans_eq ?_
  rw [balakrishnanConst, Real.rpow_neg hs.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsin' : Real.sin (Real.pi * α) ≠ 0 := hsin.ne'
  have hsα' : s ^ α ≠ 0 := hsα.ne'
  field_simp

/-- Scaling identity relating the step resolvent kernel and the Kato resolvent kernel: for `τ ≠ 0`,
`katoStepResolventKernel α τ s = τ⁻¹ * katoResolventKernel α τ⁻¹ s`. -/
theorem katoStepResolventKernel_eq_inv_mul_katoResolventKernel {α τ s : ℝ} (hτ : τ ≠ 0) :
    katoStepResolventKernel α τ s = τ⁻¹ * katoResolventKernel α τ⁻¹ s := by
  rw [katoStepResolventKernel, katoResolventKernel]
  field_simp

/-- For `0 < α < 1`, `0 < τ`, and `0 < s`, `katoStepResolventKernel α τ s` is strictly positive. -/
theorem katoStepResolventKernel_pos {α τ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ)
    (hs : 0 < s) :
    0 < katoStepResolventKernel α τ s := by
  rw [katoStepResolventKernel_eq_inv_mul_katoResolventKernel hτ.ne']
  exact mul_pos (inv_pos.mpr hτ) (katoResolventKernel_pos hα0 hα1 hs)

/-- For `0 < α < 1` and `0 < κ`, `s ↦ katoResolventKernel α lam s / (s + κ)` is integrable on
`Set.Ioi 0`. -/
theorem integrableOn_katoResolventKernel_div_add {α lam κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hκ : 0 < κ) :
    IntegrableOn (fun s : ℝ ↦ katoResolventKernel α lam s / (s + κ)) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun s : ℝ ↦ (Real.pi * Real.sin (Real.pi * α))⁻¹ * (s ^ (-α) / (s + κ))) (Ioi 0) :=
    (integrableOn_katoNegPower_scalar hα0 hα1 hκ).const_mul _
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ katoResolventKernel α lam s / (s + κ))
      (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ katoResolventKernel α lam s / (s + κ)) (Ioi 0) := by
      intro s hs
      have hs0 : 0 < s := hs
      have hsin : 0 < Real.sin (Real.pi * α) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
      have hden : lam ^ 2 + 2 * lam * s ^ α * Real.cos (Real.pi * α) + s ^ (2 * α) ≠ 0 :=
        (lt_of_lt_of_le (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hs0 α) hsin))
          (katoResolventDenom_ge_sq_sin hs0.le)).ne'
      have hsk : s + κ ≠ 0 := (add_pos hs0 hκ).ne'
      have hr1 : ContinuousAt (fun x : ℝ ↦ x ^ α) s :=
        continuousAt_id.rpow continuousAt_const (Or.inl hs0.ne')
      have hr2 : ContinuousAt (fun x : ℝ ↦ x ^ (2 * α)) s :=
        continuousAt_id.rpow continuousAt_const (Or.inl hs0.ne')
      have hker : ContinuousAt (fun x : ℝ ↦ katoResolventKernel α lam x) s := by
        unfold katoResolventKernel
        exact (continuousAt_const.mul hr1).div
          ((continuousAt_const.add ((continuousAt_const.mul hr1).mul continuousAt_const)).add hr2)
          hden
      exact (hker.div (continuousAt_id.add continuousAt_const) hsk).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hsk : 0 < s + κ := add_pos hs hκ
  have hpos : 0 ≤ katoResolventKernel α lam s / (s + κ) :=
    div_nonneg (katoResolventKernel_pos hα0 hα1 hs).le hsk.le
  rw [Real.norm_of_nonneg hpos, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (katoResolventKernel_le_rpow_neg hα0 hα1 hs) hsk.le

/-- For `0 < α < 1`, `0 < τ`, and `0 < κ`, `s ↦ katoStepResolventKernel α τ s / (s + κ)` is
integrable on `Set.Ioi 0`. -/
theorem integrableOn_katoStepResolventKernel_div_add {α τ κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : 0 < τ) (hκ : 0 < κ) :
    IntegrableOn (fun s : ℝ ↦ katoStepResolventKernel α τ s / (s + κ)) (Ioi 0) := by
  have h := (integrableOn_katoResolventKernel_div_add (lam := τ⁻¹) hα0 hα1 hκ).const_mul τ⁻¹
  exact h.congr (ae_of_all _ fun s ↦ by
    dsimp only
    rw [katoStepResolventKernel_eq_inv_mul_katoResolventKernel hτ.ne', mul_div_assoc])

/-- Explicit form of the Kato resolvent kernel at `α = 1 / 2`:
`katoResolventKernel (1 / 2) lam s = √s / (π * (lam ^ 2 + s))`. -/
theorem katoResolventKernel_one_half (lam s : ℝ) :
    katoResolventKernel (1 / 2) lam s = Real.sqrt s / (Real.pi * (lam ^ 2 + s)) := by
  rw [katoResolventKernel, balakrishnanConst_one_half, ← Real.sqrt_eq_rpow,
    mul_one_div, Real.cos_pi_div_two, mul_zero, add_zero,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  field_simp

private theorem integral_sq_div_sq_add_sq_sq {lam : ℝ} (hlam : 0 < lam) :
    ∫ u in Ioi (0 : ℝ), u ^ 2 / (u ^ 2 + lam ^ 2) ^ 2 = Real.pi / (4 * lam) := by
  have hbeta := TauCeti.integral_rpow_mul_one_add_sq_rpow (r := 4) (s := 3)
    (by norm_num) (by norm_num)
  have hbase : ∫ y in Ioi (0 : ℝ), y ^ 2 / (1 + y ^ 2) ^ 2 = Real.pi / 4 := by
    have heq : (∫ y in Ioi (0 : ℝ), y ^ 2 / (1 + y ^ 2) ^ 2) =
        ∫ y in Ioi (0 : ℝ), y ^ ((3 : ℝ) - 1) * (1 + y ^ 2) ^ (-(4 : ℝ) / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
        show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, div_eq_mul_inv]
    rw [heq, hbeta, show (4 - 3 : ℝ) / 2 = 1 / 2 by norm_num, ProbabilityTheory.beta,
      show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
      show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    nlinarith
  have hscale := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ 2 / (u ^ 2 + lam ^ 2) ^ 2) 0 hlam
  rw [mul_zero, smul_eq_mul] at hscale
  have hrew : (∫ y in Ioi (0 : ℝ), (lam * y) ^ 2 / ((lam * y) ^ 2 + lam ^ 2) ^ 2) =
      lam ^ (-2 : ℤ) * ∫ y in Ioi (0 : ℝ), y ^ 2 / (1 + y ^ 2) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hlam' : lam ≠ 0 := hlam.ne'
    rw [zpow_neg, zpow_two]
    field_simp
    ring
  rw [hrew, hbase] at hscale
  have hlam' : lam ≠ 0 := hlam.ne'
  have hres := congr_arg (lam * ·) hscale
  rw [mul_inv_cancel_left₀ hlam'] at hres
  rw [← hres, zpow_neg, zpow_two]
  field_simp

/-- **Exact `α = 1 / 2` scalar Kato resolvent identity**: for `0 < lam` and `0 < κ`,
`∫ s in Ioi 0, katoResolventKernel (1 / 2) lam s / (s + κ) = (lam + √κ)⁻¹`. -/
theorem integral_katoResolventKernel_one_half_div_add {lam κ : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) :
    ∫ s in Ioi (0 : ℝ), katoResolventKernel (1 / 2) lam s / (s + κ) = (lam + Real.sqrt κ)⁻¹ := by
  have hsub := integral_comp_rpow_Ioi
    (fun s : ℝ ↦ katoResolventKernel (1 / 2) lam s / (s + κ)) two_ne_zero
  have hr : (∫ s in Ioi (0 : ℝ), katoResolventKernel (1 / 2) lam s / (s + κ)) =
      (2 / Real.pi) * ∫ u in Ioi (0 : ℝ), u ^ 2 / ((u ^ 2 + lam ^ 2) * (u ^ 2 + κ)) := by
    rw [← hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [Real.rpow_two, katoResolventKernel_one_half, Real.sqrt_sq hu.le,
      abs_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd1 : lam ^ 2 + u ^ 2 ≠ 0 := by positivity
    have hd2 : u ^ 2 + κ ≠ 0 := by positivity
    field_simp
    ring
  rw [hr]
  let r : ℝ := Real.sqrt κ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hκ
  have hr_sq : r ^ 2 = κ := Real.sq_sqrt hκ.le
  by_cases hEq : lam ^ 2 = κ
  · have hrlam : r = lam := by
      have hsq : r ^ 2 = lam ^ 2 := by rw [hr_sq, hEq]
      nlinarith [hr_pos, hlam]
    have hint : (∫ u in Ioi (0 : ℝ), u ^ 2 / ((u ^ 2 + lam ^ 2) * (u ^ 2 + κ))) =
        Real.pi / (4 * lam) := by
      rw [← hEq, ← integral_sq_div_sq_add_sq_sq hlam]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      ring
    rw [hint, show Real.sqrt κ = lam from hrlam]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlam' : lam ≠ 0 := hlam.ne'
    field_simp
    ring
  · have hdiff : r ^ 2 - lam ^ 2 ≠ 0 := by rw [hr_sq]; exact sub_ne_zero.mpr (Ne.symm hEq)
    have hI1 := TauCeti.integrableOn_rpow_div_sq_add_sq (s := 1) (by norm_num) (by norm_num)
      hr_pos.ne'
    have hI2 := TauCeti.integrableOn_rpow_div_sq_add_sq (s := 1) (by norm_num) (by norm_num)
      hlam.ne'
    have hsplit : (∫ u in Ioi (0 : ℝ), u ^ 2 / ((u ^ 2 + lam ^ 2) * (u ^ 2 + κ))) =
        (r ^ 2 / (r ^ 2 - lam ^ 2)) *
            (∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) / (u ^ 2 + r ^ 2)) -
          (lam ^ 2 / (r ^ 2 - lam ^ 2)) *
            (∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) / (u ^ 2 + lam ^ 2)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hI1.const_mul _) (hI2.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [sub_self, Real.rpow_zero, ← hr_sq]
      have hd1 : u ^ 2 + lam ^ 2 ≠ 0 := by positivity
      have hd2 : u ^ 2 + r ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [hsplit,
      TauCeti.integral_rpow_div_sq_add_sq (s := 1) (by norm_num) (by norm_num) r,
      TauCeti.integral_rpow_div_sq_add_sq (s := 1) (by norm_num) (by norm_num) lam]
    rw [abs_of_pos hr_pos, abs_of_pos hlam, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one, Real.rpow_neg_one, mul_one, Real.sin_pi_div_two, mul_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlam' : lam ≠ 0 := hlam.ne'
    have hr' : r ≠ 0 := hr_pos.ne'
    have hsum : lam + r ≠ 0 := by positivity
    have hsub' : r - lam ≠ 0 := by
      intro h0; exact hdiff (by nlinarith)
    change 2 / Real.pi *
        (r ^ 2 / (r ^ 2 - lam ^ 2) * (r⁻¹ * (Real.pi / 2)) -
          lam ^ 2 / (r ^ 2 - lam ^ 2) * (lam⁻¹ * (Real.pi / 2))) = (lam + r)⁻¹
    field_simp
    ring

/-- **Exact `α = 1 / 2` scalar Kato step resolvent identity**: for `0 < τ` and `0 < κ`,
`∫ s in Ioi 0, katoStepResolventKernel (1 / 2) τ s / (s + κ) = (1 + τ * √κ)⁻¹`. -/
theorem integral_katoStepResolventKernel_one_half_div_add {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) :
    ∫ s in Ioi (0 : ℝ), katoStepResolventKernel (1 / 2) τ s / (s + κ) =
      (1 + τ * Real.sqrt κ)⁻¹ := by
  have heq : (∫ s in Ioi (0 : ℝ), katoStepResolventKernel (1 / 2) τ s / (s + κ)) =
      τ⁻¹ * ∫ s in Ioi (0 : ℝ), katoResolventKernel (1 / 2) τ⁻¹ s / (s + κ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [katoStepResolventKernel_eq_inv_mul_katoResolventKernel hτ.ne', mul_div_assoc]
  rw [heq, integral_katoResolventKernel_one_half_div_add (inv_pos.mpr hτ) hκ]
  have hτ' : τ ≠ 0 := hτ.ne'
  have hd : 1 + τ * Real.sqrt κ ≠ 0 := by positivity
  have hd' : τ⁻¹ + Real.sqrt κ ≠ 0 := by positivity
  field_simp

end KatoKernel

/-! ### 3. Banach-space Kato fractional powers and resolvent integral operators -/

section BanachOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Kato negative fractional power** of a resolvent family `R : ℝ → E →L[ℝ] E` at exponent `α`:
`katoNegPower R α u = (sin (π α) / π) • ∫ s in Ioi 0, s ^ (-α) • R s u`. -/
def katoNegPower (R : ℝ → E →L[ℝ] E) (α : ℝ) (u : E) : E :=
  balakrishnanConst α • ∫ s in Ioi (0 : ℝ), s ^ (-α) • R s u

/-- Definitional equality for `katoNegPower R α u`. -/
theorem katoNegPower_def (R : ℝ → E →L[ℝ] E) (α : ℝ) (u : E) :
    katoNegPower R α u = balakrishnanConst α • ∫ s in Ioi (0 : ℝ), s ^ (-α) • R s u := by
  rw [katoNegPower]

/-- Applying `katoNegPower R α` to `0` yields `0`. -/
@[simp, grind =] theorem katoNegPower_zero (R : ℝ → E →L[ℝ] E) (α : ℝ) :
    katoNegPower R α 0 = 0 := by
  simp [katoNegPower]

/-- **Balakrishnan positive fractional power** of a resolvent family `R : ℝ → E →L[ℝ] E` at
exponent `α`, evaluated on `Au`:
`balakrishnanPower R α Au = (sin (π α) / π) • ∫ s in Ioi 0, s ^ (α - 1) • R s Au`. -/
def balakrishnanPower (R : ℝ → E →L[ℝ] E) (α : ℝ) (Au : E) : E :=
  balakrishnanConst α • ∫ s in Ioi (0 : ℝ), s ^ (α - 1) • R s Au

/-- Definitional equality for `balakrishnanPower R α Au`. -/
theorem balakrishnanPower_def (R : ℝ → E →L[ℝ] E) (α : ℝ) (Au : E) :
    balakrishnanPower R α Au =
      balakrishnanConst α • ∫ s in Ioi (0 : ℝ), s ^ (α - 1) • R s Au := by
  rw [balakrishnanPower]

/-- Applying `balakrishnanPower R α` to `0` yields `0`. -/
@[simp, grind =] theorem balakrishnanPower_zero (R : ℝ → E →L[ℝ] E) (α : ℝ) :
    balakrishnanPower R α 0 = 0 := by
  simp [balakrishnanPower]

/-- **Kato fractional resolvent** `(lam + A ^ α)⁻¹` defined by the Kato integral representation:
`katoResolvent R α lam u = ∫ s in Ioi 0, katoResolventKernel α lam s • R s u`. -/
def katoResolvent (R : ℝ → E →L[ℝ] E) (α lam : ℝ) (u : E) : E :=
  ∫ s in Ioi (0 : ℝ), katoResolventKernel α lam s • R s u

/-- Definitional equality for `katoResolvent R α lam u`. -/
theorem katoResolvent_def (R : ℝ → E →L[ℝ] E) (α lam : ℝ) (u : E) :
    katoResolvent R α lam u = ∫ s in Ioi (0 : ℝ), katoResolventKernel α lam s • R s u := by
  rw [katoResolvent]

/-- Applying `katoResolvent R α lam` to `0` yields `0`. -/
@[simp, grind =] theorem katoResolvent_zero (R : ℝ → E →L[ℝ] E) (α lam : ℝ) :
    katoResolvent R α lam 0 = 0 := by
  simp [katoResolvent]

/-- **Kato backward-Euler step resolvent** `(I + τ A ^ α)⁻¹` defined by the Kato step kernel:
`katoStepResolvent R α τ u = ∫ s in Ioi 0, katoStepResolventKernel α τ s • R s u`. -/
def katoStepResolvent (R : ℝ → E →L[ℝ] E) (α τ : ℝ) (u : E) : E :=
  ∫ s in Ioi (0 : ℝ), katoStepResolventKernel α τ s • R s u

/-- Definitional equality for `katoStepResolvent R α τ u`. -/
theorem katoStepResolvent_def (R : ℝ → E →L[ℝ] E) (α τ : ℝ) (u : E) :
    katoStepResolvent R α τ u = ∫ s in Ioi (0 : ℝ), katoStepResolventKernel α τ s • R s u := by
  rw [katoStepResolvent]

/-- Applying `katoStepResolvent R α τ` to `0` yields `0`. -/
@[simp, grind =] theorem katoStepResolvent_zero (R : ℝ → E →L[ℝ] E) (α τ : ℝ) :
    katoStepResolvent R α τ 0 = 0 := by
  simp [katoStepResolvent]

/-- Scaling identity relating `katoStepResolvent` and `katoResolvent` for any `τ ≠ 0`. -/
theorem katoStepResolvent_eq_inv_smul_katoResolvent (R : ℝ → E →L[ℝ] E) (α : ℝ) {τ : ℝ}
    (hτ : τ ≠ 0) (u : E) :
    katoStepResolvent R α τ u = τ⁻¹ • katoResolvent R α τ⁻¹ u := by
  rw [katoStepResolvent, katoResolvent, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [katoStepResolventKernel_eq_inv_mul_katoResolventKernel hτ, mul_smul]

/-- Scalar homogeneity of `katoNegPower`. -/
theorem katoNegPower_smul (R : ℝ → E →L[ℝ] E) (α c : ℝ) (u : E) :
    katoNegPower R α (c • u) = c • katoNegPower R α u := by
  rw [katoNegPower, katoNegPower, smul_comm c (balakrishnanConst α)]
  congr 1
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [map_smul, smul_comm]

/-- Scalar homogeneity of `balakrishnanPower`. -/
theorem balakrishnanPower_smul (R : ℝ → E →L[ℝ] E) (α c : ℝ) (Au : E) :
    balakrishnanPower R α (c • Au) = c • balakrishnanPower R α Au := by
  rw [balakrishnanPower, balakrishnanPower, smul_comm c (balakrishnanConst α)]
  congr 1
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [map_smul, smul_comm]

/-- Scalar homogeneity of `katoResolvent`. -/
theorem katoResolvent_smul (R : ℝ → E →L[ℝ] E) (α lam c : ℝ) (u : E) :
    katoResolvent R α lam (c • u) = c • katoResolvent R α lam u := by
  rw [katoResolvent, katoResolvent, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [map_smul, smul_comm]

/-- Scalar homogeneity of `katoStepResolvent`. -/
theorem katoStepResolvent_smul (R : ℝ → E →L[ℝ] E) (α τ c : ℝ) (u : E) :
    katoStepResolvent R α τ (c • u) = c • katoStepResolvent R α τ u := by
  rw [katoStepResolvent, katoStepResolvent, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [map_smul, smul_comm]

variable [CompleteSpace E]

/-- **Banach-space Kato negative-power eigenvector theorem**: if `φ : E` satisfies
`R s φ = (s + κ)⁻¹ • φ` for all `s > 0`, with `0 < α < 1` and `0 < κ`, then
`katoNegPower R α φ = κ ^ (-α) • φ`. -/
theorem katoNegPower_of_resolvent_eigen {R : ℝ → E →L[ℝ] E} {α κ : ℝ} {φ : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (heig : ∀ s : ℝ, 0 < s → R s φ = (s + κ)⁻¹ • φ) :
    katoNegPower R α φ = κ ^ (-α) • φ := by
  rw [katoNegPower]
  have hint : (∫ s in Ioi (0 : ℝ), s ^ (-α) • R s φ) =
      (∫ s in Ioi (0 : ℝ), s ^ (-α) / (s + κ)) • φ := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [heig s hs, smul_smul, div_eq_mul_inv]
  rw [hint, smul_smul, integral_katoNegPower_scalar hα0 hα1 hκ]

/-- **Banach-space Balakrishnan positive-power eigenvector theorem**: if `φ : E` satisfies
`R s φ = (s + κ)⁻¹ • φ` for all `s > 0`, with `0 < α < 1` and `0 < κ`, then
`balakrishnanPower R α (κ • φ) = κ ^ α • φ`. -/
theorem balakrishnanPower_of_resolvent_eigen {R : ℝ → E →L[ℝ] E} {α κ : ℝ} {φ : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (heig : ∀ s : ℝ, 0 < s → R s φ = (s + κ)⁻¹ • φ) :
    balakrishnanPower R α (κ • φ) = κ ^ α • φ := by
  rw [balakrishnanPower]
  have hint : (∫ s in Ioi (0 : ℝ), s ^ (α - 1) • R s (κ • φ)) =
      (∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (κ / (s + κ))) • φ := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [map_smul, heig s hs, smul_smul, smul_smul, div_eq_mul_inv, mul_assoc]
  rw [hint, smul_smul, integral_balakrishnanPower_scalar hα0 hα1 hκ]

/-- **Banach-space `α = 1 / 2` Kato resolvent eigenvector theorem**: if `R s φ = (s + κ)⁻¹ • φ`
for all `s > 0`, with `0 < lam` and `0 < κ`, then
`katoResolvent R (1 / 2) lam φ = (lam + √κ)⁻¹ • φ`. -/
theorem katoResolvent_one_half_of_resolvent_eigen {R : ℝ → E →L[ℝ] E} {lam κ : ℝ} {φ : E}
    (hlam : 0 < lam) (hκ : 0 < κ)
    (heig : ∀ s : ℝ, 0 < s → R s φ = (s + κ)⁻¹ • φ) :
    katoResolvent R (1 / 2) lam φ = (lam + Real.sqrt κ)⁻¹ • φ := by
  rw [katoResolvent]
  have hint : (∫ s in Ioi (0 : ℝ), katoResolventKernel (1 / 2) lam s • R s φ) =
      (∫ s in Ioi (0 : ℝ), katoResolventKernel (1 / 2) lam s / (s + κ)) • φ := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [heig s hs, smul_smul, ← div_eq_mul_inv]
  rw [hint, integral_katoResolventKernel_one_half_div_add hlam hκ]

/-- **Banach-space `α = 1 / 2` Kato step resolvent eigenvector theorem**: if
`R s φ = (s + κ)⁻¹ • φ` for all `s > 0`, with `0 < τ` and `0 < κ`, then
`katoStepResolvent R (1 / 2) τ φ = (1 + τ * √κ)⁻¹ • φ`. -/
theorem katoStepResolvent_one_half_of_resolvent_eigen {R : ℝ → E →L[ℝ] E} {τ κ : ℝ} {φ : E}
    (hτ : 0 < τ) (hκ : 0 < κ)
    (heig : ∀ s : ℝ, 0 < s → R s φ = (s + κ)⁻¹ • φ) :
    katoStepResolvent R (1 / 2) τ φ = (1 + τ * Real.sqrt κ)⁻¹ • φ := by
  rw [katoStepResolvent]
  have hint : (∫ s in Ioi (0 : ℝ), katoStepResolventKernel (1 / 2) τ s • R s φ) =
      (∫ s in Ioi (0 : ℝ), katoStepResolventKernel (1 / 2) τ s / (s + κ)) • φ := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [heig s hs, smul_smul, ← div_eq_mul_inv]
  rw [hint, integral_katoStepResolventKernel_one_half_div_add hτ hκ]

end BanachOperators

/-! ### 4. Closed convex cone invariance for Bochner integrals and Kato operators -/

section ConeInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Closed convex cone invariance of Bochner integrals**: if `K : ConvexCone ℝ E` is nonempty
and closed, `f` is integrable on `s`, and `f x ∈ K` for `μ.restrict s`-a.e. `x`, then
`∫ x in s, f x ∂μ ∈ K`. -/
theorem integral_mem_closed_convexCone {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {s : Set α} {K : ConvexCone ℝ E} (hK : (K : Set E).Nonempty) (hKc : IsClosed (K : Set E))
    {f : α → E} (hf_int : IntegrableOn f s μ) (hf_mem : ∀ᵐ x ∂μ.restrict s, f x ∈ K) :
    (∫ x in s, f x ∂μ) ∈ K := by
  by_contra hy
  obtain ⟨φ, c, hφK, hcy⟩ := geometric_hahn_banach_closed_point K.convex hKc hy
  have hc_pos : 0 < c := by
    simpa only [ContinuousLinearMap.map_zero] using
      hφK 0 (ConvexCone.Pointed.of_nonempty_of_isClosed hK hKc)
  have hφ_nonpos : ∀ z ∈ K, φ z ≤ 0 := fun z hz ↦ by
    by_contra hφz
    push Not at hφz
    have hcz := hφK (((|c| + 1) / φ z) • z) (K.smul_mem (div_pos (by positivity) hφz) hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφz.ne'] at hcz
    linarith [le_abs_self c]
  have hφ_int : Integrable (fun x ↦ φ (f x)) (μ.restrict s) :=
    φ.integrable_comp hf_int.integrable
  have hae : ∀ᵐ x ∂μ.restrict s, φ (f x) ≤ 0 :=
    hf_mem.mono fun x hx ↦ hφ_nonpos (f x) hx
  have hint_le : (∫ x in s, φ (f x) ∂μ) ≤ 0 := by
    simpa using integral_mono_ae hφ_int (integrable_zero _ _ _) hae
  have hφy : φ (∫ x in s, f x ∂μ) ≤ 0 := by
    rwa [← φ.integral_comp_comm hf_int.integrable]
  linarith

/-- **Closed convex cone invariance for `katoNegPower`**: if `K` is a closed convex cone,
`0 < α < 1`, `R s u ∈ K` for all `s > 0`, and `s ↦ s ^ (-α) • R s u` is integrable on `Ioi 0`,
then `katoNegPower R α u ∈ K`. -/
theorem katoNegPower_mem_cone {R : ℝ → E →L[ℝ] E} {α : ℝ} {u : E} {K : ConvexCone ℝ E}
    (hKc : IsClosed (K : Set E)) (hα0 : 0 < α) (hα1 : α < 1)
    (hRu : ∀ s : ℝ, 0 < s → R s u ∈ K)
    (hint : IntegrableOn (fun s : ℝ ↦ s ^ (-α) • R s u) (Ioi 0)) :
    katoNegPower R α u ∈ K := by
  have hK : (K : Set E).Nonempty := ⟨R 1 u, hRu 1 zero_lt_one⟩
  have hmem : (∫ s in Ioi (0 : ℝ), s ^ (-α) • R s u) ∈ K :=
    integral_mem_closed_convexCone hK hKc hint <|
      (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
        K.smul_mem (Real.rpow_pos_of_pos hs (-α)) (hRu s hs)
  rw [katoNegPower]
  exact K.smul_mem (balakrishnanConst_pos hα0 hα1) hmem

/-- **Closed convex cone invariance for `katoResolvent`**: if `K` is a closed convex cone,
`0 < α < 1`, `R s u ∈ K` for all `s > 0`, and `s ↦ katoResolventKernel α lam s • R s u` is
integrable on `Ioi 0`, then `katoResolvent R α lam u ∈ K`. -/
theorem katoResolvent_mem_cone {R : ℝ → E →L[ℝ] E} {α lam : ℝ} {u : E} {K : ConvexCone ℝ E}
    (hKc : IsClosed (K : Set E)) (hα0 : 0 < α) (hα1 : α < 1)
    (hRu : ∀ s : ℝ, 0 < s → R s u ∈ K)
    (hint : IntegrableOn (fun s : ℝ ↦ katoResolventKernel α lam s • R s u) (Ioi 0)) :
    katoResolvent R α lam u ∈ K := by
  have hK : (K : Set E).Nonempty := ⟨R 1 u, hRu 1 zero_lt_one⟩
  rw [katoResolvent]
  exact integral_mem_closed_convexCone hK hKc hint <|
    (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
      K.smul_mem (katoResolventKernel_pos hα0 hα1 hs) (hRu s hs)

/-- **Closed convex cone invariance for `katoStepResolvent`**: if `K` is a closed convex cone,
`0 < α < 1`, `0 < τ`, `R s u ∈ K` for all `s > 0`, and
`s ↦ katoStepResolventKernel α τ s • R s u` is integrable on `Ioi 0`, then
`katoStepResolvent R α τ u ∈ K`. -/
theorem katoStepResolvent_mem_cone {R : ℝ → E →L[ℝ] E} {α τ : ℝ} {u : E} {K : ConvexCone ℝ E}
    (hKc : IsClosed (K : Set E)) (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ)
    (hRu : ∀ s : ℝ, 0 < s → R s u ∈ K)
    (hint : IntegrableOn (fun s : ℝ ↦ katoStepResolventKernel α τ s • R s u) (Ioi 0)) :
    katoStepResolvent R α τ u ∈ K := by
  have hK : (K : Set E).Nonempty := ⟨R 1 u, hRu 1 zero_lt_one⟩
  rw [katoStepResolvent]
  exact integral_mem_closed_convexCone hK hKc hint <|
    (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
      K.smul_mem (katoStepResolventKernel_pos hα0 hα1 hτ hs) (hRu s hs)

end ConeInvariance

/-! ### 5. Spectral domain inclusion -/

section SpectralDomain

/-- Elementary spectral weight comparison: for `0 ≤ κ` and `0 ≤ α ≤ β`,
`κ ^ (2 * α) ≤ 1 + κ ^ (2 * β)`. -/
theorem rpow_two_mul_le_one_add_rpow_two_mul {κ α β : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (hαβ : α ≤ β) :
    κ ^ (2 * α) ≤ 1 + κ ^ (2 * β) := by
  rcases le_or_gt κ 1 with hκ1 | hκ1
  · have hle : κ ^ (2 * α) ≤ 1 := Real.rpow_le_one hκ hκ1 (by linarith)
    linarith [Real.rpow_nonneg hκ (2 * β)]
  · have hle : κ ^ (2 * α) ≤ κ ^ (2 * β) :=
      Real.rpow_le_rpow_of_exponent_le hκ1.le (by linarith)
    linarith

/-- **Spectral domain inclusion**: for a family of nonnegative spectral weights `κ : ι → ℝ` and
vector coefficients `c : ι → E`, if `∑' i, ‖c i‖ ^ 2` and `∑' i, κ i ^ (2 * β) * ‖c i‖ ^ 2` are
summable with `0 ≤ α ≤ β`, then `∑' i, κ i ^ (2 * α) * ‖c i‖ ^ 2` is summable. -/
theorem summable_spectral_rpow_of_le {ι E : Type*} [SeminormedAddCommGroup E]
    {κ : ι → ℝ} {c : ι → E} {α β : ℝ} (hκ : ∀ i, 0 ≤ κ i) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hc : Summable fun i ↦ ‖c i‖ ^ 2)
    (hβ : Summable fun i ↦ κ i ^ (2 * β) * ‖c i‖ ^ 2) :
    Summable fun i ↦ κ i ^ (2 * α) * ‖c i‖ ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hκ i) (2 * α)) (sq_nonneg _))
    (fun i ↦ ?_) (hc.add hβ)
  calc
    κ i ^ (2 * α) * ‖c i‖ ^ 2
        ≤ (1 + κ i ^ (2 * β)) * ‖c i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (rpow_two_mul_le_one_add_rpow_two_mul (hκ i) hα hαβ)
            (sq_nonneg _)
    _ = ‖c i‖ ^ 2 + κ i ^ (2 * β) * ‖c i‖ ^ 2 := by ring

end SpectralDomain

/-! ### 6. Domain-authentic non-vacuity witnesses -/

section Witnesses

/-- Nontrivial positive and negative witnesses on `ℝ` with resolvent family
`R s = (s + 4)⁻¹ • id` and the closed positive cone `K = ConvexCone.positive ℝ ℝ`:
all Kato fractional powers and `α = 1 / 2` resolvents evaluate explicitly on `u = 1` and `u = 4`,
map positive elements into `K`, and map `-1` outside `K`. -/
theorem exists_katoPower_and_cone_invariance_witness :
    ∃ (R : ℝ → ℝ →L[ℝ] ℝ) (K : ConvexCone ℝ ℝ),
      IsClosed (K : Set ℝ) ∧
      katoNegPower R (1 / 2) 1 = (2 : ℝ)⁻¹ ∧
      balakrishnanPower R (1 / 2) 4 = 2 ∧
      katoResolvent R (1 / 2) 1 1 = (3 : ℝ)⁻¹ ∧
      katoStepResolvent R (1 / 2) 1 1 = (3 : ℝ)⁻¹ ∧
      katoNegPower R (1 / 2) 1 ∈ K ∧
      katoResolvent R (1 / 2) 1 1 ∈ K ∧
      katoStepResolvent R (1 / 2) 1 1 ∈ K ∧
      katoNegPower R (1 / 2) (-1) ∉ K := by
  let R : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ (s + 4)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let K : ConvexCone ℝ ℝ := ConvexCone.positive ℝ ℝ
  have hKc : IsClosed (K : Set ℝ) := isClosed_Ici
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heig : ∀ (φ : ℝ) (s : ℝ), 0 < s → R s φ = (s + 4)⁻¹ • φ := fun φ s _ ↦ by
    simp [R]
  have hneg1 : katoNegPower R (1 / 2) 1 = (2 : ℝ)⁻¹ := by
    rw [katoNegPower_of_resolvent_eigen (α := 1 / 2) (κ := 4) (by norm_num) (by norm_num) h4
      (heig 1), smul_eq_mul, mul_one, Real.rpow_neg h4.le, ← Real.sqrt_eq_rpow, hsqrt4]
  have hpos4 : balakrishnanPower R (1 / 2) 4 = 2 := by
    have h4eq : (4 : ℝ) = (4 : ℝ) • (1 : ℝ) := by simp
    rw [h4eq, balakrishnanPower_of_resolvent_eigen (α := 1 / 2) (κ := 4)
      (by norm_num) (by norm_num) h4 (heig 1), smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow, hsqrt4]
  have hres1 : katoResolvent R (1 / 2) 1 1 = (3 : ℝ)⁻¹ := by
    rw [katoResolvent_one_half_of_resolvent_eigen (lam := 1) (κ := 4) zero_lt_one h4 (heig 1),
      smul_eq_mul, mul_one, hsqrt4]
    norm_num
  have hstep1 : katoStepResolvent R (1 / 2) 1 1 = (3 : ℝ)⁻¹ := by
    rw [katoStepResolvent_one_half_of_resolvent_eigen (τ := 1) (κ := 4) zero_lt_one h4 (heig 1),
      smul_eq_mul, mul_one, hsqrt4]
    norm_num
  have hneg_m1 : katoNegPower R (1 / 2) (-1) = -((2 : ℝ)⁻¹) := by
    rw [katoNegPower_of_resolvent_eigen (α := 1 / 2) (κ := 4) (by norm_num) (by norm_num) h4
      (heig (-1)), smul_eq_mul, Real.rpow_neg h4.le, ← Real.sqrt_eq_rpow, hsqrt4]
    ring
  refine ⟨R, K, hKc, hneg1, hpos4, hres1, hstep1, ?_, ?_, ?_, ?_⟩
  · change 0 ≤ katoNegPower R (1 / 2) 1; rw [hneg1]; norm_num
  · change 0 ≤ katoResolvent R (1 / 2) 1 1; rw [hres1]; norm_num
  · change 0 ≤ katoStepResolvent R (1 / 2) 1 1; rw [hstep1]; norm_num
  · change ¬ (0 ≤ katoNegPower R (1 / 2) (-1)); rw [hneg_m1]; norm_num

end Witnesses

end FractionalEvolution

/-! ### 7. Contraction semigroup cone invariance and backward-Euler convergence bridge -/

namespace TauCeti.Semigroups

section ContractionConeBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Contraction semigroup cone invariance and backward-Euler convergence**: if `S` is a
contraction semigroup on a real Banach space `E` whose generator resolvents
`R(mu, A)` leave a closed convex cone `K` invariant for every `mu > 0`, then:
1. `S.realOperator t` preserves `K` for all `t ≥ 0`;
2. every iterated backward-Euler step `(((n / t) • R(n / t, A)) ^ n)` preserves `K` for all
   `n : ℕ` and `t > 0`;
3. for every `t > 0` and `u : E`, the backward-Euler iterates converge strongly to
   `S.realOperator t u`. -/
theorem ContractionSemigroup.mapsTo_convexCone_and_tendsto_backwardEuler
    (S : ContractionSemigroup E) {K : ConvexCone ℝ E} (hKc : IsClosed (K : Set E))
    (hres : ∀ mu : ℝ, 0 < mu →
      MapsTo (LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator mu) K K) :
    (∀ t : ℝ, 0 ≤ t → MapsTo (S.realOperator t) K K) ∧
    (∀ (n : ℕ) {t : ℝ}, 0 < t →
      MapsTo ((((n : ℝ) / t) •
        LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator ((n : ℝ) / t)) ^ n)
        K K) ∧
    (∀ {t : ℝ}, 0 < t → ∀ u : E,
      Tendsto (fun n : ℕ ↦ ((((n : ℝ) / t) •
        LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator ((n : ℝ) / t)) ^ n) u)
        atTop (𝓝 (S.realOperator t u))) := by
  have hS : ∀ t : ℝ≥0, MapsTo (S.toStronglyContinuousSemigroup t) K K :=
    (S.toStronglyContinuousSemigroup.mapsTo_convexCone_iff_mapsTo_resolvent
      S.hasGrowthBound hKc).mpr (by simpa only [max_self] using hres)
  refine ⟨fun t _ u hu ↦ ?_, fun n {t} ht ↦ ?_, fun {t} ht u ↦ ?_⟩
  · rw [S.toStronglyContinuousSemigroup.realOperator_def]
    exact hS t.toNNReal hu
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro u hu
      simpa only [pow_zero, one_apply_eq_self] using hu
    · have hmu : 0 < (n : ℝ) / t := div_pos (Nat.cast_pos.mpr hn) ht
      have hstep : MapsTo (((n : ℝ) / t) •
          LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator ((n : ℝ) / t)) K K :=
        fun u hu ↦ K.smul_mem hmu (hres _ hmu hu)
      have hpow : ∀ m : ℕ, MapsTo ((((n : ℝ) / t) •
          LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator ((n : ℝ) / t)) ^ m)
          K K := by
        intro m
        induction m with
        | zero =>
          intro u hu
          simpa only [pow_zero, one_apply_eq_self] using hu
        | succ m ih =>
          intro u hu
          simpa only [pow_succ', mul_apply_eq_comp] using hstep (ih hu)
      exact hpow n
  · let t' : ℝ≥0 := ⟨t, ht.le⟩
    have ht' : 0 < t' := ht
    have ht'_coe : (t' : ℝ) = t := rfl
    have hSt : S t' u = S.realOperator t u := by
      rw [← S.toStronglyContinuousSemigroup_apply,
        ← S.toStronglyContinuousSemigroup.realOperator_coe, ht'_coe]
    simpa only [ht'_coe, hSt] using S.tendsto_backwardEuler_pos ht' u

end ContractionConeBridge

end TauCeti.Semigroups
end
end
