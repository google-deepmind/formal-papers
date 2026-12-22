module

public import PaperLib.Optimization.Nonconvex.PolarPowerFlow

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Star.Real

/-!
# Single-Phase Pi-Circuit Alternating-Current Power Flow

Reusable mathematical infrastructure for single-phase AC power flow on directed networks
`(fromNode toNode : E → V)` using the standard lumped-parameter `\Pi`-equivalent branch model:

1. **Polar voltage phasors and `\Pi`-circuit branch currents/powers (§1)**: polar phasors
   `PaperLib.Optimization.PiPowerFlow.polarPhasor` (forwarding to
   `Optimization.PolarPowerFlow.polarPhasor`), sending- and receiving-end branch currents
   `PaperLib.Optimization.PiPowerFlow.piFromCurrent` and
   `PaperLib.Optimization.PiPowerFlow.piToCurrent`, complex powers
   `PaperLib.Optimization.PiPowerFlow.piFromComplexPower` and
   `PaperLib.Optimization.PiPowerFlow.piToComplexPower`, explicit polar active/reactive power
   formulas `PaperLib.Optimization.PiPowerFlow.piFromActive`,
   `PaperLib.Optimization.PiPowerFlow.piFromReactive`,
   `PaperLib.Optimization.PiPowerFlow.piToActive`, and
   `PaperLib.Optimization.PiPowerFlow.piToReactive`, exact real/imaginary complex-power bridge
   theorems, and complex, active, and reactive branch loss identities.
2. **Nodal power balance, branch admittance matrices, and global loss balance (§2)**: edge-by-bus
   branch admittance matrices `PaperLib.Optimization.PiPowerFlow.branchAdmittanceFromMatrix` and
   `PaperLib.Optimization.PiPowerFlow.branchAdmittanceToMatrix`, nodal outgoing currents and
   complex powers `PaperLib.Optimization.PiPowerFlow.nodalPiOutCurrent` and
   `PaperLib.Optimization.PiPowerFlow.nodalPiOutComplexPower`, nodal active/reactive balance
   `PaperLib.Optimization.PiPowerFlow.nodalPiOutActive` and
   `PaperLib.Optimization.PiPowerFlow.nodalPiOutReactive` (with shunt conductances and
   susceptances), angle-shift invariance, and global active/reactive loss conservation across all
   buses under standard Lean axioms.

## Main declarations

- `PaperLib.Optimization.PiPowerFlow.polarPhasor`,
  `PaperLib.Optimization.PiPowerFlow.polarPhasor_norm`,
  `PaperLib.Optimization.PiPowerFlow.polarPhasor_normSq`,
  `PaperLib.Optimization.PiPowerFlow.polarPhasor_sub_normSq`.
- `PaperLib.Optimization.PiPowerFlow.piFromCurrent`,
  `PaperLib.Optimization.PiPowerFlow.piToCurrent`,
  `PaperLib.Optimization.PiPowerFlow.piFromComplexPower`,
  `PaperLib.Optimization.PiPowerFlow.piToComplexPower`,
  `PaperLib.Optimization.PiPowerFlow.piFromActive`,
  `PaperLib.Optimization.PiPowerFlow.piFromReactive`,
  `PaperLib.Optimization.PiPowerFlow.piToActive`,
  `PaperLib.Optimization.PiPowerFlow.piToReactive`,
  `PaperLib.Optimization.PiPowerFlow.re_piFromComplexPower_polarPhasor`,
  `PaperLib.Optimization.PiPowerFlow.im_piFromComplexPower_polarPhasor`,
  `PaperLib.Optimization.PiPowerFlow.re_piToComplexPower_polarPhasor`,
  `PaperLib.Optimization.PiPowerFlow.im_piToComplexPower_polarPhasor`,
  `PaperLib.Optimization.PiPowerFlow.piFromComplexPower_add_piToComplexPower`,
  `PaperLib.Optimization.PiPowerFlow.piFromActive_add_piToActive`,
  `PaperLib.Optimization.PiPowerFlow.piFromActive_add_piToActive_nonneg`,
  `PaperLib.Optimization.PiPowerFlow.piFromActive_add_piToActive_pos`,
  `PaperLib.Optimization.PiPowerFlow.piFromReactive_add_piToReactive`.
- `PaperLib.Optimization.PiPowerFlow.branchAdmittanceFromMatrix`,
  `PaperLib.Optimization.PiPowerFlow.branchAdmittanceToMatrix`,
  `PaperLib.Optimization.PiPowerFlow.branchAdmittanceFromMatrix_mulVec_apply`,
  `PaperLib.Optimization.PiPowerFlow.branchAdmittanceToMatrix_mulVec_apply`,
  `PaperLib.Optimization.PiPowerFlow.nodalPiOutCurrent`,
  `PaperLib.Optimization.PiPowerFlow.nodalPiOutComplexPower`,
  `PaperLib.Optimization.PiPowerFlow.nodalPiOutCurrent_eq_admittance_mulVec`,
  `PaperLib.Optimization.PiPowerFlow.nodalPiOutActive`,
  `PaperLib.Optimization.PiPowerFlow.nodalPiOutReactive`,
  `PaperLib.Optimization.PiPowerFlow.re_nodalPiOutComplexPower_polarPhasor`,
  `PaperLib.Optimization.PiPowerFlow.im_nodalPiOutComplexPower_polarPhasor`,
  `PaperLib.Optimization.PiPowerFlow.nodalPiOutActive_add_const`,
  `PaperLib.Optimization.PiPowerFlow.nodalPiOutReactive_add_const`,
  `PaperLib.Optimization.PiPowerFlow.sum_nodalPiOutActive`,
  `PaperLib.Optimization.PiPowerFlow.sum_nodalPiOutActive_nonneg`,
  `PaperLib.Optimization.PiPowerFlow.sum_nodalPiOutReactive`.

## References

- Steven H. Low, "Convex Relaxation of Optimal Power Flow - Part I: Formulations and
  Equivalence", *IEEE Transactions on Control of Network Systems*, 2014,
  doi:10.1109/tcns.2014.2309732.
- Carleton Coffrin and Pascal Van Hentenryck, "A Linear-Programming Approximation of AC Power
  Flows", *INFORMS Journal on Computing*, 2014, doi:10.1287/ijoc.2014.0594.
* Jiebao Zhang, Haoyu Yan, Zhichao Sheng, Hongwen Yu, Shuang Ye, et al., *Unsupervised Learning
  for AC Optimal Power Flow with Fast Physics-Aware Layer*, arXiv:2604.23548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Matrix

namespace PaperLib.Optimization.PiPowerFlow

/-! ### 1. Polar Voltage Phasors and Pi-Circuit Branch Currents and Powers -/

section PolarAndBranch

/-- Complex voltage phasor `v * exp (θ * i) = v * (cos θ + i sin θ)` represented in polar
coordinates `(v, θ)`, forwarding to `Optimization.PolarPowerFlow.polarPhasor`. -/
noncomputable abbrev polarPhasor (v θ : ℝ) : ℂ :=
  Optimization.PolarPowerFlow.polarPhasor v θ

theorem polarPhasor_def (v θ : ℝ) :
    polarPhasor v θ = ⟨v * Real.cos θ, v * Real.sin θ⟩ :=
  Complex.ext (Optimization.PolarPowerFlow.polarPhasor_re v θ)
    (Optimization.PolarPowerFlow.polarPhasor_im v θ)

theorem polarPhasor_re (v θ : ℝ) : (polarPhasor v θ).re = v * Real.cos θ :=
  Optimization.PolarPowerFlow.polarPhasor_re v θ

theorem polarPhasor_im (v θ : ℝ) : (polarPhasor v θ).im = v * Real.sin θ :=
  Optimization.PolarPowerFlow.polarPhasor_im v θ

theorem polarPhasor_zero (θ : ℝ) : polarPhasor 0 θ = 0 :=
  Optimization.PolarPowerFlow.polarPhasor_zero_left θ

theorem polarPhasor_zero_angle (v : ℝ) : polarPhasor v 0 = (v : ℂ) :=
  Optimization.PolarPowerFlow.polarPhasor_zero_right v

theorem polarPhasor_neg (v θ : ℝ) : polarPhasor (-v) θ = -polarPhasor v θ :=
  Optimization.PolarPowerFlow.polarPhasor_neg_left v θ

theorem polarPhasor_smul (c v θ : ℝ) : polarPhasor (c * v) θ = (c : ℂ) * polarPhasor v θ := by
  exact Complex.ext (by simp [mul_assoc]) (by simp [mul_assoc])

theorem polarPhasor_add_angle (v θ δ : ℝ) :
    polarPhasor v (θ + δ) = polarPhasor 1 δ * polarPhasor v θ := by
  refine Complex.ext ?_ ?_ <;>
    simp [Complex.mul_re, Complex.mul_im, Real.cos_add, Real.sin_add] <;> ring

theorem normSq_polarPhasor (v θ : ℝ) : Complex.normSq (polarPhasor v θ) = v ^ 2 := by
  rw [Complex.normSq_apply, polarPhasor_re, polarPhasor_im]
  calc
    (v * Real.cos θ) * (v * Real.cos θ) + (v * Real.sin θ) * (v * Real.sin θ)
        = v ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = v ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem polarPhasor_normSq (v θ : ℝ) : ‖polarPhasor v θ‖ ^ 2 = v ^ 2 :=
  Optimization.PolarPowerFlow.norm_sq_polarPhasor v θ

theorem polarPhasor_norm (v θ : ℝ) : ‖polarPhasor v θ‖ = |v| :=
  Optimization.PolarPowerFlow.norm_polarPhasor_eq_abs v θ

theorem polarPhasor_norm_of_nonneg {v : ℝ} (hv : 0 ≤ v) (θ : ℝ) : ‖polarPhasor v θ‖ = v :=
  Optimization.PolarPowerFlow.norm_polarPhasor hv θ

/-- Squared Euclidean distance between two polar voltage phasors (law of cosines). -/
theorem polarPhasor_sub_normSq (v₁ v₂ θ₁ θ₂ : ℝ) :
    ‖polarPhasor v₁ θ₁ - polarPhasor v₂ θ₂‖ ^ 2 =
      v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (θ₁ - θ₂) :=
  Optimization.PolarPowerFlow.norm_sq_polarPhasor_sub v₁ v₂ θ₁ θ₂

/-- Sending-end branch current flowing out of bus 1 into a `\Pi`-equivalent line with series
admittance `g + i b` and total shunt charging susceptance `bc`. -/
@[expose]
noncomputable def piFromCurrent (g b bc : ℝ) (V₁ V₂ : ℂ) : ℂ :=
  (⟨g, b⟩ + ⟨0, bc / 2⟩) * V₁ - ⟨g, b⟩ * V₂

/-- Receiving-end branch current flowing out of bus 2 into a `\Pi`-equivalent line with series
admittance `g + i b` and total shunt charging susceptance `bc`. -/
@[expose]
noncomputable def piToCurrent (g b bc : ℝ) (V₁ V₂ : ℂ) : ℂ :=
  piFromCurrent g b bc V₂ V₁

theorem piFromCurrent_def (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piFromCurrent g b bc V₁ V₂ = (⟨g, b⟩ + ⟨0, bc / 2⟩) * V₁ - ⟨g, b⟩ * V₂ := rfl

theorem piToCurrent_def (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piToCurrent g b bc V₁ V₂ = piFromCurrent g b bc V₂ V₁ := rfl

theorem piFromCurrent_swap (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piFromCurrent g b bc V₂ V₁ = piToCurrent g b bc V₁ V₂ := rfl

theorem piToCurrent_swap (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piToCurrent g b bc V₂ V₁ = piFromCurrent g b bc V₁ V₂ := rfl

@[simp]
theorem piFromCurrent_self (g b bc : ℝ) (V : ℂ) :
    piFromCurrent g b bc V V = ⟨0, bc / 2⟩ * V := by
  rw [piFromCurrent_def]; ring

@[simp]
theorem piToCurrent_self (g b bc : ℝ) (V : ℂ) :
    piToCurrent g b bc V V = ⟨0, bc / 2⟩ * V :=
  piFromCurrent_self g b bc V

theorem piFromCurrent_zero (g b bc : ℝ) : piFromCurrent g b bc 0 0 = 0 := by
  simp

theorem piToCurrent_zero (g b bc : ℝ) : piToCurrent g b bc 0 0 = 0 := by
  simp

theorem piFromCurrent_add (g b bc : ℝ) (V₁ V₂ W₁ W₂ : ℂ) :
    piFromCurrent g b bc (V₁ + W₁) (V₂ + W₂) =
      piFromCurrent g b bc V₁ V₂ + piFromCurrent g b bc W₁ W₂ := by
  simp only [piFromCurrent_def]; ring

theorem piToCurrent_add (g b bc : ℝ) (V₁ V₂ W₁ W₂ : ℂ) :
    piToCurrent g b bc (V₁ + W₁) (V₂ + W₂) =
      piToCurrent g b bc V₁ V₂ + piToCurrent g b bc W₁ W₂ :=
  piFromCurrent_add g b bc V₂ V₁ W₂ W₁

theorem piFromCurrent_smul (g b bc : ℝ) (c V₁ V₂ : ℂ) :
    piFromCurrent g b bc (c * V₁) (c * V₂) = c * piFromCurrent g b bc V₁ V₂ := by
  simp only [piFromCurrent_def]; ring

theorem piToCurrent_smul (g b bc : ℝ) (c V₁ V₂ : ℂ) :
    piToCurrent g b bc (c * V₁) (c * V₂) = c * piToCurrent g b bc V₁ V₂ :=
  piFromCurrent_smul g b bc c V₂ V₁

/-- Shifting both terminal voltages by a common offset `Δ` changes the sending-end current only by
the half-line charging current `⟨0, bc / 2⟩ * Δ`. -/
theorem piFromCurrent_add_const (g b bc : ℝ) (V₁ V₂ Δ : ℂ) :
    piFromCurrent g b bc (V₁ + Δ) (V₂ + Δ) = piFromCurrent g b bc V₁ V₂ + ⟨0, bc / 2⟩ * Δ := by
  rw [piFromCurrent_add, piFromCurrent_self]

/-- Shifting both terminal voltages by a common offset `Δ` changes the receiving-end current only by
the half-line charging current `⟨0, bc / 2⟩ * Δ`. -/
theorem piToCurrent_add_const (g b bc : ℝ) (V₁ V₂ Δ : ℂ) :
    piToCurrent g b bc (V₁ + Δ) (V₂ + Δ) = piToCurrent g b bc V₁ V₂ + ⟨0, bc / 2⟩ * Δ := by
  rw [piToCurrent_add, piToCurrent_self]

/-- Sum of sending- and receiving-end branch currents equals the total shunt charging current. -/
theorem piFromCurrent_add_piToCurrent (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piFromCurrent g b bc V₁ V₂ + piToCurrent g b bc V₁ V₂ = ⟨0, bc / 2⟩ * (V₁ + V₂) := by
  simp only [piToCurrent_def, piFromCurrent_def]; ring

/-- Sending-end complex power `V₁ * star (piFromCurrent g b bc V₁ V₂)`. -/
@[expose]
noncomputable def piFromComplexPower (g b bc : ℝ) (V₁ V₂ : ℂ) : ℂ :=
  V₁ * star (piFromCurrent g b bc V₁ V₂)

/-- Receiving-end complex power `V₂ * star (piToCurrent g b bc V₁ V₂)`. -/
@[expose]
noncomputable def piToComplexPower (g b bc : ℝ) (V₁ V₂ : ℂ) : ℂ :=
  V₂ * star (piToCurrent g b bc V₁ V₂)

theorem piFromComplexPower_def (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piFromComplexPower g b bc V₁ V₂ = V₁ * star (piFromCurrent g b bc V₁ V₂) := rfl

theorem piToComplexPower_def (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piToComplexPower g b bc V₁ V₂ = V₂ * star (piToCurrent g b bc V₁ V₂) := rfl

theorem piFromComplexPower_swap (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piFromComplexPower g b bc V₂ V₁ = piToComplexPower g b bc V₁ V₂ := rfl

theorem piToComplexPower_swap (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piToComplexPower g b bc V₂ V₁ = piFromComplexPower g b bc V₁ V₂ := rfl

@[simp]
theorem piFromComplexPower_self (g b bc : ℝ) (V : ℂ) :
    piFromComplexPower g b bc V V = ⟨0, -(bc / 2)⟩ * (‖V‖ ^ 2 : ℝ) := by
  rw [piFromComplexPower_def, piFromCurrent_self, star_mul]
  have hstar : star (⟨0, bc / 2⟩ : ℂ) = ⟨0, -(bc / 2)⟩ := Complex.ext rfl rfl
  have hnorm : V * star V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  calc
    V * (star V * star (⟨0, bc / 2⟩ : ℂ)) = (V * star V) * star (⟨0, bc / 2⟩ : ℂ) := by ring
    _ = ⟨0, -(bc / 2)⟩ * (‖V‖ ^ 2 : ℝ) := by rw [hnorm, hstar, mul_comm]

@[simp]
theorem piToComplexPower_self (g b bc : ℝ) (V : ℂ) :
    piToComplexPower g b bc V V = ⟨0, -(bc / 2)⟩ * (‖V‖ ^ 2 : ℝ) :=
  piFromComplexPower_self g b bc V

theorem piFromComplexPower_zero (g b bc : ℝ) : piFromComplexPower g b bc 0 0 = 0 := by
  simp

theorem piToComplexPower_zero (g b bc : ℝ) : piToComplexPower g b bc 0 0 = 0 := by
  simp

/-- Multiplying both terminal phasors by a unit-modulus phase shift `u` leaves complex branch
powers invariant. -/
theorem piFromComplexPower_mul_unit (g b bc : ℝ) {u : ℂ} (hu : u * star u = 1) (V₁ V₂ : ℂ) :
    piFromComplexPower g b bc (u * V₁) (u * V₂) = piFromComplexPower g b bc V₁ V₂ := by
  rw [piFromComplexPower_def, piFromCurrent_smul, star_mul]
  calc
    (u * V₁) * (star (piFromCurrent g b bc V₁ V₂) * star u)
        = (u * star u) * (V₁ * star (piFromCurrent g b bc V₁ V₂)) := by ring
    _ = piFromComplexPower g b bc V₁ V₂ := by rw [hu, one_mul, ← piFromComplexPower_def]

/-- Polar sending-end active power leaving bus 1 into a `\Pi`-circuit branch. -/
@[expose]
noncomputable def piFromActive (g b : ℝ) (v₁ v₂ θ₁ θ₂ : ℝ) : ℝ :=
  g * v₁ ^ 2 - g * v₁ * v₂ * Real.cos (θ₁ - θ₂) - b * v₁ * v₂ * Real.sin (θ₁ - θ₂)

/-- Polar sending-end reactive power leaving bus 1 into a `\Pi`-circuit branch. -/
@[expose]
noncomputable def piFromReactive (g b bc : ℝ) (v₁ v₂ θ₁ θ₂ : ℝ) : ℝ :=
  -(b + bc / 2) * v₁ ^ 2 + b * v₁ * v₂ * Real.cos (θ₁ - θ₂) - g * v₁ * v₂ * Real.sin (θ₁ - θ₂)

/-- Polar receiving-end active power leaving bus 2 into a `\Pi`-circuit branch. -/
@[expose]
noncomputable def piToActive (g b : ℝ) (v₁ v₂ θ₁ θ₂ : ℝ) : ℝ :=
  g * v₂ ^ 2 - g * v₁ * v₂ * Real.cos (θ₁ - θ₂) + b * v₁ * v₂ * Real.sin (θ₁ - θ₂)

/-- Polar receiving-end reactive power leaving bus 2 into a `\Pi`-circuit branch. -/
@[expose]
noncomputable def piToReactive (g b bc : ℝ) (v₁ v₂ θ₁ θ₂ : ℝ) : ℝ :=
  -(b + bc / 2) * v₂ ^ 2 + b * v₁ * v₂ * Real.cos (θ₁ - θ₂) + g * v₁ * v₂ * Real.sin (θ₁ - θ₂)

theorem piFromActive_def (g b v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromActive g b v₁ v₂ θ₁ θ₂ =
      g * v₁ ^ 2 - g * v₁ * v₂ * Real.cos (θ₁ - θ₂) - b * v₁ * v₂ * Real.sin (θ₁ - θ₂) := rfl

theorem piFromReactive_def (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromReactive g b bc v₁ v₂ θ₁ θ₂ =
      -(b + bc / 2) * v₁ ^ 2 + b * v₁ * v₂ * Real.cos (θ₁ - θ₂) -
        g * v₁ * v₂ * Real.sin (θ₁ - θ₂) := rfl

theorem piToActive_def (g b v₁ v₂ θ₁ θ₂ : ℝ) :
    piToActive g b v₁ v₂ θ₁ θ₂ =
      g * v₂ ^ 2 - g * v₁ * v₂ * Real.cos (θ₁ - θ₂) + b * v₁ * v₂ * Real.sin (θ₁ - θ₂) := rfl

theorem piToReactive_def (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    piToReactive g b bc v₁ v₂ θ₁ θ₂ =
      -(b + bc / 2) * v₂ ^ 2 + b * v₁ * v₂ * Real.cos (θ₁ - θ₂) +
        g * v₁ * v₂ * Real.sin (θ₁ - θ₂) := rfl

@[simp]
theorem piFromActive_self (g b v θ : ℝ) : piFromActive g b v v θ θ = 0 := by
  simp [piFromActive_def]; ring

@[simp]
theorem piToActive_self (g b v θ : ℝ) : piToActive g b v v θ θ = 0 := by
  simp [piToActive_def]; ring

@[simp]
theorem piFromReactive_self (g b bc v θ : ℝ) :
    piFromReactive g b bc v v θ θ = -(bc / 2) * v ^ 2 := by
  simp only [piFromReactive_def, sub_self, Real.cos_zero, Real.sin_zero]; ring

@[simp]
theorem piToReactive_self (g b bc v θ : ℝ) :
    piToReactive g b bc v v θ θ = -(bc / 2) * v ^ 2 := by
  simp only [piToReactive_def, sub_self, Real.cos_zero, Real.sin_zero]; ring

@[simp]
theorem piFromActive_zero_left (g b v₂ θ₁ θ₂ : ℝ) : piFromActive g b 0 v₂ θ₁ θ₂ = 0 := by
  simp [piFromActive_def]

@[simp]
theorem piToActive_zero_right (g b v₁ θ₁ θ₂ : ℝ) : piToActive g b v₁ 0 θ₁ θ₂ = 0 := by
  simp [piToActive_def]

@[simp]
theorem piFromReactive_zero_left (g b bc v₂ θ₁ θ₂ : ℝ) :
    piFromReactive g b bc 0 v₂ θ₁ θ₂ = 0 := by
  simp [piFromReactive_def]

@[simp]
theorem piToReactive_zero_right (g b bc v₁ θ₁ θ₂ : ℝ) :
    piToReactive g b bc v₁ 0 θ₁ θ₂ = 0 := by
  simp [piToReactive_def]

@[simp]
theorem piFromActive_zero_right (g b v₁ θ₁ θ₂ : ℝ) :
    piFromActive g b v₁ 0 θ₁ θ₂ = g * v₁ ^ 2 := by
  simp [piFromActive_def]

@[simp]
theorem piToActive_zero_left (g b v₂ θ₁ θ₂ : ℝ) :
    piToActive g b 0 v₂ θ₁ θ₂ = g * v₂ ^ 2 := by
  simp [piToActive_def]

@[simp]
theorem piFromReactive_zero_right (g b bc v₁ θ₁ θ₂ : ℝ) :
    piFromReactive g b bc v₁ 0 θ₁ θ₂ = -(b + bc / 2) * v₁ ^ 2 := by
  simp [piFromReactive_def]

@[simp]
theorem piToReactive_zero_left (g b bc v₂ θ₁ θ₂ : ℝ) :
    piToReactive g b bc 0 v₂ θ₁ θ₂ = -(b + bc / 2) * v₂ ^ 2 := by
  simp [piToReactive_def]

theorem piFromActive_swap (g b v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromActive g b v₂ v₁ θ₂ θ₁ = piToActive g b v₁ v₂ θ₁ θ₂ := by
  simp only [piFromActive_def, piToActive_def]
  rw [← neg_sub θ₁ θ₂, Real.cos_neg, Real.sin_neg]; ring

theorem piToActive_swap (g b v₁ v₂ θ₁ θ₂ : ℝ) :
    piToActive g b v₂ v₁ θ₂ θ₁ = piFromActive g b v₁ v₂ θ₁ θ₂ := by
  rw [← piFromActive_swap]

theorem piFromReactive_swap (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromReactive g b bc v₂ v₁ θ₂ θ₁ = piToReactive g b bc v₁ v₂ θ₁ θ₂ := by
  simp only [piFromReactive_def, piToReactive_def]
  rw [← neg_sub θ₁ θ₂, Real.cos_neg, Real.sin_neg]; ring

theorem piToReactive_swap (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    piToReactive g b bc v₂ v₁ θ₂ θ₁ = piFromReactive g b bc v₁ v₂ θ₁ θ₂ := by
  rw [← piFromReactive_swap]

@[simp]
theorem piFromActive_add_const (g b v₁ v₂ θ₁ θ₂ δ : ℝ) :
    piFromActive g b v₁ v₂ (θ₁ + δ) (θ₂ + δ) = piFromActive g b v₁ v₂ θ₁ θ₂ := by
  simp only [piFromActive_def, add_sub_add_right_eq_sub]

@[simp]
theorem piToActive_add_const (g b v₁ v₂ θ₁ θ₂ δ : ℝ) :
    piToActive g b v₁ v₂ (θ₁ + δ) (θ₂ + δ) = piToActive g b v₁ v₂ θ₁ θ₂ := by
  simp only [piToActive_def, add_sub_add_right_eq_sub]

@[simp]
theorem piFromReactive_add_const (g b bc v₁ v₂ θ₁ θ₂ δ : ℝ) :
    piFromReactive g b bc v₁ v₂ (θ₁ + δ) (θ₂ + δ) = piFromReactive g b bc v₁ v₂ θ₁ θ₂ := by
  simp only [piFromReactive_def, add_sub_add_right_eq_sub]

@[simp]
theorem piToReactive_add_const (g b bc v₁ v₂ θ₁ θ₂ δ : ℝ) :
    piToReactive g b bc v₁ v₂ (θ₁ + δ) (θ₂ + δ) = piToReactive g b bc v₁ v₂ θ₁ θ₂ := by
  simp only [piToReactive_def, add_sub_add_right_eq_sub]

/-- Bridge theorem: the real part of sending-end complex power on polar phasors equals
`piFromActive`. -/
theorem re_piFromComplexPower_polarPhasor (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    (piFromComplexPower g b bc (polarPhasor v₁ θ₁) (polarPhasor v₂ θ₂)).re =
      piFromActive g b v₁ v₂ θ₁ θ₂ := by
  rw [piFromComplexPower_def, piFromCurrent_def, piFromActive_def, Real.cos_sub, Real.sin_sub]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, polarPhasor_re, polarPhasor_im]
  calc
    v₁ * Real.cos θ₁ *
          ((g + 0) * (v₁ * Real.cos θ₁) - (b + bc / 2) * (v₁ * Real.sin θ₁) -
            (g * (v₂ * Real.cos θ₂) - b * (v₂ * Real.sin θ₂))) -
        v₁ * Real.sin θ₁ *
          (-((g + 0) * (v₁ * Real.sin θ₁) + (b + bc / 2) * (v₁ * Real.cos θ₁) -
              (g * (v₂ * Real.sin θ₂) + b * (v₂ * Real.cos θ₂))))
        = g * v₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) -
            g * v₁ * v₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) -
            b * v₁ * v₂ * (Real.sin θ₁ * Real.cos θ₂ - Real.cos θ₁ * Real.sin θ₂) := by ring
    _ = g * v₁ ^ 2 - g * v₁ * v₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) -
          b * v₁ * v₂ * (Real.sin θ₁ * Real.cos θ₂ - Real.cos θ₁ * Real.sin θ₂) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Bridge theorem: the imaginary part of sending-end complex power on polar phasors equals
`piFromReactive`. -/
theorem im_piFromComplexPower_polarPhasor (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    (piFromComplexPower g b bc (polarPhasor v₁ θ₁) (polarPhasor v₂ θ₂)).im =
      piFromReactive g b bc v₁ v₂ θ₁ θ₂ := by
  rw [piFromComplexPower_def, piFromCurrent_def, piFromReactive_def, Real.cos_sub, Real.sin_sub]
  simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, polarPhasor_re, polarPhasor_im]
  calc
    v₁ * Real.cos θ₁ *
          (-((g + 0) * (v₁ * Real.sin θ₁) + (b + bc / 2) * (v₁ * Real.cos θ₁) -
              (g * (v₂ * Real.sin θ₂) + b * (v₂ * Real.cos θ₂)))) +
        v₁ * Real.sin θ₁ *
          ((g + 0) * (v₁ * Real.cos θ₁) - (b + bc / 2) * (v₁ * Real.sin θ₁) -
            (g * (v₂ * Real.cos θ₂) - b * (v₂ * Real.sin θ₂)))
        = -(b + bc / 2) * v₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) +
            b * v₁ * v₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) -
            g * v₁ * v₂ * (Real.sin θ₁ * Real.cos θ₂ - Real.cos θ₁ * Real.sin θ₂) := by ring
    _ = -(b + bc / 2) * v₁ ^ 2 +
          b * v₁ * v₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) -
          g * v₁ * v₂ * (Real.sin θ₁ * Real.cos θ₂ - Real.cos θ₁ * Real.sin θ₂) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Bridge theorem: the real part of receiving-end complex power on polar phasors equals
`piToActive`. -/
theorem re_piToComplexPower_polarPhasor (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    (piToComplexPower g b bc (polarPhasor v₁ θ₁) (polarPhasor v₂ θ₂)).re =
      piToActive g b v₁ v₂ θ₁ θ₂ := by
  rw [← piFromComplexPower_swap, re_piFromComplexPower_polarPhasor, piFromActive_swap]

/-- Bridge theorem: the imaginary part of receiving-end complex power on polar phasors equals
`piToReactive`. -/
theorem im_piToComplexPower_polarPhasor (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    (piToComplexPower g b bc (polarPhasor v₁ θ₁) (polarPhasor v₂ θ₂)).im =
      piToReactive g b bc v₁ v₂ θ₁ θ₂ := by
  rw [← piFromComplexPower_swap, im_piFromComplexPower_polarPhasor, piFromReactive_swap]

/-- Exact complex branch loss identity in star-conjugate form. -/
theorem piFromComplexPower_add_piToComplexPower_eq_star (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piFromComplexPower g b bc V₁ V₂ + piToComplexPower g b bc V₁ V₂ =
      (V₁ - V₂) * star (⟨g, b⟩ * (V₁ - V₂)) - ⟨0, bc / 2⟩ * (V₁ * star V₁ + V₂ * star V₂) := by
  simp only [piFromComplexPower_def, piToComplexPower_def, piToCurrent_def, piFromCurrent_def,
    star_sub, star_mul, star_add]
  have hsh : star (⟨0, bc / 2⟩ : ℂ) = -⟨0, bc / 2⟩ := Complex.ext (by simp) rfl
  rw [hsh]
  ring

/-- Exact complex `\Pi`-circuit branch loss identity decomposed into real series resistive loss and
imaginary series plus shunt reactive consumption. -/
theorem piFromComplexPower_add_piToComplexPower (g b bc : ℝ) (V₁ V₂ : ℂ) :
    piFromComplexPower g b bc V₁ V₂ + piToComplexPower g b bc V₁ V₂ =
      ⟨g * ‖V₁ - V₂‖ ^ 2, -b * ‖V₁ - V₂‖ ^ 2 - (bc / 2) * (‖V₁‖ ^ 2 + ‖V₂‖ ^ 2)⟩ := by
  rw [piFromComplexPower_add_piToComplexPower_eq_star]
  have hn₁ : V₁ * star V₁ = ((‖V₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have hn₂ : V₂ * star V₂ = ((‖V₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have hnd : (V₁ - V₂) * star (V₁ - V₂) = ((‖V₁ - V₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have hst : star (⟨g, b⟩ : ℂ) = ⟨g, -b⟩ := Complex.ext rfl rfl
  calc
    (V₁ - V₂) * star (⟨g, b⟩ * (V₁ - V₂)) - ⟨0, bc / 2⟩ * (V₁ * star V₁ + V₂ * star V₂)
        = ((V₁ - V₂) * star (V₁ - V₂)) * star (⟨g, b⟩ : ℂ) -
            ⟨0, bc / 2⟩ * (V₁ * star V₁ + V₂ * star V₂) := by rw [star_mul]; ring
    _ = ((‖V₁ - V₂‖ ^ 2 : ℝ) : ℂ) * ⟨g, -b⟩ -
          ⟨0, bc / 2⟩ * (((‖V₁‖ ^ 2 : ℝ) : ℂ) + ((‖V₂‖ ^ 2 : ℝ) : ℂ)) := by
        rw [hnd, hst, hn₁, hn₂]
    _ = ⟨g * ‖V₁ - V₂‖ ^ 2, -b * ‖V₁ - V₂‖ ^ 2 - (bc / 2) * (‖V₁‖ ^ 2 + ‖V₂‖ ^ 2)⟩ := by
        refine Complex.ext ?_ ?_ <;>
          simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
          ring

/-- Exact polar branch active power loss formula. -/
theorem piFromActive_add_piToActive (g b v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromActive g b v₁ v₂ θ₁ θ₂ + piToActive g b v₁ v₂ θ₁ θ₂ =
      g * (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (θ₁ - θ₂)) := by
  simp only [piFromActive_def, piToActive_def]; ring

/-- Exact polar branch active power loss expressed via the squared voltage-phasor drop. -/
theorem piFromActive_add_piToActive_eq_normSq (g b v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromActive g b v₁ v₂ θ₁ θ₂ + piToActive g b v₁ v₂ θ₁ θ₂ =
      g * ‖polarPhasor v₁ θ₁ - polarPhasor v₂ θ₂‖ ^ 2 := by
  rw [piFromActive_add_piToActive, polarPhasor_sub_normSq]

/-- Nonnegativity of branch active power loss under nonnegative series conductance `0 ≤ g`. -/
theorem piFromActive_add_piToActive_nonneg {g : ℝ} (hg : 0 ≤ g) (b v₁ v₂ θ₁ θ₂ : ℝ) :
    0 ≤ piFromActive g b v₁ v₂ θ₁ θ₂ + piToActive g b v₁ v₂ θ₁ θ₂ := by
  rw [piFromActive_add_piToActive_eq_normSq]
  exact mul_nonneg hg (sq_nonneg _)

/-- Strict positivity of branch active power loss under `0 < g` and distinct terminal phasors. -/
theorem piFromActive_add_piToActive_pos {g : ℝ} (hg : 0 < g) {v₁ v₂ θ₁ θ₂ : ℝ}
    (hne : polarPhasor v₁ θ₁ ≠ polarPhasor v₂ θ₂) (b : ℝ) :
    0 < piFromActive g b v₁ v₂ θ₁ θ₂ + piToActive g b v₁ v₂ θ₁ θ₂ := by
  rw [piFromActive_add_piToActive_eq_normSq]
  exact mul_pos hg (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- Zero-loss characterization under strictly positive conductance `0 < g`: branch active loss
vanishes if and only if the two terminal voltage phasors coincide. -/
theorem piFromActive_add_piToActive_eq_zero_iff {g : ℝ} (hg : 0 < g) (b v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromActive g b v₁ v₂ θ₁ θ₂ + piToActive g b v₁ v₂ θ₁ θ₂ = 0 ↔
      polarPhasor v₁ θ₁ = polarPhasor v₂ θ₂ := by
  rw [piFromActive_add_piToActive_eq_normSq, mul_eq_zero, or_iff_right hg.ne', sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

/-- Exact polar branch reactive power loss / shunt charging identity. -/
theorem piFromReactive_add_piToReactive (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromReactive g b bc v₁ v₂ θ₁ θ₂ + piToReactive g b bc v₁ v₂ θ₁ θ₂ =
      -b * (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (θ₁ - θ₂)) -
        (bc / 2) * (v₁ ^ 2 + v₂ ^ 2) := by
  simp only [piFromReactive_def, piToReactive_def]; ring

/-- Exact polar branch reactive balance expressed via the squared voltage-phasor drop. -/
theorem piFromReactive_add_piToReactive_eq_normSq (g b bc v₁ v₂ θ₁ θ₂ : ℝ) :
    piFromReactive g b bc v₁ v₂ θ₁ θ₂ + piToReactive g b bc v₁ v₂ θ₁ θ₂ =
      -b * ‖polarPhasor v₁ θ₁ - polarPhasor v₂ θ₂‖ ^ 2 - (bc / 2) * (v₁ ^ 2 + v₂ ^ 2) := by
  rw [piFromReactive_add_piToReactive, polarPhasor_sub_normSq]

end PolarAndBranch

/-! ### 2. Network Nodal Balance, Branch Admittance Matrices, and Global Loss Balance -/

section NetworkBalance

section AdmittanceMatrices

variable {V E : Type*} [DecidableEq V]

/-- Edge-by-bus sending-end branch admittance matrix `Y_f ∈ ℂ^{E × V}` such that `(Y_f *ᵥ V) e`
computes the sending-end `\Pi`-circuit current `piFromCurrent (g e) (b e) (bc e)` on branch `e`.
-/
@[expose]
noncomputable def branchAdmittanceFromMatrix (fromNode toNode : E → V) (g b bc : E → ℝ) :
    Matrix E V ℂ :=
  Matrix.of fun e j ↦
    (if j = fromNode e then (⟨g e, b e⟩ + ⟨0, bc e / 2⟩ : ℂ) else 0) -
      (if j = toNode e then (⟨g e, b e⟩ : ℂ) else 0)

theorem branchAdmittanceFromMatrix_def (fromNode toNode : E → V) (g b bc : E → ℝ) :
    branchAdmittanceFromMatrix fromNode toNode g b bc =
      Matrix.of fun e j ↦
        (if j = fromNode e then (⟨g e, b e⟩ + ⟨0, bc e / 2⟩ : ℂ) else 0) -
          (if j = toNode e then (⟨g e, b e⟩ : ℂ) else 0) := rfl

@[simp, grind =]
theorem branchAdmittanceFromMatrix_apply (fromNode toNode : E → V) (g b bc : E → ℝ)
    (e : E) (j : V) :
    branchAdmittanceFromMatrix fromNode toNode g b bc e j =
      (if j = fromNode e then (⟨g e, b e⟩ + ⟨0, bc e / 2⟩ : ℂ) else 0) -
        (if j = toNode e then (⟨g e, b e⟩ : ℂ) else 0) := rfl

/-- Edge-by-bus receiving-end branch admittance matrix `Y_t ∈ ℂ^{E × V}` such that `(Y_t *ᵥ V) e`
computes the receiving-end `\Pi`-circuit current `piToCurrent (g e) (b e) (bc e)` on branch `e`.
-/
@[expose]
noncomputable def branchAdmittanceToMatrix (fromNode toNode : E → V) (g b bc : E → ℝ) :
    Matrix E V ℂ :=
  Matrix.of fun e j ↦
    (if j = toNode e then (⟨g e, b e⟩ + ⟨0, bc e / 2⟩ : ℂ) else 0) -
      (if j = fromNode e then (⟨g e, b e⟩ : ℂ) else 0)

theorem branchAdmittanceToMatrix_def (fromNode toNode : E → V) (g b bc : E → ℝ) :
    branchAdmittanceToMatrix fromNode toNode g b bc =
      Matrix.of fun e j ↦
        (if j = toNode e then (⟨g e, b e⟩ + ⟨0, bc e / 2⟩ : ℂ) else 0) -
          (if j = fromNode e then (⟨g e, b e⟩ : ℂ) else 0) := rfl

@[simp, grind =]
theorem branchAdmittanceToMatrix_apply (fromNode toNode : E → V) (g b bc : E → ℝ)
    (e : E) (j : V) :
    branchAdmittanceToMatrix fromNode toNode g b bc e j =
      (if j = toNode e then (⟨g e, b e⟩ + ⟨0, bc e / 2⟩ : ℂ) else 0) -
        (if j = fromNode e then (⟨g e, b e⟩ : ℂ) else 0) := rfl

/-- Swapping `fromNode` and `toNode` identifies `branchAdmittanceToMatrix` with
`branchAdmittanceFromMatrix`. -/
theorem branchAdmittanceToMatrix_eq_swap (fromNode toNode : E → V) (g b bc : E → ℝ) :
    branchAdmittanceToMatrix fromNode toNode g b bc =
      branchAdmittanceFromMatrix toNode fromNode g b bc := rfl

/-- Matrix-vector action of `branchAdmittanceFromMatrix` recovers `piFromCurrent` branchwise. -/
theorem branchAdmittanceFromMatrix_mulVec_apply [Fintype V] (fromNode toNode : E → V)
    (g b bc : E → ℝ) (V₀ : V → ℂ) (e : E) :
    (branchAdmittanceFromMatrix fromNode toNode g b bc *ᵥ V₀) e =
      piFromCurrent (g e) (b e) (bc e) (V₀ (fromNode e)) (V₀ (toNode e)) := by
  simp only [mulVec, dotProduct, branchAdmittanceFromMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, piFromCurrent_def]

/-- Matrix-vector action of `branchAdmittanceToMatrix` recovers `piToCurrent` branchwise. -/
theorem branchAdmittanceToMatrix_mulVec_apply [Fintype V] (fromNode toNode : E → V)
    (g b bc : E → ℝ) (V₀ : V → ℂ) (e : E) :
    (branchAdmittanceToMatrix fromNode toNode g b bc *ᵥ V₀) e =
      piToCurrent (g e) (b e) (bc e) (V₀ (fromNode e)) (V₀ (toNode e)) :=
  branchAdmittanceFromMatrix_mulVec_apply toNode fromNode g b bc V₀ e

end AdmittanceMatrices

section NodalPower

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Net active power leaving bus `i` into shunt conductance `gsh i` and all incident
`\Pi`-circuit branches. -/
@[expose]
noncomputable def nodalPiOutActive (fromNode toNode : E → V) (gsh : V → ℝ) (g b : E → ℝ)
    (v θ : V → ℝ) (i : V) : ℝ :=
  gsh i * (v i) ^ 2 +
    (∑ e : E, if fromNode e = i then
      piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0) +
    (∑ e : E, if toNode e = i then
      piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0)

theorem nodalPiOutActive_def (fromNode toNode : E → V) (gsh : V → ℝ) (g b : E → ℝ)
    (v θ : V → ℝ) :
    nodalPiOutActive fromNode toNode gsh g b v θ = fun i ↦
      gsh i * (v i) ^ 2 +
        (∑ e : E, if fromNode e = i then
          piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
        (∑ e : E, if toNode e = i then
          piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

@[simp, grind =]
theorem nodalPiOutActive_apply (fromNode toNode : E → V) (gsh : V → ℝ) (g b : E → ℝ)
    (v θ : V → ℝ) (i : V) :
    nodalPiOutActive fromNode toNode gsh g b v θ i =
      gsh i * (v i) ^ 2 +
        (∑ e : E, if fromNode e = i then
          piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
        (∑ e : E, if toNode e = i then
          piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

/-- Net reactive power leaving bus `i` into shunt susceptance `bsh i` and all incident
`\Pi`-circuit branches. -/
@[expose]
noncomputable def nodalPiOutReactive (fromNode toNode : E → V) (bsh : V → ℝ) (g b bc : E → ℝ)
    (v θ : V → ℝ) (i : V) : ℝ :=
  -bsh i * (v i) ^ 2 +
    (∑ e : E, if fromNode e = i then
      piFromReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0) +
    (∑ e : E, if toNode e = i then
      piToReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0)

theorem nodalPiOutReactive_def (fromNode toNode : E → V) (bsh : V → ℝ) (g b bc : E → ℝ)
    (v θ : V → ℝ) :
    nodalPiOutReactive fromNode toNode bsh g b bc v θ = fun i ↦
      -bsh i * (v i) ^ 2 +
        (∑ e : E, if fromNode e = i then
          piFromReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
        (∑ e : E, if toNode e = i then
          piToReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

@[simp, grind =]
theorem nodalPiOutReactive_apply (fromNode toNode : E → V) (bsh : V → ℝ) (g b bc : E → ℝ)
    (v θ : V → ℝ) (i : V) :
    nodalPiOutReactive fromNode toNode bsh g b bc v θ i =
      -bsh i * (v i) ^ 2 +
        (∑ e : E, if fromNode e = i then
          piFromReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
        (∑ e : E, if toNode e = i then
          piToReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

/-- Net complex current leaving bus `i` into nodal shunt `⟨gsh i, bsh i⟩` and all incident
`\Pi`-circuit branches. -/
@[expose]
noncomputable def nodalPiOutCurrent (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ)
    (V₀ : V → ℂ) (i : V) : ℂ :=
  ⟨gsh i, bsh i⟩ * V₀ i +
    (∑ e : E, if fromNode e = i then
      piFromCurrent (g e) (b e) (bc e) (V₀ (fromNode e)) (V₀ (toNode e)) else 0) +
    (∑ e : E, if toNode e = i then
      piToCurrent (g e) (b e) (bc e) (V₀ (fromNode e)) (V₀ (toNode e)) else 0)

theorem nodalPiOutCurrent_def (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ)
    (V₀ : V → ℂ) :
    nodalPiOutCurrent fromNode toNode gsh bsh g b bc V₀ = fun i ↦
      ⟨gsh i, bsh i⟩ * V₀ i +
        (∑ e : E, if fromNode e = i then
          piFromCurrent (g e) (b e) (bc e) (V₀ (fromNode e)) (V₀ (toNode e)) else 0) +
        (∑ e : E, if toNode e = i then
          piToCurrent (g e) (b e) (bc e) (V₀ (fromNode e)) (V₀ (toNode e)) else 0) := rfl

@[simp, grind =]
theorem nodalPiOutCurrent_apply (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ)
    (V₀ : V → ℂ) (i : V) :
    nodalPiOutCurrent fromNode toNode gsh bsh g b bc V₀ i =
      ⟨gsh i, bsh i⟩ * V₀ i +
        (∑ e : E, if fromNode e = i then
          piFromCurrent (g e) (b e) (bc e) (V₀ (fromNode e)) (V₀ (toNode e)) else 0) +
        (∑ e : E, if toNode e = i then
          piToCurrent (g e) (b e) (bc e) (V₀ (fromNode e)) (V₀ (toNode e)) else 0) := rfl

/-- Net complex power leaving bus `i` into nodal shunt `⟨gsh i, bsh i⟩` and all incident
`\Pi`-circuit branches. -/
@[expose]
noncomputable def nodalPiOutComplexPower (fromNode toNode : E → V) (gsh bsh : V → ℝ)
    (g b bc : E → ℝ) (V₀ : V → ℂ) (i : V) : ℂ :=
  V₀ i * star (nodalPiOutCurrent fromNode toNode gsh bsh g b bc V₀ i)

theorem nodalPiOutComplexPower_def (fromNode toNode : E → V) (gsh bsh : V → ℝ)
    (g b bc : E → ℝ) (V₀ : V → ℂ) :
    nodalPiOutComplexPower fromNode toNode gsh bsh g b bc V₀ = fun i ↦
      V₀ i * star (nodalPiOutCurrent fromNode toNode gsh bsh g b bc V₀ i) := rfl

@[simp, grind =]
theorem nodalPiOutComplexPower_apply (fromNode toNode : E → V) (gsh bsh : V → ℝ)
    (g b bc : E → ℝ) (V₀ : V → ℂ) (i : V) :
    nodalPiOutComplexPower fromNode toNode gsh bsh g b bc V₀ i =
      V₀ i * star (nodalPiOutCurrent fromNode toNode gsh bsh g b bc V₀ i) := rfl

/-- Nodal outgoing complex current expressed via matrix-vector products with
`branchAdmittanceFromMatrix` and `branchAdmittanceToMatrix`. -/
theorem nodalPiOutCurrent_eq_admittance_mulVec [Fintype V] (fromNode toNode : E → V)
    (gsh bsh : V → ℝ) (g b bc : E → ℝ) (V₀ : V → ℂ) (i : V) :
    nodalPiOutCurrent fromNode toNode gsh bsh g b bc V₀ i =
      ⟨gsh i, bsh i⟩ * V₀ i +
        (∑ e : E, if fromNode e = i then
          (branchAdmittanceFromMatrix fromNode toNode g b bc *ᵥ V₀) e else 0) +
        (∑ e : E, if toNode e = i then
          (branchAdmittanceToMatrix fromNode toNode g b bc *ᵥ V₀) e else 0) := by
  simp only [nodalPiOutCurrent_apply, branchAdmittanceFromMatrix_mulVec_apply,
    branchAdmittanceToMatrix_mulVec_apply]

/-- The real part of `nodalPiOutComplexPower` on polar phasors equals `nodalPiOutActive`. -/
theorem re_nodalPiOutComplexPower_polarPhasor (fromNode toNode : E → V) (gsh bsh : V → ℝ)
    (g b bc : E → ℝ) (v θ : V → ℝ) (i : V) :
    (nodalPiOutComplexPower fromNode toNode gsh bsh g b bc
        (fun j ↦ polarPhasor (v j) (θ j)) i).re =
      nodalPiOutActive fromNode toNode gsh g b v θ i := by
  simp only [nodalPiOutComplexPower_apply, nodalPiOutCurrent_apply, nodalPiOutActive_apply,
    star_add, star_mul, mul_add, Complex.add_re, star_sum, Finset.mul_sum, Complex.re_sum]
  congr 1
  · congr 1
    · have hconj : star (⟨gsh i, bsh i⟩ : ℂ) = ⟨gsh i, -bsh i⟩ := Complex.ext rfl rfl
      have hmul : polarPhasor (v i) (θ i) * star (polarPhasor (v i) (θ i)) =
          (((v i) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, normSq_polarPhasor]
      calc
        (polarPhasor (v i) (θ i) *
            (star (polarPhasor (v i) (θ i)) * star (⟨gsh i, bsh i⟩ : ℂ))).re
            = ((polarPhasor (v i) (θ i) * star (polarPhasor (v i) (θ i))) *
                star (⟨gsh i, bsh i⟩ : ℂ)).re := by ring_nf
        _ = gsh i * (v i) ^ 2 := by
            rw [hmul, hconj]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs with h
      · rw [← h]
        exact re_piFromComplexPower_polarPhasor _ _ _ _ _ _ _
      · simp
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with h
    · rw [← h]
      exact re_piToComplexPower_polarPhasor _ _ _ _ _ _ _
    · simp

/-- The imaginary part of `nodalPiOutComplexPower` on polar phasors equals
`nodalPiOutReactive`. -/
theorem im_nodalPiOutComplexPower_polarPhasor (fromNode toNode : E → V) (gsh bsh : V → ℝ)
    (g b bc : E → ℝ) (v θ : V → ℝ) (i : V) :
    (nodalPiOutComplexPower fromNode toNode gsh bsh g b bc
        (fun j ↦ polarPhasor (v j) (θ j)) i).im =
      nodalPiOutReactive fromNode toNode bsh g b bc v θ i := by
  simp only [nodalPiOutComplexPower_apply, nodalPiOutCurrent_apply, nodalPiOutReactive_apply,
    star_add, star_mul, mul_add, Complex.add_im, star_sum, Finset.mul_sum, Complex.im_sum]
  congr 1
  · congr 1
    · have hconj : star (⟨gsh i, bsh i⟩ : ℂ) = ⟨gsh i, -bsh i⟩ := Complex.ext rfl rfl
      have hmul : polarPhasor (v i) (θ i) * star (polarPhasor (v i) (θ i)) =
          (((v i) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, normSq_polarPhasor]
      calc
        (polarPhasor (v i) (θ i) *
            (star (polarPhasor (v i) (θ i)) * star (⟨gsh i, bsh i⟩ : ℂ))).im
            = ((polarPhasor (v i) (θ i) * star (polarPhasor (v i) (θ i))) *
                star (⟨gsh i, bsh i⟩ : ℂ)).im := by ring_nf
        _ = -bsh i * (v i) ^ 2 := by
            rw [hmul, hconj]
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
            ring
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs with h
      · rw [← h]
        exact im_piFromComplexPower_polarPhasor _ _ _ _ _ _ _
      · simp
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with h
    · rw [← h]
      exact im_piToComplexPower_polarPhasor _ _ _ _ _ _ _
    · simp

/-- Global voltage angle-shift invariance for nodal active power balance. -/
theorem nodalPiOutActive_add_const (fromNode toNode : E → V) (gsh : V → ℝ) (g b : E → ℝ)
    (v θ : V → ℝ) (δ : ℝ) (i : V) :
    nodalPiOutActive fromNode toNode gsh g b v (fun j ↦ θ j + δ) i =
      nodalPiOutActive fromNode toNode gsh g b v θ i := by
  simp [nodalPiOutActive_apply]

/-- Global voltage angle-shift invariance for nodal reactive power balance. -/
theorem nodalPiOutReactive_add_const (fromNode toNode : E → V) (bsh : V → ℝ) (g b bc : E → ℝ)
    (v θ : V → ℝ) (δ : ℝ) (i : V) :
    nodalPiOutReactive fromNode toNode bsh g b bc v (fun j ↦ θ j + δ) i =
      nodalPiOutReactive fromNode toNode bsh g b bc v θ i := by
  simp [nodalPiOutReactive_apply]

/-- Global active power loss conservation across all buses: summing `nodalPiOutActive` over `V`
equals total shunt active losses plus total `\Pi`-circuit branch series resistive losses. -/
theorem sum_nodalPiOutActive [Fintype V] (fromNode toNode : E → V) (gsh : V → ℝ) (g b : E → ℝ)
    (v θ : V → ℝ) :
    ∑ i : V, nodalPiOutActive fromNode toNode gsh g b v θ i =
      (∑ i : V, gsh i * (v i) ^ 2) +
        ∑ e : E, g e *
          ‖polarPhasor (v (fromNode e)) (θ (fromNode e)) -
            polarPhasor (v (toNode e)) (θ (toNode e))‖ ^ 2 := by
  simp only [nodalPiOutActive_apply, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  have h1 : (∑ i : V, ∑ e : E, if fromNode e = i then
      piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0) =
      ∑ e : E, piFromActive (g e) (b e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Finset.sum_ite_eq]
  have h2 : (∑ i : V, ∑ e : E, if toNode e = i then
      piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0) =
      ∑ e : E, piToActive (g e) (b e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Finset.sum_ite_eq]
  have hsum :
      (∑ i : V, ((∑ e : E, if fromNode e = i then
          piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
        (∑ e : E, if toNode e = i then
          piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0))) =
        ∑ e : E,
          (piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
            + piToActive (g e) (b e) (v (fromNode e)) (v (toNode e))
              (θ (fromNode e)) (θ (toNode e))) := by
    rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  rw [hsum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [piFromActive_add_piToActive_eq_normSq]

/-- Nonnegativity of total active power dissipation across all buses when `0 ≤ gsh i` and
`0 ≤ g e`. -/
theorem sum_nodalPiOutActive_nonneg [Fintype V] (fromNode toNode : E → V) {gsh : V → ℝ}
    (hgsh : ∀ i : V, 0 ≤ gsh i) {g : E → ℝ} (hg : ∀ e : E, 0 ≤ g e) (b : E → ℝ)
    (v θ : V → ℝ) :
    0 ≤ ∑ i : V, nodalPiOutActive fromNode toNode gsh g b v θ i := by
  rw [sum_nodalPiOutActive]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hgsh i) (sq_nonneg _))
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hg e) (sq_nonneg _))

/-- Global reactive power balance across all buses in terms of shunt susceptances, branch series
susceptances, and branch shunt charging susceptances. -/
theorem sum_nodalPiOutReactive [Fintype V] (fromNode toNode : E → V) (bsh : V → ℝ)
    (g b bc : E → ℝ) (v θ : V → ℝ) :
    ∑ i : V, nodalPiOutReactive fromNode toNode bsh g b bc v θ i =
      -(∑ i : V, bsh i * (v i) ^ 2) +
        ∑ e : E,
          (-b e * ‖polarPhasor (v (fromNode e)) (θ (fromNode e)) -
            polarPhasor (v (toNode e)) (θ (toNode e))‖ ^ 2 -
            (bc e / 2) * ((v (fromNode e)) ^ 2 + (v (toNode e)) ^ 2)) := by
  simp only [nodalPiOutReactive_apply, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  rw [add_assoc]
  congr 1
  have h1 : (∑ i : V, ∑ e : E, if fromNode e = i then
      piFromReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) else 0) =
      ∑ e : E, piFromReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Finset.sum_ite_eq]
  have h2 : (∑ i : V, ∑ e : E, if toNode e = i then
      piToReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) else 0) =
      ∑ e : E, piToReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Finset.sum_ite_eq]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [piFromReactive_add_piToReactive_eq_normSq]; ring

end NodalPower

end NetworkBalance

/-! ### 3. Concrete Two-Bus, Three-Bus, and Sharpness Witnesses -/

section Witnesses

/-- Concrete two-bus (`Fin 2`) resistive-inductive `\Pi`-circuit witness with `0 < g 0`,
`bc 0 ≠ 0`, nonzero shunt conductance/susceptance, strictly positive branch and total active
losses, and exact complex-power real/imaginary correspondence. -/
private theorem twoBus_piPowerFlow_witness :
    let fromNode : Fin 1 → Fin 2 := ![0]
    let toNode : Fin 1 → Fin 2 := ![1]
    let gsh : Fin 2 → ℝ := ![1 / 10, 0]
    let bsh : Fin 2 → ℝ := ![0, 1 / 20]
    let g : Fin 1 → ℝ := ![1]
    let b : Fin 1 → ℝ := ![-2]
    let bc : Fin 1 → ℝ := ![1 / 5]
    let v : Fin 2 → ℝ := ![1, 1]
    let θ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    (0 < g 0 ∧ bc 0 ≠ 0) ∧
      (0 < piFromActive (g 0) (b 0) (v 0) (v 1) (θ 0) (θ 1) +
        piToActive (g 0) (b 0) (v 0) (v 1) (θ 0) (θ 1)) ∧
      ((piFromComplexPower (g 0) (b 0) (bc 0)
          (polarPhasor (v 0) (θ 0)) (polarPhasor (v 1) (θ 1))).re =
        piFromActive (g 0) (b 0) (v 0) (v 1) (θ 0) (θ 1)) ∧
      ((piFromComplexPower (g 0) (b 0) (bc 0)
          (polarPhasor (v 0) (θ 0)) (polarPhasor (v 1) (θ 1))).im =
        piFromReactive (g 0) (b 0) (bc 0) (v 0) (v 1) (θ 0) (θ 1)) ∧
      (0 < ∑ i : Fin 2, nodalPiOutActive fromNode toNode gsh g b v θ i) ∧
      (∑ i : Fin 2, nodalPiOutReactive fromNode toNode bsh g b bc v θ i = 15 / 4) := by
  intro fromNode toNode gsh bsh g b bc v θ
  have hne : polarPhasor (v 0) (θ 0) ≠ polarPhasor (v 1) (θ 1) := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [v, θ] at hre
  have hloss :
      0 < piFromActive (g 0) (b 0) (v 0) (v 1) (θ 0) (θ 1) +
        piToActive (g 0) (b 0) (v 0) (v 1) (θ 0) (θ 1) :=
    piFromActive_add_piToActive_pos (by simp [g]) hne (b 0)
  have hsum : 0 < ∑ i : Fin 2, nodalPiOutActive fromNode toNode gsh g b v θ i := by
    rw [sum_nodalPiOutActive]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      fromNode, toNode, gsh, g, v, θ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [polarPhasor_sub_normSq]
    simp only [sub_zero, Real.cos_pi_div_two]
    norm_num
  have hqsum : ∑ i : Fin 2, nodalPiOutReactive fromNode toNode bsh g b bc v θ i = 15 / 4 := by
    rw [sum_nodalPiOutReactive]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      fromNode, toNode, bsh, b, bc, v, θ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [polarPhasor_sub_normSq]
    simp only [sub_zero, Real.cos_pi_div_two]
    norm_num
  exact ⟨⟨by simp [g], by simp [bc]⟩, hloss,
    re_piFromComplexPower_polarPhasor (g 0) (b 0) (bc 0) (v 0) (v 1) (θ 0) (θ 1),
    im_piFromComplexPower_polarPhasor (g 0) (b 0) (bc 0) (v 0) (v 1) (θ 0) (θ 1),
    hsum, hqsum⟩

/-- Concrete three-bus (`Fin 3`) triangle `\Pi`-circuit witness with distinct bus voltage
magnitudes and phase angles, and strictly positive active losses on every branch and globally. -/
private theorem threeBus_piPowerFlow_witness :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 0]
    let toNode : Fin 3 → Fin 3 := ![1, 2, 2]
    let gsh : Fin 3 → ℝ := ![0, 1 / 20, 0]
    let g : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 5]
    let b : Fin 3 → ℝ := ![-2, -3, -1]
    let v : Fin 3 → ℝ := ![1, 1, 6 / 5]
    let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
    (∀ e : Fin 3,
      0 < piFromActive (g e) (b e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) +
        piToActive (g e) (b e)
          (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))) ∧
      (0 < ∑ i : Fin 3, nodalPiOutActive fromNode toNode gsh g b v θ i) := by
  intro fromNode toNode gsh g b v θ
  have hbranches : ∀ e : Fin 3,
      0 < piFromActive (g e) (b e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) +
        piToActive (g e) (b e)
          (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
    intro e
    refine piFromActive_add_piToActive_pos ?_ ?_ (b e)
    · fin_cases e <;> simp [g]
    · fin_cases e
      · intro heq; have hre := congrArg Complex.re heq
        simp [fromNode, toNode, v, θ] at hre
      · intro heq; have hre := congrArg Complex.re heq
        simp [fromNode, toNode, v, θ] at hre; norm_num at hre
      · intro heq; have hre := congrArg Complex.re heq
        simp [fromNode, toNode, v, θ] at hre; norm_num at hre
  have hsum : 0 < ∑ i : Fin 3, nodalPiOutActive fromNode toNode gsh g b v θ i := by
    rw [sum_nodalPiOutActive]
    have hsh : 0 ≤ ∑ i : Fin 3, gsh i * (v i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by fin_cases i <;> simp [gsh, v]
    have hbr : 0 < ∑ e : Fin 3, g e *
        ‖polarPhasor (v (fromNode e)) (θ (fromNode e)) -
          polarPhasor (v (toNode e)) (θ (toNode e))‖ ^ 2 :=
      Finset.sum_pos (fun e _ ↦ by
        rw [← piFromActive_add_piToActive_eq_normSq]
        exact hbranches e) Finset.univ_nonempty
    linarith
  exact ⟨hbranches, hsum⟩

/-- Sharpness witness for `0 < g` in `piFromActive_add_piToActive_pos`: on a purely lossless
branch (`g = 0`) with zero shunt conductance (`gsh = 0`), active branch loss and total nodal
active power sum both vanish even when terminal voltage phasors are distinct. -/
private theorem twoBus_lossless_zero_active_loss_witness :
    let fromNode : Fin 1 → Fin 2 := ![0]
    let toNode : Fin 1 → Fin 2 := ![1]
    let gsh : Fin 2 → ℝ := 0
    let g : Fin 1 → ℝ := 0
    let b : Fin 1 → ℝ := ![-2]
    let v : Fin 2 → ℝ := ![1, 1]
    let θ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    polarPhasor (v 0) (θ 0) ≠ polarPhasor (v 1) (θ 1) ∧
      piFromActive (g 0) (b 0) (v 0) (v 1) (θ 0) (θ 1) +
        piToActive (g 0) (b 0) (v 0) (v 1) (θ 0) (θ 1) = 0 ∧
      ∑ i : Fin 2, nodalPiOutActive fromNode toNode gsh g b v θ i = 0 := by
  intro fromNode toNode gsh g b v θ
  refine ⟨?_, ?_, ?_⟩
  · intro heq; have hre := congrArg Complex.re heq; simp [v, θ] at hre
  · rw [piFromActive_add_piToActive]; simp [g]
  · rw [sum_nodalPiOutActive]; simp [gsh, g]

end Witnesses

end PaperLib.Optimization.PiPowerFlow
