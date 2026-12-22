module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symmetric Wave Time-Stepping, Dispersion Adjustment, and Fractional Quadrature

Domain-agnostic theory of symmetric three-level second-order wave time-stepping, dispersion-adjusted
frequencies, exact standing-wave error removal, and fractional-endpoint composite trapezoidal
quadrature:

1. Divided difference operators on time sequences (`ℤ → V`) over any real vector space `V`.
2. Symmetric three-level wave scheme `IsSymmetricWaveStep`, superposition, and ghost elimination.
3. Dispersion cosine symbol `waveDispersionCos`, adjusted frequency `adjustedWaveFreq`, implicit
   sub-Nyquist admissibility (`1 / 4 ≤ αI`), sharp explicit CFL (`|ω * dt| ≤ 2`), strict
   monotonicity, half-angle `Real.sinc` identity, and continuum limit as `dt → 0⁺`.
4. Exact standing-wave propagation via `waveForcingFactor` for solutions of `L u + ω ^ 2 • u = f`.
5. Fractional-endpoint composite trapezoidal weights `fractionalTrapWeight`, affine exactness,
   grid-endpoint reduction to `intervalIntegral.compositeTrapezoidal`, and sharp $O(\Delta t^2)$
   error bounds for $C^2$ integrands.
6. Nontrivial positive, negative, CFL-sharpness, and quadrature-sharpness witnesses.

## Main declarations

* `NumericalAnalysis.forwardDiff`, `NumericalAnalysis.backwardDiff`,
  `NumericalAnalysis.centralFirstDiff`, `NumericalAnalysis.centralSecondDiff`,
  `NumericalAnalysis.forwardDiff_backwardDiff_eq_centralSecondDiff`,
  `NumericalAnalysis.centralFirstDiff_eq_half_add`,
  `NumericalAnalysis.centralFirstDiff_eq_zero_iff`,
  `NumericalAnalysis.centralSecondDiff_cos_smul`.
* `NumericalAnalysis.IsSymmetricWaveStep`, `NumericalAnalysis.isSymmetricWaveStep_iff`,
  `NumericalAnalysis.IsSymmetricWaveStep.add`, `NumericalAnalysis.IsSymmetricWaveStep.smul`,
  `NumericalAnalysis.firstStep_eq_of_centralFirstDiff_zero`,
  `NumericalAnalysis.firstStep_linearMap_eq_of_centralFirstDiff_zero`,
  `NumericalAnalysis.isSymmetricWaveStep_zero_of_firstStep`,
  `NumericalAnalysis.isSymmetricWaveStep_zero_iff_firstStep`.
* `NumericalAnalysis.waveDispersionCos`, `NumericalAnalysis.adjustedWaveFreq`,
  `NumericalAnalysis.dispersion_denom_pos`,
  `NumericalAnalysis.abs_waveDispersionCos_le_one_of_quarter_le`,
  `NumericalAnalysis.neg_one_lt_waveDispersionCos_of_quarter_le`,
  `NumericalAnalysis.adjustedWaveFreq_mul_lt_pi_of_quarter_le`,
  `NumericalAnalysis.abs_waveDispersionCos_explicit_le_one_iff`,
  `NumericalAnalysis.cos_adjustedWaveFreq_mul`,
  `NumericalAnalysis.adjustedWaveFreq_strictMono_of_mem_Icc`,
  `NumericalAnalysis.strictMonoOn_adjustedWaveFreq_of_quarter_le`,
  `NumericalAnalysis.adjustedWaveFreq_mul_sinc_half_eq`,
  `NumericalAnalysis.tendsto_adjustedWaveFreq_nhdsWithin_zero`.
* `NumericalAnalysis.waveForcingFactor`, `NumericalAnalysis.waveForcingFactor_adjustedWaveFreq`,
  `NumericalAnalysis.isSymmetricWaveStep_cos_smul_of_helmholtz`,
  `NumericalAnalysis.isSymmetricWaveStep_cos_smul_zero_iff`.
* `NumericalAnalysis.fractionalTrapWeight`, `NumericalAnalysis.fractionalTrapWeight_eq_zero_of_gt`,
  `NumericalAnalysis.sum_fractionalTrapWeight_mul_eq`,
  `NumericalAnalysis.sum_fractionalTrapWeight_eq`,
  `NumericalAnalysis.sum_fractionalTrapWeight_mul_node_eq`,
  `NumericalAnalysis.sum_fractionalTrapWeight_affine`,
  `NumericalAnalysis.sum_fractionalTrapWeight_eq_compositeTrapezoidal`,
  `NumericalAnalysis.abs_integral_sub_fractionalTrap_le_sharp`,
  `NumericalAnalysis.abs_integral_sub_fractionalTrap_le`.

## References

* Luciano Lopez, Sabrina Francesca Pellegrino, *A space-time discretization of a nonlinear
  peridynamic model on a 2D lamina*, arXiv:2102.06485 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace NumericalAnalysis

/-! ### 1. Divided Difference Operators on Time Sequences -/

section TimeDifferences

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Forward first divided difference `(W (n + 1) - W n) / dt` of `W : ℤ → V`. -/
noncomputable def forwardDiff (dt : ℝ) (W : ℤ → V) (n : ℤ) : V := dt⁻¹ • (W (n + 1) - W n)

/-- Backward first divided difference `(W n - W (n - 1)) / dt` of `W : ℤ → V`. -/
noncomputable def backwardDiff (dt : ℝ) (W : ℤ → V) (n : ℤ) : V := dt⁻¹ • (W n - W (n - 1))

/-- Central first divided difference `(W (n + 1) - W (n - 1)) / (2 * dt)` of `W : ℤ → V`. -/
noncomputable def centralFirstDiff (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  (2 * dt)⁻¹ • (W (n + 1) - W (n - 1))

/-- Central second divided difference `(W (n + 1) - 2 • W n + W (n - 1)) / dt ^ 2`. -/
noncomputable def centralSecondDiff (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  (dt ^ 2)⁻¹ • (W (n + 1) - (2 : ℝ) • W n + W (n - 1))

theorem forwardDiff_def (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    forwardDiff dt W n = dt⁻¹ • (W (n + 1) - W n) := rfl

theorem backwardDiff_def (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    backwardDiff dt W n = dt⁻¹ • (W n - W (n - 1)) := rfl

theorem centralFirstDiff_def (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    centralFirstDiff dt W n = (2 * dt)⁻¹ • (W (n + 1) - W (n - 1)) := rfl

theorem centralSecondDiff_def (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    centralSecondDiff dt W n = (dt ^ 2)⁻¹ • (W (n + 1) - (2 : ℝ) • W n + W (n - 1)) := rfl

@[simp, grind =] theorem forwardDiff_zero (dt : ℝ) (n : ℤ) :
    forwardDiff dt (0 : ℤ → V) n = 0 := by simp [forwardDiff]

@[simp, grind =] theorem backwardDiff_zero (dt : ℝ) (n : ℤ) :
    backwardDiff dt (0 : ℤ → V) n = 0 := by simp [backwardDiff]

@[simp, grind =] theorem centralFirstDiff_zero (dt : ℝ) (n : ℤ) :
    centralFirstDiff dt (0 : ℤ → V) n = 0 := by simp [centralFirstDiff]

@[simp, grind =] theorem centralSecondDiff_zero (dt : ℝ) (n : ℤ) :
    centralSecondDiff dt (0 : ℤ → V) n = 0 := by simp [centralSecondDiff]

@[simp] theorem forwardDiff_add (dt : ℝ) (W₁ W₂ : ℤ → V) (n : ℤ) :
    forwardDiff dt (W₁ + W₂) n = forwardDiff dt W₁ n + forwardDiff dt W₂ n := by
  simp only [forwardDiff, Pi.add_apply, ← smul_add]; congr 1; abel

@[simp] theorem backwardDiff_add (dt : ℝ) (W₁ W₂ : ℤ → V) (n : ℤ) :
    backwardDiff dt (W₁ + W₂) n = backwardDiff dt W₁ n + backwardDiff dt W₂ n := by
  simp only [backwardDiff, Pi.add_apply, ← smul_add]; congr 1; abel

@[simp] theorem centralFirstDiff_add (dt : ℝ) (W₁ W₂ : ℤ → V) (n : ℤ) :
    centralFirstDiff dt (W₁ + W₂) n = centralFirstDiff dt W₁ n + centralFirstDiff dt W₂ n := by
  simp only [centralFirstDiff, Pi.add_apply, ← smul_add]; congr 1; abel

@[simp] theorem centralSecondDiff_add (dt : ℝ) (W₁ W₂ : ℤ → V) (n : ℤ) :
    centralSecondDiff dt (W₁ + W₂) n = centralSecondDiff dt W₁ n + centralSecondDiff dt W₂ n := by
  rw [centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def, ← smul_add]
  congr 1; simp only [Pi.add_apply, smul_add]; abel

@[simp] theorem forwardDiff_smul (dt c : ℝ) (W : ℤ → V) (n : ℤ) :
    forwardDiff dt (c • W) n = c • forwardDiff dt W n := by
  simp only [forwardDiff, Pi.smul_apply, ← smul_sub, smul_comm dt⁻¹ c]

@[simp] theorem backwardDiff_smul (dt c : ℝ) (W : ℤ → V) (n : ℤ) :
    backwardDiff dt (c • W) n = c • backwardDiff dt W n := by
  simp only [backwardDiff, Pi.smul_apply, ← smul_sub, smul_comm dt⁻¹ c]

@[simp] theorem centralFirstDiff_smul (dt c : ℝ) (W : ℤ → V) (n : ℤ) :
    centralFirstDiff dt (c • W) n = c • centralFirstDiff dt W n := by
  simp only [centralFirstDiff, Pi.smul_apply, ← smul_sub, smul_comm (2 * dt)⁻¹ c]

@[simp] theorem centralSecondDiff_smul (dt c : ℝ) (W : ℤ → V) (n : ℤ) :
    centralSecondDiff dt (c • W) n = c • centralSecondDiff dt W n := by
  simp only [centralSecondDiff, Pi.smul_apply]
  rw [smul_comm (2 : ℝ) c, ← smul_sub, ← smul_add, smul_comm (dt ^ 2)⁻¹ c]

/-- Factorization of the central second divided difference as forward composed with backward. -/
theorem forwardDiff_backwardDiff_eq_centralSecondDiff (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    forwardDiff dt (backwardDiff dt W) n = centralSecondDiff dt W n := by
  simp only [forwardDiff, backwardDiff, add_sub_cancel_right, ← smul_sub, smul_smul,
    centralSecondDiff]
  rw [show dt⁻¹ * dt⁻¹ = (dt ^ 2)⁻¹ by ring]; congr 1; rw [two_smul]; abel

/-- The central first divided difference equals the average of forward and backward differences. -/
theorem centralFirstDiff_eq_half_add (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    centralFirstDiff dt W n = (1 / 2 : ℝ) • (forwardDiff dt W n + backwardDiff dt W n) := by
  simp only [centralFirstDiff, forwardDiff, backwardDiff, ← smul_add, smul_smul]
  rw [show (1 / 2 : ℝ) * dt⁻¹ = (2 * dt)⁻¹ by ring]; congr 1; abel

/-- For nonzero `dt`, the central first divided difference at `n` vanishes if and only if
`W (n - 1) = W (n + 1)`. -/
theorem centralFirstDiff_eq_zero_iff {dt : ℝ} (hdt : dt ≠ 0) (W : ℤ → V) (n : ℤ) :
    centralFirstDiff dt W n = 0 ↔ W (n - 1) = W (n + 1) := by
  have hinv : (2 * dt)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hdt)
  rw [centralFirstDiff_def, smul_eq_zero, or_iff_right hinv, sub_eq_zero, eq_comm]

private lemma cos_add_one_add_cos_sub_one (ω dt : ℝ) (n : ℤ) :
    Real.cos (ω * (((n + 1 : ℤ) : ℝ) * dt)) + Real.cos (ω * (((n - 1 : ℤ) : ℝ) * dt)) =
      2 * Real.cos (ω * dt) * Real.cos (ω * ((n : ℝ) * dt)) := by
  rw [show ω * (((n + 1 : ℤ) : ℝ) * dt) = ω * ((n : ℝ) * dt) + ω * dt by push_cast; ring,
    show ω * (((n - 1 : ℤ) : ℝ) * dt) = ω * ((n : ℝ) * dt) - ω * dt by push_cast; ring,
    Real.cos_add, Real.cos_sub]; ring

/-- Exact action of `centralSecondDiff` on a discrete cosine standing wave. -/
theorem centralSecondDiff_cos_smul (dt ω : ℝ) (u : V) (n : ℤ) :
    centralSecondDiff dt (fun k ↦ Real.cos (ω * ((k : ℝ) * dt)) • u) n =
      ((2 * (Real.cos (ω * dt) - 1)) / dt ^ 2 * Real.cos (ω * ((n : ℝ) * dt))) • u := by
  rw [centralSecondDiff_def]
  have hcomb : Real.cos (ω * (((n + 1 : ℤ) : ℝ) * dt)) • u -
      (2 : ℝ) • (Real.cos (ω * ((n : ℝ) * dt)) • u) +
      Real.cos (ω * (((n - 1 : ℤ) : ℝ) * dt)) • u =
      (Real.cos (ω * (((n + 1 : ℤ) : ℝ) * dt)) + Real.cos (ω * (((n - 1 : ℤ) : ℝ) * dt)) -
        2 * Real.cos (ω * ((n : ℝ) * dt))) • u := by rw [smul_smul, sub_smul, add_smul]; abel
  rw [hcomb, smul_smul, cos_add_one_add_cos_sub_one]; congr 1; ring

end TimeDifferences

/-! ### 2. Symmetric Three-Level Wave Scheme and Ghost-Step Elimination -/

section SymmetricWaveScheme

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Predicate expressing that `W : ℤ → V` satisfies the symmetric three-level wave recurrence with
spatial operator `L`, weights `(αI, βI, αI)`, time step `dt`, and forcing `F` at index `n`. -/
def IsSymmetricWaveStep (L : V →ₗ[ℝ] V) (αI βI dt : ℝ) (F W : ℤ → V) (n : ℤ) : Prop :=
  centralSecondDiff dt W n = L (αI • W (n + 1) + βI • W n + αI • W (n - 1)) - F n

theorem isSymmetricWaveStep_def (L : V →ₗ[ℝ] V) (αI βI dt : ℝ) (F W : ℤ → V) (n : ℤ) :
    IsSymmetricWaveStep L αI βI dt F W n ↔
      centralSecondDiff dt W n = L (αI • W (n + 1) + βI • W n + αI • W (n - 1)) - F n := Iff.rfl

@[simp, grind =] theorem isSymmetricWaveStep_iff (L : V →ₗ[ℝ] V) (αI βI dt : ℝ) (F W : ℤ → V)
    (n : ℤ) :
    IsSymmetricWaveStep L αI βI dt F W n ↔
      centralSecondDiff dt W n = L (αI • W (n + 1) + βI • W n + αI • W (n - 1)) - F n := Iff.rfl

/-- The identically zero trajectory satisfies the homogeneous symmetric wave step. -/
theorem IsSymmetricWaveStep.zero (L : V →ₗ[ℝ] V) (αI βI dt : ℝ) (n : ℤ) :
    IsSymmetricWaveStep L αI βI dt 0 0 n := by simp [IsSymmetricWaveStep]

/-- Additive superposition for `IsSymmetricWaveStep`. -/
theorem IsSymmetricWaveStep.add {L : V →ₗ[ℝ] V} {αI βI dt : ℝ} {F₁ F₂ W₁ W₂ : ℤ → V} {n : ℤ}
    (h₁ : IsSymmetricWaveStep L αI βI dt F₁ W₁ n)
    (h₂ : IsSymmetricWaveStep L αI βI dt F₂ W₂ n) :
    IsSymmetricWaveStep L αI βI dt (F₁ + F₂) (W₁ + W₂) n := by
  rw [isSymmetricWaveStep_def] at h₁ h₂ ⊢
  rw [centralSecondDiff_add, h₁, h₂]; simp only [Pi.add_apply, smul_add, map_add]; abel

/-- Scalar homogeneity for `IsSymmetricWaveStep`. -/
theorem IsSymmetricWaveStep.smul {L : V →ₗ[ℝ] V} {αI βI dt : ℝ} {F W : ℤ → V} {n : ℤ} (c : ℝ)
    (h : IsSymmetricWaveStep L αI βI dt F W n) :
    IsSymmetricWaveStep L αI βI dt (c • F) (c • W) n := by
  rw [isSymmetricWaveStep_def] at h ⊢
  rw [centralSecondDiff_smul, h]
  simp only [Pi.smul_apply, smul_sub, ← map_smul, smul_add, smul_comm c]

private lemma isSymmetricWaveStep_zero_iff_firstStep_of_sym {L : V →ₗ[ℝ] V} {αI βI dt : ℝ}
    {F W : ℤ → V} (hdt : dt ≠ 0) (hsym : W (-1) = W 1) :
    IsSymmetricWaveStep L αI βI dt F W 0 ↔
      W 1 - (αI * dt ^ 2) • L (W 1) =
        W 0 + ((βI / 2) * dt ^ 2) • L (W 0) - ((1 / 2) * dt ^ 2) • F 0 := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have hfac : (1 / 2 : ℝ) * dt ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hdt2
  rw [isSymmetricWaveStep_def, centralSecondDiff_def]
  simp only [zero_add, zero_sub, hsym, map_add, map_smul]
  rw [← (smul_right_injective V hfac).eq_iff]
  have h2 : W 1 - (2 : ℝ) • W 0 + W 1 = (2 : ℝ) • (W 1 - W 0) := by
    rw [smul_sub, two_smul, two_smul]; abel
  have hlhs : ((1 / 2 : ℝ) * dt ^ 2) • ((dt ^ 2)⁻¹ • (W 1 - (2 : ℝ) • W 0 + W 1)) = W 1 - W 0 := by
    rw [smul_smul, show (1 / 2 : ℝ) * dt ^ 2 * (dt ^ 2)⁻¹ = 1 / 2 by field_simp, h2, smul_smul]
    norm_num
  have hrhs : ((1 / 2 : ℝ) * dt ^ 2) • (αI • L (W 1) + βI • L (W 0) + αI • L (W 1) - F 0) =
      (αI * dt ^ 2) • L (W 1) + ((βI / 2) * dt ^ 2) • L (W 0) - ((1 / 2) * dt ^ 2) • F 0 := by
    rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul,
      show ((1 / 2 : ℝ) * dt ^ 2 * αI) • L (W 1) + ((1 / 2 : ℝ) * dt ^ 2 * βI) • L (W 0) +
        ((1 / 2 : ℝ) * dt ^ 2 * αI) • L (W 1) =
        ((1 / 2 : ℝ) * dt ^ 2 * αI + (1 / 2 : ℝ) * dt ^ 2 * αI) • L (W 1) +
          ((1 / 2 : ℝ) * dt ^ 2 * βI) • L (W 0) by rw [add_smul]; abel,
      show (1 / 2 : ℝ) * dt ^ 2 * αI + (1 / 2 : ℝ) * dt ^ 2 * αI = αI * dt ^ 2 by ring,
      show (1 / 2 : ℝ) * dt ^ 2 * βI = (βI / 2) * dt ^ 2 by ring]
  rw [hlhs, hrhs]
  constructor <;> (intro h; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel)

/-- **Ghost-step elimination**: if `dt ≠ 0`, `IsSymmetricWaveStep L αI βI dt F W 0`, and
`centralFirstDiff dt W 0 = 0`, then `W (-1)` is eliminated to yield the first-step equation. -/
theorem firstStep_eq_of_centralFirstDiff_zero {L : V →ₗ[ℝ] V} {αI βI dt : ℝ} {F W : ℤ → V}
    (hdt : dt ≠ 0) (hstep : IsSymmetricWaveStep L αI βI dt F W 0)
    (hvel : centralFirstDiff dt W 0 = 0) :
    W 1 - (αI * dt ^ 2) • L (W 1) =
      W 0 + ((βI / 2) * dt ^ 2) • L (W 0) - ((1 / 2) * dt ^ 2) • F 0 :=
  (isSymmetricWaveStep_zero_iff_firstStep_of_sym hdt
    (by simpa only [zero_sub, zero_add] using (centralFirstDiff_eq_zero_iff hdt W 0).mp hvel)).mp
    hstep

/-- Linear-operator form of `firstStep_eq_of_centralFirstDiff_zero`. -/
theorem firstStep_linearMap_eq_of_centralFirstDiff_zero {L : V →ₗ[ℝ] V} {αI βI dt : ℝ}
    {F W : ℤ → V} (hdt : dt ≠ 0) (hstep : IsSymmetricWaveStep L αI βI dt F W 0)
    (hvel : centralFirstDiff dt W 0 = 0) :
    ((LinearMap.id : V →ₗ[ℝ] V) - (αI * dt ^ 2) • L) (W 1) =
      W 0 + ((βI / 2) * dt ^ 2) • L (W 0) - ((1 / 2) * dt ^ 2) • F 0 := by
  simpa only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply] using
    firstStep_eq_of_centralFirstDiff_zero hdt hstep hvel

/-- Converse of ghost-step elimination: if `dt ≠ 0`, `W (-1) = W 1`, and `W 1` satisfies the
eliminated first-step equation, then `IsSymmetricWaveStep L αI βI dt F W 0` holds. -/
theorem isSymmetricWaveStep_zero_of_firstStep {L : V →ₗ[ℝ] V} {αI βI dt : ℝ} {F W : ℤ → V}
    (hdt : dt ≠ 0) (hsym : W (-1) = W 1)
    (hfirst : W 1 - (αI * dt ^ 2) • L (W 1) =
      W 0 + ((βI / 2) * dt ^ 2) • L (W 0) - ((1 / 2) * dt ^ 2) • F 0) :
    IsSymmetricWaveStep L αI βI dt F W 0 :=
  (isSymmetricWaveStep_zero_iff_firstStep_of_sym hdt hsym).mpr hfirst

/-- Exact equivalence between `IsSymmetricWaveStep` at `n = 0` and the ghost-eliminated first-step
equation under vanishing initial central first difference (`dt ≠ 0`). -/
theorem isSymmetricWaveStep_zero_iff_firstStep {L : V →ₗ[ℝ] V} {αI βI dt : ℝ} {F W : ℤ → V}
    (hdt : dt ≠ 0) (hvel : centralFirstDiff dt W 0 = 0) :
    IsSymmetricWaveStep L αI βI dt F W 0 ↔
      W 1 - (αI * dt ^ 2) • L (W 1) =
        W 0 + ((βI / 2) * dt ^ 2) • L (W 0) - ((1 / 2) * dt ^ 2) • F 0 :=
  isSymmetricWaveStep_zero_iff_firstStep_of_sym hdt
    (by simpa only [zero_sub, zero_add] using (centralFirstDiff_eq_zero_iff hdt W 0).mp hvel)

end SymmetricWaveScheme

/-! ### 3. Dispersion Cosine Symbol and Adjusted Frequency -/

section WaveDispersion

/-- Discrete dispersion cosine symbol `(1 - (βI / 2) * (ω * dt) ^ 2) / (1 + αI * (ω * dt) ^ 2)`. -/
noncomputable def waveDispersionCos (αI βI ω dt : ℝ) : ℝ :=
  (1 - (βI / 2) * (ω * dt) ^ 2) / (1 + αI * (ω * dt) ^ 2)

/-- Dispersion-adjusted discrete frequency `Real.arccos (waveDispersionCos αI βI ω dt) / dt`. -/
noncomputable def adjustedWaveFreq (αI βI ω dt : ℝ) : ℝ :=
  Real.arccos (waveDispersionCos αI βI ω dt) / dt

theorem waveDispersionCos_def (αI βI ω dt : ℝ) :
    waveDispersionCos αI βI ω dt = (1 - (βI / 2) * (ω * dt) ^ 2) / (1 + αI * (ω * dt) ^ 2) := rfl

theorem adjustedWaveFreq_def (αI βI ω dt : ℝ) :
    adjustedWaveFreq αI βI ω dt = Real.arccos (waveDispersionCos αI βI ω dt) / dt := rfl

@[simp, grind =] theorem waveDispersionCos_zero_freq (αI βI dt : ℝ) :
    waveDispersionCos αI βI 0 dt = 1 := by simp [waveDispersionCos]

@[simp, grind =] theorem waveDispersionCos_zero_dt (αI βI ω : ℝ) :
    waveDispersionCos αI βI ω 0 = 1 := by simp [waveDispersionCos]

@[simp] theorem waveDispersionCos_neg_freq (αI βI ω dt : ℝ) :
    waveDispersionCos αI βI (-ω) dt = waveDispersionCos αI βI ω dt := by simp [waveDispersionCos]

@[simp, grind =] theorem adjustedWaveFreq_zero_freq (αI βI dt : ℝ) :
    adjustedWaveFreq αI βI 0 dt = 0 := by simp [adjustedWaveFreq]

@[simp] theorem adjustedWaveFreq_neg_freq (αI βI ω dt : ℝ) :
    adjustedWaveFreq αI βI (-ω) dt = adjustedWaveFreq αI βI ω dt := by simp [adjustedWaveFreq]

/-- Nonnegativity of `adjustedWaveFreq` for `0 ≤ dt`. -/
theorem adjustedWaveFreq_nonneg {αI βI ω dt : ℝ} (hdt : 0 ≤ dt) :
    0 ≤ adjustedWaveFreq αI βI ω dt := div_nonneg (Real.arccos_nonneg _) hdt

/-- Strict positivity of the dispersion denominator `1 + αI * (ω * dt) ^ 2` for `0 ≤ αI`. -/
theorem dispersion_denom_pos {αI : ℝ} (hα : 0 ≤ αI) (ω dt : ℝ) :
    0 < 1 + αI * (ω * dt) ^ 2 := by linarith [mul_nonneg hα (sq_nonneg (ω * dt))]

private lemma one_sub_waveDispersionCos_consistent {αI ω dt : ℝ}
    (hden : 1 + αI * (ω * dt) ^ 2 ≠ 0) :
    1 - waveDispersionCos αI (1 - 2 * αI) ω dt =
      (ω * dt) ^ 2 / (2 * (1 + αI * (ω * dt) ^ 2)) := by
  rw [waveDispersionCos_def, eq_div_iff (mul_ne_zero two_ne_zero hden), sub_mul, one_mul,
    show (1 - (1 - 2 * αI) / 2 * (ω * dt) ^ 2) / (1 + αI * (ω * dt) ^ 2) *
      (2 * (1 + αI * (ω * dt) ^ 2)) =
      2 * ((1 - (1 - 2 * αI) / 2 * (ω * dt) ^ 2) / (1 + αI * (ω * dt) ^ 2) *
        (1 + αI * (ω * dt) ^ 2)) by ring, div_mul_cancel₀ _ hden]
  ring

/-- Upper bound `waveDispersionCos αI (1 - 2 * αI) ω dt ≤ 1` when `0 < 1 + αI * (ω * dt) ^ 2`. -/
theorem waveDispersionCos_le_one_of_denom_pos {αI ω dt : ℝ}
    (hden : 0 < 1 + αI * (ω * dt) ^ 2) :
    waveDispersionCos αI (1 - 2 * αI) ω dt ≤ 1 := by
  have hsub := one_sub_waveDispersionCos_consistent hden.ne'
  have hnn : 0 ≤ (ω * dt) ^ 2 / (2 * (1 + αI * (ω * dt) ^ 2)) := by positivity
  linarith

/-- Strict lower bound `-1 < waveDispersionCos αI (1 - 2 * αI) ω dt` for `1 / 4 ≤ αI`. -/
theorem neg_one_lt_waveDispersionCos_of_quarter_le {αI : ℝ} (hα : 1 / 4 ≤ αI) (ω dt : ℝ) :
    -1 < waveDispersionCos αI (1 - 2 * αI) ω dt := by
  rw [waveDispersionCos_def, lt_div_iff₀ (dispersion_denom_pos (by linarith) ω dt)]
  linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * αI - 1 / 2 by linarith) (sq_nonneg (ω * dt))]

/-- Unconditional admissibility `|waveDispersionCos αI (1 - 2 * αI) ω dt| ≤ 1` for `1 / 4 ≤ αI`. -/
theorem abs_waveDispersionCos_le_one_of_quarter_le {αI : ℝ} (hα : 1 / 4 ≤ αI) (ω dt : ℝ) :
    |waveDispersionCos αI (1 - 2 * αI) ω dt| ≤ 1 :=
  abs_le.mpr ⟨(neg_one_lt_waveDispersionCos_of_quarter_le hα ω dt).le,
    waveDispersionCos_le_one_of_denom_pos (dispersion_denom_pos (by linarith) ω dt)⟩

/-- Strict sub-Nyquist bound `adjustedWaveFreq αI (1 - 2 * αI) ω dt * dt < Real.pi` for
`1 / 4 ≤ αI` and `dt ≠ 0`. -/
theorem adjustedWaveFreq_mul_lt_pi_of_quarter_le {αI : ℝ} (hα : 1 / 4 ≤ αI) (ω : ℝ) {dt : ℝ}
    (hdt : dt ≠ 0) :
    adjustedWaveFreq αI (1 - 2 * αI) ω dt * dt < Real.pi := by
  rw [adjustedWaveFreq_def, div_mul_cancel₀ _ hdt, Real.arccos_lt_pi]
  exact neg_one_lt_waveDispersionCos_of_quarter_le hα ω dt

/-- Sharp explicit CFL admissibility criterion: `|waveDispersionCos 0 1 ω dt| ≤ 1 ↔ |ω * dt| ≤ 2`.
-/
theorem abs_waveDispersionCos_explicit_le_one_iff (ω dt : ℝ) :
    |waveDispersionCos 0 1 ω dt| ≤ 1 ↔ |ω * dt| ≤ 2 := by
  rw [show waveDispersionCos 0 1 ω dt = 1 - (ω * dt) ^ 2 / 2 by simp [waveDispersionCos]; ring,
    abs_le]
  refine ⟨fun ⟨hlo, _⟩ ↦ abs_le_of_sq_le_sq (by linarith) (by norm_num), fun hle ↦ ?_⟩
  have h2 : |ω * dt| ≤ |(2 : ℝ)| := by rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : (ω * dt) ^ 2 ≤ 4 := by linarith [sq_le_sq.mpr h2]
  exact ⟨by linarith, by linarith [sq_nonneg (ω * dt)]⟩

/-- Cosine recovery: for `dt ≠ 0` and `|waveDispersionCos αI βI ω dt| ≤ 1`,
`Real.cos (adjustedWaveFreq αI βI ω dt * dt) = waveDispersionCos αI βI ω dt`. -/
theorem cos_adjustedWaveFreq_mul {αI βI ω dt : ℝ} (hdt : dt ≠ 0)
    (hcos : |waveDispersionCos αI βI ω dt| ≤ 1) :
    Real.cos (adjustedWaveFreq αI βI ω dt * dt) = waveDispersionCos αI βI ω dt := by
  rw [adjustedWaveFreq_def, div_mul_cancel₀ _ hdt]
  exact Real.cos_arccos (abs_le.mp hcos).1 (abs_le.mp hcos).2

/-- Strict monotonicity of `ω ↦ adjustedWaveFreq αI (1 - 2 * αI) ω dt` on admissible nonnegative
frequencies for `0 ≤ αI` and `0 < dt`. -/
theorem adjustedWaveFreq_strictMono_of_mem_Icc {αI dt ω₁ ω₂ : ℝ} (hα : 0 ≤ αI) (hdt : 0 < dt)
    (hω₁ : 0 ≤ ω₁) (h12 : ω₁ < ω₂) (hadm : |waveDispersionCos αI (1 - 2 * αI) ω₂ dt| ≤ 1) :
    adjustedWaveFreq αI (1 - 2 * αI) ω₁ dt < adjustedWaveFreq αI (1 - 2 * αI) ω₂ dt := by
  have hden₁ : 0 < 1 + αI * (ω₁ * dt) ^ 2 := dispersion_denom_pos hα ω₁ dt
  have hden₂ : 0 < 1 + αI * (ω₂ * dt) ^ 2 := dispersion_denom_pos hα ω₂ dt
  have hsq : (ω₁ * dt) ^ 2 < (ω₂ * dt) ^ 2 := by
    have := mul_nonneg hω₁ hdt.le; have := mul_lt_mul_of_pos_right h12 hdt; nlinarith
  have hc_lt : waveDispersionCos αI (1 - 2 * αI) ω₂ dt <
      waveDispersionCos αI (1 - 2 * αI) ω₁ dt := by
    have h1 := one_sub_waveDispersionCos_consistent hden₁.ne'
    have h2 := one_sub_waveDispersionCos_consistent hden₂.ne'
    have hlt : (ω₁ * dt) ^ 2 / (2 * (1 + αI * (ω₁ * dt) ^ 2)) <
        (ω₂ * dt) ^ 2 / (2 * (1 + αI * (ω₂ * dt) ^ 2)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hmem₂ : waveDispersionCos αI (1 - 2 * αI) ω₂ dt ∈ Icc (-1) 1 := abs_le.mp hadm
  have hmem₁ : waveDispersionCos αI (1 - 2 * αI) ω₁ dt ∈ Icc (-1) 1 :=
    ⟨hmem₂.1.trans hc_lt.le, waveDispersionCos_le_one_of_denom_pos hden₁⟩
  rw [adjustedWaveFreq_def, adjustedWaveFreq_def]
  exact div_lt_div_of_pos_right (Real.strictAntiOn_arccos hmem₂ hmem₁ hc_lt) hdt

/-- Strict monotonicity of `ω ↦ adjustedWaveFreq αI (1 - 2 * αI) ω dt` on `[0, ∞)` for
`1 / 4 ≤ αI` and `0 < dt`. -/
theorem strictMonoOn_adjustedWaveFreq_of_quarter_le {αI dt : ℝ} (hα : 1 / 4 ≤ αI) (hdt : 0 < dt) :
    StrictMonoOn (fun ω ↦ adjustedWaveFreq αI (1 - 2 * αI) ω dt) (Ici 0) :=
  fun _ hω₁ ω₂ _ h12 ↦
    adjustedWaveFreq_strictMono_of_mem_Icc (by linarith) hdt hω₁ h12
      (abs_waveDispersionCos_le_one_of_quarter_le hα ω₂ dt)

/-- **Half-angle `Real.sinc` identity**: for `0 < 1 + αI * (ω * dt) ^ 2`, `0 < dt`, and
`|waveDispersionCos αI (1 - 2 * αI) ω dt| ≤ 1`,
`adjustedWaveFreq * Real.sinc (adjustedWaveFreq * dt / 2) = |ω| / √(1 + αI * (ω * dt) ^ 2)`. -/
theorem adjustedWaveFreq_mul_sinc_half_eq {αI ω dt : ℝ}
    (hden : 0 < 1 + αI * (ω * dt) ^ 2) (hdt : 0 < dt)
    (hcos : |waveDispersionCos αI (1 - 2 * αI) ω dt| ≤ 1) :
    adjustedWaveFreq αI (1 - 2 * αI) ω dt *
        Real.sinc (adjustedWaveFreq αI (1 - 2 * αI) ω dt * dt / 2) =
      |ω| / Real.sqrt (1 + αI * (ω * dt) ^ 2) := by
  by_cases hω : ω = 0
  · subst hω; simp
  · set θ : ℝ := Real.arccos (waveDispersionCos αI (1 - 2 * αI) ω dt)
    have hθ_eq : adjustedWaveFreq αI (1 - 2 * αI) ω dt * dt = θ := by
      rw [adjustedWaveFreq_def, div_mul_cancel₀ _ hdt.ne']
    have hsub := one_sub_waveDispersionCos_consistent hden.ne'
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr (by
      have hsq : 0 < (ω * dt) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hω hdt.ne')
      linarith [show 0 < (ω * dt) ^ 2 / (2 * (1 + αI * (ω * dt) ^ 2)) by positivity])
    have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi _
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin_sq : Real.sin (θ / 2) ^ 2 = (ω * dt / 2) ^ 2 / (1 + αI * (ω * dt) ^ 2) := by
      have hcos_θ : Real.cos θ = waveDispersionCos αI (1 - 2 * αI) ω dt :=
        Real.cos_arccos (abs_le.mp hcos).1 (abs_le.mp hcos).2
      have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have halg : (ω * dt) ^ 2 / (2 * (1 + αI * (ω * dt) ^ 2)) =
          2 * ((ω * dt / 2) ^ 2 / (1 + αI * (ω * dt) ^ 2)) := by
        have := hden.ne'; field_simp
      linarith
    have hsin_eq : Real.sin (θ / 2) = |ω| * (dt / 2) / Real.sqrt (1 + αI * (ω * dt) ^ 2) := by
      have hsqrt_nn : 0 ≤ |ω| * (dt / 2) / Real.sqrt (1 + αI * (ω * dt) ^ 2) := by positivity
      have hsq_eq : Real.sin (θ / 2) ^ 2 =
          (|ω| * (dt / 2) / Real.sqrt (1 + αI * (ω * dt) ^ 2)) ^ 2 := by
        symm; rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hden.le, hsin_sq]; ring
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq]
    have hdt_ne : dt ≠ 0 := hdt.ne'
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    rw [hθ_eq, Real.sinc_of_ne_zero (by linarith : θ / 2 ≠ 0), adjustedWaveFreq_def,
      show Real.arccos (waveDispersionCos αI (1 - 2 * αI) ω dt) = θ from rfl, hsin_eq]
    field_simp

/-- **Continuum consistency**: for any `αI ω : ℝ`, `adjustedWaveFreq αI (1 - 2 * αI) ω dt → |ω|`
as `dt → 0⁺`. -/
theorem tendsto_adjustedWaveFreq_nhdsWithin_zero (αI ω : ℝ) :
    Tendsto (fun dt ↦ adjustedWaveFreq αI (1 - 2 * αI) ω dt) (𝓝[>] 0) (𝓝 |ω|) := by
  have hden_lim : Tendsto (fun dt : ℝ ↦ 1 + αI * (ω * dt) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show ContinuousAt (fun dt : ℝ ↦ 1 + αI * (ω * dt) ^ 2) 0 by fun_prop).tendsto
      |>.mono_left nhdsWithin_le_nhds
  have hcos_lim : Tendsto (fun dt : ℝ ↦ waveDispersionCos αI (1 - 2 * αI) ω dt) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt
        (fun dt : ℝ ↦ (1 - (1 - 2 * αI) / 2 * (ω * dt) ^ 2) / (1 + αI * (ω * dt) ^ 2)) 0 := by
      fun_prop (disch := norm_num)
    simpa [waveDispersionCos_def] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hsinc_lim : Tendsto
      (fun dt : ℝ ↦ Real.sinc (Real.arccos (waveDispersionCos αI (1 - 2 * αI) ω dt) / 2))
      (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun y : ℝ ↦ Real.sinc (Real.arccos y / 2)) := by fun_prop
    simpa only [Function.comp_def, Real.arccos_one, zero_div, Real.sinc_zero] using
      (h.continuousAt (x := 1)).tendsto.comp hcos_lim
  have hdiv_lim : Tendsto
      (fun dt : ℝ ↦ (|ω| / Real.sqrt (1 + αI * (ω * dt) ^ 2)) /
        Real.sinc (Real.arccos (waveDispersionCos αI (1 - 2 * αI) ω dt) / 2))
      (𝓝[>] 0) (𝓝 |ω|) := by
    have h : ContinuousAt (fun dt : ℝ ↦ (|ω| / Real.sqrt (1 + αI * (ω * dt) ^ 2)) /
        Real.sinc (Real.arccos ((1 - (1 - 2 * αI) / 2 * (ω * dt) ^ 2) /
          (1 + αI * (ω * dt) ^ 2)) / 2)) 0 := by fun_prop (disch := simp [Real.arccos_one])
    simpa [waveDispersionCos_def, Real.arccos_one] using h.tendsto.mono_left nhdsWithin_le_nhds
  refine hdiv_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_lim.eventually (Ioi_mem_nhds zero_lt_one),
    hcos_lim.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
    hsinc_lim.eventually (Ioi_mem_nhds zero_lt_one)] with dt hdt hden hcos_lo hsinc_pos
  have hid := adjustedWaveFreq_mul_sinc_half_eq hden hdt
    (abs_le.mpr ⟨hcos_lo.le, waveDispersionCos_le_one_of_denom_pos hden⟩)
  rw [adjustedWaveFreq_def, div_mul_cancel₀ _ hdt.ne'] at hid
  rw [← hid, adjustedWaveFreq_def, mul_div_cancel_right₀ _ hsinc_pos.ne']

end WaveDispersion

/-! ### 4. Exact Discrete Standing-Wave Propagation (Time-Discretization Error Removal) -/

section ExactStandingWave

/-- Forcing scaling factor `βI + 2 * αI * Real.cos (ωAdj * dt)` of the `(αI, βI, αI)` average. -/
noncomputable def waveForcingFactor (αI βI ωAdj dt : ℝ) : ℝ := βI + 2 * αI * Real.cos (ωAdj * dt)

theorem waveForcingFactor_def (αI βI ωAdj dt : ℝ) :
    waveForcingFactor αI βI ωAdj dt = βI + 2 * αI * Real.cos (ωAdj * dt) := rfl

@[simp, grind =] theorem waveForcingFactor_zero_freq (αI βI dt : ℝ) :
    waveForcingFactor αI βI 0 dt = βI + 2 * αI := by simp [waveForcingFactor]

@[simp] theorem waveForcingFactor_neg_freq (αI βI ωAdj dt : ℝ) :
    waveForcingFactor αI βI (-ωAdj) dt = waveForcingFactor αI βI ωAdj dt := by
  simp [waveForcingFactor]

/-- Evaluation of `waveForcingFactor` at `adjustedWaveFreq`: equals `1 / (1 + αI * (ω * dt) ^ 2)`.
-/
theorem waveForcingFactor_adjustedWaveFreq {αI ω dt : ℝ}
    (hden : 1 + αI * (ω * dt) ^ 2 ≠ 0) (hdt : dt ≠ 0)
    (hcos : |waveDispersionCos αI (1 - 2 * αI) ω dt| ≤ 1) :
    waveForcingFactor αI (1 - 2 * αI) (adjustedWaveFreq αI (1 - 2 * αI) ω dt) dt =
      1 / (1 + αI * (ω * dt) ^ 2) := by
  rw [waveForcingFactor_def, cos_adjustedWaveFreq_mul hdt hcos, waveDispersionCos_def,
    eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma symmetricWaveStep_cos_smul_iff_residual (L : V →ₗ[ℝ] V) {αI ω dt : ℝ}
    (hden : 1 + αI * (ω * dt) ^ 2 ≠ 0) (hdt : dt ≠ 0)
    (hcos : |waveDispersionCos αI (1 - 2 * αI) ω dt| ≤ 1) (u f : V) (n : ℤ) :
    IsSymmetricWaveStep L αI (1 - 2 * αI) dt
      (fun k ↦ (Real.cos (adjustedWaveFreq αI (1 - 2 * αI) ω dt * ((k : ℝ) * dt)) *
        waveForcingFactor αI (1 - 2 * αI) (adjustedWaveFreq αI (1 - 2 * αI) ω dt) dt) • f)
      (fun k ↦ Real.cos (adjustedWaveFreq αI (1 - 2 * αI) ω dt * ((k : ℝ) * dt)) • u) n ↔
      (Real.cos (adjustedWaveFreq αI (1 - 2 * αI) ω dt * ((n : ℝ) * dt)) *
        waveForcingFactor αI (1 - 2 * αI) (adjustedWaveFreq αI (1 - 2 * αI) ω dt) dt) •
        (L u + ω ^ 2 • u - f) = 0 := by
  set ωAdj := adjustedWaveFreq αI (1 - 2 * αI) ω dt
  have hcoeff : 2 * (Real.cos (ωAdj * dt) - 1) / dt ^ 2 =
      -(ω ^ 2 * waveForcingFactor αI (1 - 2 * αI) ωAdj dt) := by
    have hsub := one_sub_waveDispersionCos_consistent hden
    have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
    rw [cos_adjustedWaveFreq_mul hdt hcos, waveForcingFactor_adjustedWaveFreq hden hdt hcos,
      show waveDispersionCos αI (1 - 2 * αI) ω dt - 1 =
        -((ω * dt) ^ 2 / (2 * (1 + αI * (ω * dt) ^ 2))) by linarith]
    field_simp
  rw [isSymmetricWaveStep_def, centralSecondDiff_cos_smul, hcoeff]
  have harg : αI • (Real.cos (ωAdj * (((n + 1 : ℤ) : ℝ) * dt)) • u) +
      (1 - 2 * αI) • (Real.cos (ωAdj * ((n : ℝ) * dt)) • u) +
      αI • (Real.cos (ωAdj * (((n - 1 : ℤ) : ℝ) * dt)) • u) =
      (Real.cos (ωAdj * ((n : ℝ) * dt)) * waveForcingFactor αI (1 - 2 * αI) ωAdj dt) • u := by
    rw [smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]; congr 1
    rw [waveForcingFactor_def]; linear_combination αI * cos_add_one_add_cos_sub_one ωAdj dt n
  rw [harg, map_smul]
  set c : ℝ := Real.cos (ωAdj * ((n : ℝ) * dt)) * waveForcingFactor αI (1 - 2 * αI) ωAdj dt
  rw [show (-(ω ^ 2 * waveForcingFactor αI (1 - 2 * αI) ωAdj dt) *
        Real.cos (ωAdj * ((n : ℝ) * dt))) • u = -(c • (ω ^ 2 • u)) by
      rw [smul_smul, ← neg_smul]; congr 1; dsimp only [c]; ring,
    smul_sub, smul_add, eq_comm, ← sub_eq_zero,
    show c • L u - c • f - -(c • (ω ^ 2 • u)) = c • L u + c • (ω ^ 2 • u) - c • f by abel]

/-- **Exact discrete standing-wave propagation**: if `L u + ω ^ 2 • u = f`, then the discrete
cosine standing wave at `adjustedWaveFreq` satisfies `IsSymmetricWaveStep` for every `n : ℤ`. -/
theorem isSymmetricWaveStep_cos_smul_of_helmholtz {L : V →ₗ[ℝ] V} {αI ω dt : ℝ}
    (hden : 1 + αI * (ω * dt) ^ 2 ≠ 0) (hdt : dt ≠ 0)
    (hcos : |waveDispersionCos αI (1 - 2 * αI) ω dt| ≤ 1) {u f : V}
    (hhelm : L u + ω ^ 2 • u = f) (n : ℤ) :
    let ωAdj := adjustedWaveFreq αI (1 - 2 * αI) ω dt
    IsSymmetricWaveStep L αI (1 - 2 * αI) dt
      (fun k ↦ (Real.cos (ωAdj * ((k : ℝ) * dt)) *
        waveForcingFactor αI (1 - 2 * αI) ωAdj dt) • f)
      (fun k ↦ Real.cos (ωAdj * ((k : ℝ) * dt)) • u) n := by
  dsimp only
  rw [symmetricWaveStep_cos_smul_iff_residual L hden hdt hcos u f n, hhelm, sub_self, smul_zero]

/-- **Exact Helmholtz equivalence at `n = 0`**: the discrete standing wave at `adjustedWaveFreq`
satisfies `IsSymmetricWaveStep` at `n = 0` if and only if `L u + ω ^ 2 • u = f`. -/
theorem isSymmetricWaveStep_cos_smul_zero_iff {L : V →ₗ[ℝ] V} {αI ω dt : ℝ}
    (hden : 1 + αI * (ω * dt) ^ 2 ≠ 0) (hdt : dt ≠ 0)
    (hcos : |waveDispersionCos αI (1 - 2 * αI) ω dt| ≤ 1) (u f : V) :
    let ωAdj := adjustedWaveFreq αI (1 - 2 * αI) ω dt
    IsSymmetricWaveStep L αI (1 - 2 * αI) dt
      (fun k ↦ (Real.cos (ωAdj * ((k : ℝ) * dt)) *
        waveForcingFactor αI (1 - 2 * αI) ωAdj dt) • f)
      (fun k ↦ Real.cos (ωAdj * ((k : ℝ) * dt)) • u) 0 ↔
      L u + ω ^ 2 • u = f := by
  dsimp only
  rw [symmetricWaveStep_cos_smul_iff_residual L hden hdt hcos u f 0]
  have hfac_ne : waveForcingFactor αI (1 - 2 * αI)
      (adjustedWaveFreq αI (1 - 2 * αI) ω dt) dt ≠ 0 := by
    rw [waveForcingFactor_adjustedWaveFreq hden hdt hcos]; exact one_div_ne_zero hden
  simp only [Int.cast_zero, zero_mul, mul_zero, Real.cos_zero, one_mul, smul_eq_zero, hfac_ne,
    false_or, sub_eq_zero]

end ExactStandingWave

/-! ### 5. Fractional-Endpoint Composite Trapezoidal Quadrature -/

section FractionalTrapezoidal

/-- Quadrature weight at uniform grid node `n * dt` for the fractional-endpoint composite
trapezoidal rule on `[0, T]` with `T ∈ [q * dt, (q + 1) * dt]`. -/
noncomputable def fractionalTrapWeight (dt T : ℝ) (q n : ℕ) : ℝ :=
  if q = 0 then
    if n = 0 then T * (1 - T / (2 * dt)) else if n = 1 then T ^ 2 / (2 * dt) else 0
  else if n = 0 then dt / 2
  else if n < q then dt
  else if n = q then dt / 2 + (T - (q : ℝ) * dt) * (1 - (T - (q : ℝ) * dt) / (2 * dt))
  else if n = q + 1 then (T - (q : ℝ) * dt) ^ 2 / (2 * dt)
  else 0

theorem fractionalTrapWeight_def (dt T : ℝ) (q n : ℕ) :
    fractionalTrapWeight dt T q n =
      if q = 0 then
        if n = 0 then T * (1 - T / (2 * dt)) else if n = 1 then T ^ 2 / (2 * dt) else 0
      else if n = 0 then dt / 2
      else if n < q then dt
      else if n = q then dt / 2 + (T - (q : ℝ) * dt) * (1 - (T - (q : ℝ) * dt) / (2 * dt))
      else if n = q + 1 then (T - (q : ℝ) * dt) ^ 2 / (2 * dt)
      else 0 := rfl

/-- All weights beyond index `q + 1` vanish. -/
theorem fractionalTrapWeight_eq_zero_of_gt (dt T : ℝ) {q n : ℕ} (hn : q + 1 < n) :
    fractionalTrapWeight dt T q n = 0 := by
  rw [fractionalTrapWeight_def]; split_ifs <;> first | rfl | omega

/-- Decomposition into `intervalIntegral.compositeTrapezoidal` on `[0, q * dt]` plus the
linear-interpolated fractional tail on `[q * dt, T]`. -/
theorem sum_fractionalTrapWeight_mul_eq (f : ℝ → ℝ) (dt T : ℝ) (q : ℕ) :
    ∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n * f ((n : ℝ) * dt) =
      intervalIntegral.compositeTrapezoidal f 0 ((q : ℝ) * dt) q +
        ((T - (q : ℝ) * dt) * (1 - (T - (q : ℝ) * dt) / (2 * dt)) * f ((q : ℝ) * dt) +
          (T - (q : ℝ) * dt) ^ 2 / (2 * dt) * f (((q + 1 : ℕ) : ℝ) * dt)) := by
  by_cases hq : q = 0
  · subst hq; simp [Finset.sum_range_succ, fractionalTrapWeight_def]
  · have hstep : intervalIntegral.trapezoidalStep 0 ((q : ℝ) * dt) q = dt := by
      rw [intervalIntegral.trapezoidalStep_def, sub_zero,
        mul_div_cancel_left₀ dt (Nat.cast_ne_zero.mpr hq)]
    have hnode : ∀ k : ℕ, intervalIntegral.trapezoidalNode 0 ((q : ℝ) * dt) q k = (k : ℝ) * dt :=
      fun k ↦ by rw [intervalIntegral.trapezoidalNode_def, hstep, zero_add]
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f 0 ((q : ℝ) * dt) hq, hstep]
    simp only [hnode]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : ∑ n ∈ Finset.range q, fractionalTrapWeight dt T q n * f ((n : ℝ) * dt) =
        (dt / 2) * f 0 + ∑ n ∈ Finset.Ico 1 q, dt * f ((n : ℝ) * dt) := by
      rw [show Finset.range q = insert 0 (Finset.Ico 1 q) by ext n; simp; omega,
        Finset.sum_insert (by simp),
        show fractionalTrapWeight dt T q 0 = dt / 2 by simp [fractionalTrapWeight_def, hq],
        Nat.cast_zero, zero_mul]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rcases Finset.mem_Ico.mp hn with ⟨hn1, hnq⟩
      rw [show fractionalTrapWeight dt T q n = dt by
        rw [fractionalTrapWeight_def]; split_ifs <;> first | rfl | omega]
    rw [hsplit, show fractionalTrapWeight dt T q q =
        dt / 2 + (T - (q : ℝ) * dt) * (1 - (T - (q : ℝ) * dt) / (2 * dt)) by
          simp [fractionalTrapWeight_def, hq],
      show fractionalTrapWeight dt T q (q + 1) = (T - (q : ℝ) * dt) ^ 2 / (2 * dt) by
        simp [fractionalTrapWeight_def, hq], ← Finset.mul_sum]; ring

/-- **Partition of unity**: the fractional-endpoint composite trapezoidal weights sum to `T`. -/
theorem sum_fractionalTrapWeight_eq (dt T : ℝ) (q : ℕ) :
    ∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n = T := by
  have h := sum_fractionalTrapWeight_mul_eq (fun _ ↦ (1 : ℝ)) dt T q
  simp only [mul_one] at h; rw [h]
  by_cases hq : q = 0
  · subst hq; simp only [Nat.cast_zero, zero_mul, intervalIntegral.compositeTrapezoidal_zero_steps,
      zero_add, sub_zero]; ring
  · rw [intervalIntegral.compositeTrapezoidal_const 1 0 ((q : ℝ) * dt) hq]; ring

/-- **Linear moment exactness**: for `dt ≠ 0`, the weighted node sum equals `T ^ 2 / 2`. -/
theorem sum_fractionalTrapWeight_mul_node_eq {dt : ℝ} (hdt : dt ≠ 0) (T : ℝ) (q : ℕ) :
    ∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n * ((n : ℝ) * dt) = T ^ 2 / 2 := by
  have h := sum_fractionalTrapWeight_mul_eq id dt T q; simp only [id_eq] at h; rw [h]
  have hcomp : intervalIntegral.compositeTrapezoidal id 0 ((q : ℝ) * dt) q =
      ((q : ℝ) * dt) ^ 2 / 2 := by
    by_cases hq : q = 0
    · subst hq; simp
    · have ha := intervalIntegral.compositeTrapezoidal_affine 1 0 0 ((q : ℝ) * dt) hq
      simp only [one_mul, add_zero] at ha
      change intervalIntegral.compositeTrapezoidal (fun x : ℝ ↦ x) 0 ((q : ℝ) * dt) q = _
      rw [ha, integral_id]; ring
  rw [hcomp]; push_cast; field_simp; ring

/-- **Affine exactness**: for `dt ≠ 0`, the rule integrates `t ↦ a + b * t` on `[0, T]` exactly. -/
theorem sum_fractionalTrapWeight_affine {dt : ℝ} (hdt : dt ≠ 0) (T a b : ℝ) (q : ℕ) :
    ∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n * (a + b * ((n : ℝ) * dt)) =
      ∫ t in (0 : ℝ)..T, (a + b * t) := by
  have hsum : ∑ n ∈ Finset.range (q + 2),
        fractionalTrapWeight dt T q n * (a + b * ((n : ℝ) * dt)) =
      a * (∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n) +
        b * (∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n * ((n : ℝ) * dt)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ b * t) volume 0 T :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 T
  rw [hsum, sum_fractionalTrapWeight_eq, sum_fractionalTrapWeight_mul_node_eq hdt,
    intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- At any grid endpoint `T = q * dt`, the rule reduces identically to `compositeTrapezoidal`. -/
theorem sum_fractionalTrapWeight_eq_compositeTrapezoidal (f : ℝ → ℝ) (dt : ℝ) (q : ℕ) :
    ∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt ((q : ℝ) * dt) q n * f ((n : ℝ) * dt) =
      intervalIntegral.compositeTrapezoidal f 0 ((q : ℝ) * dt) q := by
  rw [sum_fractionalTrapWeight_mul_eq]; simp

private lemma abs_sub_linearInterp_le {f f' f'' : ℝ → ℝ} {a b M t : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M) (ht : t ∈ Icc a b) :
    |f t - (f a + (t - a) / (b - a) * (f b - f a))| ≤ M / 2 * (t - a) * (b - t) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rcases eq_or_lt_of_le ht.1 with rfl | hta; · simp
  rcases eq_or_lt_of_le ht.2 with rfl | htb; · simp [div_self hba]
  let P : ℝ → ℝ := fun x ↦ f a + (x - a) / (b - a) * (f b - f a)
  let c : ℝ := (f t - P t) / ((t - a) * (t - b))
  let g : ℝ → ℝ := fun x ↦ f x - P x - c * ((x - a) * (x - b))
  let g' : ℝ → ℝ := fun x ↦ f' x - (f b - f a) / (b - a) - c * (2 * x - (a + b))
  have hg_d : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hP : HasDerivAt P ((f b - f a) / (b - a)) x := by
      convert ((((hasDerivAt_id' x).sub_const a).div_const (b - a)).mul_const
        (f b - f a)).const_add (f a) using 1; ring
    have hq : HasDerivAt (fun y : ℝ ↦ c * ((y - a) * (y - b))) (c * (2 * x - (a + b))) x := by
      convert (((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).sub_const b)).const_mul c
        using 1; ring
    exact ((hf x hx).sub hP).sub hq
  have hg'_d : ∀ x ∈ Icc a b, HasDerivAt g' (f'' x - 2 * c) x := fun x hx ↦ by
    have hq' : HasDerivAt (fun y : ℝ ↦ c * (2 * y - (a + b))) (2 * c) x := by
      convert ((((hasDerivAt_id' x).const_mul 2).sub_const (a + b)).const_mul c) using 1; ring
    exact ((hf' x hx).sub_const _).sub hq'
  have hprod : (t - a) * (t - b) ≠ 0 := mul_ne_zero (sub_pos.mpr hta).ne' (sub_neg.mpr htb).ne
  have hga : g a = 0 := by simp [g, P]
  have hgb : g b = 0 := by dsimp only [g, P]; rw [div_self hba]; ring
  have hgt : g t = 0 := by dsimp only [g, c]; rw [div_mul_cancel₀ _ hprod, sub_self]
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_zero hta
    (fun x hx ↦ (hg_d x ⟨hx.1, hx.2.trans htb.le⟩).continuousAt.continuousWithinAt)
    (hga.trans hgt.symm) (fun x hx ↦ hg_d x ⟨hx.1.le, hx.2.le.trans htb.le⟩)
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_zero htb
    (fun x hx ↦ (hg_d x ⟨hta.le.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
    (hgt.trans hgb.symm) (fun x hx ↦ hg_d x ⟨hta.le.trans hx.1.le, hx.2.le⟩)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1)
    (fun x hx ↦
      (hg'_d x ⟨hξ₁.1.le.trans hx.1, hx.2.trans hξ₂.2.le⟩).continuousAt.continuousWithinAt)
    (hξ₁_eq.trans hξ₂_eq.symm)
    (fun x hx ↦ hg'_d x ⟨hξ₁.1.le.trans hx.1.le, hx.2.le.trans hξ₂.2.le⟩)
  have hft : f t - P t = (f'' ξ / 2) * ((t - a) * (t - b)) :=
    (div_eq_iff hprod).mp (show c = f'' ξ / 2 by linarith)
  have hnn : 0 ≤ (t - a) * (b - t) := mul_nonneg (sub_nonneg.mpr hta.le) (sub_nonneg.mpr htb.le)
  have habs_prod : |(t - a) * (t - b)| = (t - a) * (b - t) := by
    rw [show (t - a) * (t - b) = -((t - a) * (b - t)) by ring, abs_neg, abs_of_nonneg hnn]
  rw [show f t - (f a + (t - a) / (b - a) * (f b - f a)) = f t - P t from rfl, hft, abs_mul,
    abs_div, show |(2 : ℝ)| = 2 by norm_num, habs_prod]
  have hdiv : |f'' ξ| / 2 ≤ M / 2 :=
    div_le_div_of_nonneg_right (hM ξ ⟨hξ₁.1.le.trans hξ.1.le, hξ.2.le.trans hξ₂.2.le⟩) zero_le_two
  calc |f'' ξ| / 2 * ((t - a) * (b - t)) ≤ M / 2 * ((t - a) * (b - t)) :=
        mul_le_mul_of_nonneg_right hdiv hnn
    _ = M / 2 * (t - a) * (b - t) := by ring

private lemma integral_linearInterp_eq (f : ℝ → ℝ) {a dt T : ℝ} (hdt : dt ≠ 0) :
    ∫ t in a..T, (f a + (t - a) / dt * (f (a + dt) - f a)) =
      (T - a) * (1 - (T - a) / (2 * dt)) * f a + (T - a) ^ 2 / (2 * dt) * f (a + dt) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t - a) / dt * (f (a + dt) - f a)) volume a T :=
    (((continuous_id.sub continuous_const).div_const dt).mul continuous_const).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) a, sub_self, integral_id]
  field_simp; ring

private lemma integral_partial_peano_kernel (a dt T : ℝ) :
    ∫ t in a..T, (t - a) * (a + dt - t) = (T - a) ^ 2 * (3 * dt - 2 * (T - a)) / 6 := by
  have hrew : (fun t : ℝ ↦ (t - a) * (a + dt - t)) =
      fun t ↦ dt * (t - a) - (t - a) ^ 2 := funext fun t ↦ by ring
  have h1 : IntervalIntegrable (fun u : ℝ ↦ dt * u) volume 0 (T - a) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2) volume 0 (T - a) :=
    (continuous_pow 2).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ dt * u - u ^ 2) a, sub_self,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  ring

/-- **Sharp $O(\Delta t^2)$ error bound** for the fractional-endpoint composite trapezoidal rule on
`[0, T]` with `T ∈ [q * dt, (q + 1) * dt]` (`0 < dt`) and `C^2` integrand satisfying `|f''| ≤ M`. -/
theorem abs_integral_sub_fractionalTrap_le_sharp {f f' f'' : ℝ → ℝ} {dt T M : ℝ} {q : ℕ}
    (hdt : 0 < dt) (hT_lo : (q : ℝ) * dt ≤ T) (hT_hi : T ≤ ((q + 1 : ℕ) : ℝ) * dt)
    (hf : ∀ x ∈ Icc 0 (((q + 1 : ℕ) : ℝ) * dt), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc 0 (((q + 1 : ℕ) : ℝ) * dt), HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume 0 (((q + 1 : ℕ) : ℝ) * dt))
    (hM : ∀ x ∈ Icc 0 (((q + 1 : ℕ) : ℝ) * dt), |f'' x| ≤ M) :
    |(∫ t in (0 : ℝ)..T, f t) -
        ∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n * f ((n : ℝ) * dt)| ≤
      M * ((q : ℝ) * dt ^ 3 +
        (T - (q : ℝ) * dt) ^ 2 * (3 * dt - 2 * (T - (q : ℝ) * dt))) / 12 := by
  set a : ℝ := (q : ℝ) * dt
  set b : ℝ := ((q + 1 : ℕ) : ℝ) * dt
  have hb_eq : b = a + dt := by dsimp only [a, b]; push_cast; ring
  have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg q) hdt.le
  have hab : a < b := by linarith
  have hf_cont : ContinuousOn f (Icc 0 b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hsplit : ∫ t in (0 : ℝ)..T, f t = (∫ t in (0 : ℝ)..a, f t) + ∫ t in a..T, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono (Icc_subset_Icc_right hab.le)).intervalIntegrable_of_Icc ha_nn)
      ((hf_cont.mono (Icc_subset_Icc ha_nn hT_hi)).intervalIntegrable_of_Icc hT_lo)).symm
  rw [hsplit, sum_fractionalTrapWeight_mul_eq]
  have hmain : |(∫ t in (0 : ℝ)..a, f t) - intervalIntegral.compositeTrapezoidal f 0 a q| ≤
      M * ((q : ℝ) * dt ^ 3) / 12 := by
    by_cases hq : q = 0
    · subst hq; simp [a]
    · have hsub : Icc 0 a ⊆ Icc 0 b := Icc_subset_Icc_right hab.le
      have hf''_a : IntervalIntegrable f'' volume 0 a := hf''.mono_set (by
        rw [uIcc_of_le ha_nn, uIcc_of_le (ha_nn.trans hab.le)]; exact hsub)
      have hcomp := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le ha_nn
        (Nat.pos_of_ne_zero hq) (fun x hx ↦ hf x (hsub hx)) (fun x hx ↦ hf' x (hsub hx)) hf''_a
        (fun x hx ↦ hM x (hsub hx))
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      rwa [show M * (a - 0) ^ 3 / (12 * (q : ℝ) ^ 2) = M * ((q : ℝ) * dt ^ 3) / 12 by
        dsimp only [a]; field_simp; ring] at hcomp
  have htail : |(∫ t in a..T, f t) -
        ((T - a) * (1 - (T - a) / (2 * dt)) * f a + (T - a) ^ 2 / (2 * dt) * f b)| ≤
      M * ((T - a) ^ 2 * (3 * dt - 2 * (T - a))) / 12 := by
    let P : ℝ → ℝ := fun t ↦ f a + (t - a) / dt * (f b - f a)
    have hP_int : ∫ t in a..T, P t =
        (T - a) * (1 - (T - a) / (2 * dt)) * f a + (T - a) ^ 2 / (2 * dt) * f b := by
      dsimp only [P]; rw [hb_eq]; exact integral_linearInterp_eq f hdt.ne'
    have hf_aT : IntervalIntegrable f volume a T :=
      (hf_cont.mono (Icc_subset_Icc ha_nn hT_hi)).intervalIntegrable_of_Icc hT_lo
    have hP_aT : IntervalIntegrable P volume a T :=
      (continuous_const.add (((continuous_id.sub continuous_const).div_const dt).mul
        continuous_const)).intervalIntegrable a T
    rw [← hP_int, ← intervalIntegral.integral_sub hf_aT hP_aT]
    have hsub_ab : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha_nn
    have hmono : |∫ t in a..T, (f t - P t)| ≤ ∫ t in a..T, (M / 2) * ((t - a) * (a + dt - t)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hT_lo).trans ?_
      refine intervalIntegral.integral_mono_on hT_lo (hf_aT.sub hP_aT).abs
        ((continuous_const.mul ((continuous_id.sub continuous_const).mul
          (continuous_const.sub continuous_id))).intervalIntegrable a T) fun t ht ↦ ?_
      have hpt := abs_sub_linearInterp_le hab (fun x hx ↦ hf x (hsub_ab hx))
        (fun x hx ↦ hf' x (hsub_ab hx)) (fun x hx ↦ hM x (hsub_ab hx)) ⟨ht.1, ht.2.trans hT_hi⟩
      rw [show b - a = dt by linarith, show b - t = a + dt - t by linarith] at hpt; linarith
    calc |∫ t in a..T, (f t - P t)| ≤ ∫ t in a..T, (M / 2) * ((t - a) * (a + dt - t)) := hmono
      _ = (M / 2) * ((T - a) ^ 2 * (3 * dt - 2 * (T - a)) / 6) := by
          rw [intervalIntegral.integral_const_mul, integral_partial_peano_kernel]
      _ = M * ((T - a) ^ 2 * (3 * dt - 2 * (T - a))) / 12 := by ring
  have htri := abs_add_le
    ((∫ t in (0 : ℝ)..a, f t) - intervalIntegral.compositeTrapezoidal f 0 a q)
    ((∫ t in a..T, f t) -
      ((T - a) * (1 - (T - a) / (2 * dt)) * f a + (T - a) ^ 2 / (2 * dt) * f b))
  rw [show ((∫ t in (0 : ℝ)..a, f t) + ∫ t in a..T, f t) -
      (intervalIntegral.compositeTrapezoidal f 0 a q +
        ((T - a) * (1 - (T - a) / (2 * dt)) * f a + (T - a) ^ 2 / (2 * dt) * f b)) =
      ((∫ t in (0 : ℝ)..a, f t) - intervalIntegral.compositeTrapezoidal f 0 a q) +
        ((∫ t in a..T, f t) -
          ((T - a) * (1 - (T - a) / (2 * dt)) * f a + (T - a) ^ 2 / (2 * dt) * f b)) by ring]
  linarith

/-- **Uniform $O(\Delta t^2)$ error bound** `3 * M * T * dt ^ 2 / 32` independent of `q`. -/
theorem abs_integral_sub_fractionalTrap_le {f f' f'' : ℝ → ℝ} {dt T M : ℝ} {q : ℕ}
    (hdt : 0 < dt) (hT_lo : (q : ℝ) * dt ≤ T) (hT_hi : T ≤ ((q + 1 : ℕ) : ℝ) * dt)
    (hf : ∀ x ∈ Icc 0 (((q + 1 : ℕ) : ℝ) * dt), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc 0 (((q + 1 : ℕ) : ℝ) * dt), HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume 0 (((q + 1 : ℕ) : ℝ) * dt))
    (hM : ∀ x ∈ Icc 0 (((q + 1 : ℕ) : ℝ) * dt), |f'' x| ≤ M) :
    |(∫ t in (0 : ℝ)..T, f t) -
        ∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n * f ((n : ℝ) * dt)| ≤
      3 * M * T * dt ^ 2 / 32 := by
  have hM_nn : 0 ≤ M :=
    (abs_nonneg _).trans (hM 0 ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) hdt.le⟩)
  have hsharp := abs_integral_sub_fractionalTrap_le_sharp hdt hT_lo hT_hi hf hf' hf'' hM
  set r : ℝ := T - (q : ℝ) * dt
  have hr_nn : 0 ≤ r := sub_nonneg.mpr hT_lo
  have htail_le : r ^ 2 * (3 * dt - 2 * r) ≤ (9 / 8) * r * dt ^ 2 := by
    linarith [show (0 : ℝ) ≤ r * (3 * dt - 4 * r) ^ 2 / 8 by positivity]
  have hnum : (q : ℝ) * dt ^ 3 + r ^ 2 * (3 * dt - 2 * r) ≤ (9 / 8) * T * dt ^ 2 := by
    have hq_nn : 0 ≤ (q : ℝ) * dt ^ 3 := by positivity
    rw [show T = (q : ℝ) * dt + r by dsimp only [r]; ring]; linarith
  calc |(∫ t in (0 : ℝ)..T, f t) -
        ∑ n ∈ Finset.range (q + 2), fractionalTrapWeight dt T q n * f ((n : ℝ) * dt)|
        ≤ M * ((q : ℝ) * dt ^ 3 + r ^ 2 * (3 * dt - 2 * r)) / 12 := hsharp
    _ ≤ M * ((9 / 8) * T * dt ^ 2) / 12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hM_nn) (by norm_num)
    _ = 3 * M * T * dt ^ 2 / 32 := by ring

end FractionalTrapezoidal

/-! ### 6. Nontrivial Witnesses and Sharpness -/

section Witnesses

/-- Nontrivial witness for the explicit (`αI = 0, βI = 1`) symmetric wave step on `ℝ`. -/
theorem isSymmetricWaveStep_explicit_witness (n : ℤ) :
    let ωAdj := adjustedWaveFreq 0 1 1 1
    IsSymmetricWaveStep (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0 1 1
      0 (fun k ↦ Real.cos (ωAdj * (k : ℝ))) n := by
  dsimp only
  have hcos : |waveDispersionCos 0 1 1 1| ≤ 1 :=
    (abs_waveDispersionCos_explicit_le_one_iff 1 1).mpr (by norm_num)
  have h := isSymmetricWaveStep_cos_smul_of_helmholtz (L := (-LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (αI := 0) (ω := 1) (dt := 1) (by norm_num) one_ne_zero
    (by simpa only [mul_zero, sub_zero] using hcos) (u := (1 : ℝ)) (f := (0 : ℝ)) (by simp) n
  simpa only [mul_zero, sub_zero, smul_zero, mul_one, smul_eq_mul,
    show (fun _ : ℤ ↦ (0 : ℝ)) = (0 : ℤ → ℝ) from rfl] using h

/-- Nontrivial witness for the implicit trapezoidal (`αI = 1 / 2, βI = 0`) wave step on `ℝ`. -/
theorem isSymmetricWaveStep_trapezoidal_witness (n : ℤ) :
    let ωAdj := adjustedWaveFreq (1 / 2) 0 2 1
    IsSymmetricWaveStep (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (1 / 2) 0 1
      (fun k ↦ Real.cos (ωAdj * (k : ℝ)) * waveForcingFactor (1 / 2) 0 ωAdj 1 * 3)
      (fun k ↦ Real.cos (ωAdj * (k : ℝ))) n := by
  dsimp only
  have hβ : (1 : ℝ) - 2 * (1 / 2 : ℝ) = 0 := by norm_num
  have h := isSymmetricWaveStep_cos_smul_of_helmholtz (L := (-LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (αI := 1 / 2) (ω := 2) (dt := 1) (by norm_num) one_ne_zero
    (abs_waveDispersionCos_le_one_of_quarter_le (by norm_num) 2 1)
    (u := (1 : ℝ)) (f := (3 : ℝ)) (by norm_num) n
  simpa only [hβ, mul_one, smul_eq_mul] using h

/-- Negative witness showing `IsSymmetricWaveStep` fails on `ℝ` for inconsistent forcing. -/
theorem not_isSymmetricWaveStep_witness :
    ¬ IsSymmetricWaveStep (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0 1 1 (fun _ ↦ (1 : ℝ)) 0 0 := by
  simp [IsSymmetricWaveStep]

/-- Explicit CFL boundary witness: `ω * dt = 2` is admissible. -/
theorem abs_waveDispersionCos_explicit_two : |waveDispersionCos 0 1 2 1| ≤ 1 :=
  (abs_waveDispersionCos_explicit_le_one_iff 2 1).mpr (by norm_num)

/-- Explicit CFL sharpness counterexample: `ω * dt = 3` is inadmissible. -/
theorem not_abs_waveDispersionCos_explicit_three : ¬ |waveDispersionCos 0 1 3 1| ≤ 1 := by
  rw [abs_waveDispersionCos_explicit_le_one_iff]; norm_num

/-- Concrete weights for `fractionalTrapWeight` at `dt = 1`, `q = 1`, `T = 3 / 2`. -/
theorem fractionalTrapWeight_witness_three_halves :
    fractionalTrapWeight 1 (3 / 2) 1 0 = 1 / 2 ∧
      fractionalTrapWeight 1 (3 / 2) 1 1 = 7 / 8 ∧
      fractionalTrapWeight 1 (3 / 2) 1 2 = 1 / 8 := by
  simp only [fractionalTrapWeight_def]; norm_num

/-- Sharpness witness for `abs_integral_sub_fractionalTrap_le_sharp` at `dt = 1`, `q = 1`,
`T = 3 / 2` on `f t = t ^ 2` (`f'' = 2`), attaining the upper bound `1 / 4` with equality. -/
theorem integral_sub_fractionalTrap_sq_three_halves :
    (∫ t in (0 : ℝ)..(3 / 2 : ℝ), t ^ 2) -
        ∑ n ∈ Finset.range 3, fractionalTrapWeight 1 (3 / 2) 1 n * ((n : ℝ) * 1) ^ 2 =
      -(1 / 4) := by
  rw [integral_pow]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    fractionalTrapWeight_witness_three_halves.1, fractionalTrapWeight_witness_three_halves.2.1,
    fractionalTrapWeight_witness_three_halves.2.2]
  norm_num

end Witnesses

end NumericalAnalysis
