module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous-Time Signal Energy, Output-to-Output Gain Duality, and Sinusoidal Response

Continuous-time $\mathcal{L}_2[0, \infty)$ and $\mathcal{L}_{2e}[0, \infty)$ signal spaces,
primal-dual output-to-output gain (OOG) theory for quadratic energy functionals, separate-gain
relaxation bounds, and forced continuous-time linear ODE trajectories with sinusoidal steady-state
energy ratio asymptotics.

## Main declarations

- **Signal spaces**: `Dynamics.truncatedL2EnergySq`, `Dynamics.l2EnergySq`, `Dynamics.IsL2Signal`,
  `Dynamics.IsExtendedL2Signal`, `Dynamics.extendedL2Submodule`, `Dynamics.ExtendedL2Signal`,
  `Dynamics.ofReal_truncatedL2EnergySq_le_l2EnergySq`, `Dynamics.Continuous.isExtendedL2Signal`,
  `Dynamics.IsL2Signal.isExtendedL2Signal`, `Dynamics.IsExtendedL2Signal.add`,
  `Dynamics.IsExtendedL2Signal.intervalIntegrable`.
- **OOG duality & relaxation**: `Dynamics.IsQuadraticEnergy`, `Dynamics.primalOutputGain`,
  `Dynamics.unitPrimalOutputGain`, `Dynamics.primalOutputGain_eq_mul_unit`,
  `Dynamics.iSup_lt_eq_primalOutputGain`, `Dynamics.outputGainDualFeasible`,
  `Dynamics.dualOutputGain`, `Dynamics.unitPrimalOutputGain_eq_dualOutputGain`,
  `Dynamics.outputGainDualFeasible_nonempty_iff`, `Dynamics.isLeast_outputGainDualFeasible`,
  `Dynamics.unitPrimalOutputGain_self_eq_one`, `Dynamics.sSup_sub_mul_le_sSup_sub_mul_sInf`,
  `Dynamics.sSup_sub_mul_sSup_le_sSup_sub_mul`, `Dynamics.exists_strict_separateGain_relaxation`.
- **Forced linear ODE**: `Dynamics.IsForcedLinearTrajectory`, `Dynamics.forcedExpInput`,
  `Dynamics.forcedExpState`, `Dynamics.isForcedLinearTrajectory_forcedExpState`,
  `Dynamics.tendsto_truncatedL2EnergySq_div_forcedExpState`,
  `Dynamics.tendsto_truncatedL2EnergySq_ratio_forcedExpState`.

## References

* Anh Tung Nguyen, André M. H. Teixeira, Alexander Medvedev, *A Single-Adversary-Single-Detector
  Zero-Sum Game in Networked Control Systems*, arXiv:2205.14001 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace Dynamics

/-! ### Continuous-time $\mathcal{L}_2[0, \infty)$ and $\mathcal{L}_{2e}[0, \infty)$ signals -/

section SignalSpaces

/-- Finite-horizon squared $\mathcal{L}_2$ energy $\int_0^T y(t)^2\,dt$ over `[0, T]`. -/
noncomputable def truncatedL2EnergySq (y : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, (y t) ^ 2

theorem truncatedL2EnergySq_def (y : ℝ → ℝ) (T : ℝ) :
    truncatedL2EnergySq y T = ∫ t in (0 : ℝ)..T, (y t) ^ 2 := rfl

@[simp, grind =] theorem truncatedL2EnergySq_zero (T : ℝ) : truncatedL2EnergySq 0 T = 0 := by
  simp [truncatedL2EnergySq]

@[simp, grind =] theorem truncatedL2EnergySq_zero_right (y : ℝ → ℝ) :
    truncatedL2EnergySq y 0 = 0 := by simp [truncatedL2EnergySq]

/-- Quadratic homogeneity of `Dynamics.truncatedL2EnergySq` under pointwise scaling. -/
theorem truncatedL2EnergySq_const_mul (c : ℝ) (y : ℝ → ℝ) (T : ℝ) :
    truncatedL2EnergySq (fun t ↦ c * y t) T = c ^ 2 * truncatedL2EnergySq y T := by
  simp only [truncatedL2EnergySq, mul_pow, intervalIntegral.integral_const_mul]

/-- Quadratic homogeneity of `Dynamics.truncatedL2EnergySq` under `SMul`. -/
theorem truncatedL2EnergySq_smul (c : ℝ) (y : ℝ → ℝ) (T : ℝ) :
    truncatedL2EnergySq (c • y) T = c ^ 2 * truncatedL2EnergySq y T :=
  truncatedL2EnergySq_const_mul c y T

/-- For `0 ≤ T`, the finite-horizon squared $\mathcal{L}_2$ energy is nonnegative. -/
theorem truncatedL2EnergySq_nonneg (y : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ truncatedL2EnergySq y T := intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (y t)

/-- Infinite-horizon squared $\mathcal{L}_2[0, \infty)$ energy $\int_{[0, \infty)} y(t)^2\,dt$. -/
noncomputable def l2EnergySq (y : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal ((y t) ^ 2)

theorem l2EnergySq_def (y : ℝ → ℝ) :
    l2EnergySq y = ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal ((y t) ^ 2) := rfl

@[simp, grind =] theorem l2EnergySq_zero : l2EnergySq 0 = 0 := by simp [l2EnergySq]

/-- Quadratic homogeneity of `Dynamics.l2EnergySq` under pointwise scaling. -/
theorem l2EnergySq_const_mul (c : ℝ) (y : ℝ → ℝ) :
    l2EnergySq (fun t ↦ c * y t) = ENNReal.ofReal (c ^ 2) * l2EnergySq y := by
  have h : (fun t ↦ ENNReal.ofReal ((c * y t) ^ 2)) =
      fun t ↦ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((y t) ^ 2) := by
    ext t; rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  simp only [l2EnergySq, h, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Quadratic homogeneity of `Dynamics.l2EnergySq` under `SMul`. -/
theorem l2EnergySq_smul (c : ℝ) (y : ℝ → ℝ) :
    l2EnergySq (c • y) = ENNReal.ofReal (c ^ 2) * l2EnergySq y := l2EnergySq_const_mul c y

/-- For `0 ≤ T` and locally square-integrable `y` on `[0, T]`, the truncated squared energy is
bounded above by `l2EnergySq y`. -/
theorem ofReal_truncatedL2EnergySq_le_l2EnergySq {y : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : IntervalIntegrable (fun t ↦ (y t) ^ 2) MeasureTheory.volume 0 T) :
    ENNReal.ofReal (truncatedL2EnergySq y T) ≤ l2EnergySq y := by
  rw [truncatedL2EnergySq, intervalIntegral.integral_of_le hT,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hy)
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg (y t))]
  exact MeasureTheory.lintegral_mono_set fun _ ht ↦ le_of_lt ht.1

/-- Membership in $\mathcal{L}_2[0, \infty)$: strongly measurable on $[0, \infty)$ with finite
infinite-horizon squared energy. -/
def IsL2Signal (y : ℝ → ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable y (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
    l2EnergySq y < ⊤

@[simp, grind =] theorem isL2Signal_iff (y : ℝ → ℝ) : IsL2Signal y ↔
    MeasureTheory.AEStronglyMeasurable y (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
      l2EnergySq y < ⊤ := Iff.rfl

/-- The zero signal belongs to $\mathcal{L}_2[0, \infty)$. -/
theorem isL2Signal_zero : IsL2Signal 0 := ⟨MeasureTheory.aestronglyMeasurable_const, by simp⟩

/-- $\mathcal{L}_2[0, \infty)$ is closed under pointwise scalar multiplication. -/
theorem IsL2Signal.const_mul {y : ℝ → ℝ} (hy : IsL2Signal y) (c : ℝ) :
    IsL2Signal (fun t ↦ c * y t) := by
  refine ⟨hy.1.const_mul c, ?_⟩
  rw [l2EnergySq_const_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy.2

/-- $\mathcal{L}_2[0, \infty)$ is closed under `SMul`. -/
theorem IsL2Signal.smul {y : ℝ → ℝ} (hy : IsL2Signal y) (c : ℝ) : IsL2Signal (c • y) :=
  hy.const_mul c

/-- $\mathcal{L}_2[0, \infty)$ is closed under pointwise addition. -/
theorem IsL2Signal.add {y₁ y₂ : ℝ → ℝ} (hy₁ : IsL2Signal y₁) (hy₂ : IsL2Signal y₂) :
    IsL2Signal (y₁ + y₂) := by
  refine ⟨hy₁.1.add hy₂.1, ?_⟩
  have hmeas : AEMeasurable (fun t ↦ (2 : ℝ≥0∞) * ENNReal.ofReal ((y₁ t) ^ 2))
      (MeasureTheory.volume.restrict (Set.Ici 0)) :=
    ((hy₁.1.pow 2).aemeasurable.ennreal_ofReal).const_mul 2
  have hmul : ∀ y : ℝ → ℝ, (∫⁻ t in Set.Ici (0 : ℝ), 2 * ENNReal.ofReal ((y t) ^ 2)) =
      2 * l2EnergySq y := fun _ ↦ MeasureTheory.lintegral_const_mul' _ _ (by simp)
  have hle : l2EnergySq (y₁ + y₂) ≤ 2 * l2EnergySq y₁ + 2 * l2EnergySq y₂ := by
    rw [← hmul y₁, ← hmul y₂, ← MeasureTheory.lintegral_add_left' hmeas]
    refine MeasureTheory.lintegral_mono fun t ↦ ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (y₁ t - y₂ t)]
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) hy₁.2, ENNReal.mul_lt_top (by simp) hy₂.2⟩)

/-- Membership in $\mathcal{L}_{2e}[0, \infty)$: strongly measurable on $[0, \infty)$ and
square-integrable on every `[0, T]` (`0 ≤ T`). -/
def IsExtendedL2Signal (y : ℝ → ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable y (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
    ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ (y t) ^ 2) MeasureTheory.volume 0 T

@[simp, grind =] theorem isExtendedL2Signal_iff (y : ℝ → ℝ) : IsExtendedL2Signal y ↔
    MeasureTheory.AEStronglyMeasurable y (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
      ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ (y t) ^ 2) MeasureTheory.volume 0 T := Iff.rfl

/-- The zero signal belongs to $\mathcal{L}_{2e}[0, \infty)$. -/
theorem isExtendedL2Signal_zero : IsExtendedL2Signal 0 :=
  ⟨MeasureTheory.aestronglyMeasurable_const, fun _ _ ↦ by simp⟩

/-- $\mathcal{L}_{2e}[0, \infty)$ is closed under pointwise scalar multiplication. -/
theorem IsExtendedL2Signal.const_mul {y : ℝ → ℝ} (hy : IsExtendedL2Signal y) (c : ℝ) :
    IsExtendedL2Signal (fun t ↦ c * y t) :=
  ⟨hy.1.const_mul c, fun T hT ↦ by simpa only [mul_pow] using (hy.2 T hT).const_mul (c ^ 2)⟩

/-- $\mathcal{L}_{2e}[0, \infty)$ is closed under `SMul`. -/
theorem IsExtendedL2Signal.smul {y : ℝ → ℝ} (hy : IsExtendedL2Signal y) (c : ℝ) :
    IsExtendedL2Signal (c • y) := hy.const_mul c

/-- $\mathcal{L}_{2e}[0, \infty)$ is closed under pointwise negation. -/
theorem IsExtendedL2Signal.neg {y : ℝ → ℝ} (hy : IsExtendedL2Signal y) :
    IsExtendedL2Signal (-y) := by
  simpa only [neg_one_smul] using hy.smul (-1 : ℝ)

/-- $\mathcal{L}_{2e}[0, \infty)$ is closed under pointwise addition. -/
theorem IsExtendedL2Signal.add {y₁ y₂ : ℝ → ℝ} (hy₁ : IsExtendedL2Signal y₁)
    (hy₂ : IsExtendedL2Signal y₂) : IsExtendedL2Signal (y₁ + y₂) := by
  refine ⟨hy₁.1.add hy₂.1, fun T hT ↦ ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hsub : Set.Ioc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ le_of_lt ht.1
  have hdom : MeasureTheory.IntegrableOn (fun t ↦ 2 * (y₁ t) ^ 2 + 2 * (y₂ t) ^ 2)
      (Set.Ioc 0 T) MeasureTheory.volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hy₁.2 T hT)).const_mul 2).add
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hy₂.2 T hT)).const_mul 2)
  refine hdom.mono' (((hy₁.1.add hy₂.1).mono_set hsub).pow 2) ?_
  filter_upwards with t
  simp only [Real.norm_eq_abs, abs_sq, Pi.add_apply]
  nlinarith [sq_nonneg (y₁ t - y₂ t)]

/-- $\mathcal{L}_{2e}[0, \infty)$ is closed under pointwise subtraction. -/
theorem IsExtendedL2Signal.sub {y₁ y₂ : ℝ → ℝ} (hy₁ : IsExtendedL2Signal y₁)
    (hy₂ : IsExtendedL2Signal y₂) : IsExtendedL2Signal (y₁ - y₂) := by
  simpa only [sub_eq_add_neg] using hy₁.add hy₂.neg

/-- Every $\mathcal{L}_{2e}[0, \infty)$ signal is interval-integrable on `[0, T]` for `0 ≤ T`. -/
theorem IsExtendedL2Signal.intervalIntegrable {y : ℝ → ℝ} (hy : IsExtendedL2Signal y) {T : ℝ}
    (hT : 0 ≤ T) : IntervalIntegrable y MeasureTheory.volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hsub : Set.Ioc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ le_of_lt ht.1
  have hdom : MeasureTheory.IntegrableOn (fun t ↦ (y t) ^ 2 + 1)
      (Set.Ioc 0 T) MeasureTheory.volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hy.2 T hT)).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp intervalIntegrable_const)
  refine hdom.mono' (hy.1.mono_set hsub) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  rcases le_or_gt 0 (y t) with h0 | h0
  · rw [abs_of_nonneg h0]; nlinarith [sq_nonneg (y t - 1)]
  · rw [abs_of_neg h0]; nlinarith [sq_nonneg (y t + 1)]

/-- Every continuous real signal belongs to $\mathcal{L}_{2e}[0, \infty)$. -/
theorem Continuous.isExtendedL2Signal {y : ℝ → ℝ} (hy : Continuous y) :
    IsExtendedL2Signal y :=
  ⟨hy.aestronglyMeasurable, fun _ _ ↦ (hy.pow 2).intervalIntegrable _ _⟩

/-- Every $\mathcal{L}_2[0, \infty)$ signal belongs to $\mathcal{L}_{2e}[0, \infty)$. -/
theorem IsL2Signal.isExtendedL2Signal {y : ℝ → ℝ} (hy : IsL2Signal y) :
    IsExtendedL2Signal y := by
  refine ⟨hy.1, fun T hT ↦ ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hsub : Set.Ioc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ le_of_lt ht.1
  refine ⟨(hy.1.mono_set hsub).pow 2, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun t ↦ sq_nonneg (y t))]
  exact lt_of_le_of_lt (MeasureTheory.lintegral_mono_set hsub) hy.2

/-- The $\mathbb{R}$-submodule $\mathcal{L}_{2e}[0, \infty) \le (\mathbb{R} \to \mathbb{R})$ of
extended locally square-integrable signals. -/
def extendedL2Submodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {y : ℝ → ℝ | IsExtendedL2Signal y}
  add_mem' ha hb := ha.add hb
  zero_mem' := isExtendedL2Signal_zero
  smul_mem' c _ hy := hy.smul c

@[simp, grind =] theorem mem_extendedL2Submodule_iff (y : ℝ → ℝ) :
    y ∈ extendedL2Submodule ↔ IsExtendedL2Signal y := Iff.rfl

/-- Canonical carrier type $\mathcal{L}_{2e}[0, \infty)$ of extended $\mathcal{L}_2$ signals. -/
abbrev ExtendedL2Signal : Type := ↥extendedL2Submodule

end SignalSpaces

/-! ### Output-to-output $\mathcal{L}_2$ gain primal-dual theory -/

section OutputGainDefs
variable {U : Type*}

/-- Primal output-to-output gain at threshold `δ`: supremum of `E₁ u` subject to
`E₂ u ≤ ENNReal.ofReal δ`. -/
noncomputable def primalOutputGain (E₁ E₂ : U → ℝ≥0∞) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (u : U) (_ : E₂ u ≤ ENNReal.ofReal δ), E₁ u

theorem primalOutputGain_def (E₁ E₂ : U → ℝ≥0∞) (δ : ℝ) :
    primalOutputGain E₁ E₂ δ = ⨆ (u : U) (_ : E₂ u ≤ ENNReal.ofReal δ), E₁ u := rfl

/-- Unit-threshold primal output-to-output gain `primalOutputGain E₁ E₂ 1`. -/
noncomputable def unitPrimalOutputGain (E₁ E₂ : U → ℝ≥0∞) : ℝ≥0∞ := primalOutputGain E₁ E₂ 1

theorem unitPrimalOutputGain_def (E₁ E₂ : U → ℝ≥0∞) :
    unitPrimalOutputGain E₁ E₂ = primalOutputGain E₁ E₂ 1 := rfl

/-- Dual feasible set: all `γ ≥ 0` with `E₁ u ≤ ENNReal.ofReal γ * E₂ u` whenever `E₂ u < ⊤`. -/
def outputGainDualFeasible (E₁ E₂ : U → ℝ≥0∞) : Set ℝ :=
  {γ : ℝ | 0 ≤ γ ∧ ∀ u : U, E₂ u < ⊤ → E₁ u ≤ ENNReal.ofReal γ * E₂ u}

theorem outputGainDualFeasible_def (E₁ E₂ : U → ℝ≥0∞) : outputGainDualFeasible E₁ E₂ =
    {γ : ℝ | 0 ≤ γ ∧ ∀ u : U, E₂ u < ⊤ → E₁ u ≤ ENNReal.ofReal γ * E₂ u} := rfl

@[simp, grind =] theorem mem_outputGainDualFeasible_iff {E₁ E₂ : U → ℝ≥0∞} {γ : ℝ} :
    γ ∈ outputGainDualFeasible E₁ E₂ ↔
      0 ≤ γ ∧ ∀ u : U, E₂ u < ⊤ → E₁ u ≤ ENNReal.ofReal γ * E₂ u := Iff.rfl

/-- Dual output-to-output gain value: infimum of `ENNReal.ofReal γ` over dual-feasible `γ`. -/
noncomputable def dualOutputGain (E₁ E₂ : U → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : ℝ) (_ : γ ∈ outputGainDualFeasible E₁ E₂), ENNReal.ofReal γ

theorem dualOutputGain_def (E₁ E₂ : U → ℝ≥0∞) :
    dualOutputGain E₁ E₂ = ⨅ (γ : ℝ) (_ : γ ∈ outputGainDualFeasible E₁ E₂), ENNReal.ofReal γ := rfl

/-- **Weak duality**: every dual-feasible `γ` upper-bounds `unitPrimalOutputGain`. -/
theorem unitPrimalOutputGain_le_of_mem_dualFeasible {E₁ E₂ : U → ℝ≥0∞} {γ : ℝ}
    (hγ : γ ∈ outputGainDualFeasible E₁ E₂) : unitPrimalOutputGain E₁ E₂ ≤ ENNReal.ofReal γ :=
  iSup₂_le fun u hu ↦
    calc E₁ u ≤ ENNReal.ofReal γ * E₂ u := hγ.2 u (lt_of_le_of_lt hu ENNReal.ofReal_lt_top)
      _ ≤ ENNReal.ofReal γ * ENNReal.ofReal 1 := mul_le_mul_right hu _
      _ = ENNReal.ofReal γ := by rw [ENNReal.ofReal_one, mul_one]

/-- Weak duality in infimum form: `unitPrimalOutputGain E₁ E₂ ≤ dualOutputGain E₁ E₂`. -/
theorem unitPrimalOutputGain_le_dualOutputGain (E₁ E₂ : U → ℝ≥0∞) :
    unitPrimalOutputGain E₁ E₂ ≤ dualOutputGain E₁ E₂ :=
  le_iInf₂ fun _ hγ ↦ unitPrimalOutputGain_le_of_mem_dualFeasible hγ

/-- The unit primal output-to-output gain of any energy functional against itself is at most `1`. -/
theorem unitPrimalOutputGain_self_le_one (E : U → ℝ≥0∞) : unitPrimalOutputGain E E ≤ 1 :=
  iSup₂_le fun _ hu ↦ by rwa [ENNReal.ofReal_one] at hu

end OutputGainDefs

section OutputGainDuality
variable {U : Type*} [SMul ℝ U] [Zero U]

/-- A functional `E : U → ℝ≥0∞` is a quadratic energy if `E 0 = 0` and
`E (c • u) = ENNReal.ofReal (c ^ 2) * E u` for all `c : ℝ` and `u : U`. -/
def IsQuadraticEnergy (E : U → ℝ≥0∞) : Prop :=
  E 0 = 0 ∧ ∀ (c : ℝ) (u : U), E (c • u) = ENNReal.ofReal (c ^ 2) * E u

@[simp, grind =] theorem isQuadraticEnergy_iff (E : U → ℝ≥0∞) : IsQuadraticEnergy E ↔
    E 0 = 0 ∧ ∀ (c : ℝ) (u : U), E (c • u) = ENNReal.ofReal (c ^ 2) * E u := Iff.rfl

/-- `l2EnergySq` is a quadratic energy on `ℝ → ℝ`. -/
theorem isQuadraticEnergy_l2EnergySq : IsQuadraticEnergy l2EnergySq :=
  ⟨l2EnergySq_zero, l2EnergySq_smul⟩

/-- Pulling back `l2EnergySq` along any $\mathbb{R}$-linear operator yields a quadratic energy. -/
theorem isQuadraticEnergy_l2EnergySq_linearMap {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (T : W →ₗ[ℝ] (ℝ → ℝ)) : IsQuadraticEnergy (fun u ↦ l2EnergySq (T u)) :=
  ⟨by simp, fun c u ↦ by dsimp only; rw [map_smul, l2EnergySq_smul]⟩

private lemma exists_unit_scaling {E : U → ℝ≥0∞} (hE : IsQuadraticEnergy E) {u : U}
    (h0 : E u ≠ 0) (htop : E u < ⊤) :
    ∃ (r c : ℝ), 0 < r ∧ E u = ENNReal.ofReal r ∧ c ^ 2 = r⁻¹ ∧ E (c • u) = 1 := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ E u = ENNReal.ofReal r :=
    ⟨(E u).toReal, ENNReal.toReal_pos h0 (ne_of_lt htop),
      (ENNReal.ofReal_toReal (ne_of_lt htop)).symm⟩
  refine ⟨r, (Real.sqrt r)⁻¹, hr0, hr, by rw [inv_pow, Real.sq_sqrt (le_of_lt hr0)], ?_⟩
  rw [hE.2, inv_pow, Real.sq_sqrt (le_of_lt hr0), hr,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hr0)), inv_mul_cancel₀ (ne_of_gt hr0),
    ENNReal.ofReal_one]

/-- **Threshold scaling reduction**: for `δ > 0` and quadratic energies `E₁, E₂`,
`primalOutputGain E₁ E₂ δ = ENNReal.ofReal δ * unitPrimalOutputGain E₁ E₂`. -/
theorem primalOutputGain_eq_mul_unit {E₁ E₂ : U → ℝ≥0∞}
    (hE₁ : IsQuadraticEnergy E₁) (hE₂ : IsQuadraticEnergy E₂) {δ : ℝ} (hδ : 0 < δ) :
    primalOutputGain E₁ E₂ δ = ENNReal.ofReal δ * unitPrimalOutputGain E₁ E₂ := by
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  have hmul : ENNReal.ofReal δ * ENNReal.ofReal δ⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hδ0, mul_inv_cancel₀ (ne_of_gt hδ), ENNReal.ofReal_one]
  apply le_antisymm
  · refine iSup₂_le fun u hu ↦ ?_
    let s : ℝ := (Real.sqrt δ)⁻¹; have hs : s ^ 2 = δ⁻¹ := by rw [inv_pow, Real.sq_sqrt hδ0]
    have hE₂s : E₂ (s • u) ≤ ENNReal.ofReal 1 := by
      rw [hE₂.2 s u, hs, ENNReal.ofReal_one]
      exact (mul_le_mul_right hu _).trans_eq (by rw [mul_comm, hmul])
    rw [show E₁ u = ENNReal.ofReal δ * E₁ (s • u) by rw [hE₁.2 s u, hs, ← mul_assoc, hmul, one_mul]]
    refine mul_le_mul_right ?_ _
    rw [unitPrimalOutputGain, primalOutputGain]; exact le_iSup₂_of_le (s • u) hE₂s le_rfl
  · rw [unitPrimalOutputGain, primalOutputGain, ENNReal.mul_iSup]
    refine iSup_le fun u ↦ by
      rw [ENNReal.mul_iSup]; refine iSup_le fun hu ↦ ?_
      let s : ℝ := Real.sqrt δ; have hs : s ^ 2 = δ := Real.sq_sqrt hδ0
      have hE₂s : E₂ (s • u) ≤ ENNReal.ofReal δ := by
        rw [hE₂.2 s u, hs]
        exact (mul_le_mul_right hu _).trans_eq (by rw [ENNReal.ofReal_one, mul_one])
      rw [show ENNReal.ofReal δ * E₁ u = E₁ (s • u) by rw [hE₁.2 s u, hs], primalOutputGain]
      exact le_iSup₂_of_le (s • u) hE₂s le_rfl

/-- **Strict-inequality threshold equivalence**: for `δ > 0` and quadratic energies `E₁, E₂`,
replacing `E₂ u ≤ ofReal δ` by `E₂ u < ofReal δ` preserves the supremum. -/
theorem iSup_lt_eq_primalOutputGain {E₁ E₂ : U → ℝ≥0∞}
    (hE₁ : IsQuadraticEnergy E₁) (hE₂ : IsQuadraticEnergy E₂) {δ : ℝ} (hδ : 0 < δ) :
    (⨆ (u : U) (_ : E₂ u < ENNReal.ofReal δ), E₁ u) = primalOutputGain E₁ E₂ δ := by
  rw [primalOutputGain]
  refine le_antisymm (iSup₂_le fun u hu ↦ le_iSup₂_of_le u (le_of_lt hu) le_rfl)
    (iSup₂_le fun u hu ↦ ?_)
  set L : ℝ≥0∞ := ⨆ (v : U) (_ : E₂ v < ENNReal.ofReal δ), E₁ v
  have hbound : ∀ t : ℝ, 0 < t → t < 1 → ENNReal.ofReal t * E₁ u ≤ L := fun t ht0 ht1 ↦ by
    let c : ℝ := Real.sqrt t; have hc : c ^ 2 = t := Real.sq_sqrt (le_of_lt ht0)
    have hE₂c : E₂ (c • u) < ENNReal.ofReal δ := by
      rw [hE₂.2 c u, hc]
      calc ENNReal.ofReal t * E₂ u ≤ ENNReal.ofReal t * ENNReal.ofReal δ := mul_le_mul_right hu _
        _ = ENNReal.ofReal (t * δ) := (ENNReal.ofReal_mul (le_of_lt ht0)).symm
        _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by nlinarith)
    rw [← hc, ← hE₁.2 c u]; exact le_iSup₂_of_le (c • u) hE₂c le_rfl
  by_cases htop : E₁ u = ⊤
  · have hhalf := hbound (1 / 2) (by norm_num) (by norm_num)
    rw [htop, ENNReal.mul_top (by norm_num)] at hhalf; exact htop ▸ hhalf
  · have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp; ring
    have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)))
        Filter.atTop (nhds 1) := by
      simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    have hmul := ENNReal.Tendsto.mul_const htend (Or.inr htop); rw [one_mul] at hmul
    refine le_of_tendsto hmul (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact hbound _ (by rw [sub_pos, div_lt_one hn]; linarith)
      (by have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn; linarith)

/-- When the unit primal output gain is finite, its real value is dual-feasible. -/
theorem toReal_unitPrimalOutputGain_mem_dualFeasible {E₁ E₂ : U → ℝ≥0∞}
    (hE₁ : IsQuadraticEnergy E₁) (hE₂ : IsQuadraticEnergy E₂)
    (hfin : unitPrimalOutputGain E₁ E₂ < ⊤) :
    (unitPrimalOutputGain E₁ E₂).toReal ∈ outputGainDualFeasible E₁ E₂ := by
  refine ⟨ENNReal.toReal_nonneg, fun u hu ↦ ?_⟩
  rw [ENNReal.ofReal_toReal (ne_of_lt hfin)]
  by_cases h0 : E₂ u = 0
  · rw [h0, mul_zero]; by_contra hne
    have hpos : 0 < E₁ u := pos_iff_ne_zero.mpr (by simpa using hne)
    have hscale : ∀ c : ℝ, ENNReal.ofReal (c ^ 2) * E₁ u ≤ unitPrimalOutputGain E₁ E₂ := fun c ↦ by
      have hE₂c : E₂ (c • u) ≤ ENNReal.ofReal 1 := by rw [hE₂.2 c u, h0, mul_zero]; exact bot_le
      rw [← hE₁.2 c u, unitPrimalOutputGain, primalOutputGain]
      exact le_iSup₂_of_le (c • u) hE₂c le_rfl
    by_cases htop1 : E₁ u = ⊤
    · have h1 := hscale 1; rw [one_pow, ENNReal.ofReal_one, one_mul, htop1] at h1
      exact not_lt_of_ge h1 hfin
    · have h1pos : 0 < (E₁ u).toReal := ENNReal.toReal_pos (ne_of_gt hpos) htop1
      let M : ℝ := (unitPrimalOutputGain E₁ E₂).toReal / (E₁ u).toReal + 1
      have hM : 0 < M := by positivity
      have hle := ENNReal.toReal_mono (ne_of_lt hfin) (hscale (Real.sqrt M))
      rw [Real.sq_sqrt (le_of_lt hM), ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hM)]
        at hle
      have hMmul : M * (E₁ u).toReal = (unitPrimalOutputGain E₁ E₂).toReal + (E₁ u).toReal := by
        dsimp only [M]; field_simp [ne_of_gt h1pos]
      linarith
  · obtain ⟨r, c, hrpos, hr, hc, hE₂c⟩ := exists_unit_scaling hE₂ h0 hu
    have hE₁c : ENNReal.ofReal r⁻¹ * E₁ u ≤ unitPrimalOutputGain E₁ E₂ := by
      rw [← hc, ← hE₁.2 c u, unitPrimalOutputGain, primalOutputGain]
      exact le_iSup₂_of_le (c • u) (by rw [hE₂c, ENNReal.ofReal_one]) le_rfl
    calc E₁ u = ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * E₁ u) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hrpos),
            mul_inv_cancel₀ (ne_of_gt hrpos), ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal r * unitPrimalOutputGain E₁ E₂ := mul_le_mul_right hE₁c _
      _ = unitPrimalOutputGain E₁ E₂ * E₂ u := by rw [← hr, mul_comm]

/-- **Strong primal-dual equivalence**: for quadratic energies `E₁, E₂`, the unit-threshold primal
output-to-output gain equals the dual output-to-output gain in `ℝ≥0∞`. -/
theorem unitPrimalOutputGain_eq_dualOutputGain {E₁ E₂ : U → ℝ≥0∞}
    (hE₁ : IsQuadraticEnergy E₁) (hE₂ : IsQuadraticEnergy E₂) :
    unitPrimalOutputGain E₁ E₂ = dualOutputGain E₁ E₂ := by
  apply le_antisymm (unitPrimalOutputGain_le_dualOutputGain E₁ E₂)
  by_cases hfin : unitPrimalOutputGain E₁ E₂ < ⊤
  · exact (iInf₂_le _ (toReal_unitPrimalOutputGain_mem_dualFeasible hE₁ hE₂ hfin)).trans_eq
      (ENNReal.ofReal_toReal (ne_of_lt hfin))
  · rw [eq_top_iff.mpr (not_lt.mp hfin)]; exact le_top

/-- Dual feasibility is nonempty if and only if the unit primal output-to-output gain is finite. -/
theorem outputGainDualFeasible_nonempty_iff {E₁ E₂ : U → ℝ≥0∞}
    (hE₁ : IsQuadraticEnergy E₁) (hE₂ : IsQuadraticEnergy E₂) :
    (outputGainDualFeasible E₁ E₂).Nonempty ↔ unitPrimalOutputGain E₁ E₂ < ⊤ :=
  ⟨fun ⟨_, hγ⟩ ↦ lt_of_le_of_lt (unitPrimalOutputGain_le_of_mem_dualFeasible hγ)
      ENNReal.ofReal_lt_top,
   fun hfin ↦ ⟨_, toReal_unitPrimalOutputGain_mem_dualFeasible hE₁ hE₂ hfin⟩⟩

/-- When finite, `(unitPrimalOutputGain E₁ E₂).toReal` is the least element of
`outputGainDualFeasible E₁ E₂`. -/
theorem isLeast_outputGainDualFeasible {E₁ E₂ : U → ℝ≥0∞}
    (hE₁ : IsQuadraticEnergy E₁) (hE₂ : IsQuadraticEnergy E₂)
    (hfin : unitPrimalOutputGain E₁ E₂ < ⊤) :
    IsLeast (outputGainDualFeasible E₁ E₂) (unitPrimalOutputGain E₁ E₂).toReal := by
  refine ⟨toReal_unitPrimalOutputGain_mem_dualFeasible hE₁ hE₂ hfin, fun γ hγ ↦ ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (unitPrimalOutputGain_le_of_mem_dualFeasible hγ)
  rwa [ENNReal.toReal_ofReal hγ.1] at h

/-- If a quadratic energy `E` admits an input with positive finite energy, its self output-to-output
gain equals `1`. -/
theorem unitPrimalOutputGain_self_eq_one {E : U → ℝ≥0∞} (hE : IsQuadraticEnergy E)
    (hpos : ∃ u : U, 0 < E u ∧ E u < ⊤) : unitPrimalOutputGain E E = 1 := by
  apply le_antisymm (unitPrimalOutputGain_self_le_one E)
  rcases hpos with ⟨u, hu0, huTop⟩
  obtain ⟨_, c, _, _, _, hEc⟩ := exists_unit_scaling hE (ne_of_gt hu0) huTop
  rw [unitPrimalOutputGain, primalOutputGain]
  exact hEc ▸ le_iSup₂_of_le (c • u) (by rw [hEc, ENNReal.ofReal_one]) le_rfl

end OutputGainDuality

/-! ### Separate-gain relaxation bounds -/

section SeparateGainRelaxation
variable {α : Type*}

/-- **Upper separate-gain relaxation**: on any nonempty set `S` with `γ ≥ 0`,
`sSup ((fun u ↦ q₁ u - γ * q₂ u) '' S) ≤ sSup (q₁ '' S) - γ * sInf (q₂ '' S)`. -/
theorem sSup_sub_mul_le_sSup_sub_mul_sInf {q₁ q₂ : α → ℝ} {S : Set α} {γ : ℝ}
    (hS : S.Nonempty) (hγ : 0 ≤ γ) (hq₁ : BddAbove (q₁ '' S)) (hq₂ : BddBelow (q₂ '' S)) :
    sSup ((fun u ↦ q₁ u - γ * q₂ u) '' S) ≤ sSup (q₁ '' S) - γ * sInf (q₂ '' S) :=
  csSup_le (hS.image _) <| by
    rintro _ ⟨u, hu, rfl⟩; nlinarith [le_csSup hq₁ ⟨u, hu, rfl⟩, csInf_le hq₂ ⟨u, hu, rfl⟩]

/-- **Lower separate-gain relaxation**: maximizing `q₁` and `q₂` separately gives
`sSup (q₁ '' S) - γ * sSup (q₂ '' S) ≤ sSup ((fun u ↦ q₁ u - γ * q₂ u) '' S)` for `γ ≥ 0`. -/
theorem sSup_sub_mul_sSup_le_sSup_sub_mul {q₁ q₂ : α → ℝ} {S : Set α} {γ : ℝ}
    (hS : S.Nonempty) (hγ : 0 ≤ γ) (hq₁ : BddAbove (q₁ '' S)) (hq₂_above : BddAbove (q₂ '' S))
    (hq₂_below : BddBelow (q₂ '' S)) :
    sSup (q₁ '' S) - γ * sSup (q₂ '' S) ≤ sSup ((fun u ↦ q₁ u - γ * q₂ u) '' S) := by
  have hbdd : BddAbove ((fun u ↦ q₁ u - γ * q₂ u) '' S) :=
    ⟨sSup (q₁ '' S) - γ * sInf (q₂ '' S), by
      rintro _ ⟨u, hu, rfl⟩; nlinarith [le_csSup hq₁ ⟨u, hu, rfl⟩, csInf_le hq₂_below ⟨u, hu, rfl⟩]⟩
  have hle : sSup (q₁ '' S) ≤ sSup ((fun u ↦ q₁ u - γ * q₂ u) '' S) + γ * sSup (q₂ '' S) :=
    csSup_le (hS.image _) <| by
      rintro _ ⟨u, hu, rfl⟩; nlinarith [le_csSup hq₂_above ⟨u, hu, rfl⟩, le_csSup hbdd ⟨u, hu, rfl⟩]
  linarith

/-- **Two-dimensional strict suboptimality witness**: on `Fin 2` with `q₁ = ![2, 1]`,
`q₂ = ![2, 0]`, and `γ = 1`, both separate-gain bounds are strictly loose (`0 < 1 < 2`). -/
theorem exists_strict_separateGain_relaxation :
    ∃ (q₁ q₂ : Fin 2 → ℝ) (γ : ℝ),
      0 ≤ γ ∧ (∀ i, 0 ≤ q₁ i) ∧ (∀ i, 0 ≤ q₂ i) ∧
        sSup (q₁ '' Set.univ) - γ * sSup (q₂ '' Set.univ) <
          sSup ((fun i ↦ q₁ i - γ * q₂ i) '' Set.univ) ∧
        sSup ((fun i ↦ q₁ i - γ * q₂ i) '' Set.univ) <
          sSup (q₁ '' Set.univ) - γ * sInf (q₂ '' Set.univ) := by
  have hsup : ∀ (f : Fin 2 → ℝ) (c : ℝ), (∀ i, f i ≤ c) → (∃ i, f i = c) →
      sSup (f '' Set.univ) = c := fun f c hle ⟨i₀, hi₀⟩ ↦
    le_antisymm (csSup_le (Set.univ_nonempty.image _) <| by rintro _ ⟨i, _, rfl⟩; exact hle i)
      (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨i₀, trivial, hi₀⟩)
  have hq₁ := hsup ![2, 1] 2 (fun i ↦ by fin_cases i <;> norm_num) ⟨0, rfl⟩
  have hq₂s := hsup ![2, 0] 2 (fun i ↦ by fin_cases i <;> norm_num) ⟨0, rfl⟩
  have hq₂i : sInf ((![2, 0] : Fin 2 → ℝ) '' Set.univ) = 0 :=
    le_antisymm (csInf_le (Set.Finite.bddBelow (Set.toFinite _)) ⟨1, trivial, rfl⟩)
      (le_csInf (Set.univ_nonempty.image _) <| by rintro _ ⟨i, _, rfl⟩; fin_cases i <;> norm_num)
  have hj := hsup (fun i ↦ (![2, 1] : Fin 2 → ℝ) i - 1 * (![2, 0] : Fin 2 → ℝ) i) 1
    (fun i ↦ by fin_cases i <;> norm_num) ⟨1, by norm_num⟩
  exact ⟨![2, 1], ![2, 0], 1, zero_le_one,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    by rw [hq₁, hq₂s, hj]; norm_num, by rw [hq₁, hq₂i, hj]; norm_num⟩

end SeparateGainRelaxation

/-! ### Continuous-time forced linear ODE trajectories and sinusoidal asymptotics -/

section ForcedLinearODE
variable {V : Type*} [Fintype V]

/-- A trajectory `x : ℝ → V → ℝ` is a zero-initial-condition forced linear ODE trajectory for
`(A, b, u)` if `x 0 = 0` and $\dot x_i(t) = (A x(t) + u(t) b)_i$ for all `t, i`. -/
def IsForcedLinearTrajectory (A : Matrix V V ℝ) (b : V → ℝ) (u : ℝ → ℝ) (x : ℝ → V → ℝ) : Prop :=
  x 0 = 0 ∧ ∀ t i, HasDerivAt (fun s ↦ x s i) ((A.mulVec (x t) + u t • b) i) t

@[simp, grind =] theorem isForcedLinearTrajectory_iff (A : Matrix V V ℝ) (b : V → ℝ) (u : ℝ → ℝ)
    (x : ℝ → V → ℝ) : IsForcedLinearTrajectory A b u x ↔
      x 0 = 0 ∧ ∀ t i, HasDerivAt (fun s ↦ x s i) ((A.mulVec (x t) + u t • b) i) t := Iff.rfl

/-- The zero trajectory solves the forced linear ODE under zero input. -/
theorem isForcedLinearTrajectory_zero (A : Matrix V V ℝ) (b : V → ℝ) :
    IsForcedLinearTrajectory A b 0 0 := ⟨rfl, fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ)⟩

/-- Scaling input and trajectory by `c : ℝ` preserves forced linear ODE solutions. -/
theorem IsForcedLinearTrajectory.smul {A : Matrix V V ℝ} {b : V → ℝ} {u : ℝ → ℝ}
    {x : ℝ → V → ℝ} (hx : IsForcedLinearTrajectory A b u x) (c : ℝ) :
    IsForcedLinearTrajectory A b (c • u) (c • x) := by
  refine ⟨by simp [hx.1], fun t i ↦ ?_⟩; convert (hx.2 t i).const_mul c using 1
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec_smul]; ring

/-- Adding two forced linear ODE trajectories solves the ODE for the summed input. -/
theorem IsForcedLinearTrajectory.add {A : Matrix V V ℝ} {b : V → ℝ} {u₁ u₂ : ℝ → ℝ}
    {x₁ x₂ : ℝ → V → ℝ} (hx₁ : IsForcedLinearTrajectory A b u₁ x₁)
    (hx₂ : IsForcedLinearTrajectory A b u₂ x₂) :
    IsForcedLinearTrajectory A b (u₁ + u₂) (x₁ + x₂) := by
  refine ⟨by simp [hx₁.1, hx₂.1], fun t i ↦ ?_⟩; convert (hx₁.2 t i).add (hx₂.2 t i) using 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add]; ring

/-- Subtracting two forced linear ODE trajectories solves the ODE for the difference input. -/
theorem IsForcedLinearTrajectory.sub {A : Matrix V V ℝ} {b : V → ℝ} {u₁ u₂ : ℝ → ℝ}
    {x₁ x₂ : ℝ → V → ℝ} (hx₁ : IsForcedLinearTrajectory A b u₁ x₁)
    (hx₂ : IsForcedLinearTrajectory A b u₂ x₂) :
    IsForcedLinearTrajectory A b (u₁ - u₂) (x₁ - x₂) := by
  refine ⟨by simp [hx₁.1, hx₂.1], fun t i ↦ ?_⟩; convert (hx₁.2 t i).sub (hx₂.2 t i) using 1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]; ring

private noncomputable def matrixToCLMAlgHom [DecidableEq V] (𝕜 : Type*) [RCLike 𝕜] :
    Matrix V V 𝕜 →ₐ[𝕜] ((V → 𝕜) →L[𝕜] (V → 𝕜)) where
  toFun M := M.toLin'.toContinuousLinearMap
  map_one' := by ext v i; simp
  map_mul' M N := by ext v i; simp [Matrix.mulVec_mulVec]
  map_zero' := by ext v i; simp
  map_add' M N := by ext v i; simp
  commutes' c := by
    ext v i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]

private lemma matrixToCLMAlgHom_exp [DecidableEq V] {𝕜 : Type*} [RCLike 𝕜] (M : Matrix V V 𝕜) :
    matrixToCLMAlgHom 𝕜 (NormedSpace.exp M) = NormedSpace.exp (matrixToCLMAlgHom 𝕜 M) := by
  let φ := matrixToCLMAlgHom (V := V) 𝕜
  let ψ : ((V → 𝕜) →L[𝕜] (V → 𝕜)) →ₗ[𝕜] Matrix V V 𝕜 :=
    LinearMap.toMatrix'.toLinearMap.comp (ContinuousLinearMap.coeLM 𝕜)
  have hψφ : ∀ N : Matrix V V 𝕜, ψ (φ N) = N := fun N ↦ by
    change LinearMap.toMatrix' N.toLin' = N; simp
  have hφψ : ∀ L : (V → 𝕜) →L[𝕜] (V → 𝕜), φ (ψ L) = L := fun L ↦ by
    ext v i; change ((LinearMap.toMatrix' L.toLinearMap).toLin' v) i = L v i; simp
  have hsumL : HasSum (fun n : ℕ ↦ ((Nat.factorial n : 𝕜)⁻¹) • (φ M) ^ n)
      (NormedSpace.exp (φ M)) := by
    rw [NormedSpace.exp_eq_tsum 𝕜]
    exact ((NormedSpace.expSeries_summable (𝕂 := 𝕜) (φ M)).congr
      fun n ↦ NormedSpace.expSeries_apply_eq (φ M) n).hasSum
  have hsumM : HasSum (fun n : ℕ ↦ ((Nat.factorial n : 𝕜)⁻¹) • M ^ n)
      (ψ (NormedSpace.exp (φ M))) := by
    refine (hsumL.map ψ.toAddMonoidHom ψ.continuous_of_finiteDimensional).congr_fun fun n ↦ ?_
    change ((Nat.factorial n : 𝕜)⁻¹) • M ^ n = ψ (((Nat.factorial n : 𝕜)⁻¹) • (φ M) ^ n)
    rw [map_smul, ← map_pow, hψφ]
  rw [NormedSpace.exp_eq_tsum 𝕜]; dsimp only; rw [hsumM.tsum_eq, hφψ]

private lemma hasDerivAt_matrix_exp_smul_of_clm [DecidableEq V] {𝕜 : Type*} [RCLike 𝕜]
    (M dM : Matrix V V 𝕜) (t : 𝕜) (i j : V)
    (hd : HasDerivAt (fun s : 𝕜 ↦ NormedSpace.exp (s • matrixToCLMAlgHom 𝕜 M))
      (matrixToCLMAlgHom 𝕜 dM) t) :
    HasDerivAt (fun s : 𝕜 ↦ (NormedSpace.exp (s • M)) i j) (dM i j) t := by
  have happ : ∀ N : Matrix V V 𝕜, (matrixToCLMAlgHom 𝕜 N (Pi.single j 1)) i = N i j := fun N ↦ by
    simp [matrixToCLMAlgHom, Matrix.mulVec, dotProduct, Pi.single_apply]
  let eval_ij : ((V → 𝕜) →L[𝕜] (V → 𝕜)) →L[𝕜] 𝕜 :=
    (ContinuousLinearMap.proj (R := 𝕜) i).comp
      (ContinuousLinearMap.apply 𝕜 (V → 𝕜) (Pi.single j (1 : 𝕜)))
  have hderiv := eval_ij.hasFDerivAt.comp_hasDerivAt t hd
  have hfun : (eval_ij ∘ fun s : 𝕜 ↦ NormedSpace.exp (s • matrixToCLMAlgHom 𝕜 M)) =
      fun s : 𝕜 ↦ (NormedSpace.exp (s • M)) i j := by
    ext s; change (NormedSpace.exp (s • matrixToCLMAlgHom 𝕜 M) (Pi.single j 1)) i = _
    rw [← map_smul, ← matrixToCLMAlgHom_exp]; exact happ _
  rwa [hfun, show eval_ij (matrixToCLMAlgHom 𝕜 dM) = dM i j from happ dM] at hderiv

private lemma hasDerivAt_matrix_exp_smul_apply [DecidableEq V] {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix V V 𝕜) (t : 𝕜) (i j : V) :
    HasDerivAt (fun s : 𝕜 ↦ (NormedSpace.exp (s • M)) i j) ((NormedSpace.exp (t • M) * M) i j) t :=
  hasDerivAt_matrix_exp_smul_of_clm M _ t i j <| by
    rw [map_mul, matrixToCLMAlgHom_exp, map_smul]
    exact hasDerivAt_exp_smul_const (matrixToCLMAlgHom 𝕜 M) t

private lemma hasDerivAt_matrix_exp_smul_apply' [DecidableEq V] {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix V V 𝕜) (t : 𝕜) (i j : V) :
    HasDerivAt (fun s : 𝕜 ↦ (NormedSpace.exp (s • M)) i j) ((M * NormedSpace.exp (t • M)) i j) t :=
  hasDerivAt_matrix_exp_smul_of_clm M _ t i j <| by
    rw [map_mul, matrixToCLMAlgHom_exp, map_smul]
    exact hasDerivAt_exp_smul_const' (matrixToCLMAlgHom 𝕜 M) t

/-- **Global uniqueness of forced linear ODE trajectories**: any two zero-initial-condition
solutions for `(A, b, u)` coincide on all of `ℝ`. -/
theorem IsForcedLinearTrajectory.unique {A : Matrix V V ℝ} {b : V → ℝ} {u : ℝ → ℝ}
    {x₁ x₂ : ℝ → V → ℝ} (hx₁ : IsForcedLinearTrajectory A b u x₁)
    (hx₂ : IsForcedLinearTrajectory A b u x₂) : x₁ = x₂ := by
  classical
  have hd : IsForcedLinearTrajectory A b 0 (x₁ - x₂) := by simpa only [sub_self] using hx₁.sub hx₂
  have hconst : ∀ i t, ((NormedSpace.exp ((-t) • A)).mulVec ((x₁ - x₂) t)) i = 0 := fun i ↦ by
    have hderiv0 : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ ((NormedSpace.exp ((-s) • A)).mulVec ((x₁ - x₂) s)) i) 0 t := by
      intro t
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ j : V, (NormedSpace.exp ((-s) • A)) i j * (x₁ - x₂) s j)
          (∑ j : V, (-(NormedSpace.exp ((-t) • A) * A) i j * (x₁ - x₂) t j +
            (NormedSpace.exp ((-t) • A)) i j * (A.mulVec ((x₁ - x₂) t)) j)) t := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hexp : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((-s) • A)) i j)
            (-(NormedSpace.exp ((-t) • A) * A) i j) t := by
          simpa [Function.comp_def, mul_neg] using
            (hasDerivAt_matrix_exp_smul_apply A (-t) i j).comp t (hasDerivAt_neg t)
        exact hexp.mul (by simpa using hd.2 t j)
      have hzero : (∑ j : V, (-(NormedSpace.exp ((-t) • A) * A) i j * (x₁ - x₂) t j +
          (NormedSpace.exp ((-t) • A)) i j * (A.mulVec ((x₁ - x₂) t)) j)) = 0 := by
        rw [Finset.sum_add_distrib, show (∑ j : V, -(NormedSpace.exp ((-t) • A) * A) i j *
          (x₁ - x₂) t j) = -((NormedSpace.exp ((-t) • A) * A).mulVec ((x₁ - x₂) t)) i by
            simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib],
          show (∑ j : V, (NormedSpace.exp ((-t) • A)) i j * (A.mulVec ((x₁ - x₂) t)) j) =
            ((NormedSpace.exp ((-t) • A)).mulVec (A.mulVec ((x₁ - x₂) t))) i from rfl,
          Matrix.mulVec_mulVec, neg_add_cancel]
      rwa [hzero] at hsum
    intro t
    exact (is_const_of_deriv_eq_zero (fun s ↦ (hderiv0 s).differentiableAt)
      (fun s ↦ (hderiv0 s).deriv) t 0).trans (by simp [hd.1])
  funext t
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hvec : (NormedSpace.exp ((-t) • A)).mulVec ((x₁ - x₂) t) = 0 := funext fun i ↦ hconst i t
  exact sub_eq_zero.mp <| by
    change (x₁ - x₂) t = 0
    rw [← Matrix.one_mulVec ((x₁ - x₂) t), ← hinv, ← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_zero]

section ForcedExponential
variable [DecidableEq V]

/-- Real exponential forcing input $u(t) = \mathrm{Re}(e^{z t})$ at complex frequency `z`. -/
noncomputable def forcedExpInput (z : ℂ) (t : ℝ) : ℝ := (Complex.exp (z * t)).re

theorem forcedExpInput_def (z : ℂ) (t : ℝ) : forcedExpInput z t = (Complex.exp (z * t)).re := rfl

@[simp, grind =]
theorem forcedExpInput_I_mul (ω t : ℝ) : forcedExpInput (Complex.I * ω) t = Real.cos (ω * t) := by
  rw [forcedExpInput, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- Zero-initial-condition forced exponential state response
$x(t) = \mathrm{Re}(e^{z t} v - e^{t A} v)$ for frequency `z` and resolvent vector `v`. -/
noncomputable def forcedExpState (A : Matrix V V ℝ) (z : ℂ) (v : V → ℂ) (t : ℝ) (i : V) : ℝ :=
  (Complex.exp (z * t) * v i - (NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re

theorem forcedExpState_def (A : Matrix V V ℝ) (z : ℂ) (v : V → ℂ) (t : ℝ) (i : V) :
    forcedExpState A z v t i = (Complex.exp (z * t) * v i -
      (NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re := rfl

@[simp, grind =] theorem forcedExpState_zero (A : Matrix V V ℝ) (z : ℂ) (v : V → ℂ) :
    forcedExpState A z v 0 = 0 := by funext i; simp [forcedExpState]

/-- **Exact exponential forced trajectory**: if `(z I - A) v = b`, then `forcedExpState A z v`
is a zero-initial-condition forced linear ODE trajectory for `(A, b)` under `forcedExpInput z`. -/
theorem isForcedLinearTrajectory_forcedExpState {A : Matrix V V ℝ} {b : V → ℝ} {z : ℂ} {v : V → ℂ}
    (hv : (z • (1 : Matrix V V ℂ) - A.map Complex.ofReal).mulVec v = Complex.ofReal ∘ b) :
    IsForcedLinearTrajectory A b (forcedExpInput z) (forcedExpState A z v) := by
  refine ⟨forcedExpState_zero A z v, fun t i ↦ ?_⟩
  let Ac : Matrix V V ℂ := A.map Complex.ofReal
  have hsmul : ∀ s : ℝ, s • Ac = (s : ℂ) • Ac := fun s ↦ by ext p q; simp [Complex.real_smul]
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) * v i)
      (Complex.exp (z * (t : ℂ)) * (z * v i)) t := by
    have hexp_c : HasDerivAt (fun w : ℂ ↦ Complex.exp (z * w)) (Complex.exp (z * (t : ℂ)) * z)
        (t : ℂ) := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp (z * (t : ℂ))).comp (t : ℂ)
        (by simpa using (hasDerivAt_id (t : ℂ)).const_mul z)
    simpa [mul_assoc] using hexp_c.comp_ofReal.mul_const (v i)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((NormedSpace.exp (s • Ac)).mulVec v) i)
      ((Ac * NormedSpace.exp (t • Ac)).mulVec v i) t := by
    simpa only [Matrix.mulVec, dotProduct, hsmul] using
      (HasDerivAt.fun_sum fun j _ ↦
        ((hasDerivAt_matrix_exp_smul_apply' Ac (t : ℂ) i j).comp_ofReal).mul_const (v j))
  have hre : HasDerivAt (fun s : ℝ ↦ forcedExpState A z v s i)
      (Complex.exp (z * (t : ℂ)) * (z * v i) - (Ac * NormedSpace.exp (t • Ac)).mulVec v i).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h1.sub h2)
  convert hre using 1
  have hvi : z * v i = (Ac.mulVec v) i + (b i : ℂ) := by
    have hrow := congr_fun hv i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hrow
    exact eq_add_of_sub_eq' hrow
  have hrewrite :
      Complex.exp (z * (t : ℂ)) * (z * v i) - (Ac * NormedSpace.exp (t • Ac)).mulVec v i =
        Ac.mulVec (fun j ↦ Complex.exp (z * (t : ℂ)) * v j -
          (NormedSpace.exp (t • Ac)).mulVec v j) i + Complex.exp (z * (t : ℂ)) * (b i : ℂ) := by
    rw [hvi, ← Matrix.mulVec_mulVec, mul_add]
    have hsm : Complex.exp (z * (t : ℂ)) * (Ac.mulVec v) i =
        (Ac.mulVec (fun j ↦ Complex.exp (z * (t : ℂ)) * v j)) i := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    have hsub := congr_fun (Matrix.mulVec_sub Ac (fun j ↦ Complex.exp (z * (t : ℂ)) * v j)
      ((NormedSpace.exp (t • Ac)).mulVec v)) i
    change Ac.mulVec (fun j ↦ Complex.exp (z * (t : ℂ)) * v j -
      (NormedSpace.exp (t • Ac)).mulVec v j) i = _ at hsub
    rw [hsm, hsub]; simp only [Pi.sub_apply]; ring
  rw [hrewrite, Complex.add_re, show ∀ w : V → ℂ, (Ac.mulVec w i).re =
    (A.mulVec (fun j ↦ (w j).re)) i from fun _ ↦ by simp [Ac, Matrix.mulVec, dotProduct]]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, forcedExpInput, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Ac]; rfl

/-! ### Asymptotic sinusoidal output energy and gain ratio -/

private lemma tendsto_cesaro_zero_of_tendsto_zero {h : ℝ → ℝ} (hcont : Continuous h)
    (htend : Filter.Tendsto h Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, h t) / T) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε; obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
  let T₀ : ℝ := max N 0; let C : ℝ := |∫ t in (0 : ℝ)..T₀, h t|
  refine ⟨max (T₀ + 1) (2 * C / ε + 1), fun T hT ↦ ?_⟩
  have hT_ge : T₀ ≤ T := by linarith [le_trans (le_max_left _ _) hT]
  have hT_pos : 0 < T := by linarith [le_max_right N 0, le_trans (le_max_left _ _) hT]
  have hsplit : (∫ t in (0 : ℝ)..T, h t) = (∫ t in (0 : ℝ)..T₀, h t) + ∫ t in T₀..T, h t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 T₀) (hcont.intervalIntegrable T₀ T)).symm
  have htail : |∫ t in T₀..T, h t| ≤ (ε / 2) * (T - T₀) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := T₀) (b := T)
      (C := ε / 2) (f := h) fun t ht ↦ by
        rw [Set.uIoc_of_le hT_ge] at ht
        simpa [Real.dist_eq] using le_of_lt (hN t (le_trans (le_max_left N 0) (le_of_lt ht.1)))
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT_ge)] using hle
  have hbound : |∫ t in (0 : ℝ)..T, h t| ≤ C + (ε / 2) * T := by
    rw [hsplit]
    nlinarith [le_max_right N 0, abs_add_le (∫ t in (0 : ℝ)..T₀, h t) (∫ t in T₀..T, h t)]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hT_pos]
  have hdiv : |∫ t in (0 : ℝ)..T, h t| / T ≤ C / T + ε / 2 :=
    (div_le_div_of_nonneg_right hbound (le_of_lt hT_pos)).trans_eq (by field_simp [ne_of_gt hT_pos])
  have hT2 : 2 * C / ε < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hT)
  have hCT : C / T < ε / 2 := (div_lt_iff₀ hT_pos).mpr
    (by linarith [(div_lt_iff₀ hε).mp hT2 |>.trans_eq (mul_comm T ε)])
  linarith

/-- Time-averaged squared $\mathcal{L}_2$ energy of a pure real sinusoid
$t \mapsto \mathrm{Re}(e^{i \omega t} w)$ ($\omega \neq 0$) converges to $\|w\|^2 / 2$. -/
theorem tendsto_truncatedL2EnergySq_div_sinusoid {ω : ℝ} (hω : ω ≠ 0) (w : ℂ) :
    Filter.Tendsto
      (fun T : ℝ ↦ truncatedL2EnergySq (fun t ↦ (Complex.exp (Complex.I * ω * t) * w).re) T / T)
      Filter.atTop (nhds (‖w‖ ^ 2 / 2)) := by
  set a : ℝ := w.re; set b : ℝ := w.im
  have hnorm : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hintegrand : ∀ t : ℝ, ((Complex.exp (Complex.I * ω * t) * w).re) ^ 2 =
      (a ^ 2 + b ^ 2) / 2 + ((a ^ 2 - b ^ 2) / 2) * Real.cos (2 * ω * t) -
        a * b * Real.sin (2 * ω * t) := fun t ↦ by
    have h : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hre : (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * w).re =
        a * Real.cos (ω * t) - b * Real.sin (ω * t) := by
      rw [h, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
    rw [hre, show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq (ω * t)]
  let F : ℝ → ℝ := fun t ↦ ((a ^ 2 + b ^ 2) / 2) * t +
    ((a ^ 2 - b ^ 2) / (4 * ω)) * Real.sin (2 * ω * t) + (a * b / (2 * ω)) * Real.cos (2 * ω * t)
  have hF : ∀ t : ℝ, HasDerivAt F (((Complex.exp (Complex.I * ω * t) * w).re) ^ 2) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    have h1 : HasDerivAt (fun s : ℝ ↦ ((a ^ 2 + b ^ 2) / 2) * s) ((a ^ 2 + b ^ 2) / 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((a ^ 2 + b ^ 2) / 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((a ^ 2 - b ^ 2) / (4 * ω)) * Real.sin (2 * ω * s))
        (((a ^ 2 - b ^ 2) / (4 * ω)) * (Real.cos (2 * ω * t) * (2 * ω))) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin (2 * ω * t)).comp t hlin).const_mul ((a ^ 2 - b ^ 2) / (4 * ω))
    have h3 : HasDerivAt (fun s : ℝ ↦ (a * b / (2 * ω)) * Real.cos (2 * ω * s))
        ((a * b / (2 * ω)) * (-Real.sin (2 * ω * t) * (2 * ω))) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cos (2 * ω * t)).comp t hlin).const_mul (a * b / (2 * ω))
    convert (h1.add h2).add h3 using 1; rw [hintegrand t]; field_simp [hω]; ring
  have hcont : Continuous (fun t : ℝ ↦ ((Complex.exp (Complex.I * ω * t) * w).re) ^ 2) :=
    (Complex.continuous_re.comp ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)).pow 2
  have hev : (fun T : ℝ ↦
      truncatedL2EnergySq (fun t ↦ (Complex.exp (Complex.I * ω * t) * w).re) T / T) =ᶠ[Filter.atTop]
      fun T : ℝ ↦ (a ^ 2 + b ^ 2) / 2 + (((a ^ 2 - b ^ 2) / (4 * ω)) * Real.sin (2 * ω * T) +
        (a * b / (2 * ω)) * (Real.cos (2 * ω * T) - 1)) / T := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [truncatedL2EnergySq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      (hcont.intervalIntegrable 0 T)]
    dsimp only [F]; simp only [mul_zero, Real.sin_zero, Real.cos_zero, add_zero, zero_add]
    field_simp [ne_of_gt hT]; ring
  rw [Filter.tendsto_congr' hev, hnorm]
  set B : ℝ := |(a ^ 2 - b ^ 2) / (4 * ω)| + |a * b / (2 * ω)| * 2
  have hrem : Filter.Tendsto (fun T : ℝ ↦ (((a ^ 2 - b ^ 2) / (4 * ω)) * Real.sin (2 * ω * T) +
      (a * b / (2 * ω)) * (Real.cos (2 * ω * T) - 1)) / T) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ B / T) ?_
      (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hT)
    have h1 := mul_le_of_le_one_right (abs_nonneg ((a ^ 2 - b ^ 2) / (4 * ω)))
      (Real.abs_sin_le_one (2 * ω * T))
    have hc : |Real.cos (2 * ω * T) - 1| ≤ 2 := by
      linarith [abs_sub (Real.cos (2 * ω * T)) 1, Real.abs_cos_le_one (2 * ω * T),
        abs_of_pos (zero_lt_one' ℝ)]
    have h2 := mul_le_mul_of_nonneg_left hc (abs_nonneg (a * b / (2 * ω)))
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith)
  simpa using tendsto_const_nhds.add hrem

/-- **Asymptotic time-averaged sinusoidal output energy**: for frequency `I * ω` (`ω ≠ 0`) and
readout `c`, if the matrix-exponential transient vanishes as `t → ∞`, the time-averaged squared
output energy converges to `‖dotProduct (Complex.ofReal ∘ c) v‖ ^ 2 / 2`. -/
theorem tendsto_truncatedL2EnergySq_div_forcedExpState {A : Matrix V V ℝ} {v : V → ℂ} {c : V → ℝ}
    {ω : ℝ} (hω : ω ≠ 0)
    (htrans : Filter.Tendsto (fun t : ℝ ↦ dotProduct c fun i ↦
        ((NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun T : ℝ ↦ truncatedL2EnergySq
        (fun t ↦ dotProduct c (forcedExpState A (Complex.I * ω) v t)) T / T)
      Filter.atTop (nhds (‖dotProduct (Complex.ofReal ∘ c) v‖ ^ 2 / 2)) := by
  set w : ℂ := dotProduct (Complex.ofReal ∘ c) v
  let g : ℝ → ℝ := fun t ↦ (Complex.exp (Complex.I * ω * t) * w).re
  let r : ℝ → ℝ := fun t ↦
    dotProduct c fun i ↦ ((NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re
  have hy_eq : (fun t ↦ dotProduct c (forcedExpState A (Complex.I * ω) v t)) =
      fun t ↦ g t - r t := by
    ext t
    have h1 : g t = dotProduct c fun i ↦ (Complex.exp (Complex.I * ω * t) * v i).re := by
      dsimp only [g, w]; simp only [dotProduct, Function.comp_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ((c i : ℂ) * v i) =
        (c i : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * v i) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1]; simp only [r, forcedExpState, dotProduct, Complex.sub_re, mul_sub,
      Finset.sum_sub_distrib]
  rw [hy_eq]
  have hg_cont : Continuous g := Complex.continuous_re.comp ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
  have hr_cont : Continuous r := by
    have hsmul : ∀ s : ℝ, s • A.map Complex.ofReal = (s : ℂ) • A.map Complex.ofReal := fun s ↦ by
      ext p q; simp [Complex.real_smul]
    refine continuous_iff_continuousAt.mpr fun t ↦ (HasDerivAt.fun_sum fun i _ ↦
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum fun j _ ↦ by
        simpa only [← hsmul] using ((hasDerivAt_matrix_exp_smul_apply
          (A.map Complex.ofReal) (t : ℂ) i j).comp_ofReal).mul_const (v j))).const_mul
        (c i)).continuousAt
  let hrem : ℝ → ℝ := fun t ↦ -2 * g t * r t + (r t) ^ 2
  have hrem_cont : Continuous hrem := by fun_prop
  have hrem_tend : Filter.Tendsto hrem Filter.atTop (nhds 0) := by
    have hgr : Filter.Tendsto (fun t ↦ g t * r t) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun t ↦ ‖w‖ * |r t|) (fun t ↦ ?_)
        (by simpa using (htrans.abs).const_mul ‖w‖)
      rw [Real.norm_eq_abs, abs_mul]
      have hg_le : |g t| ≤ ‖w‖ := by
        have h : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        calc |g t| ≤ ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * w‖ := Complex.abs_re_le_norm _
          _ = ‖w‖ := by rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_right hg_le (abs_nonneg _)
    simpa [hrem, mul_assoc] using (hgr.const_mul (-2)).add (htrans.pow 2)
  have hdecomp : ∀ T : ℝ, truncatedL2EnergySq (fun t ↦ g t - r t) T / T =
      truncatedL2EnergySq g T / T + (∫ t in (0 : ℝ)..T, hrem t) / T := fun T ↦ by
    have hg2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) MeasureTheory.volume 0 T :=
      (hg_cont.pow 2).intervalIntegrable 0 T
    rw [← add_div, truncatedL2EnergySq, truncatedL2EnergySq,
      ← intervalIntegral.integral_add hg2 (hrem_cont.intervalIntegrable 0 T)]
    congr 2; ext t; dsimp only [hrem]; ring
  simp_rw [hdecomp]
  simpa only [add_zero] using (tendsto_truncatedL2EnergySq_div_sinusoid hω w).add
    (tendsto_cesaro_zero_of_tendsto_zero hrem_cont hrem_tend)

/-- **Asymptotic sinusoidal output-to-output energy ratio**: for readout vectors `c₁, c₂` with
vanishing transients and `dotProduct (Complex.ofReal ∘ c₂) v ≠ 0`, the ratio of truncated energies
converges to `‖dotProduct (Complex.ofReal ∘ c₁) v / dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2`. -/
theorem tendsto_truncatedL2EnergySq_ratio_forcedExpState {A : Matrix V V ℝ} {v : V → ℂ}
    {c₁ c₂ : V → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (htrans₁ : Filter.Tendsto (fun t : ℝ ↦ dotProduct c₁ fun i ↦
        ((NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re) Filter.atTop (nhds 0))
    (htrans₂ : Filter.Tendsto (fun t : ℝ ↦ dotProduct c₂ fun i ↦
        ((NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re) Filter.atTop (nhds 0))
    (hw₂ : dotProduct (Complex.ofReal ∘ c₂) v ≠ 0) :
    Filter.Tendsto (fun T : ℝ ↦
        truncatedL2EnergySq (fun t ↦ dotProduct c₁ (forcedExpState A (Complex.I * ω) v t)) T /
          truncatedL2EnergySq (fun t ↦ dotProduct c₂ (forcedExpState A (Complex.I * ω) v t)) T)
      Filter.atTop
      (nhds (‖dotProduct (Complex.ofReal ∘ c₁) v / dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2)) := by
  have hden : ‖dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2 / 2 ≠ 0 := by
    have hpos : 0 < ‖dotProduct (Complex.ofReal ∘ c₂) v‖ := norm_pos_iff.mpr hw₂; positivity
  have hdiv := (tendsto_truncatedL2EnergySq_div_forcedExpState hω htrans₁).div
    (tendsto_truncatedL2EnergySq_div_forcedExpState hω htrans₂) hden
  rw [show (‖dotProduct (Complex.ofReal ∘ c₁) v‖ ^ 2 / 2) /
      (‖dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2 / 2) =
      ‖dotProduct (Complex.ofReal ∘ c₁) v / dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2 by
    rw [norm_div, div_pow, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  exact div_div_div_cancel_right₀ (ne_of_gt hT) _ _

end ForcedExponential
end ForcedLinearODE

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness for `Dynamics.IsL2Signal`: the indicator pulse `1_{[0, 1]}`. -/
theorem isL2Signal_indicator_Icc :
    IsL2Signal (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) := by
  refine ⟨(measurable_const.indicator measurableSet_Icc).aestronglyMeasurable, ?_⟩
  have hsq : (fun t ↦ ENNReal.ofReal
      ((Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) t) ^ 2)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
  rw [l2EnergySq, hsq, MeasureTheory.lintegral_indicator measurableSet_Icc,
    MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
    MeasureTheory.Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (fun _ (ht : _ ∈ Set.Icc (0 : ℝ) 1) ↦ ht.1), Real.volume_Icc]
  norm_num

/-- Negative witness for `Dynamics.IsL2Signal`: the constant unit signal has infinite energy. -/
theorem not_isL2Signal_const_one : ¬ IsL2Signal (fun _ : ℝ ↦ (1 : ℝ)) := fun h ↦
  (ne_of_lt h.2) (by simp [l2EnergySq, Real.volume_Ici])

/-- Positive witness for `Dynamics.IsExtendedL2Signal` outside $\mathcal{L}_2$. -/
theorem isExtendedL2Signal_const_one : IsExtendedL2Signal (fun _ : ℝ ↦ (1 : ℝ)) :=
  Continuous.isExtendedL2Signal continuous_const

/-- Negative witness for `Dynamics.IsExtendedL2Signal`: $t \mapsto (\sqrt{t})^{-1}$. -/
theorem not_isExtendedL2Signal_inv_sqrt :
    ¬ IsExtendedL2Signal (fun t : ℝ ↦ (Real.sqrt t)⁻¹) := fun h ↦ by
  have hcongr : Set.EqOn (fun t : ℝ ↦ ((Real.sqrt t)⁻¹) ^ 2) (fun t : ℝ ↦ t⁻¹) (Set.Ioc 0 1) :=
    fun t ht ↦ by dsimp only; rw [inv_pow, Real.sq_sqrt (le_of_lt ht.1)]
  have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (h.2 1 zero_le_one)).congr_fun hcongr measurableSet_Ioc)
  rcases (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).mp hinv with h0 | h01'
  · norm_num at h0
  · exact h01' (by simp)

/-- Positive witness for `Dynamics.IsQuadraticEnergy` on `ℝ`: `x ↦ ENNReal.ofReal (x ^ 2)`. -/
theorem isQuadraticEnergy_ofReal_sq : IsQuadraticEnergy (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) :=
  ⟨by simp, fun c x ↦ by simp only [smul_eq_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]⟩

/-- Negative witness for `Dynamics.IsQuadraticEnergy` on `ℝ`: the constant `1` functional. -/
theorem not_isQuadraticEnergy_const_one : ¬ IsQuadraticEnergy (fun _ : ℝ ↦ (1 : ℝ≥0∞)) :=
  fun ⟨h0, _⟩ ↦ one_ne_zero h0

/-- Positive and negative witnesses for `Dynamics.outputGainDualFeasible`. -/
theorem outputGainDualFeasible_witnesses :
    (1 : ℝ) ∈ outputGainDualFeasible (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
        (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) ∧
      (0 : ℝ) ∉ outputGainDualFeasible (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
        (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) ∧
      outputGainDualFeasible (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) (fun _ : ℝ ↦ 0) = ∅ := by
  refine ⟨⟨zero_le_one, fun _ _ ↦ by simp⟩, fun h ↦ ?_, ?_⟩
  · have h1 := h.2 1 ENNReal.ofReal_lt_top; norm_num at h1
  · ext γ; simp only [Set.mem_empty_iff_false, iff_false, mem_outputGainDualFeasible_iff, not_and,
      not_forall]; intro _; exact ⟨1, by simp, by norm_num⟩

/-- Positive and negative witnesses for `Dynamics.IsForcedLinearTrajectory` on `Fin 2`. -/
theorem isForcedLinearTrajectory_integrator_witnesses :
    IsForcedLinearTrajectory (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] (fun _ ↦ 1) (fun t ↦ ![t, 0]) ∧
      ¬ IsForcedLinearTrajectory (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] (fun _ ↦ 1) 0 := by
  refine ⟨⟨by ext i; fin_cases i <;> rfl, fun t i ↦ ?_⟩, fun h ↦ ?_⟩
  · fin_cases i
    · simpa using hasDerivAt_id' t
    · simpa using hasDerivAt_const t (0 : ℝ)
  · have h0 := (h.2 0 0).deriv; have hconst : deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := deriv_const 0 0
    simp only [Pi.zero_apply, Matrix.zero_mulVec, zero_add, Pi.smul_apply, smul_eq_mul,
      one_mul, Matrix.cons_val_zero] at h0; linarith

end Witnesses

end Dynamics
