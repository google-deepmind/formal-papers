module

public import PaperLib.Probability.Diffusion.ScaleSpeed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Feller One-Dimensional Boundary Classification

This module develops Feller's classical boundary classification for one-dimensional diffusions
(W. Feller, 1952, *The parabolic differential equations and the associated semi-groups of
transformations*, Ann. of Math. 55, 468–519; I. Karatzas and S. E. Shreve, 1991,
*Brownian Motion and Stochastic Calculus*, Section 5.5.C) at a left boundary point $a \in
\mathbb{R}$, built directly on `ProbabilityTheory.scaleDeriv` and
`ProbabilityTheory.speedDensity`:

1. **Left-endpoint Feller test integrability predicates** (`IsScaleIntegrableAtLeft`,
   `IsSpeedIntegrableAtLeft`, `IsSigmaFiniteAtLeft`, `IsNuFiniteAtLeft`): testing
   integrability on $(a, r)$ of $s'(y)$, $m(y)$, $s'(y) \int_y^r m(z)\,\mathrm{d}z$, and
   $m(y) \int_y^r s'(z)\,\mathrm{d}z$, together with basepoint invariance for $x_0, x_1 \in (a, r]$
   and right-endpoint invariance for $r, r' \in (a, \infty)$ under local continuity and positivity
   of $a_{\mathrm{diff}}$.
2. **Feller's four boundary classes and accessibility** (`IsFellerRegularLeft`,
   `IsFellerExitLeft`, `IsFellerEntranceLeft`, `IsFellerNaturalLeft`, `IsFellerAccessibleLeft`):
   mutual exclusivity and exhaustive four-way partition, equivalence of accessibility with regular
   or exit type, basepoint and right-endpoint invariance of all classes, the sufficient criterion
   `isFellerRegularLeft_of_scale_and_speed_integrable`, and divergence implications
   `not_isSigmaFiniteAtLeft_of_not_isScaleIntegrableAtLeft` and
   `not_isNuFiniteAtLeft_of_not_isSpeedIntegrableAtLeft`.
3. **Exact Feller/CIR/Bessel specialization at $y = 0$**: closed-form scale derivative
   $s'(y) = y^{-c/a_0}$ and speed density $m(y) = y^{c/a_0 - 1}/a_0$ for $b(y) = c$,
   $a_{\mathrm{diff}}(y) = 2 a_0 y$ ($a_0 > 0$) anchored at $x_0 = 1$, classifying $y = 0$ as
   exit for $c \le 0$, regular for $0 < c < a_0$, and entrance for $a_0 \le c$, together with a
   geometric Brownian natural-boundary witness ($b = 0$, $a_{\mathrm{diff}}(y) = 2 y^2$).

## Main declarations

* `ProbabilityTheory.IsScaleIntegrableAtLeft`, `ProbabilityTheory.IsSpeedIntegrableAtLeft`,
  `ProbabilityTheory.IsSigmaFiniteAtLeft`, `ProbabilityTheory.IsNuFiniteAtLeft`: Feller's four
  left-endpoint test integrability predicates on $(a, r)$.
* `ProbabilityTheory.isSigmaFiniteAtLeft_basepoint_invariant`,
  `ProbabilityTheory.isSigmaFiniteAtLeft_right_invariant`,
  `ProbabilityTheory.isNuFiniteAtLeft_basepoint_invariant`,
  `ProbabilityTheory.isNuFiniteAtLeft_right_invariant`: independence of the basepoint $x_0$ and
  interior reference point $r$.
* `ProbabilityTheory.IsFellerRegularLeft`, `ProbabilityTheory.IsFellerExitLeft`,
  `ProbabilityTheory.IsFellerEntranceLeft`, `ProbabilityTheory.IsFellerNaturalLeft`,
  `ProbabilityTheory.IsFellerAccessibleLeft`: Feller's four boundary classes and accessibility.
* `ProbabilityTheory.fellerBoundaryLeft_exhaustive`,
  `ProbabilityTheory.fellerBoundaryLeft_mutually_exclusive`,
  `ProbabilityTheory.IsFellerAccessibleLeft.iff_regular_or_exit`,
  `ProbabilityTheory.isFellerRegularLeft_of_scale_and_speed_integrable`,
  `ProbabilityTheory.not_isSigmaFiniteAtLeft_of_not_isScaleIntegrableAtLeft`,
  `ProbabilityTheory.not_isNuFiniteAtLeft_of_not_isSpeedIntegrableAtLeft`.
* `ProbabilityTheory.scaleDeriv_fellerCIR`, `ProbabilityTheory.speedDensity_fellerCIR`,
  `ProbabilityTheory.isFellerExitLeft_fellerCIR_of_nonpos`,
  `ProbabilityTheory.isFellerRegularLeft_fellerCIR_of_pos_lt`,
  `ProbabilityTheory.isFellerEntranceLeft_fellerCIR_of_le`,
  `ProbabilityTheory.isFellerAccessibleLeft_fellerCIR_iff`,
  `ProbabilityTheory.isFellerNaturalLeft_zero_drift_sq_vol`.

## References

* Ekaterina A. Ladykova, Olga S. Rozanova, *On non-uniqueness in the option valuation problem*,
  arXiv:2501.18721 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Topology

namespace ProbabilityTheory

section LeftEndpointTestIntegrals

/-- Left-endpoint Feller scale integrability on $(a, r)$: $\int_a^r s'(y)\,\mathrm{d}y <
\infty$. -/
def IsScaleIntegrableAtLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  IntegrableOn (scaleDeriv b a_diff x₀) (Ioo a r)

/-- Definitional equality for `ProbabilityTheory.IsScaleIntegrableAtLeft`. -/
theorem isScaleIntegrableAtLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsScaleIntegrableAtLeft b a_diff x₀ a r =
      IntegrableOn (scaleDeriv b a_diff x₀) (Ioo a r) := by
  rw [IsScaleIntegrableAtLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsScaleIntegrableAtLeft`. -/
theorem isScaleIntegrableAtLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsScaleIntegrableAtLeft b a_diff x₀ a r ↔
      IntegrableOn (scaleDeriv b a_diff x₀) (Ioo a r) := by
  rw [isScaleIntegrableAtLeft_def]

/-- Left-endpoint Feller speed integrability on $(a, r)$: $\int_a^r m(y)\,\mathrm{d}y <
\infty$. -/
def IsSpeedIntegrableAtLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  IntegrableOn (speedDensity b a_diff x₀) (Ioo a r)

/-- Definitional equality for `ProbabilityTheory.IsSpeedIntegrableAtLeft`. -/
theorem isSpeedIntegrableAtLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsSpeedIntegrableAtLeft b a_diff x₀ a r =
      IntegrableOn (speedDensity b a_diff x₀) (Ioo a r) := by
  rw [IsSpeedIntegrableAtLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsSpeedIntegrableAtLeft`. -/
theorem isSpeedIntegrableAtLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsSpeedIntegrableAtLeft b a_diff x₀ a r ↔
      IntegrableOn (speedDensity b a_diff x₀) (Ioo a r) := by
  rw [isSpeedIntegrableAtLeft_def]

/-- Feller $\Sigma$-finiteness test at left endpoint $a$ on $(a, r)$:
$\int_a^r s'(y)\bigl(\int_y^r m(z)\,\mathrm{d}z\bigr)\,\mathrm{d}y < \infty$. -/
def IsSigmaFiniteAtLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  IntegrableOn (fun y ↦ scaleDeriv b a_diff x₀ y * ∫ z in y..r, speedDensity b a_diff x₀ z)
    (Ioo a r)

/-- Definitional equality for `ProbabilityTheory.IsSigmaFiniteAtLeft`. -/
theorem isSigmaFiniteAtLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsSigmaFiniteAtLeft b a_diff x₀ a r =
      IntegrableOn (fun y ↦ scaleDeriv b a_diff x₀ y * ∫ z in y..r, speedDensity b a_diff x₀ z)
        (Ioo a r) := by
  rw [IsSigmaFiniteAtLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsSigmaFiniteAtLeft`. -/
theorem isSigmaFiniteAtLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsSigmaFiniteAtLeft b a_diff x₀ a r ↔
      IntegrableOn (fun y ↦ scaleDeriv b a_diff x₀ y * ∫ z in y..r, speedDensity b a_diff x₀ z)
        (Ioo a r) := by
  rw [isSigmaFiniteAtLeft_def]

/-- Feller $N$-finiteness test at left endpoint $a$ on $(a, r)$:
$\int_a^r m(y)\bigl(\int_y^r s'(z)\,\mathrm{d}z\bigr)\,\mathrm{d}y < \infty$. -/
def IsNuFiniteAtLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  IntegrableOn (fun y ↦ speedDensity b a_diff x₀ y * ∫ z in y..r, scaleDeriv b a_diff x₀ z)
    (Ioo a r)

/-- Definitional equality for `ProbabilityTheory.IsNuFiniteAtLeft`. -/
theorem isNuFiniteAtLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsNuFiniteAtLeft b a_diff x₀ a r =
      IntegrableOn (fun y ↦ speedDensity b a_diff x₀ y * ∫ z in y..r, scaleDeriv b a_diff x₀ z)
        (Ioo a r) := by
  rw [IsNuFiniteAtLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsNuFiniteAtLeft`. -/
theorem isNuFiniteAtLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsNuFiniteAtLeft b a_diff x₀ a r ↔
      IntegrableOn (fun y ↦ speedDensity b a_diff x₀ y * ∫ z in y..r, scaleDeriv b a_diff x₀ z)
        (Ioo a r) := by
  rw [isNuFiniteAtLeft_def]

private lemma uIcc_subset_Ioc {a R u v : ℝ} (hu : u ∈ Ioc a R) (hv : v ∈ Ioc a R) :
    uIcc u v ⊆ Ioc a R := fun _ hz ↦
  ⟨lt_of_lt_of_le (lt_min hu.1 hv.1) hz.1, le_trans hz.2 (max_le hu.2 hv.2)⟩

private lemma continuousOn_two_mul_div_Ioc {b a_diff : ℝ → ℝ} {a R : ℝ}
    (hb : ContinuousOn b (Ioc a R)) (ha : ContinuousOn a_diff (Ioc a R))
    (ha_pos : ∀ x ∈ Ioc a R, 0 < a_diff x) :
    ContinuousOn (fun u ↦ 2 * b u / a_diff u) (Ioc a R) :=
  (continuousOn_const.mul hb).div ha fun x hx ↦ (ha_pos x hx).ne'

private lemma intervalIntegrable_two_mul_div_Ioc {b a_diff : ℝ → ℝ} {a R u v : ℝ}
    (hb : ContinuousOn b (Ioc a R)) (ha : ContinuousOn a_diff (Ioc a R))
    (ha_pos : ∀ x ∈ Ioc a R, 0 < a_diff x) (hu : u ∈ Ioc a R) (hv : v ∈ Ioc a R) :
    IntervalIntegrable (fun t ↦ 2 * b t / a_diff t) volume u v :=
  ((continuousOn_two_mul_div_Ioc hb ha ha_pos).mono (uIcc_subset_Ioc hu hv)).intervalIntegrable

/-- Local continuity of `ProbabilityTheory.scaleDeriv` on $(a, R]$ when $b$ and $a_{\mathrm{diff}}$
are continuous on $(a, R]$ with $a_{\mathrm{diff}} > 0$ on $(a, R]$ and $x_0 \in (a, R]$. -/
theorem continuousOn_scaleDeriv_Ioc {b a_diff : ℝ → ℝ} {a R x₀ : ℝ}
    (hb : ContinuousOn b (Ioc a R)) (ha : ContinuousOn a_diff (Ioc a R))
    (ha_pos : ∀ x ∈ Ioc a R, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a R) :
    ContinuousOn (scaleDeriv b a_diff x₀) (Ioc a R) := by
  have hQ : ContinuousOn (fun y ↦ ∫ u in x₀..y, 2 * b u / a_diff u) (Ioc a R) := by
    intro x hx
    let l : ℝ := (a + min x x₀) / 2
    have hl_gt : a < l := by dsimp only [l]; linarith [lt_min hx.1 hx₀.1]
    have hl_lt_x : l < x := by
      dsimp only [l]; linarith [lt_min hx.1 hx₀.1, min_le_left x x₀]
    have hl_lt_x₀ : l < x₀ := by
      dsimp only [l]; linarith [lt_min hx.1 hx₀.1, min_le_right x x₀]
    have hlR : l ≤ R := hl_lt_x.le.trans hx.2
    have hq_int : IntervalIntegrable (fun u ↦ 2 * b u / a_diff u) volume l R :=
      intervalIntegrable_two_mul_div_Ioc hb ha ha_pos ⟨hl_gt, hlR⟩ ⟨hx₀.1.trans_le hx₀.2, le_rfl⟩
    have hx₀_mem : x₀ ∈ uIcc l R := by rw [uIcc_of_le hlR]; exact ⟨hl_lt_x₀.le, hx₀.2⟩
    have hprim : ContinuousOn (fun y ↦ ∫ u in x₀..y, 2 * b u / a_diff u) (uIcc l R) :=
      intervalIntegral.continuousOn_primitive_interval' hq_int hx₀_mem
    rw [uIcc_of_le hlR] at hprim
    have hcw : ContinuousWithinAt (fun y ↦ ∫ u in x₀..y, 2 * b u / a_diff u) (Icc l R) x :=
      hprim x ⟨hl_lt_x.le, hx.2⟩
    have hsub : Ioc a R ∩ Ioi l ⊆ Icc l R := fun _ hz ↦ ⟨hz.2.le, hz.1.2⟩
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (Ioi_mem_nhds hl_lt_x))).mp
      (hcw.mono hsub)
  rw [scaleDeriv_def]
  exact Real.continuous_exp.comp_continuousOn hQ.neg

/-- Local continuity of `ProbabilityTheory.speedDensity` on $(a, R]$ when $b$ and
$a_{\mathrm{diff}}$ are continuous on $(a, R]$ with $a_{\mathrm{diff}} > 0$ on $(a, R]$ and
$x_0 \in (a, R]$. -/
theorem continuousOn_speedDensity_Ioc {b a_diff : ℝ → ℝ} {a R x₀ : ℝ}
    (hb : ContinuousOn b (Ioc a R)) (ha : ContinuousOn a_diff (Ioc a R))
    (ha_pos : ∀ x ∈ Ioc a R, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a R) :
    ContinuousOn (speedDensity b a_diff x₀) (Ioc a R) := by
  rw [speedDensity_def]
  exact continuousOn_const.div (ha.mul (continuousOn_scaleDeriv_Ioc hb ha ha_pos hx₀))
    fun x hx ↦ mul_ne_zero (ha_pos x hx).ne' (scaleDeriv_ne_zero b a_diff x₀ x)

/-- Local basepoint shift formula for `ProbabilityTheory.scaleDeriv` on $(a, R]$ when $b$ and
$a_{\mathrm{diff}}$ are continuous with $a_{\mathrm{diff}} > 0$ on $(a, R]$. -/
theorem scaleDeriv_basepoint_shift_Ioc {b a_diff : ℝ → ℝ} {a R x₀ x₁ y : ℝ}
    (hb : ContinuousOn b (Ioc a R)) (ha : ContinuousOn a_diff (Ioc a R))
    (ha_pos : ∀ x ∈ Ioc a R, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a R) (hx₁ : x₁ ∈ Ioc a R)
    (hy : y ∈ Ioc a R) :
    scaleDeriv b a_diff x₁ y =
      Real.exp (∫ u in x₀..x₁, 2 * b u / a_diff u) * scaleDeriv b a_diff x₀ y := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_two_mul_div_Ioc hb ha ha_pos hx₀ hx₁)
    (intervalIntegrable_two_mul_div_Ioc hb ha ha_pos hx₁ hy)
  rw [scaleDeriv_apply, scaleDeriv_apply, ← Real.exp_add]
  congr 1; linarith

/-- Local basepoint shift formula for `ProbabilityTheory.speedDensity` on $(a, R]$ when $b$ and
$a_{\mathrm{diff}}$ are continuous with $a_{\mathrm{diff}} > 0$ on $(a, R]$. -/
theorem speedDensity_basepoint_shift_Ioc {b a_diff : ℝ → ℝ} {a R x₀ x₁ y : ℝ}
    (hb : ContinuousOn b (Ioc a R)) (ha : ContinuousOn a_diff (Ioc a R))
    (ha_pos : ∀ x ∈ Ioc a R, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a R) (hx₁ : x₁ ∈ Ioc a R)
    (hy : y ∈ Ioc a R) :
    speedDensity b a_diff x₁ y =
      speedDensity b a_diff x₀ y / Real.exp (∫ u in x₀..x₁, 2 * b u / a_diff u) := by
  rw [speedDensity_apply, speedDensity_apply,
    scaleDeriv_basepoint_shift_Ioc hb ha ha_pos hx₀ hx₁ hy]
  ring

private lemma integrableOn_const_mul_iff {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ} (hc : c ≠ 0) :
    IntegrableOn (fun y ↦ c * f y) s ↔ IntegrableOn f s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul c⟩
  have h1 := h.const_mul c⁻¹
  simp only [inv_mul_cancel_left₀ hc] at h1
  exact h1

/-- Basepoint invariance of `ProbabilityTheory.IsScaleIntegrableAtLeft` under local continuity
and strict positivity of $a_{\mathrm{diff}}$ on $(a, r]$. -/
theorem isScaleIntegrableAtLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsScaleIntegrableAtLeft b a_diff x₁ a r ↔ IsScaleIntegrableAtLeft b a_diff x₀ a r := by
  let c : ℝ := Real.exp (∫ u in x₀..x₁, 2 * b u / a_diff u)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  rw [isScaleIntegrableAtLeft_iff, isScaleIntegrableAtLeft_iff]
  have hEq : EqOn (scaleDeriv b a_diff x₁) (fun y ↦ c * scaleDeriv b a_diff x₀ y) (Ioo a r) :=
    fun y hy ↦ scaleDeriv_basepoint_shift_Ioc hb ha ha_pos hx₀ hx₁ ⟨hy.1, hy.2.le⟩
  rw [integrableOn_congr_fun hEq measurableSet_Ioo, integrableOn_const_mul_iff hc]

/-- Basepoint invariance of `ProbabilityTheory.IsSpeedIntegrableAtLeft` under local continuity
and strict positivity of $a_{\mathrm{diff}}$ on $(a, r]$. -/
theorem isSpeedIntegrableAtLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsSpeedIntegrableAtLeft b a_diff x₁ a r ↔ IsSpeedIntegrableAtLeft b a_diff x₀ a r := by
  let c : ℝ := Real.exp (∫ u in x₀..x₁, 2 * b u / a_diff u)
  have hc : c⁻¹ ≠ 0 := inv_ne_zero (Real.exp_pos _).ne'
  rw [isSpeedIntegrableAtLeft_iff, isSpeedIntegrableAtLeft_iff]
  have hEq : EqOn (speedDensity b a_diff x₁) (fun y ↦ c⁻¹ * speedDensity b a_diff x₀ y)
      (Ioo a r) := fun y hy ↦ by
    rw [speedDensity_basepoint_shift_Ioc hb ha ha_pos hx₀ hx₁ ⟨hy.1, hy.2.le⟩, div_eq_inv_mul]
  rw [integrableOn_congr_fun hEq measurableSet_Ioo, integrableOn_const_mul_iff hc]

/-- Basepoint invariance of `ProbabilityTheory.IsSigmaFiniteAtLeft` under local continuity and
strict positivity of $a_{\mathrm{diff}}$ on $(a, r]$. -/
theorem isSigmaFiniteAtLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsSigmaFiniteAtLeft b a_diff x₁ a r ↔ IsSigmaFiniteAtLeft b a_diff x₀ a r := by
  let c : ℝ := Real.exp (∫ u in x₀..x₁, 2 * b u / a_diff u)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  rw [isSigmaFiniteAtLeft_iff, isSigmaFiniteAtLeft_iff]
  refine integrableOn_congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
  have hI : (∫ z in y..r, speedDensity b a_diff x₁ z) =
      c⁻¹ * ∫ z in y..r, speedDensity b a_diff x₀ z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hy.2.le] at hz
    have hz_ioc : z ∈ Ioc a r := ⟨hy.1.trans_le hz.1, hz.2⟩
    rw [speedDensity_basepoint_shift_Ioc hb ha ha_pos hx₀ hx₁ hz_ioc, div_eq_inv_mul]
  rw [scaleDeriv_basepoint_shift_Ioc hb ha ha_pos hx₀ hx₁ ⟨hy.1, hy.2.le⟩, hI]
  field_simp [hc]; dsimp only [c]; ring

/-- Basepoint invariance of `ProbabilityTheory.IsNuFiniteAtLeft` under local continuity and
strict positivity of $a_{\mathrm{diff}}$ on $(a, r]$. -/
theorem isNuFiniteAtLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsNuFiniteAtLeft b a_diff x₁ a r ↔ IsNuFiniteAtLeft b a_diff x₀ a r := by
  let c : ℝ := Real.exp (∫ u in x₀..x₁, 2 * b u / a_diff u)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  rw [isNuFiniteAtLeft_iff, isNuFiniteAtLeft_iff]
  refine integrableOn_congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
  have hI : (∫ z in y..r, scaleDeriv b a_diff x₁ z) =
      c * ∫ z in y..r, scaleDeriv b a_diff x₀ z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hy.2.le] at hz
    have hz_ioc : z ∈ Ioc a r := ⟨hy.1.trans_le hz.1, hz.2⟩
    exact scaleDeriv_basepoint_shift_Ioc hb ha ha_pos hx₀ hx₁ hz_ioc
  rw [speedDensity_basepoint_shift_Ioc hb ha ha_pos hx₀ hx₁ ⟨hy.1, hy.2.le⟩, hI]
  field_simp [hc]; dsimp only [c]

private lemma continuousOn_intervalIntegral_right_Ioo {f : ℝ → ℝ} {a r : ℝ}
    (hf : ContinuousOn f (Ioc a r)) :
    ContinuousOn (fun y ↦ ∫ z in y..r, f z) (Ioo a r) := by
  intro y hy
  let l : ℝ := (a + y) / 2
  have hl_gt : a < l := by dsimp only [l]; linarith [hy.1]
  have hl_lt : l < y := by dsimp only [l]; linarith [hy.1]
  have hlr : l ≤ r := hl_lt.le.trans hy.2.le
  have hsub : Icc l r ⊆ Ioc a r := fun z hz ↦ ⟨hl_gt.trans_le hz.1, hz.2⟩
  have hcont : ContinuousOn f (uIcc l r) := by rw [uIcc_of_le hlr]; exact hf.mono hsub
  have hprim : ContinuousOn (fun w ↦ ∫ z in w..r, f z) (uIcc l r) :=
    intervalIntegral.continuousOn_primitive_interval_left hcont.integrableOn_Icc
  rw [uIcc_of_le hlr] at hprim
  have hcw := hprim y ⟨hl_lt.le, hy.2.le⟩
  have hsub2 : Ioo a r ∩ Ioi l ⊆ Icc l r := fun _ hz ↦ ⟨hz.2.le, hz.1.2.le⟩
  exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (Ioi_mem_nhds hl_lt))).mp (hcw.mono hsub2)

private lemma integrableOn_Ioo_iff_of_le_of_continuousOn {f : ℝ → ℝ} {a r r' : ℝ}
    (har : a < r) (hrr' : r ≤ r') (hf : ContinuousOn f (Icc r r')) :
    IntegrableOn f (Ioo a r') ↔ IntegrableOn f (Ioo a r) := by
  rw [← Ioo_union_Ico_eq_Ioo har hrr', integrableOn_union]
  have hco : IntegrableOn f (Ico r r') := hf.integrableOn_Icc.mono_set Ico_subset_Icc_self
  exact and_iff_left hco

/-- Right-endpoint invariance of `ProbabilityTheory.IsScaleIntegrableAtLeft` for $r, r' \in
(a, \infty)$ under local continuity and strict positivity of $a_{\mathrm{diff}}$. -/
theorem isScaleIntegrableAtLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsScaleIntegrableAtLeft b a_diff x₀ a r ↔ IsScaleIntegrableAtLeft b a_diff x₀ a r' := by
  let R : ℝ := max (max r r') x₀
  have hx₀_mem : x₀ ∈ Ioc a R := ⟨hx₀, le_max_right _ _⟩
  have hs_cont : ContinuousOn (scaleDeriv b a_diff x₀) (Ioc a R) :=
    continuousOn_scaleDeriv_Ioc hb ha ha_pos hx₀_mem
  rw [isScaleIntegrableAtLeft_iff, isScaleIntegrableAtLeft_iff]
  rcases le_total r r' with hle | hle
  · have hsub : Icc r r' ⊆ Ioc a R := fun z hz ↦
      ⟨hr.trans_le hz.1, hz.2.trans ((le_max_right r r').trans (le_max_left _ _))⟩
    exact (integrableOn_Ioo_iff_of_le_of_continuousOn hr hle (hs_cont.mono hsub)).symm
  · have hsub : Icc r' r ⊆ Ioc a R := fun z hz ↦
      ⟨hr'.trans_le hz.1, hz.2.trans ((le_max_left r r').trans (le_max_left _ _))⟩
    exact integrableOn_Ioo_iff_of_le_of_continuousOn hr' hle (hs_cont.mono hsub)

/-- Right-endpoint invariance of `ProbabilityTheory.IsSpeedIntegrableAtLeft` for $r, r' \in
(a, \infty)$ under local continuity and strict positivity of $a_{\mathrm{diff}}$. -/
theorem isSpeedIntegrableAtLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsSpeedIntegrableAtLeft b a_diff x₀ a r ↔ IsSpeedIntegrableAtLeft b a_diff x₀ a r' := by
  let R : ℝ := max (max r r') x₀
  have hx₀_mem : x₀ ∈ Ioc a R := ⟨hx₀, le_max_right _ _⟩
  have hm_cont : ContinuousOn (speedDensity b a_diff x₀) (Ioc a R) :=
    continuousOn_speedDensity_Ioc hb ha ha_pos hx₀_mem
  rw [isSpeedIntegrableAtLeft_iff, isSpeedIntegrableAtLeft_iff]
  rcases le_total r r' with hle | hle
  · have hsub : Icc r r' ⊆ Ioc a R := fun z hz ↦
      ⟨hr.trans_le hz.1, hz.2.trans ((le_max_right r r').trans (le_max_left _ _))⟩
    exact (integrableOn_Ioo_iff_of_le_of_continuousOn hr hle (hm_cont.mono hsub)).symm
  · have hsub : Icc r' r ⊆ Ioc a R := fun z hz ↦
      ⟨hr'.trans_le hz.1, hz.2.trans ((le_max_left r r').trans (le_max_left _ _))⟩
    exact integrableOn_Ioo_iff_of_le_of_continuousOn hr' hle (hm_cont.mono hsub)

end LeftEndpointTestIntegrals

section FellerFourClasses

/-- Feller **regular** left boundary at $a$: both $\Sigma(a, r) < \infty$ and $N(a, r) < \infty$
(attainable in finite time and admitting both absorbing and reflecting boundary conditions). -/
def IsFellerRegularLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ IsNuFiniteAtLeft b a_diff x₀ a r

/-- Definitional equality for `ProbabilityTheory.IsFellerRegularLeft`. -/
theorem isFellerRegularLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerRegularLeft b a_diff x₀ a r =
      (IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ IsNuFiniteAtLeft b a_diff x₀ a r) := by
  rw [IsFellerRegularLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsFellerRegularLeft`. -/
theorem isFellerRegularLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerRegularLeft b a_diff x₀ a r ↔
      IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ IsNuFiniteAtLeft b a_diff x₀ a r := by
  rw [isFellerRegularLeft_def]

/-- Feller **exit** left boundary at $a$: $\Sigma(a, r) < \infty$ and $N(a, r) = \infty$
(attainable in finite time from the interior, necessarily absorbing). -/
def IsFellerExitLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ ¬ IsNuFiniteAtLeft b a_diff x₀ a r

/-- Definitional equality for `ProbabilityTheory.IsFellerExitLeft`. -/
theorem isFellerExitLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerExitLeft b a_diff x₀ a r =
      (IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ ¬ IsNuFiniteAtLeft b a_diff x₀ a r) := by
  rw [IsFellerExitLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsFellerExitLeft`. -/
theorem isFellerExitLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerExitLeft b a_diff x₀ a r ↔
      IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ ¬ IsNuFiniteAtLeft b a_diff x₀ a r := by
  rw [isFellerExitLeft_def]

/-- Feller **entrance** left boundary at $a$: $\Sigma(a, r) = \infty$ and $N(a, r) < \infty$
(unattainable from the interior, yet the diffusion can enter from $a$). -/
def IsFellerEntranceLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  ¬ IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ IsNuFiniteAtLeft b a_diff x₀ a r

/-- Definitional equality for `ProbabilityTheory.IsFellerEntranceLeft`. -/
theorem isFellerEntranceLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerEntranceLeft b a_diff x₀ a r =
      (¬ IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ IsNuFiniteAtLeft b a_diff x₀ a r) := by
  rw [IsFellerEntranceLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsFellerEntranceLeft`. -/
theorem isFellerEntranceLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerEntranceLeft b a_diff x₀ a r ↔
      ¬ IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ IsNuFiniteAtLeft b a_diff x₀ a r := by
  rw [isFellerEntranceLeft_def]

/-- Feller **natural** left boundary at $a$: both $\Sigma(a, r) = \infty$ and $N(a, r) = \infty$
(neither attainable from the interior nor capable of entering from $a$). -/
def IsFellerNaturalLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  ¬ IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ ¬ IsNuFiniteAtLeft b a_diff x₀ a r

/-- Definitional equality for `ProbabilityTheory.IsFellerNaturalLeft`. -/
theorem isFellerNaturalLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerNaturalLeft b a_diff x₀ a r =
      (¬ IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ ¬ IsNuFiniteAtLeft b a_diff x₀ a r) := by
  rw [IsFellerNaturalLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsFellerNaturalLeft`. -/
theorem isFellerNaturalLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerNaturalLeft b a_diff x₀ a r ↔
      ¬ IsSigmaFiniteAtLeft b a_diff x₀ a r ∧ ¬ IsNuFiniteAtLeft b a_diff x₀ a r := by
  rw [isFellerNaturalLeft_def]

/-- Feller **accessible** (attainable) left boundary at $a$: $\Sigma(a, r) < \infty$. -/
def IsFellerAccessibleLeft (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) : Prop :=
  IsSigmaFiniteAtLeft b a_diff x₀ a r

/-- Definitional equality for `ProbabilityTheory.IsFellerAccessibleLeft`. -/
theorem isFellerAccessibleLeft_def (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerAccessibleLeft b a_diff x₀ a r = IsSigmaFiniteAtLeft b a_diff x₀ a r := by
  rw [IsFellerAccessibleLeft]

/-- Equivalence characterization for `ProbabilityTheory.IsFellerAccessibleLeft`. -/
theorem isFellerAccessibleLeft_iff (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerAccessibleLeft b a_diff x₀ a r ↔ IsSigmaFiniteAtLeft b a_diff x₀ a r := by
  rw [isFellerAccessibleLeft_def]

/-- Accessibility at a left boundary holds if and only if the boundary is either regular or
exit. -/
theorem IsFellerAccessibleLeft.iff_regular_or_exit (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerAccessibleLeft b a_diff x₀ a r ↔
      IsFellerRegularLeft b a_diff x₀ a r ∨ IsFellerExitLeft b a_diff x₀ a r := by
  rw [isFellerAccessibleLeft_iff, isFellerRegularLeft_iff, isFellerExitLeft_iff]
  tauto

/-- Exhaustive four-way partition of Feller's boundary types at a left endpoint $a$. -/
theorem fellerBoundaryLeft_exhaustive (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    IsFellerRegularLeft b a_diff x₀ a r ∨ IsFellerExitLeft b a_diff x₀ a r ∨
      IsFellerEntranceLeft b a_diff x₀ a r ∨ IsFellerNaturalLeft b a_diff x₀ a r := by
  rw [isFellerRegularLeft_iff, isFellerExitLeft_iff, isFellerEntranceLeft_iff,
    isFellerNaturalLeft_iff]
  tauto

/-- Mutual exclusivity of Feller's four boundary classes at a left endpoint $a$. -/
theorem fellerBoundaryLeft_mutually_exclusive (b a_diff : ℝ → ℝ) (x₀ a r : ℝ) :
    ¬ (IsFellerRegularLeft b a_diff x₀ a r ∧ IsFellerExitLeft b a_diff x₀ a r) ∧
      ¬ (IsFellerRegularLeft b a_diff x₀ a r ∧ IsFellerEntranceLeft b a_diff x₀ a r) ∧
      ¬ (IsFellerRegularLeft b a_diff x₀ a r ∧ IsFellerNaturalLeft b a_diff x₀ a r) ∧
      ¬ (IsFellerExitLeft b a_diff x₀ a r ∧ IsFellerEntranceLeft b a_diff x₀ a r) ∧
      ¬ (IsFellerExitLeft b a_diff x₀ a r ∧ IsFellerNaturalLeft b a_diff x₀ a r) ∧
      ¬ (IsFellerEntranceLeft b a_diff x₀ a r ∧ IsFellerNaturalLeft b a_diff x₀ a r) := by
  rw [isFellerRegularLeft_iff, isFellerExitLeft_iff, isFellerEntranceLeft_iff,
    isFellerNaturalLeft_iff]
  tauto

/-- Basepoint invariance of `ProbabilityTheory.IsFellerRegularLeft`. -/
theorem isFellerRegularLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsFellerRegularLeft b a_diff x₁ a r ↔ IsFellerRegularLeft b a_diff x₀ a r := by
  rw [isFellerRegularLeft_iff, isFellerRegularLeft_iff,
    isSigmaFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁,
    isNuFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁]

/-- Basepoint invariance of `ProbabilityTheory.IsFellerExitLeft`. -/
theorem isFellerExitLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsFellerExitLeft b a_diff x₁ a r ↔ IsFellerExitLeft b a_diff x₀ a r := by
  rw [isFellerExitLeft_iff, isFellerExitLeft_iff,
    isSigmaFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁,
    isNuFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁]

/-- Basepoint invariance of `ProbabilityTheory.IsFellerEntranceLeft`. -/
theorem isFellerEntranceLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsFellerEntranceLeft b a_diff x₁ a r ↔ IsFellerEntranceLeft b a_diff x₀ a r := by
  rw [isFellerEntranceLeft_iff, isFellerEntranceLeft_iff,
    isSigmaFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁,
    isNuFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁]

/-- Basepoint invariance of `ProbabilityTheory.IsFellerNaturalLeft`. -/
theorem isFellerNaturalLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsFellerNaturalLeft b a_diff x₁ a r ↔ IsFellerNaturalLeft b a_diff x₀ a r := by
  rw [isFellerNaturalLeft_iff, isFellerNaturalLeft_iff,
    isSigmaFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁,
    isNuFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁]

/-- Basepoint invariance of `ProbabilityTheory.IsFellerAccessibleLeft`. -/
theorem isFellerAccessibleLeft_basepoint_invariant {b a_diff : ℝ → ℝ} {a r x₀ x₁ : ℝ}
    (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r) (hx₁ : x₁ ∈ Ioc a r) :
    IsFellerAccessibleLeft b a_diff x₁ a r ↔ IsFellerAccessibleLeft b a_diff x₀ a r :=
  isSigmaFiniteAtLeft_basepoint_invariant hb ha ha_pos hx₀ hx₁

private lemma integrableOn_mul_integral_of_integrableOn {f g : ℝ → ℝ} {a r : ℝ}
    (hf : IntegrableOn f (Ioo a r)) (hg : IntegrableOn g (Ioo a r)) :
    IntegrableOn (fun y ↦ f y * ∫ z in y..r, g z) (Ioo a r) := by
  rcases le_or_gt r a with hra | har
  · rw [Ioo_eq_empty_of_le hra]; exact integrableOn_empty
  have hg_icc : IntegrableOn g (uIcc a r) := by
    rw [uIcc_of_le har.le, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hg
  have hg_ioc : IntegrableOn g (Ioc a r) := by
    have h1 : IntegrableOn g (Icc a r) := by rwa [uIcc_of_le har.le] at hg_icc
    exact h1.mono_set Ioc_subset_Icc_self
  have hcont_I : ContinuousOn (fun y ↦ ∫ z in y..r, g z) (Ioo a r) :=
    (intervalIntegral.continuousOn_primitive_interval_left hg_icc).mono
      (by rw [uIcc_of_le har.le]; exact Ioo_subset_Icc_self)
  have hmeas : AEStronglyMeasurable (fun y ↦ f y * ∫ z in y..r, g z)
      (volume.restrict (Ioo a r)) :=
    hf.aestronglyMeasurable.mul (hcont_I.aestronglyMeasurable measurableSet_Ioo)
  let C : ℝ := ∫ z in Ioc a r, ‖g z‖
  refine (hf.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [norm_mul, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    ‖∫ z in y..r, g z‖ ≤ ∫ z in y..r, ‖g z‖ :=
      intervalIntegral.norm_integral_le_integral_norm hy.2.le
    _ = ∫ z in Ioc y r, ‖g z‖ := intervalIntegral.integral_of_le hy.2.le
    _ ≤ C := setIntegral_mono_set hg_ioc.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ hz ↦ ⟨hy.1.trans hz.1, hz.2⟩)

/-- If both the scale derivative and the speed density are integrable on $(a, r)$, then the left
boundary $a$ is regular (`ProbabilityTheory.IsFellerRegularLeft`). -/
theorem isFellerRegularLeft_of_scale_and_speed_integrable {b a_diff : ℝ → ℝ} {x₀ a r : ℝ}
    (hs : IsScaleIntegrableAtLeft b a_diff x₀ a r)
    (hm : IsSpeedIntegrableAtLeft b a_diff x₀ a r) :
    IsFellerRegularLeft b a_diff x₀ a r := by
  rw [isFellerRegularLeft_iff, isSigmaFiniteAtLeft_iff, isNuFiniteAtLeft_iff]
  rw [isScaleIntegrableAtLeft_iff] at hs
  rw [isSpeedIntegrableAtLeft_iff] at hm
  exact ⟨integrableOn_mul_integral_of_integrableOn hs hm,
    integrableOn_mul_integral_of_integrableOn hm hs⟩

private lemma integrableOn_fst_of_integrableOn_mul_integral {f g : ℝ → ℝ} {a r : ℝ}
    (har : a < r) (hf_cont : ContinuousOn f (Ioc a r)) (hf_pos : ∀ x ∈ Ioc a r, 0 < f x)
    (hg_cont : ContinuousOn g (Ioc a r)) (hg_pos : ∀ x ∈ Ioc a r, 0 < g x)
    (hprod : IntegrableOn (fun y ↦ f y * ∫ z in y..r, g z) (Ioo a r)) :
    IntegrableOn f (Ioo a r) := by
  let r₀ : ℝ := (a + r) / 2
  have har₀ : a < r₀ := by dsimp only [r₀]; linarith
  have hr₀r : r₀ < r := by dsimp only [r₀]; linarith
  have hIcc_r₀ : Icc r₀ r ⊆ Ioc a r := fun z hz ↦ ⟨har₀.trans_le hz.1, hz.2⟩
  let c₀ : ℝ := ∫ z in r₀..r, g z
  have hc₀ : 0 < c₀ := intervalIntegral.integral_pos hr₀r (hg_cont.mono hIcc_r₀)
    (fun z hz ↦ (hg_pos z (hIcc_r₀ (Ioc_subset_Icc_self hz))).le)
    ⟨r₀, left_mem_Icc.mpr hr₀r.le, hg_pos r₀ ⟨har₀, hr₀r.le⟩⟩
  have hf_left : IntegrableOn f (Ioo a r₀) := by
    have hprod_left : IntegrableOn (fun y ↦ c₀⁻¹ * (f y * ∫ z in y..r, g z)) (Ioo a r₀) :=
      (hprod.mono_set (Ioo_subset_Ioo_right hr₀r.le)).const_mul c₀⁻¹
    have hmeas_f : AEStronglyMeasurable f (volume.restrict (Ioo a r₀)) :=
      (hf_cont.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hr₀r.le))).aestronglyMeasurable
        measurableSet_Ioo
    refine hprod_left.mono' hmeas_f ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hIcc_yr₀ : Icc y r₀ ⊆ Ioc a r := fun z hz ↦ ⟨hy.1.trans_le hz.1, hz.2.trans hr₀r.le⟩
    have hint1 : IntervalIntegrable g volume y r₀ := by
      rw [← uIcc_of_le hy.2.le] at hIcc_yr₀
      exact (hg_cont.mono hIcc_yr₀).intervalIntegrable
    have hint2 : IntervalIntegrable g volume r₀ r := by
      rw [← uIcc_of_le hr₀r.le] at hIcc_r₀
      exact (hg_cont.mono hIcc_r₀).intervalIntegrable
    have hsplit : (∫ z in y..r, g z) = (∫ z in y..r₀, g z) + c₀ :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hnonneg1 : 0 ≤ ∫ z in y..r₀, g z :=
      intervalIntegral.integral_nonneg hy.2.le fun z hz ↦
        (hg_pos z ⟨hy.1.trans_le hz.1, hz.2.trans hr₀r.le⟩).le
    have hc₀_le : c₀ ≤ ∫ z in y..r, g z := by linarith
    have hf_y : 0 < f y := hf_pos y ⟨hy.1, (hy.2.trans hr₀r).le⟩
    have hI_pos : 0 < ∫ z in y..r, g z := hc₀.trans_le hc₀_le
    rw [Real.norm_of_nonneg hf_y.le]
    calc
      f y = c₀⁻¹ * (f y * c₀) := by field_simp [hc₀.ne']
      _ ≤ c₀⁻¹ * (f y * ∫ z in y..r, g z) := by gcongr
  have hf_right : IntegrableOn f (Ico r₀ r) :=
    (hf_cont.mono hIcc_r₀).integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← Ioo_union_Ico_eq_Ioo har₀ hr₀r.le, integrableOn_union]
  exact ⟨hf_left, hf_right⟩

/-- Under local continuity and positivity of `scaleDeriv` and `speedDensity` on $(a, r]$,
$\Sigma$-finiteness implies scale integrability on $(a, r)$. -/
theorem isScaleIntegrableAtLeft_of_isSigmaFiniteAtLeft {b a_diff : ℝ → ℝ} {x₀ a r : ℝ}
    (har : a < r) (hs_cont : ContinuousOn (scaleDeriv b a_diff x₀) (Ioc a r))
    (hm_cont : ContinuousOn (speedDensity b a_diff x₀) (Ioc a r))
    (hm_pos : ∀ x ∈ Ioc a r, 0 < speedDensity b a_diff x₀ x)
    (hsig : IsSigmaFiniteAtLeft b a_diff x₀ a r) :
    IsScaleIntegrableAtLeft b a_diff x₀ a r := by
  rw [isScaleIntegrableAtLeft_iff]
  rw [isSigmaFiniteAtLeft_iff] at hsig
  exact integrableOn_fst_of_integrableOn_mul_integral har hs_cont
    (fun x _ ↦ scaleDeriv_pos b a_diff x₀ x) hm_cont hm_pos hsig

/-- If the scale derivative fails to be integrable on $(a, r)$ while `scaleDeriv` and
`speedDensity` are continuous on $(a, r]$ with `speedDensity > 0`, then the left boundary fails
$\Sigma$-finiteness. -/
theorem not_isSigmaFiniteAtLeft_of_not_isScaleIntegrableAtLeft {b a_diff : ℝ → ℝ} {x₀ a r : ℝ}
    (har : a < r) (hs_cont : ContinuousOn (scaleDeriv b a_diff x₀) (Ioc a r))
    (hm_cont : ContinuousOn (speedDensity b a_diff x₀) (Ioc a r))
    (hm_pos : ∀ x ∈ Ioc a r, 0 < speedDensity b a_diff x₀ x)
    (hnot : ¬ IsScaleIntegrableAtLeft b a_diff x₀ a r) :
    ¬ IsSigmaFiniteAtLeft b a_diff x₀ a r :=
  fun hsig ↦ hnot (isScaleIntegrableAtLeft_of_isSigmaFiniteAtLeft har hs_cont hm_cont hm_pos hsig)

/-- Coefficient-level divergence criterion for $\Sigma$: if $b, a_{\mathrm{diff}}$ are continuous on
$(a, r]$ with $a_{\mathrm{diff}} > 0$, $x_0 \in (a, r]$, and `scaleDeriv` is not integrable on
$(a, r)$, then $\Sigma$-finiteness fails. -/
theorem not_isSigmaFiniteAtLeft_of_not_isScaleIntegrableAtLeft_of_coeff {b a_diff : ℝ → ℝ}
    {x₀ a r : ℝ} (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r)
    (hnot : ¬ IsScaleIntegrableAtLeft b a_diff x₀ a r) :
    ¬ IsSigmaFiniteAtLeft b a_diff x₀ a r :=
  not_isSigmaFiniteAtLeft_of_not_isScaleIntegrableAtLeft (hx₀.1.trans_le hx₀.2)
    (continuousOn_scaleDeriv_Ioc hb ha ha_pos hx₀)
    (continuousOn_speedDensity_Ioc hb ha ha_pos hx₀)
    (fun x hx ↦ speedDensity_pos b x₀ (ha_pos x hx)) hnot

/-- Under local continuity of `scaleDeriv` and `speedDensity` on $(a, r]$ with `speedDensity > 0`,
$N$-finiteness implies speed integrability on $(a, r)$. -/
theorem isSpeedIntegrableAtLeft_of_isNuFiniteAtLeft {b a_diff : ℝ → ℝ} {x₀ a r : ℝ}
    (har : a < r) (hs_cont : ContinuousOn (scaleDeriv b a_diff x₀) (Ioc a r))
    (hm_cont : ContinuousOn (speedDensity b a_diff x₀) (Ioc a r))
    (hm_pos : ∀ x ∈ Ioc a r, 0 < speedDensity b a_diff x₀ x)
    (hnu : IsNuFiniteAtLeft b a_diff x₀ a r) :
    IsSpeedIntegrableAtLeft b a_diff x₀ a r := by
  rw [isSpeedIntegrableAtLeft_iff]
  rw [isNuFiniteAtLeft_iff] at hnu
  exact integrableOn_fst_of_integrableOn_mul_integral har hm_cont hm_pos hs_cont
    (fun x _ ↦ scaleDeriv_pos b a_diff x₀ x) hnu

/-- If the speed density fails to be integrable on $(a, r)$ while `scaleDeriv` and `speedDensity`
are continuous on $(a, r]$ with `speedDensity > 0`, then the left boundary fails $N$-finiteness. -/
theorem not_isNuFiniteAtLeft_of_not_isSpeedIntegrableAtLeft {b a_diff : ℝ → ℝ} {x₀ a r : ℝ}
    (har : a < r) (hs_cont : ContinuousOn (scaleDeriv b a_diff x₀) (Ioc a r))
    (hm_cont : ContinuousOn (speedDensity b a_diff x₀) (Ioc a r))
    (hm_pos : ∀ x ∈ Ioc a r, 0 < speedDensity b a_diff x₀ x)
    (hnot : ¬ IsSpeedIntegrableAtLeft b a_diff x₀ a r) :
    ¬ IsNuFiniteAtLeft b a_diff x₀ a r :=
  fun hnu ↦ hnot (isSpeedIntegrableAtLeft_of_isNuFiniteAtLeft har hs_cont hm_cont hm_pos hnu)

/-- Coefficient-level divergence criterion for $N$: if $b, a_{\mathrm{diff}}$ are continuous on
$(a, r]$ with $a_{\mathrm{diff}} > 0$, $x_0 \in (a, r]$, and `speedDensity` is not integrable on
$(a, r)$, then $N$-finiteness fails. -/
theorem not_isNuFiniteAtLeft_of_not_isSpeedIntegrableAtLeft_of_coeff {b a_diff : ℝ → ℝ}
    {x₀ a r : ℝ} (hb : ContinuousOn b (Ioc a r)) (ha : ContinuousOn a_diff (Ioc a r))
    (ha_pos : ∀ x ∈ Ioc a r, 0 < a_diff x) (hx₀ : x₀ ∈ Ioc a r)
    (hnot : ¬ IsSpeedIntegrableAtLeft b a_diff x₀ a r) :
    ¬ IsNuFiniteAtLeft b a_diff x₀ a r :=
  not_isNuFiniteAtLeft_of_not_isSpeedIntegrableAtLeft (hx₀.1.trans_le hx₀.2)
    (continuousOn_scaleDeriv_Ioc hb ha ha_pos hx₀)
    (continuousOn_speedDensity_Ioc hb ha ha_pos hx₀)
    (fun x hx ↦ speedDensity_pos b x₀ (ha_pos x hx)) hnot

private lemma integrableOn_mul_integral_iff_of_le {f g : ℝ → ℝ} {a r r' : ℝ}
    (har : a < r) (hrr' : r ≤ r') (hf_cont : ContinuousOn f (Ioc a r'))
    (hf_pos : ∀ x ∈ Ioc a r', 0 < f x) (hg_cont : ContinuousOn g (Ioc a r'))
    (hg_pos : ∀ x ∈ Ioc a r', 0 < g x) :
    IntegrableOn (fun y ↦ f y * ∫ z in y..r, g z) (Ioo a r) ↔
      IntegrableOn (fun y ↦ f y * ∫ z in y..r', g z) (Ioo a r') := by
  have hr_ioc : Ioc a r ⊆ Ioc a r' := Ioc_subset_Ioc_right hrr'
  have hrr'_sub : Icc r r' ⊆ Ioc a r' := fun z hz ↦ ⟨har.trans_le hz.1, hz.2⟩
  have hI_r'_cont : ContinuousOn (fun y ↦ ∫ z in y..r', g z) (Icc r r') := by
    have hgu : ContinuousOn g (uIcc r r') := by rw [uIcc_of_le hrr']; exact hg_cont.mono hrr'_sub
    have hgu_int : IntegrableOn g (uIcc r r') volume := hgu.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval_left hgu_int
    rwa [uIcc_of_le hrr'] at hprim
  have hprod_cont : ContinuousOn (fun y ↦ f y * ∫ z in y..r', g z) (Icc r r') :=
    (hf_cont.mono hrr'_sub).mul hI_r'_cont
  rw [integrableOn_Ioo_iff_of_le_of_continuousOn har hrr' hprod_cont]
  let C : ℝ := ∫ z in r..r', g z
  have hC_nonneg : 0 ≤ C :=
    intervalIntegral.integral_nonneg hrr' fun z hz ↦ (hg_pos z (hrr'_sub hz)).le
  have hsplit : EqOn (fun y ↦ f y * ∫ z in y..r', g z)
      (fun y ↦ (f y * ∫ z in y..r, g z) + C * f y) (Ioo a r) := fun y hy ↦ by
    have hyr_sub : uIcc y r ⊆ Ioc a r' := by
      rw [uIcc_of_le hy.2.le]; exact fun z hz ↦ ⟨hy.1.trans_le hz.1, hz.2.trans hrr'⟩
    have hyr'_sub : uIcc r r' ⊆ Ioc a r' := by rw [uIcc_of_le hrr']; exact hrr'_sub
    have hint1 : IntervalIntegrable g volume y r := (hg_cont.mono hyr_sub).intervalIntegrable
    have hint2 : IntervalIntegrable g volume r r' := (hg_cont.mono hyr'_sub).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    dsimp only; rw [← hadj]; ring
  constructor
  · intro h_r
    have hf_int : IntegrableOn f (Ioo a r) :=
      integrableOn_fst_of_integrableOn_mul_integral har (hf_cont.mono hr_ioc)
        (fun x hx ↦ hf_pos x (hr_ioc hx)) (hg_cont.mono hr_ioc)
        (fun x hx ↦ hg_pos x (hr_ioc hx)) h_r
    exact (integrableOn_congr_fun hsplit measurableSet_Ioo).mpr (h_r.add (hf_int.const_mul C))
  · intro h_r'
    have hI_r_cont : ContinuousOn (fun y ↦ ∫ z in y..r, g z) (Ioo a r) :=
      continuousOn_intervalIntegral_right_Ioo (hg_cont.mono hr_ioc)
    have hmeas_f : AEStronglyMeasurable f (volume.restrict (Ioo a r)) :=
      (hf_cont.mono (Ioo_subset_Ioc_self.trans hr_ioc)).aestronglyMeasurable measurableSet_Ioo
    have hmeas : AEStronglyMeasurable (fun y ↦ f y * ∫ z in y..r, g z)
        (volume.restrict (Ioo a r)) :=
      hmeas_f.mul (hI_r_cont.aestronglyMeasurable measurableSet_Ioo)
    refine h_r'.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy_ioc : y ∈ Ioc a r' := hr_ioc ⟨hy.1, hy.2.le⟩
    have hfy : 0 < f y := hf_pos y hy_ioc
    have hIr_nn : 0 ≤ ∫ z in y..r, g z := intervalIntegral.integral_nonneg hy.2.le fun z hz ↦
      (hg_pos z (hr_ioc ⟨hy.1.trans_le hz.1, hz.2⟩)).le
    have hval : f y * ∫ z in y..r', g z = (f y * ∫ z in y..r, g z) + C * f y := hsplit hy
    have hle : f y * ∫ z in y..r, g z ≤ f y * ∫ z in y..r', g z := by
      linarith [mul_nonneg hC_nonneg hfy.le]
    rw [Real.norm_of_nonneg (mul_nonneg hfy.le hIr_nn)]
    exact hle

/-- Right-endpoint invariance of `ProbabilityTheory.IsSigmaFiniteAtLeft` for $r, r' \in
(a, \infty)$ under local continuity and strict positivity of $a_{\mathrm{diff}}$. -/
theorem isSigmaFiniteAtLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsSigmaFiniteAtLeft b a_diff x₀ a r ↔ IsSigmaFiniteAtLeft b a_diff x₀ a r' := by
  let R : ℝ := max (max r r') x₀
  have hx₀_mem : x₀ ∈ Ioc a R := ⟨hx₀, le_max_right _ _⟩
  have hs_cont : ContinuousOn (scaleDeriv b a_diff x₀) (Ioc a R) :=
    continuousOn_scaleDeriv_Ioc hb ha ha_pos hx₀_mem
  have hm_cont : ContinuousOn (speedDensity b a_diff x₀) (Ioc a R) :=
    continuousOn_speedDensity_Ioc hb ha ha_pos hx₀_mem
  have hm_pos : ∀ x ∈ Ioc a R, 0 < speedDensity b a_diff x₀ x :=
    fun x hx ↦ speedDensity_pos b x₀ (ha_pos x hx)
  rw [isSigmaFiniteAtLeft_iff, isSigmaFiniteAtLeft_iff]
  rcases le_total r r' with hle | hle
  · have hr'_sub : Ioc a r' ⊆ Ioc a R :=
      Ioc_subset_Ioc_right ((le_max_right r r').trans (le_max_left _ _))
    exact integrableOn_mul_integral_iff_of_le hr hle (hs_cont.mono hr'_sub)
      (fun x _ ↦ scaleDeriv_pos b a_diff x₀ x) (hm_cont.mono hr'_sub)
      (fun x hx ↦ hm_pos x (hr'_sub hx))
  · have hr_sub : Ioc a r ⊆ Ioc a R :=
      Ioc_subset_Ioc_right ((le_max_left r r').trans (le_max_left _ _))
    exact (integrableOn_mul_integral_iff_of_le hr' hle (hs_cont.mono hr_sub)
      (fun x _ ↦ scaleDeriv_pos b a_diff x₀ x) (hm_cont.mono hr_sub)
      (fun x hx ↦ hm_pos x (hr_sub hx))).symm

/-- Right-endpoint invariance of `ProbabilityTheory.IsNuFiniteAtLeft` for $r, r' \in (a, \infty)$
under local continuity and strict positivity of $a_{\mathrm{diff}}$. -/
theorem isNuFiniteAtLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsNuFiniteAtLeft b a_diff x₀ a r ↔ IsNuFiniteAtLeft b a_diff x₀ a r' := by
  let R : ℝ := max (max r r') x₀
  have hx₀_mem : x₀ ∈ Ioc a R := ⟨hx₀, le_max_right _ _⟩
  have hs_cont : ContinuousOn (scaleDeriv b a_diff x₀) (Ioc a R) :=
    continuousOn_scaleDeriv_Ioc hb ha ha_pos hx₀_mem
  have hm_cont : ContinuousOn (speedDensity b a_diff x₀) (Ioc a R) :=
    continuousOn_speedDensity_Ioc hb ha ha_pos hx₀_mem
  have hm_pos : ∀ x ∈ Ioc a R, 0 < speedDensity b a_diff x₀ x :=
    fun x hx ↦ speedDensity_pos b x₀ (ha_pos x hx)
  rw [isNuFiniteAtLeft_iff, isNuFiniteAtLeft_iff]
  rcases le_total r r' with hle | hle
  · have hr'_sub : Ioc a r' ⊆ Ioc a R :=
      Ioc_subset_Ioc_right ((le_max_right r r').trans (le_max_left _ _))
    exact integrableOn_mul_integral_iff_of_le hr hle (hm_cont.mono hr'_sub)
      (fun x hx ↦ hm_pos x (hr'_sub hx)) (hs_cont.mono hr'_sub)
      (fun x _ ↦ scaleDeriv_pos b a_diff x₀ x)
  · have hr_sub : Ioc a r ⊆ Ioc a R :=
      Ioc_subset_Ioc_right ((le_max_left r r').trans (le_max_left _ _))
    exact (integrableOn_mul_integral_iff_of_le hr' hle (hm_cont.mono hr_sub)
      (fun x hx ↦ hm_pos x (hr_sub hx)) (hs_cont.mono hr_sub)
      (fun x _ ↦ scaleDeriv_pos b a_diff x₀ x)).symm

/-- Right-endpoint invariance of `ProbabilityTheory.IsFellerRegularLeft`. -/
theorem isFellerRegularLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsFellerRegularLeft b a_diff x₀ a r ↔ IsFellerRegularLeft b a_diff x₀ a r' := by
  rw [isFellerRegularLeft_iff, isFellerRegularLeft_iff,
    isSigmaFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos,
    isNuFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos]

/-- Right-endpoint invariance of `ProbabilityTheory.IsFellerExitLeft`. -/
theorem isFellerExitLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsFellerExitLeft b a_diff x₀ a r ↔ IsFellerExitLeft b a_diff x₀ a r' := by
  rw [isFellerExitLeft_iff, isFellerExitLeft_iff,
    isSigmaFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos,
    isNuFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos]

/-- Right-endpoint invariance of `ProbabilityTheory.IsFellerEntranceLeft`. -/
theorem isFellerEntranceLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsFellerEntranceLeft b a_diff x₀ a r ↔ IsFellerEntranceLeft b a_diff x₀ a r' := by
  rw [isFellerEntranceLeft_iff, isFellerEntranceLeft_iff,
    isSigmaFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos,
    isNuFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos]

/-- Right-endpoint invariance of `ProbabilityTheory.IsFellerNaturalLeft`. -/
theorem isFellerNaturalLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsFellerNaturalLeft b a_diff x₀ a r ↔ IsFellerNaturalLeft b a_diff x₀ a r' := by
  rw [isFellerNaturalLeft_iff, isFellerNaturalLeft_iff,
    isSigmaFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos,
    isNuFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos]

/-- Right-endpoint invariance of `ProbabilityTheory.IsFellerAccessibleLeft`. -/
theorem isFellerAccessibleLeft_right_invariant {b a_diff : ℝ → ℝ} {a r r' x₀ : ℝ}
    (hr : a < r) (hr' : a < r') (hx₀ : a < x₀)
    (hb : ContinuousOn b (Ioc a (max (max r r') x₀)))
    (ha : ContinuousOn a_diff (Ioc a (max (max r r') x₀)))
    (ha_pos : ∀ x ∈ Ioc a (max (max r r') x₀), 0 < a_diff x) :
    IsFellerAccessibleLeft b a_diff x₀ a r ↔ IsFellerAccessibleLeft b a_diff x₀ a r' :=
  isSigmaFiniteAtLeft_right_invariant hr hr' hx₀ hb ha ha_pos

end FellerFourClasses

section FellerCIRClassification

/-- Closed-form scale derivative $s'(y) = y^{-c/a_0}$ on $(0, \infty)$ for the Feller/CIR/Bessel
diffusion $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a_0 Y_t}\,\mathrm{d}W_t$ ($a_0 > 0$) anchored at
$x_0 = 1$. -/
theorem scaleDeriv_fellerCIR {c a₀ y : ℝ} (ha₀ : 0 < a₀) (hy : 0 < y) :
    scaleDeriv (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1 y = y ^ (-c / a₀) := by
  rw [scaleDeriv_apply]
  have hcongr : EqOn (fun u ↦ 2 * c / (2 * a₀ * u)) (fun u ↦ (c / a₀) * u⁻¹) (uIcc 1 y) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (lt_min zero_lt_one hy) hu.1
    field_simp [ha₀.ne', hu_pos.ne']
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_inv_of_pos zero_lt_one hy, div_one, Real.rpow_def_of_pos hy]
  congr 1; ring

/-- Closed-form speed density $m(y) = y^{c/a_0 - 1} / a_0$ on $(0, \infty)$ for the Feller/CIR/
Bessel diffusion $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a_0 Y_t}\,\mathrm{d}W_t$ ($a_0 > 0$)
anchored at $x_0 = 1$. -/
theorem speedDensity_fellerCIR {c a₀ y : ℝ} (ha₀ : 0 < a₀) (hy : 0 < y) :
    speedDensity (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1 y = y ^ (c / a₀ - 1) / a₀ := by
  rw [speedDensity_apply, scaleDeriv_fellerCIR ha₀ hy]
  have hpow : y * y ^ (-c / a₀) = y ^ (1 - c / a₀) := by
    conv_lhs => arg 1; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy, sub_eq_add_neg, neg_div]
  have hneg : (y ^ (1 - c / a₀))⁻¹ = y ^ (c / a₀ - 1) := by
    rw [← Real.rpow_neg hy.le, neg_sub]
  rw [mul_assoc (2 * a₀) y _, hpow]
  rw [show 2 / (2 * a₀ * y ^ (1 - c / a₀)) = (y ^ (1 - c / a₀))⁻¹ / a₀ by field_simp [ha₀.ne'],
    hneg]

private lemma continuousOn_fellerCIR_vol {a₀ : ℝ} :
    ContinuousOn (fun u : ℝ ↦ 2 * a₀ * u) (Ioc 0 1) :=
  (continuous_const.mul continuous_id).continuousOn

private lemma pos_fellerCIR_vol {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∀ u ∈ Ioc (0 : ℝ) 1, 0 < 2 * a₀ * u :=
  fun _ hu ↦ mul_pos (mul_pos two_pos ha₀) hu.1

private lemma integrableOn_log_Ioo_zero_one : IntegrableOn Real.log (Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    intervalIntegral.intervalIntegrable_log'

private lemma integrableOn_rpow_Ioo_zero_one {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun y : ℝ ↦ y ^ s) (Ioo (0 : ℝ) 1) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hs

private lemma not_integrableOn_rpow_Ioo_zero_one {s : ℝ} (hs : s ≤ -1) :
    ¬ IntegrableOn (fun y : ℝ ↦ y ^ s) (Ioo (0 : ℝ) 1) := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  exact hs.not_gt

private lemma integrableOn_const_Ioo_zero_one (k : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ k) (Ioo (0 : ℝ) 1) :=
  integrableOn_const (hs := measure_Ioo_lt_top.ne)

/-- For the Feller/CIR/Bessel diffusion $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a_0 Y_t}\,
\mathrm{d}W_t$ with $a_0 > 0$ and $c \le 0$, the origin $y = 0$ is an **exit** boundary
(attainable in finite time and absorbing). -/
theorem isFellerExitLeft_fellerCIR_of_nonpos {c a₀ : ℝ} (hc : c ≤ 0) (ha₀ : 0 < a₀) :
    IsFellerExitLeft (fun _ ↦ c) (fun y ↦ 2 * a₀ * y) 1 0 1 := by
  rw [isFellerExitLeft_iff]
  refine ⟨?_, ?_⟩
  · rw [isSigmaFiniteAtLeft_iff]
    rcases hc.eq_or_lt with h_zero | hc_lt
    · subst h_zero
      have hcongr : EqOn (fun y ↦ scaleDeriv (fun _ ↦ (0 : ℝ)) (fun u ↦ 2 * a₀ * u) 1 y *
          ∫ z in y..1, speedDensity (fun _ ↦ 0) (fun u ↦ 2 * a₀ * u) 1 z)
          (fun y ↦ -a₀⁻¹ * Real.log y) (Ioo 0 1) := fun y hy ↦ by
        dsimp only
        have hI : (∫ z in y..1, speedDensity (fun _ ↦ 0) (fun u ↦ 2 * a₀ * u) 1 z) =
            -a₀⁻¹ * Real.log y := by
          have hz_eq : EqOn (speedDensity (fun _ ↦ 0) (fun u ↦ 2 * a₀ * u) 1)
              (fun z ↦ a₀⁻¹ * z⁻¹) (uIcc y 1) := fun z hz ↦ by
            dsimp only
            rw [uIcc_of_le hy.2.le] at hz
            rw [speedDensity_fellerCIR ha₀ (hy.1.trans_le hz.1), zero_div, zero_sub,
              Real.rpow_neg_one, div_eq_inv_mul, mul_comm]
          rw [intervalIntegral.integral_congr hz_eq, intervalIntegral.integral_const_mul,
            integral_inv_of_pos hy.1 zero_lt_one, one_div, Real.log_inv]
          ring
        rw [scaleDeriv_fellerCIR ha₀ hy.1, neg_zero, zero_div, Real.rpow_zero, one_mul, hI]
      exact (integrableOn_congr_fun hcongr measurableSet_Ioo).mpr
        (integrableOn_log_Ioo_zero_one.const_mul _)
    · let θ : ℝ := c / a₀
      have hθ_neg : θ < 0 := div_neg_of_neg_of_pos hc_lt ha₀
      have hcongr : EqOn (fun y ↦ scaleDeriv (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1 y *
          ∫ z in y..1, speedDensity (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1 z)
          (fun y ↦ c⁻¹ * y ^ (-θ) - c⁻¹) (Ioo 0 1) := fun y hy ↦ by
        dsimp only
        have hz_eq : EqOn (speedDensity (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1)
            (fun z ↦ a₀⁻¹ * z ^ (θ - 1)) (uIcc y 1) := fun z hz ↦ by
          dsimp only
          rw [uIcc_of_le hy.2.le] at hz
          rw [speedDensity_fellerCIR ha₀ (hy.1.trans_le hz.1), div_eq_inv_mul, mul_comm]
        have hrpow : (∫ z in y..1, z ^ (θ - 1)) = (1 - y ^ θ) / θ := by
          rw [integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt hy.1 zero_lt_one⟩)]
          simp [sub_add_cancel]
        rw [intervalIntegral.integral_congr hz_eq, intervalIntegral.integral_const_mul, hrpow,
          scaleDeriv_fellerCIR ha₀ hy.1, neg_div]
        have hy_prod : y ^ (-θ) * y ^ θ = 1 := by
          rw [← Real.rpow_add hy.1, neg_add_cancel, Real.rpow_zero]
        have haθ : a₀ * θ = c := mul_div_cancel₀ c ha₀.ne'
        calc
          y ^ (-θ) * (a₀⁻¹ * ((1 - y ^ θ) / θ)) = (y ^ (-θ) - y ^ (-θ) * y ^ θ) / (a₀ * θ) := by
            ring
          _ = (y ^ (-θ) - 1) / c := by rw [hy_prod, haθ]
          _ = c⁻¹ * y ^ (-θ) - c⁻¹ := by ring
      have hint : IntegrableOn (fun y : ℝ ↦ c⁻¹ * y ^ (-θ) - c⁻¹) (Ioo 0 1) :=
        ((integrableOn_rpow_Ioo_zero_one (by linarith)).const_mul c⁻¹).sub
          (integrableOn_const_Ioo_zero_one c⁻¹)
      exact (integrableOn_congr_fun hcongr measurableSet_Ioo).mpr hint
  · refine not_isNuFiniteAtLeft_of_not_isSpeedIntegrableAtLeft_of_coeff continuousOn_const
      continuousOn_fellerCIR_vol (pos_fellerCIR_vol ha₀) ⟨zero_lt_one, le_rfl⟩ ?_
    rw [isSpeedIntegrableAtLeft_iff]
    intro hm_int
    have hcongr : EqOn (fun y ↦ a₀ * speedDensity (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1 y)
        (fun y ↦ y ^ (c / a₀ - 1)) (Ioo 0 1) := fun y hy ↦ by
      dsimp only
      rw [speedDensity_fellerCIR ha₀ hy.1]; field_simp [ha₀.ne']
    have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (c / a₀ - 1)) (Ioo 0 1) :=
      (integrableOn_congr_fun hcongr measurableSet_Ioo).mp (hm_int.const_mul a₀)
    have hle : c / a₀ - 1 ≤ -1 := by
      have : c / a₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc ha₀.le
      linarith
    exact not_integrableOn_rpow_Ioo_zero_one hle hrpow

/-- For the Feller/CIR/Bessel diffusion $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a_0 Y_t}\,
\mathrm{d}W_t$ with $0 < c < a_0$, the origin $y = 0$ is a **regular** boundary
(attainable in finite time, admitting both absorbing and reflecting boundary conditions). -/
theorem isFellerRegularLeft_fellerCIR_of_pos_lt {c a₀ : ℝ} (hc : 0 < c) (hca : c < a₀) :
    IsFellerRegularLeft (fun _ ↦ c) (fun y ↦ 2 * a₀ * y) 1 0 1 := by
  have ha₀ : 0 < a₀ := hc.trans hca
  refine isFellerRegularLeft_of_scale_and_speed_integrable ?_ ?_
  · rw [isScaleIntegrableAtLeft_iff]
    have hcongr : EqOn (scaleDeriv (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1)
        (fun y ↦ y ^ (-c / a₀)) (Ioo 0 1) := fun y hy ↦ scaleDeriv_fellerCIR ha₀ hy.1
    have hgt : -1 < -c / a₀ := by
      have h1 : c / a₀ < 1 := (div_lt_one ha₀).mpr hca
      linarith [show -c / a₀ = -(c / a₀) by ring]
    exact (integrableOn_congr_fun hcongr measurableSet_Ioo).mpr
      (integrableOn_rpow_Ioo_zero_one hgt)
  · rw [isSpeedIntegrableAtLeft_iff]
    have hcongr : EqOn (speedDensity (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1)
        (fun y ↦ a₀⁻¹ * y ^ (c / a₀ - 1)) (Ioo 0 1) := fun y hy ↦ by
      dsimp only
      rw [speedDensity_fellerCIR ha₀ hy.1, div_eq_inv_mul, mul_comm]
    have hgt : -1 < c / a₀ - 1 := by linarith [div_pos hc ha₀]
    exact (integrableOn_congr_fun hcongr measurableSet_Ioo).mpr
      ((integrableOn_rpow_Ioo_zero_one hgt).const_mul a₀⁻¹)

/-- For the Feller/CIR/Bessel diffusion $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a_0 Y_t}\,
\mathrm{d}W_t$ with $a_0 > 0$ and $c \ge a_0$ (the Feller non-attainability condition), the
origin $y = 0$ is an **entrance** boundary (unattainable from the interior). -/
theorem isFellerEntranceLeft_fellerCIR_of_le {c a₀ : ℝ} (ha₀ : 0 < a₀) (hac : a₀ ≤ c) :
    IsFellerEntranceLeft (fun _ ↦ c) (fun y ↦ 2 * a₀ * y) 1 0 1 := by
  rw [isFellerEntranceLeft_iff]
  refine ⟨?_, ?_⟩
  · refine not_isSigmaFiniteAtLeft_of_not_isScaleIntegrableAtLeft_of_coeff continuousOn_const
      continuousOn_fellerCIR_vol (pos_fellerCIR_vol ha₀) ⟨zero_lt_one, le_rfl⟩ ?_
    rw [isScaleIntegrableAtLeft_iff]
    intro hs_int
    have hcongr : EqOn (scaleDeriv (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1)
        (fun y ↦ y ^ (-c / a₀)) (Ioo 0 1) := fun y hy ↦ scaleDeriv_fellerCIR ha₀ hy.1
    have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (-c / a₀)) (Ioo 0 1) :=
      (integrableOn_congr_fun hcongr measurableSet_Ioo).mp hs_int
    have hle : -c / a₀ ≤ -1 := by
      have h1 : 1 ≤ c / a₀ := (one_le_div ha₀).mpr hac
      linarith [show -c / a₀ = -(c / a₀) by ring]
    exact not_integrableOn_rpow_Ioo_zero_one hle hrpow
  · rw [isNuFiniteAtLeft_iff]
    rcases hac.eq_or_lt with h_eq | ha_lt
    · subst h_eq
      have hcongr : EqOn (fun y ↦ speedDensity (fun _ ↦ a₀) (fun u ↦ 2 * a₀ * u) 1 y *
          ∫ z in y..1, scaleDeriv (fun _ ↦ a₀) (fun u ↦ 2 * a₀ * u) 1 z)
          (fun y ↦ -a₀⁻¹ * Real.log y) (Ioo 0 1) := fun y hy ↦ by
        dsimp only
        have hI : (∫ z in y..1, scaleDeriv (fun _ ↦ a₀) (fun u ↦ 2 * a₀ * u) 1 z) =
            -Real.log y := by
          have hz_eq : EqOn (scaleDeriv (fun _ ↦ a₀) (fun u ↦ 2 * a₀ * u) 1)
              (fun z ↦ z⁻¹) (uIcc y 1) := fun z hz ↦ by
            dsimp only
            rw [uIcc_of_le hy.2.le] at hz
            rw [scaleDeriv_fellerCIR ha₀ (hy.1.trans_le hz.1), neg_div, div_self ha₀.ne',
              Real.rpow_neg_one]
          rw [intervalIntegral.integral_congr hz_eq,
            integral_inv_of_pos hy.1 zero_lt_one, one_div, Real.log_inv]
        rw [speedDensity_fellerCIR ha₀ hy.1, div_self ha₀.ne', sub_self, Real.rpow_zero, hI]
        ring
      exact (integrableOn_congr_fun hcongr measurableSet_Ioo).mpr
        (integrableOn_log_Ioo_zero_one.const_mul _)
    · let θ : ℝ := c / a₀
      have hθ_gt : 1 < θ := (one_lt_div ha₀).mpr ha_lt
      have hcongr : EqOn (fun y ↦ speedDensity (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1 y *
          ∫ z in y..1, scaleDeriv (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1 z)
          (fun y ↦ (a₀ * (1 - θ))⁻¹ * y ^ (θ - 1) - (a₀ * (1 - θ))⁻¹) (Ioo 0 1) :=
        fun y hy ↦ by
          dsimp only
          have hz_eq : EqOn (scaleDeriv (fun _ ↦ c) (fun u ↦ 2 * a₀ * u) 1)
              (fun z ↦ z ^ (-θ)) (uIcc y 1) := fun z hz ↦ by
            dsimp only
            rw [uIcc_of_le hy.2.le] at hz
            rw [scaleDeriv_fellerCIR ha₀ (hy.1.trans_le hz.1), neg_div]
          have hrpow : (∫ z in y..1, z ^ (-θ)) = (1 - y ^ (1 - θ)) / (1 - θ) := by
            rw [integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt hy.1 zero_lt_one⟩)]
            rw [show -θ + 1 = 1 - θ by ring, Real.one_rpow]
          rw [intervalIntegral.integral_congr hz_eq, hrpow, speedDensity_fellerCIR ha₀ hy.1]
          have hy_prod : y ^ (θ - 1) * y ^ (1 - θ) = 1 := by
            rw [← Real.rpow_add hy.1, show θ - 1 + (1 - θ) = 0 by ring, Real.rpow_zero]
          calc
            (y ^ (θ - 1) / a₀) * ((1 - y ^ (1 - θ)) / (1 - θ)) =
                (y ^ (θ - 1) - y ^ (θ - 1) * y ^ (1 - θ)) / (a₀ * (1 - θ)) := by
              rw [div_mul_div_comm]; ring
            _ = (y ^ (θ - 1) - 1) / (a₀ * (1 - θ)) := by rw [hy_prod]
            _ = (a₀ * (1 - θ))⁻¹ * y ^ (θ - 1) - (a₀ * (1 - θ))⁻¹ := by
              rw [sub_div, div_eq_inv_mul, one_div]
      have hint : IntegrableOn
          (fun y : ℝ ↦ (a₀ * (1 - θ))⁻¹ * y ^ (θ - 1) - (a₀ * (1 - θ))⁻¹) (Ioo 0 1) :=
        ((integrableOn_rpow_Ioo_zero_one (by linarith)).const_mul _).sub
          (integrableOn_const_Ioo_zero_one _)
      exact (integrableOn_congr_fun hcongr measurableSet_Ioo).mpr hint

/-- Feller non-attainability threshold for the Feller/CIR/Bessel diffusion
$\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a_0 Y_t}\,\mathrm{d}W_t$ ($a_0 > 0$): the boundary $y = 0$
is accessible if and only if $c < a_0$. -/
theorem isFellerAccessibleLeft_fellerCIR_iff {c a₀ : ℝ} (ha₀ : 0 < a₀) :
    IsFellerAccessibleLeft (fun _ ↦ c) (fun y ↦ 2 * a₀ * y) 1 0 1 ↔ c < a₀ := by
  constructor
  · intro hacc
    by_contra! hac
    exact (isFellerEntranceLeft_fellerCIR_of_le ha₀ hac).1 hacc
  · intro hca
    rcases le_or_gt c 0 with hc | hc
    · exact (isFellerExitLeft_fellerCIR_of_nonpos hc ha₀).1
    · exact (isFellerRegularLeft_fellerCIR_of_pos_lt hc hca).1

/-- Geometric Brownian natural-boundary witness: for $b \equiv 0$ and $a_{\mathrm{diff}}(y) =
2 y^2$, the left endpoint $y = 0$ is a Feller **natural** boundary on $(0, 1)$. -/
theorem isFellerNaturalLeft_zero_drift_sq_vol :
    IsFellerNaturalLeft 0 (fun y ↦ 2 * y ^ 2) 1 0 1 := by
  have ha_cont : ContinuousOn (fun y : ℝ ↦ 2 * y ^ 2) (Ioc 0 1) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  have ha_pos : ∀ y ∈ Ioc (0 : ℝ) 1, 0 < 2 * y ^ 2 :=
    fun _ hy ↦ mul_pos two_pos (sq_pos_of_pos hy.1)
  have hm_eq : ∀ {y : ℝ}, 0 < y → speedDensity 0 (fun u ↦ 2 * u ^ 2) 1 y = y ^ (-2 : ℝ) :=
    fun {y} hy ↦ by
      rw [speedDensity_apply, scaleDeriv_zero_drift, mul_one,
        show (2 : ℝ) / (2 * y ^ 2) = (y ^ (2 : ℕ))⁻¹ by field_simp,
        Real.rpow_neg hy.le, ← Real.rpow_natCast y 2, Nat.cast_ofNat]
  rw [isFellerNaturalLeft_iff]
  refine ⟨?_, ?_⟩
  · rw [isSigmaFiniteAtLeft_iff]
    intro hsig
    have hcongr : EqOn (fun y ↦ scaleDeriv 0 (fun u ↦ 2 * u ^ 2) 1 y *
        ∫ z in y..1, speedDensity 0 (fun u ↦ 2 * u ^ 2) 1 z)
        (fun y ↦ y ^ (-1 : ℝ) - 1) (Ioo 0 1) := fun y hy ↦ by
      dsimp only
      have hz_eq : EqOn (speedDensity 0 (fun u ↦ 2 * u ^ 2) 1)
          (fun z ↦ z ^ (-2 : ℝ)) (uIcc y 1) := fun z hz ↦ by
        dsimp only
        rw [uIcc_of_le hy.2.le] at hz
        exact hm_eq (hy.1.trans_le hz.1)
      have hrpow : (∫ z in y..1, z ^ (-2 : ℝ)) = y ^ (-1 : ℝ) - 1 := by
        rw [integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hy.1 zero_lt_one⟩)]
        norm_num; ring
      rw [scaleDeriv_zero_drift, one_mul, intervalIntegral.integral_congr hz_eq, hrpow]
    have hdiff : IntegrableOn (fun y : ℝ ↦ y ^ (-1 : ℝ) - 1) (Ioo 0 1) :=
      (integrableOn_congr_fun hcongr measurableSet_Ioo).mp hsig
    have hinv : IntegrableOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Ioo 0 1) :=
      (hdiff.add (integrableOn_const_Ioo_zero_one 1)).congr_fun
        (fun _ _ ↦ sub_add_cancel _ _) measurableSet_Ioo
    exact not_integrableOn_rpow_Ioo_zero_one le_rfl hinv
  · refine not_isNuFiniteAtLeft_of_not_isSpeedIntegrableAtLeft_of_coeff continuousOn_const
      ha_cont ha_pos ⟨zero_lt_one, le_rfl⟩ ?_
    rw [isSpeedIntegrableAtLeft_iff]
    intro hm_int
    have hcongr : EqOn (speedDensity 0 (fun u ↦ 2 * u ^ 2) 1) (fun y ↦ y ^ (-2 : ℝ)) (Ioo 0 1) :=
      fun _ hy ↦ hm_eq hy.1
    exact not_integrableOn_rpow_Ioo_zero_one (by norm_num)
      ((integrableOn_congr_fun hcongr measurableSet_Ioo).mp hm_int)

end FellerCIRClassification

end ProbabilityTheory

end
