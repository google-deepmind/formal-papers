module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Pathwise Additive-Noise Flows and Quantitative Gronwall Stability

This module constructs and analyzes the deterministic pathwise integral flow
`Φ(t) = x + ∫₀ᵗ φ₁(Φ(s)) ds + (w(t) - w(0))` driven by a continuous additive forcing path
`w : ℝ → E` and a globally Lipschitz drift `φ₁ : E → E` on a complete real normed space `E`:

1. **Additive-noise integral equations (`ProbabilityTheory.SolvesAdditiveIntegralEqOn`)**: defines
   continuous-path solutions on `[0, T]` and proves quantitative Gronwall stability in initial
   state, drift perturbation, and driving path, pathwise uniqueness, linear growth bounds, and
   nontrivial positive/negative witnesses.
2. **Global pathwise flow (`ProbabilityTheory.pathwiseFlow`)**: constructed by solving the clamped
   integral equation on each horizon `[-N, N]` (`N = ⌈|t|⌉₊ + 1`) via a weighted Banach
   contraction on `ℝ →ᵇ E` with weight `cosh (2 k t)`, patched canonically across horizons by
   uniqueness (and defaulting cleanly to `x + (w t - w 0)` when `(φ₁, w)` fails global
   Lipschitzness or continuity). Establishes the global integral identity on `ℝ`, initial
   condition, sample-path continuity, Gronwall stability, two-sided spatial Lipschitzness, linear
   growth bounds, joint continuity in `(x, t)`, and the additive-shift cocycle identity.

## Main declarations

* `ProbabilityTheory.SolvesAdditiveIntegralEqOn`,
  `ProbabilityTheory.solvesAdditiveIntegralEqOn_def`,
  `ProbabilityTheory.solvesAdditiveIntegralEqOn_iff`,
  `ProbabilityTheory.SolvesAdditiveIntegralEqOn.apply_zero`,
  `ProbabilityTheory.exists_solvesAdditiveIntegralEqOn_and_not`: pathwise additive-noise integral
  equation predicate, API, and non-vacuity witnesses.
* `ProbabilityTheory.norm_sub_le_of_solvesAdditiveIntegralEqOn`,
  `ProbabilityTheory.eqOn_of_solvesAdditiveIntegralEqOn`,
  `ProbabilityTheory.norm_le_of_solvesAdditiveIntegralEqOn`: quantitative pathwise Gronwall
  stability, uniqueness, and linear growth bounds.
* `ProbabilityTheory.pathwiseFlow`, `ProbabilityTheory.pathwiseFlow_def`,
  `ProbabilityTheory.pathwiseFlow_of_not`, `ProbabilityTheory.pathwiseFlow_zero`,
  `ProbabilityTheory.continuous_pathwiseFlow`, `ProbabilityTheory.pathwiseFlow_eq_integral`,
  `ProbabilityTheory.solvesAdditiveIntegralEqOn_pathwiseFlow`,
  `ProbabilityTheory.eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn`,
  `ProbabilityTheory.norm_pathwiseFlow_sub_le`,
  `ProbabilityTheory.norm_pathwiseFlow_sub_pathwiseFlow_le`,
  `ProbabilityTheory.norm_pathwiseFlow_le`,
  `ProbabilityTheory.continuous_uncurry_pathwiseFlow`,
  `ProbabilityTheory.pathwiseFlow_add`: global pathwise flow and its stability and cocycle laws.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace ProbabilityTheory

/-! ### Section 1: Pathwise additive-noise integral equations and Gronwall stability -/

section IntegralEqAndGronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory `γ : ℝ → E` solves the pathwise additive-noise integral equation driven by `w`
with drift `φ₁` and initial state `x` on `[0, T]` if `γ` is continuous on `[0, T]` and satisfies
`γ t = x + (∫ s in 0..t, φ₁ (γ s)) + (w t - w 0)` for every `t ∈ [0, T]`. -/
def SolvesAdditiveIntegralEqOn (T : ℝ) (φ₁ : E → E) (w : ℝ → E) (x : E) (γ : ℝ → E) : Prop :=
  ContinuousOn γ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, γ t = x + (∫ s in (0 : ℝ)..t, φ₁ (γ s)) + (w t - w 0)

/-- Definitional unfolding of `ProbabilityTheory.SolvesAdditiveIntegralEqOn`. -/
theorem solvesAdditiveIntegralEqOn_def (T : ℝ) (φ₁ : E → E) (w : ℝ → E) (x : E) (γ : ℝ → E) :
    SolvesAdditiveIntegralEqOn T φ₁ w x γ =
      (ContinuousOn γ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, γ t = x + (∫ s in (0 : ℝ)..t, φ₁ (γ s)) + (w t - w 0)) := by
  rw [SolvesAdditiveIntegralEqOn]

/-- Characterization of `ProbabilityTheory.SolvesAdditiveIntegralEqOn`. -/
@[simp, grind =]
theorem solvesAdditiveIntegralEqOn_iff {T : ℝ} {φ₁ : E → E} {w : ℝ → E} {x : E} {γ : ℝ → E} :
    SolvesAdditiveIntegralEqOn T φ₁ w x γ ↔
      ContinuousOn γ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, γ t = x + (∫ s in (0 : ℝ)..t, φ₁ (γ s)) + (w t - w 0) := by
  rw [solvesAdditiveIntegralEqOn_def]

/-- At `t = 0` (`0 ≤ T`), any solution of `SolvesAdditiveIntegralEqOn T φ₁ w x γ` satisfies
`γ 0 = x`. -/
theorem SolvesAdditiveIntegralEqOn.apply_zero {T : ℝ} (hT : 0 ≤ T) {φ₁ : E → E} {w : ℝ → E}
    {x : E} {γ : ℝ → E} (hγ : SolvesAdditiveIntegralEqOn T φ₁ w x γ) :
    γ 0 = x := by
  simpa using hγ.2 0 ⟨le_rfl, hT⟩

/-- Quantitative pathwise Gronwall stability for two solutions of additive-noise integral equations
with possibly different initial states, drifts, and driving paths: if `φ₁` is `L`-Lipschitz
(`0 ≤ L`), `‖φ₁ y - ψ₁ y‖ ≤ δ_φ` on `E` (`0 ≤ δ_φ`), and `‖(w₁ t - w₁ 0) - (w₂ t - w₂ 0)‖ ≤ δ_w`
on `[0, T]` (`0 ≤ δ_w`), then for every `t ∈ [0, T]`,
`‖γ₁ t - γ₂ t‖ ≤ (‖x₁ - x₂‖ + δ_φ * T + δ_w) * exp (L * t)`. -/
theorem norm_sub_le_of_solvesAdditiveIntegralEqOn {T L δ_φ δ_w : ℝ} (hL : 0 ≤ L)
    (hδφ : 0 ≤ δ_φ)
    {φ₁ ψ₁ : E → E} (hφ₁ : Continuous φ₁) (hψ₁ : Continuous ψ₁)
    (hlip : ∀ y z, ‖φ₁ y - φ₁ z‖ ≤ L * ‖y - z‖)
    (hpert : ∀ y, ‖φ₁ y - ψ₁ y‖ ≤ δ_φ)
    {w₁ w₂ : ℝ → E}
    (hw : ∀ t ∈ Icc 0 T, ‖(w₁ t - w₁ 0) - (w₂ t - w₂ 0)‖ ≤ δ_w)
    {x₁ x₂ : E} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : SolvesAdditiveIntegralEqOn T φ₁ w₁ x₁ γ₁)
    (hγ₂ : SolvesAdditiveIntegralEqOn T ψ₁ w₂ x₂ γ₂) :
    ∀ t ∈ Icc 0 T, ‖γ₁ t - γ₂ t‖ ≤ (‖x₁ - x₂‖ + δ_φ * T + δ_w) * Real.exp (L * t) := by
  intro t₀ ht₀
  have hcont_diff : ContinuousOn (fun s ↦ ‖γ₁ s - γ₂ s‖) (Icc 0 T) :=
    (hγ₁.1.sub hγ₂.1).norm
  have hle : ∀ t ∈ Icc 0 T,
      ‖γ₁ t - γ₂ t‖ ≤ (‖x₁ - x₂‖ + δ_φ * T + δ_w) + L * ∫ s in (0 : ℝ)..t, ‖γ₁ s - γ₂ s‖ := by
    intro t ht
    have hsubI : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hi₁ : IntervalIntegrable (fun s ↦ φ₁ (γ₁ s)) volume 0 t :=
      (hφ₁.comp_continuousOn (hγ₁.1.mono hsubI)).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun s ↦ ψ₁ (γ₂ s)) volume 0 t :=
      (hψ₁.comp_continuousOn (hγ₂.1.mono hsubI)).intervalIntegrable
    have hinorm : IntervalIntegrable (fun s ↦ L * ‖γ₁ s - γ₂ s‖ + δ_φ) volume 0 t :=
      (((hcont_diff.mono hsubI).const_mul L).add continuousOn_const).intervalIntegrable
    have hidiff : γ₁ t - γ₂ t =
        (x₁ - x₂) + ((∫ s in (0 : ℝ)..t, φ₁ (γ₁ s)) - ∫ s in (0 : ℝ)..t, ψ₁ (γ₂ s)) +
          ((w₁ t - w₁ 0) - (w₂ t - w₂ 0)) := by
      rw [hγ₁.2 t ht, hγ₂.2 t ht]
      abel
    rw [hidiff, ← intervalIntegral.integral_sub hi₁ hi₂]
    have hint_le : ‖∫ s in (0 : ℝ)..t, (φ₁ (γ₁ s) - ψ₁ (γ₂ s))‖ ≤
        L * (∫ s in (0 : ℝ)..t, ‖γ₁ s - γ₂ s‖) + δ_φ * t := by
      calc ‖∫ s in (0 : ℝ)..t, (φ₁ (γ₁ s) - ψ₁ (γ₂ s))‖
          ≤ ∫ s in (0 : ℝ)..t, (L * ‖γ₁ s - γ₂ s‖ + δ_φ) := by
            refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun s _ ↦ ?_)
              hinorm
            calc ‖φ₁ (γ₁ s) - ψ₁ (γ₂ s)‖
                = ‖(φ₁ (γ₁ s) - φ₁ (γ₂ s)) + (φ₁ (γ₂ s) - ψ₁ (γ₂ s))‖ := by congr 1; abel
              _ ≤ ‖φ₁ (γ₁ s) - φ₁ (γ₂ s)‖ + ‖φ₁ (γ₂ s) - ψ₁ (γ₂ s)‖ := norm_add_le _ _
              _ ≤ L * ‖γ₁ s - γ₂ s‖ + δ_φ := add_le_add (hlip _ _) (hpert _)
        _ = L * (∫ s in (0 : ℝ)..t, ‖γ₁ s - γ₂ s‖) + δ_φ * t := by
            have hn : IntervalIntegrable (fun s ↦ ‖γ₁ s - γ₂ s‖) volume 0 t :=
              (hcont_diff.mono hsubI).intervalIntegrable
            rw [intervalIntegral.integral_add (hn.const_mul L) intervalIntegrable_const,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
            ring
    have htri : ‖(x₁ - x₂) + (∫ s in (0 : ℝ)..t, (φ₁ (γ₁ s) - ψ₁ (γ₂ s))) +
        ((w₁ t - w₁ 0) - (w₂ t - w₂ 0))‖ ≤
        ‖x₁ - x₂‖ + ‖∫ s in (0 : ℝ)..t, (φ₁ (γ₁ s) - ψ₁ (γ₂ s))‖ +
          ‖(w₁ t - w₁ 0) - (w₂ t - w₂ 0)‖ :=
      norm_add₃_le
    have hdt : δ_φ * t ≤ δ_φ * T := mul_le_mul_of_nonneg_left ht.2 hδφ
    linarith [hw t ht]
  refine (TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := T)
    (c := ‖x₁ - x₂‖ + δ_φ * T + δ_w) (K := L) hcont_diff.integrableOn_Icc hL
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hle)) ht₀ (hle t₀ ht₀)).trans_eq
    (by simp)

/-- Pathwise uniqueness on `[0, T]` for continuous solutions of `SolvesAdditiveIntegralEqOn` under
a global Lipschitz condition on `φ₁`. -/
theorem eqOn_of_solvesAdditiveIntegralEqOn {T L : ℝ} (hL : 0 ≤ L)
    {φ₁ : E → E} (hφ₁ : Continuous φ₁) (hlip : ∀ y z, ‖φ₁ y - φ₁ z‖ ≤ L * ‖y - z‖)
    {w : ℝ → E} {x : E} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : SolvesAdditiveIntegralEqOn T φ₁ w x γ₁)
    (hγ₂ : SolvesAdditiveIntegralEqOn T φ₁ w x γ₂) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  intro t ht
  have h0 := norm_sub_le_of_solvesAdditiveIntegralEqOn (δ_w := 0) hL le_rfl hφ₁ hφ₁ hlip
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) hγ₁ hγ₂ t ht
  simp only [sub_self, norm_zero, zero_mul, add_zero] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Non-vacuity positive and negative witnesses for `SolvesAdditiveIntegralEqOn` on a nontrivial
normed space. -/
theorem exists_solvesAdditiveIntegralEqOn_and_not [Nontrivial E] :
    ∃ (T : ℝ) (φ₁ : E → E) (w : ℝ → E) (x : E) (γ₁ γ₂ : ℝ → E),
      0 < T ∧ SolvesAdditiveIntegralEqOn T φ₁ w x γ₁ ∧
        ¬ SolvesAdditiveIntegralEqOn T φ₁ w x γ₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, 0, fun _ ↦ 0, fun _ ↦ v, zero_lt_one,
    ⟨continuousOn_const, fun t _ ↦ by simp⟩, fun h ↦ hv ?_⟩
  simpa using h.apply_zero zero_le_one

end IntegralEqAndGronwall

/-! ### Section 2: Construction of `pathwiseFlow` via clamped weighted Banach contraction -/

section ClampHelpers

private def clampPath {E : Type*} [NormedAddCommGroup E] (R : ℝ) (hR : 0 ≤ R) (w : ℝ → E)
    (t : ℝ) : E :=
  w (projIcc (-R) R (by linarith) t) - w 0

private lemma continuous_clampPath {E : Type*} [NormedAddCommGroup E] (R : ℝ) (hR : 0 ≤ R)
    {w : ℝ → E} (hw : Continuous w) :
    Continuous (clampPath R hR w) :=
  (hw.comp (continuous_subtypeVal.comp continuous_projIcc)).sub continuous_const

private lemma clampPath_zero {E : Type*} [NormedAddCommGroup E] (R : ℝ) (hR : 0 ≤ R) (w : ℝ → E) :
    clampPath R hR w 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
  simp [clampPath, projIcc_of_mem (by linarith) h0]

private lemma clampPath_eq_of_mem {E : Type*} [NormedAddCommGroup E] (R : ℝ) (hR : 0 ≤ R)
    (w : ℝ → E) {t : ℝ} (ht : t ∈ Icc (-R) R) : clampPath R hR w t = w t - w 0 := by
  simp [clampPath, projIcc_of_mem (by linarith) ht]

private lemma exists_bound_clampPath {E : Type*} [NormedAddCommGroup E] (R : ℝ) (hR : 0 ≤ R)
    {w : ℝ → E} (hw : Continuous w) :
    ∃ M ≥ 0, ∀ t, ‖clampPath R hR w t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (hw.sub continuous_const).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ (hM _ ?_).trans (le_max_left _ _)⟩
  exact (projIcc (-R) R (by linarith) t).property

end ClampHelpers

section PicardCurveHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def boundedForcingCurve (k : ℝ) (x : E) (z : ℝ →ᵇ E) (u : ℝ →ᵇ E) (t : ℝ) : E :=
  x + z t + Real.cosh (2 * k * t) • u t

private lemma continuous_boundedForcingCurve (k : ℝ) (x : E) (z u : ℝ →ᵇ E) :
    Continuous (boundedForcingCurve k x z u) := by
  have hz : Continuous (⇑z) := z.continuous
  have hu : Continuous (⇑u) := u.continuous
  unfold boundedForcingCurve
  fun_prop

private lemma norm_boundedForcingCurve_sub_le (k : ℝ) (x : E) (z u : ℝ →ᵇ E) (t : ℝ) :
    ‖boundedForcingCurve k x z u t - x‖ ≤ ‖z‖ + Real.cosh (2 * k * t) * ‖u‖ := by
  have h1 : boundedForcingCurve k x z u t - x = z t + Real.cosh (2 * k * t) • u t := by
    simp [boundedForcingCurve]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (z.norm_coe_le_norm t) ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.cosh_pos _).le]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (Real.cosh_pos _).le

private lemma boundedForcingCurve_sub (k : ℝ) (x : E) (z u₁ u₂ : ℝ →ᵇ E) (t : ℝ) :
    boundedForcingCurve k x z u₁ t - boundedForcingCurve k x z u₂ t =
      Real.cosh (2 * k * t) • (u₁ t - u₂ t) := by
  simp [boundedForcingCurve, smul_sub]

private def boundedPicardMap (v : E → E) (k : ℝ) (x : E) (z u : ℝ →ᵇ E) (t : ℝ) : E :=
  (Real.cosh (2 * k * t))⁻¹ • ∫ s in (0 : ℝ)..t, v (boundedForcingCurve k x z u s)

private lemma continuous_boundedPicardMap {v : E → E} (hvc : Continuous v) (k : ℝ) (x : E)
    (z u : ℝ →ᵇ E) : Continuous (boundedPicardMap v k x z u) := by
  have hcomp : Continuous fun s ↦ v (boundedForcingCurve k x z u s) :=
    hvc.comp (continuous_boundedForcingCurve k x z u)
  have hint : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, v (boundedForcingCurve k x z u s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcomp.intervalIntegrable a b) 0
  have hinv : Continuous fun t : ℝ ↦ (Real.cosh (2 * k * t))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun _ ↦ (Real.cosh_pos _).ne'
  exact hinv.smul hint

private lemma norm_boundedPicardMap_le {v : E → E} {k : ℝ} (hk : 0 < k)
    (hv : ∀ y₁ y₂, ‖v y₁ - v y₂‖ ≤ k * ‖y₁ - y₂‖) (x : E) (z u : ℝ →ᵇ E) (t : ℝ) :
    ‖boundedPicardMap v k x z u t‖ ≤ (‖v x‖ + k * ‖z‖ + k * ‖u‖) / (2 * k) := by
  have hCnn : (0 : ℝ) ≤ ‖v x‖ + k * ‖z‖ + k * ‖u‖ := by positivity
  have hbound : ∀ s : ℝ,
      ‖v (boundedForcingCurve k x z u s)‖ ≤
        (‖v x‖ + k * ‖z‖ + k * ‖u‖) * Real.cosh (2 * k * s) := by
    intro s
    have h1 : ‖v (boundedForcingCurve k x z u s) - v x‖ ≤
        k * (‖z‖ + Real.cosh (2 * k * s) * ‖u‖) :=
      (hv _ _).trans (mul_le_mul_of_nonneg_left (norm_boundedForcingCurve_sub_le k x z u s) hk.le)
    have h2 := norm_sub_norm_le (v (boundedForcingCurve k x z u s)) (v x)
    have h3 : (1 : ℝ) ≤ Real.cosh (2 * k * s) := Real.one_le_cosh _
    have h4 : 0 ≤ (‖v x‖ + k * ‖z‖) * (Real.cosh (2 * k * s) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h3)
    linarith
  have hstep : ‖∫ s in (0 : ℝ)..t, v (boundedForcingCurve k x z u s)‖ ≤
      (‖v x‖ + k * ‖z‖ + k * ‖u‖) * Real.cosh (2 * k * t) / (2 * k) :=
    (TauCeti.norm_intervalIntegral_le_cosh (by positivity) hCnn t (.of_forall hbound)).trans_eq
      (by rw [abs_of_pos (by positivity)])
  have hcosh : (0 : ℝ) < Real.cosh (2 * k * t) := Real.cosh_pos _
  rw [boundedPicardMap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcosh),
    inv_mul_le_iff₀ hcosh]
  exact hstep.trans_eq (by field_simp)

private def boundedPicardOp {v : E → E} (hvc : Continuous v) {k : ℝ} (hk : 0 < k)
    (hv : ∀ y₁ y₂, ‖v y₁ - v y₂‖ ≤ k * ‖y₁ - y₂‖) (x : E) (z u : ℝ →ᵇ E) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (boundedPicardMap v k x z u)
    (continuous_boundedPicardMap hvc k x z u) _ (norm_boundedPicardMap_le hk hv x z u)

private lemma contractingWith_boundedPicardOp {v : E → E} (hvc : Continuous v) {k : ℝ}
    (hk : 0 < k) (hv : ∀ y₁ y₂, ‖v y₁ - v y₂‖ ≤ k * ‖y₁ - y₂‖) (x : E) (z : ℝ →ᵇ E) :
    ContractingWith (1 / 2 : ℝ≥0) (boundedPicardOp hvc hk hv x z) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast, mul_comm, ← div_eq_mul_one_div]
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro t
  have hcosh : (0 : ℝ) < Real.cosh (2 * k * t) := Real.cosh_pos _
  have hi₁ : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ v (boundedForcingCurve k x z u₁ s))
      volume a b :=
    fun a b ↦ (hvc.comp (continuous_boundedForcingCurve k x z u₁)).intervalIntegrable a b
  have hi₂ : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ v (boundedForcingCurve k x z u₂ s))
      volume a b :=
    fun a b ↦ (hvc.comp (continuous_boundedForcingCurve k x z u₂)).intervalIntegrable a b
  have hbound : ∀ s : ℝ,
      ‖v (boundedForcingCurve k x z u₁ s) - v (boundedForcingCurve k x z u₂ s)‖ ≤
        k * dist u₁ u₂ * Real.cosh (2 * k * s) := by
    intro s
    refine (hv _ _).trans ?_
    rw [boundedForcingCurve_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    calc k * (Real.cosh (2 * k * s) * ‖u₁ s - u₂ s‖)
        ≤ k * (Real.cosh (2 * k * s) * dist u₁ u₂) := by
          gcongr
          rw [← dist_eq_norm]
          exact u₁.dist_coe_le_dist s
      _ = k * dist u₁ u₂ * Real.cosh (2 * k * s) := by ring
  have hint := TauCeti.norm_intervalIntegral_le_cosh
    (F := fun s ↦ v (boundedForcingCurve k x z u₁ s) - v (boundedForcingCurve k x z u₂ s))
    (by positivity) (mul_nonneg hk.le dist_nonneg) t (.of_forall hbound)
  rw [intervalIntegral.integral_sub (hi₁ 0 t) (hi₂ 0 t), abs_of_pos (by positivity)] at hint
  change dist (boundedPicardMap v k x z u₁ t) (boundedPicardMap v k x z u₂ t) ≤ _
  rw [dist_eq_norm, boundedPicardMap, boundedPicardMap, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hcosh), inv_mul_le_iff₀ hcosh]
  exact hint.trans_eq (by field_simp)

private lemma integral_neg_endpoint (g : ℝ → E) (s : ℝ) :
    ∫ u in (0 : ℝ)..(-s), g u = ∫ u in (0 : ℝ)..s, -g (-u) := by
  have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := s)
  simp only [neg_zero] at hcomp
  rw [intervalIntegral.integral_neg, hcomp, intervalIntegral.integral_symm]

end PicardCurveHelpers

section PathwiseFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def boundedForcingSolution {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) (z : ℝ →ᵇ E) : ℝ → E :=
  let k : ℝ := (K : ℝ) + 1
  boundedForcingCurve k x z
    (ContractingWith.fixedPoint _
      (contractingWith_boundedPicardOp hv.continuous (by positivity)
        (hv.weaken (le_add_of_nonneg_right zero_le_one)).norm_sub_le x z))

private lemma continuous_boundedForcingSolution {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) (z : ℝ →ᵇ E) : Continuous (boundedForcingSolution hv x z) :=
  continuous_boundedForcingCurve _ _ _ _

private lemma boundedForcingSolution_eq_integral {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) (z : ℝ →ᵇ E) (t : ℝ) :
    boundedForcingSolution hv x z t =
      x + (∫ s in (0 : ℝ)..t, v (boundedForcingSolution hv x z s)) + z t := by
  let k : ℝ := (K : ℝ) + 1
  have hk : 0 < k := by positivity
  let fp := ContractingWith.fixedPoint _
    (contractingWith_boundedPicardOp hv.continuous hk
      (hv.weaken (le_add_of_nonneg_right zero_le_one)).norm_sub_le x z)
  have hfix : boundedPicardOp hv.continuous hk
      (hv.weaken (le_add_of_nonneg_right zero_le_one)).norm_sub_le x z fp = fp :=
    ContractingWith.fixedPoint_isFixedPt _
  have hpt := congrArg (fun w : ℝ →ᵇ E ↦ w t) hfix
  change boundedPicardMap v k x z fp t = fp t at hpt
  change x + z t + Real.cosh (2 * k * t) • fp t =
    x + (∫ s in (0 : ℝ)..t, v (boundedForcingCurve k x z fp s)) + z t
  rw [← hpt, boundedPicardMap, smul_inv_smul₀ (Real.cosh_pos (2 * k * t)).ne']
  abel

omit [NormedSpace ℝ E] [CompleteSpace E] in
private def clampedBCF (R : ℝ) (hR : 0 ≤ R) {w : ℝ → E} (hw : Continuous w) : ℝ →ᵇ E :=
  let hbd := exists_bound_clampPath R hR hw
  BoundedContinuousFunction.ofNormedAddCommGroup (clampPath R hR w)
    (continuous_clampPath R hR hw) hbd.choose hbd.choose_spec.2

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma clampedBCF_apply (R : ℝ) (hR : 0 ≤ R) {w : ℝ → E} (hw : Continuous w) (t : ℝ) :
    clampedBCF R hR hw t = clampPath R hR w t := rfl

private lemma boundedForcingSolution_clamped_eq_on {v : E → E} {K K' : ℝ≥0}
    (hv : LipschitzWith K v) (hv' : LipschitzWith K' v)
    {w : ℝ → E} (hw : Continuous w) (x : E) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hR : R₁ ≤ R₂) :
    EqOn (boundedForcingSolution hv x (clampedBCF R₁ hR₁ hw))
      (boundedForcingSolution hv' x (clampedBCF R₂ hR₂ hw)) (Icc (-R₁) R₁) := by
  intro t ht
  rcases le_total 0 t with ht0 | ht0
  · have hsol₁ : SolvesAdditiveIntegralEqOn R₁ v w x
        (boundedForcingSolution hv x (clampedBCF R₁ hR₁ hw)) := by
      refine ⟨(continuous_boundedForcingSolution hv x _).continuousOn, fun s hs ↦ ?_⟩
      rw [boundedForcingSolution_eq_integral, clampedBCF_apply,
        clampPath_eq_of_mem R₁ hR₁ w ⟨by linarith [hs.1], hs.2⟩]
    have hsol₂ : SolvesAdditiveIntegralEqOn R₁ v w x
        (boundedForcingSolution hv' x (clampedBCF R₂ hR₂ hw)) := by
      refine ⟨(continuous_boundedForcingSolution hv' x _).continuousOn, fun s hs ↦ ?_⟩
      rw [boundedForcingSolution_eq_integral, clampedBCF_apply,
        clampPath_eq_of_mem R₂ hR₂ w ⟨by linarith [hs.1], hs.2.trans hR⟩]
    exact eqOn_of_solvesAdditiveIntegralEqOn K.coe_nonneg hv.continuous hv.norm_sub_le hsol₁ hsol₂
      ⟨ht0, ht.2⟩
  · let w_neg : ℝ → E := fun s ↦ w (-s)
    have hneg_sol : ∀ {R : ℝ} (hR0 : 0 ≤ R), R₁ ≤ R → ∀ {K₀ : ℝ≥0} (hv₀ : LipschitzWith K₀ v),
        SolvesAdditiveIntegralEqOn R₁ (fun y ↦ -v y) w_neg x
          (fun s ↦ boundedForcingSolution hv₀ x (clampedBCF R hR0 hw) (-s)) := by
      intro R hR0 hRR K₀ hv₀
      refine ⟨((continuous_boundedForcingSolution hv₀ x _).comp continuous_neg).continuousOn,
        fun s hs ↦ ?_⟩
      dsimp only
      rw [boundedForcingSolution_eq_integral, clampedBCF_apply,
        clampPath_eq_of_mem R hR0 w ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        integral_neg_endpoint]
      simp [w_neg]
    have hmem : -t ∈ Icc 0 R₁ := ⟨by linarith, by linarith [ht.1]⟩
    have heq := eqOn_of_solvesAdditiveIntegralEqOn K.coe_nonneg hv.neg.continuous
      hv.neg.norm_sub_le (hneg_sol hR₁ le_rfl hv) (hneg_sol hR₂ hR hv') hmem
    simpa only [neg_neg] using heq

private def pathwiseFlowAux (φ₁ : E → E) (w : ℝ → E) (x : E) (t : ℝ) : E := by
  classical
  exact if h : (∃ K : ℝ≥0, LipschitzWith K φ₁) ∧ Continuous w then
    boundedForcingSolution h.1.choose_spec x
      (clampedBCF ((⌈|t|⌉₊ : ℝ) + 1) (by positivity) h.2) t
  else
    x + (w t - w 0)

/-- **Pathwise additive-noise flow** `pathwiseFlow φ₁ w x t` solving
`Φ(t) = x + (∫₀ᵗ φ₁(Φ(s)) ds) + (w(t) - w(0))` for globally Lipschitz `φ₁ : E → E` and continuous
`w : ℝ → E` (and defaulting to `x + (w t - w 0)` outside that domain). -/
def pathwiseFlow (φ₁ : E → E) (w : ℝ → E) (x : E) (t : ℝ) : E :=
  pathwiseFlowAux φ₁ w x t

private lemma pathwiseFlow_eq_boundedForcingSolution {φ₁ : E → E} {K : ℝ≥0}
    (hφ : LipschitzWith K φ₁) {w : ℝ → E} (hw : Continuous w) (x : E)
    {R : ℝ} (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc (-R) R) :
    pathwiseFlow φ₁ w x t = boundedForcingSolution hφ x (clampedBCF R hR hw) t := by
  have hex : (∃ K' : ℝ≥0, LipschitzWith K' φ₁) ∧ Continuous w := ⟨⟨K, hφ⟩, hw⟩
  rw [pathwiseFlow, pathwiseFlowAux, dite_eq_left_of_eq_true (eq_true hex)]
  let R_t : ℝ := (⌈|t|⌉₊ : ℝ) + 1
  have hRt0 : 0 ≤ R_t := by positivity
  rcases le_total R_t R with hle | hle
  · refine boundedForcingSolution_clamped_eq_on hex.1.choose_spec hφ hw x hRt0 hR hle ?_
    have habs : |t| ≤ R_t := (Nat.le_ceil |t|).trans (by linarith)
    exact abs_le.mp habs
  · exact (boundedForcingSolution_clamped_eq_on hφ hex.1.choose_spec hw x hR hRt0 hle ht).symm

/-- Outside the domain of globally Lipschitz `φ₁` and continuous `w`, `pathwiseFlow φ₁ w x t`
equals `x + (w t - w 0)`. -/
theorem pathwiseFlow_of_not (φ₁ : E → E) (w : ℝ → E) (x : E) (t : ℝ)
    (h : ¬ ((∃ K : ℝ≥0, LipschitzWith K φ₁) ∧ Continuous w)) :
    pathwiseFlow φ₁ w x t = x + (w t - w 0) := by
  rw [pathwiseFlow, pathwiseFlowAux, dite_eq_right_of_eq_false (eq_false h)]

/-- Initial condition `pathwiseFlow φ₁ w x 0 = x` for every `φ₁`, `w`, and `x`. -/
@[simp, grind =]
theorem pathwiseFlow_zero (φ₁ : E → E) (w : ℝ → E) (x : E) :
    pathwiseFlow φ₁ w x 0 = x := by
  classical
  by_cases h : (∃ K : ℝ≥0, LipschitzWith K φ₁) ∧ Continuous w
  · obtain ⟨⟨K, hφ⟩, hw⟩ := h
    rw [pathwiseFlow_eq_boundedForcingSolution hφ hw x zero_le_one ⟨by norm_num, zero_le_one⟩,
      boundedForcingSolution_eq_integral, intervalIntegral.integral_same, add_zero,
      clampedBCF_apply, clampPath_zero, add_zero]
  · rw [pathwiseFlow_of_not _ _ _ _ h, sub_self, add_zero]

/-- Sample-path continuity of `t ↦ pathwiseFlow φ₁ w x t` whenever `w` is continuous. -/
theorem continuous_pathwiseFlow (φ₁ : E → E) {w : ℝ → E} (hw : Continuous w) (x : E) :
    Continuous (pathwiseFlow φ₁ w x) := by
  classical
  by_cases hlip : ∃ K : ℝ≥0, LipschitzWith K φ₁
  · obtain ⟨K, hφ⟩ := hlip
    rw [continuous_iff_continuousAt]
    intro t₀
    let R : ℝ := |t₀| + 1
    have hR : 0 ≤ R := by positivity
    have hev : pathwiseFlow φ₁ w x =ᶠ[𝓝 t₀]
        boundedForcingSolution hφ x (clampedBCF R hR hw) := by
      filter_upwards [Ioo_mem_nhds (by linarith [neg_abs_le t₀] : -R < t₀)
        (by linarith [le_abs_self t₀] : t₀ < R)] with t ht
      exact pathwiseFlow_eq_boundedForcingSolution hφ hw x hR ⟨ht.1.le, ht.2.le⟩
    exact (continuous_boundedForcingSolution hφ x _).continuousAt.congr hev.symm
  · have heq : pathwiseFlow φ₁ w x = fun t ↦ x + (w t - w 0) := by
      ext t
      exact pathwiseFlow_of_not _ _ _ _ (not_and_of_not_left _ hlip)
    rw [heq]
    fun_prop

/-- **Global integral equation for `pathwiseFlow`**: for any `K`-Lipschitz `φ₁ : E → E`, continuous
`w : ℝ → E`, initial state `x : E`, and `t : ℝ`,
`pathwiseFlow φ₁ w x t = x + (∫ s in 0..t, φ₁ (pathwiseFlow φ₁ w x s)) + (w t - w 0)`. -/
theorem pathwiseFlow_eq_integral {φ₁ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ₁)
    {w : ℝ → E} (hw : Continuous w) (x : E) (t : ℝ) :
    pathwiseFlow φ₁ w x t =
      x + (∫ s in (0 : ℝ)..t, φ₁ (pathwiseFlow φ₁ w x s)) + (w t - w 0) := by
  let R : ℝ := |t| + 1
  have hR : 0 ≤ R := by positivity
  have ht : t ∈ Icc (-R) R := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  rw [pathwiseFlow_eq_boundedForcingSolution hφ hw x hR ht,
    boundedForcingSolution_eq_integral, clampedBCF_apply, clampPath_eq_of_mem R hR w ht]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsR : s ∈ Icc (-R) R := by
    rcases le_total 0 t with h0 | h0
    · rw [uIcc_of_le h0] at hs
      exact ⟨by linarith [hs.1, ht.1], hs.2.trans ht.2⟩
    · rw [uIcc_of_ge h0] at hs
      exact ⟨ht.1.trans hs.1, by linarith [hs.2, ht.2]⟩
  rw [pathwiseFlow_eq_boundedForcingSolution hφ hw x hR hsR]

/-- Characterization of `pathwiseFlow` via its global integral equation when `φ₁` is `K`-Lipschitz
and `w` is continuous, and `x + (w t - w 0)` otherwise. -/
theorem pathwiseFlow_def (φ₁ : E → E) (w : ℝ → E) (x : E) (t : ℝ) :
    (∀ {K : ℝ≥0}, LipschitzWith K φ₁ → Continuous w →
      pathwiseFlow φ₁ w x t = x + (∫ s in (0 : ℝ)..t, φ₁ (pathwiseFlow φ₁ w x s)) + (w t - w 0)) ∧
    (¬ ((∃ K : ℝ≥0, LipschitzWith K φ₁) ∧ Continuous w) →
      pathwiseFlow φ₁ w x t = x + (w t - w 0)) :=
  ⟨fun hφ hw ↦ pathwiseFlow_eq_integral hφ hw x t, pathwiseFlow_of_not φ₁ w x t⟩

/-- For `K`-Lipschitz `φ₁` and continuous `w`, `pathwiseFlow φ₁ w x` solves the additive integral
equation on `[0, T]` for every `T : ℝ`. -/
theorem solvesAdditiveIntegralEqOn_pathwiseFlow (T : ℝ) {φ₁ : E → E} {K : ℝ≥0}
    (hφ : LipschitzWith K φ₁) {w : ℝ → E} (hw : Continuous w) (x : E) :
    SolvesAdditiveIntegralEqOn T φ₁ w x (pathwiseFlow φ₁ w x) :=
  ⟨(continuous_pathwiseFlow φ₁ hw x).continuousOn,
    fun t _ ↦ pathwiseFlow_eq_integral hφ hw x t⟩

/-- Every continuous solution of `SolvesAdditiveIntegralEqOn T φ₁ w x γ` agrees on `[0, T]` with
`pathwiseFlow φ₁ w x`. -/
theorem eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn {T : ℝ} {φ₁ : E → E} {K : ℝ≥0}
    (hφ : LipschitzWith K φ₁) {w : ℝ → E} (hw : Continuous w) {x : E} {γ : ℝ → E}
    (hγ : SolvesAdditiveIntegralEqOn T φ₁ w x γ) :
    EqOn γ (pathwiseFlow φ₁ w x) (Icc 0 T) :=
  eqOn_of_solvesAdditiveIntegralEqOn K.coe_nonneg hφ.continuous hφ.norm_sub_le hγ
    (solvesAdditiveIntegralEqOn_pathwiseFlow T hφ hw x)

/-- Quantitative Gronwall stability for `pathwiseFlow` in initial state, drift perturbation, and
driving path on `[0, T]`. -/
theorem norm_pathwiseFlow_sub_le {T δ_φ δ_w : ℝ} (hδφ : 0 ≤ δ_φ)
    {φ₁ ψ₁ : E → E} {K₁ K₂ : ℝ≥0} (hφ₁ : LipschitzWith K₁ φ₁) (hψ₁ : LipschitzWith K₂ ψ₁)
    (hpert : ∀ y, ‖φ₁ y - ψ₁ y‖ ≤ δ_φ)
    {w₁ w₂ : ℝ → E} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hw : ∀ t ∈ Icc 0 T, ‖(w₁ t - w₁ 0) - (w₂ t - w₂ 0)‖ ≤ δ_w)
    (x₁ x₂ : E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖pathwiseFlow φ₁ w₁ x₁ t - pathwiseFlow ψ₁ w₂ x₂ t‖ ≤
      (‖x₁ - x₂‖ + δ_φ * T + δ_w) * Real.exp (K₁ * t) :=
  norm_sub_le_of_solvesAdditiveIntegralEqOn K₁.coe_nonneg hδφ hφ₁.continuous hψ₁.continuous
    hφ₁.norm_sub_le hpert hw (solvesAdditiveIntegralEqOn_pathwiseFlow T hφ₁ hw₁ x₁)
    (solvesAdditiveIntegralEqOn_pathwiseFlow T hψ₁ hw₂ x₂) t ht

/-- Two-sided Lipschitz dependence of `pathwiseFlow φ₁ w x t` on the initial state `x` for all
`t : ℝ`: `‖pathwiseFlow φ₁ w x t - pathwiseFlow φ₁ w y t‖ ≤ ‖x - y‖ * exp (K * |t|)`. -/
theorem norm_pathwiseFlow_sub_pathwiseFlow_le {φ₁ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ₁)
    {w : ℝ → E} (hw : Continuous w) (x y : E) (t : ℝ) :
    ‖pathwiseFlow φ₁ w x t - pathwiseFlow φ₁ w y t‖ ≤ ‖x - y‖ * Real.exp (K * |t|) := by
  rcases le_total 0 t with ht | ht
  · have h := norm_pathwiseFlow_sub_le (T := t) (δ_w := 0) le_rfl hφ hφ (fun _ ↦ by simp) hw hw
      (fun _ _ ↦ by simp) x y ⟨ht, le_rfl⟩
    simpa [abs_of_nonneg ht] using h
  · let w_neg : ℝ → E := fun s ↦ w (-s)
    have hsol : ∀ z : E, SolvesAdditiveIntegralEqOn (-t) (fun u ↦ -φ₁ u) w_neg z
        (fun s ↦ pathwiseFlow φ₁ w z (-s)) := fun z ↦ by
      refine ⟨((continuous_pathwiseFlow φ₁ hw z).comp continuous_neg).continuousOn, fun s _ ↦ ?_⟩
      dsimp only
      rw [pathwiseFlow_eq_integral hφ hw z (-s), integral_neg_endpoint]
      simp [w_neg]
    have h := norm_sub_le_of_solvesAdditiveIntegralEqOn (δ_w := 0) K.coe_nonneg le_rfl
      hφ.neg.continuous hφ.neg.continuous hφ.neg.norm_sub_le (fun _ ↦ by simp)
      (fun _ _ ↦ by simp) (hsol x) (hsol y) (-t) ⟨by linarith, le_rfl⟩
    simpa [abs_of_nonpos ht] using h

omit [CompleteSpace E] in
/-- Pathwise linear growth bound on `[0, T]`: for any continuous solution of
`SolvesAdditiveIntegralEqOn T φ₁ w x γ` with `L`-Lipschitz `φ₁`,
`‖γ t‖ ≤ (‖x‖ + ‖φ₁ 0‖ * T + M_w) * exp (L * t)`. -/
theorem norm_le_of_solvesAdditiveIntegralEqOn {T L M_w : ℝ} (hL : 0 ≤ L)
    {φ₁ : E → E} (hlip : ∀ y z, ‖φ₁ y - φ₁ z‖ ≤ L * ‖y - z‖)
    {w : ℝ → E} (hw : ∀ s ∈ Icc 0 T, ‖w s - w 0‖ ≤ M_w)
    {x : E} {γ : ℝ → E} (hγ : SolvesAdditiveIntegralEqOn T φ₁ w x γ) :
    ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ (‖x‖ + ‖φ₁ 0‖ * T + M_w) * Real.exp (L * t) := by
  have hpert : ∀ y, ‖φ₁ y‖ ≤ L * ‖y‖ + ‖φ₁ 0‖ := fun y ↦ by
    have h1 := hlip y 0
    have h2 := norm_sub_norm_le (φ₁ y) (φ₁ 0)
    simp only [sub_zero] at h1
    linarith
  intro t₀ ht₀
  have hcont : ContinuousOn (fun s ↦ ‖γ s‖) (Icc 0 T) := hγ.1.norm
  have hle : ∀ t ∈ Icc 0 T,
      ‖γ t‖ ≤ (‖x‖ + ‖φ₁ 0‖ * T + M_w) + L * ∫ s in (0 : ℝ)..t, ‖γ s‖ := by
    intro t ht
    have hsubI : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hn : IntervalIntegrable (fun s ↦ ‖γ s‖) volume 0 t :=
      (hcont.mono hsubI).intervalIntegrable
    have hinorm : IntervalIntegrable (fun s ↦ L * ‖γ s‖ + ‖φ₁ 0‖) volume 0 t :=
      (hn.const_mul L).add intervalIntegrable_const
    rw [hγ.2 t ht]
    have hint_le : ‖∫ s in (0 : ℝ)..t, φ₁ (γ s)‖ ≤
        L * (∫ s in (0 : ℝ)..t, ‖γ s‖) + ‖φ₁ 0‖ * t := by
      calc ‖∫ s in (0 : ℝ)..t, φ₁ (γ s)‖
          ≤ ∫ s in (0 : ℝ)..t, (L * ‖γ s‖ + ‖φ₁ 0‖) := by
            refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun s _ ↦ ?_)
              hinorm
            exact hpert (γ s)
        _ = L * (∫ s in (0 : ℝ)..t, ‖γ s‖) + ‖φ₁ 0‖ * t := by
            rw [intervalIntegral.integral_add (hn.const_mul L) intervalIntegrable_const,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
            ring
    have htri : ‖x + (∫ s in (0 : ℝ)..t, φ₁ (γ s)) + (w t - w 0)‖ ≤
        ‖x‖ + ‖∫ s in (0 : ℝ)..t, φ₁ (γ s)‖ + ‖w t - w 0‖ :=
      norm_add₃_le
    have h0t : ‖φ₁ 0‖ * t ≤ ‖φ₁ 0‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
    linarith [hw t ht]
  refine (TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := T)
    (c := ‖x‖ + ‖φ₁ 0‖ * T + M_w) (K := L) hcont.integrableOn_Icc hL
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hle)) ht₀ (hle t₀ ht₀)).trans_eq
    (by simp)

/-- Pathwise linear growth bound for `pathwiseFlow` at a single time `t ≥ 0` in terms of the
running noise bound on `[0, t]`. -/
theorem norm_pathwiseFlow_le {φ₁ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ₁)
    {w : ℝ → E} (hw : Continuous w) {M_w : ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hw_le : ∀ s ∈ Icc 0 t, ‖w s - w 0‖ ≤ M_w) (x : E) :
    ‖pathwiseFlow φ₁ w x t‖ ≤ (‖x‖ + ‖φ₁ 0‖ * t + M_w) * Real.exp (K * t) :=
  norm_le_of_solvesAdditiveIntegralEqOn K.coe_nonneg hφ.norm_sub_le hw_le
    (solvesAdditiveIntegralEqOn_pathwiseFlow t hφ hw x) t ⟨ht, le_rfl⟩

/-- Joint continuity of `(x, t) ↦ pathwiseFlow φ₁ w x t` on `E × ℝ` for `K`-Lipschitz `φ₁` and
continuous `w`. -/
theorem continuous_uncurry_pathwiseFlow {φ₁ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ₁)
    {w : ℝ → E} (hw : Continuous w) :
    Continuous (fun p : E × ℝ ↦ pathwiseFlow φ₁ w p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  have hbound : Tendsto (fun p : E × ℝ ↦ dist x₀ p.1 * Real.exp (K * |p.2|))
      (𝓝 (x₀, t₀)) (𝓝 0) := by
    have hc : Continuous fun p : E × ℝ ↦ dist x₀ p.1 * Real.exp (K * |p.2|) := by fun_prop
    simpa using (hc.continuousAt (x := (x₀, t₀))).tendsto
  exact ((continuous_pathwiseFlow φ₁ hw x₀).continuousAt.comp
    continuous_snd.continuousAt).congr_dist
    (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun p ↦ by
        simpa [dist_eq_norm] using norm_pathwiseFlow_sub_pathwiseFlow_le hφ hw x₀ p.1 p.2)
      hbound)

/-- **Cocycle / flow-shift law for `pathwiseFlow`**: for `K`-Lipschitz `φ₁`, continuous `w`,
`x : E`, and `h, t : ℝ`, `pathwiseFlow φ₁ w x (h + t)` equals
`pathwiseFlow φ₁ (fun s ↦ w (h + s) - w h) (pathwiseFlow φ₁ w x h) t`. -/
theorem pathwiseFlow_add {φ₁ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ₁)
    {w : ℝ → E} (hw : Continuous w) (x : E) (h t : ℝ) :
    pathwiseFlow φ₁ w x (h + t) =
      pathwiseFlow φ₁ (fun s ↦ w (h + s) - w h) (pathwiseFlow φ₁ w x h) t := by
  let w_h : ℝ → E := fun s ↦ w (h + s) - w h
  have hw_h : Continuous w_h := (hw.comp (continuous_const.add continuous_id)).sub continuous_const
  have hid : ∀ s : ℝ, pathwiseFlow φ₁ w x (h + s) =
      pathwiseFlow φ₁ w x h +
        (∫ r in (0 : ℝ)..s, φ₁ (pathwiseFlow φ₁ w x (h + r))) + (w_h s - w_h 0) := by
    intro s
    have h1 := pathwiseFlow_eq_integral hφ hw x (h + s)
    have h2 := pathwiseFlow_eq_integral hφ hw x h
    have hint : ∫ u in (0 : ℝ)..(h + s), φ₁ (pathwiseFlow φ₁ w x u) =
        (∫ u in (0 : ℝ)..h, φ₁ (pathwiseFlow φ₁ w x u)) +
          ∫ r in (0 : ℝ)..s, φ₁ (pathwiseFlow φ₁ w x (h + r)) := by
      have hcont : Continuous fun u ↦ φ₁ (pathwiseFlow φ₁ w x u) :=
        hφ.continuous.comp (continuous_pathwiseFlow φ₁ hw x)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 h)
        (hcont.intervalIntegrable h (h + s))]
      congr 1
      have hshift := intervalIntegral.integral_comp_add_left
        (fun u ↦ φ₁ (pathwiseFlow φ₁ w x u)) h (a := 0) (b := s)
      simpa using hshift.symm
    rw [h1, h2, hint]
    simp only [w_h, add_zero, sub_self]
    abel
  rcases le_total 0 t with ht | ht
  · have hsol : SolvesAdditiveIntegralEqOn t φ₁ w_h (pathwiseFlow φ₁ w x h)
        (fun s ↦ pathwiseFlow φ₁ w x (h + s)) :=
      ⟨((continuous_pathwiseFlow φ₁ hw x).comp (continuous_const.add continuous_id)).continuousOn,
        fun s _ ↦ hid s⟩
    exact eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ hw_h hsol ⟨ht, le_rfl⟩
  · let w_h_neg : ℝ → E := fun s ↦ w_h (-s)
    have hsol₁ : SolvesAdditiveIntegralEqOn (-t) (fun y ↦ -φ₁ y) w_h_neg (pathwiseFlow φ₁ w x h)
        (fun s ↦ pathwiseFlow φ₁ w x (h + -s)) := by
      refine ⟨((continuous_pathwiseFlow φ₁ hw x).comp
        (continuous_const.add continuous_neg)).continuousOn, fun s _ ↦ ?_⟩
      dsimp only
      rw [hid (-s), integral_neg_endpoint (fun r ↦ φ₁ (pathwiseFlow φ₁ w x (h + r))) s]
      simp [w_h_neg]
    have hsol₂ : SolvesAdditiveIntegralEqOn (-t) (fun y ↦ -φ₁ y) w_h_neg (pathwiseFlow φ₁ w x h)
        (fun s ↦ pathwiseFlow φ₁ w_h (pathwiseFlow φ₁ w x h) (-s)) := by
      refine ⟨((continuous_pathwiseFlow φ₁ hw_h _).comp continuous_neg).continuousOn, fun s _ ↦ ?_⟩
      dsimp only
      rw [pathwiseFlow_eq_integral hφ hw_h _ (-s), integral_neg_endpoint]
      simp [w_h_neg]
    have hmem : -t ∈ Icc 0 (-t) := ⟨by linarith, le_rfl⟩
    have heq := eqOn_of_solvesAdditiveIntegralEqOn K.coe_nonneg hφ.neg.continuous
      hφ.neg.norm_sub_le hsol₁ hsol₂ hmem
    simpa only [neg_neg] using heq

/-- Increment integral identity for `pathwiseFlow`: for `K`-Lipschitz `φ₁`, continuous `w`,
`z : E`, and `s, t : ℝ`, `pathwiseFlow φ₁ w z t - pathwiseFlow φ₁ w z s` equals
`(∫ r in s..t, φ₁ (pathwiseFlow φ₁ w z r)) + (w t - w s)`. -/
theorem pathwiseFlow_sub_eq_integral {φ₁ : E → E} {K : ℝ≥0}
    (hφ : LipschitzWith K φ₁) {w : ℝ → E} (hw : Continuous w) (z : E) (s t : ℝ) :
    pathwiseFlow φ₁ w z t - pathwiseFlow φ₁ w z s =
      (∫ r in s..t, φ₁ (pathwiseFlow φ₁ w z r)) + (w t - w s) := by
  rw [pathwiseFlow_eq_integral hφ hw z t, pathwiseFlow_eq_integral hφ hw z s]
  have hcont : Continuous (fun r ↦ φ₁ (pathwiseFlow φ₁ w z r)) :=
    hφ.continuous.comp (continuous_pathwiseFlow φ₁ hw z)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
    (hcont.intervalIntegrable s t)]
  abel

end PathwiseFlow

end ProbabilityTheory
