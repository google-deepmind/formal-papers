module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Time-Dependent Pathwise Additive-Noise Flows on Compact Horizons

This module develops reusable deterministic and measurable pathwise flow theory on `[0, T]` for
scalar time-dependent additive-noise integral equations
`γ(t) = x₀ + ∫₀ᵗ a(s, γ(s)) ds + (w(t) - w(0))`:

1. **Integral-equation predicate (`PaperLib.ProbabilityTheory.SolvesTimeDepAdditiveEqOn`)**:
   defines continuous-path solutions on `[0, T]` with definitional unfolding, `@[grind =]`
   characterization, projection accessors, `t = 0` evaluation, and downward horizon restriction
   (`.mono_horizon`).
2. **Quantitative Grönwall stability, uniqueness, and a priori bounds**: proves quantitative
   Grönwall stability `abs_sub_le_of_solvesTimeDepAdditiveEqOn` across different initial states,
   time-dependent drifts, and driving paths via `TauCeti.le_mul_exp_of_le_add_mul_integral`,
   pathwise uniqueness `eqOn_of_solvesTimeDepAdditiveEqOn`, and the uniform exponential growth bound
   `abs_le_of_solvesTimeDepAdditiveEqOn`.
3. **Bielecki-weighted pathwise flow (`PaperLib.ProbabilityTheory.timeDepAdditiveFlow`)**: proves
   existence (`exists_solvesTimeDepAdditiveEqOn`) via a Bielecki-weighted `exp (-2 * k * t)` Banach
   contraction on `C(Set.Icc 0 T, ℝ)`, constructs `timeDepAdditiveFlow`, establishes its integral
   equation, uniqueness, causality (`timeDepAdditiveFlow_congr_on_Icc`), Lipschitz stability in
   `(x₀, w)` (`abs_timeDepAdditiveFlow_sub_le`), continuity of the induced path-space evaluation map
   `C(Set.Icc 0 t, ℝ) → ℝ`, and `ℱ`-adapted measurability (`stronglyMeasurable_timeDepAdditiveFlow`)
   via `ContinuousMap.measurable_iff_eval`.
4. **Non-vacuity and linear ODE witnesses**: supplies positive and negative witnesses
   (`exists_solvesTimeDepAdditiveEqOn_and_not`) and private/example verification for the genuinely
   time-dependent linear ODE `a(t, x) = 2 * t * x`.

## Main declarations

* `PaperLib.ProbabilityTheory.SolvesTimeDepAdditiveEqOn`,
  `PaperLib.ProbabilityTheory.solvesTimeDepAdditiveEqOn_def`,
  `PaperLib.ProbabilityTheory.solvesTimeDepAdditiveEqOn_iff`,
  `PaperLib.ProbabilityTheory.SolvesTimeDepAdditiveEqOn.continuousOn`,
  `PaperLib.ProbabilityTheory.SolvesTimeDepAdditiveEqOn.eq_add_integral`,
  `PaperLib.ProbabilityTheory.SolvesTimeDepAdditiveEqOn.apply_zero`,
  `PaperLib.ProbabilityTheory.SolvesTimeDepAdditiveEqOn.mono_horizon`: pathwise time-dependent
  additive-noise integral equation predicate and API.
* `PaperLib.ProbabilityTheory.abs_sub_le_of_solvesTimeDepAdditiveEqOn`,
  `PaperLib.ProbabilityTheory.eqOn_of_solvesTimeDepAdditiveEqOn`,
  `PaperLib.ProbabilityTheory.abs_le_of_solvesTimeDepAdditiveEqOn`: quantitative Grönwall
  stability, uniqueness, and uniform exponential growth bounds.
* `PaperLib.ProbabilityTheory.exists_solvesTimeDepAdditiveEqOn`,
  `PaperLib.ProbabilityTheory.timeDepAdditiveFlow`,
  `PaperLib.ProbabilityTheory.timeDepAdditiveFlow_def`,
  `PaperLib.ProbabilityTheory.timeDepAdditiveFlow_of_not`,
  `PaperLib.ProbabilityTheory.timeDepAdditiveFlow_zero`,
  `PaperLib.ProbabilityTheory.continuous_timeDepAdditiveFlow`,
  `PaperLib.ProbabilityTheory.solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow`,
  `PaperLib.ProbabilityTheory.eqOn_timeDepAdditiveFlow_of_solvesTimeDepAdditiveEqOn`,
  `PaperLib.ProbabilityTheory.timeDepAdditiveFlow_congr_on_Icc`,
  `PaperLib.ProbabilityTheory.abs_timeDepAdditiveFlow_sub_le`,
  `PaperLib.ProbabilityTheory.abs_timeDepAdditiveFlow_le`,
  `PaperLib.ProbabilityTheory.continuous_timeDepAdditiveFlow_pathMap`,
  `PaperLib.ProbabilityTheory.stronglyMeasurable_timeDepAdditiveFlow`,
  `PaperLib.ProbabilityTheory.stronglyMeasurable_timeDepAdditiveFlow_of_nonneg`: Bielecki flow
  construction, causality, stability, growth bounds, and filtration measurability.
* `PaperLib.ProbabilityTheory.exists_solvesTimeDepAdditiveEqOn_and_not`: non-vacuity witness.

## References

* Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven by
  countably dimensional Wiener process*, arXiv:2303.13171 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Pathwise time-dependent integral equations and Grönwall estimates -/

section IntegralEqAndGronwall

/-- A trajectory `γ : ℝ → ℝ` solves the pathwise time-dependent additive-noise integral equation
on `[0, T]` with drift `a`, driving path `w`, and initial state `x₀` if `γ` is continuous on
`[0, T]` and `γ t = x₀ + (∫ s in 0..t, a s (γ s)) + (w t - w 0)` for every `t ∈ [0, T]`. -/
@[expose] def SolvesTimeDepAdditiveEqOn (T : ℝ) (a : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x₀ : ℝ)
    (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, γ t = x₀ + (∫ s in (0 : ℝ)..t, a s (γ s)) + (w t - w 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SolvesTimeDepAdditiveEqOn`. -/
theorem solvesTimeDepAdditiveEqOn_def (T : ℝ) (a : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x₀ : ℝ)
    (γ : ℝ → ℝ) :
    SolvesTimeDepAdditiveEqOn T a w x₀ γ =
      (ContinuousOn γ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, γ t = x₀ + (∫ s in (0 : ℝ)..t, a s (γ s)) + (w t - w 0)) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.SolvesTimeDepAdditiveEqOn`. -/
@[grind =]
theorem solvesTimeDepAdditiveEqOn_iff {T : ℝ} {a : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {x₀ : ℝ}
    {γ : ℝ → ℝ} :
    SolvesTimeDepAdditiveEqOn T a w x₀ γ ↔
      ContinuousOn γ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, γ t = x₀ + (∫ s in (0 : ℝ)..t, a s (γ s)) + (w t - w 0) :=
  Iff.rfl

/-- Sample-path continuity on `[0, T]` of a solution to `SolvesTimeDepAdditiveEqOn`. -/
theorem SolvesTimeDepAdditiveEqOn.continuousOn {T : ℝ} {a : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {x₀ : ℝ}
    {γ : ℝ → ℝ} (hγ : SolvesTimeDepAdditiveEqOn T a w x₀ γ) :
    ContinuousOn γ (Icc 0 T) :=
  hγ.1

/-- Pointwise integral identity for a solution of `SolvesTimeDepAdditiveEqOn` on `[0, T]`. -/
theorem SolvesTimeDepAdditiveEqOn.eq_add_integral {T : ℝ} {a : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {x₀ : ℝ}
    {γ : ℝ → ℝ} (hγ : SolvesTimeDepAdditiveEqOn T a w x₀ γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ t = x₀ + (∫ s in (0 : ℝ)..t, a s (γ s)) + (w t - w 0) :=
  hγ.2 t ht

/-- At `t = 0` (`0 ≤ T`), any solution of `SolvesTimeDepAdditiveEqOn T a w x₀ γ` satisfies
`γ 0 = x₀`. -/
theorem SolvesTimeDepAdditiveEqOn.apply_zero {T : ℝ} (hT : 0 ≤ T) {a : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    {x₀ : ℝ} {γ : ℝ → ℝ} (hγ : SolvesTimeDepAdditiveEqOn T a w x₀ γ) :
    γ 0 = x₀ := by
  simpa using hγ.2 0 ⟨le_rfl, hT⟩

/-- Restriction of a solution of `SolvesTimeDepAdditiveEqOn` from `[0, T]` to a smaller horizon
`[0, T']` (`T' ≤ T`). -/
theorem SolvesTimeDepAdditiveEqOn.mono_horizon {T : ℝ} {a : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {x₀ : ℝ}
    {γ : ℝ → ℝ} (hγ : SolvesTimeDepAdditiveEqOn T a w x₀ γ) {T' : ℝ} (hT' : T' ≤ T) :
    SolvesTimeDepAdditiveEqOn T' a w x₀ γ :=
  ⟨hγ.1.mono (Icc_subset_Icc_right hT'), fun t ht ↦ hγ.2 t (Icc_subset_Icc_right hT' ht)⟩

private lemma continuousOn_drift_comp {T : ℝ} {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ)) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc 0 T)) :
    ContinuousOn (fun s ↦ a s (γ s)) (Icc 0 T) :=
  ha.comp (continuousOn_id.prodMk hγ) fun _ hs ↦ ⟨hs, mem_univ _⟩

/-- **Quantitative Grönwall stability** for two solutions of `SolvesTimeDepAdditiveEqOn` on `[0, T]`
with possibly different initial states `x₁, x₂`, jointly continuous drifts `a₁, a₂`, and driving
paths `w₁, w₂`: if `a₁` is `L`-Lipschitz in space (`0 ≤ L`) on `[0, T]`, `|a₁ s y - a₂ s y| ≤ δ_a`
on `[0, T] × ℝ`, and `|(w₁ t - w₁ 0) - (w₂ t - w₂ 0)| ≤ δ_w` on `[0, T]`, then for all
`t ∈ [0, T]`, `|γ₁ t - γ₂ t| ≤ (|x₁ - x₂| + δ_a * T + δ_w) * exp (L * t)`. -/
theorem abs_sub_le_of_solvesTimeDepAdditiveEqOn {T L δ_a δ_w : ℝ} (hL : 0 ≤ L)
    {a₁ a₂ : ℝ → ℝ → ℝ}
    (ha₁ : ContinuousOn (Function.uncurry a₁) (Icc 0 T ×ˢ univ))
    (ha₂ : ContinuousOn (Function.uncurry a₂) (Icc 0 T ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T, ∀ y z, |a₁ s y - a₁ s z| ≤ L * |y - z|)
    (hpert : ∀ s ∈ Icc 0 T, ∀ y, |a₁ s y - a₂ s y| ≤ δ_a)
    {w₁ w₂ : ℝ → ℝ}
    (hw : ∀ t ∈ Icc 0 T, |(w₁ t - w₁ 0) - (w₂ t - w₂ 0)| ≤ δ_w)
    {x₁ x₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hγ₁ : SolvesTimeDepAdditiveEqOn T a₁ w₁ x₁ γ₁)
    (hγ₂ : SolvesTimeDepAdditiveEqOn T a₂ w₂ x₂ γ₂) :
    ∀ t ∈ Icc 0 T, |γ₁ t - γ₂ t| ≤ (|x₁ - x₂| + δ_a * T + δ_w) * Real.exp (L * t) := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hδa : 0 ≤ δ_a := (abs_nonneg _).trans (hpert 0 ⟨le_rfl, hT⟩ 0)
  have hcont_diff : ContinuousOn (fun s ↦ |γ₁ s - γ₂ s|) (Icc 0 T) :=
    (hγ₁.1.sub hγ₂.1).abs
  have hc₁ : ContinuousOn (fun s ↦ a₁ s (γ₁ s)) (Icc 0 T) :=
    continuousOn_drift_comp ha₁ hγ₁.1
  have hc₂ : ContinuousOn (fun s ↦ a₂ s (γ₂ s)) (Icc 0 T) :=
    continuousOn_drift_comp ha₂ hγ₂.1
  have hbound : ∀ t ∈ Icc 0 T, |γ₁ t - γ₂ t| ≤
      (|x₁ - x₂| + δ_a * T + δ_w) + L * ∫ s in (0 : ℝ)..t, |γ₁ s - γ₂ s| := by
    intro t ht
    have hsubI : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hi₁ : IntervalIntegrable (fun s ↦ a₁ s (γ₁ s)) volume 0 t :=
      (hc₁.mono hsubI).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun s ↦ a₂ s (γ₂ s)) volume 0 t :=
      (hc₂.mono hsubI).intervalIntegrable
    have hinorm : IntervalIntegrable (fun s ↦ L * |γ₁ s - γ₂ s| + δ_a) volume 0 t :=
      (((hcont_diff.mono hsubI).const_mul L).add continuousOn_const).intervalIntegrable
    have hidiff : γ₁ t - γ₂ t =
        (x₁ - x₂) + ((∫ s in (0 : ℝ)..t, a₁ s (γ₁ s)) - ∫ s in (0 : ℝ)..t, a₂ s (γ₂ s)) +
          ((w₁ t - w₁ 0) - (w₂ t - w₂ 0)) := by
      rw [hγ₁.2 t ht, hγ₂.2 t ht]
      ring
    rw [hidiff, ← intervalIntegral.integral_sub hi₁ hi₂]
    have hint_le : |∫ s in (0 : ℝ)..t, (a₁ s (γ₁ s) - a₂ s (γ₂ s))| ≤
        L * (∫ s in (0 : ℝ)..t, |γ₁ s - γ₂ s|) + δ_a * t := by
      calc |∫ s in (0 : ℝ)..t, (a₁ s (γ₁ s) - a₂ s (γ₂ s))|
          ≤ ∫ s in (0 : ℝ)..t, (L * |γ₁ s - γ₂ s| + δ_a) := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun s hs ↦ ?_)
              hinorm
            have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
            rw [Real.norm_eq_abs]
            calc |a₁ s (γ₁ s) - a₂ s (γ₂ s)|
                = |(a₁ s (γ₁ s) - a₁ s (γ₂ s)) + (a₁ s (γ₂ s) - a₂ s (γ₂ s))| := by
                  congr 1; ring
              _ ≤ |a₁ s (γ₁ s) - a₁ s (γ₂ s)| + |a₁ s (γ₂ s) - a₂ s (γ₂ s)| := abs_add_le _ _
              _ ≤ L * |γ₁ s - γ₂ s| + δ_a := add_le_add (hlip s hsT _ _) (hpert s hsT _)
        _ = L * (∫ s in (0 : ℝ)..t, |γ₁ s - γ₂ s|) + δ_a * t := by
            have hn : IntervalIntegrable (fun s ↦ |γ₁ s - γ₂ s|) volume 0 t :=
              (hcont_diff.mono hsubI).intervalIntegrable
            rw [intervalIntegral.integral_add (hn.const_mul L) intervalIntegrable_const,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
            ring
    have htri₁ : |(x₁ - x₂) + (∫ s in (0 : ℝ)..t, (a₁ s (γ₁ s) - a₂ s (γ₂ s)))| ≤
        |x₁ - x₂| + |∫ s in (0 : ℝ)..t, (a₁ s (γ₁ s) - a₂ s (γ₂ s))| :=
      abs_add_le _ _
    have htri₂ : |(x₁ - x₂) + (∫ s in (0 : ℝ)..t, (a₁ s (γ₁ s) - a₂ s (γ₂ s))) +
        ((w₁ t - w₁ 0) - (w₂ t - w₂ 0))| ≤
        |(x₁ - x₂) + (∫ s in (0 : ℝ)..t, (a₁ s (γ₁ s) - a₂ s (γ₂ s)))| +
          |(w₁ t - w₁ 0) - (w₂ t - w₂ 0)| :=
      abs_add_le _ _
    have hdt : δ_a * t ≤ δ_a * T := mul_le_mul_of_nonneg_left ht.2 hδa
    linarith [hw t ht]
  refine (TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := T)
    (c := |x₁ - x₂| + δ_a * T + δ_w) (K := L) hcont_diff.integrableOn_Icc hL
    (ae_restrict_of_forall_mem measurableSet_Icc hbound) ht₀ (hbound t₀ ht₀)).trans_eq (by simp)

/-- Pathwise uniqueness on `[0, T]` for continuous solutions of `SolvesTimeDepAdditiveEqOn` under
joint continuity of `a` on `[0, T] × ℝ` and uniform spatial Lipschitzness on `[0, T]`. -/
theorem eqOn_of_solvesTimeDepAdditiveEqOn {T L : ℝ} (hL : 0 ≤ L) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T, ∀ y z, |a s y - a s z| ≤ L * |y - z|)
    {w : ℝ → ℝ} {x₀ : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hγ₁ : SolvesTimeDepAdditiveEqOn T a w x₀ γ₁)
    (hγ₂ : SolvesTimeDepAdditiveEqOn T a w x₀ γ₂) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  intro t ht
  have h0 := abs_sub_le_of_solvesTimeDepAdditiveEqOn (δ_a := 0) (δ_w := 0) hL ha ha hlip
    (fun _ _ _ ↦ by simp) (fun _ _ ↦ by simp) hγ₁ hγ₂ t ht
  simp only [sub_self, abs_zero, zero_mul, add_zero] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Uniform exponential growth bound on `[0, T]` for any solution of `SolvesTimeDepAdditiveEqOn`
under `|a s 0| ≤ C₀`, `|a s x - a s y| ≤ L * |x - y|` (`0 ≤ L`), and `|w s - w 0| ≤ M_w` on
`[0, T]`: `|γ t| ≤ (|x₀| + C₀ * T + M_w) * exp (L * t)`. -/
theorem abs_le_of_solvesTimeDepAdditiveEqOn {T C₀ L M_w : ℝ} (hL : 0 ≤ L)
    {a : ℝ → ℝ → ℝ} (ha0 : ∀ s ∈ Icc 0 T, |a s 0| ≤ C₀)
    (hlip : ∀ s ∈ Icc 0 T, ∀ y z, |a s y - a s z| ≤ L * |y - z|)
    {w : ℝ → ℝ} (hw : ∀ s ∈ Icc 0 T, |w s - w 0| ≤ M_w)
    {x₀ : ℝ} {γ : ℝ → ℝ} (hγ : SolvesTimeDepAdditiveEqOn T a w x₀ γ) :
    ∀ t ∈ Icc 0 T, |γ t| ≤ (|x₀| + C₀ * T + M_w) * Real.exp (L * t) := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (ha0 0 ⟨le_rfl, hT⟩)
  have hcont : ContinuousOn (fun s ↦ |γ s|) (Icc 0 T) := hγ.1.abs
  have hbound : ∀ t ∈ Icc 0 T, |γ t| ≤
      (|x₀| + C₀ * T + M_w) + L * ∫ s in (0 : ℝ)..t, |γ s| := by
    intro t ht
    have hsubI : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hn : IntervalIntegrable (fun s ↦ |γ s|) volume 0 t :=
      (hcont.mono hsubI).intervalIntegrable
    have hinorm : IntervalIntegrable (fun s ↦ L * |γ s| + C₀) volume 0 t :=
      (hn.const_mul L).add intervalIntegrable_const
    rw [hγ.2 t ht]
    have hint_le : |∫ s in (0 : ℝ)..t, a s (γ s)| ≤
        L * (∫ s in (0 : ℝ)..t, |γ s|) + C₀ * t := by
      calc |∫ s in (0 : ℝ)..t, a s (γ s)|
          ≤ ∫ s in (0 : ℝ)..t, (L * |γ s| + C₀) := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun s hs ↦ ?_)
              hinorm
            have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
            rw [Real.norm_eq_abs]
            have h1 := hlip s hsT (γ s) 0
            simp only [sub_zero] at h1
            have h2 : |a s (γ s)| - |a s 0| ≤ |a s (γ s) - a s 0| := abs_sub_abs_le_abs_sub _ _
            linarith [ha0 s hsT]
        _ = L * (∫ s in (0 : ℝ)..t, |γ s|) + C₀ * t := by
            rw [intervalIntegral.integral_add (hn.const_mul L) intervalIntegrable_const,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
            ring
    have htri₁ : |x₀ + (∫ s in (0 : ℝ)..t, a s (γ s))| ≤
        |x₀| + |∫ s in (0 : ℝ)..t, a s (γ s)| :=
      abs_add_le _ _
    have htri₂ : |x₀ + (∫ s in (0 : ℝ)..t, a s (γ s)) + (w t - w 0)| ≤
        |x₀ + (∫ s in (0 : ℝ)..t, a s (γ s))| + |w t - w 0| :=
      abs_add_le _ _
    have h0t : C₀ * t ≤ C₀ * T := mul_le_mul_of_nonneg_left ht.2 hC₀
    linarith [hw t ht]
  refine (TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := T)
    (c := |x₀| + C₀ * T + M_w) (K := L) hcont.integrableOn_Icc hL
    (ae_restrict_of_forall_mem measurableSet_Icc hbound) ht₀ (hbound t₀ ht₀)).trans_eq (by simp)

end IntegralEqAndGronwall

/-! ### Section 2: Bielecki contraction on `C(Set.Icc 0 T, ℝ)` and `timeDepAdditiveFlow` -/

section BieleckiContraction

private noncomputable def bieleckiCurve (T : ℝ) (hT : 0 ≤ T) (k x₀ : ℝ) (w : ℝ → ℝ)
    (u : C(Icc (0 : ℝ) T, ℝ)) (s : ℝ) : ℝ :=
  x₀ + (w (projIcc 0 T hT s : ℝ) - w 0) +
    Real.exp (2 * k * (projIcc 0 T hT s : ℝ)) * u (projIcc 0 T hT s)

private lemma continuous_bieleckiCurve (T : ℝ) (hT : 0 ≤ T) (k x₀ : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 T)) (u : C(Icc (0 : ℝ) T, ℝ)) :
    Continuous (bieleckiCurve T hT k x₀ w u) := by
  have hproj : Continuous (fun s ↦ (projIcc 0 T hT s : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hw_comp : Continuous (fun s ↦ w (projIcc 0 T hT s : ℝ)) :=
    hw.comp_continuous hproj fun s ↦ (projIcc 0 T hT s).property
  have hu_comp : Continuous (fun s ↦ u (projIcc 0 T hT s)) :=
    u.continuous.comp continuous_projIcc
  have hexp : Continuous (fun s ↦ Real.exp (2 * k * (projIcc 0 T hT s : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul hproj)
  exact (continuous_const.add (hw_comp.sub continuous_const)).add (hexp.mul hu_comp)

private noncomputable def bieleckiPicardFun (T : ℝ) (hT : 0 ≤ T) (a : ℝ → ℝ → ℝ) (w : ℝ → ℝ)
    (x₀ k : ℝ) (u : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) : ℝ :=
  Real.exp (-(2 * k * (t : ℝ))) *
    ∫ s in (0 : ℝ)..(t : ℝ), a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u s)

private lemma continuous_bieleckiIntegrand (T : ℝ) (hT : 0 ≤ T) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ)) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 T)) (x₀ k : ℝ) (u : C(Icc (0 : ℝ) T, ℝ)) :
    Continuous (fun s ↦ a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u s)) := by
  have hproj : Continuous (fun s ↦ (projIcc 0 T hT s : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hpair : Continuous (fun s ↦ ((projIcc 0 T hT s : ℝ), bieleckiCurve T hT k x₀ w u s)) :=
    hproj.prodMk (continuous_bieleckiCurve T hT k x₀ hw u)
  exact ha.comp_continuous hpair fun s ↦ ⟨(projIcc 0 T hT s).property, mem_univ _⟩

private noncomputable def bieleckiPicardOp (T : ℝ) (hT : 0 ≤ T) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ)) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 T)) (x₀ k : ℝ) :
    C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ) := fun u ↦
  ⟨bieleckiPicardFun T hT a w x₀ k u, by
    have hg := continuous_bieleckiIntegrand T hT ha hw x₀ k u
    have hint : Continuous (fun r : ℝ ↦
        ∫ s in (0 : ℝ)..r, a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u s)) :=
      intervalIntegral.continuous_primitive (fun c d ↦ hg.intervalIntegrable c d) 0
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtypeVal).neg).mul
      (hint.comp continuous_subtypeVal)⟩

private lemma contractingWith_bieleckiPicardOp (T : ℝ) (hT : 0 ≤ T) {L : ℝ} (hL : 0 ≤ L)
    {a : ℝ → ℝ → ℝ} (ha : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) (x₀ : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0)
      (bieleckiPicardOp T hT ha hw x₀ (L + 1)) := by
  let k : ℝ := L + 1
  have hk : 0 < k := by positivity
  have h2k : (0 : ℝ) < 2 * k := by positivity
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast, ContinuousMap.dist_le (by positivity)]
  intro t
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have hg₁ := continuous_bieleckiIntegrand T hT ha hw x₀ k u₁
  have hg₂ := continuous_bieleckiIntegrand T hT ha hw x₀ k u₂
  have hsub_int : |∫ s in (0 : ℝ)..(t : ℝ),
      (a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u₁ s) -
        a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u₂ s))| ≤
      L * dist u₁ u₂ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * k * s) := by
    have hrhs_int : IntervalIntegrable (fun s ↦ L * dist u₁ u₂ * Real.exp (2 * k * s))
        volume 0 (t : ℝ) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
        0 (t : ℝ)
    calc |∫ s in (0 : ℝ)..(t : ℝ),
            (a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u₁ s) -
              a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u₂ s))|
        ≤ ∫ s in (0 : ℝ)..(t : ℝ), L * dist u₁ u₂ * Real.exp (2 * k * s) := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le ht0 (.of_forall fun s hs ↦ ?_)
            hrhs_int
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.property.2⟩
          have hproj_s : projIcc 0 T hT s = ⟨s, hsT⟩ := projIcc_of_mem hT hsT
          rw [Real.norm_eq_abs]
          calc |a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u₁ s) -
                  a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u₂ s)|
              ≤ L * |bieleckiCurve T hT k x₀ w u₁ s - bieleckiCurve T hT k x₀ w u₂ s| :=
                hlip _ (projIcc 0 T hT s).property _ _
            _ = L * (Real.exp (2 * k * s) * |u₁ ⟨s, hsT⟩ - u₂ ⟨s, hsT⟩|) := by
                simp only [bieleckiCurve, hproj_s]
                rw [show x₀ + (w s - w 0) + Real.exp (2 * k * s) * u₁ ⟨s, hsT⟩ -
                    (x₀ + (w s - w 0) + Real.exp (2 * k * s) * u₂ ⟨s, hsT⟩) =
                    Real.exp (2 * k * s) * (u₁ ⟨s, hsT⟩ - u₂ ⟨s, hsT⟩) by ring,
                  abs_mul, abs_of_pos (Real.exp_pos _)]
            _ ≤ L * (Real.exp (2 * k * s) * dist u₁ u₂) := by
                gcongr
                rw [← Real.dist_eq]
                exact ContinuousMap.dist_apply_le_dist (⟨s, hsT⟩ : Icc 0 T)
            _ = L * dist u₁ u₂ * Real.exp (2 * k * s) := by ring
      _ = L * dist u₁ u₂ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * k * s) :=
          intervalIntegral.integral_const_mul _ _
  have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * k * s) ≤
      Real.exp (2 * k * (t : ℝ)) / (2 * k) := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp h2k.ne', integral_exp, mul_zero,
      Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) h2k.le
  rw [Real.dist_eq]
  change |bieleckiPicardFun T hT a w x₀ k u₁ t - bieleckiPicardFun T hT a w x₀ k u₂ t| ≤ _
  rw [bieleckiPicardFun, bieleckiPicardFun, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
    ← intervalIntegral.integral_sub (hg₁.intervalIntegrable 0 (t : ℝ))
      (hg₂.intervalIntegrable 0 (t : ℝ))]
  calc Real.exp (-(2 * k * (t : ℝ))) * |∫ s in (0 : ℝ)..(t : ℝ),
          (a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u₁ s) -
            a (projIcc 0 T hT s : ℝ) (bieleckiCurve T hT k x₀ w u₂ s))|
      ≤ Real.exp (-(2 * k * (t : ℝ))) *
          (L * dist u₁ u₂ * (Real.exp (2 * k * (t : ℝ)) / (2 * k))) := by
        gcongr
        exact hsub_int.trans (mul_le_mul_of_nonneg_left hexp_int (mul_nonneg hL dist_nonneg))
    _ = (L / (2 * k)) * dist u₁ u₂ := by
        rw [Real.exp_neg]
        have hpos : Real.exp (2 * k * (t : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp
    _ ≤ (1 / 2) * dist u₁ u₂ := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        rw [div_le_div_iff₀ h2k zero_lt_two]
        dsimp only [k]
        linarith

/-- Existence of a continuous solution to `SolvesTimeDepAdditiveEqOn T a w x₀` on `[0, T]` (`0 ≤ T`)
when `a` is jointly continuous on `[0, T] × ℝ` and uniformly `L`-Lipschitz in space (`0 ≤ L`) on
`[0, T]`, and `w` is continuous on `[0, T]`. -/
theorem exists_solvesTimeDepAdditiveEqOn {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) (x₀ : ℝ) :
    ∃ γ : ℝ → ℝ, SolvesTimeDepAdditiveEqOn T a w x₀ γ := by
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let op := bieleckiPicardOp T hT ha hw x₀ (L + 1)
  have hcontr := contractingWith_bieleckiPicardOp T hT hL ha hlip hw x₀
  let uStar := hcontr.fixedPoint op
  have hfix : op uStar = uStar := hcontr.fixedPoint_isFixedPt
  let γ : ℝ → ℝ := bieleckiCurve T hT (L + 1) x₀ w uStar
  refine ⟨γ, (continuous_bieleckiCurve T hT (L + 1) x₀ hw uStar).continuousOn, fun t ht ↦ ?_⟩
  have hpt := congrArg (fun f : C(Icc (0 : ℝ) T, ℝ) ↦ f ⟨t, ht⟩) hfix
  change bieleckiPicardFun T hT a w x₀ (L + 1) uStar ⟨t, ht⟩ = uStar ⟨t, ht⟩ at hpt
  have hint_congr : ∫ s in (0 : ℝ)..t, a (projIcc 0 T hT s : ℝ) (γ s) =
      ∫ s in (0 : ℝ)..t, a s (γ s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    simp [projIcc_of_mem hT hsT]
  have hexp_eq : Real.exp (2 * (L + 1) * t) * uStar ⟨t, ht⟩ =
      ∫ s in (0 : ℝ)..t, a s (γ s) := by
    rw [← hpt, bieleckiPicardFun, ← mul_assoc, ← Real.exp_add]
    simp only [add_neg_cancel, Real.exp_zero, one_mul]
    exact hint_congr
  have hγt : γ t = x₀ + (w t - w 0) + Real.exp (2 * (L + 1) * t) * uStar ⟨t, ht⟩ := by
    dsimp only [γ, bieleckiCurve]
    rw [projIcc_of_mem hT ht]
  rw [hγt, hexp_eq]
  ring

end BieleckiContraction

/-! ### Section 3: Canonical `timeDepAdditiveFlow`, causality, stability, and measurability -/

section TimeDepAdditiveFlow

/-- **Pathwise time-dependent additive-noise flow** `timeDepAdditiveFlow T a w x₀ t` solving
`γ(t) = x₀ + (∫₀ᵗ a(s, γ(s)) ds) + (w(t) - w(0))` on `[0, T]` when `0 ≤ T`, `a` is jointly
continuous on `[0, T] × ℝ` and uniformly Lipschitz in space on `[0, T]`, and `w` is continuous on
`[0, T]` (clamped outside `[0, T]` via `projIcc 0 T`, and defaulting to `x₀ + (w t - w 0)` outside
the well-posed domain). -/
noncomputable def timeDepAdditiveFlow (T : ℝ) (a : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x₀ t : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ T ∧ ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) ∧
      ContinuousOn w (Icc 0 T) then
    (exists_solvesTimeDepAdditiveEqOn h.1 h.2.2.1.choose_spec.1 h.2.1
      h.2.2.1.choose_spec.2 h.2.2.2 x₀).choose (projIcc 0 T h.1 t)
  else
    x₀ + (w t - w 0)

/-- Outside the well-posed domain (`0 ≤ T`, joint continuity and uniform spatial Lipschitzness of
`a` on `[0, T]`, continuity of `w` on `[0, T]`), `timeDepAdditiveFlow T a w x₀ t` equals
`x₀ + (w t - w 0)`. -/
theorem timeDepAdditiveFlow_of_not (T : ℝ) (a : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x₀ t : ℝ)
    (h : ¬ (0 ≤ T ∧ ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) ∧
      ContinuousOn w (Icc 0 T))) :
    timeDepAdditiveFlow T a w x₀ t = x₀ + (w t - w 0) := by
  classical
  rw [timeDepAdditiveFlow, dite_eq_right h]

private lemma lip_nonneg_of_Icc {T L : ℝ} (hT : 0 ≤ T) {a : ℝ → ℝ → ℝ}
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) :
    0 ≤ L := by
  simpa using (abs_nonneg (a 0 1 - a 0 0)).trans (ha_lip 0 ⟨le_rfl, hT⟩ 1 0)

/-- Within the well-posed domain, `timeDepAdditiveFlow T a w x₀` solves
`SolvesTimeDepAdditiveEqOn T a w x₀`. -/
theorem solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow {T L : ℝ} (hT : 0 ≤ T) {a : ℝ → ℝ → ℝ}
    (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) (x₀ : ℝ) :
    SolvesTimeDepAdditiveEqOn T a w x₀ (timeDepAdditiveFlow T a w x₀) := by
  classical
  have hL : 0 ≤ L := lip_nonneg_of_Icc hT ha_lip
  have hwp : 0 ≤ T ∧ ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ) ∧
      (∃ L' : ℝ, 0 ≤ L' ∧ ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L' * |x - y|) ∧
      ContinuousOn w (Icc 0 T) :=
    ⟨hT, ha_cont, ⟨L, hL, ha_lip⟩, hw⟩
  let hex := exists_solvesTimeDepAdditiveEqOn hwp.1 hwp.2.2.1.choose_spec.1 hwp.2.1
    hwp.2.2.1.choose_spec.2 hwp.2.2.2 x₀
  let γ := hex.choose
  have hγ : SolvesTimeDepAdditiveEqOn T a w x₀ γ := hex.choose_spec
  have heq : EqOn (timeDepAdditiveFlow T a w x₀) γ (Icc 0 T) := by
    intro t ht
    rw [timeDepAdditiveFlow, dite_eq_left hwp, projIcc_of_mem hwp.1 ht]
  refine ⟨hγ.1.congr heq, fun t ht ↦ ?_⟩
  rw [heq ht, hγ.2 t ht]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [heq ⟨hs.1, hs.2.trans ht.2⟩]

/-- Definitional characterization of `timeDepAdditiveFlow`: on `[0, T]` in the well-posed domain
it satisfies the integral equation, and outside that domain it equals `x₀ + (w t - w 0)`. -/
theorem timeDepAdditiveFlow_def (T : ℝ) (a : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x₀ t : ℝ) :
    (∀ {L : ℝ}, 0 ≤ T → ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ) →
      (∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) → ContinuousOn w (Icc 0 T) →
      t ∈ Icc 0 T →
      timeDepAdditiveFlow T a w x₀ t =
        x₀ + (∫ s in (0 : ℝ)..t, a s (timeDepAdditiveFlow T a w x₀ s)) + (w t - w 0)) ∧
    (¬ (0 ≤ T ∧ ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) ∧
      ContinuousOn w (Icc 0 T)) →
      timeDepAdditiveFlow T a w x₀ t = x₀ + (w t - w 0)) :=
  ⟨fun hT ha_cont ha_lip hw ht ↦
    (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow hT ha_cont ha_lip hw x₀).2 t ht,
   timeDepAdditiveFlow_of_not T a w x₀ t⟩

/-- Initial condition `timeDepAdditiveFlow T a w x₀ 0 = x₀` for all `T`, `a`, `w`, `x₀`. -/
@[simp, grind =]
theorem timeDepAdditiveFlow_zero (T : ℝ) (a : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x₀ : ℝ) :
    timeDepAdditiveFlow T a w x₀ 0 = x₀ := by
  classical
  by_cases hwp : 0 ≤ T ∧ ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) ∧
      ContinuousOn w (Icc 0 T)
  · obtain ⟨hT, ha_cont, ⟨L, _, ha_lip⟩, hw⟩ := hwp
    exact (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow hT ha_cont ha_lip hw x₀).apply_zero hT
  · rw [timeDepAdditiveFlow_of_not T a w x₀ 0 hwp, sub_self, add_zero]

/-- Any continuous solution of `SolvesTimeDepAdditiveEqOn T a w x₀ γ` coincides on `[0, T]` with
`timeDepAdditiveFlow T a w x₀`. -/
theorem eqOn_timeDepAdditiveFlow_of_solvesTimeDepAdditiveEqOn {T L : ℝ} (hT : 0 ≤ T)
    {a : ℝ → ℝ → ℝ} (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) {x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : SolvesTimeDepAdditiveEqOn T a w x₀ γ) :
    EqOn γ (timeDepAdditiveFlow T a w x₀) (Icc 0 T) :=
  eqOn_of_solvesTimeDepAdditiveEqOn (lip_nonneg_of_Icc hT ha_lip) ha_cont ha_lip hγ
    (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow hT ha_cont ha_lip hw x₀)

/-- **Causality of `timeDepAdditiveFlow`**: for `t ≤ T`, the flow on `[0, t]` depends only on the
values of the driving path `w` on `[0, t]`. -/
theorem timeDepAdditiveFlow_congr_on_Icc {T L t : ℝ} (hT : 0 ≤ T) (htT : t ≤ T)
    {a : ℝ → ℝ → ℝ} (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : ContinuousOn w₁ (Icc 0 T)) (hw₂ : ContinuousOn w₂ (Icc 0 T))
    (hw_eq : EqOn w₁ w₂ (Icc 0 t)) (x₀ : ℝ) :
    EqOn (timeDepAdditiveFlow T a w₁ x₀) (timeDepAdditiveFlow T a w₂ x₀) (Icc 0 t) := by
  intro s hs
  have ht0 : 0 ≤ t := hs.1.trans hs.2
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hL : 0 ≤ L := lip_nonneg_of_Icc hT ha_lip
  have hsol₁ :=
    (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow hT ha_cont ha_lip hw₁ x₀).mono_horizon htT
  have hsol₂ :=
    (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow hT ha_cont ha_lip hw₂ x₀).mono_horizon htT
  have h0_mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht0⟩
  have hle := abs_sub_le_of_solvesTimeDepAdditiveEqOn (δ_a := 0) (δ_w := 0) hL
    (ha_cont.mono (prod_mono hsub Subset.rfl)) (ha_cont.mono (prod_mono hsub Subset.rfl))
    (fun r hr ↦ ha_lip r (hsub hr)) (fun _ _ _ ↦ by simp)
    (fun r hr ↦ by simp [hw_eq hr, hw_eq h0_mem]) hsol₁ hsol₂ s hs
  simp only [sub_self, abs_zero, zero_mul, add_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Global sample-path continuity of `timeDepAdditiveFlow T a w x₀` on `ℝ` within the
well-posed domain (via clamping to `[0, T]`). -/
theorem continuous_timeDepAdditiveFlow {T L : ℝ} (hT : 0 ≤ T) {a : ℝ → ℝ → ℝ}
    (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) (x₀ : ℝ) :
    Continuous (timeDepAdditiveFlow T a w x₀) := by
  classical
  have hL : 0 ≤ L := lip_nonneg_of_Icc hT ha_lip
  have hwp : 0 ≤ T ∧ ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ) ∧
      (∃ L' : ℝ, 0 ≤ L' ∧ ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L' * |x - y|) ∧
      ContinuousOn w (Icc 0 T) :=
    ⟨hT, ha_cont, ⟨L, hL, ha_lip⟩, hw⟩
  let hex := exists_solvesTimeDepAdditiveEqOn hwp.1 hwp.2.2.1.choose_spec.1 hwp.2.1
    hwp.2.2.1.choose_spec.2 hwp.2.2.2 x₀
  have heq : timeDepAdditiveFlow T a w x₀ =
      fun t ↦ hex.choose (projIcc 0 T hwp.1 t : ℝ) := by
    ext t
    rw [timeDepAdditiveFlow, dite_eq_left hwp]
  rw [heq]
  exact hex.choose_spec.1.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun t ↦ (projIcc 0 T hwp.1 t).property

/-- **Lipschitz stability of `timeDepAdditiveFlow` in `(x₀, w)` on `[0, T]`**: if
`|(w₁ s - w₁ 0) - (w₂ s - w₂ 0)| ≤ δ_w` for all `s ∈ [0, T]`, then for all `t ∈ [0, T]`,
`|timeDepAdditiveFlow T a w₁ x₁ t - timeDepAdditiveFlow T a w₂ x₂ t| ≤`
`(|x₁ - x₂| + δ_w) * exp (L * t)`. -/
theorem abs_timeDepAdditiveFlow_sub_le {T L δ_w : ℝ} (hT : 0 ≤ T) {a : ℝ → ℝ → ℝ}
    (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : ContinuousOn w₁ (Icc 0 T)) (hw₂ : ContinuousOn w₂ (Icc 0 T))
    (hw : ∀ s ∈ Icc 0 T, |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)| ≤ δ_w)
    (x₁ x₂ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |timeDepAdditiveFlow T a w₁ x₁ t - timeDepAdditiveFlow T a w₂ x₂ t| ≤
      (|x₁ - x₂| + δ_w) * Real.exp (L * t) := by
  have h := abs_sub_le_of_solvesTimeDepAdditiveEqOn (δ_a := 0) (lip_nonneg_of_Icc hT ha_lip)
    ha_cont ha_cont ha_lip (fun _ _ _ ↦ by simp) hw
    (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow hT ha_cont ha_lip hw₁ x₁)
    (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow hT ha_cont ha_lip hw₂ x₂) t ht
  simpa using h

/-- Uniform exponential growth bound on `[0, T]` for `timeDepAdditiveFlow` under `|a s 0| ≤ C₀`,
`|a s x - a s y| ≤ L * |x - y|`, and `|w s - w 0| ≤ M_w` on `[0, T]`. -/
theorem abs_timeDepAdditiveFlow_le {T C₀ L M_w : ℝ} (hT : 0 ≤ T) {a : ℝ → ℝ → ℝ}
    (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha0 : ∀ s ∈ Icc 0 T, |a s 0| ≤ C₀)
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T))
    (hw_le : ∀ s ∈ Icc 0 T, |w s - w 0| ≤ M_w) (x₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |timeDepAdditiveFlow T a w x₀ t| ≤ (|x₀| + C₀ * T + M_w) * Real.exp (L * t) :=
  abs_le_of_solvesTimeDepAdditiveEqOn (lip_nonneg_of_Icc hT ha_lip) ha0 ha_lip hw_le
    (solvesTimeDepAdditiveEqOn_timeDepAdditiveFlow hT ha_cont ha_lip hw x₀) t ht

/-- Continuity of the induced path-space evaluation map
`C(Set.Icc 0 t, ℝ) → ℝ`, `η ↦ timeDepAdditiveFlow T a (fun s ↦ η (projIcc 0 t ht₀ s)) x₀ t`,
for `0 ≤ t ≤ T`. -/
theorem continuous_timeDepAdditiveFlow_pathMap {T L t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {a : ℝ → ℝ → ℝ} (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) (x₀ : ℝ) :
    Continuous (fun η : C(Icc (0 : ℝ) t, ℝ) ↦
      timeDepAdditiveFlow T a (fun s ↦ η (projIcc 0 t ht0 s)) x₀ t) := by
  have hT : 0 ≤ T := ht0.trans htT
  have hL : 0 ≤ L := lip_nonneg_of_Icc hT ha_lip
  let K : ℝ≥0 := ⟨2 * Real.exp (L * t), by positivity⟩
  refine LipschitzWith.continuous (K := K) (lipschitzWith_iff_dist_le_mul.mpr fun η₁ η₂ ↦ ?_)
  have hw₁ : ContinuousOn (fun s ↦ η₁ (projIcc 0 t ht0 s)) (Icc 0 T) :=
    (η₁.continuous.comp continuous_projIcc).continuousOn
  have hw₂ : ContinuousOn (fun s ↦ η₂ (projIcc 0 t ht0 s)) (Icc 0 T) :=
    (η₂.continuous.comp continuous_projIcc).continuousOn
  have hw_le : ∀ s ∈ Icc 0 T,
      |(η₁ (projIcc 0 t ht0 s) - η₁ (projIcc 0 t ht0 0)) -
        (η₂ (projIcc 0 t ht0 s) - η₂ (projIcc 0 t ht0 0))| ≤ 2 * dist η₁ η₂ := by
    intro s _
    have h1 : |η₁ (projIcc 0 t ht0 s) - η₂ (projIcc 0 t ht0 s)| ≤ dist η₁ η₂ := by
      rw [← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist _
    have h2 : |η₁ (projIcc 0 t ht0 0) - η₂ (projIcc 0 t ht0 0)| ≤ dist η₁ η₂ := by
      rw [← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist _
    calc |(η₁ (projIcc 0 t ht0 s) - η₁ (projIcc 0 t ht0 0)) -
            (η₂ (projIcc 0 t ht0 s) - η₂ (projIcc 0 t ht0 0))|
        = |(η₁ (projIcc 0 t ht0 s) - η₂ (projIcc 0 t ht0 s)) -
            (η₁ (projIcc 0 t ht0 0) - η₂ (projIcc 0 t ht0 0))| := by congr 1; ring
      _ ≤ |η₁ (projIcc 0 t ht0 s) - η₂ (projIcc 0 t ht0 s)| +
            |η₁ (projIcc 0 t ht0 0) - η₂ (projIcc 0 t ht0 0)| := abs_sub _ _
      _ ≤ 2 * dist η₁ η₂ := by linarith
  have hstab := abs_timeDepAdditiveFlow_sub_le hT ha_cont ha_lip hw₁ hw₂ hw_le x₀ x₀ ⟨ht0, htT⟩
  simp only [sub_self, abs_zero, zero_add] at hstab
  rw [Real.dist_eq]
  have hK : (K : ℝ) = 2 * Real.exp (L * t) := rfl
  exact hstab.trans_eq (by rw [hK]; ring)

/-- **Filtration measurability (`StronglyMeasurable[ℱ t]`)** of `timeDepAdditiveFlow`: if
`w : ℝ≥0 → Ω → ℝ` is `ℱ`-adapted with continuous sample paths, then for every `t : ℝ≥0` with
`(t : ℝ) ≤ T`, `ω ↦ timeDepAdditiveFlow T a (fun s ↦ w s.toNNReal ω) x₀ t` is
`StronglyMeasurable[ℱ t]`. -/
theorem stronglyMeasurable_timeDepAdditiveFlow {T L : ℝ} {a : ℝ → ℝ → ℝ}
    (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) (x₀ : ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w) (hw_cont : ∀ ω, Continuous (w · ω))
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ timeDepAdditiveFlow T a (fun s ↦ w s.toNNReal ω) x₀ t) := by
  have hT : 0 ≤ T := t.coe_nonneg.trans ht
  let W_path : Ω → C(Icc (0 : ℝ) (t : ℝ), ℝ) := fun ω ↦
    ⟨fun s ↦ w s.val.toNNReal ω,
      (hw_cont ω).comp (continuous_real_toNNReal.comp continuous_subtypeVal)⟩
  have hW_meas : Measurable[ℱ t] W_path := by
    let : MeasurableSpace Ω := ℱ t
    rw [ContinuousMap.measurable_iff_eval]
    intro s
    exact hw_adap.measurable_le (Real.toNNReal_le_iff_le_coe.mpr s.property.2)
  let Φ : C(Icc (0 : ℝ) (t : ℝ), ℝ) → ℝ := fun η ↦
    timeDepAdditiveFlow T a (fun s ↦ η (projIcc 0 (t : ℝ) t.coe_nonneg s)) x₀ t
  have hΦ_cont : Continuous Φ :=
    continuous_timeDepAdditiveFlow_pathMap t.coe_nonneg ht ha_cont ha_lip x₀
  have hcomp : StronglyMeasurable[ℱ t] (fun ω ↦ Φ (W_path ω)) :=
    (hΦ_cont.measurable.comp hW_meas).stronglyMeasurable
  have heq : (fun ω ↦ Φ (W_path ω)) =
      (fun ω ↦ timeDepAdditiveFlow T a (fun s ↦ w s.toNNReal ω) x₀ t) := by
    ext ω
    have hw_ext : ContinuousOn (fun s ↦ W_path ω (projIcc 0 (t : ℝ) t.coe_nonneg s)) (Icc 0 T) :=
      ((W_path ω).continuous.comp continuous_projIcc).continuousOn
    have hw_orig : ContinuousOn (fun s ↦ w s.toNNReal ω) (Icc 0 T) :=
      ((hw_cont ω).comp continuous_real_toNNReal).continuousOn
    have hw_eq : EqOn (fun s ↦ W_path ω (projIcc 0 (t : ℝ) t.coe_nonneg s))
        (fun s ↦ w s.toNNReal ω) (Icc 0 (t : ℝ)) := by
      intro s hs
      simp [W_path, projIcc_of_mem t.coe_nonneg hs]
    exact timeDepAdditiveFlow_congr_on_Icc hT ht ha_cont ha_lip hw_ext hw_orig hw_eq x₀
      ⟨t.coe_nonneg, le_rfl⟩
  rwa [heq] at hcomp

/-- Real-time form of `stronglyMeasurable_timeDepAdditiveFlow`: for `0 ≤ t ≤ T`,
`ω ↦ timeDepAdditiveFlow T a (fun s ↦ w s.toNNReal ω) x₀ t` is
`StronglyMeasurable[ℱ t.toNNReal]`. -/
theorem stronglyMeasurable_timeDepAdditiveFlow_of_nonneg {T L : ℝ} {a : ℝ → ℝ → ℝ}
    (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ s ∈ Icc 0 T, ∀ x y, |a s x - a s y| ≤ L * |x - y|) (x₀ : ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w) (hw_cont : ∀ ω, Continuous (w · ω))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    StronglyMeasurable[ℱ t.toNNReal]
      (fun ω ↦ timeDepAdditiveFlow T a (fun s ↦ w s.toNNReal ω) x₀ t) := by
  simpa [Real.coe_toNNReal t ht0] using
    stronglyMeasurable_timeDepAdditiveFlow ha_cont ha_lip x₀ hw_adap hw_cont
      (t := t.toNNReal) (by rwa [Real.coe_toNNReal t ht0])

end TimeDepAdditiveFlow

/-! ### Section 4: Non-vacuity and nontrivial time-dependent linear ODE witnesses -/

section Witnesses

private lemma solvesTimeDepAdditiveEqOn_linear_timeDep_witness (T x₀ : ℝ) :
    SolvesTimeDepAdditiveEqOn T (fun t x ↦ 2 * t * x) (fun _ ↦ 0) x₀
      (fun t ↦ x₀ * Real.exp (t ^ 2)) := by
  have hcont : Continuous (fun t : ℝ ↦ x₀ * Real.exp (t ^ 2)) := by fun_prop
  refine ⟨hcont.continuousOn, fun t _ ↦ ?_⟩
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ x₀ * Real.exp (r ^ 2))
      (2 * s * (x₀ * Real.exp (s ^ 2))) s := by
    intro s
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2)) (Real.exp (s ^ 2) * (2 * s)) s :=
      hsq.exp
    simpa [mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul x₀
  have hint_cont : Continuous (fun s : ℝ ↦ 2 * s * (x₀ * Real.exp (s ^ 2))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hint_cont.intervalIntegrable 0 t)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, mul_one,
    sub_self, add_zero]
  ring

private lemma timeDepAdditiveFlow_linear_timeDep_witness {T : ℝ} (hT : 0 ≤ T) (x₀ : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    timeDepAdditiveFlow T (fun t x ↦ 2 * t * x) (fun _ ↦ 0) x₀ t = x₀ * Real.exp (t ^ 2) := by
  have ha_cont : ContinuousOn (Function.uncurry fun t x : ℝ ↦ 2 * t * x) (Icc 0 T ×ˢ univ) := by
    have hc : Continuous (Function.uncurry fun t x : ℝ ↦ 2 * t * x) := by fun_prop
    exact hc.continuousOn
  have ha_lip : ∀ s ∈ Icc 0 T, ∀ x y : ℝ, |2 * s * x - 2 * s * y| ≤ (2 * T) * |x - y| := by
    intro s hs x y
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (mul_nonneg zero_le_two hs.1)]
    exact mul_le_mul_of_nonneg_left hs.2 zero_le_two
  exact (eqOn_timeDepAdditiveFlow_of_solvesTimeDepAdditiveEqOn hT ha_cont ha_lip
    continuousOn_const (solvesTimeDepAdditiveEqOn_linear_timeDep_witness T x₀) ht).symm

example : timeDepAdditiveFlow 1 (fun t x ↦ 2 * t * x) (fun _ ↦ 0) 1 1 = Real.exp 1 := by
  simpa using timeDepAdditiveFlow_linear_timeDep_witness zero_le_one 1 ⟨zero_le_one, le_rfl⟩

/-- Non-vacuity positive and negative witnesses for `SolvesTimeDepAdditiveEqOn` on a positive
horizon `T > 0`. -/
theorem exists_solvesTimeDepAdditiveEqOn_and_not :
    ∃ (T : ℝ) (a : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x₀ : ℝ) (γ₁ γ₂ : ℝ → ℝ),
      0 < T ∧ SolvesTimeDepAdditiveEqOn T a w x₀ γ₁ ∧
        ¬ SolvesTimeDepAdditiveEqOn T a w x₀ γ₂ := by
  refine ⟨1, fun t x ↦ 2 * t * x, fun _ ↦ 0, 1, fun t ↦ 1 * Real.exp (t ^ 2), fun _ ↦ 0,
    zero_lt_one, solvesTimeDepAdditiveEqOn_linear_timeDep_witness 1 1, fun h ↦ ?_⟩
  have h0 := h.apply_zero zero_le_one
  norm_num at h0

end Witnesses

end PaperLib.ProbabilityTheory
