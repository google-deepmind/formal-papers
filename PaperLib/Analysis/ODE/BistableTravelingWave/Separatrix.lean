/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import PaperLib.Analysis.ODE.DampedOscillation

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

/-!
# Hyperbolic Saddle Separatrices and Phase-Velocity Comparison

Planar hyperbolic saddle separatrix theory for `-u'' - c u' = f(u)` associated with `C¹`
nonlinearities (in particular globally Lipschitz `ODE.IsAlleeBistableNonlinearity f η`), built on
`TauCeti.Analysis.ODE.LyapunovPerron.VectorField`, `BistableTravelingWave.Basic`, and
`DampedOscillation`.

## Main declarations

* **Saddle branches & reflection**: `ODE.IsUnstableSaddleBranch`, `ODE.IsStableSaddleBranch`,
  `ODE.reflectBistable`, `ODE.reflectWave`, `ODE.isDampedSecondOrderSolution_reflectWave_iff`,
  `ODE.isAlleeBistableNonlinearity_reflectBistable_iff`,
  `ODE.isUnstableSaddleBranch_reflectWave_iff`, `ODE.isStableSaddleBranch_reflectWave_iff`,
  `ODE.dampedRoot1_neg_eq_neg_dampedRoot2`, `ODE.dampedPotential_reflectBistable`.
* **Existence, asymptotics & uniqueness up to shift**:
  `ODE.tendsto_deriv_div_of_isUnstableSaddleBranch`,
  `ODE.tendsto_deriv_div_one_sub_of_isStableSaddleBranch`,
  `ODE.exists_isUnstableSaddleBranch_of_deriv_neg`,
  `ODE.exists_isUnstableSaddleBranch_of_lipschitz`,
  `ODE.exists_unique_shift_of_isUnstableSaddleBranch_of_deriv_neg`,
  `ODE.exists_unique_shift_of_isUnstableSaddleBranch`,
  `ODE.exists_isStableSaddleBranch_of_lipschitz`, `ODE.exists_unique_shift_of_isStableSaddleBranch`.
* **Phase-velocity & damping comparison**: `ODE.saddleRisingDomain`, `ODE.phaseVelocityProfile`,
  `ODE.phaseVelocityProfile_eq_deriv`, `ODE.phaseVelocityProfile_pos`,
  `ODE.phaseVelocityProfile_translate`, `ODE.hasDerivAt_phaseVelocityProfile`,
  `ODE.hasDerivAt_half_sq_phaseVelocityProfile`, `ODE.tendsto_phaseVelocityProfile_zero`,
  `ODE.tendsto_phaseVelocityProfile_div_zero`, `ODE.Ioo_subset_image_saddleRisingDomain_of_allee`,
  `ODE.phaseVelocity_lt_of_damping_lt`, `ODE.phaseVelocity_sub_le_of_damping_lt`,
  `ODE.abs_sub_phaseVelocity_le`.
* **Energy, confinement & zero-crossing**: `ODE.exists_unique_dampedPotential_eq_zero`,
  `ODE.dampedPotential_lt_dampedPotential_one`,
  `ODE.dampedMechanicalEnergy_lt_zero_of_isUnstableSaddleBranch`,
  `ODE.dichotomy_of_isUnstableSaddleBranch_zero`, `ODE.strictMono_of_isStableSaddleBranch`,
  `ODE.exists_zero_crossing_of_isStableSaddleBranch`, `ODE.not_forall_pos_of_isStableSaddleBranch`.
* **Witnesses**: `ODE.isUnstableSaddleBranch_huxleyWave`, `ODE.isStableSaddleBranch_huxleyWave`,
  `ODE.saddleRisingDomain_huxleyWave`, `ODE.phaseVelocityProfile_huxleyWave`,
  `ODE.exists_saddleBranch_witness_and_counterexamples`.

## References

* Daria Bolbot, Dimitrios Mitsotakis, Athanasios E. Tzavaras, *Dispersive shocks in
  diffusive-dispersive approximations of elasticity and quantum-hydrodynamics*, arXiv:2301.00197
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

noncomputable section

namespace ODE

/-! ### 1. Saddle Branch Predicates and Reflection Symmetry -/
section SaddleBranches
private lemma deriv_shift {u : ℝ → ℝ} (hu : Differentiable ℝ u) (τ : ℝ) :
    deriv (fun s ↦ u (s + τ)) = fun s ↦ deriv u (s + τ) :=
  funext fun s ↦ by
    simpa [Function.comp_def] using
      ((hu (s + τ)).hasDerivAt.comp s ((hasDerivAt_id s).add_const τ)).deriv

/-- A global solution `u` of `-u'' - c u' = f(u)` is a **positive unstable saddle branch** at
`(0, 0)` if `(u(s), u'(s)) → (0, 0)` as `s → -∞` and `0 < u s ∧ 0 < deriv u s` on `(-∞, s₀]`. -/
def IsUnstableSaddleBranch (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) : Prop :=
  IsDampedSecondOrderSolution f c u ∧ Tendsto u atBot (𝓝 0) ∧
    Tendsto (deriv u) atBot (𝓝 0) ∧ ∃ s₀ : ℝ, ∀ s ≤ s₀, 0 < u s ∧ 0 < deriv u s

theorem isUnstableSaddleBranch_def (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    IsUnstableSaddleBranch f c u =
      (IsDampedSecondOrderSolution f c u ∧ Tendsto u atBot (𝓝 0) ∧
        Tendsto (deriv u) atBot (𝓝 0) ∧ ∃ s₀ : ℝ, ∀ s ≤ s₀, 0 < u s ∧ 0 < deriv u s) := rfl

@[simp, grind =] theorem isUnstableSaddleBranch_iff {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    IsUnstableSaddleBranch f c u ↔
      IsDampedSecondOrderSolution f c u ∧ Tendsto u atBot (𝓝 0) ∧
        Tendsto (deriv u) atBot (𝓝 0) ∧ ∃ s₀ : ℝ, ∀ s ≤ s₀, 0 < u s ∧ 0 < deriv u s := Iff.rfl
namespace IsUnstableSaddleBranch
variable {f g : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
theorem sol (hu : IsUnstableSaddleBranch f c u) : IsDampedSecondOrderSolution f c u := hu.1

theorem tendsto_atBot (hu : IsUnstableSaddleBranch f c u) : Tendsto u atBot (𝓝 0) := hu.2.1

theorem tendsto_deriv_atBot (hu : IsUnstableSaddleBranch f c u) :
    Tendsto (deriv u) atBot (𝓝 0) := hu.2.2.1

theorem exists_pos_tail (hu : IsUnstableSaddleBranch f c u) :
    ∃ s₀ : ℝ, ∀ s ≤ s₀, 0 < u s ∧ 0 < deriv u s := hu.2.2.2

/-- Horizontal translation preserves `IsUnstableSaddleBranch`. -/
theorem translate (hu : IsUnstableSaddleBranch f c u) (τ : ℝ) :
    IsUnstableSaddleBranch f c (fun s ↦ u (s + τ)) := by
  have hdeq := deriv_shift hu.sol.differentiable τ; obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail
  refine ⟨hu.sol.translate τ, hu.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    by rw [hdeq]; exact hu.tendsto_deriv_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    s₀ - τ, fun s hs ↦ by rw [hdeq]; exact hs₀ (s + τ) (by linarith)⟩

/-- Congruence of `IsUnstableSaddleBranch` when `f` and `g` agree on a set containing `range u`. -/
theorem congr_of_mem (hu : IsUnstableSaddleBranch f c u) {S : Set ℝ}
    (hS : ∀ s, u s ∈ S) (hfg : EqOn f g S) : IsUnstableSaddleBranch g c u :=
  ⟨hu.sol.congr_of_mem hS hfg, hu.tendsto_atBot, hu.tendsto_deriv_atBot, hu.exists_pos_tail⟩

/-- An unstable saddle branch is strictly increasing on any left half-line where `deriv u > 0`. -/
theorem strictMonoOn_tail (hu : IsUnstableSaddleBranch f c u) {s₀ : ℝ}
    (hpos : ∀ s ≤ s₀, 0 < deriv u s) : StrictMonoOn u (Iic s₀) :=
  strictMonoOn_of_deriv_pos (convex_Iic s₀) hu.sol.continuous.continuousOn fun s hs ↦
    hpos s (interior_subset hs)
end IsUnstableSaddleBranch
/-- A global solution `u` of `-u'' - c u' = f(u)` is a **positive stable saddle branch** at
`(1, 0)` if `(u(s), u'(s)) → (1, 0)` as `s → +∞` and `u s < 1 ∧ 0 < deriv u s` on `[s₀, +∞)`. -/
def IsStableSaddleBranch (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) : Prop :=
  IsDampedSecondOrderSolution f c u ∧ Tendsto u atTop (𝓝 1) ∧
    Tendsto (deriv u) atTop (𝓝 0) ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀, u s < 1 ∧ 0 < deriv u s

theorem isStableSaddleBranch_def (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    IsStableSaddleBranch f c u =
      (IsDampedSecondOrderSolution f c u ∧ Tendsto u atTop (𝓝 1) ∧
        Tendsto (deriv u) atTop (𝓝 0) ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀, u s < 1 ∧ 0 < deriv u s) := rfl

@[simp, grind =] theorem isStableSaddleBranch_iff {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    IsStableSaddleBranch f c u ↔
      IsDampedSecondOrderSolution f c u ∧ Tendsto u atTop (𝓝 1) ∧
        Tendsto (deriv u) atTop (𝓝 0) ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀, u s < 1 ∧ 0 < deriv u s := Iff.rfl
namespace IsStableSaddleBranch
variable {f g : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
theorem sol (hu : IsStableSaddleBranch f c u) : IsDampedSecondOrderSolution f c u := hu.1

theorem tendsto_atTop (hu : IsStableSaddleBranch f c u) : Tendsto u atTop (𝓝 1) := hu.2.1

theorem tendsto_deriv_atTop (hu : IsStableSaddleBranch f c u) :
    Tendsto (deriv u) atTop (𝓝 0) := hu.2.2.1

theorem exists_lt_one_tail (hu : IsStableSaddleBranch f c u) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, u s < 1 ∧ 0 < deriv u s := hu.2.2.2

/-- Horizontal translation preserves `IsStableSaddleBranch`. -/
theorem translate (hu : IsStableSaddleBranch f c u) (τ : ℝ) :
    IsStableSaddleBranch f c (fun s ↦ u (s + τ)) := by
  have hdeq := deriv_shift hu.sol.differentiable τ; obtain ⟨s₀, hs₀⟩ := hu.exists_lt_one_tail
  refine ⟨hu.sol.translate τ, hu.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds),
    by rw [hdeq]; exact hu.tendsto_deriv_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds),
    s₀ - τ, fun s hs ↦ by rw [hdeq]; exact hs₀ (s + τ) (by linarith)⟩

/-- Congruence of `IsStableSaddleBranch` when `f` and `g` agree on a set containing `range u`. -/
theorem congr_of_mem (hu : IsStableSaddleBranch f c u) {S : Set ℝ}
    (hS : ∀ s, u s ∈ S) (hfg : EqOn f g S) : IsStableSaddleBranch g c u :=
  ⟨hu.sol.congr_of_mem hS hfg, hu.tendsto_atTop, hu.tendsto_deriv_atTop, hu.exists_lt_one_tail⟩
end IsStableSaddleBranch
/-- Dual bistable nonlinearity `u ↦ -f (1 - u)` exchanging the saddles `(0, 0)` and `(1, 0)`. -/
def reflectBistable (f : ℝ → ℝ) (u : ℝ) : ℝ := -f (1 - u)

theorem reflectBistable_def (f : ℝ → ℝ) : reflectBistable f = fun u ↦ -f (1 - u) := rfl

@[simp, grind =] theorem reflectBistable_apply (f : ℝ → ℝ) (u : ℝ) :
    reflectBistable f u = -f (1 - u) := rfl

@[simp] theorem reflectBistable_reflectBistable (f : ℝ → ℝ) :
    reflectBistable (reflectBistable f) = f := funext fun u ↦ by simp [reflectBistable_apply]

/-- Dual wave profile `s ↦ 1 - u (-s)` reversing state and spatial direction. -/
def reflectWave (u : ℝ → ℝ) (s : ℝ) : ℝ := 1 - u (-s)

theorem reflectWave_def (u : ℝ → ℝ) : reflectWave u = fun s ↦ 1 - u (-s) := rfl

@[simp, grind =] theorem reflectWave_apply (u : ℝ → ℝ) (s : ℝ) :
    reflectWave u s = 1 - u (-s) := rfl

@[simp] theorem reflectWave_reflectWave (u : ℝ → ℝ) :
    reflectWave (reflectWave u) = u := funext fun s ↦ by simp [reflectWave_apply]

/-- Derivative of `reflectBistable f`: `(reflectBistable f)' u = f' (1 - u)`. -/
theorem hasDerivAt_reflectBistable {f : ℝ → ℝ} {u d : ℝ} (h : HasDerivAt f d (1 - u)) :
    HasDerivAt (reflectBistable f) d u := by
  simpa [reflectBistable_def, Function.comp_def] using
    (h.comp u ((hasDerivAt_id u).const_sub 1)).fun_neg

theorem deriv_reflectBistable {f : ℝ → ℝ} {u : ℝ} (hf : DifferentiableAt ℝ f (1 - u)) :
    deriv (reflectBistable f) u = deriv f (1 - u) :=
  (hasDerivAt_reflectBistable hf.hasDerivAt).deriv

/-- Derivative of `reflectWave u`: `(reflectWave u)' s = u' (-s)`. -/
theorem hasDerivAt_reflectWave {u : ℝ → ℝ} {s d : ℝ} (h : HasDerivAt u d (-s)) :
    HasDerivAt (reflectWave u) d s := by
  simpa [reflectWave_def, Function.comp_def] using (h.comp s (hasDerivAt_id s).neg).const_sub 1

theorem deriv_reflectWave {u : ℝ → ℝ} {s : ℝ} (hu : DifferentiableAt ℝ u (-s)) :
    deriv (reflectWave u) s = deriv u (-s) := (hasDerivAt_reflectWave hu.hasDerivAt).deriv

theorem contDiff_reflectBistable {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (reflectBistable f) :=
  reflectBistable_def f ▸ (hf.comp (contDiff_const.sub contDiff_id)).neg

theorem lipschitzWith_reflectBistable_iff {f : ℝ → ℝ} {K : ℝ≥0} :
    LipschitzWith K (reflectBistable f) ↔ LipschitzWith K f := by
  have mp : ∀ {g : ℝ → ℝ}, LipschitzWith K g → LipschitzWith K (reflectBistable g) := fun hg ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h := hg.dist_le_mul (1 - x) (1 - y)
      rw [Real.dist_eq, Real.dist_eq, show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg] at h
      simpa [reflectBistable_apply, Real.dist_eq, sub_neg_eq_add, neg_add_eq_sub,
        abs_sub_comm] using h
  exact ⟨fun h ↦ by simpa using mp h, mp⟩

/-- `reflectBistable` swaps the threshold `η` to `1 - η` and preserves global Allee bistability. -/
theorem isAlleeBistableNonlinearity_reflectBistable_iff {f : ℝ → ℝ} {η : ℝ} :
    IsAlleeBistableNonlinearity (reflectBistable f) (1 - η) ↔ IsAlleeBistableNonlinearity f η := by
  have mp : ∀ {g : ℝ → ℝ} {α : ℝ}, IsAlleeBistableNonlinearity g α →
      IsAlleeBistableNonlinearity (reflectBistable g) (1 - α) := fun {g α} hg ↦ by
    obtain ⟨h0, h1, hcd, hg0, hgα, hg1, hneg, hl, hr, hgt, hd0, hdα, hd1⟩ :=
      isAlleeBistableNonlinearity_iff.mp hg
    have hdiff := hcd.differentiable one_ne_zero; rw [isAlleeBistableNonlinearity_iff]
    refine ⟨by linarith, by linarith, contDiff_reflectBistable hcd,
      by simp [hg1], by simp [hgα], by simp [hg0],
      fun u hu ↦ neg_pos.mpr (hgt (1 - u) (by linarith)),
      fun u hu ↦ neg_lt_zero.mpr (hr (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩),
      fun u hu ↦ neg_pos.mpr (hl (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩),
      fun u hu ↦ neg_lt_zero.mpr (hneg (1 - u) (by linarith)), ?_, ?_, ?_⟩ <;>
      rw [deriv_reflectBistable (hdiff _)] <;> simpa using ‹_›
  exact ⟨fun h ↦ by simpa using mp h, mp⟩

/-- Reflecting `(f, c, u) ↦ (reflectBistable f, -c, reflectWave u)` preserves damped solutions. -/
theorem isDampedSecondOrderSolution_reflectWave_iff {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    IsDampedSecondOrderSolution (reflectBistable f) (-c) (reflectWave u) ↔
      IsDampedSecondOrderSolution f c u := by
  have mp : ∀ {g : ℝ → ℝ} {d : ℝ} {v : ℝ → ℝ}, IsDampedSecondOrderSolution g d v →
      IsDampedSecondOrderSolution (reflectBistable g) (-d) (reflectWave v) := fun {g d v} hv s ↦ by
    rw [show deriv (reflectWave v) = fun x ↦ deriv v (-x) from
      funext fun x ↦ deriv_reflectWave (hv.differentiable (-x))]
    refine ⟨hasDerivAt_reflectWave (hv.hasDerivAt (-s)),
      ((hv.hasDerivAt_deriv (-s)).comp s (hasDerivAt_id s).neg).congr_deriv ?_⟩
    simp only [reflectBistable_apply, reflectWave_apply, sub_sub_cancel]; ring
  exact ⟨fun h ↦ by simpa using mp h, mp⟩

/-- Reflection swaps `IsStableSaddleBranch f c u` and
`IsUnstableSaddleBranch (reflectBistable f) (-c) (reflectWave u)`. -/
theorem isUnstableSaddleBranch_reflectWave_iff {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    IsUnstableSaddleBranch (reflectBistable f) (-c) (reflectWave u) ↔
      IsStableSaddleBranch f c u := by
  constructor
  · intro ⟨hsol, hlim, hdlim, s₀, hs₀⟩
    have hsol' := isDampedSecondOrderSolution_reflectWave_iff.mp hsol
    have hdeq : deriv (reflectWave u) = fun x ↦ deriv u (-x) :=
      funext fun x ↦ deriv_reflectWave (hsol'.differentiable (-x))
    refine ⟨hsol', by simpa [reflectWave_apply] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.comp tendsto_neg_atTop_atBot),
      by rw [hdeq] at hdlim; exact (hdlim.comp tendsto_neg_atTop_atBot).congr fun _ ↦ by simp,
      -s₀, fun s hs ↦ ?_⟩
    have h := hs₀ (-s) (by linarith); rw [reflectWave_apply, hdeq] at h; dsimp only at h
    rw [neg_neg] at h; exact ⟨by linarith [h.1], h.2⟩
  · intro ⟨hsol, hlim, hdlim, s₀, hs₀⟩
    have hdeq : deriv (reflectWave u) = fun x ↦ deriv u (-x) :=
      funext fun x ↦ deriv_reflectWave (hsol.differentiable (-x))
    refine ⟨isDampedSecondOrderSolution_reflectWave_iff.mpr hsol,
      by simpa [reflectWave_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.comp tendsto_neg_atBot_atTop),
      by rw [hdeq]; exact hdlim.comp tendsto_neg_atBot_atTop, -s₀, fun s hs ↦ ?_⟩
    have h := hs₀ (-s) (by linarith); rw [hdeq, reflectWave_apply]; exact ⟨by linarith [h.1], h.2⟩

/-- Dual reflection equivalence exchanging `IsStableSaddleBranch` and `IsUnstableSaddleBranch`. -/
theorem isStableSaddleBranch_reflectWave_iff {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    IsStableSaddleBranch (reflectBistable f) (-c) (reflectWave u) ↔
      IsUnstableSaddleBranch f c u := by
  simpa using (isUnstableSaddleBranch_reflectWave_iff
    (f := reflectBistable f) (c := -c) (u := reflectWave u)).symm

/-- Negating the damping parameter exchanges `dampedRoot1` and `-dampedRoot2`. -/
theorem dampedRoot1_neg_eq_neg_dampedRoot2 (c α : ℝ) :
    dampedRoot1 (-c) α = -dampedRoot2 c α := by
  simp only [dampedRoot1_apply, dampedRoot2_apply, neg_sq]; ring

/-- Potential identity for the reflected nonlinearity:
`dampedPotential (reflectBistable f) u = dampedPotential f (1 - u) - dampedPotential f 1`. -/
theorem dampedPotential_reflectBistable {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    dampedPotential (reflectBistable f) u = dampedPotential f (1 - u) - dampedPotential f 1 := by
  have hL : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt (fun x ↦ dampedPotential f (1 - x) -
      dampedPotential f 1) (reflectBistable f t) t := fun t _ ↦ by
    simpa [reflectBistable_apply, Function.comp_def] using
      ((hasDerivAt_dampedPotential hf (1 - t)).comp t
        ((hasDerivAt_id t).const_sub 1)).sub_const (dampedPotential f 1)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hL
    ((hf.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable 0 u)
  rw [show dampedPotential (reflectBistable f) u = ∫ s in (0 : ℝ)..u, reflectBistable f s from
    congrFun (dampedPotential_def _) u]
  simpa [sub_zero, sub_self] using hI
end SaddleBranches

/-! ### 2. Hyperbolic Saddle Linearization, Existence, Asymptotics, and Uniqueness -/
section HyperbolicSaddle

private def saddleLin (c α₀ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (z.2, -c * z.2 - α₀ * z.1)
      map_add' := fun _ _ ↦ Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add]; ring)
      map_smul' := fun _ _ ↦ Prod.ext rfl
        (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring) }

private def saddleStableProj (c α₀ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let r₁ := dampedRoot1 c α₀; let r₂ := dampedRoot2 c α₀; let d := r₁ - r₂
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ((r₁ * z.1 - z.2) / d, r₂ * ((r₁ * z.1 - z.2) / d))
      map_add' := fun _ _ ↦ by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun _ _ ↦ by
        apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply] <;> ring }

private abbrev saddleUnstableProj (c α₀ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj c α₀

private lemma saddleLin_apply (c α₀ : ℝ) (z : ℝ × ℝ) :
    saddleLin c α₀ z = (z.2, -c * z.2 - α₀ * z.1) := rfl

private lemma saddleStableProj_apply (c α₀ : ℝ) (z : ℝ × ℝ) :
    saddleStableProj c α₀ z = ((dampedRoot1 c α₀ * z.1 - z.2) /
      (dampedRoot1 c α₀ - dampedRoot2 c α₀), dampedRoot2 c α₀ *
        ((dampedRoot1 c α₀ * z.1 - z.2) / (dampedRoot1 c α₀ - dampedRoot2 c α₀))) := rfl

private lemma saddleSubProj_apply {c α₀ : ℝ} (hα : α₀ < 0) (z : ℝ × ℝ) :
    z - saddleStableProj c α₀ z = ((z.2 - dampedRoot2 c α₀ * z.1) /
      (dampedRoot1 c α₀ - dampedRoot2 c α₀), dampedRoot1 c α₀ *
        ((z.2 - dampedRoot2 c α₀ * z.1) / (dampedRoot1 c α₀ - dampedRoot2 c α₀))) := by
  have hd : dampedRoot1 c α₀ - dampedRoot2 c α₀ ≠ 0 :=
    sub_ne_zero.mpr (dampedRoot2_lt_dampedRoot1_of_gt (by nlinarith)).ne'
  rw [saddleStableProj_apply]
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> field_simp [hd] <;> ring

private lemma saddleStableProj_idempotent {c α₀ : ℝ} (hα : α₀ < 0) :
    IsIdempotentElem (saddleStableProj c α₀) := by
  have hd : dampedRoot1 c α₀ - dampedRoot2 c α₀ ≠ 0 :=
    sub_ne_zero.mpr (dampedRoot2_lt_dampedRoot1_of_gt (by nlinarith)).ne'
  apply ContinuousLinearMap.ext; intro z
  change saddleStableProj c α₀ (saddleStableProj c α₀ z) = saddleStableProj c α₀ z
  rw [saddleStableProj_apply, saddleStableProj_apply]
  apply Prod.ext <;> dsimp only <;> field_simp [hd]

private lemma saddleUnstableProj_idempotent {c α₀ : ℝ} (hα : α₀ < 0) (z : ℝ × ℝ) :
    saddleUnstableProj c α₀ (saddleUnstableProj c α₀ z) = saddleUnstableProj c α₀ z := by
  have hP2 : saddleStableProj c α₀ (saddleStableProj c α₀ z) = saddleStableProj c α₀ z :=
    congrArg (fun L ↦ L z) (saddleStableProj_idempotent (c := c) hα).eq
  change (z - saddleStableProj c α₀ z) -
    saddleStableProj c α₀ (z - saddleStableProj c α₀ z) = z - saddleStableProj c α₀ z
  rw [map_sub, hP2]; abel

private lemma saddleLin_apply_stableProj {c α₀ : ℝ} (hα : α₀ < 0) (z : ℝ × ℝ) :
    saddleLin c α₀ (saddleStableProj c α₀ z) = dampedRoot2 c α₀ • saddleStableProj c α₀ z := by
  have hp := dampedRoot2_char_poly (c := c) (α := α₀) (by nlinarith)
  rw [saddleStableProj_apply, saddleLin_apply]
  refine Prod.ext (by simp [smul_eq_mul]) ?_
  simp only [Prod.smul_snd, smul_eq_mul]
  linear_combination -((dampedRoot1 c α₀ * z.1 - z.2) / (dampedRoot1 c α₀ - dampedRoot2 c α₀)) * hp

private lemma saddleLin_apply_unstableProj {c α₀ : ℝ} (hα : α₀ < 0) (z : ℝ × ℝ) :
    saddleLin c α₀ (z - saddleStableProj c α₀ z) =
      dampedRoot1 c α₀ • (z - saddleStableProj c α₀ z) := by
  have hp := dampedRoot1_char_poly (c := c) (α := α₀) (by nlinarith)
  rw [saddleSubProj_apply hα, saddleLin_apply]
  refine Prod.ext (by simp [smul_eq_mul]) ?_
  simp only [Prod.smul_snd, smul_eq_mul]
  linear_combination -((z.2 - dampedRoot2 c α₀ * z.1) / (dampedRoot1 c α₀ - dampedRoot2 c α₀)) * hp

private lemma saddleLin_commute_stableProj {c α₀ : ℝ} (hα : α₀ < 0) :
    Commute (saddleLin c α₀) (saddleStableProj c α₀) := by
  apply ContinuousLinearMap.ext; intro z
  change saddleLin c α₀ (saddleStableProj c α₀ z) = saddleStableProj c α₀ (saddleLin c α₀ z)
  rw [saddleLin_apply_stableProj hα, saddleLin_apply,
    saddleStableProj_apply, saddleStableProj_apply,
    show dampedRoot1 c α₀ * z.2 - (-c * z.2 - α₀ * z.1) =
        dampedRoot2 c α₀ * (dampedRoot1 c α₀ * z.1 - z.2) by
      linear_combination z.2 * dampedRoot1_add_dampedRoot2 c α₀ -
        z.1 * dampedRoot1_mul_dampedRoot2 (c := c) (α := α₀) (by nlinarith), mul_div_assoc]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

private lemma hasFDerivAt_dampedPlanarField_zero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (c : ℝ) : HasFDerivAt (dampedPlanarField f c) (saddleLin c (deriv f 0)) (0, 0) := by
  have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have h2b : HasFDerivAt (fun z : ℝ × ℝ ↦ f z.1)
      ((deriv f 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    have hL : (ContinuousLinearMap.toSpanSingleton ℝ (deriv f 0)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ) = (deriv f 0) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun z ↦ by simp [smul_eq_mul, mul_comm]
    simpa [Function.comp_def, hL] using
      hf.hasDerivAt.hasFDerivAt.comp (0, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rw [← show (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-c) • ContinuousLinearMap.snd ℝ ℝ ℝ - (deriv f 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
      saddleLin c (deriv f 0) from ContinuousLinearMap.ext fun z ↦ by
        rw [saddleLin_apply]; apply Prod.ext <;> simp [smul_eq_mul]]
  exact h1.prodMk ((h1.const_smul (-c)).sub h2b)

private lemma exp_eigen_bound {A L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K : ℝ≥0} {t r μ : ℝ} {z : ℝ × ℝ}
    (heig : A (L z) = r • L z) (hK : ‖L‖ ≤ (K : ℝ)) (hμ : t * r ≤ μ) :
    ‖NormedSpace.exp (t • A) (L z)‖ ≤ K * Real.exp μ * ‖z‖ := by
  have h : (t • A) (L z) = (t * r) • L z := by rw [smul_apply, heig, smul_smul]
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) h, norm_smul,
    ← congrFun Real.exp_eq_exp_ℝ (t * r), Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (t * r) * ‖L z‖ ≤ Real.exp μ * (‖L‖ * ‖z‖) :=
        mul_le_mul (Real.exp_le_exp.mpr hμ) (L.le_opNorm z) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp μ * ((K : ℝ) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
          (Real.exp_pos _).le
    _ = (K : ℝ) * Real.exp μ * ‖z‖ := by ring

private structure SaddleUnstableChart (f : ℝ → ℝ) (c : ℝ) where
  (r : ℝ) (hr : 0 < r) (ρ : ℝ) (hρ : 0 < ρ) (g : (ℝ × ℝ) → (ℝ × ℝ)) (hg0 : g 0 = 0)
  hg' : HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0
  hQg : ∀ z, saddleUnstableProj c (deriv f 0) (g z) = 0
  hset : {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (fun _ w ↦ dampedPlanarField f c w) (Iic 0) ∧
      y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧
      ‖z - saddleStableProj c (deriv f 0) z‖ ≤ ρ} =
    (fun z ↦ z + g z) '' (Set.range (saddleUnstableProj c (deriv f 0)) ∩ closedBall 0 ρ)
  htend : ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ dampedPlanarField f c w) (Iic 0) →
    MapsTo y (Iic 0) (closedBall 0 r) → Tendsto y atBot (𝓝 0)

private lemma exists_saddleUnstableChart {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0) (c : ℝ) : Nonempty (SaddleUnstableChart f c) := by
  set α₀ := deriv f 0; set A := saddleLin c α₀; set P := saddleStableProj c α₀
  set Q := saddleUnstableProj c α₀; set r₁ := dampedRoot1 c α₀; set r₂ := dampedRoot2 c α₀
  have hr₁ : 0 < r₁ := dampedRoot1_pos_of_neg c hd0
  have hr₂ : r₂ < 0 := dampedRoot2_neg_of_neg c hd0
  let α : ℝ≥0 := ⟨min r₁ (-r₂), le_min hr₁.le (neg_nonneg.mpr hr₂.le)⟩
  let K : ℝ≥0 := max ‖P‖₊ ‖Q‖₊
  have hs : ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • A) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖ := fun t ht z ↦
    exp_eigen_bound (saddleLin_apply_stableProj hd0 z) (by exact_mod_cast le_max_left ‖P‖₊ ‖Q‖₊)
      (by have : (α : ℝ) ≤ -r₂ := min_le_right r₁ (-r₂); nlinarith)
  have hu : ∀ t : ℝ, t ≤ 0 → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • A) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖ := fun t ht z ↦
    exp_eigen_bound (L := Q) (saddleLin_apply_unstableProj hd0 z)
      (by exact_mod_cast le_max_right ‖P‖₊ ‖Q‖₊)
      (by have : (α : ℝ) ≤ r₁ := min_le_left r₁ (-r₂); nlinarith)
  have hcdV : ContDiffAt ℝ 1 (dampedPlanarField f c) (0, 0) := dampedPlanarField_def f c ▸
    (contDiff_snd.prodMk ((contDiff_const.mul contDiff_snd).sub (hf.comp contDiff_fst))).contDiffAt
  obtain ⟨r, hr, _, ρ, hρ, g, _, _, hg0, hg', _, hQg, _, hset, htend⟩ :=
    ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt A P hs hu
      (NNReal.coe_pos.mp (lt_min hr₁ (neg_pos.mpr hr₂))) (saddleStableProj_idempotent hd0)
      (saddleLin_commute_stableProj hd0) le_rfl hcdV (by simp [dampedPlanarField_apply, hf0])
      (hasFDerivAt_dampedPlanarField_zero (hf.differentiable one_ne_zero 0) c) zero_lt_one
  have hshift : (fun (_ : ℝ) (w : ℝ × ℝ) ↦ dampedPlanarField f c ((0, 0) + w)) =
      fun (_ : ℝ) w ↦ dampedPlanarField f c w := by ext _ w <;> simp
  rw [hshift] at hset htend; exact ⟨⟨r, hr, ρ, hρ, g, hg0, hg', hQg, hset, htend⟩⟩

private lemma SaddleUnstableChart.graph_eq_of_mem {f : ℝ → ℝ} {c : ℝ}
    (ch : SaddleUnstableChart f c) (hd0 : deriv f 0 < 0) {z : ℝ × ℝ} {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ w ↦ dampedPlanarField f c w) (Iic 0))
    (hy0 : y 0 = z) (hmaps : MapsTo y (Iic 0) (closedBall 0 ch.r))
    (hQbd : ‖z - saddleStableProj c (deriv f 0) z‖ ≤ ch.ρ) :
    z = saddleUnstableProj c (deriv f 0) z + ch.g (saddleUnstableProj c (deriv f 0) z) := by
  let Q := saddleUnstableProj c (deriv f 0)
  have hmem : z ∈ (fun w ↦ w + ch.g w) '' (Set.range Q ∩ closedBall 0 ch.ρ) := by
    rw [← ch.hset]; exact ⟨⟨y, hy, hy0, hmaps⟩, hQbd⟩
  obtain ⟨_, ⟨⟨v, rfl⟩, _⟩, hw⟩ := hmem
  have hQv : Q z = Q v := by
    rw [← hw, map_add, ch.hQg, add_zero]; exact saddleUnstableProj_idempotent hd0 v
  calc z = Q v + ch.g (Q v) := hw.symm
    _ = Q z + ch.g (Q z) := by rw [← hQv]

private lemma SaddleUnstableChart.unstable_tail_on_graph {f : ℝ → ℝ} {c : ℝ}
    (ch : SaddleUnstableChart f c) (hd0 : deriv f 0 < 0) {u : ℝ → ℝ}
    (hu : IsUnstableSaddleBranch f c u) :
    ∃ s₁ : ℝ, ∀ s ≤ s₁, 0 < u s ∧ 0 < deriv u s ∧ (u s, deriv u s) =
      saddleUnstableProj c (deriv f 0) (u s, deriv u s) +
        ch.g (saddleUnstableProj c (deriv f 0) (u s, deriv u s)) := by
  let Q := saddleUnstableProj c (deriv f 0); obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail
  have hγ : Tendsto (fun s ↦ (u s, deriv u s)) atBot (𝓝 (0 : ℝ × ℝ)) := by
    simpa [Prod.zero_eq_mk] using hu.tendsto_atBot.prodMk_nhds hu.tendsto_deriv_atBot
  have hQlim : Tendsto (fun s ↦ Q (u s, deriv u s)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using (Q.continuous.tendsto 0).comp hγ
  obtain ⟨s_r, hsr⟩ := eventually_atBot.mp (hγ.eventually (closedBall_mem_nhds 0 ch.hr))
  obtain ⟨s_ρ, hsρ⟩ := eventually_atBot.mp (hQlim.eventually (closedBall_mem_nhds 0 ch.hρ))
  refine ⟨min s₀ (min s_r s_ρ), fun s hs ↦ ?_⟩
  have h0 := hs₀ s (hs.trans (min_le_left _ _))
  refine ⟨h0.1, h0.2, ch.graph_eq_of_mem hd0 (y := fun t ↦ (u (t + s), deriv u (t + s)))
    (fun t _ ↦ by
      have ht := (hasDerivAt_id t).add_const s
      simpa [Function.comp_def, dampedPlanarField_apply] using
        (((hu.sol.hasDerivAt (t + s)).comp t ht).prodMk
          ((hu.sol.hasDerivAt_deriv (t + s)).comp t ht)).hasDerivWithinAt)
    (by simp) (fun t ht ↦ hsr (t + s) (by
      have := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
      have : t ≤ 0 := ht; linarith))
    (mem_closedBall_zero_iff.mp (hsρ s (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩

/-- **Asymptotic slope of an unstable saddle branch**: for any `f ∈ C¹(ℝ)` with `f(0) = 0` and
`f'(0) < 0`, every unstable saddle branch `u` of `-u'' - c u' = f(u)` satisfies
`u'(s) / u(s) → dampedRoot1 c (deriv f 0) > 0` as `s → -∞`. -/
theorem tendsto_deriv_div_of_isUnstableSaddleBranch {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0)
    (hu : IsUnstableSaddleBranch f c u) :
    Tendsto (fun s ↦ deriv u s / u s) atBot (𝓝 (dampedRoot1 c (deriv f 0))) := by
  obtain ⟨ch⟩ := exists_saddleUnstableChart hf hf0 hd0 c
  set r₁ := dampedRoot1 c (deriv f 0); set r₂ := dampedRoot2 c (deriv f 0)
  have hd : 0 < r₁ - r₂ :=
    sub_pos.mpr ((dampedRoot2_neg_of_neg c hd0).trans (dampedRoot1_pos_of_neg c hd0))
  let Q := saddleUnstableProj c (deriv f 0)
  let a : ℝ → ℝ := fun s ↦ (deriv u s - r₂ * u s) / (r₁ - r₂)
  have hQ_eq : ∀ s, Q (u s, deriv u s) = a s • (1, r₁) := fun s ↦ by
    change (u s, deriv u s) - saddleStableProj c (deriv f 0) (u s, deriv u s) = _
    rw [saddleSubProj_apply hd0]; apply Prod.ext <;> simp [a, r₁, r₂, smul_eq_mul, mul_comm]
  obtain ⟨s₁, hs₁⟩ := ch.unstable_tail_on_graph hd0 hu
  have ha_pos : ∀ s ≤ s₁, 0 < a s := fun s hs ↦
    div_pos (by nlinarith [dampedRoot2_neg_of_neg c hd0, (hs₁ s hs).1, (hs₁ s hs).2.1]) hd
  have hQ_lim : Tendsto (fun s ↦ Q (u s, deriv u s)) atBot (𝓝 0) := by
    have hγ : Tendsto (fun s ↦ (u s, deriv u s)) atBot (𝓝 (0 : ℝ × ℝ)) := by
      simpa [Prod.zero_eq_mk] using hu.tendsto_atBot.prodMk_nhds hu.tendsto_deriv_atBot
    simpa [Function.comp_def] using (Q.continuous.tendsto 0).comp hγ
  have hgo : Tendsto (fun s ↦ (a s)⁻¹ • ch.g (a s • (1, r₁))) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hne : (0 : ℝ) < ‖((1 : ℝ), r₁)‖ := norm_pos_iff.mpr (by simp)
    have hbd := ch.hg'.isLittleO.bound (show 0 < ε / (2 * ‖((1 : ℝ), r₁)‖) by positivity)
    filter_upwards [hQ_lim.eventually hbd, eventually_le_atBot s₁] with s hs_b hs
    rw [hQ_eq s, sub_zero, ch.hg0, sub_zero, zero_apply, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos s hs)] at hs_b
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ha_pos s hs)]
    linarith [(mul_le_mul_of_nonneg_left hs_b (inv_nonneg.mpr (ha_pos s hs).le)).trans_eq
      (show (a s)⁻¹ * (ε / (2 * ‖((1 : ℝ), r₁)‖) * (a s * ‖((1 : ℝ), r₁)‖)) = ε / 2 by
        field_simp [(ha_pos s hs).ne', hne.ne'])]
  have h1 : Tendsto (fun s ↦ u s / a s) atBot (𝓝 1) := by
    have hadd : Tendsto (fun s ↦ 1 + ((a s)⁻¹ • ch.g (a s • (1, r₁))).1) atBot (𝓝 1) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).add ((continuous_fst.tendsto (0 : ℝ × ℝ)).comp hgo)
    refine hadd.congr' (eventually_le_atBot s₁ |>.mono fun s hs ↦ ?_)
    have hgr := congrArg Prod.fst (hs₁ s hs).2.2; rw [hQ_eq s] at hgr
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one] at hgr ⊢
    rw [hgr, add_div, div_self (ha_pos s hs).ne', div_eq_inv_mul]
  have h2 : Tendsto (fun s ↦ deriv u s / a s) atBot (𝓝 r₁) := by
    have hadd : Tendsto (fun s ↦ r₁ + ((a s)⁻¹ • ch.g (a s • (1, r₁))).2) atBot (𝓝 r₁) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds (x := r₁)).add ((continuous_snd.tendsto (0 : ℝ × ℝ)).comp hgo)
    refine hadd.congr' (eventually_le_atBot s₁ |>.mono fun s hs ↦ ?_)
    have hgr := congrArg Prod.snd (hs₁ s hs).2.2; rw [hQ_eq s] at hgr
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hgr ⊢
    rw [hgr, add_div, mul_div_cancel_left₀ r₁ (ha_pos s hs).ne', div_eq_inv_mul]
  simpa [div_one] using (h2.div h1 one_ne_zero).congr'
    ((eventually_le_atBot s₁).mono fun s hs ↦ div_div_div_cancel_right₀ (ha_pos s hs).ne' _ _)

/-- **Asymptotic slope of a stable saddle branch** (by reflection symmetry):
`u'(s) / (1 - u(s)) → -dampedRoot2 c (deriv f 1) > 0` as `s → +∞`. -/
theorem tendsto_deriv_div_one_sub_of_isStableSaddleBranch {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf1 : f 1 = 0) (hd1 : deriv f 1 < 0)
    (hu : IsStableSaddleBranch f c u) :
    Tendsto (fun s ↦ deriv u s / (1 - u s)) atTop (𝓝 (-dampedRoot2 c (deriv f 1))) := by
  have hderiv0 : deriv (reflectBistable f) 0 = deriv f 1 := by
    rw [deriv_reflectBistable (hf.differentiable one_ne_zero _), sub_zero]
  have hlim := tendsto_deriv_div_of_isUnstableSaddleBranch (contDiff_reflectBistable hf)
    (by simp [hf1]) (by rw [hderiv0]; exact hd1) (isUnstableSaddleBranch_reflectWave_iff.mpr hu)
  rw [hderiv0, dampedRoot1_neg_eq_neg_dampedRoot2, show deriv (reflectWave u) =
    fun x ↦ deriv u (-x) from funext fun x ↦ deriv_reflectWave (hu.sol.differentiable (-x))] at hlim
  exact (hlim.comp tendsto_neg_atTop_atBot).congr fun s ↦ by simp [reflectWave_apply]

private lemma eqOn_dampedGlobalFlow_of_isIntegralCurveOn_Iic {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : ℝ) {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ w ↦ dampedPlanarField f c w) (Iic 0)) :
    EqOn y (dampedGlobalFlow f hf c (y 0)) (Iic 0) := by
  intro t ht; set γ := dampedGlobalFlow f hf c (y 0); have hsub : Icc t 0 ⊆ Iic 0 := fun _ hx ↦ hx.2
  have hL := lipschitzWith_dampedPlanarField hf c
  have hgr := (TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0) (ε := 0)
    (right_mem_Icc.mpr ht)
    (fun s hs ↦ ((hy s hs.2).mono hsub).fun_sub
      (hasDerivAt_dampedGlobalFlow f hf c (y 0) s).hasDerivWithinAt) (by simp)
    (fun s _ ↦ show ‖dampedPlanarField f c (y s) - dampedPlanarField f c (γ s)‖ ≤
        ((max 1 (‖c‖₊ + K) : ℝ≥0) : ℝ) * ‖y s - γ s‖ + 0 by
      rw [add_zero]; simpa [dist_eq_norm] using hL.dist_le_mul (y s) (γ s))
    t (left_mem_Icc.mpr ht)).trans (TauCeti.gronwallBound_zero_le_mul_exp (by positivity) le_rfl)
  simp only [zero_mul] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Existence of a positive unstable saddle branch** for any `C¹` globally Lipschitz `f` with
`f(0) = 0` and `f'(0) < 0` at **any** damping parameter `c ∈ ℝ`. -/
theorem exists_isUnstableSaddleBranch_of_deriv_neg {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hLip : LipschitzWith K f) (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0)
    (c : ℝ) : ∃ u : ℝ → ℝ, IsUnstableSaddleBranch f c u := by
  obtain ⟨ch⟩ := exists_saddleUnstableChart hf hf0 hd0 c
  set r₁ := dampedRoot1 c (deriv f 0); set r₂ := dampedRoot2 c (deriv f 0)
  have hd : 0 < r₁ - r₂ :=
    sub_pos.mpr ((dampedRoot2_neg_of_neg c hd0).trans (dampedRoot1_pos_of_neg c hd0))
  let e₁ : ℝ × ℝ := (1, r₁); have he₁_pos : 0 < ‖e₁‖ := norm_pos_iff.mpr (by simp [e₁])
  let Q := saddleUnstableProj c (deriv f 0)
  have hQ_smul : ∀ a : ℝ, Q (a • e₁) = a • e₁ := fun a ↦ by
    rw [map_smul]; congr 1
    change e₁ - saddleStableProj c (deriv f 0) e₁ = e₁; rw [saddleSubProj_apply hd0]
    change ((r₁ - r₂ * 1) / (r₁ - r₂), r₁ * ((r₁ - r₂ * 1) / (r₁ - r₂))) = (1, r₁)
    rw [mul_one, div_self hd.ne', mul_one]
  let a₀ : ℝ := ch.ρ / (2 * ‖e₁‖); have ha₀ : 0 < a₀ := div_pos ch.hρ (by positivity)
  have ha₀_bd : ‖a₀ • e₁‖ ≤ ch.ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha₀]; dsimp [a₀]
    rw [show ch.ρ / (2 * ‖e₁‖) * ‖e₁‖ = ch.ρ / 2 by field_simp [he₁_pos.ne']]; linarith [ch.hρ]
  have hz₀_mem : a₀ • e₁ + ch.g (a₀ • e₁) ∈
      (fun z ↦ z + ch.g z) '' (Set.range Q ∩ closedBall 0 ch.ρ) :=
    ⟨a₀ • e₁, ⟨⟨a₀ • e₁, hQ_smul a₀⟩, mem_closedBall_zero_iff.mpr ha₀_bd⟩, rfl⟩
  rw [← ch.hset] at hz₀_mem; obtain ⟨⟨y, hy_ic, hy0, hy_maps⟩, _⟩ := hz₀_mem
  let γ : ℝ → ℝ × ℝ := dampedGlobalFlow f hLip c (y 0)
  have hy_eq : EqOn y γ (Iic 0) := eqOn_dampedGlobalFlow_of_isIntegralCurveOn_Iic hLip c hy_ic
  let u : ℝ → ℝ := fun s ↦ (γ s).1
  have hu_sol := isDampedSecondOrderSolution_dampedGlobalFlow_fst f hLip c (y 0)
  have hdu : ∀ s, deriv u s = (γ s).2 := deriv_dampedGlobalFlow_fst f hLip c (y 0)
  have hγ_lim : Tendsto γ atBot (𝓝 0) := (ch.htend y hy_ic hy_maps).congr'
    ((eventually_le_atBot (0 : ℝ)).mono fun _ ht ↦ hy_eq ht)
  let a : ℝ → ℝ := fun t ↦ ((γ t).2 - r₂ * (γ t).1) / (r₁ - r₂)
  have hQ_γ : ∀ t, Q (γ t) = a t • e₁ := fun t ↦ by
    change γ t - saddleStableProj c (deriv f 0) (γ t) = a t • e₁; rw [saddleSubProj_apply hd0]
    apply Prod.ext <;> simp [a, e₁, r₁, r₂, smul_eq_mul, mul_comm]
  have ha0 : a 0 = a₀ := by
    have hγ0 : γ 0 = a₀ • e₁ + ch.g (a₀ • e₁) := by rw [← hy_eq le_rfl, hy0]
    have hQ0 : Q (γ 0) = a₀ • e₁ := by rw [hγ0, map_add, ch.hQg, add_zero, hQ_smul]
    simpa [e₁] using congrArg Prod.fst ((hQ_γ 0).symm.trans hQ0)
  have hgraph : ∀ t ≤ (0 : ℝ), ‖Q (γ t)‖ ≤ ch.ρ → γ t = a t • e₁ + ch.g (a t • e₁) :=
    fun t ht hbd ↦ by
      have hsub := ch.graph_eq_of_mem hd0 (z := γ t) (y := fun s ↦ γ (s + t))
        (fun s _ ↦ by
          simpa [γ, Function.comp_def, one_smul] using
            ((hasDerivAt_dampedGlobalFlow f hLip c (y 0) (s + t)).scomp s
              ((hasDerivAt_id s).add_const t)).hasDerivWithinAt) (by simp)
        (fun s hs ↦ by
          have hst : s + t ≤ 0 := by have : s ≤ 0 := hs; linarith
          change γ (s + t) ∈ closedBall 0 ch.r; rw [← hy_eq hst]; exact hy_maps hst) hbd
      rwa [hQ_γ t] at hsub
  have ha_ne : ∀ t ≤ (0 : ℝ), a t ≠ 0 := fun t ht hz ↦ by
    have hbd : ‖Q (γ t)‖ ≤ ch.ρ := by rw [hQ_γ t, hz, zero_smul, norm_zero]; exact ch.hρ.le
    have hγz : γ t = 0 := by simpa [hz, ch.hg0] using hgraph t ht hbd
    have hueq : u = fun _ ↦ 0 := eq_of_isDampedSecondOrderSolution hLip hu_sol
      (isDampedSecondOrderSolution_const c hf0) (s₀ := t)
      (by simp [u, hγz]) (by rw [hdu, hγz]; simp)
    have hγ0 : γ 0 = 0 := Prod.ext (congrFun hueq 0) (by rw [← hdu 0, hueq]; simp)
    linarith [show a 0 = 0 by simp [a, hγ0]]
  have ha_cont : Continuous a :=
    ((hu_sol.continuous_deriv.congr hdu).sub (continuous_const.mul hu_sol.continuous)).div_const _
  have ha_pos : ∀ t ≤ (0 : ℝ), 0 < a t := fun t ht ↦ by
    by_contra hle
    obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc ht ha_cont.continuousOn
      ⟨not_lt.mp hle, by rw [ha0]; exact ha₀.le⟩
    exact ha_ne s hs.2 hsa
  have hQ_lim : Tendsto (fun t ↦ Q (γ t)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using (Q.continuous.tendsto 0).comp hγ_lim
  let m₁ : ℝ := min 1 r₁ / 2; have hm₁ : 0 < m₁ := by
    have := dampedRoot1_pos_of_neg c hd0; positivity
  obtain ⟨s_ρ, hs_ρ⟩ := eventually_atBot.mp (hQ_lim.eventually (closedBall_mem_nhds 0 ch.hρ))
  obtain ⟨s_g, hs_g⟩ := eventually_atBot.mp (hQ_lim.eventually
    (ch.hg'.isLittleO.bound (show 0 < m₁ / ‖e₁‖ by positivity)))
  refine ⟨u, hu_sol,
    by simpa [u, Function.comp_def] using (continuous_fst.tendsto (0 : ℝ × ℝ)).comp hγ_lim,
    ?_, min 0 (min s_ρ s_g), fun t ht ↦ ?_⟩
  · rw [show deriv u = fun s ↦ (γ s).2 from funext hdu]
    simpa [Function.comp_def] using (continuous_snd.tendsto (0 : ℝ × ℝ)).comp hγ_lim
  · have ht0 : t ≤ 0 := ht.trans (min_le_left _ _); have hap : 0 < a t := ha_pos t ht0
    have hgr := hgraph t ht0 (mem_closedBall_zero_iff.mp
      (hs_ρ t (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hgb := hs_g t (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hQ_γ t, sub_zero, ch.hg0, sub_zero, zero_apply, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_pos hap] at hgb
    have hga : ‖ch.g (a t • e₁)‖ ≤ m₁ * a t := hgb.trans_eq (by field_simp [he₁_pos.ne'])
    have hu_eq : u t = a t + (ch.g (a t • e₁)).1 := by simpa [u, e₁] using congrArg Prod.fst hgr
    have hdu_eq : deriv u t = a t * r₁ + (ch.g (a t • e₁)).2 := by
      rw [hdu]; simpa [e₁] using congrArg Prod.snd hgr
    have h1 := neg_le_of_abs_le ((le_max_left _ _).trans hga)
    have h2 := neg_le_of_abs_le ((le_max_right _ _).trans hga)
    have : m₁ ≤ 1 / 2 := by dsimp [m₁]; linarith [min_le_left (1 : ℝ) r₁]
    have : m₁ ≤ r₁ / 2 := by dsimp [m₁]; linarith [min_le_right (1 : ℝ) r₁]
    have : 0 < r₁ := dampedRoot1_pos_of_neg c hd0; exact ⟨by nlinarith, by nlinarith⟩

/-- **Existence of an unstable saddle branch** for any globally Lipschitz Allee bistable
nonlinearity `f` at **any** damping parameter `c ∈ ℝ`. -/
theorem exists_isUnstableSaddleBranch_of_lipschitz {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f) (c : ℝ) :
    ∃ u : ℝ → ℝ, IsUnstableSaddleBranch f c u := by
  obtain ⟨_, _, hcd, hf0, _, _, _, _, _, _, hd0, _, _⟩ := isAlleeBistableNonlinearity_iff.mp hf
  exact exists_isUnstableSaddleBranch_of_deriv_neg hcd hLip hf0 hd0 c

/-- **Uniqueness up to unique horizontal shift** of an unstable saddle branch for any `C¹` globally
Lipschitz `f` with `f(0) = 0` and `f'(0) < 0` at **any** `c ∈ ℝ`. -/
theorem exists_unique_shift_of_isUnstableSaddleBranch_of_deriv_neg {f : ℝ → ℝ} {K : ℝ≥0}
    {c : ℝ} {u₁ u₂ : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hLip : LipschitzWith K f)
    (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0)
    (hu₁ : IsUnstableSaddleBranch f c u₁) (hu₂ : IsUnstableSaddleBranch f c u₂) :
    ∃! h : ℝ, ∀ s, u₂ s = u₁ (s + h) := by
  obtain ⟨ch⟩ := exists_saddleUnstableChart hf hf0 hd0 c
  set r₁ := dampedRoot1 c (deriv f 0); set r₂ := dampedRoot2 c (deriv f 0)
  have hr₂ : r₂ < 0 := dampedRoot2_neg_of_neg c hd0
  have hd : 0 < r₁ - r₂ := sub_pos.mpr (hr₂.trans (dampedRoot1_pos_of_neg c hd0))
  obtain ⟨s₁, hs₁⟩ := ch.unstable_tail_on_graph hd0 hu₁
  obtain ⟨s₂, hs₂⟩ := ch.unstable_tail_on_graph hd0 hu₂
  let a₁ : ℝ → ℝ := fun s ↦ (deriv u₁ s - r₂ * u₁ s) / (r₁ - r₂)
  let a₂ : ℝ → ℝ := fun s ↦ (deriv u₂ s - r₂ * u₂ s) / (r₁ - r₂)
  have ha₁_pos : 0 < a₁ s₁ := div_pos (by nlinarith [(hs₁ s₁ le_rfl).1, (hs₁ s₁ le_rfl).2.1]) hd
  have ha₁_lim : Tendsto a₁ atBot (𝓝 0) := by
    simpa [a₁] using (hu₁.tendsto_deriv_atBot.sub
      ((tendsto_const_nhds (x := r₂)).mul hu₁.tendsto_atBot)).div_const (r₁ - r₂)
  have ha₂_lim : Tendsto a₂ atBot (𝓝 0) := by
    simpa [a₂] using (hu₂.tendsto_deriv_atBot.sub
      ((tendsto_const_nhds (x := r₂)).mul hu₂.tendsto_atBot)).div_const (r₁ - r₂)
  obtain ⟨t₂, ht₂_le, ht₂_lt⟩ :=
    ((eventually_le_atBot s₂).and (ha₂_lim.eventually (Iio_mem_nhds ha₁_pos))).exists
  have ha₂_pos : 0 < a₂ t₂ := div_pos (by nlinarith [(hs₂ t₂ ht₂_le).1, (hs₂ t₂ ht₂_le).2.1]) hd
  obtain ⟨tL, htL_le, htL_lt⟩ :=
    ((eventually_le_atBot s₁).and (ha₁_lim.eventually (Iio_mem_nhds ha₂_pos))).exists
  have ha₁_cont : Continuous a₁ :=
    (hu₁.sol.continuous_deriv.sub (continuous_const.mul hu₁.sol.continuous)).div_const (r₁ - r₂)
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc htL_le ha₁_cont.continuousOn
    ⟨htL_lt.le, ht₂_lt.le⟩
  have hQeq : saddleUnstableProj c (deriv f 0) (u₁ t₁, deriv u₁ t₁) =
      saddleUnstableProj c (deriv f 0) (u₂ t₂, deriv u₂ t₂) := by
    change (u₁ t₁, deriv u₁ t₁) - saddleStableProj c (deriv f 0) (u₁ t₁, deriv u₁ t₁) =
      (u₂ t₂, deriv u₂ t₂) - saddleStableProj c (deriv f 0) (u₂ t₂, deriv u₂ t₂)
    rw [saddleSubProj_apply hd0, saddleSubProj_apply hd0]
    exact Prod.ext ht₁_eq (congrArg (r₁ * ·) ht₁_eq)
  have hpair : (u₁ t₁, deriv u₁ t₁) = (u₂ t₂, deriv u₂ t₂) := by
    rw [(hs₁ t₁ ht₁_mem.2).2.2, (hs₂ t₂ ht₂_le).2.2, hQeq]
  have heq : u₂ = fun s ↦ u₁ (s + (t₁ - t₂)) :=
    eq_of_isDampedSecondOrderSolution hLip hu₂.sol (hu₁.sol.translate (t₁ - t₂)) (s₀ := t₂)
      (by simpa [add_sub_cancel] using (congrArg Prod.fst hpair).symm)
      (by rw [deriv_shift hu₁.sol.differentiable (t₁ - t₂)]
          simpa [add_sub_cancel] using (congrArg Prod.snd hpair).symm)
  refine ⟨t₁ - t₂, fun s ↦ congrFun heq s, fun h' hh' ↦ ?_⟩
  by_contra hne; let st := min (s₁ - h') (s₁ - (t₁ - t₂))
  have h1m : st + h' ≤ s₁ := by dsimp [st]; linarith [min_le_left (s₁ - h') (s₁ - (t₁ - t₂))]
  have h2m : st + (t₁ - t₂) ≤ s₁ := by
    dsimp [st]; linarith [min_le_right (s₁ - h') (s₁ - (t₁ - t₂))]
  exact hne (add_left_cancel ((hu₁.strictMonoOn_tail fun s hs ↦ (hs₁ s hs).2.1).injOn h1m h2m
    ((hh' st).symm.trans (congrFun heq st))))

/-- **Uniqueness up to shift** of an unstable saddle branch for any globally Lipschitz Allee
bistable nonlinearity `f` at **any** `c ∈ ℝ`. -/
theorem exists_unique_shift_of_isUnstableSaddleBranch {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0}
    {c : ℝ} {u₁ u₂ : ℝ → ℝ} (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hu₁ : IsUnstableSaddleBranch f c u₁) (hu₂ : IsUnstableSaddleBranch f c u₂) :
    ∃! h : ℝ, ∀ s, u₂ s = u₁ (s + h) := by
  obtain ⟨_, _, hcd, hf0, _, _, _, _, _, _, hd0, _, _⟩ := isAlleeBistableNonlinearity_iff.mp hf
  exact exists_unique_shift_of_isUnstableSaddleBranch_of_deriv_neg hcd hLip hf0 hd0 hu₁ hu₂

/-- **Existence of a stable saddle branch** at `(1, 0)` for any globally Lipschitz Allee bistable
nonlinearity `f` at **any** `c ∈ ℝ` (by reflection symmetry). -/
theorem exists_isStableSaddleBranch_of_lipschitz {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f) (c : ℝ) :
    ∃ u : ℝ → ℝ, IsStableSaddleBranch f c u := by
  obtain ⟨v, hv⟩ := exists_isUnstableSaddleBranch_of_lipschitz
    (isAlleeBistableNonlinearity_reflectBistable_iff.mpr hf)
    (lipschitzWith_reflectBistable_iff.mpr hLip) (-c)
  exact ⟨reflectWave v, isUnstableSaddleBranch_reflectWave_iff.mp (by simpa using hv)⟩

/-- **Uniqueness up to shift** of a stable saddle branch at `(1, 0)` for any globally Lipschitz
Allee bistable nonlinearity `f` at **any** `c ∈ ℝ` (by reflection symmetry). -/
theorem exists_unique_shift_of_isStableSaddleBranch {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0}
    {c : ℝ} {u₁ u₂ : ℝ → ℝ} (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hu₁ : IsStableSaddleBranch f c u₁) (hu₂ : IsStableSaddleBranch f c u₂) :
    ∃! h : ℝ, ∀ s, u₂ s = u₁ (s + h) := by
  obtain ⟨h, hh, huniq⟩ := exists_unique_shift_of_isUnstableSaddleBranch
    (isAlleeBistableNonlinearity_reflectBistable_iff.mpr hf)
    (lipschitzWith_reflectBistable_iff.mpr hLip)
    (isUnstableSaddleBranch_reflectWave_iff.mpr hu₁)
    (isUnstableSaddleBranch_reflectWave_iff.mpr hu₂)
  refine ⟨-h, fun s ↦ ?_, fun h' hh' ↦ ?_⟩
  · have h1 := hh (-s); simp only [reflectWave_apply, neg_neg] at h1
    rw [show -(-s + h) = s + -h by ring] at h1; linarith
  · linarith [huniq (-h') fun s ↦ by simp only [reflectWave_apply]; rw [hh' (-s)]; congr 2; ring]

end HyperbolicSaddle

/-! ### 3. Phase-Velocity Profile and Strict Monotonicity in Damping -/

section PhaseVelocity

/-- The maximal initial rising domain `{s | ∀ t ≤ s, 0 < u t ∧ 0 < deriv u t}` of `u : ℝ → ℝ`. -/
def saddleRisingDomain (u : ℝ → ℝ) : Set ℝ := {s : ℝ | ∀ t ≤ s, 0 < u t ∧ 0 < deriv u t}

theorem saddleRisingDomain_def (u : ℝ → ℝ) :
    saddleRisingDomain u = {s : ℝ | ∀ t ≤ s, 0 < u t ∧ 0 < deriv u t} := rfl

@[simp, grind =] theorem mem_saddleRisingDomain_iff {u : ℝ → ℝ} {s : ℝ} :
    s ∈ saddleRisingDomain u ↔ ∀ t ≤ s, 0 < u t ∧ 0 < deriv u t := Iff.rfl

theorem saddleRisingDomain_lower {u : ℝ → ℝ} {s t : ℝ} (hs : s ∈ saddleRisingDomain u)
    (hts : t ≤ s) : t ∈ saddleRisingDomain u := fun r hr ↦ hs r (hr.trans hts)

/-- Translation equivariance of `saddleRisingDomain`. -/
theorem saddleRisingDomain_translate {u : ℝ → ℝ} (hu : Differentiable ℝ u) (τ s : ℝ) :
    s ∈ saddleRisingDomain (fun x ↦ u (x + τ)) ↔ s + τ ∈ saddleRisingDomain u := by
  rw [mem_saddleRisingDomain_iff, mem_saddleRisingDomain_iff, deriv_shift hu τ]
  exact ⟨fun h t ht ↦ by simpa using h (t - τ) (by linarith), fun h t ht ↦ h (t + τ) (by linarith)⟩

/-- For a continuously differentiable `u`, `saddleRisingDomain u` is open in `ℝ`. -/
theorem isOpen_saddleRisingDomain {u : ℝ → ℝ} (hu : Continuous u) (hdu : Continuous (deriv u)) :
    IsOpen (saddleRisingDomain u) := by
  rw [Metric.isOpen_iff]; intro s hs
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hu.continuousAt (u s) (hs s le_rfl).1
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hdu.continuousAt (deriv u s) (hs s le_rfl).2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr t ht ↦ (le_or_gt t s).elim (hs t) fun hts ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hr
  have hdist : dist t s < min δ₁ δ₂ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]; linarith [le_abs_self (r - s)]
  have hu_t := h1 (hdist.trans_le (min_le_left _ _))
  have hdu_t := h2 (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hu_t hdu_t; exact ⟨by linarith, by linarith⟩

/-- Any differentiable function `u` is strictly increasing on `saddleRisingDomain u`. -/
theorem strictMonoOn_saddleRisingDomain {u : ℝ → ℝ} (hu : Differentiable ℝ u) :
    StrictMonoOn u (saddleRisingDomain u) := fun a _ b hb hab ↦
  strictMonoOn_of_deriv_pos (convex_Icc a b) hu.continuous.continuousOn
    (fun t ht ↦ (hb t (interior_subset ht).2).2)
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

/-- For an unstable saddle branch, `u '' saddleRisingDomain u` is downward-closed in `(0, ∞)`. -/
theorem Ioc_subset_image_saddleRisingDomain {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : IsUnstableSaddleBranch f c u) {x₀ : ℝ} (hx₀ : x₀ ∈ u '' saddleRisingDomain u) :
    Ioc 0 x₀ ⊆ u '' saddleRisingDomain u := by
  obtain ⟨s₀, hs₀, rfl⟩ := hx₀; intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact ⟨s₀, hs₀, rfl⟩
  · obtain ⟨sL, hsL_le, hsL_lt⟩ :=
      ((eventually_le_atBot s₀).and (hu.tendsto_atBot.eventually (Iio_mem_nhds hx.1))).exists
    obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc hsL_le hu.sol.continuous.continuousOn
      ⟨hsL_lt.le, hlt.le⟩
    exact ⟨s, saddleRisingDomain_lower hs₀ hs.2, hsu⟩

/-- The **phase-velocity profile** `p(x) = u'(s)` at the unique `s ∈ saddleRisingDomain u` with
`u(s) = x` (totalized to `0` outside `u '' saddleRisingDomain u`). -/
def phaseVelocityProfile (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  @dite ℝ (∃ s ∈ saddleRisingDomain u, u s = x) (Classical.propDecidable _)
    (fun h ↦ deriv u (Classical.choose h)) (fun _ ↦ 0)

theorem phaseVelocityProfile_def (u : ℝ → ℝ) (x : ℝ) :
    phaseVelocityProfile u x = @dite ℝ (∃ s ∈ saddleRisingDomain u, u s = x)
      (Classical.propDecidable _) (fun h ↦ deriv u (Classical.choose h)) (fun _ ↦ 0) := rfl

/-- Evaluation of `phaseVelocityProfile u` at `u s` for any `s ∈ saddleRisingDomain u`. -/
theorem phaseVelocityProfile_eq_deriv {u : ℝ → ℝ} (hu : Differentiable ℝ u) {s : ℝ}
    (hs : s ∈ saddleRisingDomain u) : phaseVelocityProfile u (u s) = deriv u s := by
  have hex : ∃ t ∈ saddleRisingDomain u, u t = u s := ⟨s, hs, rfl⟩
  rw [phaseVelocityProfile_def, dite_eq_left hex]
  exact congrArg (deriv u) ((strictMonoOn_saddleRisingDomain hu).injOn
    (Classical.choose_spec hex).1 hs (Classical.choose_spec hex).2)

/-- `phaseVelocityProfile u x > 0` for every `x ∈ u '' saddleRisingDomain u`. -/
theorem phaseVelocityProfile_pos {u : ℝ → ℝ} (hu : Differentiable ℝ u) {x : ℝ}
    (hx : x ∈ u '' saddleRisingDomain u) : 0 < phaseVelocityProfile u x := by
  obtain ⟨s, hs, rfl⟩ := hx; rw [phaseVelocityProfile_eq_deriv hu hs]; exact (hs s le_rfl).2

/-- `phaseVelocityProfile` is invariant under horizontal translation of `u`. -/
theorem phaseVelocityProfile_translate {u : ℝ → ℝ} (hu : Differentiable ℝ u) (τ x : ℝ) :
    phaseVelocityProfile (fun s ↦ u (s + τ)) x = phaseVelocityProfile u x := by
  have hiff : (∃ s ∈ saddleRisingDomain (fun t ↦ u (t + τ)), u (s + τ) = x) ↔
      (∃ s ∈ saddleRisingDomain u, u s = x) :=
    ⟨fun ⟨s, hs, hsu⟩ ↦ ⟨s + τ, (saddleRisingDomain_translate hu τ s).mp hs, hsu⟩,
     fun ⟨s, hs, hsu⟩ ↦ ⟨s - τ, (saddleRisingDomain_translate hu τ (s - τ)).mpr (by simpa using hs),
       by simpa using hsu⟩⟩
  by_cases h : ∃ s ∈ saddleRisingDomain u, u s = x
  · obtain ⟨s, hs, rfl⟩ := h
    calc phaseVelocityProfile (fun t ↦ u (t + τ)) (u s)
        = phaseVelocityProfile (fun t ↦ u (t + τ)) (u ((s - τ) + τ)) := by simp
      _ = deriv (fun t ↦ u (t + τ)) (s - τ) := phaseVelocityProfile_eq_deriv
          (hu.comp (differentiable_id.add_const τ))
          ((saddleRisingDomain_translate hu τ (s - τ)).mpr (by simpa using hs))
      _ = phaseVelocityProfile u (u s) := by
          rw [deriv_shift hu τ]; simpa using (phaseVelocityProfile_eq_deriv hu hs).symm
  · rw [phaseVelocityProfile_def, phaseVelocityProfile_def,
      dite_eq_right (hiff.not.mpr h), dite_eq_right h]

/-- First-order phase-plane ODE satisfied by `phaseVelocityProfile u`:
`p'(x) = -c - f(x) / p(x)` at every `x ∈ u '' saddleRisingDomain u`. -/
theorem hasDerivAt_phaseVelocityProfile {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : IsDampedSecondOrderSolution f c u) {x : ℝ} (hx : x ∈ u '' saddleRisingDomain u) :
    HasDerivAt (phaseVelocityProfile u) (-c - f x / phaseVelocityProfile u x) x := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_saddleRisingDomain hu.continuous hu.continuous_deriv) s hs
  have ha_mem : s - ε / 2 ∈ saddleRisingDomain u := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
  have hb_mem : s + ε / 2 ∈ saddleRisingDomain u := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
  have hmono := strictMonoOn_saddleRisingDomain hu.differentiable
  have hu_lt : u (s - ε / 2) < u s ∧ u s < u (s + ε / 2) :=
    ⟨hmono ha_mem hs (by linarith), hmono hs hb_mem (by linarith)⟩
  let inv_u : ℝ → ℝ := fun y ↦ @dite ℝ (∃ t ∈ saddleRisingDomain u, u t = y)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)
  have hinv_mem : ∀ y ∈ Ioo (u (s - ε / 2)) (u (s + ε / 2)),
      inv_u y ∈ saddleRisingDomain u ∧ u (inv_u y) = y := fun y hy ↦ by
    obtain ⟨t, ht_mem, htu⟩ := intermediate_value_Ioo (by linarith : s - ε / 2 ≤ s + ε / 2)
      hu.continuous.continuousOn hy
    have hex : ∃ r ∈ saddleRisingDomain u, u r = y :=
      ⟨t, saddleRisingDomain_lower hb_mem ht_mem.2.le, htu⟩
    dsimp only [inv_u]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hinv_s : inv_u (u s) = s := by
    have hex : ∃ r ∈ saddleRisingDomain u, u r = u s := ⟨s, hs, rfl⟩
    dsimp only [inv_u]; rw [dite_eq_left hex]
    exact hmono.injOn (Classical.choose_spec hex).1 hs (Classical.choose_spec hex).2
  have hinv_cont : ContinuousAt inv_u (u s) := by
    rw [Metric.continuousAt_iff]; intro δ hδ
    let δ' := min (δ / 2) (ε / 2); have hδ' : 0 < δ' := lt_min (half_pos hδ) (half_pos hε)
    have hL : s - δ' ∈ saddleRisingDomain u := saddleRisingDomain_lower hs (by linarith)
    have hR : s + δ' ∈ saddleRisingDomain u :=
      saddleRisingDomain_lower hb_mem (by linarith [min_le_right (δ / 2) (ε / 2)])
    refine ⟨min (u s - u (s - δ')) (u (s + δ') - u s),
      lt_min (sub_pos.mpr (hmono hL hs (by linarith)))
        (sub_pos.mpr (hmono hs hR (by linarith))), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy
    have hlo : u (s - δ') < y := by linarith [min_le_left (u s - u (s - δ')) (u (s + δ') - u s)]
    have hhi : y < u (s + δ') := by linarith [min_le_right (u s - u (s - δ')) (u (s + δ') - u s)]
    have ⟨hd_y, hu_y⟩ := hinv_mem y
      ⟨(hmono.monotoneOn ha_mem hL (by linarith [min_le_right (δ / 2) (ε / 2)])).trans_lt hlo,
        hhi.trans_le (hmono.monotoneOn hR hb_mem (by linarith [min_le_right (δ / 2) (ε / 2)]))⟩
    have := (hmono.lt_iff_lt hL hd_y).mp (by rwa [hu_y])
    have := (hmono.lt_iff_lt hd_y hR).mp (by rwa [hu_y])
    rw [hinv_s, Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_left (δ / 2) (ε / 2)], by linarith [min_le_left (δ / 2) (ε / 2)]⟩
  have hdp : deriv u s ≠ 0 := (hs s le_rfl).2.ne'
  have hinv_deriv : HasDerivAt inv_u (deriv u s)⁻¹ (u s) :=
    HasDerivAt.of_local_left_inverse hinv_cont (by rw [hinv_s]; exact hu.hasDerivAt s) hdp
      (eventually_of_mem (Ioo_mem_nhds hu_lt.1 hu_lt.2) fun y hy ↦ (hinv_mem y hy).2)
  refine (((hu.hasDerivAt_deriv (inv_u (u s))).comp (u s) hinv_deriv).congr_deriv
    (by rw [hinv_s]) |>.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hu_lt.1 hu_lt.2) fun y hy ↦ by
        have ⟨hd_y, hu_y⟩ := hinv_mem y hy
        rw [Function.comp_apply, ← phaseVelocityProfile_eq_deriv hu.differentiable hd_y,
          hu_y])).congr_deriv ?_
  rw [phaseVelocityProfile_eq_deriv hu.differentiable hs]; field_simp [hdp]

/-- Energy-form derivative of `phaseVelocityProfile u`:
`d/dx (p(x)² / 2) = -c * p(x) - f(x)` on `u '' saddleRisingDomain u`. -/
theorem hasDerivAt_half_sq_phaseVelocityProfile {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : IsDampedSecondOrderSolution f c u) {x : ℝ} (hx : x ∈ u '' saddleRisingDomain u) :
    HasDerivAt (fun t ↦ (phaseVelocityProfile u t) ^ 2 / 2)
      (-c * phaseVelocityProfile u x - f x) x := by
  have hp := phaseVelocityProfile_pos hu.differentiable hx
  refine (((hasDerivAt_phaseVelocityProfile hu hx).pow 2).div_const 2).congr_deriv ?_
  field_simp [hp.ne']; ring

private lemma tendsto_phaseVelocity_helper {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : IsUnstableSaddleBranch f c u) {g : ℝ → ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun s ↦ g (u s) (deriv u s)) atBot (𝓝 L)) :
    Tendsto (fun x ↦ g x (phaseVelocityProfile u x)) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hlim ⊢; intro ε hε
  obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail; obtain ⟨s₁, hs₁⟩ := eventually_atBot.mp (hlim ε hε)
  let s_min := min s₀ s₁
  have hs_dom : s_min ∈ saddleRisingDomain u := fun t ht ↦ hs₀ t (ht.trans (min_le_left _ _))
  filter_upwards [Ioo_mem_nhdsGT (hs_dom s_min le_rfl).1] with x hx
  obtain ⟨s, hs, hsu⟩ := Ioc_subset_image_saddleRisingDomain hu ⟨s_min, hs_dom, rfl⟩ ⟨hx.1, hx.2.le⟩
  have hs_le : s ≤ s_min := by
    by_contra hgt
    linarith [strictMonoOn_saddleRisingDomain hu.sol.differentiable hs_dom hs
      (not_le.mp hgt), hsu, hx.2]
  rw [← hsu, phaseVelocityProfile_eq_deriv hu.sol.differentiable hs]
  exact hs₁ s (hs_le.trans (min_le_right _ _))

/-- `phaseVelocityProfile u x → 0` as `x → 0⁺` for any unstable saddle branch `u`. -/
theorem tendsto_phaseVelocityProfile_zero {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : IsUnstableSaddleBranch f c u) : Tendsto (phaseVelocityProfile u) (𝓝[>] 0) (𝓝 0) :=
  tendsto_phaseVelocity_helper hu (g := fun _ p ↦ p) hu.tendsto_deriv_atBot

/-- Asymptotic slope `p(x) / x → dampedRoot1 c (deriv f 0)` as `x → 0⁺`. -/
theorem tendsto_phaseVelocityProfile_div_zero {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0)
    (hu : IsUnstableSaddleBranch f c u) :
    Tendsto (fun x ↦ phaseVelocityProfile u x / x) (𝓝[>] 0) (𝓝 (dampedRoot1 c (deriv f 0))) :=
  tendsto_phaseVelocity_helper hu (g := fun x p ↦ p / x)
    (tendsto_deriv_div_of_isUnstableSaddleBranch hf hf0 hd0 hu)

private lemma Ioo_subset_rising_of_univ {f : ℝ → ℝ} {η c : ℝ} {u : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hu : IsUnstableSaddleBranch f c u)
    (huniv : saddleRisingDomain u = univ) : Ioo 0 η ⊆ u '' saddleRisingDomain u := by
  obtain ⟨_, _, hcd, _, _, _, _, hneg, _, _, _, _, _⟩ := isAlleeBistableNonlinearity_iff.mp hf
  intro x hx; by_contra hnot
  have hmono : StrictMono u := by
    have := strictMonoOn_saddleRisingDomain hu.sol.differentiable
    rwa [huniv, strictMonoOn_univ] at this
  have hlt_x : ∀ s, u s < x := fun s ↦ by
    by_contra hge
    obtain ⟨sL, hsL_le, hsL_lt⟩ :=
      ((eventually_le_atBot s).and (hu.tendsto_atBot.eventually (Iio_mem_nhds hx.1))).exists
    obtain ⟨t, _, htu⟩ := intermediate_value_Icc hsL_le hu.sol.continuous.continuousOn
      ⟨hsL_lt.le, not_lt.mp hge⟩
    exact hnot ⟨t, by rw [huniv]; trivial, htu⟩
  have hu0 : 0 < u 0 := ((by rw [huniv]; trivial : (0 : ℝ) ∈ saddleRisingDomain u) 0 le_rfl).1
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨u 0, left_mem_Icc.mpr (hlt_x 0).le⟩ (hcd.continuous.continuousOn (s := Icc (u 0) x))
  let m : ℝ := -f v₀
  have hm : 0 < m :=
    neg_pos.mpr (hneg v₀ ⟨lt_of_lt_of_le hu0 hv₀_mem.1, lt_of_le_of_lt hv₀_mem.2 hx.2⟩)
  have hmono_g : MonotoneOn (fun t ↦ deriv u t + c * u t - m * t) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((hu.sol.continuous_deriv.add (continuous_const.mul hu.sol.continuous)).sub
        (continuous_const.mul continuous_id)).continuousOn (f' := fun s ↦ -f (u s) - m)
      (fun s _ ↦ (((hu.sol.hasDerivAt_deriv s).add ((hu.sol.hasDerivAt s).const_mul c)).sub
        ((hasDerivAt_id s).const_mul m)).congr_deriv (by ring) |>.hasDerivWithinAt)
      (fun s hs ↦ by
        have hle : f (u s) ≤ f v₀ := hv₀_max ⟨hmono.monotone (interior_subset hs), (hlt_x s).le⟩
        dsimp [m]; linarith)
  have hu_top : Tendsto u atTop (𝓝 (⨆ s, u s)) :=
    tendsto_atTop_ciSup hmono.monotone ⟨x, by rintro _ ⟨s, rfl⟩; exact (hlt_x s).le⟩
  have hseq : ∀ n : ℕ, ∃ ξ ∈ Ioo (n : ℝ) ((n : ℝ) + 1), deriv u ξ = u ((n : ℝ) + 1) - u (n : ℝ) :=
    fun n ↦ by
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u (by linarith : (n : ℝ) < (n : ℝ) + 1)
        hu.sol.continuous.continuousOn hu.sol.differentiable.differentiableOn
      exact ⟨ξ, hξ, by simpa [show ((n : ℝ) + 1) - n = 1 by ring] using hslope⟩
  choose ξ hξ_mem hξ_d using hseq
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop
  have hd_lim : Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
    have h1 := hu_top.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using (h1.sub (hu_top.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ (hξ_d n).symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hd_lim.add ((tendsto_const_nhds (x := c)).mul
    (hu_top.comp hξ_top))).eventually
      (Iio_mem_nhds (show 0 + c * ⨆ s, u s < 1 + c * ⨆ s, u s by linarith)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop_add_const_left _ (deriv u 0 + c * u 0)
    (hξ_top.const_mul_atTop hm)).eventually (Ioi_mem_atTop (1 + c * ⨆ s, u s)))
  let k := max N M
  have hξk : (0 : ℝ) ≤ ξ k := le_trans (Nat.cast_nonneg k) (hξ_mem k).1.le
  have hineq := hmono_g self_mem_Ici hξk hξk; simp only [mul_zero, sub_zero] at hineq
  have hNk : deriv u (ξ k) + c * u (ξ k) < 1 + c * ⨆ s, u s := hN k (le_max_left N M)
  linarith [hM k (le_max_right N M)]

/-- Every unstable saddle branch of a globally Lipschitz Allee bistable nonlinearity rises at least
across the entire interval `(0, η)` for **every** damping parameter `c ∈ ℝ`. -/
theorem Ioo_subset_image_saddleRisingDomain_of_allee {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0}
    {c : ℝ} {u : ℝ → ℝ} (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hu : IsUnstableSaddleBranch f c u) : Ioo 0 η ⊆ u '' saddleRisingDomain u := by
  by_cases huniv : saddleRisingDomain u = univ
  · exact Ioo_subset_rising_of_univ hf hu huniv
  · obtain ⟨_, _, _, _, hfη, _, _, hneg, _, _, _, _, _⟩ := isAlleeBistableNonlinearity_iff.mp hf
    obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail
    have hdom_bdd : BddAbove (saddleRisingDomain u) := by
      have hne : (saddleRisingDomain u)ᶜ.Nonempty := by
        by_contra h; exact huniv (compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp h))
      obtain ⟨r, hr⟩ := hne; exact ⟨r, fun s hs ↦ by
        by_contra hgt; exact hr (saddleRisingDomain_lower hs (not_le.mp hgt).le)⟩
    let sMax := sSup (saddleRisingDomain u)
    have hIio : Iio sMax ⊆ saddleRisingDomain u := fun t ht ↦ by
      obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ ht
      exact saddleRisingDomain_lower hr htr.le
    have hnot_mem : sMax ∉ saddleRisingDomain u := fun hmem ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_saddleRisingDomain hu.sol.continuous hu.sol.continuous_deriv) sMax hmem
      linarith [le_csSup hdom_bdd (hball (a := sMax + δ / 2) (by
        rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith))]
    have hu_pos : 0 < u sMax := by
      have ht : sMax - 1 ∈ saddleRisingDomain u := hIio (sub_one_lt sMax)
      exact (ht _ le_rfl).1.trans_le (ge_of_tendsto
        ((hu.sol.continuous.continuousAt (x := sMax)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio sMax)))
        (eventually_of_mem (Ioo_mem_nhdsLT (sub_one_lt sMax)) fun t hm ↦
          (strictMonoOn_saddleRisingDomain hu.sol.differentiable ht (hIio hm.2) hm.1).le))
    have hdu_zero : deriv u sMax = 0 := by
      refine le_antisymm ?_ (ge_of_tendsto
        ((hu.sol.continuous_deriv.continuousAt (x := sMax)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio sMax)))
        (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hIio ht t le_rfl).2.le))
      by_contra hpos; exact hnot_mem fun t ht ↦ (eq_or_lt_of_le ht).elim
        (fun h ↦ h ▸ ⟨hu_pos, not_le.mp hpos⟩) (fun h ↦ hIio h t le_rfl)
    have hf_nonneg : 0 ≤ f (u sMax) := by
      have hnonpos : -c * deriv u sMax - f (u sMax) ≤ 0 := le_of_tendsto
        ((hasDerivAt_iff_tendsto_slope.mp (hu.sol.hasDerivAt_deriv sMax)).mono_left
          (nhdsWithin_mono sMax fun x (hx : x ∈ Iio sMax) ↦ ne_of_lt hx))
        (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
          rw [slope_def_field, hdu_zero, sub_zero]
          exact div_nonpos_of_nonneg_of_nonpos (hIio ht t le_rfl).2.le (sub_neg.mpr ht).le)
      rw [hdu_zero, mul_zero, zero_sub] at hnonpos; linarith
    have hu_gt_η : η < u sMax := by
      by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
      · have hueq : u = fun _ ↦ η := eq_of_isDampedSecondOrderSolution hLip hu.sol
          (isDampedSecondOrderSolution_const c hfη) (s₀ := sMax) heq (by simp [hdu_zero])
        linarith [(isAlleeBistableNonlinearity_iff.mp hf).1, tendsto_nhds_unique hu.tendsto_atBot
          (by rw [hueq]; exact tendsto_const_nhds : Tendsto u atBot (𝓝 η))]
      · exact absurd (hneg (u sMax) ⟨hu_pos, hlt⟩) (not_lt.mpr hf_nonneg)
    intro x hx
    obtain ⟨sL, hsL_le, hsL_lt⟩ :=
      ((eventually_le_atBot sMax).and (hu.tendsto_atBot.eventually (Iio_mem_nhds hx.1))).exists
    obtain ⟨s, hs_mem, hsu⟩ := intermediate_value_Icc hsL_le hu.sol.continuous.continuousOn
      ⟨hsL_lt.le, (hx.2.trans hu_gt_η).le⟩
    exact ⟨s, hIio (lt_of_le_of_ne hs_mem.2 fun h ↦ by
      rw [h] at hsu; linarith [hx.2, hu_gt_η]), hsu⟩

/-- **Strict damping comparison**: if `c₁ < c₂`, then along any common rising segment `(0, x₀]`,
the phase-velocity profile `p₂` at damping `c₂` lies strictly below `p₁` at damping `c₁`. -/
theorem phaseVelocity_lt_of_damping_lt {f : ℝ → ℝ} {c₁ c₂ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0) (hc : c₁ < c₂)
    (hu₁ : IsUnstableSaddleBranch f c₁ u₁) (hu₂ : IsUnstableSaddleBranch f c₂ u₂)
    {x₀ : ℝ} (hx₁ : x₀ ∈ u₁ '' saddleRisingDomain u₁) (hx₂ : x₀ ∈ u₂ '' saddleRisingDomain u₂) :
    ∀ x ∈ Ioc 0 x₀, phaseVelocityProfile u₂ x < phaseVelocityProfile u₁ x := by
  let p₁ := phaseVelocityProfile u₁; let p₂ := phaseVelocityProfile u₂
  have hsub₁ := Ioc_subset_image_saddleRisingDomain hu₁ hx₁
  have hsub₂ := Ioc_subset_image_saddleRisingDomain hu₂ hx₂
  have hev := ((tendsto_phaseVelocityProfile_div_zero hf hf0 hd0 hu₁).sub
    (tendsto_phaseVelocityProfile_div_zero hf hf0 hd0 hu₂)).eventually
    (Ioi_mem_nhds (sub_pos.mpr (strictAnti_dampedRoot1_of_neg hd0 hc)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hsmall : ∀ x ∈ Ioo 0 δ, p₂ x < p₁ x := fun x hx ↦ by
    have hpos : 0 < p₁ x / x - p₂ x / x :=
      hδ (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2) hx.1
    rw [← sub_div] at hpos; linarith [(div_pos_iff_of_pos_right hx.1).mp hpos]
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {x ∈ Ioc 0 x₀ | p₁ x ≤ p₂ x}
  have hS_ne : S.Nonempty := by obtain ⟨x, hx, hle⟩ := hnot; exact ⟨x, hx, hle⟩
  have hS_bdd : BddBelow S := ⟨δ, fun x ⟨hx, hle⟩ ↦ by
    by_contra hlt; exact absurd hle (not_le.mpr (hsmall x ⟨hx.1, not_le.mp hlt⟩))⟩
  let xStar := sInf S
  have hxStar_pos : 0 < xStar := hδ_pos.trans_le (le_csInf hS_ne fun x hx ↦ by
    by_contra hlt; exact absurd hx.2 (not_le.mpr (hsmall x ⟨hx.1.1, not_le.mp hlt⟩)))
  have hxStar_le : xStar ≤ x₀ := by
    obtain ⟨x, hx⟩ := hS_ne; exact (csInf_le hS_bdd hx).trans hx.1.2
  have hxStar_mem : xStar ∈ Ioc 0 x₀ := ⟨hxStar_pos, hxStar_le⟩
  have hc1 := (hasDerivAt_phaseVelocityProfile hu₁.sol (hsub₁ hxStar_mem)).continuousAt
  have hc2 := (hasDerivAt_phaseVelocityProfile hu₂.sol (hsub₂ hxStar_mem)).continuousAt
  have hp_le : p₁ xStar ≤ p₂ xStar := by
    by_contra hgt
    obtain ⟨r, _, hr_mem⟩ := Metric.continuousAt_iff.mp (hc1.sub hc2)
      (p₁ xStar - p₂ xStar) (sub_pos.mpr (not_le.mp hgt))
    obtain ⟨x, hxS, _⟩ := exists_lt_of_csInf_lt hS_ne (show xStar < xStar + r by linarith)
    have hval := hr_mem (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hxS))]; linarith)
    rw [Real.dist_eq, Pi.sub_apply, Pi.sub_apply, abs_lt] at hval
    have : p₁ x ≤ p₂ x := hxS.2; dsimp only [p₁, p₂] at this hval ⊢; linarith
  have hp_lt_left : ∀ x ∈ Ioo 0 xStar, p₂ x < p₁ x := fun x hx ↦ by
    by_contra hle; linarith [csInf_le hS_bdd ⟨⟨hx.1, hx.2.le.trans hxStar_le⟩, not_lt.mp hle⟩, hx.2]
  have hne_nb : (𝓝[Ioo 0 xStar] xStar).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hxStar_pos.ne]
    exact right_mem_Icc.mpr hxStar_pos.le
  have hp_eq : p₁ xStar = p₂ xStar := le_antisymm hp_le (le_of_tendsto_of_tendsto
    (hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 xStar)))
    (hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 xStar)))
    (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hp_lt_left x hx).le))
  let h : ℝ → ℝ := fun t ↦ (p₁ t) ^ 2 / 2 - (p₂ t) ^ 2 / 2
  have hh_deriv : HasDerivAt h ((c₂ - c₁) * p₁ xStar) xStar := by
    refine ((hasDerivAt_half_sq_phaseVelocityProfile hu₁.sol (hsub₁ hxStar_mem)).sub
      (hasDerivAt_half_sq_phaseVelocityProfile hu₂.sol (hsub₂ hxStar_mem))).congr_deriv ?_
    dsimp only [p₁, p₂] at hp_eq ⊢; rw [hp_eq]; ring
  obtain ⟨x, hx_slope, hx_mem⟩ :=
    ((((hasDerivAt_iff_tendsto_slope.mp hh_deriv).mono_left
      (nhdsWithin_mono xStar fun x (hx : x ∈ Ioo 0 xStar) ↦ ne_of_lt hx.2)).eventually
      (Ioi_mem_nhds (mul_pos (sub_pos.mpr hc)
        (phaseVelocityProfile_pos hu₁.sol.differentiable (hsub₁ hxStar_mem))))).and
      self_mem_nhdsWithin).exists
  rw [slope_def_field, show h xStar = 0 by simp [h, hp_eq], sub_zero] at hx_slope
  have hh_neg : h x < 0 :=
    ((div_pos_iff.mp hx_slope).resolve_left fun h1 ↦ (sub_neg.mpr hx_mem.2).not_gt h1.2).1
  have := hp_lt_left x hx_mem
  have := phaseVelocityProfile_pos hu₂.sol.differentiable
    (hsub₂ ⟨hx_mem.1, hx_mem.2.le.trans hxStar_le⟩)
  dsimp [h] at hh_neg; nlinarith

/-- **Quantitative Lipschitz damping bound on `(0, x₀]` for `x₀ ≤ η`**:
if `f` is an Allee bistable nonlinearity and `c₁ < c₂`, then
`phaseVelocityProfile u₁ x - phaseVelocityProfile u₂ x ≤ (c₂ - c₁) * x` for all `x ∈ Ioc 0 x₀`. -/
theorem phaseVelocity_sub_le_of_damping_lt {f : ℝ → ℝ} {η c₁ c₂ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hc : c₁ < c₂)
    (hu₁ : IsUnstableSaddleBranch f c₁ u₁) (hu₂ : IsUnstableSaddleBranch f c₂ u₂)
    {x₀ : ℝ} (hx₀_le : x₀ ≤ η)
    (hx₁ : x₀ ∈ u₁ '' saddleRisingDomain u₁) (hx₂ : x₀ ∈ u₂ '' saddleRisingDomain u₂) :
    ∀ x ∈ Ioc 0 x₀, phaseVelocityProfile u₁ x - phaseVelocityProfile u₂ x ≤ (c₂ - c₁) * x := by
  obtain ⟨_, _, hcd, hf0, _, _, _, hneg, _, _, hd0, _, _⟩ := isAlleeBistableNonlinearity_iff.mp hf
  have hsub₁ := Ioc_subset_image_saddleRisingDomain hu₁ hx₁
  have hsub₂ := Ioc_subset_image_saddleRisingDomain hu₂ hx₂
  have hlt_all := phaseVelocity_lt_of_damping_lt hcd hf0 hd0 hc hu₁ hu₂ hx₁ hx₂
  let w : ℝ → ℝ := fun t ↦ (phaseVelocityProfile u₁ t - phaseVelocityProfile u₂ t) - (c₂ - c₁) * t
  have hw_deriv : ∀ t ∈ Ioo 0 x₀,
      HasDerivAt w (f t * (phaseVelocityProfile u₁ t - phaseVelocityProfile u₂ t) /
        (phaseVelocityProfile u₁ t * phaseVelocityProfile u₂ t)) t := fun t ht ↦ by
    have ht1 := hsub₁ ⟨ht.1, ht.2.le⟩; have ht2 := hsub₂ ⟨ht.1, ht.2.le⟩
    have hp1 := phaseVelocityProfile_pos hu₁.sol.differentiable ht1
    have hp2 := phaseVelocityProfile_pos hu₂.sol.differentiable ht2
    refine (((hasDerivAt_phaseVelocityProfile hu₁.sol ht1).sub
      (hasDerivAt_phaseVelocityProfile hu₂.sol ht2)).sub
      ((hasDerivAt_id t).const_mul (c₂ - c₁))).congr_deriv ?_
    field_simp [hp1.ne', hp2.ne']; ring
  intro x hx
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    simpa [w] using ((tendsto_phaseVelocityProfile_zero hu₁).sub
      (tendsto_phaseVelocityProfile_zero hu₂)).sub ((tendsto_const_nhds (x := c₂ - c₁)).mul
        ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) |>.congr
          fun _ ↦ rfl)
  have hw_nonpos : w x ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hw_lim
    (eventually_of_mem (Ioo_mem_nhdsGT hx.1) fun a ha ↦ by
      have hsub_ab : Icc a x ⊆ Ioc 0 x₀ := fun t ht ↦ ⟨ha.1.trans_le ht.1, ht.2.trans hx.2⟩
      exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a x)
        (fun t ht ↦ (((hasDerivAt_phaseVelocityProfile hu₁.sol
            (hsub₁ (hsub_ab ht))).continuousAt.sub
          (hasDerivAt_phaseVelocityProfile hu₂.sol (hsub₂ (hsub_ab ht))).continuousAt).sub
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hw_deriv t ⟨ha.1.trans ht.1, ht.2.trans_le hx.2⟩).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; have htoo : t ∈ Ioo 0 x₀ := ⟨ha.1.trans ht.1, ht.2.trans_le hx.2⟩
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (hneg t ⟨htoo.1, htoo.2.trans_le hx₀_le⟩).le
              (sub_pos.mpr (hlt_all t ⟨htoo.1, htoo.2.le⟩)).le)
            (mul_pos (phaseVelocityProfile_pos hu₁.sol.differentiable (hsub₁ ⟨htoo.1, htoo.2.le⟩))
              (phaseVelocityProfile_pos hu₂.sol.differentiable (hsub₂ ⟨htoo.1, htoo.2.le⟩))).le)
        (left_mem_Icc.mpr ha.2.le) (right_mem_Icc.mpr ha.2.le) ha.2.le)
  dsimp [w] at hw_nonpos; linarith

/-- **Uniform Lipschitz dependence on damping `c` over `(0, η)`**: for any globally Lipschitz
Allee bistable nonlinearity `f` and any `c₁, c₂ : ℝ`,
`|p₁(x) - p₂(x)| ≤ |c₁ - c₂| * x` for every `x ∈ (0, η)`. -/
theorem abs_sub_phaseVelocity_le {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0} {c₁ c₂ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hu₁ : IsUnstableSaddleBranch f c₁ u₁) (hu₂ : IsUnstableSaddleBranch f c₂ u₂)
    {x : ℝ} (hx : x ∈ Ioo 0 η) :
    |phaseVelocityProfile u₁ x - phaseVelocityProfile u₂ x| ≤ |c₁ - c₂| * x := by
  have hx₁ := Ioo_subset_image_saddleRisingDomain_of_allee hf hLip hu₁ hx
  have hx₂ := Ioo_subset_image_saddleRisingDomain_of_allee hf hLip hu₂ hx
  obtain ⟨_, _, hcd, hf0, _, _, _, _, _, _, hd0, _, _⟩ := isAlleeBistableNonlinearity_iff.mp hf
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · rw [abs_of_pos (sub_pos.mpr (phaseVelocity_lt_of_damping_lt hcd hf0 hd0 hlt hu₁ hu₂ hx₁ hx₂ x
      ⟨hx.1, le_rfl⟩)), abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact phaseVelocity_sub_le_of_damping_lt hf hlt hu₁ hu₂ hx.2.le hx₁ hx₂ x ⟨hx.1, le_rfl⟩
  · obtain ⟨h, hh, _⟩ := exists_unique_shift_of_isUnstableSaddleBranch hf hLip hu₁ hu₂
    rw [show u₂ = fun s ↦ u₁ (s + h) from funext hh,
      phaseVelocityProfile_translate hu₁.sol.differentiable h x, sub_self, abs_zero]; simp
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (phaseVelocity_lt_of_damping_lt hcd hf0 hd0 hgt
      hu₂ hu₁ hx₂ hx₁ x ⟨hx.1, le_rfl⟩)), abs_of_pos (sub_pos.mpr hgt)]
    exact phaseVelocity_sub_le_of_damping_lt hf hgt hu₂ hu₁ hx.2.le hx₂ hx₁ x ⟨hx.1, le_rfl⟩

end PhaseVelocity

/-! ### 4. Behavior Dichotomy, Energy Bounds, and Zero-Crossing -/

section EnergyAndCrossing

private lemma exists_eq_between {u : ℝ → ℝ} (hu : Continuous u) {a b w : ℝ}
    (hw : (u a ≤ w ∧ w ≤ u b) ∨ (u b ≤ w ∧ w ≤ u a)) : ∃ t, u t = w := by
  rcases le_total a b with hab | hba <;> rcases hw with h | h
  · exact ⟨_, (intermediate_value_Icc hab hu.continuousOn h).choose_spec.2⟩
  · exact ⟨_, (intermediate_value_Icc' hab hu.continuousOn h).choose_spec.2⟩
  · exact ⟨_, (intermediate_value_Icc' hba hu.continuousOn h).choose_spec.2⟩
  · exact ⟨_, (intermediate_value_Icc hba hu.continuousOn h).choose_spec.2⟩

/-- For a compact-interval bistable nonlinearity `f` with `0 < ∫₀¹ f(u) du`, the potential
`dampedPotential f` has a unique zero `uMax ∈ (η, 1)`. -/
theorem exists_unique_dampedPotential_eq_zero {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) (hpos : 0 < dampedPotential f 1) :
    ∃! uMax : ℝ, uMax ∈ Ioo η 1 ∧ dampedPotential f uMax = 0 := by
  obtain ⟨uMax, hu_mem, hFu⟩ := intermediate_value_Icc hf.eta_lt_one.le
    ((continuousOn_dampedPotential hf.continuousOn).mono (Icc_subset_Icc_left hf.eta_pos.le))
    ⟨(dampedPotential_lt_zero hf ⟨hf.eta_pos, le_rfl⟩).le, hpos.le⟩
  refine ⟨uMax, ⟨⟨lt_of_le_of_ne hu_mem.1 fun h ↦ by
      linarith [h ▸ hFu, dampedPotential_lt_zero hf ⟨hf.eta_pos, le_rfl⟩],
    lt_of_le_of_ne hu_mem.2 fun h ↦ by rw [h] at hFu; linarith⟩, hFu⟩, fun v ⟨hv, hFv⟩ ↦
      (strictMonoOn_dampedPotential hf).injOn ⟨hv.1.le, hv.2.le⟩ hu_mem (hFv.trans hFu.symm)⟩

/-- For a global Allee bistable nonlinearity `f` with `0 < dampedPotential f 1`, the potential
satisfies `dampedPotential f u < dampedPotential f 1` for every `u < 1`. -/
theorem dampedPotential_lt_dampedPotential_one {f : ℝ → ℝ} {η : ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hpos : 0 < dampedPotential f 1) {u : ℝ} (hu : u < 1) :
    dampedPotential f u < dampedPotential f 1 := by
  have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
  obtain ⟨hη0, hη1, hcd, _, _, _, hp, _, _, _, _, _, _⟩ := isAlleeBistableNonlinearity_iff.mp hf
  rcases lt_or_ge u 0 with hneg | hnn
  · have hint_pos : 0 < ∫ t in u..0, f t := intervalIntegral.integral_pos hneg
      hcd.continuous.continuousOn (fun t ht ↦ (eq_or_lt_of_le ht.2).elim
        (fun h ↦ h ▸ hcb.zero_eq_zero.ge) (fun h ↦ (hp t h).le))
      ⟨u / 2, ⟨by linarith, by linarith⟩, hp (u / 2) (by linarith)⟩
    rw [show dampedPotential f u = ∫ t in (0 : ℝ)..u, f t from congrFun (dampedPotential_def f) u,
      intervalIntegral.integral_symm]; linarith
  · exact (le_or_gt u η).elim
      (fun hle ↦ (dampedPotential_zero f ▸ (strictAntiOn_dampedPotential hcb).antitoneOn
        (left_mem_Icc.mpr hη0.le) ⟨hnn, hle⟩ hnn).trans_lt hpos)
      (fun hgt ↦ strictMonoOn_dampedPotential hcb ⟨hgt.le, hu.le⟩ (right_mem_Icc.mpr hη1.le) hu)

/-- When `0 < c`, the mechanical energy along any unstable saddle branch is **strictly negative**
everywhere on `ℝ`. -/
theorem dampedMechanicalEnergy_lt_zero_of_isUnstableSaddleBranch {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hc : 0 < c) (hu : IsUnstableSaddleBranch f c u) (s : ℝ) :
    dampedMechanicalEnergy f (u s) (deriv u s) < 0 := by
  obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail; let s₁ := min s s₀ - 1
  have hs₁_lt : s₁ < s := by dsimp [s₁]; linarith [min_le_left s s₀]
  exact (dampedMechanicalEnergy_lt_of_deriv_ne_zero hf hc hu.sol hs₁_lt (left_mem_Icc.mpr hs₁_lt.le)
    (hs₀ s₁ (by dsimp [s₁]; linarith [min_le_right s s₀])).2.ne').trans_le
    (dampedMechanicalEnergy_nonpos_of_tendsto_zero hf hc.le hu.sol hu.tendsto_atBot s₁)

/-- **Energy confinement dichotomy for unstable saddle branches (`c ≥ 0`, `∫₀¹ f > 0`)**:
at the unique potential zero `uMax ∈ (η, 1)`, any unstable saddle branch `u` has nonpositive
energy everywhere (`< 0` when `0 < c`), stays in `Ioc 0 uMax` (`Ioo 0 uMax` when `0 < c`), and
never reaches `1`. -/
theorem dichotomy_of_isUnstableSaddleBranch_zero {f : ℝ → ℝ} {η : ℝ} {K : ℝ≥0} {c : ℝ} {u : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hLip : LipschitzWith K f)
    (hpos : 0 < dampedPotential f 1) (hc : 0 ≤ c) (hu : IsUnstableSaddleBranch f c u) :
    ∃ uMax ∈ Ioo η 1, dampedPotential f uMax = 0 ∧
      (∀ s, dampedMechanicalEnergy f (u s) (deriv u s) ≤ 0) ∧
      (0 < c → ∀ s, dampedMechanicalEnergy f (u s) (deriv u s) < 0) ∧
      (∀ s, u s ∈ Ioc 0 uMax) ∧ (0 < c → ∀ s, u s ∈ Ioo 0 uMax) ∧ (∀ s, u s < 1) := by
  have hcb := isCompactIntervalBistable_of_isAlleeBistableNonlinearity hf
  obtain ⟨_, _, hcd, hf0, _, _, _, _, _, _, _, _, _⟩ := isAlleeBistableNonlinearity_iff.mp hf
  obtain ⟨uMax, ⟨huMax_mem, hFuMax⟩, _⟩ := exists_unique_dampedPotential_eq_zero hcb hpos
  have hE_le := dampedMechanicalEnergy_nonpos_of_tendsto_zero hcd.continuous hc hu.sol
    hu.tendsto_atBot
  have hE_lt : 0 < c → ∀ s, dampedMechanicalEnergy f (u s) (deriv u s) < 0 := fun hcpos ↦
    dampedMechanicalEnergy_lt_zero_of_isUnstableSaddleBranch hcd.continuous hcpos hu
  obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail
  have hpos_u : ∀ s, 0 < u s := fun s ↦ by
    by_contra hnp
    obtain ⟨t, ht⟩ := exists_eq_between hu.sol.continuous
      (a := s) (b := s₀) (Or.inl ⟨not_lt.mp hnp, (hs₀ s₀ le_rfl).1.le⟩)
    have hE := hE_le t; rw [dampedMechanicalEnergy_def, ht, dampedPotential_zero, add_zero] at hE
    have hueq := eq_of_isDampedSecondOrderSolution hLip hu.sol
      (isDampedSecondOrderSolution_const c hf0) ht
      (by simp [show deriv u t = 0 by nlinarith [sq_nonneg (deriv u t)]])
    exact lt_irrefl 0 (hueq ▸ (hs₀ s₀ le_rfl).1)
  have hle_uMax : ∀ s, u s ≤ uMax := by
    obtain ⟨sL, hsL⟩ :=
      (hu.tendsto_atBot.eventually (Iio_mem_nhds (hcb.eta_pos.trans huMax_mem.1))).exists
    intro s; by_contra hgt; let w : ℝ := (uMax + min (u s) 1) / 2
    have hw_gt : uMax < w := by dsimp [w]; linarith [lt_min (not_le.mp hgt) huMax_mem.2]
    have hFw_pos : 0 < dampedPotential f w := hFuMax ▸ strictMonoOn_dampedPotential hcb
      ⟨huMax_mem.1.le, huMax_mem.2.le⟩ ⟨(huMax_mem.1.trans hw_gt).le,
        by dsimp [w]; linarith [min_le_right (u s) 1, huMax_mem.2]⟩ hw_gt
    obtain ⟨t, ht⟩ := exists_eq_between hu.sol.continuous (a := sL) (b := s)
      (Or.inl ⟨(hsL.trans hw_gt).le, by dsimp [w]; linarith [min_le_left (u s) 1]⟩)
    have hE := hE_le t; rw [dampedMechanicalEnergy_def, ht] at hE; nlinarith [sq_nonneg (deriv u t)]
  refine ⟨uMax, huMax_mem, hFuMax, hE_le, hE_lt, fun s ↦ ⟨hpos_u s, hle_uMax s⟩,
    fun hcpos s ↦ ⟨hpos_u s, lt_of_le_of_ne (hle_uMax s) fun heq ↦ ?_⟩,
    fun s ↦ (hle_uMax s).trans_lt huMax_mem.2⟩
  have hE := hE_lt hcpos s; rw [dampedMechanicalEnergy_def, heq, hFuMax] at hE
  nlinarith [sq_nonneg (deriv u s)]

/-- **Global strict monotonicity of stable saddle branches (`c ≥ 0`, `∫₀¹ f > 0`)**:
every `IsStableSaddleBranch f c v` has mechanical energy at least `dampedPotential f 1` everywhere,
stays strictly below `1`, and has strictly positive derivative on all of `ℝ`. -/
theorem strictMono_of_isStableSaddleBranch {f : ℝ → ℝ} {η c : ℝ} {v : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hpos : 0 < dampedPotential f 1) (hc : 0 ≤ c)
    (hv : IsStableSaddleBranch f c v) :
    (∀ s, dampedPotential f 1 ≤ dampedMechanicalEnergy f (v s) (deriv v s)) ∧
      (∀ s, v s < 1 ∧ 0 < deriv v s) ∧ StrictMono v := by
  have hcont_f : Continuous f := (isAlleeBistableNonlinearity_iff.mp hf).2.2.1.continuous
  have hE_ge : ∀ s, dampedPotential f 1 ≤ dampedMechanicalEnergy f (v s) (deriv v s) := fun s ↦ by
    have hE_lim : Tendsto (fun t ↦ dampedMechanicalEnergy f (v t) (deriv v t)) atTop
        (𝓝 (dampedPotential f 1)) := by
      simpa [dampedMechanicalEnergy_def] using
        ((by simpa using (hv.tendsto_deriv_atTop.pow 2).div_const 2 :
          Tendsto (fun t ↦ (deriv v t) ^ 2 / 2) atTop (𝓝 0))).add
          (((continuous_dampedPotential hcont_f).continuousAt (x := 1)).tendsto.comp
            hv.tendsto_atTop)
    exact le_of_tendsto hE_lim ((eventually_ge_atTop s).mono fun t ht ↦
      antitone_dampedMechanicalEnergy hcont_f hc hv.sol ht)
  obtain ⟨s₀, hs₀⟩ := hv.exists_lt_one_tail
  have hderiv_pos : ∀ s, 0 < deriv v s := fun s ↦ by
    rcases le_or_gt s₀ s with hge | hlt
    · exact (hs₀ s hge).2
    · by_contra hnp; let B : Set ℝ := {t | t ≤ s₀ ∧ deriv v t ≤ 0}
      have hB_bdd : BddAbove B := ⟨s₀, fun t ht ↦ ht.1⟩; let tStar := sSup B
      have htStar_mem : tStar ∈ B :=
        (isClosed_Iic.inter (isClosed_le hv.sol.continuous_deriv continuous_const)).csSup_mem
          ⟨s, hlt.le, not_lt.mp hnp⟩ hB_bdd
      have htStar_lt : tStar < s₀ := lt_of_le_of_ne htStar_mem.1 fun heq ↦
        not_le_of_gt (hs₀ s₀ le_rfl).2 (heq ▸ htStar_mem.2)
      have hgt_pos : ∀ t ∈ Ioo tStar s₀, 0 < deriv v t := fun t ht ↦ by
        by_contra hle; exact (le_csSup hB_bdd ⟨ht.2.le, not_lt.mp hle⟩).not_gt ht.1
      have hne : (𝓝[Ioo tStar s₀] tStar).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo htStar_lt.ne]
        exact left_mem_Icc.mpr htStar_lt.le
      have hdv_zero : deriv v tStar = 0 := le_antisymm htStar_mem.2
        (ge_of_tendsto ((hv.sol.continuous_deriv.continuousAt (x := tStar)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioo tStar s₀)))
          (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hgt_pos t ht).le))
      have hE := hE_ge tStar; rw [dampedMechanicalEnergy_def, hdv_zero] at hE
      linarith [dampedPotential_lt_dampedPotential_one hf hpos
        ((monotoneOn_of_deriv_nonneg (convex_Icc tStar s₀) hv.sol.continuous.continuousOn
          hv.sol.differentiable.differentiableOn
          (fun t ht ↦ (hgt_pos t (by rwa [interior_Icc] at ht)).le)
          (left_mem_Icc.mpr htStar_lt.le) (right_mem_Icc.mpr htStar_lt.le) htStar_lt.le).trans_lt
          (hs₀ s₀ le_rfl).1)]
  have hmono : StrictMono v := strictMono_of_deriv_pos hderiv_pos
  exact ⟨hE_ge, fun s ↦ ⟨(le_or_gt s₀ s).elim (fun h ↦ (hs₀ s h).1)
    (fun h ↦ (hmono h).trans (hs₀ s₀ le_rfl).1), hderiv_pos s⟩, hmono⟩

/-- **Unique finite zero-crossing of stable saddle branches (`c ≥ 0`, `∫₀¹ f > 0`)**:
every `IsStableSaddleBranch f c v` hits `0` at a unique finite time `s₀ : ℝ`, with
`√(2 * ∫₀¹ f) ≤ v'(s₀)`, `v s < 0` for `s < s₀`, and `v s ∈ (0, 1)` for `s > s₀`. -/
theorem exists_zero_crossing_of_isStableSaddleBranch {f : ℝ → ℝ} {η c : ℝ} {v : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hpos : 0 < dampedPotential f 1) (hc : 0 ≤ c)
    (hv : IsStableSaddleBranch f c v) :
    ∃! s₀ : ℝ, v s₀ = 0 ∧ Real.sqrt (2 * dampedPotential f 1) ≤ deriv v s₀ ∧
      0 < deriv v s₀ ∧ (∀ s < s₀, v s < 0) ∧ (∀ s > s₀, v s ∈ Ioo 0 1) := by
  obtain ⟨hE_ge, hlt1_pos, hmono⟩ := strictMono_of_isStableSaddleBranch hf hpos hc hv
  have hcont_f : Continuous f := (isAlleeBistableNonlinearity_iff.mp hf).2.2.1.continuous
  obtain ⟨s₁, hs₁_gt⟩ := (hv.tendsto_atTop.eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hzero_exists : ∃ s < s₁, v s ≤ 0 := by
    by_contra hno; push Not at hno
    obtain ⟨uM, huM_mem, huM_max⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 (v s₁))
      ⟨0, left_mem_Icc.mpr (by linarith)⟩ (continuous_dampedPotential hcont_f).continuousOn
    have hgap : 0 < dampedPotential f 1 - dampedPotential f uM := sub_pos.mpr
      (dampedPotential_lt_dampedPotential_one hf hpos (huM_mem.2.trans_lt (hlt1_pos s₁).1))
    let δ : ℝ := Real.sqrt (2 * (dampedPotential f 1 - dampedPotential f uM))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hdv_ge : ∀ t ≤ s₁, δ ≤ deriv v t := fun t ht ↦ by
      have hE := hE_ge t; rw [dampedMechanicalEnergy_def] at hE
      have hFt : dampedPotential f (v t) ≤ dampedPotential f uM := huM_max
        ((eq_or_lt_of_le ht).elim (fun h ↦ by subst h; exact ⟨by linarith, le_rfl⟩)
          (fun h ↦ ⟨(hno t h).le, (hmono h).le⟩))
      exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (hlt1_pos t).2.le)
    let s_neg := s₁ - (v s₁ + 1) / δ
    have hs_lt : s_neg < s₁ := by dsimp [s_neg]; linarith [div_pos (by linarith : 0 < v s₁ + 1) hδ]
    obtain ⟨ξ, hξ_mem, hslope⟩ := exists_deriv_eq_slope v hs_lt
      hv.sol.continuous.continuousOn hv.sol.differentiable.differentiableOn
    have := (le_div_iff₀ (sub_pos.mpr hs_lt)).mp (hslope ▸ hdv_ge ξ hξ_mem.2.le)
    have : δ * (s₁ - s_neg) = v s₁ + 1 := by dsimp [s_neg]; field_simp [hδ.ne']; ring
    linarith [hno s_neg hs_lt]
  obtain ⟨sL, hsL_lt, hsL_le⟩ := hzero_exists
  obtain ⟨s₀, _, hs₀_eq⟩ := intermediate_value_Icc hsL_lt.le hv.sol.continuous.continuousOn
    ⟨hsL_le, by linarith⟩
  refine ⟨s₀, ⟨hs₀_eq, ?_, (hlt1_pos s₀).2, fun s hs ↦ hs₀_eq ▸ hmono hs,
    fun s hs ↦ ⟨hs₀_eq ▸ hmono hs, (hlt1_pos s).1⟩⟩,
    fun s' hs' ↦ hmono.injective (hs'.1.trans hs₀_eq.symm)⟩
  have hE := hE_ge s₀; rw [dampedMechanicalEnergy_def, hs₀_eq, dampedPotential_zero] at hE
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (hlt1_pos s₀).2.le)

/-- **No globally positive stable saddle branch when `c ≥ 0` and `∫₀¹ f > 0`**. -/
theorem not_forall_pos_of_isStableSaddleBranch {f : ℝ → ℝ} {η c : ℝ} {v : ℝ → ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (hpos : 0 < dampedPotential f 1) (hc : 0 ≤ c)
    (hv : IsStableSaddleBranch f c v) : ¬ ∀ s : ℝ, 0 < v s := fun hall ↦ by
  obtain ⟨s₀, ⟨hs₀, _⟩, _⟩ := exists_zero_crossing_of_isStableSaddleBranch hf hpos hc hv
  exact lt_irrefl 0 (hs₀ ▸ hall s₀)

end EnergyAndCrossing

/-! ### 5. Concrete Witnesses and Non-Vacuity -/

section Witnesses

/-- For every `η : ℝ`, the exact Huxley traveling wave `huxleyWave` is an unstable saddle branch
for `alleeCubic η` at speed `c = √2 * (η - 1 / 2)`. -/
theorem isUnstableSaddleBranch_huxleyWave (η : ℝ) :
    IsUnstableSaddleBranch (alleeCubic η) (Real.sqrt 2 * (η - 1 / 2)) huxleyWave := by
  refine ⟨(isUnitIntervalTravelingWave_huxleyWave η).1, tendsto_huxleyWave_atBot, ?_,
    0, fun s _ ↦ ⟨(huxleyWave_mem_Ioo s).1, deriv_huxleyWave_pos s⟩⟩
  rw [show deriv huxleyWave = fun s ↦ huxleyWave s * (1 - huxleyWave s) / Real.sqrt 2 from
    funext deriv_huxleyWave]
  simpa using (tendsto_huxleyWave_atBot.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_huxleyWave_atBot)).div_const (Real.sqrt 2)

/-- For every `η : ℝ`, the exact Huxley traveling wave `huxleyWave` is a stable saddle branch
for `alleeCubic η` at speed `c = √2 * (η - 1 / 2)`. -/
theorem isStableSaddleBranch_huxleyWave (η : ℝ) :
    IsStableSaddleBranch (alleeCubic η) (Real.sqrt 2 * (η - 1 / 2)) huxleyWave := by
  refine ⟨(isUnitIntervalTravelingWave_huxleyWave η).1, tendsto_huxleyWave_atTop, ?_,
    0, fun s _ ↦ ⟨(huxleyWave_mem_Ioo s).2, deriv_huxleyWave_pos s⟩⟩
  rw [show deriv huxleyWave = fun s ↦ huxleyWave s * (1 - huxleyWave s) / Real.sqrt 2 from
    funext deriv_huxleyWave]
  simpa using (tendsto_huxleyWave_atTop.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_huxleyWave_atTop)).div_const (Real.sqrt 2)

/-- The initial rising domain of `huxleyWave` is all of `ℝ`. -/
@[simp] theorem saddleRisingDomain_huxleyWave : saddleRisingDomain huxleyWave = univ :=
  eq_univ_of_forall fun _ t _ ↦ ⟨(huxleyWave_mem_Ioo t).1, deriv_huxleyWave_pos t⟩

/-- Closed-form phase-velocity profile of `huxleyWave`: `x * (1 - x) / √2` on `(0, 1)`. -/
theorem phaseVelocityProfile_huxleyWave {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    phaseVelocityProfile huxleyWave x = x * (1 - x) / Real.sqrt 2 := by
  let s : ℝ := -Real.sqrt 2 * Real.log (1 / x - 1)
  have hpos : 0 < 1 / x - 1 := by rw [sub_pos, one_div, one_lt_inv_iff₀]; exact ⟨hx.1, hx.2⟩
  have hs_val : huxleyWave s = x := by
    rw [huxleyWave_apply, show -s / Real.sqrt 2 = Real.log (1 / x - 1) by
      dsimp [s]; field_simp [(Real.sqrt_pos.mpr two_pos).ne'], Real.exp_log hpos]
    field_simp [hx.1.ne']; ring
  rw [← hs_val, phaseVelocityProfile_eq_deriv (fun t ↦ (hasDerivAt_huxleyWave t).differentiableAt)
    (by rw [saddleRisingDomain_huxleyWave]; trivial), deriv_huxleyWave]

/-- Positive, negative, and sharpness witnesses for saddle branches. -/
theorem exists_saddleBranch_witness_and_counterexamples :
    IsUnstableSaddleBranch (alleeCubic (1 / 4)) (Real.sqrt 2 * (1 / 4 - 1 / 2)) huxleyWave ∧
      IsStableSaddleBranch (alleeCubic (1 / 4)) (Real.sqrt 2 * (1 / 4 - 1 / 2)) huxleyWave ∧
      ¬ IsUnstableSaddleBranch (alleeCubic (1 / 2)) 0 (fun _ ↦ 0) ∧
      ¬ IsStableSaddleBranch (alleeCubic (1 / 2)) 0 (fun _ ↦ 1) ∧
      ¬ IsUnstableSaddleBranch (alleeCubic (1 / 4)) (Real.sqrt 2 * (1 / 4 - 1 / 2))
        (fun s ↦ 1 - huxleyWave s) ∧
      (∀ v : ℝ → ℝ, IsStableSaddleBranch (alleeCubic (1 / 4)) 0 v → ¬ ∀ s, 0 < v s) :=
  ⟨isUnstableSaddleBranch_huxleyWave (1 / 4), isStableSaddleBranch_huxleyWave (1 / 4),
    fun h ↦ by obtain ⟨s₀, hs₀⟩ := h.exists_pos_tail; exact lt_irrefl 0 (hs₀ s₀ le_rfl).1,
    fun h ↦ by obtain ⟨s₀, hs₀⟩ := h.exists_lt_one_tail; exact lt_irrefl 1 (hs₀ s₀ le_rfl).1,
    fun h ↦ by
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h.tendsto_atBot
        (by simpa using tendsto_const_nhds.sub tendsto_huxleyWave_atBot)
      norm_num at h01,
    fun v hv ↦ not_forall_pos_of_isStableSaddleBranch
      (isAlleeBistableNonlinearity_alleeCubic (by norm_num) (by norm_num))
      (by rw [dampedPotential_alleeCubic_one]; norm_num) le_rfl hv⟩

end Witnesses

end ODE
