/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Dynamics.Flow.PoincareSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall

/-!
# Set-Target LaSalle Invariance and Global Uniform Asymptotic Stability on Invariant Sets

Set-valued autonomous LaSalle invariance and Lyapunov stability theory on closed forward-invariant
subsets `X ⊆ E` of real normed and proper spaces, generalizing point-equilibrium LaSalle
convergence (`ODE.tendsto_of_lasalle`) to arbitrary nonempty compact invariant target sets
`S ⊆ X`:

1. **Autonomous forward solutions on `X` (`ODE.IsAutForwardSolOn`)**: solution predicate on
   `[t₀, ∞)` staying inside `X`, with `_def`, `_iff`, accessors, time-shift equivariance
   (`ODE.isAutForwardSolOn_shift_iff`), and tail-restriction lemmas.
2. **Global uniform asymptotic stability on `X` (`ODE.IsAutGUASOn`)**: nonempty compact set `S ⊆ X`
   with well-posed global forward solutions on `X`, uniform Lyapunov stability, uniform global
   boundedness, and uniform global attractivity expressed via `Metric.thickening`, plus a
   time-translation reduction (`ODE.isAutGUASOn_of_zero`) checking only `t₀ = 0`.
3. **Set-target LaSalle invariance principle (`ODE.tendsto_infDist_zero_of_lasalleOn`)**: on any
   closed subset `X` of a real normed space, if a forward trajectory `x` stays in a compact sublevel
   `{y ∈ X | V y ≤ V (x 0)}` along which `(V ∘ x)' ≤ -W(x) ≤ 0`, and every complete forward
   solution remaining in `{y ∈ X | V y ≤ V (x 0) ∧ W y = 0}` remains in `S`, then
   `Metric.infDist (x t) S → 0` and `x t` eventually enters every `Metric.thickening ε S`.
4. **LaSalle GUAS criteria (`ODE.isAutGUASOn_of_lasalle`, `ODE.isAutGUASOn_of_contDiff_lasalle`)**:
   combining set-target LaSalle attraction, compact sublevel barrier estimates, Grönwall continuous
   dependence on compact subsets of `X`, and finite subcover extraction on `X ∩ cthickening δ S`
   to prove global uniform asymptotic stability of `S` on `X`.
5. **Active and sharpness witnesses**: convergence and GUAS of the unit circle `S¹` under radial
   damping `(1 - ‖x‖²) • x` on `{x | 1 / 2 ≤ ‖x‖}` in `EuclideanSpace ℝ (Fin 2)`, alongside a
   sharpness counterexample showing radial unboundedness cannot be omitted.

## Main declarations

* `ODE.IsAutForwardSolOn`, `ODE.isAutForwardSolOn_def`, `ODE.isAutForwardSolOn_iff`,
  `ODE.isAutForwardSolOn_shift_iff`.
* `ODE.IsAutGUASOn`, `ODE.isAutGUASOn_def`, `ODE.isAutGUASOn_iff`, `ODE.isAutGUASOn_of_zero`.
* `ODE.tendsto_infDist_zero_of_lasalleOn`, `ODE.tendsto_thickening_of_lasalleOn`.
* `ODE.isAutGUASOn_of_lasalle`, `ODE.isAutGUASOn_of_contDiff_lasalle`.
* `ODE.unitCircle_isAutGUASOn_witness`, `ODE.not_isAutGUASOn_without_radialUnboundedness_witness`.

## References

* Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha, *Singularly Perturbed Averaging with
  Application to Bio-Inspired 3D Source Seeking*, arXiv:2203.16808 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace ODE

/-! ### 1. Autonomous Forward Solutions and GUAS on an Invariant Subset -/

section ForwardSolAndGUASDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **forward ODE solution of `x' = f x` on `[t₀, ∞)` inside `X`**
starting at `x₀` if `x t₀ = x₀` and for every `t ≥ t₀`, `x t ∈ X` and
`HasDerivWithinAt x (f (x t)) (Set.Ici t₀) t`. -/
def IsAutForwardSolOn (f : E → E) (X : Set E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, x t ∈ X ∧ HasDerivWithinAt x (f (x t)) (Ici t₀) t

/-- Definitional unfolding of `ODE.IsAutForwardSolOn`. -/
theorem isAutForwardSolOn_def (f : E → E) (X : Set E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsAutForwardSolOn f X t₀ x₀ x =
      (x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, x t ∈ X ∧ HasDerivWithinAt x (f (x t)) (Ici t₀) t) := rfl

/-- Characterization of `ODE.IsAutForwardSolOn`. -/
@[simp, grind =]
theorem isAutForwardSolOn_iff {f : E → E} {X : Set E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsAutForwardSolOn f X t₀ x₀ x ↔
      x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, x t ∈ X ∧ HasDerivWithinAt x (f (x t)) (Ici t₀) t := Iff.rfl

section Accessors

variable {f : E → E} {X : Set E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}

/-- Initial condition of `ODE.IsAutForwardSolOn`. -/
theorem IsAutForwardSolOn.init (hx : IsAutForwardSolOn f X t₀ x₀ x) : x t₀ = x₀ := hx.1

/-- State invariance `x t ∈ X` for `t ≥ t₀`. -/
theorem IsAutForwardSolOn.mem (hx : IsAutForwardSolOn f X t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    x t ∈ X := (hx.2 t ht).1

/-- Forward derivative within `[t₀, ∞)` at `t ≥ t₀`. -/
theorem IsAutForwardSolOn.hasDerivWithinAt (hx : IsAutForwardSolOn f X t₀ x₀ x) {t : ℝ}
    (ht : t₀ ≤ t) : HasDerivWithinAt x (f (x t)) (Ici t₀) t := (hx.2 t ht).2

/-- Two-sided derivative at interior times `t > t₀`. -/
theorem IsAutForwardSolOn.hasDerivAt (hx : IsAutForwardSolOn f X t₀ x₀ x) {t : ℝ}
    (ht : t₀ < t) : HasDerivAt x (f (x t)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Continuity of `ODE.IsAutForwardSolOn` on `[t₀, ∞)`. -/
theorem IsAutForwardSolOn.continuousOn (hx : IsAutForwardSolOn f X t₀ x₀ x) :
    ContinuousOn x (Ici t₀) := fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

/-- Time translation invariance: `x` solves from `t₀` iff `s ↦ x (s + t₀)` solves from `0`. -/
theorem isAutForwardSolOn_shift_iff {f : E → E} {X : Set E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsAutForwardSolOn f X t₀ x₀ x ↔
      IsAutForwardSolOn f X 0 x₀ (fun s ↦ x (s + t₀)) := by
  refine ⟨fun hx ↦ ⟨by simpa only [zero_add] using hx.init, fun s hs ↦ ?_⟩,
    fun hy ↦ ⟨by simpa only [zero_add] using hy.init, fun t ht ↦ ?_⟩⟩
  · have hst : t₀ ≤ s + t₀ := by linarith [mem_Ici.mp hs]
    refine ⟨hx.mem hst, ?_⟩
    have hmaps : MapsTo (fun r : ℝ ↦ r + t₀) (Ici 0) (Ici t₀) := fun r hr ↦
      show t₀ ≤ r + t₀ by linarith [show 0 ≤ r from hr]
    have hcomp := (hx.hasDerivWithinAt hst).scomp s
      ((hasDerivAt_id' s).add_const t₀).hasDerivWithinAt hmaps
    simpa only [Function.comp_def, one_smul] using hcomp
  · have hsub : 0 ≤ t - t₀ := sub_nonneg.mpr (mem_Ici.mp ht)
    refine ⟨by simpa only [sub_add_cancel] using hy.mem hsub, ?_⟩
    have hmaps : MapsTo (fun r : ℝ ↦ r - t₀) (Ici t₀) (Ici 0) := fun r hr ↦
      sub_nonneg.mpr hr
    have hcomp := (hy.hasDerivWithinAt hsub).scomp t
      ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt hmaps
    simpa only [Function.comp_def, one_smul, sub_add_cancel] using hcomp

/-- Forward tail restart: if `x` solves from `t₀` and `t₀ ≤ t₁`, then `s ↦ x (s + t₁)` solves
from `0` starting at `x t₁`. -/
theorem IsAutForwardSolOn.shift_from (hx : IsAutForwardSolOn f X t₀ x₀ x) {t₁ : ℝ}
    (ht₁ : t₀ ≤ t₁) : IsAutForwardSolOn f X 0 (x t₁) (fun s ↦ x (s + t₁)) := by
  refine ⟨by simp, fun s hs ↦ ?_⟩
  have hst : t₀ ≤ s + t₁ := by linarith [mem_Ici.mp hs]
  refine ⟨hx.mem hst, ?_⟩
  have hmaps : MapsTo (fun r : ℝ ↦ r + t₁) (Ici 0) (Ici t₀) := fun r hr ↦
    show t₀ ≤ r + t₁ by linarith [show 0 ≤ r from hr]
  have hcomp := (hx.hasDerivWithinAt hst).scomp s
    ((hasDerivAt_id' s).add_const t₁).hasDerivWithinAt hmaps
  simpa only [Function.comp_def, one_smul] using hcomp

end Accessors

/-- A subset `S ⊆ X` is **globally uniformly asymptotically stable (GUAS) on `X`** for the
autonomous ODE `x' = f x` if `S` is nonempty, every initial state `x₀ ∈ X` admits a unique global
forward solution in `X`, and `S` is uniformly stable, uniformly globally bounded, and uniformly
globally attractive relative to `Metric.thickening · S` on `X`. -/
def IsAutGUASOn (f : E → E) (X S : Set E) : Prop :=
  S.Nonempty ∧ S ⊆ X ∧
    (∀ t₀ : ℝ, ∀ x₀ ∈ X,
      (∃ x : ℝ → E, IsAutForwardSolOn f X t₀ x₀ x) ∧
      (∀ x₁ x₂ : ℝ → E, IsAutForwardSolOn f X t₀ x₀ x₁ →
        IsAutForwardSolOn f X t₀ x₀ x₂ → EqOn x₁ x₂ (Ici t₀))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀, x t ∈ thickening ε S) ∧
    (∀ δ > 0, ∃ ε > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀, x t ∈ thickening ε S) ∧
    (∀ ε > 0, ∀ δ > 0, ∃ T > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀ + T, x t ∈ thickening ε S)

/-- Definitional unfolding of `ODE.IsAutGUASOn`. -/
theorem isAutGUASOn_def (f : E → E) (X S : Set E) :
    IsAutGUASOn f X S = (S.Nonempty ∧ S ⊆ X ∧
      (∀ t₀ : ℝ, ∀ x₀ ∈ X,
        (∃ x : ℝ → E, IsAutForwardSolOn f X t₀ x₀ x) ∧
        (∀ x₁ x₂ : ℝ → E, IsAutForwardSolOn f X t₀ x₀ x₁ →
          IsAutForwardSolOn f X t₀ x₀ x₂ → EqOn x₁ x₂ (Ici t₀))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
        IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀, x t ∈ thickening ε S) ∧
      (∀ δ > 0, ∃ ε > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
        IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀, x t ∈ thickening ε S) ∧
      (∀ ε > 0, ∀ δ > 0, ∃ T > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
        IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀ + T, x t ∈ thickening ε S)) := rfl

/-- Characterization of `ODE.IsAutGUASOn`. -/
@[grind =]
theorem isAutGUASOn_iff {f : E → E} {X S : Set E} :
    IsAutGUASOn f X S ↔ S.Nonempty ∧ S ⊆ X ∧
      (∀ t₀ : ℝ, ∀ x₀ ∈ X,
        (∃ x : ℝ → E, IsAutForwardSolOn f X t₀ x₀ x) ∧
        (∀ x₁ x₂ : ℝ → E, IsAutForwardSolOn f X t₀ x₀ x₁ →
          IsAutForwardSolOn f X t₀ x₀ x₂ → EqOn x₁ x₂ (Ici t₀))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
        IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀, x t ∈ thickening ε S) ∧
      (∀ δ > 0, ∃ ε > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
        IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀, x t ∈ thickening ε S) ∧
      (∀ ε > 0, ∀ δ > 0, ∃ T > 0, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
        IsAutForwardSolOn f X t₀ x₀ x → ∀ t ≥ t₀ + T, x t ∈ thickening ε S) := Iff.rfl

/-- Verifies `ODE.IsAutGUASOn` from the `t₀ = 0` statements via autonomous time translation. -/
theorem isAutGUASOn_of_zero {f : E → E} {X S : Set E}
    (hne : S.Nonempty) (hsub : S ⊆ X)
    (hwell : ∀ x₀ ∈ X, (∃ x : ℝ → E, IsAutForwardSolOn f X 0 x₀ x) ∧
      (∀ x₁ x₂ : ℝ → E, IsAutForwardSolOn f X 0 x₀ x₁ →
        IsAutForwardSolOn f X 0 x₀ x₂ → EqOn x₁ x₂ (Ici 0)))
    (hstab : ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X 0 x₀ x → ∀ t ≥ 0, x t ∈ thickening ε S)
    (hbdd : ∀ δ > 0, ∃ ε > 0, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X 0 x₀ x → ∀ t ≥ 0, x t ∈ thickening ε S)
    (hattr : ∀ ε > 0, ∀ δ > 0, ∃ T > 0, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X 0 x₀ x → ∀ t ≥ T, x t ∈ thickening ε S) :
    IsAutGUASOn f X S := by
  refine ⟨hne, hsub, fun t₀ x₀ hx₀ ↦ ?_, fun ε hε ↦ ?_, fun δ hδ ↦ ?_, fun ε hε δ hδ ↦ ?_⟩
  · obtain ⟨⟨x, hx⟩, huniq⟩ := hwell x₀ hx₀
    refine ⟨⟨fun t ↦ x (t - t₀), isAutForwardSolOn_shift_iff.mpr (by simpa using hx)⟩,
      fun x₁ x₂ hx₁ hx₂ t ht ↦ ?_⟩
    have hEq := huniq _ _ (isAutForwardSolOn_shift_iff.mp hx₁)
      (isAutForwardSolOn_shift_iff.mp hx₂) (show 0 ≤ t - t₀ by linarith [mem_Ici.mp ht])
    simpa only [sub_add_cancel] using hEq
  · obtain ⟨δ, hδ, hδ_prop⟩ := hstab ε hε
    refine ⟨δ, hδ, fun t₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hmem := hδ_prop x₀ hx₀ _ (isAutForwardSolOn_shift_iff.mp hx) (t - t₀) (sub_nonneg.mpr ht)
    simpa only [sub_add_cancel] using hmem
  · obtain ⟨ε, hε, hε_prop⟩ := hbdd δ hδ
    refine ⟨ε, hε, fun t₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hmem := hε_prop x₀ hx₀ _ (isAutForwardSolOn_shift_iff.mp hx) (t - t₀) (sub_nonneg.mpr ht)
    simpa only [sub_add_cancel] using hmem
  · obtain ⟨T, hT, hT_prop⟩ := hattr ε hε δ hδ
    refine ⟨T, hT, fun t₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hmem := hT_prop x₀ hx₀ _ (isAutForwardSolOn_shift_iff.mp hx) (t - t₀) (by linarith)
    simpa only [sub_add_cancel] using hmem

end ForwardSolAndGUASDefs

/-! ### 2. Set-Target LaSalle Invariance Principle -/

section SetLaSalle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma set_lasalle_trajectory_setup {X : Set E} {f : E → E} {x : ℝ → E}
    {V W : E → ℝ} {vd : ℝ → ℝ}
    (hf : ContinuousOn f X) (hx_mem : ∀ t ≥ 0, x t ∈ X)
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Ici 0) t)
    (hV : ContinuousOn V X) (hK : IsCompact {y ∈ X | V y ≤ V (x 0)})
    (hW_nonneg : ∀ y ∈ X, 0 ≤ W y) (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (x t)) :
    AntitoneOn (V ∘ x) (Ici 0) ∧ (∀ t ≥ 0, x t ∈ {y ∈ X | V y ≤ V (x 0)}) ∧
      BddBelow ((V ∘ x) '' Ici 0) ∧ ∃ M : ℝ, ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s| := by
  have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) := hV.comp hx_cont fun t ht ↦ hx_mem t ht
  have hanti : AntitoneOn (V ∘ x) (Ici 0) := fun s hs t _ hst ↦ by
    simpa using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hVx_cont.mono (fun _ hr ↦ hs.trans hr)) (fun r hr ↦ hVd r (hs.trans hr))
      (fun r hr ↦ by
        simpa using (hVd_le r (hs.trans hr)).trans
          (neg_nonpos.mpr (hW_nonneg _ (hx_mem _ (hs.trans hr)))))
      hst
  have hxK : ∀ t ≥ 0, x t ∈ {y ∈ X | V y ≤ V (x 0)} := fun t ht ↦
    ⟨hx_mem t ht, hanti le_rfl ht ht⟩
  have hVbdd : BddBelow ((V ∘ x) '' Ici 0) := by
    obtain ⟨m, hm⟩ := (hK.image_of_continuousOn (hV.mono fun _ hy ↦ hy.1)).bddBelow
    exact ⟨m, fun _ ⟨t, ht, hyt⟩ ↦ hyt ▸ hm ⟨x t, hxK t ht, rfl⟩⟩
  obtain ⟨M, hMK⟩ := (hK.image_of_continuousOn (hf.mono fun _ hy ↦ hy.1)).isBounded.exists_norm_le
  refine ⟨hanti, hxK, hVbdd, M, fun s hs t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ hx_deriv r hr) (fun r hr ↦ hMK (f (x r)) ⟨x r, hxK r hr, rfl⟩) hs ht

omit [NormedSpace ℝ E] in
private lemma eq_zero_of_rightDeriv_le_neg_on {K : Set E} {x z_tilde : ℝ → E} {τ : ℕ → ℝ}
    {M : ℝ} {V V' : ℝ → ℝ} {W : E → ℝ}
    (hxK : ∀ t ≥ 0, x t ∈ K) (hztK : ∀ t ≥ 0, z_tilde t ∈ K) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ : Tendsto τ atTop atTop)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (z_tilde t)))
    (hxLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s|)
    (hVcont : ContinuousOn V (Ici 0)) (hVbdd : BddBelow (V '' Ici 0))
    (hVd : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici t) t) (hVle : ∀ t ≥ 0, V' t ≤ -W (x t))
    (hWcont : ContinuousOn W K) (hWnonneg : ∀ y ∈ K, 0 ≤ W y) {t : ℝ} (ht : 0 ≤ t) :
    W (z_tilde t) = 0 := by
  have hanti : AntitoneOn V (Ici 0) := fun a ha _ _ hab ↦ by
    simpa using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hVcont.mono (fun _ hs ↦ ha.trans hs)) (fun s hs ↦ hVd s (ha.trans hs))
      (fun s hs ↦ by
        simpa using (hVle s (ha.trans hs)).trans
          (neg_nonpos.mpr (hWnonneg _ (hxK _ (ha.trans hs))))) hab
  let L : ℝ := sInf (V '' Ici 0)
  have hV_tendsto : Tendsto V atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (V '' Ici (0 : ℝ)).Nonempty := Set.Nonempty.image V ⟨0, mem_Ici.mpr le_rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hVbdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT0 hs0 ((le_max_left T 0).trans hs)]
  by_contra hne
  have hpos : 0 < W (z_tilde t) := lt_of_le_of_ne (hWnonneg _ (hztK t ht)) (Ne.symm hne)
  set c : ℝ := W (z_tilde t) / 2
  obtain ⟨η, hη, hWη⟩ := Metric.continuousOn_iff.mp hWcont (z_tilde t) (hztK t ht) c (half_pos hpos)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := η / (2 * max M 1)
  have hδ : 0 < δ := div_pos hη (mul_pos zero_lt_two hM'pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim t ht) (η / 2) (half_pos hη)
  have hev_drop : ∀ᶠ k in atTop, V (τ k + t + δ) - V (τ k + t) ≤ -c * δ :=
    eventually_atTop.mpr ⟨N, fun k hk ↦ by
      have ha0 : 0 ≤ τ k + t := add_nonneg (hτ0 k) ht
      have hsub : Icc (τ k + t) (τ k + t + δ) ⊆ Ici 0 := fun _ hs ↦ ha0.trans hs.1
      have hg := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ V s + c * s)
        (V' := fun s ↦ V' s + c) (lam := 0)
        ((hVcont.mono hsub).add (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ (hVd s (ha0.trans hs.1)).add
          (by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := ha0.trans hs.1
          have hdist : ‖x s - z_tilde t‖ < η := by
            calc ‖x s - z_tilde t‖ ≤ ‖x s - x (τ k + t)‖ + ‖x (τ k + t) - z_tilde t‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ max M 1 * |s - (τ k + t)| + ‖x (τ k + t) - z_tilde t‖ := by
                  gcongr; exact (hxLip (τ k + t) ha0 s hs0).trans (mul_le_mul_of_nonneg_right
                    (le_max_left M 1) (abs_nonneg _))
              _ < max M 1 * δ + η / 2 := by
                  have habs : |s - (τ k + t)| ≤ δ := by
                    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
                  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left habs hM'pos.le)
                    (by simpa [dist_eq_norm] using hN k hk)
              _ = η := by dsimp [δ]; field_simp [hM'pos.ne']; ring
          have hclose := hWη (x s) (hxK s hs0) (by simpa [dist_eq_norm] using hdist)
          rw [Real.dist_eq] at hclose
          have hc_eq : W (z_tilde t) - c = c := by dsimp [c]; ring
          linarith [(abs_lt.mp hclose).1, hVle s hs0, hc_eq])
        ⟨le_add_of_nonneg_right hδ.le, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hg; linarith⟩
  have hτt : Tendsto (fun k ↦ τ k + t) atTop atTop := tendsto_atTop_add_const_right atTop t hτ
  have hdiff : Tendsto (fun k ↦ V (τ k + t + δ) - V (τ k + t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hV_tendsto.comp (tendsto_atTop_add_const_right atTop δ hτt)).sub (hV_tendsto.comp hτt)
  have hle0 : (0 : ℝ) ≤ -c * δ := le_of_tendsto hdiff hev_drop
  nlinarith [show 0 < c from half_pos hpos]

private lemma exists_shiftedLimitCurve_subseq_on {K : Set E} (hK : IsCompact K) {x : ℝ → E}
    {M : ℝ} (hxK : ∀ t ≥ 0, x t ∈ K)
    (hxLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s|)
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k) (hs_top : Tendsto s atTop atTop) :
    ∃ z_bar ∈ K, ∃ φ : ℕ → ℕ, (∀ k, 0 ≤ s (φ k)) ∧
      Tendsto (fun k ↦ s (φ k)) atTop atTop ∧ ∀ v₀ : E,
      Dynamics.shiftedLimitCurve x (s ∘ φ) v₀ 0 = z_bar ∧
      (∀ t ≥ 0, Dynamics.shiftedLimitCurve x (s ∘ φ) v₀ t ∈ K ∧
        Tendsto (fun k ↦ x ((s ∘ φ) k + t)) atTop
          (𝓝 (Dynamics.shiftedLimitCurve x (s ∘ φ) v₀ t))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun n : ℕ ↦ fun q : {q : ℚ // 0 ≤ (q : ℝ)} ↦
      (⟨x (s n + (q : ℝ)), hxK _ (add_nonneg (hs0 n) q.property)⟩ : K))
  let τ : ℕ → ℝ := s ∘ φ
  have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ hs0 (φ k)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hconv : ∀ t ≥ 0, ∃ y ∈ K, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 y) := fun t ht ↦ by
    refine cauchySeq_tendsto_of_isComplete hK.isComplete
      (fun k ↦ hxK _ (add_nonneg (hτ0 k) ht)) (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hgap_pos : 0 < ε / ((3 : ℝ) * max M 1) := div_pos hε (mul_pos (by norm_num) hM'pos)
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hgap_pos)
    have hq0 : 0 ≤ (q : ℝ) := ht.trans hqt.le
    have hstep : ∀ k, dist (x (τ k + t)) (x (τ k + (q : ℝ))) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖x (τ k + t) - x (τ k + (q : ℝ))‖ ≤ M * |t - (q : ℝ)| := by
            simpa only [add_sub_add_left_eq_sub] using
              hxLip (τ k + (q : ℝ)) (add_nonneg (hτ0 k) hq0) (τ k + t) (add_nonneg (hτ0 k) ht)
        _ ≤ max M 1 * |t - (q : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
        _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left
            (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]; linarith) hM'pos
        _ = ε / 3 := by field_simp [hM'pos.ne']
    have hrat :=
      continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) ⟨q, hq0⟩)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hrat.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hq_dist : dist (x (τ m + (q : ℝ))) (x (τ n + (q : ℝ))) < ε / 3 := hN m hm n hn
    linarith [dist_triangle4 (x (τ m + t)) (x (τ m + (q : ℝ))) (x (τ n + (q : ℝ))) (x (τ n + t)),
      hstep m, hq_dist, dist_comm (x (τ n + (q : ℝ))) (x (τ n + t)) ▸ hstep n]
  obtain ⟨z_bar, hz_bar_K, hz_bar_lim⟩ := hconv 0 le_rfl
  refine ⟨z_bar, hz_bar_K, φ, hτ0, hs_top.comp hφ.tendsto_atTop, fun v₀ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact Dynamics.shiftedLimitCurve_zero_eq_of_tendsto v₀
      (by simpa only [τ, Function.comp_apply, add_zero] using hz_bar_lim)
  · obtain ⟨y, hyK, hy⟩ := hconv t ht
    have heq := Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg v₀ ht hy
    exact ⟨heq ▸ hyK, heq ▸ hy⟩

/-- **Set-target LaSalle invariance principle on an invariant subset `X`**: if `x` solves
`x' = f(x)` on `[0, ∞)` inside `X` (`hf : ContinuousOn f X`), remains in a compact sublevel
`K = {y ∈ X | V y ≤ V (x 0)}` along which `(V ∘ x)' ≤ -W(x) ≤ 0`, and every complete forward
solution remaining in `K ∩ {W = 0}` stays inside `S`, then `S` is nonempty and
`Metric.infDist (x t) S → 0` as `t → +∞`. -/
theorem tendsto_infDist_zero_of_lasalleOn {X S : Set E} {f : E → E} {x : ℝ → E}
    {V W : E → ℝ} {vd : ℝ → ℝ}
    (hf : ContinuousOn f X) (hx_mem : ∀ t ≥ 0, x t ∈ X)
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Ici 0) t)
    (hV : ContinuousOn V X) (hK : IsCompact {y ∈ X | V y ≤ V (x 0)})
    (hW : ContinuousOn W X) (hW_nonneg : ∀ y ∈ X, 0 ≤ W y)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (x t))
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ X | V y ≤ V (x 0) ∧ W y = 0}) → ∀ t ≥ 0, z t ∈ S) :
    S.Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (x t) S) atTop (𝓝 0) := by
  obtain ⟨_, hxK, hVbdd, M, hxLip⟩ :=
    set_lasalle_trajectory_setup hf hx_mem hx_deriv hV hK hW_nonneg hVd hVd_le
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    hV.comp (fun t ht ↦ (hx_deriv t ht).continuousWithinAt) fun t ht ↦ hx_mem t ht
  have hK_sub_X : {y ∈ X | V y ≤ V (x 0)} ⊆ X := fun _ hy ↦ hy.1
  have hS_ne : S.Nonempty := by
    obtain ⟨z_bar, _, τ, hτ0, _, hτ_top, _, hcl, hlim, _, hz_deriv⟩ :=
      Dynamics.exists_shiftedLimitCurve_hasDerivAt_of_autonomous hK hxK (hf.mono hK_sub_X)
        (fun t ht ↦ hx_deriv t ht)
    let z_tilde := Dynamics.shiftedLimitCurve x τ (f z_bar)
    have hztK : ∀ t ≥ 0, z_tilde t ∈ {y ∈ X | V y ≤ V (x 0)} := fun t ht ↦ (hcl t ht).2
    have hzt_in : ∀ t ≥ 0, z_tilde t ∈ {y ∈ X | V y ≤ V (x 0) ∧ W y = 0} := fun t ht ↦
      ⟨(hztK t ht).1, (hztK t ht).2,
        eq_zero_of_rightDeriv_le_neg_on hxK hztK hτ0 hτ_top hlim hxLip hVx_cont hVbdd hVd hVd_le
          (hW.mono hK_sub_X) (fun y hy ↦ hW_nonneg y hy.1) ht⟩
    exact ⟨z_tilde 0, hinv z_tilde hz_deriv hzt_in 0 le_rfl⟩
  refine ⟨hS_ne, ?_⟩
  rw [Metric.tendsto_atTop]
  by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose s hs_ge hs_dist using fun k : ℕ ↦ hfreq (k : ℝ)
  obtain ⟨z_bar, -, φ, hτ0, hτ_top, hlim_all⟩ := exists_shiftedLimitCurve_subseq_on hK hxK hxLip
    (fun k ↦ (Nat.cast_nonneg k).trans (hs_ge k))
    (tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop)
  obtain ⟨hz0, hzt⟩ := hlim_all (f z_bar)
  let τ := s ∘ φ
  let z_tilde := Dynamics.shiftedLimitCurve x τ (f z_bar)
  have hlim : ∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (z_tilde t)) :=
    fun t ht ↦ (hzt t ht).2
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z_tilde (f (z_tilde t)) t := fun t ht ↦
    Dynamics.hasDerivAt_shiftedLimitCurve_of_autonomous hK hxK hτ0 (hf.mono hK_sub_X)
      (fun u hu ↦ hx_deriv u hu) hz0 hlim ht
  have hz_in : ∀ t ≥ 0, z_tilde t ∈ {y ∈ X | V y ≤ V (x 0) ∧ W y = 0} := fun t ht ↦
    ⟨(hzt t ht).1.1, (hzt t ht).1.2,
      eq_zero_of_rightDeriv_le_neg_on hxK (fun u hu ↦ (hzt u hu).1) hτ0 hτ_top hlim hxLip
        hVx_cont hVbdd hVd hVd_le (hW.mono hK_sub_X) (fun y hy ↦ hW_nonneg y hy.1) ht⟩
  have hz0_S : z_tilde 0 ∈ S := hinv z_tilde hz_deriv hz_in 0 le_rfl
  have hlim0 : Tendsto (fun k ↦ x (τ k)) atTop (𝓝 (z_tilde 0)) := by
    simpa only [add_zero] using hlim 0 le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
  have hinf_lt : Metric.infDist (x (τ N)) S < ε :=
    (Metric.infDist_le_dist_of_mem hz0_S).trans_lt (hN N le_rfl)
  have hge := hs_dist (φ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hge
  exact not_lt_of_ge hge hinf_lt

/-- Thickening-entry corollary of `ODE.tendsto_infDist_zero_of_lasalleOn`. -/
theorem tendsto_thickening_of_lasalleOn {X S : Set E} {f : E → E} {x : ℝ → E}
    {V W : E → ℝ} {vd : ℝ → ℝ}
    (hf : ContinuousOn f X) (hx_mem : ∀ t ≥ 0, x t ∈ X)
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Ici 0) t)
    (hV : ContinuousOn V X) (hK : IsCompact {y ∈ X | V y ≤ V (x 0)})
    (hW : ContinuousOn W X) (hW_nonneg : ∀ y ∈ X, 0 ≤ W y)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (x t))
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ X | V y ≤ V (x 0) ∧ W y = 0}) → ∀ t ≥ 0, z t ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, x t ∈ thickening ε S := by
  obtain ⟨hS_ne, hinf⟩ := tendsto_infDist_zero_of_lasalleOn hf hx_mem hx_deriv hV hK hW hW_nonneg
    hVd hVd_le hinv
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hinf ε hε
  refine eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩
  have hlt := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
  exact (Metric.mem_thickening_iff_infDist_lt hS_ne).mpr hlt

end SetLaSalle

/-! ### 3. Global Uniform Asymptotic Stability via Set-Target LaSalle -/

section SetGUAS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma gronwall_diff_on_compact {f : E → E} {X K : Set E} {L : ℝ}
    (hL : ∀ y ∈ K, ∀ z ∈ K, ‖f y - f z‖ ≤ L * ‖y - z‖)
    {x y : ℝ → E} (hx : IsAutForwardSolOn f X 0 (x 0) x)
    (hy : IsAutForwardSolOn f X 0 (y 0) y)
    (hxK : ∀ t ≥ 0, x t ∈ K) (hyK : ∀ t ≥ 0, y t ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    ‖y t - x t‖ ≤ ‖y 0 - x 0‖ * Real.exp (max L 0 * t) := by
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s ↦ y s - x s) (f' := fun s ↦ f (y s) - f (x s))
    (δ := ‖y 0 - x 0‖) (K := max L 0) (ε := 0) (a := 0) (b := t)
    ((hy.continuousOn.sub hx.continuousOn).mono Icc_subset_Ici_self)
    (fun s hs ↦ ((hy.hasDerivWithinAt hs.1).sub (hx.hasDerivWithinAt hs.1)).mono
      (Ici_subset_Ici.mpr hs.1))
    le_rfl
    (fun s hs ↦ by
      rw [add_zero]
      exact (hL (y s) (hyK s hs.1) (x s) (hxK s hs.1)).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
    t ⟨ht, le_rfl⟩
  simpa only [gronwallBound_ε0, sub_zero] using hgr

/-- **LaSalle GUAS theorem on a closed forward-invariant set `X`**: on a proper real normed space
`E`, if `X` is closed, `S ⊆ X` is nonempty and compact, `f` is continuous and locally Lipschitz on
compact subsets of `X` with unique global forward solutions in `X`, and `(V, W)` is a continuous
radially unbounded Lyapunov pair on `X` vanishing on `S`, strictly positive on `X \ S`, with
`V̇ ≤ -W ≤ 0` along solutions in `X` and `∀ z` complete solution in `{y ∈ X | W y = 0} ⟹ z ⊆ S`,
then `S` is globally uniformly asymptotically stable on `X`. -/
theorem isAutGUASOn_of_lasalle [ProperSpace E] {X S : Set E} {f : E → E} {V W : E → ℝ}
    (hX : IsClosed X) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hSX : S ⊆ X)
    (hf_cont : ContinuousOn f X)
    (hf_lip : ∀ K : Set E, IsCompact K → K ⊆ X →
      ∃ L : ℝ, ∀ y ∈ K, ∀ z ∈ K, ‖f y - f z‖ ≤ L * ‖y - z‖)
    (hwell : ∀ x₀ ∈ X, (∃ x : ℝ → E, IsAutForwardSolOn f X 0 x₀ x) ∧
      (∀ x₁ x₂ : ℝ → E, IsAutForwardSolOn f X 0 x₀ x₁ →
        IsAutForwardSolOn f X 0 x₀ x₂ → EqOn x₁ x₂ (Ici 0)))
    (hV_cont : ContinuousOn V X) (hV_zero : ∀ y ∈ S, V y = 0)
    (hV_pos : ∀ y ∈ X, y ∉ S → 0 < V y)
    (hV_rad : ∀ M : ℝ, Bornology.IsBounded {y ∈ X | V y ≤ M})
    (hW_cont : ContinuousOn W X) (hW_nonneg : ∀ y ∈ X, 0 ≤ W y)
    (hlyap : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsAutForwardSolOn f X 0 x₀ x →
      ∀ t ≥ 0, ∃ vd : ℝ, HasDerivWithinAt (V ∘ x) vd (Ici t) t ∧ vd ≤ -W (x t))
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ X | W y = 0}) → ∀ t ≥ 0, z t ∈ S) :
    IsAutGUASOn f X S := by
  classical
  have hsublevel_comp : ∀ M : ℝ, IsCompact {y ∈ X | V y ≤ M} := fun M ↦
    Metric.isCompact_of_isClosed_isBounded
      (hV_cont.preimage_isClosed_of_isClosed hX isClosed_Iic) (hV_rad M)
  have hV_anti : ∀ {x₀ : E} {x : ℝ → E}, x₀ ∈ X → IsAutForwardSolOn f X 0 x₀ x →
      AntitoneOn (V ∘ x) (Ici 0) := by
    intro x₀ x hx₀ hx
    choose vd hvd_d hvd_le using hlyap x₀ hx₀ x hx
    let vd' : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then vd t ht else 0
    exact fun a ha _ _ hab ↦ by
      simpa using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (g' := vd') (lam := 0)
        ((hV_cont.comp hx.continuousOn fun t ht ↦ hx.mem ht).mono fun _ hr ↦ ha.trans hr)
        (fun s hs ↦ by
          dsimp [vd']; rw [dite_eq_left (ha.trans hs)]; exact hvd_d s (ha.trans hs))
        (fun s hs ↦ by
          dsimp [vd']; rw [dite_eq_left (ha.trans hs)]
          simpa using (hvd_le s (ha.trans hs)).trans
            (neg_nonpos.mpr (hW_nonneg _ (hx.mem (ha.trans hs))))) hab
  have hstab : ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X 0 x₀ x → ∀ t ≥ 0, x t ∈ thickening ε S := by
    intro ε hε
    let K_collar : Set E := {y ∈ X | V y ≤ 1} \ thickening ε S
    have hK_collar : IsCompact K_collar :=
      (hsublevel_comp 1).diff isOpen_thickening
    obtain ⟨m, hm_pos, hm_le1, hm_le⟩ :
        ∃ m > (0 : ℝ), m ≤ 1 ∧ ∀ y ∈ K_collar, m ≤ V y := by
      rcases K_collar.eq_empty_or_nonempty with h_empty | h_ne
      · exact ⟨1, one_pos, le_rfl, fun y hy ↦ by simp [h_empty] at hy⟩
      · obtain ⟨y₀, hy₀, hy₀_min⟩ :=
          hK_collar.exists_isMinOn h_ne (hV_cont.mono fun _ hy ↦ hy.1.1)
        have hy₀_notS : y₀ ∉ S := fun hyS ↦
          hy₀.2 (self_subset_thickening hε S hyS)
        exact ⟨min 1 (V y₀), lt_min one_pos (hV_pos y₀ hy₀.1.1 hy₀_notS), min_le_left _ _,
          fun y hy ↦ (min_le_right _ _).trans (hy₀_min hy)⟩
    have hV_lt_imp : ∀ y ∈ X, V y < m → y ∈ thickening ε S := by
      intro y hyX hyV
      by_contra hy_not
      exact absurd (hm_le y ⟨⟨hyX, hyV.le.trans hm_le1⟩, hy_not⟩) (not_le_of_gt hyV)
    have hclosed_ge : IsClosed {y ∈ X | m ≤ V y} :=
      hV_cont.preimage_isClosed_of_isClosed hX isClosed_Ici
    have hS_sub_open : S ⊆ ({y ∈ X | m ≤ V y} : Set E)ᶜ := fun s hs hmem ↦ by
      rw [mem_ofPred_eq] at hmem
      linarith [hV_zero s hs]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hS_comp.exists_thickening_subset_open hclosed_ge.isOpen_compl
      hS_sub_open
    refine ⟨δ, hδ_pos, fun x₀ hx₀ x hx t ht ↦ ?_⟩
    have hVx₀ : V x₀ < m := by
      by_contra hge
      push Not at hge
      exact hδ_sub hx₀.2 ⟨hx₀.1, hge⟩
    have hVt : V (x t) < m := by
      calc V (x t) ≤ V (x 0) := hV_anti hx₀.1 hx le_rfl ht ht
        _ = V x₀ := by rw [hx.init]
        _ < m := hVx₀
    exact hV_lt_imp (x t) (hx.mem ht) hVt
  have hbdd : ∀ δ > 0, ∃ ε > 0, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X 0 x₀ x → ∀ t ≥ 0, x t ∈ thickening ε S := by
    intro δ hδ
    let C_δ : Set E := X ∩ cthickening δ S
    have hC_comp : IsCompact C_δ :=
      (hS_comp.cthickening).of_isClosed_subset (hX.inter isClosed_cthickening) inter_subset_right
    rcases C_δ.eq_empty_or_nonempty with h_empty | h_ne
    · refine ⟨1, one_pos, fun x₀ hx₀ ↦ ?_⟩
      have hmem : x₀ ∈ C_δ := ⟨hx₀.1, thickening_subset_cthickening δ S hx₀.2⟩
      rw [h_empty] at hmem; exact False.elim hmem
    · obtain ⟨y_max, _, hy_max⟩ :=
        hC_comp.exists_isMaxOn h_ne (hV_cont.mono inter_subset_left)
      let K_M : Set E := {y ∈ X | V y ≤ V y_max}
      have hKM_comp : IsCompact K_M := hsublevel_comp (V y_max)
      obtain ⟨s₀, hs₀⟩ := hS_ne
      obtain ⟨R, hR⟩ := hKM_comp.isBounded.subset_closedBall s₀
      refine ⟨max R 0 + 1, by positivity, fun x₀ hx₀ x hx t ht ↦ ?_⟩
      have hx₀_C : x₀ ∈ C_δ := ⟨hx₀.1, thickening_subset_cthickening δ S hx₀.2⟩
      have hxt_K : x t ∈ K_M := by
        refine ⟨hx.mem ht, ?_⟩
        calc V (x t) ≤ V (x 0) := hV_anti hx₀.1 hx le_rfl ht ht
          _ = V x₀ := by rw [hx.init]
          _ ≤ V y_max := hy_max hx₀_C
      have hdist : dist (x t) s₀ < max R 0 + 1 := by
        have h1 := mem_closedBall.mp (hR hxt_K)
        linarith [le_max_left R 0]
      exact (Metric.mem_thickening_iff).mpr ⟨s₀, hs₀, hdist⟩
  have hattr : ∀ ε > 0, ∀ δ > 0, ∃ T > 0, ∀ x₀ ∈ X ∩ thickening δ S, ∀ x : ℝ → E,
      IsAutForwardSolOn f X 0 x₀ x → ∀ t ≥ T, x t ∈ thickening ε S := by
    intro ε hε δ hδ
    obtain ⟨δ₁, hδ₁, hδ₁_stab⟩ := hstab ε hε
    let C_δ : Set E := X ∩ cthickening δ S
    have hC_comp : IsCompact C_δ :=
      (hS_comp.cthickening).of_isClosed_subset (hX.inter isClosed_cthickening) inter_subset_right
    rcases C_δ.eq_empty_or_nonempty with h_empty | h_ne
    · refine ⟨1, one_pos, fun x₀ hx₀ ↦ ?_⟩
      have hmem : x₀ ∈ C_δ := ⟨hx₀.1, thickening_subset_cthickening δ S hx₀.2⟩
      rw [h_empty] at hmem; exact False.elim hmem
    · obtain ⟨y_max, _, hy_max⟩ :=
        hC_comp.exists_isMaxOn h_ne (hV_cont.mono inter_subset_left)
      let K_M : Set E := {y ∈ X | V y ≤ V y_max}
      have hKM_comp : IsCompact K_M := hsublevel_comp (V y_max)
      obtain ⟨L, hL⟩ := hf_lip K_M hKM_comp fun _ hy ↦ hy.1
      have hpoint : ∀ x₀ ∈ C_δ, ∃ T₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
          ∀ y₀ ∈ X ∩ thickening δ S, y₀ ∈ ball x₀ r₀ → ∀ y : ℝ → E,
            IsAutForwardSolOn f X 0 y₀ y → ∀ t ≥ T₀, y t ∈ thickening ε S := by
        intro x₀ hx₀
        obtain ⟨x, hx_sol⟩ := (hwell x₀ hx₀.1).1
        choose vd hvd_d hvd_le using hlyap x₀ hx₀.1 x hx_sol
        let vd' : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then vd t ht else 0
        have hx_sub_comp : IsCompact {z ∈ X | V z ≤ V (x 0)} := hsublevel_comp (V (x 0))
        have hev := tendsto_thickening_of_lasalleOn (vd := vd') hf_cont
          (fun t ht ↦ hx_sol.mem ht)
          (fun t ht ↦ hx_sol.hasDerivWithinAt ht) hV_cont hx_sub_comp hW_cont hW_nonneg
          (fun t ht ↦ by dsimp [vd']; rw [dite_eq_left ht]; exact hvd_d t ht)
          (fun t ht ↦ by dsimp [vd']; rw [dite_eq_left ht]; exact hvd_le t ht)
          (fun z hz_d hz_in t ht ↦ hinv z hz_d
            (fun s hs ↦ ⟨(hz_in s hs).1, (hz_in s hs).2.2⟩) t ht)
          (half_pos hδ₁)
        obtain ⟨T₀, hT₀_mem⟩ := eventually_atTop.mp hev
        let T : ℝ := max T₀ 1
        have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hxT_mem : x T ∈ thickening (δ₁ / 2) S := hT₀_mem T (le_max_left _ _)
        let r₀ : ℝ := (δ₁ / 2) * Real.exp (-(max L 0 * T))
        have hr₀_pos : 0 < r₀ := by positivity
        refine ⟨T, hT_pos, r₀, hr₀_pos, fun y₀ hy₀ hy₀_ball y hy_sol t ht ↦ ?_⟩
        have hy₀_C : y₀ ∈ C_δ := ⟨hy₀.1, thickening_subset_cthickening δ S hy₀.2⟩
        have hxKM : ∀ s ≥ 0, x s ∈ K_M := fun s hs ↦
          ⟨hx_sol.mem hs, (hV_anti hx₀.1 hx_sol le_rfl hs hs).trans
            (by simpa only [Function.comp_apply, hx_sol.init] using
              show V x₀ ≤ V y_max from hy_max hx₀)⟩
        have hyKM : ∀ s ≥ 0, y s ∈ K_M := fun s hs ↦
          ⟨hy_sol.mem hs, (hV_anti hy₀.1 hy_sol le_rfl hs hs).trans
            (by simpa only [Function.comp_apply, hy_sol.init] using
              show V y₀ ≤ V y_max from hy_max hy₀_C)⟩
        have hgr := gronwall_diff_on_compact hL (x := x) (y := y)
          (by simpa only [hx_sol.init] using hx_sol) (by simpa only [hy_sol.init] using hy_sol)
          hxKM hyKM hT_pos.le
        rw [hx_sol.init, hy_sol.init] at hgr
        have hyx_lt : ‖y T - x T‖ < δ₁ / 2 := by
          have hy₀_lt : ‖y₀ - x₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hy₀_ball
          have hexp_pos : 0 < Real.exp (max L 0 * T) := Real.exp_pos _
          calc ‖y T - x T‖ ≤ ‖y₀ - x₀‖ * Real.exp (max L 0 * T) := hgr
            _ < r₀ * Real.exp (max L 0 * T) := (mul_lt_mul_iff_left₀ hexp_pos).mpr hy₀_lt
            _ = δ₁ / 2 := by
                dsimp [r₀]
                rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne', mul_one]
        obtain ⟨s, hsS, hxs⟩ := Metric.mem_thickening_iff.mp hxT_mem
        have hyT_mem : y T ∈ X ∩ thickening δ₁ S := by
          refine ⟨hy_sol.mem hT_pos.le, Metric.mem_thickening_iff.mpr ⟨s, hsS, ?_⟩⟩
          calc dist (y T) s ≤ dist (y T) (x T) + dist (x T) s := dist_triangle _ _ _
            _ = ‖y T - x T‖ + dist (x T) s := by rw [dist_eq_norm]
            _ < δ₁ / 2 + δ₁ / 2 := add_lt_add hyx_lt hxs
            _ = δ₁ := add_halves δ₁
        have hrem := hδ₁_stab (y T) hyT_mem (fun u ↦ y (u + T))
          (hy_sol.shift_from hT_pos.le) (t - T) (sub_nonneg.mpr ht)
        simpa only [sub_add_cancel] using hrem
      choose T_of hT_pos r_of hr_pos hball_prop using
        fun p : {x₀ : E // x₀ ∈ C_δ} ↦ hpoint p.val p.property
      have hopen : ∀ p : {x₀ : E // x₀ ∈ C_δ}, IsOpen (ball p.val (r_of p)) :=
        fun _ ↦ isOpen_ball
      have hcover : C_δ ⊆ ⋃ p : {x₀ : E // x₀ ∈ C_δ}, ball p.val (r_of p) := fun x₀ hx₀ ↦
        mem_iUnion.mpr ⟨⟨x₀, hx₀⟩, mem_ball_self (hr_pos ⟨x₀, hx₀⟩)⟩
      obtain ⟨s, hs_cover⟩ :=
          hC_comp.elim_finite_subcover (fun p ↦ ball p.val (r_of p)) hopen hcover
      let T : ℝ := max 1 (s.sup' (by
        by_contra hs_empty
        have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs_empty
        have hmem := hs_cover h_ne.some_mem
        simp [hs'] at hmem) fun p ↦ T_of p)
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨T, hT_pos, fun x₀ hx₀ x hx t ht ↦ ?_⟩
      have hx₀_C : x₀ ∈ C_δ := ⟨hx₀.1, thickening_subset_cthickening δ S hx₀.2⟩
      obtain ⟨p, hp_s, hx₀_ball⟩ := mem_iUnion₂.mp (hs_cover hx₀_C)
      have hp_le : T_of p ≤ T := (Finset.le_sup' T_of hp_s).trans (le_max_right _ _)
      exact hball_prop p x₀ hx₀ hx₀_ball x hx t (hp_le.trans ht)
  exact isAutGUASOn_of_zero hS_ne hSX hwell hstab hbdd hattr

/-- **`C¹` LaSalle GUAS criterion on a closed forward-invariant set `X`**: on a proper real normed
space `E`, given `ContDiff ℝ 1 f`, closed `X`, nonempty compact `S ⊆ X`, local `X`-invariance
along forward solutions, and a continuous Fréchet-differentiable radially unbounded Lyapunov pair
`(V, W)` on `X` satisfying `V|_S = 0`, `V > 0` on `X \ S`, `V' x (f x) ≤ -W x ≤ 0`, and LaSalle
invariance `∀ z` complete solution in `{y ∈ X | W y = 0} ⟹ z ⊆ S`, `S` is GUAS on `X`. -/
theorem isAutGUASOn_of_contDiff_lasalle [ProperSpace E] {X S : Set E} {f : E → E}
    {V W : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    (hX : IsClosed X) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hSX : S ⊆ X)
    (hf : ContDiff ℝ 1 f)
    (hX_inv : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 ∈ X →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt γ (f (γ t)) (Ici 0) t) → ∀ t ∈ Ico 0 T, γ t ∈ X)
    (hV_cont : ContinuousOn V X) (hV_fderiv : ∀ x ∈ X, HasFDerivAt V (V' x) x)
    (hV_zero : ∀ y ∈ S, V y = 0) (hV_pos : ∀ y ∈ X, y ∉ S → 0 < V y)
    (hV_rad : ∀ M : ℝ, Bornology.IsBounded {y ∈ X | V y ≤ M})
    (hW_cont : ContinuousOn W X) (hW_nonneg : ∀ y ∈ X, 0 ≤ W y)
    (hV_dec : ∀ x ∈ X, V' x (f x) ≤ -W x)
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ X | W y = 0}) → ∀ t ≥ 0, z t ∈ S) :
    IsAutGUASOn f X S := by
  have hsublevel_comp : ∀ M : ℝ, IsCompact {y ∈ X | V y ≤ M} := fun M ↦
    Metric.isCompact_of_isClosed_isBounded
      (hV_cont.preimage_isClosed_of_isClosed hX isClosed_Iic) (hV_rad M)
  have hf_lip : ∀ K : Set E, IsCompact K → K ⊆ X →
      ∃ L : ℝ, ∀ y ∈ K, ∀ z ∈ K, ‖f y - f z‖ ≤ L * ‖y - z‖ := fun K hK _ ↦ by
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, fun _ h ↦ False.elim h⟩
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
      have hcont_df : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
      obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
        hcont_df.continuousOn
      refine ⟨max L 0, fun y hy z hz ↦ ?_⟩
      have hlip := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hf.differentiable one_ne_zero w)
        (fun w hw ↦ (hL w hw).trans (le_max_left L 0)) (hR hz) (hR hy)
      simpa only [mul_comm] using hlip
  have hwell : ∀ x₀ ∈ X, (∃ x : ℝ → E, IsAutForwardSolOn f X 0 x₀ x) ∧
      (∀ x₁ x₂ : ℝ → E, IsAutForwardSolOn f X 0 x₀ x₁ →
        IsAutForwardSolOn f X 0 x₀ x₂ → EqOn x₁ x₂ (Ici 0)) := by
    intro x₀ hx₀
    let K : Set E := {y ∈ X | V y ≤ V x₀}
    have hK_comp : IsCompact K := hsublevel_comp (V x₀)
    have htrap : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
        (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set E) ∧ HasDerivWithinAt γ (f (γ t)) (Ici 0) t) →
        ∀ t ∈ Ico 0 T, γ t ∈ K := by
      intro T γ hT hγ0 hγ t ht
      have hγX : ∀ s ∈ Ico 0 T, γ s ∈ X :=
        hX_inv T γ hT (hγ0 ▸ hx₀) (fun s hs ↦ (hγ s hs).2)
      have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hγ_cont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
        ((hγ s (hsub hs)).2.continuousWithinAt).mono Icc_subset_Ici_self
      have hV_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ γ)
        (V' := fun s ↦ V' (γ s) (f (γ s))) (lam := 0)
        (hV_cont.comp hγ_cont fun s hs ↦ hγX s (hsub hs))
        (fun s hs ↦ by
          have hs_mem := hsub (Ico_subset_Icc_self hs)
          exact ((hV_fderiv (γ s) (hγX s hs_mem)).comp_hasDerivWithinAt s
            ((hγ s hs_mem).2.mono (Ici_subset_Ici.mpr hs.1))))
        (fun s hs ↦ by
          have hs_mem := hsub (Ico_subset_Icc_self hs)
          simp only [neg_zero, zero_mul]
          exact (hV_dec (γ s) (hγX s hs_mem)).trans
            (neg_nonpos.mpr (hW_nonneg _ (hγX s hs_mem)))) ⟨ht.1, le_rfl⟩
      simp only [Function.comp_apply, zero_mul, neg_zero, Real.exp_zero, mul_one, hγ0] at hV_le
      exact ⟨hγX t ht, hV_le⟩
    obtain ⟨γ, hγ0, hγ, huniq⟩ := existsUnique_globalForward_of_compactTrapping isOpen_univ
      hf.contDiffOn (mem_univ x₀) hK_comp (subset_univ K) htrap
    refine ⟨⟨γ, hγ0, fun t ht ↦ ⟨(hγ t ht).2.1.1, (hγ t ht).2.2.hasDerivWithinAt⟩⟩,
      fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
    have h1 := huniq x₁ hx₁.init fun t ht ↦ ⟨mem_univ _, hx₁.hasDerivWithinAt ht⟩
    have h2 := huniq x₂ hx₂.init fun t ht ↦ ⟨mem_univ _, hx₂.hasDerivWithinAt ht⟩
    exact fun t ht ↦ (h1 ht).trans (h2 ht).symm
  have hlyap : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsAutForwardSolOn f X 0 x₀ x →
      ∀ t ≥ 0, ∃ vd : ℝ, HasDerivWithinAt (V ∘ x) vd (Ici t) t ∧ vd ≤ -W (x t) := by
    intro x₀ _ x hx t ht
    exact ⟨V' (x t) (f (x t)),
      (hV_fderiv (x t) (hx.mem ht)).comp_hasDerivWithinAt t
        ((hx.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)),
      hV_dec (x t) (hx.mem ht)⟩
  exact isAutGUASOn_of_lasalle hX hS_ne hS_comp hSX hf.continuous.continuousOn hf_lip hwell hV_cont
    hV_zero hV_pos hV_rad hW_cont hW_nonneg hlyap hinv

end SetGUAS

/-! ### 4. Concrete Active and Sharpness Witnesses -/

section Witnesses

/-- **Positive set-target LaSalle witness**: the unit circle `S¹ = {x | ‖x‖ = 1}` in
`EuclideanSpace ℝ (Fin 2)` is GUAS on the closed annular region `X = {x | 1 / 2 ≤ ‖x‖}` for
`x' = (1 - ‖x‖²) • x` via `ODE.isAutGUASOn_of_contDiff_lasalle` with `V(x) = (‖x‖² - 1)²` and
`W(x) = 4 ‖x‖² (‖x‖² - 1)²`. -/
theorem unitCircle_isAutGUASOn_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 - ‖x‖ ^ 2) • x
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | (1 / 2 : ℝ) ≤ ‖x‖}
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ = 1}
    IsAutGUASOn f X S := by
  intro f X S
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 4 * ‖x‖ ^ 2 * (‖x‖ ^ 2 - 1) ^ 2
  let V' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun x ↦ (4 * (‖x‖ ^ 2 - 1)) • innerSL ℝ x
  have hf_c1 : ContDiff ℝ 1 f := (contDiff_const.sub (contDiff_norm_sq ℝ)).smul contDiff_id
  have hV_fderiv : ∀ x ∈ X, HasFDerivAt V (V' x) x := fun x _ ↦ by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    refine ((hsq.sub_const 1).pow 2).congr_fderiv ?_
    ext v
    simp only [V', smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
    ring
  have hX : IsClosed X := isClosed_le continuous_const continuous_norm
  have hx0_S : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ S := by
    change ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_two]
  have hS_ne : S.Nonempty := ⟨_, hx0_S⟩
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq continuous_norm continuous_const)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖x‖ = 1 from hx).le⟩)
  have hSX : S ⊆ X := fun x hx ↦ by
    change (1 / 2 : ℝ) ≤ ‖x‖
    rw [show ‖x‖ = 1 from hx]; norm_num
  have hX_inv : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → γ 0 ∈ X →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt γ (f (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ X := by
    intro T γ _ hγ0 hγ t ht
    let G : ℝ → ℝ := fun s ↦ -(‖γ s‖ ^ 2) + (1 / 4 : ℝ)
    let G' : ℝ → ℝ := fun s ↦ -2 * (1 - ‖γ s‖ ^ 2) * ‖γ s‖ ^ 2
    have hγ_cont : ContinuousOn γ (Ico 0 T) := fun s hs ↦
      (hγ s hs).continuousWithinAt.mono Ico_subset_Ici_self
    have hG_cont : ContinuousOn G (Ico 0 T) :=
      ((hγ_cont.norm.pow 2).neg).add continuousOn_const
    have hG_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt G (G' s) (Ici s) s := fun s hs ↦ by
      refine ((hasDerivWithinAt_norm_sq ((hγ s hs).mono (Ici_subset_Ici.mpr hs.1))).neg.add_const
        (1 / 4)).congr_deriv ?_
      change -(2 * ⟪γ s, (1 - ‖γ s‖ ^ 2) • γ s⟫) = G' s
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; dsimp [G']; ring
    have hG0 : G 0 ≤ 0 := by
      have h0 : 1 / 2 ≤ ‖γ 0‖ := hγ0
      dsimp [G]; nlinarith
    have hG_le : G t ≤ 0 := le_of_hasDerivWithinAt_nonpos_of_gt hG_cont hG_deriv hG0
      (fun s _ hGs ↦ by
        have hnorm_lt : ‖γ s‖ ^ 2 < 1 / 4 := by dsimp [G] at hGs; linarith
        dsimp [G']; nlinarith [sq_nonneg ‖γ s‖]) t ht
    have hsq : 1 / 4 ≤ ‖γ t‖ ^ 2 := by dsimp [G] at hG_le; linarith
    change (1 / 2 : ℝ) ≤ ‖γ t‖
    exact le_of_sq_le_sq (by linarith) (norm_nonneg (γ t))
  have hV_cont : ContinuousOn V X :=
    ((continuous_norm.pow 2).sub continuous_const |>.pow 2).continuousOn
  have hV_zero : ∀ y ∈ S, V y = 0 := fun y hy ↦ by
    change (‖y‖ ^ 2 - 1) ^ 2 = 0
    rw [show ‖y‖ = 1 from hy]; norm_num
  have hV_pos : ∀ y ∈ X, y ∉ S → 0 < V y := fun y _ hyS ↦ by
    apply sq_pos_of_ne_zero
    intro h0
    have hnorm : ‖y‖ ^ 2 = 1 := sub_eq_zero.mp h0
    have h1 : ‖y‖ = 1 := le_antisymm
      (le_of_sq_le_sq (by linarith) zero_le_one)
      (le_of_sq_le_sq (by linarith) (norm_nonneg y))
    exact hyS h1
  have hV_rad : ∀ M : ℝ, Bornology.IsBounded {y ∈ X | V y ≤ M} := fun M ↦ by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (max M 0) + 2, fun y hy ↦ ?_⟩
    have hle : (‖y‖ ^ 2 - 1) ^ 2 ≤ max M 0 := hy.2.trans (le_max_left M 0)
    have hsq : ‖y‖ ^ 2 - 1 ≤ Real.sqrt (max M 0) :=
      (le_abs_self _).trans (le_of_sq_le_sq
        (by simpa [sq_abs, Real.sq_sqrt (le_max_right M 0)] using hle) (Real.sqrt_nonneg _))
    have hnorm_le : ‖y‖ ≤ Real.sqrt (max M 0) + 2 := by
      nlinarith [norm_nonneg y, Real.sqrt_nonneg (max M 0)]
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le
  have hW_cont : ContinuousOn W X :=
    ((continuous_const.mul (continuous_norm.pow 2)).mul
      ((continuous_norm.pow 2).sub continuous_const |>.pow 2)).continuousOn
  have hW_nonneg : ∀ y ∈ X, 0 ≤ W y := fun y _ ↦ by dsimp [W]; positivity
  have hV_dec : ∀ x ∈ X, V' x (f x) ≤ -W x := fun x _ ↦ by
    dsimp [V', W, f]
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2 - 1)]
  have hinv : ∀ z : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ X | W y = 0}) → ∀ t ≥ 0, z t ∈ S := by
    intro z _ hz_in t ht
    have hX_t : (1 / 2 : ℝ) ≤ ‖z t‖ := (hz_in t ht).1
    have hW_t : 4 * ‖z t‖ ^ 2 * (‖z t‖ ^ 2 - 1) ^ 2 = 0 := (hz_in t ht).2
    have hnz : 4 * ‖z t‖ ^ 2 ≠ 0 := by nlinarith
    have hsq1 : ‖z t‖ ^ 2 = 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hW_t).resolve_left hnz))
    exact le_antisymm (le_of_sq_le_sq (by linarith) zero_le_one)
      (le_of_sq_le_sq (by linarith) (norm_nonneg (z t)))
  exact isAutGUASOn_of_contDiff_lasalle hX hS_ne hS_comp hSX hf_c1
    hX_inv hV_cont hV_fderiv hV_zero hV_pos hV_rad hW_cont hW_nonneg
    hV_dec hinv

/-- **Sharpness witness for radial unboundedness**: for the globally Lipschitz constant field
`f(x) = 1` on `ℝ` (`X = Set.univ`, `S = {0}`), `V(x) = exp(-x)` and `W(x) = exp(-x)` satisfy
`W > 0` everywhere (`{y ∈ X | W y = 0} = ∅ ⊆ S`) and `V' x (f x) = -W x`, yet `V` is not
radially unbounded (`{y | V y ≤ 1} = [0, ∞)` is unbounded) and `S` is not GUAS. -/
theorem not_isAutGUASOn_without_radialUnboundedness_witness :
    let f : ℝ → ℝ := fun _ ↦ 1
    let V : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let W : ℝ → ℝ := fun x ↦ Real.exp (-x)
    (∀ x : ℝ, HasDerivAt V (-W x) x) ∧
      (∀ x : ℝ, 0 < W x) ∧
      ¬ Bornology.IsBounded {y : ℝ | V y ≤ 1} ∧
      ¬ IsAutGUASOn f univ {0} := by
  intro f V W
  refine ⟨fun x ↦ by simpa using (hasDerivAt_id x).neg.exp, fun x ↦ Real.exp_pos (-x),
    fun hbdd ↦ ?_, fun hguas ↦ ?_⟩
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    have hmem : max R 0 + 1 ∈ {y : ℝ | V y ≤ 1} := by
      change Real.exp (-(max R 0 + 1)) ≤ 1
      exact Real.exp_le_one_iff.mpr (by linarith [le_max_right R 0])
    have hle : dist (max R 0 + 1) 0 ≤ R := mem_closedBall.mp (hR hmem)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [le_max_right R 0])] at hle
    linarith [le_max_left R 0]
  · obtain ⟨_, _, _, _, hbdd, _⟩ := hguas
    obtain ⟨ε, _, hε⟩ := hbdd 1 zero_lt_one
    let x : ℝ → ℝ := fun t ↦ t
    have hx_sol : IsAutForwardSolOn f univ 0 0 x :=
      ⟨rfl, fun t _ ↦ ⟨mem_univ _, (hasDerivAt_id' t).hasDerivWithinAt⟩⟩
    have hx0 : (0 : ℝ) ∈ univ ∩ thickening 1 ({0} : Set ℝ) :=
      ⟨mem_univ _, self_subset_thickening zero_lt_one _ (mem_singleton 0)⟩
    have hmem := hε 0 0 hx0 x hx_sol (max ε 0 + 1) (by linarith [le_max_right ε 0])
    rw [Metric.mem_thickening_iff] at hmem
    obtain ⟨s, hs, hdist⟩ := hmem
    rw [mem_singleton_iff] at hs
    rw [hs, Real.dist_eq, sub_zero, abs_of_pos (by linarith [le_max_right ε 0])] at hdist
    linarith [le_max_left ε 0]

end Witnesses

end ODE
