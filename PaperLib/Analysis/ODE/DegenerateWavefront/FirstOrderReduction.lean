/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Calculus.Deriv.Endpoint
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# First-Order Flux Reduction and Forward Equivalence

First-order flux ODE predicates `ODE.IsFirstOrderFluxSol` (`z < 0`) and
`ODE.IsPosFirstOrderFluxSol` (`w > 0`), reflection duality `ODE.reflectFluxSol`, inverse calculus
and boundary-limit equivalences, and forward reduction (`φ ↦ z`) from classical and Kirchhoff
traveling-wave profiles to bounded continuous first-order flux solutions on `[p, q]`.

## Main declarations

* `ODE.IsFirstOrderFluxSol`, `ODE.IsPosFirstOrderFluxSol`, `ODE.reflectFluxSol`,
  `ODE.isFirstOrderFluxSol_reflectFluxSol_iff`, `ODE.isPosFirstOrderFluxSol_reflectFluxSol_iff`
* `ODE.strictAntiOn_of_isConnected_deriv_neg`, `ODE.continuousOn_invFunOn_of_strictAntiOn`,
  `ODE.hasDerivAt_invFunOn_of_deriv_neg`
* `ODE.tendsto_comp_invFunOn_nhdsLT_iff_of_bddBelow`,
  `ODE.tendsto_comp_invFunOn_nhdsLT_iff_of_not_bddBelow`,
  `ODE.tendsto_comp_invFunOn_nhdsGT_iff_of_bddAbove`,
  `ODE.tendsto_comp_invFunOn_nhdsGT_iff_of_not_bddAbove`
* `ODE.hasDerivAt_flux_of_isClassicalTWOn`, `ODE.hasDerivAt_flux_invFunOn_of_isClassicalTWOn`,
  `ODE.exists_isFirstOrderFluxSol_of_hasDerivAt_Ioo`,
  `ODE.exists_isFirstOrderFluxSol_of_isClassicalTWOn`,
  `ODE.exists_isFirstOrderFluxSol_of_isKirchhoffTWSol`,
  `ODE.exists_isPosFirstOrderFluxSol_of_isClassicalTWOn`

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace ODE

/-! ### 1. First-Order Flux Predicate and Reflection Duality -/

section FirstOrderFlux

/-- Negative-flux first-order ODE solution `z(φ) < 0` on `(p, q)` solving
`z'(φ) = h(φ) - c - D(φ) g(φ) / z(φ)` on `(p, q)` and continuous on `[p, q]`. -/
def IsFirstOrderFluxSol (h D g : ℝ → ℝ) (c p q : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc p q) ∧
    ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ

theorem isFirstOrderFluxSol_def (h D g : ℝ → ℝ) (c p q : ℝ) (z : ℝ → ℝ) :
    IsFirstOrderFluxSol h D g c p q z = (ContinuousOn z (Icc p q) ∧
      ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) := rfl

@[simp, grind =] theorem isFirstOrderFluxSol_iff {h D g : ℝ → ℝ} {c p q : ℝ} {z : ℝ → ℝ} :
    IsFirstOrderFluxSol h D g c p q z ↔ ContinuousOn z (Icc p q) ∧
      ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ := Iff.rfl

namespace IsFirstOrderFluxSol
section
variable {h D g : ℝ → ℝ} {c p q : ℝ} {z : ℝ → ℝ}
theorem continuousOn (hz : IsFirstOrderFluxSol h D g c p q z) : ContinuousOn z (Icc p q) := hz.1

theorem neg (hz : IsFirstOrderFluxSol h D g c p q z) {φ : ℝ} (hφ : φ ∈ Ioo p q) : z φ < 0 :=
  (hz.2 φ hφ).1

theorem ne_zero (hz : IsFirstOrderFluxSol h D g c p q z) {φ : ℝ} (hφ : φ ∈ Ioo p q) : z φ ≠ 0 :=
  (hz.neg hφ).ne

theorem hasDerivAt (hz : IsFirstOrderFluxSol h D g c p q z) {φ : ℝ} (hφ : φ ∈ Ioo p q) :
    HasDerivAt z (h φ - c - D φ * g φ / z φ) φ := (hz.2 φ hφ).2

theorem nonpos (hz : IsFirstOrderFluxSol h D g c p q z) (hpq : p < q) {φ : ℝ}
    (hφ : φ ∈ Icc p q) : z φ ≤ 0 := by
  have hcl : IsClosed (Icc p q ∩ z ⁻¹' Iic 0) :=
    hz.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ioo p q ⊆ Icc p q ∩ z ⁻¹' Iic 0 := fun _ hr ↦ ⟨Ioo_subset_Icc_self hr, (hz.neg hr).le⟩
  exact (closure_minimal hsub hcl (by rwa [closure_Ioo hpq.ne])).2

theorem hasDerivAt_half_sq (hz : IsFirstOrderFluxSol h D g c p q z) {φ : ℝ} (hφ : φ ∈ Ioo p q) :
    HasDerivAt (fun r ↦ z r ^ 2 / 2) ((h φ - c) * z φ - D φ * g φ) φ := by
  have hne := hz.ne_zero hφ; refine (((hz.hasDerivAt hφ).pow 2).div_const 2).congr_deriv ?_
  field_simp; ring

theorem congr {z₁ z₂ : ℝ → ℝ} (hz : IsFirstOrderFluxSol h D g c p q z₁)
    (heq : EqOn z₁ z₂ (Icc p q)) : IsFirstOrderFluxSol h D g c p q z₂ := by
  refine ⟨hz.continuousOn.congr (fun r hr ↦ (heq hr).symm), fun φ hφ ↦ ?_⟩
  have hφ' := heq (Ioo_subset_Icc_self hφ)
  have hev : z₁ =ᶠ[𝓝 φ] z₂ :=
    eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2) (fun r hr ↦ heq (Ioo_subset_Icc_self hr))
  exact ⟨hφ' ▸ hz.neg hφ, hφ' ▸ (hz.hasDerivAt hφ).congr_of_eventuallyEq hev.symm⟩

theorem mono {p' q' : ℝ} (hz : IsFirstOrderFluxSol h D g c p q z) (hp : p ≤ p') (hq : q' ≤ q) :
    IsFirstOrderFluxSol h D g c p' q' z :=
  ⟨hz.continuousOn.mono (Icc_subset_Icc hp hq),
    fun φ hφ ↦ hz.2 φ ⟨hp.trans_lt hφ.1, hφ.2.trans_le hq⟩⟩
end
end IsFirstOrderFluxSol

/-- Positive-flux first-order ODE solution `w(φ) > 0` on `(p, q)` solving
`w'(φ) = h(φ) - c - D(φ) g(φ) / w(φ)` on `(p, q)` and continuous on `[p, q]`. -/
def IsPosFirstOrderFluxSol (h D g : ℝ → ℝ) (c p q : ℝ) (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Icc p q) ∧
    ∀ φ ∈ Ioo p q, 0 < w φ ∧ HasDerivAt w (h φ - c - D φ * g φ / w φ) φ

theorem isPosFirstOrderFluxSol_def (h D g : ℝ → ℝ) (c p q : ℝ) (w : ℝ → ℝ) :
    IsPosFirstOrderFluxSol h D g c p q w = (ContinuousOn w (Icc p q) ∧
      ∀ φ ∈ Ioo p q, 0 < w φ ∧ HasDerivAt w (h φ - c - D φ * g φ / w φ) φ) := rfl

@[simp, grind =] theorem isPosFirstOrderFluxSol_iff {h D g : ℝ → ℝ} {c p q : ℝ} {w : ℝ → ℝ} :
    IsPosFirstOrderFluxSol h D g c p q w ↔ ContinuousOn w (Icc p q) ∧
      ∀ φ ∈ Ioo p q, 0 < w φ ∧ HasDerivAt w (h φ - c - D φ * g φ / w φ) φ := Iff.rfl

namespace IsPosFirstOrderFluxSol
section
variable {h D g : ℝ → ℝ} {c p q : ℝ} {w : ℝ → ℝ}
theorem continuousOn (hw : IsPosFirstOrderFluxSol h D g c p q w) : ContinuousOn w (Icc p q) := hw.1

theorem pos (hw : IsPosFirstOrderFluxSol h D g c p q w) {φ : ℝ} (hφ : φ ∈ Ioo p q) : 0 < w φ :=
  (hw.2 φ hφ).1

theorem ne_zero (hw : IsPosFirstOrderFluxSol h D g c p q w) {φ : ℝ} (hφ : φ ∈ Ioo p q) : w φ ≠ 0 :=
  (hw.pos hφ).ne'

theorem hasDerivAt (hw : IsPosFirstOrderFluxSol h D g c p q w) {φ : ℝ} (hφ : φ ∈ Ioo p q) :
    HasDerivAt w (h φ - c - D φ * g φ / w φ) φ := (hw.2 φ hφ).2

theorem nonneg (hw : IsPosFirstOrderFluxSol h D g c p q w) (hpq : p < q) {φ : ℝ}
    (hφ : φ ∈ Icc p q) : 0 ≤ w φ := by
  have hcl : IsClosed (Icc p q ∩ w ⁻¹' Ici 0) :=
    hw.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : Ioo p q ⊆ Icc p q ∩ w ⁻¹' Ici 0 := fun _ hr ↦ ⟨Ioo_subset_Icc_self hr, (hw.pos hr).le⟩
  exact (closure_minimal hsub hcl (by rwa [closure_Ioo hpq.ne])).2

theorem hasDerivAt_half_sq (hw : IsPosFirstOrderFluxSol h D g c p q w) {φ : ℝ} (hφ : φ ∈ Ioo p q) :
    HasDerivAt (fun r ↦ w r ^ 2 / 2) ((h φ - c) * w φ - D φ * g φ) φ := by
  have hne := hw.ne_zero hφ; refine (((hw.hasDerivAt hφ).pow 2).div_const 2).congr_deriv ?_
  field_simp; ring

theorem congr {w₁ w₂ : ℝ → ℝ} (hw : IsPosFirstOrderFluxSol h D g c p q w₁)
    (heq : EqOn w₁ w₂ (Icc p q)) : IsPosFirstOrderFluxSol h D g c p q w₂ := by
  refine ⟨hw.continuousOn.congr (fun r hr ↦ (heq hr).symm), fun φ hφ ↦ ?_⟩
  have hφ' := heq (Ioo_subset_Icc_self hφ)
  have hev : w₁ =ᶠ[𝓝 φ] w₂ :=
    eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2) (fun r hr ↦ heq (Ioo_subset_Icc_self hr))
  exact ⟨hφ' ▸ hw.pos hφ, hφ' ▸ (hw.hasDerivAt hφ).congr_of_eventuallyEq hev.symm⟩

theorem mono {p' q' : ℝ} (hw : IsPosFirstOrderFluxSol h D g c p q w) (hp : p ≤ p') (hq : q' ≤ q) :
    IsPosFirstOrderFluxSol h D g c p' q' w :=
  ⟨hw.continuousOn.mono (Icc_subset_Icc hp hq),
    fun φ hφ ↦ hw.2 φ ⟨hp.trans_lt hφ.1, hφ.2.trans_le hq⟩⟩
end
end IsPosFirstOrderFluxSol

/-- Reflection `z ↦ (r ↦ -z (s - r))` swapping positive flux (`D < 0, w > 0`) with negative
flux (`D̄ > 0, z < 0`). -/
def reflectFluxSol (s : ℝ) (z : ℝ → ℝ) (r : ℝ) : ℝ := -z (s - r)

theorem reflectFluxSol_def (s : ℝ) (z : ℝ → ℝ) (r : ℝ) : reflectFluxSol s z r = -z (s - r) := rfl

@[simp, grind =] theorem reflectFluxSol_apply (s : ℝ) (z : ℝ → ℝ) (r : ℝ) :
    reflectFluxSol s z r = -z (s - r) := rfl

@[simp] theorem reflectFluxSol_reflectFluxSol (s : ℝ) (z : ℝ → ℝ) :
    reflectFluxSol s (reflectFluxSol s z) = z := by ext r; simp

private lemma hasDerivAt_reflectFluxSol_iff (s : ℝ) (z : ℝ → ℝ) (r d : ℝ) :
    HasDerivAt (reflectFluxSol s z) d r ↔ HasDerivAt z d (s - r) := by
  have hsub : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ s - x) (-1) t := fun t ↦
    ((hasDerivAt_const t s).sub (hasDerivAt_id t)).congr_deriv (by ring)
  constructor
  · intro hd; rw [← sub_sub_cancel s r] at hd
    convert ((hd.comp (s - r) (hsub (s - r))).neg).congr_deriv (by ring) using 1; ext t; simp
  · intro hd; convert ((hd.comp r (hsub r)).neg).congr_deriv (by ring) using 1; ext t; rfl

theorem isFirstOrderFluxSol_reflectFluxSol_iff {s : ℝ} {h D g : ℝ → ℝ} {c p q : ℝ} {w : ℝ → ℝ} :
    IsFirstOrderFluxSol (reflectReaction s h) (reflectDiffusivity s D) (reflectReaction s g)
        c (s - q) (s - p) (reflectFluxSol s w) ↔ IsPosFirstOrderFluxSol h D g c p q w := by
  have hsub : Continuous (fun r : ℝ ↦ s - r) := continuous_const.sub continuous_id
  have hc : ContinuousOn (reflectFluxSol s w) (Icc (s - q) (s - p)) ↔ ContinuousOn w (Icc p q) :=
    ⟨fun hc ↦ ((hc.comp hsub.continuousOn fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩).neg
        ).congr fun r _ ↦ by simp,
      fun hc ↦ (hc.comp hsub.continuousOn fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩).neg⟩
  rw [isFirstOrderFluxSol_iff, isPosFirstOrderFluxSol_iff, hc]
  refine and_congr_right fun _ ↦ ⟨fun hsol φ hφ ↦ ?_, fun hsol r hr ↦ ?_⟩
  · obtain ⟨hneg, hd⟩ := hsol (s - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    simp only [reflectFluxSol_apply, sub_sub_cancel, neg_lt_zero, reflectReaction_apply,
      reflectDiffusivity_apply, hasDerivAt_reflectFluxSol_iff] at hneg hd
    exact ⟨hneg, by convert hd using 1; ring⟩
  · obtain ⟨hpos, hd⟩ := hsol (s - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp only [reflectFluxSol_apply, neg_lt_zero, reflectReaction_apply,
      reflectDiffusivity_apply, hasDerivAt_reflectFluxSol_iff]
    exact ⟨hpos, by convert hd using 1; ring⟩

theorem isPosFirstOrderFluxSol_reflectFluxSol_iff {s : ℝ} {h D g : ℝ → ℝ} {c p q : ℝ}
    {z : ℝ → ℝ} :
    IsPosFirstOrderFluxSol (reflectReaction s h) (reflectDiffusivity s D) (reflectReaction s g)
        c (s - q) (s - p) (reflectFluxSol s z) ↔ IsFirstOrderFluxSol h D g c p q z := by
  have h1 := isFirstOrderFluxSol_reflectFluxSol_iff (s := s) (h := reflectReaction s h)
    (D := reflectDiffusivity s D) (g := reflectReaction s g) (c := c) (p := s - q) (q := s - p)
    (w := reflectFluxSol s z)
  simp only [reflectReaction_reflectReaction, reflectDiffusivity_reflectDiffusivity,
    reflectFluxSol_reflectFluxSol, sub_sub_cancel] at h1; exact h1.symm

end FirstOrderFlux

section TravelWaveHelpers

theorem IsClassicalTWOn.mono_range {a₀ b₀ a₁ b₁ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (hsub : Icc a₀ b₀ ⊆ Icc a₁ b₁) (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) :
    IsClassicalTWOn a₁ b₁ h D g c I φ := ⟨fun ξ hξ ↦ hsub (hφ.1 ξ hξ), hφ.2⟩

theorem IsDegenerateTWSol.mono_range {a₀ b₀ a₁ b₁ : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (hsub : Icc a₀ b₀ ⊆ Icc a₁ b₁) (hφ : IsDegenerateTWSol a₀ b₀ f D g c I φ) :
    IsDegenerateTWSol a₁ b₁ f D g c I φ := ⟨hφ.1, fun ξ hξ ↦ hsub (hφ.2.1 ξ hξ), hφ.2.2⟩

theorem IsKirchhoffTWSol.mono_range {a₀ b₀ a₁ b₁ : ℝ} (hab₀ : a₀ ≤ b₀) (hab₁ : a₁ ≤ b₁)
    {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hD : ContinuousOn D (Icc a₁ b₁))
    (hsub : Icc a₀ b₀ ⊆ Icc a₁ b₁) (hφ : IsKirchhoffTWSol a₀ b₀ hab₀ f D g c I φ) :
    IsKirchhoffTWSol a₁ b₁ hab₁ f D g c I φ := by
  rw [isKirchhoffTWSol_iff] at hφ ⊢; refine ⟨hφ.1.mono_range hsub, fun x y hxy ↦ ?_⟩
  have hx0 := hφ.1.2.1 x (hxy left_mem_uIcc); have hy0 := hφ.1.2.1 y (hxy right_mem_uIcc)
  have hcd₀ := continuous_clampedDiffusivity hab₀ (hD.mono hsub)
  have hcd₁ := continuous_clampedDiffusivity hab₁ hD
  have hcongr : (kirchhoffFlux a₁ b₁ hab₁ D (φ y) - kirchhoffFlux a₁ b₁ hab₁ D (φ x)) =
      (kirchhoffFlux a₀ b₀ hab₀ D (φ y) - kirchhoffFlux a₀ b₀ hab₀ D (φ x)) := by
    simp only [kirchhoffFlux_def]
    rw [intervalIntegral.integral_interval_sub_left (hcd₁.intervalIntegrable _ _)
        (hcd₁.intervalIntegrable _ _), intervalIntegral.integral_interval_sub_left
        (hcd₀.intervalIntegrable _ _) (hcd₀.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      have hs0 := (convex_Icc a₀ b₀).ordConnected.uIcc_subset hx0 hy0 hs
      rw [clampedDiffusivity_of_mem hab₁ D (hsub hs0), clampedDiffusivity_of_mem hab₀ D hs0]
  rw [hcongr, hφ.2 x y hxy]

theorem IsDegenerateTWSol.congr_of_isOpen {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ₁ φ₂ : ℝ → ℝ} (hI : IsOpen I) (heq : EqOn φ₁ φ₂ I)
    (hφ : IsDegenerateTWSol a₀ b₀ f D g c I φ₁) : IsDegenerateTWSol a₀ b₀ f D g c I φ₂ := by
  rw [isDegenerateTWSol_iff] at hφ ⊢
  have hev : ∀ ξ ∈ I, φ₁ =ᶠ[𝓝 ξ] φ₂ := fun ξ hξ ↦ eventually_of_mem (hI.mem_nhds hξ) heq
  refine ⟨hφ.1.congr (fun ξ hξ ↦ (heq hξ).symm), fun ξ hξ ↦ heq hξ ▸ hφ.2.1 ξ hξ, ?_,
    fun x y hxy ↦ (hφ.2.2.2.1 x y hxy).congr (fun ξ hξ ↦ by
      have hξI := hxy (uIoc_subset_uIcc hξ); rw [heq hξI, (hev ξ hξI).deriv_eq]),
    fun ψ hψ hcpt hsupp ↦ ?_⟩
  · filter_upwards [hφ.2.2.1, @ae_restrict_mem ℝ Real.measurableSpace volume I hI.measurableSet]
      with ξ hd hξ; exact hd.congr_of_eventuallyEq (hev ξ hξ).symm
  · rw [← hφ.2.2.2.2 ψ hψ hcpt hsupp]; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; by_cases hξ : ξ ∈ I
    · rw [heq hξ, (hev ξ hξ).deriv_eq]
    · have hnot : ξ ∉ tsupport ψ := fun h ↦ hξ (hsupp h)
      simp [image_eq_zero_of_notMem_tsupport hnot,
        show deriv ψ ξ = 0 by simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]

theorem IsKirchhoffTWSol.congr_of_isOpen {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ₁ φ₂ : ℝ → ℝ} (hI : IsOpen I) (heq : EqOn φ₁ φ₂ I)
    (hφ : IsKirchhoffTWSol a₀ b₀ hab f D g c I φ₁) : IsKirchhoffTWSol a₀ b₀ hab f D g c I φ₂ := by
  rw [isKirchhoffTWSol_iff] at hφ ⊢
  have hev : ∀ ξ ∈ I, φ₁ =ᶠ[𝓝 ξ] φ₂ := fun ξ hξ ↦ eventually_of_mem (hI.mem_nhds hξ) heq
  refine ⟨hφ.1.congr_of_isOpen hI heq, fun x y hxy ↦ ?_⟩
  rw [← heq (hxy left_mem_uIcc), ← heq (hxy right_mem_uIcc), hφ.2 x y hxy]
  exact intervalIntegral.integral_congr fun ξ hξ ↦ by
    have hξI := hxy hξ; rw [heq hξI, (hev ξ hξI).deriv_eq]

end TravelWaveHelpers

/-! ### 2. Inverse Calculus and Forward Reduction (`φ ↦ z`) -/

section ForwardReduction

theorem strictAntiOn_of_isConnected_deriv_neg {I : Set ℝ} {φ : ℝ → ℝ}
    (hIc : IsConnected I) (hdiff : ∀ ξ ∈ I, DifferentiableAt ℝ φ ξ)
    (hneg : ∀ ξ ∈ I, deriv φ ξ < 0) : StrictAntiOn φ I :=
  strictAntiOn_of_deriv_neg hIc.isPreconnected.convex
    (fun ξ hξ ↦ (hdiff ξ hξ).continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ hneg ξ (interior_subset hξ))

theorem continuousOn_invFunOn_of_strictAntiOn {U V : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hanti : StrictAntiOn f U) (him : f '' U = V) :
    ContinuousOn (Function.invFunOn f U) V := by
  let g : ℝ → ℝ := fun y ↦ -Function.invFunOn f U y
  have hmem : ∀ {y : ℝ}, y ∈ V → y ∈ f '' U := fun hy ↦ by rw [him]; exact hy
  have hg_mono : StrictMonoOn g V := fun y₁ hy₁ y₂ hy₂ hlt ↦ neg_lt_neg <| lt_of_not_ge fun hle ↦
    hlt.not_ge ((Function.invFunOn_eq (hmem hy₂)) ▸ (Function.invFunOn_eq (hmem hy₁)) ▸
      hanti.antitoneOn (Function.invFunOn_mem (hmem hy₁)) (Function.invFunOn_mem (hmem hy₂)) hle)
  have hg_im : g '' V = Neg.neg ⁻¹' U := by
    ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨f (-x), by rw [← him]; exact ⟨-x, hx, rfl⟩,
      by simp only [g, hanti.injOn.leftInvOn_invFunOn hx, neg_neg]⟩⟩
    rw [← hyx]; simpa only [g, mem_preimage, neg_neg] using Function.invFunOn_mem (hmem hy)
  intro y hy
  have hg_y : g y ∈ Neg.neg ⁻¹' U := by
    simpa only [mem_preimage, g, neg_neg] using Function.invFunOn_mem (hmem hy)
  exact ((hg_mono.continuousAt_of_image_mem_nhds (hV.mem_nhds hy)
    (by rw [hg_im]; exact (hU.preimage continuous_neg).mem_nhds hg_y)).neg.congr
      (Eventually.of_forall fun _ ↦ neg_neg _)).continuousWithinAt

theorem hasDerivAt_invFunOn_of_deriv_neg {U V : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hneg : ∀ x ∈ U, deriv f x < 0) (hanti : StrictAntiOn f U) (him : f '' U = V)
    {y : ℝ} (hy : y ∈ V) :
    HasDerivAt (Function.invFunOn f U) (deriv f (Function.invFunOn f U y))⁻¹ y := by
  have hmem_im : ∀ {z : ℝ}, z ∈ V → z ∈ f '' U := fun hz ↦ by rw [him]; exact hz
  have hmem := Function.invFunOn_mem (hmem_im hy)
  have hcont := (continuousOn_invFunOn_of_strictAntiOn hU hV hanti him).continuousAt
    (hV.mem_nhds hy)
  have hfg : ∀ᶠ z in 𝓝 y, f (Function.invFunOn f U z) = z :=
    eventually_of_mem (hV.mem_nhds hy) fun z hz ↦ Function.invFunOn_eq (hmem_im hz)
  exact (hdiff _ hmem).hasDerivAt.of_local_left_inverse hcont (hneg _ hmem).ne hfg

section BoundaryLimits

private lemma mem_Ioo_left_of_bddBelow {I : Set ℝ} (hI : IsOpen I)
    (hbb : BddBelow I) {ξ : ℝ} (hξ : ξ ∈ I) : sInf I < ξ := by
  obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hI ξ hξ
  exact (csInf_le hbb (hball (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩ :
      ξ - δ / 2 ∈ Metric.ball ξ δ))).trans_lt (by linarith)

private lemma mem_Ioo_right_of_bddAbove {I : Set ℝ} (hI : IsOpen I)
    (hba : BddAbove I) {ξ : ℝ} (hξ : ξ ∈ I) : ξ < sSup I := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ hξ
  exact (lt_add_of_pos_right ξ (half_pos hδ)).trans_le (le_csSup hba (hball (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩ : ξ + δ / 2 ∈ Metric.ball ξ δ)))

private lemma hpq_of_image_Ioo {I : Set ℝ} {φ : ℝ → ℝ} {p q : ℝ}
    (hIc : IsConnected I) (him : φ '' I = Ioo p q) : p < q := by
  obtain ⟨ξ₁, hξ₁⟩ := hIc.nonempty
  have hm : φ ξ₁ ∈ Ioo p q := by rw [← him]; exact ⟨ξ₁, hξ₁, rfl⟩
  exact hm.1.trans hm.2

private lemma tendsto_comp_invFunOn_left_aux {I : Set ℝ} {φ F : ℝ → ℝ} {p q : ℝ}
    {l₂ : Filter ℝ} {l : Filter ℝ} (hIc : IsConnected I) (hanti : StrictAntiOn φ I)
    (him : φ '' I = Ioo p q) (hlI : ∀ ξ ∈ I, ∀ᶠ τ in l₂, τ ∈ I)
    (hllt : ∀ ξ ∈ I, ∀ᶠ τ in l₂, τ < ξ)
    (hlim : ∀ {s : Set ℝ}, s ∈ l₂ → ∃ ξ ∈ I, ∀ r ∈ Ioo p q, φ ξ < r → Function.invFunOn φ I r ∈ s) :
    Tendsto (fun r ↦ F (Function.invFunOn φ I r)) (𝓝[<] q) l ↔ Tendsto F l₂ l := by
  have hpq := hpq_of_image_Ioo hIc him; obtain ⟨ξ₁, hξ₁⟩ := hIc.nonempty
  have hf : Tendsto φ l₂ (𝓝[<] q) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, (hlI ξ₁ hξ₁).mono fun τ hτ ↦
      (by rw [← him]; exact ⟨τ, hτ, rfl⟩ : φ τ ∈ Ioo p q).2⟩
    let r₀ := max ((p + q) / 2) (q - ε / 2)
    have hr₀ : r₀ ∈ φ '' I := by
      rw [him]; exact ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
    let ξ₀ := Function.invFunOn φ I r₀; have hξ₀ := Function.invFunOn_mem hr₀
    refine ((hlI ξ₀ hξ₀).and (hllt ξ₀ hξ₀)).mono fun τ ⟨hτI, hτ0⟩ ↦ ?_
    have h1 : φ τ < q := (by rw [← him]; exact ⟨τ, hτI, rfl⟩ : φ τ ∈ Ioo p q).2
    have h2 : r₀ < φ τ := (Function.invFunOn_eq hr₀) ▸ hanti hτI hξ₀ hτ0
    have h3 : q - ε / 2 ≤ r₀ := le_max_right _ _
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hg : Tendsto (Function.invFunOn φ I) (𝓝[<] q) l₂ := fun s hs ↦ by
    obtain ⟨ξ, hξ, him_s⟩ := hlim hs
    have hφξ : φ ξ ∈ Ioo p q := by rw [← him]; exact ⟨ξ, hξ, rfl⟩
    exact mem_map.2 (mem_of_superset (Ioo_mem_nhdsLT hφξ.2)
      fun r hr ↦ him_s r ⟨hφξ.1.trans hr.1, hr.2⟩ hr.1)
  have hgf : ∀ᶠ τ in l₂, Function.invFunOn φ I (φ τ) = τ :=
    (hlI ξ₁ hξ₁).mono fun τ hτ ↦ hanti.injOn.leftInvOn_invFunOn hτ
  exact ⟨fun h ↦ (h.comp hf).congr' (hgf.mono fun y hy ↦ by simp [hy]), fun h ↦ h.comp hg⟩

private lemma tendsto_comp_invFunOn_right_aux {I : Set ℝ} {φ F : ℝ → ℝ} {p q : ℝ}
    {l₂ : Filter ℝ} {l : Filter ℝ} (hIc : IsConnected I) (hanti : StrictAntiOn φ I)
    (him : φ '' I = Ioo p q) (hlI : ∀ ξ ∈ I, ∀ᶠ τ in l₂, τ ∈ I)
    (hlgt : ∀ ξ ∈ I, ∀ᶠ τ in l₂, ξ < τ)
    (hlim : ∀ {s : Set ℝ}, s ∈ l₂ → ∃ ξ ∈ I, ∀ r ∈ Ioo p q, r < φ ξ → Function.invFunOn φ I r ∈ s) :
    Tendsto (fun r ↦ F (Function.invFunOn φ I r)) (𝓝[>] p) l ↔ Tendsto F l₂ l := by
  have hpq := hpq_of_image_Ioo hIc him; obtain ⟨ξ₁, hξ₁⟩ := hIc.nonempty
  have hf : Tendsto φ l₂ (𝓝[>] p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, (hlI ξ₁ hξ₁).mono fun τ hτ ↦
      (by rw [← him]; exact ⟨τ, hτ, rfl⟩ : φ τ ∈ Ioo p q).1⟩
    let r₀ := min ((p + q) / 2) (p + ε / 2)
    have hr₀ : r₀ ∈ φ '' I := by
      rw [him]; exact ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩
    let ξ₀ := Function.invFunOn φ I r₀; have hξ₀ := Function.invFunOn_mem hr₀
    refine ((hlI ξ₀ hξ₀).and (hlgt ξ₀ hξ₀)).mono fun τ ⟨hτI, hτ0⟩ ↦ ?_
    have h1 : p < φ τ := (by rw [← him]; exact ⟨τ, hτI, rfl⟩ : φ τ ∈ Ioo p q).1
    have h2 : φ τ < r₀ := (Function.invFunOn_eq hr₀) ▸ hanti hξ₀ hτI hτ0
    have h3 : r₀ ≤ p + ε / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hg : Tendsto (Function.invFunOn φ I) (𝓝[>] p) l₂ := fun s hs ↦ by
    obtain ⟨ξ, hξ, him_s⟩ := hlim hs
    have hφξ : φ ξ ∈ Ioo p q := by rw [← him]; exact ⟨ξ, hξ, rfl⟩
    exact mem_map.2 (mem_of_superset (Ioo_mem_nhdsGT hφξ.1)
      fun r hr ↦ him_s r ⟨hr.1, hr.2.trans hφξ.2⟩ hr.2)
  have hgf : ∀ᶠ τ in l₂, Function.invFunOn φ I (φ τ) = τ :=
    (hlI ξ₁ hξ₁).mono fun τ hτ ↦ hanti.injOn.leftInvOn_invFunOn hτ
  exact ⟨fun h ↦ (h.comp hf).congr' (hgf.mono fun y hy ↦ by simp [hy]), fun h ↦ h.comp hg⟩

theorem tendsto_comp_invFunOn_nhdsLT_iff_of_bddBelow {I : Set ℝ} {φ F : ℝ → ℝ} {p q : ℝ}
    {l : Filter ℝ} (hI : IsOpen I) (hIc : IsConnected I) (hanti : StrictAntiOn φ I)
    (him : φ '' I = Ioo p q) (hbb : BddBelow I) :
    Tendsto (fun r ↦ F (Function.invFunOn φ I r)) (𝓝[<] q) l ↔ Tendsto F (𝓝[>] (sInf I)) l := by
  refine tendsto_comp_invFunOn_left_aux hIc hanti him (fun ξ hξ ↦
    eventually_of_mem (Ioo_mem_nhdsGT (mem_Ioo_left_of_bddBelow hI hbb hξ)) fun τ hτ ↦ by
      obtain ⟨ξ₃, hξ₃, hlt₃⟩ := (isGLB_lt_iff (isGLB_csInf hIc.nonempty hbb)).mp hτ.1
      exact hIc.Icc_subset hξ₃ hξ ⟨hlt₃.le, hτ.2.le⟩) (fun ξ hξ ↦
    eventually_of_mem (Ioo_mem_nhdsGT (mem_Ioo_left_of_bddBelow hI hbb hξ)) fun _ h ↦ h.2)
    fun {s} hs ↦ ?_
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨ξ, hξ, hlt⟩ := (isGLB_lt_iff (isGLB_csInf hIc.nonempty hbb)).mp hb
  refine ⟨ξ, hξ, fun r hr hφr ↦ ?_⟩; have hrim : r ∈ φ '' I := by rw [him]; exact hr
  exact hsub ⟨mem_Ioo_left_of_bddBelow hI hbb (Function.invFunOn_mem hrim),
    (lt_of_not_ge fun hge ↦ hφr.not_ge ((Function.invFunOn_eq hrim) ▸
      hanti.antitoneOn hξ (Function.invFunOn_mem hrim) hge)).trans hlt⟩

theorem tendsto_comp_invFunOn_nhdsLT_iff_of_not_bddBelow {I : Set ℝ} {φ F : ℝ → ℝ} {p q : ℝ}
    {l : Filter ℝ} (hIc : IsConnected I) (hanti : StrictAntiOn φ I)
    (him : φ '' I = Ioo p q) (hnbb : ¬ BddBelow I) :
    Tendsto (fun r ↦ F (Function.invFunOn φ I r)) (𝓝[<] q) l ↔ Tendsto F atBot l := by
  refine tendsto_comp_invFunOn_left_aux hIc hanti him (fun ξ hξ ↦
    eventually_of_mem (Iio_mem_atBot ξ) fun τ hτ ↦ by
      obtain ⟨ξ₃, hξ₃, hlt₃⟩ := not_bddBelow_iff.mp hnbb τ
      exact hIc.Icc_subset hξ₃ hξ ⟨hlt₃.le, hτ.le⟩) (fun ξ _ ↦ Iio_mem_atBot ξ) fun {s} hs ↦ ?_
  obtain ⟨M, hsub⟩ := mem_atBot_sets.mp hs; obtain ⟨ξ, hξ, hlt⟩ := not_bddBelow_iff.mp hnbb M
  refine ⟨ξ, hξ, fun r hr hφr ↦ hsub _ (le_of_not_gt fun hgt ↦ hφr.not_ge ?_)⟩
  have hrim : r ∈ φ '' I := by rw [him]; exact hr
  exact (Function.invFunOn_eq hrim) ▸
    hanti.antitoneOn hξ (Function.invFunOn_mem hrim) (hlt.le.trans hgt.le)

theorem tendsto_comp_invFunOn_nhdsGT_iff_of_bddAbove {I : Set ℝ} {φ F : ℝ → ℝ} {p q : ℝ}
    {l : Filter ℝ} (hI : IsOpen I) (hIc : IsConnected I) (hanti : StrictAntiOn φ I)
    (him : φ '' I = Ioo p q) (hba : BddAbove I) :
    Tendsto (fun r ↦ F (Function.invFunOn φ I r)) (𝓝[>] p) l ↔ Tendsto F (𝓝[<] (sSup I)) l := by
  refine tendsto_comp_invFunOn_right_aux hIc hanti him (fun ξ hξ ↦
    eventually_of_mem (Ioo_mem_nhdsLT (mem_Ioo_right_of_bddAbove hI hba hξ)) fun τ hτ ↦ by
      obtain ⟨ξ₃, hξ₃, hgt₃⟩ := (lt_isLUB_iff (isLUB_csSup hIc.nonempty hba)).mp hτ.2
      exact hIc.Icc_subset hξ hξ₃ ⟨hτ.1.le, hgt₃.le⟩) (fun ξ hξ ↦
    eventually_of_mem (Ioo_mem_nhdsLT (mem_Ioo_right_of_bddAbove hI hba hξ)) fun _ h ↦ h.1)
    fun {s} hs ↦ ?_
  obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  obtain ⟨ξ, hξ, hgt⟩ := (lt_isLUB_iff (isLUB_csSup hIc.nonempty hba)).mp ha
  refine ⟨ξ, hξ, fun r hr hφr ↦ ?_⟩; have hrim : r ∈ φ '' I := by rw [him]; exact hr
  exact hsub ⟨hgt.trans (lt_of_not_ge fun hle ↦ hφr.not_ge ((Function.invFunOn_eq hrim) ▸
    hanti.antitoneOn (Function.invFunOn_mem hrim) hξ hle)),
    mem_Ioo_right_of_bddAbove hI hba (Function.invFunOn_mem hrim)⟩

theorem tendsto_comp_invFunOn_nhdsGT_iff_of_not_bddAbove {I : Set ℝ} {φ F : ℝ → ℝ} {p q : ℝ}
    {l : Filter ℝ} (hIc : IsConnected I) (hanti : StrictAntiOn φ I)
    (him : φ '' I = Ioo p q) (hnba : ¬ BddAbove I) :
    Tendsto (fun r ↦ F (Function.invFunOn φ I r)) (𝓝[>] p) l ↔ Tendsto F atTop l := by
  refine tendsto_comp_invFunOn_right_aux hIc hanti him (fun ξ hξ ↦
    eventually_of_mem (Ioi_mem_atTop ξ) fun τ hτ ↦ by
      obtain ⟨ξ₃, hξ₃, hgt₃⟩ := not_bddAbove_iff.mp hnba τ
      exact hIc.Icc_subset hξ hξ₃ ⟨hτ.le, hgt₃.le⟩) (fun ξ _ ↦ Ioi_mem_atTop ξ) fun {s} hs ↦ ?_
  obtain ⟨M, hsub⟩ := mem_atTop_sets.mp hs; obtain ⟨ξ, hξ, hgt⟩ := not_bddAbove_iff.mp hnba M
  refine ⟨ξ, hξ, fun r hr hφr ↦ hsub _ (le_of_not_gt fun hlt ↦ hφr.not_ge ?_)⟩
  have hrim : r ∈ φ '' I := by rw [him]; exact hr
  exact (Function.invFunOn_eq hrim) ▸
    hanti.antitoneOn (Function.invFunOn_mem hrim) hξ (hlt.le.trans hgt.le)

theorem tendsto_comp_invFunOn_nhdsLT_Ioo_iff {ξL ξR p q : ℝ} {φ F : ℝ → ℝ} {l : Filter ℝ}
    (hξ : ξL < ξR) (hanti : StrictAntiOn φ (Ioo ξL ξR)) (him : φ '' Ioo ξL ξR = Ioo p q) :
    Tendsto (fun r ↦ F (Function.invFunOn φ (Ioo ξL ξR) r)) (𝓝[<] q) l ↔
      Tendsto F (𝓝[>] ξL) l := by
  simpa only [csInf_Ioo hξ] using tendsto_comp_invFunOn_nhdsLT_iff_of_bddBelow isOpen_Ioo
    (isConnected_Ioo hξ) hanti him bddBelow_Ioo

theorem tendsto_comp_invFunOn_nhdsGT_Ioo_iff {ξL ξR p q : ℝ} {φ F : ℝ → ℝ} {l : Filter ℝ}
    (hξ : ξL < ξR) (hanti : StrictAntiOn φ (Ioo ξL ξR)) (him : φ '' Ioo ξL ξR = Ioo p q) :
    Tendsto (fun r ↦ F (Function.invFunOn φ (Ioo ξL ξR) r)) (𝓝[>] p) l ↔
      Tendsto F (𝓝[<] ξR) l := by
  simpa only [csSup_Ioo hξ] using tendsto_comp_invFunOn_nhdsGT_iff_of_bddAbove isOpen_Ioo
    (isConnected_Ioo hξ) hanti him bddAbove_Ioo

theorem tendsto_comp_invFunOn_nhdsLT_Ioi_iff {ξL p q : ℝ} {φ F : ℝ → ℝ} {l : Filter ℝ}
    (hanti : StrictAntiOn φ (Ioi ξL)) (him : φ '' Ioi ξL = Ioo p q) :
    Tendsto (fun r ↦ F (Function.invFunOn φ (Ioi ξL) r)) (𝓝[<] q) l ↔ Tendsto F (𝓝[>] ξL) l := by
  simpa only [csInf_Ioi] using tendsto_comp_invFunOn_nhdsLT_iff_of_bddBelow isOpen_Ioi
    isConnected_Ioi hanti him bddBelow_Ioi

theorem tendsto_comp_invFunOn_nhdsGT_Ioi_iff {ξL p q : ℝ} {φ F : ℝ → ℝ} {l : Filter ℝ}
    (hanti : StrictAntiOn φ (Ioi ξL)) (him : φ '' Ioi ξL = Ioo p q) :
    Tendsto (fun r ↦ F (Function.invFunOn φ (Ioi ξL) r)) (𝓝[>] p) l ↔ Tendsto F atTop l :=
  tendsto_comp_invFunOn_nhdsGT_iff_of_not_bddAbove isConnected_Ioi hanti him
    (not_bddAbove_Ioi (a := ξL))

theorem tendsto_comp_invFunOn_nhdsLT_Iio_iff {ξR p q : ℝ} {φ F : ℝ → ℝ} {l : Filter ℝ}
    (hanti : StrictAntiOn φ (Iio ξR)) (him : φ '' Iio ξR = Ioo p q) :
    Tendsto (fun r ↦ F (Function.invFunOn φ (Iio ξR) r)) (𝓝[<] q) l ↔ Tendsto F atBot l :=
  tendsto_comp_invFunOn_nhdsLT_iff_of_not_bddBelow isConnected_Iio hanti him
    (not_bddBelow_Iio (a := ξR))

theorem tendsto_comp_invFunOn_nhdsGT_Iio_iff {ξR p q : ℝ} {φ F : ℝ → ℝ} {l : Filter ℝ}
    (hanti : StrictAntiOn φ (Iio ξR)) (him : φ '' Iio ξR = Ioo p q) :
    Tendsto (fun r ↦ F (Function.invFunOn φ (Iio ξR) r)) (𝓝[>] p) l ↔ Tendsto F (𝓝[<] ξR) l := by
  simpa only [csSup_Iio] using tendsto_comp_invFunOn_nhdsGT_iff_of_bddAbove isOpen_Iio
    isConnected_Iio hanti him bddAbove_Iio

theorem tendsto_comp_invFunOn_nhdsLT_univ_iff {p q : ℝ} {φ F : ℝ → ℝ} {l : Filter ℝ}
    (hanti : StrictAntiOn φ univ) (him : φ '' univ = Ioo p q) :
    Tendsto (fun r ↦ F (Function.invFunOn φ univ r)) (𝓝[<] q) l ↔ Tendsto F atBot l :=
  tendsto_comp_invFunOn_nhdsLT_iff_of_not_bddBelow isConnected_univ hanti him not_bddBelow_univ

theorem tendsto_comp_invFunOn_nhdsGT_univ_iff {p q : ℝ} {φ F : ℝ → ℝ} {l : Filter ℝ}
    (hanti : StrictAntiOn φ univ) (him : φ '' univ = Ioo p q) :
    Tendsto (fun r ↦ F (Function.invFunOn φ univ r)) (𝓝[>] p) l ↔ Tendsto F atTop l :=
  tendsto_comp_invFunOn_nhdsGT_iff_of_not_bddAbove isConnected_univ hanti him not_bddAbove_univ

end BoundaryLimits

theorem hasDerivAt_flux_of_isClassicalTWOn {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (hI : IsOpen I) (hh : ContinuousOn h (Ioo p q))
    (hD : ContinuousOn D (Ioo p q)) (hg : ContinuousOn g (Ioo p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ)
    (hmaps : MapsTo φ I (Ioo p q)) :
    ∀ ξ ∈ I, HasDerivAt (fun τ ↦ D (φ τ) * deriv φ τ)
      (-((c - h (φ ξ)) * deriv φ ξ + g (φ ξ))) ξ := fun ξ hξ ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ hξ
  let a := ξ - δ / 2; let b := ξ + δ / 2; have hab : a < b := by dsimp [a, b]; linarith
  have hIcc : Icc a b ⊆ I := fun τ hτ ↦
    hball (by rw [Real.ball_eq_Ioo]; dsimp only [a, b] at hτ
              exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  let Z : ℝ → ℝ := fun τ ↦ D (φ τ) * deriv φ τ
  have hZ_ac := hφ.2.2.1 a b hab.le hIcc; have hφ_c := hφ.continuousOn.mono hIcc
  have hD_φ : ContinuousOn (fun τ ↦ D (φ τ)) (Icc a b) := hD.comp hφ_c fun τ hτ ↦ hmaps (hIcc hτ)
  have hφ'_c : ContinuousOn (deriv φ) (Icc a b) := by
    have hZ_c : ContinuousOn Z (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hZ_ac.continuousOn
    refine (hZ_c.div hD_φ fun τ hτ ↦ (hD_pos _ (hmaps (hIcc hτ))).ne').congr fun τ hτ ↦ ?_
    dsimp only [Pi.div_apply, Z]; rw [mul_div_cancel_left₀ _ (hD_pos _ (hmaps (hIcc hτ))).ne']
  let R : ℝ → ℝ := fun τ ↦ -((c - h (φ τ)) * deriv φ τ + g (φ τ))
  have hR_c : ContinuousOn R (Icc a b) :=
    (((continuousOn_const.sub (hh.comp hφ_c fun τ hτ ↦ hmaps (hIcc hτ))).mul hφ'_c).add
      (hg.comp hφ_c fun τ hτ ↦ hmaps (hIcc hτ))).neg
  have hZ_eq : ∀ t ∈ Icc a b, Z t = Z a + ∫ τ in a..t, R τ := fun t ht ↦ by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have h1 := (hφ.2.2.1 a t ht.1 (hsub.trans hIcc)).integral_deriv_eq_sub_of_finiteDimensional
    have hae : deriv Z =ᵐ[volume.restrict (Ioo a t)] R := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Icc_self.trans (hsub.trans hIcc)) hφ.2.2.2] with τ hτ; exact hτ.deriv
    have h2 : ∫ τ in a..t, deriv Z τ = ∫ τ in a..t, R τ := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hae)
    linarith
  have hξ_oo : ξ ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hR_int : IntervalIntegrable R volume a ξ :=
    (hR_c.mono (by rw [uIcc_of_le hξ_oo.1.le]; exact Icc_subset_Icc_right hξ_oo.2.le)
      ).intervalIntegrable
  exact ((intervalIntegral.integral_hasDerivAt_right hR_int
      ((hR_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo ξ hξ_oo)
      (hR_c.continuousAt (Icc_mem_nhds hξ_oo.1 hξ_oo.2))).const_add (Z a)).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hξ_oo.1 hξ_oo.2) fun τ hτ ↦ hZ_eq τ (Ioo_subset_Icc_self hτ))

/-- **Forward reduction (`φ ↦ z`) from `IsClassicalTWOn`**: `z(r) = D(φ(ξ(r))) φ'(ξ(r))`
satisfies `z < 0` and `HasDerivAt z (h r - c - D r * g r / z r) r` on `(p, q)`. -/
theorem hasDerivAt_flux_invFunOn_of_isClassicalTWOn {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hh : ContinuousOn h (Ioo p q)) (hD : ContinuousOn D (Ioo p q))
    (hg : ContinuousOn g (Ioo p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ)
    (hneg : ∀ ξ ∈ I, deriv φ ξ < 0) (him : φ '' I = Ioo p q) :
    let z : ℝ → ℝ := fun r ↦ D (φ (Function.invFunOn φ I r)) * deriv φ (Function.invFunOn φ I r)
    (∀ ξ ∈ I, z (φ ξ) = D (φ ξ) * deriv φ ξ) ∧
      ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c - D r * g r / z r) r := by
  intro z; have hmem_im : ∀ {r : ℝ}, r ∈ Ioo p q → r ∈ φ '' I := fun hr ↦ by rw [him]; exact hr
  have hanti := strictAntiOn_of_isConnected_deriv_neg hIc hφ.2.1 hneg
  have hZ_d := hasDerivAt_flux_of_isClassicalTWOn hI hh hD hg hD_pos hφ
    fun ξ hξ ↦ by rw [← him]; exact ⟨ξ, hξ, rfl⟩
  refine ⟨fun ξ hξ ↦ by simp only [z, hanti.injOn.leftInvOn_invFunOn hξ], fun r hr ↦ ?_⟩
  have hmem := Function.invFunOn_mem (hmem_im hr); have hfeq := Function.invFunOn_eq (hmem_im hr)
  have hz_neg : z r < 0 := by
    dsimp only [z]; rw [hfeq]; exact mul_neg_of_pos_of_neg (hD_pos r hr) (hneg _ hmem)
  have hd_inv := hasDerivAt_invFunOn_of_deriv_neg hI isOpen_Ioo hφ.2.1 hneg hanti him hr
  refine ⟨hz_neg, ((hZ_d _ hmem).comp r hd_inv).congr_deriv ?_⟩
  have hd_ne : deriv φ (Function.invFunOn φ I r) ≠ 0 := (hneg _ hmem).ne
  have hD_ne : D r ≠ 0 := (hD_pos r hr).ne'
  have hz_eq : z r = D r * deriv φ (Function.invFunOn φ I r) := by dsimp only [z]; rw [hfeq]
  rw [hfeq, hz_eq]; field_simp; ring

private lemma exists_tendsto_nhdsLT_of_hasDerivAt_of_integrableOn_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hint : IntegrableOn f' (Ioo a b)) :
    ∃ q, Tendsto f (𝓝[<] b) (𝓝 q) := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : Neg.neg ⁻¹' Ioo a b = Ioo (-b) (-a) := by
    ext x; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hg_int : IntegrableOn (fun x ↦ -f' (-x)) (Ioo (-b) (-a)) := by
    have h0 := (hmp.integrableOn_comp_preimage hemb).mpr hint; rw [hpre] at h0; exact h0.neg
  obtain ⟨q, hq⟩ := TauCeti.exists_tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioo
    (f := fun x ↦ f (-x)) (f' := fun x ↦ -f' (-x)) (neg_lt_neg hab)
    (fun x hx ↦ ((hf (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
      (hasDerivAt_neg x)).congr_deriv (by ring)) hg_int
  exact ⟨q, by simpa only [Function.comp_def, neg_neg] using hq.comp tendsto_neg_nhdsLT⟩

private lemma continuousOn_Icc_update_ends {z : ℝ → ℝ} {p q ℓp ℓq : ℝ} (hpq : p < q)
    (hc : ContinuousOn z (Ioo p q))
    (hp : Tendsto z (𝓝[>] p) (𝓝 ℓp)) (hq : Tendsto z (𝓝[<] q) (𝓝 ℓq)) :
    ContinuousOn (fun r ↦ if r = p then ℓp else if r = q then ℓq else z r) (Icc p q) := by
  let zext : ℝ → ℝ := fun r ↦ if r = p then ℓp else if r = q then ℓq else z r
  intro r hr; rcases eq_or_lt_of_le hr.1 with hrp | hpr
  · rw [← hrp, ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hpq]
    have hev : zext =ᶠ[𝓝[>] p] z := eventually_of_mem (Ioo_mem_nhdsGT hpq) fun s hs ↦ by
      simp only [zext, ite_eq_right hs.1.ne', ite_eq_right hs.2.ne]
    have hval : zext p = ℓp := by simp [zext]
    change Tendsto zext (𝓝[≥] p) (𝓝 (zext p))
    rw [hval, show Ici p = insert p (Ioi p) from by ext; simp [le_iff_eq_or_lt],
      nhdsWithin_insert, tendsto_sup]
    exact ⟨by simpa only [hval] using tendsto_pure_nhds zext p, hp.congr' hev.symm⟩
  · rcases eq_or_lt_of_le hr.2 with hrq | hrq
    · rw [hrq, ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hpq]
      have hev : zext =ᶠ[𝓝[<] q] z := eventually_of_mem (Ioo_mem_nhdsLT hpq) fun s hs ↦ by
        simp only [zext, ite_eq_right hs.1.ne', ite_eq_right hs.2.ne]
      have hval : zext q = ℓq := by simp [zext, hpq.ne']
      change Tendsto zext (𝓝[≤] q) (𝓝 (zext q))
      rw [hval, show Iic q = insert q (Iio q) from by ext; simp [le_iff_eq_or_lt],
        nhdsWithin_insert, tendsto_sup]
      exact ⟨by simpa only [hval] using tendsto_pure_nhds zext q, hq.congr' hev.symm⟩
    · have hev : zext =ᶠ[𝓝 r] z := eventually_of_mem (Ioo_mem_nhds hpr hrq) fun s hs ↦ by
        simp only [zext, ite_eq_right hs.1.ne', ite_eq_right hs.2.ne]
      exact ((hc.continuousAt (Ioo_mem_nhds hpr hrq)).congr_of_eventuallyEq hev).continuousWithinAt

private lemma v_gronwall_bound {v v' : ℝ → ℝ} {A a b : ℝ} (hA : 0 ≤ A) (hva : 0 ≤ v a)
    (hd : ∀ r ∈ Ioo a b, HasDerivAt v (v' r) r) (hc : ContinuousOn v (Icc a b))
    (hbnd : ∀ r ∈ Ioo a b, v' r ≤ A * v r) :
    ∀ r ∈ Icc a b, v r ≤ v a * Real.exp (A * (b - a)) := fun r hr ↦ by
  have hle := TauCeti.le_mul_exp_integral_of_deriv_le_mul hr.1
    (hc.mono (Icc_subset_Icc le_rfl hr.2)) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hd s ⟨hs.1, hs.2.trans_le hr.2⟩) (fun s hs ↦ hbnd s ⟨hs.1, hs.2.trans_le hr.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hva)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) hA

theorem exists_isFirstOrderFluxSol_of_hasDerivAt_Ioo {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q))
    (hz : ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c - D r * g r / z r) r) :
    ∃ ℓp ≤ (0 : ℝ), ∃ ℓq ≤ (0 : ℝ), Tendsto z (𝓝[>] p) (𝓝 ℓp) ∧ Tendsto z (𝓝[<] q) (𝓝 ℓq) ∧
      IsFirstOrderFluxSol h D g c p q
        (fun r ↦ if r = p then ℓp else if r = q then ℓq else z r) := by
  let u : ℝ → ℝ := fun r ↦ z r ^ 2 / 2
  have hu_d : ∀ r ∈ Ioo p q, HasDerivAt u ((h r - c) * z r - D r * g r) r := fun r hr ↦ by
    have hne := (hz r hr).1.ne
    refine (((hz r hr).2.pow 2).div_const 2).congr_deriv ?_; field_simp; ring
  obtain ⟨r₁, -, hr₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpq.le)
    ((hh.sub continuousOn_const).abs)
  obtain ⟨r₂, -, hr₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpq.le) ((hD.mul hg).abs)
  let M : ℝ := |h r₁ - c|; let K : ℝ := |D r₂ * g r₂|
  have hM : 0 ≤ M := abs_nonneg _; have hK : 0 ≤ K := abs_nonneg _
  let A : ℝ := M + 1; let B : ℝ := M / 2 + K + 1
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let v : ℝ → ℝ := fun r ↦ u r + B / A
  have hv_bound : ∀ r ∈ Ioo p q, |(h r - c) * z r - D r * g r| ≤ A * v r := fun r hr ↦ by
    have h1 : |h r - c| ≤ M := hr₁ (Ioo_subset_Icc_self hr)
    have h2 : |D r * g r| ≤ K := hr₂ (Ioo_subset_Icc_self hr)
    have h3 : |z r| ≤ u r + 1 / 2 := by
      dsimp only [u]; nlinarith [sq_nonneg (|z r| - 1), sq_abs (z r)]
    have hu_nn : 0 ≤ u r := by dsimp only [u]; positivity
    calc |(h r - c) * z r - D r * g r| ≤ |h r - c| * |z r| + |D r * g r| := by
          simpa only [abs_mul] using abs_sub ((h r - c) * z r) (D r * g r)
      _ ≤ M * (u r + 1 / 2) + K := by gcongr
      _ ≤ (M + 1) * u r + B := by dsimp [B]; linarith
      _ = A * v r := by dsimp [A, v]; field_simp
  let m : ℝ := (p + q) / 2
  have hm : m ∈ Ioo p q := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let C₀ : ℝ := v m * Real.exp (A * (q - p))
  have hv_pos_m : 0 < v m := by dsimp [v, u]; positivity
  have hu_bdd : ∀ r ∈ Ioo p q, u r ≤ C₀ := fun r hr ↦ by
    have hba : 0 ≤ B / A := div_nonneg hB.le hA.le
    rcases le_total m r with hmr | hrm
    · have hsub : Icc m r ⊆ Ioo p q := fun s hs ↦ ⟨hm.1.trans_le hs.1, hs.2.trans_lt hr.2⟩
      have hb := v_gronwall_bound hA.le hv_pos_m.le
        (fun s hs ↦ (hu_d s (hsub (Ioo_subset_Icc_self hs))).add_const (B / A))
        (fun s hs ↦ ((hu_d s (hsub hs)).continuousAt.add continuousAt_const).continuousWithinAt)
        (fun s hs ↦ (le_abs_self _).trans (hv_bound s (hsub (Ioo_subset_Icc_self hs))))
        r ⟨hmr, le_rfl⟩
      have hv_r : v r ≤ C₀ := hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hr.2, hm.1]) hA.le)) hv_pos_m.le)
      dsimp only [v] at hv_r; linarith
    · have hsub : ∀ s ∈ Icc m (p + q - r), p + q - s ∈ Ioo p q := fun s hs ↦ by
        dsimp only [m] at hs; exact ⟨by linarith [hs.2, hr.1], by linarith [hs.1, hr.2]⟩
      have hm_le : m ≤ p + q - r := by dsimp only [m] at hrm ⊢; linarith
      have hv_pm : 0 ≤ v (p + q - m) := by
        rw [show p + q - m = m by dsimp [m]; ring]; exact hv_pos_m.le
      have hb := v_gronwall_bound hA.le hv_pm (v := fun s ↦ v (p + q - s))
        (v' := fun s ↦ -((h (p + q - s) - c) * z (p + q - s) - D (p + q - s) * g (p + q - s)))
        (fun s hs ↦ (((hu_d _ (hsub s (Ioo_subset_Icc_self hs))).add_const (B / A)).comp s
          ((hasDerivAt_const s (p + q)).sub (hasDerivAt_id s))).congr_deriv (by ring))
        (fun s hs ↦ (((hu_d _ (hsub s hs)).continuousAt.add continuousAt_const).comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt)
        (fun s hs ↦ (neg_le_abs _).trans (hv_bound _ (hsub s (Ioo_subset_Icc_self hs))))
        (p + q - r) ⟨hm_le, le_rfl⟩
      rw [show p + q - (p + q - r) = r by ring, show p + q - m = m by dsimp [m]; ring] at hb
      have hv_r : v r ≤ C₀ := hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by dsimp [m]; linarith [hr.1]) hA.le)) hv_pos_m.le)
      dsimp only [v] at hv_r; linarith
  have hC₀ : 0 ≤ C₀ := (by dsimp [u]; positivity : 0 ≤ u m).trans (hu_bdd m hm)
  have hu'_int : IntegrableOn (fun r ↦ (h r - c) * z r - D r * g r) (Ioo p q) := by
    have hc : ContinuousOn (fun r ↦ (h r - c) * z r - D r * g r) (Ioo p q) :=
      (((hh.mono Ioo_subset_Icc_self).sub continuousOn_const).mul
        (fun r hr ↦ (hz r hr).2.continuousAt.continuousWithinAt)).sub
        ((hD.mono Ioo_subset_Icc_self).mul (hg.mono Ioo_subset_Icc_self))
    refine IntegrableOn.of_bound measure_Ioo_lt_top (hc.aestronglyMeasurable measurableSet_Ioo)
      (M * Real.sqrt (2 * C₀) + K) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; rw [Real.norm_eq_abs]
    have h1 : |h r - c| ≤ M := hr₁ (Ioo_subset_Icc_self hr)
    have h2 : |D r * g r| ≤ K := hr₂ (Ioo_subset_Icc_self hr)
    have h3 : |z r| ≤ Real.sqrt (2 * C₀) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by have := hu_bdd r hr; dsimp [u] at this; linarith)
    calc |(h r - c) * z r - D r * g r| ≤ |h r - c| * |z r| + |D r * g r| := by
          simpa only [abs_mul] using abs_sub ((h r - c) * z r) (D r * g r)
      _ ≤ M * Real.sqrt (2 * C₀) + K := by gcongr
  obtain ⟨up, hup⟩ :=
    TauCeti.exists_tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioo hpq hu_d hu'_int
  obtain ⟨uq, huq⟩ := exists_tendsto_nhdsLT_of_hasDerivAt_of_integrableOn_Ioo hpq hu_d hu'_int
  let ℓp : ℝ := -Real.sqrt (2 * up); let ℓq : ℝ := -Real.sqrt (2 * uq)
  have hz_eq_sqrt : ∀ r ∈ Ioo p q, z r = -Real.sqrt (2 * u r) := fun r hr ↦ by
    rw [show 2 * u r = z r ^ 2 by dsimp [u]; ring, Real.sqrt_sq_eq_abs,
      abs_of_neg (hz r hr).1, neg_neg]
  have hzp : Tendsto z (𝓝[>] p) (𝓝 ℓp) :=
    (((Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).tendsto.comp hup).neg).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦ (hz_eq_sqrt r hr).symm)
  have hzq : Tendsto z (𝓝[<] q) (𝓝 ℓq) :=
    (((Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).tendsto.comp huq).neg).congr'
      (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦ (hz_eq_sqrt r hr).symm)
  let zext : ℝ → ℝ := fun r ↦ if r = p then ℓp else if r = q then ℓq else z r
  refine ⟨ℓp, neg_nonpos.mpr (Real.sqrt_nonneg _), ℓq, neg_nonpos.mpr (Real.sqrt_nonneg _),
    hzp, hzq, continuousOn_Icc_update_ends hpq
      (fun r hr ↦ (hz r hr).2.continuousAt.continuousWithinAt) hzp hzq, fun r hr ↦ ?_⟩
  have hval : zext r = z r := by simp only [zext, ite_eq_right hr.1.ne', ite_eq_right hr.2.ne]
  have hev : zext =ᶠ[𝓝 r] z := eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ by
    simp only [zext, ite_eq_right hs.1.ne', ite_eq_right hs.2.ne]
  change zext r < 0 ∧ HasDerivAt zext (h r - c - D r * g r / zext r) r
  rw [hval]; exact ⟨(hz r hr).1, (hz r hr).2.congr_of_eventuallyEq hev⟩

theorem exists_isFirstOrderFluxSol_of_isClassicalTWOn {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ)
    (hneg : ∀ ξ ∈ I, deriv φ ξ < 0) (him : φ '' I = Ioo p q) :
    ∃ z : ℝ → ℝ, IsFirstOrderFluxSol h D g c p q z ∧
      (∀ ξ ∈ I, z (φ ξ) = D (φ ξ) * deriv φ ξ) ∧
      Tendsto (fun r ↦ D (φ (Function.invFunOn φ I r)) * deriv φ (Function.invFunOn φ I r))
        (𝓝[>] p) (𝓝 (z p)) ∧
      Tendsto (fun r ↦ D (φ (Function.invFunOn φ I r)) * deriv φ (Function.invFunOn φ I r))
        (𝓝[<] q) (𝓝 (z q)) := by
  have hpq := hpq_of_image_Ioo hIc him
  obtain ⟨hcomp, hderiv⟩ := hasDerivAt_flux_invFunOn_of_isClassicalTWOn hI hIc
    (hh.mono Ioo_subset_Icc_self) (hD.mono Ioo_subset_Icc_self) (hg.mono Ioo_subset_Icc_self)
    hD_pos hφ hneg him
  obtain ⟨ℓp, _, ℓq, _, hzp, hzq, hzsol⟩ :=
    exists_isFirstOrderFluxSol_of_hasDerivAt_Ioo hpq hh hD hg hderiv
  let zext : ℝ → ℝ := fun r ↦ if r = p then ℓp else if r = q then ℓq else
    D (φ (Function.invFunOn φ I r)) * deriv φ (Function.invFunOn φ I r)
  refine ⟨zext, hzsol, fun ξ hξ ↦ ?_, ?_, ?_⟩
  · have hφξ : φ ξ ∈ Ioo p q := by rw [← him]; exact ⟨ξ, hξ, rfl⟩
    simp only [zext, ite_eq_right hφξ.1.ne', ite_eq_right hφξ.2.ne, hcomp ξ hξ]
  · simp only [zext, ↓reduceIte]; exact hzp
  · simp only [zext, hpq.ne', ↓reduceIte]; exact hzq

theorem exists_isFirstOrderFluxSol_of_isKirchhoffTWSol {a₀ b₀ p q : ℝ} (hab : a₀ < b₀)
    {f h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hf1 : ContDiffOn ℝ 1 f (Icc a₀ b₀))
    (hf_deriv : ∀ ρ ∈ Icc a₀ b₀, HasDerivWithinAt f (h ρ) (Icc a₀ b₀) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hsub : Icc p q ⊆ Icc a₀ b₀) (hh : ContinuousOn h (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hφ : IsKirchhoffTWSol a₀ b₀ hab.le f D g c I φ)
    (hneg : ∀ ξ ∈ I, deriv φ ξ < 0) (him : φ '' I = Ioo p q) :
    ∃ z : ℝ → ℝ, IsFirstOrderFluxSol h D g c p q z ∧
      (∀ ξ ∈ I, z (φ ξ) = D (φ ξ) * deriv φ ξ) ∧
      Tendsto (fun r ↦ D (φ (Function.invFunOn φ I r)) * deriv φ (Function.invFunOn φ I r))
        (𝓝[>] p) (𝓝 (z p)) ∧
      Tendsto (fun r ↦ D (φ (Function.invFunOn φ I r)) * deriv φ (Function.invFunOn φ I r))
        (𝓝[<] q) (𝓝 (z q)) := by
  have hD_ne : ∀ ξ ∈ I, D (φ ξ) ≠ 0 := fun ξ hξ ↦
    (hD_pos (φ ξ) (by rw [← him]; exact ⟨ξ, hξ, rfl⟩)).ne'
  have hc2 := contDiffOn_two_of_isKirchhoffTWSol hab hI Subset.rfl hf1 hf_deriv hD1 hg hφ hD_ne
  have hh_ab : ContinuousOn h (Icc a₀ b₀) :=
    (hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).congr fun ρ hρ ↦
      ((hf_deriv ρ hρ).derivWithin ((uniqueDiffOn_Icc hab) ρ hρ)).symm
  exact exists_isFirstOrderFluxSol_of_isClassicalTWOn hI hIc hh (hD1.continuousOn.mono hsub)
    (hg.mono hsub) hD_pos (hc2.isClassicalTWOn hI hh_ab hD1.continuousOn hg) hneg him

theorem exists_isPosFirstOrderFluxSol_of_isClassicalTWOn {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_neg : ∀ r ∈ Ioo p q, D r < 0)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ)
    (hneg : ∀ ξ ∈ I, deriv φ ξ < 0) (him : φ '' I = Ioo p q) :
    ∃ w : ℝ → ℝ, IsPosFirstOrderFluxSol h D g c p q w ∧
      (∀ ξ ∈ I, w (φ ξ) = D (φ ξ) * deriv φ ξ) := by
  let s : ℝ := p + q; let J : Set ℝ := Neg.neg ⁻¹' I
  have hJ : IsOpen J := hI.preimage continuous_neg
  have hJc : IsConnected J := by
    rw [show J = Homeomorph.neg ℝ '' I by ext x; simp [J]]
    exact hIc.image (Homeomorph.neg ℝ) continuous_neg.continuousOn
  have hφr := isClassicalTWOn_reflectProfile_iff.mpr
    (⟨fun ξ hξ ↦ Ioo_subset_Icc_self (by rw [← him]; exact ⟨ξ, hξ, rfl⟩), hφ.2⟩ :
      IsClassicalTWOn p q h D g c I φ)
  have hsub_map : MapsTo (fun r : ℝ ↦ s - r) (Icc p q) (Icc p q) := fun r hr ↦
    ⟨by dsimp [s]; linarith [hr.2], by dsimp [s]; linarith [hr.1]⟩
  have hderiv_r : ∀ τ ∈ J, deriv (reflectProfile s φ) τ = deriv φ (-τ) := fun τ hτ ↦
    ((((hφ.2.1 (-τ) hτ).hasDerivAt).comp τ (hasDerivAt_neg τ)).const_sub s).congr_deriv
      (by ring) |>.deriv
  have him_r : reflectProfile s φ '' J = Ioo p q := by
    ext r; refine ⟨fun ⟨τ, hτ, htr⟩ ↦ ?_, fun hr ↦ ?_⟩
    · have hm : φ (-τ) ∈ Ioo p q := by rw [← him]; exact ⟨-τ, hτ, rfl⟩
      rw [← htr, reflectProfile_apply]; exact ⟨by dsimp [s]; linarith [hm.2],
        by dsimp [s]; linarith [hm.1]⟩
    · have hm : s - r ∈ φ '' I := by
        rw [him]; exact ⟨by dsimp [s]; linarith [hr.2], by dsimp [s]; linarith [hr.1]⟩
      obtain ⟨ξ, hξ, hφξ⟩ := hm
      exact ⟨-ξ, by simpa [J] using hξ, by simp [reflectProfile_apply, hφξ, s]⟩
  have hh_r : ContinuousOn (reflectReaction s h) (Icc p q) :=
    hh.comp (continuous_const.sub continuous_id).continuousOn hsub_map
  have hD_r : ContinuousOn (reflectDiffusivity s D) (Icc p q) :=
    (hD.comp (continuous_const.sub continuous_id).continuousOn hsub_map).neg
  have hg_r : ContinuousOn (reflectReaction s g) (Icc p q) :=
    hg.comp (continuous_const.sub continuous_id).continuousOn hsub_map
  have hD_pos_r : ∀ r ∈ Ioo p q, 0 < reflectDiffusivity s D r := fun r hr ↦ by
    simp only [reflectDiffusivity_apply, neg_pos]
    exact hD_neg (s - r) ⟨by dsimp [s]; linarith [hr.2], by dsimp [s]; linarith [hr.1]⟩
  obtain ⟨z, hzsol, hz_eq, -, -⟩ := exists_isFirstOrderFluxSol_of_isClassicalTWOn hJ hJc
    hh_r hD_r hg_r hD_pos_r hφr (fun τ hτ ↦ by rw [hderiv_r τ hτ]; exact hneg (-τ) hτ) him_r
  refine ⟨reflectFluxSol s z, ?_, fun ξ hξ ↦ ?_⟩
  · have hiff := isPosFirstOrderFluxSol_reflectFluxSol_iff (s := s) (h := reflectReaction s h)
      (D := reflectDiffusivity s D) (g := reflectReaction s g) (c := c) (p := p) (q := q) (z := z)
    simp only [reflectReaction_reflectReaction, reflectDiffusivity_reflectDiffusivity] at hiff
    rw [show s - q = p by dsimp [s]; ring, show s - p = q by dsimp [s]; ring] at hiff
    exact hiff.mpr hzsol
  · have h1 := hz_eq (-ξ) (by simpa [J] using hξ)
    rw [reflectProfile_apply, neg_neg, reflectDiffusivity_apply, sub_sub_cancel,
      hderiv_r (-ξ) (by simpa [J] using hξ), neg_neg] at h1
    rw [reflectFluxSol_apply, h1]; ring

end ForwardReduction

end ODE

end
