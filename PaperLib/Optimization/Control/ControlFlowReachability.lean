/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Controlled Time-Varying Carathéodory Flows and Reachable Sets

This module develops continuous-time admissible controls, time-varying nonlinear controlled vector
fields satisfying Carathéodory–Lipschitz regularity and velocity-set convexity, forward and
backward controlled state flows `Dynamics.controlFlow`, and backward and forward reachable sets
`Dynamics.backwardReachableSet` and `Dynamics.forwardReachableSet` over real Banach spaces.

## Main declarations

- **Sec. 1**: `Dynamics.IsAdmissibleControlOn`, `Dynamics.isAdmissibleControlOn_def`,
  `Dynamics.isAdmissibleControlOn_iff`, `Dynamics.IsControlFlowFieldOn`,
  `Dynamics.isControlFlowFieldOn_def`, `Dynamics.isControlFlowFieldOn_iff`,
  `Dynamics.HasConvexVelocitySetOn`, `Dynamics.hasConvexVelocitySetOn_def`,
  `Dynamics.hasConvexVelocitySetOn_iff`, `Dynamics.hasConvexVelocitySetOn_controlAffine`.
- **Sec. 2**: `Dynamics.controlFlow`, `Dynamics.controlFlow_self`,
  `Dynamics.eqOn_controlFlow_forward`, `Dynamics.controlFlow_eq_add_intervalIntegral`,
  `Dynamics.continuousOn_controlFlow_forward`,
  `Dynamics.absolutelyContinuousOnInterval_controlFlow_forward`,
  `Dynamics.ae_hasDerivAt_controlFlow_forward`,
  `Dynamics.eq_controlFlow_of_eq_add_intervalIntegral`, `Dynamics.eqOn_controlFlow_backward`,
  `Dynamics.controlFlow_eq_sub_intervalIntegral`, `Dynamics.continuousOn_controlFlow_backward`,
  `Dynamics.absolutelyContinuousOnInterval_controlFlow_backward`,
  `Dynamics.ae_hasDerivAt_controlFlow_backward`,
  `Dynamics.eq_controlFlow_of_eq_sub_intervalIntegral`, `Dynamics.controlFlow_comp`,
  `Dynamics.controlFlow_cancel_right`, `Dynamics.controlFlow_piecewise`,
  `Dynamics.controlFlow_reverse`, `Dynamics.controlFlow_congr_control`,
  `Dynamics.norm_controlFlow_sub_le`, `Dynamics.norm_controlFlow_sub_initial_le`,
  `Dynamics.norm_controlFlow_le`, `Dynamics.hasDerivWithinAt_controlFlow_right_const`.
- **Sec. 3**: `Dynamics.backwardReachableSet`, `Dynamics.backwardReachableSet_def`,
  `Dynamics.mem_backwardReachableSet_iff`, `Dynamics.backwardReachableSet_self`,
  `Dynamics.backwardReachableSet_step`, `Dynamics.backwardReachableSet_mono`,
  `Dynamics.forwardReachableSet`, `Dynamics.forwardReachableSet_def`,
  `Dynamics.mem_forwardReachableSet_iff`, `Dynamics.forwardReachableSet_self`,
  `Dynamics.forwardReachableSet_mono`,
  `Dynamics.forwardReachableSet_eq_backwardReachableSet_reverse`,
  `Dynamics.isControlFlowFieldOn_affine_integrator`,
  `Dynamics.backwardReachableSet_affine_integrator_witness`,
  `Dynamics.not_isControlFlowFieldOn_quadratic_drift`.

## References

* Vincent Liu, Chris Manzie, Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal
  Approximations of Reachable Sets for Linear Time-Varying Systems*, arXiv:2401.06352 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Topology

namespace Dynamics

/-! ### 1. Admissible Controls, Controlled Vector Fields, and Convex Velocity Sets -/

section Controls

variable {U₀ : Type*} [TopologicalSpace U₀]

/-- A measurable control function `u : ℝ → U₀` is **admissible** on `[a, b]` with values in
`U : Set U₀` (`Dynamics.IsAdmissibleControlOn U a b u`) if `u s ∈ U` for all `s ∈ [a, b]` and
`u` is `AEStronglyMeasurable` with respect to `volume.restrict (Icc a b)`. -/
def IsAdmissibleControlOn (U : Set U₀) (a b : ℝ) (u : ℝ → U₀) : Prop :=
  (∀ s ∈ Icc a b, u s ∈ U) ∧ AEStronglyMeasurable u (volume.restrict (Icc a b))

/-- Definitional unfolding of `Dynamics.IsAdmissibleControlOn`. -/
theorem isAdmissibleControlOn_def (U : Set U₀) (a b : ℝ) (u : ℝ → U₀) :
    IsAdmissibleControlOn U a b u =
      ((∀ s ∈ Icc a b, u s ∈ U) ∧ AEStronglyMeasurable u (volume.restrict (Icc a b))) := by
  rfl

/-- Membership characterization of `Dynamics.IsAdmissibleControlOn`. -/
@[simp, grind =]
theorem isAdmissibleControlOn_iff {U : Set U₀} {a b : ℝ} {u : ℝ → U₀} :
    IsAdmissibleControlOn U a b u ↔
      (∀ s ∈ Icc a b, u s ∈ U) ∧ AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
  rfl

theorem IsAdmissibleControlOn.mem_of_mem_Icc {U : Set U₀} {a b : ℝ} {u : ℝ → U₀}
    (hu : IsAdmissibleControlOn U a b u) {s : ℝ} (hs : s ∈ Icc a b) : u s ∈ U :=
  hu.1 s hs

theorem IsAdmissibleControlOn.aestronglyMeasurable {U : Set U₀} {a b : ℝ} {u : ℝ → U₀}
    (hu : IsAdmissibleControlOn U a b u) : AEStronglyMeasurable u (volume.restrict (Icc a b)) :=
  hu.2

/-- Restricting an admissible control from `[a, b]` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsAdmissibleControlOn.mono {U : Set U₀} {a b c d : ℝ} {u : ℝ → U₀}
    (hu : IsAdmissibleControlOn U a b u) (hac : a ≤ c) (hdb : d ≤ b) :
    IsAdmissibleControlOn U c d u :=
  ⟨fun _ hs ↦ hu.1 _ (Icc_subset_Icc hac hdb hs),
    hu.2.mono_measure (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl)⟩

/-- Any constant control `fun _ ↦ u₀` with `u₀ ∈ U` is admissible on every `[a, b]`. -/
theorem isAdmissibleControlOn_const {U : Set U₀} (a b : ℝ) {u₀ : U₀} (hu₀ : u₀ ∈ U) :
    IsAdmissibleControlOn U a b (fun _ ↦ u₀) :=
  ⟨fun _ _ ↦ hu₀, aestronglyMeasurable_const⟩

/-- Replacing an admissible control by an `a.e.`-equal control on `[a, b]` with values in `U`
preserves admissibility. -/
theorem IsAdmissibleControlOn.congr_ae {U : Set U₀} {a b : ℝ} {u v : ℝ → U₀}
    (hu : IsAdmissibleControlOn U a b u) (hv_mem : ∀ s ∈ Icc a b, v s ∈ U)
    (huv : u =ᵐ[volume.restrict (Icc a b)] v) : IsAdmissibleControlOn U a b v :=
  ⟨hv_mem, hu.2.congr huv⟩

private lemma measurePreserving_sub_left_Icc (a b : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ a + b - s) (volume.restrict (Icc a b))
      (volume.restrict (Icc a b)) := by
  have hmp : MeasurePreserving (fun s : ℝ ↦ a + b - s) volume volume :=
    Measure.measurePreserving_sub_left volume (a + b)
  have hemb := (Homeomorph.subLeft (a + b)).isClosedEmbedding.measurableEmbedding
  have hres := hmp.restrict_preimage_emb hemb (Icc a b)
  have heq : (fun s : ℝ ↦ a + b - s) ⁻¹' Icc a b = Icc a b := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  rwa [heq] at hres

/-- Time-reversal `τ ↦ u (a + b - τ)` preserves control admissibility on `[a, b]`. -/
theorem IsAdmissibleControlOn.reverse {U : Set U₀} {a b : ℝ} {u : ℝ → U₀}
    (hu : IsAdmissibleControlOn U a b u) :
    IsAdmissibleControlOn U a b (fun τ ↦ u (a + b - τ)) :=
  ⟨fun _ hτ ↦ hu.1 _ ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩,
    hu.2.comp_quasiMeasurePreserving (measurePreserving_sub_left_Icc a b).quasiMeasurePreserving⟩

/-- Concatenation of two admissible controls `u₁` on `[a, s]` and `u₂` on `[s, b]` via
`τ ↦ if τ ≤ s then u₁ τ else u₂ τ` is admissible on `[a, b]`. -/
theorem IsAdmissibleControlOn.piecewise {U : Set U₀} {a s b : ℝ} {u₁ u₂ : ℝ → U₀}
    (has : a ≤ s) (hsb : s ≤ b) (hu₁ : IsAdmissibleControlOn U a s u₁)
    (hu₂ : IsAdmissibleControlOn U s b u₂) :
    IsAdmissibleControlOn U a b (fun τ ↦ if τ ≤ s then u₁ τ else u₂ τ) := by
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · by_cases hτs : τ ≤ s
    · simp only [hτs, ↓reduceIte]; exact hu₁.1 τ ⟨hτ.1, hτs⟩
    · simp only [hτs, ↓reduceIte]; exact hu₂.1 τ ⟨(not_le.mp hτs).le, hτ.2⟩
  · classical
    have hfun : (fun τ ↦ if τ ≤ s then u₁ τ else u₂ τ) = (Iic s).piecewise u₁ u₂ := by
      ext τ; simp [Set.piecewise, mem_Iic]
    rw [hfun]
    refine AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet ?_ ?_
    · rw [Measure.restrict_restrict measurableSet_Iic]
      have hleft : Iic s ∩ Icc a b = Icc a s := by
        ext τ; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hsb⟩⟩
      rw [hleft]
      exact hu₁.2
    · rw [Measure.restrict_restrict measurableSet_Iic.compl]
      have hright : (Iic s)ᶜ ∩ Icc a b = Ioc s b := by
        ext τ; simp only [mem_inter_iff, mem_compl_iff, mem_Iic, not_le, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, has.trans h1.le, h2⟩⟩
      rw [hright]
      exact hu₂.2.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

end Controls

section FlowFields

variable {E U₀ : Type*} [NormedAddCommGroup E] [TopologicalSpace U₀]

/-- A time-varying controlled vector field `f : ℝ → E → U₀ → E` satisfies the
**Carathéodory–Lipschitz flow-field condition** on `[a, b]` with control set `U` and state
Lipschitz constant `Lf` if `a ≤ b`, `0 ≤ Lf`, `f` is jointly continuous on
`([a, b] ×ˢ Set.univ) ×ˢ U`, and `f s · u` is `Lf`-Lipschitz uniformly in `(s, u) ∈ [a, b] × U`. -/
def IsControlFlowFieldOn (f : ℝ → E → U₀ → E) (U : Set U₀) (a b Lf : ℝ) : Prop :=
  a ≤ b ∧ 0 ≤ Lf ∧
    ContinuousOn (fun q : (ℝ × E) × U₀ ↦ f q.1.1 q.1.2 q.2) ((Icc a b ×ˢ Set.univ) ×ˢ U) ∧
    ∀ s ∈ Icc a b, ∀ u ∈ U, ∀ x y : E, ‖f s x u - f s y u‖ ≤ Lf * ‖x - y‖

/-- Definitional unfolding of `Dynamics.IsControlFlowFieldOn`. -/
theorem isControlFlowFieldOn_def (f : ℝ → E → U₀ → E) (U : Set U₀) (a b Lf : ℝ) :
    IsControlFlowFieldOn f U a b Lf =
      (a ≤ b ∧ 0 ≤ Lf ∧
        ContinuousOn (fun q : (ℝ × E) × U₀ ↦ f q.1.1 q.1.2 q.2) ((Icc a b ×ˢ Set.univ) ×ˢ U) ∧
        ∀ s ∈ Icc a b, ∀ u ∈ U, ∀ x y : E, ‖f s x u - f s y u‖ ≤ Lf * ‖x - y‖) := by
  rfl

/-- Equivalence characterization of `Dynamics.IsControlFlowFieldOn`. -/
@[simp, grind =]
theorem isControlFlowFieldOn_iff {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ} :
    IsControlFlowFieldOn f U a b Lf ↔
      a ≤ b ∧ 0 ≤ Lf ∧
        ContinuousOn (fun q : (ℝ × E) × U₀ ↦ f q.1.1 q.1.2 q.2) ((Icc a b ×ˢ Set.univ) ×ˢ U) ∧
        ∀ s ∈ Icc a b, ∀ u ∈ U, ∀ x y : E, ‖f s x u - f s y u‖ ≤ Lf * ‖x - y‖ := by
  rfl

theorem IsControlFlowFieldOn.le {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) : a ≤ b := hf.1

theorem IsControlFlowFieldOn.lip_nonneg {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) : 0 ≤ Lf := hf.2.1

theorem IsControlFlowFieldOn.continuousOn {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) :
    ContinuousOn (fun q : (ℝ × E) × U₀ ↦ f q.1.1 q.1.2 q.2) ((Icc a b ×ˢ Set.univ) ×ˢ U) :=
  hf.2.2.1

theorem IsControlFlowFieldOn.lipschitz_state {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) {s : ℝ} (hs : s ∈ Icc a b) {u : U₀} (hu : u ∈ U)
    (x y : E) : ‖f s x u - f s y u‖ ≤ Lf * ‖x - y‖ :=
  hf.2.2.2 s hs u hu x y

/-- Restricting `IsControlFlowFieldOn` from `[a, b]` to `[c, d] ⊆ [a, b]` with `c ≤ d`. -/
theorem IsControlFlowFieldOn.mono {f : ℝ → E → U₀ → E} {U : Set U₀} {a b c d Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsControlFlowFieldOn f U c d Lf :=
  ⟨hcd, hf.lip_nonneg,
    hf.continuousOn.mono (prod_mono (prod_mono (Icc_subset_Icc hac hdb) Subset.rfl) Subset.rfl),
    fun _ hs _ hu x y ↦ hf.lipschitz_state (Icc_subset_Icc hac hdb hs) hu x y⟩

/-- Time-reversal `τ ↦ -f (a + b - τ) x u` preserves `IsControlFlowFieldOn` on `[a, b]`. -/
theorem IsControlFlowFieldOn.reverse {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) :
    IsControlFlowFieldOn (fun τ x u ↦ -f (a + b - τ) x u) U a b Lf := by
  refine ⟨hf.le, hf.lip_nonneg, ?_, ?_⟩
  · have hmap : MapsTo (fun q : (ℝ × E) × U₀ ↦ ((a + b - q.1.1, q.1.2), q.2))
        ((Icc a b ×ˢ Set.univ) ×ˢ U) ((Icc a b ×ˢ Set.univ) ×ˢ U) := fun q hq ↦
      ⟨⟨⟨by linarith [hq.1.1.1, hq.1.1.2], by linarith [hq.1.1.1, hq.1.1.2]⟩, mem_univ _⟩, hq.2⟩
    have hcont_map : Continuous fun q : (ℝ × E) × U₀ ↦ ((a + b - q.1.1, q.1.2), q.2) :=
      ((continuous_const.sub (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    exact (hf.continuousOn.comp hcont_map.continuousOn hmap).neg
  · intro s hs u hu x y
    simpa only [neg_sub_neg, norm_sub_rev] using
      hf.lipschitz_state ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩ hu y x

/-- Uniform norm bound on `‖f s 0 u‖` over `(s, u) ∈ [a, b] × U` when `U` is compact. -/
theorem IsControlFlowFieldOn.exists_bound_zero {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U) :
    ∃ M₀ ≥ 0, ∀ s ∈ Icc a b, ∀ u ∈ U, ‖f s 0 u‖ ≤ M₀ := by
  have hc : IsCompact ((Icc a b ×ˢ ({(0 : E)} : Set E)) ×ˢ U) :=
    (isCompact_Icc.prod isCompact_singleton).prod hU
  have hsub : (Icc a b ×ˢ ({(0 : E)} : Set E)) ×ˢ U ⊆ (Icc a b ×ˢ Set.univ) ×ˢ U :=
    prod_mono (prod_mono Subset.rfl (subset_univ _)) Subset.rfl
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  exact ⟨max C 0, le_max_right C 0, fun s hs u hu ↦
    (hC ((s, 0), u) ⟨⟨hs, mem_singleton 0⟩, hu⟩).trans (le_max_left C 0)⟩

/-- Linear spatial growth bound `‖f s x u‖ ≤ M₀ + Lf * ‖x‖` over `(s, x, u) ∈ [a, b] × E × U`. -/
theorem IsControlFlowFieldOn.norm_le_add_mul {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf M₀ : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf)
    (hM₀ : ∀ s ∈ Icc a b, ∀ u ∈ U, ‖f s 0 u‖ ≤ M₀)
    {s : ℝ} (hs : s ∈ Icc a b) {u : U₀} (hu : u ∈ U) (x : E) :
    ‖f s x u‖ ≤ M₀ + Lf * ‖x‖ := by
  calc ‖f s x u‖
    _ = ‖(f s x u - f s 0 u) + f s 0 u‖ := by abel_nf
    _ ≤ ‖f s x u - f s 0 u‖ + ‖f s 0 u‖ := norm_add_le _ _
    _ ≤ Lf * ‖x - 0‖ + M₀ := add_le_add (hf.lipschitz_state hs hu x 0) (hM₀ s hs u hu)
    _ = M₀ + Lf * ‖x‖ := by rw [sub_zero, add_comm]

/-- A regular controlled vector field paired with an admissible control on `[a, b]` yields an
`ODE.IsCaratheodoryLipschitzOn` right-hand side on `[a, b]` with constant weight `fun _ ↦ Lf`. -/
theorem IsControlFlowFieldOn.isCaratheodoryLipschitzOn
    [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U) {u : ℝ → U₀}
    (hu : IsAdmissibleControlOn U a b u) :
    ODE.IsCaratheodoryLipschitzOn (fun τ x ↦ f τ x (u τ)) a b (fun _ ↦ Lf) := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hf.le
  set u₀ : U₀ := u a
  have hu₀ : u₀ ∈ U := hu.mem_of_mem_Icc ha_mem
  have hmeas : ∀ x : E,
      AEStronglyMeasurable (fun τ ↦ f τ x (u τ)) (volume.restrict (Icc a b)) := by
    intro x
    let S : Set ((ℝ × E) × U₀) := (Icc a b ×ˢ Set.univ) ×ˢ U
    let fS : S → E := fun q ↦ f q.val.1.1 q.val.1.2 q.val.2
    have hfS_cont : Continuous fS := continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
    classical
    let gMap : ℝ → S := fun τ ↦
      ⟨((if τ ∈ Icc a b then τ else a, x), if u τ ∈ U then u τ else u₀), by
        refine ⟨⟨?_, mem_univ _⟩, ?_⟩
        · by_cases hτ : τ ∈ Icc a b <;> simp [hτ, ha_mem]
        · by_cases hvu : u τ ∈ U <;> simp [hvu, hu₀]⟩
    have hg_raw : AEStronglyMeasurable (fun τ : ℝ ↦ ((τ, x), u τ))
        (volume.restrict (Icc a b)) :=
      (continuous_id.aestronglyMeasurable.prodMk aestronglyMeasurable_const).prodMk hu.2
    have hg_ae : AEStronglyMeasurable (fun τ ↦ (gMap τ : (ℝ × E) × U₀))
        (volume.restrict (Icc a b)) := by
      refine hg_raw.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      simp only [gMap, hτ, ↓reduceIte, hu.mem_of_mem_Icc hτ]
    have hgS : AEStronglyMeasurable gMap (volume.restrict (Icc a b)) :=
      (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp hg_ae
    refine (hfS_cont.comp_aestronglyMeasurable hgS).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    simp only [fS, gMap, hτ, ↓reduceIte, hu.mem_of_mem_Icc hτ]
  obtain ⟨M₀, _, hM₀⟩ := hf.exists_bound_zero hU
  refine ⟨hf.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hf.lip_nonneg, hmeas, ?_, ?_⟩
  · refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M₀)).mono' (hmeas 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hM₀ τ hτ _ (hu.mem_of_mem_Icc hτ)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ x y
    exact hf.lipschitz_state hτ (hu.mem_of_mem_Icc hτ) x y

end FlowFields

section ConvexVelocity

variable {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Velocity-set convexity condition**: for every `(s, x) ∈ [a, b] × E`, the set
`{f s x u | u ∈ U}` is convex in `E`. -/
def HasConvexVelocitySetOn (f : ℝ → E → U₀ → E) (U : Set U₀) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ x : E, Convex ℝ ((fun u ↦ f s x u) '' U)

/-- Definitional unfolding of `Dynamics.HasConvexVelocitySetOn`. -/
theorem hasConvexVelocitySetOn_def (f : ℝ → E → U₀ → E) (U : Set U₀) (a b : ℝ) :
    HasConvexVelocitySetOn f U a b =
      (∀ s ∈ Icc a b, ∀ x : E, Convex ℝ ((fun u ↦ f s x u) '' U)) := by
  rfl

/-- Membership characterization of `Dynamics.HasConvexVelocitySetOn`. -/
@[simp, grind =]
theorem hasConvexVelocitySetOn_iff {f : ℝ → E → U₀ → E} {U : Set U₀} {a b : ℝ} :
    HasConvexVelocitySetOn f U a b ↔
      ∀ s ∈ Icc a b, ∀ x : E, Convex ℝ ((fun u ↦ f s x u) '' U) := by
  rfl

theorem HasConvexVelocitySetOn.mono {f : ℝ → E → U₀ → E} {U : Set U₀} {a b c d : ℝ}
    (hconv : HasConvexVelocitySetOn f U a b) (hac : a ≤ c) (hdb : d ≤ b) :
    HasConvexVelocitySetOn f U c d :=
  fun s hs x ↦ hconv s (Icc_subset_Icc hac hdb hs) x

theorem HasConvexVelocitySetOn.reverse {f : ℝ → E → U₀ → E} {U : Set U₀} {a b : ℝ}
    (hconv : HasConvexVelocitySetOn f U a b) :
    HasConvexVelocitySetOn (fun τ x u ↦ -f (a + b - τ) x u) U a b := by
  intro s hs x
  have hc := hconv (a + b - s) ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩ x
  simpa only [Set.image_image, LinearMap.neg_apply, LinearMap.id_apply] using
    hc.linear_image (-LinearMap.id (R := ℝ) (M := E))

/-- Any control-affine vector field `f s x u = f₁ s x + F₂ s x u` with `F₂ s x` linear and `U`
convex satisfies `Dynamics.HasConvexVelocitySetOn`. -/
theorem hasConvexVelocitySetOn_controlAffine {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f₁ : ℝ → E → E} {F₂ : ℝ → E → (V →ₗ[ℝ] E)} {U : Set V} {a b : ℝ}
    (hU : Convex ℝ U) :
    HasConvexVelocitySetOn (fun s x u ↦ f₁ s x + F₂ s x u) U a b := by
  intro s _ x
  simpa only [Set.image_image] using (hU.linear_image (F₂ s x)).translate (f₁ s x)

end ConvexVelocity

/-! ### 2. Forward and Backward Controlled State Flows -/

section ControlFlow

variable {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The **controlled Carathéodory state flow** `controlFlow f s t x u`, representing
`φ(s; t, x, u)` evaluated at time `s` starting from `x` at initial time `t` under control `u`: it
coincides with the unique forward solution on `[t, s]` when `t ≤ s` and backward solution on
`[s, t]` when `s ≤ t`, defaulting to `x` outside Carathéodory–Lipschitz well-posedness. -/
noncomputable def controlFlow (f : ℝ → E → U₀ → E) (s t : ℝ) (x : E) (u : ℝ → U₀) : E := by
  classical
  exact if h : ∃ k : ℝ → ℝ,
      ODE.IsCaratheodoryLipschitzOn (fun τ y ↦ f τ y (u τ)) (min t s) (max t s) k then
    if t ≤ s then h.choose_spec.forwardSol x s
    else h.choose_spec.backwardSol x s
  else x

/-- Evaluation at the initial time always recovers the initial state: `φ(t; t, x, u) = x`. -/
@[simp, grind =]
theorem controlFlow_self (f : ℝ → E → U₀ → E) (t : ℝ) (x : E) (u : ℝ → U₀) :
    controlFlow f t t x u = x := by
  classical
  rw [controlFlow]
  split_ifs with h hts
  · simp
  · exact absurd le_rfl hts
  · rfl

section FlowProperties

variable [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma caratheodory_subinterval {f : ℝ → E → U₀ → E} {U : Set U₀} {a b c d Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (fun τ y ↦ f τ y (u τ)) c d (fun _ ↦ Lf) :=
  (hf.mono hac hcd hdb).isCaratheodoryLipschitzOn hU (hu.mono hac hdb)

/-- Forward Carathéodory agreement: on `[t, b]`, `s ↦ controlFlow f s t x u` equals
`(hf_tb.isCaratheodoryLipschitzOn hU hu_tb).forwardSol x`. -/
theorem eqOn_controlFlow_forward {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    EqOn (fun s ↦ controlFlow f s t x u)
      (((hf.mono ht.1 ht.2 le_rfl).isCaratheodoryLipschitzOn hU (hu.mono ht.1 le_rfl)).forwardSol x)
      (Icc t b) := by
  intro s hs
  dsimp only
  have hts : t ≤ s := hs.1
  have hcar_ts : ODE.IsCaratheodoryLipschitzOn (fun τ y ↦ f τ y (u τ)) (min t s) (max t s)
      (fun _ ↦ Lf) := by
    rw [min_eq_left hts, max_eq_right hts]
    exact caratheodory_subinterval hf hU hu ht.1 hts hs.2
  have hcar_tb := caratheodory_subinterval hf hU hu ht.1 ht.2 le_rfl
  classical
  rw [controlFlow]
  split_ifs with h
  · have hsub : Icc (min t s) (max t s) ⊆ Icc t b := by
      rw [min_eq_left hts, max_eq_right hts]; exact Icc_subset_Icc_right hs.2
    have heq := h.choose_spec.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hcar_tb.continuousOn_forwardSol x).mono hsub) (fun r hr ↦ by
        have hr' : r ∈ Icc t b := hsub hr
        have hr0 := hcar_tb.forwardSol_eq_add_intervalIntegral x r hr'
        simpa only [min_eq_left hts] using hr0)
    exact (heq (by rw [max_eq_right hts]; exact right_mem_Icc.mpr (min_le_right t s))).symm
  · exact absurd ⟨_, hcar_ts⟩ h

/-- Backward Carathéodory agreement: on `[a, t]`, `s ↦ controlFlow f s t x u` equals
`((hf.mono le_rfl ht.1 ht.2).isCaratheodoryLipschitzOn hU (hu.mono le_rfl ht.2)).backwardSol x`. -/
theorem eqOn_controlFlow_backward {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    EqOn (fun s ↦ controlFlow f s t x u)
      (((hf.mono le_rfl ht.1 ht.2).isCaratheodoryLipschitzOn hU
        (hu.mono le_rfl ht.2)).backwardSol x) (Icc a t) := by
  intro s hs
  dsimp only
  rcases hs.2.eq_or_lt with rfl | hst
  · simp
  have hts_not : ¬ t ≤ s := not_le.mpr hst
  have hcar_st : ODE.IsCaratheodoryLipschitzOn (fun τ y ↦ f τ y (u τ)) (min t s) (max t s)
      (fun _ ↦ Lf) := by
    rw [min_eq_right hst.le, max_eq_left hst.le]
    exact caratheodory_subinterval hf hU hu hs.1 hst.le ht.2
  have hcar_at := caratheodory_subinterval hf hU hu le_rfl ht.1 ht.2
  classical
  rw [controlFlow]
  split_ifs with h
  · have hsub : Icc (min t s) (max t s) ⊆ Icc a t := by
      rw [min_eq_right hst.le, max_eq_left hst.le]; exact Icc_subset_Icc_left hs.1
    have heq := h.choose_spec.eqOn_backwardSol_of_eq_sub_intervalIntegral
      ((hcar_at.continuousOn_backwardSol x).mono hsub) (fun r hr ↦ by
        have hr' : r ∈ Icc a t := hsub hr
        have hr0 := hcar_at.backwardSol_eq_sub_intervalIntegral x r hr'
        simpa only [max_eq_left hst.le] using hr0)
    exact (heq (by rw [min_eq_right hst.le]; exact left_mem_Icc.mpr (le_max_right t s))).symm
  · exact absurd ⟨_, hcar_st⟩ h

/-- Integral equation for forward controlled flow on `[t, b]`. -/
theorem controlFlow_eq_add_intervalIntegral {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    ∀ s ∈ Icc t b, controlFlow f s t x u =
      x + ∫ τ in t..s, f τ (controlFlow f τ t x u) (u τ) := by
  intro s hs
  have heq := eqOn_controlFlow_forward hf hU hu ht x
  have hcar := caratheodory_subinterval hf hU hu ht.1 ht.2 le_rfl
  rw [show controlFlow f s t x u = _ from heq hs]
  have hint := hcar.forwardSol_eq_add_intervalIntegral x s hs
  refine hint.trans ?_
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  refine Eventually.of_forall fun τ hτ ↦ ?_
  rw [Set.uIoc_of_le hs.1] at hτ
  rw [← show controlFlow f τ t x u = _ from heq ⟨hτ.1.le, hτ.2.trans hs.2⟩]

/-- Integral equation for backward controlled flow on `[a, t]`. -/
theorem controlFlow_eq_sub_intervalIntegral {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    ∀ s ∈ Icc a t, controlFlow f s t x u =
      x - ∫ τ in s..t, f τ (controlFlow f τ t x u) (u τ) := by
  intro s hs
  have heq := eqOn_controlFlow_backward hf hU hu ht x
  have hcar := caratheodory_subinterval hf hU hu le_rfl ht.1 ht.2
  rw [show controlFlow f s t x u = _ from heq hs]
  have hint := hcar.backwardSol_eq_sub_intervalIntegral x s hs
  refine hint.trans ?_
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  refine Eventually.of_forall fun τ hτ ↦ ?_
  rw [Set.uIoc_of_le hs.2] at hτ
  rw [← show controlFlow f τ t x u = _ from heq ⟨hs.1.trans hτ.1.le, hτ.2⟩]

/-- Forward continuity of `s ↦ controlFlow f s t x u` on `[t, b]`. -/
theorem continuousOn_controlFlow_forward {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    ContinuousOn (fun s ↦ controlFlow f s t x u) (Icc t b) :=
  ((caratheodory_subinterval hf hU hu ht.1 ht.2 le_rfl).continuousOn_forwardSol x).congr
    (fun _ hs ↦ eqOn_controlFlow_forward hf hU hu ht x hs)

/-- Backward continuity of `s ↦ controlFlow f s t x u` on `[a, t]`. -/
theorem continuousOn_controlFlow_backward {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    ContinuousOn (fun s ↦ controlFlow f s t x u) (Icc a t) :=
  ((caratheodory_subinterval hf hU hu le_rfl ht.1 ht.2).continuousOn_backwardSol x).congr
    (fun _ hs ↦ eqOn_controlFlow_backward hf hU hu ht x hs)

/-- Joint continuity of `s ↦ controlFlow f s t x u` on `[a, b]`. -/
theorem continuousOn_controlFlow {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    ContinuousOn (fun s ↦ controlFlow f s t x u) (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
  exact (continuousOn_controlFlow_backward hf hU hu ht x).union_of_isClosed
    (continuousOn_controlFlow_forward hf hU hu ht x) isClosed_Icc isClosed_Icc

/-- Forward absolute continuity of `s ↦ controlFlow f s t x u` on `[t, b]`. -/
theorem absolutelyContinuousOnInterval_controlFlow_forward {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a b t Lf : ℝ} {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    AbsolutelyContinuousOnInterval (fun s ↦ controlFlow f s t x u) t b := by
  have hcar := caratheodory_subinterval hf hU hu ht.1 ht.2 le_rfl
  have hint := hcar.integrableOn_comp (continuousOn_controlFlow_forward hf hU hu ht x)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht.2 hint).mpr fun s hs ↦ by
      rw [controlFlow_self]; exact controlFlow_eq_add_intervalIntegral hf hU hu ht x s hs).1

/-- Backward absolute continuity of `s ↦ controlFlow f s t x u` on `[a, t]`. -/
theorem absolutelyContinuousOnInterval_controlFlow_backward {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a b t Lf : ℝ} {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    AbsolutelyContinuousOnInterval (fun s ↦ controlFlow f s t x u) a t := by
  have hcar := caratheodory_subinterval hf hU hu le_rfl ht.1 ht.2
  have hint := hcar.integrableOn_comp (continuousOn_controlFlow_backward hf hU hu ht x)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    ht.1 hint).mpr fun s hs ↦ by
      rw [controlFlow_self]; exact controlFlow_eq_sub_intervalIntegral hf hU hu ht x s hs).1

/-- Almost-everywhere differential equation on `[t, b]` for forward controlled flow. -/
theorem ae_hasDerivAt_controlFlow_forward {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    ∀ᵐ s ∂volume.restrict (Icc t b),
      HasDerivAt (fun τ ↦ controlFlow f τ t x u) (f s (controlFlow f s t x u) (u s)) s := by
  have hcar := caratheodory_subinterval hf hU hu ht.1 ht.2 le_rfl
  have hint := hcar.integrableOn_comp (continuousOn_controlFlow_forward hf hU hu ht x)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht.2 hint).mpr fun s hs ↦ by
      rw [controlFlow_self]; exact controlFlow_eq_add_intervalIntegral hf hU hu ht x s hs).2

/-- Almost-everywhere differential equation on `[a, t]` for backward controlled flow. -/
theorem ae_hasDerivAt_controlFlow_backward {f : ℝ → E → U₀ → E} {U : Set U₀} {a b t Lf : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    ∀ᵐ s ∂volume.restrict (Icc a t),
      HasDerivAt (fun τ ↦ controlFlow f τ t x u) (f s (controlFlow f s t x u) (u s)) s := by
  have hcar := caratheodory_subinterval hf hU hu le_rfl ht.1 ht.2
  have hint := hcar.integrableOn_comp (continuousOn_controlFlow_backward hf hU hu ht x)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    ht.1 hint).mpr fun s hs ↦ by
      rw [controlFlow_self]; exact controlFlow_eq_sub_intervalIntegral hf hU hu ht x s hs).2

/-- Uniqueness of forward controlled solutions on `[t, b]`. -/
theorem eq_controlFlow_of_eq_add_intervalIntegral {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a b t Lf : ℝ} {u : ℝ → U₀} {y : ℝ → E} {x : E}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b)
    (hy : ContinuousOn y (Icc t b))
    (hsol : ∀ s ∈ Icc t b, y s = x + ∫ τ in t..s, f τ (y τ) (u τ)) :
    ∀ s ∈ Icc t b, y s = controlFlow f s t x u := by
  intro s hs
  have hcar := caratheodory_subinterval hf hU hu ht.1 ht.2 le_rfl
  rw [show controlFlow f s t x u = _ from eqOn_controlFlow_forward hf hU hu ht x hs]
  exact hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hy hsol hs

/-- Uniqueness of backward controlled solutions on `[a, t]`. -/
theorem eq_controlFlow_of_eq_sub_intervalIntegral {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a b t Lf : ℝ} {u : ℝ → U₀} {y : ℝ → E} {x : E}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b)
    (hy : ContinuousOn y (Icc a t))
    (hsol : ∀ s ∈ Icc a t, y s = x - ∫ τ in s..t, f τ (y τ) (u τ)) :
    ∀ s ∈ Icc a t, y s = controlFlow f s t x u := by
  intro s hs
  have hcar := caratheodory_subinterval hf hU hu le_rfl ht.1 ht.2
  rw [show controlFlow f s t x u = _ from eqOn_controlFlow_backward hf hU hu ht x hs]
  exact hcar.eqOn_backwardSol_of_eq_sub_intervalIntegral hy hsol hs

private lemma controlFlow_eq_add_intervalIntegral_all {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a b t Lf : ℝ} {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (ht : t ∈ Icc a b) (x : E) :
    ∀ s ∈ Icc a b, controlFlow f s t x u =
      x + ∫ τ in t..s, f τ (controlFlow f τ t x u) (u τ) := by
  intro s hs
  rcases le_total t s with hts | hst
  · exact controlFlow_eq_add_intervalIntegral hf hU hu ht x s ⟨hts, hs.2⟩
  · rw [controlFlow_eq_sub_intervalIntegral hf hU hu ht x s ⟨hs.1, hst⟩,
      intervalIntegral.integral_symm, sub_neg_eq_add]

/-- **Cocycle (semigroup) property** of controlled flows on `[a, b]` for arbitrary time orderings
`t, s₁, s₂ ∈ [a, b]`: `φ(s₂; s₁, φ(s₁; t, x, u), u) = φ(s₂; t, x, u)`. -/
theorem controlFlow_comp {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ} {u : ℝ → U₀}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u)
    {t s₁ s₂ : ℝ} (ht : t ∈ Icc a b) (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (x : E) :
    controlFlow f s₂ s₁ (controlFlow f s₁ t x u) u = controlFlow f s₂ t x u := by
  let y : ℝ → E := fun τ ↦ controlFlow f τ t x u
  have hy_cont : ContinuousOn y (Icc a b) := continuousOn_controlFlow hf hU hu ht x
  have hcar_all := caratheodory_subinterval hf hU hu le_rfl hf.le le_rfl
  have hy_int_all : IntegrableOn (fun τ ↦ f τ (y τ) (u τ)) (Icc a b) :=
    hcar_all.integrableOn_comp hy_cont
  have hy_ii : ∀ p q : ℝ, p ∈ Icc a b → q ∈ Icc a b →
      IntervalIntegrable (fun τ ↦ f τ (y τ) (u τ)) volume p q := fun p q hp hq ↦
    intervalIntegrable_iff.mpr
      (hy_int_all.mono_set (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hp hq)))
  have hy_split : ∀ r ∈ Icc a b, y r = y s₁ + ∫ τ in s₁..r, f τ (y τ) (u τ) := by
    intro r hr
    have hr1 := controlFlow_eq_add_intervalIntegral_all hf hU hu ht x r hr
    have hs1 := controlFlow_eq_add_intervalIntegral_all hf hU hu ht x s₁ hs₁
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hy_ii t s₁ ht hs₁) (hy_ii s₁ r hs₁ hr)
    change y r = x + ∫ τ in t..r, f τ (y τ) (u τ) at hr1
    change y s₁ = x + ∫ τ in t..s₁, f τ (y τ) (u τ) at hs1
    rw [hr1, hs1, ← hadd]; abel
  rcases le_total s₁ s₂ with h12 | h21
  · exact (eq_controlFlow_of_eq_add_intervalIntegral hf hU hu hs₁
      (hy_cont.mono (Icc_subset_Icc hs₁.1 le_rfl))
      (fun r hr ↦ hy_split r ⟨hs₁.1.trans hr.1, hr.2⟩) s₂ ⟨h12, hs₂.2⟩).symm
  · exact (eq_controlFlow_of_eq_sub_intervalIntegral hf hU hu hs₁
      (hy_cont.mono (Icc_subset_Icc le_rfl hs₁.2))
      (fun r hr ↦ by
        rw [hy_split r ⟨hr.1, hr.2.trans hs₁.2⟩, intervalIntegral.integral_symm,
          ← sub_eq_add_neg]) s₂ ⟨hs₂.1, h21⟩).symm

/-- Forward-backward flow cancellation on `[a, b]`: `φ(t; s, φ(s; t, x, u), u) = x`. -/
theorem controlFlow_cancel_right {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ} {u : ℝ → U₀}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (x : E) :
    controlFlow f t s (controlFlow f s t x u) u = x := by
  rw [controlFlow_comp hf hU hu ht hs ht x, controlFlow_self]

/-- Congruence of `controlFlow` under `a.e.`-equal controls on `[min t s, max t s]`. -/
theorem controlFlow_congr_control {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    {u v : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (hv : IsAdmissibleControlOn U a b v)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (x : E)
    (huv : u =ᵐ[volume.restrict (uIcc t s)] v) :
    controlFlow f s t x u = controlFlow f s t x v := by
  rcases le_total t s with hts | hst
  · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
    have hcongr : ∀ r ∈ Icc t s,
        (∫ τ in t..r, f τ (controlFlow f τ t x u) (u τ)) =
          ∫ τ in t..r, f τ (controlFlow f τ t x u) (v τ) := by
      intro r hr
      refine intervalIntegral.integral_congr_ae ?_
      have hsub_r : uIoc t r ⊆ uIcc t s := by
        rw [uIoc_of_le hr.1, uIcc_of_le hts]
        exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)
      have hres : ∀ᵐ τ ∂volume.restrict (uIoc t r), u τ = v τ :=
        ae_restrict_of_ae_restrict_of_subset hsub_r huv
      rw [ae_restrict_iff' measurableSet_uIoc] at hres
      filter_upwards [hres] with τ hτ hτm
      rw [hτ hτm]
    refine eq_controlFlow_of_eq_add_intervalIntegral (x := x) (hf.mono ht.1 hts hs.2) hU
      (hv.mono ht.1 hs.2) (left_mem_Icc.mpr hts)
      ((continuousOn_controlFlow hf hU hu ht x).mono hsub) (fun r hr ↦ ?_) s
      (right_mem_Icc.mpr hts)
    rw [controlFlow_eq_add_intervalIntegral hf hU hu ht x r ⟨hr.1, hr.2.trans hs.2⟩, hcongr r hr]
  · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hcongr : ∀ r ∈ Icc s t,
        (∫ τ in r..t, f τ (controlFlow f τ t x u) (u τ)) =
          ∫ τ in r..t, f τ (controlFlow f τ t x u) (v τ) := by
      intro r hr
      refine intervalIntegral.integral_congr_ae ?_
      have hsub_r : uIoc r t ⊆ uIcc t s := by
        rw [uIoc_of_le hr.2, uIcc_of_ge hst]
        exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hr.1)
      have hres : ∀ᵐ τ ∂volume.restrict (uIoc r t), u τ = v τ :=
        ae_restrict_of_ae_restrict_of_subset hsub_r huv
      rw [ae_restrict_iff' measurableSet_uIoc] at hres
      filter_upwards [hres] with τ hτ hτm
      rw [hτ hτm]
    refine eq_controlFlow_of_eq_sub_intervalIntegral (x := x) (hf.mono hs.1 hst ht.2) hU
      (hv.mono hs.1 ht.2) (right_mem_Icc.mpr hst)
      ((continuousOn_controlFlow hf hU hu ht x).mono hsub) (fun r hr ↦ ?_) s
      (left_mem_Icc.mpr hst)
    rw [controlFlow_eq_sub_intervalIntegral hf hU hu ht x r ⟨hs.1.trans hr.1, hr.2⟩, hcongr r hr]

/-- Trajectory concatenation along a piecewise admissible control switching at `s ∈ [t₁, t₂]`. -/
theorem controlFlow_piecewise {f : ℝ → E → U₀ → E} {U : Set U₀} {t₁ s t₂ Lf : ℝ}
    {u₁ u₂ : ℝ → U₀} (ht₁s : t₁ ≤ s) (hst₂ : s ≤ t₂)
    (hf : IsControlFlowFieldOn f U t₁ t₂ Lf) (hU : IsCompact U)
    (hu₁ : IsAdmissibleControlOn U t₁ s u₁) (hu₂ : IsAdmissibleControlOn U s t₂ u₂) (x : E) :
    controlFlow f t₂ t₁ x (fun τ ↦ if τ ≤ s then u₁ τ else u₂ τ) =
      controlFlow f t₂ s (controlFlow f s t₁ x u₁) u₂ := by
  let u : ℝ → U₀ := fun τ ↦ if τ ≤ s then u₁ τ else u₂ τ
  have hu : IsAdmissibleControlOn U t₁ t₂ u := hu₁.piecewise ht₁s hst₂ hu₂
  rw [← controlFlow_comp hf hU hu (left_mem_Icc.mpr (ht₁s.trans hst₂)) ⟨ht₁s, hst₂⟩
    (right_mem_Icc.mpr (ht₁s.trans hst₂)) x]
  have hleft : controlFlow f s t₁ x u = controlFlow f s t₁ x u₁ := by
    refine controlFlow_congr_control (hf.mono le_rfl ht₁s hst₂) hU
      (hu.mono le_rfl hst₂) hu₁ (left_mem_Icc.mpr ht₁s) (right_mem_Icc.mpr ht₁s) x ?_
    rw [uIcc_of_le ht₁s]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    simp only [u, hτ.2, ↓reduceIte]
  rw [hleft]
  refine controlFlow_congr_control (hf.mono ht₁s hst₂ le_rfl) hU
    (hu.mono ht₁s le_rfl) hu₂ (left_mem_Icc.mpr hst₂) (right_mem_Icc.mpr hst₂) _ ?_
  rw [uIcc_of_le hst₂]
  have hne : ∀ᵐ τ : ℝ, τ ≠ s := by simp [ae_iff]
  change ∀ᵐ τ ∂volume.restrict (Icc s t₂), u τ = u₂ τ
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hne] with τ hτs hτ
  simp only [u, not_le.mpr (lt_of_le_of_ne hτ.1 hτs.symm), ↓reduceIte]

/-- **Time-reversal identity for controlled flows**: for `s ∈ [a, b]`, the forward flow of the
reversed field `-f (a + b - τ) y v` under `u (a + b - τ)` starting at `a` agrees with the backward
flow of `f` under `u` starting at `b`:
`φ_rev(s; a, x, u_rev) = φ(a + b - s; b, x, u)`. -/
theorem controlFlow_reverse {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ} {u : ℝ → U₀}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) (x : E) {s : ℝ} (hs : s ∈ Icc a b) :
    controlFlow (fun τ y v ↦ -f (a + b - τ) y v) s a x (fun τ ↦ u (a + b - τ)) =
      controlFlow f (a + b - s) b x u := by
  let z : ℝ → E := fun τ ↦ controlFlow f (a + b - τ) b x u
  have hmap : MapsTo (fun τ : ℝ ↦ a + b - τ) (Icc a b) (Icc a b) := fun τ hτ ↦
    ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
  have hz_cont : ContinuousOn z (Icc a b) :=
    (continuousOn_controlFlow hf hU hu (right_mem_Icc.mpr hf.le) x).comp
      (continuous_const.sub continuous_id).continuousOn hmap
  have hsol : ∀ r ∈ Icc a b, z r = x + ∫ τ in a..r,
      (-f (a + b - τ) (z τ) (u (a + b - τ))) := by
    intro r hr
    have hback := controlFlow_eq_sub_intervalIntegral hf hU hu (right_mem_Icc.mpr hf.le) x
      (a + b - r) (hmap hr)
    have hcomp : (∫ τ in a..r, -f (a + b - τ) (z τ) (u (a + b - τ))) =
        -∫ σ in (a + b - r)..b, f σ (controlFlow f σ b x u) (u σ) := by
      rw [intervalIntegral.integral_neg]; congr 1
      simpa only [z, sub_sub_cancel, add_sub_cancel_left] using
        intervalIntegral.integral_comp_sub_left
          (fun σ ↦ f σ (controlFlow f σ b x u) (u σ)) (a + b) (a := a) (b := r)
    change controlFlow f (a + b - r) b x u = _
    rw [hback, hcomp, sub_eq_add_neg]
  exact (eq_controlFlow_of_eq_add_intervalIntegral hf.reverse hU hu.reverse
    (left_mem_Icc.mpr hf.le) hz_cont hsol s hs).symm

/-- **Grönwall state-Lipschitz bound** for controlled flows on `[a, b]`:
`‖φ(s; t, x, u) - φ(s; t, y, u)‖ ≤ exp (Lf * |s - t|) * ‖x - y‖`. -/
theorem norm_controlFlow_sub_le {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ} {u : ℝ → U₀}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x y : E) :
    ‖controlFlow f s t x u - controlFlow f s t y u‖ ≤ Real.exp (Lf * |s - t|) * ‖x - y‖ := by
  let g : ℝ → E → E := fun τ z ↦ f τ z (u τ)
  rcases le_total t s with hts | hst
  · have hcar := caratheodory_subinterval hf hU hu ht.1 hts hs.2
    have hx_cont :=
      (continuousOn_controlFlow_forward hf hU hu ht x).mono (Icc_subset_Icc_right hs.2)
    have hy_cont :=
      (continuousOn_controlFlow_forward hf hU hu ht y).mono (Icc_subset_Icc_right hs.2)
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₁ := g) (f₂ := g)
      hcar hx_cont hy_cont (hcar.integrableOn_comp hy_cont)
      (fun r hr ↦ by
        rw [controlFlow_self]
        exact controlFlow_eq_add_intervalIntegral hf hU hu ht x r ⟨hr.1, hr.2.trans hs.2⟩)
      (fun r hr ↦ by
        rw [controlFlow_self]
        exact controlFlow_eq_add_intervalIntegral hf hU hu ht y r ⟨hr.1, hr.2.trans hs.2⟩)
      s (right_mem_Icc.mpr hts)
    simp only [g, controlFlow_self, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t) Lf] at hgr
    rw [← abs_of_nonneg (sub_nonneg.mpr hts)] at hgr
    simpa only [mul_comm] using hgr
  · have hcar := caratheodory_subinterval hf hU hu hs.1 hst ht.2
    have hx_cont :=
      (continuousOn_controlFlow_backward hf hU hu ht x).mono (Icc_subset_Icc_left hs.1)
    have hy_cont :=
      (continuousOn_controlFlow_backward hf hU hu ht y).mono (Icc_subset_Icc_left hs.1)
    have hgr := ODE.norm_sub_le_of_eq_sub_intervalIntegral (f₁ := g) (f₂ := g)
      hcar hx_cont hy_cont (hcar.integrableOn_comp hy_cont)
      (fun r hr ↦ by
        rw [controlFlow_self]
        exact controlFlow_eq_sub_intervalIntegral hf hU hu ht x r ⟨hs.1.trans hr.1, hr.2⟩)
      (fun r hr ↦ by
        rw [controlFlow_self]
        exact controlFlow_eq_sub_intervalIntegral hf hU hu ht y r ⟨hs.1.trans hr.1, hr.2⟩)
      s (left_mem_Icc.mpr hst)
    simp only [g, controlFlow_self, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) Lf] at hgr
    rw [← abs_of_nonneg (sub_nonneg.mpr hst), abs_sub_comm] at hgr
    simpa only [mul_comm] using hgr

/-- **Grönwall displacement bound** from the initial state on `[a, b]`: if `‖f τ 0 v‖ ≤ M₀` on
`[a, b] × U`, then `‖φ(s; t, x, u) - x‖ ≤ (M₀ + Lf * ‖x‖) * |s - t| * exp (Lf * |s - t|)`. -/
theorem norm_controlFlow_sub_initial_le {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf M₀ : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u)
    (hM₀_nn : 0 ≤ M₀) (hM₀ : ∀ τ ∈ Icc a b, ∀ v ∈ U, ‖f τ 0 v‖ ≤ M₀)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    ‖controlFlow f s t x u - x‖ ≤ (M₀ + Lf * ‖x‖) * |s - t| * Real.exp (Lf * |s - t|) := by
  have hfx : ∀ τ ∈ Icc a b, ‖f τ x (u τ)‖ ≤ M₀ + Lf * ‖x‖ := fun τ hτ ↦
    hf.norm_le_add_mul hM₀ hτ (hu.mem_of_mem_Icc hτ) x
  have hc_nn : 0 ≤ M₀ + Lf * ‖x‖ := add_nonneg hM₀_nn (mul_nonneg hf.lip_nonneg (norm_nonneg x))
  let g : ℝ → E → E := fun τ z ↦ f τ z (u τ)
  rcases le_total t s with hts | hst
  · have hcar := caratheodory_subinterval hf hU hu ht.1 hts hs.2
    have hx_cont :=
      (continuousOn_controlFlow_forward hf hU hu ht x).mono (Icc_subset_Icc_right hs.2)
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₁ := g) (f₂ := fun _ _ ↦ (0 : E))
      (x₂ := fun _ ↦ x) hcar hx_cont continuousOn_const integrableOn_zero
      (fun r hr ↦ by
        rw [controlFlow_self]
        exact controlFlow_eq_add_intervalIntegral hf hU hu ht x r ⟨hr.1, hr.2.trans hs.2⟩)
      (fun _ _ ↦ by simp) s (right_mem_Icc.mpr hts)
    simp only [g, controlFlow_self, sub_self, norm_zero, sub_zero, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t) Lf] at hgr
    have hint_le : (∫ τ in t..s, ‖f τ x (u τ)‖) ≤ (M₀ + Lf * ‖x‖) * (s - t) := by
      have hi : IntervalIntegrable (fun τ ↦ ‖f τ x (u τ)‖) volume t s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
          (hcar.integrableOn_comp continuousOn_const).norm
      calc (∫ τ in t..s, ‖f τ x (u τ)‖)
        _ ≤ ∫ _ in t..s, (M₀ + Lf * ‖x‖) := by
            refine intervalIntegral.integral_mono_on hts hi intervalIntegrable_const fun τ hτ ↦ ?_
            exact hfx τ ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
        _ = (M₀ + Lf * ‖x‖) * (s - t) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    calc ‖controlFlow f s t x u - x‖
      _ ≤ (∫ τ in t..s, ‖f τ x (u τ)‖) * Real.exp (Lf * (s - t)) := hgr
      _ ≤ (M₀ + Lf * ‖x‖) * (s - t) * Real.exp (Lf * (s - t)) := by
          gcongr
      _ = (M₀ + Lf * ‖x‖) * |s - t| * Real.exp (Lf * |s - t|) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hts)]
  · have hcar := caratheodory_subinterval hf hU hu hs.1 hst ht.2
    have hx_cont :=
      (continuousOn_controlFlow_backward hf hU hu ht x).mono (Icc_subset_Icc_left hs.1)
    have hgr := ODE.norm_sub_le_of_eq_sub_intervalIntegral (f₁ := g) (f₂ := fun _ _ ↦ (0 : E))
      (p₂ := fun _ ↦ x) hcar hx_cont continuousOn_const integrableOn_zero
      (fun r hr ↦ by
        rw [controlFlow_self]
        exact controlFlow_eq_sub_intervalIntegral hf hU hu ht x r ⟨hs.1.trans hr.1, hr.2⟩)
      (fun _ _ ↦ by simp) s (left_mem_Icc.mpr hst)
    simp only [g, controlFlow_self, sub_self, norm_zero, sub_zero, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) Lf] at hgr
    have hint_le : (∫ τ in s..t, ‖f τ x (u τ)‖) ≤ (M₀ + Lf * ‖x‖) * (t - s) := by
      have hi : IntervalIntegrable (fun τ ↦ ‖f τ x (u τ)‖) volume s t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
          (hcar.integrableOn_comp continuousOn_const).norm
      calc (∫ τ in s..t, ‖f τ x (u τ)‖)
        _ ≤ ∫ _ in s..t, (M₀ + Lf * ‖x‖) := by
            refine intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun τ hτ ↦ ?_
            exact hfx τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
        _ = (M₀ + Lf * ‖x‖) * (t - s) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    calc ‖controlFlow f s t x u - x‖
      _ ≤ (∫ τ in s..t, ‖f τ x (u τ)‖) * Real.exp (Lf * (t - s)) := hgr
      _ ≤ (M₀ + Lf * ‖x‖) * (t - s) * Real.exp (Lf * (t - s)) := by
          gcongr
      _ = (M₀ + Lf * ‖x‖) * |s - t| * Real.exp (Lf * |s - t|) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]

/-- Uniform spatial norm bound on `[a, b]`: if `‖f τ 0 v‖ ≤ M₀` on `[a, b] × U`, then
`‖φ(s; t, x, u)‖ ≤ ‖x‖ + (M₀ + Lf * ‖x‖) * (b - a) * exp (Lf * (b - a))`. -/
theorem norm_controlFlow_le {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf M₀ : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hu : IsAdmissibleControlOn U a b u)
    (hM₀_nn : 0 ≤ M₀) (hM₀ : ∀ τ ∈ Icc a b, ∀ v ∈ U, ‖f τ 0 v‖ ≤ M₀)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    ‖controlFlow f s t x u‖ ≤
      ‖x‖ + (M₀ + Lf * ‖x‖) * (b - a) * Real.exp (Lf * (b - a)) := by
  have hdisp := norm_controlFlow_sub_initial_le hf hU hu hM₀_nn hM₀ hs ht x
  have hst : |s - t| ≤ b - a := abs_sub_le_iff.mpr
    ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
  have hcoeff : 0 ≤ M₀ + Lf * ‖x‖ := add_nonneg hM₀_nn (mul_nonneg hf.lip_nonneg (norm_nonneg x))
  have h_mul : (M₀ + Lf * ‖x‖) * |s - t| ≤ (M₀ + Lf * ‖x‖) * (b - a) :=
    mul_le_mul_of_nonneg_left hst hcoeff
  have h_exp : Real.exp (Lf * |s - t|) ≤ Real.exp (Lf * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hf.lip_nonneg)
  have hprod : (M₀ + Lf * ‖x‖) * |s - t| * Real.exp (Lf * |s - t|) ≤
      (M₀ + Lf * ‖x‖) * (b - a) * Real.exp (Lf * (b - a)) :=
    mul_le_mul h_mul h_exp (Real.exp_pos _).le (mul_nonneg hcoeff (by linarith [hf.le]))
  calc ‖controlFlow f s t x u‖
    _ = ‖(controlFlow f s t x u - x) + x‖ := by abel_nf
    _ ≤ ‖controlFlow f s t x u - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ (M₀ + Lf * ‖x‖) * |s - t| * Real.exp (Lf * |s - t|) + ‖x‖ := by linarith
    _ ≤ (M₀ + Lf * ‖x‖) * (b - a) * Real.exp (Lf * (b - a)) + ‖x‖ := by linarith
    _ = ‖x‖ + (M₀ + Lf * ‖x‖) * (b - a) * Real.exp (Lf * (b - a)) := by ring

/-- Right-hand derivative at `t ∈ [a, b)` along a constant control `u₀ ∈ U`:
`HasDerivWithinAt (fun s ↦ controlFlow f s t x (fun _ ↦ u₀)) (f t x u₀) (Ici t) t`. -/
theorem hasDerivWithinAt_controlFlow_right_const {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a b Lf t : ℝ} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (ht : t ∈ Ico a b) (x : E) {u₀ : U₀} (hu₀ : u₀ ∈ U) :
    HasDerivWithinAt (fun s ↦ controlFlow f s t x (fun _ ↦ u₀)) (f t x u₀) (Ici t) t := by
  let u : ℝ → U₀ := fun _ ↦ u₀
  have hu : IsAdmissibleControlOn U a b u := isAdmissibleControlOn_const a b hu₀
  have htb : t ≤ b := ht.2.le
  have ht_Icc : t ∈ Icc a b := ⟨ht.1, htb⟩
  let g : ℝ → E := fun τ ↦ f τ (controlFlow f τ t x u) u₀
  have hg_cont : ContinuousOn g (Icc t b) := by
    have hmap : MapsTo (fun τ : ℝ ↦ ((τ, controlFlow f τ t x u), u₀)) (Icc t b)
        ((Icc a b ×ˢ Set.univ) ×ˢ U) := fun τ hτ ↦
      ⟨⟨⟨ht.1.trans hτ.1, hτ.2⟩, mem_univ _⟩, hu₀⟩
    have hflow_cont := continuousOn_controlFlow_forward hf hU hu ht_Icc x
    exact hf.continuousOn.comp
      ((continuousOn_id.prodMk hflow_cont).prodMk continuousOn_const) hmap
  have hgt : g t = f t x u₀ := by simp [g]
  rw [← hgt, hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hg_cont t (left_mem_Icc.mpr htb)) c hc
  filter_upwards [Ico_mem_nhdsGE (lt_min ht.2 (by linarith : t < t + δ))] with s hs
  have hs_Icc : s ∈ Icc t b := ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩
  rw [controlFlow_self]
  rcases hs.1.eq_or_lt with rfl | hts
  · simp
  · have heq : controlFlow f s t x u - x - (s - t) • g t = ∫ τ in t..s, (g τ - g t) := by
      rw [controlFlow_eq_add_intervalIntegral hf hU hu ht_Icc x s hs_Icc, add_sub_cancel_left]
      have hgi : IntervalIntegrable g volume t s :=
        (hg_cont.mono (Icc_subset_Icc_right hs_Icc.2)).intervalIntegrable_of_Icc hts.le
      rw [intervalIntegral.integral_sub hgi intervalIntegrable_const,
        intervalIntegral.integral_const]
    rw [heq, Real.norm_of_nonneg (sub_nonneg.mpr hts.le)]
    calc ‖∫ τ in t..s, (g τ - g t)‖
      _ ≤ c * |s - t| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
          rw [uIoc_of_le hts.le] at hτ
          have hτ_Icc : τ ∈ Icc t b := ⟨hτ.1.le, hτ.2.trans hs_Icc.2⟩
          have hτ_dist : dist τ t < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
            have h1 := hs.2.trans_le (min_le_right _ _)
            linarith [hτ.2]
          rw [← dist_eq_norm]
          exact (hδ hτ_Icc hτ_dist).le
      _ = c * (s - t) := by rw [abs_of_nonneg (sub_nonneg.mpr hts.le)]

end FlowProperties

end ControlFlow

/-! ### 3. Backward and Forward Reachable Sets and Time Reversal -/

section ReachableSets

variable {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace U₀]

/-- **Backward reachable set** at time `t` with horizon `T` and target set `X`: all states `x : E`
from which some admissible control `u` on `[t, T]` steers the controlled flow to `X` at time `T`.
-/
def backwardReachableSet (f : ℝ → E → U₀ → E) (U : Set U₀) (t T : ℝ) (X : Set E) : Set E :=
  {x : E | ∃ u : ℝ → U₀, IsAdmissibleControlOn U t T u ∧ controlFlow f T t x u ∈ X}

/-- Definitional unfolding of `Dynamics.backwardReachableSet`. -/
theorem backwardReachableSet_def (f : ℝ → E → U₀ → E) (U : Set U₀) (t T : ℝ) (X : Set E) :
    backwardReachableSet f U t T X =
      {x : E | ∃ u : ℝ → U₀, IsAdmissibleControlOn U t T u ∧ controlFlow f T t x u ∈ X} := by
  rfl

/-- Membership characterization of `Dynamics.backwardReachableSet`. -/
@[simp, grind =]
theorem mem_backwardReachableSet_iff {f : ℝ → E → U₀ → E} {U : Set U₀} {t T : ℝ} {X : Set E}
    {x : E} :
    x ∈ backwardReachableSet f U t T X ↔
      ∃ u : ℝ → U₀, IsAdmissibleControlOn U t T u ∧ controlFlow f T t x u ∈ X := by
  rfl

/-- At terminal time `t = T`, `backwardReachableSet f U T T X = X` when `U` is nonempty. -/
@[simp]
theorem backwardReachableSet_self (f : ℝ → E → U₀ → E) {U : Set U₀} (hU : U.Nonempty) (T : ℝ)
    (X : Set E) : backwardReachableSet f U T T X = X := by
  ext x
  rw [mem_backwardReachableSet_iff]
  obtain ⟨u₀, hu₀⟩ := hU
  exact ⟨fun ⟨_, _, hx⟩ ↦ by simpa using hx, fun hx ↦
    ⟨fun _ ↦ u₀, isAdmissibleControlOn_const T T hu₀, by simpa using hx⟩⟩

/-- Target-set monotonicity of `Dynamics.backwardReachableSet`. -/
theorem backwardReachableSet_mono (f : ℝ → E → U₀ → E) (U : Set U₀) (t T : ℝ) {X Y : Set E}
    (hXY : X ⊆ Y) : backwardReachableSet f U t T X ⊆ backwardReachableSet f U t T Y :=
  fun _ ⟨u, hu, hx⟩ ↦ ⟨u, hu, hXY hx⟩

/-- Recursive feasibility of backward reachable sets along `t₁ ≤ t₂ ≤ T`. -/
theorem backwardReachableSet_step [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t₁ t₂ T Lf : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) (hf : IsControlFlowFieldOn f U t₁ T Lf)
    (hU : IsCompact U) (X : Set E) :
    backwardReachableSet f U t₁ T X =
      {x : E | ∃ u : ℝ → U₀, IsAdmissibleControlOn U t₁ t₂ u ∧
        controlFlow f t₂ t₁ x u ∈ backwardReachableSet f U t₂ T X} := by
  ext x
  rw [mem_backwardReachableSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, hx⟩
    refine ⟨u, hu.mono le_rfl ht₂T, u, hu.mono ht₁₂ le_rfl, ?_⟩
    rwa [controlFlow_comp hf hU hu (left_mem_Icc.mpr (ht₁₂.trans ht₂T)) ⟨ht₁₂, ht₂T⟩
      (right_mem_Icc.mpr (ht₁₂.trans ht₂T)) x]
  · rintro ⟨u₁, hu₁, u₂, hu₂, hx⟩
    refine ⟨fun τ ↦ if τ ≤ t₂ then u₁ τ else u₂ τ, hu₁.piecewise ht₁₂ ht₂T hu₂, ?_⟩
    rwa [controlFlow_piecewise ht₁₂ ht₂T hf hU hu₁ hu₂ x]

/-- **Forward reachable set** at time `t` with horizon `T` and initial set `X`: all states `y : E`
reachable at time `T` from some `x ∈ X` at time `t` under an admissible control on `[t, T]`. -/
def forwardReachableSet (f : ℝ → E → U₀ → E) (U : Set U₀) (t T : ℝ) (X : Set E) : Set E :=
  {y : E | ∃ x ∈ X, ∃ u : ℝ → U₀, IsAdmissibleControlOn U t T u ∧ controlFlow f T t x u = y}

/-- Definitional unfolding of `Dynamics.forwardReachableSet`. -/
theorem forwardReachableSet_def (f : ℝ → E → U₀ → E) (U : Set U₀) (t T : ℝ) (X : Set E) :
    forwardReachableSet f U t T X =
      {y : E | ∃ x ∈ X, ∃ u : ℝ → U₀, IsAdmissibleControlOn U t T u ∧ controlFlow f T t x u = y} :=
  by rfl

/-- Membership characterization of `Dynamics.forwardReachableSet`. -/
@[simp, grind =]
theorem mem_forwardReachableSet_iff {f : ℝ → E → U₀ → E} {U : Set U₀} {t T : ℝ} {X : Set E}
    {y : E} :
    y ∈ forwardReachableSet f U t T X ↔
      ∃ x ∈ X, ∃ u : ℝ → U₀, IsAdmissibleControlOn U t T u ∧ controlFlow f T t x u = y := by
  rfl

/-- At terminal time `t = T`, `forwardReachableSet f U T T X = X` when `U` is nonempty. -/
@[simp]
theorem forwardReachableSet_self (f : ℝ → E → U₀ → E) {U : Set U₀} (hU : U.Nonempty) (T : ℝ)
    (X : Set E) : forwardReachableSet f U T T X = X := by
  ext y
  rw [mem_forwardReachableSet_iff]
  obtain ⟨u₀, hu₀⟩ := hU
  exact ⟨fun ⟨x, hx, _, _, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦
    ⟨y, hy, fun _ ↦ u₀, isAdmissibleControlOn_const T T hu₀, by simp⟩⟩

/-- Initial-set monotonicity of `Dynamics.forwardReachableSet`. -/
theorem forwardReachableSet_mono (f : ℝ → E → U₀ → E) (U : Set U₀) (t T : ℝ) {X Y : Set E}
    (hXY : X ⊆ Y) : forwardReachableSet f U t T X ⊆ forwardReachableSet f U t T Y :=
  fun _ ⟨x, hx, u, hu, hy⟩ ↦ ⟨x, hXY hx, u, hu, hy⟩

/-- **Time-reversal duality between forward and backward reachable sets**: for `t ≤ T`, the
forward reachable set `forwardReachableSet f U t T X` equals the backward reachable set of the
reversed system `fun s y u ↦ -f (t + T - s) y u` on `[t, T]`. -/
theorem forwardReachableSet_eq_backwardReachableSet_reverse
    [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU : IsCompact U) (X : Set E) :
    forwardReachableSet f U t T X =
      backwardReachableSet (fun s y u ↦ -f (t + T - s) y u) U t T X := by
  ext y
  rw [mem_forwardReachableSet_iff, mem_backwardReachableSet_iff]
  have ht_mem : t ∈ Icc t T := left_mem_Icc.mpr hf.le
  have hT_mem : T ∈ Icc t T := right_mem_Icc.mpr hf.le
  constructor
  · rintro ⟨x, hx, u, hu, hy⟩
    refine ⟨fun τ ↦ u (t + T - τ), hu.reverse, ?_⟩
    have hrev := controlFlow_reverse hf hU hu y hT_mem
    simp only [add_sub_cancel_right] at hrev
    have hcancel : controlFlow f t T y u = x := by
      rw [← hy]
      exact controlFlow_cancel_right hf hU hu ht_mem hT_mem x
    rw [hrev, hcancel]
    exact hx
  · rintro ⟨w, hw, hx⟩
    let u : ℝ → U₀ := fun τ ↦ w (t + T - τ)
    have hu : IsAdmissibleControlOn U t T u := hw.reverse
    have hw_eq : (fun τ ↦ u (t + T - τ)) = w := by ext τ; simp [u]
    have hrev := controlFlow_reverse hf hU hu y hT_mem
    simp only [hw_eq, add_sub_cancel_right] at hrev
    let x : E := controlFlow f t T y u
    refine ⟨x, ?_, u, hu, ?_⟩
    · dsimp only [x]; rw [← hrev]; exact hx
    · exact controlFlow_cancel_right hf hU hu hT_mem ht_mem y

/-! ### 4. Concrete Regularity Witnesses -/

/-- The scalar linear controlled integrator `f s x u = x + u` satisfies `IsControlFlowFieldOn` on
`[0, 1]` with `U = [-1, 1]` and state Lipschitz constant `Lf = 1`. -/
theorem isControlFlowFieldOn_affine_integrator :
    IsControlFlowFieldOn (fun (_ : ℝ) (x u : ℝ) ↦ x + u) (Icc (-1 : ℝ) 1) 0 1 1 := by
  refine ⟨zero_le_one, zero_le_one, ?_, ?_⟩
  · exact ((continuous_snd.comp continuous_fst).add continuous_snd).continuousOn
  · intro _ _ _ _ x y
    simpa only [add_sub_add_right_eq_sub, one_mul] using le_rfl

/-- Concrete non-vacuity witness for reachable sets of the scalar integrator `ẋ = x + u`. -/
theorem backwardReachableSet_affine_integrator_witness :
    (0 : ℝ) ∈ backwardReachableSet (fun (_ : ℝ) (x u : ℝ) ↦ x + u) (Icc (-1 : ℝ) 1) 0 1 {0} ∧
    (0 : ℝ) ∈ forwardReachableSet (fun (_ : ℝ) (x u : ℝ) ↦ x + u) (Icc (-1 : ℝ) 1) 0 1 {0} := by
  have hu0 : IsAdmissibleControlOn (Icc (-1 : ℝ) 1) 0 1 (fun _ ↦ (0 : ℝ)) :=
    isAdmissibleControlOn_const 0 1 ⟨by norm_num, by norm_num⟩
  have hflow : controlFlow (fun (_ : ℝ) (x u : ℝ) ↦ x + u) 1 0 (0 : ℝ) (fun _ ↦ 0) = 0 := by
    refine (eq_controlFlow_of_eq_add_intervalIntegral isControlFlowFieldOn_affine_integrator
      isCompact_Icc hu0 (left_mem_Icc.mpr zero_le_one) (y := fun _ ↦ (0 : ℝ))
      continuousOn_const (fun s _ ↦ by simp) 1 (right_mem_Icc.mpr zero_le_one)).symm
  exact ⟨⟨fun _ ↦ 0, hu0, by simp [hflow]⟩, ⟨0, mem_singleton 0, fun _ ↦ 0, hu0, hflow⟩⟩

/-- Sharpness witness: the superlinear drift `f s x u = x ^ 2` fails `IsControlFlowFieldOn` for
every candidate global state Lipschitz constant `Lf`. -/
theorem not_isControlFlowFieldOn_quadratic_drift (Lf : ℝ) :
    ¬ IsControlFlowFieldOn (fun (_ : ℝ) (x _ : ℝ) ↦ x ^ 2) ({0} : Set ℝ) 0 1 Lf := by
  intro hf
  have h := hf.lipschitz_state (left_mem_Icc.mpr zero_le_one) (mem_singleton 0) (|Lf| + 1) 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.norm_eq_abs, abs_sq] at h
  rw [abs_of_pos (by positivity : (0 : ℝ) < |Lf| + 1)] at h
  nlinarith [abs_nonneg Lf, le_abs_self Lf]

end ReachableSets

end Dynamics

