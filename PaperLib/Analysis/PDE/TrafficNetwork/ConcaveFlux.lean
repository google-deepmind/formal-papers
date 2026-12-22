/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bell-Shaped Strictly Concave Traffic Fluxes

This module defines bell-shaped strictly concave scalar traffic fluxes on `[0, ρmax]`, constructs
their unique critical sonic density `fluxMaximizer`, free-flow and congested branch inverses
`freeFlowInv` and `congestedInv`, the unique symmetrizing involution `symmetrizer`, wave-admissible
demand and supply capacities `incomingFluxCap` and `outgoingFluxCap`, boundary state maps, and the
canonical quadratic `greenshieldsFlux`. All results are proved in Lean under standard Lean axioms.

## Main declarations

- `TrafficNetwork.IsConcaveTrafficFlux`
- `TrafficNetwork.fluxMaximizer`,
  `TrafficNetwork.existsUnique_maximizer_of_isConcaveTrafficFlux`
- `TrafficNetwork.freeFlowInv`, `TrafficNetwork.congestedInv`,
  `TrafficNetwork.symmetrizer`,
  `TrafficNetwork.existsUnique_symmetrizer_of_isConcaveTrafficFlux`
- `TrafficNetwork.incomingFluxCap`, `TrafficNetwork.outgoingFluxCap`,
  `TrafficNetwork.incomingRiemannState`,
  `TrafficNetwork.outgoingRiemannState`
- `TrafficNetwork.greenshieldsFlux`,
  `TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux`,
  `TrafficNetwork.fluxMaximizer_greenshieldsFlux`,
  `TrafficNetwork.symmetrizer_greenshieldsFlux`

## References

* Annie Lu, Hong Kiat Tan, Alexander Xue, Alice Koniges, Andrea L. Bertozzi, *Macroscopic
  Traffic Flow Network Modeling For Wildfire Evacuation: A Game-Theoretic Junction Optimization
  Approach with Application to Lahaina Fire*, arXiv:2603.29055 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TrafficNetwork

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

/-- A scalar traffic flux `f : ℝ → ℝ` on `[0, ρmax]` is bell-shaped and strictly concave if
`0 < ρmax`, `f` is Lipschitz on `[0, ρmax]`, strictly concave on `[0, ρmax]`, and vanishes at the
endpoints `0` and `ρmax`. -/
def IsConcaveTrafficFlux (ρmax : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < ρmax ∧
    (∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 ρmax)) ∧
    StrictConcaveOn ℝ (Icc 0 ρmax) f ∧
    f 0 = 0 ∧ f ρmax = 0

/-- Definitional characterization of `IsConcaveTrafficFlux`. -/
@[grind =]
theorem isConcaveTrafficFlux_iff {ρmax : ℝ} {f : ℝ → ℝ} :
    IsConcaveTrafficFlux ρmax f ↔
      0 < ρmax ∧
        (∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 ρmax)) ∧
        StrictConcaveOn ℝ (Icc 0 ρmax) f ∧
        f 0 = 0 ∧ f ρmax = 0 :=
  Iff.rfl

namespace IsConcaveTrafficFlux

variable {ρmax : ℝ} {f : ℝ → ℝ}

/-- The maximum density `ρmax` is strictly positive. -/
theorem pos (hf : IsConcaveTrafficFlux ρmax f) : 0 < ρmax := hf.1

/-- The flux `f` is Lipschitz on `[0, ρmax]`. -/
theorem lipschitzOnWith (hf : IsConcaveTrafficFlux ρmax f) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 ρmax) := hf.2.1

/-- The flux `f` is continuous on `[0, ρmax]`. -/
theorem continuousOn (hf : IsConcaveTrafficFlux ρmax f) : ContinuousOn f (Icc 0 ρmax) :=
  hf.lipschitzOnWith.elim fun _ hK ↦ hK.continuousOn

/-- The flux `f` is strictly concave on `[0, ρmax]`. -/
theorem strictConcaveOn (hf : IsConcaveTrafficFlux ρmax f) : StrictConcaveOn ℝ (Icc 0 ρmax) f :=
  hf.2.2.1

/-- The flux vanishes at zero density: `f 0 = 0`. -/
theorem map_zero (hf : IsConcaveTrafficFlux ρmax f) : f 0 = 0 := hf.2.2.2.1

/-- The flux vanishes at jam density: `f ρmax = 0`. -/
theorem map_max (hf : IsConcaveTrafficFlux ρmax f) : f ρmax = 0 := hf.2.2.2.2

/-- A bell-shaped strictly concave traffic flux is strictly positive on `(0, ρmax)`. -/
theorem pos_of_mem_Ioo (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρmax) :
    0 < f ρ := by
  have hρmax := hf.pos
  set b : ℝ := ρ / ρmax
  set a : ℝ := 1 - b
  have hcomb : a • (0 : ℝ) + b • ρmax = ρ := by
    simp only [smul_eq_mul, mul_zero, zero_add, b]
    exact div_mul_cancel₀ ρ hρmax.ne'
  have hlt := hf.strictConcaveOn.2 ⟨le_rfl, hρmax.le⟩ ⟨hρmax.le, le_rfl⟩ hρmax.ne
    (sub_pos.mpr ((div_lt_one hρmax).mpr hρ.2)) (div_pos hρ.1 hρmax) (sub_add_cancel 1 b)
  rw [hcomb, hf.map_zero, hf.map_max] at hlt
  simpa using hlt

/-- A bell-shaped strictly concave traffic flux is nonnegative on `[0, ρmax]`. -/
theorem nonneg_of_mem_Icc (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    0 ≤ f ρ := by
  rcases hρ.1.eq_or_lt with rfl | h0
  · rw [hf.map_zero]
  · rcases hρ.2.eq_or_lt with rfl | h1
    · rw [hf.map_max]
    · exact (hf.pos_of_mem_Ioo ⟨h0, h1⟩).le

end IsConcaveTrafficFlux

/-- Existence and uniqueness of the maximizer of a bell-shaped strictly concave traffic flux on
`[0, ρmax]`. -/
theorem existsUnique_maximizer_of_isConcaveTrafficFlux {ρmax : ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveTrafficFlux ρmax f) :
    ∃! σ, σ ∈ Icc 0 ρmax ∧ IsMaxOn f (Icc 0 ρmax) σ := by
  obtain ⟨σ, hσ_mem, hσ_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hf.pos.le⟩ hf.continuousOn
  refine ⟨σ, ⟨hσ_mem, hσ_max⟩, ?_⟩
  rintro τ ⟨hτ_mem, hτ_max⟩
  by_contra hne_στ
  have hmid : (1 / 2 : ℝ) • τ + (1 / 2 : ℝ) • σ ∈ Icc 0 ρmax := by
    simp only [smul_eq_mul]
    constructor <;> linarith [hτ_mem.1, hτ_mem.2, hσ_mem.1, hσ_mem.2]
  have hlt := hf.strictConcaveOn.2 hτ_mem hσ_mem hne_στ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : f τ = f σ := le_antisymm (hσ_max hτ_mem) (hτ_max hσ_mem)
  have hle : f ((1 / 2 : ℝ) • τ + (1 / 2 : ℝ) • σ) ≤ f σ := hσ_max hmid
  simp only [smul_eq_mul, heq] at hlt hle
  linarith

/-- The critical (sonic) density `σ` maximizing `f` on `[0, ρmax]`. -/
def fluxMaximizer (f : ℝ → ℝ) (ρmax : ℝ) : ℝ :=
  Classical.epsilon fun σ ↦ σ ∈ Icc 0 ρmax ∧ IsMaxOn f (Icc 0 ρmax) σ

/-- Definitional unfolding of `fluxMaximizer`. -/
theorem fluxMaximizer_def (f : ℝ → ℝ) (ρmax : ℝ) :
    fluxMaximizer f ρmax =
      Classical.epsilon fun σ ↦ σ ∈ Icc 0 ρmax ∧ IsMaxOn f (Icc 0 ρmax) σ :=
  rfl

namespace IsConcaveTrafficFlux

variable {ρmax : ℝ} {f : ℝ → ℝ}

/-- Specification of `fluxMaximizer f ρmax`. -/
theorem fluxMaximizer_spec (hf : IsConcaveTrafficFlux ρmax f) :
    fluxMaximizer f ρmax ∈ Icc 0 ρmax ∧ IsMaxOn f (Icc 0 ρmax) (fluxMaximizer f ρmax) := by
  obtain ⟨σ, hσ, _⟩ := existsUnique_maximizer_of_isConcaveTrafficFlux hf
  exact Classical.epsilon_spec (p := fun s ↦ s ∈ Icc 0 ρmax ∧ IsMaxOn f (Icc 0 ρmax) s) ⟨σ, hσ⟩

/-- `fluxMaximizer f ρmax ∈ [0, ρmax]`. -/
theorem fluxMaximizer_mem_Icc (hf : IsConcaveTrafficFlux ρmax f) :
    fluxMaximizer f ρmax ∈ Icc 0 ρmax :=
  hf.fluxMaximizer_spec.1

/-- `IsMaxOn f (Icc 0 ρmax) (fluxMaximizer f ρmax)`. -/
theorem isMaxOn_fluxMaximizer (hf : IsConcaveTrafficFlux ρmax f) :
    IsMaxOn f (Icc 0 ρmax) (fluxMaximizer f ρmax) :=
  hf.fluxMaximizer_spec.2

/-- Upper bound `f ρ ≤ f (fluxMaximizer f ρmax)` for `ρ ∈ [0, ρmax]`. -/
theorem le_fluxMaximizer (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    f ρ ≤ f (fluxMaximizer f ρmax) :=
  hf.isMaxOn_fluxMaximizer hρ

/-- Uniqueness of the maximizer on `[0, ρmax]`. -/
theorem eq_fluxMaximizer_of_isMaxOn (hf : IsConcaveTrafficFlux ρmax f) {σ : ℝ}
    (hσ : σ ∈ Icc 0 ρmax) (hmax : IsMaxOn f (Icc 0 ρmax) σ) :
    σ = fluxMaximizer f ρmax := by
  obtain ⟨σ₀, _, huniq⟩ := existsUnique_maximizer_of_isConcaveTrafficFlux hf
  exact (huniq σ ⟨hσ, hmax⟩).trans (huniq _ hf.fluxMaximizer_spec).symm

/-- `0 < f (fluxMaximizer f ρmax)`. -/
theorem apply_fluxMaximizer_pos (hf : IsConcaveTrafficFlux ρmax f) :
    0 < f (fluxMaximizer f ρmax) := by
  have hhalf : ρmax / 2 ∈ Ioo 0 ρmax := ⟨half_pos hf.pos, half_lt_self hf.pos⟩
  exact (hf.pos_of_mem_Ioo hhalf).trans_le (hf.le_fluxMaximizer ⟨hhalf.1.le, hhalf.2.le⟩)

/-- `fluxMaximizer f ρmax ∈ (0, ρmax)`. -/
theorem fluxMaximizer_mem_Ioo (hf : IsConcaveTrafficFlux ρmax f) :
    fluxMaximizer f ρmax ∈ Ioo 0 ρmax := by
  have hmem := hf.fluxMaximizer_mem_Icc
  have hpos := hf.apply_fluxMaximizer_pos
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, lt_of_le_of_ne hmem.2 fun h1 ↦ ?_⟩
  · rw [← h0, hf.map_zero] at hpos; exact lt_irrefl 0 hpos
  · rw [h1, hf.map_max] at hpos; exact lt_irrefl 0 hpos

/-- Strict inequality `f ρ < f (fluxMaximizer f ρmax)` for `ρ ≠ fluxMaximizer f ρmax`. -/
theorem lt_fluxMaximizer_of_ne (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 ρmax) (hne : ρ ≠ fluxMaximizer f ρmax) :
    f ρ < f (fluxMaximizer f ρmax) := by
  refine lt_of_le_of_ne (hf.le_fluxMaximizer hρ) fun heq ↦ hne ?_
  exact hf.eq_fluxMaximizer_of_isMaxOn hρ fun x hx ↦ heq ▸ hf.le_fluxMaximizer hx

/-- Strict monotonicity of `f` on `[0, fluxMaximizer f ρmax]`. -/
theorem strictMonoOn_left (hf : IsConcaveTrafficFlux ρmax f) :
    StrictMonoOn f (Icc 0 (fluxMaximizer f ρmax)) := by
  set σ := fluxMaximizer f ρmax
  have hσ_mem := hf.fluxMaximizer_mem_Icc
  intro x hx y hy hxy
  have hx_mem : x ∈ Icc 0 ρmax := ⟨hx.1, hx.2.trans hσ_mem.2⟩
  rcases hy.2.eq_or_lt with rfl | hy_lt
  · exact hf.lt_fluxMaximizer_of_ne hx_mem hxy.ne
  · have hσx : 0 < σ - x := sub_pos.mpr (hxy.trans hy_lt)
    set a : ℝ := (σ - y) / (σ - x)
    set b : ℝ := (y - x) / (σ - x)
    have ha : 0 < a := div_pos (sub_pos.mpr hy_lt) hσx
    have hb : 0 < b := div_pos (sub_pos.mpr hxy) hσx
    have hab : a + b = 1 := by
      dsimp only [a, b]; rw [← add_div, show σ - y + (y - x) = σ - x by ring, div_self hσx.ne']
    have hcomb : a • x + b • σ = y := by
      simp only [smul_eq_mul, a, b]; field_simp [hσx.ne']; ring
    have hlt := hf.strictConcaveOn.2 hx_mem hσ_mem (hxy.trans hy_lt).ne ha hb hab
    rw [hcomb] at hlt
    have hle : f x ≤ f σ := hf.le_fluxMaximizer hx_mem
    have hle_y : a * f x + b * f x < f y := by
      have : a * f x + b * f x ≤ a * f x + b * f σ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hle hb.le) _
      exact lt_of_le_of_lt this (by simpa [smul_eq_mul] using hlt)
    have hax : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
    linarith

/-- Strict antitonicity of `f` on `[fluxMaximizer f ρmax, ρmax]`. -/
theorem strictAntiOn_right (hf : IsConcaveTrafficFlux ρmax f) :
    StrictAntiOn f (Icc (fluxMaximizer f ρmax) ρmax) := by
  set σ := fluxMaximizer f ρmax
  have hσ_mem := hf.fluxMaximizer_mem_Icc
  intro x hx y hy hxy
  have hy_mem : y ∈ Icc 0 ρmax := ⟨hσ_mem.1.trans hy.1, hy.2⟩
  rcases hx.1.eq_or_lt with rfl | hx_gt
  · exact hf.lt_fluxMaximizer_of_ne hy_mem hxy.ne'
  · have hyσ : 0 < y - σ := sub_pos.mpr (hx_gt.trans hxy)
    set a : ℝ := (y - x) / (y - σ)
    set b : ℝ := (x - σ) / (y - σ)
    have ha : 0 < a := div_pos (sub_pos.mpr hxy) hyσ
    have hb : 0 < b := div_pos (sub_pos.mpr hx_gt) hyσ
    have hab : a + b = 1 := by
      dsimp only [a, b]; rw [← add_div, show y - x + (x - σ) = y - σ by ring, div_self hyσ.ne']
    have hcomb : a • σ + b • y = x := by
      simp only [smul_eq_mul, a, b]; field_simp [hyσ.ne']; ring
    have hlt := hf.strictConcaveOn.2 hσ_mem hy_mem (hx_gt.trans hxy).ne ha hb hab
    rw [hcomb] at hlt
    have hle : f y ≤ f σ := hf.le_fluxMaximizer hy_mem
    have hle_x : a * f y + b * f y < f x := by
      have : a * f y + b * f y ≤ a * f σ + b * f y :=
        add_le_add_left (mul_le_mul_of_nonneg_left hle ha.le) _
      exact lt_of_le_of_lt this (by simpa [smul_eq_mul] using hlt)
    have hay : a * f y + b * f y = f y := by rw [← add_mul, hab, one_mul]
    linarith

end IsConcaveTrafficFlux

/-- Free-flow branch inverse `f_L⁻¹(γ) ∈ [0, σ]`. -/
def freeFlowInv (f : ℝ → ℝ) (ρmax γ : ℝ) : ℝ :=
  Classical.epsilon fun ρ ↦ ρ ∈ Icc 0 (fluxMaximizer f ρmax) ∧ f ρ = γ

/-- Congested branch inverse `f_R⁻¹(γ) ∈ [σ, ρmax]`. -/
def congestedInv (f : ℝ → ℝ) (ρmax γ : ℝ) : ℝ :=
  Classical.epsilon fun ρ ↦ ρ ∈ Icc (fluxMaximizer f ρmax) ρmax ∧ f ρ = γ

/-- Definitional unfolding of `freeFlowInv`. -/
theorem freeFlowInv_def (f : ℝ → ℝ) (ρmax γ : ℝ) :
    freeFlowInv f ρmax γ =
      Classical.epsilon fun ρ ↦ ρ ∈ Icc 0 (fluxMaximizer f ρmax) ∧ f ρ = γ :=
  rfl

/-- Definitional unfolding of `congestedInv`. -/
theorem congestedInv_def (f : ℝ → ℝ) (ρmax γ : ℝ) :
    congestedInv f ρmax γ =
      Classical.epsilon fun ρ ↦ ρ ∈ Icc (fluxMaximizer f ρmax) ρmax ∧ f ρ = γ :=
  rfl

namespace IsConcaveTrafficFlux

variable {ρmax : ℝ} {f : ℝ → ℝ}

/-- Surjectivity of `f` from `[0, σ]` onto `[0, f σ]`. -/
theorem exists_mem_left_eq (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    ∃ ρ ∈ Icc 0 (fluxMaximizer f ρmax), f ρ = γ := by
  have hσ := hf.fluxMaximizer_mem_Icc
  exact intermediate_value_Icc hσ.1
    (hf.continuousOn.mono fun x hx ↦ ⟨hx.1, hx.2.trans hσ.2⟩) (by rwa [hf.map_zero])

/-- Surjectivity of `f` from `[σ, ρmax]` onto `[0, f σ]`. -/
theorem exists_mem_right_eq (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    ∃ ρ ∈ Icc (fluxMaximizer f ρmax) ρmax, f ρ = γ := by
  have hσ := hf.fluxMaximizer_mem_Icc
  exact intermediate_value_Icc' hσ.2
    (hf.continuousOn.mono fun x hx ↦ ⟨hσ.1.trans hx.1, hx.2⟩) (by rwa [hf.map_max])

/-- Specification of `freeFlowInv` on `[0, f σ]`. -/
theorem freeFlowInv_spec (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    freeFlowInv f ρmax γ ∈ Icc 0 (fluxMaximizer f ρmax) ∧ f (freeFlowInv f ρmax γ) = γ :=
  Classical.epsilon_spec (hf.exists_mem_left_eq hγ)

/-- `freeFlowInv f ρmax γ ∈ [0, fluxMaximizer f ρmax]`. -/
theorem freeFlowInv_mem_Icc (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    freeFlowInv f ρmax γ ∈ Icc 0 (fluxMaximizer f ρmax) :=
  (hf.freeFlowInv_spec hγ).1

/-- `freeFlowInv f ρmax γ ∈ [0, ρmax]`. -/
theorem freeFlowInv_mem_full (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    freeFlowInv f ρmax γ ∈ Icc 0 ρmax :=
  ⟨(hf.freeFlowInv_mem_Icc hγ).1, (hf.freeFlowInv_mem_Icc hγ).2.trans hf.fluxMaximizer_mem_Icc.2⟩

/-- Right inverse property `f (freeFlowInv f ρmax γ) = γ`. -/
theorem apply_freeFlowInv (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    f (freeFlowInv f ρmax γ) = γ :=
  (hf.freeFlowInv_spec hγ).2

/-- Left inverse property `freeFlowInv f ρmax (f ρ) = ρ` on `[0, σ]`. -/
theorem freeFlowInv_apply (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (fluxMaximizer f ρmax)) :
    freeFlowInv f ρmax (f ρ) = ρ := by
  have hρ_full : ρ ∈ Icc 0 ρmax := ⟨hρ.1, hρ.2.trans hf.fluxMaximizer_mem_Icc.2⟩
  have hγ : f ρ ∈ Icc 0 (f (fluxMaximizer f ρmax)) :=
    ⟨hf.nonneg_of_mem_Icc hρ_full, hf.le_fluxMaximizer hρ_full⟩
  exact hf.strictMonoOn_left.injOn (hf.freeFlowInv_mem_Icc hγ) hρ (hf.apply_freeFlowInv hγ)

/-- `freeFlowInv f ρmax 0 = 0`. -/
theorem freeFlowInv_zero (hf : IsConcaveTrafficFlux ρmax f) : freeFlowInv f ρmax 0 = 0 := by
  simpa [hf.map_zero] using hf.freeFlowInv_apply ⟨le_rfl, hf.fluxMaximizer_mem_Icc.1⟩

/-- `freeFlowInv f ρmax (f σ) = σ`. -/
theorem freeFlowInv_max (hf : IsConcaveTrafficFlux ρmax f) :
    freeFlowInv f ρmax (f (fluxMaximizer f ρmax)) = fluxMaximizer f ρmax :=
  hf.freeFlowInv_apply ⟨hf.fluxMaximizer_mem_Icc.1, le_rfl⟩

/-- Specification of `congestedInv` on `[0, f σ]`. -/
theorem congestedInv_spec (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    congestedInv f ρmax γ ∈ Icc (fluxMaximizer f ρmax) ρmax ∧ f (congestedInv f ρmax γ) = γ :=
  Classical.epsilon_spec (hf.exists_mem_right_eq hγ)

/-- `congestedInv f ρmax γ ∈ [fluxMaximizer f ρmax, ρmax]`. -/
theorem congestedInv_mem_Icc (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    congestedInv f ρmax γ ∈ Icc (fluxMaximizer f ρmax) ρmax :=
  (hf.congestedInv_spec hγ).1

/-- `congestedInv f ρmax γ ∈ [0, ρmax]`. -/
theorem congestedInv_mem_full (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    congestedInv f ρmax γ ∈ Icc 0 ρmax :=
  ⟨hf.fluxMaximizer_mem_Icc.1.trans (hf.congestedInv_mem_Icc hγ).1,
    (hf.congestedInv_mem_Icc hγ).2⟩

/-- Right inverse property `f (congestedInv f ρmax γ) = γ`. -/
theorem apply_congestedInv (hf : IsConcaveTrafficFlux ρmax f) {γ : ℝ}
    (hγ : γ ∈ Icc 0 (f (fluxMaximizer f ρmax))) :
    f (congestedInv f ρmax γ) = γ :=
  (hf.congestedInv_spec hγ).2

/-- Left inverse property `congestedInv f ρmax (f ρ) = ρ` on `[σ, ρmax]`. -/
theorem congestedInv_apply (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ}
    (hρ : ρ ∈ Icc (fluxMaximizer f ρmax) ρmax) :
    congestedInv f ρmax (f ρ) = ρ := by
  have hρ_full : ρ ∈ Icc 0 ρmax := ⟨hf.fluxMaximizer_mem_Icc.1.trans hρ.1, hρ.2⟩
  have hγ : f ρ ∈ Icc 0 (f (fluxMaximizer f ρmax)) :=
    ⟨hf.nonneg_of_mem_Icc hρ_full, hf.le_fluxMaximizer hρ_full⟩
  exact hf.strictAntiOn_right.injOn (hf.congestedInv_mem_Icc hγ) hρ (hf.apply_congestedInv hγ)

/-- `congestedInv f ρmax 0 = ρmax`. -/
theorem congestedInv_zero (hf : IsConcaveTrafficFlux ρmax f) :
    congestedInv f ρmax 0 = ρmax := by
  simpa [hf.map_max] using hf.congestedInv_apply ⟨hf.fluxMaximizer_mem_Icc.2, le_rfl⟩

/-- `congestedInv f ρmax (f σ) = σ`. -/
theorem congestedInv_max (hf : IsConcaveTrafficFlux ρmax f) :
    congestedInv f ρmax (f (fluxMaximizer f ρmax)) = fluxMaximizer f ρmax :=
  hf.congestedInv_apply ⟨le_rfl, hf.fluxMaximizer_mem_Icc.2⟩

end IsConcaveTrafficFlux

/-- The symmetrizing involution `τ : [0, ρmax] → [0, ρmax]` associated with `f`. -/
def symmetrizer (f : ℝ → ℝ) (ρmax ρ : ℝ) : ℝ :=
  if ρ ≤ fluxMaximizer f ρmax then congestedInv f ρmax (f ρ)
  else freeFlowInv f ρmax (f ρ)

/-- Evaluation formula for `symmetrizer`. -/
@[simp, grind =]
theorem symmetrizer_apply (f : ℝ → ℝ) (ρmax ρ : ℝ) :
    symmetrizer f ρmax ρ =
      if ρ ≤ fluxMaximizer f ρmax then congestedInv f ρmax (f ρ)
      else freeFlowInv f ρmax (f ρ) :=
  rfl

namespace IsConcaveTrafficFlux

variable {ρmax : ℝ} {f : ℝ → ℝ}

/-- `symmetrizer f ρmax` maps `[0, ρmax]` into `[0, ρmax]`. -/
theorem symmetrizer_mem_Icc (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    symmetrizer f ρmax ρ ∈ Icc 0 ρmax := by
  have hγ : f ρ ∈ Icc 0 (f (fluxMaximizer f ρmax)) :=
    ⟨hf.nonneg_of_mem_Icc hρ, hf.le_fluxMaximizer hρ⟩
  rw [symmetrizer_apply]; split_ifs
  · exact hf.congestedInv_mem_full hγ
  · exact hf.freeFlowInv_mem_full hγ

/-- Flux invariance: `f (symmetrizer f ρmax ρ) = f ρ` on `[0, ρmax]`. -/
theorem apply_symmetrizer (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    f (symmetrizer f ρmax ρ) = f ρ := by
  have hγ : f ρ ∈ Icc 0 (f (fluxMaximizer f ρmax)) :=
    ⟨hf.nonneg_of_mem_Icc hρ, hf.le_fluxMaximizer hρ⟩
  rw [symmetrizer_apply]; split_ifs
  · exact hf.apply_congestedInv hγ
  · exact hf.apply_freeFlowInv hγ

/-- `symmetrizer f ρmax` fixes `fluxMaximizer f ρmax`. -/
theorem symmetrizer_fluxMaximizer (hf : IsConcaveTrafficFlux ρmax f) :
    symmetrizer f ρmax (fluxMaximizer f ρmax) = fluxMaximizer f ρmax := by
  rw [symmetrizer_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  exact hf.congestedInv_max

/-- Away from `σ`, `symmetrizer f ρmax ρ ≠ ρ`. -/
theorem symmetrizer_ne_self (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 ρmax) (hne : ρ ≠ fluxMaximizer f ρmax) :
    symmetrizer f ρmax ρ ≠ ρ := by
  have hγ : f ρ ∈ Icc 0 (f (fluxMaximizer f ρmax)) :=
    ⟨hf.nonneg_of_mem_Icc hρ, hf.le_fluxMaximizer hρ⟩
  rw [symmetrizer_apply]; split_ifs with hle
  · have hlt : ρ < fluxMaximizer f ρmax := lt_of_le_of_ne hle hne
    have hge : fluxMaximizer f ρmax ≤ congestedInv f ρmax (f ρ) := (hf.congestedInv_mem_Icc hγ).1
    linarith
  · have hgt : fluxMaximizer f ρmax < ρ := not_le.mp hle
    have hle' : freeFlowInv f ρmax (f ρ) ≤ fluxMaximizer f ρmax := (hf.freeFlowInv_mem_Icc hγ).2
    linarith

/-- Involution property `symmetrizer f ρmax (symmetrizer f ρmax ρ) = ρ` on `[0, ρmax]`. -/
theorem symmetrizer_symmetrizer (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 ρmax) :
    symmetrizer f ρmax (symmetrizer f ρmax ρ) = ρ := by
  set σ := fluxMaximizer f ρmax
  have hγ : f ρ ∈ Icc 0 (f σ) := ⟨hf.nonneg_of_mem_Icc hρ, hf.le_fluxMaximizer hρ⟩
  rcases lt_trichotomy ρ σ with hlt | rfl | hgt
  · have h1 : symmetrizer f ρmax ρ = congestedInv f ρmax (f ρ) := by
      rw [symmetrizer_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    have hne : congestedInv f ρmax (f ρ) ≠ σ := fun heq ↦
      (hf.lt_fluxMaximizer_of_ne hρ hlt.ne).ne (by rw [← hf.apply_congestedInv hγ, heq])
    have hgt' : σ < congestedInv f ρmax (f ρ) :=
      lt_of_le_of_ne (hf.congestedInv_mem_Icc hγ).1 hne.symm
    rw [h1, symmetrizer_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt'),
      hf.apply_congestedInv hγ]
    exact hf.freeFlowInv_apply ⟨hρ.1, hlt.le⟩
  · rw [hf.symmetrizer_fluxMaximizer, hf.symmetrizer_fluxMaximizer]
  · have h1 : symmetrizer f ρmax ρ = freeFlowInv f ρmax (f ρ) := by
      rw [symmetrizer_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    rw [h1, symmetrizer_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hf.freeFlowInv_mem_Icc hγ).2 h,
      hf.apply_freeFlowInv hγ]
    exact hf.congestedInv_apply ⟨hgt.le, hρ.2⟩

/-- `symmetrizer f ρmax 0 = ρmax`. -/
theorem symmetrizer_zero (hf : IsConcaveTrafficFlux ρmax f) :
    symmetrizer f ρmax 0 = ρmax := by
  rw [symmetrizer_apply, ite_eq_left_iff.mpr fun h ↦ absurd hf.fluxMaximizer_mem_Icc.1 h,
    hf.map_zero, hf.congestedInv_zero]

/-- `symmetrizer f ρmax ρmax = 0`. -/
theorem symmetrizer_max (hf : IsConcaveTrafficFlux ρmax f) :
    symmetrizer f ρmax ρmax = 0 := by
  rw [symmetrizer_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hf.fluxMaximizer_mem_Ioo.2),
    hf.map_max, hf.freeFlowInv_zero]

end IsConcaveTrafficFlux

/-- Existence and uniqueness of the symmetrizing involution on `[0, ρmax]`. -/
theorem existsUnique_symmetrizer_of_isConcaveTrafficFlux {ρmax : ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveTrafficFlux ρmax f) :
    (∀ ρ ∈ Icc 0 ρmax,
      symmetrizer f ρmax ρ ∈ Icc 0 ρmax ∧
        f (symmetrizer f ρmax ρ) = f ρ ∧
        (ρ ≠ fluxMaximizer f ρmax → symmetrizer f ρmax ρ ≠ ρ) ∧
        symmetrizer f ρmax (symmetrizer f ρmax ρ) = ρ) ∧
      ∀ τ : ℝ → ℝ,
        (∀ ρ ∈ Icc 0 ρmax,
          τ ρ ∈ Icc 0 ρmax ∧ f (τ ρ) = f ρ ∧ (ρ ≠ fluxMaximizer f ρmax → τ ρ ≠ ρ)) →
        EqOn τ (symmetrizer f ρmax) (Icc 0 ρmax) := by
  refine ⟨fun ρ hρ ↦ ⟨hf.symmetrizer_mem_Icc hρ, hf.apply_symmetrizer hρ,
    hf.symmetrizer_ne_self hρ, hf.symmetrizer_symmetrizer hρ⟩, fun τ hτ ρ hρ ↦ ?_⟩
  set σ := fluxMaximizer f ρmax
  obtain ⟨hτ_mem, hτ_eq, hτ_ne⟩ := hτ ρ hρ
  rcases lt_trichotomy ρ σ with hlt | rfl | hgt
  · rw [symmetrizer_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    have hge : σ ≤ τ ρ := by
      by_contra hlt'
      exact hτ_ne hlt.ne
        (hf.strictMonoOn_left.injOn ⟨hτ_mem.1, (not_le.mp hlt').le⟩ ⟨hρ.1, hlt.le⟩ hτ_eq)
    rw [← hτ_eq]; exact (hf.congestedInv_apply ⟨hge, hτ_mem.2⟩).symm
  · rw [hf.symmetrizer_fluxMaximizer]
    exact hf.eq_fluxMaximizer_of_isMaxOn hτ_mem fun x hx ↦ hτ_eq ▸ hf.le_fluxMaximizer hx
  · rw [symmetrizer_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    have hle : τ ρ ≤ σ := by
      by_contra hgt'
      exact hτ_ne hgt.ne'
        (hf.strictAntiOn_right.injOn ⟨(not_le.mp hgt').le, hτ_mem.2⟩ ⟨hgt.le, hρ.2⟩ hτ_eq)
    rw [← hτ_eq]; exact (hf.freeFlowInv_apply ⟨hτ_mem.1, hle⟩).symm

/-- Maximum wave-admissible flux (demand) on an incoming road with density `ρ`. -/
def incomingFluxCap (f : ℝ → ℝ) (ρmax ρ : ℝ) : ℝ :=
  if ρ ≤ fluxMaximizer f ρmax then f ρ else f (fluxMaximizer f ρmax)

/-- Maximum wave-admissible flux (supply) on an outgoing road with density `ρ`. -/
def outgoingFluxCap (f : ℝ → ℝ) (ρmax ρ : ℝ) : ℝ :=
  if ρ ≤ fluxMaximizer f ρmax then f (fluxMaximizer f ρmax) else f ρ

/-- Evaluation formula for `incomingFluxCap`. -/
@[simp, grind =]
theorem incomingFluxCap_apply (f : ℝ → ℝ) (ρmax ρ : ℝ) :
    incomingFluxCap f ρmax ρ =
      if ρ ≤ fluxMaximizer f ρmax then f ρ else f (fluxMaximizer f ρmax) := rfl

/-- Evaluation formula for `outgoingFluxCap`. -/
@[simp, grind =]
theorem outgoingFluxCap_apply (f : ℝ → ℝ) (ρmax ρ : ℝ) :
    outgoingFluxCap f ρmax ρ =
      if ρ ≤ fluxMaximizer f ρmax then f (fluxMaximizer f ρmax) else f ρ := rfl

/-- Wave-admissible boundary state on an incoming road with initial density `ρ₀` and flux `γ`. -/
def incomingRiemannState (f : ℝ → ℝ) (ρmax ρ₀ γ : ℝ) : ℝ :=
  if ρ₀ ≤ fluxMaximizer f ρmax ∧ γ = f ρ₀ then ρ₀ else congestedInv f ρmax γ

/-- Wave-admissible boundary state on an outgoing road with initial density `ρ₀` and flux `γ`. -/
def outgoingRiemannState (f : ℝ → ℝ) (ρmax ρ₀ γ : ℝ) : ℝ :=
  if fluxMaximizer f ρmax < ρ₀ ∧ γ = f ρ₀ then ρ₀ else freeFlowInv f ρmax γ

/-- Evaluation formula for `incomingRiemannState`. -/
@[simp, grind =]
theorem incomingRiemannState_apply (f : ℝ → ℝ) (ρmax ρ₀ γ : ℝ) :
    incomingRiemannState f ρmax ρ₀ γ =
      if ρ₀ ≤ fluxMaximizer f ρmax ∧ γ = f ρ₀ then ρ₀ else congestedInv f ρmax γ := rfl

/-- Evaluation formula for `outgoingRiemannState`. -/
@[simp, grind =]
theorem outgoingRiemannState_apply (f : ℝ → ℝ) (ρmax ρ₀ γ : ℝ) :
    outgoingRiemannState f ρmax ρ₀ γ =
      if fluxMaximizer f ρmax < ρ₀ ∧ γ = f ρ₀ then ρ₀ else freeFlowInv f ρmax γ := rfl

namespace IsConcaveTrafficFlux

variable {ρmax : ℝ} {f : ℝ → ℝ}

/-- `incomingFluxCap` is nonnegative on `[0, ρmax]`. -/
theorem incomingFluxCap_nonneg (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    0 ≤ incomingFluxCap f ρmax ρ := by
  rw [incomingFluxCap_apply]; split_ifs
  · exact hf.nonneg_of_mem_Icc hρ
  · exact hf.apply_fluxMaximizer_pos.le

/-- `outgoingFluxCap` is nonnegative on `[0, ρmax]`. -/
theorem outgoingFluxCap_nonneg (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    0 ≤ outgoingFluxCap f ρmax ρ := by
  rw [outgoingFluxCap_apply]; split_ifs
  · exact hf.apply_fluxMaximizer_pos.le
  · exact hf.nonneg_of_mem_Icc hρ

/-- `incomingFluxCap` is bounded above by `f (fluxMaximizer f ρmax)`. -/
theorem incomingFluxCap_le_max (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    incomingFluxCap f ρmax ρ ≤ f (fluxMaximizer f ρmax) := by
  rw [incomingFluxCap_apply]; split_ifs
  · exact hf.le_fluxMaximizer hρ
  · exact le_rfl

/-- `outgoingFluxCap` is bounded above by `f (fluxMaximizer f ρmax)`. -/
theorem outgoingFluxCap_le_max (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    outgoingFluxCap f ρmax ρ ≤ f (fluxMaximizer f ρmax) := by
  rw [outgoingFluxCap_apply]; split_ifs
  · exact le_rfl
  · exact hf.le_fluxMaximizer hρ

/-- `f ρ ≤ incomingFluxCap f ρmax ρ` on `[0, ρmax]`. -/
theorem apply_le_incomingFluxCap (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    f ρ ≤ incomingFluxCap f ρmax ρ := by
  rw [incomingFluxCap_apply]; split_ifs
  · exact le_rfl
  · exact hf.le_fluxMaximizer hρ

/-- `f ρ ≤ outgoingFluxCap f ρmax ρ` on `[0, ρmax]`. -/
theorem apply_le_outgoingFluxCap (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρmax) :
    f ρ ≤ outgoingFluxCap f ρmax ρ := by
  rw [outgoingFluxCap_apply]; split_ifs
  · exact hf.le_fluxMaximizer hρ
  · exact le_rfl

/-- `incomingFluxCap` vanishes at `0`. -/
theorem incomingFluxCap_zero (hf : IsConcaveTrafficFlux ρmax f) : incomingFluxCap f ρmax 0 = 0 := by
  rw [incomingFluxCap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hf.fluxMaximizer_mem_Icc.1 h,
    hf.map_zero]

/-- `outgoingFluxCap` equals `f σ` at `0`. -/
theorem outgoingFluxCap_zero (hf : IsConcaveTrafficFlux ρmax f) :
    outgoingFluxCap f ρmax 0 = f (fluxMaximizer f ρmax) := by
  rw [outgoingFluxCap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hf.fluxMaximizer_mem_Icc.1 h]

/-- `min (incomingFluxCap f ρmax ρ) (outgoingFluxCap f ρmax ρ) = f ρ`. -/
theorem min_incomingFluxCap_outgoingFluxCap (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 ρmax) :
    min (incomingFluxCap f ρmax ρ) (outgoingFluxCap f ρmax ρ) = f ρ := by
  rw [incomingFluxCap_apply, outgoingFluxCap_apply]; split_ifs
  · exact min_eq_left (hf.le_fluxMaximizer hρ)
  · exact min_eq_right (hf.le_fluxMaximizer hρ)

/-- `incomingRiemannState` lies in `[0, ρmax]`. -/
theorem incomingRiemannState_mem_Icc (hf : IsConcaveTrafficFlux ρmax f) {ρ₀ γ : ℝ}
    (hρ₀ : ρ₀ ∈ Icc 0 ρmax) (hγ : γ ∈ Icc 0 (incomingFluxCap f ρmax ρ₀)) :
    incomingRiemannState f ρmax ρ₀ γ ∈ Icc 0 ρmax := by
  rw [incomingRiemannState_apply]; split_ifs
  · exact hρ₀
  · exact hf.congestedInv_mem_full ⟨hγ.1, hγ.2.trans (hf.incomingFluxCap_le_max hρ₀)⟩

/-- `incomingRiemannState` realizes flux `γ`. -/
theorem apply_incomingRiemannState (hf : IsConcaveTrafficFlux ρmax f) {ρ₀ γ : ℝ}
    (hρ₀ : ρ₀ ∈ Icc 0 ρmax) (hγ : γ ∈ Icc 0 (incomingFluxCap f ρmax ρ₀)) :
    f (incomingRiemannState f ρmax ρ₀ γ) = γ := by
  rw [incomingRiemannState_apply]; split_ifs with h
  · exact h.2.symm
  · exact hf.apply_congestedInv ⟨hγ.1, hγ.2.trans (hf.incomingFluxCap_le_max hρ₀)⟩

/-- `outgoingRiemannState` lies in `[0, ρmax]`. -/
theorem outgoingRiemannState_mem_Icc (hf : IsConcaveTrafficFlux ρmax f) {ρ₀ γ : ℝ}
    (hρ₀ : ρ₀ ∈ Icc 0 ρmax) (hγ : γ ∈ Icc 0 (outgoingFluxCap f ρmax ρ₀)) :
    outgoingRiemannState f ρmax ρ₀ γ ∈ Icc 0 ρmax := by
  rw [outgoingRiemannState_apply]; split_ifs
  · exact hρ₀
  · exact hf.freeFlowInv_mem_full ⟨hγ.1, hγ.2.trans (hf.outgoingFluxCap_le_max hρ₀)⟩

/-- `outgoingRiemannState` realizes flux `γ`. -/
theorem apply_outgoingRiemannState (hf : IsConcaveTrafficFlux ρmax f) {ρ₀ γ : ℝ}
    (hρ₀ : ρ₀ ∈ Icc 0 ρmax) (hγ : γ ∈ Icc 0 (outgoingFluxCap f ρmax ρ₀)) :
    f (outgoingRiemannState f ρmax ρ₀ γ) = γ := by
  rw [outgoingRiemannState_apply]; split_ifs with h
  · exact h.2.symm
  · exact hf.apply_freeFlowInv ⟨hγ.1, hγ.2.trans (hf.outgoingFluxCap_le_max hρ₀)⟩

/-- Consistency of `incomingRiemannState` at `(ρ, f ρ)`. -/
theorem incomingRiemannState_self (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 ρmax) :
    incomingRiemannState f ρmax ρ (f ρ) = ρ := by
  rw [incomingRiemannState_apply]; split_ifs with h
  · rfl
  · have hgt : fluxMaximizer f ρmax < ρ := by by_contra hle; exact h ⟨not_lt.mp hle, rfl⟩
    exact hf.congestedInv_apply ⟨hgt.le, hρ.2⟩

/-- Consistency of `outgoingRiemannState` at `(ρ, f ρ)`. -/
theorem outgoingRiemannState_self (hf : IsConcaveTrafficFlux ρmax f) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 ρmax) :
    outgoingRiemannState f ρmax ρ (f ρ) = ρ := by
  rw [outgoingRiemannState_apply]; split_ifs with h
  · rfl
  · have hle : ρ ≤ fluxMaximizer f ρmax := by by_contra hgt; exact h ⟨not_le.mp hgt, rfl⟩
    exact hf.freeFlowInv_apply ⟨hρ.1, hle⟩

end IsConcaveTrafficFlux

/-- The canonical quadratic Greenshields traffic flux `f(ρ) = umax * ρ * (1 - ρ / ρmax)`. -/
def greenshieldsFlux (umax ρmax ρ : ℝ) : ℝ := umax * ρ * (1 - ρ / ρmax)

/-- Evaluation formula for `greenshieldsFlux`. -/
@[simp, grind =]
theorem greenshieldsFlux_apply (umax ρmax ρ : ℝ) :
    greenshieldsFlux umax ρmax ρ = umax * ρ * (1 - ρ / ρmax) := rfl

/-- `greenshieldsFlux umax ρmax` is a bell-shaped strictly concave traffic flux. -/
theorem isConcaveTrafficFlux_greenshieldsFlux {umax ρmax : ℝ} (hu : 0 < umax) (hρ : 0 < ρmax) :
    IsConcaveTrafficFlux ρmax (greenshieldsFlux umax ρmax) := by
  refine ⟨hρ, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨umax, hu.le⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, greenshieldsFlux_apply, greenshieldsFlux_apply]
    have hfac : umax * x * (1 - x / ρmax) - umax * y * (1 - y / ρmax) =
        umax * (1 - (x + y) / ρmax) * (x - y) := by field_simp [hρ.ne']; ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos hu]
    have hbound : |1 - (x + y) / ρmax| ≤ 1 := by
      rw [abs_le]
      have h0 : 0 ≤ (x + y) / ρmax := div_nonneg (add_nonneg hx.1 hy.1) hρ.le
      have h2 : (x + y) / ρmax ≤ 2 := (div_le_iff₀ hρ).mpr (by linarith [hx.2, hy.2])
      constructor <;> linarith
    have hmul : umax * |1 - (x + y) / ρmax| ≤ umax * 1 :=
      mul_le_mul_of_nonneg_left hbound hu.le
    calc umax * |1 - (x + y) / ρmax| * |x - y|
        ≤ (umax * 1) * |x - y| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      _ = (⟨umax, hu.le⟩ : ℝ≥0) * |x - y| := by simp
  · refine ⟨convex_Icc 0 ρmax, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, greenshieldsFlux_apply]
    have hdiff :
        umax * (a * x + b * y) * (1 - (a * x + b * y) / ρmax) -
          (a * (umax * x * (1 - x / ρmax)) + b * (umax * y * (1 - y / ρmax))) =
          (umax / ρmax) * a * b * (x - y) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; field_simp [hρ.ne']; ring
    have hpos : 0 < (umax / ρmax) * a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos (mul_pos (div_pos hu hρ) ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    linarith
  · simp [greenshieldsFlux_apply]
  · simp [greenshieldsFlux_apply, div_self hρ.ne']

/-- The Greenshields flux is `C²` on `[0, ρmax]`. -/
theorem contDiffOn_two_greenshieldsFlux (umax ρmax : ℝ) :
    ContDiffOn ℝ 2 (greenshieldsFlux umax ρmax) (Icc 0 ρmax) := by
  have h : greenshieldsFlux umax ρmax = fun ρ ↦ umax * ρ * (1 - ρ / ρmax) := rfl
  rw [h]; fun_prop

/-- The second derivative of `greenshieldsFlux umax ρmax` on `[0, ρmax]` is `-2 * umax / ρmax`. -/
theorem iteratedDerivWithin_two_greenshieldsFlux (umax : ℝ) {ρmax : ℝ} (hρ : 0 < ρmax)
    {ρ : ℝ} (hρ_mem : ρ ∈ Icc 0 ρmax) :
    iteratedDerivWithin 2 (greenshieldsFlux umax ρmax) (Icc 0 ρmax) ρ = -(2 * umax / ρmax) := by
  have hud : UniqueDiffOn ℝ (Icc 0 ρmax) := uniqueDiffOn_Icc hρ
  have hd1 : ∀ x ∈ Icc 0 ρmax,
      derivWithin (greenshieldsFlux umax ρmax) (Icc 0 ρmax) x = umax - 2 * umax / ρmax * x := by
    intro x hx
    have hhas : HasDerivAt (greenshieldsFlux umax ρmax) (umax - 2 * umax / ρmax * x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ umax * t - (umax / ρmax) * t ^ 2)
          (umax * 1 - (umax / ρmax) * (2 * x ^ (2 - 1))) x :=
        ((hasDerivAt_id x).const_mul umax).sub ((hasDerivAt_pow 2 x).const_mul (umax / ρmax))
      have heq : greenshieldsFlux umax ρmax = fun t : ℝ ↦ umax * t - (umax / ρmax) * t ^ 2 := by
        ext t; simp [greenshieldsFlux_apply]; ring
      rw [heq]; convert h1 using 1; ring
    exact hhas.hasDerivWithinAt.derivWithin (hud x hx)
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 ρ hρ_mem)]
  have hhas2 : HasDerivAt (fun x : ℝ ↦ umax - 2 * umax / ρmax * x) (-(2 * umax / ρmax)) ρ := by
    have hconst : HasDerivAt (fun _ : ℝ ↦ umax) 0 ρ := hasDerivAt_const ρ umax
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * umax / ρmax * x) (2 * umax / ρmax) ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 * umax / ρmax)
    convert hconst.sub hlin using 1; ring
  exact hhas2.hasDerivWithinAt.derivWithin (hud ρ hρ_mem)

/-- The critical density of `greenshieldsFlux umax ρmax` is `ρmax / 2`. -/
theorem fluxMaximizer_greenshieldsFlux {umax ρmax : ℝ} (hu : 0 < umax) (hρ : 0 < ρmax) :
    fluxMaximizer (greenshieldsFlux umax ρmax) ρmax = ρmax / 2 := by
  have hf := isConcaveTrafficFlux_greenshieldsFlux hu hρ
  refine (hf.eq_fluxMaximizer_of_isMaxOn ⟨(half_pos hρ).le, (half_lt_self hρ).le⟩
    fun x _ ↦ ?_).symm
  change greenshieldsFlux umax ρmax x ≤ greenshieldsFlux umax ρmax (ρmax / 2)
  dsimp only [greenshieldsFlux]
  have hid :
      umax * (ρmax / 2) * (1 - (ρmax / 2) / ρmax) - umax * x * (1 - x / ρmax) =
        (umax / ρmax) * (x - ρmax / 2) ^ 2 := by field_simp [hρ.ne']; ring
  have hnn : 0 ≤ (umax / ρmax) * (x - ρmax / 2) ^ 2 := by positivity
  linarith

/-- The symmetrizer of `greenshieldsFlux umax ρmax` is `ρ ↦ ρmax - ρ`. -/
theorem symmetrizer_greenshieldsFlux {umax ρmax : ℝ} (hu : 0 < umax) (hρ : 0 < ρmax)
    {ρ : ℝ} (hρ_mem : ρ ∈ Icc 0 ρmax) :
    symmetrizer (greenshieldsFlux umax ρmax) ρmax ρ = ρmax - ρ := by
  have hf := isConcaveTrafficFlux_greenshieldsFlux hu hρ
  refine ((existsUnique_symmetrizer_of_isConcaveTrafficFlux hf).2 (fun x ↦ ρmax - x)
    (fun x hx ↦ ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_, ?_⟩) hρ_mem).symm
  · simp only [greenshieldsFlux_apply]; field_simp [hρ.ne']; ring
  · intro hne heq
    rw [fluxMaximizer_greenshieldsFlux hu hρ] at hne
    exact hne (by linarith)

end TrafficNetwork
