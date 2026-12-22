/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.PeanoDissipative

/-!
# Maximal Continuation and Compact Exit for Nonautonomous Cauchy–Peano ODEs

Nonautonomous extension and maximal-interval theory for continuous ordinary differential equations
`x'(t) = f t (x t)` on an open time-state domain `Ω ⊆ ℝ × E` in a proper real normed space `E`:

1. **Half-open nonautonomous ODE solutions (`ODE.IsNonautODESolIco`)**: differential predicate on
   `[t₀, ω)` inside `Ω`, with continuity, interior two-sided `HasDerivAt`, Volterra integral
   representation (`x t = x₀ + ∫ s in t₀..t, f s (x s)`), and restriction APIs.
2. **Zorn maximal continuation on `(t₀, T]`
   (`ODE.exists_maximal_isNonautODESolIco_le_of_continuousOn`)**:
   given open `Ω`, jointly continuous `uncurry f` on `Ω`, `(t₀, x₀) ∈ Ω`, and `t₀ < T`, there
   exists a solution on `[t₀, ω)` (`t₀ < ω ≤ T`) admitting no proper right extension in `Ω` up
   to `T`.
3. **Compact-exit theorem (`ODE.compact_exit_of_maximal_isNonautODESolIco`)**: no maximal
   solution on `[t₀, ω)` with `ω < T` can remain inside a compact subset `K ⊆ Ω`; equivalently,
   if every partial solution on `[t₀, ω)` (`ω < T`) remains in a compact subset `K ⊆ Ω` depending
   on `ω`, then a solution exists on all of `[t₀, T)`.
4. **Concrete witnesses**: trapped nonautonomous ODE solution on `[0, 1)` and finite-time Riccati
   blow-up sharpness.

## Main declarations

* `ODE.IsNonautODESolIco`, `ODE.isNonautODESolIco_def`, `ODE.isNonautODESolIco_iff`,
  `ODE.IsNonautODESolIco.{lt,apply_zero,mem_domain,hasDerivWithinAt,continuousOn,hasDerivAt}`,
  `ODE.IsNonautODESolIco.{hasDerivWithinAt_Ici,congr,restrict_Ico,continuousOn_comp}`,
  `ODE.IsNonautODESolIco.{intervalIntegrable,eq_add_intervalIntegral}`.
* `ODE.IsMaximalNonautODESolIcoLe`, `ODE.isMaximalNonautODESolIcoLe_def`,
  `ODE.isMaximalNonautODESolIcoLe_iff`.
* `ODE.exists_maximal_isNonautODESolIco_le_of_continuousOn`,
  `ODE.compact_exit_of_maximal_isNonautODESolIco`,
  `ODE.exists_isNonautODESolIco_of_compact_trap_of_continuousOn`.
* `ODE.exists_isNonautODESolIco_timeDep_witness`,
  `ODE.not_exists_isNonautODESolIco_riccati_two`.

## References

* Jens Göbel, Dario Dennstädt, Lukas Lanza, Karl Worthmann, Thomas Berger, et al., *On Model
  Predictive Funnel Control with Equilibrium Endpoint Constraints*, arXiv:2505.20090 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped Topology

namespace ODE

section NonautSolDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **half-open nonautonomous ODE solution** on `[t₀, ω)` inside
`Ω ⊆ ℝ × E` starting at `x t₀ = x₀` if `t₀ < ω`, `(t, x t) ∈ Ω` for all `t ∈ [t₀, ω)`, and
`HasDerivWithinAt x (f t (x t)) (Ico t₀ ω) t` for all `t ∈ [t₀, ω)`. -/
@[expose] def IsNonautODESolIco (f : ℝ → E → E) (Ω : Set (ℝ × E)) (t₀ ω : ℝ) (x₀ : E)
    (x : ℝ → E) : Prop :=
  t₀ < ω ∧ x t₀ = x₀ ∧ (∀ t ∈ Ico t₀ ω, (t, x t) ∈ Ω) ∧
    ∀ t ∈ Ico t₀ ω, HasDerivWithinAt x (f t (x t)) (Ico t₀ ω) t

/-- Definitional unfolding of `ODE.IsNonautODESolIco`. -/
theorem isNonautODESolIco_def (f : ℝ → E → E) (Ω : Set (ℝ × E)) (t₀ ω : ℝ) (x₀ : E)
    (x : ℝ → E) :
    IsNonautODESolIco f Ω t₀ ω x₀ x =
      (t₀ < ω ∧ x t₀ = x₀ ∧ (∀ t ∈ Ico t₀ ω, (t, x t) ∈ Ω) ∧
        ∀ t ∈ Ico t₀ ω, HasDerivWithinAt x (f t (x t)) (Ico t₀ ω) t) := rfl

@[simp, grind =]
theorem isNonautODESolIco_iff {f : ℝ → E → E} {Ω : Set (ℝ × E)} {t₀ ω : ℝ} {x₀ : E}
    {x : ℝ → E} :
    IsNonautODESolIco f Ω t₀ ω x₀ x ↔
      t₀ < ω ∧ x t₀ = x₀ ∧ (∀ t ∈ Ico t₀ ω, (t, x t) ∈ Ω) ∧
        ∀ t ∈ Ico t₀ ω, HasDerivWithinAt x (f t (x t)) (Ico t₀ ω) t := Iff.rfl

section Accessors

variable {f : ℝ → E → E} {Ω : Set (ℝ × E)} {t₀ ω : ℝ} {x₀ : E} {x y : ℝ → E}

/-- Strict time ordering `t₀ < ω` for a half-open nonautonomous ODE solution. -/
theorem IsNonautODESolIco.lt (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) : t₀ < ω := hx.1

/-- Initial value `x t₀ = x₀` for a half-open nonautonomous ODE solution. -/
theorem IsNonautODESolIco.apply_zero (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) : x t₀ = x₀ := hx.2.1

/-- Graph membership `(t, x t) ∈ Ω` at any `t ∈ [t₀, ω)`. -/
theorem IsNonautODESolIco.mem_domain (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) {t : ℝ}
    (ht : t ∈ Ico t₀ ω) : (t, x t) ∈ Ω := hx.2.2.1 t ht

/-- Derivative of `x` within `[t₀, ω)` equals `f t (x t)` at every `t ∈ [t₀, ω)`. -/
theorem IsNonautODESolIco.hasDerivWithinAt (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) {t : ℝ}
    (ht : t ∈ Ico t₀ ω) : HasDerivWithinAt x (f t (x t)) (Ico t₀ ω) t := hx.2.2.2 t ht

/-- Continuity of a half-open nonautonomous ODE solution on `[t₀, ω)`. -/
theorem IsNonautODESolIco.continuousOn (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) :
    ContinuousOn x (Ico t₀ ω) := fun _t ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

/-- Two-sided interior derivative `HasDerivAt x (f t (x t)) t` at every `t ∈ (t₀, ω)`. -/
theorem IsNonautODESolIco.hasDerivAt (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) {t : ℝ}
    (ht : t ∈ Ioo t₀ ω) : HasDerivAt x (f t (x t)) t :=
  (hx.hasDerivWithinAt (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)

/-- Right-hand derivative `HasDerivWithinAt x (f t (x t)) [t, ∞) t` at any `t ∈ [t₀, ω)`. -/
theorem IsNonautODESolIco.hasDerivWithinAt_Ici (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) {t : ℝ}
    (ht : t ∈ Ico t₀ ω) : HasDerivWithinAt x (f t (x t)) (Ici t) t := by
  have hmem : Ico t₀ ω ∈ 𝓝[≥] t :=
    mem_nhdsWithin.mpr ⟨Iio ω, isOpen_Iio, ht.2, fun _ hs ↦ ⟨ht.1.trans hs.2, hs.1⟩⟩
  exact (hx.hasDerivWithinAt ht).mono_of_mem_nhdsWithin hmem

/-- Congruence of `ODE.IsNonautODESolIco` under pointwise equality `EqOn y x [t₀, ω)`. -/
theorem IsNonautODESolIco.congr (hx : IsNonautODESolIco f Ω t₀ ω x₀ x)
    (hxy : EqOn y x (Ico t₀ ω)) : IsNonautODESolIco f Ω t₀ ω x₀ y := by
  have ht₀ : t₀ ∈ Ico t₀ ω := ⟨le_rfl, hx.lt⟩
  refine ⟨hx.lt, (hxy ht₀).trans hx.apply_zero, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hxy ht]; exact hx.mem_domain ht
  · rw [hxy ht]; exact (hx.hasDerivWithinAt ht).congr hxy (hxy ht)

/-- Restriction of a half-open nonautonomous ODE solution from `[t₀, ω)` to `[t₀, ω')`. -/
theorem IsNonautODESolIco.restrict_Ico (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) {ω' : ℝ}
    (ht₀ : t₀ < ω') (hω' : ω' ≤ ω) : IsNonautODESolIco f Ω t₀ ω' x₀ x :=
  have hsub : Ico t₀ ω' ⊆ Ico t₀ ω := Ico_subset_Ico_right hω'
  ⟨ht₀, hx.apply_zero, fun _ ht ↦ hx.mem_domain (hsub ht),
    fun _ ht ↦ (hx.hasDerivWithinAt (hsub ht)).mono hsub⟩

/-- Continuity of `t ↦ f t (x t)` on `[t₀, ω)` when `uncurry f` is continuous on `Ω`. -/
theorem IsNonautODESolIco.continuousOn_comp (hx : IsNonautODESolIco f Ω t₀ ω x₀ x)
    (hf : ContinuousOn (uncurry f) Ω) :
    ContinuousOn (fun t ↦ f t (x t)) (Ico t₀ ω) :=
  hf.comp (continuous_id.continuousOn.prodMk hx.continuousOn) fun _ ht ↦ hx.mem_domain ht

/-- Interval integrability of `t ↦ f t (x t)` on `[t₀, b]` for any `b ∈ [t₀, ω)`. -/
theorem IsNonautODESolIco.intervalIntegrable (hx : IsNonautODESolIco f Ω t₀ ω x₀ x)
    (hf : ContinuousOn (uncurry f) Ω) {b : ℝ} (hb : b ∈ Ico t₀ ω) :
    IntervalIntegrable (fun t ↦ f t (x t)) volume t₀ b :=
  ((hx.continuousOn_comp hf).mono (Icc_subset_Ico_right hb.2)).intervalIntegrable_of_Icc hb.1

/-- Volterra integral representation `x b = x₀ + ∫ s in t₀..b, f s (x s)` for `b ∈ [t₀, ω)` when
`E` is complete and `uncurry f` is continuous on `Ω`. -/
theorem IsNonautODESolIco.eq_add_intervalIntegral [CompleteSpace E]
    (hx : IsNonautODESolIco f Ω t₀ ω x₀ x) (hf : ContinuousOn (uncurry f) Ω)
    {b : ℝ} (hb : b ∈ Ico t₀ ω) :
    x b = x₀ + ∫ s in t₀..b, f s (x s) := by
  have hint := hx.intervalIntegrable hf hb
  have hsub : Icc t₀ b ⊆ Ico t₀ ω := Icc_subset_Ico_right hb.2
  have hcont : ContinuousOn x (uIcc t₀ b) := by
    rw [uIcc_of_le hb.1]; exact hx.continuousOn.mono hsub
  have heq := integral_eq_sub_of_hasDeriv_right hcont
    (fun t ht ↦ by
      rw [min_eq_left hb.1, max_eq_right hb.1] at ht
      rcases ht with ⟨ht1, ht2⟩
      exact (hx.hasDerivAt ⟨ht1, ht2.trans hb.2⟩).hasDerivWithinAt)
    hint
  rw [heq, hx.apply_zero, add_sub_cancel]

end Accessors

end NonautSolDefs

section ZornMaximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A half-open nonautonomous ODE solution `x` on `[t₀, ω)` inside `Ω` (`t₀ < ω ≤ T`) is
**maximal up to `T`** if there is no `ω' ∈ (ω, T]` and solution `x'` on `[t₀, ω')` inside `Ω`
extending `x`. -/
@[expose] def IsMaximalNonautODESolIcoLe (f : ℝ → E → E) (Ω : Set (ℝ × E)) (t₀ T ω : ℝ) (x₀ : E)
    (x : ℝ → E) : Prop :=
  ω ≤ T ∧ IsNonautODESolIco f Ω t₀ ω x₀ x ∧
    ¬ ∃ (ω' : ℝ) (x' : ℝ → E), ω < ω' ∧ ω' ≤ T ∧ IsNonautODESolIco f Ω t₀ ω' x₀ x' ∧
      EqOn x' x (Ico t₀ ω)

/-- Definitional unfolding of `ODE.IsMaximalNonautODESolIcoLe`. -/
theorem isMaximalNonautODESolIcoLe_def (f : ℝ → E → E) (Ω : Set (ℝ × E)) (t₀ T ω : ℝ)
    (x₀ : E) (x : ℝ → E) :
    IsMaximalNonautODESolIcoLe f Ω t₀ T ω x₀ x =
      (ω ≤ T ∧ IsNonautODESolIco f Ω t₀ ω x₀ x ∧
        ¬ ∃ (ω' : ℝ) (x' : ℝ → E), ω < ω' ∧ ω' ≤ T ∧ IsNonautODESolIco f Ω t₀ ω' x₀ x' ∧
          EqOn x' x (Ico t₀ ω)) := rfl

@[simp, grind =]
theorem isMaximalNonautODESolIcoLe_iff {f : ℝ → E → E} {Ω : Set (ℝ × E)} {t₀ T ω : ℝ}
    {x₀ : E} {x : ℝ → E} :
    IsMaximalNonautODESolIcoLe f Ω t₀ T ω x₀ x ↔
      ω ≤ T ∧ IsNonautODESolIco f Ω t₀ ω x₀ x ∧
        ¬ ∃ (ω' : ℝ) (x' : ℝ → E), ω < ω' ∧ ω' ≤ T ∧ IsNonautODESolIco f Ω t₀ ω' x₀ x' ∧
          EqOn x' x (Ico t₀ ω) := Iff.rfl

private structure PartialNonautSol (f : ℝ → E → E) (Ω : Set (ℝ × E)) (t₀ T : ℝ) (x₀ : E) where
  endTime : ℝ
  curve : ℝ → E
  end_gt : t₀ < endTime
  end_le : endTime ≤ T
  isSol : IsNonautODESolIco f Ω t₀ endTime x₀ curve
  zero_outside : ∀ t, t ∉ Ico t₀ endTime → curve t = 0

private lemma partialNonautSol_ext {f : ℝ → E → E} {Ω : Set (ℝ × E)} {t₀ T : ℝ} {x₀ : E}
    {p q : PartialNonautSol f Ω t₀ T x₀} (h1 : p.endTime = q.endTime)
    (h2 : EqOn p.curve q.curve (Ico t₀ p.endTime)) : p = q := by
  cases p with
  | mk e₁ c₁ g₁ l₁ s₁ z₁ =>
    cases q with
    | mk e₂ c₂ g₂ l₂ s₂ z₂ =>
      simp only at h1
      subst h1
      congr 1
      funext t
      by_cases ht : t ∈ Ico t₀ e₁
      · exact h2 ht
      · rw [z₁ t ht, z₂ t ht]

/-- **Maximal continuation up to `T`** for continuous nonautonomous ODEs on an open domain `Ω` in
a proper real normed space `E`. -/
theorem exists_maximal_isNonautODESolIco_le_of_continuousOn [ProperSpace E]
    {f : ℝ → E → E} {Ω : Set (ℝ × E)} {t₀ T : ℝ} {x₀ : E}
    (hΩ : IsOpen Ω) (hf : ContinuousOn (uncurry f) Ω) (ht₀T : t₀ < T) (hx₀ : (t₀, x₀) ∈ Ω) :
    ∃ (ω : ℝ) (x : ℝ → E), IsMaximalNonautODESolIcoLe f Ω t₀ T ω x₀ x := by
  classical
  let P := PartialNonautSol f Ω t₀ T x₀
  let leP (p q : P) : Prop := p.endTime ≤ q.endTime ∧ EqOn p.curve q.curve (Ico t₀ p.endTime)
  have hle_refl : ∀ p : P, leP p p := fun _ ↦ ⟨le_rfl, fun _ _ ↦ rfl⟩
  have hle_trans : ∀ p q r : P, leP p q → leP q r → leP p r := fun _ _ _ hpq hqr ↦
    ⟨hpq.1.trans hqr.1, fun t ht ↦ (hpq.2 ht).trans (hqr.2 ⟨ht.1, ht.2.trans_le hpq.1⟩)⟩
  have hle_antisymm : ∀ p q : P, leP p q → leP q p → p = q := fun _ _ hpq hqp ↦
    partialNonautSol_ext (le_antisymm hpq.1 hqp.1) hpq.2
  obtain ⟨α, hα_cont, hα_t₀, hα_ic⟩ :=
    exists_isIntegralCurveAt_of_continuousAt_uncurry (hΩ.mem_nhds hx₀) hf
  obtain ⟨ε₂, hε₂_pos, hε₂_deriv⟩ := Metric.eventually_nhds_iff.mp hα_ic
  have hopen_pre : IsOpen ((fun t : ℝ ↦ (t, α t)) ⁻¹' Ω) :=
    hΩ.preimage (continuous_id.prodMk hα_cont)
  have ht₀_pre : (t₀, α t₀) ∈ Ω := by simpa only [hα_t₀] using hx₀
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.mem_nhds_iff.mp (hopen_pre.mem_nhds ht₀_pre)
  let δ : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (T - t₀)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε₁_pos) (half_pos hε₂_pos)) (sub_pos.mpr ht₀T)
  have hδ_deriv : ∀ t ∈ Ico t₀ (t₀ + δ), HasDerivAt α (f t (α t)) t := fun t ht ↦ by
    refine hε₂_deriv ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hlt : t - t₀ < δ := by linarith [ht.2]
    exact hlt.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (half_lt_self hε₂_pos).le))
  have hδ_dom : ∀ t ∈ Ico t₀ (t₀ + δ), (t, α t) ∈ Ω := fun t ht ↦ by
    refine hε₁_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hlt : t - t₀ < δ := by linarith [ht.2]
    exact hlt.trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (half_lt_self hε₁_pos).le))
  let x_init : ℝ → E := fun t ↦ if t ∈ Ico t₀ (t₀ + δ) then α t else 0
  have hx_init_sol : IsNonautODESolIco f Ω t₀ (t₀ + δ) x₀ x_init := by
    have ht₀_mem : t₀ ∈ Ico t₀ (t₀ + δ) := ⟨le_rfl, lt_add_of_pos_right t₀ hδ_pos⟩
    have hcongr : EqOn x_init α (Ico t₀ (t₀ + δ)) := fun _ ht ↦ ite_eq_left ht
    refine ⟨lt_add_of_pos_right t₀ hδ_pos, by rw [hcongr ht₀_mem, hα_t₀],
      fun t ht ↦ by rw [hcongr ht]; exact hδ_dom t ht, fun t ht ↦ ?_⟩
    rw [hcongr ht]
    exact (hδ_deriv t ht).hasDerivWithinAt.congr hcongr (hcongr ht)
  let p₀ : P := ⟨t₀ + δ, x_init, lt_add_of_pos_right t₀ hδ_pos,
    by linarith [min_le_right (min (ε₁ / 2) (ε₂ / 2)) (T - t₀)],
    hx_init_sol, fun t ht ↦ ite_eq_right ht⟩
  have hchain : ∀ C : Set P, IsChain leP C → C.Nonempty → ∃ ub : P, ∀ p ∈ C, leP p ub := by
    intro C hC hC_ne
    let ends : Set ℝ := PartialNonautSol.endTime '' C
    have hends_ne : ends.Nonempty := hC_ne.image _
    have hends_bdd : BddAbove ends := ⟨T, by rintro _ ⟨p, _, rfl⟩; exact p.end_le⟩
    let ωStar : ℝ := sSup ends
    obtain ⟨p₁, hp₁C⟩ := hC_ne
    have hω_gt : t₀ < ωStar := p₁.end_gt.trans_le (le_csSup hends_bdd ⟨p₁, hp₁C, rfl⟩)
    have hω_le : ωStar ≤ T := csSup_le hends_ne (by rintro _ ⟨p, _, rfl⟩; exact p.end_le)
    have hC_agree : ∀ p ∈ C, ∀ q ∈ C, ∀ t ∈ Ico t₀ p.endTime, t ∈ Ico t₀ q.endTime →
        p.curve t = q.curve t := by
      intro p hp q hq t htp htq
      by_cases heq : p = q
      · subst heq; rfl
      · exact (hC hp hq heq).elim (fun h ↦ h.2 htp) (fun h ↦ (h.2 htq).symm)
    let xStar : ℝ → E := fun t ↦
      if h : ∃ p ∈ C, t ∈ Ico t₀ p.endTime then h.choose.curve t else 0
    have hx_eq : ∀ p ∈ C, EqOn xStar p.curve (Ico t₀ p.endTime) := by
      intro p hp t ht
      have hex : ∃ q ∈ C, t ∈ Ico t₀ q.endTime := ⟨p, hp, ht⟩
      dsimp only [xStar]
      rw [dite_eq_left hex]
      exact hC_agree hex.choose hex.choose_spec.1 p hp t hex.choose_spec.2 ht
    have hx_sol : IsNonautODESolIco f Ω t₀ ωStar x₀ xStar := by
      have ht₀_mem : t₀ ∈ Ico t₀ p₁.endTime := ⟨le_rfl, p₁.end_gt⟩
      refine ⟨hω_gt, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rw [hx_eq p₁ hp₁C ht₀_mem, p₁.isSol.apply_zero]
      · obtain ⟨_, ⟨p, hpC, rfl⟩, htp⟩ := exists_lt_of_lt_csSup hends_ne ht.2
        have ht_mem : t ∈ Ico t₀ p.endTime := ⟨ht.1, htp⟩
        rw [hx_eq p hpC ht_mem]
        exact p.isSol.mem_domain ht_mem
      · obtain ⟨_, ⟨p, hpC, rfl⟩, htp⟩ := exists_lt_of_lt_csSup hends_ne ht.2
        have ht_mem : t ∈ Ico t₀ p.endTime := ⟨ht.1, htp⟩
        have hnhds : Ico t₀ p.endTime ∈ 𝓝[Ico t₀ ωStar] t :=
          mem_nhdsWithin.mpr ⟨Iio p.endTime, isOpen_Iio, htp, fun _ hs ↦ ⟨hs.2.1, hs.1⟩⟩
        have hd : HasDerivWithinAt xStar (f t (xStar t)) (Ico t₀ p.endTime) t := by
          rw [hx_eq p hpC ht_mem]
          exact (p.isSol.hasDerivWithinAt ht_mem).congr (hx_eq p hpC) (hx_eq p hpC ht_mem)
        exact hd.mono_of_mem_nhdsWithin hnhds
    refine ⟨⟨ωStar, xStar, hω_gt, hω_le, hx_sol, fun t ht ↦ ?_⟩, fun p hp ↦ ?_⟩
    · dsimp only [xStar]
      have hnot : ¬ ∃ p ∈ C, t ∈ Ico t₀ p.endTime := by
        rintro ⟨p, hpC, htp⟩
        exact ht ⟨htp.1, htp.2.trans_le (le_csSup hends_bdd ⟨p, hpC, rfl⟩)⟩
      exact dite_eq_right hnot
    · exact ⟨le_csSup hends_bdd ⟨p, hp, rfl⟩, fun t ht ↦ (hx_eq p hp ht).symm⟩
  have : Nonempty P := ⟨p₀⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_nonempty_chains_bounded (r := leP) hchain
    (fun {a b c} ↦ hle_trans a b c)
  refine ⟨m.endTime, m.curve, m.end_le, m.isSol, ?_⟩
  rintro ⟨ω', x', hω_lt, hω'_le, hx'_sol, hext⟩
  let q : P := ⟨ω', fun t ↦ if t ∈ Ico t₀ ω' then x' t else 0, m.end_gt.trans hω_lt,
    hω'_le, hx'_sol.congr fun _ ht ↦ ite_eq_left ht, fun _ ht ↦ ite_eq_right ht⟩
  have hmq : leP m q := ⟨hω_lt.le, fun t ht ↦ by
    have hmem' : t ∈ Ico t₀ ω' := ⟨ht.1, ht.2.trans hω_lt⟩
    simp only [q, ite_eq_left hmem']
    exact (hext ht).symm⟩
  have hm_eq := hm_max q hmq
  exact absurd hm_eq.1 (not_le.mpr hω_lt)

end ZornMaximal

section CompactExit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compact-exit theorem for maximal nonautonomous Peano solutions**: if `x` on `[t₀, ω)` is
maximal in open `Ω` up to `T` and `ω < T`, then `t ↦ (t, x t)` cannot remain inside any compact
subset `K ⊆ Ω` on `[t₀, ω)`. -/
theorem compact_exit_of_maximal_isNonautODESolIco [ProperSpace E]
    {f : ℝ → E → E} {Ω K : Set (ℝ × E)} {t₀ T ω : ℝ} {x₀ : E} {x : ℝ → E}
    (hΩ : IsOpen Ω) (hf : ContinuousOn (uncurry f) Ω)
    (hmax : IsMaximalNonautODESolIcoLe f Ω t₀ T ω x₀ x) (hωT : ω < T)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (htrap : ∀ t ∈ Ico t₀ ω, (t, x t) ∈ K) : False := by
  have hsol := hmax.2.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.mono hKΩ)
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hbound : ∀ t ∈ Ico t₀ ω, ‖f t (x t)‖ ≤ M₀ := fun t ht ↦
    (hM (t, x t) (htrap t ht)).trans (le_max_left M 0)
  have hlip : ∀ s ∈ Ico t₀ ω, ∀ t ∈ Ico t₀ ω, ‖x t - x s‖ ≤ M₀ * |t - s| := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · have hsub : Icc s t ⊆ Ico t₀ ω := fun _ hu ↦ ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
      have hn : ‖x t - x s‖ ≤ M₀ * ‖t - s‖ :=
        (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ (hsol.hasDerivWithinAt (hsub hu)).mono hsub)
          (fun u hu ↦ hbound u (hsub hu)) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
      simpa only [Real.norm_eq_abs] using hn
    · have hsub : Icc t s ⊆ Ico t₀ ω := fun _ hu ↦ ⟨ht.1.trans hu.1, hu.2.trans_lt hs.2⟩
      have hn : ‖x s - x t‖ ≤ M₀ * ‖s - t‖ :=
        (convex_Icc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ (hsol.hasDerivWithinAt (hsub hu)).mono hsub)
          (fun u hu ↦ hbound u (hsub hu)) (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts)
      simpa only [norm_sub_rev, Real.norm_eq_abs, abs_sub_comm] using hn
  have hcauchy : Cauchy (Filter.map x (𝓝[<] ω)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let δ : ℝ := min ((ω - t₀) / 2) (ε / (2 * (M₀ + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hsol.lt)) (div_pos hε (by positivity))
    refine ⟨x '' Ioo (ω - δ) ω,
      Filter.mem_map.mpr (mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self ω hδ_pos))
        (subset_preimage_image _ _)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hδ_le : δ ≤ (ω - t₀) / 2 := min_le_left _ _
    have hs_mem : s ∈ Ico t₀ ω := ⟨by linarith [hs.1, hsol.lt], hs.2⟩
    have ht_mem : t ∈ Ico t₀ ω := ⟨by linarith [ht.1, hsol.lt], ht.2⟩
    rw [dist_eq_norm]
    have habs : |s - t| < δ :=
      abs_sub_lt_iff.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    calc ‖x s - x t‖
      _ ≤ M₀ * |s - t| := hlip t ht_mem s hs_mem
      _ ≤ M₀ * δ := mul_le_mul_of_nonneg_left habs.le hM₀_nn
      _ ≤ M₀ * (ε / (2 * (M₀ + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM₀_nn
      _ < ε := by
        have hpos : 0 < M₀ + 1 := by positivity
        nlinarith [mul_div_cancel₀ ε (show 2 * (M₀ + 1) ≠ 0 by positivity)]
  obtain ⟨x_ω, hx_lim⟩ := CompleteSpace.complete hcauchy
  have hω_memK : (ω, x_ω) ∈ K := by
    have htend : Tendsto (fun t ↦ (t, x t)) (𝓝[<] ω) (𝓝 (ω, x_ω)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds hx_lim
    have hev : ∀ᶠ t in 𝓝[<] ω, (t, x t) ∈ K := by
      filter_upwards [Ioo_mem_nhdsLT hsol.lt] with t ht
      exact htrap t (Ioo_subset_Ico_self ht)
    exact hK.isClosed.mem_of_tendsto htend hev
  have hω_memΩ : (ω, x_ω) ∈ Ω := hKΩ hω_memK
  obtain ⟨α, hα_cont, hα_ω, hα_ic⟩ :=
    exists_isIntegralCurveAt_of_continuousAt_uncurry (hΩ.mem_nhds hω_memΩ) hf
  obtain ⟨ε₂, hε₂_pos, hε₂_deriv⟩ := Metric.eventually_nhds_iff.mp hα_ic
  have hopen_pre : IsOpen ((fun t : ℝ ↦ (t, α t)) ⁻¹' Ω) :=
    hΩ.preimage (continuous_id.prodMk hα_cont)
  have hω_pre : (ω, α ω) ∈ Ω := by simpa only [hα_ω] using hω_memΩ
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.mem_nhds_iff.mp (hopen_pre.mem_nhds hω_pre)
  let δ : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (T - ω)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε₁_pos) (half_pos hε₂_pos)) (sub_pos.mpr hωT)
  let x' : ℝ → E := fun t ↦ if t < ω then x t else α t
  have hx'_eq_left : EqOn x' x (Ico t₀ ω) := fun _ ht ↦ ite_eq_left ht.2
  have hx'_eq_right : EqOn x' α (Ici ω) := fun _ ht ↦ ite_eq_right (not_lt.mpr ht)
  have hx'_cont_ω : ContinuousAt x' ω := by
    rw [← continuousWithinAt_univ, show (Set.univ : Set ℝ) = Iio ω ∪ Ici ω from
      (Iio_union_Ici).symm]
    refine ContinuousWithinAt.union ?_ ?_
    · change Tendsto x' (𝓝[<] ω) (𝓝 (x' ω))
      have hx'ω : x' ω = x_ω := by rw [hx'_eq_right le_rfl, hα_ω]
      rw [hx'ω]
      exact Tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (ite_eq_left ht).symm) hx_lim
    · exact hα_cont.continuousWithinAt.congr (fun _ ht ↦ ite_eq_right (not_lt.mpr ht))
        (ite_eq_right (not_lt.mpr le_rfl))
  have hx'_cont : ContinuousOn x' (Ico t₀ (ω + δ)) := by
    intro t ht
    rcases lt_trichotomy t ω with hlt | heq | hgt
    · have hmem : Ico t₀ ω ∈ 𝓝[Ico t₀ (ω + δ)] t :=
        mem_nhdsWithin.mpr ⟨Iio ω, isOpen_Iio, hlt, fun _ hu ↦ ⟨hu.2.1, hu.1⟩⟩
      exact ((hsol.continuousOn t ⟨ht.1, hlt⟩).congr
        (fun _ hu ↦ ite_eq_left hu.2) (ite_eq_left hlt)).mono_of_mem_nhdsWithin hmem
    · rw [heq]; exact hx'_cont_ω.continuousWithinAt
    · have hmem : Ici ω ∈ 𝓝[Ico t₀ (ω + δ)] t :=
        mem_nhdsWithin.mpr ⟨Ioi ω, isOpen_Ioi, hgt, fun _ hu ↦ hu.1.le⟩
      exact ((hα_cont.continuousWithinAt (s := Ici ω) (x := t)).congr
        (fun _ hu ↦ ite_eq_right (not_lt.mpr hu))
        (ite_eq_right (not_lt.mpr hgt.le))).mono_of_mem_nhdsWithin hmem
  have hx'_mem : ∀ t ∈ Ico t₀ (ω + δ), (t, x' t) ∈ Ω := fun t ht ↦ by
    by_cases hlt : t < ω
    · rw [hx'_eq_left ⟨ht.1, hlt⟩]; exact hsol.mem_domain ⟨ht.1, hlt⟩
    · have hle : ω ≤ t := not_lt.mp hlt
      rw [hx'_eq_right hle]
      refine hε₁_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hsub : t - ω < δ := by linarith [ht.2]
      exact hsub.trans_le
        ((min_le_left _ _).trans ((min_le_left _ _).trans (half_lt_self hε₁_pos).le))
  have hx'_sol : IsNonautODESolIco f Ω t₀ (ω + δ) x₀ x' := by
    refine ⟨hsol.lt.trans (lt_add_of_pos_right ω hδ_pos),
      by rw [hx'_eq_left ⟨le_rfl, hsol.lt⟩, hsol.apply_zero], hx'_mem, fun t ht ↦ ?_⟩
    have hcomp_cont : ContinuousOn (fun τ ↦ f τ (x' τ)) (Ico t₀ (ω + δ)) :=
      hf.comp (continuous_id.continuousOn.prodMk hx'_cont) hx'_mem
    rcases lt_trichotomy t ω with hlt | heq | hgt
    · have hmem : Ico t₀ ω ∈ 𝓝[Ico t₀ (ω + δ)] t :=
        mem_nhdsWithin.mpr ⟨Iio ω, isOpen_Iio, hlt, fun _ hu ↦ ⟨hu.2.1, hu.1⟩⟩
      rw [hx'_eq_left ⟨ht.1, hlt⟩]
      exact ((hsol.hasDerivWithinAt ⟨ht.1, hlt⟩).congr (fun _ hu ↦ hx'_eq_left hu)
        (hx'_eq_left ⟨ht.1, hlt⟩)).mono_of_mem_nhdsWithin hmem
    · rw [heq]
      have hleft_int : ∀ τ ∈ Ico t₀ ω, x' τ = x₀ + ∫ s in t₀..τ, f s (x' s) := fun τ hτ ↦ by
        rw [hx'_eq_left hτ, hsol.eq_add_intervalIntegral hf hτ]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hτ.1] at hs
        rw [hx'_eq_left ⟨hs.1, hs.2.trans_lt hτ.2⟩]
      have hω_int_able : IntervalIntegrable (fun s ↦ f s (x' s)) volume t₀ ω :=
        (hcomp_cont.mono (Icc_subset_Ico_right
          (lt_add_of_pos_right ω hδ_pos))).intervalIntegrable_of_Icc hsol.lt.le
      have hprim_tend : Tendsto (fun τ ↦ x₀ + ∫ s in t₀..τ, f s (x' s)) (𝓝[<] ω)
          (𝓝 (x₀ + ∫ s in t₀..ω, f s (x' s))) := by
        have hpc := intervalIntegral.continuousOn_primitive_interval' hω_int_able left_mem_uIcc
        rw [uIcc_of_le hsol.lt.le] at hpc
        have hle_nhds : 𝓝[<] ω ≤ 𝓝[Icc t₀ ω] ω :=
          le_inf inf_le_left (le_principal_iff.mpr
            (mem_of_superset (Ioo_mem_nhdsLT hsol.lt) Ioo_subset_Icc_self))
        exact tendsto_const_nhds.add ((hpc ω ⟨hsol.lt.le, le_rfl⟩).tendsto.mono_left hle_nhds)
      have hx'_ω_eq : x' ω = x₀ + ∫ s in t₀..ω, f s (x' s) := by
        have hleft_lim : Tendsto x' (𝓝[<] ω) (𝓝 (x' ω)) :=
          (hx'_cont_ω.continuousWithinAt.mono Iio_subset_Iic_self).tendsto
        exact tendsto_nhds_unique hleft_lim (hprim_tend.congr' (by
          filter_upwards [Ioo_mem_nhdsLT hsol.lt] with τ hτ
          exact (hleft_int τ (Ioo_subset_Ico_self hτ)).symm))
      have hleft_d : HasDerivWithinAt x' (f ω (x' ω)) (Icc t₀ ω) ω := by
        have hprim_d : HasDerivWithinAt (fun τ ↦ x₀ + ∫ s in t₀..τ, f s (x' s))
            (f ω (x' ω)) (Icc t₀ ω) ω := by
          have hsub_int : ContinuousOn (fun s ↦ f s (x' s)) (Icc t₀ ω) :=
            hcomp_cont.mono (Icc_subset_Ico_right (lt_add_of_pos_right ω hδ_pos))
          have : Fact (ω ∈ Icc t₀ ω) := ⟨⟨hsol.lt.le, le_rfl⟩⟩
          have hd := intervalIntegral.integral_hasDerivWithinAt_right
            (s := Icc t₀ ω) (t := Icc t₀ ω) hω_int_able
            (hsub_int.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ω)
            (hsub_int ω ⟨hsol.lt.le, le_rfl⟩)
          exact hd.const_add x₀
        refine hprim_d.congr (fun τ hτ ↦ ?_) hx'_ω_eq
        rcases hτ.2.eq_or_lt with rfl | hτlt
        · exact hx'_ω_eq
        · exact hleft_int τ ⟨hτ.1, hτlt⟩
      have hright_d : HasDerivWithinAt x' (f ω (x' ω)) (Ico ω (ω + δ)) ω := by
        have hderiv_ω : HasDerivAt α (f ω (α ω)) ω := hε₂_deriv (Metric.mem_ball_self hε₂_pos)
        rw [hx'_eq_right le_rfl]
        exact (hderiv_ω.hasDerivWithinAt).congr (fun _ hu ↦ hx'_eq_right hu.1)
          (hx'_eq_right le_rfl)
      have hunion : Icc t₀ ω ∪ Ico ω (ω + δ) = Ico t₀ (ω + δ) := by
        ext u; simp only [mem_union, mem_Icc, mem_Ico]
        exact ⟨by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans_lt (lt_add_of_pos_right ω hδ_pos)⟩
          · exact ⟨hsol.lt.le.trans h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ (le_or_gt u ω).elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h.le, h2⟩)⟩
      rw [← hunion]
      exact hleft_d.union hright_d
    · have hderiv_t : HasDerivAt α (f t (α t)) t := by
        refine hε₂_deriv ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
        have hsub : t - ω < δ := by linarith [ht.2]
        exact hsub.trans_le
          ((min_le_left _ _).trans ((min_le_right _ _).trans (half_lt_self hε₂_pos).le))
      have hmem : Ioo ω (ω + δ) ∈ 𝓝[Ico t₀ (ω + δ)] t :=
        mem_nhdsWithin.mpr ⟨Ioi ω, isOpen_Ioi, hgt, fun _ hu ↦ ⟨hu.1, hu.2.2⟩⟩
      rw [hx'_eq_right hgt.le]
      exact ((hderiv_t.hasDerivWithinAt (s := Ioo ω (ω + δ))).congr
        (fun _ hu ↦ hx'_eq_right hu.1.le) (hx'_eq_right hgt.le)).mono_of_mem_nhdsWithin hmem
  exact hmax.2.2 ⟨ω + δ, x', lt_add_of_pos_right ω hδ_pos,
    by linarith [min_le_right (min (ε₁ / 2) (ε₂ / 2)) (T - ω)], hx'_sol, hx'_eq_left⟩

/-- **Trapping criterion for nonautonomous Peano solutions on `[t₀, T)`**: if `Ω` is open,
`uncurry f` is continuous on `Ω`, `(t₀, x₀) ∈ Ω`, `t₀ < T`, and every partial solution on `[t₀, ω)`
(`ω < T`) remains inside a compact subset `K ⊆ Ω` (possibly depending on `ω`), then there exists a
solution on all of `[t₀, T)`. -/
theorem exists_isNonautODESolIco_of_compact_trap_of_continuousOn [ProperSpace E]
    {f : ℝ → E → E} {Ω : Set (ℝ × E)} {t₀ T : ℝ} {x₀ : E}
    (hΩ : IsOpen Ω) (hf : ContinuousOn (uncurry f) Ω) (ht₀T : t₀ < T) (hx₀ : (t₀, x₀) ∈ Ω)
    (htrap : ∀ (ω : ℝ) (x : ℝ → E), ω < T → IsNonautODESolIco f Ω t₀ ω x₀ x →
      ∃ K : Set (ℝ × E), IsCompact K ∧ K ⊆ Ω ∧ ∀ t ∈ Ico t₀ ω, (t, x t) ∈ K) :
    ∃ x : ℝ → E, IsNonautODESolIco f Ω t₀ T x₀ x := by
  obtain ⟨ω, x, hmax⟩ := exists_maximal_isNonautODESolIco_le_of_continuousOn hΩ hf ht₀T hx₀
  rcases hmax.1.eq_or_lt with rfl | hωT
  · exact ⟨x, hmax.2.1⟩
  · obtain ⟨K, hK, hKΩ, hKtrap⟩ := htrap ω x hωT hmax.2.1
    exact absurd hmax (fun h ↦ compact_exit_of_maximal_isNonautODESolIco hΩ hf h hωT hK hKΩ hKtrap)

end CompactExit

section Witnesses

/-- **Non-vacuity witness**: nonautonomous affine ODE `x'(t) = 2 * t - x(t)` on `Ω = univ` admits a
solution on `[0, 1)` starting at `x(0) = 0`. -/
theorem exists_isNonautODESolIco_timeDep_witness :
    ∃ x : ℝ → ℝ, IsNonautODESolIco (fun t z ↦ 2 * t - z) univ 0 1 0 x :=
  exists_isNonautODESolIco_of_compact_trap_of_continuousOn isOpen_univ
    ((continuous_const.mul continuous_fst).sub continuous_snd).continuousOn zero_lt_one (mem_univ _)
    fun ω x hω hx ↦ by
      refine ⟨Icc 0 1 ×ˢ Icc (-2) 2, isCompact_Icc.prod isCompact_Icc, subset_univ _, fun t ht ↦ ?_⟩
      refine ⟨⟨ht.1, ht.2.le.trans hω.le⟩, ?_⟩
      have hsq : ∀ s ∈ Icc 0 t, (x s) ^ 2 ≤ 2 * s := by
        have hsub : Icc 0 t ⊆ Ico 0 ω := Icc_subset_Ico_right ht.2
        let g (s : ℝ) : ℝ := x s ^ 2 - 2 * s
        have hgd : ∀ s ∈ Icc 0 t,
            HasDerivWithinAt g (2 * x s * (2 * s - x s) - 2) (Icc 0 t) s := fun s hs ↦ by
          have hdx := (hx.hasDerivWithinAt (hsub hs)).mono hsub
          exact ((hdx.pow 2).sub ((hasDerivAt_id s).const_mul 2).hasDerivWithinAt).congr_deriv
            (by dsimp; ring)
        have hgnp : ∀ s ∈ Icc 0 t, 2 * x s * (2 * s - x s) - 2 ≤ 0 := fun s hs ↦ by
          have hs1 : s ≤ 1 := (hs.2.trans_lt ht.2).le.trans hω.le
          nlinarith [sq_nonneg (x s - s), sq_nonneg (s - 1), hs.1]
        have hmono : AntitoneOn g (Icc 0 t) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
            (fun s hs ↦ (hgd s hs).continuousWithinAt)
            (fun s hs ↦ (hgd s (interior_subset hs)).mono interior_subset)
            (fun s hs ↦ hgnp s (interior_subset hs))
        intro s hs
        have hle := hmono ⟨le_rfl, ht.1⟩ hs hs.1
        dsimp only [g] at hle
        rw [hx.apply_zero] at hle
        norm_num at hle
        linarith
      have hsq_le : x t ^ 2 ≤ 4 := (hsq t ⟨ht.1, le_rfl⟩).trans (by linarith [ht.2, hω])
      have habs : |x t| ≤ 2 := by nlinarith [sq_abs (x t)]
      exact abs_le.mp habs

/-- **Sharpness witness**: the Riccati equation `x'(t) = x(t)^2` with `x(0) = 1` on `Ω = univ`
admits no solution on `[0, 2)`. -/
theorem not_exists_isNonautODESolIco_riccati_two :
    ¬ ∃ x : ℝ → ℝ, IsNonautODESolIco (fun _ z ↦ z ^ 2) univ 0 2 1 x := by
  rintro ⟨x, hx⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ Ico (0 : ℝ) 2 := Icc_subset_Ico_right (by norm_num)
  have hmono : MonotoneOn x (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (hx.continuousOn.mono hsub)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hx.hasDerivAt ⟨hs.1, hs.2.trans (by norm_num)⟩).hasDerivWithinAt)
      (fun s _ ↦ sq_nonneg (x s))
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ x t := fun t ht ↦ by
    have := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    rwa [hx.apply_zero] at this
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, t + (x t)⁻¹ = 1 := fun t ht ↦ by
    let g (s : ℝ) : ℝ := s + (x s)⁻¹
    have hgd : ∀ s ∈ Icc 0 1, HasDerivWithinAt g 0 (Icc 0 1) s := fun s hs ↦ by
      have hxne : x s ≠ 0 := by linarith [hpos s hs]
      have hdx := (hx.hasDerivWithinAt (hsub hs)).mono hsub
      exact ((hasDerivAt_id s).hasDerivWithinAt.add (hdx.inv hxne)).congr_deriv (by
        field_simp [hxne]; ring)
    have hmono_g : MonotoneOn g (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun s hs ↦ (hgd s hs).continuousWithinAt)
        (fun s hs ↦ (hgd s (interior_subset hs)).mono interior_subset)
        (fun _ _ ↦ le_rfl)
    have hanti_g : AntitoneOn g (Icc 0 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun s hs ↦ (hgd s hs).continuousWithinAt)
        (fun s hs ↦ (hgd s (interior_subset hs)).mono interior_subset)
        (fun _ _ ↦ le_rfl)
    have h1 := hmono_g ⟨le_rfl, zero_le_one⟩ ht ht.1
    have h2 := hanti_g ⟨le_rfl, zero_le_one⟩ ht ht.1
    have h0 : g 0 = 1 := by simp [g, hx.apply_zero]
    linarith
  have h1 := hconst 1 ⟨zero_le_one, le_rfl⟩
  have hpos1 : 0 < x 1 := by linarith [hpos 1 ⟨zero_le_one, le_rfl⟩]
  have hinv : 0 < (x 1)⁻¹ := inv_pos.mpr hpos1
  linarith

end Witnesses

end ODE
