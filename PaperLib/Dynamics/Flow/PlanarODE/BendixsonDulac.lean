module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Topology.FilledHull

import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Green.Jordan
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.LinearAlgebra.Trace.Exchange

/-!
# Bendixson–Dulac Criterion, Invariant 2D Subspaces, and First-Integral Non-Isolation

This module formalizes planar and finite-dimensional autonomous ODE periodic-orbit criteria
under standard Lean axioms.

## Main results

1. **Simple closed periodic orbit extraction**:
   * `PaperLib.Dynamics.PlanarODE.eq_shift_of_hasDerivAt_eq`,
     `PaperLib.Dynamics.PlanarODE.vecField_ne_zero_of_nonconstant_solution`,
     `PaperLib.Dynamics.PlanarODE.exists_minimalPeriod_of_periodicOrbit`: time-shift
     uniqueness, non-stationarity, and minimal simple period $\tau > 0$.
   * `PaperLib.Dynamics.PlanarODE.filledHull_subset_of_convex`,
     `PaperLib.Dynamics.PlanarODE.volume_pos_filledHull_sdiff`: Hahn–Banach filled-hull
     containment in open convex domains and positive planar measure of the Jordan interior.
2. **Bendixson–Dulac criteria**:
   * `PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_complex`,
     `PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_prod` (with `_of_lt_zero` and
     `_of_pos` specializations): Bendixson–Dulac nonexistence of nonconstant periodic orbits on
     open convex subsets of $\mathbb{C}$ and $\mathbb{R} \times \mathbb{R}$.
   * `PaperLib.Dynamics.PlanarODE.trace_fderiv_pi_eq_sum`,
     `PaperLib.Dynamics.PlanarODE.trace_fderiv_complex_eq`,
     `PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_subspace2D_of_trace`,
     `PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_subspace2D` (with strict
     variants): Bendixson–Dulac criterion for vector fields valued in a $2$-dimensional subspace.
3. **Strict Lyapunov and first-integral non-isolation criteria**:
   * `PaperLib.Dynamics.PlanarODE.not_periodic_of_strict_lyapunov`,
     `PaperLib.Dynamics.PlanarODE.const_along_orbit_of_first_integral`,
     `PaperLib.Dynamics.PlanarODE.exists_periodicOrbit_on_compact_levelSet`,
     `PaperLib.Dynamics.PlanarODE.not_isolated_of_tendsto_periodicOrbit`,
     `PaperLib.Dynamics.PlanarODE.not_isolated_of_first_integral_regular`,
     `PaperLib.Dynamics.PlanarODE.global_center_of_coercive_first_integral`.
4. **Benchmark witnesses**: `PaperLib.Dynamics.PlanarODE.linearSink_no_periodicOrbit`,
   `PaperLib.Dynamics.PlanarODE.harmonicOscillator_global_center`,
   `PaperLib.Dynamics.PlanarODE.radialSink_not_periodic`.

## References

* L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer, 2001,
  DOI: `10.1007/978-1-4613-0003-8`.
* F. Dumortier, J. Llibre, and J. C. Artés, *Qualitative Theory of Planar Differential Systems*,
  Springer, 2006, DOI: `10.1007/978-3-540-32902-2`.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Springer, 1983, DOI: `10.1007/978-1-4612-1140-2`.
* Murad Banaji, Balázs Boros, Josef Hofbauer, *Oscillations in three-reaction quadratic
  mass-action systems*, arXiv:2304.02303 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology

namespace PaperLib.Dynamics.PlanarODE

/-! ### 1. Simple closed periodic orbit extraction and planar topology -/

section OrbitExtraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-shift uniqueness for global solutions of a $C^1$ autonomous vector field on an open
set $U \subseteq E$: if two solutions in $U$ meet, they agree up to a time shift for all
$t \in \mathbb{R}$. -/
theorem eq_shift_of_hasDerivAt_eq {U : Set E} {V : E → E} {γ₁ γ₂ : ℝ → E} {t₁ t₂ : ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U)
    (hγ₁U : ∀ t, γ₁ t ∈ U) (hγ₁ : ∀ t, HasDerivAt γ₁ (V (γ₁ t)) t)
    (hγ₂ : ∀ t, HasDerivAt γ₂ (V (γ₂ t)) t) (heq : γ₁ t₁ = γ₂ t₂) :
    ∀ t : ℝ, γ₁ (t + t₁) = γ₂ (t + t₂) := by
  let S : Set ℝ := {t : ℝ | γ₁ (t + t₁) = γ₂ (t + t₂)}
  have hc₁ : Continuous γ₁ := continuous_iff_continuousAt.mpr fun t ↦ (hγ₁ t).continuousAt
  have hc₂ : Continuous γ₂ := continuous_iff_continuousAt.mpr fun t ↦ (hγ₂ t).continuousAt
  have hclosed : IsClosed S := isClosed_eq (hc₁.comp (continuous_add_const t₁))
    (hc₂.comp (continuous_add_const t₂))
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨K, nb, hnb, hLip⟩ :=
      (hV.contDiffAt (hU.mem_nhds (hγ₁U (s + t₁)))).exists_lipschitzOnWith
    have hpre₁ : (fun t ↦ γ₁ (t + t₁)) ⁻¹' nb ∈ 𝓝 s :=
      (hc₁.comp (continuous_add_const t₁)).continuousAt.preimage_mem_nhds hnb
    have hpre₂ : (fun t ↦ γ₂ (t + t₂)) ⁻¹' nb ∈ 𝓝 s :=
      (hc₂.comp (continuous_add_const t₂)).continuousAt.preimage_mem_nhds
        (by simpa [S] using hs ▸ hnb)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hpre₁ hpre₂)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds s hε) ?_
    rw [Real.ball_eq_Ioo] at hball ⊢
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ y ↦ V y) (s := fun _ ↦ nb)
      (a := s - ε) (b := s + ε) (t₀ := s) (K := K) (fun _ _ ↦ hLip)
      ⟨by linarith, by linarith⟩ ?_ ?_ hs
    · exact fun t ht ↦ ⟨by simpa [Function.comp_def] using
        (hγ₁ (t + t₁)).scomp t ((hasDerivAt_id t).add_const t₁), (hball ht).1⟩
    · exact fun t ht ↦ ⟨by simpa [Function.comp_def] using
        (hγ₂ (t + t₂)).scomp t ((hasDerivAt_id t).add_const t₂), (hball ht).2⟩
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, by simpa [S] using heq⟩
  exact fun t ↦ show t ∈ S from hS ▸ mem_univ t

/-- Every nonconstant global solution of a $C^1$ autonomous ODE in an open set $U$ is everywhere
non-stationary ($V(\gamma(t)) \ne 0$). -/
theorem vecField_ne_zero_of_nonconstant_solution {U : Set E} {V : E → E} {γ : ℝ → E}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U)
    (hγU : ∀ t, γ t ∈ U) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hnc : ¬ ∃ c, ∀ t, γ t = c) :
    ∀ t : ℝ, V (γ t) ≠ 0 := by
  intro t₀ hzero
  let c : E := γ t₀
  have hshift := eq_shift_of_hasDerivAt_eq (γ₂ := fun _ ↦ c) hU hV hγU hγ
    (fun t ↦ by simpa [c, hzero] using hasDerivAt_const t c) (t₁ := t₀) (t₂ := 0) rfl
  exact hnc ⟨c, fun t ↦ by simpa using hshift (t - t₀)⟩

/-- A nonconstant periodic solution $\gamma$ of a $C^1$ autonomous ODE in an open set $U$
possesses a minimal positive period $\tau > 0$ such that $\gamma$ is periodic of period $\tau$ and
injective on $[0, \tau)$. -/
theorem exists_minimalPeriod_of_periodicOrbit {U : Set E} {V : E → E} {γ : ℝ → E} {T : ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U)
    (hγU : ∀ t, γ t ∈ U) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hper : Function.Periodic γ T) (hT : 0 < T) (hnc : ¬ ∃ c, ∀ t, γ t = c) :
    ∃ τ > 0, Function.Periodic γ τ ∧ Set.InjOn γ (Set.Ico 0 τ) := by
  have hper_iff (p : ℝ) : Function.Periodic γ p ↔ γ p = γ 0 :=
    ⟨fun hp ↦ by simpa using hp 0, fun heq t ↦ by
      simpa using eq_shift_of_hasDerivAt_eq hU hV hγU hγ hγ heq t⟩
  let G : AddSubgroup ℝ :=
    { carrier := {p : ℝ | Function.Periodic γ p}
      zero_mem' := fun t ↦ by simp
      add_mem' := fun {a b} ha hb t ↦ by rw [← add_assoc, hb (t + a), ha t]
      neg_mem' := fun {a} ha t ↦ by simpa [sub_eq_add_neg] using (ha (t - a)).symm }
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hG_closed : IsClosed (G : Set ℝ) :=
    (show (G : Set ℝ) = γ ⁻¹' {γ 0} from Set.ext hper_iff) ▸ isClosed_singleton.preimage hc
  have hG_ne_bot : G ≠ ⊥ := fun hbot ↦ by
    have hmem : T ∈ G := hper; rw [hbot, AddSubgroup.mem_bot] at hmem; exact hT.ne' hmem
  have hG_ne_top : G ≠ ⊤ := fun htop ↦ hnc ⟨γ 0, fun t ↦
    have hmem : t ∈ G := by rw [htop]; exact AddSubgroup.mem_top t
    (hper_iff t).mp hmem⟩
  obtain ⟨τ, hτ_least⟩ : ∃ τ : ℝ, IsLeast {p : ℝ | p ∈ G ∧ 0 < p} τ := by
    by_contra hnone
    have huniv : (G : Set ℝ) = Set.univ := by
      rw [← hG_closed.closure_eq, (AddSubgroup.dense_of_no_min G hG_ne_bot hnone).closure_eq]
    exact hG_ne_top (AddSubgroup.ext_iff.mpr fun x ↦ by simp [← SetLike.mem_coe, huniv])
  refine ⟨τ, hτ_least.1.2, hτ_least.1.1, fun t₁ ht₁ t₂ ht₂ hval ↦ ?_⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hmem : t₂ - t₁ ∈ G := fun s ↦ by
      have hs := eq_shift_of_hasDerivAt_eq hU hV hγU hγ hγ hval (s - t₁)
      simpa [show s - t₁ + t₂ = s + (t₂ - t₁) by ring, sub_add_cancel] using hs.symm
    linarith [hτ_least.2 ⟨hmem, sub_pos.mpr hlt⟩, ht₁.1, ht₂.2]
  · rfl
  · have hmem : t₁ - t₂ ∈ G := fun s ↦ by
      have hs := eq_shift_of_hasDerivAt_eq hU hV hγU hγ hγ hval.symm (s - t₂)
      simpa [show s - t₂ + t₁ = s + (t₁ - t₂) by ring, sub_add_cancel] using hs.symm
    linarith [hτ_least.2 ⟨hmem, sub_pos.mpr hgt⟩, ht₂.1, ht₁.2]

/-- In any nontrivial real normed space $E$, the filled hull of a subset $K$ of an open convex set
$U \subseteq E$ stays inside $U$. -/
theorem filledHull_subset_of_convex {U K : Set E} [Nontrivial E]
    (hU : IsOpen U) (hUc : Convex ℝ U) (hKU : K ⊆ U) :
    TauCeti.filledHull K ⊆ U := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · rw [TauCeti.filledHull_empty]
    exact empty_subset U
  intro z hz
  by_contra hzU
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hUc hU hzU
  let H : Set E := {w : E | φ z ≤ φ w}
  have hsub : H ⊆ connectedComponentIn Kᶜ z :=
    (convex_halfSpace_ge φ.toLinearMap.isLinear (φ z)).isPreconnected.subset_connectedComponentIn
      (show φ z ≤ φ z from le_rfl) fun w hw hwK ↦ not_lt.mpr hw (hφ w (hKU hwK))
  have hφne : (φ : E →ₗ[ℝ] ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := hφ k₀ (hKU hk₀)
    have h0k : φ k₀ = 0 := (LinearMap.congr_fun h0 k₀).trans (LinearMap.zero_apply k₀)
    have h0z : φ z = 0 := (LinearMap.congr_fun h0 z).trans (LinearMap.zero_apply z)
    linarith
  obtain ⟨R, hR⟩ := (φ.lipschitzWith.isBounded_image
    ((TauCeti.mem_filledHull_iff.mp hz).subset hsub)).bddAbove
  obtain ⟨w, hw⟩ := LinearMap.surjective_iff_ne_zero.mpr hφne (max (φ z) R + 1)
  have hwR : φ w ≤ R := hR ⟨w, show φ z ≤ φ w from hw ▸ le_add_of_le_of_nonneg
    (le_max_left _ _) zero_le_one, rfl⟩
  change φ w = max (φ z) R + 1 at hw
  linarith [hw, hwR, le_max_right (φ z) R]

/-- The bounded inside `TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` of a simple closed
absolutely continuous curve $\gamma$ on $[a, b]$ ($a < b$) has strictly positive Lebesgue
measure. -/
theorem volume_pos_filledHull_sdiff {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) :
    0 < volume (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) := by
  have hopen : IsOpen (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hne : (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).Nonempty := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h1 | hn1
    · exact (TauCeti.Contour.jordanSign_eq_one_iff.mp h1).1
    · exact (TauCeti.Contour.jordanSign_eq_neg_one_iff.mp hn1).1
  exact hopen.measure_pos volume hne

end OrbitExtraction

/-! ### 2. Bendixson–Dulac criteria on $\mathbb{C}$, $\mathbb{R} \times \mathbb{R}$,
and 2D subspaces -/

section BendixsonDulac

/-- Core Bendixson–Dulac theorem in $\mathbb{C}$ for the nonpositive/strict-dense branch. -/
private theorem bendixson_dulac_no_periodicOrbit_complex_nonpos {U : Set ℂ} {V : ℂ → ℂ}
    {ρ : ℂ → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hnonpos : ∀ z ∈ U,
      fderiv ℝ (fun w ↦ (ρ w • V w).re) z 1 +
        fderiv ℝ (fun w ↦ (ρ w • V w).im) z Complex.I ≤ 0)
    (hdense : ∀ z ∈ U, ∀ r > 0, ∃ w ∈ Metric.ball z r ∩ U,
      fderiv ℝ (fun w ↦ (ρ w • V w).re) w 1 +
        fderiv ℝ (fun w ↦ (ρ w • V w).im) w Complex.I < 0) :
    ¬ ∃ (γ : ℝ → ℂ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
  rintro ⟨γ, T, hT, hper, hnc, hγU, hγ⟩
  obtain ⟨τ, hτ, hperτ, hinj⟩ :=
    exists_minimalPeriod_of_periodicOrbit hU hV hγU hγ hper hT hnc
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hγ t).differentiableAt, by
      have hderiv : deriv γ = fun t ↦ V (γ t) := funext fun t ↦ (hγ t).deriv
      rw [hderiv]
      exact hV.continuousOn.comp_continuous
        (continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt) hγU⟩
  have hAC : AbsolutelyContinuousOnInterval γ 0 τ :=
    hγ_cd.contDiffOn.absolutelyContinuousOnInterval
  have hclosed : γ 0 = γ τ := by simpa using (hperτ 0).symm
  let C : Set ℂ := γ '' uIcc 0 τ
  let D : Set ℂ := TauCeti.filledHull C \ C
  have hregion : TauCeti.filledHull C ⊆ U :=
    filledHull_subset_of_convex hU hUc fun _ ⟨t, _, ht⟩ ↦ ht ▸ hγU t
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  let X : ℂ → ℝ := fun w ↦ (ρ w • V w).re
  let Y : ℂ → ℝ := fun w ↦ (ρ w • V w).im
  have hF : ContDiffOn ℝ 1 (fun w ↦ ρ w • V w) U := hρ.smul hV
  have hX : ContDiffOn ℝ 1 X U := Complex.reCLM.contDiff.comp_contDiffOn hF
  have hY : ContDiffOn ℝ 1 Y U := Complex.imCLM.contDiff.comp_contDiffOn hF
  obtain ⟨-, hint, hgreen⟩ :=
    TauCeti.Green.green_ac_flux_jordan hτ hAC hclosed hinj hU hregion hX hY
  have hzero (t : ℝ) : X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0 := by
    rw [(hγ t).deriv]
    simp only [X, Y, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_im, add_zero]
    ring
  have hsign : (TauCeti.Contour.jordanSign γ 0 τ : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (hAC.jordanSign_ne_zero hτ hclosed hinj)
  have hint_zero : (∫ z in D, fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) = 0 := by
    have hlhs : (∫ t in (0 : ℝ)..τ, X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) = 0 := by
      simp only [hzero, intervalIntegral.integral_zero]
    exact (mul_eq_zero.mp (by simpa [D, C] using hgreen.symm.trans hlhs)).resolve_left hsign
  have hD_open : IsOpen D :=
    (isCompact_uIcc.image_of_continuousOn hAC.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hD_ne : D.Nonempty := by
    rcases hAC.jordanSign_eq_one_or_neg_one hτ hclosed hinj with h1 | hn1
    · exact (TauCeti.Contour.jordanSign_eq_one_iff.mp h1).1
    · exact (TauCeti.Contour.jordanSign_eq_neg_one_iff.mp hn1).1
  obtain ⟨z₀, hz₀⟩ := hD_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD_open z₀ hz₀
  obtain ⟨w, hw, hlt⟩ := hdense z₀ (hDU hz₀) r hr
  let divF : ℂ → ℝ := fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I
  have hdiv_cont : ContinuousOn divF U :=
    ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_continuousOn
      (hX.continuousOn_fderiv_of_isOpen hU le_rfl)).add
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn
        (hY.continuousOn_fderiv_of_isOpen hU le_rfl))
  have hS_open : IsOpen (D ∩ Function.support (fun z ↦ -divF z)) := by
    have heq : D ∩ Function.support (fun z ↦ -divF z) = D ∩ (U ∩ divF ⁻¹' {0}ᶜ) := by
      ext z
      simp only [mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero, mem_preimage,
        mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨h.1, hDU h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    exact heq ▸ hD_open.inter (hdiv_cont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl)
  have hmeas_pos : 0 < (volume.restrict D) (Function.support (fun z ↦ -divF z)) := by
    rw [Measure.restrict_apply' hD_open.measurableSet, inter_comm]
    refine hS_open.measure_pos volume ⟨w, hball hw.1, ?_⟩
    rw [Function.mem_support, ne_eq, neg_eq_zero]
    exact hlt.ne
  have hpos : 0 < ∫ z in D, -divF z := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ hint.neg).mpr hmeas_pos
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
    exact neg_nonneg.mpr (hnonpos z (hDU hz))
  have hneg_int : (∫ z in D, -divF z) = 0 := by rw [integral_neg]; simpa [divF] using hint_zero
  linarith

/-- **Bendixson–Dulac Criterion on $\mathbb{C}$:** if $U \subseteq \mathbb{C}$ is open and convex,
$V \colon \mathbb{C} \to \mathbb{C}$ and $\rho \colon \mathbb{C} \to \mathbb{R}$ are $C^1$ on
$U$, and the divergence of $\rho V$ has constant sign on $U$ while being strictly nonzero on a dense
subset of $U$, then $V$ admits no nonconstant periodic solution in $U$. -/
theorem bendixson_dulac_no_periodicOrbit_complex {U : Set ℂ} {V : ℂ → ℂ} {ρ : ℂ → ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hdiv :
      ((∀ z ∈ U,
          fderiv ℝ (fun w ↦ (ρ w • V w).re) z 1 +
            fderiv ℝ (fun w ↦ (ρ w • V w).im) z Complex.I ≤ 0) ∧
        (∀ z ∈ U, ∀ r > 0, ∃ w ∈ Metric.ball z r ∩ U,
          fderiv ℝ (fun w ↦ (ρ w • V w).re) w 1 +
            fderiv ℝ (fun w ↦ (ρ w • V w).im) w Complex.I < 0)) ∨
      ((∀ z ∈ U,
          0 ≤ fderiv ℝ (fun w ↦ (ρ w • V w).re) z 1 +
            fderiv ℝ (fun w ↦ (ρ w • V w).im) z Complex.I) ∧
        (∀ z ∈ U, ∀ r > 0, ∃ w ∈ Metric.ball z r ∩ U,
          0 < fderiv ℝ (fun w ↦ (ρ w • V w).re) w 1 +
            fderiv ℝ (fun w ↦ (ρ w • V w).im) w Complex.I))) :
    ¬ ∃ (γ : ℝ → ℂ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
  rcases hdiv with ⟨hnonpos, hdense⟩ | ⟨hnonneg, hdense⟩
  · exact bendixson_dulac_no_periodicOrbit_complex_nonpos hU hUc hV hρ hnonpos hdense
  · have hneg_re (z : ℂ) :
        fderiv ℝ (fun w ↦ ((-ρ) w • V w).re) z 1 = -fderiv ℝ (fun w ↦ (ρ w • V w).re) z 1 := by
      rw [show (fun w ↦ ((-ρ) w • V w).re) = -(fun w ↦ (ρ w • V w).re) from
        funext fun w ↦ by simp [neg_smul], fderiv_neg, neg_apply]
    have hneg_im (z : ℂ) : fderiv ℝ (fun w ↦ ((-ρ) w • V w).im) z Complex.I =
        -fderiv ℝ (fun w ↦ (ρ w • V w).im) z Complex.I := by
      rw [show (fun w ↦ ((-ρ) w • V w).im) = -(fun w ↦ (ρ w • V w).im) from
        funext fun w ↦ by simp [neg_smul], fderiv_neg, neg_apply]
    refine bendixson_dulac_no_periodicOrbit_complex_nonpos hU hUc hV hρ.neg
      (fun z hz ↦ by
        change fderiv ℝ (fun w ↦ ((-ρ) w • V w).re) z 1 +
          fderiv ℝ (fun w ↦ ((-ρ) w • V w).im) z Complex.I ≤ 0
        rw [hneg_re z, hneg_im z]; linarith [hnonneg z hz])
      (fun z hz r hr ↦ by
        obtain ⟨w, hw, hpos⟩ := hdense z hz r hr
        refine ⟨w, hw, ?_⟩
        change fderiv ℝ (fun w ↦ ((-ρ) w • V w).re) w 1 +
          fderiv ℝ (fun w ↦ ((-ρ) w • V w).im) w Complex.I < 0
        rw [hneg_re w, hneg_im w]; linarith)

/-- Strict negative-divergence specialization of
`PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_complex`. -/
theorem bendixson_dulac_no_periodicOrbit_complex_of_lt_zero {U : Set ℂ} {V : ℂ → ℂ} {ρ : ℂ → ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hlt : ∀ z ∈ U,
      fderiv ℝ (fun w ↦ (ρ w • V w).re) z 1 +
        fderiv ℝ (fun w ↦ (ρ w • V w).im) z Complex.I < 0) :
    ¬ ∃ (γ : ℝ → ℂ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) :=
  bendixson_dulac_no_periodicOrbit_complex hU hUc hV hρ
    (Or.inl ⟨fun z hz ↦ (hlt z hz).le,
      fun z hz _ hr ↦ ⟨z, ⟨Metric.mem_ball_self hr, hz⟩, hlt z hz⟩⟩)

/-- Strict positive-divergence specialization of
`PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_complex`. -/
theorem bendixson_dulac_no_periodicOrbit_complex_of_pos {U : Set ℂ} {V : ℂ → ℂ} {ρ : ℂ → ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hpos : ∀ z ∈ U,
      0 < fderiv ℝ (fun w ↦ (ρ w • V w).re) z 1 +
        fderiv ℝ (fun w ↦ (ρ w • V w).im) z Complex.I) :
    ¬ ∃ (γ : ℝ → ℂ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) :=
  bendixson_dulac_no_periodicOrbit_complex hU hUc hV hρ
    (Or.inr ⟨fun z hz ↦ (hpos z hz).le,
      fun z hz _ hr ↦ ⟨z, ⟨Metric.mem_ball_self hr, hz⟩, hpos z hz⟩⟩)

/-- **Bendixson–Dulac Criterion on $\mathbb{R} \times \mathbb{R}$:** transported from $\mathbb{C}$
along `Complex.equivRealProdCLM`. -/
theorem bendixson_dulac_no_periodicOrbit_prod {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ}
    {ρ : ℝ × ℝ → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hdiv :
      ((∀ x ∈ U,
          fderiv ℝ (fun p ↦ (ρ p • V p).1) x (1, 0) +
            fderiv ℝ (fun p ↦ (ρ p • V p).2) x (0, 1) ≤ 0) ∧
        (∀ x ∈ U, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ U,
          fderiv ℝ (fun p ↦ (ρ p • V p).1) y (1, 0) +
            fderiv ℝ (fun p ↦ (ρ p • V p).2) y (0, 1) < 0)) ∨
      ((∀ x ∈ U,
          0 ≤ fderiv ℝ (fun p ↦ (ρ p • V p).1) x (1, 0) +
            fderiv ℝ (fun p ↦ (ρ p • V p).2) x (0, 1)) ∧
        (∀ x ∈ U, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ U,
          0 < fderiv ℝ (fun p ↦ (ρ p • V p).1) y (1, 0) +
            fderiv ℝ (fun p ↦ (ρ p • V p).2) y (0, 1)))) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let U' : Set ℂ := e ⁻¹' U
  let V' : ℂ → ℂ := fun z ↦ e.symm (V (e z))
  let ρ' : ℂ → ℝ := fun z ↦ ρ (e z)
  have hU' : IsOpen U' := hU.preimage e.continuous
  have hUc' : Convex ℝ U' := hUc.linear_preimage e.toLinearMap
  have hV' : ContDiffOn ℝ 1 V' U' :=
    e.symm.contDiff.comp_contDiffOn (hV.comp e.contDiff.contDiffOn fun _ hz ↦ hz)
  have hρ' : ContDiffOn ℝ 1 ρ' U' := hρ.comp e.contDiff.contDiffOn fun _ hz ↦ hz
  have hF : ContDiffOn ℝ 1 (fun p ↦ ρ p • V p) U := hρ.smul hV
  have hdiv_eq (z : ℂ) (hz : z ∈ U') :
      fderiv ℝ (fun w ↦ (ρ' w • V' w).re) z 1 +
        fderiv ℝ (fun w ↦ (ρ' w • V' w).im) z Complex.I =
      fderiv ℝ (fun p ↦ (ρ p • V p).1) (e z) (1, 0) +
        fderiv ℝ (fun p ↦ (ρ p • V p).2) (e z) (0, 1) := by
    have hcomp₁ : (fun w ↦ (ρ' w • V' w).re) = (fun p ↦ (ρ p • V p).1) ∘ e :=
      funext fun w ↦ by rw [← show e.symm (ρ (e w) • V (e w)) = ρ' w • V' w by
        simp [ρ', V', map_smul]]; rfl
    have hcomp₂ : (fun w ↦ (ρ' w • V' w).im) = (fun p ↦ (ρ p • V p).2) ∘ e :=
      funext fun w ↦ by rw [← show e.symm (ρ (e w) • V (e w)) = ρ' w • V' w by
        simp [ρ', V', map_smul]]; rfl
    have hd₁ : DifferentiableAt ℝ (fun p ↦ (ρ p • V p).1) (e z) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn hF).differentiableOn
        one_ne_zero (e z) hz).differentiableAt (hU.mem_nhds hz)
    have hd₂ : DifferentiableAt ℝ (fun p ↦ (ρ p • V p).2) (e z) :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hF).differentiableOn
        one_ne_zero (e z) hz).differentiableAt (hU.mem_nhds hz)
    have h1 := (hd₁.hasFDerivAt.comp z e.hasFDerivAt).fderiv
    have h2 := (hd₂.hasFDerivAt.comp z e.hasFDerivAt).fderiv
    rw [← hcomp₁] at h1; rw [← hcomp₂] at h2
    rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      show (e : ℂ →L[ℝ] ℝ × ℝ) 1 = (1, 0) by simp [e],
      show (e : ℂ →L[ℝ] ℝ × ℝ) Complex.I = (0, 1) by simp [e]]
  have hball_pre (z : ℂ) {r : ℝ} (hr : 0 < r) :
      ∃ δ > 0, ∀ y ∈ Metric.ball (e z) δ, e.symm y ∈ Metric.ball z r :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage e.symm.continuous) (e z) (by simp [hr])
  have hdiv' :
      ((∀ z ∈ U',
          fderiv ℝ (fun w ↦ (ρ' w • V' w).re) z 1 +
            fderiv ℝ (fun w ↦ (ρ' w • V' w).im) z Complex.I ≤ 0) ∧
        (∀ z ∈ U', ∀ r > 0, ∃ w ∈ Metric.ball z r ∩ U',
          fderiv ℝ (fun w ↦ (ρ' w • V' w).re) w 1 +
            fderiv ℝ (fun w ↦ (ρ' w • V' w).im) w Complex.I < 0)) ∨
      ((∀ z ∈ U',
          0 ≤ fderiv ℝ (fun w ↦ (ρ' w • V' w).re) z 1 +
            fderiv ℝ (fun w ↦ (ρ' w • V' w).im) z Complex.I) ∧
        (∀ z ∈ U', ∀ r > 0, ∃ w ∈ Metric.ball z r ∩ U',
          0 < fderiv ℝ (fun w ↦ (ρ' w • V' w).re) w 1 +
            fderiv ℝ (fun w ↦ (ρ' w • V' w).im) w Complex.I)) := by
    rcases hdiv with ⟨hnonpos, hdense⟩ | ⟨hnonneg, hdense⟩
    · refine Or.inl ⟨fun z hz ↦ (hdiv_eq z hz).symm ▸ hnonpos (e z) hz, fun z hz r hr ↦ ?_⟩
      obtain ⟨δ, hδ, hsub⟩ := hball_pre z hr
      obtain ⟨y, hy, hlt⟩ := hdense (e z) hz δ hδ
      have hew : e.symm y ∈ U' := by simpa [U'] using hy.2
      exact ⟨e.symm y, ⟨hsub y hy.1, hew⟩, by rw [hdiv_eq (e.symm y) hew]; simpa [e] using hlt⟩
    · refine Or.inr ⟨fun z hz ↦ (hdiv_eq z hz).symm ▸ hnonneg (e z) hz, fun z hz r hr ↦ ?_⟩
      obtain ⟨δ, hδ, hsub⟩ := hball_pre z hr
      obtain ⟨y, hy, hlt⟩ := hdense (e z) hz δ hδ
      have hew : e.symm y ∈ U' := by simpa [U'] using hy.2
      exact ⟨e.symm y, ⟨hsub y hy.1, hew⟩, by rw [hdiv_eq (e.symm y) hew]; simpa [e] using hlt⟩
  rintro ⟨γ, T, hT, hper, hnc, hγU, hγ⟩
  refine bendixson_dulac_no_periodicOrbit_complex hU' hUc' hV' hρ' hdiv'
    ⟨fun t ↦ e.symm (γ t), T, hT, fun t ↦ by simp [hper t], ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rintro ⟨c, hc⟩; exact hnc ⟨e c, fun t ↦ by simpa using congrArg e (hc t)⟩
  · simpa [U'] using hγU t
  · change HasDerivAt (fun t ↦ e.symm (γ t)) (V' (e.symm (γ t))) t
    simpa [V', Function.comp_def] using e.symm.hasFDerivAt.comp_hasDerivAt t (hγ t)

/-- Strict negative-divergence specialization of
`PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_prod`. -/
theorem bendixson_dulac_no_periodicOrbit_prod_of_lt_zero {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ}
    {ρ : ℝ × ℝ → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hlt : ∀ x ∈ U,
      fderiv ℝ (fun p ↦ (ρ p • V p).1) x (1, 0) +
        fderiv ℝ (fun p ↦ (ρ p • V p).2) x (0, 1) < 0) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) :=
  bendixson_dulac_no_periodicOrbit_prod hU hUc hV hρ
    (Or.inl ⟨fun x hx ↦ (hlt x hx).le,
      fun x hx _ hr ↦ ⟨x, ⟨Metric.mem_ball_self hr, hx⟩, hlt x hx⟩⟩)

/-- Strict positive-divergence specialization of
`PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_prod`. -/
theorem bendixson_dulac_no_periodicOrbit_prod_of_pos {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ}
    {ρ : ℝ × ℝ → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hpos : ∀ x ∈ U,
      0 < fderiv ℝ (fun p ↦ (ρ p • V p).1) x (1, 0) +
        fderiv ℝ (fun p ↦ (ρ p • V p).2) x (0, 1)) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) :=
  bendixson_dulac_no_periodicOrbit_prod hU hUc hV hρ
    (Or.inr ⟨fun x hx ↦ (hpos x hx).le,
      fun x hx _ hr ↦ ⟨x, ⟨Metric.mem_ball_self hr, hx⟩, hpos x hx⟩⟩)

/-! ### 2c. Li (1995) 2D invariant-subspace Bendixson–Dulac theorem -/

section Subspace2D

/-- The trace of $\mathrm{d}F_x$ on $\mathbb{R}^n$ equals the coordinate divergence sum
$\sum_{i} \partial_i F_i(x)$. -/
theorem trace_fderiv_pi_eq_sum {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F x) :
    LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ F x).toLinearMap =
      ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1) := by
  classical
  let b := Pi.basisFun ℝ (Fin n)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : HasFDerivAt (fun y ↦ F y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp (fderiv ℝ F x)) x := by
    change HasFDerivAt ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) ∘ F) _ x
    exact (ContinuousLinearMap.proj i).hasFDerivAt.comp x hF.hasFDerivAt
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    ContinuousLinearMap.coe_coe, hproj.fderiv]
  rfl

/-- The trace of $\mathrm{d}F_z$ on $\mathbb{C}$ equals $\partial_x (\mathrm{Re}\,F)(z) +
\partial_y (\mathrm{Im}\,F)(z)$. -/
theorem trace_fderiv_complex_eq {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    LinearMap.trace ℝ ℂ (fderiv ℝ F z).toLinearMap =
      fderiv ℝ (fun w ↦ (F w).re) z 1 + fderiv ℝ (fun w ↦ (F w).im) z Complex.I := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace, Fin.sum_univ_two]
  have hre : HasFDerivAt (fun w ↦ (F w).re) (Complex.reCLM.comp (fderiv ℝ F z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hF.hasFDerivAt
  have him : HasFDerivAt (fun w ↦ (F w).im) (Complex.imCLM.comp (fderiv ℝ F z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hF.hasFDerivAt
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr,
    Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe,
    hre.fderiv, him.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply]

/-- **2D Invariant Subspace Bendixson–Dulac Criterion (general finite-dimensional trace form):**
if $W \subseteq E$ is open and convex, $S \le E$ has dimension $2$, $V$ is $C^1$ on $W$ with
$V(W) \subseteq S$, $\rho$ is $C^1$ on $W$, and $\mathrm{tr}(\mathrm{d}(\rho V)_x)$ has constant
sign on $W$ while being strictly nonzero on every open subset of every affine slice
$(x_0 + S) \cap W$, then $V$ admits no nonconstant periodic solution in $W$. -/
theorem bendixson_dulac_no_periodicOrbit_subspace2D_of_trace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Set E} {S : Submodule ℝ E} {V : E → E} {ρ : E → ℝ}
    (hW : IsOpen W) (hWc : Convex ℝ W) (hSdim : Module.finrank ℝ S = 2)
    (hV : ContDiffOn ℝ 1 V W) (hVS : ∀ x ∈ W, V x ∈ S) (hρ : ContDiffOn ℝ 1 ρ W)
    (hdiv :
      ((∀ x ∈ W, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • V y) x).toLinearMap ≤ 0) ∧
        (∀ x ∈ W, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ W,
          y - x ∈ S ∧ LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • V y) y).toLinearMap < 0)) ∨
      ((∀ x ∈ W, 0 ≤ LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • V y) x).toLinearMap) ∧
        (∀ x ∈ W, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ W,
          y - x ∈ S ∧ 0 < LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • V y) y).toLinearMap))) :
    ¬ ∃ (γ : ℝ → E) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ W) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
  rintro ⟨γ, T, hT, hper, hnc, hγW, hγ⟩
  obtain ⟨C, hSC⟩ := S.exists_isCompl
  let π : E →L[ℝ] S := (S.projectionOnto C hSC).toContinuousLinearMap
  have hπ_coe (s : S) : π (s : E) = s := S.projectionOnto_apply_left hSC s
  let x₀ : E := γ 0
  have hx₀S : ∀ t : ℝ, γ t - x₀ ∈ S := by
    let p : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - S.subtypeL.comp π
    have hpS (s : E) (hs : s ∈ S) : p s = 0 := by simp [p, hπ_coe ⟨s, hs⟩]
    have hconst (t : ℝ) : p (γ t - x₀) = 0 := by
      have hd (r : ℝ) : HasDerivAt (fun u ↦ p (γ u - x₀)) 0 r := by
        have h0 := p.hasFDerivAt.comp_hasDerivAt r ((hγ r).sub_const x₀)
        rwa [Function.comp_def, hpS _ (hVS (γ r) (hγW r))] at h0
      simpa [x₀] using is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
        (fun r ↦ (hd r).deriv) t 0
    intro t
    have ht := hconst t
    simp only [p, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, sub_eq_zero] at ht
    rw [ht]; exact (π (γ t - x₀)).property
  let eL : ℂ ≃ₗ[ℝ] S :=
    LinearEquiv.ofFinrankEq ℂ S (by rw [Complex.finrank_real_complex, hSdim])
  let eS : ℂ ≃L[ℝ] S :=
    { toLinearEquiv := eL
      continuous_toFun := eL.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eL.symm.toLinearMap.continuous_of_finiteDimensional }
  let ι : ℂ →L[ℝ] E := S.subtypeL.comp eS.toContinuousLinearMap
  let ψ : ℂ → E := fun z ↦ x₀ + ι z
  let U : Set ℂ := ψ ⁻¹' W
  let V_c : ℂ → ℂ := fun z ↦ eS.symm (π (V (ψ z)))
  let ρ_c : ℂ → ℝ := fun z ↦ ρ (ψ z)
  have hU : IsOpen U := hW.preimage (continuous_const.add ι.continuous)
  have hUc : Convex ℝ U :=
    hWc.affine_preimage (AffineMap.mk (fun z ↦ x₀ + ι z) ι.toLinearMap fun _ _ ↦ by simp; abel)
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_const.add ι.contDiff
  have hV_c : ContDiffOn ℝ 1 V_c U :=
    (eS.symm.toContinuousLinearMap.comp π).contDiff.comp_contDiffOn
      (hV.comp hψ_cd.contDiffOn fun _ hz ↦ hz)
  have hρ_c : ContDiffOn ℝ 1 ρ_c U := hρ.comp hψ_cd.contDiffOn fun _ hz ↦ hz
  let F : E → E := fun y ↦ ρ y • V y
  let F_c : ℂ → ℂ := fun z ↦ ρ_c z • V_c z
  have hF_cd : ContDiffOn ℝ 1 F W := hρ.smul hV
  have hF_c_cd : ContDiffOn ℝ 1 F_c U := hρ_c.smul hV_c
  have hFS : ∀ y ∈ W, F y ∈ S := fun y hy ↦ S.smul_mem (ρ y) (hVS y hy)
  have htrace_eq (z : ℂ) (hz : z ∈ U) :
      fderiv ℝ (fun w ↦ (F_c w).re) z 1 + fderiv ℝ (fun w ↦ (F_c w).im) z Complex.I =
        LinearMap.trace ℝ E (fderiv ℝ F (ψ z)).toLinearMap := by
    have hdFc : DifferentiableAt ℝ F_c z :=
      (hF_c_cd.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
    have hdF : DifferentiableAt ℝ F (ψ z) :=
      (hF_cd.differentiableOn one_ne_zero (ψ z) hz).differentiableAt (hW.mem_nhds hz)
    rw [← trace_fderiv_complex_eq hdFc]
    have hloc : F_c =ᶠ[𝓝 z] fun w ↦ eS.symm (π (F (ψ w))) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hVmem : V (ψ w) ∈ S := hVS (ψ w) hw
      have hπV : π (V (ψ w)) = ⟨V (ψ w), hVmem⟩ := hπ_coe ⟨V (ψ w), hVmem⟩
      have hπF : π (F (ψ w)) = ρ (ψ w) • ⟨V (ψ w), hVmem⟩ := by simp [F, map_smul, hπV]
      change ρ_c w • V_c w = eS.symm (π (F (ψ w)))
      rw [hπF, map_smul]; simp [ρ_c, V_c, hπV]
    have hψ_hd : HasFDerivAt ψ ι z := by
      convert (hasFDerivAt_const x₀ z).add ι.hasFDerivAt using 1
      simp
    have hcomp : HasFDerivAt (fun w ↦ eS.symm (π (F (ψ w))))
        (((eS.symm.toContinuousLinearMap.comp π).comp (fderiv ℝ F (ψ z))).comp ι) z :=
      (eS.symm.toContinuousLinearMap.comp π).hasFDerivAt.comp z (hdF.hasFDerivAt.comp z hψ_hd)
    have hfd_eq : fderiv ℝ F_c z =
        ((eS.symm.toContinuousLinearMap.comp π).comp (fderiv ℝ F (ψ z))).comp ι := by
      rw [hloc.fderiv_eq, hcomp.fderiv]
    have hrange : ∀ v : E, fderiv ℝ F (ψ z) v ∈ S :=
      TauCeti.fderiv_apply_mem_of_eventually_sub_mem S.isClosed_of_finiteDimensional
        (Filter.eventually_of_mem (hW.mem_nhds hz) fun y hy ↦ S.sub_mem (hFS y hy) (hFS _ hz))
    have hconj : (fderiv ℝ F_c z).toLinearMap =
        eS.toLinearEquiv.symm.conj
          ((fderiv ℝ F (ψ z)).toLinearMap.restrict fun _ _ ↦ hrange _) := by
      ext w
      have h1 : (fderiv ℝ F_c z) w = eS.symm (π (fderiv ℝ F (ψ z) (eS w : E))) := by
        rw [hfd_eq]; rfl
      have h2 : π (fderiv ℝ F (ψ z) (eS w : E)) = ⟨fderiv ℝ F (ψ z) (eS w : E), hrange _⟩ :=
        hπ_coe ⟨_, hrange _⟩
      simpa [LinearEquiv.conj_apply] using h1.trans (by rw [h2]; rfl)
    rw [hconj, LinearMap.trace_conj',
      ← LinearMap.trace_restrict_congr (top_inf_eq S) _ (fun x _ ↦ ⟨trivial, hrange x⟩) _,
      LinearMap.trace_restrict_inf_eq_trace (A := ⊤) (B := S) codisjoint_top_left
        (fun v _ ↦ hrange v) (fun _ _ ↦ trivial)]
  have hball_slice (z : ℂ) (_hz : z ∈ U) {r : ℝ} (hr : 0 < r) :
      ∃ δ > 0, ∀ y ∈ Metric.ball (ψ z) δ ∩ W, y - ψ z ∈ S →
        eS.symm (π (y - x₀)) ∈ Metric.ball z r ∩ U ∧ ψ (eS.symm (π (y - x₀))) = y := by
    let g : E → ℂ := fun y ↦ eS.symm (π (y - x₀))
    have hgz : g (ψ z) = z := by
      dsimp only [g]
      rw [show ψ z - x₀ = (eS z : E) by simp [ψ, ι], hπ_coe]
      exact eS.symm_apply_apply z
    have hopen : IsOpen (g ⁻¹' Metric.ball z r) :=
      Metric.isOpen_ball.preimage (eS.symm.continuous.comp (π.continuous.comp
        (continuous_id.sub continuous_const)))
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen (ψ z) (by simp [hgz, hr])
    refine ⟨δ, hδ, fun y hy hyS ↦ ?_⟩
    have hyx₀ : y - x₀ ∈ S := by
      have hzx₀ : ψ z - x₀ ∈ S := by simp [ψ, ι]
      simpa [sub_add_sub_cancel] using S.add_mem hyS hzx₀
    have hψg : ψ (g y) = y := by
      have hπy : (π (y - x₀) : E) = y - x₀ := congrArg Subtype.val (hπ_coe ⟨y - x₀, hyx₀⟩)
      dsimp only [ψ, g]
      rw [show ι (eS.symm (π (y - x₀))) = (π (y - x₀) : E) by simp [ι], hπy, add_sub_cancel]
    exact ⟨⟨hsub hy.1, by change ψ (g y) ∈ W; rw [hψg]; exact hy.2⟩, hψg⟩
  have hdiv_c :
      ((∀ z ∈ U,
          fderiv ℝ (fun w ↦ (ρ_c w • V_c w).re) z 1 +
            fderiv ℝ (fun w ↦ (ρ_c w • V_c w).im) z Complex.I ≤ 0) ∧
        (∀ z ∈ U, ∀ r > 0, ∃ w ∈ Metric.ball z r ∩ U,
          fderiv ℝ (fun w ↦ (ρ_c w • V_c w).re) w 1 +
            fderiv ℝ (fun w ↦ (ρ_c w • V_c w).im) w Complex.I < 0)) ∨
      ((∀ z ∈ U,
          0 ≤ fderiv ℝ (fun w ↦ (ρ_c w • V_c w).re) z 1 +
            fderiv ℝ (fun w ↦ (ρ_c w • V_c w).im) z Complex.I) ∧
        (∀ z ∈ U, ∀ r > 0, ∃ w ∈ Metric.ball z r ∩ U,
          0 < fderiv ℝ (fun w ↦ (ρ_c w • V_c w).re) w 1 +
            fderiv ℝ (fun w ↦ (ρ_c w • V_c w).im) w Complex.I)) := by
    rcases hdiv with ⟨hnonpos, hdense⟩ | ⟨hnonneg, hdense⟩
    · refine Or.inl ⟨fun z hz ↦ (htrace_eq z hz).symm ▸ hnonpos (ψ z) hz, fun z hz r hr ↦ ?_⟩
      obtain ⟨δ, hδ, hsub⟩ := hball_slice z hz hr
      obtain ⟨y, hy, hyS, hlt⟩ := hdense (ψ z) hz δ hδ
      obtain ⟨hwm, hψw⟩ := hsub y hy hyS
      refine ⟨eS.symm (π (y - x₀)), hwm, ?_⟩
      change fderiv ℝ (fun w ↦ (F_c w).re) _ 1 + fderiv ℝ (fun w ↦ (F_c w).im) _ Complex.I < 0
      rwa [htrace_eq _ hwm.2, hψw]
    · refine Or.inr ⟨fun z hz ↦ (htrace_eq z hz).symm ▸ hnonneg (ψ z) hz, fun z hz r hr ↦ ?_⟩
      obtain ⟨δ, hδ, hsub⟩ := hball_slice z hz hr
      obtain ⟨y, hy, hyS, hlt⟩ := hdense (ψ z) hz δ hδ
      obtain ⟨hwm, hψw⟩ := hsub y hy hyS
      refine ⟨eS.symm (π (y - x₀)), hwm, ?_⟩
      change 0 < fderiv ℝ (fun w ↦ (F_c w).re) _ 1 + fderiv ℝ (fun w ↦ (F_c w).im) _ Complex.I
      rwa [htrace_eq _ hwm.2, hψw]
  let γ_c : ℝ → ℂ := fun t ↦ eS.symm (π (γ t - x₀))
  have hψγ (t : ℝ) : ψ (γ_c t) = γ t := by
    have hπγ : (π (γ t - x₀) : E) = γ t - x₀ := congrArg Subtype.val (hπ_coe ⟨γ t - x₀, hx₀S t⟩)
    have hι : ι (eS.symm (π (γ t - x₀))) = (π (γ t - x₀) : E) := by simp [ι]
    dsimp only [ψ, γ_c]; rw [hι, hπγ, add_sub_cancel]
  refine bendixson_dulac_no_periodicOrbit_complex hU hUc hV_c hρ_c hdiv_c
    ⟨γ_c, T, hT, fun t ↦ by simp [γ_c, hper t], ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩; exact hnc ⟨ψ c, fun t ↦ by simpa [hψγ t] using congrArg ψ (hc t)⟩
  · intro t; change ψ (γ_c t) ∈ W; rw [hψγ t]; exact hγW t
  · intro t; change HasDerivAt (fun r ↦ eS.symm (π (γ r - x₀))) (V_c (γ_c t)) t
    have hd := (eS.symm.toContinuousLinearMap.comp π).hasFDerivAt.comp_hasDerivAt t
      ((hγ t).sub_const x₀)
    dsimp only [V_c]; rw [hψγ t]; exact hd

/-- **2D Invariant Subspace Bendixson–Dulac Criterion on $\mathbb{R}^n$ (Li 1995, Theorem 3):**
if $W \subseteq \mathbb{R}^n$ is open and convex, $S \le \mathbb{R}^n$ has dimension $2$, $V$ is
$C^1$ on $W$ with $V(W) \subseteq S$, $\rho$ is $C^1$ on $W$, and the divergence
$\sum_i \partial_i (\rho V_i)$ has constant sign on $W$ while being strictly nonzero on a dense
subset of every affine slice $(x_0 + S) \cap W$, then $V$ admits no nonconstant periodic solution
in $W$. -/
theorem bendixson_dulac_no_periodicOrbit_subspace2D {n : ℕ} {W : Set (Fin n → ℝ)}
    {S : Submodule ℝ (Fin n → ℝ)} {V : (Fin n → ℝ) → (Fin n → ℝ)} {ρ : (Fin n → ℝ) → ℝ}
    (hW : IsOpen W) (hUc : Convex ℝ W) (hSdim : Module.finrank ℝ S = 2)
    (hV : ContDiffOn ℝ 1 V W) (hVS : ∀ x ∈ W, V x ∈ S) (hρ : ContDiffOn ℝ 1 ρ W)
    (hdiv :
      ((∀ x ∈ W, ∑ i : Fin n, fderiv ℝ (fun y ↦ (ρ y • V y) i) x (Pi.single i 1) ≤ 0) ∧
        (∀ x ∈ W, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ W,
          y - x ∈ S ∧
            ∑ i : Fin n, fderiv ℝ (fun z ↦ (ρ z • V z) i) y (Pi.single i 1) < 0)) ∨
      ((∀ x ∈ W, 0 ≤ ∑ i : Fin n, fderiv ℝ (fun y ↦ (ρ y • V y) i) x (Pi.single i 1)) ∧
        (∀ x ∈ W, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ W,
          y - x ∈ S ∧
            0 < ∑ i : Fin n, fderiv ℝ (fun z ↦ (ρ z • V z) i) y (Pi.single i 1)))) :
    ¬ ∃ (γ : ℝ → (Fin n → ℝ)) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, γ t ∈ W) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
  have hF : ContDiffOn ℝ 1 (fun y ↦ ρ y • V y) W := hρ.smul hV
  have htr (x : Fin n → ℝ) (hx : x ∈ W) :
      LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ (fun y ↦ ρ y • V y) x).toLinearMap =
        ∑ i : Fin n, fderiv ℝ (fun y ↦ (ρ y • V y) i) x (Pi.single i 1) :=
    trace_fderiv_pi_eq_sum
      ((hF.differentiableOn one_ne_zero x hx).differentiableAt (hW.mem_nhds hx))
  refine bendixson_dulac_no_periodicOrbit_subspace2D_of_trace hW hUc hSdim hV hVS hρ ?_
  rcases hdiv with ⟨hnonpos, hdense⟩ | ⟨hnonneg, hdense⟩
  · refine Or.inl ⟨fun x hx ↦ (htr x hx).symm ▸ hnonpos x hx, fun x hx r hr ↦ ?_⟩
    obtain ⟨y, hy, hyS, hlt⟩ := hdense x hx r hr
    exact ⟨y, hy, hyS, (htr y hy.2).symm ▸ hlt⟩
  · refine Or.inr ⟨fun x hx ↦ (htr x hx).symm ▸ hnonneg x hx, fun x hx r hr ↦ ?_⟩
    obtain ⟨y, hy, hyS, hpos⟩ := hdense x hx r hr
    exact ⟨y, hy, hyS, (htr y hy.2).symm ▸ hpos⟩

/-- Strict negative-divergence specialization of
`PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_subspace2D`. -/
theorem bendixson_dulac_no_periodicOrbit_subspace2D_of_lt_zero {n : ℕ} {W : Set (Fin n → ℝ)}
    {S : Submodule ℝ (Fin n → ℝ)} {V : (Fin n → ℝ) → (Fin n → ℝ)} {ρ : (Fin n → ℝ) → ℝ}
    (hW : IsOpen W) (hUc : Convex ℝ W) (hSdim : Module.finrank ℝ S = 2)
    (hV : ContDiffOn ℝ 1 V W) (hVS : ∀ x ∈ W, V x ∈ S) (hρ : ContDiffOn ℝ 1 ρ W)
    (hlt : ∀ x ∈ W, ∑ i : Fin n, fderiv ℝ (fun y ↦ (ρ y • V y) i) x (Pi.single i 1) < 0) :
    ¬ ∃ (γ : ℝ → (Fin n → ℝ)) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, γ t ∈ W) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) :=
  bendixson_dulac_no_periodicOrbit_subspace2D hW hUc hSdim hV hVS hρ
    (Or.inl ⟨fun x hx ↦ (hlt x hx).le,
      fun x hx _ hr ↦ ⟨x, ⟨Metric.mem_ball_self hr, hx⟩, by simp, hlt x hx⟩⟩)

/-- Strict positive-divergence specialization of
`PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_subspace2D`. -/
theorem bendixson_dulac_no_periodicOrbit_subspace2D_of_pos {n : ℕ} {W : Set (Fin n → ℝ)}
    {S : Submodule ℝ (Fin n → ℝ)} {V : (Fin n → ℝ) → (Fin n → ℝ)} {ρ : (Fin n → ℝ) → ℝ}
    (hW : IsOpen W) (hUc : Convex ℝ W) (hSdim : Module.finrank ℝ S = 2)
    (hV : ContDiffOn ℝ 1 V W) (hVS : ∀ x ∈ W, V x ∈ S) (hρ : ContDiffOn ℝ 1 ρ W)
    (hpos : ∀ x ∈ W, 0 < ∑ i : Fin n, fderiv ℝ (fun y ↦ (ρ y • V y) i) x (Pi.single i 1)) :
    ¬ ∃ (γ : ℝ → (Fin n → ℝ)) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, γ t ∈ W) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) :=
  bendixson_dulac_no_periodicOrbit_subspace2D hW hUc hSdim hV hVS hρ
    (Or.inr ⟨fun x hx ↦ (hpos x hx).le,
      fun x hx _ hr ↦ ⟨x, ⟨Metric.mem_ball_self hr, hx⟩, by simp, hpos x hx⟩⟩)

end Subspace2D

end BendixsonDulac

/-! ### 3. Strict Lyapunov and first-integral non-isolation criteria -/

section FirstIntegral

/-- If a real-valued function $H$ increases or decreases strictly along a curve $\gamma$
($\frac{d}{dt}(H \circ \gamma)(t) = d(t)$ with $d > 0$ or $d < 0$ everywhere), then $\gamma$ has
no positive period. -/
theorem not_periodic_of_strict_lyapunov {E : Type*} {H : E → ℝ} {γ : ℝ → E} {d : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt (H ∘ γ) (d t) t)
    (hsign : (∀ t : ℝ, 0 < d t) ∨ (∀ t : ℝ, d t < 0)) :
    ¬ ∃ T > 0, Function.Periodic γ T := by
  rintro ⟨T, hT, hper⟩
  have hperH : H (γ 0) = H (γ T) := by have := hper 0; rw [zero_add] at this; rw [this]
  rcases hsign with hpos | hneg
  · exact (strictMono_of_hasDerivAt_pos hderiv hpos hT).ne hperH
  · exact (strictAnti_of_hasDerivAt_neg hderiv hneg hT).ne' hperH

/-- A $C^1$ first integral $H$ of $V$ on an open set $U$ is constant along every trajectory
$\gamma$ staying in $U$. -/
theorem const_along_orbit_of_first_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {V : E → E} {H : E → ℝ} {γ : ℝ → E}
    (hU : IsOpen U) (hH : ContDiffOn ℝ 1 H U)
    (hInt : ∀ x ∈ U, fderiv ℝ H x (V x) = 0)
    (hγU : ∀ t, γ t ∈ U) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) :
    ∀ t : ℝ, H (γ t) = H (γ 0) := by
  have hd (t : ℝ) : HasDerivAt (H ∘ γ) 0 t := by
    have hHt := (hH.differentiableOn one_ne_zero (γ t) (hγU t)).differentiableAt
      (hU.mem_nhds (hγU t))
    simpa [hInt (γ t) (hγU t)] using hHt.hasFDerivAt.comp_hasDerivAt t (hγ t)
  exact fun t ↦ is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ (hd r).deriv) t 0

/-- Local flow-box slice chart around a regular point `p` of a level set `{x ∈ U | H x = c}`
where `V p ≠ 0` and `fderiv ℝ H p ≠ 0`. -/
private structure LevelSliceChart (U : Set (ℝ × ℝ)) (V : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ → ℝ)
    (c : ℝ) (p : ℝ × ℝ) where
  W : Set (ℝ × ℝ)
  K : Set (ℝ × ℝ)
  δ : ℝ
  ℓ : (ℝ × ℝ) →L[ℝ] ℝ
  Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  hδ_pos : 0 < δ
  hW_open : IsOpen W
  hpW : p ∈ W
  hWK : W ⊆ K
  hK_closed : IsClosed K
  hK_source : K ⊆ Θ.source
  hΘ_apply : ∀ x, Θ x = (H x - c, ℓ (x - p))
  hV_lower : ∀ x ∈ K, 1 / 2 < ℓ (V x)
  hK_bdry : ∀ x ∈ K, H x = c → x ∉ W → ℓ (x - p) = -δ ∨ ℓ (x - p) = δ
  hW_slice : ∀ x ∈ W, H x = c → ℓ (x - p) ∈ Set.Ioo (-δ) δ

private lemma exists_levelSliceChart {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ} {H : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hH : ContDiffOn ℝ 1 H U)
    (hInt : ∀ x ∈ U, fderiv ℝ H x (V x) = 0)
    {c : ℝ} {p : ℝ × ℝ} (hpU : p ∈ U) (hpH : H p = c)
    (hpV : V p ≠ 0) (hpReg : fderiv ℝ H p ≠ 0) :
    Nonempty (LevelSliceChart U V H c p) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hpV
  let h' : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ H p
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := h'.prod ℓ
  have hker_dim : Module.finrank ℝ (LinearMap.ker h'.toLinearMap) = 1 := by
    have hsurj : LinearMap.range h'.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr fun h0 ↦
        hpReg (ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun h0 v))
    have hrk := LinearMap.finrank_range_add_finrank_ker h'.toLinearMap
    rw [hsurj, finrank_top, show Module.finrank ℝ ℝ = 1 from Module.finrank_self ℝ] at hrk
    have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
    omega
  have hker_eq : Submodule.span ℝ {V p} = LinearMap.ker h'.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (singleton_subset_iff.mpr (LinearMap.mem_ker.mpr (hInt p hpU))))
      (by rw [finrank_span_singleton hpV, hker_dim])
  have hA_inj : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hvker : v ∈ LinearMap.ker h'.toLinearMap := congrArg Prod.fst (LinearMap.mem_ker.mp hv)
    rw [← hker_eq, Submodule.mem_span_singleton] at hvker
    obtain ⟨α, rfl⟩ := hvker
    have hα : α = 0 := by
      simpa [A, map_smul, hℓ] using congrArg Prod.snd (LinearMap.mem_ker.mp hv)
    simp [hα]
  let eL := LinearEquiv.ofBijective A.toLinearMap
    ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv := eL
      continuous_toFun := eL.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eL.symm.toLinearMap.continuous_of_finiteDimensional }
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun x ↦ (H x - c, ℓ (x - p))
  have hΨ_cd : ContDiffOn ℝ 1 Ψ U :=
    (hH.sub contDiffOn_const).prodMk (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hΨ_fd : HasFDerivAt Ψ (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    ((((hH.differentiableOn one_ne_zero p hpU).differentiableAt
      (hU.mem_nhds hpU)).hasFDerivAt).sub_const c).prodMk
      (by simpa [Function.comp_def] using ℓ.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p))
  obtain ⟨Θ, hΘ_eq, hpΘ, -, -⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_cd hU hpU le_rfl hΨ_fd.fderiv.symm
  have hΘ0 : Θ p = (0, 0) := by rw [hΘ_eq]; simp [Ψ, hpH]
  have h0_target : (0 : ℝ × ℝ) ∈ Θ.target :=
    (show (0 : ℝ × ℝ) = Θ p from hΘ0.symm) ▸ Θ.map_source hpΘ
  have hsymm0 : Θ.symm (0, 0) = p := by rw [← hΘ0]; exact Θ.left_inv hpΘ
  have hcont_val : ContinuousAt (fun q : ℝ × ℝ ↦ ℓ (V (Θ.symm q))) (0, 0) :=
    ℓ.continuous.continuousAt.comp
      ((hsymm0.symm ▸ hV.continuousOn.continuousAt (hU.mem_nhds hpU)).comp
        (Θ.continuousAt_symm h0_target))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (Θ.open_target.mem_nhds h0_target)
      (hcont_val.preimage_mem_nhds
        ((isOpen_Ioi (a := (1 / 2 : ℝ))).mem_nhds (by simp [hsymm0, hℓ]; norm_num))))
  refine ⟨⟨Θ.source ∩ Θ ⁻¹' Metric.ball (0 : ℝ × ℝ) δ,
    Θ.symm '' Metric.closedBall (0 : ℝ × ℝ) δ, δ, ℓ, Θ, hδ_pos,
    Θ.continuousOn.isOpen_inter_preimage Θ.open_source Metric.isOpen_ball,
    ⟨hpΘ, by simp [hΘ0, hδ_pos]⟩,
    fun x hx ↦ ⟨Θ x, mem_closedBall_iff_norm.mpr (by simpa using (mem_ball_zero_iff.mp hx.2).le),
      Θ.left_inv hx.1⟩,
    ((isCompact_closedBall (0 : ℝ × ℝ) δ).image_of_continuousOn
      (Θ.continuousOn_symm.mono fun q hq ↦ (hδ_sub hq).1)).isClosed,
    fun _ ⟨q, hq, hr⟩ ↦ hr ▸ Θ.map_target (hδ_sub hq).1,
    fun x ↦ by rw [hΘ_eq], fun _ ⟨q, hq, hr⟩ ↦ hr ▸ (hδ_sub hq).2, ?_, ?_⟩⟩
  · rintro _ ⟨q, hq, rfl⟩ hxH hxW
    have hxsrc : Θ.symm q ∈ Θ.source := Θ.map_target (hδ_sub hq).1
    have hΘxq : Θ (Θ.symm q) = q := Θ.right_inv (hδ_sub hq).1
    have hnorm : ‖q‖ = δ := le_antisymm (mem_closedBall_zero_iff.mp hq)
      (not_lt.mp fun h ↦ hxW ⟨hxsrc, by simpa [hΘxq] using mem_ball_zero_iff.mpr h⟩)
    have hq1 : q.1 = 0 := by
      have hfst := congrArg Prod.fst hΘxq; rw [hΘ_eq] at hfst
      dsimp only [Ψ] at hfst; rw [hxH, sub_self] at hfst; exact hfst.symm
    have hq2 : ℓ (Θ.symm q - p) = q.2 := by
      have hsnd := congrArg Prod.snd hΘxq; rw [hΘ_eq] at hsnd; exact hsnd
    have hnorm2 : |ℓ (Θ.symm q - p)| = δ := by
      have hprod : ‖q‖ = max |q.1| |q.2| := rfl
      rwa [hprod, hq1, abs_zero, max_eq_right (abs_nonneg _), ← hq2] at hnorm
    exact ((abs_eq hδ_pos.le).mp hnorm2).symm
  · intro x hxW _
    have h2 : |(Θ x).2| < δ := (le_max_right |(Θ x).1| |(Θ x).2|).trans_lt
      (by simpa [Prod.norm_def] using mem_ball_zero_iff.mp hxW.2)
    have hsnd : (Θ x).2 = ℓ (x - p) := by rw [hΘ_eq]
    exact abs_lt.mp (hsnd ▸ h2)

/-- A single visit of a trajectory `γ` in `{x ∈ U | H x = c}` to `chart.W` around `t₁` takes
bounded time `≤ 10 * chart.δ` and covers the entire slice `{x ∈ U | H x = c} ∩ chart.W`. -/
private lemma levelSliceChart_visit_covers {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ} {H : ℝ × ℝ → ℝ}
    {c : ℝ} {p : ℝ × ℝ} (chart : LevelSliceChart U V H c p)
    {γ : ℝ → ℝ × ℝ} (hγL : ∀ t, γ t ∈ U ∧ H (γ t) = c)
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    {t₁ : ℝ} (ht₁ : γ t₁ ∈ chart.W) :
    ∃ a b : ℝ, a < t₁ ∧ t₁ < b ∧ b - a ≤ 10 * chart.δ ∧
      (∀ t ∈ Ioo a b, γ t ∈ chart.W) ∧
      ({x ∈ U | H x = c} ∩ chart.W ⊆ γ '' Ioo a b) := by
  have hcγ : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  let s : ℝ → ℝ := fun t ↦ chart.ℓ (γ t - p)
  have hs_deriv (t : ℝ) : HasDerivAt s (chart.ℓ (V (γ t))) t :=
    chart.ℓ.hasFDerivAt.comp_hasDerivAt t ((hγ t).sub_const p)
  have hs_cont : Continuous s := continuous_iff_continuousAt.mpr fun t ↦ (hs_deriv t).continuousAt
  have hmv_lower {u v : ℝ} (huv : u ≤ v) (hmem : ∀ t ∈ Icc u v, γ t ∈ chart.W) :
      (1 / 2 : ℝ) * (v - u) ≤ s v - s u := by
    refine (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv hs_cont.continuousOn
      (fun t _ ↦ (hs_deriv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
      _ (left_mem_Icc.mpr huv) _ (right_mem_Icc.mpr huv) huv
    rw [(hs_deriv t).deriv]
    have ht' : t ∈ Ioo u v := interior_Icc (a := u) (b := v) ▸ ht
    exact (chart.hV_lower _ (chart.hWK (hmem t (Ioo_subset_Icc_self ht')))).le
  have h_exit_right : ∃ t ∈ Icc t₁ (t₁ + 5 * chart.δ), γ t ∉ chart.W := by
    by_contra hnone; push Not at hnone
    have h5 : t₁ ≤ t₁ + 5 * chart.δ := by linarith [chart.hδ_pos]
    have hsub := hmv_lower h5 hnone; dsimp only [s] at hsub
    have h1 := chart.hW_slice _ ht₁ (hγL t₁).2
    have h2 := chart.hW_slice _ (hnone (t₁ + 5 * chart.δ) (right_mem_Icc.mpr h5)) (hγL _).2
    linarith [h1.1, h2.2]
  have h_exit_left : ∃ t ∈ Icc (t₁ - 5 * chart.δ) t₁, γ t ∉ chart.W := by
    by_contra hnone; push Not at hnone
    have h5 : t₁ - 5 * chart.δ ≤ t₁ := by linarith [chart.hδ_pos]
    have hsub := hmv_lower h5 hnone; dsimp only [s] at hsub
    have h1 := chart.hW_slice _ ht₁ (hγL t₁).2
    have h2 := chart.hW_slice _ (hnone (t₁ - 5 * chart.δ) (left_mem_Icc.mpr h5)) (hγL _).2
    linarith [h1.2, h2.1]
  let A_l : Set ℝ := {t : ℝ | t ≤ t₁ ∧ γ t ∉ chart.W}
  let A_r : Set ℝ := {t : ℝ | t₁ ≤ t ∧ γ t ∉ chart.W}
  have hAl_closed : IsClosed A_l := isClosed_Iic.inter (chart.hW_open.isClosed_compl.preimage hcγ)
  have hAr_closed : IsClosed A_r := isClosed_Ici.inter (chart.hW_open.isClosed_compl.preimage hcγ)
  obtain ⟨t_l, ht_l_Icc, ht_l_out⟩ := h_exit_left
  obtain ⟨t_r, ht_r_Icc, ht_r_out⟩ := h_exit_right
  let a := sSup A_l
  let b := sInf A_r
  have ha_mem : a ∈ A_l := hAl_closed.csSup_mem ⟨t_l, ht_l_Icc.2, ht_l_out⟩ ⟨t₁, fun _ ht ↦ ht.1⟩
  have hb_mem : b ∈ A_r := hAr_closed.csInf_mem ⟨t_r, ht_r_Icc.1, ht_r_out⟩ ⟨t₁, fun _ ht ↦ ht.1⟩
  have ha_lt : a < t₁ := lt_of_le_of_ne ha_mem.1 fun heq ↦ ha_mem.2 (heq ▸ ht₁)
  have ht₁_lt_b : t₁ < b := lt_of_le_of_ne hb_mem.1 fun heq ↦ hb_mem.2 (heq.symm ▸ ht₁)
  have hba_le : b - a ≤ 10 * chart.δ := by
    have h1 : t_l ≤ a := le_csSup ⟨t₁, fun _ ht ↦ ht.1⟩ ⟨ht_l_Icc.2, ht_l_out⟩
    have h2 : b ≤ t_r := csInf_le ⟨t₁, fun _ ht ↦ ht.1⟩ ⟨ht_r_Icc.1, ht_r_out⟩
    linarith [ht_l_Icc.1, ht_r_Icc.2]
  have hIoo_W : ∀ t ∈ Ioo a b, γ t ∈ chart.W := fun t ht ↦ by
    by_contra hnot
    rcases le_total t t₁ with hle | hge
    · exact absurd (le_csSup ⟨t₁, fun _ (hu : _ ∈ A_l) ↦ hu.1⟩ ⟨hle, hnot⟩) (not_le.mpr ht.1)
    · exact absurd (csInf_le ⟨t₁, fun _ (hu : _ ∈ A_r) ↦ hu.1⟩ ⟨hge, hnot⟩) (not_le.mpr ht.2)
  have hγa_K : γ a ∈ chart.K := (closure_minimal chart.hWK chart.hK_closed)
    (mem_closure_of_tendsto (hcγ.continuousAt.mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT ha_lt) fun t ht ↦
        hIoo_W t ⟨ht.1, ht.2.trans ht₁_lt_b⟩))
  have hγb_K : γ b ∈ chart.K := (closure_minimal chart.hWK chart.hK_closed)
    (mem_closure_of_tendsto (hcγ.continuousAt.mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.mono (Ioo_mem_nhdsLT ht₁_lt_b) fun t ht ↦
        hIoo_W t ⟨ha_lt.trans ht.1, ht.2⟩))
  have hs_mono : StrictMonoOn s (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hs_cont.continuousOn
      (fun t _ ↦ (hs_deriv t).hasDerivWithinAt) fun t ht ↦ by
        linarith [chart.hV_lower _ (chart.hWK (hIoo_W t (interior_Icc (a := a) (b := b) ▸ ht)))]
  have hsab : s a < s b := hs_mono (left_mem_Icc.mpr (ha_lt.trans ht₁_lt_b).le)
    (right_mem_Icc.mpr (ha_lt.trans ht₁_lt_b).le) (ha_lt.trans ht₁_lt_b)
  have hsa_or := chart.hK_bdry _ hγa_K (hγL a).2 ha_mem.2
  have hsb_or := chart.hK_bdry _ hγb_K (hγL b).2 hb_mem.2
  have hsa_eq : s a = -chart.δ := by
    rcases hsa_or with h1 | h2 <;> rcases hsb_or with h3 | h4 <;> linarith [chart.hδ_pos]
  have hsb_eq : s b = chart.δ := by
    rcases hsa_or with _h1 | h2 <;> rcases hsb_or with h3 | h4 <;> linarith [chart.hδ_pos]
  refine ⟨a, b, ha_lt, ht₁_lt_b, hba_le, hIoo_W, fun x hx ↦ ?_⟩
  obtain ⟨t, ht, hst⟩ := intermediate_value_Ioo (ha_lt.trans ht₁_lt_b).le hs_cont.continuousOn
    (by rw [hsa_eq, hsb_eq]; exact chart.hW_slice x hx.2 hx.1.2)
  refine ⟨t, ht, ?_⟩
  have hΘ_eq : chart.Θ (γ t) = chart.Θ x := by
    rw [chart.hΘ_apply, chart.hΘ_apply, (hγL t).2, hx.1.2, sub_self]
    exact Prod.ext rfl hst
  calc γ t = chart.Θ.symm (chart.Θ (γ t)) :=
        (chart.Θ.left_inv (chart.hK_source (chart.hWK (hIoo_W t ht)))).symm
    _ = chart.Θ.symm (chart.Θ x) := by rw [hΘ_eq]
    _ = x := chart.Θ.left_inv (chart.hK_source (chart.hWK hx.2))

/-- **Compact Regular Level-Set Periodic Orbit Theorem:** if $V$ and $H$ are $C^1$ on an open set
$U \subseteq \mathbb{R} \times \mathbb{R}$ with $\mathrm{d}H_x(V(x)) = 0$ on $U$, and the level
set $L = \{x \in U \mid H(x) = H(y)\}$ is compact with $V \ne 0$ and $\mathrm{d}H \ne 0$ on $L$,
then the trajectory through $y$ is a nonconstant periodic orbit in $U$. -/
theorem exists_periodicOrbit_on_compact_levelSet {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ}
    {H : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hH : ContDiffOn ℝ 1 H U)
    (hInt : ∀ x ∈ U, fderiv ℝ H x (V x) = 0)
    (hyU : y ∈ U) (hL_compact : IsCompact {x ∈ U | H x = H y})
    (hV_ne : ∀ x ∈ {x ∈ U | H x = H y}, V x ≠ 0)
    (hReg : ∀ x ∈ {x ∈ U | H x = H y}, fderiv ℝ H x ≠ 0) :
    ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      γ 0 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
  classical
  let c : ℝ := H y
  let L : Set (ℝ × ℝ) := {x ∈ U | H x = c}
  obtain ⟨Vc, hVc_cd, hVc_supp, -, -, hVc_eq⟩ :=
    hV.exists_contDiff_eventuallyEq_on_isCompact hL_compact hU (Set.sep_subset U _)
  obtain ⟨O, hO_open, hLO, hOU, hOVc⟩ : ∃ O : Set (ℝ × ℝ), IsOpen O ∧ L ⊆ O ∧
      O ⊆ U ∧ ∀ x ∈ O, Vc x = V x := by
    let O : Set (ℝ × ℝ) := ⋃ p ∈ L, interior {x ∈ U | Vc x = V x}
    refine ⟨O, isOpen_biUnion fun _ _ ↦ isOpen_interior, fun p hp ↦ ?_,
      iUnion₂_subset fun _ _ ↦ interior_subset.trans (Set.sep_subset U _), fun x hx ↦ ?_⟩
    · obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.mp (hVc_eq p hp)
      exact mem_biUnion hp (mem_interior.mpr ⟨N ∩ U, fun z hz ↦ ⟨hz.2, hN z hz.1⟩,
        hNo.inter hU, ⟨hpN, hp.1⟩⟩)
    · obtain ⟨_, -, hx⟩ := mem_iUnion₂.mp hx; exact (interior_subset hx).2
  obtain ⟨K, hLip⟩ := hVc_cd.lipschitzWith_of_hasCompactSupport hVc_supp one_ne_zero
  let γ : ℝ → ℝ × ℝ := ODE.globalSolution Vc hLip y
  have hγ0 : γ 0 = y := ODE.globalSolution_zero Vc hLip y
  have hcγ : Continuous γ := ODE.continuous_globalSolution_apply Vc hLip y
  have hγL : ∀ t : ℝ, γ t ∈ L := by
    let S : Set ℝ := γ ⁻¹' L
    have hS_closed : IsClosed S := hL_compact.isClosed.preimage hcγ
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        (hcγ.continuousAt.preimage_mem_nhds (hO_open.mem_nhds (hLO ht₀)))
      refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hε) fun t ht ↦ ?_
      have hderiv_s (s : ℝ) (hs : s ∈ Metric.ball t₀ ε) : HasDerivAt (H ∘ γ) 0 s := by
        have hsO := hball hs
        have hHd := ((hH.differentiableOn one_ne_zero _ (hOU hsO)).differentiableAt
          (hU.mem_nhds (hOU hsO))).hasFDerivAt
        have hγd : HasDerivAt γ (V (γ s)) s := by
          rw [← hOVc (γ s) hsO]; exact ODE.hasDerivAt_globalSolution Vc hLip y s
        simpa [hInt (γ s) (hOU hsO)] using hHd.comp_hasDerivAt s hγd
      have hH_eq : H (γ t) = H (γ t₀) :=
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ ε).isPreconnected
          (fun s hs ↦ (hderiv_s s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ (hderiv_s s hs).deriv) ht (Metric.mem_ball_self hε)
      exact ⟨hOU (hball ht), hH_eq.trans ht₀.2⟩
    have hS_univ : S = univ :=
      IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, by simpa [S, hγ0, L, c] using hyU⟩
    exact fun t ↦ show t ∈ S from hS_univ ▸ mem_univ t
  have hγU : ∀ t : ℝ, γ t ∈ U := fun t ↦ (hγL t).1
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := fun t ↦ by
    rw [← hOVc (γ t) (hLO (hγL t))]; exact ODE.hasDerivAt_globalSolution Vc hLip y t
  have hnc : ¬ ∃ p, ∀ t, γ t = p := fun ⟨p, hp⟩ ↦ hV_ne y ⟨hyU, rfl⟩ <| by
    have h0 : HasDerivAt γ 0 0 := (funext hp : γ = fun _ ↦ p) ▸ hasDerivAt_const 0 p
    simpa [hγ0] using (hγ_deriv 0).unique h0
  let chart : (p : L) → LevelSliceChart U V H c p.val := fun p ↦
    Classical.choice (exists_levelSliceChart hU hV hH hInt p.property.1 p.property.2
      (hV_ne p.val p.property)
      (hReg p.val p.property))
  obtain ⟨fin, hfin_cov⟩ := hL_compact.elim_finite_subcover (fun p : L ↦ (chart p).W)
    (fun p ↦ (chart p).hW_open) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, (chart ⟨x, hx⟩).hpW⟩
  have hfin_ne : fin.Nonempty := by
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hfin_cov ⟨hyU, rfl⟩); exact ⟨p, hp⟩
  let D : ℝ := 10 * (fin.sup' hfin_ne fun p ↦ (chart p).δ) + 1
  let pick : Fin (fin.card + 1) → {p : L // p ∈ fin} := fun k ↦
    let h := mem_iUnion₂.mp (hfin_cov (hγL ((k : ℝ) * D)))
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hcard : Fintype.card {p : L // p ∈ fin} < Fintype.card (Fin (fin.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact Nat.lt_succ_self _
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick hcard
  have hpair : ∃ (a b : Fin (fin.card + 1)), (a : ℕ) < b ∧ pick a = pick b := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact ⟨k₁, k₂, hlt, heq⟩
    · exact ⟨k₂, k₁, hgt, heq.symm⟩
  obtain ⟨k₁, k₂, hk_lt, hpick_eq⟩ := hpair
  let p : L := (pick k₁).val
  let t₁ : ℝ := (k₁ : ℝ) * D
  let t₂ : ℝ := (k₂ : ℝ) * D
  have ht₁W : γ t₁ ∈ (chart p).W :=
    (Classical.choose_spec (mem_iUnion₂.mp (hfin_cov (hγL t₁)))).2
  have ht₂W : γ t₂ ∈ (chart p).W := by
    have hspec := (Classical.choose_spec (mem_iUnion₂.mp (hfin_cov (hγL t₂)))).2
    rwa [show Classical.choose (mem_iUnion₂.mp (hfin_cov (hγL t₂))) = p from
      congrArg Subtype.val hpick_eq.symm] at hspec
  obtain ⟨a, b, ha, -, hba, _, hcovers⟩ :=
    levelSliceChart_visit_covers (chart p) hγL hγ_deriv ht₁W
  have hδ_le := Finset.le_sup' (fun q ↦ (chart q).δ) (pick k₁).property
  have hk_real : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
    have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (hk_lt : (k₁ : ℕ) + 1 ≤ k₂)
    linarith
  have hb_lt_t₂ : b < t₂ := by
    have h1 : D ≤ t₂ - t₁ := by dsimp [t₁, t₂]; nlinarith [(chart p).hδ_pos]
    linarith [ha, hba, hδ_le, h1]
  obtain ⟨t, ht_Ioo, ht_eq⟩ := hcovers ⟨hγL t₂, ht₂W⟩
  have hper : Function.Periodic γ (t₂ - t) := fun s ↦ by
    have hs := eq_shift_of_hasDerivAt_eq hU hV hγU hγ_deriv hγ_deriv ht_eq (s - t)
    simpa [show s - t + t₂ = s + (t₂ - t) by ring, sub_add_cancel] using hs.symm
  exact ⟨γ, t₂ - t, sub_pos.mpr (ht_Ioo.2.trans hb_lt_t₂), hper, hnc, hγ0, hγU, hγ_deriv⟩

/-- **Non-isolation from a sequence of distinct-level periodic orbits:** if $\gamma$ is a
trajectory of $V$ in $U$, $H$ is a $C^1$ first integral of $V$ on $U$, and $y_k \to \gamma(0)$ is
a sequence in $U$ with $H(y_k) \ne H(\gamma(0))$ such that each $y_k$ lies on a nonconstant
periodic orbit $\gamma_k$ of $V$ in $U$, then every ball around $\gamma(0)$ contains the initial
point of another nonconstant periodic orbit disjoint from $\mathrm{range}(\gamma)$. -/
theorem not_isolated_of_tendsto_periodicOrbit {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ}
    {H : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ 1 H U)
    (hInt : ∀ x ∈ U, fderiv ℝ H x (V x) = 0)
    (hγU : ∀ t, γ t ∈ U) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (y : ℕ → ℝ × ℝ) (hy_tend : Tendsto y atTop (𝓝 (γ 0)))
    (hyH : ∀ k, H (y k) ≠ H (γ 0))
    (hy_orb : ∀ k, ∃ (γk : ℝ → ℝ × ℝ) (Tk : ℝ), 0 < Tk ∧ Function.Periodic γk Tk ∧
      (¬ ∃ c, ∀ t, γk t = c) ∧ γk 0 = y k ∧ (∀ t, γk t ∈ U) ∧
      (∀ t, HasDerivAt γk (V (γk t)) t)) :
    ∀ ε > 0, ∃ (γ' : ℝ → ℝ × ℝ) (T' : ℝ), 0 < T' ∧ Function.Periodic γ' T' ∧
      (¬ ∃ c, ∀ t, γ' t = c) ∧ (∀ t, γ' t ∈ U) ∧ (∀ t, HasDerivAt γ' (V (γ' t)) t) ∧
      γ' 0 ∈ Metric.ball (γ 0) ε ∧ Disjoint (Set.range γ') (Set.range γ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_tend ε hε
  obtain ⟨γk, Tk, hTk, hperk, hnck, hγk0, hγkU, hγk⟩ := hy_orb N
  refine ⟨γk, Tk, hTk, hperk, hnck, hγkU, hγk,
    by simpa [hγk0, dist_comm] using hN N le_rfl, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
  have h1 := const_along_orbit_of_first_integral hU hH hInt hγkU hγk t
  have h2 := const_along_orbit_of_first_integral hU hH hInt hγU hγ s
  rw [← hs, h2, hγk0] at h1
  exact hyH N h1.symm

/-- **Regular First-Integral Non-Isolation Theorem:** if $\gamma$ is a nonconstant periodic orbit
of a $C^1$ field $V$ in an open set $U \subseteq \mathbb{R} \times \mathbb{R}$ with $C^1$ first
integral $H$, $\mathrm{d}H \ne 0$ along $\gamma$, and $\{x \in U \mid |H(x) - H(\gamma(0))|
\le \varepsilon_0\}$ is compact for some $\varepsilon_0 > 0$, then every open neighborhood $N$ of
$\mathrm{range}(\gamma)$ contains another nonconstant periodic orbit $\gamma'$ of $V$ in $U$
disjoint from $\mathrm{range}(\gamma)$. -/
theorem not_isolated_of_first_integral_regular {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ}
    {H : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {T ε₀ : ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hH : ContDiffOn ℝ 1 H U)
    (hInt : ∀ x ∈ U, fderiv ℝ H x (V x) = 0)
    (hT : 0 < T) (hper : Function.Periodic γ T) (hnc : ¬ ∃ c, ∀ t, γ t = c)
    (hγU : ∀ t, γ t ∈ U) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hε₀ : 0 < ε₀) (hK_compact : IsCompact {x ∈ U | |H x - H (γ 0)| ≤ ε₀})
    (hReg : ∀ x ∈ Set.range γ, fderiv ℝ H x ≠ 0) :
    ∀ N : Set (ℝ × ℝ), IsOpen N → Set.range γ ⊆ N →
      ∃ (γ' : ℝ → ℝ × ℝ) (T' : ℝ), 0 < T' ∧ Function.Periodic γ' T' ∧
        (¬ ∃ c, ∀ t, γ' t = c) ∧ (∀ t, γ' t ∈ U) ∧ (∀ t, HasDerivAt γ' (V (γ' t)) t) ∧
        Set.range γ' ⊆ N ∧ Disjoint (Set.range γ') (Set.range γ) := by
  classical
  intro N hN hγN
  let c : ℝ := H (γ 0)
  have hcγ : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hrange_eq : Set.range γ = γ '' Icc 0 T := by
    refine Subset.antisymm ?_ (image_subset_range γ _)
    rintro _ ⟨t, rfl⟩
    let k : ℤ := ⌊t / T⌋
    refine ⟨t - (k : ℝ) * T, ⟨?_, ?_⟩, ?_⟩
    · linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
    · linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
    · simpa [zsmul_eq_mul, sub_add_cancel] using (hper.int_mul k (t - (k : ℝ) * T)).symm
  have hrange_compact : IsCompact (Set.range γ) :=
    hrange_eq ▸ isCompact_Icc.image_of_continuousOn hcγ.continuousOn
  have hγL : ∀ t : ℝ, γ t ∈ U ∧ H (γ t) = c := fun t ↦
    ⟨hγU t, const_along_orbit_of_first_integral hU hH hInt hγU hγ t⟩
  have hV_ne_range : ∀ x ∈ Set.range γ, V x ≠ 0 := fun _ ⟨t, ht⟩ ↦
    ht ▸ vecField_ne_zero_of_nonconstant_solution hU hV hγU hγ hnc t
  let chart : (p : Set.range γ) → LevelSliceChart U V H c p.val := fun p ↦
    Classical.choice (exists_levelSliceChart hU hV hH hInt
      (by obtain ⟨t, ht⟩ := p.property; exact ht ▸ hγU t)
      (by obtain ⟨t, ht⟩ :=
        p.property; exact ht ▸ (hγL t).2) (hV_ne_range p.val p.property) (hReg p.val p.property))
  let W_γ : Set (ℝ × ℝ) := ⋃ p : Set.range γ, (chart p).W
  have hW_γ_open : IsOpen W_γ := isOpen_iUnion fun p ↦ (chart p).hW_open
  have hrange_sub_W : Set.range γ ⊆ W_γ := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, (chart ⟨x, hx⟩).hpW⟩
  have hW_inter_sub : {x ∈ U | H x = c} ∩ W_γ ⊆ Set.range γ := by
    rintro x ⟨hxL, hxW⟩
    obtain ⟨p, hpx⟩ := mem_iUnion.mp hxW
    obtain ⟨t₁, ht₁⟩ := p.property
    obtain ⟨a, b, -, -, -, -, hcovers⟩ := levelSliceChart_visit_covers (chart p) hγL hγ
      (by rw [ht₁]; exact (chart p).hpW)
    obtain ⟨t, -, rfl⟩ := hcovers ⟨hxL, hpx⟩
    exact mem_range_self t
  let L_c : Set (ℝ × ℝ) := {x ∈ U | H x = c}
  have hL_c_closed : IsClosed L_c := by
    have heq : L_c = {x ∈ U | |H x - c| ≤ ε₀} ∩ H ⁻¹' {c} := by
      ext x; simp only [L_c, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨⟨h.1, by simp [h.2, hε₀.le]⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    exact heq ▸ (hH.continuousOn.mono (Set.sep_subset U _)).preimage_isClosed_of_isClosed
      hK_compact.isClosed isClosed_singleton
  have hL_c_compact : IsCompact L_c :=
    hK_compact.of_isClosed_subset hL_c_closed fun _ (hx : _ ∈ L_c) ↦
      ⟨hx.1, by rw [hx.2]; change |c - c| ≤ ε₀; simpa using hε₀.le⟩
  let L_rem : Set (ℝ × ℝ) := L_c \ Set.range γ
  have hL_rem_eq : L_rem = L_c \ W_γ := by
    ext x; simp only [L_rem, Set.mem_sdiff]
    exact ⟨fun ⟨hxL, hxr⟩ ↦ ⟨hxL, fun hxW ↦ hxr (hW_inter_sub ⟨hxL, hxW⟩)⟩,
      fun ⟨hxL, hxW⟩ ↦ ⟨hxL, fun hxr ↦ hxW (hrange_sub_W hxr)⟩⟩
  obtain ⟨U₁, N₂, hU₁_open, hN₂_open, hrange_U₁, hLrem_N₂, hdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact hrange_compact (hL_rem_eq ▸ hL_c_compact.diff hW_γ_open)
      disjoint_sdiff_self_right
  let G₀ : Set (ℝ × ℝ) := {x ∈ U | V x ≠ 0 ∧ fderiv ℝ H x ≠ 0}
  have hG₀_open : IsOpen G₀ := by
    have heq : G₀ = (U ∩ V ⁻¹' {0}ᶜ) ∩ (U ∩ (fderiv ℝ H) ⁻¹' {0}ᶜ) := by
      ext x
      simp only [G₀, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff]
      tauto
    exact heq ▸ (hV.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl).inter
      ((hH.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU
        isClosed_singleton.isOpen_compl)
  let N₁ : Set (ℝ × ℝ) := U₁ ∩ N ∩ G₀
  have hN₁_open : IsOpen N₁ := (hU₁_open.inter hN).inter hG₀_open
  have hrange_N₁ : Set.range γ ⊆ N₁ := fun x hx ↦ ⟨⟨hrange_U₁ hx, hγN hx⟩,
    ⟨by obtain ⟨t, rfl⟩ := hx; exact hγU t, hV_ne_range x hx, hReg x hx⟩⟩
  have hdisj₁₂ : Disjoint N₁ N₂ := hdisj.mono_left (inter_subset_left.trans inter_subset_left)
  let K : Set (ℝ × ℝ) := {x ∈ U | |H x - c| ≤ ε₀}
  let K_bad : Set (ℝ × ℝ) := K \ (N₁ ∪ N₂)
  have hη : ∃ η > 0, ∀ x ∈ K_bad, η ≤ |H x - c| := by
    rcases K_bad.eq_empty_or_nonempty with hemp | hne
    · exact ⟨ε₀, hε₀, fun x hx ↦ by simp [hemp] at hx⟩
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (hK_compact.diff (hN₁_open.union hN₂_open)).exists_isMinOn
        hne (((hH.continuousOn.sub continuousOn_const).abs).mono fun _ (hx : _ ∈ K_bad) ↦ hx.1.1)
      have hpos : 0 < |H x₀ - c| := abs_pos.mpr <| sub_ne_zero.mpr fun heq ↦ by
        by_cases hxr : x₀ ∈ Set.range γ
        · exact hx₀_mem.2 (Or.inl (hrange_N₁ hxr))
        · exact hx₀_mem.2 (Or.inr (hLrem_N₂ ⟨⟨hx₀_mem.1.1, heq⟩, hxr⟩))
      exact ⟨|H x₀ - c|, hpos, fun _ hx ↦ hx₀_min hx⟩
  obtain ⟨η, hη_pos, hη_le⟩ := hη
  let δ : ℝ := min ε₀ η
  have hδ_pos : 0 < δ := lt_min hε₀ hη_pos
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ, fderiv ℝ H (γ 0) v ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hReg (γ 0) (mem_range_self 0) (ContinuousLinearMap.ext hnone)
  have hd_line : HasDerivAt (fun t : ℝ ↦ H (γ 0 + t • v)) (fderiv ℝ H (γ 0) v) 0 := by
    have hHd : HasFDerivAt H (fderiv ℝ H (γ 0)) (γ 0 + (0 : ℝ) • v) := by
      simpa using ((hH.differentiableOn one_ne_zero (γ 0) (hγU 0)).differentiableAt
        (hU.mem_nhds (hγU 0))).hasFDerivAt
    exact hHd.comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (γ 0))
  have hfreq : ∃ᶠ t : ℝ in 𝓝 0, H (γ 0 + t • v) ≠ c := by
    by_contra hnot; rw [not_frequently] at hnot
    have hconst : (fun t : ℝ ↦ H (γ 0 + t • v)) =ᶠ[𝓝 0] fun _ ↦ c := hnot.mono fun _ ↦ not_ne_iff.mp
    exact hv (hd_line.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hconst))
  have hev_N₁ : ∀ᶠ t : ℝ in 𝓝 0, γ 0 + t • v ∈ N₁ :=
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ γ 0 + t • v) 0).preimage_mem_nhds
      (hN₁_open.mem_nhds (by simpa using hrange_N₁ (mem_range_self 0)))
  have hev_δ : ∀ᶠ t : ℝ in 𝓝 0, |H (γ 0 + t • v) - c| < δ :=
    ((hd_line.continuousAt.sub continuousAt_const).abs).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by simp [hδ_pos]))
  obtain ⟨t₀, ht₀_ne, ht₀_N₁, ht₀_δ⟩ := (hfreq.and_eventually (hev_N₁.and hev_δ)).exists
  let y : ℝ × ℝ := γ 0 + t₀ • v
  have hy_sub_U : N₁ ⊆ U := fun _ hx ↦ hx.2.1
  have hy_level_compact : IsCompact {x ∈ N₁ | H x = H y} := by
    have heq : {x ∈ N₁ | H x = H y} = (K ∩ H ⁻¹' {H y}) \ N₂ := by
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      refine ⟨fun ⟨hxN₁, hxH⟩ ↦ ⟨⟨⟨hy_sub_U hxN₁, by
          rw [hxH]; exact ht₀_δ.le.trans (min_le_left _ _)⟩, hxH⟩,
          fun hxN₂ ↦ disjoint_left.mp hdisj₁₂ hxN₁ hxN₂⟩, ?_⟩
      rintro ⟨⟨⟨hxU, hxabs⟩, hxH⟩, hxN₂⟩
      have hx_not_bad : x ∉ K_bad := fun hbad ↦ by
        have := (hη_le x hbad).trans_lt (hxH ▸ ht₀_δ)
        exact lt_irrefl _ (this.trans_le (min_le_right ε₀ η))
      have hx_union : x ∈ N₁ ∪ N₂ := by by_contra hnot; exact hx_not_bad ⟨⟨hxU, hxabs⟩, hnot⟩
      exact ⟨hx_union.resolve_right hxN₂, hxH⟩
    have hclosed_hy : IsClosed (K ∩ H ⁻¹' {H y}) :=
      (hH.continuousOn.mono (Set.sep_subset U _)).preimage_isClosed_of_isClosed
        hK_compact.isClosed isClosed_singleton
    exact heq ▸ (hK_compact.of_isClosed_subset hclosed_hy inter_subset_left).diff hN₂_open
  obtain ⟨γ', T', hT', hper', hnc', hγ'0, hγ'N₁, hγ'⟩ :=
    exists_periodicOrbit_on_compact_levelSet hN₁_open (hV.mono hy_sub_U) (hH.mono hy_sub_U)
      (fun x hx ↦ hInt x (hy_sub_U hx)) ht₀_N₁ hy_level_compact
      (fun x (hx : x ∈ N₁ ∧ H x = H y) ↦ hx.1.2.2.1)
      (fun x (hx : x ∈ N₁ ∧ H x = H y) ↦ hx.1.2.2.2)
  refine ⟨γ', T', hT', hper', hnc', fun t ↦ hy_sub_U (hγ'N₁ t), hγ',
    fun _ ⟨t, ht⟩ ↦ ht ▸ (hγ'N₁ t).1.2, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
  have h1 := const_along_orbit_of_first_integral hU hH hInt (fun r ↦ hy_sub_U (hγ'N₁ r)) hγ' t
  have h2 := const_along_orbit_of_first_integral hU hH hInt hγU hγ s
  rw [← hs, h2, hγ'0] at h1
  exact ht₀_ne h1.symm

/-- **Compact Regular Level-Set Global Center Theorem:** if $U \subseteq \mathbb{R} \times
\mathbb{R}$ is open, $V$ and $H$ are $C^1$ on $U$, $x_0 \in U$, $H$ is a first integral of $V$
with $x_0$ as its strict global minimum and only equilibrium and critical point in $U$, and every
sublevel set $\{x \in U \mid H(x) \le c\}$ is compact, then:
1. every $y \in U \setminus \{x_0\}$ lies on a nonconstant periodic orbit of $V$ in $U$,
2. no periodic orbit of $V$ in $U$ is isolated, and $\mathrm{d}H_{x_0} = 0$. -/
theorem global_center_of_coercive_first_integral {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ}
    {H : ℝ × ℝ → ℝ} {x₀ : ℝ × ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hH : ContDiffOn ℝ 1 H U) (hx₀ : x₀ ∈ U)
    (hInt : ∀ x ∈ U, fderiv ℝ H x (V x) = 0)
    (hV_ne : ∀ x ∈ U, x ≠ x₀ → V x ≠ 0)
    (hCompact : ∀ c : ℝ, IsCompact {x ∈ U | H x ≤ c})
    (hMin : ∀ x ∈ U, x ≠ x₀ → H x₀ < H x)
    (hReg : ∀ x ∈ U, x ≠ x₀ → fderiv ℝ H x ≠ 0) :
    (∀ y ∈ U, y ≠ x₀ →
      ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
        γ 0 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t)) ∧
    (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T → (¬ ∃ c, ∀ t, γ t = c) →
      (∀ t, γ t ∈ U) → (∀ t, HasDerivAt γ (V (γ t)) t) →
      ∀ N : Set (ℝ × ℝ), IsOpen N → Set.range γ ⊆ N →
        ∃ (γ' : ℝ → ℝ × ℝ) (T' : ℝ), 0 < T' ∧ Function.Periodic γ' T' ∧
          (¬ ∃ c, ∀ t, γ' t = c) ∧ (∀ t, γ' t ∈ U) ∧ (∀ t, HasDerivAt γ' (V (γ' t)) t) ∧
          Set.range γ' ⊆ N ∧ Disjoint (Set.range γ') (Set.range γ)) ∧
    fderiv ℝ H x₀ = 0 := by
  refine ⟨fun y hyU hyx₀ ↦ ?_, fun γ T hT hper hnc hγU hγ N hN hγN ↦ ?_, ?_⟩
  · let L : Set (ℝ × ℝ) := {x ∈ U | H x = H y}
    have hL_eq : L = {x ∈ U | H x ≤ H y} ∩ H ⁻¹' {H y} := by
      ext x; simp only [L, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    have hL_closed : IsClosed L := hL_eq ▸
      (hH.continuousOn.mono (Set.sep_subset U _)).preimage_isClosed_of_isClosed
        (hCompact (H y)).isClosed isClosed_singleton
    have hL_compact : IsCompact L :=
      (hCompact (H y)).of_isClosed_subset hL_closed fun _ (hx : _ ∈ L) ↦ ⟨hx.1, hx.2.le⟩
    have hL_ne : ∀ x ∈ L, x ≠ x₀ := fun x hx heq ↦ by
      linarith [hMin y hyU hyx₀, show H x₀ = H y from heq ▸ hx.2]
    exact exists_periodicOrbit_on_compact_levelSet hU hV hH hInt hyU hL_compact
      (fun x hx ↦ hV_ne x hx.1 (hL_ne x hx)) (fun x hx ↦ hReg x hx.1 (hL_ne x hx))
  · have hγ_ne_x₀ (t₀ : ℝ) (heq : γ t₀ = x₀) : False := hnc ⟨x₀, fun t ↦ by
      by_contra hne
      have h1 := const_along_orbit_of_first_integral hU hH hInt hγU hγ t
      have h2 := const_along_orbit_of_first_integral hU hH hInt hγU hγ t₀
      linarith [hMin (γ t) (hγU t) hne, show H (γ t₀) = H x₀ from heq ▸ rfl]⟩
    have hK_compact : IsCompact {x ∈ U | |H x - H (γ 0)| ≤ 1} := by
      let K₁ : Set (ℝ × ℝ) := {x ∈ U | H x ≤ H (γ 0) + 1}
      have heq : {x ∈ U | |H x - H (γ 0)| ≤ 1} = K₁ ∩ (fun x ↦ |H x - H (γ 0)|) ⁻¹' Iic 1 := by
        ext x; simp only [K₁, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]
        exact ⟨fun h ↦ ⟨⟨h.1, by linarith [(abs_le.mp h.2).2]⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      have hclosed : IsClosed {x ∈ U | |H x - H (γ 0)| ≤ 1} := heq ▸
        ((hH.continuousOn.sub continuousOn_const).abs.mono
          (Set.sep_subset U _)).preimage_isClosed_of_isClosed
          (hCompact (H (γ 0) + 1)).isClosed isClosed_Iic
      exact (hCompact (H (γ 0) + 1)).of_isClosed_subset hclosed
        fun x (hx : x ∈ U ∧ |H x - H (γ 0)| ≤ 1) ↦ ⟨hx.1, by linarith [(abs_le.mp hx.2).2]⟩
    exact not_isolated_of_first_integral_regular hU hV hH hInt hT hper hnc hγU hγ
      zero_lt_one hK_compact (fun _ ⟨t, ht⟩ ↦ ht ▸ hReg (γ t) (hγU t) (hγ_ne_x₀ t)) N hN hγN
  · exact IsLocalMin.fderiv_eq_zero (Filter.eventually_of_mem (hU.mem_nhds hx₀) fun x hx ↦
      (eq_or_ne x x₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hMin x hx h).le)

end FirstIntegral

/-! ### 4. Benchmark witnesses -/

section Witnesses

/-- **Bendixson–Dulac benchmark witness:** the planar linear spiral sink
$(x', y') = (-x + y, -x - y)$ has divergence $-2 < 0$ everywhere and therefore admits no
nonconstant periodic solution in $\mathbb{R}^2$. -/
theorem linearSink_no_periodicOrbit :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, HasDerivAt γ (- (γ t).1 + (γ t).2, - (γ t).1 - (γ t).2) t) := by
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1 + p.2, -p.1 - p.2)
  let ρ : ℝ × ℝ → ℝ := fun _ ↦ 1
  have hV : ContDiffOn ℝ 1 V Set.univ :=
    ((contDiff_fst.neg.add contDiff_snd).prodMk (contDiff_fst.neg.sub contDiff_snd)).contDiffOn
  have hdiv : ∀ x ∈ (Set.univ : Set (ℝ × ℝ)),
      fderiv ℝ (fun p ↦ (ρ p • V p).1) x (1, 0) +
        fderiv ℝ (fun p ↦ (ρ p • V p).2) x (0, 1) < 0 := fun x _ ↦ by
    let L₁ : (ℝ × ℝ) →L[ℝ] ℝ :=
      -(ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ
    let L₂ : (ℝ × ℝ) →L[ℝ] ℝ :=
      -(ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ
    have hd₁ : HasFDerivAt (fun p ↦ (ρ p • V p).1) L₁ x :=
      (show (fun p : ℝ × ℝ ↦ (ρ p • V p).1) = fun p ↦ -p.1 + p.2 from funext fun p ↦ by
        simp [ρ, V]) ▸ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg.add
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hd₂ : HasFDerivAt (fun p ↦ (ρ p • V p).2) L₂ x :=
      (show (fun p : ℝ × ℝ ↦ (ρ p • V p).2) = fun p ↦ -p.1 - p.2 from funext fun p ↦ by
        simp [ρ, V]) ▸ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg.sub
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    rw [hd₁.fderiv, hd₂.fderiv]; norm_num [L₁, L₂]
  rintro ⟨γ, T, hT, hper, hnc, hγ⟩
  exact bendixson_dulac_no_periodicOrbit_prod_of_lt_zero isOpen_univ convex_univ hV
    contDiffOn_const hdiv ⟨γ, T, hT, hper, hnc, fun _ ↦ mem_univ _, hγ⟩

/-- **Global center benchmark witness:** the harmonic oscillator $(x', y') = (-y, x)$ with
coercive first integral $H(x, y) = x^2 + y^2$ has $(0, 0)$ as a global center: every
$y \ne (0, 0)$ lies on a nonconstant periodic orbit and no periodic orbit is isolated. -/
theorem harmonicOscillator_global_center :
    (∀ y : ℝ × ℝ, y ≠ (0, 0) →
      ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
        γ 0 = y ∧ ∀ t, HasDerivAt γ (-(γ t).2, (γ t).1) t) ∧
    (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T → (¬ ∃ c, ∀ t, γ t = c) →
      (∀ t, HasDerivAt γ (-(γ t).2, (γ t).1) t) →
      ∀ N : Set (ℝ × ℝ), IsOpen N → Set.range γ ⊆ N →
        ∃ (γ' : ℝ → ℝ × ℝ) (T' : ℝ), 0 < T' ∧ Function.Periodic γ' T' ∧
          (¬ ∃ c, ∀ t, γ' t = c) ∧ (∀ t, HasDerivAt γ' (-(γ' t).2, (γ' t).1) t) ∧
          Set.range γ' ⊆ N ∧ Disjoint (Set.range γ') (Set.range γ)) := by
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.2, p.1)
  let H : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
  have hV : ContDiffOn ℝ 1 V Set.univ := (contDiff_snd.neg.prodMk contDiff_fst).contDiffOn
  have hH : ContDiffOn ℝ 1 H Set.univ :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn
  have hH_fd (x : ℝ × ℝ) :
      HasFDerivAt H ((2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).pow 2
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)).pow 2
    refine (h1.add h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p; simp
  have hInt : ∀ x ∈ (Set.univ : Set (ℝ × ℝ)), fderiv ℝ H x (V x) = 0 := fun x _ ↦ by
    rw [(hH_fd x).fderiv]; simp [V]; ring
  have hV_ne : ∀ x ∈ (Set.univ : Set (ℝ × ℝ)), x ≠ (0, 0) → V x ≠ 0 := fun x _ hne h0 ↦
    hne (Prod.ext (by simpa [V] using congrArg Prod.snd h0)
      (by have := congrArg Prod.fst h0; dsimp [V] at this; linarith))
  have hCompact : ∀ c : ℝ, IsCompact {x ∈ (Set.univ : Set (ℝ × ℝ)) | H x ≤ c} := fun c ↦ by
    let R : ℝ := Real.sqrt (max c 0)
    have hsub : {x ∈ (Set.univ : Set (ℝ × ℝ)) | H x ≤ c} ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
      rintro ⟨a, b⟩ ⟨_, hab⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le
        (Real.sqrt_sq_eq_abs a ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b, le_max_left c 0]))
        (Real.sqrt_sq_eq_abs b ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, le_max_left c 0]))
    have hclosed : IsClosed {x ∈ (Set.univ : Set (ℝ × ℝ)) | H x ≤ c} := by
      have heq : {x ∈ (Set.univ : Set (ℝ × ℝ)) | H x ≤ c} = H ⁻¹' Iic c := by ext x; simp
      exact heq ▸ isClosed_Iic.preimage (continuousOn_univ.mp hH.continuousOn)
    exact (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset hclosed hsub
  have hMin : ∀ x ∈ (Set.univ : Set (ℝ × ℝ)), x ≠ (0, 0) → H (0, 0) < H x := fun x _ hne ↦ by
    by_contra hle; push Not at hle
    simp only [H, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hle
    exact hne (Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
      (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]))
  have hReg : ∀ x ∈ (Set.univ : Set (ℝ × ℝ)), x ≠ (0, 0) → fderiv ℝ H x ≠ 0 := fun x _ hne h0 ↦ by
    have hev : fderiv ℝ H x x = 0 := by rw [h0]; simp
    rw [(hH_fd x).fderiv] at hev
    change 2 * x.1 * x.1 + 2 * x.2 * x.2 = 0 at hev
    have hpos := hMin x (mem_univ x) hne
    simp only [H, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hpos
    linarith
  obtain ⟨hg1, hg2, -⟩ := global_center_of_coercive_first_integral isOpen_univ hV hH (mem_univ _)
    hInt hV_ne hCompact hMin hReg
  refine ⟨fun y hy ↦ ?_, fun γ T hT hper hnc hγ N hN hγN ↦ ?_⟩
  · obtain ⟨γ, T, hT, hper, hnc, h0, -, hγ⟩ := hg1 y (mem_univ y) hy
    exact ⟨γ, T, hT, hper, hnc, h0, hγ⟩
  · obtain ⟨γ', T', hT', hper', hnc', -, hγ', hsub, hdisj⟩ :=
      hg2 γ T hT hper hnc (fun _ ↦ mem_univ _) hγ N hN hγN
    exact ⟨γ', T', hT', hper', hnc', hγ', hsub, hdisj⟩

/-- **Strict Lyapunov benchmark witness:** $t \mapsto \exp(-t)$ solves $\gamma' = -\gamma$ with
strictly decreasing Lyapunov function $H(x) = x$ and therefore admits no positive period. -/
theorem radialSink_not_periodic :
    ¬ ∃ T > 0, Function.Periodic (fun t : ℝ ↦ Real.exp (-t)) T :=
  not_periodic_of_strict_lyapunov (H := id) (d := fun t ↦ -Real.exp (-t))
    (fun t ↦ by simpa using (hasDerivAt_id t).neg.exp)
    (Or.inr fun t ↦ neg_lt_zero.mpr (Real.exp_pos _))

end Witnesses

end PaperLib.Dynamics.PlanarODE
