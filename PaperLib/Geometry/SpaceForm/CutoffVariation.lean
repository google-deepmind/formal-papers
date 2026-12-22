module

public import PaperLib.Geometry.SpaceForm.RadialCalculus
public import PaperLib.Geometry.Sphere.VoronoiComparison

import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Spherical Cutoff Integrals, Layer-Cake Comparison, and Cutoff Variation in Space Forms

This module connects the radial cutoff surface-area and volume functionals `SpaceForm.cutoffArea`
and `SpaceForm.cutoffVol` to spherical integrals against `(volume : Measure E).toSphere`, proves
the Fubini layer-cake comparison engine for superlevel-dominated radial angle functions, and
establishes the exact `s`-derivatives, lens area monotonicity, unique cutoff threshold
`SpaceForm.cutoffThreshold`, and strict monotonicity of the area-constrained cutoff volume
`SpaceForm.cutoffVolAtArea`.

## Main declarations

* `SpaceForm.cutoffDist`, `SpaceForm.integral_areaDensity_cutoffDist_eq_cutoffArea`,
  `SpaceForm.integral_volDensity_cutoffDist_eq_cutoffVol`: spherical cutoff distance and exact
  spherical integral representations of `cutoffArea` and `cutoffVol`.
* `SpaceForm.integral_comp_eq_add_integral_superlevel`,
  `SpaceForm.cutoffVol_sub_ratioFn_mul_cutoffArea_le`,
  `SpaceForm.key_comparison_of_superlevel_le`: Fubini layer-cake formula and unified key comparison
  theorem for superlevel-dominated measurable angle functions (covering both `b(s) > 0` and the
  equidistant endpoint `b(s) = 0`).
* `SpaceForm.hasDerivAt_volDensity_s_antideriv`, `SpaceForm.hasDerivAt_areaDensity_s_antideriv`,
  `SpaceForm.hasDerivAt_cutoffArea_s`, `SpaceForm.hasDerivAt_cutoffVol_s`,
  `SpaceForm.strictMonoOn_cutoffArea_pi_div_two`, `SpaceForm.continuousOn_cutoffArea_pi_div_two`:
  total-derivative identities, exact `s`-derivatives of `cutoffArea` and `cutoffVol`, and
  continuity/strict monotonicity of lens surface area in the inradius.
* `SpaceForm.existsUnique_cutoffThreshold`, `SpaceForm.cutoffThreshold`,
  `SpaceForm.cutoffVolAtArea`, `SpaceForm.hasDerivAt_cutoffThreshold`,
  `SpaceForm.hasDerivAt_cutoffVolAtArea`, `SpaceForm.strictMonoOn_cutoffVolAtArea`: unique
  area-matching cutoff threshold, its derivative, and strict monotonicity of the area-constrained
  cutoff volume.

## References

* Kostiantyn Drach, Kateryna Tatarko, *A complete solution to the reverse isoperimetric problem
  for $λ$-convex bodies*, arXiv:2610.40291 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SpaceForm

open Filter MeasureTheory Metric Real Set TauCeti
open scoped Topology

/-! ### Section 1: Spherical Cutoff Distance and Exact Cutoff Integrals -/

section CutoffDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical antipodal distance truncated at threshold `T`:
`cutoffDist e T ω = min (Metric.antipodalDist e ω) T`. -/
def cutoffDist (e : sphere (0 : E) 1) (T : ℝ) (ω : sphere (0 : E) 1) : ℝ :=
  min (antipodalDist e ω) T

/-- Unfolding lemma for `SpaceForm.cutoffDist`. -/
theorem cutoffDist_def (e : sphere (0 : E) 1) (T : ℝ) (ω : sphere (0 : E) 1) :
    cutoffDist e T ω = min (antipodalDist e ω) T := (rfl)

/-- `cutoffDist e T ω` is bounded above by `antipodalDist e ω`. -/
theorem cutoffDist_le_antipodalDist (e : sphere (0 : E) 1) (T : ℝ) (ω : sphere (0 : E) 1) :
    cutoffDist e T ω ≤ antipodalDist e ω := min_le_left _ _

/-- `cutoffDist e T ω` is bounded above by `T`. -/
theorem cutoffDist_le (e : sphere (0 : E) 1) (T : ℝ) (ω : sphere (0 : E) 1) :
    cutoffDist e T ω ≤ T := min_le_right _ _

/-- When `0 ≤ T`, `0 ≤ cutoffDist e T ω`. -/
theorem cutoffDist_nonneg (e : sphere (0 : E) 1) {T : ℝ} (hT : 0 ≤ T) (ω : sphere (0 : E) 1) :
    0 ≤ cutoffDist e T ω := le_min (antipodalDist_nonneg e ω) hT

/-- At `T = 0`, `cutoffDist e 0 ω = 0`. -/
@[simp, grind =]
theorem cutoffDist_zero (e : sphere (0 : E) 1) (ω : sphere (0 : E) 1) :
    cutoffDist e 0 ω = 0 := min_eq_right (antipodalDist_nonneg e ω)

/-- At `T = π / 2`, `cutoffDist e (π / 2) ω = antipodalDist e ω`. -/
@[simp, grind =]
theorem cutoffDist_pi_div_two (e : sphere (0 : E) 1) (ω : sphere (0 : E) 1) :
    cutoffDist e (Real.pi / 2) ω = antipodalDist e ω :=
  min_eq_left (antipodalDist_le_pi_div_two e ω)

/-- Continuity of `ω ↦ cutoffDist e T ω`. -/
theorem continuous_cutoffDist (e : sphere (0 : E) 1) (T : ℝ) :
    Continuous (cutoffDist e T) := by
  rw [show cutoffDist e T = fun ω ↦ min (sphereSetDist (antipodalPair e) ω) T from
    funext fun ω ↦ by rw [cutoffDist_def, antipodalDist_def]]
  exact (continuous_sphereSetDist (antipodalPair e)).min continuous_const

end CutoffDist

section ExactCutoffIntegrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_min_comp_eq {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (e : sphere (0 : E) 1) {f : ℝ → ℝ} {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ Real.pi / 2)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_mono : MonotoneOn f (Icc 0 T)) :
    ∫ ω, f (cutoffDist e T ω) ∂(volume : Measure E).toSphere = 2 * roundSphereVolume (n - 2) *
      ((∫ θ in (0 : ℝ)..T, f θ * Real.sin θ ^ (n - 2)) +
        f T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2)) := by
  have heq := integral_antipodalDist_eq (hdim ▸ hn) e (h := fun t ↦ f (min t T))
    fun _ ha _ hb hab ↦ hf_mono ⟨le_min ha.1 hT0, min_le_right _ _⟩
      ⟨le_min hb.1 hT0, min_le_right _ _⟩ (min_le_min_right T hab)
  rw [hdim] at heq; change ∫ ω, f (min (antipodalDist e ω) T) ∂(volume : Measure E).toSphere = _
  rw [heq]; congr 1
  have hsin : Continuous fun θ : ℝ ↦ Real.sin θ ^ (n - 2) := Real.continuous_sin.pow (n - 2)
  have hint1 : IntervalIntegrable (fun θ ↦ f (min θ T) * Real.sin θ ^ (n - 2)) volume 0 T :=
    ((hf_cont.mul hsin.continuousOn).intervalIntegrable_of_Icc hT0).congr fun θ hθ ↦ by
      rw [uIoc_of_le hT0] at hθ; dsimp only [Pi.mul_apply]; rw [min_eq_left hθ.2]
  have hint2 :
      IntervalIntegrable (fun θ ↦ f (min θ T) * Real.sin θ ^ (n - 2)) volume T (Real.pi / 2) :=
    ((hsin.const_mul (f T)).intervalIntegrable T (Real.pi / 2)).congr fun θ hθ ↦ by
      rw [uIoc_of_le hT] at hθ; rw [min_eq_right hθ.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    ← intervalIntegral.integral_const_mul]
  exact congrArg₂ (· + ·)
    (intervalIntegral.integral_congr fun θ hθ ↦ by rw [uIcc_of_le hT0] at hθ; rw [min_eq_left hθ.2])
    (intervalIntegral.integral_congr fun θ hθ ↦ by rw [uIcc_of_le hT] at hθ; rw [min_eq_right hθ.1])

private lemma continuousOn_density_Icc {n : ℕ} (hn : 2 ≤ n) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hT : T ≤ thetaMax c lam s)
    (hT_lt : radialB c lam s ≤ 0 → T < thetaMax c lam s) :
    ContinuousOn (areaDensity n c lam s) (Icc 0 T) ∧
      ContinuousOn (volDensity n c lam s) (Icc 0 T) :=
  ⟨fun _ hθ ↦ (hasDerivAt_areaDensity_theta hn hlam hs hθ.1 (hθ.2.trans hT)
      (fun hb ↦ hθ.2.trans_lt (hT_lt hb))).continuousAt.continuousWithinAt,
    fun _ hθ ↦ (hasDerivAt_volDensity_theta (by omega) hlam hs hθ.1 (hθ.2.trans hT)
      (fun hb ↦ hθ.2.trans_lt (hT_lt hb))).continuousAt.continuousWithinAt⟩

private lemma strictMonoOn_density_Icc {n : ℕ} (hn : 2 ≤ n) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hT : T ≤ thetaMax c lam s)
    (hT_lt : radialB c lam s ≤ 0 → T < thetaMax c lam s) :
    StrictMonoOn (areaDensity n c lam s) (Icc 0 T) ∧
      StrictMonoOn (volDensity n c lam s) (Icc 0 T) := by
  have hc := continuousOn_density_Icc hn hlam hs hT hT_lt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 T) hc.1 fun _ hθ ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Icc 0 T) hc.2 fun θ hθ ↦ ?_⟩
  · rw [interior_Icc] at hθ
    exact deriv_areaDensity_pos hn hlam hs hθ.1 (hθ.2.le.trans hT) fun hb ↦ hθ.2.trans (hT_lt hb)
  · rw [interior_Icc] at hθ
    rw [(hasDerivAt_volDensity_theta (by omega) hlam hs hθ.1.le (hθ.2.le.trans hT)
      (fun hb ↦ hθ.2.trans (hT_lt hb))).deriv]
    have := radialA_pos hlam hs; have := cosPhi_pos hlam hs hθ.1.le (hθ.2.le.trans hT)
    have := curvatureSine_radialLen_pos hlam hs hθ.1.le (hθ.2.le.trans hT)
      fun hb ↦ hθ.2.trans (hT_lt hb)
    have := Real.sin_pos_of_pos_of_lt_pi hθ.1 ((hθ.2.le.trans hT).trans_lt
      ((thetaMax_le_pi_div_two hlam hs).trans_lt (by linarith [Real.pi_pos])))
    positivity

/-- **Spherical integral representation of `cutoffArea`.**
For `2 ≤ n = finrank ℝ E`, admissible `s` with `b(s) ≥ 0`, and `T ∈ [0, π / 2]` (with `T < π / 2`
when `b(s) = 0`), integrating `areaDensity n c lam s (cutoffDist e T ω)` over `S^{n - 1}` yields
`cutoffArea n c lam s T`. -/
theorem integral_areaDensity_cutoffDist_eq_cutoffArea {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 2 ≤ n) (e : sphere (0 : E) 1) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s) (hT0 : 0 ≤ T)
    (hT : T ≤ Real.pi / 2) (hT_lt : radialB c lam s = 0 → T < Real.pi / 2) :
    ∫ ω, areaDensity n c lam s (cutoffDist e T ω) ∂(volume : Measure E).toSphere =
      cutoffArea n c lam s T := by
  have htm := thetaMax_of_radialB_nonneg hb
  have hlt : radialB c lam s ≤ 0 → T < thetaMax c lam s := fun h ↦ htm.symm ▸ hT_lt (h.antisymm hb)
  rw [cutoffArea_def]
  exact integral_min_comp_eq hdim hn e hT0 hT (continuousOn_density_Icc hn hlam hs (htm ▸ hT) hlt).1
    (strictMonoOn_density_Icc hn hlam hs (htm ▸ hT) hlt).1.monotoneOn

/-- **Spherical integral representation of `cutoffVol`.**
For `2 ≤ n = finrank ℝ E`, admissible `s` with `b(s) ≥ 0`, and `T ∈ [0, π / 2]` (with `T < π / 2`
when `b(s) = 0`), integrating `volDensity n c lam s (cutoffDist e T ω)` over `S^{n - 1}` yields
`cutoffVol n c lam s T`. -/
theorem integral_volDensity_cutoffDist_eq_cutoffVol {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 2 ≤ n) (e : sphere (0 : E) 1) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s) (hT0 : 0 ≤ T)
    (hT : T ≤ Real.pi / 2) (hT_lt : radialB c lam s = 0 → T < Real.pi / 2) :
    ∫ ω, volDensity n c lam s (cutoffDist e T ω) ∂(volume : Measure E).toSphere =
      cutoffVol n c lam s T := by
  have htm := thetaMax_of_radialB_nonneg hb
  have hlt : radialB c lam s ≤ 0 → T < thetaMax c lam s := fun h ↦ htm.symm ▸ hT_lt (h.antisymm hb)
  rw [cutoffVol_def]
  exact integral_min_comp_eq hdim hn e hT0 hT (continuousOn_density_Icc hn hlam hs (htm ▸ hT) hlt).2
    (strictMonoOn_density_Icc hn hlam hs (htm ▸ hT) hlt).2.monotoneOn

end ExactCutoffIntegrals

/-! ### Section 2: Fubini Layer-Cake Formula and Key Comparison Engine -/

section LayerCake

private lemma measurable_indicator_Icc {M : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 M)) :
    Measurable ((Icc 0 M).indicator f) := by
  classical
  rw [show (Icc 0 M).indicator f = (Icc 0 M).piecewise f 0 from by
    ext t; by_cases ht : t ∈ Icc 0 M <;> simp [ht]]
  exact ContinuousOn.measurable_piecewise hf continuousOn_const measurableSet_Icc

private lemma integrable_comp_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : α → ℝ} (hh : Measurable h) {M : ℝ} (hh_mem : ∀ ω, h ω ∈ Icc 0 M)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 M)) : Integrable (fun ω ↦ f (h ω)) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Integrable.of_bound ?_ (max C 0)
    (ae_of_all _ fun ω ↦ (hC _ (hh_mem ω)).trans (le_max_left _ _))
  rw [show (fun ω ↦ f (h ω)) = fun ω ↦ (Icc 0 M).indicator f (h ω) from
    funext fun ω ↦ (indicator_of_mem (hh_mem ω) f).symm]
  exact ((measurable_indicator_Icc hf).comp hh).aestronglyMeasurable

/-- **Fubini layer-cake identity for `C¹` functions on `[0, M]`.**
For any finite measure `μ`, measurable `h : α → ℝ` with values in `[0, M]` (`0 ≤ M`), and `H`
with continuous derivative `H'` on `[0, M]`,
`∫ ω, H (h ω) ∂μ = H 0 * μ.real univ + ∫ t in 0..M, H' t * μ.real {ω | t < h ω}`. -/
theorem integral_comp_eq_add_integral_superlevel {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {h : α → ℝ} (hh : Measurable h)
    {M : ℝ} (hM : 0 ≤ M) (hh_mem : ∀ ω, 0 ≤ h ω ∧ h ω ≤ M)
    {H H' : ℝ → ℝ} (hH : ∀ t ∈ Icc 0 M, HasDerivAt H (H' t) t)
    (hH'_cont : ContinuousOn H' (Icc 0 M)) :
    ∫ ω, H (h ω) ∂μ = H 0 * μ.real univ + ∫ t in (0 : ℝ)..M, H' t * μ.real {ω | t < h ω} := by
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn hH'_cont
  let S : Set (α × ℝ) := {p | p.2 < h p.1}; let ν : Measure ℝ := volume.restrict (Ioc 0 M)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let g : α × ℝ → ℝ := S.indicator (fun p ↦ (Icc 0 M).indicator H' p.2)
  have hg_meas : Measurable g := ((measurable_indicator_Icc hH'_cont).comp
    measurable_snd).indicator (measurableSet_lt measurable_snd (hh.comp measurable_fst))
  have hg_int : Integrable g (μ.prod ν) := Integrable.of_bound hg_meas.aestronglyMeasurable
    (max C' 0) (ae_of_all _ fun ⟨ω, t⟩ ↦ by
      dsimp only [g]; by_cases hp : (ω, t) ∈ S <;> simp only [hp, not_false_eq_true,
        indicator_of_mem, indicator_of_notMem, norm_zero, le_max_right]
      by_cases ht : t ∈ Icc 0 M
      · rw [indicator_of_mem ht]; exact (hC' t ht).trans (le_max_left _ _)
      · rw [indicator_of_notMem ht, norm_zero]; exact le_max_right _ _)
  have hHh_int : Integrable (fun ω ↦ H (h ω)) μ := integrable_comp_Icc hh hh_mem
    fun t ht ↦ (hH t ht).continuousAt.continuousWithinAt
  have hftc : ∀ ω, H (h ω) - H 0 = ∫ t, g (ω, t) ∂ν := fun ω ↦ by
    have hsub : Icc 0 (h ω) ⊆ Icc 0 M := Icc_subset_Icc_right (hh_mem ω).2
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hH t (hsub (uIcc_of_le (hh_mem ω).1 ▸ ht)))
      ((hH'_cont.mono hsub).intervalIntegrable_of_Icc (hh_mem ω).1),
      intervalIntegral.integral_of_le (hh_mem ω).1]
    have h_ae : (Iio (h ω) ∩ Ioc 0 M : Set ℝ) =ᵐ[volume] Ioc 0 (h ω) := by
      rw [show Iio (h ω) ∩ Ioc 0 M = Ioo 0 (h ω) from Set.ext fun t ↦
        ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.le.trans (hh_mem ω).2⟩⟩]
      exact Ioo_ae_eq_Ioc
    rw [← setIntegral_congr_set h_ae, ← Measure.restrict_restrict measurableSet_Iio,
      ← integral_indicator measurableSet_Iio]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      dsimp only [g, S]; by_cases hlt : t < h ω
      · rw [indicator_of_mem (show t ∈ Iio (h ω) from hlt),
          indicator_of_mem (show (ω, t) ∈ S from hlt),
          indicator_of_mem (show t ∈ Icc 0 M from ⟨ht.1.le, ht.2⟩)]
      · rw [indicator_of_notMem (show t ∉ Iio (h ω) from hlt),
          indicator_of_notMem (show (ω, t) ∉ S from hlt)]
  have hsub_int : ∫ ω, (H (h ω) - H 0) ∂μ = ∫ ω, H (h ω) ∂μ - H 0 * μ.real univ := by
    rw [integral_sub hHh_int (integrable_const _), integral_const, smul_eq_mul, mul_comm]
  have h_lhs : ∫ ω, (H (h ω) - H 0) ∂μ = ∫ t, ∫ ω, g (ω, t) ∂μ ∂ν := by
    simp_rw [hftc]; rw [← integral_prod g hg_int, integral_prod_symm g hg_int]
  have h_rhs : ∫ t, ∫ ω, g (ω, t) ∂μ ∂ν = ∫ t in (0 : ℝ)..M, H' t * μ.real {ω | t < h ω} := by
    rw [intervalIntegral.integral_of_le hM]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [show (fun ω ↦ g (ω, t)) = {ω | t < h ω}.indicator (fun _ ↦ H' t) from funext fun ω ↦ by
      dsimp only [g, S]; by_cases hlt : t < h ω
      · rw [indicator_of_mem (show (ω, t) ∈ S from hlt),
          indicator_of_mem (show t ∈ Icc 0 M from ⟨ht.1.le, ht.2⟩),
          indicator_of_mem (show ω ∈ {ω | t < h ω} from hlt)]
      · rw [indicator_of_notMem (show (ω, t) ∉ S from hlt),
          indicator_of_notMem (show ω ∉ {ω | t < h ω} from hlt)],
      integral_indicator_const _ (measurableSet_lt measurable_const hh), smul_eq_mul, mul_comm]
  linarith [hsub_int, h_lhs, h_rhs]

private lemma ratioFn_lt_of_lt {n : ℕ} (hn : 2 ≤ n) {c lam s a b : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 2) (ha_lt : radialB c lam s = 0 → a < Real.pi / 2)
    (hb0 : 0 ≤ b) (hb_le : b ≤ Real.pi / 2) (hb_lt : radialB c lam s = 0 → b < Real.pi / 2)
    (hlt : a < b) : ratioFn n c lam s a < ratioFn n c lam s b :=
  (lt_or_eq_of_le hb).elim (fun h ↦ strictMonoOn_ratioFn hn hlam hs h ⟨ha0, ha⟩ ⟨hb0, hb_le⟩ hlt)
    fun h ↦ strictMonoOn_ratioFn_Ico hn hlam hs hb ⟨ha0, ha_lt h.symm⟩ ⟨hb0, hb_lt h.symm⟩ hlt

/-- **Linear-combination Fubini comparison inequality.**
For `2 ≤ n = finrank ℝ E`, `λ > 0`, admissible `s` with `b(s) ≥ 0`, threshold `T ∈ [0, π / 2]`
(with `T < π / 2` when `b(s) = 0`), and measurable `Θ : S^{n - 1} → [0, π / 2]` (uniformly bounded
away from `π / 2` when `b(s) = 0`) whose superlevel sets are dominated by those of
`Metric.antipodalDist e`,
`cutoffVol n c lam s T - ratioFn n c lam s T * cutoffArea n c lam s T ≤
  ∫ ω, (volDensity n c lam s (Θ ω) - ratioFn n c lam s T * areaDensity n c lam s (Θ ω)) ∂σ`. -/
theorem cutoffVol_sub_ratioFn_mul_cutoffArea_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (e : sphere (0 : E) 1) {c lam s T : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
    (hb : 0 ≤ radialB c lam s) (hT0 : 0 ≤ T) (hT : T ≤ Real.pi / 2)
    (hT_lt : radialB c lam s = 0 → T < Real.pi / 2)
    {Θ : sphere (0 : E) 1 → ℝ} (hΘ_meas : Measurable Θ)
    (hΘ_mem : ∀ ω, 0 ≤ Θ ω ∧ Θ ω ≤ Real.pi / 2)
    (hΘ_lt : radialB c lam s = 0 → ∃ M < Real.pi / 2, ∀ ω, Θ ω ≤ M)
    (hsup : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (volume : Measure E).toSphere {ω | t < Θ ω} ≤
        (volume : Measure E).toSphere {ω | t < antipodalDist e ω}) :
    cutoffVol n c lam s T - ratioFn n c lam s T * cutoffArea n c lam s T ≤
      ∫ ω, (volDensity n c lam s (Θ ω) -
        ratioFn n c lam s T * areaDensity n c lam s (Θ ω)) ∂(volume : Measure E).toSphere := by
  set σ := (volume : Measure E).toSphere; set R := ratioFn n c lam s T
  have htm := thetaMax_of_radialB_nonneg hb
  obtain ⟨M, hTM, hΘM, hMle, hMlt⟩ : ∃ M : ℝ, T ≤ M ∧ (∀ ω, Θ ω ≤ M) ∧ M ≤ Real.pi / 2 ∧
      (radialB c lam s = 0 → M < Real.pi / 2) := by
    by_cases hb0 : radialB c lam s = 0
    · obtain ⟨M₀, hM₀, hΘM₀⟩ := hΘ_lt hb0
      exact ⟨max T M₀, le_max_left _ _, fun ω ↦ (hΘM₀ ω).trans (le_max_right _ _),
        max_le hT hM₀.le, fun _ ↦ max_lt (hT_lt hb0) hM₀⟩
    · exact ⟨Real.pi / 2, hT, fun ω ↦ (hΘ_mem ω).2, le_rfl, fun h ↦ absurd h hb0⟩
  have hM0 : 0 ≤ M := hT0.trans hTM; have hM_tm : M ≤ thetaMax c lam s := htm.symm ▸ hMle
  have hM_lt' : radialB c lam s ≤ 0 → M < thetaMax c lam s := fun h ↦
    htm.symm ▸ hMlt (h.antisymm hb)
  let H : ℝ → ℝ := fun t ↦ volDensity n c lam s t - R * areaDensity n c lam s t
  let H' : ℝ → ℝ := fun t ↦ deriv (volDensity n c lam s) t - R * deriv (areaDensity n c lam s) t
  have hH_deriv : ∀ t ∈ Icc 0 M, HasDerivAt H (H' t) t := fun t ht ↦ by
    have hV := hasDerivAt_volDensity_theta (n := n) (by omega) hlam hs ht.1 (ht.2.trans hM_tm)
      fun h ↦ ht.2.trans_lt (hM_lt' h)
    have hA := hasDerivAt_areaDensity_theta hn hlam hs ht.1 (ht.2.trans hM_tm)
      fun h ↦ ht.2.trans_lt (hM_lt' h)
    dsimp only [H, H']; rw [hV.deriv, hA.deriv]; exact hV.sub (hA.const_mul R)
  have hH'_cont : ContinuousOn H' (Icc 0 M) := by
    have hl : ContinuousOn (radialLen c lam s) (Icc 0 M) := fun _ hθ ↦
      (hasDerivAt_radialLen_theta hlam hs hθ.1 (hθ.2.trans hM_tm)
        fun h ↦ hθ.2.trans_lt (hM_lt' h)).continuousAt.continuousWithinAt
    have hp : ContinuousOn (cosPhi c lam s) (Icc 0 M) := fun _ hθ ↦
      (hasDerivAt_cosPhi_theta hlam hs hθ.1 (hθ.2.trans hM_tm)).continuousAt.continuousWithinAt
    have hp_ne : ∀ θ ∈ Icc 0 M, cosPhi c lam s θ ≠ 0 := fun θ hθ ↦
      (cosPhi_pos hlam hs hθ.1 (hθ.2.trans hM_tm)).ne'
    have hS := (contDiff_curvatureSine c).continuous.comp_continuousOn hl
    have hC := (contDiff_curvatureCosine c).continuous.comp_continuousOn hl
    have hV' : ContinuousOn (deriv (volDensity n c lam s)) (Icc 0 M) :=
      (((continuousOn_const.mul (hS.pow n)).mul Real.continuous_sin.continuousOn).div hp
        hp_ne).congr fun θ hθ ↦ (hasDerivAt_volDensity_theta (n := n) (by omega) hlam hs hθ.1
          (hθ.2.trans hM_tm) fun h ↦ hθ.2.trans_lt (hM_lt' h)).deriv
    have hA' : ContinuousOn (deriv (areaDensity n c lam s)) (Icc 0 M) :=
      (((((continuousOn_const.mul (hS.pow (n - 1))).mul Real.continuous_sin.continuousOn).div
        (hp.pow 3) fun θ hθ ↦ pow_ne_zero 3 (hp_ne θ hθ)).mul
        (((continuousOn_const.mul hC).mul hp).sub (continuousOn_const.mul hS)))).congr
        fun θ hθ ↦ (hasDerivAt_areaDensity_theta hn hlam hs hθ.1 (hθ.2.trans hM_tm)
          fun h ↦ hθ.2.trans_lt (hM_lt' h)).deriv
    exact hV'.sub (hA'.const_mul R)
  have hcut_mem : ∀ ω, 0 ≤ cutoffDist e T ω ∧ cutoffDist e T ω ≤ M := fun ω ↦
    ⟨cutoffDist_nonneg e hT0 ω, (cutoffDist_le e T ω).trans hTM⟩
  have hcut_meas := (continuous_cutoffDist e T).measurable
  have h1 := integral_comp_eq_add_integral_superlevel (μ := σ) hΘ_meas hM0
    (fun ω ↦ ⟨(hΘ_mem ω).1, hΘM ω⟩) hH_deriv hH'_cont
  have h2 := integral_comp_eq_add_integral_superlevel (μ := σ) hcut_meas hM0 hcut_mem
    hH_deriv hH'_cont
  have hdens_cont := continuousOn_density_Icc hn hlam hs hM_tm hM_lt'
  have hcut_eq : ∫ ω, H (cutoffDist e T ω) ∂σ =
      cutoffVol n c lam s T - R * cutoffArea n c lam s T := by
    dsimp only [H]
    rw [integral_sub (integrable_comp_Icc hcut_meas hcut_mem hdens_cont.2)
        ((integrable_comp_Icc hcut_meas hcut_mem hdens_cont.1).const_mul R),
      integral_const_mul,
      integral_volDensity_cutoffDist_eq_cutoffVol hdim hn e hlam hs hb hT0 hT hT_lt,
      integral_areaDensity_cutoffDist_eq_cutoffArea hdim hn e hlam hs hb hT0 hT hT_lt]
  have hint_mono : ∫ t in (0 : ℝ)..M, H' t * σ.real {ω | t < cutoffDist e T ω} ≤
      ∫ t in (0 : ℝ)..M, H' t * σ.real {ω | t < Θ ω} := by
    have hint_g : ∀ {g : sphere (0 : E) 1 → ℝ}, Measurable g →
        IntervalIntegrable (fun t ↦ H' t * σ.real {ω | t < g ω}) volume 0 M := fun {g} hg ↦ by
      obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn hH'_cont
      have hmono : Antitone (fun t : ℝ ↦ σ.real {ω | t < g ω}) := fun a b hab ↦
        measureReal_mono fun _ hω ↦ hab.trans_lt hω
      have hmeas : Measurable fun t : ℝ ↦ (Icc 0 M).indicator H' t * σ.real {ω | t < g ω} :=
        (measurable_indicator_Icc hH'_cont).mul hmono.measurable
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hM0).mpr
        ((IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable
          (max C' 0 * σ.real univ) (ae_of_all _ fun t ↦ ?_)).congr_fun (fun t ht ↦ by
            dsimp only; rw [indicator_of_mem (show t ∈ Icc 0 M from ⟨ht.1.le, ht.2⟩)])
            measurableSet_Ioc)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      refine mul_le_mul ?_ (measureReal_mono (subset_univ _)) measureReal_nonneg (le_max_right _ _)
      by_cases ht : t ∈ Icc 0 M
      · rw [indicator_of_mem ht]; exact (hC' t ht).trans (le_max_left _ _)
      · rw [indicator_of_notMem ht, abs_zero]; exact le_max_right _ _
    refine intervalIntegral.integral_mono_on_of_le_Ioo hM0 (hint_g hcut_meas) (hint_g hΘ_meas)
      fun t ht ↦ ?_
    have hV' := volDensity_deriv_eq_ratioFn_mul_areaDensity_deriv hn hlam hs ht.1.le
      (ht.2.le.trans hM_tm) fun h ↦ ht.2.trans_le (hM_lt' h).le
    have hH'_eq : H' t = (ratioFn n c lam s t - R) * deriv (areaDensity n c lam s) t := by
      dsimp only [H']; rw [hV']; ring
    have hA'_pos := deriv_areaDensity_pos hn hlam hs ht.1 (ht.2.le.trans hM_tm)
      fun h ↦ ht.2.trans (hM_lt' h)
    rw [← sub_nonneg, ← mul_sub, hH'_eq, mul_assoc]
    rcases lt_or_ge t T with hlt | hge
    · have hRle := sub_nonpos.mpr (ratioFn_lt_of_lt hn hlam hs hb ht.1.le (ht.2.le.trans hMle)
        (fun h ↦ ht.2.trans_le (hMlt h).le) hT0 hT hT_lt hlt).le
      have hmeas_le : σ.real {ω | t < Θ ω} ≤ σ.real {ω | t < cutoffDist e T ω} := by
        rw [show {ω | t < cutoffDist e T ω} = {ω | t < antipodalDist e ω} from by
          ext ω; simp only [mem_ofPred_eq, cutoffDist_def, lt_min_iff, hlt, and_true]]
        exact ENNReal.toReal_mono (measure_lt_top σ _).ne (hsup t ⟨ht.1, ht.2.trans_le hMle⟩)
      exact mul_nonneg_of_nonpos_of_nonpos hRle
        (mul_nonpos_of_nonneg_of_nonpos hA'_pos.le (sub_nonpos.mpr hmeas_le))
    · have hRge : 0 ≤ ratioFn n c lam s t - R := (eq_or_lt_of_le hge).elim
        (fun h ↦ by simp [← h, R]) fun hgt ↦ sub_nonneg.mpr
          (ratioFn_lt_of_lt hn hlam hs hb hT0 hT hT_lt ht.1.le (ht.2.le.trans hMle)
            (fun h ↦ ht.2.trans_le (hMlt h).le) hgt).le
      rw [show {ω | t < cutoffDist e T ω} = ∅ from by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (cutoffDist_le e T ω).trans hge, measureReal_empty, sub_zero]
      exact mul_nonneg hRge (mul_nonneg hA'_pos.le measureReal_nonneg)
  linarith [h1, h2, hcut_eq, hint_mono]

/-- **Key Comparison Theorem (`Thm:KeyA` / `Thm:ModelKeyA`).**
Under the hypotheses of `cutoffVol_sub_ratioFn_mul_cutoffArea_le` together with the area bound
`cutoffArea n c lam s T ≤ ∫ ω, areaDensity n c lam s (Θ ω) ∂σ`,
`cutoffVol n c lam s T ≤ ∫ ω, volDensity n c lam s (Θ ω) ∂σ`. -/
theorem key_comparison_of_superlevel_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (e : sphere (0 : E) 1) {c lam s T : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
    (hb : 0 ≤ radialB c lam s) (hT0 : 0 ≤ T) (hT : T ≤ Real.pi / 2)
    (hT_lt : radialB c lam s = 0 → T < Real.pi / 2)
    {Θ : sphere (0 : E) 1 → ℝ} (hΘ_meas : Measurable Θ)
    (hΘ_mem : ∀ ω, 0 ≤ Θ ω ∧ Θ ω ≤ Real.pi / 2)
    (hΘ_lt : radialB c lam s = 0 → ∃ M < Real.pi / 2, ∀ ω, Θ ω ≤ M)
    (hsup : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (volume : Measure E).toSphere {ω | t < Θ ω} ≤
        (volume : Measure E).toSphere {ω | t < antipodalDist e ω})
    (harea : cutoffArea n c lam s T ≤
      ∫ ω, areaDensity n c lam s (Θ ω) ∂(volume : Measure E).toSphere) :
    cutoffVol n c lam s T ≤ ∫ ω, volDensity n c lam s (Θ ω) ∂(volume : Measure E).toSphere := by
  have htm := thetaMax_of_radialB_nonneg hb
  have hRpos := ratioFn_pos hn hlam hs hT0 (htm.symm ▸ hT) fun h ↦ htm.symm ▸ hT_lt (h.antisymm hb)
  have hlin := cutoffVol_sub_ratioFn_mul_cutoffArea_le hdim hn e hlam hs hb hT0 hT hT_lt
    hΘ_meas hΘ_mem hΘ_lt hsup
  obtain ⟨M, hΘM, hMle, hMlt⟩ : ∃ M : ℝ, (∀ ω, Θ ω ≤ M) ∧ M ≤ Real.pi / 2 ∧
      (radialB c lam s = 0 → M < Real.pi / 2) := by
    by_cases hb0 : radialB c lam s = 0
    · obtain ⟨M₀, hM₀, hΘM₀⟩ := hΘ_lt hb0; exact ⟨M₀, hΘM₀, hM₀.le, fun _ ↦ hM₀⟩
    · exact ⟨Real.pi / 2, fun ω ↦ (hΘ_mem ω).2, le_rfl, fun h ↦ absurd h hb0⟩
  have hc := continuousOn_density_Icc hn hlam hs (htm.symm ▸ hMle)
    fun h ↦ htm.symm ▸ hMlt (h.antisymm hb)
  have hmem : ∀ ω, Θ ω ∈ Icc 0 M := fun ω ↦ ⟨(hΘ_mem ω).1, hΘM ω⟩
  rw [integral_sub (integrable_comp_Icc hΘ_meas hmem hc.2)
      ((integrable_comp_Icc hΘ_meas hmem hc.1).const_mul _), integral_const_mul] at hlin
  nlinarith

end LayerCake

/-! ### Section 3: Total-Derivative Identities, `s`-Derivatives, and Lens Area Monotonicity -/

section CutoffDerivativesS

/-- **Volume total-derivative identity (`Eq:ModelTotalDerivatives`).**
`(d/dθ) (sn_c(ℓ_s(θ))^{n - 1} sin^{n - 1} θ / (n - 1)) = ∂_s V_s(θ) * sin^{n - 2} θ`. -/
theorem hasDerivAt_volDensity_s_antideriv {n : ℕ} (hn : 2 ≤ n) {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) :
    HasDerivAt
      (fun t ↦ curvatureSine c (radialLen c lam s t) ^ (n - 1) * Real.sin t ^ (n - 1) /
        ((n : ℝ) - 1))
      (deriv (fun s' ↦ volDensity n c lam s' θ) s * Real.sin θ ^ (n - 2)) θ := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hp := (cosPhi_pos hlam hs hθ0 hθ).ne'
  have hS' := (hasDerivAt_curvatureSine c _).comp θ
    (hasDerivAt_radialLen_theta hlam hs hθ0 hθ hθ_lt)
  refine (((hS'.pow (n - 1)).mul ((Real.hasDerivAt_sin θ).pow (n - 1))).div_const
    ((n : ℝ) - 1)).congr_deriv ?_
  rw [(hasDerivAt_volDensity_s (n := n) hlam hs hθ0 hθ hθ_lt).deriv]
  simp only [Function.comp_apply, Pi.pow_apply]
  rw [Nat.cast_sub (by omega), Nat.cast_one, show n - 1 - 1 = n - 2 by omega]
  have hS_pow : curvatureSine c (radialLen c lam s θ) ^ (n - 2) *
      curvatureSine c (radialLen c lam s θ) = curvatureSine c (radialLen c lam s θ) ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hsin_pow : Real.sin θ ^ (n - 2) * Real.sin θ = Real.sin θ ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  field_simp [hn1, hp]; rw [← hsin_pow, ← hS_pow]; ring

/-- **Area total-derivative identity (`Eq:ModelTotalDerivatives`).**
`(d/dθ) (cn_c(ℓ_s(θ)) sn_c(ℓ_s(θ))^{n - 2} / cos φ_s(θ) * sin^{n - 1} θ) =
  ∂_s A_s(θ) * sin^{n - 2} θ`. -/
theorem hasDerivAt_areaDensity_s_antideriv {n : ℕ} (hn : 2 ≤ n) {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) :
    HasDerivAt
      (fun t ↦ curvatureCosine c (radialLen c lam s t) *
        curvatureSine c (radialLen c lam s t) ^ (n - 2) / cosPhi c lam s t *
        Real.sin t ^ (n - 1))
      (deriv (fun s' ↦ areaDensity n c lam s' θ) s * Real.sin θ ^ (n - 2)) θ := by
  have hp := (cosPhi_pos hlam hs hθ0 hθ).ne'
  have hl' := hasDerivAt_radialLen_theta hlam hs hθ0 hθ hθ_lt
  have h3 := radialLen_identity_three hlam hs hθ0 hθ hθ_lt
  have hcs := curvatureCosine_sq_add_mul_curvatureSine_sq c (radialLen c lam s θ)
  have hsin_pow : Real.sin θ ^ (n - 2) * Real.sin θ = Real.sin θ ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  refine (((((hasDerivAt_curvatureCosine c _).comp θ hl').mul
    (((hasDerivAt_curvatureSine c _).comp θ hl').pow (n - 2))).div
    (hasDerivAt_cosPhi_theta hlam hs hθ0 hθ) hp).mul
    ((Real.hasDerivAt_sin θ).pow (n - 1))).congr_deriv ?_
  rw [(hasDerivAt_areaDensity_s hn hlam hs hθ0 hθ hθ_lt).deriv]
  simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
    show n - 1 - 1 = n - 2 by omega]
  set C := curvatureCosine c (radialLen c lam s θ); set S := curvatureSine c (radialLen c lam s θ)
  set a := radialA c lam s; set p := cosPhi c lam s θ
  rcases eq_or_lt_of_le (show 2 ≤ n from hn) with rfl | hgt
  · simp only [Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_one]
    field_simp [hp]; linear_combination -a * Real.sin θ ^ 2 * p * hcs + a * Real.sin θ ^ 2 * h3
  · have hS_pow : S ^ (n - 2 - 1) * S = S ^ (n - 2) := by
      rw [← pow_succ, show n - 2 - 1 + 1 = n - 2 by omega]
    rw [show ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 by rw [Nat.cast_sub (by omega)]; norm_num]
    field_simp [hp]; rw [← hsin_pow]
    linear_combination
      ((n : ℝ) - 2) * C ^ 2 * a * Real.sin θ ^ 2 * Real.sin θ ^ (n - 2) * p * hS_pow -
      a * S ^ (n - 2) * Real.sin θ ^ 2 * p * Real.sin θ ^ (n - 2) * hcs +
      a * S ^ (n - 2) * Real.sin θ ^ 2 * Real.sin θ ^ (n - 2) * h3

private lemma mem_ball_of_Icc_sub {x x₀ r δ : ℝ} (hr : δ ≤ r / 2) (hδ : 0 < δ)
    (hx : x ∈ Icc (x₀ - δ) (x₀ + δ)) : x ∈ Metric.ball x₀ r := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]

private lemma exists_nhds_admissible_radial_bound {c lam s₀ T : ℝ}
    (hs₀ : AdmissibleRadius c lam s₀) (hb₀ : 0 < radialB c lam s₀) (hT : T ≤ Real.pi / 2) :
    ∃ δ > 0, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      AdmissibleRadius c lam s ∧ 0 < radialB c lam s ∧ T ≤ thetaMax c lam s := by
  have hopen_adm : IsOpen {s | AdmissibleRadius c lam s ∧ 0 < radialB c lam s} := by
    rw [show {s | AdmissibleRadius c lam s ∧ 0 < radialB c lam s} =
        ({s : ℝ | 0 < s} ∩ {s : ℝ | 0 < lam ^ 2 + c → s < lambdaBallRadius c lam}) ∩
          {s : ℝ | 0 < radialB c lam s} from by
      ext s; simp only [mem_ofPred_eq, mem_inter_iff, admissibleRadius_iff]]
    have h2 : IsOpen {s : ℝ | 0 < lam ^ 2 + c → s < lambdaBallRadius c lam} := by
      by_cases h : 0 < lam ^ 2 + c
      · simp only [h, true_imp_iff]; exact isOpen_Iio
      · simp [h]
    exact ((isOpen_lt continuous_const continuous_id).inter h2).inter
      (isOpen_lt continuous_const (continuous_radialB c lam))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_adm s₀ ⟨hs₀, hb₀⟩
  refine ⟨ε / 2, half_pos hε, fun s hs ↦ ?_⟩
  obtain ⟨hadm, hb⟩ := hball (mem_ball_of_Icc_sub le_rfl (half_pos hε) hs)
  exact ⟨hadm, hb, thetaMax_of_radialB_nonneg hb.le ▸ hT⟩

private lemma exists_nhds_admissible_lt_pi_div_two {c lam s₀ T : ℝ} (hlam : 0 < lam)
    (hs₀ : AdmissibleRadius c lam s₀) (hb₀ : 0 ≤ radialB c lam s₀) (hT0 : 0 ≤ T)
    (hT : T < Real.pi / 2) :
    ∃ δ > 0, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      AdmissibleRadius c lam s ∧ T < thetaMax c lam s := by
  rcases lt_or_eq_of_le hb₀ with hbpos | hbeq
  · obtain ⟨δ, hδ, h⟩ := exists_nhds_admissible_radial_bound hs₀ hbpos hT.le
    exact ⟨δ, hδ, fun s hs ↦ ⟨(h s hs).1, thetaMax_of_radialB_nonneg (h s hs).2.1.le ▸ hT⟩⟩
  · obtain ⟨hc, _, _⟩ := equidistant_of_radialB_nonpos hlam hs₀ hbeq.symm.le
    have hcos_pos : 0 < Real.cos T := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hT⟩
    have hcont : Continuous fun s ↦ Real.sqrt (-c) * radialA c lam s * Real.cos T +
        radialB c lam s :=
      ((continuous_const.mul (continuous_radialA c lam)).mul continuous_const).add
        (continuous_radialB c lam)
    have hval_pos : 0 < Real.sqrt (-c) * radialA c lam s₀ * Real.cos T + radialB c lam s₀ := by
      rw [← hbeq, add_zero]
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hc)) (radialA_pos hlam hs₀)) hcos_pos
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_const hcont))
      s₀ ⟨((admissibleRadius_iff c lam s₀).mp hs₀).1, hval_pos⟩
    have hneg : lam ^ 2 + c < 0 := by nlinarith [Real.sq_sqrt (neg_nonneg.mpr hc.le)]
    refine ⟨ε / 2, half_pos hε, fun s hs ↦ ?_⟩
    obtain ⟨hs_pos, hD_pos⟩ := hball (mem_ball_of_Icc_sub le_rfl (half_pos hε) hs)
    change 0 < s at hs_pos
    change 0 < Real.sqrt (-c) * radialA c lam s * Real.cos T + radialB c lam s at hD_pos
    have hs_adm : AdmissibleRadius c lam s :=
      (admissibleRadius_iff c lam s).mpr ⟨hs_pos, fun h ↦ absurd h hneg.not_gt⟩
    refine ⟨hs_adm, ?_⟩
    by_cases hbs : 0 ≤ radialB c lam s
    · exact thetaMax_of_radialB_nonneg hbs ▸ hT
    · push Not at hbs
      have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc); have ha := radialA_pos hlam hs_adm
      have hcos_gt : Real.cos (thetaMax c lam s) < Real.cos T := by
        rw [cos_thetaMax_of_radialB_nonpos hlam hs_adm hbs.le, div_lt_iff₀ (mul_pos hk ha)]
        linarith
      by_contra hle; push Not at hle
      linarith [Real.cos_le_cos_of_nonneg_of_le_pi (thetaMax_pos hlam hs_adm).le
        (hT.le.trans (by linarith [Real.pi_pos])) hle]

private lemma exists_nhds_admissible_cutoff {c lam s₀ T : ℝ} (hlam : 0 < lam)
    (hs₀ : AdmissibleRadius c lam s₀) (hb₀ : 0 ≤ radialB c lam s₀) (hT0 : 0 ≤ T)
    (hT : T ≤ Real.pi / 2) (hT_lt : radialB c lam s₀ = 0 → T < Real.pi / 2) :
    ∃ δ > 0, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      AdmissibleRadius c lam s ∧ T ≤ thetaMax c lam s ∧
        (radialB c lam s ≤ 0 → T < thetaMax c lam s) := by
  rcases lt_or_eq_of_le hb₀ with hbpos | hbeq
  · obtain ⟨δ, hδ, h⟩ := exists_nhds_admissible_radial_bound hs₀ hbpos hT
    exact ⟨δ, hδ, fun s hs ↦ ⟨(h s hs).1, (h s hs).2.2, fun hle ↦ absurd hle (h s hs).2.1.not_ge⟩⟩
  · obtain ⟨δ, hδ, h⟩ := exists_nhds_admissible_lt_pi_div_two hlam hs₀ hb₀ hT0 (hT_lt hbeq.symm)
    exact ⟨δ, hδ, fun s hs ↦ ⟨(h s hs).1, (h s hs).2.le, fun _ ↦ (h s hs).2⟩⟩

private lemma continuous_cosPhi_uncurry (c lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ cosPhi c lam p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ cosPhi c lam p.1 p.2) =
    fun p ↦ Real.sqrt (1 - radialA c lam p.1 ^ 2 * Real.sin p.2 ^ 2) from
      funext fun p ↦ cosPhi_def c lam p.1 p.2]
  exact Real.continuous_sqrt.comp (continuous_const.sub
    ((((continuous_radialA c lam).comp continuous_fst).pow 2).mul
      ((Real.continuous_sin.comp continuous_snd).pow 2)))

private lemma continuousOn_radialLen_uncurry {c lam s₁ s₂ T₁ T₂ : ℝ} (hlam : 0 < lam)
    (hT₁0 : 0 ≤ T₁)
    (hadm : ∀ s ∈ Icc s₁ s₂, AdmissibleRadius c lam s ∧ T₂ ≤ thetaMax c lam s ∧
      (radialB c lam s ≤ 0 → T₂ < thetaMax c lam s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ radialLen c lam p.1 p.2) (Icc s₁ s₂ ×ˢ Icc T₁ T₂) := by
  have hA : Continuous (fun p : ℝ × ℝ ↦ radialA c lam p.1) :=
    (continuous_radialA c lam).comp continuous_fst
  have hB : Continuous (fun p : ℝ × ℝ ↦ radialB c lam p.1) :=
    (continuous_radialB c lam).comp continuous_fst
  have hC : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hP := continuous_cosPhi_uncurry c lam
  rw [show (fun p : ℝ × ℝ ↦ radialLen c lam p.1 p.2) = fun p ↦
      if 0 < c then Real.arccos
        ((c * radialA c lam p.1 * Real.cos p.2 * cosPhi c lam p.1 p.2 + lam * radialB c lam p.1) /
          (c * cosPhi c lam p.1 p.2 ^ 2 + lam ^ 2)) / Real.sqrt c
      else if c = 0 then (cosPhi 0 lam p.1 p.2 - radialA 0 lam p.1 * Real.cos p.2) / lam
      else Real.log ((Real.sqrt (-c) * cosPhi c lam p.1 p.2 + lam) /
        (Real.sqrt (-c) * radialA c lam p.1 * Real.cos p.2 + radialB c lam p.1)) /
          Real.sqrt (-c) from funext fun p ↦ radialLen_def c lam p.1 p.2]
  rcases lt_trichotomy 0 c with hc | rfl | hc
  · simp only [hc, ↓reduceIte]
    exact (Real.continuous_arccos.comp_continuousOn ((((((continuous_const.mul hA).mul hC).mul
      hP).add (continuous_const.mul hB)).continuousOn).div (((continuous_const.mul
        (hP.pow 2)).add continuous_const).continuousOn) fun p _ ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; positivity)).div_const _
  · simp only [lt_irrefl, ↓reduceIte]; exact ((hP.sub (hA.mul hC)).div_const lam).continuousOn
  · simp only [hc.not_gt, hc.ne, ↓reduceIte]
    have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    have hD_pos : ∀ p ∈ Icc s₁ s₂ ×ˢ Icc T₁ T₂,
        0 < Real.sqrt (-c) * radialA c lam p.1 * Real.cos p.2 + radialB c lam p.1 := fun p hp ↦ by
      obtain ⟨hs, hTle, hTlt⟩ := hadm p.1 hp.1
      have hθ0 := hT₁0.trans hp.2.1; have ha := radialA_pos hlam hs
      rcases lt_or_ge 0 (radialB c lam p.1) with hb | hb
      · nlinarith [mul_nonneg (mul_pos hk ha).le (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos], (hp.2.2.trans hTle).trans (thetaMax_le_pi_div_two hlam hs)⟩)]
      · have hθlt := hp.2.2.trans_lt (hTlt hb)
        have htm_le : thetaMax c lam p.1 ≤ Real.pi :=
          (thetaMax_le_pi_div_two hlam hs).trans (by linarith [Real.pi_pos])
        have hcos_gt := Real.strictAntiOn_cos ⟨hθ0, hθlt.le.trans htm_le⟩
          ⟨(thetaMax_pos hlam hs).le, htm_le⟩ hθlt
        rw [cos_thetaMax_of_radialB_nonpos hlam hs hb] at hcos_gt
        have := mul_lt_mul_of_pos_left hcos_gt (mul_pos hk ha)
        rw [mul_div_cancel₀ _ (mul_pos hk ha).ne'] at this; linarith
    refine ContinuousOn.div_const (ContinuousOn.log ?_ fun p hp ↦ ?_) _
    · exact (((continuous_const.mul hP).add continuous_const).continuousOn).div
        ((((continuous_const.mul hA).mul hC).add hB).continuousOn) fun p hp ↦ (hD_pos p hp).ne'
    · have := cosPhi_pos hlam (hadm p.1 hp.1).1 (hT₁0.trans hp.2.1)
        (hp.2.2.trans (hadm p.1 hp.1).2.1)
      exact (div_pos (by positivity) (hD_pos p hp)).ne'

private lemma continuousOn_deriv_areaDensity_s_uncurry (n : ℕ) {c lam s₁ s₂ T₁ T₂ : ℝ}
    (hlam : 0 < lam) (hT₁0 : 0 ≤ T₁)
    (hadm : ∀ s ∈ Icc s₁ s₂, AdmissibleRadius c lam s ∧ T₂ ≤ thetaMax c lam s ∧
      (radialB c lam s ≤ 0 → T₂ < thetaMax c lam s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ((n : ℝ) - 1) * curvatureCosine c (radialLen c lam p.1 p.2) *
          curvatureSine c (radialLen c lam p.1 p.2) ^ (n - 2) / cosPhi c lam p.1 p.2 *
          Real.cos p.2 +
        radialA c lam p.1 * curvatureSine c (radialLen c lam p.1 p.2) ^ (n - 2) *
          Real.sin p.2 ^ 2 / cosPhi c lam p.1 p.2 ^ 2 *
          (((n : ℝ) - 1) * curvatureCosine c (radialLen c lam p.1 p.2) ^ 2 -
            radialB c lam p.1 * curvatureSine c (radialLen c lam p.1 p.2) /
              cosPhi c lam p.1 p.2)) (Icc s₁ s₂ ×ˢ Icc T₁ T₂) := by
  have hl := continuousOn_radialLen_uncurry hlam hT₁0 hadm
  have hp : ContinuousOn (fun p : ℝ × ℝ ↦ cosPhi c lam p.1 p.2) (Icc s₁ s₂ ×ˢ Icc T₁ T₂) :=
    (continuous_cosPhi_uncurry c lam).continuousOn
  have hp_ne : ∀ p ∈ Icc s₁ s₂ ×ˢ Icc T₁ T₂, cosPhi c lam p.1 p.2 ≠ 0 := fun p hp ↦
    (cosPhi_pos hlam (hadm p.1 hp.1).1 (hT₁0.trans hp.2.1) (hp.2.2.trans (hadm p.1 hp.1).2.1)).ne'
  have hS := (contDiff_curvatureSine c).continuous.comp_continuousOn hl
  have hC := (contDiff_curvatureCosine c).continuous.comp_continuousOn hl
  exact (((((continuousOn_const.mul hC).mul (hS.pow (n - 2))).div hp hp_ne).mul
    (Real.continuous_cos.comp continuous_snd).continuousOn).add
    ((((((continuous_radialA c lam).comp continuous_fst).continuousOn.mul
      (hS.pow (n - 2))).mul ((Real.continuous_sin.comp continuous_snd).continuousOn.pow 2)).div
      (hp.pow 2) fun p hp ↦ pow_ne_zero 2 (hp_ne p hp)).mul
      ((continuousOn_const.mul (hC.pow 2)).sub
        ((((continuous_radialB c lam).comp continuous_fst).continuousOn.mul hS).div hp hp_ne))))

private lemma hasDerivAt_integral_s_of_antideriv {s T δ : ℝ} (hδ : 0 < δ) (hT0 : 0 ≤ T)
    {f df G : ℝ → ℝ → ℝ}
    (hf_cont : ∀ s' ∈ Icc (s - δ) (s + δ), ContinuousOn (f s') (Icc 0 T))
    (hdf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ df p.1 p.2) (Icc (s - δ) (s + δ) ×ˢ Icc 0 T))
    (hderiv : ∀ s' ∈ Icc (s - δ) (s + δ), ∀ θ ∈ Ioc 0 T, HasDerivAt (f · θ) (df s' θ) s')
    (hantideriv : ∀ θ ∈ Icc 0 T, HasDerivAt (G s) (df s θ) θ) (hG0 : G s 0 = 0) :
    HasDerivAt (fun s' ↦ ∫ θ in (0 : ℝ)..T, f s' θ) (G s T) s := by
  let K : Set ℝ := Icc (s - δ) (s + δ)
  have hK_nhds : K ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hs_K : s ∈ K := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hdf_cont
  have hdf_s : ContinuousOn (df s) (Icc 0 T) :=
    hdf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hs_K, hθ⟩
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := f) (F' := df) (bound := fun _ ↦ max C 0) hK_nhds
    (Filter.eventually_of_mem hK_nhds fun s' hs' ↦
      ((hf_cont s' hs').intervalIntegrable_of_Icc hT0).aestronglyMeasurable_restrict_uIoc)
    ((hf_cont s hs_K).intervalIntegrable_of_Icc hT0)
    ((hdf_s.intervalIntegrable_of_Icc hT0).aestronglyMeasurable_restrict_uIoc)
    (ae_of_all _ fun θ hθ s' hs' ↦ by
      rw [uIoc_of_le hT0] at hθ; exact (hC (s', θ) ⟨hs', ⟨hθ.1.le, hθ.2⟩⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (ae_of_all _ fun θ hθ s' hs' ↦ by rw [uIoc_of_le hT0] at hθ; exact hderiv s' hs' θ hθ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ ↦ hantideriv θ (uIcc_of_le hT0 ▸ hθ)) (hdf_s.intervalIntegrable_of_Icc hT0)
  rw [hftc, hG0, sub_zero] at hparam; exact hparam.2

/-- **Exact `s`-derivative of `cutoffVol`.**
Differentiating `s ↦ cutoffVol n c lam s T` at an admissible `s` with `b(s) ≥ 0` and
`T ∈ [0, π / 2]` (`T < π / 2` if `b(s) = 0`) yields the closed-form total-derivative evaluation. -/
theorem hasDerivAt_cutoffVol_s {n : ℕ} (hn : 2 ≤ n) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s) (hT0 : 0 ≤ T)
    (hT : T ≤ Real.pi / 2) (hT_lt : radialB c lam s = 0 → T < Real.pi / 2) :
    HasDerivAt (fun s' ↦ cutoffVol n c lam s' T)
      (2 * roundSphereVolume (n - 2) *
        (curvatureSine c (radialLen c lam s T) ^ (n - 1) * Real.sin T ^ (n - 1) / ((n : ℝ) - 1) +
          deriv (fun s' ↦ volDensity n c lam s' T) s *
            ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2))) s := by
  obtain ⟨δ, hδ, hdom⟩ := exists_nhds_admissible_cutoff hlam hs hb hT0 hT hT_lt
  have hs_K : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hl_cont := continuousOn_radialLen_uncurry hlam le_rfl hdom
  have hS := (contDiff_curvatureSine c).continuous.comp_continuousOn hl_cont
  have hC := (contDiff_curvatureCosine c).continuous.comp_continuousOn hl_cont
  have hp : ContinuousOn (fun p : ℝ × ℝ ↦ cosPhi c lam p.1 p.2) (Icc (s - δ) (s + δ) ×ˢ Icc 0 T) :=
    (continuous_cosPhi_uncurry c lam).continuousOn
  have hdf_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      curvatureSine c (radialLen c lam p.1 p.2) ^ (n - 1) *
        (Real.cos p.2 + radialA c lam p.1 * curvatureCosine c (radialLen c lam p.1 p.2) *
          Real.sin p.2 ^ 2 / cosPhi c lam p.1 p.2) * Real.sin p.2 ^ (n - 2))
      (Icc (s - δ) (s + δ) ×ˢ Icc 0 T) :=
    ((hS.pow (n - 1)).mul ((Real.continuous_cos.comp continuous_snd).continuousOn.add
      ((((((continuous_radialA c lam).comp continuous_fst).continuousOn.mul hC).mul
        ((Real.continuous_sin.comp continuous_snd).continuousOn.pow 2)).div hp fun p hp ↦
          (cosPhi_pos hlam (hdom p.1 hp.1).1 hp.2.1 (hp.2.2.trans (hdom p.1 hp.1).2.1)).ne'))))
      |>.mul ((Real.continuous_sin.comp continuous_snd).continuousOn.pow (n - 2))
  have h1 := hasDerivAt_integral_s_of_antideriv hδ hT0
    (f := fun s' θ ↦ volDensity n c lam s' θ * Real.sin θ ^ (n - 2))
    (G := fun s' t ↦ curvatureSine c (radialLen c lam s' t) ^ (n - 1) *
      Real.sin t ^ (n - 1) / ((n : ℝ) - 1))
    (fun s' hs' ↦ (continuousOn_density_Icc hn hlam (hdom s' hs').1 (hdom s' hs').2.1
      (hdom s' hs').2.2).2.mul (Real.continuous_sin.pow _).continuousOn) hdf_cont
    (fun s' hs' θ hθ ↦ (hasDerivAt_volDensity_s (n := n) hlam (hdom s' hs').1 hθ.1.le
      (hθ.2.trans (hdom s' hs').2.1) fun h ↦ hθ.2.trans_lt ((hdom s' hs').2.2 h)).mul_const _)
    (fun θ hθ ↦ by
      have hd := hasDerivAt_volDensity_s_antideriv hn hlam (hdom s hs_K).1 hθ.1
        (hθ.2.trans (hdom s hs_K).2.1) fun h ↦ hθ.2.trans_lt ((hdom s hs_K).2.2 h)
      rwa [(hasDerivAt_volDensity_s (n := n) hlam (hdom s hs_K).1 hθ.1
        (hθ.2.trans (hdom s hs_K).2.1) fun h ↦ hθ.2.trans_lt ((hdom s hs_K).2.2 h)).deriv] at hd)
    (by rw [Real.sin_zero, zero_pow (by omega), mul_zero, zero_div])
  have htm := thetaMax_of_radialB_nonneg hb
  have h2 := hasDerivAt_volDensity_s (n := n) hlam hs hT0 (htm.symm ▸ hT)
    fun h ↦ htm.symm ▸ hT_lt (h.antisymm hb)
  rw [← h2.deriv] at h2
  rw [show (fun s' ↦ cutoffVol n c lam s' T) = fun s' ↦ 2 * roundSphereVolume (n - 2) *
      ((∫ θ in (0 : ℝ)..T, volDensity n c lam s' θ * Real.sin θ ^ (n - 2)) +
        volDensity n c lam s' T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2)) from
    funext fun s' ↦ cutoffVol_def n c lam s' T]
  exact (h1.add (h2.mul_const _)).const_mul _

/-- **Exact `s`-derivative of `cutoffArea`.**
Differentiating `s ↦ cutoffArea n c lam s T` at an admissible `s` with `b(s) ≥ 0` and
`T ∈ [0, π / 2]` (`T < π / 2` if `b(s) = 0`) yields the closed-form total-derivative evaluation. -/
theorem hasDerivAt_cutoffArea_s {n : ℕ} (hn : 2 ≤ n) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s) (hT0 : 0 ≤ T)
    (hT : T ≤ Real.pi / 2) (hT_lt : radialB c lam s = 0 → T < Real.pi / 2) :
    HasDerivAt (fun s' ↦ cutoffArea n c lam s' T)
      (2 * roundSphereVolume (n - 2) *
        (curvatureCosine c (radialLen c lam s T) *
            curvatureSine c (radialLen c lam s T) ^ (n - 2) / cosPhi c lam s T *
            Real.sin T ^ (n - 1) +
          deriv (fun s' ↦ areaDensity n c lam s' T) s *
            ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2))) s := by
  obtain ⟨δ, hδ, hdom⟩ := exists_nhds_admissible_cutoff hlam hs hb hT0 hT hT_lt
  have hs_K : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hdf_cont := (continuousOn_deriv_areaDensity_s_uncurry n hlam le_rfl hdom).mul
    ((Real.continuous_sin.comp continuous_snd).continuousOn.pow (n - 2))
  have h1 := hasDerivAt_integral_s_of_antideriv hδ hT0
    (f := fun s' θ ↦ areaDensity n c lam s' θ * Real.sin θ ^ (n - 2))
    (G := fun s' t ↦ curvatureCosine c (radialLen c lam s' t) *
      curvatureSine c (radialLen c lam s' t) ^ (n - 2) / cosPhi c lam s' t * Real.sin t ^ (n - 1))
    (fun s' hs' ↦ (continuousOn_density_Icc hn hlam (hdom s' hs').1 (hdom s' hs').2.1
      (hdom s' hs').2.2).1.mul (Real.continuous_sin.pow _).continuousOn) hdf_cont
    (fun s' hs' θ hθ ↦ (hasDerivAt_areaDensity_s hn hlam (hdom s' hs').1 hθ.1.le
      (hθ.2.trans (hdom s' hs').2.1) fun h ↦ hθ.2.trans_lt ((hdom s' hs').2.2 h)).mul_const _)
    (fun θ hθ ↦ by
      have hd := hasDerivAt_areaDensity_s_antideriv hn hlam (hdom s hs_K).1 hθ.1
        (hθ.2.trans (hdom s hs_K).2.1) fun h ↦ hθ.2.trans_lt ((hdom s hs_K).2.2 h)
      rwa [(hasDerivAt_areaDensity_s hn hlam (hdom s hs_K).1 hθ.1
        (hθ.2.trans (hdom s hs_K).2.1) fun h ↦ hθ.2.trans_lt ((hdom s hs_K).2.2 h)).deriv] at hd)
    (by rw [Real.sin_zero, zero_pow (by omega), mul_zero])
  have htm := thetaMax_of_radialB_nonneg hb
  have h2 := hasDerivAt_areaDensity_s hn hlam hs hT0 (htm.symm ▸ hT)
    fun h ↦ htm.symm ▸ hT_lt (h.antisymm hb)
  rw [← h2.deriv] at h2
  rw [show (fun s' ↦ cutoffArea n c lam s' T) = fun s' ↦ 2 * roundSphereVolume (n - 2) *
      ((∫ θ in (0 : ℝ)..T, areaDensity n c lam s' θ * Real.sin θ ^ (n - 2)) +
        areaDensity n c lam s' T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2)) from
    funext fun s' ↦ cutoffArea_def n c lam s' T]
  exact (h1.add (h2.mul_const _)).const_mul _

/-- **Lens surface-area strict monotonicity in the inradius.**
For fixed `n ≥ 2`, `c ∈ ℝ`, and `λ > 0`, the lens surface area `s ↦ cutoffArea n c lam s (π / 2)`
is strictly increasing on `{s | AdmissibleRadius c lam s ∧ 0 < radialB c lam s}`. -/
theorem strictMonoOn_cutoffArea_pi_div_two {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (fun s ↦ cutoffArea n c lam s (Real.pi / 2))
      {s | AdmissibleRadius c lam s ∧ 0 < radialB c lam s} := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁_pos : 0 < s₁ := ((admissibleRadius_iff c lam s₁).mp hs₁.1).1
  have hsub : Icc s₁ s₂ ⊆ {s | AdmissibleRadius c lam s ∧ 0 < radialB c lam s} := fun s hs ↦
    ⟨admissibleRadius_of_le (hs₁_pos.trans_le hs.1) hs.2 hs₂.1,
      (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ hs₂.2)
        fun h ↦ radialB_pos_of_lt hlam (hs₁_pos.trans_le hs.1) h hs₂.1 hs₂.2.le⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc s₁ s₂)
    (fun s hs ↦ (hasDerivAt_cutoffArea_s hn hlam (hsub hs).1 (hsub hs).2.le (by positivity) le_rfl
      fun h ↦ absurd h (hsub hs).2.ne').continuousAt.continuousWithinAt)
    (fun s hs ↦ ?_) (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  rw [interior_Icc] at hs; obtain ⟨hadm, hb⟩ := hsub ⟨hs.1.le, hs.2.le⟩
  rw [(hasDerivAt_cutoffArea_s hn hlam hadm hb.le (by positivity) le_rfl
    fun h ↦ absurd h hb.ne').deriv, intervalIntegral.integral_same, mul_zero, add_zero,
    Real.sin_pi_div_two, one_pow, mul_one]
  have htm := thetaMax_of_radialB_nonneg hb.le
  have := curvatureCosine_radialLen_pos hlam hadm (by positivity) htm.ge fun h ↦ absurd h hb.not_ge
  have := curvatureSine_radialLen_pos hlam hadm (by positivity) htm.ge fun h ↦ absurd h hb.not_ge
  have := cosPhi_pos hlam hadm (by positivity) htm.ge; have := roundSphereVolume_pos (n - 2)
  positivity

/-- Continuity of lens surface area `s ↦ cutoffArea n c lam s (π / 2)` on the positive-`b`
admissible set. -/
theorem continuousOn_cutoffArea_pi_div_two {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (fun s ↦ cutoffArea n c lam s (Real.pi / 2))
      {s | AdmissibleRadius c lam s ∧ 0 < radialB c lam s} := fun _ hs ↦
  (hasDerivAt_cutoffArea_s hn hlam hs.1 hs.2.le (by positivity) le_rfl
    fun h ↦ absurd h hs.2.ne').continuousAt.continuousWithinAt

end CutoffDerivativesS

/-! ### Section 4: Unique Cutoff Threshold and Area-Constrained Volume Monotonicity -/

section CutoffThreshold

private lemma sinPow_integral_pos {n : ℕ} {T : ℝ} (hT0 : 0 ≤ T) (hT : T < Real.pi / 2) :
    0 < ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2) :=
  intervalIntegral.integral_pos hT (Real.continuous_sin.pow _).continuousOn
    (fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hT0.trans hθ.1.le)
      (hθ.2.trans (by linarith [Real.pi_pos]))) _)
    ⟨Real.pi / 2, right_mem_Icc.mpr hT.le, by simp⟩

/-- **Existence and uniqueness of the area-matching cutoff threshold.**
Given `n ≥ 2`, `λ > 0`, admissible `s` with `b(s) ≥ 0`, and target surface area `A₀` satisfying
`cutoffArea n c lam s 0 ≤ A₀` and (when `b(s) > 0`) `A₀ ≤ cutoffArea n c lam s (π / 2)`, there
exists a unique `T ∈ [0, π / 2]` (with `T < π / 2` when `b(s) = 0`) such that
`cutoffArea n c lam s T = A₀`. -/
theorem existsUnique_cutoffThreshold {n : ℕ} (hn : 2 ≤ n) {c lam s A₀ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s)
    (hA₀_lo : cutoffArea n c lam s 0 ≤ A₀)
    (hA₀_hi : 0 < radialB c lam s → A₀ ≤ cutoffArea n c lam s (Real.pi / 2)) :
    ∃! T : ℝ, 0 ≤ T ∧ T ≤ Real.pi / 2 ∧ (radialB c lam s = 0 → T < Real.pi / 2) ∧
      cutoffArea n c lam s T = A₀ := by
  have htm := thetaMax_of_radialB_nonneg hb
  rcases lt_or_eq_of_le hb with hbpos | hbeq
  · have hcont : ContinuousOn (cutoffArea n c lam s) (Icc 0 (Real.pi / 2)) := fun T hT ↦
      (hasDerivAt_cutoffArea_T hn hlam hs hT.1 (htm.symm ▸ hT.2)
        fun h ↦ absurd h hbpos.not_ge).continuousAt.continuousWithinAt
    obtain ⟨T, hT, hTeq⟩ := intermediate_value_Icc (by positivity) hcont ⟨hA₀_lo, hA₀_hi hbpos⟩
    exact ⟨T, ⟨hT.1, hT.2, fun h ↦ absurd h hbpos.ne', hTeq⟩, fun T' ⟨hT'0, hT'le, _, hT'eq⟩ ↦
      (strictMonoOn_cutoffArea_T hn hlam hs hbpos).injOn ⟨hT'0, hT'le⟩ hT (hT'eq.trans hTeq.symm)⟩
  · have hb0 : radialB c lam s = 0 := hbeq.symm
    obtain ⟨U, hUA, hU0, hUlt⟩ := ((tendsto_atTop.mp
      (tendsto_cutoffArea_pi_div_two_of_radialB_eq_zero hn hlam hs hb0) A₀).and
      (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2))).exists
    have hcont : ContinuousOn (cutoffArea n c lam s) (Icc 0 U) := fun T hT ↦
      (hasDerivAt_cutoffArea_T hn hlam hs hT.1 (htm.symm ▸ hT.2.trans hUlt.le)
        fun _ ↦ htm.symm ▸ hT.2.trans_lt hUlt).continuousAt.continuousWithinAt
    obtain ⟨T, hT, hTeq⟩ := intermediate_value_Icc hU0.le hcont ⟨hA₀_lo, hUA⟩
    exact ⟨T, ⟨hT.1, hT.2.trans hUlt.le, fun _ ↦ hT.2.trans_lt hUlt, hTeq⟩,
      fun T' ⟨hT'0, _, hT'lt, hT'eq⟩ ↦ (strictMonoOn_cutoffArea_T_Ico hn hlam hs hb).injOn
        ⟨hT'0, hT'lt hb0⟩ ⟨hT.1, hT.2.trans_lt hUlt⟩ (hT'eq.trans hTeq.symm)⟩

/-- The unique area-matching cutoff threshold `T(s) ∈ [0, π / 2]` solving
`cutoffArea n c lam s T = A₀` (or `0` when no such threshold exists). -/
def cutoffThreshold (n : ℕ) (c lam A₀ s : ℝ) : ℝ :=
  @dite ℝ (∃ T : ℝ, 0 ≤ T ∧ T ≤ Real.pi / 2 ∧ (radialB c lam s = 0 → T < Real.pi / 2) ∧
      cutoffArea n c lam s T = A₀) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Unfolding lemma for `SpaceForm.cutoffThreshold`. -/
theorem cutoffThreshold_def (n : ℕ) (c lam A₀ s : ℝ) :
    cutoffThreshold n c lam A₀ s =
      @dite ℝ (∃ T : ℝ, 0 ≤ T ∧ T ≤ Real.pi / 2 ∧ (radialB c lam s = 0 → T < Real.pi / 2) ∧
          cutoffArea n c lam s T = A₀) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := (rfl)

/-- Specification of `SpaceForm.cutoffThreshold`: under the area bounds, `cutoffThreshold` lies in
`[0, π / 2]` (`< π / 2` if `b(s) = 0`) and satisfies `cutoffArea n c lam s T = A₀`. -/
theorem cutoffThreshold_spec {n : ℕ} (hn : 2 ≤ n) {c lam s A₀ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s)
    (hA₀_lo : cutoffArea n c lam s 0 ≤ A₀)
    (hA₀_hi : 0 < radialB c lam s → A₀ ≤ cutoffArea n c lam s (Real.pi / 2)) :
    0 ≤ cutoffThreshold n c lam A₀ s ∧ cutoffThreshold n c lam A₀ s ≤ Real.pi / 2 ∧
      (radialB c lam s = 0 → cutoffThreshold n c lam A₀ s < Real.pi / 2) ∧
      cutoffArea n c lam s (cutoffThreshold n c lam A₀ s) = A₀ := by
  have hex := (existsUnique_cutoffThreshold hn hlam hs hb hA₀_lo hA₀_hi).exists
  rw [cutoffThreshold_def, dite_eq_left hex]; exact Classical.choose_spec hex

/-- Uniqueness characterization of `SpaceForm.cutoffThreshold`. -/
theorem cutoffThreshold_eq_of_eq {n : ℕ} (hn : 2 ≤ n) {c lam s A₀ T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s)
    (hT0 : 0 ≤ T) (hT : T ≤ Real.pi / 2) (hT_lt : radialB c lam s = 0 → T < Real.pi / 2)
    (heq : cutoffArea n c lam s T = A₀) :
    cutoffThreshold n c lam A₀ s = T := by
  have hlo : cutoffArea n c lam s 0 ≤ A₀ := heq ▸ (lt_or_eq_of_le hb).elim
    (fun h ↦ (strictMonoOn_cutoffArea_T hn hlam hs h).monotoneOn ⟨le_rfl, by positivity⟩
      ⟨hT0, hT⟩ hT0)
    fun h ↦ (strictMonoOn_cutoffArea_T_Ico hn hlam hs hb).monotoneOn ⟨le_rfl, by positivity⟩
      ⟨hT0, hT_lt h.symm⟩ hT0
  have hhi : 0 < radialB c lam s → A₀ ≤ cutoffArea n c lam s (Real.pi / 2) := fun hbpos ↦
    heq ▸ (strictMonoOn_cutoffArea_T hn hlam hs hbpos).monotoneOn ⟨hT0, hT⟩
      ⟨by positivity, le_rfl⟩ hT
  exact (existsUnique_cutoffThreshold hn hlam hs hb hlo hhi).unique
    (cutoffThreshold_spec hn hlam hs hb hlo hhi) ⟨hT0, hT, hT_lt, heq⟩

/-- When `A₀ = cutoffArea n c lam s (π / 2)` with `b(s) > 0`, `cutoffThreshold = π / 2`. -/
theorem cutoffThreshold_eq_pi_div_two {n : ℕ} (hn : 2 ≤ n) {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 < radialB c lam s) :
    cutoffThreshold n c lam (cutoffArea n c lam s (Real.pi / 2)) s = Real.pi / 2 :=
  cutoffThreshold_eq_of_eq hn hlam hs hb.le (by positivity) le_rfl (fun h ↦ absurd h hb.ne') rfl

/-- Strict positivity `0 < cutoffThreshold` whenever `cutoffArea n c lam s 0 < A₀`. -/
theorem cutoffThreshold_pos_of_gt {n : ℕ} (hn : 2 ≤ n) {c lam s A₀ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s)
    (hA₀_lo : cutoffArea n c lam s 0 < A₀)
    (hA₀_hi : 0 < radialB c lam s → A₀ ≤ cutoffArea n c lam s (Real.pi / 2)) :
    0 < cutoffThreshold n c lam A₀ s := by
  obtain ⟨hT0, _, _, hTeq⟩ := cutoffThreshold_spec hn hlam hs hb hA₀_lo.le hA₀_hi
  exact lt_of_le_of_ne hT0 fun h0 ↦ by rw [← h0] at hTeq; linarith

/-- Strict upper bound `cutoffThreshold < π / 2` when `b(s) = 0` or `A₀ < cutoffArea(s, π / 2)`. -/
theorem cutoffThreshold_lt_pi_div_two_of_lt {n : ℕ} (hn : 2 ≤ n) {c lam s A₀ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s)
    (hA₀_lo : cutoffArea n c lam s 0 ≤ A₀)
    (hA₀_hi : 0 < radialB c lam s → A₀ < cutoffArea n c lam s (Real.pi / 2)) :
    cutoffThreshold n c lam A₀ s < Real.pi / 2 := by
  obtain ⟨_, hTle, hTlt, hTeq⟩ :=
    cutoffThreshold_spec hn hlam hs hb hA₀_lo fun h ↦ (hA₀_hi h).le
  exact (lt_or_eq_of_le hb).elim
    (fun hbpos ↦ lt_of_le_of_ne hTle fun hpi ↦ by rw [hpi] at hTeq; linarith [hA₀_hi hbpos])
    fun hbeq ↦ hTlt hbeq.symm

/-- Area-constrained cutoff volume `M(s) = V(s, T(s))`. -/
def cutoffVolAtArea (n : ℕ) (c lam A₀ s : ℝ) : ℝ :=
  cutoffVol n c lam s (cutoffThreshold n c lam A₀ s)

/-- Unfolding lemma for `SpaceForm.cutoffVolAtArea`. -/
theorem cutoffVolAtArea_def (n : ℕ) (c lam A₀ s : ℝ) :
    cutoffVolAtArea n c lam A₀ s = cutoffVol n c lam s (cutoffThreshold n c lam A₀ s) := (rfl)

private lemma continuous_sinPow_tail (n : ℕ) :
    Continuous fun T : ℝ ↦ ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2) :=
  continuous_iff_continuousAt.mpr fun T ↦
    let h := Real.continuous_sin.pow (n - 2)
    (intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable T (Real.pi / 2))
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt).continuousAt

private lemma continuousOn_cutoffVol_uncurry {n : ℕ} {c lam s₁ s₂ T₁ T₂ : ℝ}
    (hlam : 0 < lam) (hs₁₂ : s₁ ≤ s₂) (hT₁0 : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    (hadm : ∀ s ∈ Icc s₁ s₂, AdmissibleRadius c lam s ∧ T₂ ≤ thetaMax c lam s ∧
      (radialB c lam s ≤ 0 → T₂ < thetaMax c lam s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ cutoffVol n c lam p.1 p.2) (Icc s₁ s₂ ×ˢ Icc T₁ T₂) := by
  have hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ volDensity n c lam p.1 p.2)
      (Icc s₁ s₂ ×ˢ Icc 0 T₂) := by
    rw [show (fun p : ℝ × ℝ ↦ volDensity n c lam p.1 p.2) =
      fun p ↦ ∫ t in (0 : ℝ)..(radialLen c lam p.1 p.2), curvatureSine c t ^ (n - 1) from
        funext fun p ↦ volDensity_def n c lam p.1 p.2]
    exact (continuous_iff_continuousAt.mpr fun x ↦
      let hc := (contDiff_curvatureSine c).continuous.pow (n - 1)
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt).comp_continuousOn
      (continuousOn_radialLen_uncurry hlam le_rfl hadm)
  have hsub : Icc s₁ s₂ ×ˢ Icc T₁ T₂ ⊆ Icc s₁ s₂ ×ˢ Icc 0 T₂ :=
    prod_mono Subset.rfl (Icc_subset_Icc_left hT₁0)
  let clamp : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max s₁ (min s₂ p.1), max 0 (min T₂ p.2))
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hclamp_mem : ∀ p, clamp p ∈ Icc s₁ s₂ ×ˢ Icc 0 T₂ := fun p ↦
    ⟨⟨le_max_left _ _, max_le hs₁₂ (min_le_left _ _)⟩,
     ⟨le_max_left _ _, max_le (hT₁0.trans hT₁₂) (min_le_left _ _)⟩⟩
  let g : ℝ → ℝ → ℝ := fun s θ ↦
    volDensity n c lam (clamp (s, θ)).1 (clamp (s, θ)).2 * Real.sin θ ^ (n - 2)
  have hg_cont : Continuous g.uncurry := (hV_cont.comp_continuous hclamp_cont hclamp_mem).mul
    ((Real.continuous_sin.pow (n - 2)).comp continuous_snd)
  have hint_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..p.2, volDensity n c lam p.1 θ * Real.sin θ ^ (n - 2))
      (Icc s₁ s₂ ×ˢ Icc T₁ T₂) :=
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hg_cont)
      |>.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le (hT₁0.trans hp.2.1)] at hθ
        simp only [g, clamp, min_eq_right hp.1.2, max_eq_right hp.1.1,
          min_eq_right (hθ.2.trans hp.2.2), max_eq_right hθ.1]
  rw [show (fun p : ℝ × ℝ ↦ cutoffVol n c lam p.1 p.2) = fun p ↦ 2 * roundSphereVolume (n - 2) *
      ((∫ θ in (0 : ℝ)..p.2, volDensity n c lam p.1 θ * Real.sin θ ^ (n - 2)) +
        volDensity n c lam p.1 p.2 * ∫ θ in p.2..(Real.pi / 2), Real.sin θ ^ (n - 2)) from
    funext fun p ↦ cutoffVol_def n c lam p.1 p.2]
  exact continuousOn_const.mul (hint_cont.add
    ((hV_cont.mono hsub).mul ((continuous_sinPow_tail n).comp continuous_snd).continuousOn))

private lemma cutoffArea_lt_iff_cutoffArea {n : ℕ} (hn : 2 ≤ n) {c lam s a b : ℝ}
    (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 2) (ha_lt : radialB c lam s = 0 → a < Real.pi / 2)
    (hb0 : 0 ≤ b) (hb_le : b ≤ Real.pi / 2) (hb_lt : radialB c lam s = 0 → b < Real.pi / 2) :
    cutoffArea n c lam s a < cutoffArea n c lam s b ↔ a < b :=
  (lt_or_eq_of_le hb).elim
    (fun h ↦ (strictMonoOn_cutoffArea_T hn hlam hs h).lt_iff_lt ⟨ha0, ha⟩ ⟨hb0, hb_le⟩)
    fun h ↦ (strictMonoOn_cutoffArea_T_Ico hn hlam hs hb).lt_iff_lt
      ⟨ha0, ha_lt h.symm⟩ ⟨hb0, hb_lt h.symm⟩

private lemma admissible_radialB_nonneg_of_Icc {c lam s₁ s₂ : ℝ} (hlam : 0 < lam)
    (hs₁_adm : AdmissibleRadius c lam s₁) (hs₂_adm : AdmissibleRadius c lam s₂)
    (hb₂ : 0 ≤ radialB c lam s₂) {s : ℝ} (hs : s ∈ Icc s₁ s₂) :
    AdmissibleRadius c lam s ∧ 0 ≤ radialB c lam s :=
  ⟨admissibleRadius_of_le (((admissibleRadius_iff c lam s₁).mp hs₁_adm).1.trans_le hs.1)
      hs.2 hs₂_adm,
    (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ hb₂) fun h ↦ (radialB_pos_of_lt hlam
      (((admissibleRadius_iff c lam s₁).mp hs₁_adm).1.trans_le hs.1) h hs₂_adm hb₂).le⟩

private lemma continuousWithinAt_cutoffThreshold_of_Icc {n : ℕ} (hn : 2 ≤ n)
    {c lam A₀ s₁ s₂ s₀ : ℝ} (hlam : 0 < lam) (hs₀ : s₀ ∈ Icc s₁ s₂)
    (hs₁_adm : AdmissibleRadius c lam s₁) (hs₂_adm : AdmissibleRadius c lam s₂)
    (hb₂ : 0 ≤ radialB c lam s₂) (hlo : ∀ s ∈ Icc s₁ s₂, cutoffArea n c lam s 0 ≤ A₀)
    (hhi : ∀ s ∈ Icc s₁ s₂, 0 < radialB c lam s → A₀ ≤ cutoffArea n c lam s (Real.pi / 2)) :
    ContinuousWithinAt (cutoffThreshold n c lam A₀) (Icc s₁ s₂) s₀ := by
  have hs_adm := fun s hs ↦ admissible_radialB_nonneg_of_Icc hlam hs₁_adm hs₂_adm hb₂ (s := s) hs
  have hspec := fun s hs ↦ cutoffThreshold_spec hn hlam (hs_adm s hs).1 (hs_adm s hs).2
    (hlo s hs) (hhi s hs)
  set T₀ := cutoffThreshold n c lam A₀ s₀; obtain ⟨hT₀0, hT₀le, hT₀lt, hT₀eq⟩ := hspec s₀ hs₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ : ∃ δ > 0, ∀ s ∈ Icc s₁ s₂, dist s s₀ < δ →
      T₀ - ε < cutoffThreshold n c lam A₀ s := by
    by_cases h0 : T₀ = 0
    · exact ⟨1, one_pos, fun s hs _ ↦ by linarith [(hspec s hs).1]⟩
    · set T_l := max 0 (T₀ - ε / 2); have hTl0 : 0 ≤ T_l := le_max_left _ _
      have hTl_lt : T_l < T₀ := max_lt (lt_of_le_of_ne hT₀0 (Ne.symm h0)) (by linarith)
      have hTl_pi : T_l < Real.pi / 2 := hTl_lt.trans_le hT₀le
      have hval_lt : cutoffArea n c lam s₀ T_l < A₀ := hT₀eq ▸
        (cutoffArea_lt_iff_cutoffArea hn hlam (hs_adm s₀ hs₀).1 (hs_adm s₀ hs₀).2
          hTl0 hTl_pi.le (fun _ ↦ hTl_pi) hT₀0 hT₀le hT₀lt).mpr hTl_lt
      obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.mp
        ((hasDerivAt_cutoffArea_s hn hlam (hs_adm s₀ hs₀).1 (hs_adm s₀ hs₀).2 hTl0 hTl_pi.le
          fun _ ↦ hTl_pi).continuousAt.eventually (Iio_mem_nhds hval_lt))
      refine ⟨δ', hδ', fun s hs hdist ↦ ?_⟩; obtain ⟨hTs0, hTsle, hTslt, hTseq⟩ := hspec s hs
      have := (cutoffArea_lt_iff_cutoffArea hn hlam (hs_adm s hs).1 (hs_adm s hs).2
        hTl0 hTl_pi.le (fun _ ↦ hTl_pi) hTs0 hTsle hTslt).mp (hTseq.symm ▸ hball' hdist)
      linarith [le_max_right (0 : ℝ) (T₀ - ε / 2)]
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ : ∃ δ > 0, ∀ s ∈ Icc s₁ s₂, dist s s₀ < δ →
      cutoffThreshold n c lam A₀ s < T₀ + ε := by
    by_cases hpi : T₀ = Real.pi / 2
    · exact ⟨1, one_pos, fun s hs _ ↦ by linarith [(hspec s hs).2.1]⟩
    · set T_r := min (T₀ + ε / 2) ((T₀ + Real.pi / 2) / 2)
      have hT₀lt' : T₀ < Real.pi / 2 := lt_of_le_of_ne hT₀le hpi
      have hTr_gt : T₀ < T_r := lt_min (by linarith) (by linarith)
      have hTr_pi : T_r < Real.pi / 2 := min_lt_of_right_lt (by linarith)
      have hTr0 : 0 ≤ T_r := hT₀0.trans hTr_gt.le
      have hval_gt : A₀ < cutoffArea n c lam s₀ T_r := hT₀eq ▸
        (cutoffArea_lt_iff_cutoffArea hn hlam (hs_adm s₀ hs₀).1 (hs_adm s₀ hs₀).2
          hT₀0 hT₀le hT₀lt hTr0 hTr_pi.le (fun _ ↦ hTr_pi)).mpr hTr_gt
      obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.mp
        ((hasDerivAt_cutoffArea_s hn hlam (hs_adm s₀ hs₀).1 (hs_adm s₀ hs₀).2 hTr0 hTr_pi.le
          fun _ ↦ hTr_pi).continuousAt.eventually (Ioi_mem_nhds hval_gt))
      refine ⟨δ', hδ', fun s hs hdist ↦ ?_⟩; obtain ⟨hTs0, hTsle, hTslt, hTseq⟩ := hspec s hs
      have := (cutoffArea_lt_iff_cutoffArea hn hlam (hs_adm s hs).1 (hs_adm s hs).2
        hTs0 hTsle hTslt hTr0 hTr_pi.le (fun _ ↦ hTr_pi)).mp (hTseq.symm ▸ hball' hdist)
      linarith [min_le_left (T₀ + ε / 2) ((T₀ + Real.pi / 2) / 2)]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hδ₁_prop s hs (hd.trans_le (min_le_left _ _))],
    by linarith [hδ₂_prop s hs (hd.trans_le (min_le_right _ _))]⟩

private lemma continuousOn_deriv_cutoffArea_uncurry {n : ℕ} (hn : 2 ≤ n)
    {c lam s₁ s₂ T₁ T₂ : ℝ} (hlam : 0 < lam) (hT₁0 : 0 ≤ T₁) (hT₂lt : T₂ < Real.pi / 2)
    (hadm : ∀ s ∈ Icc s₁ s₂, AdmissibleRadius c lam s ∧ 0 ≤ radialB c lam s) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (cutoffArea n c lam · p.2) p.1) (Icc s₁ s₂ ×ˢ Icc T₁ T₂) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (cutoffArea n c lam p.1) p.2)
        (Icc s₁ s₂ ×ˢ Icc T₁ T₂) := by
  have hadm' : ∀ s ∈ Icc s₁ s₂, AdmissibleRadius c lam s ∧ T₂ ≤ thetaMax c lam s ∧
      (radialB c lam s ≤ 0 → T₂ < thetaMax c lam s) := fun s hs ↦
    let htm := thetaMax_of_radialB_nonneg (hadm s hs).2
    ⟨(hadm s hs).1, htm.symm ▸ hT₂lt.le, fun _ ↦ htm.symm ▸ hT₂lt⟩
  have hl := continuousOn_radialLen_uncurry hlam hT₁0 hadm'
  have hp : ContinuousOn (fun p : ℝ × ℝ ↦ cosPhi c lam p.1 p.2) (Icc s₁ s₂ ×ˢ Icc T₁ T₂) :=
    (continuous_cosPhi_uncurry c lam).continuousOn
  have hp_ne : ∀ p ∈ Icc s₁ s₂ ×ˢ Icc T₁ T₂, cosPhi c lam p.1 p.2 ≠ 0 := fun p hp ↦
    (cosPhi_pos hlam (hadm p.1 hp.1).1 (hT₁0.trans hp.2.1)
      (hp.2.2.trans (hadm' p.1 hp.1).2.1)).ne'
  have hS := (contDiff_curvatureSine c).continuous.comp_continuousOn hl
  have hC := (contDiff_curvatureCosine c).continuous.comp_continuousOn hl
  have hsin : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin p.2) (Icc s₁ s₂ ×ˢ Icc T₁ T₂) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hsin_int : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ θ in p.2..(Real.pi / 2), Real.sin θ ^ (n - 2))
      (Icc s₁ s₂ ×ˢ Icc T₁ T₂) := ((continuous_sinPow_tail n).comp continuous_snd).continuousOn
  have hdsA := continuousOn_deriv_areaDensity_s_uncurry n hlam hT₁0 hadm'
  have hdTA := ((((((continuous_radialA c lam).comp continuous_fst).continuousOn.mul
      (hS.pow (n - 1))).mul hsin).div (hp.pow 3) fun p hp ↦ pow_ne_zero 3 (hp_ne p hp)).mul
      (((hC.const_mul (n : ℝ)).mul hp).sub (hS.const_mul lam)))
  refine ⟨(((((hC.mul (hS.pow (n - 2))).div hp hp_ne).mul (hsin.pow (n - 1))).add
      (hdsA.mul hsin_int)).const_mul (2 * roundSphereVolume (n - 2))).congr fun p hp ↦ ?_,
    ((hdTA.mul hsin_int).const_mul (2 * roundSphereVolume (n - 2))).congr fun p hp ↦ ?_⟩
  · symm; have hθ0 := hT₁0.trans hp.2.1; have hθlt := hp.2.2.trans_lt hT₂lt
    have htm := thetaMax_of_radialB_nonneg (hadm p.1 hp.1).2
    rw [(hasDerivAt_cutoffArea_s hn hlam (hadm p.1 hp.1).1 (hadm p.1 hp.1).2 hθ0 hθlt.le
      fun _ ↦ hθlt).deriv, (hasDerivAt_areaDensity_s hn hlam (hadm p.1 hp.1).1 hθ0
        (htm.symm ▸ hθlt.le) fun _ ↦ htm.symm ▸ hθlt).deriv]; rfl
  · symm; have hθ0 := hT₁0.trans hp.2.1; have hθlt := hp.2.2.trans_lt hT₂lt
    have htm := thetaMax_of_radialB_nonneg (hadm p.1 hp.1).2
    rw [(hasDerivAt_cutoffArea_T hn hlam (hadm p.1 hp.1).1 hθ0 (htm.symm ▸ hθlt.le)
      fun _ ↦ htm.symm ▸ hθlt).deriv, (hasDerivAt_areaDensity_theta hn hlam (hadm p.1 hp.1).1 hθ0
        (htm.symm ▸ hθlt.le) fun _ ↦ htm.symm ▸ hθlt).deriv]; rfl

private lemma hasDerivAt_bivariate_comp {F : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {s₀ T₀ dT : ℝ}
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (s₀, T₀)) (hT0 : T s₀ = T₀) (hT : HasDerivAt T dT s₀)
    (hFs : ∀ p ∈ U, HasDerivAt (F · p.2) (deriv (F · p.2) p.1) p.1)
    (hFT : ∀ p ∈ U, HasDerivAt (F p.1) (deriv (F p.1) p.2) p.2)
    (hFs_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (F · p.2) p.1) (s₀, T₀))
    (hFT_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (s₀, T₀)) :
    HasDerivAt (fun s ↦ F s (T s)) (deriv (F · T₀) s₀ + deriv (F s₀) T₀ * dT) s₀ := by
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun s t ↦ .smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (F · t) s)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun s t ↦ .smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (F s) t)
  have hfderiv : HasFDerivAt (Function.uncurry F)
      ((f₁ s₀ (T s₀)).coprod (f₂ s₀ (T s₀))) (s₀, T s₀) := by
    rw [hT0]
    exact (hasStrictFDerivAt_uncurry_coprod (f := F) (f₁ := f₁) (f₂ := f₂)
      (Filter.eventually_of_mem hU fun p hp ↦ (hFs p hp).hasFDerivAt)
      (Filter.eventually_of_mem hU fun p hp ↦ (hFT p hp).hasFDerivAt)
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).continuous.continuousAt.comp hFs_c)
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).continuous.continuousAt.comp
        hFT_c)).hasFDerivAt
  have hcomp := (hfderiv.comp s₀ ((hasDerivAt_id s₀).hasFDerivAt.prodMk hT.hasFDerivAt)).hasDerivAt
  exact hcomp.congr_deriv (by simp [f₁, f₂, hT0, mul_comm])

/-- **Differentiability of the area-matching cutoff threshold `s ↦ T(s)`.**
At any admissible `s` with `0 < b(s)` where `T(s) ∈ (0, π / 2)`, `s ↦ cutoffThreshold n c lam A₀ s`
is differentiable with derivative `- ∂_s A(s, T(s)) / ∂_T A(s, T(s))`. -/
theorem hasDerivAt_cutoffThreshold {n : ℕ} (hn : 2 ≤ n) {c lam A₀ s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 < radialB c lam s)
    (hA₀_lo : cutoffArea n c lam s 0 < A₀) (hA₀_hi : A₀ < cutoffArea n c lam s (Real.pi / 2)) :
    HasDerivAt (cutoffThreshold n c lam A₀)
      (-deriv (fun s' ↦ cutoffArea n c lam s' (cutoffThreshold n c lam A₀ s)) s /
        deriv (cutoffArea n c lam s) (cutoffThreshold n c lam A₀ s)) s := by
  set T₀ := cutoffThreshold n c lam A₀ s
  have hT₀_pos : 0 < T₀ := cutoffThreshold_pos_of_gt hn hlam hs hb.le hA₀_lo fun _ ↦ hA₀_hi.le
  have hT₀_lt : T₀ < Real.pi / 2 :=
    cutoffThreshold_lt_pi_div_two_of_lt hn hlam hs hb.le hA₀_lo.le fun _ ↦ hA₀_hi
  obtain ⟨δ₀, hδ₀, hdom₀⟩ := exists_nhds_admissible_radial_bound hs hb le_rfl
  obtain ⟨δ₁, hδ₁, h0_near⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_cutoffArea_s hn hlam hs hb.le le_rfl (by positivity)
      fun h ↦ absurd h hb.ne').continuousAt.eventually (Iio_mem_nhds hA₀_lo))
  obtain ⟨δ₂, hδ₂, hpi_near⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_cutoffArea_s hn hlam hs hb.le (by positivity) le_rfl
      fun h ↦ absurd h hb.ne').continuousAt.eventually (Ioi_mem_nhds hA₀_hi))
  set δs := min δ₀ (min (δ₁ / 2) (δ₂ / 2)); set δT := min (T₀ / 2) ((Real.pi / 2 - T₀) / 2)
  have hδs : 0 < δs := lt_min hδ₀ (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hδT : 0 < δT := lt_min (half_pos hT₀_pos) (half_pos (sub_pos.mpr hT₀_lt))
  have hbox_s : ∀ s' ∈ Icc (s - δs) (s + δs), AdmissibleRadius c lam s' ∧ 0 < radialB c lam s' ∧
      cutoffArea n c lam s' 0 < A₀ ∧ A₀ < cutoffArea n c lam s' (Real.pi / 2) := fun s' hs' ↦ by
    have hmem0 : s' ∈ Icc (s - δ₀) (s + δ₀) :=
      ⟨by linarith [hs'.1, min_le_left δ₀ (min (δ₁ / 2) (δ₂ / 2))],
       by linarith [hs'.2, min_le_left δ₀ (min (δ₁ / 2) (δ₂ / 2))]⟩
    exact ⟨(hdom₀ s' hmem0).1, (hdom₀ s' hmem0).2.1,
      h0_near (mem_ball_of_Icc_sub ((min_le_right _ _).trans (min_le_left _ _)) hδs hs'),
      hpi_near (mem_ball_of_Icc_sub ((min_le_right _ _).trans (min_le_right _ _)) hδs hs')⟩
  have hT_cont : ContinuousAt (cutoffThreshold n c lam A₀) s :=
    (continuousWithinAt_cutoffThreshold_of_Icc hn hlam ⟨by linarith, by linarith⟩
      (hbox_s (s - δs) ⟨le_rfl, by linarith⟩).1 (hbox_s (s + δs) ⟨by linarith, le_rfl⟩).1
      (hbox_s (s + δs) ⟨by linarith, le_rfl⟩).2.1.le (fun s' hs' ↦ (hbox_s s' hs').2.2.1.le)
      fun s' hs' _ ↦ (hbox_s s' hs').2.2.2.le).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hT1_nn : 0 ≤ T₀ - δT := by linarith [min_le_left (T₀ / 2) ((Real.pi / 2 - T₀) / 2)]
  have hT2_lt : T₀ + δT < Real.pi / 2 := by
    linarith [min_le_right (T₀ / 2) ((Real.pi / 2 - T₀) / 2)]
  let U := Icc (s - δs) (s + δs) ×ˢ Icc (T₀ - δT) (T₀ + δT)
  have hU : U ∈ 𝓝 (s, T₀) := prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
    (Icc_mem_nhds (by linarith) (by linarith))
  have hpart := continuousOn_deriv_cutoffArea_uncurry hn hlam (s₁ := s - δs) (s₂ := s + δs)
    (T₁ := T₀ - δT) (T₂ := T₀ + δT) hT1_nn hT2_lt
    fun s' hs' ↦ ⟨(hbox_s s' hs').1, (hbox_s s' hs').2.1.le⟩
  have hFT_ne : deriv (cutoffArea n c lam s) T₀ ≠ 0 := by
    have htm := thetaMax_of_radialB_nonneg hb.le
    rw [(hasDerivAt_cutoffArea_T hn hlam hs hT₀_pos.le (htm.symm ▸ hT₀_lt.le)
      fun h ↦ absurd h hb.not_ge).deriv]
    have := roundSphereVolume_pos (n - 2); have := sinPow_integral_pos (n := n) hT₀_pos.le hT₀_lt
    have := deriv_areaDensity_pos hn hlam hs hT₀_pos (htm.symm ▸ hT₀_lt.le)
      fun h ↦ absurd h hb.not_ge
    positivity
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun s' t ↦ .smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (cutoffArea n c lam · t) s')
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun s' t ↦ .smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (cutoffArea n c lam s') t)
  have df₁ : ∀ᶠ p in 𝓝 (s, T₀), HasFDerivAt (cutoffArea n c lam · p.2) (f₁ p.1 p.2) p.1 :=
    Filter.eventually_of_mem hU fun p hp ↦ by
      have hd := hasDerivAt_cutoffArea_s hn hlam (hbox_s p.1 hp.1).1 (hbox_s p.1 hp.1).2.1.le
        (hT1_nn.trans hp.2.1) (hp.2.2.trans hT2_lt.le) fun h ↦ absurd h (hbox_s p.1 hp.1).2.1.ne'
      rw [← hd.deriv] at hd; exact hd.hasFDerivAt
  have df₂ : ∀ᶠ p in 𝓝 (s, T₀), HasFDerivAt (cutoffArea n c lam p.1 ·) (f₂ p.1 p.2) p.2 :=
    Filter.eventually_of_mem hU fun p hp ↦ by
      have htm := thetaMax_of_radialB_nonneg (hbox_s p.1 hp.1).2.1.le
      have hd := hasDerivAt_cutoffArea_T hn hlam (hbox_s p.1 hp.1).1 (hT1_nn.trans hp.2.1)
        (htm.symm ▸ hp.2.2.trans hT2_lt.le) fun h ↦ absurd h (hbox_s p.1 hp.1).2.1.not_ge
      rw [← hd.deriv] at hd; exact hd.hasFDerivAt
  have smul1 := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).continuous
  have cf₁ : ContinuousAt ↿f₁ (s, T₀) := smul1.continuousAt.comp (hpart.1.continuousAt hU)
  have cf₂ : ContinuousAt ↿f₂ (s, T₀) := smul1.continuousAt.comp (hpart.2.continuousAt hU)
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hFT_ne)
  have he : (e : ℝ →L[ℝ] ℝ) = f₂ s T₀ := by ext; simp [e, f₂]
  have if₂u : (f₂ s T₀).IsInvertible := he ▸ ⟨e, rfl⟩
  have himp :=
    (hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u).hasFDerivAt.hasDerivAt
  have heq_ev : implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u =ᶠ[𝓝 s]
      cutoffThreshold n c lam A₀ := by
    have hiff := eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
    have hA₀_eq := (cutoffThreshold_spec hn hlam hs hb.le hA₀_lo.le fun _ ↦ hA₀_hi.le).2.2.2
    filter_upwards [(continuousAt_id.prodMk hT_cont).eventually hiff,
      Icc_mem_nhds (by linarith : s - δs < s) (by linarith : s < s + δs)] with s' hs'_iff hs'_Icc
    exact hs'_iff.mp ((cutoffThreshold_spec hn hlam (hbox_s s' hs'_Icc).1
      (hbox_s s' hs'_Icc).2.1.le (hbox_s s' hs'_Icc).2.2.1.le
      fun _ ↦ (hbox_s s' hs'_Icc).2.2.2.le).2.2.2.trans hA₀_eq.symm)
  refine (himp.congr_of_eventuallyEq heq_ev.symm).congr_deriv ?_
  have hinv : (f₂ s T₀).inverse = (e.symm : ℝ →L[ℝ] ℝ) := he ▸ ContinuousLinearMap.inverse_equiv e
  simp [hinv, e, f₁, div_eq_inv_mul, mul_comm]

/-- **Exact positive derivative of `cutoffVolAtArea` (`Eq:ModelPositiveDerivative`).**
At any admissible `s` with `0 < b(s)` where
`cutoffArea n c lam s 0 < A₀ < cutoffArea n c lam s (π / 2)`, `s ↦ cutoffVolAtArea n c lam A₀ s`
has derivative
`2 |S^{n - 2}| * (a(s) sn_c(ℓ_s(T))^{n - 1} / (n cn_c(ℓ_s(T)) cos φ_s(T) - λ sn_c(ℓ_s(T)))) *
  (∫_T^{π/2} sin^{n - 2} θ dθ + cos T sin^{n - 1} T / (n - 1))`. -/
theorem hasDerivAt_cutoffVolAtArea {n : ℕ} (hn : 2 ≤ n) {c lam A₀ s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 < radialB c lam s)
    (hA₀_lo : cutoffArea n c lam s 0 < A₀) (hA₀_hi : A₀ < cutoffArea n c lam s (Real.pi / 2)) :
    let T := cutoffThreshold n c lam A₀ s
    HasDerivAt (cutoffVolAtArea n c lam A₀)
      (2 * roundSphereVolume (n - 2) *
        (radialA c lam s * curvatureSine c (radialLen c lam s T) ^ (n - 1) /
          ((n : ℝ) * curvatureCosine c (radialLen c lam s T) * cosPhi c lam s T -
            lam * curvatureSine c (radialLen c lam s T)) *
          ((∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2)) +
            Real.cos T * Real.sin T ^ (n - 1) / ((n : ℝ) - 1)))) s := by
  intro T
  have hT_pos : 0 < T := cutoffThreshold_pos_of_gt hn hlam hs hb.le hA₀_lo fun _ ↦ hA₀_hi.le
  have hT_lt : T < Real.pi / 2 :=
    cutoffThreshold_lt_pi_div_two_of_lt hn hlam hs hb.le hA₀_lo.le fun _ ↦ hA₀_hi
  have htm := thetaMax_of_radialB_nonneg hb.le
  have hT_tm : T ≤ thetaMax c lam s := htm.symm ▸ hT_lt.le
  have hT_nle : radialB c lam s ≤ 0 → T < thetaMax c lam s := fun h ↦ absurd h hb.not_ge
  have hT_deriv := hasDerivAt_cutoffThreshold hn hlam hs hb hA₀_lo hA₀_hi
  set dT := -deriv (fun s' ↦ cutoffArea n c lam s' T) s / deriv (cutoffArea n c lam s) T
  obtain ⟨δ₀, hδ₀, hdom₀⟩ := exists_nhds_admissible_radial_bound hs hb le_rfl
  set δT := min (T / 2) ((Real.pi / 2 - T) / 2)
  have hδT : 0 < δT := lt_min (half_pos hT_pos) (half_pos (sub_pos.mpr hT_lt))
  have hT1_nn : 0 ≤ T - δT := by linarith [min_le_left (T / 2) ((Real.pi / 2 - T) / 2)]
  have hT2_lt : T + δT < Real.pi / 2 := by linarith [min_le_right (T / 2) ((Real.pi / 2 - T) / 2)]
  let U := Icc (s - δ₀) (s + δ₀) ×ˢ Icc (T - δT) (T + δT)
  have hU : U ∈ 𝓝 (s, T) := prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
    (Icc_mem_nhds (by linarith) (by linarith))
  have hdom' : ∀ s' ∈ Icc (s - δ₀) (s + δ₀), AdmissibleRadius c lam s' ∧
      T + δT ≤ thetaMax c lam s' ∧ (radialB c lam s' ≤ 0 → T + δT < thetaMax c lam s') :=
    fun s' hs' ↦ ⟨(hdom₀ s' hs').1, thetaMax_of_radialB_nonneg (hdom₀ s' hs').2.1.le ▸ hT2_lt.le,
      fun h ↦ absurd h (hdom₀ s' hs').2.1.not_ge⟩
  have hl := continuousOn_radialLen_uncurry hlam hT1_nn hdom'
  have hS := (contDiff_curvatureSine c).continuous.comp_continuousOn hl
  have hC := (contDiff_curvatureCosine c).continuous.comp_continuousOn hl
  have hp : ContinuousOn (fun p : ℝ × ℝ ↦ cosPhi c lam p.1 p.2) U :=
    (continuous_cosPhi_uncurry c lam).continuousOn
  have hp_ne : ∀ p ∈ U, cosPhi c lam p.1 p.2 ≠ 0 := fun p hp ↦
    (cosPhi_pos hlam (hdom₀ p.1 hp.1).1 (hT1_nn.trans hp.2.1)
      (hp.2.2.trans (hdom' p.1 hp.1).2.1)).ne'
  have hsin : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin p.2) U :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hsin_int : ContinuousOn (fun p ↦ ∫ θ in p.2..(Real.pi / 2), Real.sin θ ^ (n - 2)) U :=
    ((continuous_sinPow_tail n).comp continuous_snd).continuousOn
  have hA : ContinuousOn (fun p : ℝ × ℝ ↦ radialA c lam p.1) U :=
    ((continuous_radialA c lam).comp continuous_fst).continuousOn
  have hVs_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (cutoffVol n c lam · p.2) p.1) (s, T) := by
    have hdsV := (hS.pow (n - 1)).mul ((Real.continuous_cos.comp continuous_snd).continuousOn.add
      (((hA.mul hC).mul (hsin.pow 2)).div hp hp_ne))
    refine ((((((hS.pow (n - 1)).mul (hsin.pow (n - 1))).div_const ((n : ℝ) - 1)).add
      (hdsV.mul hsin_int)).const_mul (2 * roundSphereVolume (n - 2))).congr fun p hp ↦ ?_)
      |>.continuousAt hU
    symm
    rw [(hasDerivAt_cutoffVol_s hn hlam (hdom₀ p.1 hp.1).1 (hdom₀ p.1 hp.1).2.1.le
      (hT1_nn.trans hp.2.1) (hp.2.2.trans hT2_lt.le)
      fun h ↦ absurd h (hdom₀ p.1 hp.1).2.1.ne').deriv,
      (hasDerivAt_volDensity_s (n := n) hlam (hdom₀ p.1 hp.1).1 (hT1_nn.trans hp.2.1)
        (hp.2.2.trans (hdom' p.1 hp.1).2.1) fun h ↦ absurd h (hdom₀ p.1 hp.1).2.1.not_ge).deriv]
    rfl
  have hVT_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (cutoffVol n c lam p.1) p.2) (s, T) := by
    refine ((((((hA.mul (hS.pow n)).mul hsin).div hp hp_ne).mul hsin_int).const_mul
      (2 * roundSphereVolume (n - 2))).congr fun p hp ↦ ?_).continuousAt hU
    symm
    rw [(hasDerivAt_cutoffVol_T (n := n) (by omega) hlam (hdom₀ p.1 hp.1).1 (hT1_nn.trans hp.2.1)
      (hp.2.2.trans (hdom' p.1 hp.1).2.1) fun h ↦ absurd h (hdom₀ p.1 hp.1).2.1.not_ge).deriv,
      (hasDerivAt_volDensity_theta (n := n) (by omega) hlam (hdom₀ p.1 hp.1).1
        (hT1_nn.trans hp.2.1) (hp.2.2.trans (hdom' p.1 hp.1).2.1)
        fun h ↦ absurd h (hdom₀ p.1 hp.1).2.1.not_ge).deriv]
    rfl
  have hV_chain := hasDerivAt_bivariate_comp hU rfl hT_deriv
    (fun p hp ↦ by
      have hd := hasDerivAt_cutoffVol_s hn hlam (hdom₀ p.1 hp.1).1 (hdom₀ p.1 hp.1).2.1.le
        (hT1_nn.trans hp.2.1) (hp.2.2.trans hT2_lt.le) fun h ↦ absurd h (hdom₀ p.1 hp.1).2.1.ne'
      rwa [← hd.deriv] at hd)
    (fun p hp ↦ by
      have hd := hasDerivAt_cutoffVol_T (n := n) (by omega) hlam (hdom₀ p.1 hp.1).1
        (hT1_nn.trans hp.2.1) (hp.2.2.trans (hdom' p.1 hp.1).2.1)
        fun h ↦ absurd h (hdom₀ p.1 hp.1).2.1.not_ge
      rwa [← hd.deriv] at hd)
    hVs_cont hVT_cont
  rw [show (fun s' ↦ cutoffVol n c lam s' (cutoffThreshold n c lam A₀ s')) =
    cutoffVolAtArea n c lam A₀ from funext fun s' ↦ (cutoffVolAtArea_def n c lam A₀ s').symm]
    at hV_chain
  refine hV_chain.congr_deriv ?_
  have hVs_eq := (hasDerivAt_cutoffVol_s hn hlam hs hb.le hT_pos.le hT_lt.le
    fun h ↦ absurd h hb.ne').deriv
  have hAs_eq := (hasDerivAt_cutoffArea_s hn hlam hs hb.le hT_pos.le hT_lt.le
    fun h ↦ absurd h hb.ne').deriv
  have hquot : deriv (cutoffVol n c lam s) T / deriv (cutoffArea n c lam s) T =
      ratioFn n c lam s T := by
    rw [(hasDerivAt_cutoffVol_T (n := n) (by omega) hlam hs hT_pos.le hT_tm hT_nle).deriv,
      (hasDerivAt_cutoffArea_T hn hlam hs hT_pos.le hT_tm hT_nle).deriv,
      volDensity_deriv_eq_ratioFn_mul_areaDensity_deriv hn hlam hs hT_pos.le hT_tm hT_nle]
    have h1 := (roundSphereVolume_pos (n - 2)).ne'
    have h2 := (sinPow_integral_pos (n := n) hT_pos.le hT_lt).ne'
    have h3 := (deriv_areaDensity_pos hn hlam hs hT_pos hT_tm hT_nle).ne'
    field_simp [h1, h2, h3]
  have hcomb : deriv (fun s' ↦ cutoffVol n c lam s' T) s + deriv (cutoffVol n c lam s) T * dT =
      2 * roundSphereVolume (n - 2) *
        ((curvatureSine c (radialLen c lam s T) ^ (n - 1) / ((n : ℝ) - 1) -
            ratioFn n c lam s T * (curvatureCosine c (radialLen c lam s T) *
              curvatureSine c (radialLen c lam s T) ^ (n - 2) / cosPhi c lam s T)) *
            Real.sin T ^ (n - 1) +
          (deriv (fun s' ↦ volDensity n c lam s' T) s -
            ratioFn n c lam s T * deriv (fun s' ↦ areaDensity n c lam s' T) s) *
            ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2)) := by
    rw [show deriv (cutoffVol n c lam s) T * dT =
      -ratioFn n c lam s T * deriv (fun s' ↦ cutoffArea n c lam s' T) s by
        dsimp only [dT]; rw [mul_div_left_comm, hquot]; ring, hVs_eq, hAs_eq]; ring
  rw [hcomb]; congr 1
  have hV' := (hasDerivAt_volDensity_s (n := n) hlam hs hT_pos.le hT_tm hT_nle).deriv
  have hA' := (hasDerivAt_areaDensity_s hn hlam hs hT_pos.le hT_tm hT_nle).deriv
  set C := curvatureCosine c (radialLen c lam s T); set S := curvatureSine c (radialLen c lam s T)
  set a := radialA c lam s; set b := radialB c lam s; set p := cosPhi c lam s T
  set D := (n : ℝ) * C * p - lam * S
  have hD : D ≠ 0 := (ratioDenom_pos hn hlam hs hT_pos.le hT_tm hT_nle).ne'
  have hp : p ≠ 0 := (cosPhi_pos hlam hs hT_pos.le hT_tm).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have h1 := radialLen_identity_one hlam hs hT_pos.le hT_tm hT_nle
  have h3 := radialLen_identity_three hlam hs hT_pos.le hT_tm hT_nle
  have hS_pow : S ^ (n - 2) * S = S ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hR_eq : ratioFn n c lam s T = S * p ^ 2 / D := ratioFn_def n c lam s T
  have hcoeff1 : S ^ (n - 1) / ((n : ℝ) - 1) - ratioFn n c lam s T * (C * S ^ (n - 2) / p) =
      a * S ^ (n - 1) * Real.cos T / (((n : ℝ) - 1) * D) := by
    rw [hR_eq]; field_simp [hn1, hD, hp]; rw [← hS_pow]; dsimp only [D]
    linear_combination S ^ (n - 2) * S * h1
  have hcoeff2 : deriv (fun s' ↦ volDensity n c lam s' T) s -
      ratioFn n c lam s T * deriv (fun s' ↦ areaDensity n c lam s' T) s = a * S ^ (n - 1) / D := by
    rw [hV', hA', hR_eq]; field_simp [hD, hp]; rw [← hS_pow]; dsimp only [D]
    linear_combination
      S ^ (n - 2) * S * (p * Real.cos T + a * C * Real.sin T ^ 2) * h1 +
      a * S ^ (n - 2) * S * Real.sin T ^ 2 * h3 +
      a * S ^ (n - 2) * S * p * Real.sin_sq_add_cos_sq T
  rw [hcoeff1, hcoeff2]; field_simp [hn1, hD]; ring

/-- **Strict monotonicity of the area-constrained cutoff volume (`Lem:M` and `Lem:ModelM`).**
On a closed interval `[s₁, s₂]` of admissible radii with `0 ≤ b(s₂)` (including the equidistant
endpoint `s₂ = r_λ` where `b(r_λ) = 0`), if
`cutoffArea n c lam s 0 < A₀ < cutoffArea n c lam s (π / 2)` on the interior `(s₁, s₂)` (and weak
inequalities on `[s₁, s₂]`), then `s ↦ cutoffVolAtArea n c lam A₀ s` is continuous and strictly
increasing on `[s₁, s₂]`. -/
theorem strictMonoOn_cutoffVolAtArea {n : ℕ} (hn : 2 ≤ n) {c lam A₀ s₁ s₂ : ℝ} (hlam : 0 < lam)
    (hs₁_adm : AdmissibleRadius c lam s₁) (hs₂_adm : AdmissibleRadius c lam s₂)
    (hb₂ : 0 ≤ radialB c lam s₂) (hlo : ∀ s ∈ Icc s₁ s₂, cutoffArea n c lam s 0 ≤ A₀)
    (hhi : ∀ s ∈ Icc s₁ s₂, 0 < radialB c lam s → A₀ ≤ cutoffArea n c lam s (Real.pi / 2))
    (hlo_int : ∀ s ∈ Ioo s₁ s₂, cutoffArea n c lam s 0 < A₀)
    (hhi_int : ∀ s ∈ Ioo s₁ s₂, A₀ < cutoffArea n c lam s (Real.pi / 2)) :
    ContinuousOn (cutoffVolAtArea n c lam A₀) (Icc s₁ s₂) ∧
      StrictMonoOn (cutoffVolAtArea n c lam A₀) (Icc s₁ s₂) := by
  have hs_adm := fun s hs ↦ admissible_radialB_nonneg_of_Icc hlam hs₁_adm hs₂_adm hb₂ (s := s) hs
  have hspec := fun s hs ↦ cutoffThreshold_spec hn hlam (hs_adm s hs).1 (hs_adm s hs).2
    (hlo s hs) (hhi s hs)
  have hT_cont : ContinuousOn (cutoffThreshold n c lam A₀) (Icc s₁ s₂) := fun s₀ hs₀ ↦
    continuousWithinAt_cutoffThreshold_of_Icc hn hlam hs₀ hs₁_adm hs₂_adm hb₂ hlo hhi
  have hM_cont : ContinuousOn (cutoffVolAtArea n c lam A₀) (Icc s₁ s₂) := fun s₀ hs₀ ↦ by
    set T₀ := cutoffThreshold n c lam A₀ s₀; obtain ⟨hT₀0, _, hT₀lt, _⟩ := hspec s₀ hs₀
    rcases lt_or_eq_of_le (hs_adm s₀ hs₀).2 with hbpos | hbeq
    · obtain ⟨δ, hδ, hdom⟩ := exists_nhds_admissible_radial_bound (hs_adm s₀ hs₀).1 hbpos le_rfl
      have hV_c := continuousOn_cutoffVol_uncurry (n := n) hlam (by linarith) le_rfl (by positivity)
        fun s' hs' ↦ ⟨(hdom s' hs').1, (hdom s' hs').2.2, fun h ↦ absurd h (hdom s' hs').2.1.not_ge⟩
      have hmaps : MapsTo (fun s ↦ (s, cutoffThreshold n c lam A₀ s))
          (Icc s₁ s₂ ∩ Icc (s₀ - δ) (s₀ + δ)) (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc 0 (Real.pi / 2)) :=
        fun s hs ↦ ⟨hs.2, (hspec s hs.1).1, (hspec s hs.1).2.1⟩
      exact ((hV_c.comp (continuousOn_id.prodMk (hT_cont.mono inter_subset_left)) hmaps)
        s₀ ⟨hs₀, ⟨by linarith, by linarith⟩⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin (Icc s₁ s₂) (Icc_mem_nhds (by linarith) (by linarith)))
    · set T_hi := (T₀ + Real.pi / 2) / 2; have hT₀_lt : T₀ < Real.pi / 2 := hT₀lt hbeq.symm
      have hT_hi_pos : 0 ≤ T_hi := by dsimp only [T_hi]; linarith
      obtain ⟨δ, hδ, hdom⟩ := exists_nhds_admissible_lt_pi_div_two hlam (hs_adm s₀ hs₀).1
        (hs_adm s₀ hs₀).2 hT_hi_pos (show T_hi < Real.pi / 2 by dsimp only [T_hi]; linarith)
      have hV_c := continuousOn_cutoffVol_uncurry (n := n) hlam (by linarith) le_rfl hT_hi_pos
        fun s' hs' ↦ ⟨(hdom s' hs').1, (hdom s' hs').2.le, fun _ ↦ (hdom s' hs').2⟩
      obtain ⟨U, hU_open, hs₀_U, hU_sub⟩ := mem_nhdsWithin.mp ((hT_cont s₀ hs₀).eventually
        (Iio_mem_nhds (show T₀ < T_hi by dsimp only [T_hi]; linarith)))
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open s₀ hs₀_U
      set δ' := min δ (ε / 2); have hδ' : 0 < δ' := lt_min hδ (half_pos hε)
      have hmaps : MapsTo (fun s ↦ (s, cutoffThreshold n c lam A₀ s))
          (Icc s₁ s₂ ∩ Icc (s₀ - δ') (s₀ + δ')) (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc 0 T_hi) :=
        fun s hs ↦ ⟨⟨by linarith [hs.2.1, min_le_left δ (ε / 2)],
            by linarith [hs.2.2, min_le_left δ (ε / 2)]⟩, (hspec s hs.1).1,
          (hU_sub ⟨hball (mem_ball_of_Icc_sub (min_le_right _ _) hδ' hs.2), hs.1⟩).le⟩
      exact ((hV_c.comp (continuousOn_id.prodMk (hT_cont.mono inter_subset_left)) hmaps)
        s₀ ⟨hs₀, ⟨by linarith, by linarith⟩⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin (Icc s₁ s₂) (Icc_mem_nhds (by linarith) (by linarith)))
  refine ⟨hM_cont, strictMonoOn_of_deriv_pos (convex_Icc s₁ s₂) hM_cont fun s hs ↦ ?_⟩
  rw [interior_Icc] at hs; have hs_Icc : s ∈ Icc s₁ s₂ := ⟨hs.1.le, hs.2.le⟩
  have hb_pos : 0 < radialB c lam s := radialB_pos_of_lt hlam
    (((admissibleRadius_iff c lam s₁).mp hs₁_adm).1.trans hs.1) hs.2 hs₂_adm hb₂
  rw [(hasDerivAt_cutoffVolAtArea hn hlam (hs_adm s hs_Icc).1 hb_pos
    (hlo_int s hs) (hhi_int s hs)).deriv]
  set T := cutoffThreshold n c lam A₀ s
  have hT_pos := cutoffThreshold_pos_of_gt hn hlam (hs_adm s hs_Icc).1 hb_pos.le
    (hlo_int s hs) fun _ ↦ (hhi_int s hs).le
  have hT_lt := cutoffThreshold_lt_pi_div_two_of_lt hn hlam (hs_adm s hs_Icc).1 hb_pos.le
    (hlo_int s hs).le fun _ ↦ hhi_int s hs
  have htm := thetaMax_of_radialB_nonneg hb_pos.le
  have := roundSphereVolume_pos (n - 2); have := radialA_pos hlam (hs_adm s hs_Icc).1
  have := curvatureSine_radialLen_pos hlam (hs_adm s hs_Icc).1 hT_pos.le
    (htm.symm ▸ hT_lt.le) fun h ↦ absurd h hb_pos.not_ge
  have := ratioDenom_pos hn hlam (hs_adm s hs_Icc).1 hT_pos.le
    (htm.symm ▸ hT_lt.le) fun h ↦ absurd h hb_pos.not_ge
  have := sinPow_integral_pos (n := n) hT_pos.le hT_lt
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hT_lt⟩
  have := Real.sin_pos_of_pos_of_lt_pi hT_pos (by linarith [Real.pi_pos])
  have : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  positivity

end CutoffThreshold

/-! ### Section 5: Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness on `n = 2, c = 0, λ = 1`: lens surface area strictly increases
between `s = 1 / 4` and `s = 1 / 2`, and the corresponding `cutoffThreshold` at `s = 1 / 4` equals
`π / 2`. -/
theorem exists_cutoffVariation_witness_euclideanDimTwo :
    AdmissibleRadius 0 1 (1 / 4) ∧ AdmissibleRadius 0 1 (1 / 2) ∧
      0 < radialB 0 1 (1 / 4) ∧ 0 < radialB 0 1 (1 / 2) ∧
      cutoffArea 2 0 1 (1 / 4) (Real.pi / 2) < cutoffArea 2 0 1 (1 / 2) (Real.pi / 2) ∧
      cutoffThreshold 2 0 1 (cutoffArea 2 0 1 (1 / 4) (Real.pi / 2)) (1 / 4) = Real.pi / 2 := by
  have hR : lambdaBallRadius 0 1 = 1 := by simp [lambdaBallRadius_def]
  have hs1 : AdmissibleRadius 0 1 (1 / 4) := by
    rw [admissibleRadius_iff, hR]; exact ⟨by norm_num, fun _ ↦ by norm_num⟩
  have hs2 : AdmissibleRadius 0 1 (1 / 2) := by
    rw [admissibleRadius_iff, hR]; exact ⟨by norm_num, fun _ ↦ by norm_num⟩
  have hb1 : 0 < radialB 0 1 (1 / 4) := by simp [radialB_def]
  have hb2 : 0 < radialB 0 1 (1 / 2) := by simp [radialB_def]
  exact ⟨hs1, hs2, hb1, hb2,
    strictMonoOn_cutoffArea_pi_div_two (n := 2) le_rfl one_pos ⟨hs1, hb1⟩ ⟨hs2, hb2⟩ (by norm_num),
    cutoffThreshold_eq_pi_div_two (n := 2) le_rfl one_pos hs1 hb1⟩

end NonVacuity

end SpaceForm

end
