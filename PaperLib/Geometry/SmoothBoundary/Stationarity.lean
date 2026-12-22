module

public import PaperLib.Geometry.SmoothBoundary.BoundaryConnected
public import PaperLib.Geometry.SmoothBoundary.FirstVariation
public import PaperLib.Geometry.SmoothBoundary.OuterMinimizing

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Boundary Variational Lemmas, Outer-Minimizing Mean Convexity, and Constant Mean Curvature

This module establishes the fundamental boundary calculus-of-variations lemmas, mean-convexity and
exterior connectedness of smooth outer-minimizing domains, converse and two-way boundary
connectedness characterizations, and the Euler–Lagrange characterizations of unconstrained and
volume-constrained perimeter-stationary smooth domains in `TauCeti.PDE`:

1. **Fundamental boundary calculus-of-variations lemmas
   (`eq_zero_on_frontier_of_integral_mul_eq_zero`,
   `exists_const_on_frontier_of_integral_mul_inner_eq_zero`)**: on any compact smooth-boundary
   domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), a continuous `surfaceMeasure`-integrable function `g` on `frontier Ω`
   orthogonal to all smooth compactly supported test functions vanishes identically on `frontier Ω`,
   and if `∫ g ⟪X, ν_out⟫ dσ = 0` for every `X ∈ C^∞(ℝⁿ, ℝⁿ)` with zero normal flux
   `∫ ⟪X, ν_out⟫ dσ = 0`, then `g` is constant on `frontier Ω`.
2. **Outer-minimizing mean convexity and exterior connectedness
   (`IsCompactSmoothDomain.isMeanConvex_of_isOuterMinimizing`,
   `IsCompactSmoothDomain.isConnected_compl_of_isOuterMinimizing`)**: every outer-minimizing
   compact smooth-boundary domain in `ℝⁿ` (`n ≥ 2`) satisfies `IsMeanConvex Ω` and has connected
   exterior `Ωᶜ`.
3. **Converse and two-way frontier connectedness
   (`IsCompactSmoothDomain.isConnected_of_isConnected_frontier`,
   `IsCompactSmoothDomain.isConnected_frontier_iff_isConnected_of_isConnected_compl`,
   `IsCompactSmoothDomain.isConnected_frontier_iff_isConnected_of_isMeanConvex`)**: for `n ≥ 1`,
   connectedness of `frontier Ω` implies connectedness of `Ω` (since any clopen component of `Ω`
   missing `frontier Ω` would be nonempty, bounded, and clopen in `ℝⁿ`), yielding `↔`
   characterizations whenever `Ωᶜ` is connected or (`n ≥ 2`) `IsMeanConvex Ω`.
4. **Unconstrained and volume-constrained perimeter stationarity and CMC characterization
   (`IsAreaStationarySmoothDomain`, `isAreaStationarySmoothDomain_iff_meanCurvature_eq_zero`,
   `not_isAreaStationarySmoothDomain_of_nonempty`, `IsVolumeConstrainedStationarySmoothDomain`,
   `isVolumeConstrainedStationarySmoothDomain_iff_c2_tangentialDiv`,
   `isVolumeConstrainedStationarySmoothDomain_iff_exists_constant_meanCurvature`)**, together with
   empty-set, round-ball, unequal disjoint two-ball, and spherical-shell witnesses.

## Main declarations

* `TauCeti.PDE.eq_zero_on_frontier_of_integral_mul_eq_zero`
* `TauCeti.PDE.exists_const_on_frontier_of_integral_mul_inner_eq_zero`
* `TauCeti.PDE.IsCompactSmoothDomain.isMeanConvex_of_isOuterMinimizing`
* `TauCeti.PDE.IsCompactSmoothDomain.isConnected_compl_of_isOuterMinimizing`
* `TauCeti.PDE.IsCompactSmoothDomain.isConnected_of_isConnected_frontier`
* `TauCeti.PDE.IsCompactSmoothDomain.isConnected_frontier_iff_isConnected_of_isConnected_compl`
* `TauCeti.PDE.IsCompactSmoothDomain.isConnected_frontier_iff_isConnected_of_isMeanConvex`
* `TauCeti.PDE.IsAreaStationarySmoothDomain`
* `TauCeti.PDE.isAreaStationarySmoothDomain_iff_meanCurvature_eq_zero`
* `TauCeti.PDE.not_isAreaStationarySmoothDomain_of_nonempty`
* `TauCeti.PDE.IsVolumeConstrainedStationarySmoothDomain`
* `TauCeti.PDE.isVolumeConstrainedStationarySmoothDomain_iff_c2_tangentialDiv`
* `TauCeti.PDE.isVolumeConstrainedStationarySmoothDomain_iff_exists_constant_meanCurvature`
* `TauCeti.PDE.isAreaStationarySmoothDomain_empty`
* `TauCeti.PDE.not_isAreaStationarySmoothDomain_closedBall`
* `TauCeti.PDE.isVolumeConstrainedStationarySmoothDomain_closedBall`
* `TauCeti.PDE.not_isVolumeConstrainedStationarySmoothDomain_union_closedBalls`
* `TauCeti.PDE.not_isVolumeConstrainedStationarySmoothDomain_annulus`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.PDE

/-! ### Fundamental Boundary Calculus-of-Variations Lemmas -/

section BoundaryVariationalLemmas

variable {n : ℕ}

private theorem isCompact_frontier_interior {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSmoothBoundedDomain (interior Ω)) : IsCompact (frontier (interior Ω)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hU.isBounded.closure.subset frontier_subset_closure)

private theorem exists_contDiffBump_integral_mul_neg (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier Ω))
    (hg_int : Integrable g (surfaceMeasure (interior Ω)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) (hgx₀ : g x₀ < 0)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hx₀U : x₀ ∈ U) :
    ∃ (r : ℝ) (hr : 0 < r), closedBall x₀ r ⊆ U ∧
      let bump : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      ∫ x, g x * bump x ∂surfaceMeasure (interior Ω) < 0 := by
  set c : ℝ := -g x₀ / 2
  have hc : 0 < c := by
    dsimp only [c]
    linarith
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  obtain ⟨r₂, hr₂, hclose⟩ := Metric.continuousOn_iff.mp hg x₀ hx₀ c hc
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  refine ⟨r, hr, fun x hx ↦ hsub₁ ((mem_closedBall.mp hx).trans_lt
    ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _))), ?_⟩
  let bump : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  change ∫ x, g x * bump x ∂surfaceMeasure (interior Ω) < 0
  let σ := surfaceMeasure (interior Ω)
  have : IsFiniteMeasure σ := isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  have haesm_gb : AEStronglyMeasurable (fun x ↦ g x * bump x) σ :=
    hg_int.aestronglyMeasurable.mul bump.continuous.aestronglyMeasurable
  have hgb_int : Integrable (fun x ↦ g x * bump x) σ :=
    hg_int.norm.mono' haesm_gb
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg bump.nonneg]
        exact (mul_le_mul_of_nonneg_left bump.le_one (norm_nonneg _)).trans_eq (mul_one _))
  let ind : EuclideanSpace ℝ (Fin n) → ℝ := (ball x₀ (r / 2)).indicator fun _ ↦ -c
  have hle_ae : (fun x ↦ g x * bump x) ≤ᵐ[σ] ind := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hgx_le : dist x x₀ < r → g x ≤ -c := fun hd ↦ by
      have := abs_lt.mp (Real.dist_eq (g x) (g x₀) ▸ hclose x (hΩ.frontier_interior ▸ hx)
        (hd.trans ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _))))
      dsimp only [c] at this ⊢
      linarith
    dsimp only [ind]
    by_cases hxh : x ∈ ball x₀ (r / 2)
    · rw [Set.indicator_of_mem hxh, bump.one_of_mem_closedBall (ball_subset_closedBall hxh),
        mul_one]
      exact hgx_le ((mem_ball.mp hxh).trans (half_lt_self hr))
    · rw [Set.indicator_of_notMem hxh]
      by_cases hxr : dist x x₀ < r
      · exact mul_nonpos_of_nonpos_of_nonneg ((hgx_le hxr).trans (by linarith)) bump.nonneg
      · rw [bump.zero_of_le_dist (not_lt.mp hxr), mul_zero]
  have hint_ind : ∫ x, ind x ∂σ = -c * σ.real (ball x₀ (r / 2)) := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
  have hσ_pos : 0 < σ.real (ball x₀ (r / 2)) :=
    ENNReal.toReal_pos (surfaceMeasure_ball_pos hn hΩ.isSmoothBoundedDomain_interior
      (hΩ.frontier_interior.symm ▸ hx₀) (half_pos hr)).ne'
      ((measure_mono (subset_univ _)).trans_lt
        (surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior)).ne
  exact (integral_mono_ae hgb_int ((integrable_const (-c)).indicator measurableSet_ball)
    hle_ae).trans_lt (hint_ind.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hσ_pos))

/-- **Fundamental Boundary Du Bois–Reymond Lemma (Unconstrained)**: for `n ≥ 2` and any compact
smooth-boundary domain `Ω ⊆ ℝⁿ`, if `g : ℝⁿ → ℝ` is continuous on `frontier Ω`, integrable with
respect to `surfaceMeasure (interior Ω)`, and satisfies
`∫ x, g x * φ x ∂surfaceMeasure (interior Ω) = 0` for every smooth compactly supported test
function `φ ∈ C_c^∞(ℝⁿ)`, then `g` vanishes identically on `frontier Ω`. -/
theorem eq_zero_on_frontier_of_integral_mul_eq_zero (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier Ω))
    (hg_int : Integrable g (surfaceMeasure (interior Ω)))
    (hort : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, g x * φ x ∂surfaceMeasure (interior Ω) = 0) :
    ∀ x ∈ frontier Ω, g x = 0 := by
  intro x₀ hx₀
  by_contra hne
  set s : ℝ := if g x₀ < 0 then 1 else -1
  have hsg : s * g x₀ < 0 := by
    by_cases h : g x₀ < 0
    · simp [s, h]
    · simp [s, h, lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)]
  obtain ⟨r, hr, -, hneg⟩ := exists_contDiffBump_integral_mul_neg (g := fun x ↦ s * g x) hn hΩ
    (continuousOn_const.mul hg) (hg_int.const_mul s) hx₀ hsg isOpen_univ (mem_univ x₀)
  let bump : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hneg' : ∫ x, s * g x * bump x ∂surfaceMeasure (interior Ω) < 0 := hneg
  have heq : (∫ x, s * g x * bump x ∂surfaceMeasure (interior Ω)) =
      ∫ x, g x * (s * bump x) ∂surfaceMeasure (interior Ω) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  exact (heq ▸ hneg').ne (hort (fun x ↦ s * bump x) (contDiff_const.mul bump.contDiff)
    bump.hasCompactSupport.mul_left)

/-- **Fundamental Boundary Lagrange-Multiplier Lemma (Zero-Flux Normal Variations)**: for `n ≥ 2`
and any compact smooth-boundary domain `Ω ⊆ ℝⁿ`, if `g : ℝⁿ → ℝ` is continuous on `frontier Ω`,
integrable with respect to `surfaceMeasure (interior Ω)`, and satisfies
`∫ x, g x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) = 0` for every
smooth ambient vector field `X ∈ C^∞(ℝⁿ, ℝⁿ)` with zero normal boundary flux
`∫ x, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) = 0`, then `g` is
constant on `frontier Ω` (`∃ c : ℝ, ∀ x ∈ frontier Ω, g x = c`). -/
theorem exists_const_on_frontier_of_integral_mul_inner_eq_zero (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier Ω))
    (hg_int : Integrable g (surfaceMeasure (interior Ω)))
    (hort : ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X →
      ∫ x, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) = 0 →
      ∫ x, g x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) = 0) :
    ∃ c : ℝ, ∀ x ∈ frontier Ω, g x = c := by
  by_cases hfr : (frontier (interior Ω)).Nonempty
  · let σ := surfaceMeasure (interior Ω)
    have : IsFiniteMeasure σ :=
      isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
    rcases hfr with ⟨x₁, hx₁⟩
    have hS_pos : 0 < σ.real univ :=
      ENNReal.toReal_pos ((surfaceMeasure_ball_pos hn hΩ.isSmoothBoundedDomain_interior hx₁
        zero_lt_one).trans_le (measure_mono (subset_univ _))).ne'
        (surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior).ne
    let c : ℝ := (∫ y, g y ∂σ) / σ.real univ
    refine ⟨c, fun x hx ↦ sub_eq_zero.mp ?_⟩
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
      exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
    refine eq_zero_on_frontier_of_integral_mul_eq_zero (g := fun y ↦ g y - c) hn hΩ
      (hg.sub continuousOn_const) (hg_int.sub (integrable_const c)) (fun φ hφ _ ↦ ?_) x hx
    obtain ⟨C, hC⟩ := (isCompact_frontier_interior hΩ.isSmoothBoundedDomain_interior)
      |>.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hφ_int : Integrable φ σ := (integrable_const C).mono' hφ.continuous.aestronglyMeasurable
      (by filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with y hy using hC y hy)
    let m : ℝ := (∫ y, φ y ∂σ) / σ.real univ
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - m
    have hψ_mean : ∫ y, ψ y ∂σ = 0 := by
      dsimp only [ψ, m]
      rw [integral_sub hφ_int (integrable_const _), integral_const, smul_eq_mul]
      have hne : σ.real univ ≠ 0 := hS_pos.ne'
      field_simp [hne]
      ring
    let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ ψ y • N y
    have hX_cd : ContDiff ℝ ∞ X := (hφ.sub contDiff_const).smul hN_cd
    have hXin_ae : (fun y ↦ ⟪X y, boundaryOutwardUnitNormal Ω y⟫_ℝ) =ᵐ[σ] ψ := by
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with y hy
      dsimp only [X]
      rw [hN_eq y hy, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hy, one_pow, mul_one]
    have hflux : ∫ y, ⟪X y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂σ = 0 := by
      rw [integral_congr_ae hXin_ae, hψ_mean]
    have hgψ_eq : ∫ y, g y * ψ y ∂σ = 0 :=
      Eq.trans (integral_congr_ae (hXin_ae.mono fun y hy ↦ congrArg (g y * ·) hy.symm))
        (hort X hX_cd hflux)
    have haesm_gφ : AEStronglyMeasurable (fun y ↦ g y * φ y) σ :=
      hg_int.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable
    have hgφ_int : Integrable (fun y ↦ g y * φ y) σ :=
      (hg_int.norm.mul_const (max C 0)).mono' haesm_gφ (by
        filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with y hy
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hC y hy).trans (le_max_left C 0)) (abs_nonneg _))
    rw [show (fun y ↦ g y * ψ y) = fun y ↦ g y * φ y - g y * m from funext fun y ↦ mul_sub _ _ _,
      integral_sub hgφ_int (hg_int.mul_const m), integral_mul_const] at hgψ_eq
    rw [show (fun y ↦ (g y - c) * φ y) = fun y ↦ g y * φ y - c * φ y from
        funext fun y ↦ sub_mul _ _ _,
      integral_sub hgφ_int (hφ_int.const_mul c), integral_const_mul]
    have hsymm : (∫ y, g y ∂σ) * m = c * ∫ y, φ y ∂σ := by
      dsimp only [m, c]
      ring
    linarith
  · exact ⟨0, fun x hx ↦ False.elim (hfr ⟨x, hΩ.frontier_interior.symm ▸ hx⟩)⟩

end BoundaryVariationalLemmas

/-! ### Mean-Convexity and Exterior Connectedness of Smooth Outer-Minimizing Domains -/

section OuterMinimizingMeanConvexity

variable {n : ℕ}

/-- **Mean-Convexity of Smooth Outer-Minimizing Domains**: every outer-minimizing compact
smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) satisfies `IsMeanConvex Ω` (`H_{∂Ω} ≥ 0` on
`frontier Ω`). -/
theorem IsCompactSmoothDomain.isMeanConvex_of_isOuterMinimizing (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (hOM : IsOuterMinimizing Ω) : IsMeanConvex Ω := by
  rw [isMeanConvex_iff]
  intro x₀ hx₀_fr
  by_contra hlt
  push Not at hlt
  have hx₀ : x₀ ∈ frontier (interior Ω) := hΩ.frontier_interior.symm ▸ hx₀_fr
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_neg, hρ_grad⟩ :=
    exists_globalSmoothDefiningFunction hn hΩ.isSmoothBoundedDomain_interior
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient ρ
  have hG_cd : ContDiff ℝ ∞ G :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hρ_cd.fderiv_right (by simp))
  let W : Set (EuclideanSpace ℝ (Fin n)) := {x | (1 / 2 : ℝ) < ‖G x‖}
  have hx₀W : x₀ ∈ W := by
    change (1 / 2 : ℝ) < ‖G x₀‖
    rw [show ‖G x₀‖ = 1 from (hρ_grad x₀ hx₀).1]
    norm_num
  obtain ⟨r, hr, hclW, hneg_int⟩ := exists_contDiffBump_integral_mul_neg hn hΩ
    (continuousOn_boundaryMeanCurvature hn hΩ) (integrable_boundaryMeanCurvature hn hΩ) hx₀_fr hlt
    (isOpen_lt continuous_const hG_cd.continuous.norm) hx₀W
  let bump : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ -(bump z • G z)
  have hX_cd : ContDiff ℝ ∞ X := (bump.contDiff.smul hG_cd).neg
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    bump.hasCompactSupport.smul_right.neg (hX_cd.of_le (by simp)) one_ne_zero
  have hG_cont : Continuous G := hG_cd.continuous
  have hX_cont : Continuous X := hX_cd.continuous
  let q : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ ⟪G (p.2 + p.1 • X p.2), G p.2⟫_ℝ
  have hq_open : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) | (0 : ℝ) < q p} :=
    isOpen_lt continuous_const ((hG_cont.comp (continuous_snd.add
      (continuous_fst.smul (hX_cont.comp continuous_snd)))).inner (hG_cont.comp continuous_snd))
  obtain ⟨U_t, V_z, hUt_open, _, h0_Ut, hz_Vz, hUt_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall x₀ r) hq_open <| by
      rintro ⟨_, z⟩ ⟨rfl, hz⟩
      have hzW : (1 / 2 : ℝ) < ‖G z‖ := hclW hz
      change 0 < ⟪G (z + (0 : ℝ) • X z), G z⟫_ℝ
      rw [zero_smul, add_zero, real_inner_self_eq_norm_sq]
      positivity
  obtain ⟨δ_q, hδ_q, hball_Ut⟩ := Metric.isOpen_iff.mp hUt_open 0 (h0_Ut rfl)
  set δ : ℝ := (2 * ((L : ℝ) + 1))⁻¹
  set δ₁ : ℝ := min δ δ_q
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) hδ_q
  have hρ_mono : ∀ t : ℝ, 0 ≤ t → t < δ₁ → ∀ z, ρ (z + t • X z) ≤ ρ z := fun t ht0 ht₁ z ↦ by
    by_cases hz : dist z x₀ < r
    · have hf_hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ ρ (z + τ • X z)) (-bump z * q (s, z)) s :=
        fun s ↦ ((hasGradientAt_iff_hasFDerivAt.mp
          ((hρ_cd.differentiable (by simp) (z + s • X z)).hasGradientAt)).comp_hasDerivAt s
          (((hasDerivAt_id s).smul_const (X z)).const_add z)).congr_deriv (by
            simp only [InnerProductSpace.toDual_apply_apply, one_smul, G, X, q, inner_neg_right,
              real_inner_smul_right]
            ring)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun s _ ↦ (hf_hd s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hf_hd s).hasDerivWithinAt) fun s hs ↦ by
          have hs_mem : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
          have hs_Ut : s ∈ U_t := hball_Ut (by
            rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_mem.1]
            exact hs_mem.2.trans (ht₁.trans_le (min_le_right _ _)))
          have hqp : 0 < q (s, z) := hUt_sub ⟨hs_Ut, hz_Vz (ball_subset_closedBall hz)⟩
          nlinarith [bump.nonneg' z]
      simpa using hanti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
    · simp [X, bump.zero_of_le_dist (not_lt.mp hz)]
  have hsub_Ω : ∀ t : ℝ, 0 ≤ t → t < δ₁ → Ω ⊆ (fun z ↦ z + t • X z) '' Ω :=
    fun t ht0 ht₁ y hy ↦ by
      have hlt_one : ‖t‖₊ * L < 1 := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg ht0,
          NNReal.coe_one]
        have h1 : t * (L : ℝ) ≤ t * ((L : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [L.coe_nonneg]) ht0
        have h2 : t * ((L : ℝ) + 1) < δ * ((L : ℝ) + 1) :=
          mul_lt_mul_of_pos_right (ht₁.trans_le (min_le_left _ _)) (by positivity)
        have h3 : δ * ((L : ℝ) + 1) = 1 / 2 := by
          dsimp only [δ]
          field_simp
        linarith
      have hlip : LipschitzWith (‖t‖₊ * L) (fun z ↦ t • X z) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
            mul_assoc]
          exact mul_le_mul_of_nonneg_left (hL.dist_le_mul a b) (norm_nonneg t)
      let D := LipschitzWith.idAddHomeomorph ℝ hlip hlt_one
      let z := D.symm y
      have hDz : z + t • X z = y :=
        (congrFun (LipschitzWith.coe_idAddHomeomorph ℝ hlip hlt_one) z).symm.trans
          (D.apply_symm_apply y)
      refine ⟨z, ?_, hDz⟩
      by_contra hz_not
      have hρz : ρ z < 0 := hρ_neg z (hΩ.closure_interior.symm ▸ hz_not)
      have hρy : 0 ≤ ρ y := by
        rw [← hΩ.closure_interior, closure_eq_interior_union_frontier, interior_interior] at hy
        exact hy.elim (fun h ↦ (hρ_pos y h).le) fun h ↦ (hρ_zero y h).ge
      linarith [hDz ▸ hρ_mono t ht0 ht₁ z]
  let p : ℝ → ℝ := fun t ↦ (TauCeti.perimeter volume ⊤ ((fun z ↦ z + t • X z) '' Ω)).toReal
  have hp_hd := hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature hn hΩ
    (hX_cd.of_le (by simp))
  have hp_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (p (0 + t) - p 0) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℝ) hδ₁),
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_isCompactSmoothDomain_deformation hΩ hX_cd),
      self_mem_nhdsWithin] with t ht_ball hΩ_t ht_pos
    have ht_lt : t < δ₁ := by
      simpa [mem_ball, Real.dist_eq, abs_of_pos (mem_Ioi.mp ht_pos)] using ht_ball
    have hfin_0 : TauCeti.perimeter volume ⊤ Ω ≠ ⊤ := by
      rw [perimeter_eq_surfaceMeasure hn hΩ]
      exact (surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior).ne
    have hfin_t : TauCeti.perimeter volume ⊤ ((fun z ↦ z + t • X z) '' Ω) ≠ ⊤ := by
      rw [perimeter_eq_surfaceMeasure hn hΩ_t]
      exact (surfaceMeasure_lt_top hn hΩ_t.isSmoothBoundedDomain_interior).ne
    have hle_p : p 0 ≤ p t := by
      dsimp only [p]
      rw [show (fun z ↦ z + (0 : ℝ) • X z) '' Ω = Ω by simp]
      exact (ENNReal.toReal_le_toReal hfin_0 hfin_t).mpr
        (hOM.perimeter_le hΩ_t.isClosed.measurableSet (hsub_Ω t (mem_Ioi.mp ht_pos).le ht_lt)
          ((hΩ_t.isBounded.subset sdiff_subset).measure_lt_top.ne))
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp ht_pos).le) (sub_nonneg.mpr hle_p)
  have hderiv_nonneg := ge_of_tendsto hp_hd.tendsto_slope_zero_right hp_ev
  have hint_eq : (∫ x, boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ
      ∂surfaceMeasure (interior Ω)) =
      ∫ x, boundaryMeanCurvature Ω x * bump x ∂surfaceMeasure (interior Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hGx : G x = boundaryInwardUnitNormal Ω x :=
      (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn
        hΩ.isSmoothBoundedDomain_interior hx).mp (((hρ_grad x hx).2 (G x)).mpr rfl)
    dsimp only [X]
    rw [hGx, inner_neg_left, real_inner_smul_left, ← neg_boundaryInwardUnitNormal, inner_neg_right,
      real_inner_self_eq_norm_sq,
      norm_boundaryInwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx]
    ring
  have hneg' : ∫ x, boundaryMeanCurvature Ω x * bump x ∂surfaceMeasure (interior Ω) < 0 := hneg_int
  linarith [hint_eq ▸ hderiv_nonneg]

/-- **Connected Exterior of Smooth Outer-Minimizing Domains**: every outer-minimizing compact
smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) has connected complement `Ωᶜ`. -/
theorem IsCompactSmoothDomain.isConnected_compl_of_isOuterMinimizing (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (hOM : IsOuterMinimizing Ω) : IsConnected Ωᶜ :=
  isConnected_compl_of_isMeanConvex hn hΩ (hΩ.isMeanConvex_of_isOuterMinimizing hn hOM)

end OuterMinimizingMeanConvexity

/-! ### Converse and Two-Way Frontier Connectedness Characterizations -/

section FrontierConnectednessIff

variable {n : ℕ}

/-- **Domain Connectedness from Connected Frontier**: for `n ≥ 1`, any compact smooth-boundary
domain `Ω ⊆ ℝⁿ` with connected boundary `frontier Ω` is itself connected. -/
theorem IsCompactSmoothDomain.isConnected_of_isConnected_frontier (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (hfr : IsConnected (frontier Ω)) : IsConnected Ω := by
  refine ⟨hfr.nonempty.mono hΩ.frontier_subset, fun U V hU hV hcov hneU hneV ↦ ?_⟩
  by_contra hdisj
  have hno_both : ∀ x ∈ Ω, x ∈ U → x ∈ V → False :=
    fun x hx hxU hxV ↦ hdisj ⟨x, hx, hxU, hxV⟩
  have haux : ∀ (W₁ W₂ : Set (EuclideanSpace ℝ (Fin n))), IsOpen W₁ → IsOpen W₂ →
      Ω ⊆ W₁ ∪ W₂ → (∀ x ∈ Ω, x ∈ W₁ → x ∈ W₂ → False) →
      (Ω ∩ W₂).Nonempty → ¬ (frontier Ω ∩ W₂).Nonempty → False := by
    intro W₁ W₂ hW₁ hW₂ hcov' hdisj' hne₂ hfr₂
    let S : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ W₂
    have hS_open_eq : S = interior Ω ∩ W₂ := by
      refine Subset.antisymm (fun x ⟨hxΩ, hxW₂⟩ ↦ ⟨?_, hxW₂⟩)
        (inter_subset_inter_left W₂ interior_subset)
      by_contra hx_nint
      exact hfr₂ ⟨x, hΩ.frontier_eq_diff ▸ ⟨hxΩ, hx_nint⟩, hxW₂⟩
    have hS_closed_eq : S = Ω \ W₁ := by
      ext x
      simp only [S, mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨hxΩ, hxW₂⟩ ↦ ⟨hxΩ, fun hxW₁ ↦ hdisj' x hxΩ hxW₁ hxW₂⟩,
        fun ⟨hxΩ, hxW₁⟩ ↦ ⟨hxΩ, (hcov' hxΩ).resolve_left hxW₁⟩⟩
    have hS_open : IsOpen S := hS_open_eq ▸ isOpen_interior.inter hW₂
    have hS_closed : IsClosed S := hS_closed_eq ▸ hΩ.isClosed.sdiff hW₁
    have hS_univ : S = univ := by
      refine eq_univ_of_forall fun y ↦ by_contra fun hy ↦ ?_
      obtain ⟨z, -, hzS, hzSc⟩ :=
        (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin n)))).isPreconnected
          S Sᶜ hS_open hS_closed.isOpen_compl (fun w _ ↦ em (w ∈ S))
          (by simpa using hne₂) ⟨y, mem_univ y, hy⟩
      exact hzSc hzS
    obtain ⟨R, hR⟩ := (hΩ.isBounded.subset inter_subset_left : IsBounded S).subset_ball 0
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let t : ℝ := max R 0 + 1
    have ht_pos : 0 < t := by
      dsimp only [t]
      linarith [le_max_right R 0]
    have hmem_ball : t • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R :=
      hR (hS_univ ▸ mem_univ (t • e₀))
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le,
      show ‖e₀‖ = 1 by simp [e₀], mul_one] at hmem_ball
    dsimp only [t] at hmem_ball
    linarith [le_max_left R 0]
  by_cases hfrV : (frontier Ω ∩ V).Nonempty
  · by_cases hfrU : (frontier Ω ∩ U).Nonempty
    · obtain ⟨z, hz_fr, hzU, hzV⟩ :=
        hfr.isPreconnected U V hU hV (hΩ.frontier_subset.trans hcov) hfrU hfrV
      exact hno_both z (hΩ.frontier_subset hz_fr) hzU hzV
    · exact haux V U hV hU (fun x hx ↦ (hcov hx).symm)
        (fun x hx hxV hxU ↦ hno_both x hx hxU hxV) hneU hfrU
  · exact haux U V hU hV hcov hno_both hneV hfrV

/-- **Two-Way Frontier Connectedness under Connected Exterior**: for `n ≥ 1` and any compact
smooth-boundary domain `Ω ⊆ ℝⁿ` with connected complement `Ωᶜ`, `frontier Ω` is connected if and
only if `Ω` is connected. -/
theorem IsCompactSmoothDomain.isConnected_frontier_iff_isConnected_of_isConnected_compl
    (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (hcompl : IsConnected Ωᶜ) :
    IsConnected (frontier Ω) ↔ IsConnected Ω :=
  ⟨hΩ.isConnected_of_isConnected_frontier hn,
    fun hconn ↦ hΩ.isConnected_frontier_of_isConnected_of_isConnected_compl hconn hcompl⟩

/-- **Two-Way Frontier Connectedness for Mean-Convex Smooth Domains**: for `n ≥ 2` and any
mean-convex compact smooth-boundary domain `Ω ⊆ ℝⁿ`, `frontier Ω` is connected if and only if `Ω`
is connected. -/
theorem IsCompactSmoothDomain.isConnected_frontier_iff_isConnected_of_isMeanConvex
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (hmc : IsMeanConvex Ω) :
    IsConnected (frontier Ω) ↔ IsConnected Ω :=
  hΩ.isConnected_frontier_iff_isConnected_of_isConnected_compl (by omega)
    (isConnected_compl_of_isMeanConvex hn hΩ hmc)

end FrontierConnectednessIff

/-! ### Unconstrained and Volume-Constrained Perimeter Stationarity and CMC Characterization -/

section StationarityAndCMC

variable {n : ℕ}

/-- A subset `Ω ⊆ ℝⁿ` is an **area-stationary smooth domain** if `Ω` is a compact smooth-boundary
domain (`IsCompactSmoothDomain Ω`) whose De Giorgi perimeter has zero first variation along every
smooth ambient vector field `X ∈ C^∞(ℝⁿ, ℝⁿ)`. -/
def IsAreaStationarySmoothDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompactSmoothDomain Ω ∧
    ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X →
      deriv (fun t : ℝ ↦ (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal) 0 = 0

/-- Definitional unfolding of `IsAreaStationarySmoothDomain`. -/
theorem isAreaStationarySmoothDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsAreaStationarySmoothDomain Ω ↔ IsCompactSmoothDomain Ω ∧
      ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X →
        deriv (fun t : ℝ ↦
          (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal) 0 = 0 := by
  rw [IsAreaStationarySmoothDomain]

/-- Equivalence unfolding `IsAreaStationarySmoothDomain`. -/
@[simp, grind =]
theorem isAreaStationarySmoothDomain_iff (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsAreaStationarySmoothDomain Ω ↔ IsCompactSmoothDomain Ω ∧
      ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X →
        deriv (fun t : ℝ ↦
          (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal) 0 = 0 :=
  isAreaStationarySmoothDomain_def Ω

/-- **Euler–Lagrange Characterization for Unconstrained Area Stationarity**: for `n ≥ 2`, `Ω ⊆ ℝⁿ`
is an area-stationary smooth domain if and only if `Ω` is a compact smooth-boundary domain with
`boundaryMeanCurvature Ω x = 0` for every `x ∈ frontier Ω`. -/
theorem isAreaStationarySmoothDomain_iff_meanCurvature_eq_zero (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsAreaStationarySmoothDomain Ω ↔
      IsCompactSmoothDomain Ω ∧ ∀ x ∈ frontier Ω, boundaryMeanCurvature Ω x = 0 := by
  refine ⟨fun ⟨hΩ, hstat⟩ ↦ ⟨hΩ, fun x hx ↦ ?_⟩, fun ⟨hΩ, hH0⟩ ↦ ⟨hΩ, fun X hX ↦ ?_⟩⟩
  · obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
      exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
    refine eq_zero_on_frontier_of_integral_mul_eq_zero hn hΩ
      (continuousOn_boundaryMeanCurvature hn hΩ) (integrable_boundaryMeanCurvature hn hΩ)
      (fun φ hφ _ ↦ ?_) x hx
    have hd := hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature hn hΩ
      (X := fun y ↦ φ y • N y) ((hφ.smul hN_cd).of_le (by simp))
    have h0 := hstat (fun y ↦ φ y • N y) (hφ.smul hN_cd)
    rw [hd.deriv] at h0
    refine Eq.trans (integral_congr_ae ?_) h0
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with y hy
    rw [hN_eq y hy, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hy, one_pow, mul_one]
  · have hae : (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
        =ᵐ[surfaceMeasure (interior Ω)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      rw [hH0 x (hΩ.frontier_interior ▸ hx), zero_mul]
    rw [(hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature hn hΩ
      (hX.of_le (by simp))).deriv, integral_congr_ae hae, integral_zero]

/-- **Nonexistence of Nonempty Compact Minimal Smooth Domains in `ℝⁿ`**: for `n ≥ 2`, no nonempty
subset `Ω ⊆ ℝⁿ` satisfies `IsAreaStationarySmoothDomain Ω`. -/
theorem not_isAreaStationarySmoothDomain_of_nonempty (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) :
    ¬ IsAreaStationarySmoothDomain Ω := fun hstat ↦ by
  obtain ⟨hΩ, hH0⟩ := (isAreaStationarySmoothDomain_iff_meanCurvature_eq_zero hn).mp hstat
  obtain ⟨x, hx, hpos⟩ := exists_mem_frontier_boundaryMeanCurvature_pos hn hΩ hne
  linarith [hH0 x hx]

/-- A subset `Ω ⊆ ℝⁿ` is a **volume-constrained perimeter-stationary smooth domain** if `Ω` is a
compact smooth-boundary domain (`IsCompactSmoothDomain Ω`) whose De Giorgi perimeter is stationary
along every smooth ambient deformation `X ∈ C^∞(ℝⁿ, ℝⁿ)` that preserves enclosed volume to first
order (`deriv (fun t ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0`). -/
def IsVolumeConstrainedStationarySmoothDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompactSmoothDomain Ω ∧
    ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X →
      deriv (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 →
      deriv (fun t : ℝ ↦ (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal) 0 = 0

/-- Definitional unfolding of `IsVolumeConstrainedStationarySmoothDomain`. -/
theorem isVolumeConstrainedStationarySmoothDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsVolumeConstrainedStationarySmoothDomain Ω ↔ IsCompactSmoothDomain Ω ∧
      ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X →
        deriv (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 →
        deriv (fun t : ℝ ↦
          (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal) 0 = 0 := by
  rw [IsVolumeConstrainedStationarySmoothDomain]

/-- Equivalence unfolding `IsVolumeConstrainedStationarySmoothDomain`. -/
@[simp, grind =]
theorem isVolumeConstrainedStationarySmoothDomain_iff (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsVolumeConstrainedStationarySmoothDomain Ω ↔ IsCompactSmoothDomain Ω ∧
      ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X →
        deriv (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 →
        deriv (fun t : ℝ ↦
          (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal) 0 = 0 :=
  isVolumeConstrainedStationarySmoothDomain_def Ω

/-- Unconstrained area stationarity implies volume-constrained perimeter stationarity. -/
theorem IsAreaStationarySmoothDomain.isVolumeConstrainedStationarySmoothDomain
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAreaStationarySmoothDomain Ω) :
    IsVolumeConstrainedStationarySmoothDomain Ω :=
  ⟨h.1, fun X hX _ ↦ h.2 X hX⟩

/-- **Euler–Lagrange Constant Mean Curvature (CMC) Characterization**: for `n ≥ 2`, `Ω ⊆ ℝⁿ` is a
volume-constrained perimeter-stationary smooth domain if and only if `Ω` is a compact
smooth-boundary domain whose boundary mean curvature `boundaryMeanCurvature Ω` is constant on
`frontier Ω` (`∃ H₀ : ℝ, ∀ x ∈ frontier Ω, boundaryMeanCurvature Ω x = H₀`). -/
theorem isVolumeConstrainedStationarySmoothDomain_iff_exists_constant_meanCurvature (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsVolumeConstrainedStationarySmoothDomain Ω ↔
      IsCompactSmoothDomain Ω ∧ ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, boundaryMeanCurvature Ω x = H₀ := by
  refine ⟨fun ⟨hΩ, hstat⟩ ↦ ⟨hΩ, ?_⟩, fun ⟨hΩ, H₀, hH₀⟩ ↦ ⟨hΩ, fun X hX hvol0 ↦ ?_⟩⟩
  · refine exists_const_on_frontier_of_integral_mul_inner_eq_zero hn hΩ
      (continuousOn_boundaryMeanCurvature hn hΩ) (integrable_boundaryMeanCurvature hn hΩ)
      fun X hX hflux ↦ ?_
    have hvol : deriv (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 := by
      rw [(hasDerivAt_volume_real_deformation_eq_boundary_integral hn hΩ
        (hX.of_le (by simp))).deriv, hflux]
    have hper := hstat X hX hvol
    rwa [(hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature hn hΩ
      (hX.of_le (by simp))).deriv] at hper
  · rw [(hasDerivAt_volume_real_deformation_eq_boundary_integral hn hΩ
      (hX.of_le (by simp))).deriv] at hvol0
    have hae : (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
        =ᵐ[surfaceMeasure (interior Ω)] fun x ↦ H₀ * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ := by
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      rw [hH₀ x (hΩ.frontier_interior ▸ hx)]
    rw [(hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature hn hΩ
      (hX.of_le (by simp))).deriv, integral_congr_ae hae, integral_const_mul, hvol0, mul_zero]

/-- **Equivalence with `C²` Tangential-Divergence Stationarity**: for `n ≥ 2`, `Ω ⊆ ℝⁿ` satisfies
`IsVolumeConstrainedStationarySmoothDomain Ω` if and only if `Ω` is a compact smooth-boundary
domain such that `∫ x, boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω) = 0` for every
`X ∈ C²(ℝⁿ, ℝⁿ)` with zero normal boundary flux
`∫ x, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) = 0`. -/
theorem isVolumeConstrainedStationarySmoothDomain_iff_c2_tangentialDiv (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsVolumeConstrainedStationarySmoothDomain Ω ↔
      IsCompactSmoothDomain Ω ∧
        ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 2 X →
          ∫ x, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) = 0 →
          ∫ x, boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω) = 0 := by
  rw [isVolumeConstrainedStationarySmoothDomain_iff_exists_constant_meanCurvature hn]
  refine ⟨fun ⟨hΩ, H₀, hH₀⟩ ↦ ⟨hΩ, fun X hX hflux ↦ ?_⟩, fun ⟨hΩ, hc2⟩ ↦ ?_⟩
  · have hae : (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
        =ᵐ[surfaceMeasure (interior Ω)] fun x ↦ H₀ * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ := by
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      rw [hH₀ x (hΩ.frontier_interior ▸ hx)]
    rw [integral_boundaryTangentialDiv_eq hn hΩ hX, integral_congr_ae hae, integral_const_mul,
      hflux, mul_zero]
  · rw [← isVolumeConstrainedStationarySmoothDomain_iff_exists_constant_meanCurvature hn]
    refine ⟨hΩ, fun X hX hvol0 ↦ ?_⟩
    rw [(hasDerivAt_volume_real_deformation_eq_boundary_integral hn hΩ
      (hX.of_le (by simp))).deriv] at hvol0
    rw [(hasDerivAt_perimeter_toReal_deformation hn hΩ (hX.of_le (by simp))).deriv]
    exact hc2 X (hX.of_le (by simp)) hvol0

end StationarityAndCMC

/-! ### Sanity and Sharpness Witnesses -/

section Witnesses

variable {n : ℕ}

private theorem interior_union_eq_of_disjoint
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    interior (Ω₁ ∪ Ω₂) = interior Ω₁ ∪ interior Ω₂ := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (interior_mono subset_union_left) (interior_mono subset_union_right))
  rcases (interior_subset hx : x ∈ Ω₁ ∪ Ω₂) with hx₁ | hx₂
  · left
    have hsub : interior (Ω₁ ∪ Ω₂) \ Ω₂ ⊆ Ω₁ := fun _ ⟨hy, hy₂⟩ ↦
      (interior_subset hy).resolve_right hy₂
    exact interior_maximal hsub (isOpen_interior.sdiff h₂.isClosed)
      ⟨hx, Disjoint.notMem_of_mem_left hdisj hx₁⟩
  · right
    have hsub : interior (Ω₁ ∪ Ω₂) \ Ω₁ ⊆ Ω₂ := fun _ ⟨hy, hy₁⟩ ↦
      (interior_subset hy).resolve_left hy₁
    exact interior_maximal hsub (isOpen_interior.sdiff h₁.isClosed)
      ⟨hx, Disjoint.notMem_of_mem_right hdisj hx₂⟩

private theorem frontier_union_eq_of_disjoint
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    frontier (Ω₁ ∪ Ω₂) = frontier Ω₁ ∪ frontier Ω₂ := by
  have h₁₂ := h₁.union_of_disjoint h₂ hdisj
  rw [h₁₂.frontier_eq_diff, h₁.frontier_eq_diff, h₂.frontier_eq_diff,
    interior_union_eq_of_disjoint h₁ h₂ hdisj]
  ext x
  simp only [Set.mem_sdiff, mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx₁ | hx₂, hni⟩
    · exact Or.inl ⟨hx₁, fun hi₁ ↦ hni (Or.inl hi₁)⟩
    · exact Or.inr ⟨hx₂, fun hi₂ ↦ hni (Or.inr hi₂)⟩
  · rintro (⟨hx₁, hni₁⟩ | ⟨hx₂, hni₂⟩)
    · refine ⟨Or.inl hx₁, fun h ↦ h.elim hni₁ fun hi₂ ↦ ?_⟩
      exact Disjoint.notMem_of_mem_left hdisj hx₁ (interior_subset hi₂)
    · refine ⟨Or.inr hx₂, fun h ↦ h.elim (fun hi₁ ↦ ?_) hni₂⟩
      exact Disjoint.notMem_of_mem_right hdisj hx₂ (interior_subset hi₁)

private theorem boundaryMeanCurvature_union_eq_left (hn : 2 ≤ n)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω₁) :
    boundaryMeanCurvature (Ω₁ ∪ Ω₂) x = boundaryMeanCurvature Ω₁ x := by
  have h₁₂ := h₁.union_of_disjoint h₂ hdisj
  have hx₁ : x ∈ frontier (interior Ω₁) := h₁.frontier_interior.symm ▸ hx
  have hx₁₂ : x ∈ frontier (interior (Ω₁ ∪ Ω₂)) := by
    rw [h₁₂.frontier_interior, frontier_union_eq_of_disjoint h₁ h₂ hdisj]
    exact Or.inl hx
  obtain ⟨_, _, hcharts⟩ := isSmoothBoundedDomain_iff.mp h₁.isSmoothBoundedDomain_interior
  obtain ⟨V, φ, hV, hxV, hφ, _, hgrad, hchart⟩ := hcharts x hx₁
  have hx_not₂ : x ∉ Ω₂ := Disjoint.notMem_of_mem_left hdisj (h₁.frontier_subset hx)
  have hchart₁₂ : (V \ Ω₂) ∩ interior (Ω₁ ∪ Ω₂) = (V \ Ω₂) ∩ {y | φ y < 0} := by
    rw [interior_union_eq_of_disjoint h₁ h₂ hdisj]
    ext y
    simp only [mem_inter_iff, Set.mem_sdiff, mem_union, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hyV, hy₂⟩, hy₁ | hy₂'⟩
      · exact ⟨⟨hyV, hy₂⟩, (Set.ext_iff.mp hchart y |>.mp ⟨hyV, hy₁⟩).2⟩
      · exact False.elim (hy₂ (interior_subset hy₂'))
    · rintro ⟨⟨hyV, hy₂⟩, hyφ⟩
      exact ⟨⟨hyV, hy₂⟩, Or.inl (Set.ext_iff.mp hchart y |>.mpr ⟨hyV, hyφ⟩).2⟩
  rw [boundaryMeanCurvature_eq_of_definingFunction hn h₁₂.isSmoothBoundedDomain_interior hx₁₂
      (hV.sdiff h₂.isClosed) ⟨hxV, hx_not₂⟩ hφ hgrad hchart₁₂,
    boundaryMeanCurvature_eq_of_definingFunction hn h₁.isSmoothBoundedDomain_interior hx₁
      hV hxV hφ hgrad hchart]

/-- Positive witness for `IsAreaStationarySmoothDomain`: the empty set is an area-stationary smooth
domain in `ℝⁿ` (`n ≥ 2`). -/
theorem isAreaStationarySmoothDomain_empty (hn : 2 ≤ n) :
    IsAreaStationarySmoothDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  (isAreaStationarySmoothDomain_iff_meanCurvature_eq_zero hn).mpr
    ⟨isCompactSmoothDomain_empty, by simp⟩

/-- Negative witness for `IsAreaStationarySmoothDomain`: no positive-radius closed ball in `ℝⁿ`
(`n ≥ 2`) is unconstrained area-stationary. -/
theorem not_isAreaStationarySmoothDomain_closedBall (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ¬ IsAreaStationarySmoothDomain (closedBall c r) :=
  not_isAreaStationarySmoothDomain_of_nonempty hn (nonempty_closedBall.mpr hr.le)

/-- Positive witness for `IsVolumeConstrainedStationarySmoothDomain`: every positive-radius closed
ball `closedBall c r` in `ℝⁿ` (`n ≥ 2`) has constant mean curvature `((n : ℝ) - 1) / r`, hence is
volume-constrained perimeter-stationary. -/
theorem isVolumeConstrainedStationarySmoothDomain_closedBall (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsVolumeConstrainedStationarySmoothDomain (closedBall c r) := by
  rw [isVolumeConstrainedStationarySmoothDomain_iff_exists_constant_meanCurvature hn]
  refine ⟨isCompactSmoothDomain_closedBall c hr, ((n : ℝ) - 1) / r, fun x hx ↦ ?_⟩
  rw [frontier_closedBall_eq_sphere (by omega) c hr] at hx
  exact boundaryMeanCurvature_closedBall hn c hr hx

/-- Negative witness for `IsVolumeConstrainedStationarySmoothDomain`: the union
`closedBall c₁ r₁ ∪ closedBall c₂ r₂` of two strictly separated closed balls of unequal positive
radii (`0 < r₁ < r₂`, `r₁ + r₂ < dist c₁ c₂`, `n ≥ 2`) is a compact smooth-boundary domain that
fails volume-constrained perimeter stationarity because its boundary spheres carry distinct
constant mean curvatures `((n : ℝ) - 1) / r₁ ≠ ((n : ℝ) - 1) / r₂`. -/
theorem not_isVolumeConstrainedStationarySmoothDomain_union_closedBalls (hn : 2 ≤ n)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hdist : r₁ + r₂ < dist c₁ c₂) :
    ¬ IsVolumeConstrainedStationarySmoothDomain (closedBall c₁ r₁ ∪ closedBall c₂ r₂) := by
  rw [isVolumeConstrainedStationarySmoothDomain_iff_exists_constant_meanCurvature hn]
  rintro ⟨-, H₀, hH₀⟩
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have h₁ : IsCompactSmoothDomain (closedBall c₁ r₁) := isCompactSmoothDomain_closedBall c₁ hr₁
  have h₂ : IsCompactSmoothDomain (closedBall c₂ r₂) := isCompactSmoothDomain_closedBall c₂ hr₂
  have hdisj : Disjoint (closedBall c₁ r₁) (closedBall c₂ r₂) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have htri : dist c₁ c₂ ≤ dist c₁ x + dist x c₂ := dist_triangle c₁ x c₂
    rw [dist_comm c₁ x] at htri
    linarith [mem_closedBall.mp hx₁, mem_closedBall.mp hx₂]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hp₁ : c₁ + r₁ • e₀ ∈ sphere c₁ r₁ := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le,
      he₀, mul_one]
  have hp₂ : c₂ + r₂ • e₀ ∈ sphere c₂ r₂ := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₂.le,
      he₀, mul_one]
  have hx₁_fr : c₁ + r₁ • e₀ ∈ frontier (closedBall c₁ r₁) :=
    (frontier_closedBall_eq_sphere (by omega) c₁ hr₁).symm ▸ hp₁
  have hx₂_fr : c₂ + r₂ • e₀ ∈ frontier (closedBall c₂ r₂) :=
    (frontier_closedBall_eq_sphere (by omega) c₂ hr₂).symm ▸ hp₂
  have h1 := hH₀ (c₁ + r₁ • e₀)
    (frontier_union_eq_of_disjoint h₁ h₂ hdisj ▸ Or.inl hx₁_fr)
  have h2 := hH₀ (c₂ + r₂ • e₀)
    (frontier_union_eq_of_disjoint h₁ h₂ hdisj ▸ Or.inr hx₂_fr)
  rw [boundaryMeanCurvature_union_eq_left hn h₁ h₂ hdisj hx₁_fr,
    boundaryMeanCurvature_closedBall hn c₁ hr₁ hp₁] at h1
  rw [union_comm, boundaryMeanCurvature_union_eq_left hn h₂ h₁ hdisj.symm hx₂_fr,
    boundaryMeanCurvature_closedBall hn c₂ hr₂ hp₂] at h2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  linarith [div_lt_div_of_pos_left hn1 hr₁ hr]

/-- Negative witness for `IsVolumeConstrainedStationarySmoothDomain`: any concentric spherical
shell `closedBall c r₂ \ ball c r₁` (`0 < r₁ < r₂`, `n ≥ 2`) fails volume-constrained stationarity
because its outer sphere has positive mean curvature `((n : ℝ) - 1) / r₂` while its inner sphere
has negative mean curvature `-((n : ℝ) - 1) / r₁`. -/
theorem not_isVolumeConstrainedStationarySmoothDomain_annulus (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ¬ IsVolumeConstrainedStationarySmoothDomain (closedBall c r₂ \ ball c r₁) := by
  rw [isVolumeConstrainedStationarySmoothDomain_iff_exists_constant_meanCurvature hn]
  rintro ⟨-, H₀, hH₀⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1,
    fun h0 ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0⟩
  obtain ⟨x₁, hx₁⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r₁)).mpr hr₁.le
  obtain ⟨x₂, hx₂⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r₂)).mpr (hr₁.trans hr).le
  have h1 := hH₀ x₁ (by rw [frontier_annulus c hr₁ hr]; exact Or.inr hx₁)
  have h2 := hH₀ x₂ (by rw [frontier_annulus c hr₁ hr]; exact Or.inl hx₂)
  rw [boundaryMeanCurvature_annulus_inner hn c hr₁ hr hx₁, neg_div] at h1
  rw [boundaryMeanCurvature_annulus_outer hn c hr₁ hr hx₂] at h2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  linarith [div_pos hn1 hr₁, div_pos hn1 (hr₁.trans hr)]

end Witnesses

end TauCeti.PDE
