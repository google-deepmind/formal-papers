/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.Complex.WolffDenjoy
public import Mathlib.Analysis.Complex.Poisson
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Quantitative Denjoy–Wolff Rates, Hyperbolic Decay, and Poisson Harnack Bounds

Builds on `PaperLib.Analysis.Complex.WolffDenjoy`,
`PaperLib.Analysis.Complex.HardySpace.Disk`, and `TauCeti`'s hyperbolic-distance and Poisson
integral APIs to establish the (under standard Lean axioms) analytic rate estimates underlying the
ergodic theory of
holomorphic self-maps of `Metric.ball (0 : ℂ) 1` (in particular, inner functions):

1. **Pairwise hyperbolic contraction**: for every doubly parabolic self-map and every
   non-automorphism elliptic self-map `g` of `ball 0 1`,
   `TauCeti.hyperbolicDist (g^[n] z) (g^[n] w) → 0` for all `z, w ∈ ball 0 1`.
2. **Hyperbolic exponential radial decay and summability**: if `g` has boundary angular derivative
   `δ ∈ (0, 1)` at `p ∈ sphere 0 1`, or more generally `HasCowenType g .hyperbolic`, then
   `1 - ‖g^[n] z‖` decays geometrically and is summable for every `z ∈ ball 0 1`.
3. **Slow hyperbolic step lower bound**: if the curvature-`-1` hyperbolic steps along an orbit
   satisfy `2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤ 1 / n + C / n ^ r` (`r > 1`)
   eventually, then `1 - ‖g^[n] z‖ ≥ c / n` for all `n ≥ 1` and all `z ∈ ball 0 1`, so
   `∑ (1 - ‖g^[n] z‖)` diverges.
4. **Hyperbolic Harnack ratio for the Poisson kernel and invariant Poisson integrals**: exact
   Möbius ratio identity `P_z(ζ) / P_w(ζ) = P_a(σ)`, two-sided exponential hyperbolic Harnack
   bounds `exp (-2 d) ≤ P_z(ζ) / P_w(ζ) ≤ exp (2 d)`, hyperbolic oscillation bounds for bounded
   Poisson integrals against `unitCircleMeasure` and `TauCeti.planarPoissonIntegral`, and constancy
   of `g`-invariant bounded Poisson integrals in the doubly parabolic and non-automorphism elliptic
   regimes.
5. **Concrete witnesses and sharpness counterexamples** realizing all regimes.

## Main declarations

- `Complex.hyperbolicDist_iterate_pair_antitone`,
  `Complex.hyperbolicDist_iterate_tendsto_zero_of_doublyParabolic`,
  `Complex.hyperbolicDist_iterate_succ_tendsto_zero_of_doublyParabolic`,
  `Complex.hyperbolicDist_iterate_tendsto_zero_of_tendsto_interior`,
  `Complex.hyperbolicDist_iterate_tendsto_zero_of_elliptic`.
- `Complex.horocycleRatio_iterate_le_of_hasAngularDerivAt`,
  `Complex.one_sub_norm_iterate_le_of_hasAngularDerivAt`,
  `Complex.summable_one_sub_norm_iterate_of_hasAngularDerivAt_lt_one`,
  `Complex.log_le_two_mul_hyperbolicDist_of_hasCowenModel_hyperbolic`,
  `Complex.exists_hasAngularDerivAt_lt_one_of_hyperbolic`,
  `Complex.summable_one_sub_norm_iterate_of_hyperbolic`.
- `Complex.two_mul_hyperbolicDist_zero_le_of_step_bound`,
  `Complex.one_div_le_one_sub_norm_iterate_of_step_bound`,
  `Complex.not_summable_one_sub_norm_iterate_of_step_bound`.
- `Complex.poissonKernel_div_eq_poissonKernel_moebius`,
  `Complex.exp_neg_two_mul_hyperbolicDist_mul_poissonKernel_le`,
  `Complex.poissonKernel_le_exp_two_mul_hyperbolicDist_mul`,
  `Complex.abs_poissonKernel_sub_le`,
  `Complex.integral_poissonKernel_unitCircleMeasure`,
  `Complex.abs_integral_poissonKernel_mul_sub_le`,
  `Complex.abs_planarPoissonIntegral_sub_le`,
  `Complex.integral_poissonKernel_mul_eq_of_comp_eq_of_tendsto_zero`,
  `Complex.integral_poissonKernel_mul_const_of_doublyParabolic`,
  `Complex.integral_poissonKernel_mul_const_of_elliptic`.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real UpperHalfPlane

namespace Complex

private lemma iterate_add_one :
    ∀ n : ℕ, ∀ w : ℂ, (· + (1 : ℂ))^[n] w = w + (n : ℂ)
  | 0, _ => by simp
  | n + 1, w => by rw [Function.iterate_succ_apply', iterate_add_one n w]; push_cast; ring

private lemma iterate_semiconjOn_ball {g T ψ : ℂ → ℂ} (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hs : ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = T (ψ z)) :
    ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ψ (g^[n] z) = T^[n] (ψ z)
  | 0, _, _ => rfl
  | n + 1, z, hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hs _ (hmaps.iterate n hz),
        iterate_semiconjOn_ball hmaps hs n z hz]

private lemma tendsto_zero_of_antitone_nonneg {a : ℕ → ℝ} (hant : Antitone a)
    (hnn : ∀ n, 0 ≤ a n) (hsmall : ∀ ε > 0, ∃ N : ℕ, a N < ε) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hsmall ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]
  exact (hant hn).trans_lt hN

private lemma two_mul_artanh_eq_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * Real.artanh x = Real.log ((1 + x) / (1 - x)) := by
  rw [Real.artanh_eq_half_log ⟨by linarith, hx1.le⟩]
  ring

private lemma exp_two_mul_artanh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp (2 * Real.artanh x) = (1 + x) / (1 - x) := by
  rw [two_mul_artanh_eq_log hx0 hx1, Real.exp_log (div_pos (by linarith) (by linarith))]

private lemma exp_neg_two_mul_artanh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp (-(2 * Real.artanh x)) = (1 - x) / (1 + x) := by
  rw [Real.exp_neg, exp_two_mul_artanh hx0 hx1, inv_div]

/-! ### Section 1: Pairwise Hyperbolic Contraction -/

section PairwiseContraction

/-- Monotone descent of `n ↦ TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)` for any holomorphic
self-map `g` of `Metric.ball (0 : ℂ) 1`. -/
theorem hyperbolicDist_iterate_pair_antitone {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Antitone (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)) :=
  antitone_nat_of_succ_le fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using
      TauCeti.hyperbolicDist_map_le hg hmaps (hmaps.iterate n hz) (hmaps.iterate n hw)

/-- **Pairwise hyperbolic contraction for doubly parabolic maps**: if `g` is a holomorphic self-map
of `Metric.ball (0 : ℂ) 1` of doubly parabolic Cowen type, then the hyperbolic distance between
`g^[n] z` and `g^[n] w` tends to `0` for all `z, w ∈ ball 0 1`. -/
theorem hyperbolicDist_iterate_tendsto_zero_of_doublyParabolic {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hdp : HasCowenType g .doublyParabolic) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)) atTop (𝓝 0) := by
  refine tendsto_zero_of_antitone_nonneg
    (hyperbolicDist_iterate_pair_antitone hg hmaps hz hw)
    (fun n ↦ TauCeti.hyperbolicDist_nonneg _ _) fun ε hε ↦ ?_
  obtain ⟨V, hmV⟩ := hasCowenModel_iff.mp (hasCowenType_doublyParabolic_iff.mp hdp)
  obtain ⟨hV, ψ, hψ_diff, _, hψ_inj, hψV, hsemi⟩ := hasCowenModelFor_iff.mp hmV
  have hK_comp : IsCompact ({z, w} : Set ℂ) := (Set.toFinite ({z, w} : Set ℂ)).isCompact
  have hK_sub : ({z, w} : Set ℂ) ⊆ ball (0 : ℂ) 1 := by
    rintro u (rfl | rfl)
    · exact hz
    · exact hw
  obtain ⟨m, hm⟩ := hV.isAbsorbingDomain.exists_iterate_mapsTo hK_comp hK_sub
  set z₁ : ℂ := g^[m] z
  set w₁ : ℂ := g^[m] w
  have hz₁V : z₁ ∈ V := hm (by simp)
  have hw₁V : w₁ ∈ V := hm (by simp)
  set d : ℝ := ‖ψ w₁ - ψ z₁‖
  have htanh_pos : 0 < Real.tanh ε := by
    rw [← Real.tanh_zero]
    exact Real.tanh_lt_tanh_iff.mpr hε
  set R : ℝ := (d + 1) / Real.tanh ε
  have hR_pos : 0 < R := div_pos (by positivity) htanh_pos
  have hd_div_lt : d / R < Real.tanh ε := by
    rw [div_lt_iff₀ hR_pos, show Real.tanh ε * R = d + 1 by
      dsimp only [R]; field_simp [htanh_pos.ne']]
    linarith
  have hd_div_lt_one : d / R < 1 := hd_div_lt.trans (Real.tanh_lt_one ε)
  obtain ⟨k, hk⟩ := hψV.isAbsorbingDomain.exists_iterate_mapsTo
    (isCompact_closedBall (ψ z₁) R) (subset_univ _)
  let φ : ℂ → ℂ := Function.invFunOn ψ V
  have hφ_diff : DifferentiableOn ℂ φ (ψ '' V) :=
    DifferentiableOn.invFunOn (hψ_diff.mono hV.isAbsorbingDomain.subset)
      hV.isAbsorbingDomain.isOpen hψ_inj
  let aff : ℂ → ℂ := fun ξ ↦ ψ z₁ + (k : ℂ) + (R : ℂ) * ξ
  have haff_maps : MapsTo aff (ball (0 : ℂ) 1) (ψ '' V) := fun ξ hξ ↦ by
    have hmem_cl : ψ z₁ + (R : ℂ) * ξ ∈ closedBall (ψ z₁) R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le]
      nlinarith [mem_ball_zero_iff.mp hξ]
    have hk_mem := hk hmem_cl
    rw [iterate_add_one] at hk_mem
    simpa only [aff, add_right_comm] using hk_mem
  let F : ℂ → ℂ := φ ∘ aff
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    hφ_diff.comp
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
      haff_maps
  have hF_maps : MapsTo F (ball 0 1) (ball 0 1) := fun ξ hξ ↦
    hV.isAbsorbingDomain.subset (Function.invFunOn_mem (haff_maps hξ))
  have hgz₁_mem : g^[k] z₁ ∈ V := hV.isAbsorbingDomain.mapsTo.iterate k hz₁V
  have hgw₁_mem : g^[k] w₁ ∈ V := hV.isAbsorbingDomain.mapsTo.iterate k hw₁V
  have hψ_gz₁ : ψ (g^[k] z₁) = ψ z₁ + (k : ℂ) := by
    rw [iterate_semiconjOn_ball (T := (· + (1 : ℂ))) hmaps hsemi k z₁
      (hV.isAbsorbingDomain.subset hz₁V), iterate_add_one]
  have hψ_gw₁ : ψ (g^[k] w₁) = ψ w₁ + (k : ℂ) := by
    rw [iterate_semiconjOn_ball (T := (· + (1 : ℂ))) hmaps hsemi k w₁
      (hV.isAbsorbingDomain.subset hw₁V), iterate_add_one]
  set ξ₀ : ℂ := (ψ w₁ - ψ z₁) / (R : ℂ)
  have hξ₀_norm : ‖ξ₀‖ = d / R := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hξ₀_ball : ξ₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hξ₀_norm]; exact hd_div_lt_one
  have hF0 : F 0 = g^[k + m] z := by
    have h1 : F 0 = φ (ψ (g^[k] z₁)) := by
      simp only [F, aff, Function.comp_apply, mul_zero, add_zero, ← hψ_gz₁]
    rw [h1, show φ (ψ (g^[k] z₁)) = g^[k] z₁ from hψ_inj.leftInvOn_invFunOn hgz₁_mem]
    exact (Function.iterate_add_apply g k m z).symm
  have hFξ₀ : F ξ₀ = g^[k + m] w := by
    have haff_ξ₀ : aff ξ₀ = ψ (g^[k] w₁) := by
      rw [hψ_gw₁]
      dsimp only [aff, ξ₀]
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      field_simp [hRc]
      ring
    have h1 : F ξ₀ = φ (ψ (g^[k] w₁)) := by simp only [F, Function.comp_apply, haff_ξ₀]
    rw [h1, show φ (ψ (g^[k] w₁)) = g^[k] w₁ from hψ_inj.leftInvOn_invFunOn hgw₁_mem]
    exact (Function.iterate_add_apply g k m w).symm
  refine ⟨k + m, ?_⟩
  rw [TauCeti.hyperbolicDist_comm, ← hF0, ← hFξ₀]
  calc TauCeti.hyperbolicDist (F ξ₀) (F 0)
      ≤ TauCeti.hyperbolicDist ξ₀ 0 :=
        TauCeti.hyperbolicDist_map_le hF_diff hF_maps hξ₀_ball (mem_ball_self one_pos)
    _ = Real.artanh (d / R) := by rw [TauCeti.hyperbolicDist_zero_right, hξ₀_norm]
    _ < Real.artanh (Real.tanh ε) :=
        Real.artanh_lt_artanh (by linarith [div_nonneg (norm_nonneg (ψ w₁ - ψ z₁)) hR_pos.le])
          (Real.tanh_lt_one ε) hd_div_lt
    _ = ε := Real.artanh_tanh ε

/-- For every doubly parabolic holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1`, the hyperbolic
step length `TauCeti.hyperbolicDist (g^[n + 1] z) (g^[n] z)` tends to `0`. -/
theorem hyperbolicDist_iterate_succ_tendsto_zero_of_doublyParabolic {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hdp : HasCowenType g .doublyParabolic) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n + 1] z) (g^[n] z)) atTop (𝓝 0) := by
  simpa only [Function.iterate_succ_apply] using
    hyperbolicDist_iterate_tendsto_zero_of_doublyParabolic hg hmaps hdp (hmaps hz) hz

/-- If two sequences in `Metric.ball (0 : ℂ) 1` converge to the same interior point
`p ∈ Metric.ball (0 : ℂ) 1`, then their hyperbolic distance tends to `0`. -/
theorem hyperbolicDist_iterate_tendsto_zero_of_tendsto_interior {u v : ℕ → ℂ} {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1)
    (hu : Tendsto u atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (u n) (v n)) atTop (𝓝 0) := by
  have hden_ne : (1 : ℂ) - starRingEnd ℂ p * p ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hp hp
  have hnum : Tendsto (fun n : ℕ ↦ u n - v n) atTop (𝓝 0) := by
    simpa [sub_self] using hu.sub hv
  have hden : Tendsto (fun n : ℕ ↦ (1 : ℂ) - starRingEnd ℂ (v n) * u n) atTop
      (𝓝 ((1 : ℂ) - starRingEnd ℂ p * p)) :=
    tendsto_const_nhds.sub (((Complex.continuous_conj.tendsto p).comp hv).mul hu)
  have hph : Tendsto (fun n : ℕ ↦ TauCeti.pseudoHyperbolicExpr (u n) (v n)) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ ↦ ‖(u n - v n) / (1 - starRingEnd ℂ (v n) * u n)‖)
        atTop (𝓝 ‖(0 : ℂ) / (1 - starRingEnd ℂ p * p)‖) := (hnum.div hden hden_ne).norm
    simpa only [TauCeti.pseudoHyperbolicExpr_def, zero_div, norm_zero] using hq
  have hartanh : ContinuousAt Real.artanh 0 :=
    Real.continuousAt_artanh (by constructor <;> norm_num)
  have hcomp := hartanh.tendsto.comp hph
  simpa only [Function.comp_def, ← TauCeti.hyperbolicDist_def, Real.artanh_zero] using hcomp

/-- **Pairwise hyperbolic contraction for non-automorphism elliptic maps**: if `g` is a holomorphic
self-map of `Metric.ball (0 : ℂ) 1` of elliptic Cowen type that is not an elliptic automorphism,
then `TauCeti.hyperbolicDist (g^[n] z) (g^[n] w) → 0` for all `z, w ∈ ball 0 1`. -/
theorem hyperbolicDist_iterate_tendsto_zero_of_elliptic {g : ℂ → ℂ}
    (hell : HasCowenType g .elliptic) (hnot : ¬ IsEllipticAut g)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)) atTop (𝓝 0) := by
  obtain ⟨hg, hmaps, z₀, hz₀, hgz₀⟩ := hasCowenType_elliptic_iff.mp hell
  rcases exists_fixedPt_or_denjoy_wolff_sphere hg hmaps hnot with
    ⟨p, hp, _, _, hconv⟩ | ⟨hnofix, _⟩
  · exact hyperbolicDist_iterate_tendsto_zero_of_tendsto_interior hp
      (hconv.tendsto_at hz) (hconv.tendsto_at hw)
  · exact (hnofix z₀ hz₀ hgz₀).elim

end PairwiseContraction

/-! ### Section 2: Hyperbolic Radial Decay and Summability -/

section HyperbolicDecay

/-- Iterated Julia horocycle contraction under a real angular derivative `δ ≥ 0` at `p`. -/
theorem horocycleRatio_iterate_le_of_hasAngularDerivAt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {p : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hang : HasAngularDerivAt g p p (δ : ℂ))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∀ n : ℕ, ‖p - g^[n] z‖ ^ 2 / (1 - ‖g^[n] z‖ ^ 2) ≤
      δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2))
  | 0 => by simp
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      have hj := julia_lemma_of_hasAngularDerivAt hg hmaps hang (g^[n] z) (hmaps.iterate n hz)
      rw [Complex.norm_real, Real.norm_of_nonneg hδ] at hj
      have ih := horocycleRatio_iterate_le_of_hasAngularDerivAt hg hmaps hδ hang hz n
      calc ‖p - g (g^[n] z)‖ ^ 2 / (1 - ‖g (g^[n] z)‖ ^ 2)
          ≤ δ * (‖p - g^[n] z‖ ^ 2 / (1 - ‖g^[n] z‖ ^ 2)) := hj
        _ ≤ δ * (δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) := mul_le_mul_of_nonneg_left ih hδ
        _ = δ ^ (n + 1) * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by ring

/-- Geometric upper bound on `1 - ‖g^[n] z‖` under a boundary angular derivative `δ ≥ 0` at
`p ∈ sphere 0 1`. -/
theorem one_sub_norm_iterate_le_of_hasAngularDerivAt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {p : ℂ} (hp : ‖p‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) (hang : HasAngularDerivAt g p p (δ : ℂ))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (n : ℕ) :
    1 - ‖g^[n] z‖ ≤ 2 * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * δ ^ n := by
  set u : ℂ := g^[n] z
  have hu : ‖u‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n hz)
  have h1u_pos : 0 < 1 - ‖u‖ := sub_pos.mpr hu
  have h1u2_pos : 0 < 1 - ‖u‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu
  have hhoro := horocycleRatio_iterate_le_of_hasAngularDerivAt hg hmaps hδ hang hz n
  rw [div_le_iff₀ h1u2_pos] at hhoro
  have htri : 1 - ‖u‖ ≤ ‖p - u‖ := by
    have := norm_sub_norm_le p u
    rwa [hp] at this
  have hsq : (1 - ‖u‖) ^ 2 ≤ ‖p - u‖ ^ 2 :=
    (sq_le_sq₀ h1u_pos.le (norm_nonneg _)).mpr htri
  have hprod : (1 - ‖u‖) * (1 - ‖u‖) ≤
      (δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) * (1 + ‖u‖) * (1 - ‖u‖) := by
    calc (1 - ‖u‖) * (1 - ‖u‖) = (1 - ‖u‖) ^ 2 := by ring
      _ ≤ ‖p - u‖ ^ 2 := hsq
      _ ≤ δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * (1 - ‖u‖ ^ 2) := hhoro
      _ = δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * (1 + ‖u‖) * (1 - ‖u‖) := by ring
  have hcancel : 1 - ‖u‖ ≤ δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * (1 + ‖u‖) :=
    le_of_mul_le_mul_right hprod h1u_pos
  have hcoeff_nn : 0 ≤ δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) :=
    mul_nonneg (pow_nonneg hδ n)
      (div_nonneg (sq_nonneg _)
        (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).le)
  calc 1 - ‖u‖ ≤ δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * (1 + ‖u‖) := hcancel
    _ ≤ δ ^ n * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
    _ = 2 * (‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * δ ^ n := by ring

/-- **Summable radial distance under angular derivative `δ < 1`**: if `g` has boundary angular
derivative `δ ∈ [0, 1)` at `p ∈ sphere 0 1`, then `∑' n, (1 - ‖g^[n] z‖)` converges for every
`z ∈ ball 0 1`. -/
theorem summable_one_sub_norm_iterate_of_hasAngularDerivAt_lt_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {p : ℂ} (hp : ‖p‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hang : HasAngularDerivAt g p p (δ : ℂ))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ 1 - ‖g^[n] z‖) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hmaps.iterate n hz)).le)
    (one_sub_norm_iterate_le_of_hasAngularDerivAt hg hmaps hp hδ0 hang hz)
    ((summable_geometric_of_lt_one hδ0 hδ1).mul_left _)

/-- Every holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` admitting a hyperbolic Cowen model
with multiplier `l > 1` has curvature-`-1` hyperbolic step bounded below uniformly by `Real.log l`.
-/
theorem log_le_two_mul_hyperbolicDist_of_hasCowenModel_hyperbolic {g : ℂ → ℂ}
    {l : ℝ} (hl : 1 < l) (hm : HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (l : ℂ) * w))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hgz : g z ∈ ball (0 : ℂ) 1) :
    Real.log l ≤ 2 * TauCeti.hyperbolicDist (g z) z := by
  obtain ⟨V, hmV⟩ := hasCowenModel_iff.mp hm
  obtain ⟨_, ψ, hψ_diff, hψ_maps, _, _, hsemi⟩ := hasCowenModelFor_iff.mp hmV
  let cay : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
  have hcay_diff : DifferentiableOn ℂ cay {w : ℂ | 0 < w.im} :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦ hw.le
  have hcay_maps : MapsTo cay {w : ℂ | 0 < w.im} (ball 0 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  have hcomp_diff : DifferentiableOn ℂ (cay ∘ ψ) (ball 0 1) :=
    hcay_diff.comp hψ_diff hψ_maps
  have hcomp_maps : MapsTo (cay ∘ ψ) (ball 0 1) (ball 0 1) :=
    hcay_maps.comp hψ_maps
  have hsp : TauCeti.hyperbolicDist (cay (ψ (g z))) (cay (ψ z)) ≤
      TauCeti.hyperbolicDist (g z) z :=
    TauCeti.hyperbolicDist_map_le hcomp_diff hcomp_maps hgz hz
  set w : ℍ := ⟨ψ z, hψ_maps hz⟩
  have hlw_im : 0 < ((l : ℂ) * ψ z).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (by linarith) (hψ_maps hz)
  set lw : ℍ := ⟨(l : ℂ) * ψ z, hlw_im⟩
  have hdist_eq : dist lw w = 2 * TauCeti.hyperbolicDist (cay (ψ (g z))) (cay (ψ z)) := by
    rw [Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley, hsemi z hz]
  have hlog_le : Real.log l ≤ dist lw w := by
    have him := UpperHalfPlane.dist_log_im_le lw w
    have hlw_val : lw.im = l * w.im := by
      change ((l : ℂ) * ψ z).im = l * (ψ z).im
      simp
    rw [Real.dist_eq, hlw_val, Real.log_mul (by linarith) w.im_pos.ne',
      show Real.log l + Real.log w.im - Real.log w.im = Real.log l by ring] at him
    exact (le_abs_self _).trans him
  linarith

/-- Every holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` of hyperbolic Cowen type has a
boundary Denjoy–Wolff point `p ∈ sphere 0 1` with strict angular derivative `0 < δ < 1`. -/
theorem exists_hasAngularDerivAt_lt_one_of_hyperbolic {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hhyp : HasCowenType g .hyperbolic) :
    ∃ p ∈ sphere (0 : ℂ) 1,
      TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (ball 0 1) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ HasAngularDerivAt g p p (δ : ℂ) := by
  have hnofix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z := fun z hz hgz ↦ by
    have hell : HasCowenType g .elliptic := hasCowenType_elliptic_iff.mpr ⟨hg, hmaps, z, hz, hgz⟩
    exact absurd (hell.unique hmaps hhyp) (by decide)
  have hnot : ¬ IsEllipticAut g := fun hell ↦ by
    obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := isEllipticAut_iff.mp hell
    exact hnofix z₀ hz₀ hgz₀
  rcases exists_fixedPt_or_denjoy_wolff_sphere hg hmaps hnot with
    ⟨z₀, hz₀, hgz₀, _, _⟩ | ⟨_, p, ⟨hp, hconv, _, δ, hδ0, hδ1, hang⟩, _⟩
  · exact (hnofix z₀ hz₀ hgz₀).elim
  · obtain ⟨l, hl, hm⟩ := hasCowenType_hyperbolic_iff.mp hhyp
    have hδ_lt : δ < 1 :=
      (hasAngularDerivAt_lt_one_iff_exists_le_hyperbolicDist hg hmaps
        (mem_sphere_zero_iff_norm.mp hp) hδ0 hδ1 hang).mpr
        ⟨Real.log l, Real.log_pos hl, fun z hz ↦
          log_le_two_mul_hyperbolicDist_of_hasCowenModel_hyperbolic hl hm hz (hmaps hz)⟩
    exact ⟨p, hp, hconv, δ, hδ0, hδ_lt, hang⟩

/-- **Summable radial distance for hyperbolic maps**: for every holomorphic self-map `g` of
`Metric.ball (0 : ℂ) 1` of hyperbolic Cowen type and every `z ∈ ball 0 1`,
`∑' n, (1 - ‖g^[n] z‖)` converges. -/
theorem summable_one_sub_norm_iterate_of_hyperbolic {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hhyp : HasCowenType g .hyperbolic) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ 1 - ‖g^[n] z‖) := by
  obtain ⟨p, hp, _, δ, hδ0, hδ1, hang⟩ :=
    exists_hasAngularDerivAt_lt_one_of_hyperbolic hg hmaps hhyp
  exact summable_one_sub_norm_iterate_of_hasAngularDerivAt_lt_one hg hmaps
    (mem_sphere_zero_iff_norm.mp hp) hδ0.le hδ1 hang hz

end HyperbolicDecay

/-! ### Section 3: Slow Hyperbolic Step Lower Bound -/

section SlowStepLowerBound

private lemma one_div_le_log_sub_log_pred {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
  rw [Real.log_div hk1.ne' hk0.ne', show ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(1 / (k : ℝ)) by
    rw [hcast]; field_simp [hk0.ne']; ring] at hlog
  linarith

private lemma sum_Ico_one_div_le_log {N n : ℕ} (hN : 2 ≤ N) (hNn : N ≤ n) :
    ∑ k ∈ Finset.Ico N n, (1 : ℝ) / (k : ℝ) ≤ Real.log (n : ℝ) := by
  have hle : ∑ k ∈ Finset.Ico N n, (1 : ℝ) / (k : ℝ) ≤
      ∑ k ∈ Finset.Ico N n, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun k hk ↦ one_div_le_log_sub_log_pred (hN.trans (Finset.mem_Ico.mp hk).1)
  have htele : ∀ m : ℕ, N ≤ m →
      ∑ k ∈ Finset.Ico N m, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
        Real.log ((m - 1 : ℕ) : ℝ) - Real.log ((N - 1 : ℕ) : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have h1 : Real.log ((m + 1 - 1 : ℕ) : ℝ) = Real.log (m : ℝ) := by rw [hsub]
      rw [h1]
      ring
  have hNm_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hNm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hN1_ge : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
  calc ∑ k ∈ Finset.Ico N n, (1 : ℝ) / (k : ℝ)
      ≤ Real.log ((n - 1 : ℕ) : ℝ) - Real.log ((N - 1 : ℕ) : ℝ) := hle.trans_eq (htele n hNn)
    _ ≤ Real.log (n : ℝ) - 0 :=
        sub_le_sub (Real.log_le_log hNm_pos hNm_le) (Real.log_nonneg hN1_ge)
    _ = Real.log (n : ℝ) := sub_zero _

private lemma hyperbolicDist_iterate_le_sum_steps {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {N n : ℕ} (hNn : N ≤ n) :
    TauCeti.hyperbolicDist (g^[n] z₀) (g^[N] z₀) ≤
      ∑ k ∈ Finset.Ico N n, TauCeti.hyperbolicDist (g^[k + 1] z₀) (g^[k] z₀) := by
  induction n, hNn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have htri := TauCeti.hyperbolicDist_triangle
      (hmaps.iterate (n + 1) hz₀) (hmaps.iterate N hz₀) (hmaps.iterate n hz₀)
    linarith

/-- **Logarithmic hyperbolic-distance upper bound from slow hyperbolic steps**: if the
curvature-`-1` steps along one orbit satisfy
`2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤ 1 / n + C / n ^ r` eventually with `r > 1`,
then for every `z ∈ ball 0 1` there exists `M : ℝ` such that
`2 * TauCeti.hyperbolicDist (g^[n] z) 0 ≤ Real.log n + M` for all `n ≥ 1`. -/
theorem two_mul_hyperbolicDist_zero_le_of_step_bound {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {C r : ℝ} (hr : 1 < r)
    (hstep : ∀ᶠ n : ℕ in atTop,
      2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤
        1 / (n : ℝ) + C / (n : ℝ) ^ r)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n →
      2 * TauCeti.hyperbolicDist (g^[n] z) 0 ≤ Real.log (n : ℝ) + M := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hstep
  set N : ℕ := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hN_step : ∀ k : ℕ, N ≤ k →
      2 * TauCeti.hyperbolicDist (g^[k + 1] z₀) (g^[k] z₀) ≤
        1 / (k : ℝ) + max C 0 / (k : ℝ) ^ r := fun k hk ↦
    (hN₀ k ((le_max_left _ _).trans hk)).trans <|
      add_le_add le_rfl
        (div_le_div_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (Nat.cast_nonneg k) r))
  have hsum_r : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ r) := Real.summable_one_div_nat_rpow.mpr hr
  set S : ℝ := max C 0 * ∑' k : ℕ, 1 / (k : ℝ) ^ r
  set M_tail : ℝ := 2 * TauCeti.hyperbolicDist z z₀ + 2 * TauCeti.hyperbolicDist (g^[N] z₀) 0 + S
  have htail : ∀ n : ℕ, N ≤ n →
      2 * TauCeti.hyperbolicDist (g^[n] z) 0 ≤ Real.log (n : ℝ) + M_tail := by
    intro n hn
    have hsp : TauCeti.hyperbolicDist (g^[n] z) (g^[n] z₀) ≤ TauCeti.hyperbolicDist z z₀ := by
      have hdiff_n : ∀ m : ℕ, DifferentiableOn ℂ (g^[m]) (ball 0 1) := fun m ↦ by
        induction m with
        | zero => exact differentiableOn_id
        | succ k ih => rw [Function.iterate_succ']; exact hg.comp ih (hmaps.iterate k)
      exact TauCeti.hyperbolicDist_map_le (hdiff_n n) (hmaps.iterate n) hz hz₀
    have htri1 := TauCeti.hyperbolicDist_triangle
      (hmaps.iterate n hz) (mem_ball_self one_pos) (hmaps.iterate n hz₀)
    have htri2 := TauCeti.hyperbolicDist_triangle
      (hmaps.iterate n hz₀) (mem_ball_self one_pos) (hmaps.iterate N hz₀)
    have hsteps := hyperbolicDist_iterate_le_sum_steps hmaps hz₀ hn
    have h2steps : 2 * ∑ k ∈ Finset.Ico N n, TauCeti.hyperbolicDist (g^[k + 1] z₀) (g^[k] z₀) ≤
        Real.log (n : ℝ) + S := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.Ico N n, 2 * TauCeti.hyperbolicDist (g^[k + 1] z₀) (g^[k] z₀)
          ≤ ∑ k ∈ Finset.Ico N n, (1 / (k : ℝ) + max C 0 / (k : ℝ) ^ r) :=
            Finset.sum_le_sum fun k hk ↦ hN_step k (Finset.mem_Ico.mp hk).1
        _ = (∑ k ∈ Finset.Ico N n, (1 : ℝ) / (k : ℝ)) +
            max C 0 * ∑ k ∈ Finset.Ico N n, (1 : ℝ) / (k : ℝ) ^ r := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ ≤ Real.log (n : ℝ) + S := add_le_add (sum_Ico_one_div_le_log hN2 hn)
            (mul_le_mul_of_nonneg_left
              (hsum_r.sum_le_tsum (Finset.Ico N n) fun k _ ↦ by positivity)
              (le_max_right C 0))
    linarith
  set M_init : ℝ := (Finset.Ico 1 N).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    fun n ↦ 2 * TauCeti.hyperbolicDist (g^[n] z) 0 - Real.log (n : ℝ)
  refine ⟨max M_tail M_init, fun n hn1 ↦ ?_⟩
  rcases le_or_gt N n with hNn | hlt
  · linarith [htail n hNn, le_max_left M_tail M_init]
  · have hmem : n ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hn1, hlt⟩
    have hle : 2 * TauCeti.hyperbolicDist (g^[n] z) 0 - Real.log (n : ℝ) ≤ M_init :=
      Finset.le_sup' (f := fun k ↦ 2 * TauCeti.hyperbolicDist (g^[k] z) 0 - Real.log (k : ℝ)) hmem
    linarith [le_max_right M_tail M_init]

/-- **Inverse-linear lower bound on `1 - ‖g^[n] z‖` from slow hyperbolic steps**: if
`2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤ 1 / n + C / n ^ r` eventually with `r > 1`,
then for every `z ∈ ball 0 1` there exists `c > 0` such that `c / n ≤ 1 - ‖g^[n] z‖` for all
`n ≥ 1`. -/
theorem one_div_le_one_sub_norm_iterate_of_step_bound {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {C r : ℝ} (hr : 1 < r)
    (hstep : ∀ᶠ n : ℕ in atTop,
      2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤
        1 / (n : ℝ) + C / (n : ℝ) ^ r)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c / (n : ℝ) ≤ 1 - ‖g^[n] z‖ := by
  obtain ⟨M, hM⟩ := two_mul_hyperbolicDist_zero_le_of_step_bound hg hmaps hz₀ hr hstep hz
  refine ⟨Real.exp (-M), Real.exp_pos (-M), fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set w : ℂ := g^[n] z
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n hz)
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  have hle := hM n hn1
  rw [TauCeti.hyperbolicDist_zero_right, two_mul_artanh_eq_log (norm_nonneg w) hw_lt] at hle
  have hexp : (1 + ‖w‖) / (1 - ‖w‖) ≤ (n : ℝ) * Real.exp M := by
    calc (1 + ‖w‖) / (1 - ‖w‖)
        = Real.exp (Real.log ((1 + ‖w‖) / (1 - ‖w‖))) :=
          (Real.exp_log (div_pos (by linarith [norm_nonneg w]) h1w_pos)).symm
      _ ≤ Real.exp (Real.log (n : ℝ) + M) := Real.exp_le_exp.mpr hle
      _ = (n : ℝ) * Real.exp M := by rw [Real.exp_add, Real.exp_log hn_pos]
  have h1_le : 1 / (1 - ‖w‖) ≤ (n : ℝ) * Real.exp M :=
    (div_le_div_of_nonneg_right (by linarith [norm_nonneg w]) h1w_pos.le).trans hexp
  rw [div_le_iff₀ hn_pos, Real.exp_neg]
  have h2 := (div_le_iff₀ h1w_pos).mp h1_le
  have h3 : (Real.exp M)⁻¹ ≤ (n : ℝ) * (1 - ‖w‖) := by
    rw [inv_le_comm₀ (Real.exp_pos M) (mul_pos hn_pos h1w_pos)]
    have h4 : (n : ℝ) * (1 - ‖w‖) * Real.exp M ≥ 1 := by linarith
    exact (inv_le_iff_one_le_mul₀ (mul_pos hn_pos h1w_pos)).mpr (by linarith)
  linarith

/-- **Divergence of `∑ (1 - ‖g^[n] z‖)` from slow hyperbolic steps**: under the step bound
`2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤ 1 / n + C / n ^ r` (`r > 1`), the series
`∑ (1 - ‖g^[n] z‖)` diverges for every `z ∈ ball 0 1`. -/
theorem not_summable_one_sub_norm_iterate_of_step_bound {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {C r : ℝ} (hr : 1 < r)
    (hstep : ∀ᶠ n : ℕ in atTop,
      2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤
        1 / (n : ℝ) + C / (n : ℝ) ^ r)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ¬ Summable (fun n : ℕ ↦ 1 - ‖g^[n] z‖) := by
  intro hsum
  obtain ⟨c, hc, hle⟩ := one_div_le_one_sub_norm_iterate_of_step_bound hg hmaps hz₀ hr hstep hz
  have hsum_div : Summable (fun n : ℕ ↦ c * (1 / (n : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le]
    · rw [mul_one_div]; exact hle n (Nat.pos_of_ne_zero hn0)
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    have := hsum_div.mul_left c⁻¹
    simpa [hc.ne'] using this
  exact Real.not_summable_one_div_natCast hharm

end SlowStepLowerBound

/-! ### Section 4: Hyperbolic Harnack Ratio for the Poisson Kernel & Poisson Integrals -/

section PoissonHyperbolic

private lemma norm_one_sub_conj_mul_eq_norm_sub {w ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖(1 : ℂ) - starRingEnd ℂ w * ζ‖ = ‖ζ - w‖ := by
  have hζc : ζ * starRingEnd ℂ ζ = 1 := by rw [Complex.mul_conj', hζ]; norm_num
  have heq : (1 : ℂ) - starRingEnd ℂ w * ζ = ζ * starRingEnd ℂ (ζ - w) := by
    rw [map_sub, mul_sub]; linear_combination -hζc
  rw [heq, norm_mul, hζ, one_mul, Complex.norm_conj]

/-- **Exact Möbius ratio identity for the unit-disc Poisson kernel**: for `z, w ∈ ball 0 1` and
`ζ ∈ sphere 0 1`, `P_z(ζ) / P_w(ζ) = P_a(σ)` where `a = (z - w) / (1 - conj w * z)` and
`σ = (ζ - w) / (1 - conj w * ζ)`. -/
theorem poissonKernel_div_eq_poissonKernel_moebius {z w ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    poissonKernel 0 z ζ / poissonKernel 0 w ζ =
      poissonKernel 0 ((z - w) / (1 - starRingEnd ℂ w * z))
        ((ζ - w) / (1 - starRingEnd ℂ w * ζ)) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1wz : (1 : ℂ) - starRingEnd ℂ w * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hw
  have h1wζ : (1 : ℂ) - starRingEnd ℂ w * ζ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ1.le hw1
  have hζw : ζ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hζ1]
  have hζz : ζ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hζ1]
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1
  have hnorm_1wζ : ‖(1 : ℂ) - starRingEnd ℂ w * ζ‖ = ‖ζ - w‖ :=
    norm_one_sub_conj_mul_eq_norm_sub hζ1
  set a : ℂ := (z - w) / (1 - starRingEnd ℂ w * z)
  set σ : ℂ := (ζ - w) / (1 - starRingEnd ℂ w * ζ)
  have hσ_norm : ‖σ‖ = 1 := by
    rw [norm_div, hnorm_1wζ, div_self (norm_ne_zero_iff.mpr hζw)]
  have hσ_sub_a : σ - a =
      (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (ζ - z)) /
        ((1 - starRingEnd ℂ w * ζ) * (1 - starRingEnd ℂ w * z)) := by
    dsimp only [σ, a]
    rw [div_sub_div _ _ h1wζ h1wz]
    congr 1
    have hwc : w * starRingEnd ℂ w = ((‖w‖ : ℂ) ^ 2) := Complex.mul_conj' w
    push_cast
    linear_combination (z - ζ) * hwc
  have hnum_a : 1 - ‖a‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖(1 : ℂ) - starRingEnd ℂ w * z‖ ^ 2 := by
    have hden_pos : 0 < ‖(1 : ℂ) - starRingEnd ℂ w * z‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr h1wz) 2
    rw [show ‖a‖ ^ 2 = ‖z - w‖ ^ 2 / ‖(1 : ℂ) - starRingEnd ℂ w * z‖ ^ 2 by
        dsimp only [a]; rw [norm_div, div_pow],
      one_sub_div hden_pos.ne', TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w]
  have hden_σa : ‖σ - a‖ ^ 2 =
      (1 - ‖w‖ ^ 2) ^ 2 * ‖ζ - z‖ ^ 2 /
        (‖ζ - w‖ ^ 2 * ‖(1 : ℂ) - starRingEnd ℂ w * z‖ ^ 2) := by
    rw [hσ_sub_a, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1w_pos.le, hnorm_1wζ, div_pow, mul_pow, mul_pow]
  simp only [poissonKernel_def, sub_zero, hζ1, hσ_norm, one_pow]
  rw [hnum_a, hden_σa]
  have hne1 : ‖(1 : ℂ) - starRingEnd ℂ w * z‖ ≠ 0 := norm_ne_zero_iff.mpr h1wz
  have hne2 : ‖ζ - w‖ ≠ 0 := norm_ne_zero_iff.mpr hζw
  have hne3 : ‖ζ - z‖ ≠ 0 := norm_ne_zero_iff.mpr hζz
  set d1 : ℝ := ‖(1 : ℂ) - starRingEnd ℂ w * z‖
  field_simp [h1w_pos.ne', hne1, hne2, hne3]

/-- **Lower hyperbolic Harnack inequality for the Poisson kernel**: for `z, w ∈ ball 0 1` and
`ζ ∈ sphere 0 1`, `exp (-2 d(z, w)) * P_w(ζ) ≤ P_z(ζ)`. -/
theorem exp_neg_two_mul_hyperbolicDist_mul_poissonKernel_le {z w ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    Real.exp (-(2 * TauCeti.hyperbolicDist z w)) * poissonKernel 0 w ζ ≤ poissonKernel 0 z ζ := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hζw : ζ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hζ1]
  have hPw_pos : 0 < poissonKernel 0 w ζ := by
    rw [poissonKernel_def, sub_zero, sub_zero, hζ1, one_pow]
    exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1)
      (pow_pos (norm_pos_iff.mpr hζw) 2)
  rw [← le_div_iff₀ hPw_pos, poissonKernel_div_eq_poissonKernel_moebius hz hw hζ]
  set a : ℂ := (z - w) / (1 - starRingEnd ℂ w * z)
  set σ : ℂ := (ζ - w) / (1 - starRingEnd ℂ w * ζ)
  have hσ_norm : ‖σ‖ = 1 := by
    rw [norm_div, norm_one_sub_conj_mul_eq_norm_sub hζ1, div_self (norm_ne_zero_iff.mpr hζw)]
  have ha_eq : ‖a‖ = TauCeti.pseudoHyperbolicExpr z w := (TauCeti.pseudoHyperbolicExpr_def z w).symm
  have ha_lt : ‖a‖ < 1 := ha_eq ▸ TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hw
  rw [TauCeti.hyperbolicDist_def, ← ha_eq, exp_neg_two_mul_artanh (norm_nonneg a) ha_lt,
    poissonKernel_def, sub_zero, sub_zero, hσ_norm, one_pow]
  have htri : ‖σ - a‖ ≤ 1 + ‖a‖ := by
    calc ‖σ - a‖ ≤ ‖σ‖ + ‖a‖ := norm_sub_le σ a
      _ = 1 + ‖a‖ := by rw [hσ_norm]
  have hσa_pos : 0 < ‖σ - a‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hσ_norm])
  have hsq : ‖σ - a‖ ^ 2 ≤ (1 + ‖a‖) ^ 2 := (sq_le_sq₀ hσa_pos.le (by positivity)).mpr htri
  rw [div_le_div_iff₀ (by positivity) (pow_pos hσa_pos 2)]
  nlinarith [sub_pos.mpr ha_lt]

/-- **Upper hyperbolic Harnack inequality for the Poisson kernel**: for `z, w ∈ ball 0 1` and
`ζ ∈ sphere 0 1`, `P_z(ζ) ≤ exp (2 d(z, w)) * P_w(ζ)`. -/
theorem poissonKernel_le_exp_two_mul_hyperbolicDist_mul {z w ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    poissonKernel 0 z ζ ≤ Real.exp (2 * TauCeti.hyperbolicDist z w) * poissonKernel 0 w ζ := by
  have hlow := exp_neg_two_mul_hyperbolicDist_mul_poissonKernel_le hw hz hζ
  rw [TauCeti.hyperbolicDist_comm] at hlow
  have hmul := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (2 * TauCeti.hyperbolicDist z w)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- **Pointwise hyperbolic oscillation bound for the Poisson kernel**: for `z, w ∈ ball 0 1` and
`ζ ∈ sphere 0 1`, `|P_z(ζ) - P_w(ζ)| ≤ (exp (2 d(z, w)) - 1) * P_w(ζ)`. -/
theorem abs_poissonKernel_sub_le {z w ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    |poissonKernel 0 z ζ - poissonKernel 0 w ζ| ≤
      (Real.exp (2 * TauCeti.hyperbolicDist z w) - 1) * poissonKernel 0 w ζ := by
  have hhi := poissonKernel_le_exp_two_mul_hyperbolicDist_mul hz hw hζ
  have hlo := exp_neg_two_mul_hyperbolicDist_mul_poissonKernel_le hz hw hζ
  have hPw_nn : 0 ≤ poissonKernel 0 w ζ :=
    TauCeti.poissonKernel_nonneg (by
      rw [sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp hζ]
      exact (mem_ball_zero_iff.mp hw).le)
  have hd_nn : 0 ≤ 2 * TauCeti.hyperbolicDist z w :=
    mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg z w)
  have hsym : 1 - Real.exp (-(2 * TauCeti.hyperbolicDist z w)) ≤
      Real.exp (2 * TauCeti.hyperbolicDist z w) - 1 := by
    have h1 : Real.exp (-(2 * TauCeti.hyperbolicDist z w)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 0 ≤ Real.exp (2 * TauCeti.hyperbolicDist z w) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp hd_nn)
    have hid : 1 - Real.exp (-(2 * TauCeti.hyperbolicDist z w)) =
        Real.exp (-(2 * TauCeti.hyperbolicDist z w)) *
          (Real.exp (2 * TauCeti.hyperbolicDist z w) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hid]
    exact mul_le_of_le_one_left h2 h1
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · calc poissonKernel 0 w ζ - poissonKernel 0 z ζ
        ≤ (1 - Real.exp (-(2 * TauCeti.hyperbolicDist z w))) * poissonKernel 0 w ζ := by linarith
      _ ≤ (Real.exp (2 * TauCeti.hyperbolicDist z w) - 1) * poissonKernel 0 w ζ :=
          mul_le_mul_of_nonneg_right hsym hPw_nn

private lemma integral_unitCircleMeasure_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ ζ, f ζ ∂unitCircleMeasure = Real.circleAverage f 0 1 := by
  rw [integral_unitCircleMeasure_eq, Real.circleAverage_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ congrArg f (unitCircleParam_eq_circleMap θ)

/-- The unit-disc Poisson kernel integrates to `1` against `Complex.unitCircleMeasure` for every
`z ∈ ball 0 1`. -/
theorem integral_poissonKernel_unitCircleMeasure {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ ζ, poissonKernel 0 z ζ ∂unitCircleMeasure = 1 := by
  rw [integral_unitCircleMeasure_eq_circleAverage]
  exact TauCeti.circleAverage_poissonKernel (by simpa using hz)

private lemma integrable_poissonKernel_mul {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {φ : ℂ → ℝ} (hφm : AEStronglyMeasurable φ unitCircleMeasure) {M : ℝ}
    (hφb : ∀ᵐ ζ ∂unitCircleMeasure, |φ ζ| ≤ M) :
    Integrable (fun ζ ↦ poissonKernel 0 z ζ * φ ζ) unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hK_cont : ContinuousOn (poissonKernel 0 z) unitCircleSet :=
    TauCeti.continuousOn_poissonKernel fun hmem ↦
      (mem_ball_zero_iff.mp hz).ne (mem_unitCircleSet_iff.mp hmem)
  obtain ⟨K, hK⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
  have hK_meas : AEStronglyMeasurable (poissonKernel 0 z) unitCircleMeasure := by
    rw [aestronglyMeasurable_unitCircleMeasure_iff]
    exact (hK_cont.comp continuous_unitCircleParam.continuousOn
      (fun θ _ ↦ unitCircleParam_mem_unitCircleSet θ)).aestronglyMeasurable measurableSet_Ioc
  refine Integrable.mono' (integrable_const (max K 0 * max M 0)) (hK_meas.mul hφm) ?_
  filter_upwards [ae_mem_unitCircleSet, hφb] with ζ hζ hφζ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hK ζ hζ).trans (le_max_left K 0)) (hφζ.trans (le_max_left M 0))
    (abs_nonneg _) (le_max_right K 0)

/-- **Hyperbolic oscillation bound for bounded Poisson integrals (`unitCircleMeasure`)**: for any
`AEStronglyMeasurable` `φ : ℂ → ℝ` with `|φ ζ| ≤ M` `unitCircleMeasure`-a.e.,
`|(∫ P_z φ) - (∫ P_w φ)| ≤ M * (exp (2 d(z, w)) - 1)` for all `z, w ∈ ball 0 1`. -/
theorem abs_integral_poissonKernel_mul_sub_le {φ : ℂ → ℝ}
    (hφm : AEStronglyMeasurable φ unitCircleMeasure) {M : ℝ}
    (hφb : ∀ᵐ ζ ∂unitCircleMeasure, |φ ζ| ≤ M)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    |(∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure) -
        (∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure)| ≤
      M * (Real.exp (2 * TauCeti.hyperbolicDist z w) - 1) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hiz := integrable_poissonKernel_mul hz hφm hφb
  have hiw := integrable_poissonKernel_mul hw hφm hφb
  have hiK : Integrable (poissonKernel 0 w) unitCircleMeasure := by
    simpa only [mul_one] using integrable_poissonKernel_mul hw aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ show |(1 : ℝ)| ≤ 1 by norm_num)
  rw [← integral_sub hiz hiw]
  calc |∫ ζ, (poissonKernel 0 z ζ * φ ζ - poissonKernel 0 w ζ * φ ζ) ∂unitCircleMeasure|
      ≤ ∫ ζ, |poissonKernel 0 z ζ * φ ζ - poissonKernel 0 w ζ * φ ζ| ∂unitCircleMeasure :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ζ, (M * (Real.exp (2 * TauCeti.hyperbolicDist z w) - 1)) * poissonKernel 0 w ζ
          ∂unitCircleMeasure := by
        refine integral_mono_ae (hiz.sub hiw).abs (hiK.const_mul _) ?_
        filter_upwards [ae_mem_unitCircleSet, hφb] with ζ hζ hφζ
        rw [← sub_mul, abs_mul]
        have hM_nn : 0 ≤ M := (abs_nonneg _).trans hφζ
        have hosc := abs_poissonKernel_sub_le hz hw hζ
        have hmul := mul_le_mul hosc hφζ (abs_nonneg _)
          (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp
            (mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg z w))))
            (TauCeti.poissonKernel_nonneg (by
              rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hζ]
              exact (mem_ball_zero_iff.mp hw).le)))
        linarith
    _ = M * (Real.exp (2 * TauCeti.hyperbolicDist z w) - 1) := by
        rw [integral_const_mul, integral_poissonKernel_unitCircleMeasure hw, mul_one]

/-- **Hyperbolic oscillation bound for `TauCeti.planarPoissonIntegral`** on the unit disc. -/
theorem abs_planarPoissonIntegral_sub_le {φ : ℂ → ℝ} (hφ : CircleIntegrable φ 0 1) {M : ℝ}
    (hφb : ∀ ζ ∈ sphere (0 : ℂ) 1, |φ ζ| ≤ M)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    |TauCeti.planarPoissonIntegral φ 0 1 z - TauCeti.planarPoissonIntegral φ 0 1 w| ≤
      M * (Real.exp (2 * TauCeti.hyperbolicDist z w) - 1) := by
  have hφ_int : Integrable φ unitCircleMeasure := by
    rw [integrable_unitCircleMeasure_iff]
    have h1 : IntervalIntegrable (fun θ : ℝ ↦ φ (unitCircleParam θ)) volume 0 (2 * π) := by
      simpa only [CircleIntegrable, unitCircleParam_eq_circleMap] using hφ
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp h1
  have heq : ∀ u : ℂ, TauCeti.planarPoissonIntegral φ 0 1 u =
      ∫ ζ, poissonKernel 0 u ζ * φ ζ ∂unitCircleMeasure := fun u ↦ by
    rw [TauCeti.planarPoissonIntegral_def, integral_unitCircleMeasure_eq_circleAverage]
    rfl
  rw [heq z, heq w]
  exact abs_integral_poissonKernel_mul_sub_le hφ_int.aestronglyMeasurable
    (ae_mem_unitCircleSet.mono fun ζ hζ ↦ hφb ζ hζ) hz hw

/-- If a bounded Poisson integral `u z = ∫ P_z φ ∂unitCircleMeasure` is `g`-invariant on
`ball 0 1` and `TauCeti.hyperbolicDist (g^[n] z) (g^[n] w) → 0`, then `u z = u w`. -/
theorem integral_poissonKernel_mul_eq_of_comp_eq_of_tendsto_zero {g : ℂ → ℂ} {φ : ℂ → ℝ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hφm : AEStronglyMeasurable φ unitCircleMeasure) {M : ℝ}
    (hφb : ∀ᵐ ζ ∂unitCircleMeasure, |φ ζ| ≤ M)
    (hinv : ∀ u ∈ ball (0 : ℂ) 1,
      ∫ ζ, poissonKernel 0 (g u) ζ * φ ζ ∂unitCircleMeasure =
        ∫ ζ, poissonKernel 0 u ζ * φ ζ ∂unitCircleMeasure)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    (hdist : Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)) atTop (𝓝 0)) :
    ∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure =
      ∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure := by
  have hinv_it : ∀ n : ℕ, ∀ u ∈ ball (0 : ℂ) 1,
      ∫ ζ, poissonKernel 0 (g^[n] u) ζ * φ ζ ∂unitCircleMeasure =
        ∫ ζ, poissonKernel 0 u ζ * φ ζ ∂unitCircleMeasure := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply', hinv _ (hmaps.iterate k hu), ih u hu]
  have hle : ∀ n : ℕ,
      |(∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure) -
          (∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure)| ≤
        M * (Real.exp (2 * TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)) - 1) := fun n ↦ by
    rw [← hinv_it n z hz, ← hinv_it n w hw]
    exact abs_integral_poissonKernel_mul_sub_le hφm hφb (hmaps.iterate n hz) (hmaps.iterate n hw)
  have h2 : Tendsto (fun n : ℕ ↦ 2 * TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdist.const_mul 2
  have hlim : Tendsto
      (fun n : ℕ ↦ M * (Real.exp (2 * TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)) - 1))
      atTop (𝓝 0) := by
    have h1 := ((Real.continuous_exp.tendsto 0).comp h2).sub_const 1
    simpa using h1.const_mul M
  have hzero : |(∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure) -
      (∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure)| ≤ 0 :=
    ge_of_tendsto' hlim hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- Every `g`-invariant bounded Poisson integral on `Metric.ball (0 : ℂ) 1` for a doubly parabolic
holomorphic self-map `g` is constant on `ball 0 1`. -/
theorem integral_poissonKernel_mul_const_of_doublyParabolic {g : ℂ → ℂ} {φ : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hdp : HasCowenType g .doublyParabolic)
    (hφm : AEStronglyMeasurable φ unitCircleMeasure) {M : ℝ}
    (hφb : ∀ᵐ ζ ∂unitCircleMeasure, |φ ζ| ≤ M)
    (hinv : ∀ u ∈ ball (0 : ℂ) 1,
      ∫ ζ, poissonKernel 0 (g u) ζ * φ ζ ∂unitCircleMeasure =
        ∫ ζ, poissonKernel 0 u ζ * φ ζ ∂unitCircleMeasure)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure =
      ∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure :=
  integral_poissonKernel_mul_eq_of_comp_eq_of_tendsto_zero hmaps hφm hφb hinv hz hw
    (hyperbolicDist_iterate_tendsto_zero_of_doublyParabolic hg hmaps hdp hz hw)

/-- Every `g`-invariant bounded Poisson integral on `Metric.ball (0 : ℂ) 1` for a non-automorphism
elliptic holomorphic self-map `g` is constant on `ball 0 1`. -/
theorem integral_poissonKernel_mul_const_of_elliptic {g : ℂ → ℂ} {φ : ℂ → ℝ}
    (hell : HasCowenType g .elliptic) (hnot : ¬ IsEllipticAut g)
    (hφm : AEStronglyMeasurable φ unitCircleMeasure) {M : ℝ}
    (hφb : ∀ᵐ ζ ∂unitCircleMeasure, |φ ζ| ≤ M)
    (hinv : ∀ u ∈ ball (0 : ℂ) 1,
      ∫ ζ, poissonKernel 0 (g u) ζ * φ ζ ∂unitCircleMeasure =
        ∫ ζ, poissonKernel 0 u ζ * φ ζ ∂unitCircleMeasure)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure =
      ∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure :=
  integral_poissonKernel_mul_eq_of_comp_eq_of_tendsto_zero
    (hasCowenType_elliptic_iff.mp hell).2.1 hφm hφb hinv hz hw
    (hyperbolicDist_iterate_tendsto_zero_of_elliptic hell hnot hz hw)

end PoissonHyperbolic

/-! ### Section 5: Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma doublyParabolic_witness_diff_maps :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z) / (3 - z)) (ball 0 1) ∧
      MapsTo (fun z : ℂ ↦ (1 + z) / (3 - z)) (ball 0 1) (ball 0 1) := by
  have h3z : ∀ z ∈ ball (0 : ℂ) 1, (3 : ℂ) - z ≠ 0 := fun z hz h0 ↦ by
    have h1 := mem_ball_zero_iff.mp hz; rw [(sub_eq_zero.mp h0).symm] at h1; norm_num at h1
  refine ⟨((differentiableOn_const 1).add differentiableOn_id).div
    ((differentiableOn_const 3).sub differentiableOn_id) h3z, fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (h3z z hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have hz_sq : z.re * z.re + z.im * z.im < 1 := by
    simpa [Complex.sq_norm, Complex.normSq_apply] using
      (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_ball_zero_iff.mp hz)
  simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, zero_add]
  rw [show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num]
  nlinarith [sq_nonneg z.im]

private lemma hyperbolic_witness_diff_maps :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + 3 * z) / (3 + z)) (ball 0 1) ∧
      MapsTo (fun z : ℂ ↦ (1 + 3 * z) / (3 + z)) (ball 0 1) (ball 0 1) := by
  have h3z : ∀ z ∈ ball (0 : ℂ) 1, (3 : ℂ) + z ≠ 0 := fun z hz h0 ↦ by
    have h1 := mem_ball_zero_iff.mp hz; rw [eq_neg_of_add_eq_zero_right h0] at h1; norm_num at h1
  refine ⟨((differentiableOn_const 1).add ((differentiableOn_const 3).mul differentiableOn_id)).div
    ((differentiableOn_const 3).add differentiableOn_id) h3z, fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (h3z z hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have hz_sq : z.re * z.re + z.im * z.im < 1 := by
    simpa [Complex.sq_norm, Complex.normSq_apply] using
      (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_ball_zero_iff.mp hz)
  simp only [add_re, add_im, mul_re, mul_im, one_re, one_im, zero_add]
  rw [show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num]
  nlinarith

/-- Positive witness for pairwise hyperbolic contraction: the doubly parabolic map
`z ↦ (1 + z) / (3 - z)` contracts all pairs in `ball 0 1` to zero hyperbolic distance. -/
theorem hyperbolicDist_iterate_tendsto_zero_doublyParabolic_witness {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist
      ((fun u : ℂ ↦ (1 + u) / (3 - u))^[n] z) ((fun u : ℂ ↦ (1 + u) / (3 - u))^[n] w))
      atTop (𝓝 0) :=
  hyperbolicDist_iterate_tendsto_zero_of_doublyParabolic doublyParabolic_witness_diff_maps.1
    doublyParabolic_witness_diff_maps.2 hasCowenType_doublyParabolic_witness hz hw

/-- Sharpness witness for elliptic pairwise contraction: the identity map has elliptic Cowen type
yet does not contract distinct points in `ball 0 1` to zero hyperbolic distance. -/
theorem not_hyperbolicDist_iterate_tendsto_zero_id :
    HasCowenType (id : ℂ → ℂ) .elliptic ∧
      ¬ Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist ((id : ℂ → ℂ)^[n] 0) ((id : ℂ → ℂ)^[n] (1 / 2)))
        atTop (𝓝 0) := by
  refine ⟨hasCowenType_elliptic_iff.mpr
    ⟨differentiableOn_id, mapsTo_id _, 0, mem_ball_self one_pos, rfl⟩, fun ht ↦ ?_⟩
  have hconst : (fun n : ℕ ↦ TauCeti.hyperbolicDist ((id : ℂ → ℂ)^[n] 0)
      ((id : ℂ → ℂ)^[n] (1 / 2))) = fun _ ↦ Real.artanh (1 / 2) := by
    ext n
    simp only [Function.iterate_id, id_eq, TauCeti.hyperbolicDist_comm 0 (1 / 2),
      TauCeti.hyperbolicDist_zero_right]
    norm_num
  rw [hconst] at ht
  have heq : Real.artanh (1 / 2) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  have hpos : 0 < Real.artanh (1 / 2) := Real.artanh_pos ⟨by norm_num, by norm_num⟩
  linarith

/-- Positive witness for hyperbolic radial summability: `g z = (1 + 3 * z) / (3 + z)` satisfies
`Summable (fun n ↦ 1 - ‖g^[n] z‖)` for every `z ∈ ball 0 1`. -/
theorem summable_one_sub_norm_iterate_hyperbolic_witness {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ 1 - ‖(fun u : ℂ ↦ (1 + 3 * u) / (3 + u))^[n] z‖) :=
  summable_one_sub_norm_iterate_of_hyperbolic hyperbolic_witness_diff_maps.1
    hyperbolic_witness_diff_maps.2 hasCowenType_hyperbolic_witness hz

/-- Positive witness for the slow-step criterion and sharpness witness against summability in the
doubly parabolic regime: `g z = (1 + z) / (3 - z)` has orbit `g^[n] 0 = n / (n + 2)` with
hyperbolic step `≤ 1 / n`, so `∑ (1 - ‖g^[n] z‖)` diverges for every `z ∈ ball 0 1`. -/
theorem not_summable_one_sub_norm_iterate_doublyParabolic_witness
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ¬ Summable (fun n : ℕ ↦ 1 - ‖(fun u : ℂ ↦ (1 + u) / (3 - u))^[n] z‖) := by
  let g : ℂ → ℂ := fun u ↦ (1 + u) / (3 - u)
  have hgn : ∀ n : ℕ, g^[n] 0 = (((n : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [g]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      have hnum : (1 : ℝ) + (k : ℝ) / ((k : ℝ) + 2) = 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        rw [one_add_div hk2]; ring
      have hden : (3 : ℝ) - (k : ℝ) / ((k : ℝ) + 2) = 2 * ((k : ℝ) + 3) / ((k : ℝ) + 2) := by
        rw [sub_div' hk2]; ring
      have hreal : (1 + (k : ℝ) / ((k : ℝ) + 2)) / (3 - (k : ℝ) / ((k : ℝ) + 2)) =
          ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
        rw [hnum, hden, div_div_div_cancel_right₀ hk2, mul_div_mul_left _ _ two_ne_zero]
      have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
      push_cast at hcast ⊢
      simpa only [show (k : ℂ) + 1 + 2 = (k : ℂ) + 3 by ring] using hcast
  have hstep : ∀ᶠ n : ℕ in atTop,
      2 * TauCeti.hyperbolicDist (g^[n + 1] 0) (g^[n] 0) ≤
        1 / (n : ℝ) + (0 : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have hgn_eq : g^[n] 0 = (((n : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) := hgn n
    have hgn1_eq : g^[n + 1] 0 = ((((n : ℝ) + 1) / ((n : ℝ) + 3) : ℝ) : ℂ) := by
      rw [hgn]; push_cast; ring
    have hph : TauCeti.pseudoHyperbolicExpr (g^[n + 1] 0) (g^[n] 0) =
        1 / (2 * (n : ℝ) + 3) := by
      rw [TauCeti.pseudoHyperbolicExpr_def, hgn_eq, hgn1_eq, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_div, Complex.norm_real]
      have hnum : ((n : ℝ) + 1) / ((n : ℝ) + 3) - (n : ℝ) / ((n : ℝ) + 2) =
          2 / (((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
        rw [div_sub_div _ _ hn3 hn2]; ring
      have hden : 1 - (n : ℝ) / ((n : ℝ) + 2) * (((n : ℝ) + 1) / ((n : ℝ) + 3)) =
          (2 * (2 * (n : ℝ) + 3)) / (((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
        rw [div_mul_div_comm, mul_comm ((n : ℝ) + 2), one_sub_div (mul_ne_zero hn3 hn2)]
        ring
      have hreal : (((n : ℝ) + 1) / ((n : ℝ) + 3) - (n : ℝ) / ((n : ℝ) + 2)) /
          (1 - (n : ℝ) / ((n : ℝ) + 2) * (((n : ℝ) + 1) / ((n : ℝ) + 3))) =
          1 / (2 * (n : ℝ) + 3) := by
        rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hn3 hn2),
          show (2 : ℝ) / (2 * (2 * (n : ℝ) + 3)) = (2 * 1) / (2 * (2 * (n : ℝ) + 3)) by ring,
          mul_div_mul_left _ _ two_ne_zero]
      rw [hreal, Real.norm_of_nonneg (by positivity)]
    have hlt1 : (1 : ℝ) / (2 * (n : ℝ) + 3) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    rw [TauCeti.hyperbolicDist_def, hph, two_mul_artanh_eq_log (by positivity) hlt1]
    have hratio : (1 + 1 / (2 * (n : ℝ) + 3)) / (1 - 1 / (2 * (n : ℝ) + 3)) =
        ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      rw [one_add_div h2n3, one_sub_div h2n3, div_div_div_cancel_right₀ h2n3,
        show 2 * (n : ℝ) + 3 + 1 = 2 * ((n : ℝ) + 2) by ring,
        show 2 * (n : ℝ) + 3 - 1 = 2 * ((n : ℝ) + 1) by ring,
        mul_div_mul_left _ _ two_ne_zero]
    rw [hratio, zero_div, add_zero]
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) by
      positivity)
    have hsub1 : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      rw [div_sub_one hn1]; ring
    rw [hsub1] at hlog
    exact hlog.trans (one_div_le_one_div_of_le hn_pos (by linarith))
  exact not_summable_one_sub_norm_iterate_of_step_bound doublyParabolic_witness_diff_maps.1
    doublyParabolic_witness_diff_maps.2 (mem_ball_self one_pos) (by norm_num) hstep hz

end Witnesses

end Complex
