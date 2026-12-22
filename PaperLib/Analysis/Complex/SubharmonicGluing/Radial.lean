/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SubharmonicGluing.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radial Subharmonicity, Logarithmic Convexity, and Removable Singularities

Planar Laplacian characterizations of `C²` subharmonic functions on `ℂ`, removable isolated
singularities for continuous plurisubharmonic functions on complex normed spaces, radial Laplacian
criteria on annuli, discs, and `ℂ`, and logarithmic convexity criteria for functions of
`Real.log ‖z‖`.

## Main declarations

* `Complex.four_mul_re_leviForm_eq_laplacian`,
  `Complex.re_leviForm_diag_eq_norm_sq_mul_laplacian_div_four`,
  `Complex.isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn`: exact planar bridge between
  `TauCeti.leviForm` and the Laplacian `Δ`.
* `Complex.laplacian_comp_norm_complex_eq`, `Complex.re_leviForm_comp_norm_eq`,
  `Complex.laplacian_comp_log_norm_complex_eq`: radial and log-radial Laplacian formulas on `ℂ`.
* `Complex.isPlurisubharmonicOn_of_continuousOn_sdiff_singleton`: removable isolated singularity
  for continuous plurisubharmonic functions on arbitrary complex normed spaces.
* `Complex.isPlurisubharmonicOn_radial_of_laplacian_nonneg_annulus`,
  `Complex.isPlurisubharmonicOn_radial_of_laplacian_nonneg_ball`,
  `Complex.isPlurisubharmonicOn_radial_of_laplacian_nonneg`: radial `C²` Laplacian criterion.
* `Complex.isPlurisubharmonicOn_comp_log_norm_of_convexOn_Ici`,
  `Complex.isPlurisubharmonicOn_comp_log_norm_of_convexOn_univ`,
  `Complex.isPlurisubharmonicOn_comp_log_norm_of_convexOn_univ_tendsto_bot`: convex and monotone
  functions of `Real.log ‖z‖`.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace Complex

private lemma upperSemicontinuousOn_add_coe_radial {X : Type*} [TopologicalSpace X]
    {u : X → EReal} {f : X → ℝ} {S : Set X} (hu : UpperSemicontinuousOn u S)
    (hf : ContinuousOn f S) :
    UpperSemicontinuousOn (fun x ↦ u x + (f x : EReal)) S :=
  hu.add' ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hf).upperSemicontinuousOn
    fun _ _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- On `ℂ`, four times the real diagonal of the Levi form in direction `v` equals
`‖v‖ ^ 2 * Δ u z` at any `C²` point `z`. -/
theorem four_mul_re_leviForm_eq_laplacian {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    4 * (TauCeti.leviForm u z v v).re = ‖v‖ ^ 2 * Δ u z := by
  let H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) z
  have hre : 4 * (TauCeti.leviForm u z v v).re = H v v + H (I • v) (I • v) := by
    rw [TauCeti.re_leviForm_apply]; change 4 * ((H v v + H (I • v) (I • v)) / 4) = _; ring
  have h1 := congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane u) z
  have hΔ : Δ u z = H 1 1 + H I I := by
    rw [h1, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    rfl
  rw [hre, hΔ]
  by_cases hv : v = 0
  · subst hv; simp
  · have hH_symm : ∀ a b : ℂ, H a b = H b a := hu.isSymmSndFDerivAt (by simp)
    have hv_eq : v = v.re • (1 : ℂ) + v.im • I := by
      apply Complex.ext <;> simp
    have hIv_eq : I • v = (-v.im) • (1 : ℂ) + v.re • I := by
      apply Complex.ext <;> simp
    have h_expand (a b : ℝ) :
        H (a • (1 : ℂ) + b • I) (a • (1 : ℂ) + b • I) =
          a ^ 2 * H 1 1 + 2 * a * b * H 1 I + b ^ 2 * H I I := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hH_symm I 1]
      ring
    have h_lhs : H v v + H (I • v) (I • v) =
        H (v.re • (1 : ℂ) + v.im • I) (v.re • (1 : ℂ) + v.im • I) +
          H ((-v.im) • (1 : ℂ) + v.re • I) ((-v.im) • (1 : ℂ) + v.re • I) := by
      rw [← hv_eq, ← hIv_eq]
    rw [h_lhs, h_expand v.re v.im, h_expand (-v.im) v.re, Complex.sq_norm, Complex.normSq_apply]
    ring

/-- On `ℂ`, `(TauCeti.leviForm u z v v).re = ‖v‖ ^ 2 * Δ u z / 4` at any `C²` point `z`. -/
theorem re_leviForm_diag_eq_norm_sq_mul_laplacian_div_four {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    (TauCeti.leviForm u z v v).re = ‖v‖ ^ 2 * Δ u z / 4 := by
  linarith [four_mul_re_leviForm_eq_laplacian hu v]

/-- On `ℂ`, a `C²` function `u : ℂ → ℝ` on an open set `U` is plurisubharmonic on `U` if and only
if `0 ≤ Δ u z` for every `z ∈ U`. -/
theorem isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U ↔ ∀ z ∈ U, 0 ≤ Δ u z := by
  rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hu]
  constructor
  · intro h z hz
    have h1 := h z hz 1
    rw [re_leviForm_diag_eq_norm_sq_mul_laplacian_div_four (hu.contDiffAt (hU.mem_nhds hz)) 1,
      norm_one, one_pow, one_mul] at h1
    linarith
  · intro h z hz v
    rw [re_leviForm_diag_eq_norm_sq_mul_laplacian_div_four (hu.contDiffAt (hU.mem_nhds hz)) v]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (h z hz)) (by norm_num)

/-- Planar radial Laplacian formula: if `h : ℝ → ℝ` is `C²` at `‖z‖` with `z ≠ 0`, then
`Δ (fun w : ℂ ↦ h ‖w‖) z = deriv (deriv h) ‖z‖ + deriv h ‖z‖ / ‖z‖`. -/
theorem laplacian_comp_norm_complex_eq {h : ℝ → ℝ} {z : ℂ}
    (hh : ContDiffAt ℝ 2 h ‖z‖) (hz : z ≠ 0) :
    Δ (fun w : ℂ ↦ h ‖w‖) z = deriv (deriv h) ‖z‖ + deriv h ‖z‖ / ‖z‖ := by
  have h1 := hh.laplacian_comp_norm hz
  rw [Complex.finrank_real_complex] at h1
  norm_num at h1
  exact h1

/-- Planar Levi form of a radial function `w ↦ h ‖w‖` at `z ≠ 0` in direction `v`:
`(TauCeti.leviForm (fun w ↦ h ‖w‖) z v v).re =
‖v‖ ^ 2 * (deriv (deriv h) ‖z‖ + deriv h ‖z‖ / ‖z‖) / 4`. -/
theorem re_leviForm_comp_norm_eq {h : ℝ → ℝ} {z : ℂ}
    (hh : ContDiffAt ℝ 2 h ‖z‖) (hz : z ≠ 0) (v : ℂ) :
    (TauCeti.leviForm (fun w ↦ h ‖w‖) z v v).re =
      ‖v‖ ^ 2 * (deriv (deriv h) ‖z‖ + deriv h ‖z‖ / ‖z‖) / 4 := by
  have hcomp : ContDiffAt ℝ 2 (fun w : ℂ ↦ h ‖w‖) z := hh.comp z (contDiffAt_norm ℝ hz)
  rw [re_leviForm_diag_eq_norm_sq_mul_laplacian_div_four hcomp v,
    laplacian_comp_norm_complex_eq hh hz]

/-- Planar log-radial Laplacian formula: if `g : ℝ → ℝ` is `C²` at `Real.log ‖z‖` with `z ≠ 0`,
then `Δ (fun w : ℂ ↦ g (Real.log ‖w‖)) z = deriv (deriv g) (Real.log ‖z‖) / ‖z‖ ^ 2`. -/
theorem laplacian_comp_log_norm_complex_eq {g : ℝ → ℝ} {z : ℂ}
    (hg : ContDiffAt ℝ 2 g (Real.log ‖z‖)) (hz : z ≠ 0) :
    Δ (fun w : ℂ ↦ g (Real.log ‖w‖)) z = deriv (deriv g) (Real.log ‖z‖) / ‖z‖ ^ 2 := by
  have hlog : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w‖) z :=
    (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)
  have h_eq : (fun w : ℂ ↦ g (Real.log ‖w‖)) = g ∘ fun w : ℂ ↦ Real.log ‖w‖ := rfl
  rw [h_eq, ContDiffAt.laplacian_comp (q := fun w : ℂ ↦ Real.log ‖w‖) hg hlog]
  have hΔ : Δ (fun w : ℂ ↦ Real.log ‖w‖) z = 0 := by
    have h1 := TauCeti.laplacian_log_norm_of_ne hz
    rw [Complex.finrank_real_complex] at h1
    simpa using h1
  have hgrad : ‖∇ (fun w : ℂ ↦ Real.log ‖w‖) z‖ = ‖z‖⁻¹ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact TauCeti.norm_fderiv_log_norm_of_ne hz
  rw [hΔ, mul_zero, add_zero, hgrad, inv_pow, div_eq_mul_inv]

/-- **Removable isolated singularity for continuous plurisubharmonic functions.** Let `U` be an
open subset of a complex normed space `V`, `z₀ ∈ U`, and `u : V → ℝ` continuous on `U`. If
`w ↦ (u w : EReal)` is plurisubharmonic on `U \ {z₀}`, then it is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_of_continuousOn_sdiff_singleton {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Set V} (_hU : IsOpen U) {z₀ : V}
    {u : V → ℝ} (hu_cont : ContinuousOn u U)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (U \ {z₀})) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff hu_cont).2 fun z hz v hD ↦ ?_
  let g : ℂ → ℝ := fun ξ ↦ u (z + ξ • v)
  have hg_cont : ContinuousOn g (closedBall 0 1) :=
    hu_cont.comp (by fun_prop : Continuous fun ξ : ℂ ↦ z + ξ • v).continuousOn
      fun ξ hξ ↦ hD (mem_image_of_mem _ hξ)
  obtain ⟨P, hP_cont, hP_c2, hP_levi, hP_sph, hP0⟩ :=
    exists_planarPoissonExtension_unitDisc (hg_cont.mono sphere_subset_closedBall)
  have hdiff_psh : IsPlurisubharmonicOn (fun ξ : ℂ ↦ ((g ξ - P ξ : ℝ) : EReal))
      {ξ : ℂ | ξ ∈ ball (0 : ℂ) 1 ∧ z + ξ • v ≠ z₀} := by
    let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    have hL_eq : ∀ ξ : ℂ, L ξ + z = z + ξ • v := fun ξ ↦ by simp [L, add_comm]
    have hg_psh : IsPlurisubharmonicOn (fun ξ : ℂ ↦ (g ξ : EReal))
        {ξ : ℂ | ξ ∈ ball (0 : ℂ) 1 ∧ z + ξ • v ≠ z₀} := by
      have h1 : IsPlurisubharmonicOn (fun ξ : ℂ ↦ (u (L ξ + z) : EReal))
          {ξ : ℂ | L ξ + z ∈ U \ {z₀}} :=
        hu_psh.comp_continuousLinearMap_add_const L z
      have h2 := h1.mono (U' := {ξ : ℂ | ξ ∈ ball (0 : ℂ) 1 ∧ z + ξ • v ≠ z₀})
        (fun ξ hξ ↦ by
          have hξ' : ξ ∈ ball (0 : ℂ) 1 ∧ z + ξ • v ≠ z₀ := hξ
          change ξ ∈ {w : ℂ | L w + z ∈ U \ {z₀}}
          rw [mem_ofPred_eq, hL_eq]
          exact ⟨hD (mem_image_of_mem _ (ball_subset_closedBall hξ'.1)), hξ'.2⟩)
      simpa only [hL_eq] using h2
    have hnegP_psh : IsPlurisubharmonicOn (fun ξ : ℂ ↦ ((-P ξ : ℝ) : EReal))
        {ξ : ℂ | ξ ∈ ball (0 : ℂ) 1 ∧ z + ξ • v ≠ z₀} := by
      refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg
        (isOpen_ball.inter (isClosed_singleton.preimage
          (by fun_prop : Continuous fun ξ : ℂ ↦ z + ξ • v)).isOpen_compl)
        (hP_c2.neg.mono inter_subset_left)).2 fun w hw d ↦ ?_
      change 0 ≤ (TauCeti.leviForm (-P) w d d).re
      rw [TauCeti.leviForm_neg, hP_levi w hw.1]; simp
    exact (hg_psh.add hnegP_psh).congr fun ξ _ ↦ by
      simp [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg]
  have hmax_le : ∀ ξ ∈ closedBall (0 : ℂ) 1, g ξ - P ξ ≤ 0 := by
    by_cases hv0 : v = 0
    · subst hv0
      intro ξ hξ
      have hg_const : ∀ η : ℂ, g η = u z := fun _ ↦ by simp [g]
      have h_eq_on_sph : ∀ η ∈ sphere (0 : ℂ) 1, P η = u z := fun η hη ↦
        (hP_sph η hη).trans (hg_const η)
      have hmax_P : ∀ η ∈ closedBall (0 : ℂ) 1, P η ≤ u z := by
        have hP_sub : IsPlurisubharmonicOn (fun η : ℂ ↦ (P η : EReal))
            (interior (closedBall (0 : ℂ) 1)) := by
          rw [interior_closedBall (0 : ℂ) one_ne_zero]
          refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hP_c2).2
            fun w hw d ↦ ?_
          rw [hP_levi w hw]; simp
        have h_bd := hP_sub.exists_mem_frontier_forall_le (isCompact_closedBall 0 1)
          (nonempty_closedBall.2 zero_le_one)
          ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
            hP_cont).upperSemicontinuousOn
        obtain ⟨η₀, hη₀_fr, hη₀_max⟩ := h_bd
        have hη₀_sph : η₀ ∈ sphere (0 : ℂ) 1 := by
          rwa [frontier_closedBall (0 : ℂ) one_ne_zero] at hη₀_fr
        intro η hη
        exact EReal.coe_le_coe_iff.1 ((hη₀_max η hη).trans_eq (by
          change ((P η₀ : ℝ) : EReal) = (u z : EReal)
          rw [h_eq_on_sph η₀ hη₀_sph]))
      have hmin_P : ∀ η ∈ closedBall (0 : ℂ) 1, u z ≤ P η := by
        have hnegP_sub : IsPlurisubharmonicOn (fun η : ℂ ↦ ((-P η : ℝ) : EReal))
            (interior (closedBall (0 : ℂ) 1)) := by
          rw [interior_closedBall (0 : ℂ) one_ne_zero]
          refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hP_c2.neg).2
            fun w hw d ↦ ?_
          change 0 ≤ (TauCeti.leviForm (-P) w d d).re
          rw [TauCeti.leviForm_neg, hP_levi w hw]; simp
        have h_bd := hnegP_sub.exists_mem_frontier_forall_le (isCompact_closedBall 0 1)
          (nonempty_closedBall.2 zero_le_one)
          ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
            hP_cont.neg).upperSemicontinuousOn
        obtain ⟨η₀, hη₀_fr, hη₀_max⟩ := h_bd
        have hη₀_sph : η₀ ∈ sphere (0 : ℂ) 1 := by
          rwa [frontier_closedBall (0 : ℂ) one_ne_zero] at hη₀_fr
        intro η hη
        have hle := EReal.coe_le_coe_iff.1
          ((hη₀_max η hη).trans_eq (by
            change ((-P η₀ : ℝ) : EReal) = ((-u z : ℝ) : EReal)
            rw [h_eq_on_sph η₀ hη₀_sph]))
        change -P η ≤ -u z at hle
        linarith
      have hPξ : P ξ = u z := le_antisymm (hmax_P ξ hξ) (hmin_P ξ hξ)
      rw [hg_const ξ, hPξ, sub_self]
    · have hv_mem : ∀ ξ₁ ξ₂ : ℂ, z + ξ₁ • v = z₀ → z + ξ₂ • v = z₀ → ξ₁ = ξ₂ := by
        intro ξ₁ ξ₂ h1 h2
        have hsub : (ξ₁ - ξ₂) • v = 0 := by
          rw [sub_smul]; calc ξ₁ • v - ξ₂ • v = (z + ξ₁ • v) - (z + ξ₂ • v) := by abel
            _ = z₀ - z₀ := by rw [h1, h2]
            _ = 0 := sub_self z₀
        exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hv0)
      by_cases h_hit : ∃ ξstar ∈ ball (0 : ℂ) 1, z + ξstar • v = z₀
      · obtain ⟨ξstar, hξstar_b, hξstar_eq⟩ := h_hit
        have hne_of_ne : ∀ ξ : ℂ, ξ ≠ ξstar → z + ξ • v ≠ z₀ :=
          fun ξ hne heq ↦ hne (hv_mem ξ ξstar heq hξstar_eq)
        have hlog_psh : IsPlurisubharmonicOn
            (fun ξ : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖)) (ball 0 1) :=
          isPlurisubharmonicOn_log_ofReal_norm isOpen_ball
            (differentiableOn_id.sub (differentiableOn_const ξstar))
        have h_eps : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ ξ ∈ closedBall (0 : ℂ) 1,
            ((g ξ - P ξ : ℝ) : EReal) +
              (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖) +
              ((δ * ‖ξ‖ ^ 2 : ℝ) : EReal) ≤
              ((ε * Real.log 2 + δ : ℝ) : EReal) := by
          intro ε hε δ hδ
          let F : ℂ → EReal := fun ξ ↦
            ((g ξ - P ξ : ℝ) : EReal) +
              (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖) +
              ((δ * ‖ξ‖ ^ 2 : ℝ) : EReal)
          have hF_usc : UpperSemicontinuousOn F (closedBall 0 1) := by
            have h1 : UpperSemicontinuousOn (fun ξ ↦ ((g ξ - P ξ : ℝ) : EReal) +
                (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖)) (closedBall 0 1) := by
              refine (((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
                (hg_cont.sub hP_cont)).upperSemicontinuousOn).add' ?_ fun ξ _ ↦ ?_
              · have h_log_cont : Continuous fun ξ : ℂ ↦
                    (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖) := by
                  have h1 : Continuous fun ξ : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖) :=
                    ENNReal.logHomeomorph.continuous.comp (ENNReal.continuous_ofReal.comp
                      (continuous_norm.comp (continuous_id.sub continuous_const)))
                  have h2 : Continuous fun x : EReal ↦ (ε : EReal) * x :=
                    continuous_iff_continuousAt.2 fun _ ↦
                      EReal.Tendsto.const_mul tendsto_id (.inl (EReal.coe_ne_bot ε))
                        (.inl (EReal.coe_ne_top ε))
                  exact h2.comp h1
                exact h_log_cont.continuousOn.upperSemicontinuousOn
              · exact EReal.continuousAt_add (.inl (EReal.coe_ne_top _))
                  (.inl (EReal.coe_ne_bot _))
            exact upperSemicontinuousOn_add_coe_radial h1
              (by fun_prop : Continuous fun ξ : ℂ ↦ δ * ‖ξ‖ ^ 2).continuousOn
          obtain ⟨η₀, hη₀_cb, hη₀_max⟩ :=
            hF_usc.exists_isMaxOn (nonempty_closedBall.2 zero_le_one) (isCompact_closedBall 0 1)
          have hF_max_le : F η₀ ≤ ((ε * Real.log 2 + δ : ℝ) : EReal) := by
            have h_sph_ex : ∃ ζ₁ : ℂ, ζ₁ ∈ sphere (0 : ℂ) 1 ∧ ζ₁ ≠ ξstar :=
              ⟨1, by simp, fun h ↦ by
                have := mem_ball_zero_iff.1 (h ▸ hξstar_b); norm_num at this⟩
            obtain ⟨ζ₁, hζ₁_sph, hζ₁_ne⟩ := h_sph_ex
            have hF_ζ₁_bot : ⊥ < F ζ₁ := by
              have hpos : 0 < ‖ζ₁ - ξstar‖ := norm_pos_iff.2 (sub_ne_zero.2 hζ₁_ne)
              dsimp only [F]
              rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add,
                ← EReal.coe_add]
              exact EReal.bot_lt_coe _
            have hη₀_ne_star : η₀ ≠ ξstar := fun heq ↦ by
              have hF_star : F ξstar = ⊥ := by
                simp [F, EReal.coe_mul_bot_of_pos hε]
              have hle := (isMaxOn_iff.1 hη₀_max ζ₁ (sphere_subset_closedBall hζ₁_sph)).trans_eq
                (heq ▸ hF_star)
              exact (hF_ζ₁_bot.trans_le hle).false
            have hη₀_not_ball : η₀ ∉ ball (0 : ℂ) 1 := fun hη₀_b ↦ by
              have h_open : IsOpen (ball (0 : ℂ) 1 \ {ξstar}) :=
                isOpen_ball.inter isClosed_singleton.isOpen_compl
              obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.1 h_open η₀ ⟨hη₀_b, hη₀_ne_star⟩
              have hF_c2_diff : IsPlurisubharmonicOn (fun ξ : ℂ ↦ ((g ξ - P ξ : ℝ) : EReal))
                  (ball η₀ r) :=
                hdiff_psh.mono fun ξ hξ ↦ ⟨(hball_r hξ).1, hne_of_ne ξ (hball_r hξ).2⟩
              have hlog_sub : IsPlurisubharmonicOn
                  (fun ξ : ℂ ↦ (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖))
                  (ball η₀ r) :=
                (hlog_psh.mono (fun ξ hξ ↦ (hball_r hξ).1)).const_mul hε.le
              have hδ_psh : IsPlurisubharmonicOn (fun ξ : ℂ ↦ ((δ * ‖ξ‖ ^ 2 : ℝ) : EReal))
                  (ball η₀ r) := by
                refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball
                  ((contDiff_norm_sq ℂ).const_smul δ).contDiffOn).2 fun w _ d ↦ ?_
                change 0 ≤ (TauCeti.leviForm (δ • fun ξ : ℂ ↦ ‖ξ‖ ^ 2) w d d).re
                rw [TauCeti.leviForm_smul]
                simp only [LinearMap.smul_apply, TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply,
                  smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
                  sub_zero]
                have h_inn : (inner ℂ d d).re = ‖d‖ ^ 2 := by
                  rw [inner_self_eq_norm_sq_to_K]; norm_cast
                rw [h_inn]
                exact mul_nonneg hδ.le (sq_nonneg _)
              have hF_psh_r : IsPlurisubharmonicOn F (ball η₀ r) :=
                (hF_c2_diff.add hlog_sub).add hδ_psh
              have h_const_r : ∀ ξ ∈ ball η₀ r, F ξ = F η₀ :=
                hF_psh_r.eq_of_le_of_isConnected isOpen_ball
                  ((convex_ball η₀ r).isConnected (nonempty_ball.2 hr))
                  (mem_ball_self hr) fun ξ hξ ↦
                    isMaxOn_iff.1 hη₀_max ξ (ball_subset_closedBall (hball_r hξ).1)
              have h_re_ball : ∀ ξ ∈ ball η₀ r, F ξ =
                  (((g ξ - P ξ) + ε * Real.log ‖ξ - ξstar‖ + δ * ‖ξ‖ ^ 2 : ℝ) : EReal) :=
                fun ξ hξ ↦ by
                  have hne : ξ ≠ ξstar := (hball_r hξ).2
                  dsimp only [F]
                  rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)),
                    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
              have h_sub_sum : IsPlurisubharmonicOn
                  (fun ξ : ℂ ↦ ((g ξ - P ξ : ℝ) : EReal) +
                    (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖))
                  (ball η₀ r) := hF_c2_diff.add hlog_sub
              have h_val_eq : ∀ ξ ∈ ball η₀ r,
                  ((g ξ - P ξ : ℝ) : EReal) +
                    (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖ξ - ξstar‖) =
                  ((g η₀ - P η₀ + ε * Real.log ‖η₀ - ξstar‖ + δ * ‖η₀‖ ^ 2 -
                    δ * ‖ξ‖ ^ 2 : ℝ) : EReal) := by
                intro ξ hξ
                have h1 := (h_const_r ξ hξ).trans (h_re_ball η₀ (mem_ball_self hr))
                rw [h_re_ball ξ hξ, EReal.coe_eq_coe_iff] at h1
                have hne_ξ : ξ ≠ ξstar := (hball_r hξ).2
                rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne_ξ)),
                  ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
                linarith
              have h_neg_norm_psh : IsPlurisubharmonicOn
                  (fun ξ : ℂ ↦ ((-‖ξ‖ ^ 2 : ℝ) : EReal)) (ball η₀ r) := by
                have h1 := h_sub_sum.congr (fun ξ hξ ↦ h_val_eq ξ hξ)
                have h2 := (h1.add (isPlurisubharmonicOn_coe_const
                  (-(g η₀ - P η₀ + ε * Real.log ‖η₀ - ξstar‖ + δ * ‖η₀‖ ^ 2))
                  (ball η₀ r))).const_mul (inv_nonneg.2 hδ.le)
                refine h2.congr fun ξ _ ↦ ?_
                simp only [Pi.add_apply, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
                field_simp [hδ.ne']
                ring
              exact not_isPlurisubharmonicOn_neg_norm_sq isOpen_ball (nonempty_ball.2 hr)
                h_neg_norm_psh
            have hη₀_sph : η₀ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
              (le_antisymm (mem_closedBall_zero_iff.1 hη₀_cb)
                (not_lt.1 (by simpa using hη₀_not_ball)))
            dsimp only [F]
            rw [hP_sph η₀ hη₀_sph, sub_self, EReal.coe_zero, zero_add,
              mem_sphere_zero_iff_norm.1 hη₀_sph, one_pow, mul_one]
            have h_dist_le : ‖η₀ - ξstar‖ ≤ 2 := by
              have h1 : ‖η₀‖ = 1 := mem_sphere_zero_iff_norm.1 hη₀_sph
              have h2 : ‖ξstar‖ ≤ 1 := (mem_ball_zero_iff.1 hξstar_b).le
              calc ‖η₀ - ξstar‖ ≤ ‖η₀‖ + ‖ξstar‖ := norm_sub_le _ _
                _ ≤ 1 + 1 := add_le_add h1.le h2
                _ = 2 := by norm_num
            have h_log_le : (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖η₀ - ξstar‖) ≤
                ((ε * Real.log 2 : ℝ) : EReal) := by
              have hle_enn : ENNReal.ofReal ‖η₀ - ξstar‖ ≤ ENNReal.ofReal 2 :=
                ENNReal.ofReal_le_ofReal h_dist_le
              have hle_log : ENNReal.log (ENNReal.ofReal ‖η₀ - ξstar‖) ≤
                  (Real.log 2 : EReal) := by
                rw [← ENNReal.log_ofReal_of_pos zero_lt_two]
                exact ENNReal.log_le_log hle_enn
              rw [EReal.coe_mul]
              exact mul_le_mul_of_nonneg_left hle_log (EReal.coe_nonneg.2 hε.le)
            rw [EReal.coe_add]
            exact add_le_add h_log_le le_rfl
          exact fun ξ hξ ↦ (isMaxOn_iff.1 hη₀_max ξ hξ).trans hF_max_le
        have h_away : ∀ ξ ∈ closedBall (0 : ℂ) 1, ξ ≠ ξstar → g ξ - P ξ ≤ 0 := by
          intro ξ hξ hne
          have hpos : 0 < ‖ξ - ξstar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
          have h_eps_δ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
              (g ξ - P ξ) + ε * Real.log ‖ξ - ξstar‖ + δ * ‖ξ‖ ^ 2 ≤ ε * Real.log 2 + δ := by
            intro ε hε δ hδ
            have h1 := h_eps ε hε δ hδ ξ hξ
            rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add,
              ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
            exact h1
          have h_eps_0 : ∀ ε : ℝ, 0 < ε →
              (g ξ - P ξ) + ε * Real.log ‖ξ - ξstar‖ ≤ ε * Real.log 2 := by
            intro ε hε
            by_contra! hgt
            have h_ex : ∃ δ : ℝ, 0 < δ ∧ ε * Real.log 2 + δ <
                (g ξ - P ξ) + ε * Real.log ‖ξ - ξstar‖ + δ * ‖ξ‖ ^ 2 := by
              refine ⟨((g ξ - P ξ) + ε * Real.log ‖ξ - ξstar‖ - ε * Real.log 2) / 2,
                half_pos (sub_pos.2 hgt), ?_⟩
              have hnn : 0 ≤ ((g ξ - P ξ) + ε * Real.log ‖ξ - ξstar‖ - ε * Real.log 2) / 2 *
                  ‖ξ‖ ^ 2 := by positivity
              linarith
            obtain ⟨δ, hδ, hlt⟩ := h_ex
            linarith [h_eps_δ ε hε δ hδ]
          by_contra! hgt
          have hdist : ‖ξ - ξstar‖ ≤ 2 := by
            calc ‖ξ - ξstar‖ ≤ ‖ξ‖ + ‖ξstar‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.1 hξ)
                  (mem_ball_zero_iff.1 hξstar_b).le
              _ = 2 := by norm_num
          have hL : 0 < Real.log 2 - Real.log ‖ξ - ξstar‖ + 1 := by
            linarith [Real.log_le_log hpos hdist]
          let ε : ℝ := (g ξ - P ξ) / (2 * (Real.log 2 - Real.log ‖ξ - ξstar‖ + 1))
          have hε : 0 < ε := div_pos hgt (by positivity)
          have h1 : ε * (Real.log 2 - Real.log ‖ξ - ξstar‖) <
              ε * (2 * (Real.log 2 - Real.log ‖ξ - ξstar‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith) hε
          rw [show ε * (2 * (Real.log 2 - Real.log ‖ξ - ξstar‖ + 1)) = g ξ - P ξ from by
            dsimp [ε]; field_simp] at h1
          linarith [h_eps_0 ε hε]
        intro ξ hξ
        by_cases hne : ξ = ξstar
        · subst hne
          have h_tend : Tendsto (fun w : ℂ ↦ g w - P w) (𝓝[≠] ξ) (𝓝 (g ξ - P ξ)) :=
            ((hg_cont.sub hP_cont).continuousAt
              (mem_nhds_iff.2 ⟨ball 0 1, ball_subset_closedBall, isOpen_ball,
                hξstar_b⟩)).tendsto.mono_left nhdsWithin_le_nhds
          refine le_of_tendsto h_tend ?_
          have hev_b : ∀ᶠ w in 𝓝 ξ, w ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hξstar_b
          filter_upwards [nhdsWithin_le_nhds hev_b, self_mem_nhdsWithin] with w hw1 hw2
          exact h_away w (ball_subset_closedBall hw1) hw2
        · exact h_away ξ hξ hne
      · have hdiff_all : IsPlurisubharmonicOn (fun ξ : ℂ ↦ ((g ξ - P ξ : ℝ) : EReal))
            (interior (closedBall (0 : ℂ) 1)) := by
          rw [interior_closedBall (0 : ℂ) one_ne_zero]
          exact hdiff_psh.mono fun ξ hξ ↦ ⟨hξ, fun heq ↦ h_hit ⟨ξ, hξ, heq⟩⟩
        have h_bd := hdiff_all.exists_mem_frontier_forall_le (isCompact_closedBall 0 1)
          (nonempty_closedBall.2 zero_le_one)
          ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
            (hg_cont.sub hP_cont)).upperSemicontinuousOn
        obtain ⟨η₀, hη₀_fr, hη₀_max⟩ := h_bd
        have hη₀_sph : η₀ ∈ sphere (0 : ℂ) 1 := by
          rwa [frontier_closedBall (0 : ℂ) one_ne_zero] at hη₀_fr
        intro ξ hξ
        have h_eq₀ : ((fun a : ℝ ↦ (id a : EReal)) ∘ (g - P)) η₀ = (0 : EReal) := by
          change ((g η₀ - P η₀ : ℝ) : EReal) = (0 : EReal)
          rw [hP_sph η₀ hη₀_sph, sub_self, EReal.coe_zero]
        exact EReal.coe_le_coe_iff.1 ((hη₀_max ξ hξ).trans_eq h_eq₀)
  have h0 := hmax_le 0 (mem_closedBall_self zero_le_one)
  simpa [g, hP0] using h0

/-- **Radial `C²` Laplacian criterion on an annulus.** If `0 ≤ r₁ < r₂`, `h : ℝ → ℝ` is `C²` on
`Ioo r₁ r₂`, and `0 ≤ deriv (deriv h) r + deriv h r / r` for all `r ∈ Ioo r₁ r₂`, then
`z ↦ (h ‖z‖ : EReal)` is plurisubharmonic on the open annulus `{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`. -/
theorem isPlurisubharmonicOn_radial_of_laplacian_nonneg_annulus {h : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hh : ContDiffOn ℝ 2 h (Ioo r₁ r₂))
    (hlap : ∀ r ∈ Ioo r₁ r₂, 0 ≤ deriv (deriv h) r + deriv h r / r) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (h ‖z‖ : EReal)) {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
  let A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_ne0 : ∀ z ∈ A, z ≠ 0 := fun z hz ↦ norm_pos_iff.1 (hr₁.trans_lt hz.1)
  have hA_sub : ∀ z ∈ A, ‖z‖ ∈ Ioo r₁ r₂ := fun _ hz ↦ hz
  have hc2 : ContDiffOn ℝ 2 (fun z : ℂ ↦ h ‖z‖) A :=
    fun z hz ↦ ((hh.contDiffAt (isOpen_Ioo.mem_nhds (hA_sub z hz))).comp z
      (contDiffAt_norm ℝ (hA_ne0 z hz))).contDiffWithinAt
  refine (isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn hA_open hc2).2 fun z hz ↦ ?_
  rw [laplacian_comp_norm_complex_eq (hh.contDiffAt (isOpen_Ioo.mem_nhds (hA_sub z hz)))
    (hA_ne0 z hz)]
  exact hlap ‖z‖ (hA_sub z hz)

/-- **Radial `C²` Laplacian criterion on a punctured disc extends across `0`.** If `0 < R`,
`h : ℝ → ℝ` is continuous on `Ico 0 R` and `C²` on `Ioo 0 R`, and
`0 ≤ deriv (deriv h) r + deriv h r / r` for all `r ∈ Ioo 0 R`, then `z ↦ (h ‖z‖ : EReal)` is
plurisubharmonic on `Metric.ball (0 : ℂ) R`. -/
theorem isPlurisubharmonicOn_radial_of_laplacian_nonneg_ball {h : ℝ → ℝ} {R : ℝ}
    (_hR : 0 < R) (hh_cont : ContinuousOn h (Ico 0 R)) (hh_c2 : ContDiffOn ℝ 2 h (Ioo 0 R))
    (hlap : ∀ r ∈ Ioo 0 R, 0 ≤ deriv (deriv h) r + deriv h r / r) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (h ‖z‖ : EReal)) (ball (0 : ℂ) R) := by
  have hcont_ball : ContinuousOn (fun z : ℂ ↦ h ‖z‖) (ball 0 R) :=
    hh_cont.comp continuous_norm.continuousOn fun z hz ↦ ⟨norm_nonneg z, mem_ball_zero_iff.1 hz⟩
  have hpsh_punct : IsPlurisubharmonicOn (fun z : ℂ ↦ (h ‖z‖ : EReal)) (ball (0 : ℂ) R \ {0}) := by
    have heq : ball (0 : ℂ) R \ {0} = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} := by
      ext z; simp [norm_pos_iff, and_comm]
    rw [heq]
    exact isPlurisubharmonicOn_radial_of_laplacian_nonneg_annulus le_rfl hh_c2 hlap
  exact isPlurisubharmonicOn_of_continuousOn_sdiff_singleton isOpen_ball hcont_ball hpsh_punct

/-- **Global radial `C²` Laplacian criterion on `ℂ`.** If `h : ℝ → ℝ` is continuous on `Ici 0`,
`C²` on `Ioi 0`, and `0 ≤ deriv (deriv h) r + deriv h r / r` for all `0 < r`, then
`z ↦ (h ‖z‖ : EReal)` is plurisubharmonic on `Set.univ`. -/
theorem isPlurisubharmonicOn_radial_of_laplacian_nonneg {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ici 0)) (hh_c2 : ContDiffOn ℝ 2 h (Ioi 0))
    (hlap : ∀ r : ℝ, 0 < r → 0 ≤ deriv (deriv h) r + deriv h r / r) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (h ‖z‖ : EReal)) univ := by
  have hcont_univ : ContinuousOn (fun z : ℂ ↦ h ‖z‖) univ :=
    hh_cont.comp continuous_norm.continuousOn fun z _ ↦ norm_nonneg z
  have hpsh_punct : IsPlurisubharmonicOn (fun z : ℂ ↦ (h ‖z‖ : EReal)) (univ \ {0}) := by
    have h_loc : ∀ z ∈ (univ \ {(0 : ℂ)} : Set ℂ), ∃ U, IsOpen U ∧ z ∈ U ∧
        U ⊆ univ \ {0} ∧ IsPlurisubharmonicOn (fun w : ℂ ↦ (h ‖w‖ : EReal)) U := by
      intro z hz
      let R : ℝ := ‖z‖ + 1
      have hR : 0 < R := by positivity
      refine ⟨{w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R},
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const),
        ⟨norm_pos_iff.2 hz.2, by dsimp [R]; linarith⟩,
        fun w hw ↦ ⟨mem_univ w, norm_pos_iff.1 hw.1⟩, ?_⟩
      exact isPlurisubharmonicOn_radial_of_laplacian_nonneg_annulus le_rfl
        (hh_c2.mono fun _ hr ↦ hr.1) fun r hr ↦ hlap r hr.1
    exact isPlurisubharmonicOn_of_locally (isOpen_univ.sdiff isClosed_singleton) h_loc
  exact isPlurisubharmonicOn_of_continuousOn_sdiff_singleton isOpen_univ hcont_univ hpsh_punct

/-- **Radial logarithmic convexity (`Ici s₀`).** If `g : ℝ → ℝ` is convex on `Ici s₀`, then
`z ↦ (g (Real.log ‖z‖) : EReal)` is plurisubharmonic on `{z : ℂ | Real.exp s₀ < ‖z‖}`. -/
theorem isPlurisubharmonicOn_comp_log_norm_of_convexOn_Ici {g : ℝ → ℝ} {s₀ : ℝ}
    (hg : ConvexOn ℝ (Ici s₀) g) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (g (Real.log ‖z‖) : EReal))
      {z : ℂ | Real.exp s₀ < ‖z‖} := by
  let U : Set ℂ := {z : ℂ | Real.exp s₀ < ‖z‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_sub : ∀ z ∈ U, Real.log ‖z‖ ∈ interior (Ici s₀) := fun z hz ↦ by
    rw [interior_Ici]
    exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos s₀) hz)).2 hz
  have hg_cont : ContinuousOn g (Ioi s₀) := by
    rw [← interior_Ici]
    exact hg.continuousOn_interior
  have h_log_cont : ContinuousOn (fun z : ℂ ↦ Real.log ‖z‖) U :=
    Real.continuousOn_log.comp continuous_norm.continuousOn fun z hz ↦
      (lt_trans (Real.exp_pos s₀) hz).ne'
  have hu_cont : ContinuousOn (fun z : ℂ ↦ g (Real.log ‖z‖)) U :=
    hg_cont.comp h_log_cont fun z hz ↦ by simpa [interior_Ici] using hU_sub z hz
  refine (isPlurisubharmonicOn_coe_iff_forall_pos_radius hu_cont).2 fun z hz v r hr hD ↦ ?_
  by_cases hv : v = 0
  · subst hv
    have hfn : (fun ζ : ℂ ↦ g (Real.log ‖z + ζ • 0‖)) = fun _ ↦ g (Real.log ‖z‖) :=
      funext fun _ ↦ by simp
    rw [hfn, Real.circleAverage_const]
  · have h_log_avg : Real.log ‖z‖ = Real.circleAverage (fun ζ ↦ Real.log ‖z + ζ • v‖) 0 r := by
      have hlog_psh : IsPlurisubharmonicOn (fun w : ℂ ↦ (Real.log ‖w‖ : EReal)) U := by
        refine (isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn
          hU_open ?_).2 fun w hw ↦ ?_
        · exact fun w hw ↦ ((Real.contDiffAt_log.2 (lt_trans (Real.exp_pos s₀) hw).ne').comp w
            (contDiffAt_norm ℝ (norm_pos_iff.1 (lt_trans (Real.exp_pos s₀) hw)))).contDiffWithinAt
        · have h1 := TauCeti.laplacian_log_norm_of_ne
            (norm_pos_iff.1 (lt_trans (Real.exp_pos s₀) hw))
          rw [Complex.finrank_real_complex] at h1
          simpa using h1.ge
      have hneg_log_psh : IsPlurisubharmonicOn (fun w : ℂ ↦ ((-Real.log ‖w‖ : ℝ) : EReal)) U := by
        refine (isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn
          hU_open ?_).2 fun w hw ↦ ?_
        · exact fun w hw ↦ (((Real.contDiffAt_log.2 (lt_trans (Real.exp_pos s₀) hw).ne').comp w
            (contDiffAt_norm ℝ
              (norm_pos_iff.1 (lt_trans (Real.exp_pos s₀) hw)))).neg).contDiffWithinAt
        · have h1 := TauCeti.laplacian_log_norm_of_ne
            (norm_pos_iff.1 (lt_trans (Real.exp_pos s₀) hw))
          rw [Complex.finrank_real_complex] at h1
          have h_neg_lap : Δ (fun y : ℂ ↦ -Real.log ‖y‖) w = -Δ (fun y : ℂ ↦ Real.log ‖y‖) w :=
            congr_fun (InnerProductSpace.laplacian_neg (f := fun y : ℂ ↦ Real.log ‖y‖)) w
          rw [h_neg_lap]
          simpa using h1.le
      have h1 : Real.log ‖z‖ ≤ Real.circleAverage (fun ζ ↦ Real.log ‖z + ζ • v‖) 0 r :=
        (isPlurisubharmonicOn_coe_iff_forall_pos_radius h_log_cont).1 hlog_psh z hz v r hr hD
      have h2 : -Real.log ‖z‖ ≤ Real.circleAverage (fun ζ ↦ -Real.log ‖z + ζ • v‖) 0 r :=
        (isPlurisubharmonicOn_coe_iff_forall_pos_radius h_log_cont.neg).1
          hneg_log_psh z hz v r hr hD
      have hneg_avg : Real.circleAverage (fun ζ ↦ -Real.log ‖z + ζ • v‖) 0 r =
          -Real.circleAverage (fun ζ ↦ Real.log ‖z + ζ • v‖) 0 r := by
        simp [Real.circleAverage_def, intervalIntegral.integral_neg]
      linarith
    let S_img : Set ℝ :=
      (fun θ ↦ Real.log ‖z + circleMap 0 r θ • v‖) '' Icc (0 : ℝ) (2 * Real.pi)
    have h_comp_S : IsCompact S_img :=
      isCompact_Icc.image_of_continuousOn
        ((h_log_cont.comp
          (by fun_prop : Continuous fun θ : ℝ ↦ z + circleMap 0 r θ • v).continuousOn
          fun θ _ ↦ hD (mem_image_of_mem _
            (sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ)))))
    have h_ne_S : S_img.Nonempty := ⟨_, mem_image_of_mem _ ⟨le_rfl, Real.two_pi_pos.le⟩⟩
    obtain ⟨a, ha_mem, ha_min⟩ := h_comp_S.exists_isMinOn h_ne_S continuousOn_id
    have ha_gt : s₀ < a := by
      obtain ⟨θ₀, _, rfl⟩ := ha_mem
      have hmem := hD (mem_image_of_mem _
        (sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ₀)))
      exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos s₀) hmem)).2 hmem
    let s : Set ℝ := Ici a
    have hg_s : ConvexOn ℝ s g := hg.subset (Ici_subset_Ici.2 ha_gt.le) (convex_Ici a)
    have hg_cs : ContinuousOn g s := hg_cont.mono (Ici_subset_Ioi.2 ha_gt)
    let f : ℝ → ℝ := fun θ ↦ Real.log ‖z + circleMap 0 r θ • v‖
    have hf_cont : Continuous f := by
      refine ContinuousOn.comp_continuous Real.continuousOn_log ?_ ?_
      · exact continuous_norm.comp (by fun_prop)
      · intro θ
        have hmem := hD (mem_image_of_mem _
          (sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ)))
        exact (lt_trans (Real.exp_pos s₀) hmem).ne'
    have hf_mem : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), f θ ∈ s :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦
        ha_min (mem_image_of_mem _ (Ioc_subset_Icc_self hθ))
    have hfi : IntegrableOn f (Ioc 0 (2 * Real.pi)) volume :=
      (hf_cont.intervalIntegrable 0 (2 * Real.pi)).1
    have hvol : volume.real (Ioc (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
      simp [Real.volume_real_Ioc_of_le Real.two_pi_pos.le]
    have h_avg_eq : Real.circleAverage (fun ζ ↦ g (Real.log ‖z + ζ • v‖)) 0 r =
        ⨍ θ in Ioc (0 : ℝ) (2 * Real.pi), (g ∘ f) θ ∂volume := by
      rw [Real.circleAverage_def, setAverage_eq, hvol,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      rfl
    have h_f_avg_eq : Real.circleAverage (fun ζ ↦ Real.log ‖z + ζ • v‖) 0 r =
        ⨍ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ ∂volume := by
      rw [Real.circleAverage_def, setAverage_eq, hvol,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hgi : IntegrableOn (g ∘ f) (Ioc 0 (2 * Real.pi)) volume :=
      ((hg_cs.comp hf_cont.continuousOn fun θ hθ ↦
        ha_min (mem_image_of_mem _ hθ)).intervalIntegrable_of_Icc Real.two_pi_pos.le).1
    have h_jensen := hg_s.map_set_average_le hg_cs isClosed_Ici
      (by rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne')
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      hf_mem hfi hgi
    change g (⨍ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ ∂volume) ≤
      ⨍ θ in Ioc (0 : ℝ) (2 * Real.pi), (g ∘ f) θ ∂volume at h_jensen
    rw [← h_avg_eq, ← h_f_avg_eq, ← h_log_avg] at h_jensen
    exact h_jensen

/-- **Radial logarithmic convexity on `ℂ \ {0}`.** If `g : ℝ → ℝ` is convex on `Set.univ`, then
`z ↦ (g (Real.log ‖z‖) : EReal)` is plurisubharmonic on `({0} : Set ℂ)ᶜ`. -/
theorem isPlurisubharmonicOn_comp_log_norm_of_convexOn_univ {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (g (Real.log ‖z‖) : EReal)) ({(0 : ℂ)}ᶜ) := by
  refine isPlurisubharmonicOn_of_locally isClosed_singleton.isOpen_compl fun z hz ↦ ?_
  let s₀ : ℝ := Real.log ‖z‖ - 1
  have hz_mem : z ∈ {w : ℂ | Real.exp s₀ < ‖w‖} := by
    change Real.exp (Real.log ‖z‖ - 1) < ‖z‖
    rw [← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)]
    linarith
  refine ⟨{w : ℂ | Real.exp s₀ < ‖w‖}, isOpen_lt continuous_const continuous_norm, hz_mem,
    fun w hw ↦ ?_, isPlurisubharmonicOn_comp_log_norm_of_convexOn_Ici (hg.subset (subset_univ _)
      (convex_Ici s₀))⟩
  exact norm_pos_iff.1 (lt_trans (Real.exp_pos s₀) hw)

/-- **Global radial logarithmic convexity extending across `0` with value `⊥`.** If `g : ℝ → ℝ`
is convex and monotone on `Set.univ` with `Tendsto g atBot atBot`, then
`z ↦ if z = 0 then (⊥ : EReal) else (g (Real.log ‖z‖) : EReal)` is plurisubharmonic on `ℂ`. -/
theorem isPlurisubharmonicOn_comp_log_norm_of_convexOn_univ_tendsto_bot {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (_hg_mono : Monotone g) (hg_bot : Tendsto g atBot atBot) :
    IsPlurisubharmonicOn
      (fun z : ℂ ↦ if z = 0 then (⊥ : EReal) else (g (Real.log ‖z‖) : EReal)) univ := by
  classical
  have hg_cont : Continuous g := continuousOn_univ.1 <| by
    simpa only [interior_univ] using hg.continuousOn_interior
  let v : ℕ → ℂ → ℝ := fun n z ↦ if z = 0 then -(n : ℝ) else max (-(n : ℝ)) (g (Real.log ‖z‖))
  have hv_cont : ∀ n : ℕ, Continuous (v n) := fun n ↦ by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      obtain ⟨M, hM⟩ := (tendsto_atBot.1 hg_bot (-(n : ℝ))).exists_forall_of_atBot
      have hev : ∀ᶠ w in 𝓝 (0 : ℂ), v n w = -(n : ℝ) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos M)] with w hw
        by_cases hw0 : w = 0
        · simp [v, hw0]
        · have hlog : Real.log ‖w‖ ≤ M := by
            have hlt : ‖w‖ < Real.exp M := by simpa [mem_ball_zero_iff] using hw
            exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw0)).2 hlt |>.le
          have hgm : g (Real.log ‖w‖) ≤ -(n : ℝ) := hM _ hlog
          simp [v, hw0, max_eq_left hgm]
      rw [ContinuousAt, show v n 0 = -(n : ℝ) by simp [v]]
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
    · have hev : ∀ᶠ w in 𝓝 z, v n w = max (-(n : ℝ)) (g (Real.log ‖w‖)) := by
        filter_upwards [eventually_ne_nhds hz] with w hw
        simp [v, hw]
      refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
      refine continuousAt_const.max (hg_cont.continuousAt.comp
        ((Real.continuousAt_log (norm_ne_zero_iff.2 hz)).comp continuous_norm.continuousAt))
  have hv_psh : ∀ n : ℕ, IsPlurisubharmonicOn (fun z : ℂ ↦ (v n z : EReal)) univ := fun n ↦ by
    refine isPlurisubharmonicOn_of_continuousOn_sdiff_singleton (z₀ := (0 : ℂ)) isOpen_univ
      (hv_cont n).continuousOn ?_
    have hmax_psh : IsPlurisubharmonicOn
        (fun z : ℂ ↦ ((max (-(n : ℝ)) (g (Real.log ‖z‖)) : ℝ) : EReal)) ({(0 : ℂ)}ᶜ) := by
      have h1 := isPlurisubharmonicOn_coe_const (-(n : ℝ)) ({(0 : ℂ)}ᶜ)
      have h2 := isPlurisubharmonicOn_comp_log_norm_of_convexOn_univ hg
      refine (h1.max h2).congr fun z _ ↦ ?_
      change max ((-(n : ℝ) : ℝ) : EReal) ((g (Real.log ‖z‖) : ℝ) : EReal) = _
      exact ((Monotone.map_max (f := fun x : ℝ ↦ (x : EReal))
        (fun _ _ h ↦ EReal.coe_le_coe_iff.2 h))).symm
    refine (hmax_psh.mono (by simp)).congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by simpa using hz.2
    simp [v, hz0]
  have hv_anti : ∀ n : ℕ, ∀ z ∈ (univ : Set ℂ), (v (n + 1) z : EReal) ≤ (v n z : EReal) := by
    intro n z _
    rw [EReal.coe_le_coe_iff]
    dsimp only [v]
    split_ifs
    · push_cast; linarith
    · exact max_le_max (by push_cast; linarith) le_rfl
  have hu_eq : (fun z : ℂ ↦ if z = 0 then (⊥ : EReal) else (g (Real.log ‖z‖) : EReal)) =
      fun z : ℂ ↦ ⨅ n : ℕ, (v n z : EReal) := by
    funext z
    by_cases hz : z = 0
    · subst hz
      rw [ite_eq_left rfl]
      refine le_antisymm bot_le ?_
      by_contra! hgt
      obtain ⟨q, _, hq_inf⟩ := EReal.exists_rat_btwn_of_lt hgt
      obtain ⟨N, hN⟩ := exists_nat_ge (-(q : ℝ))
      have h1 := iInf_le (fun n : ℕ ↦ (v n 0 : EReal)) N
      have h2 : (v N 0 : EReal) = (-(N : ℝ) : EReal) := by simp [v]
      rw [h2] at h1
      have hq : ((q : ℝ) : EReal) < (⨅ n : ℕ, (v n 0 : EReal)) := by exact_mod_cast hq_inf
      have h3 : ((q : ℝ) : EReal) < (-(N : ℝ) : EReal) := hq.trans_le h1
      rw [← EReal.coe_neg (N : ℝ), EReal.coe_lt_coe_iff] at h3
      linarith
    · obtain ⟨N, hN⟩ := exists_nat_ge (-g (Real.log ‖z‖))
      have h_le : ∀ n : ℕ, (g (Real.log ‖z‖) : EReal) ≤ (v n z : EReal) := fun n ↦ by
        simp only [v, ite_eq_right hz, EReal.coe_le_coe_iff, le_max_right]
      have h_ge : (⨅ n : ℕ, (v n z : EReal)) ≤ (g (Real.log ‖z‖) : EReal) := by
        refine (iInf_le (fun n : ℕ ↦ (v n z : EReal)) N).trans_eq ?_
        simp only [v, ite_eq_right hz, EReal.coe_eq_coe_iff]
        exact max_eq_right (by linarith)
      rw [ite_eq_right hz]
      exact (le_antisymm h_ge (le_iInf h_le)).symm
  rw [hu_eq]
  exact isPlurisubharmonicOn_iInf_of_antitone hv_psh hv_anti

end Complex
