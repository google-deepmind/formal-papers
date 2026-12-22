/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Topology.ConnectedComponents

/-!
# Ransford's Gluing Lemma and Disc Poisson Extensions

Ransford's gluing theorem for plurisubharmonic functions on complex normed spaces, together with
the unit-disc Poisson extension lemma used both in its proof and in removable-singularity and
puncture arguments.

## Main declarations

* `Complex.planarPoissonExtensionUnitDisc`: canonical harmonic extension of a continuous boundary
  function on `sphere (0 : ℂ) 1` to `closedBall (0 : ℂ) 1`.
* `Complex.exists_planarPoissonExtension_unitDisc`: existence packaging continuity on
  `closedBall 0 1`, `C²` regularity and vanishing Levi form on `ball 0 1`, boundary agreement,
  and center mean value.
* `Complex.isPlurisubharmonicOn_gluing_subset`: Ransford's gluing lemma for an open subset
  `S ⊆ U`.
* `Complex.isPlurisubharmonicOn_gluing_subset_of_continuousWithinAt`,
  `Complex.isPlurisubharmonicOn_gluing_subset_of_le`: boundary-limit and real-valued continuous
  specializations.
* `Complex.isPlurisubharmonicOn_gluing`: symmetric two-set gluing on `U₁ ∪ U₂`.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian Topology

namespace Complex

private lemma upperSemicontinuousOn_add_coe_gluing {X : Type*} [TopologicalSpace X]
    {u : X → EReal} {f : X → ℝ} {S : Set X} (hu : UpperSemicontinuousOn u S)
    (hf : ContinuousOn f S) :
    UpperSemicontinuousOn (fun x ↦ u x + (f x : EReal)) S :=
  hu.add' ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hf).upperSemicontinuousOn
    fun _ _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

private lemma circleMap_surj_sphere_gluing {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), circleMap 0 1 θ = ζ := by
  have hnorm : ‖ζ‖ = 1 := by simpa using hζ
  have harg := arg_mem_Ioc ζ
  by_cases hpos : 0 < arg ζ
  · exact ⟨arg ζ, ⟨hpos, by linarith [harg.2, Real.pi_pos]⟩,
      by simpa [circleMap, hnorm] using norm_mul_exp_arg_mul_I ζ⟩
  · refine ⟨arg ζ + 2 * Real.pi, ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩, ?_⟩
    simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_add, ofReal_mul, ofReal_ofNat]
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    simpa [hnorm] using norm_mul_exp_arg_mul_I ζ

private lemma integral_norm_sq_add_circleMap_gluing (ζ₀ : ℂ) (ρ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2) =
      (2 * Real.pi) * (‖ζ₀‖ ^ 2 + ρ ^ 2) := by
  have hpt : ∀ θ : ℝ, ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 =
      (‖ζ₀‖ ^ 2 + ρ ^ 2) + (2 * ρ * ζ₀.re) * Real.cos θ + (2 * ρ * ζ₀.im) * Real.sin θ := by
    intro θ
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    have hre : (ζ₀ + circleMap 0 1 θ * (ρ : ℂ)).re = ζ₀.re + ρ * Real.cos θ := by
      simp [circleMap, exp_ofReal_mul_I_re]; ring
    have him : (ζ₀ + circleMap 0 1 θ * (ρ : ℂ)).im = ζ₀.im + ρ * Real.sin θ := by
      simp [circleMap, exp_ofReal_mul_I_im]; ring
    rw [hre, him]; nlinarith [Real.cos_sq_add_sin_sq θ]
  simp_rw [hpt]
  have hi2 : IntervalIntegrable (fun θ ↦ (2 * ρ * ζ₀.re) * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.const_mul _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ (2 * ρ * ζ₀.im) * Real.sin θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi2) hi3,
    intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin]
  simp [smul_eq_mul]

private lemma local_max_principle_minorant_unitDisc {w : ℂ → EReal}
    (hw_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ < ⊤)
    (hw_usc : UpperSemicontinuousOn w (closedBall (0 : ℂ) 1))
    (hw_min : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      ∃ ψ : ℂ → EReal, IsPlurisubharmonicOn ψ (closedBall ζ ρ) ∧
        (∀ ξ ∈ closedBall ζ ρ, ψ ξ ≤ w ξ) ∧ ψ ζ = w ζ)
    (hw_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, w ζ ≤ 0) :
    ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ ≤ 0 := by
  have hle_eps : ∀ ε : ℝ, 0 < ε → ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ ≤ (ε : EReal) := by
    intro ε hε
    let F : ℂ → EReal := fun ζ ↦ w ζ + ((ε * ‖ζ‖ ^ 2 : ℝ) : EReal)
    have hF_usc : UpperSemicontinuousOn F (closedBall 0 1) :=
      upperSemicontinuousOn_add_coe_gluing hw_usc
        (by fun_prop : Continuous fun ζ : ℂ ↦ ε * ‖ζ‖ ^ 2).continuousOn
    obtain ⟨ζ₀, hζ₀_cb, hζ₀_max⟩ :=
      hF_usc.exists_isMaxOn (nonempty_closedBall.2 zero_le_one) (isCompact_closedBall 0 1)
    have hF_le_eps : F ζ₀ ≤ (ε : EReal) := by
      rcases eq_bot_or_bot_lt (F ζ₀) with hbot | hbot
      · rw [hbot]; exact bot_le
      · have hF_top : F ζ₀ < ⊤ :=
          (EReal.add_ne_top (hw_top ζ₀ hζ₀_cb).ne (EReal.coe_ne_top _)).lt_top
        obtain ⟨m, hm⟩ : ∃ m : ℝ, F ζ₀ = (m : EReal) :=
          ⟨(F ζ₀).toReal, (EReal.coe_toReal hF_top.ne hbot.ne').symm⟩
        have hζ₀_not_ball : ζ₀ ∉ ball (0 : ℂ) 1 := fun hζ₀_b ↦ by
          obtain ⟨ρ, hρ, hcb_ρ, ψ, hψ_psh, hψ_le, hψ_eq⟩ := hw_min ζ₀ hζ₀_b
          have hD : (fun ξ : ℂ ↦ ζ₀ + ξ • (ρ : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ closedBall ζ₀ ρ := by
            rintro _ ⟨ξ, hξ, rfl⟩
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, smul_eq_mul, norm_mul,
              Complex.norm_of_nonneg hρ.le]
            exact mul_le_of_le_one_left hρ.le (mem_closedBall_zero_iff.1 hξ)
          have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
              ψ (ζ₀ + circleMap 0 1 θ • (ρ : ℂ)) ≤
                ((m - ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 : ℝ) : EReal) := fun θ _ ↦ by
            have hmem_ρ : ζ₀ + circleMap 0 1 θ • (ρ : ℂ) ∈ closedBall ζ₀ ρ :=
              hD (mem_image_of_mem _
                (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)))
            have hmem : ζ₀ + circleMap 0 1 θ • (ρ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
              ball_subset_closedBall (hcb_ρ hmem_ρ)
            have hle : ψ (ζ₀ + circleMap 0 1 θ * (ρ : ℂ)) +
                ((ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 : ℝ) : EReal) ≤ (m : EReal) := by
              have h1 := add_le_add (hψ_le _ hmem_ρ)
                (le_refl ((ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 : ℝ) : EReal))
              simpa only [F, smul_eq_mul, hm] using h1.trans (isMaxOn_iff.1 hζ₀_max _ hmem)
            have h1 := (EReal.add_le_add_iff_coe_right
              (-(ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2))).2 hle
            rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
              ← EReal.coe_add, ← sub_eq_add_neg] at h1
            simpa only [smul_eq_mul] using h1
          have hdef := hψ_psh.deficit_lintegral_le (mem_closedBall_self hρ.le) hD (M := m)
            fun θ hθ ↦ (hpt θ hθ).trans (EReal.coe_le_coe_iff.2
              (by nlinarith [sq_nonneg ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖]))
          obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, ψ ζ₀ = (w₀ : EReal) :=
            ⟨(ψ ζ₀).toReal, (EReal.coe_toReal (hψ_eq ▸ hw_top ζ₀ hζ₀_cb).ne
              fun h ↦ hbot.ne' (by simp [F, ← hψ_eq, h])).symm⟩
          have hm_eq : w₀ + ε * ‖ζ₀‖ ^ 2 = m := EReal.coe_eq_coe_iff.1 (by
            simpa only [F, ← hψ_eq, hw₀, ← EReal.coe_add] using hm)
          have hlint_eq : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2)) =
              ENNReal.ofReal ((2 * Real.pi) * (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous fun θ : ℝ ↦
                  ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2).intervalIntegrable 0 (2 * Real.pi)).1
                (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ by positivity),
              ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
              intervalIntegral.integral_const_mul, integral_norm_sq_add_circleMap_gluing]
            congr 1; ring
          have hchain : ENNReal.ofReal (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2)) ≤ ENNReal.ofReal (ε * ‖ζ₀‖ ^ 2) :=
            calc ENNReal.ofReal (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2))
                = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                      ENNReal.ofReal (ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2) := by
                  rw [hlint_eq, ENNReal.ofReal_mul Real.two_pi_pos.le, ← mul_assoc,
                    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
                      ENNReal.ofReal_ne_top, one_mul]
              _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                      ((m : EReal) - ψ (ζ₀ + circleMap 0 1 θ • (ρ : ℂ))).toENNReal :=
                  mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ by
                    have hsub := EReal.sub_le_sub (le_refl (m : EReal)) (hpt θ hθ)
                    rw [← EReal.coe_sub, sub_sub_cancel] at hsub
                    simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hsub)
                    zero_le
              _ ≤ ((m : EReal) - ψ ζ₀).toENNReal := hdef
              _ = ENNReal.ofReal (ε * ‖ζ₀‖ ^ 2) := by
                  rw [hw₀, ← EReal.coe_sub, EReal.real_coe_toENNReal]; congr 1; linarith
          nlinarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hchain, sq_pos_of_pos hρ]
        have hζ₀_sph : ζ₀ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
          (le_antisymm (mem_closedBall_zero_iff.1 hζ₀_cb) (not_lt.1 (by simpa using hζ₀_not_ball)))
        dsimp only [F]
        rw [mem_sphere_zero_iff_norm.1 hζ₀_sph, one_pow, mul_one]
        exact (add_le_add (hw_sph ζ₀ hζ₀_sph) le_rfl).trans_eq (zero_add _)
    exact fun ζ hζ ↦ ((le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))).trans
      (isMaxOn_iff.1 hζ₀_max ζ hζ)).trans hF_le_eps
  intro ζ hζ
  rcases eq_bot_or_bot_lt (w ζ) with hbot | hbot
  · rw [hbot]; exact bot_le
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, w ζ = (r : EReal) :=
      ⟨(w ζ).toReal, (EReal.coe_toReal (hw_top ζ hζ).ne hbot.ne').symm⟩
    rw [hr, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra! hpos
    linarith [EReal.coe_le_coe_iff.1 (hr ▸ hle_eps (r / 2) (half_pos hpos) ζ hζ)]

/-- Canonical harmonic extension of a function `g : ℂ → ℝ` from `sphere (0 : ℂ) 1` to
`closedBall (0 : ℂ) 1`: agrees with `TauCeti.planarPoissonIntegral g 0 1` on `ball (0 : ℂ) 1`
and with `g` elsewhere. -/
noncomputable def planarPoissonExtensionUnitDisc (g : ℂ → ℝ) : ℂ → ℝ :=
  let _ : DecidablePred (· ∈ ball (0 : ℂ) 1) := fun _ ↦ Classical.propDecidable _
  (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral g 0 1) g

/-- On `ball (0 : ℂ) 1`, `planarPoissonExtensionUnitDisc g` agrees with
`TauCeti.planarPoissonIntegral g 0 1`. -/
@[simp]
theorem planarPoissonExtensionUnitDisc_apply_of_mem {g : ℂ → ℝ} {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    planarPoissonExtensionUnitDisc g ζ = TauCeti.planarPoissonIntegral g 0 1 ζ := by
  let _ : DecidablePred (· ∈ ball (0 : ℂ) 1) := fun _ ↦ Classical.propDecidable _
  exact piecewise_eq_of_mem _ _ _ hζ

/-- On `sphere (0 : ℂ) 1`, `planarPoissonExtensionUnitDisc g` agrees with `g`. -/
theorem planarPoissonExtensionUnitDisc_apply_sphere {g : ℂ → ℝ} {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    planarPoissonExtensionUnitDisc g ζ = g ζ := by
  let _ : DecidablePred (· ∈ ball (0 : ℂ) 1) := fun _ ↦ Classical.propDecidable _
  exact piecewise_eq_of_notMem _ _ _ (by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact lt_irrefl 1)

/-- Continuity of `planarPoissonExtensionUnitDisc g` on `closedBall (0 : ℂ) 1` for continuous
boundary data on `sphere (0 : ℂ) 1`. -/
theorem continuousOn_planarPoissonExtensionUnitDisc {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    ContinuousOn (planarPoissonExtensionUnitDisc g) (closedBall 0 1) := by
  classical
  have hg_abs : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by simpa using hg
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  have hcompl : ∀ w ∈ ball (0 : ℂ) 1, w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun w hw ↦ by
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
    exact (mem_ball_zero_iff.1 hw).ne
  have heq_ball : ∀ w ∈ ball (0 : ℂ) 1,
      planarPoissonExtensionUnitDisc g =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g 0 1 :=
    fun w hw ↦ Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun y hy ↦
      planarPoissonExtensionUnitDisc_apply_of_mem hy
  intro ζ hζ
  by_cases hζb : ζ ∈ ball (0 : ℂ) 1
  · exact ((hhar ζ (hcompl ζ hζb)).1.continuousAt.congr (heq_ball ζ hζb).symm).continuousWithinAt
  · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
    rw [ContinuousWithinAt, planarPoissonExtensionUnitDisc_apply_sphere hζs, ← ball_union_sphere,
      nhdsWithin_union]
    have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by simpa using hζs)
    simp only [abs_one] at ht
    exact (ht.congr' (eventually_nhdsWithin_iff.2
      (Eventually.of_forall fun w hw ↦ (planarPoissonExtensionUnitDisc_apply_of_mem hw).symm))).sup
      ((hg ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦
          (planarPoissonExtensionUnitDisc_apply_sphere hw).symm)))

/-- `planarPoissonExtensionUnitDisc g` is `C²` on `ball (0 : ℂ) 1` with vanishing Levi form
whenever `g` is continuous on `sphere (0 : ℂ) 1`. -/
theorem contDiffOn_and_leviForm_planarPoissonExtensionUnitDisc {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    ContDiffOn ℝ 2 (planarPoissonExtensionUnitDisc g) (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, TauCeti.leviForm (planarPoissonExtensionUnitDisc g) w = 0) := by
  have hg_abs : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by simpa using hg
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  have hgc : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) 0 1 := by
    have hgi := hg_abs.circleIntegrable'
    simp only [CircleIntegrable, intervalIntegrable_iff] at hgi ⊢
    exact ofRealCLM.integrable_comp hgi
  have hF := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc
  have hcompl : ∀ w ∈ ball (0 : ℂ) 1, w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun w hw ↦ by
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
    exact (mem_ball_zero_iff.1 hw).ne
  have heq_ball : ∀ w ∈ ball (0 : ℂ) 1,
      planarPoissonExtensionUnitDisc g =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g 0 1 :=
    fun w hw ↦ Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun y hy ↦
      planarPoissonExtensionUnitDisc_apply_of_mem hy
  refine ⟨fun w hw ↦
      ((hhar w (hcompl w hw)).1.congr_of_eventuallyEq (heq_ball w hw)).contDiffWithinAt,
    fun w hw ↦ ?_⟩
  have heq2 : TauCeti.planarPoissonIntegral g 0 1 =ᶠ[𝓝 w]
      fun z ↦ (Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (g ζ : ℂ)) 0 1).re := by
    filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds (hcompl w hw)] with z hz
    rw [TauCeti.planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
    exact (re_circleAverage_herglotzRieszKernel_smul hg_abs.circleIntegrable' hz).symm
  rw [TauCeti.leviForm_congr_of_eventuallyEq ((heq_ball w hw).trans heq2)]
  exact TauCeti.leviForm_re_eq_zero (hF w (hcompl w hw)).contDiffAt

/-- Center value of `planarPoissonExtensionUnitDisc g` equals `Real.circleAverage g 0 1`. -/
theorem planarPoissonExtensionUnitDisc_zero (g : ℂ → ℝ) :
    planarPoissonExtensionUnitDisc g 0 = Real.circleAverage g 0 1 := by
  rw [planarPoissonExtensionUnitDisc_apply_of_mem (mem_ball_self zero_lt_one),
    TauCeti.planarPoissonIntegral_def]
  exact Real.circleAverage_congr_sphere fun ζ hζ ↦ by
    simp [poissonKernel_def, show ‖ζ‖ = 1 by simpa using hζ]

/-- **Unit-disc Poisson harmonic extension.** Given `g : ℂ → ℝ` continuous on `sphere (0 : ℂ) 1`,
there exists `P : ℂ → ℝ` continuous on `closedBall 0 1`, `C²` with vanishing Levi form on
`ball 0 1`, agreeing with `g` on `sphere 0 1`, and satisfying `P 0 = Real.circleAverage g 0 1`. -/
theorem exists_planarPoissonExtension_unitDisc {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall 0 1) ∧ ContDiffOn ℝ 2 P (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, TauCeti.leviForm P w = 0) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ) ∧ P 0 = Real.circleAverage g 0 1 :=
  ⟨planarPoissonExtensionUnitDisc g,
    continuousOn_planarPoissonExtensionUnitDisc hg,
    (contDiffOn_and_leviForm_planarPoissonExtensionUnitDisc hg).1,
    (contDiffOn_and_leviForm_planarPoissonExtensionUnitDisc hg).2,
    fun _ hζ ↦ planarPoissonExtensionUnitDisc_apply_sphere hζ,
    planarPoissonExtensionUnitDisc_zero g⟩

private lemma le_circleAverage_of_minorant_unitDisc {g : ℂ → EReal}
    (hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤)
    (hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1))
    (hg_min : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      ∃ ψ : ℂ → EReal, IsPlurisubharmonicOn ψ (closedBall ζ ρ) ∧
        (∀ ξ ∈ closedBall ζ ρ, ψ ξ ≤ g ξ) ∧ ψ ζ = g ζ)
    {h : ℂ → ℝ} (hh_cont : ContinuousOn h (sphere (0 : ℂ) 1))
    (hgh : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (h ζ : EReal)) :
    g 0 ≤ ((Real.circleAverage h 0 1 : ℝ) : EReal) := by
  obtain ⟨P, hP_cont, hP_c2, hP_levi, hP_sph, hP0⟩ :=
    exists_planarPoissonExtension_unitDisc hh_cont
  have hnegP_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((-P ζ : ℝ) : EReal)) (ball 0 1) := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hP_c2.neg).2 fun w hw v ↦ ?_
    change 0 ≤ (TauCeti.leviForm (-P) w v v).re
    rw [TauCeti.leviForm_neg, hP_levi w hw]; simp
  have hw0 := local_max_principle_minorant_unitDisc (w := fun ζ ↦ g ζ + ((-P ζ : ℝ) : EReal))
    (fun ζ hζ ↦ (EReal.add_ne_top (hg_top ζ hζ).ne (EReal.coe_ne_top _)).lt_top)
    (upperSemicontinuousOn_add_coe_gluing hg_usc hP_cont.neg)
    (fun ζ hζ ↦ by
      obtain ⟨ρ, hρ, hcb, ψ, hψ_psh, hψ_le, hψ_eq⟩ := hg_min ζ hζ
      exact ⟨ρ, hρ, hcb, fun ξ ↦ ψ ξ + ((-P ξ : ℝ) : EReal),
        hψ_psh.add (hnegP_psh.mono hcb),
        fun ξ hξ ↦ add_le_add (hψ_le ξ hξ) le_rfl, by simp [hψ_eq]⟩)
    (fun ζ hζ ↦ by
      rw [hP_sph ζ hζ]
      exact (add_le_add (hgh ζ hζ) le_rfl).trans_eq
        (by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]))
    0 (mem_closedBall_self zero_le_one)
  have h1 := (EReal.add_le_add_iff_coe_right (P 0)).2 hw0
  rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, zero_add] at h1
  simpa only [hP0] using h1

private lemma exists_lipschitz_approx_on_sphere_gluing {g : ℂ → EReal}
    (hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤)
    (hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (M : EReal)) :
    ∃ h : ℕ → ℂ → ℝ,
      (∀ n, Continuous (h n)) ∧
      (∀ n, ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (h n ζ : EReal)) ∧
      (∀ n ζ, h n ζ ≤ M) ∧ (∀ n ζ, h (n + 1) ζ ≤ h n ζ) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, (⨅ n : ℕ, (h n ζ : EReal)) = g ζ) := by
  classical
  let f : ℕ → ℂ → ℝ := fun n w ↦
    if g w = ⊥ then M - (n : ℝ) else max (M - (n : ℝ)) (g w).toReal
  have hf_le_M : ∀ n, ∀ w ∈ sphere (0 : ℂ) 1, f n w ≤ M := fun n w hw ↦ by
    dsimp only [f]; split_ifs with hbot
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (EReal.coe_le_coe_iff.1
        ((EReal.coe_toReal (hg_top w (sphere_subset_closedBall hw)).ne hbot).symm ▸ hM w hw))
  have hg_le_f : ∀ n, ∀ w ∈ sphere (0 : ℂ) 1, g w ≤ (f n w : EReal) := fun n w hw ↦ by
    dsimp only [f]; split_ifs with hbot
    · rw [hbot]; exact bot_le
    · rw [← EReal.coe_toReal (hg_top w (sphere_subset_closedBall hw)).ne hbot, EReal.coe_le_coe_iff]
      exact le_max_right _ _
  have hf_anti : ∀ n w, f (n + 1) w ≤ f n w := fun n w ↦ by
    dsimp only [f]; split_ifs
    · push_cast; linarith
    · exact max_le_max_right _ (by push_cast; linarith)
  let S : ℕ → ℂ → Set ℝ := fun n ζ ↦ (fun w : ℂ ↦ f n w - (n : ℝ) * dist ζ w) '' sphere (0 : ℂ) 1
  have hS_ne : ∀ n ζ, (S n ζ).Nonempty := fun n ζ ↦ ⟨_, ⟨(1 : ℂ), by simp, rfl⟩⟩
  have hS_ub : ∀ n ζ, ∀ x ∈ S n ζ, x ≤ M := fun n ζ _ ⟨w, hw, hr⟩ ↦ by
    rw [← hr]; linarith [hf_le_M n w hw, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (dist_nonneg (x := ζ) (y := w))]
  let h : ℕ → ℂ → ℝ := fun n ζ ↦ sSup (S n ζ)
  have hlip : ∀ n ζ₁ ζ₂, h n ζ₁ ≤ h n ζ₂ + (n : ℝ) * dist ζ₁ ζ₂ := fun n ζ₁ ζ₂ ↦
    csSup_le (hS_ne n ζ₁) fun _ ⟨w, hw, hr⟩ ↦ by
      rw [← hr]
      have hle_sup := le_csSup ⟨M, hS_ub n ζ₂⟩ (show f n w - (n : ℝ) * dist ζ₂ w ∈ S n ζ₂ from
        ⟨w, hw, rfl⟩)
      have htri : dist ζ₂ w ≤ dist ζ₁ ζ₂ + dist ζ₁ w := by
        simpa [dist_comm ζ₂ ζ₁] using dist_triangle ζ₂ ζ₁ w
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hh_ge_g : ∀ n, ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (h n ζ : EReal) := fun n ζ hζ ↦
    (hg_le_f n ζ hζ).trans (EReal.coe_le_coe_iff.2
      (by simpa [dist_self] using le_csSup ⟨M, hS_ub n ζ⟩ ⟨ζ, hζ, rfl⟩))
  refine ⟨h, fun n ↦ (LipschitzWith.of_dist_le_mul (K := (n : NNReal)) fun ζ₁ ζ₂ ↦ by
      rw [Real.dist_eq, abs_le, NNReal.coe_natCast]
      have h21 : h n ζ₂ ≤ h n ζ₁ + (n : ℝ) * dist ζ₁ ζ₂ := by
        simpa [dist_comm ζ₂ ζ₁] using hlip n ζ₂ ζ₁
      exact ⟨by linarith, by linarith [hlip n ζ₁ ζ₂]⟩).continuous,
    hh_ge_g, fun n ζ ↦ csSup_le (hS_ne n ζ) (hS_ub n ζ), fun n ζ ↦
      csSup_le (hS_ne (n + 1) ζ) fun _ ⟨w, hw, hr⟩ ↦ by
        rw [← hr]
        have hle_sup := le_csSup ⟨M, hS_ub n ζ⟩ (show f n w - (n : ℝ) * dist ζ w ∈ S n ζ from
          ⟨w, hw, rfl⟩)
        have h2 : (n : ℝ) * dist ζ w ≤ ((n + 1 : ℕ) : ℝ) * dist ζ w :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) dist_nonneg
        linarith [hf_anti n w],
    fun ζ hζ ↦ le_antisymm ?_ (le_iInf fun n ↦ hh_ge_g n ζ hζ)⟩
  by_contra! hlt
  obtain ⟨q, hgq, hq_inf⟩ := EReal.exists_rat_btwn_of_lt hlt
  let t : ℝ := (q : ℝ)
  have hgt : g ζ < (t : EReal) := by exact_mod_cast hgq
  have ht_inf : (t : EReal) < ⨅ n : ℕ, (h n ζ : EReal) := by exact_mod_cast hq_inf
  obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hg_usc ζ (sphere_subset_closedBall hζ) (t : EReal) hgt)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (M - t); obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((M - t) / δ)
  let n : ℕ := max n₁ n₂
  have hn_le1 : M - (n : ℝ) ≤ t := by
    have : (n₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_max_left n₁ n₂); linarith
  have hn_le2 : M - (n : ℝ) * δ ≤ t := by
    linarith [(div_le_iff₀ hδ_pos).1 (hn₂.trans (Nat.cast_le.2 (le_max_right n₁ n₂)))]
  have hhn_le_t : h n ζ ≤ t := csSup_le (hS_ne n ζ) fun _ ⟨w, hw, hr⟩ ↦ by
    rw [← hr]
    by_cases hdw : dist ζ w < δ
    · have hgw_lt : g w < (t : EReal) :=
        hδ_lt ⟨by simpa [mem_ball, dist_comm] using hdw, sphere_subset_closedBall hw⟩
      have hfw_le : f n w ≤ t := by
        dsimp only [f]; split_ifs with hbot
        · exact hn_le1
        · exact max_le hn_le1 (EReal.coe_lt_coe_iff.1
            ((EReal.coe_toReal (hg_top w (sphere_subset_closedBall hw)).ne hbot).symm ▸ hgw_lt)).le
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dist_nonneg (x := ζ) (y := w))]
    · push Not at hdw
      linarith [hf_le_M n w hw, mul_le_mul_of_nonneg_left hdw (Nat.cast_nonneg (α := ℝ) n)]
  exact ((iInf_le (fun k : ℕ ↦ (h k ζ : EReal)) n).trans (EReal.coe_le_coe_iff.2 hhn_le_t)).not_gt
    ht_inf

private lemma deficit_lintegral_le_of_minorant_unitDisc {g : ℂ → EReal}
    (hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤)
    (hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1))
    (hg_min : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      ∃ ψ : ℂ → EReal, IsPlurisubharmonicOn ψ (closedBall ζ ρ) ∧
        (∀ ξ ∈ closedBall ζ ρ, ψ ξ ≤ g ξ) ∧ ψ ζ = g ζ)
    {M : ℝ} (hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) ≤ (M : EReal)) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ((M : EReal) - g (circleMap 0 1 θ)).toENNReal) ≤
      ((M : EReal) - g 0).toENNReal := by
  obtain ⟨h, hh_cont, hh_ge_g, hh_le_M, hh_anti, hh_iInf⟩ :=
    exists_lipschitz_approx_on_sphere_gluing hg_top hg_usc fun ζ hζ ↦ by
      obtain ⟨θ, hθ, rfl⟩ := circleMap_surj_sphere_gluing hζ; exact hM θ hθ
  have hstep : ∀ n : ℕ, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal) ≤
      ((M : EReal) - g 0).toENNReal := fun n ↦ by
    have havg := le_circleAverage_of_minorant_unitDisc hg_top hg_usc hg_min
      (hh_cont n).continuousOn (hh_ge_g n)
    have hγ_cont : Continuous fun θ : ℝ ↦ h n (circleMap 0 1 θ) := (hh_cont n).comp (by fun_prop)
    have hint : IntegrableOn (fun θ ↦ M - h n (circleMap 0 1 θ)) (Ioc 0 (2 * Real.pi)) :=
      ((continuous_const.sub hγ_cont).intervalIntegrable 0 (2 * Real.pi)).1
    have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (M - h n (circleMap 0 1 θ))) := by
      simp_rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ sub_nonneg.2 (hh_le_M n _)),
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
      intervalIntegral.integral_sub intervalIntegrable_const
        (hγ_cont.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, ← smul_eq_mul (2 * Real.pi)⁻¹,
      ← Real.circleAverage_def, ← EReal.real_coe_toENNReal, EReal.coe_sub]
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl havg)
  have hmeas : ∀ n : ℕ, Measurable fun θ : ℝ ↦
      ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal := fun n ↦ by
    rw [show (fun θ : ℝ ↦ ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal) =
        fun θ : ℝ ↦ ENNReal.ofReal (M - h n (circleMap 0 1 θ)) from
        funext fun θ ↦ by rw [← EReal.coe_sub, EReal.real_coe_toENNReal]]
    exact (ENNReal.continuous_ofReal.comp
      (continuous_const.sub ((hh_cont n).comp (by fun_prop)))).measurable
  have hmono : Monotone fun (n : ℕ) (θ : ℝ) ↦
      ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal :=
    monotone_nat_of_le_succ fun n θ ↦
      EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 (hh_anti n _)))
  simp_rw [fun θ ↦ show ((M : EReal) - g (circleMap 0 1 θ)).toENNReal =
      ⨆ n : ℕ, ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal by
    rw [← hh_iInf (circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one θ),
      EReal.coe_sub_iInf, EReal.toENNReal_iSup]]
  rw [lintegral_iSup hmeas hmono, ENNReal.mul_iSup]
  exact iSup_le hstep

/-- **Ransford's Gluing Lemma (subset form).** Let `S ⊆ U` be open subsets of a complex normed
space `V`, let `u` be plurisubharmonic on `U`, and let `v` be plurisubharmonic on `S`. If
`Filter.limsup v (𝓝[S] ζ) ≤ u ζ` at every point `ζ ∈ U ∩ frontier S`, then the glued function
`z ↦ if z ∈ S then max (u z) (v z) else u z` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_gluing_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U S : Set V} [DecidablePred (· ∈ S)] (hU : IsOpen U) (hS : IsOpen S) (hSU : S ⊆ U)
    {u v : V → EReal} (hu : IsPlurisubharmonicOn u U) (hv : IsPlurisubharmonicOn v S)
    (hlim : ∀ ζ ∈ U ∩ frontier S, Filter.limsup v (𝓝[S] ζ) ≤ u ζ) :
    IsPlurisubharmonicOn (fun z ↦ if z ∈ S then max (u z) (v z) else u z) U := by
  let w : V → EReal := fun z ↦ if z ∈ S then max (u z) (v z) else u z
  have htop : ∀ z ∈ U, w z < ⊤ := fun z hz ↦ by
    dsimp only [w]; split_ifs with hzS
    · exact sup_lt_iff.2 ⟨hu.lt_top hz, hv.lt_top hzS⟩
    · exact hu.lt_top hz
  have husc : UpperSemicontinuousOn w U := fun z hz y hy ↦ by
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hz)]
    by_cases hzS : z ∈ S
    · have hwy : max (u z) (v z) < y := by
        simpa only [w, ite_eq_left hzS] using hy
      have hu_ev : ∀ᶠ x in 𝓝 z, u x < y := by
        have h1 := hu.upperSemicontinuousOn z hz y ((le_max_left _ _).trans_lt hwy)
        rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hz)] at h1
      have hv_ev : ∀ᶠ x in 𝓝 z, v x < y := by
        have h1 := hv.upperSemicontinuousOn z hzS y ((le_max_right _ _).trans_lt hwy)
        rwa [nhdsWithin_eq_nhds.2 (hS.mem_nhds hzS)] at h1
      filter_upwards [hS.mem_nhds hzS, hu_ev, hv_ev] with x hxS hux hvx
      dsimp only [w]; rw [ite_eq_left hxS]
      exact max_lt hux hvx
    · have huy : u z < y := by
        simpa only [w, ite_eq_right hzS] using hy
      have hu_ev : ∀ᶠ x in 𝓝 z, u x < y := by
        have h1 := hu.upperSemicontinuousOn z hz y huy
        rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hz)] at h1
      by_cases hz_cl : z ∈ closure S
      · have hz_fr : z ∈ U ∩ frontier S := ⟨hz, hz_cl, by rwa [hS.interior_eq]⟩
        have hv_ev : ∀ᶠ x in 𝓝[S] z, v x < y :=
          Filter.eventually_lt_of_limsup_lt ((hlim z hz_fr).trans_lt huy)
        rw [eventually_nhdsWithin_iff] at hv_ev
        filter_upwards [hu_ev, hv_ev] with x hux hvx
        dsimp only [w]; split_ifs with hxS
        · exact max_lt hux (hvx hxS)
        · exact hux
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz_cl, hu_ev] with x hxc hux
        have hxS : x ∉ S := fun hxS ↦ hxc (subset_closure hxS)
        dsimp only [w]; rw [ite_eq_right hxS]
        exact hux
  refine ⟨htop, husc, fun z _ dir hD M hM ↦ ?_⟩
  let g : ℂ → EReal := fun ζ ↦ w (z + ζ • dir)
  have hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤ :=
    fun ζ hζ ↦ htop _ (hD (mem_image_of_mem _ hζ))
  have hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1) :=
    husc.comp (by fun_prop : Continuous fun ζ : ℂ ↦ z + ζ • dir).continuousOn
      fun ζ hζ ↦ hD (mem_image_of_mem _ hζ)
  have hmax_psh : IsPlurisubharmonicOn (fun x ↦ max (u x) (v x)) S := (hu.mono hSU).max hv
  have hg_min : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      ∃ ψ : ℂ → EReal, IsPlurisubharmonicOn ψ (closedBall ζ ρ) ∧
        (∀ ξ ∈ closedBall ζ ρ, ψ ξ ≤ g ξ) ∧ ψ ζ = g ζ := fun ζ hζ ↦ by
    let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight dir
    have hL_eq : ∀ ξ : ℂ, L ξ + z = z + ξ • dir := fun ξ ↦ by simp [L, add_comm]
    by_cases hzS : z + ζ • dir ∈ S
    · have hpull : IsPlurisubharmonicOn (fun ξ ↦ max (u (z + ξ • dir)) (v (z + ξ • dir)))
          {ξ : ℂ | z + ξ • dir ∈ S} := by
        have h1 := hmax_psh.comp_continuousLinearMap_add_const L z
        simpa only [hL_eq] using h1
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
        ((hS.preimage (by fun_prop : Continuous fun ξ : ℂ ↦ z + ξ • dir)).inter isOpen_ball)
        ζ ⟨hzS, hζ⟩
      have hcb_r : closedBall ζ (r / 2) ⊆ {ξ : ℂ | z + ξ • dir ∈ S} ∩ ball (0 : ℂ) 1 :=
        (closedBall_subset_ball (half_lt_self hr)).trans hball
      refine ⟨r / 2, half_pos hr, hcb_r.trans inter_subset_right, g, ?_, fun _ _ ↦ le_rfl, rfl⟩
      exact (hpull.mono (hcb_r.trans inter_subset_left)).congr fun ξ hξ ↦ by
        dsimp only [g, w]
        exact (ite_eq_left (hcb_r hξ).1).symm
    · have hpull : IsPlurisubharmonicOn (fun ξ ↦ u (z + ξ • dir)) (closedBall (0 : ℂ) 1) := by
        have h1 := (hu.comp_continuousLinearMap_add_const L z).mono (fun ξ hξ ↦ by
          simpa only [mem_ofPred_eq, hL_eq] using hD (mem_image_of_mem _ hξ))
        simpa only [hL_eq] using h1
      let ρ : ℝ := (1 - ‖ζ‖) / 2
      have hρ : 0 < ρ := half_pos (sub_pos.2 (mem_ball_zero_iff.1 hζ))
      have hcb_ball : closedBall ζ ρ ⊆ ball (0 : ℂ) 1 := fun ξ hξ ↦ by
        rw [mem_closedBall, dist_eq_norm] at hξ
        rw [mem_ball_zero_iff]
        calc ‖ξ‖ = ‖(ξ - ζ) + ζ‖ := by ring_nf
          _ ≤ ‖ξ - ζ‖ + ‖ζ‖ := norm_add_le _ _
          _ ≤ ρ + ‖ζ‖ := add_le_add hξ le_rfl
          _ < 1 := by dsimp [ρ]; linarith [mem_ball_zero_iff.1 hζ]
      refine ⟨ρ, hρ, hcb_ball, fun ξ ↦ u (z + ξ • dir),
        hpull.mono (hcb_ball.trans ball_subset_closedBall), fun ξ _ ↦ ?_, ?_⟩
      · dsimp only [g, w]; split_ifs
        · exact le_max_left _ _
        · exact le_rfl
      · dsimp only [g, w]
        exact (ite_eq_right hzS).symm
  simpa only [g, zero_smul, add_zero] using
    deficit_lintegral_le_of_minorant_unitDisc hg_top hg_usc hg_min hM

/-- **Ransford's Gluing Lemma (continuous-boundary specialization).** If `S ⊆ U` are open in `V`,
`u` is plurisubharmonic on `U`, `v` is plurisubharmonic on `S`, and at every `ζ ∈ U ∩ frontier S`
`v` approaches a limit `L ≤ u ζ` along `𝓝[S] ζ`, then the glued maximum is plurisubharmonic on
`U`. -/
theorem isPlurisubharmonicOn_gluing_subset_of_continuousWithinAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {U S : Set V} [DecidablePred (· ∈ S)]
    (hU : IsOpen U) (hS : IsOpen S) (hSU : S ⊆ U)
    {u v : V → EReal} (hu : IsPlurisubharmonicOn u U) (hv : IsPlurisubharmonicOn v S)
    (hlim : ∀ ζ ∈ U ∩ frontier S, ∃ L : EReal, L ≤ u ζ ∧ Tendsto v (𝓝[S] ζ) (𝓝 L)) :
    IsPlurisubharmonicOn (fun z ↦ if z ∈ S then max (u z) (v z) else u z) U := by
  refine isPlurisubharmonicOn_gluing_subset hU hS hSU hu hv fun ζ hζ ↦ ?_
  have : (𝓝[S] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.2.1
  obtain ⟨L, hLu, hL_tend⟩ := hlim ζ hζ
  exact (hL_tend.limsup_eq).le.trans hLu

/-- **Ransford's Gluing Lemma (real-valued continuous specialization).** If `S ⊆ U` are open in
`V`, `u` is plurisubharmonic on `U`, `v : V → ℝ` is continuous on `U ∩ closure S` and
plurisubharmonic on `S`, and `(v ζ : EReal) ≤ u ζ` on `U ∩ frontier S`, then the glued maximum is
plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_gluing_subset_of_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {U S : Set V} [DecidablePred (· ∈ S)]
    (hU : IsOpen U) (hS : IsOpen S) (hSU : S ⊆ U)
    {u : V → EReal} {v : V → ℝ} (hu : IsPlurisubharmonicOn u U)
    (hv_cont : ContinuousOn v (U ∩ closure S))
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) S)
    (hle : ∀ ζ ∈ U ∩ frontier S, (v ζ : EReal) ≤ u ζ) :
    IsPlurisubharmonicOn (fun z ↦ if z ∈ S then max (u z) (v z : EReal) else u z) U := by
  refine isPlurisubharmonicOn_gluing_subset_of_continuousWithinAt hU hS hSU hu hv_psh fun ζ hζ ↦ ?_
  refine ⟨(v ζ : EReal), hle ζ hζ, ?_⟩
  have hv_mem : ζ ∈ U ∩ closure S := ⟨hζ.1, hζ.2.1⟩
  have hS_sub : S ⊆ U ∩ closure S := subset_inter hSU subset_closure
  exact (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp
    ((hv_cont ζ hv_mem).mono_left (nhdsWithin_mono ζ hS_sub))

/-- **Ransford's Gluing Lemma (two-set union form).** Let `U₁, U₂` be open subsets of a complex
normed space `V`, and let `u₁, u₂` be plurisubharmonic on `U₁` and `U₂` respectively. If
`Filter.limsup u₂ (𝓝[U₂] ζ) ≤ u₁ ζ` on `U₁ ∩ frontier U₂` and
`Filter.limsup u₁ (𝓝[U₁] ζ) ≤ u₂ ζ` on `U₂ ∩ frontier U₁`, then the glued function equal to
`max (u₁ z) (u₂ z)` on `U₁ ∩ U₂`, `u₁ z` on `U₁ \ U₂`, and `u₂ z` on `U₂ \ U₁` is
plurisubharmonic on `U₁ ∪ U₂`. -/
theorem isPlurisubharmonicOn_gluing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U₁ U₂ : Set V} [DecidablePred (· ∈ U₁)] [DecidablePred (· ∈ U₂)]
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {u₁ u₂ : V → EReal} (hu₁ : IsPlurisubharmonicOn u₁ U₁) (hu₂ : IsPlurisubharmonicOn u₂ U₂)
    (hlim₁ : ∀ ζ ∈ U₁ ∩ frontier U₂, Filter.limsup u₂ (𝓝[U₂] ζ) ≤ u₁ ζ)
    (hlim₂ : ∀ ζ ∈ U₂ ∩ frontier U₁, Filter.limsup u₁ (𝓝[U₁] ζ) ≤ u₂ ζ) :
    IsPlurisubharmonicOn
      (fun z ↦ if z ∈ U₁ then (if z ∈ U₂ then max (u₁ z) (u₂ z) else u₁ z) else u₂ z)
      (U₁ ∪ U₂) := by
  let w : V → EReal :=
    fun z ↦ if z ∈ U₁ then (if z ∈ U₂ then max (u₁ z) (u₂ z) else u₁ z) else u₂ z
  let dec12 : DecidablePred (· ∈ U₁ ∩ U₂) := fun z ↦ instDecidableAnd
  have hw₁ : IsPlurisubharmonicOn w U₁ := by
    have h1 := isPlurisubharmonicOn_gluing_subset (S := U₁ ∩ U₂) hU₁ (hU₁.inter hU₂)
      inter_subset_left hu₁ (hu₂.mono inter_subset_right) fun ζ ⟨hζ₁, hζ_cl, hζ_nint⟩ ↦ ?_
    · refine h1.congr fun z hz ↦ ?_
      dsimp only [w]
      rw [ite_eq_left hz]
      by_cases hz2 : z ∈ U₂
      · rw [ite_eq_left (show z ∈ U₁ ∩ U₂ from ⟨hz, hz2⟩), ite_eq_left hz2]
      · rw [ite_eq_right (show z ∉ U₁ ∩ U₂ from fun h ↦ hz2 h.2), ite_eq_right hz2]
    · have hζ_fr₂ : ζ ∈ U₁ ∩ frontier U₂ :=
        ⟨hζ₁, closure_mono inter_subset_right hζ_cl, fun h2 ↦ hζ_nint (by
          rw [(hU₁.inter hU₂).interior_eq]; exact ⟨hζ₁, hU₂.interior_eq ▸ h2⟩)⟩
      exact (Filter.limsup_le_limsup_of_le (nhdsWithin_mono ζ inter_subset_right)).trans
        (hlim₁ ζ hζ_fr₂)
  have hw₂ : IsPlurisubharmonicOn w U₂ := by
    have h2 := isPlurisubharmonicOn_gluing_subset (S := U₁ ∩ U₂) hU₂ (hU₁.inter hU₂)
      inter_subset_right hu₂ (hu₁.mono inter_subset_left) fun ζ ⟨hζ₂, hζ_cl, hζ_nint⟩ ↦ ?_
    · refine h2.congr fun z hz ↦ ?_
      dsimp only [w]
      by_cases hz1 : z ∈ U₁
      · rw [ite_eq_left (show z ∈ U₁ ∩ U₂ from ⟨hz1, hz⟩), ite_eq_left hz1,
          ite_eq_left hz, max_comm]
      · rw [ite_eq_right (show z ∉ U₁ ∩ U₂ from fun h ↦ hz1 h.1), ite_eq_right hz1]
    · have hζ_fr₁ : ζ ∈ U₂ ∩ frontier U₁ :=
        ⟨hζ₂, closure_mono inter_subset_left hζ_cl, fun h1 ↦ hζ_nint (by
          rw [(hU₁.inter hU₂).interior_eq]; exact ⟨hU₁.interior_eq ▸ h1, hζ₂⟩)⟩
      exact (Filter.limsup_le_limsup_of_le (nhdsWithin_mono ζ inter_subset_left)).trans
        (hlim₂ ζ hζ_fr₁)
  refine isPlurisubharmonicOn_of_locally (hU₁.union hU₂) fun z hz ↦ ?_
  rcases hz with hz₁ | hz₂
  · exact ⟨U₁, hU₁, hz₁, subset_union_left, hw₁⟩
  · exact ⟨U₂, hU₂, hz₂, subset_union_right, hw₂⟩

end Complex
